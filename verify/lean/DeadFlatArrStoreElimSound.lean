/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Dead Flat-Array Overwrite Elimination & Redundant Zero-Fill Elision
  When Every Element `0..n` Is Written Before First Read

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/DeadFlatArrStoreElimSound.lean
  Mirrors:
    - `zed/selfhost/stage1_driver/lower_fast_v2_ext.zed`
        (`try_emit_for_zero_fill`, `emit_fast_flat_arr_push`)
    - `zed/selfhost/stage1_driver/lower_arr_fast.zed`
        (`FLAT_ARR_ABI`, `emit_fast_flat_arr_set`, `emit_fast_arr_set_unique_scalar`)
    - `zed/selfhost/stage1_driver/ir_opt_arr_uniq.zed`
        (unique non-aliased flat-array lineage tracking across store/load sites)

  Zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches):

    Part 1 — Flat-Array Heap Model, Initialized/Uninitialized Slot Semantics &
             Perceus Ownership / Scalar-Element Metadata
    Part 2 — Flat-Array IR Syntax & Total Operational Semantics (Exact-Trap,
             Observable-Trace, Poison-Checked & Arbitrary-Garbage Models)
    Part 3 — Dead Flat-Array Overwrite Elimination (DSE):
             Adjacent Overwrite, General `mustOverwriteBeforeRead` Analysis,
             Conditional Branch Join, and Executable `dsePass` Soundness
    Part 4 — Redundant Zero-Fill Elision When Every Element `0..n` Is Written
             Before First Read:
             Definite-Initialization Tracker (`InitSet`), Full-Range Fill,
             Partitioned / Tiled / Unrolled / Bijective / Prefix-DP Coverage,
             No-Uninitialized-Read Safety, Arbitrary-Garbage Equivalence,
             Redundant `fillZero` Elision, and Composed Optimizer Pass Soundness
    Part 5 — Index-Coverage & Loop-Partition Algebra (Contiguous Split,
             Cache-Tiled Coverage with Remainder Tail, Reverse Fill, Surjective
             Index Permutation, and Prefix Recurrence)
    Part 6 — Constructive Negative Counterexamples & Boundary Theorems Proving
             Every Side Condition Is Strictly Necessary (9 Independent Witnesses)
    Part 7 — Executable Kernel Witnesses for Optimizer Passes

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/DeadFlatArrStoreElimSound.lean
-/

namespace ZedVerify.DeadFlatArrStoreElimSound

/-! ============================================================================
    Part 1: Flat-Array Heap Model, Ownership Metadata & Slot Semantics
    ============================================================================ -/

/-- Flat-array identifier in the heap. -/
abbrev ArrId := Nat

/-- Scalar register identifier. -/
abbrev Reg := Nat

/-- Observable external events emitted during execution. -/
inductive ObsEvent where
  | emit (v : Int)
  | rcDrop (v : Int)
  | volatileWrite (a : ArrId) (idx : Nat) (v : Int)
  | escapeRead (a : ArrId) (idx : Nat) (v : Int)
  deriving DecidableEq, Repr

/-- Runtime trap reasons for exact-trap equivalence. -/
inductive TrapReason where
  | nullArray (a : ArrId)
  | outOfBounds (a : ArrId) (idx len : Nat)
  | uninitRead (a : ArrId) (idx : Nat)
  deriving DecidableEq, Repr

/-- Flat-array heap object.
    - `len`: array length `n` (valid indices are `0 ≤ i < len`).
    - `data`: total function from index to `Option Int` (`none` = uninitialized,
      `some v` = initialized value `v`).
    - `unique`: `true` iff refcount `rc == 1` (no external alias exists).
    - `elemRc`: `true` iff elements carry Perceus RC drop side effects on overwrite. -/
structure FlatArr where
  len : Nat
  data : Nat → Option Int
  unique : Bool
  elemRc : Bool

/-- Pointwise slot update on a flat array. -/
def FlatArr.writeSlot (arr : FlatArr) (idx : Nat) (v : Int) : FlatArr :=
  { arr with data := fun i => if i = idx then some v else arr.data i }

/-- Range fill update on `[lo, hi)` using pure value function `f`. -/
def FlatArr.fillRangeData (arr : FlatArr) (lo hi : Nat) (f : Nat → Int) : FlatArr :=
  { arr with data := fun i => if lo ≤ i ∧ i < hi then some (f i) else arr.data i }

/-- Strided fill update on `[lo, hi)` with step `step > 0`. -/
def FlatArr.strideFillData (arr : FlatArr) (lo hi step : Nat) (f : Nat → Int) : FlatArr :=
  { arr with
    data := fun i =>
      if step > 0 ∧ lo ≤ i ∧ i < hi ∧ (i - lo) % step = 0 then
        some (f i)
      else
        arr.data i }

/-- Concrete zero-initialized flat array of length `n`. -/
def FlatArr.mkZero (n : Nat) (elemRc : Bool := false) : FlatArr :=
  { len := n
    data := fun i => if i < n then some 0 else none
    unique := true
    elemRc := elemRc }

/-- Uninitialized flat array of length `n` (poison / `none` slots). -/
def FlatArr.mkUninit (n : Nat) (elemRc : Bool := false) : FlatArr :=
  { len := n
    data := fun _ => none
    unique := true
    elemRc := elemRc }

/-- Concrete flat array pre-populated with arbitrary heap garbage `g : Nat → Int`. -/
def FlatArr.mkGarbage (n : Nat) (g : Nat → Int) (elemRc : Bool := false) : FlatArr :=
  { len := n
    data := fun i => if i < n then some (g i) else none
    unique := true
    elemRc := elemRc }

/-- Extensional equality of flat arrays on their in-bounds domain `[0, len)`. -/
def FlatArr.EqOnBounds (a b : FlatArr) : Prop :=
  a.len = b.len ∧
  a.unique = b.unique ∧
  a.elemRc = b.elemRc ∧
  ∀ i, i < a.len → a.data i = b.data i

theorem flatArr_eqOnBounds_refl (a : FlatArr) : FlatArr.EqOnBounds a a :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

theorem flatArr_eqOnBounds_symm {a b : FlatArr} (h : FlatArr.EqOnBounds a b) :
    FlatArr.EqOnBounds b a := by
  rcases h with ⟨hlen, huniq, hrc, hdata⟩
  refine ⟨hlen.symm, huniq.symm, hrc.symm, ?_⟩
  intro i hi
  rw [← hlen] at hi
  exact (hdata i hi).symm

theorem flatArr_eqOnBounds_trans {a b c : FlatArr}
    (hab : FlatArr.EqOnBounds a b) (hbc : FlatArr.EqOnBounds b c) :
    FlatArr.EqOnBounds a c := by
  rcases hab with ⟨hlen1, hu1, hr1, hd1⟩
  rcases hbc with ⟨hlen2, hu2, hr2, hd2⟩
  refine ⟨hlen1.trans hlen2, hu1.trans hu2, hr1.trans hr2, ?_⟩
  intro i hi
  have hi' : i < b.len := hlen1 ▸ hi
  exact (hd1 i hi).trans (hd2 i hi')

theorem writeSlot_read_eq (arr : FlatArr) (idx : Nat) (v : Int) :
    (arr.writeSlot idx v).data idx = some v := by
  simp [FlatArr.writeSlot]

theorem writeSlot_read_ne (arr : FlatArr) (idx j : Nat) (v : Int) (h : j ≠ idx) :
    (arr.writeSlot idx v).data j = arr.data j := by
  simp [FlatArr.writeSlot, h]

theorem writeSlot_overwrite_same (arr : FlatArr) (idx : Nat) (v1 v2 : Int) :
    (arr.writeSlot idx v1).writeSlot idx v2 = arr.writeSlot idx v2 := by
  cases arr with
  | mk len data unique elemRc =>
    simp only [FlatArr.writeSlot]
    congr 1
    funext i
    by_cases h : i = idx <;> simp [h]

theorem writeSlot_comm (arr : FlatArr) (i j : Nat) (v1 v2 : Int) (h : i ≠ j) :
    (arr.writeSlot i v1).writeSlot j v2 = (arr.writeSlot j v2).writeSlot i v1 := by
  cases arr with
  | mk len data unique elemRc =>
    simp only [FlatArr.writeSlot]
    congr 1
    funext k
    by_cases hk1 : k = i
    · subst hk1; simp [h]
    · by_cases hk2 : k = j
      · subst hk2; simp [hk1]
      · simp [hk1, hk2]

theorem fillRangeData_read_in (arr : FlatArr) (lo hi i : Nat) (f : Nat → Int)
    (hlo : lo ≤ i) (hhi : i < hi) :
    (arr.fillRangeData lo hi f).data i = some (f i) := by
  simp [FlatArr.fillRangeData, hlo, hhi]

theorem fillRangeData_read_out (arr : FlatArr) (lo hi i : Nat) (f : Nat → Int)
    (hout : ¬(lo ≤ i ∧ i < hi)) :
    (arr.fillRangeData lo hi f).data i = arr.data i := by
  simp only [FlatArr.fillRangeData, hout, ↓reduceIte]

theorem fillRangeData_absorbs_writeSlot (arr : FlatArr) (idx lo hi : Nat)
    (v : Int) (f : Nat → Int) (hlo : lo ≤ idx) (hhi : idx < hi) :
    (arr.writeSlot idx v).fillRangeData lo hi f = arr.fillRangeData lo hi f := by
  cases arr with
  | mk len data unique elemRc =>
    simp only [FlatArr.writeSlot, FlatArr.fillRangeData]
    congr 1
    funext i
    by_cases h : lo ≤ i ∧ i < hi
    · simp [h]
    · have hne : i ≠ idx := fun heq => h (heq ▸ ⟨hlo, hhi⟩)
      simp only [h, hne, ↓reduceIte, ↓reduceIte]

theorem fillRangeData_full_ignores_old_data (a1 a2 : FlatArr) (f : Nat → Int)
    (hlen : a1.len = a2.len) (hu : a1.unique = a2.unique) (hrc : a1.elemRc = a2.elemRc) :
    FlatArr.EqOnBounds (a1.fillRangeData 0 a1.len f) (a2.fillRangeData 0 a2.len f) := by
  refine ⟨hlen, hu, hrc, ?_⟩
  intro i hi
  simp only [FlatArr.fillRangeData] at hi ⊢
  have hi2 : i < a2.len := hlen ▸ hi
  simp [hi, hi2]

/-- Functional heap mapping `ArrId` to optional `FlatArr`. -/
abbrev Heap := ArrId → Option FlatArr

def Heap.empty : Heap := fun _ => none

def Heap.set (h : Heap) (a : ArrId) (arr : FlatArr) : Heap :=
  fun x => if x = a then some arr else h x

theorem heap_set_get_eq (h : Heap) (a : ArrId) (arr : FlatArr) :
    (h.set a arr) a = some arr := by
  simp [Heap.set]

theorem heap_set_get_ne (h : Heap) (a b : ArrId) (arr : FlatArr) (hne : b ≠ a) :
    (h.set a arr) b = h b := by
  simp [Heap.set, hne]

theorem heap_set_overwrite (h : Heap) (a : ArrId) (arr1 arr2 : FlatArr) :
    (h.set a arr1).set a arr2 = h.set a arr2 := by
  funext x
  by_cases hx : x = a <;> simp [Heap.set, hx]

/-- Register file mapping `Reg` to `Int`. -/
abbrev RegFile := Reg → Int

def RegFile.empty : RegFile := fun _ => 0

def RegFile.set (rf : RegFile) (r : Reg) (v : Int) : RegFile :=
  fun x => if x = r then v else rf x

/-- Machine execution state. -/
structure State where
  regs : RegFile
  heap : Heap
  obs : List ObsEvent

def State.empty : State :=
  { regs := RegFile.empty, heap := Heap.empty, obs := [] }

/-- Execution outcome: either normal termination with `State` or a runtime trap. -/
inductive Outcome where
  | ok (st : State)
  | trap (reason : TrapReason) (obs : List ObsEvent)

/-- Extensional state equivalence up to in-bounds array equality. -/
def State.Eqv (s1 s2 : State) : Prop :=
  s1.regs = s2.regs ∧
  s1.obs = s2.obs ∧
  ∀ a, match s1.heap a, s2.heap a with
    | none, none => True
    | some arr1, some arr2 => FlatArr.EqOnBounds arr1 arr2
    | _, _ => False

theorem state_eqv_refl (s : State) : State.Eqv s s := by
  refine ⟨rfl, rfl, ?_⟩
  intro a
  cases h : s.heap a with
  | none => trivial
  | some arr => exact flatArr_eqOnBounds_refl arr

theorem state_eqv_symm {s1 s2 : State} (h : State.Eqv s1 s2) : State.Eqv s2 s1 := by
  rcases h with ⟨hr, ho, hh⟩
  refine ⟨hr.symm, ho.symm, ?_⟩
  intro a
  have ha := hh a
  cases h1 : s1.heap a <;> cases h2 : s2.heap a <;> simp [h1, h2] at ha ⊢
  exact flatArr_eqOnBounds_symm ha

theorem state_eqv_trans {s1 s2 s3 : State} (h12 : State.Eqv s1 s2) (h23 : State.Eqv s2 s3) :
    State.Eqv s1 s3 := by
  rcases h12 with ⟨hr1, ho1, hh1⟩
  rcases h23 with ⟨hr2, ho2, hh2⟩
  refine ⟨hr1.trans hr2, ho1.trans ho2, ?_⟩
  intro a
  have ha1 := hh1 a
  have ha2 := hh2 a
  cases e1 : s1.heap a <;> cases e2 : s2.heap a <;> cases e3 : s3.heap a <;>
    simp [e1, e2, e3] at ha1 ha2 ⊢
  exact flatArr_eqOnBounds_trans ha1 ha2

/-- Outcome equivalence lifting `State.Eqv`. -/
def Outcome.Eqv (o1 o2 : Outcome) : Prop :=
  match o1, o2 with
  | .ok s1, .ok s2 => State.Eqv s1 s2
  | .trap r1 obs1, .trap r2 obs2 => r1 = r2 ∧ obs1 = obs2
  | _, _ => False

theorem outcome_eqv_refl (o : Outcome) : Outcome.Eqv o o := by
  cases o with
  | ok s => exact state_eqv_refl s
  | trap r obs => exact ⟨rfl, rfl⟩

theorem outcome_eqv_symm {o1 o2 : Outcome} (h : Outcome.Eqv o1 o2) : Outcome.Eqv o2 o1 := by
  cases o1 <;> cases o2
  · exact state_eqv_symm h
  · exact False.elim h
  · exact False.elim h
  · exact ⟨h.1.symm, h.2.symm⟩

theorem outcome_eqv_trans {o1 o2 o3 : Outcome}
    (h12 : Outcome.Eqv o1 o2) (h23 : Outcome.Eqv o2 o3) : Outcome.Eqv o1 o3 := by
  cases o1 <;> cases o2 <;> cases o3
  · exact state_eqv_trans h12 h23
  · exact False.elim h23
  · exact False.elim h12
  · exact False.elim h12
  · exact False.elim h12
  · exact False.elim h12
  · exact False.elim h23
  · exact ⟨h12.1.trans h23.1, h12.2.trans h23.2⟩

/-- State agreement everywhere EXCEPT possibly at slot `(a, idx)`. -/
def State.EqExceptSlot (a : ArrId) (idx : Nat) (s1 s2 : State) : Prop :=
  s1.regs = s2.regs ∧
  s1.obs = s2.obs ∧
  ∀ x, match s1.heap x, s2.heap x with
    | none, none => True
    | some arr1, some arr2 =>
        arr1.len = arr2.len ∧
        arr1.unique = arr2.unique ∧
        arr1.elemRc = arr2.elemRc ∧
        ∀ i, i < arr1.len → (x = a → i ≠ idx) → arr1.data i = arr2.data i
    | _, _ => False

/-- State agreement everywhere EXCEPT possibly on array `a` at indices where
    `known i = false`. -/
def State.EqOnInitSet (a : ArrId) (known : Nat → Bool) (s1 s2 : State) : Prop :=
  s1.regs = s2.regs ∧
  s1.obs = s2.obs ∧
  ∀ x, match s1.heap x, s2.heap x with
    | none, none => True
    | some arr1, some arr2 =>
        arr1.len = arr2.len ∧
        arr1.unique = arr2.unique ∧
        arr1.elemRc = arr2.elemRc ∧
        ∀ i, i < arr1.len → (x = a → known i = true) → arr1.data i = arr2.data i
    | _, _ => False

theorem eqOnInitSet_all_implies_eqv {a : ArrId} {known : Nat → Bool} {s1 s2 : State}
    (h : State.EqOnInitSet a known s1 s2)
    (hcov : match s1.heap a with
            | none => True
            | some arr => ∀ i, i < arr.len → known i = true) :
    State.Eqv s1 s2 := by
  rcases h with ⟨hr, ho, hh⟩
  refine ⟨hr, ho, ?_⟩
  intro x
  have hx := hh x
  cases h1 : s1.heap x <;> cases h2 : s2.heap x <;> simp [h1, h2] at hx ⊢
  rename_i arr1 arr2
  refine ⟨hx.1, hx.2.1, hx.2.2.1, ?_⟩
  intro i hi
  apply hx.2.2.2 i hi
  intro hxa
  subst hxa
  rw [h1] at hcov
  exact hcov i hi


/-! ============================================================================
    Part 2: Flat-Array IR Syntax & Total Operational Semantics
    ============================================================================ -/

/-- Pure scalar expressions over registers. -/
inductive Expr where
  | const (c : Int)
  | reg (r : Reg)
  | add (e1 e2 : Expr)
  | sub (e1 e2 : Expr)
  | mul (e1 e2 : Expr)
  deriving DecidableEq, Repr

def evalExpr (rf : RegFile) : Expr → Int
  | .const c => c
  | .reg r => rf r
  | .add e1 e2 => evalExpr rf e1 + evalExpr rf e2
  | .sub e1 e2 => evalExpr rf e1 - evalExpr rf e2
  | .mul e1 e2 => evalExpr rf e1 * evalExpr rf e2

/-- Flat-array IR statements. -/
inductive Stmt where
  | allocZero (a : ArrId) (n : Nat) (elemRc : Bool)
  | allocUninit (a : ArrId) (n : Nat) (elemRc : Bool)
  | allocGarbage (a : ArrId) (n : Nat) (g : Nat → Int) (elemRc : Bool)
  | store (a : ArrId) (idx : Nat) (val : Expr)
  | volatileStore (a : ArrId) (idx : Nat) (val : Expr)
  | load (dst : Reg) (a : ArrId) (idx : Nat)
  | fillRange (a : ArrId) (lo hi : Nat) (f : Nat → Int)
  | fillZero (a : ArrId) (lo hi : Nat)
  | strideFill (a : ArrId) (lo hi step : Nat) (f : Nat → Int)
  | assign (dst : Reg) (e : Expr)
  | emit (e : Expr)
  | aliasEscape (a : ArrId) (idx : Nat)
  | branch (cond : Expr) (tBranch fBranch : List Stmt)

abbrev Prog := List Stmt

/- Operational semantics for a single statement and a statement list.
   Mutual structural recursion on `Stmt` / `List Stmt` (100% total). -/
mutual
  def evalStmt (st : State) : Stmt → Outcome
    | .allocZero a n elemRc =>
        .ok { st with heap := st.heap.set a (FlatArr.mkZero n elemRc) }
    | .allocUninit a n elemRc =>
        .ok { st with heap := st.heap.set a (FlatArr.mkUninit n elemRc) }
    | .allocGarbage a n g elemRc =>
        .ok { st with heap := st.heap.set a (FlatArr.mkGarbage n g elemRc) }
    | .store a idx val =>
        match st.heap a with
        | none => .trap (.nullArray a) st.obs
        | some arr =>
            if idx < arr.len then
              let v := evalExpr st.regs val
              let obs' :=
                if arr.elemRc then
                  match arr.data idx with
                  | some oldV => st.obs ++ [.rcDrop oldV]
                  | none => st.obs
                else
                  st.obs
              .ok { st with
                heap := st.heap.set a (arr.writeSlot idx v)
                obs := obs' }
            else
              .trap (.outOfBounds a idx arr.len) st.obs
    | .volatileStore a idx val =>
        match st.heap a with
        | none => .trap (.nullArray a) st.obs
        | some arr =>
            if idx < arr.len then
              let v := evalExpr st.regs val
              .ok { st with
                heap := st.heap.set a (arr.writeSlot idx v)
                obs := st.obs ++ [.volatileWrite a idx v] }
            else
              .trap (.outOfBounds a idx arr.len) st.obs
    | .load dst a idx =>
        match st.heap a with
        | none => .trap (.nullArray a) st.obs
        | some arr =>
            if idx < arr.len then
              match arr.data idx with
              | some v => .ok { st with regs := st.regs.set dst v }
              | none => .trap (.uninitRead a idx) st.obs
            else
              .trap (.outOfBounds a idx arr.len) st.obs
    | .fillRange a lo hi f =>
        match st.heap a with
        | none => .trap (.nullArray a) st.obs
        | some arr =>
            if hi ≤ arr.len then
              .ok { st with heap := st.heap.set a (arr.fillRangeData lo hi f) }
            else
              .trap (.outOfBounds a hi arr.len) st.obs
    | .fillZero a lo hi =>
        match st.heap a with
        | none => .trap (.nullArray a) st.obs
        | some arr =>
            if hi ≤ arr.len then
              .ok { st with heap := st.heap.set a (arr.fillRangeData lo hi (fun _ => 0)) }
            else
              .trap (.outOfBounds a hi arr.len) st.obs
    | .strideFill a lo hi step f =>
        match st.heap a with
        | none => .trap (.nullArray a) st.obs
        | some arr =>
            if hi ≤ arr.len then
              .ok { st with heap := st.heap.set a (arr.strideFillData lo hi step f) }
            else
              .trap (.outOfBounds a hi arr.len) st.obs
    | .assign dst e =>
        .ok { st with regs := st.regs.set dst (evalExpr st.regs e) }
    | .emit e =>
        .ok { st with obs := st.obs ++ [.emit (evalExpr st.regs e)] }
    | .aliasEscape a idx =>
        match st.heap a with
        | none => .trap (.nullArray a) st.obs
        | some arr =>
            if idx < arr.len then
              match arr.data idx with
              | some v =>
                  .ok { st with
                    heap := st.heap.set a { arr with unique := false }
                    obs := st.obs ++ [.escapeRead a idx v] }
              | none => .trap (.uninitRead a idx) st.obs
            else
              .trap (.outOfBounds a idx arr.len) st.obs
    | .branch cond tB fB =>
        if evalExpr st.regs cond != 0 then
          evalProg st tB
        else
          evalProg st fB

  def evalProg (st : State) : Prog → Outcome
    | [] => .ok st
    | s :: rest =>
        match evalStmt st s with
        | .ok st' => evalProg st' rest
        | .trap r obs => .trap r obs
end

theorem evalProg_append (st : State) (p1 p2 : Prog) :
    evalProg st (p1 ++ p2) =
      match evalProg st p1 with
      | .ok st' => evalProg st' p2
      | .trap r obs => .trap r obs := by
  induction p1 generalizing st with
  | nil => rfl
  | cons s rest ih =>
      simp only [List.cons_append, evalProg]
      cases evalStmt st s with
      | ok st' => exact ih st'
      | trap r obs => rfl

/- Congruence of `evalStmt` and `evalProg` with respect to `State.Eqv`. -/
mutual
  theorem evalStmt_congr (s : Stmt) {s1 s2 : State} (h : State.Eqv s1 s2) :
      Outcome.Eqv (evalStmt s1 s) (evalStmt s2 s) := by
    rcases h with ⟨hreg, hobs, hheap⟩
    cases s with
    | allocZero a n elemRc =>
        simp only [evalStmt, Outcome.Eqv, State.Eqv]
        refine ⟨hreg, hobs, ?_⟩
        intro x
        by_cases hx : x = a
        · subst hx; simp [Heap.set]; exact flatArr_eqOnBounds_refl _
        · simp only [Heap.set, hx, ↓reduceIte]; exact hheap x
    | allocUninit a n elemRc =>
        simp only [evalStmt, Outcome.Eqv, State.Eqv]
        refine ⟨hreg, hobs, ?_⟩
        intro x
        by_cases hx : x = a
        · subst hx; simp [Heap.set]; exact flatArr_eqOnBounds_refl _
        · simp only [Heap.set, hx, ↓reduceIte]; exact hheap x
    | allocGarbage a n g elemRc =>
        simp only [evalStmt, Outcome.Eqv, State.Eqv]
        refine ⟨hreg, hobs, ?_⟩
        intro x
        by_cases hx : x = a
        · subst hx; simp [Heap.set]; exact flatArr_eqOnBounds_refl _
        · simp only [Heap.set, hx, ↓reduceIte]; exact hheap x
    | store a idx val =>
        simp only [evalStmt]
        have ha := hheap a
        cases e1 : s1.heap a <;> cases e2 : s2.heap a <;> simp [e1, e2] at ha ⊢
        · exact ⟨rfl, hobs⟩
        · rename_i arr1 arr2
          rcases ha with ⟨hlen, hu, hrc, hdata⟩
          by_cases hlt : idx < arr1.len
          · have hlt2 : idx < arr2.len := hlen ▸ hlt
            simp only [hlt, hlt2, ↓reduceIte, Outcome.Eqv, State.Eqv]
            refine ⟨hreg, ?_, ?_⟩
            · rw [hrc, hobs, hdata idx hlt]
            · intro x
              by_cases hx : x = a
              · subst hx
                simp [Heap.set]; unfold FlatArr.EqOnBounds
                refine ⟨hlen, hu, hrc, ?_⟩
                intro i hi
                simp only [FlatArr.writeSlot] at hi ⊢
                by_cases hiidx : i = idx
                · simp [hiidx, hreg]
                · simp [hiidx, hdata i hi]
              · simp only [Heap.set, hx, ↓reduceIte]; exact hheap x
          · have hlt2 : ¬(idx < arr2.len) := hlen ▸ hlt
            simp only [hlt, hlt2, ↓reduceIte, Outcome.Eqv]
            exact ⟨by rw [hlen], hobs⟩
    | volatileStore a idx val =>
        simp only [evalStmt]
        have ha := hheap a
        cases e1 : s1.heap a <;> cases e2 : s2.heap a <;> simp [e1, e2] at ha ⊢
        · exact ⟨rfl, hobs⟩
        · rename_i arr1 arr2
          rcases ha with ⟨hlen, hu, hrc, hdata⟩
          by_cases hlt : idx < arr1.len
          · have hlt2 : idx < arr2.len := hlen ▸ hlt
            simp only [hlt, hlt2, ↓reduceIte, Outcome.Eqv, State.Eqv]
            refine ⟨hreg, by rw [hobs, hreg], ?_⟩
            intro x
            by_cases hx : x = a
            · subst hx
              simp [Heap.set]; unfold FlatArr.EqOnBounds
              refine ⟨hlen, hu, hrc, ?_⟩
              intro i hi
              simp only [FlatArr.writeSlot] at hi ⊢
              by_cases hiidx : i = idx
              · simp [hiidx, hreg]
              · simp [hiidx, hdata i hi]
            · simp only [Heap.set, hx, ↓reduceIte]; exact hheap x
          · have hlt2 : ¬(idx < arr2.len) := hlen ▸ hlt
            simp only [hlt, hlt2, ↓reduceIte, Outcome.Eqv]
            exact ⟨by rw [hlen], hobs⟩
    | load dst a idx =>
        simp only [evalStmt]
        have ha := hheap a
        cases e1 : s1.heap a <;> cases e2 : s2.heap a <;> simp [e1, e2] at ha ⊢
        · exact ⟨rfl, hobs⟩
        · rename_i arr1 arr2
          rcases ha with ⟨hlen, hu, hrc, hdata⟩
          by_cases hlt : idx < arr1.len
          · have hlt2 : idx < arr2.len := hlen ▸ hlt
            simp only [hlt, hlt2, ↓reduceIte]
            rw [hdata idx hlt]
            cases arr2.data idx with
            | none => exact ⟨rfl, hobs⟩
            | some v => exact ⟨by rw [hreg], hobs, hheap⟩
          · have hlt2 : ¬(idx < arr2.len) := hlen ▸ hlt
            simp only [hlt, hlt2, ↓reduceIte, Outcome.Eqv]
            exact ⟨by rw [hlen], hobs⟩
    | fillRange a lo hi f =>
        simp only [evalStmt]
        have ha := hheap a
        cases e1 : s1.heap a <;> cases e2 : s2.heap a <;> simp [e1, e2] at ha ⊢
        · exact ⟨rfl, hobs⟩
        · rename_i arr1 arr2
          rcases ha with ⟨hlen, hu, hrc, hdata⟩
          by_cases hle : hi ≤ arr1.len
          · have hle2 : hi ≤ arr2.len := hlen ▸ hle
            simp only [hle, hle2, ↓reduceIte, Outcome.Eqv, State.Eqv]
            refine ⟨hreg, hobs, ?_⟩
            intro x
            by_cases hx : x = a
            · subst hx
              simp [Heap.set]; unfold FlatArr.EqOnBounds
              refine ⟨hlen, hu, hrc, ?_⟩
              intro i hi'
              simp only [FlatArr.fillRangeData] at hi' ⊢
              by_cases hin : lo ≤ i ∧ i < hi
              · simp [hin]
              · simp [hin]; exact hdata i hi'
            · simp only [Heap.set, hx, ↓reduceIte]; exact hheap x
          · have hle2 : ¬(hi ≤ arr2.len) := hlen ▸ hle
            simp only [hle, hle2, ↓reduceIte, Outcome.Eqv]
            exact ⟨by rw [hlen], hobs⟩
    | fillZero a lo hi =>
        simp only [evalStmt]
        have ha := hheap a
        cases e1 : s1.heap a <;> cases e2 : s2.heap a <;> simp [e1, e2] at ha ⊢
        · exact ⟨rfl, hobs⟩
        · rename_i arr1 arr2
          rcases ha with ⟨hlen, hu, hrc, hdata⟩
          by_cases hle : hi ≤ arr1.len
          · have hle2 : hi ≤ arr2.len := hlen ▸ hle
            simp only [hle, hle2, ↓reduceIte, Outcome.Eqv, State.Eqv]
            refine ⟨hreg, hobs, ?_⟩
            intro x
            by_cases hx : x = a
            · subst hx
              simp [Heap.set]; unfold FlatArr.EqOnBounds
              refine ⟨hlen, hu, hrc, ?_⟩
              intro i hi'
              simp only [FlatArr.fillRangeData] at hi' ⊢
              by_cases hin : lo ≤ i ∧ i < hi
              · simp [hin]
              · simp [hin]; exact hdata i hi'
            · simp only [Heap.set, hx, ↓reduceIte]; exact hheap x
          · have hle2 : ¬(hi ≤ arr2.len) := hlen ▸ hle
            simp only [hle, hle2, ↓reduceIte, Outcome.Eqv]
            exact ⟨by rw [hlen], hobs⟩
    | strideFill a lo hi step f =>
        simp only [evalStmt]
        have ha := hheap a
        cases e1 : s1.heap a <;> cases e2 : s2.heap a <;> simp [e1, e2] at ha ⊢
        · exact ⟨rfl, hobs⟩
        · rename_i arr1 arr2
          rcases ha with ⟨hlen, hu, hrc, hdata⟩
          by_cases hle : hi ≤ arr1.len
          · have hle2 : hi ≤ arr2.len := hlen ▸ hle
            simp only [hle, hle2, ↓reduceIte, Outcome.Eqv, State.Eqv]
            refine ⟨hreg, hobs, ?_⟩
            intro x
            by_cases hx : x = a
            · subst hx
              simp [Heap.set]; unfold FlatArr.EqOnBounds
              refine ⟨hlen, hu, hrc, ?_⟩
              intro i hi'
              simp only [FlatArr.strideFillData] at hi' ⊢
              split
              · rfl
              · exact hdata i hi'
            · simp only [Heap.set, hx, ↓reduceIte]; exact hheap x
          · have hle2 : ¬(hi ≤ arr2.len) := hlen ▸ hle
            simp only [hle, hle2, ↓reduceIte, Outcome.Eqv]
            exact ⟨by rw [hlen], hobs⟩
    | assign dst e =>
        simp only [evalStmt, Outcome.Eqv, State.Eqv]
        exact ⟨by rw [hreg], hobs, hheap⟩
    | emit e =>
        simp only [evalStmt, Outcome.Eqv, State.Eqv]
        exact ⟨hreg, by rw [hobs, hreg], hheap⟩
    | aliasEscape a idx =>
        simp only [evalStmt]
        have ha := hheap a
        cases e1 : s1.heap a <;> cases e2 : s2.heap a <;> simp [e1, e2] at ha ⊢
        · exact ⟨rfl, hobs⟩
        · rename_i arr1 arr2
          rcases ha with ⟨hlen, hu, hrc, hdata⟩
          by_cases hlt : idx < arr1.len
          · have hlt2 : idx < arr2.len := hlen ▸ hlt
            simp only [hlt, hlt2, ↓reduceIte]
            rw [hdata idx hlt]
            cases arr2.data idx with
            | none => exact ⟨rfl, hobs⟩
            | some v =>
                refine ⟨hreg, by rw [hobs], ?_⟩
                intro x
                by_cases hx : x = a
                · subst hx
                  simp [Heap.set]; unfold FlatArr.EqOnBounds
                  exact ⟨hlen, rfl, hrc, hdata⟩
                · simp only [Heap.set, hx, ↓reduceIte]; exact hheap x
          · have hlt2 : ¬(idx < arr2.len) := hlen ▸ hlt
            simp only [hlt, hlt2, ↓reduceIte, Outcome.Eqv]
            exact ⟨by rw [hlen], hobs⟩
    | branch cond tB fB =>
        simp only [evalStmt, hreg]
        split
        · exact evalProg_congr tB ⟨hreg, hobs, hheap⟩
        · exact evalProg_congr fB ⟨hreg, hobs, hheap⟩

  theorem evalProg_congr (p : Prog) {s1 s2 : State} (h : State.Eqv s1 s2) :
      Outcome.Eqv (evalProg s1 p) (evalProg s2 p) := by
    cases p with
    | nil => exact h
    | cons s rest =>
        simp only [evalProg]
        have hs := evalStmt_congr s h
        cases e1 : evalStmt s1 s <;> cases e2 : evalStmt s2 s <;> simp [e1, e2, Outcome.Eqv] at hs ⊢
        · exact evalProg_congr rest hs
        · exact hs
end


/-! ============================================================================
    Part 3: Dead Flat-Array Overwrite Elimination (DSE)
    ============================================================================ -/

/- Decidable, fail-closed static analysis determining whether slot `(a, idx)` is
   guaranteed to be overwritten (or array `a` reallocated) before any read,
   escape, or RC-drop observation of `(a, idx)`, assuming `a` is live and
   `idx < len` with `elemRc = false`.
   - `some true`: definitely kills `(a, idx)` before any read/escape.
   - `some false`: transparent to `(a, idx)` (does not read, escape, or kill).
   - `none`: may read, escape, or depend on `(a, idx)` (fail-closed). -/
mutual
  def stmtSlotStatus (a : ArrId) (idx : Nat) : Stmt → Option Bool
    | .allocZero a' _ _ => if a' = a then some true else some false
    | .allocUninit a' _ _ => if a' = a then some true else some false
    | .allocGarbage a' _ _ _ => if a' = a then some true else some false
    | .store a' idx' _ =>
        if a' = a ∧ idx' = idx then some true else some false
    | .volatileStore a' idx' _ =>
        if a' = a ∧ idx' = idx then none else some false
    | .load _ a' idx' =>
        if a' = a ∧ idx' = idx then none else some false
    | .fillRange a' lo hi _ =>
        if a' = a ∧ lo ≤ idx ∧ idx < hi then some true else some false
    | .fillZero a' lo hi =>
        if a' = a ∧ lo ≤ idx ∧ idx < hi then some true else some false
    | .strideFill a' lo hi step _ =>
        if a' = a ∧ step > 0 ∧ lo ≤ idx ∧ idx < hi ∧ (idx - lo) % step = 0 then
          some true
        else
          some false
    | .assign _ _ => some false
    | .emit _ => some false
    | .aliasEscape a' idx' =>
        if a' = a ∧ idx' = idx then none else some false
    | .branch _ tB fB =>
        match progSlotStatus a idx tB, progSlotStatus a idx fB with
        | some true, some true => some true
        | some false, some false => some false
        | _, _ => none

  def progSlotStatus (a : ArrId) (idx : Nat) : Prog → Option Bool
    | [] => some false
    | s :: rest =>
        match stmtSlotStatus a idx s with
        | some true => some true
        | some false => progSlotStatus a idx rest
        | none => none
end

/-- `mustOverwriteBeforeRead a idx prog = true` iff `prog` is guaranteed to kill
    slot `(a, idx)` before any read or escape of `(a, idx)`. -/
def mustOverwriteBeforeRead (a : ArrId) (idx : Nat) (prog : Prog) : Bool :=
  progSlotStatus a idx prog == some true

/-- Adjacent same-index flat-array overwrite elimination (direct theorem).
    When `a` is live in `st`, `idx < arr.len`, and `arr.elemRc = false`,
    `store a idx v1 ; store a idx v2` is strictly equal to `store a idx v2`. -/
theorem adjacent_store_elim_sound (st : State) (a : ArrId) (idx : Nat)
    (v1 v2 : Expr) (arr : FlatArr)
    (harr : st.heap a = some arr)
    (hlt : idx < arr.len)
    (hscalar : arr.elemRc = false) :
    evalProg st [.store a idx v1, .store a idx v2] =
    evalProg st [.store a idx v2] := by
  have hlen' : (arr.writeSlot idx (evalExpr st.regs v1)).len = arr.len := rfl
  have hrc' : (arr.writeSlot idx (evalExpr st.regs v1)).elemRc = arr.elemRc := rfl
  simp only [evalProg, evalStmt, harr, hlt, ↓reduceIte, hscalar, Bool.false_eq_true,
    heap_set_get_eq, hlen', hrc', heap_set_overwrite, writeSlot_overwrite_same]

/-- Helper: updating slot `(a, idx)` of a scalar flat array creates a state
    satisfying `State.EqExceptSlot a idx`. -/
theorem store_eqExceptSlot (st : State) (a : ArrId) (idx : Nat) (val : Expr)
    (arr : FlatArr) (harr : st.heap a = some arr)
    (hlt : idx < arr.len) (hscalar : arr.elemRc = false) :
    ∃ st', evalStmt st (.store a idx val) = .ok st' ∧
           State.EqExceptSlot a idx st' st := by
  refine ⟨{ st with heap := st.heap.set a (arr.writeSlot idx (evalExpr st.regs val)) }, ?_, ?_⟩
  · simp [evalStmt, harr, hlt, hscalar]
  · refine ⟨rfl, rfl, ?_⟩
    intro x
    by_cases hx : x = a
    · subst hx
      simp only [heap_set_get_eq, harr]
      refine ⟨rfl, rfl, rfl, ?_⟩
      intro i _ hne
      simp [FlatArr.writeSlot, hne trivial]
    · simp only [Heap.set, hx, ↓reduceIte]
      cases st.heap x with
      | none => trivial
      | some ar => exact ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩

/-- Outcome agreement everywhere except possibly slot `(a, idx)`. -/
def Outcome.EqExceptSlot (a : ArrId) (idx : Nat) (o1 o2 : Outcome) : Prop :=
  match o1, o2 with
  | .ok s1, .ok s2 => State.EqExceptSlot a idx s1 s2
  | .trap r1 obs1, .trap r2 obs2 => r1 = r2 ∧ obs1 = obs2
  | _, _ => False

/-- Predicate ensuring array `a` (if present in `st`) has `elemRc = false`. -/
def ScalarAt (a : ArrId) (st : State) : Prop :=
  ∀ arr, st.heap a = some arr → arr.elemRc = false

private theorem eqOnBounds_after_writeSlot {arr1 arr2 : FlatArr} {idx : Nat} {v : Int}
    (hlen : arr1.len = arr2.len) (hu : arr1.unique = arr2.unique)
    (hrc : arr1.elemRc = arr2.elemRc)
    (hdata : ∀ i, i < arr1.len → i ≠ idx → arr1.data i = arr2.data i) :
    FlatArr.EqOnBounds (arr1.writeSlot idx v) (arr2.writeSlot idx v) := by
  refine ⟨hlen, hu, hrc, ?_⟩
  intro i hi
  simp only [FlatArr.writeSlot] at hi ⊢
  by_cases hiidx : i = idx
  · simp [hiidx]
  · simp [hiidx, hdata i hi hiidx]

private theorem eqOnBounds_after_fillRange {arr1 arr2 : FlatArr} {idx lo hi : Nat} {f : Nat → Int}
    (hlen : arr1.len = arr2.len) (hu : arr1.unique = arr2.unique)
    (hrc : arr1.elemRc = arr2.elemRc)
    (hdata : ∀ i, i < arr1.len → i ≠ idx → arr1.data i = arr2.data i)
    (hlo : lo ≤ idx) (hhi : idx < hi) :
    FlatArr.EqOnBounds (arr1.fillRangeData lo hi f) (arr2.fillRangeData lo hi f) := by
  refine ⟨hlen, hu, hrc, ?_⟩
  intro i hi'
  simp only [FlatArr.fillRangeData] at hi' ⊢
  by_cases hin : lo ≤ i ∧ i < hi
  · simp [hin]
  · have hne : i ≠ idx := fun heq => hin (heq ▸ ⟨hlo, hhi⟩)
    simp [hin]; exact hdata i hi' hne

private theorem eqOnBounds_after_strideFill {arr1 arr2 : FlatArr} {idx lo hi step : Nat}
    {f : Nat → Int}
    (hlen : arr1.len = arr2.len) (hu : arr1.unique = arr2.unique)
    (hrc : arr1.elemRc = arr2.elemRc)
    (hdata : ∀ i, i < arr1.len → i ≠ idx → arr1.data i = arr2.data i)
    (hstep : step > 0) (hlo : lo ≤ idx) (hhi : idx < hi) (hmod : (idx - lo) % step = 0) :
    FlatArr.EqOnBounds (arr1.strideFillData lo hi step f) (arr2.strideFillData lo hi step f) := by
  refine ⟨hlen, hu, hrc, ?_⟩
  intro i hi'
  simp only [FlatArr.strideFillData] at hi' ⊢
  by_cases hcond : step > 0 ∧ lo ≤ i ∧ i < hi ∧ (i - lo) % step = 0
  · simp [hcond]
  · have hne : i ≠ idx := fun heq => hcond (heq ▸ ⟨hstep, hlo, hhi, hmod⟩)
    simp [hcond]; exact hdata i hi' hne

private theorem state_eqv_of_eqExceptSlot_set_eqOnBounds {a : ArrId} {idx : Nat}
    {s1 s2 : State} {arr1 arr2 : FlatArr}
    (h : State.EqExceptSlot a idx s1 s2)
    (heq : FlatArr.EqOnBounds arr1 arr2) :
    State.Eqv { s1 with heap := s1.heap.set a arr1 } { s2 with heap := s2.heap.set a arr2 } := by
  rcases h with ⟨hreg, hobs, hheap⟩
  refine ⟨hreg, hobs, ?_⟩
  intro x
  by_cases hx : x = a
  · subst hx; simp [Heap.set]; exact heq
  · simp only [Heap.set, hx, ↓reduceIte]
    have hx' := hheap x
    cases e1 : s1.heap x <;> cases e2 : s2.heap x <;> simp [e1, e2] at hx' ⊢
    exact ⟨hx'.1, hx'.2.1, hx'.2.2.1, fun i hi => hx'.2.2.2 i hi (fun hxa => absurd hxa hx)⟩

/- Core simulation theorems for `stmtSlotStatus` and `progSlotStatus`. -/
mutual
  theorem stmtSlotStatus_kill_sound (a : ArrId) (idx : Nat) (s : Stmt)
      {s1 s2 : State} (heq : State.EqExceptSlot a idx s1 s2)
      (hscalar : ScalarAt a s1)
      (hstat : stmtSlotStatus a idx s = some true) :
      Outcome.Eqv (evalStmt s1 s) (evalStmt s2 s) := by
    rcases heq with ⟨hreg, hobs, hheap⟩
    cases s with
    | allocZero a' n elemRc =>
        simp only [stmtSlotStatus] at hstat
        split at hstat
        · rename_i ha'; subst a'
          exact state_eqv_of_eqExceptSlot_set_eqOnBounds ⟨hreg, hobs, hheap⟩
            (flatArr_eqOnBounds_refl _)
        · simp at hstat
    | allocUninit a' n elemRc =>
        simp only [stmtSlotStatus] at hstat
        split at hstat
        · rename_i ha'; subst a'
          exact state_eqv_of_eqExceptSlot_set_eqOnBounds ⟨hreg, hobs, hheap⟩
            (flatArr_eqOnBounds_refl _)
        · simp at hstat
    | allocGarbage a' n g elemRc =>
        simp only [stmtSlotStatus] at hstat
        split at hstat
        · rename_i ha'; subst a'
          exact state_eqv_of_eqExceptSlot_set_eqOnBounds ⟨hreg, hobs, hheap⟩
            (flatArr_eqOnBounds_refl _)
        · simp at hstat
    | store a' idx' val =>
        simp only [stmtSlotStatus] at hstat
        split at hstat
        · rename_i hcond
          rcases hcond with ⟨ha', hi'⟩
          subst a'; subst idx'
          simp only [evalStmt]
          have ha := hheap a
          cases e1 : s1.heap a <;> cases e2 : s2.heap a <;> simp [e1, e2, Outcome.Eqv] at ha ⊢
          · exact hobs
          · rename_i arr1 arr2
            rcases ha with ⟨hlen, hu, hrc, hdata⟩
            have hsc1 : arr1.elemRc = false := hscalar arr1 e1
            have hsc2 : arr2.elemRc = false := hrc ▸ hsc1
            by_cases hlt : idx < arr1.len
            · have hlt2 : idx < arr2.len := hlen ▸ hlt
              have hval : evalExpr s1.regs val = evalExpr s2.regs val := by rw [hreg]
              simp only [hlt, hlt2, ↓reduceIte, hsc1, hsc2, Bool.false_eq_true, hval]
              exact state_eqv_of_eqExceptSlot_set_eqOnBounds ⟨hreg, hobs, hheap⟩
                (eqOnBounds_after_writeSlot hlen hu hrc hdata)
            · have hlt2 : ¬(idx < arr2.len) := hlen ▸ hlt
              simp only [hlt, hlt2, ↓reduceIte]
              exact ⟨by rw [hlen], hobs⟩
        · simp at hstat
    | volatileStore a' idx' val =>
        simp only [stmtSlotStatus] at hstat
        split at hstat <;> simp at hstat
    | load dst a' idx' =>
        simp only [stmtSlotStatus] at hstat
        split at hstat <;> simp at hstat
    | fillRange a' lo hi f =>
        simp only [stmtSlotStatus] at hstat
        split at hstat
        · rename_i hcond
          rcases hcond with ⟨ha', hlo, hhi⟩
          subst a'
          simp only [evalStmt]
          have ha := hheap a
          cases e1 : s1.heap a <;> cases e2 : s2.heap a <;> simp [e1, e2, Outcome.Eqv] at ha ⊢
          · exact hobs
          · rename_i arr1 arr2
            rcases ha with ⟨hlen, hu, hrc, hdata⟩
            by_cases hle : hi ≤ arr1.len
            · have hle2 : hi ≤ arr2.len := hlen ▸ hle
              simp only [hle, hle2, ↓reduceIte]
              exact state_eqv_of_eqExceptSlot_set_eqOnBounds ⟨hreg, hobs, hheap⟩
                (eqOnBounds_after_fillRange hlen hu hrc
                  hdata hlo hhi)
            · have hle2 : ¬(hi ≤ arr2.len) := hlen ▸ hle
              simp only [hle, hle2, ↓reduceIte]
              exact ⟨by rw [hlen], hobs⟩
        · simp at hstat
    | fillZero a' lo hi =>
        simp only [stmtSlotStatus] at hstat
        split at hstat
        · rename_i hcond
          rcases hcond with ⟨ha', hlo, hhi⟩
          subst a'
          simp only [evalStmt]
          have ha := hheap a
          cases e1 : s1.heap a <;> cases e2 : s2.heap a <;> simp [e1, e2, Outcome.Eqv] at ha ⊢
          · exact hobs
          · rename_i arr1 arr2
            rcases ha with ⟨hlen, hu, hrc, hdata⟩
            by_cases hle : hi ≤ arr1.len
            · have hle2 : hi ≤ arr2.len := hlen ▸ hle
              simp only [hle, hle2, ↓reduceIte]
              exact state_eqv_of_eqExceptSlot_set_eqOnBounds ⟨hreg, hobs, hheap⟩
                (eqOnBounds_after_fillRange hlen hu hrc
                  hdata hlo hhi)
            · have hle2 : ¬(hi ≤ arr2.len) := hlen ▸ hle
              simp only [hle, hle2, ↓reduceIte]
              exact ⟨by rw [hlen], hobs⟩
        · simp at hstat
    | strideFill a' lo hi step f =>
        simp only [stmtSlotStatus] at hstat
        split at hstat
        · rename_i hcond
          rcases hcond with ⟨ha', hstep, hlo, hhi, hmod⟩
          subst a'
          simp only [evalStmt]
          have ha := hheap a
          cases e1 : s1.heap a <;> cases e2 : s2.heap a <;> simp [e1, e2, Outcome.Eqv] at ha ⊢
          · exact hobs
          · rename_i arr1 arr2
            rcases ha with ⟨hlen, hu, hrc, hdata⟩
            by_cases hle : hi ≤ arr1.len
            · have hle2 : hi ≤ arr2.len := hlen ▸ hle
              simp only [hle, hle2, ↓reduceIte]
              exact state_eqv_of_eqExceptSlot_set_eqOnBounds ⟨hreg, hobs, hheap⟩
                (eqOnBounds_after_strideFill hlen hu hrc
                  hdata hstep hlo hhi hmod)
            · have hle2 : ¬(hi ≤ arr2.len) := hlen ▸ hle
              simp only [hle, hle2, ↓reduceIte]
              exact ⟨by rw [hlen], hobs⟩
        · simp at hstat
    | assign _ _ => simp [stmtSlotStatus] at hstat
    | emit _ => simp [stmtSlotStatus] at hstat
    | aliasEscape a' idx' =>
        simp only [stmtSlotStatus] at hstat
        split at hstat <;> simp at hstat
    | branch cond tB fB =>
        simp only [stmtSlotStatus] at hstat
        cases ht : progSlotStatus a idx tB <;> cases hf : progSlotStatus a idx fB <;>
          simp [ht, hf] at hstat
        rename_i bt bf
        cases bt <;> cases bf <;> simp at hstat
        simp only [evalStmt, hreg]
        split
        · exact progSlotStatus_kill_sound a idx tB ⟨hreg, hobs, hheap⟩ hscalar ht
        · exact progSlotStatus_kill_sound a idx fB ⟨hreg, hobs, hheap⟩ hscalar hf

  theorem stmtSlotStatus_transp_sound (a : ArrId) (idx : Nat) (s : Stmt)
      {s1 s2 : State} (heq : State.EqExceptSlot a idx s1 s2)
      (hscalar : ScalarAt a s1)
      (hstat : stmtSlotStatus a idx s = some false) :
      Outcome.EqExceptSlot a idx (evalStmt s1 s) (evalStmt s2 s) ∧
      (∀ s1', evalStmt s1 s = .ok s1' → ScalarAt a s1') := by
    rcases heq with ⟨hreg, hobs, hheap⟩
    cases s with
    | allocZero a' n elemRc =>
        simp only [stmtSlotStatus] at hstat
        split at hstat
        · simp at hstat
        · rename_i hnea
          simp only [evalStmt, Outcome.EqExceptSlot, State.EqExceptSlot]
          refine ⟨⟨hreg, hobs, ?_⟩, ?_⟩
          · intro x
            by_cases hx : x = a'
            · subst hx; simp [Heap.set]
            · simp only [Heap.set, hx, ↓reduceIte]; exact hheap x
          · intro s1' hs1' arr harr
            injection hs1' with hs1'; subst hs1'
            simp only [heap_set_get_ne _ _ _ _ (Ne.symm hnea)] at harr
            exact hscalar arr harr
    | allocUninit a' n elemRc =>
        simp only [stmtSlotStatus] at hstat
        split at hstat
        · simp at hstat
        · rename_i hnea
          simp only [evalStmt, Outcome.EqExceptSlot, State.EqExceptSlot]
          refine ⟨⟨hreg, hobs, ?_⟩, ?_⟩
          · intro x
            by_cases hx : x = a'
            · subst hx; simp [Heap.set]
            · simp only [Heap.set, hx, ↓reduceIte]; exact hheap x
          · intro s1' hs1' arr harr
            injection hs1' with hs1'; subst hs1'
            simp only [heap_set_get_ne _ _ _ _ (Ne.symm hnea)] at harr
            exact hscalar arr harr
    | allocGarbage a' n g elemRc =>
        simp only [stmtSlotStatus] at hstat
        split at hstat
        · simp at hstat
        · rename_i hnea
          simp only [evalStmt, Outcome.EqExceptSlot, State.EqExceptSlot]
          refine ⟨⟨hreg, hobs, ?_⟩, ?_⟩
          · intro x
            by_cases hx : x = a'
            · subst hx; simp [Heap.set]
            · simp only [Heap.set, hx, ↓reduceIte]; exact hheap x
          · intro s1' hs1' arr harr
            injection hs1' with hs1'; subst hs1'
            simp only [heap_set_get_ne _ _ _ _ (Ne.symm hnea)] at harr
            exact hscalar arr harr
    | store a' idx' val =>
        simp only [stmtSlotStatus] at hstat
        split at hstat
        · simp at hstat
        · rename_i hne
          have hdisj : a' = a → idx' ≠ idx := fun ha' hi' => hne ⟨ha', hi'⟩
          simp only [evalStmt]
          have ha' := hheap a'
          cases e1 : s1.heap a' <;> cases e2 : s2.heap a' <;> simp [e1, e2, Outcome.EqExceptSlot] at ha' ⊢
          · exact hobs
          · rename_i arr1 arr2
            rcases ha' with ⟨hlen, hu, hrc, hdata⟩
            by_cases hlt : idx' < arr1.len
            · have hlt2 : idx' < arr2.len := hlen ▸ hlt
              simp only [hlt, hlt2, ↓reduceIte, State.EqExceptSlot]
              refine ⟨⟨hreg, ?_, ?_⟩, ?_⟩
              · rw [hrc, hobs, hdata idx' hlt hdisj]
              · intro x
                by_cases hx : x = a'
                · subst hx
                  simp [Heap.set]
                  refine ⟨hlen, hu, hrc, ?_⟩
                  intro i hi hne'
                  simp only [FlatArr.writeSlot] at hi ⊢
                  by_cases hii' : i = idx'
                  · simp [hii', hreg]
                  · simp [hii', hdata i hi hne']
                · simp only [Heap.set, hx, ↓reduceIte]; exact hheap x
              · intro s1' hs1' arr harr
                injection hs1' with hs1'; subst hs1'
                by_cases hxa : a = a'
                · subst hxa
                  simp only [heap_set_get_eq] at harr; injection harr with harr; subst harr
                  exact hscalar arr1 e1
                · simp only [heap_set_get_ne _ _ _ _ hxa] at harr
                  exact hscalar arr harr
            · have hlt2 : ¬(idx' < arr2.len) := hlen ▸ hlt
              simp only [hlt, hlt2, ↓reduceIte]
              exact ⟨⟨by rw [hlen], hobs⟩, fun _ h => by cases h⟩
    | volatileStore a' idx' val =>
        simp only [stmtSlotStatus] at hstat
        split at hstat
        · simp at hstat
        · simp only [evalStmt]
          have ha' := hheap a'
          cases e1 : s1.heap a' <;> cases e2 : s2.heap a' <;> simp [e1, e2, Outcome.EqExceptSlot] at ha' ⊢
          · exact hobs
          · rename_i arr1 arr2
            rcases ha' with ⟨hlen, hu, hrc, hdata⟩
            by_cases hlt : idx' < arr1.len
            · have hlt2 : idx' < arr2.len := hlen ▸ hlt
              simp only [hlt, hlt2, ↓reduceIte, State.EqExceptSlot]
              refine ⟨⟨hreg, by rw [hobs, hreg], ?_⟩, ?_⟩
              · intro x
                by_cases hx : x = a'
                · subst hx
                  simp [Heap.set]
                  refine ⟨hlen, hu, hrc, ?_⟩
                  intro i hi hne'
                  simp only [FlatArr.writeSlot] at hi ⊢
                  by_cases hii' : i = idx'
                  · simp [hii', hreg]
                  · simp [hii', hdata i hi hne']
                · simp only [Heap.set, hx, ↓reduceIte]; exact hheap x
              · intro s1' hs1' arr harr
                injection hs1' with hs1'; subst hs1'
                by_cases hxa : a = a'
                · subst hxa
                  simp only [heap_set_get_eq] at harr; injection harr with harr; subst harr
                  exact hscalar arr1 e1
                · simp only [heap_set_get_ne _ _ _ _ hxa] at harr
                  exact hscalar arr harr
            · have hlt2 : ¬(idx' < arr2.len) := hlen ▸ hlt
              simp only [hlt, hlt2, ↓reduceIte]
              exact ⟨⟨by rw [hlen], hobs⟩, fun _ h => by cases h⟩
    | load dst a' idx' =>
        simp only [stmtSlotStatus] at hstat
        split at hstat
        · simp at hstat
        · rename_i hne
          have hdisj : a' = a → idx' ≠ idx := fun ha' hi' => hne ⟨ha', hi'⟩
          simp only [evalStmt]
          have ha' := hheap a'
          cases e1 : s1.heap a' <;> cases e2 : s2.heap a' <;> simp [e1, e2, Outcome.EqExceptSlot] at ha' ⊢
          · exact hobs
          · rename_i arr1 arr2
            rcases ha' with ⟨hlen, hu, hrc, hdata⟩
            by_cases hlt : idx' < arr1.len
            · have hlt2 : idx' < arr2.len := hlen ▸ hlt
              simp only [hlt, hlt2, ↓reduceIte]
              rw [hdata idx' hlt hdisj]
              cases arr2.data idx' with
              | none => exact ⟨⟨rfl, hobs⟩, fun _ h => by cases h⟩
              | some v =>
                  refine ⟨⟨by rw [hreg], hobs, hheap⟩, ?_⟩
                  intro s1' hs1'; injection hs1' with hs1'; subst hs1'
                  exact hscalar
            · have hlt2 : ¬(idx' < arr2.len) := hlen ▸ hlt
              simp only [hlt, hlt2, ↓reduceIte]
              exact ⟨⟨by rw [hlen], hobs⟩, fun _ h => by cases h⟩
    | fillRange a' lo hi f =>
        simp only [stmtSlotStatus] at hstat
        split at hstat
        · simp at hstat
        · simp only [evalStmt]
          have ha' := hheap a'
          cases e1 : s1.heap a' <;> cases e2 : s2.heap a' <;> simp [e1, e2, Outcome.EqExceptSlot] at ha' ⊢
          · exact hobs
          · rename_i arr1 arr2
            rcases ha' with ⟨hlen, hu, hrc, hdata⟩
            by_cases hle : hi ≤ arr1.len
            · have hle2 : hi ≤ arr2.len := hlen ▸ hle
              simp only [hle, hle2, ↓reduceIte, State.EqExceptSlot]
              refine ⟨⟨hreg, hobs, ?_⟩, ?_⟩
              · intro x
                by_cases hx : x = a'
                · subst hx
                  simp [Heap.set]
                  refine ⟨hlen, hu, hrc, ?_⟩
                  intro i hi' hne'
                  simp only [FlatArr.fillRangeData] at hi' ⊢
                  by_cases hin : lo ≤ i ∧ i < hi
                  · simp [hin]
                  · simp [hin]; exact hdata i hi' hne'
                · simp only [Heap.set, hx, ↓reduceIte]; exact hheap x
              · intro s1' hs1' arr harr
                injection hs1' with hs1'; subst hs1'
                by_cases hxa : a = a'
                · subst hxa
                  simp only [heap_set_get_eq] at harr; injection harr with harr; subst harr
                  exact hscalar arr1 e1
                · simp only [heap_set_get_ne _ _ _ _ hxa] at harr
                  exact hscalar arr harr
            · have hle2 : ¬(hi ≤ arr2.len) := hlen ▸ hle
              simp only [hle, hle2, ↓reduceIte]
              exact ⟨⟨by rw [hlen], hobs⟩, fun _ h => by cases h⟩
    | fillZero a' lo hi =>
        simp only [stmtSlotStatus] at hstat
        split at hstat
        · simp at hstat
        · simp only [evalStmt]
          have ha' := hheap a'
          cases e1 : s1.heap a' <;> cases e2 : s2.heap a' <;> simp [e1, e2, Outcome.EqExceptSlot] at ha' ⊢
          · exact hobs
          · rename_i arr1 arr2
            rcases ha' with ⟨hlen, hu, hrc, hdata⟩
            by_cases hle : hi ≤ arr1.len
            · have hle2 : hi ≤ arr2.len := hlen ▸ hle
              simp only [hle, hle2, ↓reduceIte, State.EqExceptSlot]
              refine ⟨⟨hreg, hobs, ?_⟩, ?_⟩
              · intro x
                by_cases hx : x = a'
                · subst hx
                  simp [Heap.set]
                  refine ⟨hlen, hu, hrc, ?_⟩
                  intro i hi' hne'
                  simp only [FlatArr.fillRangeData] at hi' ⊢
                  by_cases hin : lo ≤ i ∧ i < hi
                  · simp [hin]
                  · simp [hin]; exact hdata i hi' hne'
                · simp only [Heap.set, hx, ↓reduceIte]; exact hheap x
              · intro s1' hs1' arr harr
                injection hs1' with hs1'; subst hs1'
                by_cases hxa : a = a'
                · subst hxa
                  simp only [heap_set_get_eq] at harr; injection harr with harr; subst harr
                  exact hscalar arr1 e1
                · simp only [heap_set_get_ne _ _ _ _ hxa] at harr
                  exact hscalar arr harr
            · have hle2 : ¬(hi ≤ arr2.len) := hlen ▸ hle
              simp only [hle, hle2, ↓reduceIte]
              exact ⟨⟨by rw [hlen], hobs⟩, fun _ h => by cases h⟩
    | strideFill a' lo hi step f =>
        simp only [stmtSlotStatus] at hstat
        split at hstat
        · simp at hstat
        · simp only [evalStmt]
          have ha' := hheap a'
          cases e1 : s1.heap a' <;> cases e2 : s2.heap a' <;> simp [e1, e2, Outcome.EqExceptSlot] at ha' ⊢
          · exact hobs
          · rename_i arr1 arr2
            rcases ha' with ⟨hlen, hu, hrc, hdata⟩
            by_cases hle : hi ≤ arr1.len
            · have hle2 : hi ≤ arr2.len := hlen ▸ hle
              simp only [hle, hle2, ↓reduceIte, State.EqExceptSlot]
              refine ⟨⟨hreg, hobs, ?_⟩, ?_⟩
              · intro x
                by_cases hx : x = a'
                · subst hx
                  simp [Heap.set]
                  refine ⟨hlen, hu, hrc, ?_⟩
                  intro i hi' hne'
                  simp only [FlatArr.strideFillData] at hi' ⊢
                  split
                  · rfl
                  · exact hdata i hi' hne'
                · simp only [Heap.set, hx, ↓reduceIte]; exact hheap x
              · intro s1' hs1' arr harr
                injection hs1' with hs1'; subst hs1'
                by_cases hxa : a = a'
                · subst hxa
                  simp only [heap_set_get_eq] at harr; injection harr with harr; subst harr
                  exact hscalar arr1 e1
                · simp only [heap_set_get_ne _ _ _ _ hxa] at harr
                  exact hscalar arr harr
            · have hle2 : ¬(hi ≤ arr2.len) := hlen ▸ hle
              simp only [hle, hle2, ↓reduceIte]
              exact ⟨⟨by rw [hlen], hobs⟩, fun _ h => by cases h⟩
    | assign dst e =>
        simp only [evalStmt, Outcome.EqExceptSlot, State.EqExceptSlot]
        refine ⟨⟨by rw [hreg], hobs, hheap⟩, ?_⟩
        intro s1' hs1'; injection hs1' with hs1'; subst hs1'
        exact hscalar
    | emit e =>
        simp only [evalStmt, Outcome.EqExceptSlot, State.EqExceptSlot]
        refine ⟨⟨hreg, by rw [hobs, hreg], hheap⟩, ?_⟩
        intro s1' hs1'; injection hs1' with hs1'; subst hs1'
        exact hscalar
    | aliasEscape a' idx' =>
        simp only [stmtSlotStatus] at hstat
        split at hstat
        · simp at hstat
        · rename_i hne
          have hdisj : a' = a → idx' ≠ idx := fun ha' hi' => hne ⟨ha', hi'⟩
          simp only [evalStmt]
          have ha' := hheap a'
          cases e1 : s1.heap a' <;> cases e2 : s2.heap a' <;> simp [e1, e2, Outcome.EqExceptSlot] at ha' ⊢
          · exact hobs
          · rename_i arr1 arr2
            rcases ha' with ⟨hlen, hu, hrc, hdata⟩
            by_cases hlt : idx' < arr1.len
            · have hlt2 : idx' < arr2.len := hlen ▸ hlt
              simp only [hlt, hlt2, ↓reduceIte]
              rw [hdata idx' hlt hdisj]
              cases arr2.data idx' with
              | none => exact ⟨⟨rfl, hobs⟩, fun _ h => by cases h⟩
              | some v =>
                  refine ⟨⟨hreg, by rw [hobs], ?_⟩, ?_⟩
                  · intro x
                    by_cases hx : x = a'
                    · subst hx
                      simp [Heap.set]
                      exact ⟨hlen, hrc, hdata⟩
                    · simp only [Heap.set, hx, ↓reduceIte]; exact hheap x
                  · intro s1' hs1' arr harr
                    injection hs1' with hs1'; subst hs1'
                    by_cases hxa : a = a'
                    · subst hxa
                      simp only [heap_set_get_eq] at harr; injection harr with harr; subst harr
                      exact hscalar arr1 e1
                    · simp only [heap_set_get_ne _ _ _ _ hxa] at harr
                      exact hscalar arr harr
            · have hlt2 : ¬(idx' < arr2.len) := hlen ▸ hlt
              simp only [hlt, hlt2, ↓reduceIte]
              exact ⟨⟨by rw [hlen], hobs⟩, fun _ h => by cases h⟩
    | branch cond tB fB =>
        simp only [stmtSlotStatus] at hstat
        cases ht : progSlotStatus a idx tB <;> cases hf : progSlotStatus a idx fB <;>
          simp [ht, hf] at hstat
        rename_i bt bf
        cases bt <;> cases bf <;> simp at hstat
        simp only [evalStmt, hreg]
        split
        · exact progSlotStatus_transp_sound a idx tB ⟨hreg, hobs, hheap⟩ hscalar ht
        · exact progSlotStatus_transp_sound a idx fB ⟨hreg, hobs, hheap⟩ hscalar hf

  theorem progSlotStatus_kill_sound (a : ArrId) (idx : Nat) (p : Prog)
      {s1 s2 : State} (heq : State.EqExceptSlot a idx s1 s2)
      (hscalar : ScalarAt a s1)
      (hstat : progSlotStatus a idx p = some true) :
      Outcome.Eqv (evalProg s1 p) (evalProg s2 p) := by
    cases p with
    | nil => simp [progSlotStatus] at hstat
    | cons s rest =>
        simp only [progSlotStatus] at hstat
        cases hs : stmtSlotStatus a idx s with
        | none => simp [hs] at hstat
        | some b =>
            cases b with
            | true =>
                simp only [evalProg]
                have hkill := stmtSlotStatus_kill_sound a idx s heq hscalar hs
                cases e1 : evalStmt s1 s <;> cases e2 : evalStmt s2 s <;> simp [e1, e2, Outcome.Eqv] at hkill ⊢
                · exact evalProg_congr rest hkill
                · exact hkill
            | false =>
                simp only [hs] at hstat
                simp only [evalProg]
                have ⟨htr, hsc⟩ := stmtSlotStatus_transp_sound a idx s heq hscalar hs
                cases e1 : evalStmt s1 s <;> cases e2 : evalStmt s2 s <;> simp [e1, e2, Outcome.EqExceptSlot] at htr ⊢
                · exact progSlotStatus_kill_sound a idx rest htr (hsc _ e1) hstat
                · exact htr

  theorem progSlotStatus_transp_sound (a : ArrId) (idx : Nat) (p : Prog)
      {s1 s2 : State} (heq : State.EqExceptSlot a idx s1 s2)
      (hscalar : ScalarAt a s1)
      (hstat : progSlotStatus a idx p = some false) :
      Outcome.EqExceptSlot a idx (evalProg s1 p) (evalProg s2 p) ∧
      (∀ s1', evalProg s1 p = .ok s1' → ScalarAt a s1') := by
    cases p with
    | nil =>
        refine ⟨heq, ?_⟩
        intro s1' hs1'; injection hs1' with hs1'; subst hs1'
        exact hscalar
    | cons s rest =>
        simp only [progSlotStatus] at hstat
        cases hs : stmtSlotStatus a idx s with
        | none => simp [hs] at hstat
        | some b =>
            cases b with
            | true => simp [hs] at hstat
            | false =>
                simp only [hs] at hstat
                simp only [evalProg]
                have ⟨htr, hsc⟩ := stmtSlotStatus_transp_sound a idx s heq hscalar hs
                cases e1 : evalStmt s1 s <;> cases e2 : evalStmt s2 s <;> simp [e1, e2, Outcome.EqExceptSlot] at htr ⊢
                · exact progSlotStatus_transp_sound a idx rest htr (hsc _ e1) hstat
                · exact htr
end

/-- **Main Theorem 1 (Dead Flat-Array Store Elimination Soundness)**:
    If `a` is live in `st` with `idx < arr.len` and `arr.elemRc = false`, and
    `mustOverwriteBeforeRead a idx rest = true`, then eliminating `store a idx val`
    preserves exact observational, register, heap, and trap equivalence. -/
theorem dead_store_elim_sound (st : State) (a : ArrId) (idx : Nat) (val : Expr)
    (rest : Prog) (arr : FlatArr)
    (harr : st.heap a = some arr)
    (hlt : idx < arr.len)
    (hscalar : arr.elemRc = false)
    (hkill : mustOverwriteBeforeRead a idx rest = true) :
    Outcome.Eqv (evalProg st (.store a idx val :: rest)) (evalProg st rest) := by
  have hstat : progSlotStatus a idx rest = some true := eq_of_beq hkill
  obtain ⟨st', heval, heq⟩ := store_eqExceptSlot st a idx val arr harr hlt hscalar
  simp only [evalProg, heval]
  have hsc' : ScalarAt a st' := by
    intro arr' harr'
    have hx := heq.2.2 a
    rw [harr', harr] at hx
    exact hx.2.2.1.trans hscalar
  exact progSlotStatus_kill_sound a idx rest heq hsc' hstat

/-- Static environment tracking known scalar flat-array lengths (`ArrId → Option Nat`)
    so the executable DSE pass can verify in-bounds and scalar eligibility fail-closed. -/
abbrev ArrLenEnv := ArrId → Option Nat

def ArrLenEnv.empty : ArrLenEnv := fun _ => none

def ArrLenEnv.set (env : ArrLenEnv) (a : ArrId) (v : Option Nat) : ArrLenEnv :=
  fun x => if x = a then v else env x

/-- Environment soundness invariant: whenever `env a = some n`, the heap has a
    live scalar (`elemRc = false`) flat array at `a` of length `n`. -/
def EnvSound (env : ArrLenEnv) (st : State) : Prop :=
  ∀ a n, env a = some n → ∃ arr, st.heap a = some arr ∧ arr.len = n ∧ arr.elemRc = false

/-- Update `ArrLenEnv` after a statement (conservative on branches). -/
def updateEnvStmt (env : ArrLenEnv) : Stmt → ArrLenEnv
  | .allocZero a n false => env.set a (some n)
  | .allocZero a _ true => env.set a none
  | .allocUninit a n false => env.set a (some n)
  | .allocUninit a _ true => env.set a none
  | .allocGarbage a n _ false => env.set a (some n)
  | .allocGarbage a _ _ true => env.set a none
  | .branch _ _ _ => ArrLenEnv.empty
  | _ => env

theorem updateEnvStmt_sound (env : ArrLenEnv) (s : Stmt) {st st' : State}
    (henv : EnvSound env st) (heval : evalStmt st s = .ok st') :
    EnvSound (updateEnvStmt env s) st' := by
  cases s with
  | allocZero a n elemRc =>
      simp only [evalStmt] at heval; injection heval with heval; subst heval
      cases elemRc with
      | false =>
          intro x m hx
          by_cases hxa : x = a
          · subst hxa
            simp only [updateEnvStmt, ArrLenEnv.set, ↓reduceIte] at hx
            injection hx with hx; subst hx
            exact ⟨FlatArr.mkZero n false, heap_set_get_eq _ _ _, rfl, rfl⟩
          · simp only [updateEnvStmt, ArrLenEnv.set, hxa, ↓reduceIte] at hx
            obtain ⟨arr, ha, hl, hsc⟩ := henv x m hx
            exact ⟨arr, by simp only [heap_set_get_ne _ _ _ _ hxa]; exact ha, hl, hsc⟩
      | true =>
          intro x m hx
          by_cases hxa : x = a
          · subst hxa; simp [updateEnvStmt, ArrLenEnv.set] at hx
          · simp only [updateEnvStmt, ArrLenEnv.set, hxa, ↓reduceIte] at hx
            obtain ⟨arr, ha, hl, hsc⟩ := henv x m hx
            exact ⟨arr, by simp only [heap_set_get_ne _ _ _ _ hxa]; exact ha, hl, hsc⟩
  | allocUninit a n elemRc =>
      simp only [evalStmt] at heval; injection heval with heval; subst heval
      cases elemRc with
      | false =>
          intro x m hx
          by_cases hxa : x = a
          · subst hxa
            simp only [updateEnvStmt, ArrLenEnv.set, ↓reduceIte] at hx
            injection hx with hx; subst hx
            exact ⟨FlatArr.mkUninit n false, heap_set_get_eq _ _ _, rfl, rfl⟩
          · simp only [updateEnvStmt, ArrLenEnv.set, hxa, ↓reduceIte] at hx
            obtain ⟨arr, ha, hl, hsc⟩ := henv x m hx
            exact ⟨arr, by simp only [heap_set_get_ne _ _ _ _ hxa]; exact ha, hl, hsc⟩
      | true =>
          intro x m hx
          by_cases hxa : x = a
          · subst hxa; simp [updateEnvStmt, ArrLenEnv.set] at hx
          · simp only [updateEnvStmt, ArrLenEnv.set, hxa, ↓reduceIte] at hx
            obtain ⟨arr, ha, hl, hsc⟩ := henv x m hx
            exact ⟨arr, by simp only [heap_set_get_ne _ _ _ _ hxa]; exact ha, hl, hsc⟩
  | allocGarbage a n g elemRc =>
      simp only [evalStmt] at heval; injection heval with heval; subst heval
      cases elemRc with
      | false =>
          intro x m hx
          by_cases hxa : x = a
          · subst hxa
            simp only [updateEnvStmt, ArrLenEnv.set, ↓reduceIte] at hx
            injection hx with hx; subst hx
            exact ⟨FlatArr.mkGarbage n g false, heap_set_get_eq _ _ _, rfl, rfl⟩
          · simp only [updateEnvStmt, ArrLenEnv.set, hxa, ↓reduceIte] at hx
            obtain ⟨arr, ha, hl, hsc⟩ := henv x m hx
            exact ⟨arr, by simp only [heap_set_get_ne _ _ _ _ hxa]; exact ha, hl, hsc⟩
      | true =>
          intro x m hx
          by_cases hxa : x = a
          · subst hxa; simp [updateEnvStmt, ArrLenEnv.set] at hx
          · simp only [updateEnvStmt, ArrLenEnv.set, hxa, ↓reduceIte] at hx
            obtain ⟨arr, ha, hl, hsc⟩ := henv x m hx
            exact ⟨arr, by simp only [heap_set_get_ne _ _ _ _ hxa]; exact ha, hl, hsc⟩
  | store a idx val =>
      simp only [evalStmt] at heval
      cases ha : st.heap a with
      | none => simp [ha] at heval
      | some arr =>
          simp only [ha] at heval
          split at heval
          · injection heval with heval; subst heval
            intro x m hx
            obtain ⟨ar, hax, hl, hsc⟩ := henv x m hx
            by_cases hxa : x = a
            · subst hxa
              rw [ha] at hax; injection hax with hax; subst hax
              exact ⟨arr.writeSlot idx (evalExpr st.regs val), heap_set_get_eq _ _ _, hl, hsc⟩
            · exact ⟨ar, by simp only [heap_set_get_ne _ _ _ _ hxa]; exact hax, hl, hsc⟩
          · simp at heval
  | volatileStore a idx val =>
      simp only [evalStmt] at heval
      cases ha : st.heap a with
      | none => simp [ha] at heval
      | some arr =>
          simp only [ha] at heval
          split at heval
          · injection heval with heval; subst heval
            intro x m hx
            obtain ⟨ar, hax, hl, hsc⟩ := henv x m hx
            by_cases hxa : x = a
            · subst hxa
              rw [ha] at hax; injection hax with hax; subst hax
              exact ⟨arr.writeSlot idx (evalExpr st.regs val), heap_set_get_eq _ _ _, hl, hsc⟩
            · exact ⟨ar, by simp only [heap_set_get_ne _ _ _ _ hxa]; exact hax, hl, hsc⟩
          · simp at heval
  | load dst a idx =>
      simp only [evalStmt] at heval
      cases ha : st.heap a with
      | none => simp [ha] at heval
      | some arr =>
          simp only [ha] at heval
          split at heval
          · cases hd : arr.data idx with
            | none => simp [hd] at heval
            | some v =>
                simp only [hd] at heval; injection heval with heval; subst heval
                exact henv
          · simp at heval
  | fillRange a lo hi f =>
      simp only [evalStmt] at heval
      cases ha : st.heap a with
      | none => simp [ha] at heval
      | some arr =>
          simp only [ha] at heval
          split at heval
          · injection heval with heval; subst heval
            intro x m hx
            obtain ⟨ar, hax, hl, hsc⟩ := henv x m hx
            by_cases hxa : x = a
            · subst hxa
              rw [ha] at hax; injection hax with hax; subst hax
              exact ⟨arr.fillRangeData lo hi f, heap_set_get_eq _ _ _, hl, hsc⟩
            · exact ⟨ar, by simp only [heap_set_get_ne _ _ _ _ hxa]; exact hax, hl, hsc⟩
          · simp at heval
  | fillZero a lo hi =>
      simp only [evalStmt] at heval
      cases ha : st.heap a with
      | none => simp [ha] at heval
      | some arr =>
          simp only [ha] at heval
          split at heval
          · injection heval with heval; subst heval
            intro x m hx
            obtain ⟨ar, hax, hl, hsc⟩ := henv x m hx
            by_cases hxa : x = a
            · subst hxa
              rw [ha] at hax; injection hax with hax; subst hax
              exact ⟨arr.fillRangeData lo hi (fun _ => 0), heap_set_get_eq _ _ _, hl, hsc⟩
            · exact ⟨ar, by simp only [heap_set_get_ne _ _ _ _ hxa]; exact hax, hl, hsc⟩
          · simp at heval
  | strideFill a lo hi step f =>
      simp only [evalStmt] at heval
      cases ha : st.heap a with
      | none => simp [ha] at heval
      | some arr =>
          simp only [ha] at heval
          split at heval
          · injection heval with heval; subst heval
            intro x m hx
            obtain ⟨ar, hax, hl, hsc⟩ := henv x m hx
            by_cases hxa : x = a
            · subst hxa
              rw [ha] at hax; injection hax with hax; subst hax
              exact ⟨arr.strideFillData lo hi step f, heap_set_get_eq _ _ _, hl, hsc⟩
            · exact ⟨ar, by simp only [heap_set_get_ne _ _ _ _ hxa]; exact hax, hl, hsc⟩
          · simp at heval
  | assign _ _ =>
      simp only [evalStmt] at heval; injection heval with heval; subst heval
      exact henv
  | emit _ =>
      simp only [evalStmt] at heval; injection heval with heval; subst heval
      exact henv
  | aliasEscape a idx =>
      simp only [evalStmt] at heval
      cases ha : st.heap a with
      | none => simp [ha] at heval
      | some arr =>
          simp only [ha] at heval
          split at heval
          · cases hd : arr.data idx with
            | none => simp [hd] at heval
            | some v =>
                simp only [hd] at heval; injection heval with heval; subst heval
                intro x m hx
                obtain ⟨ar, hax, hl, hsc⟩ := henv x m hx
                by_cases hxa : x = a
                · subst hxa
                  rw [ha] at hax; injection hax with hax; subst hax
                  exact ⟨{ arr with unique := false }, heap_set_get_eq _ _ _, hl, hsc⟩
                · exact ⟨ar, by simp only [heap_set_get_ne _ _ _ _ hxa]; exact hax, hl, hsc⟩
          · simp at heval
  | branch _ _ _ =>
      intro x m hx
      simp [updateEnvStmt, ArrLenEnv.empty] at hx

/-- Executable Dead Flat-Array Store Elimination pass (`dsePass`). -/
def dsePassAux (env : ArrLenEnv) : Prog → Prog
  | [] => []
  | s :: rest =>
      match s with
      | .store a idx _ =>
          match env a with
          | some n =>
              if idx < n && mustOverwriteBeforeRead a idx rest then
                dsePassAux env rest
              else
                s :: dsePassAux env rest
          | none =>
              s :: dsePassAux env rest
      | _ =>
          s :: dsePassAux (updateEnvStmt env s) rest

def dsePass (p : Prog) : Prog :=
  dsePassAux ArrLenEnv.empty p

/-- **Main Theorem 2 (Executable `dsePass` Soundness)**:
    For any program `p` and initial state `st` satisfying `EnvSound env st`,
    `dsePassAux env p` is observationally and state-equivalent to `p`. -/
theorem dsePassAux_sound (env : ArrLenEnv) (p : Prog) (st : State)
    (henv : EnvSound env st) :
    Outcome.Eqv (evalProg st p) (evalProg st (dsePassAux env p)) := by
  induction p generalizing env st with
  | nil => exact outcome_eqv_refl _
  | cons s rest ih =>
      cases s with
      | store a idx val =>
          simp only [dsePassAux]
          cases hna : env a with
          | none =>
              simp only [evalProg]
              cases hev : evalStmt st (.store a idx val) with
              | ok st' =>
                  exact ih env st' (updateEnvStmt_sound env (.store a idx val) henv hev)
              | trap r obs => exact outcome_eqv_refl _
          | some n =>
              by_cases hcond : idx < n ∧ mustOverwriteBeforeRead a idx rest = true
              · have hcondb : (decide (idx < n) && mustOverwriteBeforeRead a idx rest) = true := by
                  simp [hcond.1, hcond.2]
                simp only [hcondb, ↓reduceIte]
                obtain ⟨arr, harr, hlen, hsc⟩ := henv a n hna
                have hlt : idx < arr.len := hlen.symm ▸ hcond.1
                have h1 := dead_store_elim_sound st a idx val rest arr harr hlt hsc hcond.2
                have h2 := ih env st henv
                exact outcome_eqv_trans h1 h2
              · have hcondb : (decide (idx < n) && mustOverwriteBeforeRead a idx rest) = false := by
                  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
                  by_cases h1 : idx < n
                  · right
                    cases h2 : mustOverwriteBeforeRead a idx rest
                    · rfl
                    · exact absurd ⟨h1, h2⟩ hcond
                  · left; exact h1
                simp only [hcondb, Bool.false_eq_true, ↓reduceIte, evalProg]
                cases hev : evalStmt st (.store a idx val) with
                | ok st' =>
                    exact ih env st' (updateEnvStmt_sound env (.store a idx val) henv hev)
                | trap r obs => exact outcome_eqv_refl _
      | allocZero a n elemRc =>
          simp only [dsePassAux, evalProg]
          cases hev : evalStmt st (.allocZero a n elemRc) with
          | ok st' => exact ih _ st' (updateEnvStmt_sound env _ henv hev)
          | trap r obs => exact outcome_eqv_refl _
      | allocUninit a n elemRc =>
          simp only [dsePassAux, evalProg]
          cases hev : evalStmt st (.allocUninit a n elemRc) with
          | ok st' => exact ih _ st' (updateEnvStmt_sound env _ henv hev)
          | trap r obs => exact outcome_eqv_refl _
      | allocGarbage a n g elemRc =>
          simp only [dsePassAux, evalProg]
          cases hev : evalStmt st (.allocGarbage a n g elemRc) with
          | ok st' => exact ih _ st' (updateEnvStmt_sound env _ henv hev)
          | trap r obs => exact outcome_eqv_refl _
      | volatileStore a idx val =>
          simp only [dsePassAux, evalProg]
          cases hev : evalStmt st (.volatileStore a idx val) with
          | ok st' => exact ih _ st' (updateEnvStmt_sound env _ henv hev)
          | trap r obs => exact outcome_eqv_refl _
      | load dst a idx =>
          simp only [dsePassAux, evalProg]
          cases hev : evalStmt st (.load dst a idx) with
          | ok st' => exact ih _ st' (updateEnvStmt_sound env _ henv hev)
          | trap r obs => exact outcome_eqv_refl _
      | fillRange a lo hi f =>
          simp only [dsePassAux, evalProg]
          cases hev : evalStmt st (.fillRange a lo hi f) with
          | ok st' => exact ih _ st' (updateEnvStmt_sound env _ henv hev)
          | trap r obs => exact outcome_eqv_refl _
      | fillZero a lo hi =>
          simp only [dsePassAux, evalProg]
          cases hev : evalStmt st (.fillZero a lo hi) with
          | ok st' => exact ih _ st' (updateEnvStmt_sound env _ henv hev)
          | trap r obs => exact outcome_eqv_refl _
      | strideFill a lo hi step f =>
          simp only [dsePassAux, evalProg]
          cases hev : evalStmt st (.strideFill a lo hi step f) with
          | ok st' => exact ih _ st' (updateEnvStmt_sound env _ henv hev)
          | trap r obs => exact outcome_eqv_refl _
      | assign dst e =>
          simp only [dsePassAux, evalProg]
          cases hev : evalStmt st (.assign dst e) with
          | ok st' => exact ih _ st' (updateEnvStmt_sound env _ henv hev)
          | trap r obs => exact outcome_eqv_refl _
      | emit e =>
          simp only [dsePassAux, evalProg]
          cases hev : evalStmt st (.emit e) with
          | ok st' => exact ih _ st' (updateEnvStmt_sound env _ henv hev)
          | trap r obs => exact outcome_eqv_refl _
      | aliasEscape a idx =>
          simp only [dsePassAux, evalProg]
          cases hev : evalStmt st (.aliasEscape a idx) with
          | ok st' => exact ih _ st' (updateEnvStmt_sound env _ henv hev)
          | trap r obs => exact outcome_eqv_refl _
      | branch cond tB fB =>
          simp only [dsePassAux, evalProg]
          cases hev : evalStmt st (.branch cond tB fB) with
          | ok st' => exact ih _ st' (updateEnvStmt_sound env _ henv hev)
          | trap r obs => exact outcome_eqv_refl _

theorem dsePass_sound (p : Prog) (st : State) :
    Outcome.Eqv (evalProg st p) (evalProg st (dsePass p)) :=
  dsePassAux_sound ArrLenEnv.empty p st (fun _ _ h => by cases h)


/-! ============================================================================
    Part 4: Redundant Zero-Fill Elision When Every Element `0..n` Is Written
            Before First Read
    ============================================================================ -/

/-- Definite-initialization set `W : Nat → Bool` tracking which indices of array
    `a` are guaranteed to have been written before any read. -/
abbrev InitSet := Nat → Bool

def InitSet.empty : InitSet := fun _ => false

def InitSet.insert (w : InitSet) (idx : Nat) : InitSet :=
  fun i => if i = idx then true else w i

def InitSet.insertRange (w : InitSet) (lo hi : Nat) : InitSet :=
  fun i => if lo ≤ i ∧ i < hi then true else w i

def InitSet.insertStride (w : InitSet) (lo hi step : Nat) : InitSet :=
  fun i => if step > 0 ∧ lo ≤ i ∧ i < hi ∧ (i - lo) % step = 0 then true else w i

def InitSet.inter (w1 w2 : InitSet) : InitSet :=
  fun i => w1 i && w2 i

/-- Decidable check that every element `i ∈ [0, n)` is in `w`. -/
def InitSet.coversRange (w : InitSet) : Nat → Bool
  | 0 => true
  | k + 1 => w k && InitSet.coversRange w k

theorem coversRange_iff (w : InitSet) (n : Nat) :
    InitSet.coversRange w n = true ↔ ∀ i, i < n → w i = true := by
  induction n with
  | zero =>
      simp [InitSet.coversRange]
  | succ k ih =>
      simp only [InitSet.coversRange, Bool.and_eq_true, ih]
      constructor
      · intro ⟨hk, hlt⟩ i hi
        by_cases heq : i = k
        · subst heq; exact hk
        · exact hlt i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) heq)
      · intro hall
        exact ⟨hall k (Nat.lt_succ_self k), fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩

/-- Outcome agreement on `InitSet`: either both trap identically, or both succeed
    with states agreeing everywhere except possibly uninitialized slots of `a`. -/
def Outcome.EqOnInitSet (a : ArrId) (w : InitSet) (o1 o2 : Outcome) : Prop :=
  match o1, o2 with
  | .ok s1, .ok s2 => State.EqOnInitSet a w s1 s2
  | .trap r1 obs1, .trap r2 obs2 => r1 = r2 ∧ obs1 = obs2
  | _, _ => False

/- Abstract transfer function for definite initialization of array `a`.
   Returns `some w'` if `stmt` / `prog` NEVER reads or escapes an uninitialized
   slot of `a` (relative to `w`), and after execution every slot in `w'` is
   definitely initialized. Returns `none` (fail-closed) otherwise. -/
mutual
  def trackInitStmt (a : ArrId) (w : InitSet) : Stmt → Option InitSet
    | .allocZero a' _ _ =>
        if a' = a then none else some w
    | .allocUninit a' _ _ =>
        if a' = a then none else some w
    | .allocGarbage a' _ _ _ =>
        if a' = a then none else some w
    | .store a' idx _ =>
        if a' = a then some (w.insert idx) else some w
    | .volatileStore a' idx _ =>
        if a' = a then some (w.insert idx) else some w
    | .load _ a' idx =>
        if a' = a then
          if w idx then some w else none
        else
          some w
    | .fillRange a' lo hi _ =>
        if a' = a then some (w.insertRange lo hi) else some w
    | .fillZero a' lo hi =>
        if a' = a then some (w.insertRange lo hi) else some w
    | .strideFill a' lo hi step _ =>
        if a' = a then some (w.insertStride lo hi step) else some w
    | .assign _ _ => some w
    | .emit _ => some w
    | .aliasEscape a' idx =>
        if a' = a then
          if w idx then some w else none
        else
          some w
    | .branch _ tB fB =>
        match trackInitProg a w tB, trackInitProg a w fB with
        | some wt, some wf => some (InitSet.inter wt wf)
        | _, _ => none

  def trackInitProg (a : ArrId) (w : InitSet) : Prog → Option InitSet
    | [] => some w
    | s :: rest =>
        match trackInitStmt a w s with
        | some w' => trackInitProg a w' rest
        | none => none
end

/-- Decidable check: does `prog` write every element `0..n` of array `a` before
    its first read (and never read an unwritten element of `a` during `prog`)?
    As soon as `InitSet.coversRange w n = true`, the remaining tail of `prog`
    may freely read or escape any element of `a`. -/
def allWrittenBeforeFirstRead (a : ArrId) (n : Nat) : Prog → Bool :=
  let rec go (w : InitSet) : Prog → Bool
    | [] => InitSet.coversRange w n
    | s :: rest =>
        if InitSet.coversRange w n then
          true
        else
          match trackInitStmt a w s with
          | some w' => go w' rest
          | none => false
  go InitSet.empty

/- Soundness of `trackInitStmt` and `trackInitProg` (simulation lemma). -/
mutual
  theorem trackInitStmt_sound (a : ArrId) (w w' : InitSet) (s : Stmt)
      {s1 s2 : State} (heq : State.EqOnInitSet a w s1 s2)
      (hscalar : ScalarAt a s1)
      (htrack : trackInitStmt a w s = some w') :
      Outcome.EqOnInitSet a w' (evalStmt s1 s) (evalStmt s2 s) ∧
      (∀ s1', evalStmt s1 s = .ok s1' → ScalarAt a s1') := by
    rcases heq with ⟨hreg, hobs, hheap⟩
    cases s with
    | allocZero a' n elemRc =>
        simp only [trackInitStmt] at htrack
        split at htrack
        · cases htrack
        · rename_i hnea
          injection htrack with hw; subst hw
          simp only [evalStmt, Outcome.EqOnInitSet, State.EqOnInitSet]
          refine ⟨⟨hreg, hobs, ?_⟩, ?_⟩
          · intro x
            by_cases hx : x = a'
            · subst hx; simp [Heap.set]
            · simp only [Heap.set, hx, ↓reduceIte]; exact hheap x
          · intro s1' hs1' arr harr
            injection hs1' with hs1'; subst hs1'
            simp only [heap_set_get_ne _ _ _ _ (Ne.symm hnea)] at harr
            exact hscalar arr harr
    | allocUninit a' n elemRc =>
        simp only [trackInitStmt] at htrack
        split at htrack
        · cases htrack
        · rename_i hnea
          injection htrack with hw; subst hw
          simp only [evalStmt, Outcome.EqOnInitSet, State.EqOnInitSet]
          refine ⟨⟨hreg, hobs, ?_⟩, ?_⟩
          · intro x
            by_cases hx : x = a'
            · subst hx; simp [Heap.set]
            · simp only [Heap.set, hx, ↓reduceIte]; exact hheap x
          · intro s1' hs1' arr harr
            injection hs1' with hs1'; subst hs1'
            simp only [heap_set_get_ne _ _ _ _ (Ne.symm hnea)] at harr
            exact hscalar arr harr
    | allocGarbage a' n g elemRc =>
        simp only [trackInitStmt] at htrack
        split at htrack
        · cases htrack
        · rename_i hnea
          injection htrack with hw; subst hw
          simp only [evalStmt, Outcome.EqOnInitSet, State.EqOnInitSet]
          refine ⟨⟨hreg, hobs, ?_⟩, ?_⟩
          · intro x
            by_cases hx : x = a'
            · subst hx; simp [Heap.set]
            · simp only [Heap.set, hx, ↓reduceIte]; exact hheap x
          · intro s1' hs1' arr harr
            injection hs1' with hs1'; subst hs1'
            simp only [heap_set_get_ne _ _ _ _ (Ne.symm hnea)] at harr
            exact hscalar arr harr
    | store a' idx val =>
        simp only [trackInitStmt] at htrack
        by_cases hxa : a' = a
        · subst a'
          simp only [↓reduceIte] at htrack
          injection htrack with hw; subst hw
          simp only [evalStmt]
          have ha := hheap a
          cases e1 : s1.heap a <;> cases e2 : s2.heap a <;> simp [e1, e2, Outcome.EqOnInitSet] at ha ⊢
          · exact hobs
          · rename_i arr1 arr2
            rcases ha with ⟨hlen, hu, hrc, hdata⟩
            have hsc1 : arr1.elemRc = false := hscalar arr1 e1
            have hsc2 : arr2.elemRc = false := hrc ▸ hsc1
            by_cases hlt : idx < arr1.len
            · have hlt2 : idx < arr2.len := hlen ▸ hlt
              simp only [hlt, hlt2, ↓reduceIte, hsc1, hsc2, Bool.false_eq_true, State.EqOnInitSet]
              refine ⟨⟨hreg, hobs, ?_⟩, ?_⟩
              · intro x
                by_cases hx : x = a
                · subst hx
                  simp [Heap.set]
                  refine ⟨hlen, hu, hrc, ?_⟩
                  intro i hi hwin
                  simp only [FlatArr.writeSlot] at hi ⊢
                  by_cases hii : i = idx
                  · simp [hii, hreg]
                  · have hwi : w i = true := by
                      simp only [InitSet.insert, hii, ↓reduceIte] at hwin
                      exact hwin
                    simp [hii, hdata i hi hwi]
                · simp only [Heap.set, hx, ↓reduceIte]
                  have hx' := hheap x
                  cases g1 : s1.heap x <;> cases g2 : s2.heap x <;> simp [g1, g2] at hx' ⊢
                  exact ⟨hx'.1, hx'.2.1, hx'.2.2.1,
                    fun i hi => hx'.2.2.2 i hi (fun hxe => absurd hxe hx)⟩
              · intro s1' hs1' arr harr
                injection hs1' with hs1'; subst hs1'
                simp only [heap_set_get_eq] at harr; injection harr with harr; subst harr
                exact hsc1
            · have hlt2 : ¬(idx < arr2.len) := hlen ▸ hlt
              simp only [hlt, hlt2, ↓reduceIte]
              exact ⟨⟨by rw [hlen], hobs⟩, fun _ h => by cases h⟩
        · simp only [hxa, ↓reduceIte] at htrack
          injection htrack with hw; subst hw
          simp only [evalStmt]
          have ha' := hheap a'
          cases e1 : s1.heap a' <;> cases e2 : s2.heap a' <;> simp [e1, e2, Outcome.EqOnInitSet] at ha' ⊢
          · exact hobs
          · rename_i arr1 arr2
            rcases ha' with ⟨hlen, hu, hrc, hdata⟩
            by_cases hlt : idx < arr1.len
            · have hlt2 : idx < arr2.len := hlen ▸ hlt
              simp only [hlt, hlt2, ↓reduceIte, State.EqOnInitSet]
              refine ⟨⟨hreg, ?_, ?_⟩, ?_⟩
              · rw [hrc, hobs, hdata idx hlt (fun h => absurd h hxa)]
              · intro x
                by_cases hx : x = a'
                · subst hx
                  simp [Heap.set]
                  refine ⟨hlen, hu, hrc, ?_⟩
                  intro i hi hwin
                  simp only [FlatArr.writeSlot] at hi ⊢
                  by_cases hii : i = idx
                  · simp [hii, hreg]
                  · simp [hii, hdata i hi hwin]
                · simp only [Heap.set, hx, ↓reduceIte]; exact hheap x
              · intro s1' hs1' arr harr
                injection hs1' with hs1'; subst hs1'
                simp only [heap_set_get_ne _ _ _ _ (Ne.symm hxa)] at harr
                exact hscalar arr harr
            · have hlt2 : ¬(idx < arr2.len) := hlen ▸ hlt
              simp only [hlt, hlt2, ↓reduceIte]
              exact ⟨⟨by rw [hlen], hobs⟩, fun _ h => by cases h⟩
    | volatileStore a' idx val =>
        simp only [trackInitStmt] at htrack
        by_cases hxa : a' = a
        · subst a'
          simp only [↓reduceIte] at htrack
          injection htrack with hw; subst hw
          simp only [evalStmt]
          have ha := hheap a
          cases e1 : s1.heap a <;> cases e2 : s2.heap a <;> simp [e1, e2, Outcome.EqOnInitSet] at ha ⊢
          · exact hobs
          · rename_i arr1 arr2
            rcases ha with ⟨hlen, hu, hrc, hdata⟩
            by_cases hlt : idx < arr1.len
            · have hlt2 : idx < arr2.len := hlen ▸ hlt
              simp only [hlt, hlt2, ↓reduceIte, State.EqOnInitSet]
              refine ⟨⟨hreg, by rw [hobs, hreg], ?_⟩, ?_⟩
              · intro x
                by_cases hx : x = a
                · subst hx
                  simp [Heap.set]
                  refine ⟨hlen, hu, hrc, ?_⟩
                  intro i hi hwin
                  simp only [FlatArr.writeSlot] at hi ⊢
                  by_cases hii : i = idx
                  · simp [hii, hreg]
                  · have hwi : w i = true := by
                      simp only [InitSet.insert, hii, ↓reduceIte] at hwin
                      exact hwin
                    simp [hii, hdata i hi hwi]
                · simp only [Heap.set, hx, ↓reduceIte]
                  have hx' := hheap x
                  cases g1 : s1.heap x <;> cases g2 : s2.heap x <;> simp [g1, g2] at hx' ⊢
                  exact ⟨hx'.1, hx'.2.1, hx'.2.2.1,
                    fun i hi => hx'.2.2.2 i hi (fun hxe => absurd hxe hx)⟩
              · intro s1' hs1' arr harr
                injection hs1' with hs1'; subst hs1'
                simp only [heap_set_get_eq] at harr; injection harr with harr; subst harr
                exact hscalar arr1 e1
            · have hlt2 : ¬(idx < arr2.len) := hlen ▸ hlt
              simp only [hlt, hlt2, ↓reduceIte]
              exact ⟨⟨by rw [hlen], hobs⟩, fun _ h => by cases h⟩
        · simp only [hxa, ↓reduceIte] at htrack
          injection htrack with hw; subst hw
          simp only [evalStmt]
          have ha' := hheap a'
          cases e1 : s1.heap a' <;> cases e2 : s2.heap a' <;> simp [e1, e2, Outcome.EqOnInitSet] at ha' ⊢
          · exact hobs
          · rename_i arr1 arr2
            rcases ha' with ⟨hlen, hu, hrc, hdata⟩
            by_cases hlt : idx < arr1.len
            · have hlt2 : idx < arr2.len := hlen ▸ hlt
              simp only [hlt, hlt2, ↓reduceIte, State.EqOnInitSet]
              refine ⟨⟨hreg, by rw [hobs, hreg], ?_⟩, ?_⟩
              · intro x
                by_cases hx : x = a'
                · subst hx
                  simp [Heap.set]
                  refine ⟨hlen, hu, hrc, ?_⟩
                  intro i hi hwin
                  simp only [FlatArr.writeSlot] at hi ⊢
                  by_cases hii : i = idx
                  · simp [hii, hreg]
                  · simp [hii, hdata i hi hwin]
                · simp only [Heap.set, hx, ↓reduceIte]; exact hheap x
              · intro s1' hs1' arr harr
                injection hs1' with hs1'; subst hs1'
                simp only [heap_set_get_ne _ _ _ _ (Ne.symm hxa)] at harr
                exact hscalar arr harr
            · have hlt2 : ¬(idx < arr2.len) := hlen ▸ hlt
              simp only [hlt, hlt2, ↓reduceIte]
              exact ⟨⟨by rw [hlen], hobs⟩, fun _ h => by cases h⟩
    | load dst a' idx =>
        simp only [trackInitStmt] at htrack
        have hok : a' = a → w idx = true := by
          intro hxa; subst hxa
          simp only [↓reduceIte] at htrack
          split at htrack
          · assumption
          · cases htrack
        have hweq : w' = w := by
          split at htrack
          · split at htrack
            · exact (Option.some.inj htrack).symm
            · cases htrack
          · exact (Option.some.inj htrack).symm
        subst hweq
        simp only [evalStmt]
        have ha' := hheap a'
        cases e1 : s1.heap a' <;> cases e2 : s2.heap a' <;> simp [e1, e2, Outcome.EqOnInitSet] at ha' ⊢
        · exact hobs
        · rename_i arr1 arr2
          rcases ha' with ⟨hlen, hu, hrc, hdata⟩
          by_cases hlt : idx < arr1.len
          · have hlt2 : idx < arr2.len := hlen ▸ hlt
            simp only [hlt, hlt2, ↓reduceIte]
            rw [hdata idx hlt hok]
            cases arr2.data idx with
            | none => exact ⟨⟨rfl, hobs⟩, fun _ h => by cases h⟩
            | some v =>
                refine ⟨⟨by rw [hreg], hobs, hheap⟩, ?_⟩
                intro s1' hs1'; injection hs1' with hs1'; subst hs1'
                exact hscalar
          · have hlt2 : ¬(idx < arr2.len) := hlen ▸ hlt
            simp only [hlt, hlt2, ↓reduceIte]
            exact ⟨⟨by rw [hlen], hobs⟩, fun _ h => by cases h⟩
    | fillRange a' lo hi f =>
        simp only [trackInitStmt] at htrack
        by_cases hxa : a' = a
        · subst a'
          simp only [↓reduceIte] at htrack
          injection htrack with hw; subst hw
          simp only [evalStmt]
          have ha := hheap a
          cases e1 : s1.heap a <;> cases e2 : s2.heap a <;> simp [e1, e2, Outcome.EqOnInitSet] at ha ⊢
          · exact hobs
          · rename_i arr1 arr2
            rcases ha with ⟨hlen, hu, hrc, hdata⟩
            by_cases hle : hi ≤ arr1.len
            · have hle2 : hi ≤ arr2.len := hlen ▸ hle
              simp only [hle, hle2, ↓reduceIte, State.EqOnInitSet]
              refine ⟨⟨hreg, hobs, ?_⟩, ?_⟩
              · intro x
                by_cases hx : x = a
                · subst hx
                  simp [Heap.set]
                  refine ⟨hlen, hu, hrc, ?_⟩
                  intro i hi' hwin
                  simp only [FlatArr.fillRangeData] at hi' ⊢
                  by_cases hin : lo ≤ i ∧ i < hi
                  · simp [hin]
                  · have hwi : w i = true := by
                      simp [InitSet.insertRange, hin] at hwin
                      exact hwin
                    simp [hin]; exact hdata i hi' hwi
                · simp only [Heap.set, hx, ↓reduceIte]
                  have hx' := hheap x
                  cases g1 : s1.heap x <;> cases g2 : s2.heap x <;> simp [g1, g2] at hx' ⊢
                  exact ⟨hx'.1, hx'.2.1, hx'.2.2.1,
                    fun i hi' => hx'.2.2.2 i hi' (fun hxe => absurd hxe hx)⟩
              · intro s1' hs1' arr harr
                injection hs1' with hs1'; subst hs1'
                simp only [heap_set_get_eq] at harr; injection harr with harr; subst harr
                exact hscalar arr1 e1
            · have hle2 : ¬(hi ≤ arr2.len) := hlen ▸ hle
              simp only [hle, hle2, ↓reduceIte]
              exact ⟨⟨by rw [hlen], hobs⟩, fun _ h => by cases h⟩
        · simp only [hxa, ↓reduceIte] at htrack
          injection htrack with hw; subst hw
          simp only [evalStmt]
          have ha' := hheap a'
          cases e1 : s1.heap a' <;> cases e2 : s2.heap a' <;> simp [e1, e2, Outcome.EqOnInitSet] at ha' ⊢
          · exact hobs
          · rename_i arr1 arr2
            rcases ha' with ⟨hlen, hu, hrc, hdata⟩
            by_cases hle : hi ≤ arr1.len
            · have hle2 : hi ≤ arr2.len := hlen ▸ hle
              simp only [hle, hle2, ↓reduceIte, State.EqOnInitSet]
              refine ⟨⟨hreg, hobs, ?_⟩, ?_⟩
              · intro x
                by_cases hx : x = a'
                · subst hx
                  simp [Heap.set]
                  refine ⟨hlen, hu, hrc, ?_⟩
                  intro i hi' hwin
                  simp only [FlatArr.fillRangeData] at hi' ⊢
                  by_cases hin : lo ≤ i ∧ i < hi
                  · simp [hin]
                  · simp [hin]; exact hdata i hi' hwin
                · simp only [Heap.set, hx, ↓reduceIte]; exact hheap x
              · intro s1' hs1' arr harr
                injection hs1' with hs1'; subst hs1'
                simp only [heap_set_get_ne _ _ _ _ (Ne.symm hxa)] at harr
                exact hscalar arr harr
            · have hle2 : ¬(hi ≤ arr2.len) := hlen ▸ hle
              simp only [hle, hle2, ↓reduceIte]
              exact ⟨⟨by rw [hlen], hobs⟩, fun _ h => by cases h⟩
    | fillZero a' lo hi =>
        simp only [trackInitStmt] at htrack
        by_cases hxa : a' = a
        · subst a'
          simp only [↓reduceIte] at htrack
          injection htrack with hw; subst hw
          simp only [evalStmt]
          have ha := hheap a
          cases e1 : s1.heap a <;> cases e2 : s2.heap a <;> simp [e1, e2, Outcome.EqOnInitSet] at ha ⊢
          · exact hobs
          · rename_i arr1 arr2
            rcases ha with ⟨hlen, hu, hrc, hdata⟩
            by_cases hle : hi ≤ arr1.len
            · have hle2 : hi ≤ arr2.len := hlen ▸ hle
              simp only [hle, hle2, ↓reduceIte, State.EqOnInitSet]
              refine ⟨⟨hreg, hobs, ?_⟩, ?_⟩
              · intro x
                by_cases hx : x = a
                · subst hx
                  simp [Heap.set]
                  refine ⟨hlen, hu, hrc, ?_⟩
                  intro i hi' hwin
                  simp only [FlatArr.fillRangeData] at hi' ⊢
                  by_cases hin : lo ≤ i ∧ i < hi
                  · simp [hin]
                  · have hwi : w i = true := by
                      simp [InitSet.insertRange, hin] at hwin
                      exact hwin
                    simp [hin]; exact hdata i hi' hwi
                · simp only [Heap.set, hx, ↓reduceIte]
                  have hx' := hheap x
                  cases g1 : s1.heap x <;> cases g2 : s2.heap x <;> simp [g1, g2] at hx' ⊢
                  exact ⟨hx'.1, hx'.2.1, hx'.2.2.1,
                    fun i hi' => hx'.2.2.2 i hi' (fun hxe => absurd hxe hx)⟩
              · intro s1' hs1' arr harr
                injection hs1' with hs1'; subst hs1'
                simp only [heap_set_get_eq] at harr; injection harr with harr; subst harr
                exact hscalar arr1 e1
            · have hle2 : ¬(hi ≤ arr2.len) := hlen ▸ hle
              simp only [hle, hle2, ↓reduceIte]
              exact ⟨⟨by rw [hlen], hobs⟩, fun _ h => by cases h⟩
        · simp only [hxa, ↓reduceIte] at htrack
          injection htrack with hw; subst hw
          simp only [evalStmt]
          have ha' := hheap a'
          cases e1 : s1.heap a' <;> cases e2 : s2.heap a' <;> simp [e1, e2, Outcome.EqOnInitSet] at ha' ⊢
          · exact hobs
          · rename_i arr1 arr2
            rcases ha' with ⟨hlen, hu, hrc, hdata⟩
            by_cases hle : hi ≤ arr1.len
            · have hle2 : hi ≤ arr2.len := hlen ▸ hle
              simp only [hle, hle2, ↓reduceIte, State.EqOnInitSet]
              refine ⟨⟨hreg, hobs, ?_⟩, ?_⟩
              · intro x
                by_cases hx : x = a'
                · subst hx
                  simp [Heap.set]
                  refine ⟨hlen, hu, hrc, ?_⟩
                  intro i hi' hwin
                  simp only [FlatArr.fillRangeData] at hi' ⊢
                  by_cases hin : lo ≤ i ∧ i < hi
                  · simp [hin]
                  · simp [hin]; exact hdata i hi' hwin
                · simp only [Heap.set, hx, ↓reduceIte]; exact hheap x
              · intro s1' hs1' arr harr
                injection hs1' with hs1'; subst hs1'
                simp only [heap_set_get_ne _ _ _ _ (Ne.symm hxa)] at harr
                exact hscalar arr harr
            · have hle2 : ¬(hi ≤ arr2.len) := hlen ▸ hle
              simp only [hle, hle2, ↓reduceIte]
              exact ⟨⟨by rw [hlen], hobs⟩, fun _ h => by cases h⟩
    | strideFill a' lo hi step f =>
        simp only [trackInitStmt] at htrack
        by_cases hxa : a' = a
        · subst a'
          simp only [↓reduceIte] at htrack
          injection htrack with hw; subst hw
          simp only [evalStmt]
          have ha := hheap a
          cases e1 : s1.heap a <;> cases e2 : s2.heap a <;> simp [e1, e2, Outcome.EqOnInitSet] at ha ⊢
          · exact hobs
          · rename_i arr1 arr2
            rcases ha with ⟨hlen, hu, hrc, hdata⟩
            by_cases hle : hi ≤ arr1.len
            · have hle2 : hi ≤ arr2.len := hlen ▸ hle
              simp only [hle, hle2, ↓reduceIte, State.EqOnInitSet]
              refine ⟨⟨hreg, hobs, ?_⟩, ?_⟩
              · intro x
                by_cases hx : x = a
                · subst hx
                  simp [Heap.set]
                  refine ⟨hlen, hu, hrc, ?_⟩
                  intro i hi' hwin
                  simp only [FlatArr.strideFillData] at hi' ⊢
                  split
                  · rfl
                  · rename_i hnc
                    have hwi : w i = true := by
                      simp only [InitSet.insertStride, hnc, ↓reduceIte] at hwin
                      exact hwin
                    exact hdata i hi' hwi
                · simp only [Heap.set, hx, ↓reduceIte]
                  have hx' := hheap x
                  cases g1 : s1.heap x <;> cases g2 : s2.heap x <;> simp [g1, g2] at hx' ⊢
                  exact ⟨hx'.1, hx'.2.1, hx'.2.2.1,
                    fun i hi' => hx'.2.2.2 i hi' (fun hxe => absurd hxe hx)⟩
              · intro s1' hs1' arr harr
                injection hs1' with hs1'; subst hs1'
                simp only [heap_set_get_eq] at harr; injection harr with harr; subst harr
                exact hscalar arr1 e1
            · have hle2 : ¬(hi ≤ arr2.len) := hlen ▸ hle
              simp only [hle, hle2, ↓reduceIte]
              exact ⟨⟨by rw [hlen], hobs⟩, fun _ h => by cases h⟩
        · simp only [hxa, ↓reduceIte] at htrack
          injection htrack with hw; subst hw
          simp only [evalStmt]
          have ha' := hheap a'
          cases e1 : s1.heap a' <;> cases e2 : s2.heap a' <;> simp [e1, e2, Outcome.EqOnInitSet] at ha' ⊢
          · exact hobs
          · rename_i arr1 arr2
            rcases ha' with ⟨hlen, hu, hrc, hdata⟩
            by_cases hle : hi ≤ arr1.len
            · have hle2 : hi ≤ arr2.len := hlen ▸ hle
              simp only [hle, hle2, ↓reduceIte, State.EqOnInitSet]
              refine ⟨⟨hreg, hobs, ?_⟩, ?_⟩
              · intro x
                by_cases hx : x = a'
                · subst hx
                  simp [Heap.set]
                  refine ⟨hlen, hu, hrc, ?_⟩
                  intro i hi' hwin
                  simp only [FlatArr.strideFillData] at hi' ⊢
                  split
                  · rfl
                  · exact hdata i hi' hwin
                · simp only [Heap.set, hx, ↓reduceIte]; exact hheap x
              · intro s1' hs1' arr harr
                injection hs1' with hs1'; subst hs1'
                simp only [heap_set_get_ne _ _ _ _ (Ne.symm hxa)] at harr
                exact hscalar arr harr
            · have hle2 : ¬(hi ≤ arr2.len) := hlen ▸ hle
              simp only [hle, hle2, ↓reduceIte]
              exact ⟨⟨by rw [hlen], hobs⟩, fun _ h => by cases h⟩
    | assign dst e =>
        simp only [trackInitStmt] at htrack
        injection htrack with hw; subst hw
        simp only [evalStmt, Outcome.EqOnInitSet, State.EqOnInitSet]
        refine ⟨⟨by rw [hreg], hobs, hheap⟩, ?_⟩
        intro s1' hs1'; injection hs1' with hs1'; subst hs1'
        exact hscalar
    | emit e =>
        simp only [trackInitStmt] at htrack
        injection htrack with hw; subst hw
        simp only [evalStmt, Outcome.EqOnInitSet, State.EqOnInitSet]
        refine ⟨⟨hreg, by rw [hobs, hreg], hheap⟩, ?_⟩
        intro s1' hs1'; injection hs1' with hs1'; subst hs1'
        exact hscalar
    | aliasEscape a' idx =>
        simp only [trackInitStmt] at htrack
        have hok : a' = a → w idx = true := by
          intro hxa; subst hxa
          simp only [↓reduceIte] at htrack
          split at htrack
          · assumption
          · cases htrack
        have hweq : w' = w := by
          split at htrack
          · split at htrack
            · exact (Option.some.inj htrack).symm
            · cases htrack
          · exact (Option.some.inj htrack).symm
        subst hweq
        simp only [evalStmt]
        have ha' := hheap a'
        cases e1 : s1.heap a' <;> cases e2 : s2.heap a' <;> simp [e1, e2, Outcome.EqOnInitSet] at ha' ⊢
        · exact hobs
        · rename_i arr1 arr2
          rcases ha' with ⟨hlen, hu, hrc, hdata⟩
          by_cases hlt : idx < arr1.len
          · have hlt2 : idx < arr2.len := hlen ▸ hlt
            simp only [hlt, hlt2, ↓reduceIte]
            rw [hdata idx hlt hok]
            cases arr2.data idx with
            | none => exact ⟨⟨rfl, hobs⟩, fun _ h => by cases h⟩
            | some v =>
                refine ⟨⟨hreg, by rw [hobs], ?_⟩, ?_⟩
                · intro x
                  by_cases hx : x = a'
                  · subst hx
                    simp [Heap.set]
                    exact ⟨hlen, hrc, hdata⟩
                  · simp only [Heap.set, hx, ↓reduceIte]; exact hheap x
                · intro s1' hs1' arr harr
                  injection hs1' with hs1'; subst hs1'
                  by_cases hxa : a = a'
                  · subst hxa
                    simp only [heap_set_get_eq] at harr; injection harr with harr; subst harr
                    exact hscalar arr1 e1
                  · simp only [heap_set_get_ne _ _ _ _ hxa] at harr
                    exact hscalar arr harr
          · have hlt2 : ¬(idx < arr2.len) := hlen ▸ hlt
            simp only [hlt, hlt2, ↓reduceIte]
            exact ⟨⟨by rw [hlen], hobs⟩, fun _ h => by cases h⟩
    | branch cond tB fB =>
        simp only [trackInitStmt] at htrack
        cases ht : trackInitProg a w tB with
        | none => simp [ht] at htrack
        | some wt =>
            cases hf : trackInitProg a w fB with
            | none => simp [ht, hf] at htrack
            | some wf =>
                simp only [ht, hf] at htrack
                injection htrack with hw; subst hw
                simp only [evalStmt, hreg]
                split
                · have ⟨ho, hsc⟩ := trackInitProg_sound a w wt tB ⟨hreg, hobs, hheap⟩ hscalar ht
                  refine ⟨?_, hsc⟩
                  cases e1 : evalProg s1 tB <;> cases e2 : evalProg s2 tB <;> simp [e1, e2, Outcome.EqOnInitSet] at ho ⊢
                  · rename_i st1' st2'
                    rcases ho with ⟨hr', ho', hh'⟩
                    refine ⟨hr', ho', ?_⟩
                    intro x
                    have hx := hh' x
                    cases g1 : st1'.heap x <;> cases g2 : st2'.heap x <;> simp [g1, g2] at hx ⊢
                    exact ⟨hx.1, hx.2.1, hx.2.2.1,
                      fun i hi hwi => hx.2.2.2 i hi (fun hxa => (Bool.and_eq_true _ _ |>.mp (hwi hxa)).1)⟩
                  · exact ho
                · have ⟨ho, hsc⟩ := trackInitProg_sound a w wf fB ⟨hreg, hobs, hheap⟩ hscalar hf
                  refine ⟨?_, hsc⟩
                  cases e1 : evalProg s1 fB <;> cases e2 : evalProg s2 fB <;> simp [e1, e2, Outcome.EqOnInitSet] at ho ⊢
                  · rename_i st1' st2'
                    rcases ho with ⟨hr', ho', hh'⟩
                    refine ⟨hr', ho', ?_⟩
                    intro x
                    have hx := hh' x
                    cases g1 : st1'.heap x <;> cases g2 : st2'.heap x <;> simp [g1, g2] at hx ⊢
                    exact ⟨hx.1, hx.2.1, hx.2.2.1,
                      fun i hi hwi => hx.2.2.2 i hi (fun hxa => (Bool.and_eq_true _ _ |>.mp (hwi hxa)).2)⟩
                  · exact ho

  theorem trackInitProg_sound (a : ArrId) (w w' : InitSet) (p : Prog)
      {s1 s2 : State} (heq : State.EqOnInitSet a w s1 s2)
      (hscalar : ScalarAt a s1)
      (htrack : trackInitProg a w p = some w') :
      Outcome.EqOnInitSet a w' (evalProg s1 p) (evalProg s2 p) ∧
      (∀ s1', evalProg s1 p = .ok s1' → ScalarAt a s1') := by
    cases p with
    | nil =>
        simp only [trackInitProg] at htrack
        injection htrack with hw; subst hw
        refine ⟨heq, ?_⟩
        intro s1' hs1'; injection hs1' with hs1'; subst hs1'
        exact hscalar
    | cons s rest =>
        simp only [trackInitProg] at htrack
        cases hs : trackInitStmt a w s with
        | none => simp [hs] at htrack
        | some wm =>
            simp only [hs] at htrack
            simp only [evalProg]
            have ⟨ho, hsc⟩ := trackInitStmt_sound a w wm s heq hscalar hs
            cases e1 : evalStmt s1 s <;> cases e2 : evalStmt s2 s <;> simp [e1, e2, Outcome.EqOnInitSet] at ho ⊢
            · exact trackInitProg_sound a wm w' rest ho (hsc _ e1) htrack
            · exact ho
end

/- Length preservation helper for `trackInitStmt` and `trackInitProg`. -/
mutual
  theorem trackInitStmt_preserves_len (a : ArrId) (n : Nat) (w w' : InitSet) (s : Stmt)
      {s1 s1' : State}
      (hlen : ∀ arr, s1.heap a = some arr → arr.len = n)
      (htrack : trackInitStmt a w s = some w')
      (heval : evalStmt s1 s = .ok s1') :
      ∀ arr', s1'.heap a = some arr' → arr'.len = n := by
    cases s with
    | allocZero a' _ _ =>
        simp only [trackInitStmt] at htrack
        split at htrack
        · cases htrack
        · rename_i hnea
          simp only [evalStmt] at heval; injection heval with heval; subst heval
          intro arr' harr'
          simp only [heap_set_get_ne _ _ _ _ (Ne.symm hnea)] at harr'
          exact hlen arr' harr'
    | allocUninit a' _ _ =>
        simp only [trackInitStmt] at htrack
        split at htrack
        · cases htrack
        · rename_i hnea
          simp only [evalStmt] at heval; injection heval with heval; subst heval
          intro arr' harr'
          simp only [heap_set_get_ne _ _ _ _ (Ne.symm hnea)] at harr'
          exact hlen arr' harr'
    | allocGarbage a' _ _ _ =>
        simp only [trackInitStmt] at htrack
        split at htrack
        · cases htrack
        · rename_i hnea
          simp only [evalStmt] at heval; injection heval with heval; subst heval
          intro arr' harr'
          simp only [heap_set_get_ne _ _ _ _ (Ne.symm hnea)] at harr'
          exact hlen arr' harr'
    | store a' idx val =>
        simp only [evalStmt] at heval
        cases ha : s1.heap a' with
        | none => simp [ha] at heval
        | some arr =>
            simp only [ha] at heval
            split at heval
            · injection heval with heval; subst heval
              intro arr' harr'
              by_cases hxa : a = a'
              · subst hxa
                simp only [heap_set_get_eq] at harr'; injection harr' with harr'; subst harr'
                exact hlen arr ha
              · simp only [heap_set_get_ne _ _ _ _ hxa] at harr'
                exact hlen arr' harr'
            · simp at heval
    | volatileStore a' idx val =>
        simp only [evalStmt] at heval
        cases ha : s1.heap a' with
        | none => simp [ha] at heval
        | some arr =>
            simp only [ha] at heval
            split at heval
            · injection heval with heval; subst heval
              intro arr' harr'
              by_cases hxa : a = a'
              · subst hxa
                simp only [heap_set_get_eq] at harr'; injection harr' with harr'; subst harr'
                exact hlen arr ha
              · simp only [heap_set_get_ne _ _ _ _ hxa] at harr'
                exact hlen arr' harr'
            · simp at heval
    | load dst a' idx =>
        simp only [evalStmt] at heval
        cases ha : s1.heap a' with
        | none => simp [ha] at heval
        | some arr =>
            simp only [ha] at heval
            split at heval
            · cases hd : arr.data idx with
              | none => simp [hd] at heval
              | some v =>
                  simp only [hd] at heval; injection heval with heval; subst heval
                  exact hlen
            · simp at heval
    | fillRange a' lo hi f =>
        simp only [evalStmt] at heval
        cases ha : s1.heap a' with
        | none => simp [ha] at heval
        | some arr =>
            simp only [ha] at heval
            split at heval
            · injection heval with heval; subst heval
              intro arr' harr'
              by_cases hxa : a = a'
              · subst hxa
                simp only [heap_set_get_eq] at harr'; injection harr' with harr'; subst harr'
                exact hlen arr ha
              · simp only [heap_set_get_ne _ _ _ _ hxa] at harr'
                exact hlen arr' harr'
            · simp at heval
    | fillZero a' lo hi =>
        simp only [evalStmt] at heval
        cases ha : s1.heap a' with
        | none => simp [ha] at heval
        | some arr =>
            simp only [ha] at heval
            split at heval
            · injection heval with heval; subst heval
              intro arr' harr'
              by_cases hxa : a = a'
              · subst hxa
                simp only [heap_set_get_eq] at harr'; injection harr' with harr'; subst harr'
                exact hlen arr ha
              · simp only [heap_set_get_ne _ _ _ _ hxa] at harr'
                exact hlen arr' harr'
            · simp at heval
    | strideFill a' lo hi step f =>
        simp only [evalStmt] at heval
        cases ha : s1.heap a' with
        | none => simp [ha] at heval
        | some arr =>
            simp only [ha] at heval
            split at heval
            · injection heval with heval; subst heval
              intro arr' harr'
              by_cases hxa : a = a'
              · subst hxa
                simp only [heap_set_get_eq] at harr'; injection harr' with harr'; subst harr'
                exact hlen arr ha
              · simp only [heap_set_get_ne _ _ _ _ hxa] at harr'
                exact hlen arr' harr'
            · simp at heval
    | assign _ _ =>
        simp only [evalStmt] at heval; injection heval with heval; subst heval
        exact hlen
    | emit _ =>
        simp only [evalStmt] at heval; injection heval with heval; subst heval
        exact hlen
    | aliasEscape a' idx =>
        simp only [evalStmt] at heval
        cases ha : s1.heap a' with
        | none => simp [ha] at heval
        | some arr =>
            simp only [ha] at heval
            split at heval
            · cases hd : arr.data idx with
              | none => simp [hd] at heval
              | some v =>
                  simp only [hd] at heval; injection heval with heval; subst heval
                  intro arr' harr'
                  by_cases hxa : a = a'
                  · subst hxa
                    simp only [heap_set_get_eq] at harr'; injection harr' with harr'; subst harr'
                    exact hlen arr ha
                  · simp only [heap_set_get_ne _ _ _ _ hxa] at harr'
                    exact hlen arr' harr'
            · simp at heval
    | branch cond tB fB =>
        simp only [trackInitStmt] at htrack
        cases ht : trackInitProg a w tB with
        | none => simp [ht] at htrack
        | some wt =>
            cases hf : trackInitProg a w fB with
            | none => simp [ht, hf] at htrack
            | some wf =>
                simp only [evalStmt] at heval
                split at heval
                · exact trackInitProg_preserves_len a n w wt tB hlen ht heval
                · exact trackInitProg_preserves_len a n w wf fB hlen hf heval

  theorem trackInitProg_preserves_len (a : ArrId) (n : Nat) (w w' : InitSet) (p : Prog)
      {s1 s1' : State}
      (hlen : ∀ arr, s1.heap a = some arr → arr.len = n)
      (htrack : trackInitProg a w p = some w')
      (heval : evalProg s1 p = .ok s1') :
      ∀ arr', s1'.heap a = some arr' → arr'.len = n := by
    cases p with
    | nil =>
        simp only [evalProg] at heval; injection heval with heval; subst heval
        exact hlen
    | cons s rest =>
        simp only [trackInitProg] at htrack
        cases hs : trackInitStmt a w s with
        | none => simp [hs] at htrack
        | some wm =>
            simp only [hs] at htrack
            simp only [evalProg] at heval
            cases he1 : evalStmt s1 s with
            | trap _ _ => simp [he1] at heval
            | ok sm =>
                simp only [he1] at heval
                have hlenm := trackInitStmt_preserves_len a n w wm s hlen hs he1
                exact trackInitProg_preserves_len a n wm w' rest hlenm htrack heval
end

/-- Helper induction for `allWrittenBeforeFirstRead.go`. -/
theorem allWrittenBeforeFirstRead_go_sound (a : ArrId) (n : Nat) (w : InitSet) (p : Prog)
    {s1 s2 : State}
    (heq : State.EqOnInitSet a w s1 s2)
    (hscalar : ScalarAt a s1)
    (hlen : ∀ arr, s1.heap a = some arr → arr.len = n)
    (hcov : allWrittenBeforeFirstRead.go a n w p = true) :
    Outcome.Eqv (evalProg s1 p) (evalProg s2 p) := by
  induction p generalizing w s1 s2 with
  | nil =>
      simp only [allWrittenBeforeFirstRead.go] at hcov
      have hall := (coversRange_iff w n).mp hcov
      exact eqOnInitSet_all_implies_eqv heq (by
        cases ha : s1.heap a with
        | none => trivial
        | some arr =>
            intro i hi
            exact hall i (hlen arr ha ▸ hi))
  | cons s rest ih =>
      simp only [allWrittenBeforeFirstRead.go] at hcov
      by_cases hc : InitSet.coversRange w n = true
      · have hall := (coversRange_iff w n).mp hc
        have hfull : State.Eqv s1 s2 := eqOnInitSet_all_implies_eqv heq (by
          cases ha : s1.heap a with
          | none => trivial
          | some arr =>
              intro i hi
              exact hall i (hlen arr ha ▸ hi))
        exact evalProg_congr (s :: rest) hfull
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hcov
        cases hs : trackInitStmt a w s with
        | none => simp [hs] at hcov
        | some w' =>
            simp only [hs] at hcov
            simp only [evalProg]
            have ⟨ho, hsc⟩ := trackInitStmt_sound a w w' s heq hscalar hs
            cases e1 : evalStmt s1 s <;> cases e2 : evalStmt s2 s <;> simp [e1, e2, Outcome.EqOnInitSet] at ho ⊢
            · rename_i s1' s2'
              have hlen' := trackInitStmt_preserves_len a n w w' s hlen hs e1
              exact ih w' ho (hsc s1' e1) hlen' hcov
            · exact ho

/-- Helper: two allocations at `a` of length `n` with `elemRc = false` agree
    on `InitSet.empty`. -/
theorem eqOnInitSet_empty_alloc (st : State) (a : ArrId) (n : Nat)
    (arr1 arr2 : FlatArr)
    (hl1 : arr1.len = n) (hl2 : arr2.len = n)
    (hu1 : arr1.unique = true) (hu2 : arr2.unique = true)
    (hr1 : arr1.elemRc = false) (hr2 : arr2.elemRc = false) :
    State.EqOnInitSet a InitSet.empty
      { st with heap := st.heap.set a arr1 }
      { st with heap := st.heap.set a arr2 } := by
  refine ⟨rfl, rfl, ?_⟩
  intro x
  by_cases hx : x = a
  · subst hx
    simp [Heap.set]
    refine ⟨hl1.trans hl2.symm, hu1.trans hu2.symm, hr1.trans hr2.symm, ?_⟩
    intro i _ htrue
    simp [InitSet.empty] at htrue
  · simp only [Heap.set, hx, ↓reduceIte]
    cases st.heap x with
    | none => trivial
    | some ar => exact ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩

/-- **Main Theorem 3 (Zero-Fill Elision — Poison/Uninitialized-Read Safety)**:
    Whenever `allWrittenBeforeFirstRead a n rest = true`, replacing
    `allocZero a n false` with `allocUninit a n false` is 100% observationally
    and state-equivalent — proving zero uninitialized reads can ever occur! -/
theorem zero_fill_elide_uninit_sound (st : State) (a : ArrId) (n : Nat) (rest : Prog)
    (hcov : allWrittenBeforeFirstRead a n rest = true) :
    Outcome.Eqv
      (evalProg st (.allocZero a n false :: rest))
      (evalProg st (.allocUninit a n false :: rest)) := by
  simp only [evalProg, evalStmt]
  have heq := eqOnInitSet_empty_alloc st a n (FlatArr.mkZero n false) (FlatArr.mkUninit n false)
    rfl rfl rfl rfl rfl rfl
  have hsc : ScalarAt a { st with heap := st.heap.set a (FlatArr.mkZero n false) } := by
    intro arr harr
    simp only [heap_set_get_eq] at harr; injection harr with harr; subst harr; rfl
  have hlen : ∀ arr, ({ st with heap := st.heap.set a (FlatArr.mkZero n false) }).heap a = some arr →
      arr.len = n := by
    intro arr harr
    simp only [heap_set_get_eq] at harr; injection harr with harr; subst harr; rfl
  exact allWrittenBeforeFirstRead_go_sound a n InitSet.empty rest heq hsc hlen hcov

/-- **Main Theorem 4 (Zero-Fill Elision — Arbitrary-Garbage Heap Equivalence)**:
    For ANY arbitrary uninitialized heap contents `g : Nat → Int` (modeling
    `malloc` / `s1_heap_alloc` returning arbitrary dirty memory), whenever
    `allWrittenBeforeFirstRead a n rest = true`, replacing `allocZero a n false`
    with `allocGarbage a n g false` yields the exact same final state, registers,
    and observable trace! -/
theorem zero_fill_elide_arbitrary_garbage_sound (st : State) (a : ArrId) (n : Nat)
    (g : Nat → Int) (rest : Prog)
    (hcov : allWrittenBeforeFirstRead a n rest = true) :
    Outcome.Eqv
      (evalProg st (.allocZero a n false :: rest))
      (evalProg st (.allocGarbage a n g false :: rest)) := by
  simp only [evalProg, evalStmt]
  have heq := eqOnInitSet_empty_alloc st a n (FlatArr.mkZero n false) (FlatArr.mkGarbage n g false)
    rfl rfl rfl rfl rfl rfl
  have hsc : ScalarAt a { st with heap := st.heap.set a (FlatArr.mkZero n false) } := by
    intro arr harr
    simp only [heap_set_get_eq] at harr; injection harr with harr; subst harr; rfl
  have hlen : ∀ arr, ({ st with heap := st.heap.set a (FlatArr.mkZero n false) }).heap a = some arr →
      arr.len = n := by
    intro arr harr
    simp only [heap_set_get_eq] at harr; injection harr with harr; subst harr; rfl
  exact allWrittenBeforeFirstRead_go_sound a n InitSet.empty rest heq hsc hlen hcov

/-- **Main Theorem 5 (Redundant Explicit `fillZero` Elision)**:
    If `a` is a live scalar flat array of length `n` in `st`, and
    `allWrittenBeforeFirstRead a n rest = true`, then an explicit
    `fillZero a lo hi` (with `hi ≤ n`) before `rest` is completely dead! -/
theorem redundant_fill_zero_elide_sound (st : State) (a : ArrId) (lo hi : Nat)
    (rest : Prog) (arr : FlatArr)
    (harr : st.heap a = some arr)
    (hle : hi ≤ arr.len)
    (hscalar : arr.elemRc = false)
    (hcov : allWrittenBeforeFirstRead a arr.len rest = true) :
    Outcome.Eqv (evalProg st (.fillZero a lo hi :: rest)) (evalProg st rest) := by
  simp only [evalProg, evalStmt, harr, hle, ↓reduceIte]
  have heq : State.EqOnInitSet a InitSet.empty
      { st with heap := st.heap.set a (arr.fillRangeData lo hi (fun _ => 0)) } st := by
    refine ⟨rfl, rfl, ?_⟩
    intro x
    by_cases hx : x = a
    · subst hx
      simp only [heap_set_get_eq, harr]
      refine ⟨rfl, rfl, rfl, ?_⟩
      intro i _ htrue
      have := htrue trivial
      simp [InitSet.empty] at this
    · simp only [Heap.set, hx, ↓reduceIte]
      cases st.heap x with
      | none => trivial
      | some ar => exact ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩
  have hsc : ScalarAt a { st with heap := st.heap.set a (arr.fillRangeData lo hi (fun _ => 0)) } := by
    intro ar har
    simp only [heap_set_get_eq] at har; injection har with har; subst har; exact hscalar
  have hlen : ∀ ar, ({ st with heap := st.heap.set a (arr.fillRangeData lo hi (fun _ => 0)) }).heap a = some ar →
      ar.len = arr.len := by
    intro ar har
    simp only [heap_set_get_eq] at har; injection har with har; subst har; rfl
  exact allWrittenBeforeFirstRead_go_sound a arr.len InitSet.empty rest heq hsc hlen hcov

/-- Executable Zero-Fill Elision pass (`elideZeroFillPass`). -/
def elideZeroFillAux (env : ArrLenEnv) : Prog → Prog
  | [] => []
  | s :: rest =>
      match s with
      | .allocZero a n false =>
          let env' := updateEnvStmt env (.allocZero a n false)
          if allWrittenBeforeFirstRead a n rest then
            .allocUninit a n false :: elideZeroFillAux env' rest
          else
            .allocZero a n false :: elideZeroFillAux env' rest
      | .fillZero a lo hi =>
          match env a with
          | some n =>
              if hi ≤ n && allWrittenBeforeFirstRead a n rest then
                elideZeroFillAux env rest
              else
                .fillZero a lo hi :: elideZeroFillAux env rest
          | none =>
              .fillZero a lo hi :: elideZeroFillAux env rest
      | _ =>
          s :: elideZeroFillAux (updateEnvStmt env s) rest

def elideZeroFillPass (p : Prog) : Prog :=
  elideZeroFillAux ArrLenEnv.empty p

/-- **Main Theorem 6 (Executable `elideZeroFillPass` Soundness)**: -/
theorem elideZeroFillAux_sound (env : ArrLenEnv) (p : Prog) (st : State)
    (henv : EnvSound env st) :
    Outcome.Eqv (evalProg st p) (evalProg st (elideZeroFillAux env p)) := by
  induction p generalizing env st with
  | nil => exact outcome_eqv_refl _
  | cons s rest ih =>
      cases s with
      | allocZero a n elemRc =>
          cases elemRc with
          | false =>
              simp only [elideZeroFillAux]
              by_cases hcov : allWrittenBeforeFirstRead a n rest = true
              · simp only [hcov, ↓reduceIte]
                have h1 := zero_fill_elide_uninit_sound st a n rest hcov
                have hstep : evalStmt st (.allocUninit a n false) =
                    .ok { st with heap := st.heap.set a (FlatArr.mkUninit n false) } := rfl
                have henv' : EnvSound (updateEnvStmt env (.allocZero a n false))
                    { st with heap := st.heap.set a (FlatArr.mkUninit n false) } :=
                  updateEnvStmt_sound env (.allocUninit a n false) henv hstep
                have h2 := ih _ _ henv'
                exact outcome_eqv_trans h1 h2
              · simp only [hcov, Bool.false_eq_true, ↓reduceIte, evalProg, evalStmt]
                have hstep : evalStmt st (.allocZero a n false) =
                    .ok { st with heap := st.heap.set a (FlatArr.mkZero n false) } := rfl
                exact ih _ _ (updateEnvStmt_sound env (.allocZero a n false) henv hstep)
          | true =>
              simp only [elideZeroFillAux, evalProg, evalStmt]
              have hstep : evalStmt st (.allocZero a n true) =
                  .ok { st with heap := st.heap.set a (FlatArr.mkZero n true) } := rfl
              exact ih _ _ (updateEnvStmt_sound env (.allocZero a n true) henv hstep)
      | fillZero a lo hi =>
          simp only [elideZeroFillAux]
          cases hna : env a with
          | none =>
              simp only [evalProg]
              cases hev : evalStmt st (.fillZero a lo hi) with
              | ok st' =>
                  exact ih env st' (updateEnvStmt_sound env (.fillZero a lo hi) henv hev)
              | trap r obs => exact outcome_eqv_refl _
          | some n =>
              by_cases hcond : hi ≤ n ∧ allWrittenBeforeFirstRead a n rest = true
              · have hcondb : (decide (hi ≤ n) && allWrittenBeforeFirstRead a n rest) = true := by
                  simp [hcond.1, hcond.2]
                simp only [hcondb, ↓reduceIte]
                obtain ⟨arr, harr, hlen, hsc⟩ := henv a n hna
                have hle : hi ≤ arr.len := hlen.symm ▸ hcond.1
                have hcov' : allWrittenBeforeFirstRead a arr.len rest = true := hlen.symm ▸ hcond.2
                have h1 := redundant_fill_zero_elide_sound st a lo hi rest arr harr hle hsc hcov'
                have h2 := ih env st henv
                exact outcome_eqv_trans h1 h2
              · have hcondb : (decide (hi ≤ n) && allWrittenBeforeFirstRead a n rest) = false := by
                  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
                  by_cases h1 : hi ≤ n
                  · right
                    cases h2 : allWrittenBeforeFirstRead a n rest
                    · rfl
                    · exact absurd ⟨h1, h2⟩ hcond
                  · left; exact h1
                simp only [hcondb, Bool.false_eq_true, ↓reduceIte, evalProg]
                cases hev : evalStmt st (.fillZero a lo hi) with
                | ok st' =>
                    exact ih env st' (updateEnvStmt_sound env (.fillZero a lo hi) henv hev)
                | trap r obs => exact outcome_eqv_refl _
      | allocUninit a n elemRc =>
          simp only [elideZeroFillAux, evalProg]
          cases hev : evalStmt st (.allocUninit a n elemRc) with
          | ok st' => exact ih _ st' (updateEnvStmt_sound env _ henv hev)
          | trap r obs => exact outcome_eqv_refl _
      | allocGarbage a n g elemRc =>
          simp only [elideZeroFillAux, evalProg]
          cases hev : evalStmt st (.allocGarbage a n g elemRc) with
          | ok st' => exact ih _ st' (updateEnvStmt_sound env _ henv hev)
          | trap r obs => exact outcome_eqv_refl _
      | store a idx val =>
          simp only [elideZeroFillAux, evalProg]
          cases hev : evalStmt st (.store a idx val) with
          | ok st' => exact ih _ st' (updateEnvStmt_sound env _ henv hev)
          | trap r obs => exact outcome_eqv_refl _
      | volatileStore a idx val =>
          simp only [elideZeroFillAux, evalProg]
          cases hev : evalStmt st (.volatileStore a idx val) with
          | ok st' => exact ih _ st' (updateEnvStmt_sound env _ henv hev)
          | trap r obs => exact outcome_eqv_refl _
      | load dst a idx =>
          simp only [elideZeroFillAux, evalProg]
          cases hev : evalStmt st (.load dst a idx) with
          | ok st' => exact ih _ st' (updateEnvStmt_sound env _ henv hev)
          | trap r obs => exact outcome_eqv_refl _
      | fillRange a lo hi f =>
          simp only [elideZeroFillAux, evalProg]
          cases hev : evalStmt st (.fillRange a lo hi f) with
          | ok st' => exact ih _ st' (updateEnvStmt_sound env _ henv hev)
          | trap r obs => exact outcome_eqv_refl _
      | strideFill a lo hi step f =>
          simp only [elideZeroFillAux, evalProg]
          cases hev : evalStmt st (.strideFill a lo hi step f) with
          | ok st' => exact ih _ st' (updateEnvStmt_sound env _ henv hev)
          | trap r obs => exact outcome_eqv_refl _
      | assign dst e =>
          simp only [elideZeroFillAux, evalProg]
          cases hev : evalStmt st (.assign dst e) with
          | ok st' => exact ih _ st' (updateEnvStmt_sound env _ henv hev)
          | trap r obs => exact outcome_eqv_refl _
      | emit e =>
          simp only [elideZeroFillAux, evalProg]
          cases hev : evalStmt st (.emit e) with
          | ok st' => exact ih _ st' (updateEnvStmt_sound env _ henv hev)
          | trap r obs => exact outcome_eqv_refl _
      | aliasEscape a idx =>
          simp only [elideZeroFillAux, evalProg]
          cases hev : evalStmt st (.aliasEscape a idx) with
          | ok st' => exact ih _ st' (updateEnvStmt_sound env _ henv hev)
          | trap r obs => exact outcome_eqv_refl _
      | branch cond tB fB =>
          simp only [elideZeroFillAux, evalProg]
          cases hev : evalStmt st (.branch cond tB fB) with
          | ok st' => exact ih _ st' (updateEnvStmt_sound env _ henv hev)
          | trap r obs => exact outcome_eqv_refl _

theorem elideZeroFillPass_sound (p : Prog) (st : State) :
    Outcome.Eqv (evalProg st p) (evalProg st (elideZeroFillPass p)) :=
  elideZeroFillAux_sound ArrLenEnv.empty p st (fun _ _ h => by cases h)

/-- Composed flat-array store optimization pipeline:
    Dead Store Elimination followed by Redundant Zero-Fill Elision. -/
def optFlatArrStorePass (p : Prog) : Prog :=
  elideZeroFillPass (dsePass p)

/-- **Main Theorem 7 (End-to-End Composed Pipeline Soundness)**: -/
theorem optFlatArrStorePass_sound (p : Prog) (st : State) :
    Outcome.Eqv (evalProg st p) (evalProg st (optFlatArrStorePass p)) :=
  outcome_eqv_trans (dsePass_sound p st) (elideZeroFillPass_sound (dsePass p) st)


/-! ============================================================================
    Part 5: Index-Coverage & Loop-Partition Algebra
            (Single Fill, Two-Way Split, Tiled Coverage, Reverse Fill,
             Surjective Permutation Fill, and Prefix-DP Recurrence)
    ============================================================================ -/

/-- Pattern 5.1: A single full-range `fillRange a 0 n f` covers `[0, n)`
    before any subsequent `tail`, so zero-fill is elidable for ANY `n` and `tail`. -/
theorem full_fillRange_elides_zero_fill (st : State) (a : ArrId) (n : Nat)
    (f : Nat → Int) (tail : Prog) :
    Outcome.Eqv
      (evalProg st (.allocZero a n false :: .fillRange a 0 n f :: tail))
      (evalProg st (.allocUninit a n false :: .fillRange a 0 n f :: tail)) := by
  apply zero_fill_elide_uninit_sound
  unfold allWrittenBeforeFirstRead
  cases n with
  | zero =>
      simp [allWrittenBeforeFirstRead.go, InitSet.coversRange]
  | succ k =>
      have h0 : InitSet.coversRange InitSet.empty (k + 1) = false := by
        simp [InitSet.coversRange, InitSet.empty]
      have hcov : InitSet.coversRange (InitSet.empty.insertRange 0 (k + 1)) (k + 1) = true := by
        rw [coversRange_iff]
        intro i hi
        simp [InitSet.insertRange, hi]
      cases tail with
      | nil => simp [allWrittenBeforeFirstRead.go, h0, trackInitStmt, hcov]
      | cons t ts => simp [allWrittenBeforeFirstRead.go, h0, trackInitStmt, hcov]

/-- Pattern 5.2: Two contiguous partitions `[0, m)` and `[m, n)` (with `m ≤ n`)
    cover `[0, n)` before any `tail`, so zero-fill is elidable! -/
theorem split_fillRange_elides_zero_fill (st : State) (a : ArrId) (m n : Nat)
    (f1 f2 : Nat → Int) (tail : Prog) (_hm : m ≤ n) :
    Outcome.Eqv
      (evalProg st (.allocZero a n false :: .fillRange a 0 m f1 :: .fillRange a m n f2 :: tail))
      (evalProg st (.allocUninit a n false :: .fillRange a 0 m f1 :: .fillRange a m n f2 :: tail)) := by
  apply zero_fill_elide_uninit_sound
  unfold allWrittenBeforeFirstRead
  cases n with
  | zero =>
      simp [allWrittenBeforeFirstRead.go, InitSet.coversRange]
  | succ k =>
      have h0 : InitSet.coversRange InitSet.empty (k + 1) = false := by
        simp [InitSet.coversRange, InitSet.empty]
      have hcov : InitSet.coversRange
          ((InitSet.empty.insertRange 0 m).insertRange m (k + 1)) (k + 1) = true := by
        rw [coversRange_iff]
        intro i hi
        simp only [InitSet.insertRange]
        by_cases him : m ≤ i
        · simp [him, hi]
        · have hlt : i < m := Nat.lt_of_not_le him
          simp [him, hlt]
      simp only [allWrittenBeforeFirstRead.go, h0, Bool.false_eq_true, ↓reduceIte, trackInitStmt]
      by_cases h1 : InitSet.coversRange (InitSet.empty.insertRange 0 m) (k + 1) = true
      · simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        cases tail with
        | nil => simp [allWrittenBeforeFirstRead.go, hcov]
        | cons t ts => simp [allWrittenBeforeFirstRead.go, hcov]

/-- Pattern 5.3: Multi-tile cache-blocked loop coverage with arbitrary tile size
    `B > 0` and remainder tail tile! -/
def tiledFillProg (a : ArrId) (n B : Nat) (f : Nat → Int) : Prog :=
  let rec go (fuel start : Nat) : Prog :=
    match fuel with
    | 0 => []
    | fuel' + 1 =>
        if start < n then
          let hi := min (start + B) n
          .fillRange a start hi f :: go fuel' hi
        else
          []
  go n 0

theorem tiledFillProg_go_covers (a : ArrId) (n B : Nat) (f : Nat → Int) (hB : B > 0) :
    ∀ fuel start (w : InitSet),
      (∀ i, i < start → w i = true) →
      start + fuel ≥ n →
      ∃ w', trackInitProg a w (tiledFillProg.go a n B f fuel start) = some w' ∧
            ∀ i, i < n → w' i = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro start w hw hge
      have hnotlt : ¬(start < n) := by omega
      refine ⟨w, ?_, ?_⟩
      · simp [tiledFillProg.go, trackInitProg]
      · intro i hi; exact hw i (Nat.lt_of_lt_of_le hi (Nat.le_of_not_lt hnotlt))
  | succ fuel' ih =>
      intro start w hw hge
      by_cases hlt : start < n
      · simp only [tiledFillProg.go, hlt, ↓reduceIte, trackInitProg, trackInitStmt]
        let hi := min (start + B) n
        have hw' : ∀ i, i < hi → (w.insertRange start hi) i = true := by
          intro i hii
          simp only [InitSet.insertRange]
          by_cases hs : start ≤ i
          · simp [hs, hii]
          · simp [hs, hw i (Nat.lt_of_not_le hs)]
        have hge' : hi + fuel' ≥ n := by omega
        exact ih hi (w.insertRange start hi) hw' hge'
      · refine ⟨w, ?_, ?_⟩
        · simp [tiledFillProg.go, hlt, trackInitProg]
        · intro i hi; exact hw i (Nat.lt_of_lt_of_le hi (Nat.le_of_not_lt hlt))

/-- Helper: if `trackInitProg a w p = some w'` and `∀ i < n, w' i = true`,
    then `allWrittenBeforeFirstRead.go a n w (p ++ tail) = true`. -/
theorem trackInitProg_implies_allWritten (a : ArrId) (n : Nat) (p tail : Prog) (w w' : InitSet)
    (htr : trackInitProg a w p = some w')
    (hcov : ∀ i, i < n → w' i = true) :
    allWrittenBeforeFirstRead.go a n w (p ++ tail) = true := by
  induction p generalizing w with
  | nil =>
      simp only [trackInitProg] at htr
      injection htr with hw; subst hw
      have hc : InitSet.coversRange w n = true := (coversRange_iff w n).mpr hcov
      cases tail with
      | nil => simp [allWrittenBeforeFirstRead.go, hc]
      | cons t ts => simp [allWrittenBeforeFirstRead.go, hc]
  | cons s rest ih =>
      simp only [trackInitProg] at htr
      cases hs : trackInitStmt a w s with
      | none => simp [hs] at htr
      | some wm =>
          simp only [hs] at htr
          simp only [List.cons_append, allWrittenBeforeFirstRead.go]
          by_cases hc : InitSet.coversRange w n = true
          · simp [hc]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte, hs]
            exact ih wm htr

/-- **Theorem 5.3 (Tiled Fill Zero-Fill Elision)**:
    For ANY length `n`, ANY positive tile size `B > 0`, and ANY continuation `tail`,
    cache-tiled fill of `0..n` elides zero-fill cleanly. -/
theorem tiled_fill_elides_zero_fill (st : State) (a : ArrId) (n B : Nat)
    (f : Nat → Int) (tail : Prog) (hB : B > 0) :
    Outcome.Eqv
      (evalProg st (.allocZero a n false :: (tiledFillProg a n B f ++ tail)))
      (evalProg st (.allocUninit a n false :: (tiledFillProg a n B f ++ tail))) := by
  apply zero_fill_elide_uninit_sound
  obtain ⟨w', htr, hcov⟩ := tiledFillProg_go_covers a n B f hB n 0 InitSet.empty
    (fun _ h => absurd h (Nat.not_lt_zero _)) (by omega)
  exact trackInitProg_implies_allWritten a n (tiledFillProg a n B f) tail InitSet.empty w' htr hcov

/-- Pattern 5.4: Reverse-order unrolled pointwise stores `n-1, n-2, ..., 0`. -/
def reverseUnrolledStores (a : ArrId) (valAt : Nat → Expr) : Nat → Prog
  | 0 => []
  | k + 1 => .store a k (valAt k) :: reverseUnrolledStores a valAt k

theorem reverseUnrolledStores_covers (a : ArrId) (valAt : Nat → Expr) (n : Nat) (w : InitSet) :
    ∃ w', trackInitProg a w (reverseUnrolledStores a valAt n) = some w' ∧
          ∀ i, i < n → w' i = true := by
  induction n generalizing w with
  | zero =>
      exact ⟨w, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
      simp only [reverseUnrolledStores, trackInitProg, trackInitStmt, ↓reduceIte]
      obtain ⟨w', htr, hcov⟩ := ih (w.insert k)
      refine ⟨w', htr, ?_⟩
      intro i hi
      by_cases hik : i = k
      · subst i
        have hmono : ∀ m (u u' : InitSet),
            trackInitProg a u (reverseUnrolledStores a valAt m) = some u' →
            u k = true → u' k = true := by
          intro m
          induction m with
          | zero =>
              intro u u' h hu
              simp [reverseUnrolledStores, trackInitProg] at h
              subst h; exact hu
          | succ m' ihm =>
              intro u u' h hu
              simp only [reverseUnrolledStores, trackInitProg, trackInitStmt, ↓reduceIte] at h
              apply ihm (u.insert m') u' h
              simp only [InitSet.insert]
              split <;> simp [hu]
        exact hmono k (w.insert k) w' htr (by simp [InitSet.insert])
      · exact hcov i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hik)

theorem reverse_unrolled_stores_elides_zero_fill (st : State) (a : ArrId) (n : Nat)
    (valAt : Nat → Expr) (tail : Prog) :
    Outcome.Eqv
      (evalProg st (.allocZero a n false :: (reverseUnrolledStores a valAt n ++ tail)))
      (evalProg st (.allocUninit a n false :: (reverseUnrolledStores a valAt n ++ tail))) := by
  apply zero_fill_elide_uninit_sound
  obtain ⟨w', htr, hcov⟩ := reverseUnrolledStores_covers a valAt n InitSet.empty
  exact trackInitProg_implies_allWritten a n (reverseUnrolledStores a valAt n) tail
    InitSet.empty w' htr hcov

/-- Pattern 5.5: Arbitrary surjective index-permutation store sequence. -/
def permStoreProg (a : ArrId) (idxs : List Nat) (valAt : Nat → Expr) : Prog :=
  idxs.map (fun idx => .store a idx (valAt idx))

theorem permStoreProg_covers (a : ArrId) (idxs : List Nat) (valAt : Nat → Expr) (w : InitSet) :
    ∃ w', trackInitProg a w (permStoreProg a idxs valAt) = some w' ∧
          ∀ i, (w i = true ∨ i ∈ idxs) → w' i = true := by
  induction idxs generalizing w with
  | nil =>
      refine ⟨w, rfl, ?_⟩
      intro i h
      cases h with
      | inl hw => exact hw
      | inr hmem => cases hmem
  | cons idx rest ih =>
      simp only [permStoreProg, List.map_cons, trackInitProg, trackInitStmt, ↓reduceIte]
      obtain ⟨w', htr, hcov⟩ := ih (w.insert idx)
      refine ⟨w', htr, ?_⟩
      intro i h
      apply hcov i
      cases h with
      | inl hw =>
          left
          simp only [InitSet.insert]
          split <;> simp [hw]
      | inr hmem =>
          cases hmem with
          | head => left; simp [InitSet.insert]
          | tail _ htail => right; exact htail

theorem surjective_perm_stores_elides_zero_fill (st : State) (a : ArrId) (n : Nat)
    (idxs : List Nat) (valAt : Nat → Expr) (tail : Prog)
    (hsurj : ∀ i, i < n → i ∈ idxs) :
    Outcome.Eqv
      (evalProg st (.allocZero a n false :: (permStoreProg a idxs valAt ++ tail)))
      (evalProg st (.allocUninit a n false :: (permStoreProg a idxs valAt ++ tail))) := by
  apply zero_fill_elide_uninit_sound
  obtain ⟨w', htr, hcov⟩ := permStoreProg_covers a idxs valAt InitSet.empty
  exact trackInitProg_implies_allWritten a n (permStoreProg a idxs valAt) tail
    InitSet.empty w' htr (fun i hi => hcov i (Or.inr (hsurj i hi)))

/-- Pattern 5.6: Prefix-DP initialization (`a[0] := 1`, then for `k = 1..n-1`,
    read `r0 := a[k-1]` and write `a[k] := r0 + k`). -/
def prefixDpStep (a : ArrId) (k : Nat) : Prog :=
  [.load 0 a (k - 1), .store a k (.add (.reg 0) (.const (Int.ofNat k)))]

def prefixDpTail (a : ArrId) (start : Nat) : Nat → Prog
  | 0 => []
  | rem + 1 => prefixDpStep a start ++ prefixDpTail a (start + 1) rem

def prefixDpProg (a : ArrId) (n : Nat) : Prog :=
  match n with
  | 0 => []
  | k + 1 => .store a 0 (.const 1) :: prefixDpTail a 1 k

theorem prefixDpTail_covers (a : ArrId) (rem start : Nat) (w : InitSet)
    (hstart : start ≥ 1)
    (hw : ∀ i, i < start → w i = true) :
    ∃ w', trackInitProg a w (prefixDpTail a start rem) = some w' ∧
          ∀ i, i < start + rem → w' i = true := by
  induction rem generalizing start w with
  | zero =>
      exact ⟨w, rfl, fun i hi => hw i (by omega)⟩
  | succ rem' ih =>
      have hprev : w (start - 1) = true := hw (start - 1) (by omega)
      simp only [prefixDpTail, prefixDpStep, List.cons_append, List.nil_append,
        trackInitProg, trackInitStmt, ↓reduceIte, hprev]
      have hw' : ∀ i, i < start + 1 → (w.insert start) i = true := by
        intro i hi
        simp only [InitSet.insert]
        by_cases heq : i = start
        · simp [heq]
        · simp [heq, hw i (by omega)]
      obtain ⟨w', htr, hcov⟩ := ih (start + 1) (w.insert start) (by omega) hw'
      exact ⟨w', htr, fun i hi => hcov i (by omega)⟩

theorem prefix_dp_elides_zero_fill (st : State) (a : ArrId) (n : Nat) (tail : Prog) :
    Outcome.Eqv
      (evalProg st (.allocZero a n false :: (prefixDpProg a n ++ tail)))
      (evalProg st (.allocUninit a n false :: (prefixDpProg a n ++ tail))) := by
  apply zero_fill_elide_uninit_sound
  cases n with
  | zero =>
      cases tail with
      | nil => simp [prefixDpProg, allWrittenBeforeFirstRead, allWrittenBeforeFirstRead.go, InitSet.coversRange]
      | cons t ts => simp [prefixDpProg, allWrittenBeforeFirstRead, allWrittenBeforeFirstRead.go, InitSet.coversRange]
  | succ k =>
      have hcov0 : ∀ i, i < 1 → (InitSet.empty.insert 0) i = true := by
        intro i hi
        have : i = 0 := by omega
        subst this; simp [InitSet.insert]
      obtain ⟨w', htr, hcov⟩ := prefixDpTail_covers a k 1 (InitSet.empty.insert 0) (by omega) hcov0
      have htrFull : trackInitProg a InitSet.empty (prefixDpProg a (k + 1)) = some w' := by
        simp only [prefixDpProg, trackInitProg, trackInitStmt, ↓reduceIte]
        exact htr
      exact trackInitProg_implies_allWritten a (k + 1) (prefixDpProg a (k + 1)) tail
        InitSet.empty w' htrFull (fun i hi => hcov i (by omega))


/-! ============================================================================
    Part 6: Constructive Negative Counterexamples & Boundary Theorems
            Proving Every Side Condition Is Strictly Necessary
    ============================================================================ -/

/-- Helper to extract the observable event list from an `Outcome`. -/
def Outcome.getObs : Outcome → List ObsEvent
  | .ok st => st.obs
  | .trap _ obs => obs

/-- Helper to check whether an `Outcome` trapped. -/
def Outcome.isTrap : Outcome → Bool
  | .ok _ => false
  | .trap _ _ => true

/-- **Counterexample 1 (Missing Single Element Gap `0..n-1` on Length `n`)**:
    Filling `[0, 3)` on a length-4 array leaves index `3` unwritten.
    Reading `a[3]` emits `0` under `allocZero`, but emits `42` under `allocGarbage`
    (and traps with `uninitRead` under `allocUninit`). -/
theorem cex1_missing_last_element_distinguishes_zero_vs_garbage :
    let prog (alloc : Stmt) : Prog :=
      [alloc, .fillRange 0 0 3 (fun i => Int.ofNat i), .load 0 0 3, .emit (.reg 0)]
    (evalProg State.empty (prog (.allocZero 0 4 false))).getObs ≠
    (evalProg State.empty (prog (.allocGarbage 0 4 (fun _ => 42) false))).getObs := by
  decide

theorem cex1b_missing_last_element_traps_uninit :
    let prog (alloc : Stmt) : Prog :=
      [alloc, .fillRange 0 0 3 (fun i => Int.ofNat i), .load 0 0 3, .emit (.reg 0)]
    (evalProg State.empty (prog (.allocZero 0 4 false))).isTrap = false ∧
    (evalProg State.empty (prog (.allocUninit 0 4 false))).isTrap = true := by
  decide

/-- **Counterexample 2 (Strided Fill `step = 2` Leaves Odd Indices Unwritten)**: -/
theorem cex2_strided_fill_leaves_gap :
    let prog (alloc : Stmt) : Prog :=
      [alloc, .strideFill 0 0 4 2 (fun _ => 7), .load 0 0 1, .emit (.reg 0)]
    (evalProg State.empty (prog (.allocZero 0 4 false))).getObs ≠
    (evalProg State.empty (prog (.allocGarbage 0 4 (fun _ => 99) false))).getObs := by
  decide

/-- **Counterexample 3 (Read-Before-Write / Accumulator `a[i] := a[i] + 1`)**: -/
theorem cex3_read_before_write_accumulator :
    let body : Prog :=
      [ .load 0 0 0, .store 0 0 (.add (.reg 0) (.const 1)),
        .load 1 0 1, .store 0 1 (.add (.reg 1) (.const 1)),
        .load 2 0 0, .emit (.reg 2) ]
    (evalProg State.empty (.allocZero 0 2 false :: body)).getObs ≠
    (evalProg State.empty (.allocGarbage 0 2 (fun _ => 99) false :: body)).getObs := by
  decide

/-- **Counterexample 4 (One-Branch-Only Overwrite in `branch`)**: -/
theorem cex4_one_branch_only_overwrite_unsound :
    let orig : Prog :=
      [ .allocZero 0 2 false,
        .store 0 0 (.const 10),
        .branch (.const 0) [.store 0 0 (.const 20)] [],
        .load 0 0 0, .emit (.reg 0) ]
    let badOpt : Prog :=
      [ .allocZero 0 2 false,
        .branch (.const 0) [.store 0 0 (.const 20)] [],
        .load 0 0 0, .emit (.reg 0) ]
    (evalProg State.empty orig).getObs ≠ (evalProg State.empty badOpt).getObs := by
  decide

/-- **Counterexample 5 (Intervening Read Prevents Dead Store Elimination)**: -/
theorem cex5_intervening_read_prevents_dse :
    let orig : Prog :=
      [ .allocZero 0 2 false,
        .store 0 0 (.const 10),
        .load 0 0 0,
        .store 0 0 (.const 20),
        .emit (.reg 0) ]
    let badOpt : Prog :=
      [ .allocZero 0 2 false,
        .load 0 0 0,
        .store 0 0 (.const 20),
        .emit (.reg 0) ]
    (evalProg State.empty orig).getObs ≠ (evalProg State.empty badOpt).getObs := by
  decide

/-- **Counterexample 6 (Alias / Escape Observer Before Overwrite)**: -/
theorem cex6_alias_escape_prevents_dse :
    let orig : Prog :=
      [ .allocZero 0 2 false,
        .store 0 0 (.const 10),
        .aliasEscape 0 0,
        .store 0 0 (.const 20) ]
    let badOpt : Prog :=
      [ .allocZero 0 2 false,
        .aliasEscape 0 0,
        .store 0 0 (.const 20) ]
    (evalProg State.empty orig).getObs ≠ (evalProg State.empty badOpt).getObs := by
  decide

/-- **Counterexample 7 (RC Element Drop Side Effect `elemRc = true`)**: -/
theorem cex7_rc_element_drop_prevents_dse :
    let orig : Prog :=
      [ .allocZero 0 2 true,
        .store 0 0 (.const 10),
        .store 0 0 (.const 20) ]
    let badOpt : Prog :=
      [ .allocZero 0 2 true,
        .store 0 0 (.const 20) ]
    (evalProg State.empty orig).getObs ≠ (evalProg State.empty badOpt).getObs := by
  decide

/-- **Counterexample 8 (`@cryptosafe` / Volatile Store Must Not Be Eliminated)**: -/
theorem cex8_volatile_store_prevents_dse :
    let orig : Prog :=
      [ .allocZero 0 2 false,
        .volatileStore 0 0 (.const 0),
        .store 0 0 (.const 20) ]
    let badOpt : Prog :=
      [ .allocZero 0 2 false,
        .store 0 0 (.const 20) ]
    (evalProg State.empty orig).getObs ≠ (evalProg State.empty badOpt).getObs := by
  decide

/-- **Counterexample 9 (Out-of-Bounds First Store Trap Preservation)**: -/
theorem cex9_oob_first_store_trap_must_be_preserved :
    let orig : Prog :=
      [ .allocZero 0 2 false,
        .store 0 5 (.const 10),
        .store 0 0 (.const 20) ]
    let badOpt : Prog :=
      [ .allocZero 0 2 false,
        .store 0 0 (.const 20) ]
    (evalProg State.empty orig).isTrap = true ∧
    (evalProg State.empty badOpt).isTrap = false := by
  decide


/-! ============================================================================
    Part 7: Executable Kernel Witnesses for Optimizer Passes
    ============================================================================ -/

/-- Projection lemma: `Outcome.Eqv` implies identical observable event traces. -/
theorem outcome_eqv_getObs {o1 o2 : Outcome} (h : Outcome.Eqv o1 o2) :
    o1.getObs = o2.getObs := by
  cases o1 <;> cases o2
  · exact h.2.1
  · exact False.elim h
  · exact False.elim h
  · exact h.2

def witness1Prog : Prog :=
  [ .allocZero 0 4 false,
    .store 0 1 (.const 111),
    .store 0 2 (.const 222),
    .load 0 0 2,
    .branch (.reg 0)
      [.store 0 1 (.const 333)]
      [.fillRange 0 0 4 (fun _ => 444)],
    .load 1 0 1,
    .emit (.reg 1) ]

/-- Witness 1: `dsePass` eliminates a dead store across disjoint writes/reads
    and conditional branches where both arms overwrite the slot, while
    preserving the exact observable output `[.emit 333]`. -/
theorem witness_dse_pass_eliminates_dead_store :
    (dsePass witness1Prog).length = 6 ∧
    (evalProg State.empty witness1Prog).getObs = [.emit 333] ∧
    (evalProg State.empty witness1Prog).getObs =
      (evalProg State.empty (dsePass witness1Prog)).getObs := by
  refine ⟨?_, ?_, outcome_eqv_getObs (dsePass_sound witness1Prog State.empty)⟩
  · simp [witness1Prog, dsePass, dsePassAux, updateEnvStmt, ArrLenEnv.set,
      mustOverwriteBeforeRead, progSlotStatus, stmtSlotStatus]
  · simp [witness1Prog, evalProg, evalStmt, evalExpr, State.empty, Heap.set,
      RegFile.set, FlatArr.mkZero, FlatArr.writeSlot, Outcome.getObs]

def witness2Prog : Prog :=
  [ .allocZero 0 4 false,
    .fillZero 0 0 4,
    .fillRange 0 0 2 (fun i => Int.ofNat (i + 10)),
    .fillRange 0 2 4 (fun i => Int.ofNat (i + 20)),
    .load 0 0 0, .emit (.reg 0),
    .load 1 0 3, .emit (.reg 1) ]

/-- Witness 2: `elideZeroFillPass` converts `allocZero` to `allocUninit` when
    followed by a 2-segment covering fill, AND deletes a redundant `fillZero`,
    preserving the exact observable output `[.emit 10, .emit 23]`. -/
theorem witness_zero_fill_elide_pass :
    (elideZeroFillPass witness2Prog).length = 7 ∧
    (evalProg State.empty witness2Prog).getObs = [.emit 10, .emit 23] ∧
    (evalProg State.empty witness2Prog).getObs =
      (evalProg State.empty (elideZeroFillPass witness2Prog)).getObs := by
  refine ⟨?_, ?_, outcome_eqv_getObs (elideZeroFillPass_sound witness2Prog State.empty)⟩
  · simp [witness2Prog, elideZeroFillPass, elideZeroFillAux, updateEnvStmt, ArrLenEnv.set,
      allWrittenBeforeFirstRead, allWrittenBeforeFirstRead.go, trackInitStmt,
      InitSet.coversRange, InitSet.insertRange, InitSet.empty]
  · simp [witness2Prog, evalProg, evalStmt, evalExpr, State.empty, Heap.set,
      RegFile.set, FlatArr.mkZero, FlatArr.fillRangeData, Outcome.getObs]

def witness3Prog : Prog :=
  [ .allocZero 0 2 false,
    .store 0 0 (.const 999),
    .store 0 0 (.const 1),
    .load 0 0 0,
    .store 0 1 (.add (.reg 0) (.const 2)),
    .load 1 0 1,
    .emit (.reg 1) ]

/-- Witness 3: Composed `optFlatArrStorePass` eliminates both dead stores and
    redundant zero-fill on a prefix-DP initialization program, preserving
    the exact observable output `[.emit 3]`. -/
theorem witness_composed_opt_pass_prefix_dp :
    (optFlatArrStorePass witness3Prog).length = 6 ∧
    (evalProg State.empty witness3Prog).getObs = [.emit 3] ∧
    (evalProg State.empty witness3Prog).getObs =
      (evalProg State.empty (optFlatArrStorePass witness3Prog)).getObs := by
  refine ⟨?_, by decide, outcome_eqv_getObs (optFlatArrStorePass_sound witness3Prog State.empty)⟩
  have hdse : dsePass witness3Prog =
      [ .allocZero 0 2 false,
        .store 0 0 (.const 1),
        .load 0 0 0,
        .store 0 1 (.add (.reg 0) (.const 2)),
        .load 1 0 1,
        .emit (.reg 1) ] := by
    simp [witness3Prog, dsePass, dsePassAux, updateEnvStmt, ArrLenEnv.set,
      mustOverwriteBeforeRead, progSlotStatus, stmtSlotStatus]
  simp only [optFlatArrStorePass, hdse]
  simp [elideZeroFillPass, elideZeroFillAux,
    allWrittenBeforeFirstRead, allWrittenBeforeFirstRead.go, trackInitStmt,
    InitSet.coversRange, InitSet.insert, InitSet.empty]

/-- Witness 4: Negative safety witness — `dsePass` refuses to eliminate an
    RC-element store (`elemRc = true`) and `elideZeroFillPass` refuses to elide
    zero-fill when an element is missed. -/
theorem witness_passes_fail_closed_on_unsafe_programs :
    let pRc : Prog := [.allocZero 0 2 true, .store 0 0 (.const 10), .store 0 0 (.const 20)]
    let pGap : Prog := [.allocZero 0 4 false, .fillRange 0 0 3 (fun _ => 1), .load 0 0 3]
    (dsePass pRc).length = 3 ∧
    (elideZeroFillPass pGap).length = 3 ∧
    allWrittenBeforeFirstRead 0 4 [.fillRange 0 0 3 (fun _ => 1), .load 0 0 3] = false := by
  refine ⟨?_, ?_, ?_⟩
  · simp [dsePass, dsePassAux, updateEnvStmt, ArrLenEnv.set]
  · simp [elideZeroFillPass, elideZeroFillAux,
      allWrittenBeforeFirstRead, allWrittenBeforeFirstRead.go, trackInitStmt,
      InitSet.coversRange, InitSet.insertRange, InitSet.empty]
  · simp [allWrittenBeforeFirstRead, allWrittenBeforeFirstRead.go, trackInitStmt,
      InitSet.coversRange, InitSet.insertRange, InitSet.empty]

end ZedVerify.DeadFlatArrStoreElimSound
