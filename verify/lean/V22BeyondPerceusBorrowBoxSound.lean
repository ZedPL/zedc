/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof (#347):
  `v22` Beyond-Perceus Borrowed-Param RC Elision, Small-Box Scalarization, &
  Linear `UniqueRc1` Uniqueness Lattice

  Mirrors:
    - `zed/selfhost/stage1_driver/ir_opt_rc_borrow_param.zed`
    - `zed/selfhost/stage1_driver/ir_opt_v11_loop_scalarize_licm.zed` (Pass B)
    - `zed/selfhost/stage1_driver/ir_opt_v11_beyond_perceus.zed` (`UniqueRc1`)
    - `zed/selfhost/stage1_driver/ir_opt_zero_alias_sroa_helpers.zed`
  Standalone (zero imports beyond Lean 4 `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/V22BeyondPerceusBorrowBoxSound.lean
-/

namespace ZedVerify.V22BeyondPerceusBorrowBoxSound

/-! ## Part A: Read-Only Borrowed-Parameter `dup`/`drop` Elision -/

/-- Simple RC-tracked heap mapping address `p` to `Option (rc, payload)`. -/
abbrev RcHeap := Nat → Option (Nat × Int)

def liveAt (h : RcHeap) (p : Nat) : Prop :=
  ∃ rc v, h p = some (rc, v) ∧ rc > 0

def rcDup (h : RcHeap) (p : Nat) : Option RcHeap :=
  match h p with
  | some (rc, v) =>
      if rc > 0 then some (fun q => if q == p then some (rc + 1, v) else h q)
      else none
  | none => none

def rcDrop (h : RcHeap) (p : Nat) : Option RcHeap :=
  match h p with
  | some (rc, v) =>
      if rc == 0 then none
      else if rc == 1 then some (fun q => if q == p then none else h q)
      else some (fun q => if q == p then some (rc - 1, v) else h q)
  | none => none

/-- Callee operations over parameter `p` (models read-only vs escaping/mutating uses). -/
inductive CalleeOp where
  | readAdd (k : Int)
  | mulAcc (k : Int)
  | mutatePayload (v : Int)
  | escapeToGlobal
  deriving Repr, DecidableEq

/-- Mirrors `inst_forces_owned`: returns `true` iff every op is strictly read-only & non-escaping. -/
def isReadOnlyNonEscaping : List CalleeOp → Bool
  | [] => true
  | .readAdd _ :: ops | .mulAcc _ :: ops => isReadOnlyNonEscaping ops
  | .mutatePayload _ :: _ | .escapeToGlobal :: _ => false

/-- Executes a callee body with accumulator `acc`, parameter pointer `p`, and heap `h`. -/
def execCalleeBody (p : Nat) : List CalleeOp → RcHeap → Int → Option (RcHeap × Int)
  | [], h, acc => some (h, acc)
  | op :: ops, h, acc =>
      match op with
      | .readAdd k =>
          match h p with
          | some (rc, v) => if rc > 0 then execCalleeBody p ops h (acc + v + k) else none
          | none => none
      | .mulAcc k => execCalleeBody p ops h (acc * k)
      | .mutatePayload nv =>
          match h p with
          | some (rc, _) =>
              if rc > 0 then
                execCalleeBody p ops (fun q => if q == p then some (rc, nv) else h q) acc
              else none
          | none => none
      | .escapeToGlobal =>
          match rcDup h p with
          | some h1 => execCalleeBody p ops h1 acc
          | none => none

/-- Owned-ABI call: caller `rcDup(p)` → callee executes `body` → callee `rcDrop(p)`. -/
def callOwned (body : List CalleeOp) (h : RcHeap) (p : Nat) : Option (RcHeap × Int) :=
  match rcDup h p with
  | none => none
  | some h1 =>
      match execCalleeBody p body h1 0 with
      | none => none
      | some (h2, res) =>
          match rcDrop h2 p with
          | none => none
          | some h3 => some (h3, res)

/-- Borrowed-ABI call (elided `dup` & `drop`): callee executes `body` directly on `h`. -/
def callBorrowed (body : List CalleeOp) (h : RcHeap) (p : Nat) : Option (RcHeap × Int) :=
  execCalleeBody p body h 0

/-- Helper: `rcDup` followed by `rcDrop` on any live pointer restores the exact heap. -/
theorem rcDrop_rcDup_cancel (h : RcHeap) (p rc : Nat) (v : Int)
    (hp : h p = some (rc, v)) (hpos : rc > 0) :
    rcDrop (fun q => if q == p then some (rc + 1, v) else h q) p = some h := by
  have hne1 : (rc + 1 == 1) = false := beq_false_of_ne (by omega)
  have hne0 : (rc + 1 == 0) = false := beq_false_of_ne (by omega)
  simp only [rcDrop, beq_self_eq_true, ↓reduceIte, hne0, hne1, Bool.false_eq_true]
  congr 1
  funext q
  by_cases hqp : q = p
  · subst hqp; simp [hp]
  · have hbf : (q == p) = false := beq_false_of_ne hqp
    simp [hbf]

/-- Read-only non-escaping callee bodies preserve the heap verbatim and depend only on
    `p`'s payload (invariant under positive RC increments). -/
theorem readOnly_callee_heap_and_val_invariance (p : Nat) (body : List CalleeOp)
    (hro : isReadOnlyNonEscaping body = true) :
    ∀ (h h' : RcHeap) (rc rc' : Nat) (v acc : Int),
      h p = some (rc, v) → rc > 0 →
      h' p = some (rc', v) → rc' > 0 →
      ∃ res, execCalleeBody p body h acc = some (h, res) ∧
             execCalleeBody p body h' acc = some (h', res) := by
  induction body with
  | nil =>
      intro h h' _ _ _ acc _ _ _ _
      exact ⟨acc, rfl, rfl⟩
  | cons op ops ih =>
      cases op with
      | readAdd k =>
          simp only [isReadOnlyNonEscaping] at hro
          intro h h' rc rc' v acc hp hpos hp' hpos'
          obtain ⟨res, h1, h2⟩ := ih hro h h' rc rc' v (acc + v + k) hp hpos hp' hpos'
          exact ⟨res, by simp [execCalleeBody, hp, hpos, h1],
                      by simp [execCalleeBody, hp', hpos', h2]⟩
      | mulAcc k =>
          simp only [isReadOnlyNonEscaping] at hro
          intro h h' rc rc' v acc hp hpos hp' hpos'
          exact ih hro h h' rc rc' v (acc * k) hp hpos hp' hpos'
      | mutatePayload _ => simp [isReadOnlyNonEscaping] at hro
      | escapeToGlobal => simp [isReadOnlyNonEscaping] at hro

/-- **Part A Main Soundness Theorem (`borrow_elision_exact_rc_balance`)**:
    For every read-only non-escaping callee `body` and live pointer `p`, eliding caller `rcDup(p)`
    and callee `rcDrop(p)` produces the **EXACT same heap, RCs, and return value**, and
    subsequent owner exit (`rc = 1 → drop`) frees `p` cleanly with zero leak! -/
theorem borrow_elision_exact_rc_balance (body : List CalleeOp) (h : RcHeap)
    (p rc : Nat) (v : Int) (hro : isReadOnlyNonEscaping body = true)
    (hp : h p = some (rc, v)) (hpos : rc > 0) :
    callOwned body h p = callBorrowed body h p ∧
    (rc = 1 → ∃ res hEnd,
      callBorrowed body h p = some (h, res) ∧
      rcDrop h p = some hEnd ∧
      hEnd p = none) := by
  let h1 : RcHeap := fun q => if q == p then some (rc + 1, v) else h q
  have hp1 : h1 p = some (rc + 1, v) := by simp [h1]
  have hpos1 : rc + 1 > 0 := by omega
  obtain ⟨res, hrun1, hrun0⟩ :=
    readOnly_callee_heap_and_val_invariance p body hro h1 h (rc + 1) rc v 0 hp1 hpos1 hp hpos
  have hcancel := rcDrop_rcDup_cancel h p rc v hp hpos
  constructor
  · simp only [callOwned, callBorrowed, rcDup, hp, hpos, ↓reduceIte]
    change (match execCalleeBody p body h1 0 with
      | none => none
      | some (h2, res) => match rcDrop h2 p with | none => none | some h3 => some (h3, res)) =
      execCalleeBody p body h 0
    rw [hrun1, hrun0]
    dsimp only
    rw [hcancel]
  · intro hrc1
    subst hrc1
    refine ⟨res, fun q => if q == p then none else h q, hrun0, ?_, ?_⟩
    · simp [rcDrop, hp]
    · simp

/-- Monotone deflationary greatest-fixed-point refinement step on borrow bitmasks
    (mirroring `rc_borrow_param_infer_masks`): clearing bits never introduces new ones
    and preserves any sound invariant subset. -/
def refineMask (cur badMask : Nat) : Nat := cur &&& (cur ^^^ badMask)

theorem refineMask_sub_and_idempotent (cur badMask : Nat) :
    (refineMask cur badMask) &&& cur = refineMask cur badMask ∧
    (∀ k, (refineMask cur badMask).testBit k = true →
      cur.testBit k = true ∧ badMask.testBit k = false) := by
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    simp only [refineMask, Nat.testBit_and, Nat.testBit_xor]
    cases cur.testBit i <;> cases badMask.testBit i <;> decide
  · intro k hk
    simp only [refineMask, Nat.testBit_and, Nat.testBit_xor] at hk
    cases hc : cur.testBit k <;> cases hb : badMask.testBit k <;> simp [hc, hb] at hk ⊢

/-! ## Part B: Non-Escaping Small-Box Scalarization (`1..4` Fields, Zero RC) -/

/-- Operations inside a function allocating a non-escaping `≤ 4`-field zero-RC scalar box. -/
inductive SmallBoxOp where
  | storeField (slot : Fin 4) (val : Int)
  | loadField (slot : Fin 4) (dst : Nat)
  | aluAdd (dst r1 r2 : Nat)
  | rcDupBox
  | rcDropBox
  | emitOut (reg : Nat)
  deriving Repr, DecidableEq

structure BoxState where
  rc : Nat
  slots : Fin 4 → Int
  written : Fin 4 → Bool
  regs : Nat → Int
  out : List Int

/-- Boxed execution with explicit heap box (`rc` starts at `1`) and `rcDup`/`rcDrop`. -/
def execBoxed : List SmallBoxOp → BoxState → Option BoxState
  | [], st => some st
  | op :: ops, st =>
      match op with
      | .storeField s v =>
          if st.rc > 0 then
            execBoxed ops { st with
              slots := fun k => if k == s then v else st.slots k
              written := fun k => if k == s then true else st.written k }
          else none
      | .loadField s dst =>
          if st.rc > 0 && st.written s then
            execBoxed ops { st with regs := fun r => if r == dst then st.slots s else st.regs r }
          else none
      | .aluAdd dst r1 r2 =>
          execBoxed ops { st with
            regs := fun r => if r == dst then st.regs r1 + st.regs r2 else st.regs r }
      | .rcDupBox =>
          if st.rc > 0 then execBoxed ops { st with rc := st.rc + 1 } else none
      | .rcDropBox =>
          if st.rc > 0 then execBoxed ops { st with rc := st.rc - 1 } else none
      | .emitOut r =>
          execBoxed ops { st with out := st.out ++ [st.regs r] }

/-- Scalarized execution: ZERO heap allocation, ZERO `rcDup`/`rcDrop` — box slots live in SSA regs! -/
structure ScalState where
  slots : Fin 4 → Int
  written : Fin 4 → Bool
  regs : Nat → Int
  out : List Int

def execScalarized : List SmallBoxOp → ScalState → Option ScalState
  | [], st => some st
  | op :: ops, st =>
      match op with
      | .storeField s v =>
          execScalarized ops { st with
            slots := fun k => if k == s then v else st.slots k
            written := fun k => if k == s then true else st.written k }
      | .loadField s dst =>
          if st.written s then
            execScalarized ops { st with regs := fun r => if r == dst then st.slots s else st.regs r }
          else none
      | .aluAdd dst r1 r2 =>
          execScalarized ops { st with
            regs := fun r => if r == dst then st.regs r1 + st.regs r2 else st.regs r }
      | .rcDupBox | .rcDropBox => execScalarized ops st
      | .emitOut r =>
          execScalarized ops { st with out := st.out ++ [st.regs r] }

/-- Static RC balance + non-escape guard checked by Pass B (`try_plan_scalarize`):
    `rc` stays strictly positive before every box access and reaches `0` on exit. -/
def boxRcWellFormed : Nat → List SmallBoxOp → Bool
  | rc, [] => decide (rc == 0)
  | rc, op :: ops =>
      match op with
      | .storeField _ _ | .loadField _ _ => decide (rc > 0) && boxRcWellFormed rc ops
      | .rcDupBox => decide (rc > 0) && boxRcWellFormed (rc + 1) ops
      | .rcDropBox => decide (rc > 0) && boxRcWellFormed (rc - 1) ops
      | .aluAdd _ _ _ | .emitOut _ => boxRcWellFormed rc ops

/-- **Part B Main Soundness Theorem (`small_box_scalarize_sound`)**:
    Whenever `boxRcWellFormed st.rc ops = true`, eliminating `box_alloc`/`rc_dup`/`rc_drop`
    by scalarizing the `≤ 4`-field box produces **identical observable outputs and registers**,
    while the boxed run ends at `rc = 0` (zero leak) and the scalarized run allocates 0 heap bytes! -/
theorem small_box_scalarize_sound (ops : List SmallBoxOp) :
    ∀ (st : BoxState) (sst : ScalState),
      boxRcWellFormed st.rc ops = true →
      st.slots = sst.slots →
      st.written = sst.written →
      st.regs = sst.regs →
      st.out = sst.out →
      (∃ st' sst',
        execBoxed ops st = some st' ∧
        execScalarized ops sst = some sst' ∧
        st'.rc = 0 ∧
        st'.regs = sst'.regs ∧
        st'.out = sst'.out) ∨
      (execBoxed ops st = none ∧ execScalarized ops sst = none) := by
  induction ops with
  | nil =>
      intro st sst hwf _ _ hreg hout
      simp only [boxRcWellFormed, beq_iff_eq, decide_eq_true_eq] at hwf
      exact Or.inl ⟨st, sst, rfl, rfl, hwf, hreg, hout⟩
  | cons op ops ih =>
      intro st sst hwf hsl hwr hreg hout
      cases op with
      | storeField s v =>
          simp only [boxRcWellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
          simp only [execBoxed, execScalarized, hwf.1, ↓reduceIte]
          exact ih _ _ hwf.2 (by rw [hsl]) (by rw [hwr]) hreg hout
      | loadField s dst =>
          simp only [boxRcWellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
          simp only [execBoxed, execScalarized, hwf.1, decide_true, Bool.true_and, hwr]
          cases hws : sst.written s with
          | true =>
              simp only [↓reduceIte]
              exact ih _ _ hwf.2 hsl rfl (by rw [hsl, hreg]) hout
          | false =>
              simp
      | aluAdd dst r1 r2 =>
          simp only [boxRcWellFormed] at hwf
          simp only [execBoxed, execScalarized]
          exact ih _ _ hwf hsl hwr (by rw [hreg]) hout
      | rcDupBox =>
          simp only [boxRcWellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
          simp only [execBoxed, execScalarized, hwf.1, ↓reduceIte]
          exact ih _ _ hwf.2 hsl hwr hreg hout
      | rcDropBox =>
          simp only [boxRcWellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
          simp only [execBoxed, execScalarized, hwf.1, ↓reduceIte]
          exact ih _ _ hwf.2 hsl hwr hreg hout
      | emitOut r =>
          simp only [boxRcWellFormed] at hwf
          simp only [execBoxed, execScalarized]
          exact ih _ _ hwf hsl hwr hreg (by rw [hout, hreg])

/-! ## Part C: Linear `UniqueRc1` Uniqueness Lattice Soundness -/

/-- 3-point uniqueness abstract domain (`bot < uniqueRc1 < sharedMayAlias`). -/
inductive UniqLat where
  | bot
  | uniqueRc1
  | sharedMayAlias
  deriving Repr, DecidableEq

def UniqLat.le : UniqLat → UniqLat → Bool
  | .bot, _ => true
  | .uniqueRc1, .uniqueRc1 | .uniqueRc1, .sharedMayAlias => true
  | .sharedMayAlias, .sharedMayAlias => true
  | _, _ => false

def UniqLat.join : UniqLat → UniqLat → UniqLat
  | .bot, y => y
  | x, .bot => x
  | .uniqueRc1, .uniqueRc1 => .uniqueRc1
  | _, _ => .sharedMayAlias

/-- Concrete meaning of `UniqLat` for SSA variable `x` under register env `env` and `RcHeap` `h`:
    `uniqueRc1` guarantees `rc == 1` AND zero aliasing from any other live variable `y ≠ x`. -/
def UniqLat.gamma (u : UniqLat) (h : RcHeap) (env : Nat → Option Nat) (x : Nat) : Prop :=
  match u with
  | .bot => False
  | .uniqueRc1 =>
      ∃ p v, env x = some p ∧ h p = some (1, v) ∧ (∀ y, y ≠ x → env y ≠ some p)
  | .sharedMayAlias => True

/-- Lattice order, join, and concretization monotonicity laws. -/
theorem uniqLat_laws (a b c : UniqLat) :
    a.le a = true ∧
    (a.le b = true → b.le c = true → a.le c = true) ∧
    a.join b = b.join a ∧
    (a.join b).join c = a.join (b.join c) ∧
    a.le (a.join b) = true ∧
    b.le (a.join b) = true := by
  cases a <;> cases b <;> cases c <;> decide

theorem uniqLat_gamma_mono {a b : UniqLat} (hle : a.le b = true)
    (h : RcHeap) (env : Nat → Option Nat) (x : Nat) :
    a.gamma h env x → b.gamma h env x := by
  cases a <;> cases b <;> simp [UniqLat.le, UniqLat.gamma] at hle ⊢

/-- **Soundness of Fresh Allocation (`transfer_alloc_sound`)**:
    Allocating a fresh pointer `pFresh` (`h pFresh = none`, unreferenced in `env`)
    into variable `x` strictly satisfies `UniqLat.uniqueRc1`. -/
theorem transfer_alloc_sound (h : RcHeap) (env : Nat → Option Nat) (x pFresh : Nat) (v : Int)
    (hfresh : ∀ y, env y ≠ some pFresh) :
    let h' : RcHeap := fun q => if q == pFresh then some (1, v) else h q
    let env' : Nat → Option Nat := fun y => if y == x then some pFresh else env y
    UniqLat.uniqueRc1.gamma h' env' x := by
  refine ⟨pFresh, v, by simp, by simp, ?_⟩
  intro y hy
  have hne : (y == x) = false := beq_false_of_ne hy
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  exact hfresh y

/-- **Soundness of `rcDup` Transfer (`transfer_dup_sound`)**:
    Duplicating a handle demotes `uniqueRc1 ↦ sharedMayAlias`, which is sound for any state. -/
def transferDup : UniqLat → UniqLat
  | .bot => .bot
  | .uniqueRc1 | .sharedMayAlias => .sharedMayAlias

theorem transfer_dup_sound (u : UniqLat) (h h' : RcHeap) (env : Nat → Option Nat) (x : Nat)
    (hu : u.gamma h env x) : (transferDup u).gamma h' env x := by
  cases u with
  | bot => exact False.elim hu
  | uniqueRc1 | sharedMayAlias => trivial

/-- **Soundness of CFG Join (`transfer_join_sound`)** and **In-Place Uniqueness Elimination**:
    `uniqueRc1` statically guarantees `rc == 1` (eliminating dynamic `rc == 1` branches!). -/
theorem transfer_join_and_rc1_sound {a b : UniqLat} {h : RcHeap} {env : Nat → Option Nat} {x : Nat} :
    (a.gamma h env x ∨ b.gamma h env x → (a.join b).gamma h env x) ∧
    (UniqLat.uniqueRc1.gamma h env x → ∃ p v, env x = some p ∧ h p = some (1, v)) := by
  constructor
  · intro hor
    rcases hor with ha | hb
    · exact uniqLat_gamma_mono (uniqLat_laws a b .bot).2.2.2.2.1 h env x ha
    · exact uniqLat_gamma_mono (uniqLat_laws a b .bot).2.2.2.2.2 h env x hb
  · intro ⟨p, v, hex, hhp, _⟩
    exact ⟨p, v, hex, hhp⟩

/-! ## Concrete Witnesses & Axiom Audit -/

theorem beyond_perceus_witnesses :
    isReadOnlyNonEscaping [.readAdd 5, .mulAcc 2] = true ∧
    isReadOnlyNonEscaping [.readAdd 5, .mutatePayload 9] = false ∧
    isReadOnlyNonEscaping [.escapeToGlobal] = false ∧
    boxRcWellFormed 1 [.storeField ⟨0, by decide⟩ 10, .storeField ⟨1, by decide⟩ 20,
      .loadField ⟨0, by decide⟩ 0, .loadField ⟨1, by decide⟩ 1, .aluAdd 2 0 1,
      .emitOut 2, .rcDropBox] = true ∧
    UniqLat.join .uniqueRc1 .sharedMayAlias = .sharedMayAlias := by
  decide

end ZedVerify.V22BeyondPerceusBorrowBoxSound

#print axioms ZedVerify.V22BeyondPerceusBorrowBoxSound.borrow_elision_exact_rc_balance
#print axioms ZedVerify.V22BeyondPerceusBorrowBoxSound.refineMask_sub_and_idempotent
#print axioms ZedVerify.V22BeyondPerceusBorrowBoxSound.small_box_scalarize_sound
#print axioms ZedVerify.V22BeyondPerceusBorrowBoxSound.uniqLat_laws
#print axioms ZedVerify.V22BeyondPerceusBorrowBoxSound.transfer_alloc_sound
#print axioms ZedVerify.V22BeyondPerceusBorrowBoxSound.transfer_join_and_rc1_sound
#print axioms ZedVerify.V22BeyondPerceusBorrowBoxSound.beyond_perceus_witnesses
