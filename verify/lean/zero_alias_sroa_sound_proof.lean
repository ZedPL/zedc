/-
  ZedPL v0.9.1 — Zero-Alias Stack-SROA Promotion Soundness Formal Proof
  (`verify/lean/zero_alias_sroa_sound_proof.lean`).

  Self-contained, zero-trust Lean 4.36.0 formal proof (pure Lean 4 core / `Init` only;
  no Mathlib; zero unproven assumptions or kernel escape hatches).

  Proves that ZedPL v0.9.1's zero-alias stack-SROA promotion pass — replacing a
  non-escaping, zero-alias, single-owner heap box's allocation, field loads, field
  stores, and Perceus RC operations (`rcInc`/`rcDec`) with disjoint SSA scalar
  registers — preserves exact load values, all user registers, all non-promoted
  heap boxes, and fault-freedom, while safely eliminating all heap allocations
  and RC operations on the promoted box.

  Structure:
    Section 1 — Fail-Closed Static Promotion Gate (`SroaCandidate`, `canPromoteSroa`)
    Section 2 — Machine Model: Heap Boxes, SSA Registers, RC Counters & IR
    Section 3 — SROA Transformation & Disjoint Scalar Register Lemmas
    Section 4 — Zero-Alias Single-Owner Lifecycle (`BoxPhase`, `ValidStep`, `ValidProg`)
    Section 5 — Simulation Relation (`SroaSim`) & Single-Step / Multi-Step Soundness
    Section 6 — Exact Load Preservation, Non-Interference & Safe RC Elimination
    Section 7 — Negative-Control Counterexamples (Alias, Escape, Register Collision)
    Section 8 — Executable End-to-End Concrete Witness (`decide`)

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/zero_alias_sroa_sound_proof.lean
-/

namespace ZedVerify.ZeroAliasSroaSound

/-! ## Section 1: Fail-Closed Static Promotion Gate -/

/-- Static analysis summary for a candidate heap box eligible for zero-alias SROA. -/
structure SroaCandidate where
  escapes      : Bool  -- true if box escapes to global, closure, heap, or external call
  hasAlias     : Bool  -- true if any other handle may alias this box
  singleOwner  : Bool  -- true if box has a single static owner lifetime
  regsDisjoint : Bool  -- true if synthesized scalar registers are disjoint from user regs
  deriving DecidableEq, Repr

/-- Fail-closed gate: promotes a box to SSA scalar registers only when it does not escape,
    has zero aliases, has single-owner lifetime discipline, and uses disjoint scalar regs. -/
def canPromoteSroa (c : SroaCandidate) : Bool :=
  (!c.escapes) && (!c.hasAlias) && c.singleOwner && c.regsDisjoint

/-- **Theorem 1 (`canPromoteSroa_fail_closed_escape`)**:
    Any escaping box is unconditionally rejected by the SROA promotion gate. -/
theorem canPromoteSroa_fail_closed_escape (c : SroaCandidate)
    (hesc : c.escapes = true) :
    canPromoteSroa c = false := by
  simp [canPromoteSroa, hesc]

/-- **Theorem 2 (`canPromoteSroa_fail_closed_alias`)**:
    Any aliased box is unconditionally rejected by the SROA promotion gate. -/
theorem canPromoteSroa_fail_closed_alias (c : SroaCandidate)
    (halias : c.hasAlias = true) :
    canPromoteSroa c = false := by
  simp [canPromoteSroa, halias]

/-- **Theorem 3 (`canPromoteSroa_iff_all_guards`)**:
    Exact characterization: promotion is enabled if and only if all four safety guards hold. -/
theorem canPromoteSroa_iff_all_guards (c : SroaCandidate) :
    canPromoteSroa c = true ↔
      c.escapes = false ∧ c.hasAlias = false ∧ c.singleOwner = true ∧ c.regsDisjoint = true := by
  cases he : c.escapes <;>
  cases ha : c.hasAlias <;>
  cases ho : c.singleOwner <;>
  cases hd : c.regsDisjoint <;>
  simp [canPromoteSroa, he, ha, ho, hd]

/-! ## Section 2: Machine Model (Heap Boxes, SSA Registers, RC Counters & IR) -/

abbrev RegId   := Nat
abbrev BoxId   := Nat
abbrev FieldId := Nat
abbrev Val     := Int

/-- A reference-counted heap box with a field map and live reference count. -/
structure BoxCell where
  fields : FieldId → Val
  rc     : Nat

abbrev Heap    := BoxId → Option BoxCell
abbrev RegFile := RegId → Val

/-- Runtime allocation and Perceus RC operation counters. -/
structure RcCounters where
  allocs : Nat := 0
  rcIncs : Nat := 0
  rcDecs : Nat := 0
  frees  : Nat := 0
  deriving DecidableEq, Repr

/-- Complete operational state of the abstract ZedPL IR machine. -/
structure MachineState where
  regs    : RegFile
  heap    : Heap
  rc      : RcCounters
  faulted : Bool := false

def updateReg (regs : RegFile) (r : RegId) (v : Val) : RegFile :=
  fun q => if q = r then v else regs q

def updateField (fields : FieldId → Val) (f : FieldId) (v : Val) : FieldId → Val :=
  fun q => if q = f then v else fields q

def updateHeap (heap : Heap) (b : BoxId) (cell : Option BoxCell) : Heap :=
  fun q => if q = b then cell else heap q

def applyInitFields (m : FieldId → Val) : List (FieldId × Val) → (FieldId → Val)
  | [] => m
  | (f, v) :: rest => applyInitFields (updateField m f v) rest

/-- Core ZedPL IR instructions covering heap boxes, Perceus RC ops, SSA scalars,
    and aliasing/escaping mutations. -/
inductive Instr where
  | allocBox     (b : BoxId) (initFields : List (FieldId × Val)) : Instr
  | loadField    (dst : RegId) (b : BoxId) (f : FieldId) : Instr
  | storeField   (b : BoxId) (f : FieldId) (src : RegId) : Instr
  | rcInc        (b : BoxId) : Instr
  | rcDec        (b : BoxId) : Instr
  | movReg       (dst src : RegId) : Instr
  | addReg       (dst lhs rhs : RegId) : Instr
  | constReg     (dst : RegId) (v : Val) : Instr
  | aliasStore   (aliasId targetId : BoxId) (f : FieldId) (src : RegId) : Instr
  | escapeMutate (b : BoxId) (f : FieldId) (v : Val) : Instr
  deriving DecidableEq, Repr

/-- Single-instruction operational semantics. Faults are sticky. -/
def execInstr (s : MachineState) (i : Instr) : MachineState :=
  if s.faulted then s else
  match i with
  | .allocBox b initFields =>
      match s.heap b with
      | some _ => { s with faulted := true }
      | none =>
          let cell : BoxCell := {
            fields := applyInitFields (fun _ => 0) initFields
            rc := 1
          }
          { s with
            heap := updateHeap s.heap b (some cell)
            rc := { s.rc with allocs := s.rc.allocs + 1 } }
  | .loadField dst b f =>
      match s.heap b with
      | some cell =>
          if cell.rc > 0 then
            { s with regs := updateReg s.regs dst (cell.fields f) }
          else
            { s with faulted := true }
      | none => { s with faulted := true }
  | .storeField b f src =>
      match s.heap b with
      | some cell =>
          if cell.rc > 0 then
            let cell' : BoxCell := { cell with fields := updateField cell.fields f (s.regs src) }
            { s with heap := updateHeap s.heap b (some cell') }
          else
            { s with faulted := true }
      | none => { s with faulted := true }
  | .rcInc b =>
      match s.heap b with
      | some cell =>
          if cell.rc > 0 then
            let cell' : BoxCell := { cell with rc := cell.rc + 1 }
            { s with
              heap := updateHeap s.heap b (some cell')
              rc := { s.rc with rcIncs := s.rc.rcIncs + 1 } }
          else
            { s with faulted := true }
      | none => { s with faulted := true }
  | .rcDec b =>
      match s.heap b with
      | some cell =>
          if cell.rc > 1 then
            let cell' : BoxCell := { cell with rc := cell.rc - 1 }
            { s with
              heap := updateHeap s.heap b (some cell')
              rc := { s.rc with rcDecs := s.rc.rcDecs + 1 } }
          else if cell.rc = 1 then
            { s with
              heap := updateHeap s.heap b none
              rc := { s.rc with rcDecs := s.rc.rcDecs + 1, frees := s.rc.frees + 1 } }
          else
            { s with faulted := true }
      | none => { s with faulted := true }
  | .movReg dst src =>
      { s with regs := updateReg s.regs dst (s.regs src) }
  | .addReg dst lhs rhs =>
      { s with regs := updateReg s.regs dst (s.regs lhs + s.regs rhs) }
  | .constReg dst v =>
      { s with regs := updateReg s.regs dst v }
  | .aliasStore _ targetId f src =>
      match s.heap targetId with
      | some cell =>
          if cell.rc > 0 then
            let cell' : BoxCell := { cell with fields := updateField cell.fields f (s.regs src) }
            { s with heap := updateHeap s.heap targetId (some cell') }
          else
            { s with faulted := true }
      | none => { s with faulted := true }
  | .escapeMutate b f v =>
      match s.heap b with
      | some cell =>
          if cell.rc > 0 then
            let cell' : BoxCell := { cell with fields := updateField cell.fields f v }
            { s with heap := updateHeap s.heap b (some cell') }
          else
            { s with faulted := true }
      | none => { s with faulted := true }

/-- Multi-instruction sequential execution. -/
def execProg (s : MachineState) : List Instr → MachineState
  | [] => s
  | i :: rest => execProg (execInstr s i) rest

theorem execProg_nil (s : MachineState) : execProg s [] = s := rfl

theorem execProg_cons (s : MachineState) (i : Instr) (rest : List Instr) :
    execProg s (i :: rest) = execProg (execInstr s i) rest := rfl

theorem execProg_append (s : MachineState) (p1 p2 : List Instr) :
    execProg s (p1 ++ p2) = execProg (execProg s p1) p2 := by
  induction p1 generalizing s with
  | nil => rfl
  | cons i rest ih =>
      simp [execProg, ih]

/-! ## Section 3: SROA Transformation & Disjoint Scalar Register Lemmas -/

/-- Maps field `f` of the promoted box to synthesized SSA scalar register `regBase + f`. -/
def slotReg (regBase : Nat) (f : FieldId) : RegId := regBase + f

/-- **Theorem 4 (`slotReg_injective`)**:
    Distinct fields map to distinct SSA scalar registers. -/
theorem slotReg_injective (regBase f1 f2 : Nat)
    (h : slotReg regBase f1 = slotReg regBase f2) : f1 = f2 := by
  simp only [slotReg] at h
  exact Nat.add_left_cancel h

/-- **Theorem 5 (`slotReg_ne_userReg`)**:
    Every synthesized scalar slot register is disjoint from every user register `< regBase`. -/
theorem slotReg_ne_userReg (regBase f r : Nat) (hr : r < regBase) :
    slotReg regBase f ≠ r :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le hr (Nat.le_add_right regBase f))

/-- Lowers initial box field bindings into scalar constant assignments. -/
def initScalars (regBase : Nat) (initFields : List (FieldId × Val)) : List Instr :=
  initFields.map (fun fv => Instr.constReg (slotReg regBase fv.1) fv.2)

/-- Zero-alias SROA instruction lowering for a target box `target`. -/
def sroaInstr (target : BoxId) (regBase : Nat) : Instr → List Instr
  | .allocBox b initFields =>
      if b = target then initScalars regBase initFields else [.allocBox b initFields]
  | .loadField dst b f =>
      if b = target then [.movReg dst (slotReg regBase f)] else [.loadField dst b f]
  | .storeField b f src =>
      if b = target then [.movReg (slotReg regBase f) src] else [.storeField b f src]
  | .rcInc b =>
      if b = target then [] else [.rcInc b]
  | .rcDec b =>
      if b = target then [] else [.rcDec b]
  | i => [i]

/-- Whole-program SROA lowering. -/
def sroaProg (target : BoxId) (regBase : Nat) : List Instr → List Instr
  | [] => []
  | i :: rest => sroaInstr target regBase i ++ sroaProg target regBase rest

/-- **Theorem 6 (`execProg_initScalars_exact`)**:
    Executing `initScalars` writes every initialized field into its synthesized SSA scalar
    register according to `applyInitFields`, while leaving all user registers (`< regBase`),
    the heap, RC counters, and fault flag completely unchanged. -/
theorem execProg_initScalars_exact
    (s : MachineState) (regBase : Nat) (initFields : List (FieldId × Val))
    (m : FieldId → Val)
    (hNF : s.faulted = false)
    (hInit : ∀ f, s.regs (slotReg regBase f) = m f) :
    let s' := execProg s (initScalars regBase initFields)
    s'.faulted = false ∧
    s'.heap = s.heap ∧
    s'.rc = s.rc ∧
    (∀ r, r < regBase → s'.regs r = s.regs r) ∧
    (∀ f, s'.regs (slotReg regBase f) = applyInitFields m initFields f) := by
  induction initFields generalizing s m with
  | nil =>
      refine ⟨hNF, rfl, rfl, ?_, ?_⟩
      · intro r _; rfl
      · intro f; exact hInit f
  | cons fv rest ih =>
      rcases fv with ⟨f0, v0⟩
      have hStep :
          execInstr s (Instr.constReg (slotReg regBase f0) v0) =
            { s with regs := updateReg s.regs (slotReg regBase f0) v0 } := by
        simp [execInstr, hNF]
      have hNextInit :
          ∀ f, (updateReg s.regs (slotReg regBase f0) v0) (slotReg regBase f) =
               updateField m f0 v0 f := by
        intro f
        unfold updateReg updateField
        by_cases hf : f = f0
        · subst hf; simp
        · have hne : slotReg regBase f ≠ slotReg regBase f0 := by
            intro heq
            exact hf (slotReg_injective regBase f f0 heq)
          simp [hf, hne, hInit f]
      have hRec := ih { s with regs := updateReg s.regs (slotReg regBase f0) v0 }
        (updateField m f0 v0) hNF hNextInit
      rcases hRec with ⟨hNF', hHeap', hRc', hUser', hSlots'⟩
      have hEqProg :
          execProg s (initScalars regBase ((f0, v0) :: rest)) =
          execProg { s with regs := updateReg s.regs (slotReg regBase f0) v0 }
            (initScalars regBase rest) := by
        simp only [initScalars, List.map_cons, execProg_cons, hStep]
      dsimp only
      rw [hEqProg]
      refine ⟨hNF', hHeap', hRc', ?_, hSlots'⟩
      intro r hr
      rw [hUser' r hr]
      unfold updateReg
      have hne : r ≠ slotReg regBase f0 := (slotReg_ne_userReg regBase f0 r hr).symm
      simp [hne]

/-! ## Section 4: Zero-Alias Single-Owner Lifecycle Discipline -/

/-- Static ownership lifecycle phase of the promoted target box. -/
inductive BoxPhase where
  | unalloc            : BoxPhase -- Not yet allocated
  | live (extra : Nat) : BoxPhase -- Live with `rc = extra + 1 ≥ 1`
  | freed              : BoxPhase -- Freed after final `rcDec` from `rc = 1` to `0`
  deriving DecidableEq, Repr

/-- Valid single-step transition for a program satisfying zero-alias, non-escaping,
    register-disjoint, single-owner discipline for `target`. -/
inductive ValidStep (target : BoxId) (regBase : Nat) :
    BoxPhase → Instr → BoxPhase → Prop where
  | allocTarget (initFields : List (FieldId × Val)) :
      ValidStep target regBase .unalloc (.allocBox target initFields) (.live 0)
  | allocOther (ph : BoxPhase) (b : BoxId) (initFields : List (FieldId × Val))
      (hne : b ≠ target) :
      ValidStep target regBase ph (.allocBox b initFields) ph
  | loadTarget (k : Nat) (dst : RegId) (f : FieldId) (hdst : dst < regBase) :
      ValidStep target regBase (.live k) (.loadField dst target f) (.live k)
  | loadOther (ph : BoxPhase) (dst : RegId) (b : BoxId) (f : FieldId)
      (hne : b ≠ target) (hdst : dst < regBase) :
      ValidStep target regBase ph (.loadField dst b f) ph
  | storeTarget (k : Nat) (f : FieldId) (src : RegId) (hsrc : src < regBase) :
      ValidStep target regBase (.live k) (.storeField target f src) (.live k)
  | storeOther (ph : BoxPhase) (b : BoxId) (f : FieldId) (src : RegId)
      (hne : b ≠ target) (hsrc : src < regBase) :
      ValidStep target regBase ph (.storeField b f src) ph
  | rcIncTarget (k : Nat) :
      ValidStep target regBase (.live k) (.rcInc target) (.live (k + 1))
  | rcIncOther (ph : BoxPhase) (b : BoxId) (hne : b ≠ target) :
      ValidStep target regBase ph (.rcInc b) ph
  | rcDecTargetLive (k : Nat) :
      ValidStep target regBase (.live (k + 1)) (.rcDec target) (.live k)
  | rcDecTargetFree :
      ValidStep target regBase (.live 0) (.rcDec target) .freed
  | rcDecOther (ph : BoxPhase) (b : BoxId) (hne : b ≠ target) :
      ValidStep target regBase ph (.rcDec b) ph
  | movUser (ph : BoxPhase) (dst src : RegId) (hdst : dst < regBase) (hsrc : src < regBase) :
      ValidStep target regBase ph (.movReg dst src) ph
  | addUser (ph : BoxPhase) (dst lhs rhs : RegId)
      (hdst : dst < regBase) (hlhs : lhs < regBase) (hrhs : rhs < regBase) :
      ValidStep target regBase ph (.addReg dst lhs rhs) ph
  | constUser (ph : BoxPhase) (dst : RegId) (v : Val) (hdst : dst < regBase) :
      ValidStep target regBase ph (.constReg dst v) ph
  | aliasOther (ph : BoxPhase) (a b : BoxId) (f : FieldId) (src : RegId)
      (hne : b ≠ target) (hsrc : src < regBase) :
      ValidStep target regBase ph (.aliasStore a b f src) ph
  | escapeOther (ph : BoxPhase) (b : BoxId) (f : FieldId) (v : Val)
      (hne : b ≠ target) :
      ValidStep target regBase ph (.escapeMutate b f v) ph

/-- Multi-step validity for an instruction sequence. -/
inductive ValidProg (target : BoxId) (regBase : Nat) :
    BoxPhase → List Instr → BoxPhase → Prop where
  | nil (ph : BoxPhase) :
      ValidProg target regBase ph [] ph
  | cons {ph1 ph2 ph3 : BoxPhase} {i : Instr} {rest : List Instr}
      (hStep : ValidStep target regBase ph1 i ph2)
      (hRest : ValidProg target regBase ph2 rest ph3) :
      ValidProg target regBase ph1 (i :: rest) ph3

/-! ## Section 5: Simulation Relation & Single-Step / Multi-Step Soundness -/

/-- Exact operation counts eliminated on `target`. -/
def countTargetAllocs (target : BoxId) : List Instr → Nat
  | [] => 0
  | .allocBox b _ :: rest => (if b = target then 1 else 0) + countTargetAllocs target rest
  | _ :: rest => countTargetAllocs target rest

def countTargetRcIncs (target : BoxId) : List Instr → Nat
  | [] => 0
  | .rcInc b :: rest => (if b = target then 1 else 0) + countTargetRcIncs target rest
  | _ :: rest => countTargetRcIncs target rest

def countTargetRcDecs (target : BoxId) : List Instr → Nat
  | [] => 0
  | .rcDec b :: rest => (if b = target then 1 else 0) + countTargetRcDecs target rest
  | _ :: rest => countTargetRcDecs target rest

/-- Simulation invariant coupling baseline heap execution (`base`) and zero-alias SROA
    scalar-promoted execution (`promo`) at lifecycle phase `ph`. -/
structure SroaSim (target : BoxId) (regBase : Nat) (ph : BoxPhase)
    (base promo : MachineState) : Prop where
  faultEq   : promo.faulted = base.faulted
  userRegs  : ∀ r, r < regBase → promo.regs r = base.regs r
  otherHeap : ∀ b, b ≠ target → promo.heap b = base.heap b
  promoNone : promo.heap target = none
  phaseRel  :
    base.faulted = false →
    match ph with
    | .unalloc =>
        base.heap target = none ∧
        ∀ f, promo.regs (slotReg regBase f) = 0
    | .live k =>
        ∃ cell, base.heap target = some cell ∧
                cell.rc = k + 1 ∧
                ∀ f, promo.regs (slotReg regBase f) = cell.fields f
    | .freed =>
        base.heap target = none

/-- Helper: when `base.faulted = true`, both machines are faulted and stay identical under any step. -/
private theorem sroa_step_sim_faulted
    (target regBase : Nat) (ph1 ph2 : BoxPhase) (i : Instr)
    (base promo : MachineState)
    (hSim : SroaSim target regBase ph1 base promo)
    (hF : base.faulted = true) :
    SroaSim target regBase ph2 (execInstr base i) (execProg promo (sroaInstr target regBase i)) := by
  have hPF : promo.faulted = true := by rw [hSim.faultEq, hF]
  have hBaseEq : execInstr base i = base := by simp [execInstr, hF]
  have hPromoEq : ∀ p, execProg promo p = promo := by
    intro p
    induction p with
    | nil => rfl
    | cons hd tl ih =>
        simp [execProg, execInstr, hPF, ih]
  rw [hBaseEq, hPromoEq]
  exact {
    faultEq := hSim.faultEq
    userRegs := hSim.userRegs
    otherHeap := hSim.otherHeap
    promoNone := hSim.promoNone
    phaseRel := fun hContra => by rw [hF] at hContra; cases hContra
  }

/-- **Theorem 7 (`sroa_step_sim`)**:
    Every valid instruction step preserves the `SroaSim` simulation relation between
    baseline heap execution and zero-alias SROA scalar-promoted execution. -/
theorem sroa_step_sim
    (target regBase : Nat) {ph1 ph2 : BoxPhase} {i : Instr}
    (hStep : ValidStep target regBase ph1 i ph2)
    {base promo : MachineState}
    (hSim : SroaSim target regBase ph1 base promo) :
    SroaSim target regBase ph2
      (execInstr base i)
      (execProg promo (sroaInstr target regBase i)) := by
  by_cases hF : base.faulted = true
  · exact sroa_step_sim_faulted target regBase ph1 ph2 i base promo hSim hF
  · have hBF : base.faulted = false := by
      cases h : base.faulted
      · rfl
      · exact absurd h hF
    have hPF : promo.faulted = false := by rw [hSim.faultEq, hBF]
    cases hStep with
    | allocTarget initFields =>
        have ⟨hBaseNone, hPromoZero⟩ := hSim.phaseRel hBF
        have hBaseStep :
            execInstr base (.allocBox target initFields) =
              { base with
                heap := updateHeap base.heap target
                  (some { fields := applyInitFields (fun _ => 0) initFields, rc := 1 })
                rc := { base.rc with allocs := base.rc.allocs + 1 } } := by
          simp [execInstr, hBF, hBaseNone]
        have hSroa : sroaInstr target regBase (.allocBox target initFields) =
            initScalars regBase initFields := by
          simp [sroaInstr]
        rw [hBaseStep, hSroa]
        have hInit := execProg_initScalars_exact promo regBase initFields (fun _ => 0) hPF hPromoZero
        rcases hInit with ⟨hPF', hHeap', hRc', hUser', hSlots'⟩
        refine {
          faultEq := by simpa [hBF] using hPF'
          userRegs := fun r hr => by
            rw [hUser' r hr]
            exact hSim.userRegs r hr
          otherHeap := fun b hne => by
            rw [hHeap']
            simp [updateHeap, hne, hSim.otherHeap b hne]
          promoNone := by rw [hHeap']; exact hSim.promoNone
          phaseRel := fun _ => by
            refine ⟨{ fields := applyInitFields (fun _ => 0) initFields, rc := 1 }, ?_, rfl, hSlots'⟩
            simp [updateHeap]
        }
    | allocOther _ b initFields hne =>
        have hSroa : sroaInstr target regBase (.allocBox b initFields) = [.allocBox b initFields] := by
          simp [sroaInstr, hne]
        rw [hSroa]
        simp only [execProg, execInstr, hBF, hPF, Bool.false_eq_true, ↓reduceIte]
        rw [hSim.otherHeap b hne]
        cases hB : base.heap b with
        | some _ =>
            refine {
              faultEq := rfl
              userRegs := hSim.userRegs
              otherHeap := hSim.otherHeap
              promoNone := hSim.promoNone
              phaseRel := fun h => by cases h
            }
        | none =>
            refine {
              faultEq := rfl
              userRegs := hSim.userRegs
              otherHeap := fun b' hne' => by
                unfold updateHeap
                by_cases hbb : b' = b
                · subst hbb; simp
                · simp [hbb, hSim.otherHeap b' hne']
              promoNone := by
                unfold updateHeap
                simp [hne.symm, hSim.promoNone]
              phaseRel := fun _ => by
                have hRel := hSim.phaseRel hBF
                have hTgt : updateHeap base.heap b
                    (some { fields := applyInitFields (fun _ => 0) initFields, rc := 1 }) target =
                    base.heap target := by
                  simp [updateHeap, hne.symm]
                cases ph1 with
                | unalloc => simpa [hTgt] using hRel
                | live k => simpa [hTgt] using hRel
                | freed => simpa [hTgt] using hRel
            }
    | loadTarget k dst f hdst =>
        rcases hSim.phaseRel hBF with ⟨cell, hCell, hRc, hSlots⟩
        have hRcPos : cell.rc > 0 := by omega
        have hBaseStep :
            execInstr base (.loadField dst target f) =
              { base with regs := updateReg base.regs dst (cell.fields f) } := by
          simp [execInstr, hBF, hCell, hRcPos]
        have hSroa : sroaInstr target regBase (.loadField dst target f) =
            [.movReg dst (slotReg regBase f)] := by
          simp [sroaInstr]
        rw [hBaseStep, hSroa]
        simp only [execProg, execInstr, hPF, Bool.false_eq_true, ↓reduceIte]
        refine {
          faultEq := by simp [hBF]
          userRegs := fun r hr => by
            unfold updateReg
            by_cases hrd : r = dst
            · subst hrd; simp [hSlots f]
            · simp [hrd, hSim.userRegs r hr]
          otherHeap := hSim.otherHeap
          promoNone := hSim.promoNone
          phaseRel := fun _ => by
            refine ⟨cell, hCell, hRc, ?_⟩
            intro f'
            unfold updateReg
            have hne : slotReg regBase f' ≠ dst := slotReg_ne_userReg regBase f' dst hdst
            simp [hne, hSlots f']
        }
    | loadOther _ dst b f hne hdst =>
        have hSroa : sroaInstr target regBase (.loadField dst b f) = [.loadField dst b f] := by
          simp [sroaInstr, hne]
        rw [hSroa]
        simp only [execProg, execInstr, hBF, hPF, Bool.false_eq_true, ↓reduceIte]
        rw [hSim.otherHeap b hne]
        cases hB : base.heap b with
        | none =>
            refine {
              faultEq := rfl
              userRegs := hSim.userRegs
              otherHeap := hSim.otherHeap
              promoNone := hSim.promoNone
              phaseRel := fun h => by cases h
            }
        | some cell =>
            by_cases hPos : cell.rc > 0
            · simp only [hPos, ↓reduceIte]
              refine {
                faultEq := rfl
                userRegs := fun r hr => by
                  unfold updateReg
                  by_cases hrd : r = dst
                  · subst hrd; simp
                  · simp [hrd, hSim.userRegs r hr]
                otherHeap := hSim.otherHeap
                promoNone := hSim.promoNone
                phaseRel := fun _ => by
                  have hRel := hSim.phaseRel hBF
                  have hSlotEq : ∀ f', updateReg promo.regs dst (cell.fields f) (slotReg regBase f') =
                      promo.regs (slotReg regBase f') := by
                    intro f'
                    unfold updateReg
                    have hneSlot : slotReg regBase f' ≠ dst := slotReg_ne_userReg regBase f' dst hdst
                    simp [hneSlot]
                  cases ph1 with
                  | unalloc =>
                      rcases hRel with ⟨hNone, hZ⟩
                      exact ⟨hNone, fun f' => by dsimp only; rw [hSlotEq f', hZ f']⟩
                  | live k =>
                      rcases hRel with ⟨c, hc, hrc, hS⟩
                      exact ⟨c, hc, hrc, fun f' => by dsimp only; rw [hSlotEq f', hS f']⟩
                  | freed => exact hRel
              }
            · simp only [hPos, ↓reduceIte]
              refine {
                faultEq := rfl
                userRegs := hSim.userRegs
                otherHeap := hSim.otherHeap
                promoNone := hSim.promoNone
                phaseRel := fun h => by cases h
              }
    | storeTarget k f src hsrc =>
        rcases hSim.phaseRel hBF with ⟨cell, hCell, hRc, hSlots⟩
        have hRcPos : cell.rc > 0 := by omega
        have hSrcEq : promo.regs src = base.regs src := hSim.userRegs src hsrc
        have hBaseStep :
            execInstr base (.storeField target f src) =
              { base with
                heap := updateHeap base.heap target
                  (some { cell with fields := updateField cell.fields f (base.regs src) }) } := by
          simp [execInstr, hBF, hCell, hRcPos]
        have hSroa : sroaInstr target regBase (.storeField target f src) =
            [.movReg (slotReg regBase f) src] := by
          simp [sroaInstr]
        rw [hBaseStep, hSroa]
        simp only [execProg, execInstr, hPF, Bool.false_eq_true, ↓reduceIte]
        refine {
          faultEq := by simp [hBF]
          userRegs := fun r hr => by
            unfold updateReg
            have hne : r ≠ slotReg regBase f := (slotReg_ne_userReg regBase f r hr).symm
            simp [hne, hSim.userRegs r hr]
          otherHeap := fun b hne => by
            simp [updateHeap, hne, hSim.otherHeap b hne]
          promoNone := hSim.promoNone
          phaseRel := fun _ => by
            refine ⟨{ cell with fields := updateField cell.fields f (base.regs src) }, ?_, hRc, ?_⟩
            · simp [updateHeap]
            · intro f'
              unfold updateReg updateField
              by_cases hff : f' = f
              · subst hff; simp [hSrcEq]
              · have hneSlot : slotReg regBase f' ≠ slotReg regBase f := by
                  intro heq
                  exact hff (slotReg_injective regBase f' f heq)
                simp [hff, hneSlot, hSlots f']
        }
    | storeOther _ b f src hne hsrc =>
        have hSroa : sroaInstr target regBase (.storeField b f src) = [.storeField b f src] := by
          simp [sroaInstr, hne]
        rw [hSroa]
        simp only [execProg, execInstr, hBF, hPF, Bool.false_eq_true, ↓reduceIte]
        rw [hSim.otherHeap b hne, hSim.userRegs src hsrc]
        cases hB : base.heap b with
        | none =>
            refine {
              faultEq := rfl
              userRegs := hSim.userRegs
              otherHeap := hSim.otherHeap
              promoNone := hSim.promoNone
              phaseRel := fun h => by cases h
            }
        | some cell =>
            by_cases hPos : cell.rc > 0
            · simp only [hPos, ↓reduceIte]
              refine {
                faultEq := rfl
                userRegs := hSim.userRegs
                otherHeap := fun b' hne' => by
                  unfold updateHeap
                  by_cases hbb : b' = b
                  · subst hbb; simp
                  · simp [hbb, hSim.otherHeap b' hne']
                promoNone := by
                  unfold updateHeap
                  simp [hne.symm, hSim.promoNone]
                phaseRel := fun _ => by
                  have hRel := hSim.phaseRel hBF
                  have hTgt : updateHeap base.heap b
                      (some { cell with fields := updateField cell.fields f (base.regs src) }) target =
                      base.heap target := by
                    simp [updateHeap, hne.symm]
                  cases ph1 with
                  | unalloc => simpa [hTgt] using hRel
                  | live k => simpa [hTgt] using hRel
                  | freed => simpa [hTgt] using hRel
              }
            · simp only [hPos, ↓reduceIte]
              refine {
                faultEq := rfl
                userRegs := hSim.userRegs
                otherHeap := hSim.otherHeap
                promoNone := hSim.promoNone
                phaseRel := fun h => by cases h
              }
    | rcIncTarget k =>
        rcases hSim.phaseRel hBF with ⟨cell, hCell, hRc, hSlots⟩
        have hRcPos : cell.rc > 0 := by omega
        have hBaseStep :
            execInstr base (.rcInc target) =
              { base with
                heap := updateHeap base.heap target (some { cell with rc := cell.rc + 1 })
                rc := { base.rc with rcIncs := base.rc.rcIncs + 1 } } := by
          simp [execInstr, hBF, hCell, hRcPos]
        have hSroa : sroaInstr target regBase (.rcInc target) = [] := by
          simp [sroaInstr]
        rw [hBaseStep, hSroa]
        simp only [execProg]
        refine {
          faultEq := by simp [hBF, hPF]
          userRegs := hSim.userRegs
          otherHeap := fun b hne => by
            simp [updateHeap, hne, hSim.otherHeap b hne]
          promoNone := hSim.promoNone
          phaseRel := fun _ => by
            refine ⟨{ cell with rc := cell.rc + 1 }, ?_, by dsimp; omega, hSlots⟩
            simp [updateHeap]
        }
    | rcIncOther _ b hne =>
        have hSroa : sroaInstr target regBase (.rcInc b) = [.rcInc b] := by
          simp [sroaInstr, hne]
        rw [hSroa]
        simp only [execProg, execInstr, hBF, hPF, Bool.false_eq_true, ↓reduceIte]
        rw [hSim.otherHeap b hne]
        cases hB : base.heap b with
        | none =>
            refine {
              faultEq := rfl
              userRegs := hSim.userRegs
              otherHeap := hSim.otherHeap
              promoNone := hSim.promoNone
              phaseRel := fun h => by cases h
            }
        | some cell =>
            by_cases hPos : cell.rc > 0
            · simp only [hPos, ↓reduceIte]
              refine {
                faultEq := rfl
                userRegs := hSim.userRegs
                otherHeap := fun b' hne' => by
                  unfold updateHeap
                  by_cases hbb : b' = b
                  · subst hbb; simp
                  · simp [hbb, hSim.otherHeap b' hne']
                promoNone := by
                  unfold updateHeap
                  simp [hne.symm, hSim.promoNone]
                phaseRel := fun _ => by
                  have hRel := hSim.phaseRel hBF
                  have hTgt : updateHeap base.heap b (some { cell with rc := cell.rc + 1 }) target =
                      base.heap target := by
                    simp [updateHeap, hne.symm]
                  cases ph1 with
                  | unalloc => simpa [hTgt] using hRel
                  | live k => simpa [hTgt] using hRel
                  | freed => simpa [hTgt] using hRel
              }
            · simp only [hPos, ↓reduceIte]
              refine {
                faultEq := rfl
                userRegs := hSim.userRegs
                otherHeap := hSim.otherHeap
                promoNone := hSim.promoNone
                phaseRel := fun h => by cases h
              }
    | rcDecTargetLive k =>
        rcases hSim.phaseRel hBF with ⟨cell, hCell, hRc, hSlots⟩
        have hRcGt1 : cell.rc > 1 := by omega
        have hBaseStep :
            execInstr base (.rcDec target) =
              { base with
                heap := updateHeap base.heap target (some { cell with rc := cell.rc - 1 })
                rc := { base.rc with rcDecs := base.rc.rcDecs + 1 } } := by
          simp [execInstr, hBF, hCell, hRcGt1]
        have hSroa : sroaInstr target regBase (.rcDec target) = [] := by
          simp [sroaInstr]
        rw [hBaseStep, hSroa]
        simp only [execProg]
        refine {
          faultEq := by simp [hBF, hPF]
          userRegs := hSim.userRegs
          otherHeap := fun b hne => by
            simp [updateHeap, hne, hSim.otherHeap b hne]
          promoNone := hSim.promoNone
          phaseRel := fun _ => by
            refine ⟨{ cell with rc := cell.rc - 1 }, ?_, by dsimp; omega, hSlots⟩
            simp [updateHeap]
        }
    | rcDecTargetFree =>
        rcases hSim.phaseRel hBF with ⟨cell, hCell, hRc, _⟩
        have hEq1 : cell.rc = 1 := by omega
        have hBaseStep :
            execInstr base (.rcDec target) =
              { base with
                heap := updateHeap base.heap target none
                rc := { base.rc with rcDecs := base.rc.rcDecs + 1, frees := base.rc.frees + 1 } } := by
          simp [execInstr, hBF, hCell, hEq1]
        have hSroa : sroaInstr target regBase (.rcDec target) = [] := by
          simp [sroaInstr]
        rw [hBaseStep, hSroa]
        simp only [execProg]
        refine {
          faultEq := by simp [hBF, hPF]
          userRegs := hSim.userRegs
          otherHeap := fun b hne => by
            simp [updateHeap, hne, hSim.otherHeap b hne]
          promoNone := hSim.promoNone
          phaseRel := fun _ => by simp [updateHeap]
        }
    | rcDecOther _ b hne =>
        have hSroa : sroaInstr target regBase (.rcDec b) = [.rcDec b] := by
          simp [sroaInstr, hne]
        rw [hSroa]
        simp only [execProg, execInstr, hBF, hPF, Bool.false_eq_true, ↓reduceIte]
        rw [hSim.otherHeap b hne]
        cases hB : base.heap b with
        | none =>
            refine {
              faultEq := rfl
              userRegs := hSim.userRegs
              otherHeap := hSim.otherHeap
              promoNone := hSim.promoNone
              phaseRel := fun h => by cases h
            }
        | some cell =>
            by_cases hGt1 : cell.rc > 1
            · simp only [hGt1, ↓reduceIte]
              refine {
                faultEq := rfl
                userRegs := hSim.userRegs
                otherHeap := fun b' hne' => by
                  unfold updateHeap
                  by_cases hbb : b' = b
                  · subst hbb; simp
                  · simp [hbb, hSim.otherHeap b' hne']
                promoNone := by
                  unfold updateHeap
                  simp [hne.symm, hSim.promoNone]
                phaseRel := fun _ => by
                  have hRel := hSim.phaseRel hBF
                  have hTgt : updateHeap base.heap b (some { cell with rc := cell.rc - 1 }) target =
                      base.heap target := by
                    simp [updateHeap, hne.symm]
                  cases ph1 with
                  | unalloc => simpa [hTgt] using hRel
                  | live k => simpa [hTgt] using hRel
                  | freed => simpa [hTgt] using hRel
              }
            · simp only [hGt1, ↓reduceIte]
              by_cases hEq1 : cell.rc = 1
              · simp only [hEq1, ↓reduceIte]
                refine {
                  faultEq := rfl
                  userRegs := hSim.userRegs
                  otherHeap := fun b' hne' => by
                    unfold updateHeap
                    by_cases hbb : b' = b
                    · subst hbb; simp
                    · simp [hbb, hSim.otherHeap b' hne']
                  promoNone := by
                    unfold updateHeap
                    simp [hne.symm, hSim.promoNone]
                  phaseRel := fun _ => by
                    have hRel := hSim.phaseRel hBF
                    have hTgt : updateHeap base.heap b none target = base.heap target := by
                      simp [updateHeap, hne.symm]
                    cases ph1 with
                    | unalloc => simpa [hTgt] using hRel
                    | live k => simpa [hTgt] using hRel
                    | freed => simpa [hTgt] using hRel
                }
              · simp only [hEq1, ↓reduceIte]
                refine {
                  faultEq := rfl
                  userRegs := hSim.userRegs
                  otherHeap := hSim.otherHeap
                  promoNone := hSim.promoNone
                  phaseRel := fun h => by cases h
                }
    | movUser _ dst src hdst hsrc =>
        simp only [sroaInstr, execProg, execInstr, hBF, hPF, Bool.false_eq_true, ↓reduceIte]
        refine {
          faultEq := rfl
          userRegs := fun r hr => by
            unfold updateReg
            by_cases hrd : r = dst
            · subst hrd; simp [hSim.userRegs src hsrc]
            · simp [hrd, hSim.userRegs r hr]
          otherHeap := hSim.otherHeap
          promoNone := hSim.promoNone
          phaseRel := fun _ => by
            have hRel := hSim.phaseRel hBF
            have hSlotEq : ∀ f', updateReg promo.regs dst (promo.regs src) (slotReg regBase f') =
                promo.regs (slotReg regBase f') := by
              intro f'
              unfold updateReg
              have hneSlot : slotReg regBase f' ≠ dst := slotReg_ne_userReg regBase f' dst hdst
              simp [hneSlot]
            cases ph1 with
            | unalloc =>
                rcases hRel with ⟨hNone, hZ⟩
                exact ⟨hNone, fun f' => by dsimp only; rw [hSlotEq f', hZ f']⟩
            | live k =>
                rcases hRel with ⟨c, hc, hrc, hS⟩
                exact ⟨c, hc, hrc, fun f' => by dsimp only; rw [hSlotEq f', hS f']⟩
            | freed => exact hRel
        }
    | addUser _ dst lhs rhs hdst hlhs hrhs =>
        simp only [sroaInstr, execProg, execInstr, hBF, hPF, Bool.false_eq_true, ↓reduceIte]
        refine {
          faultEq := rfl
          userRegs := fun r hr => by
            unfold updateReg
            by_cases hrd : r = dst
            · subst hrd; simp [hSim.userRegs lhs hlhs, hSim.userRegs rhs hrhs]
            · simp [hrd, hSim.userRegs r hr]
          otherHeap := hSim.otherHeap
          promoNone := hSim.promoNone
          phaseRel := fun _ => by
            have hRel := hSim.phaseRel hBF
            have hSlotEq : ∀ f',
                updateReg promo.regs dst (promo.regs lhs + promo.regs rhs) (slotReg regBase f') =
                promo.regs (slotReg regBase f') := by
              intro f'
              unfold updateReg
              have hneSlot : slotReg regBase f' ≠ dst := slotReg_ne_userReg regBase f' dst hdst
              simp [hneSlot]
            cases ph1 with
            | unalloc =>
                rcases hRel with ⟨hNone, hZ⟩
                exact ⟨hNone, fun f' => by dsimp only; rw [hSlotEq f', hZ f']⟩
            | live k =>
                rcases hRel with ⟨c, hc, hrc, hS⟩
                exact ⟨c, hc, hrc, fun f' => by dsimp only; rw [hSlotEq f', hS f']⟩
            | freed => exact hRel
        }
    | constUser _ dst v hdst =>
        simp only [sroaInstr, execProg, execInstr, hBF, hPF, Bool.false_eq_true, ↓reduceIte]
        refine {
          faultEq := rfl
          userRegs := fun r hr => by
            unfold updateReg
            by_cases hrd : r = dst
            · subst hrd; simp
            · simp [hrd, hSim.userRegs r hr]
          otherHeap := hSim.otherHeap
          promoNone := hSim.promoNone
          phaseRel := fun _ => by
            have hRel := hSim.phaseRel hBF
            have hSlotEq : ∀ f', updateReg promo.regs dst v (slotReg regBase f') =
                promo.regs (slotReg regBase f') := by
              intro f'
              unfold updateReg
              have hneSlot : slotReg regBase f' ≠ dst := slotReg_ne_userReg regBase f' dst hdst
              simp [hneSlot]
            cases ph1 with
            | unalloc =>
                rcases hRel with ⟨hNone, hZ⟩
                exact ⟨hNone, fun f' => by dsimp only; rw [hSlotEq f', hZ f']⟩
            | live k =>
                rcases hRel with ⟨c, hc, hrc, hS⟩
                exact ⟨c, hc, hrc, fun f' => by dsimp only; rw [hSlotEq f', hS f']⟩
            | freed => exact hRel
        }
    | aliasOther _ a b f src hne hsrc =>
        simp only [sroaInstr, execProg, execInstr, hBF, hPF, Bool.false_eq_true, ↓reduceIte]
        rw [hSim.otherHeap b hne, hSim.userRegs src hsrc]
        cases hB : base.heap b with
        | none =>
            refine {
              faultEq := rfl
              userRegs := hSim.userRegs
              otherHeap := hSim.otherHeap
              promoNone := hSim.promoNone
              phaseRel := fun h => by cases h
            }
        | some cell =>
            by_cases hPos : cell.rc > 0
            · simp only [hPos, ↓reduceIte]
              refine {
                faultEq := rfl
                userRegs := hSim.userRegs
                otherHeap := fun b' hne' => by
                  unfold updateHeap
                  by_cases hbb : b' = b
                  · subst hbb; simp
                  · simp [hbb, hSim.otherHeap b' hne']
                promoNone := by
                  unfold updateHeap
                  simp [hne.symm, hSim.promoNone]
                phaseRel := fun _ => by
                  have hRel := hSim.phaseRel hBF
                  have hTgt : updateHeap base.heap b
                      (some { cell with fields := updateField cell.fields f (base.regs src) }) target =
                      base.heap target := by
                    simp [updateHeap, hne.symm]
                  cases ph1 with
                  | unalloc => simpa [hTgt] using hRel
                  | live k => simpa [hTgt] using hRel
                  | freed => simpa [hTgt] using hRel
              }
            · simp only [hPos, ↓reduceIte]
              refine {
                faultEq := rfl
                userRegs := hSim.userRegs
                otherHeap := hSim.otherHeap
                promoNone := hSim.promoNone
                phaseRel := fun h => by cases h
              }
    | escapeOther _ b f v hne =>
        simp only [sroaInstr, execProg, execInstr, hBF, hPF, Bool.false_eq_true, ↓reduceIte]
        rw [hSim.otherHeap b hne]
        cases hB : base.heap b with
        | none =>
            refine {
              faultEq := rfl
              userRegs := hSim.userRegs
              otherHeap := hSim.otherHeap
              promoNone := hSim.promoNone
              phaseRel := fun h => by cases h
            }
        | some cell =>
            by_cases hPos : cell.rc > 0
            · simp only [hPos, ↓reduceIte]
              refine {
                faultEq := rfl
                userRegs := hSim.userRegs
                otherHeap := fun b' hne' => by
                  unfold updateHeap
                  by_cases hbb : b' = b
                  · subst hbb; simp
                  · simp [hbb, hSim.otherHeap b' hne']
                promoNone := by
                  unfold updateHeap
                  simp [hne.symm, hSim.promoNone]
                phaseRel := fun _ => by
                  have hRel := hSim.phaseRel hBF
                  have hTgt : updateHeap base.heap b
                      (some { cell with fields := updateField cell.fields f v }) target =
                      base.heap target := by
                    simp [updateHeap, hne.symm]
                  cases ph1 with
                  | unalloc => simpa [hTgt] using hRel
                  | live k => simpa [hTgt] using hRel
                  | freed => simpa [hTgt] using hRel
              }
            · simp only [hPos, ↓reduceIte]
              refine {
                faultEq := rfl
                userRegs := hSim.userRegs
                otherHeap := hSim.otherHeap
                promoNone := hSim.promoNone
                phaseRel := fun h => by cases h
              }

/-- **Theorem 8 (`sroa_prog_sim`)**:
    Inductive multi-step simulation: for any valid program `prog`, zero-alias SROA
    preserves `SroaSim` from initial phase `ph1` to final phase `ph2`. -/
theorem sroa_prog_sim
    (target regBase : Nat) {ph1 ph2 : BoxPhase} {prog : List Instr}
    (hValid : ValidProg target regBase ph1 prog ph2)
    {base promo : MachineState}
    (hSim : SroaSim target regBase ph1 base promo) :
    SroaSim target regBase ph2
      (execProg base prog)
      (execProg promo (sroaProg target regBase prog)) := by
  induction hValid generalizing base promo with
  | nil _ => exact hSim
  | cons hStep _ ih =>
      simp only [execProg_cons, sroaProg, execProg_append]
      exact ih (sroa_step_sim target regBase hStep hSim)

/-! ## Section 6: Exact Load Value Preservation, Non-Interference & Safe RC Elimination -/

/-- **Theorem 9 (`sroa_preserves_all_user_regs`)**:
    After running any valid program, every user SSA register (`r < regBase`) holds the
    exact same scalar value under zero-alias SROA as under baseline heap execution. -/
theorem sroa_preserves_all_user_regs
    (target regBase : Nat) {ph1 ph2 : BoxPhase} {prog : List Instr}
    (hValid : ValidProg target regBase ph1 prog ph2)
    {base promo : MachineState}
    (hSim : SroaSim target regBase ph1 base promo)
    (r : RegId) (hr : r < regBase) :
    (execProg promo (sroaProg target regBase prog)).regs r =
    (execProg base prog).regs r :=
  (sroa_prog_sim target regBase hValid hSim).userRegs r hr

/-- **Theorem 10 (`sroa_preserves_load_value_exact`)**:
    Replacing a single `loadField dst target f` with `movReg dst (slotReg regBase f)`
    delivers the exact field value stored in the baseline heap box. -/
theorem sroa_preserves_load_value_exact
    (target regBase k : Nat) (dst : RegId) (f : FieldId) (hdst : dst < regBase)
    {base promo : MachineState}
    (hSim : SroaSim target regBase (.live k) base promo) :
    (execProg promo (sroaInstr target regBase (.loadField dst target f))).regs dst =
    (execInstr base (.loadField dst target f)).regs dst :=
  (sroa_step_sim target regBase (.loadTarget k dst f hdst) hSim).userRegs dst hdst

/-- **Theorem 11 (`sroa_preserves_other_heap_boxes`)**:
    Zero-alias SROA never perturbs any non-promoted heap box (`b ≠ target`) and leaves
    the promoted box absent from the heap (`promo'.heap target = none`). -/
theorem sroa_preserves_other_heap_boxes
    (target regBase : Nat) {ph1 ph2 : BoxPhase} {prog : List Instr}
    (hValid : ValidProg target regBase ph1 prog ph2)
    {base promo : MachineState}
    (hSim : SroaSim target regBase ph1 base promo) :
    (∀ b, b ≠ target →
      (execProg promo (sroaProg target regBase prog)).heap b = (execProg base prog).heap b) ∧
    (execProg promo (sroaProg target regBase prog)).heap target = none := by
  have hFinal := sroa_prog_sim target regBase hValid hSim
  exact ⟨hFinal.otherHeap, hFinal.promoNone⟩

/-- **Theorem 12 (`sroa_no_leak_at_scope_exit`)**:
    When a valid program reaches `.freed` without faulting, neither baseline nor SROA
    retains `target` on the heap (zero-leak parity). -/
theorem sroa_no_leak_at_scope_exit
    (target regBase : Nat) {ph1 : BoxPhase} {prog : List Instr}
    (hValid : ValidProg target regBase ph1 prog .freed)
    {base promo : MachineState}
    (hSim : SroaSim target regBase ph1 base promo)
    (hNF : (execProg base prog).faulted = false) :
    (execProg base prog).heap target = none ∧
    (execProg promo (sroaProg target regBase prog)).heap target = none := by
  have hFinal := sroa_prog_sim target regBase hValid hSim
  exact ⟨hFinal.phaseRel hNF, hFinal.promoNone⟩

/-- Predicate stating that every box/RC instruction in `prog` operates only on `target`. -/
def targetOnlyBoxOps (target : BoxId) : List Instr → Prop
  | [] => True
  | .allocBox b _ :: rest => b = target ∧ targetOnlyBoxOps target rest
  | .loadField _ b _ :: rest => b = target ∧ targetOnlyBoxOps target rest
  | .storeField b _ _ :: rest => b = target ∧ targetOnlyBoxOps target rest
  | .rcInc b :: rest => b = target ∧ targetOnlyBoxOps target rest
  | .rcDec b :: rest => b = target ∧ targetOnlyBoxOps target rest
  | .aliasStore _ b _ _ :: rest => b = target ∧ targetOnlyBoxOps target rest
  | .escapeMutate b _ _ :: rest => b = target ∧ targetOnlyBoxOps target rest
  | _ :: rest => targetOnlyBoxOps target rest

/-- Helper: pure scalar register instructions leave `heap` and `rc` completely untouched. -/
private theorem execProg_initScalars_preserves_heap_rc
    (s : MachineState) (regBase : Nat) (initFields : List (FieldId × Val)) :
    (execProg s (initScalars regBase initFields)).heap = s.heap ∧
    (execProg s (initScalars regBase initFields)).rc = s.rc := by
  induction initFields generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons fv rest ih =>
      simp only [initScalars, List.map_cons, execProg_cons]
      by_cases hF : s.faulted = true
      · have hStep : execInstr s (Instr.constReg (slotReg regBase fv.1) fv.2) = s := by
          simp [execInstr, hF]
        rw [hStep]
        exact ih s
      · have hBF : s.faulted = false := by
          cases h : s.faulted
          · rfl
          · exact absurd h hF
        have hStep : execInstr s (Instr.constReg (slotReg regBase fv.1) fv.2) =
            { s with regs := updateReg s.regs (slotReg regBase fv.1) fv.2 } := by
          simp [execInstr, hBF]
        rw [hStep]
        exact ih { s with regs := updateReg s.regs (slotReg regBase fv.1) fv.2 }

/-- **Theorem 13 (`sroa_eliminates_all_target_rc_and_heap_ops`)**:
    For any valid program whose box operations are all on `target`, SROA promotion
    leaves the heap and all Perceus RC counters (`allocs`, `rcIncs`, `rcDecs`, `frees`)
    completely unchanged — executing zero heap allocations and zero RC operations! -/
theorem sroa_eliminates_all_target_rc_and_heap_ops
    (target regBase : Nat) {ph1 ph2 : BoxPhase} {prog : List Instr}
    (hValid : ValidProg target regBase ph1 prog ph2)
    (hOnly : targetOnlyBoxOps target prog)
    (promo : MachineState) :
    (execProg promo (sroaProg target regBase prog)).heap = promo.heap ∧
    (execProg promo (sroaProg target regBase prog)).rc = promo.rc := by
  induction hValid generalizing promo with
  | nil _ => exact ⟨rfl, rfl⟩
  | cons hStep hRest ih =>
      simp only [sroaProg, execProg_append]
      cases hStep with
      | allocTarget initFields =>
          have hRestOnly : targetOnlyBoxOps target _ := hOnly.2
          have hSroa : sroaInstr target regBase (.allocBox target initFields) =
              initScalars regBase initFields := by simp [sroaInstr]
          rw [hSroa]
          have h1 := execProg_initScalars_preserves_heap_rc promo regBase initFields
          have h2 := ih hRestOnly (execProg promo (initScalars regBase initFields))
          exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
      | allocOther _ b _ hne => exact absurd hOnly.1 hne
      | loadTarget k dst f _ =>
          have hRestOnly : targetOnlyBoxOps target _ := hOnly.2
          have hSroa : sroaInstr target regBase (.loadField dst target f) =
              [.movReg dst (slotReg regBase f)] := by simp [sroaInstr]
          rw [hSroa]
          simp only [execProg]
          have h1 : (execInstr promo (.movReg dst (slotReg regBase f))).heap = promo.heap ∧
                    (execInstr promo (.movReg dst (slotReg regBase f))).rc = promo.rc := by
            unfold execInstr; split <;> exact ⟨rfl, rfl⟩
          have h2 := ih hRestOnly (execInstr promo (.movReg dst (slotReg regBase f)))
          exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
      | loadOther _ _ b _ hne _ => exact absurd hOnly.1 hne
      | storeTarget k f src _ =>
          have hRestOnly : targetOnlyBoxOps target _ := hOnly.2
          have hSroa : sroaInstr target regBase (.storeField target f src) =
              [.movReg (slotReg regBase f) src] := by simp [sroaInstr]
          rw [hSroa]
          simp only [execProg]
          have h1 : (execInstr promo (.movReg (slotReg regBase f) src)).heap = promo.heap ∧
                    (execInstr promo (.movReg (slotReg regBase f) src)).rc = promo.rc := by
            unfold execInstr; split <;> exact ⟨rfl, rfl⟩
          have h2 := ih hRestOnly (execInstr promo (.movReg (slotReg regBase f) src))
          exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
      | storeOther _ b _ _ hne _ => exact absurd hOnly.1 hne
      | rcIncTarget k =>
          have hRestOnly : targetOnlyBoxOps target _ := hOnly.2
          have hSroa : sroaInstr target regBase (.rcInc target) = [] := by simp [sroaInstr]
          rw [hSroa]
          exact ih hRestOnly promo
      | rcIncOther _ b hne => exact absurd hOnly.1 hne
      | rcDecTargetLive k =>
          have hRestOnly : targetOnlyBoxOps target _ := hOnly.2
          have hSroa : sroaInstr target regBase (.rcDec target) = [] := by simp [sroaInstr]
          rw [hSroa]
          exact ih hRestOnly promo
      | rcDecTargetFree =>
          have hRestOnly : targetOnlyBoxOps target _ := hOnly.2
          have hSroa : sroaInstr target regBase (.rcDec target) = [] := by simp [sroaInstr]
          rw [hSroa]
          exact ih hRestOnly promo
      | rcDecOther _ b hne => exact absurd hOnly.1 hne
      | movUser _ dst src _ _ =>
          simp only [sroaInstr, execProg]
          have h1 : (execInstr promo (.movReg dst src)).heap = promo.heap ∧
                    (execInstr promo (.movReg dst src)).rc = promo.rc := by
            unfold execInstr; split <;> exact ⟨rfl, rfl⟩
          have h2 := ih hOnly (execInstr promo (.movReg dst src))
          exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
      | addUser _ dst lhs rhs _ _ _ =>
          simp only [sroaInstr, execProg]
          have h1 : (execInstr promo (.addReg dst lhs rhs)).heap = promo.heap ∧
                    (execInstr promo (.addReg dst lhs rhs)).rc = promo.rc := by
            unfold execInstr; split <;> exact ⟨rfl, rfl⟩
          have h2 := ih hOnly (execInstr promo (.addReg dst lhs rhs))
          exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
      | constUser _ dst v _ =>
          simp only [sroaInstr, execProg]
          have h1 : (execInstr promo (.constReg dst v)).heap = promo.heap ∧
                    (execInstr promo (.constReg dst v)).rc = promo.rc := by
            unfold execInstr; split <;> exact ⟨rfl, rfl⟩
          have h2 := ih hOnly (execInstr promo (.constReg dst v))
          exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
      | aliasOther _ _ b _ _ hne _ => exact absurd hOnly.1 hne
      | escapeOther _ b _ _ hne => exact absurd hOnly.1 hne

/-- **Theorem 14 (`sroa_exact_rc_savings_target_only`)**:
    When a target-only valid program starts from a clean state (`rc = 0`, empty heap),
    zero-alias SROA preserves every user register (`< regBase`) identically while
    performing strictly zero heap allocations, zero RC ops, and zero live heap boxes. -/
theorem sroa_exact_rc_savings_target_only
    (target regBase : Nat) {ph1 ph2 : BoxPhase} {prog : List Instr}
    (hValid : ValidProg target regBase ph1 prog ph2)
    (hOnly : targetOnlyBoxOps target prog)
    {base promo : MachineState}
    (hSim : SroaSim target regBase ph1 base promo)
    (hPromoZero : promo.rc = { allocs := 0, rcIncs := 0, rcDecs := 0, frees := 0 })
    (hPromoEmpty : ∀ b, promo.heap b = none) :
    (execProg promo (sroaProg target regBase prog)).rc =
      { allocs := 0, rcIncs := 0, rcDecs := 0, frees := 0 } ∧
    (∀ b, (execProg promo (sroaProg target regBase prog)).heap b = none) ∧
    (∀ r, r < regBase →
      (execProg promo (sroaProg target regBase prog)).regs r = (execProg base prog).regs r) := by
  have hZero := sroa_eliminates_all_target_rc_and_heap_ops target regBase hValid hOnly promo
  refine ⟨by rw [hZero.2, hPromoZero], ?_, ?_⟩
  · intro b
    rw [hZero.1]
    exact hPromoEmpty b
  · intro r hr
    exact sroa_preserves_all_user_regs target regBase hValid hSim r hr

/-! ## Section 7: Negative-Control Counterexample Theorems -/

/-- Empty initial machine state for concrete counterexamples and witnesses. -/
def emptyState : MachineState :=
  { regs := fun _ => 0
    heap := fun _ => none
    rc := { allocs := 0, rcIncs := 0, rcDecs := 0, frees := 0 }
    faulted := false }

/-- **Theorem 15 (`neg_alias_mutation_breaks_sroa`)**:
    Negative control #1: if an aliased handle mutates box `0` (`aliasStore 99 0 0 1`),
    applying SROA without the zero-alias guard causes a missing-box fault and diverges
    from baseline semantics (`base.regs 2 = 99`, `base.faulted = false`, whereas
    `promo.faulted = true`, `promo.regs 2 = 0`). -/
theorem neg_alias_mutation_breaks_sroa :
    let prog : List Instr := [
      .allocBox 0 [(0, 42)],
      .constReg 1 99,
      .aliasStore 99 0 0 1,
      .loadField 2 0 0,
      .rcDec 0
    ]
    let baseEnd  := execProg emptyState prog
    let promoEnd := execProg emptyState (sroaProg 0 10 prog)
    baseEnd.faulted = false ∧
    baseEnd.regs 2 = 99 ∧
    promoEnd.faulted = true ∧
    promoEnd.regs 2 = 0 ∧
    baseEnd.regs 2 ≠ promoEnd.regs 2 := by
  decide

/-- **Theorem 16 (`neg_escape_external_write_breaks_sroa`)**:
    Negative control #2: if box `0` escapes and is mutated externally (`escapeMutate 0 0 123`),
    applying SROA without the non-escape guard causes a missing-box fault and diverges
    from baseline semantics (`base.regs 1 = 123`, `base.faulted = false`, whereas
    `promo.faulted = true`, `promo.regs 1 = 0`). -/
theorem neg_escape_external_write_breaks_sroa :
    let prog : List Instr := [
      .allocBox 0 [(0, 7)],
      .escapeMutate 0 0 123,
      .loadField 1 0 0,
      .rcDec 0
    ]
    let baseEnd  := execProg emptyState prog
    let promoEnd := execProg emptyState (sroaProg 0 10 prog)
    baseEnd.faulted = false ∧
    baseEnd.regs 1 = 123 ∧
    promoEnd.faulted = true ∧
    promoEnd.regs 1 = 0 ∧
    baseEnd.regs 1 ≠ promoEnd.regs 1 := by
  decide

/-- **Theorem 17 (`neg_reg_collision_breaks_sroa`)**:
    Negative control #3: if `regBase = 0` collides with user register `0`, storing to
    field `0` clobbers live user register `0` (`10 → 77`), breaking observational parity. -/
theorem neg_reg_collision_breaks_sroa :
    let prog : List Instr := [
      .constReg 0 10,
      .constReg 1 77,
      .allocBox 0 [(0, 5)],
      .storeField 0 0 1,
      .rcDec 0
    ]
    (execProg emptyState prog).regs 0 = 10 ∧
    (execProg emptyState (sroaProg 0 0 prog)).regs 0 = 77 ∧
    (execProg emptyState prog).regs 0 ≠ (execProg emptyState (sroaProg 0 0 prog)).regs 0 := by
  decide

/-! ## Section 8: Executable End-to-End Concrete Witness (`decide`) -/

/-- Concrete ZedPL program exercising box allocation, field store, balanced RC inc/dec,
    field loads, scalar addition, and scope-exit free. -/
def sampleSroaProg : List Instr := [
  .allocBox 0 [(0, 10), (1, 20)],
  .constReg 0 5,
  .storeField 0 0 0,
  .rcInc 0,
  .loadField 1 0 0,
  .loadField 2 0 1,
  .addReg 3 1 2,
  .rcDec 0,
  .rcDec 0
]

/-- **Theorem 18 (`witness_end_to_end_sroa_exact_and_zero_rc`)**:
    End-to-end executable witness: baseline executes 1 alloc, 1 rcInc, 2 rcDecs,
    and 1 free to compute `r3 = 25`, while zero-alias SROA computes the exact same `r3 = 25`
    with 0 allocs, 0 rcIncs, 0 rcDecs, 0 frees, and `faulted = false`. -/
theorem witness_end_to_end_sroa_exact_and_zero_rc :
    let baseEnd  := execProg emptyState sampleSroaProg
    let promoEnd := execProg emptyState (sroaProg 0 10 sampleSroaProg)
    baseEnd.regs 3 = 25 ∧
    promoEnd.regs 3 = 25 ∧
    baseEnd.faulted = false ∧
    promoEnd.faulted = false ∧
    baseEnd.rc = { allocs := 1, rcIncs := 1, rcDecs := 2, frees := 1 } ∧
    promoEnd.rc = { allocs := 0, rcIncs := 0, rcDecs := 0, frees := 0 } := by
  decide

end ZedVerify.ZeroAliasSroaSound
