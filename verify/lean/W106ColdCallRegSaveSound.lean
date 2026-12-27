/-!
# Cold-Call Register Save Soundness (`verify/lean/W106ColdCallRegSaveSound.lean`)

Standalone zero-trust Lean 4 formalization (pure `Init` only; zero `import`, `sorry`, `admit`,
`axiom`, `opaque`, `unsafe`, `partial`, `native_decide`, `#eval`) proving register-allocation
soundness of preserving live caller-saved GPRs in a hot loop across cold-block-only slow-path
calls by saving and restoring live caller-saved registers strictly along the cold stub edge.

Verify:
  lean --trust=0 -DwarningAsError=true verify/lean/W106ColdCallRegSaveSound.lean
  bash scripts/check_lean_proofs.sh verify/lean/W106ColdCallRegSaveSound.lean
-/

namespace ZedVerify.W106ColdCallRegSaveSound

/-! ## 1. Registers, ABI Classification, and Spill-Slot Layout -/

abbrev Reg := Nat
abbrev Slot := Nat
abbrev Val := Int
/-- Platform ABI and cold-stub spill-frame layout specification. -/
structure ABISpec where
  isCallerSaved : Reg → Bool
  slotOf        : Reg → Slot
  isSpillSlot   : Slot → Bool

/-- Validity of a cold-stub save list: duplicate-free, strictly caller-saved,
    mapped into the dedicated spill-slot region, and pairwise non-aliasing. -/
structure SpillLayoutValid (abi : ABISpec) (saveList : List Reg) : Prop where
  nodup       : saveList.Nodup
  callerOnly  : ∀ r ∈ saveList, abi.isCallerSaved r = true
  inSpillArea : ∀ r ∈ saveList, abi.isSpillSlot (abi.slotOf r) = true
  slotInj     : ∀ r₁ ∈ saveList, ∀ r₂ ∈ saveList,
    abi.slotOf r₁ = abi.slotOf r₂ → r₁ = r₂

/-- Every live caller-saved register is covered by `saveList`. -/
def CoversLiveCallerSaved (abi : ABISpec) (live : Reg → Bool) (saveList : List Reg) : Prop :=
  ∀ r, live r = true → abi.isCallerSaved r = true → r ∈ saveList

/-! ## 2. Machine State and Observational Equivalence -/

/-- Register-machine state with GPR file, linear memory, and spill-operation counter. -/
structure MachineState where
  regs     : Reg → Val
  mem      : Slot → Val
  spillOps : Nat

def MachineState.writeReg (s : MachineState) (r : Reg) (v : Val) : MachineState :=
  { s with regs := fun r' => if r' = r then v else s.regs r' }

def MachineState.writeMem (s : MachineState) (a : Slot) (v : Val) : MachineState :=
  { s with mem := fun a' => if a' = a then v else s.mem a' }

def MachineState.bumpSpill (s : MachineState) : MachineState :=
  { s with spillOps := s.spillOps + 1 }

/-- Two states agree on all registers satisfying predicate `P`. -/
def RegsEqOn (P : Reg → Prop) (s₁ s₂ : MachineState) : Prop :=
  ∀ r, P r → s₁.regs r = s₂.regs r

/-- Two states agree on all non-spill memory slots. -/
def NonSpillMemEq (abi : ABISpec) (s₁ s₂ : MachineState) : Prop :=
  ∀ a, abi.isSpillSlot a = false → s₁.mem a = s₂.mem a

/-- Full observable equivalence on live registers and non-spill memory. -/
def ObsEq (abi : ABISpec) (live : Reg → Bool) (s₁ s₂ : MachineState) : Prop :=
  RegsEqOn (fun r => live r = true) s₁ s₂ ∧ NonSpillMemEq abi s₁ s₂

theorem ObsEq.refl (abi : ABISpec) (live : Reg → Bool) (s : MachineState) : ObsEq abi live s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem ObsEq.symm {abi : ABISpec} {live : Reg → Bool} {s₁ s₂ : MachineState}
    (h : ObsEq abi live s₁ s₂) : ObsEq abi live s₂ s₁ :=
  ⟨fun r hr => (h.1 r hr).symm, fun a ha => (h.2 a ha).symm⟩

theorem ObsEq.trans {abi : ABISpec} {live : Reg → Bool} {s₁ s₂ s₃ : MachineState}
    (h₁₂ : ObsEq abi live s₁ s₂) (h₂₃ : ObsEq abi live s₂ s₃) :
    ObsEq abi live s₁ s₃ :=
  ⟨fun r hr => (h₁₂.1 r hr).trans (h₂₃.1 r hr),
   fun a ha => (h₁₂.2 a ha).trans (h₂₃.2 a ha)⟩

/-! ## 3. ABI-Compliant Cold Callee Contract -/

/-- ABI-compliant cold slow-path call: preserves callee-saved regs, spill slots, and
    `spillOps`, with observable effects depending only on live regs and non-spill memory. -/
structure CalleeSpec (abi : ABISpec) (live : Reg → Bool)
    (callee : MachineState → MachineState) : Prop where
  preservesCalleeSaved : ∀ s r, abi.isCallerSaved r = false → (callee s).regs r = s.regs r
  preservesSpillSlots  : ∀ s a, abi.isSpillSlot a = true → (callee s).mem a = s.mem a
  preservesSpillOps    : ∀ s, (callee s).spillOps = s.spillOps
  obsCongr             : ∀ s₁ s₂, ObsEq abi live s₁ s₂ →
    (∀ r, (callee s₁).regs r = (callee s₂).regs r) ∧
    NonSpillMemEq abi (callee s₁) (callee s₂)

/-! ## 4. Executable Cold-Stub Save & Restore Operations -/

/-- Save each register in `rs` to its dedicated spill slot along the cold entry edge. -/
def saveRegs (abi : ABISpec) : List Reg → MachineState → MachineState
  | [], s => s
  | r :: rs, s => saveRegs abi rs ((s.writeMem (abi.slotOf r) (s.regs r)).bumpSpill)

/-- Restore each register in `rs` from its dedicated spill slot along the cold exit edge. -/
def restoreRegs (abi : ABISpec) : List Reg → MachineState → MachineState
  | [], s => s
  | r :: rs, s => restoreRegs abi rs ((s.writeReg r (s.mem (abi.slotOf r))).bumpSpill)

/-- Cold-stub wrapper: save `saveList`, invoke `callee`, restore `saveList`. -/
def execColdStub (abi : ABISpec) (saveList : List Reg)
    (callee : MachineState → MachineState) (s : MachineState) : MachineState :=
  restoreRegs abi saveList (callee (saveRegs abi saveList s))

theorem saveRegs_regs (abi : ABISpec) (rs : List Reg) (s : MachineState) (r : Reg) :
    (saveRegs abi rs s).regs r = s.regs r := by
  induction rs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [saveRegs, MachineState.writeMem, MachineState.bumpSpill]; exact ih _

theorem saveRegs_spillOps (abi : ABISpec) (rs : List Reg) (s : MachineState) :
    (saveRegs abi rs s).spillOps = s.spillOps + rs.length := by
  induction rs generalizing s with
  | nil => simp [saveRegs]
  | cons x xs ih =>
      simp only [saveRegs, List.length_cons]
      rw [ih]; simp only [MachineState.bumpSpill, MachineState.writeMem]; omega

theorem saveRegs_mem_other (abi : ABISpec) (rs : List Reg) (s : MachineState) (a : Slot)
    (h : ∀ r ∈ rs, abi.slotOf r ≠ a) :
    (saveRegs abi rs s).mem a = s.mem a := by
  induction rs generalizing s with
  | nil => rfl
  | cons x xs ih =>
      have hx : abi.slotOf x ≠ a := h x (List.mem_cons_self ..)
      have hxs : ∀ r ∈ xs, abi.slotOf r ≠ a := fun r hr => h r (List.mem_cons_of_mem x hr)
      simp only [saveRegs]; rw [ih _ hxs]
      simp [MachineState.bumpSpill, MachineState.writeMem, Ne.symm hx]

theorem saveRegs_nonSpill_mem (abi : ABISpec) (rs : List Reg) (s : MachineState)
    (hArea : ∀ r ∈ rs, abi.isSpillSlot (abi.slotOf r) = true) :
    NonSpillMemEq abi (saveRegs abi rs s) s := by
  intro a ha
  apply saveRegs_mem_other abi rs s a
  intro r hr heq
  have ht := hArea r hr; rw [heq, ha] at ht; contradiction

theorem saveRegs_mem_of_mem (abi : ABISpec) (rs : List Reg) (s : MachineState) (r : Reg)
    (hNodup : rs.Nodup)
    (hInj : ∀ r₁ ∈ rs, ∀ r₂ ∈ rs, abi.slotOf r₁ = abi.slotOf r₂ → r₁ = r₂)
    (hr : r ∈ rs) :
    (saveRegs abi rs s).mem (abi.slotOf r) = s.regs r := by
  induction rs generalizing s with
  | nil => cases hr
  | cons x xs ih =>
      rw [List.nodup_cons] at hNodup
      rcases hNodup with ⟨hxNotIn, hxsNodup⟩
      have hxsInj : ∀ r₁ ∈ xs, ∀ r₂ ∈ xs,
          abi.slotOf r₁ = abi.slotOf r₂ → r₁ = r₂ :=
        fun r₁ h₁ r₂ h₂ hEq =>
          hInj r₁ (List.mem_cons_of_mem x h₁) r₂ (List.mem_cons_of_mem x h₂) hEq
      simp only [saveRegs]
      cases List.mem_cons.mp hr with
      | inl hrx =>
          subst hrx
          have hOther : ∀ y ∈ xs, abi.slotOf y ≠ abi.slotOf r := by
            intro y hy hEq
            have hyr : y = r :=
              hInj y (List.mem_cons_of_mem r hy) r (List.mem_cons_self ..) hEq
            exact hxNotIn (hyr ▸ hy)
          rw [saveRegs_mem_other abi xs _ (abi.slotOf r) hOther]
          simp [MachineState.bumpSpill, MachineState.writeMem]
      | inr hrxs => rw [ih _ hxsNodup hxsInj hrxs]; rfl

theorem restoreRegs_mem (abi : ABISpec) (rs : List Reg) (s : MachineState) (a : Slot) :
    (restoreRegs abi rs s).mem a = s.mem a := by
  induction rs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [restoreRegs, MachineState.writeReg, MachineState.bumpSpill]; exact ih _

theorem restoreRegs_spillOps (abi : ABISpec) (rs : List Reg) (s : MachineState) :
    (restoreRegs abi rs s).spillOps = s.spillOps + rs.length := by
  induction rs generalizing s with
  | nil => simp [restoreRegs]
  | cons x xs ih =>
      simp only [restoreRegs, List.length_cons]
      rw [ih]; simp only [MachineState.bumpSpill, MachineState.writeReg]; omega

theorem restoreRegs_regs_of_not_mem (abi : ABISpec) (rs : List Reg) (s : MachineState)
    (r : Reg) (hNot : r ∉ rs) :
    (restoreRegs abi rs s).regs r = s.regs r := by
  induction rs generalizing s with
  | nil => rfl
  | cons x xs ih =>
      have hrx : r ≠ x := fun h => hNot (h ▸ List.mem_cons_self ..)
      have hrxs : r ∉ xs := fun h => hNot (List.mem_cons_of_mem x h)
      simp only [restoreRegs]; rw [ih _ hrxs]
      simp [MachineState.bumpSpill, MachineState.writeReg, hrx]

theorem restoreRegs_regs_of_mem (abi : ABISpec) (rs : List Reg) (s : MachineState) (r : Reg)
    (hNodup : rs.Nodup) (hr : r ∈ rs) :
    (restoreRegs abi rs s).regs r = s.mem (abi.slotOf r) := by
  induction rs generalizing s with
  | nil => cases hr
  | cons x xs ih =>
      rw [List.nodup_cons] at hNodup
      rcases hNodup with ⟨hxNotIn, hxsNodup⟩
      simp only [restoreRegs]
      cases List.mem_cons.mp hr with
      | inl hrx =>
          subst hrx
          rw [restoreRegs_regs_of_not_mem abi xs _ r hxNotIn]
          simp [MachineState.bumpSpill, MachineState.writeReg]
      | inr hrxs => rw [ih _ hxsNodup hrxs]; rfl

/-! ## 5. Cold-Stub Edge Preservation & Observational Equivalence Theorems -/

section ColdStubTheorems

variable {abi : ABISpec} {live : Reg → Bool} {saveList : List Reg}
variable {callee : MachineState → MachineState}

/-- Every register in `saveList` is restored to its pre-call value after `execColdStub`. -/
theorem execColdStub_preserves_saved_reg
    (hLayout : SpillLayoutValid abi saveList) (hCallee : CalleeSpec abi live callee)
    (s : MachineState) (r : Reg) (hr : r ∈ saveList) :
    (execColdStub abi saveList callee s).regs r = s.regs r := by
  unfold execColdStub
  rw [restoreRegs_regs_of_mem abi saveList _ r hLayout.nodup hr]
  rw [hCallee.preservesSpillSlots _ (abi.slotOf r) (hLayout.inSpillArea r hr)]
  exact saveRegs_mem_of_mem abi saveList s r hLayout.nodup hLayout.slotInj hr

/-- Every callee-saved register is preserved across `execColdStub`. -/
theorem execColdStub_preserves_callee_saved
    (hLayout : SpillLayoutValid abi saveList) (hCallee : CalleeSpec abi live callee)
    (s : MachineState) (r : Reg) (hcs : abi.isCallerSaved r = false) :
    (execColdStub abi saveList callee s).regs r = s.regs r := by
  have hNotIn : r ∉ saveList := by
    intro hr; have ht := hLayout.callerOnly r hr; rw [hcs] at ht; contradiction
  unfold execColdStub
  rw [restoreRegs_regs_of_not_mem abi saveList _ r hNotIn]
  rw [hCallee.preservesCalleeSaved _ r hcs]
  exact saveRegs_regs abi saveList s r

/-- Every live register (caller-saved or callee-saved) is preserved across `execColdStub`. -/
theorem execColdStub_preserves_all_live
    (hLayout : SpillLayoutValid abi saveList)
    (hCover : CoversLiveCallerSaved abi live saveList)
    (hCallee : CalleeSpec abi live callee) (s : MachineState) :
    RegsEqOn (fun r => live r = true) (execColdStub abi saveList callee s) s := by
  intro r hlive
  cases hcs : abi.isCallerSaved r with
  | false => exact execColdStub_preserves_callee_saved hLayout hCallee s r hcs
  | true => exact execColdStub_preserves_saved_reg hLayout hCallee s r (hCover r hlive hcs)

/-- `saveRegs` preserves observable equivalence (`ObsEq`) with the pre-save state. -/
theorem saveRegs_obsEq (hLayout : SpillLayoutValid abi saveList) (s : MachineState) :
    ObsEq abi live (saveRegs abi saveList s) s :=
  ⟨fun r _ => saveRegs_regs abi saveList s r,
   saveRegs_nonSpill_mem abi saveList s hLayout.inSpillArea⟩

/-- Any non-saved register (e.g., a dead return register) receives the exact callee output. -/
theorem execColdStub_nonSaved_reg_eq_callee
    (hLayout : SpillLayoutValid abi saveList) (hCallee : CalleeSpec abi live callee)
    (s : MachineState) (r : Reg) (hNotIn : r ∉ saveList) :
    (execColdStub abi saveList callee s).regs r = (callee s).regs r := by
  unfold execColdStub
  rw [restoreRegs_regs_of_not_mem abi saveList _ r hNotIn]
  exact (hCallee.obsCongr _ _ (saveRegs_obsEq hLayout s)).1 r

/-- Non-spill memory after `execColdStub` matches calling `callee s` directly. -/
theorem execColdStub_nonSpill_mem_eq_callee
    (hLayout : SpillLayoutValid abi saveList) (hCallee : CalleeSpec abi live callee)
    (s : MachineState) :
    NonSpillMemEq abi (execColdStub abi saveList callee s) (callee s) := by
  intro a ha; unfold execColdStub; rw [restoreRegs_mem]
  exact (hCallee.obsCongr _ _ (saveRegs_obsEq hLayout s)).2 a ha

/-- Exact spill-operation cost of a single cold-stub traversal: `2 * saveList.length`. -/
theorem execColdStub_spillOps (hCallee : CalleeSpec abi live callee) (s : MachineState) :
    (execColdStub abi saveList callee s).spillOps = s.spillOps + 2 * saveList.length := by
  unfold execColdStub
  rw [restoreRegs_spillOps, hCallee.preservesSpillOps, saveRegs_spillOps]; omega

end ColdStubTheorems

/-! ## 6. Hot-Loop / Cold-Block CFG State Machine & Multi-Step Simulation -/

/-- Specification of the hot loop body and cold-branch guard. -/
structure HotLoopSpec (abi : ABISpec) (live : Reg → Bool)
    (takeCold : MachineState → Bool) (hotBody : MachineState → MachineState) : Prop where
  guardCongr       : ∀ s₁ s₂, ObsEq abi live s₁ s₂ → takeCold s₁ = takeCold s₂
  bodyCongr        : ∀ s₁ s₂, ObsEq abi live s₁ s₂ →
    ObsEq abi live (hotBody s₁) (hotBody s₂)
  bodyZeroSpillOps : ∀ s, (hotBody s).spillOps = s.spillOps

/-- Ideal (unclobbered-live) cold call semantics: preserves all live registers while
    applying `callee`'s exact non-spill memory updates and non-live register writes. -/
def idealColdCall (live : Reg → Bool) (callee : MachineState → MachineState)
    (s : MachineState) : MachineState :=
  let c := callee s
  { regs := fun r => if live r then s.regs r else c.regs r, mem := c.mem, spillOps := s.spillOps }

/-- One iteration of the optimized hot loop with cold-stub-only spilling. -/
def stepLoopOpt (abi : ABISpec) (saveList : List Reg)
    (takeCold : MachineState → Bool) (callee : MachineState → MachineState)
    (hotBody : MachineState → MachineState) (s : MachineState) : MachineState :=
  if takeCold s then hotBody (execColdStub abi saveList callee s) else hotBody s

/-- One iteration of the ideal unclobbered hot loop. -/
def stepLoopIdeal (live : Reg → Bool)
    (takeCold : MachineState → Bool) (callee : MachineState → MachineState)
    (hotBody : MachineState → MachineState) (s : MachineState) : MachineState :=
  if takeCold s then hotBody (idealColdCall live callee s) else hotBody s

/-- Execute `n` iterations of the optimized hot loop. -/
def execLoopOpt (abi : ABISpec) (saveList : List Reg)
    (takeCold : MachineState → Bool) (callee : MachineState → MachineState)
    (hotBody : MachineState → MachineState) : Nat → MachineState → MachineState
  | 0, s => s
  | n + 1, s =>
      execLoopOpt abi saveList takeCold callee hotBody n (stepLoopOpt abi saveList takeCold callee hotBody s)

/-- Execute `n` iterations of the ideal unclobbered hot loop. -/
def execLoopIdeal (live : Reg → Bool)
    (takeCold : MachineState → Bool) (callee : MachineState → MachineState)
    (hotBody : MachineState → MachineState) : Nat → MachineState → MachineState
  | 0, s => s
  | n + 1, s =>
      execLoopIdeal live takeCold callee hotBody n (stepLoopIdeal live takeCold callee hotBody s)

/-- Count how many times the cold path is taken over `n` iterations of `execLoopOpt`. -/
def coldTripCount (abi : ABISpec) (saveList : List Reg)
    (takeCold : MachineState → Bool) (callee : MachineState → MachineState)
    (hotBody : MachineState → MachineState) : Nat → MachineState → Nat
  | 0, _ => 0
  | n + 1, s =>
      (if takeCold s then 1 else 0) +
      coldTripCount abi saveList takeCold callee hotBody n
        (stepLoopOpt abi saveList takeCold callee hotBody s)

section LoopTheorems

variable {abi : ABISpec} {live : Reg → Bool} {saveList : List Reg}
variable {takeCold : MachineState → Bool}
variable {callee hotBody : MachineState → MachineState}

/-- Single-step equivalence between `execColdStub` and `idealColdCall` under `ObsEq`. -/
theorem execColdStub_simulates_ideal
    (hLayout : SpillLayoutValid abi saveList)
    (hCover : CoversLiveCallerSaved abi live saveList)
    (hCallee : CalleeSpec abi live callee)
    {sOpt sIdeal : MachineState} (hEq : ObsEq abi live sOpt sIdeal) :
    ObsEq abi live (execColdStub abi saveList callee sOpt) (idealColdCall live callee sIdeal) := by
  constructor
  · intro r hlive
    have h1 := execColdStub_preserves_all_live hLayout hCover hCallee sOpt r hlive
    simp only [idealColdCall, hlive, ↓reduceIte]
    exact h1.trans (hEq.1 r hlive)
  · intro a ha
    have h1 := execColdStub_nonSpill_mem_eq_callee hLayout hCallee sOpt a ha
    have h2 := (hCallee.obsCongr sOpt sIdeal hEq).2 a ha
    simp only [idealColdCall]
    exact h1.trans h2

/-- Multi-iteration soundness: `execLoopOpt` simulates `execLoopIdeal` for arbitrary `n`. -/
theorem execLoopOpt_simulates_ideal
    (hLayout : SpillLayoutValid abi saveList)
    (hCover : CoversLiveCallerSaved abi live saveList)
    (hCallee : CalleeSpec abi live callee) (hLoop : HotLoopSpec abi live takeCold hotBody)
    (n : Nat) {sOpt sIdeal : MachineState} (hEq : ObsEq abi live sOpt sIdeal) :
    ObsEq abi live
      (execLoopOpt abi saveList takeCold callee hotBody n sOpt)
      (execLoopIdeal live takeCold callee hotBody n sIdeal) := by
  induction n generalizing sOpt sIdeal with
  | zero => exact hEq
  | succ k ih =>
      apply ih
      have hg : takeCold sOpt = takeCold sIdeal := hLoop.guardCongr sOpt sIdeal hEq
      simp only [stepLoopOpt, stepLoopIdeal, hg]
      cases htc : takeCold sIdeal with
      | false => exact hLoop.bodyCongr sOpt sIdeal hEq
      | true =>
          exact hLoop.bodyCongr _ _ (execColdStub_simulates_ideal hLayout hCover hCallee hEq)

/-- Exact spill-operation accounting over `n` iterations:
    spills occur strictly along the cold stub edge (`2 * |saveList|` per cold trip). -/
theorem execLoopOpt_spillOps_exact
    (hCallee : CalleeSpec abi live callee) (hLoop : HotLoopSpec abi live takeCold hotBody)
    (n : Nat) (s : MachineState) :
    (execLoopOpt abi saveList takeCold callee hotBody n s).spillOps =
      s.spillOps + 2 * saveList.length *
        coldTripCount abi saveList takeCold callee hotBody n s := by
  induction n generalizing s with
  | zero => simp [execLoopOpt, coldTripCount]
  | succ k ih =>
      simp only [execLoopOpt, coldTripCount]
      rw [ih (stepLoopOpt abi saveList takeCold callee hotBody s)]
      cases htc : takeCold s with
      | false =>
          simp only [stepLoopOpt, htc, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          rw [hLoop.bodyZeroSpillOps]
      | true =>
          simp only [stepLoopOpt, htc, ↓reduceIte]
          rw [hLoop.bodyZeroSpillOps, execColdStub_spillOps hCallee, Nat.mul_add, Nat.mul_one]
          omega

/-- Zero hot-path spill cost: when `coldTripCount = 0`, zero spill ops are executed. -/
theorem execLoopOpt_hot_only_zero_spills
    (hCallee : CalleeSpec abi live callee) (hLoop : HotLoopSpec abi live takeCold hotBody)
    (n : Nat) (s : MachineState)
    (hHotOnly : coldTripCount abi saveList takeCold callee hotBody n s = 0) :
    (execLoopOpt abi saveList takeCold callee hotBody n s).spillOps = s.spillOps := by
  rw [execLoopOpt_spillOps_exact hCallee hLoop n s, hHotOnly]; simp

/-- Cold-trip count is always bounded by the iteration count `n`. -/
theorem coldTripCount_le_iters (n : Nat) (s : MachineState) :
    coldTripCount abi saveList takeCold callee hotBody n s ≤ n := by
  induction n generalizing s with
  | zero => simp [coldTripCount]
  | succ k ih =>
      simp only [coldTripCount]
      have hk := ih (stepLoopOpt abi saveList takeCold callee hotBody s)
      cases takeCold s <;> simp <;> omega

/-- Cold-stub spilling never exceeds always-spill-per-iteration cost (`2 * |saveList| * n`). -/
theorem execLoopOpt_spillOps_le_always_spill
    (hCallee : CalleeSpec abi live callee) (hLoop : HotLoopSpec abi live takeCold hotBody)
    (n : Nat) (s : MachineState) :
    (execLoopOpt abi saveList takeCold callee hotBody n s).spillOps ≤
      s.spillOps + 2 * saveList.length * n := by
  rw [execLoopOpt_spillOps_exact hCallee hLoop n s]
  have hle := coldTripCount_le_iters (abi := abi) (saveList := saveList)
    (takeCold := takeCold) (callee := callee) (hotBody := hotBody) n s
  have hmul : 2 * saveList.length * coldTripCount abi saveList takeCold callee hotBody n s ≤
      2 * saveList.length * n := Nat.mul_le_mul_left (2 * saveList.length) hle
  omega

/-- Master soundness theorem packaging cold-stub preservation, multi-iteration hot-loop
    simulation, exact cold-edge spill accounting, and zero hot-path spill cost. -/
theorem w106_cold_call_reg_save_sound
    (hLayout : SpillLayoutValid abi saveList)
    (hCover : CoversLiveCallerSaved abi live saveList)
    (hCallee : CalleeSpec abi live callee) (hLoop : HotLoopSpec abi live takeCold hotBody)
    (n : Nat) (s : MachineState) :
    RegsEqOn (fun r => live r = true) (execColdStub abi saveList callee s) s ∧
    NonSpillMemEq abi (execColdStub abi saveList callee s) (callee s) ∧
    ObsEq abi live
      (execLoopOpt abi saveList takeCold callee hotBody n s)
      (execLoopIdeal live takeCold callee hotBody n s) ∧
    (execLoopOpt abi saveList takeCold callee hotBody n s).spillOps =
      s.spillOps + 2 * saveList.length *
        coldTripCount abi saveList takeCold callee hotBody n s ∧
    (coldTripCount abi saveList takeCold callee hotBody n s = 0 →
      (execLoopOpt abi saveList takeCold callee hotBody n s).spillOps = s.spillOps) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact execColdStub_preserves_all_live hLayout hCover hCallee s
  · exact execColdStub_nonSpill_mem_eq_callee hLayout hCallee s
  · exact execLoopOpt_simulates_ideal hLayout hCover hCallee hLoop n (ObsEq.refl abi live s)
  · exact execLoopOpt_spillOps_exact hCallee hLoop n s
  · exact execLoopOpt_hot_only_zero_spills hCallee hLoop n s

end LoopTheorems

/-! ## 7. Fail-Closed Necessity Counterexamples -/

private def sampleABI : ABISpec :=
  { isCallerSaved := (· < 4), slotOf := (100 + ·), isSpillSlot := fun a => 100 ≤ a && a < 104 }

private def clobberingCallee (s : MachineState) : MachineState :=
  { s with regs := fun r => if r < 4 then -999 else s.regs r }

private def sampleState : MachineState :=
  { regs := fun r => (r : Int) + 10, mem := fun _ => 0, spillOps := 0 }

/-- Counterexample 1: omitting live caller-saved register `r = 0` allows clobbering. -/
theorem counterexample_missing_live_caller_saved_clobbered :
    (execColdStub sampleABI [1] clobberingCallee sampleState).regs 0 ≠ sampleState.regs 0 := by
  decide

/-- Counterexample 2: aliasing two live caller-saved registers onto one spill slot corrupts. -/
theorem counterexample_aliasing_spill_slots_corrupts :
    let badABI : ABISpec :=
      { isCallerSaved := fun r => r < 4, slotOf := fun _ => 100, isSpillSlot := fun a => a == 100 }
    (execColdStub badABI [0, 1] clobberingCallee sampleState).regs 0 ≠ sampleState.regs 0 := by
  decide

/-- Counterexample 3: a callee overwriting the caller's spill slot corrupts restored regs. -/
theorem counterexample_callee_clobbers_spill_slot_corrupts :
    let badCallee : MachineState → MachineState := fun s =>
      { s with regs := fun r => if r < 4 then -999 else s.regs r,
               mem := fun a => if a = 100 then -777 else s.mem a }
    (execColdStub sampleABI [0] badCallee sampleState).regs 0 ≠ sampleState.regs 0 := by
  decide

end ZedVerify.W106ColdCallRegSaveSound
