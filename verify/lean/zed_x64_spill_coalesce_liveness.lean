/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  x86-64 Register Spill-Slot Coalescing & Liveness Disjointness
  Repository: ZedPL/zedc
  Module:     verify/lean/zed_x64_spill_coalesce_liveness.lean
  Task:       w96_lean_12_x64_spill_coalesce

  Proves that merging two (or arbitrarily many) stack spill slots whose live
  intervals are pairwise disjoint preserves exact architectural register and
  store/load value semantics at every program point:
    1. General multi-slot coloring simulation (`coloring_simulation`),
       register equivalence at every PC (`coloring_preserves_regs_everywhere`),
       exact reload value preservation (`coloring_preserves_reload_values`),
       and full-program equivalence (`coloring_preserves_final_regs`).
    2. Pairwise two-slot coalescing specialization (`pairwise_coalesce_regs_everywhere`,
       `pairwise_coalesce_reload_values`, `pairwise_coalesce_final_regs`).
    3. Decidable interval disjointness (`disjointBool_iff_disjoint`).
    4. x86-64 SysV ABI `[rbp - 8*(s+1)]` slot-offset injectivity, 8-byte
       alignment, and 16-byte aligned stack-frame reduction.
    5. Necessity counterexample (`overlapping_coalesce_unsound`) showing that
       coalescing overlapping live intervals corrupts reloaded register values,
       plus a concrete disjoint coalescing witness (`disjoint_coalesce_witness`).

  Standalone Lean 4 (Init only): zero external dependencies, zero unproven holes,
  zero custom assumptions, zero warnings under `lean --trust=0 -DwarningAsError=true`.
-/

namespace ZedX64SpillCoalesce

/-- x86-64 architectural register index (RAX=0 .. R15=15). -/
abbrev Reg := Nat

/-- Abstract stack spill-slot index (mapped to `[rbp - 8*(s+1)]`). -/
abbrev Slot := Nat

/-- 64-bit machine word value. -/
abbrev Val := UInt64

/-- Machine state: architectural registers and stack spill slots. -/
structure State where
  regs  : Reg → Val
  slots : Slot → Val

def State.setReg (st : State) (r : Reg) (v : Val) : State :=
  { st with regs := fun r' => if r' = r then v else st.regs r' }

def State.setSlot (st : State) (s : Slot) (v : Val) : State :=
  { st with slots := fun s' => if s' = s then v else st.slots s' }

@[simp] theorem State.setReg_same (st : State) (r : Reg) (v : Val) :
    (st.setReg r v).regs r = v := by simp [State.setReg]

@[simp] theorem State.setReg_other (st : State) (r r' : Reg) (v : Val) (h : r' ≠ r) :
    (st.setReg r v).regs r' = st.regs r' := by simp [State.setReg, h]

@[simp] theorem State.setReg_slots (st : State) (r : Reg) (v : Val) :
    (st.setReg r v).slots = st.slots := rfl

@[simp] theorem State.setSlot_same (st : State) (s : Slot) (v : Val) :
    (st.setSlot s v).slots s = v := by simp [State.setSlot]

@[simp] theorem State.setSlot_other (st : State) (s s' : Slot) (v : Val) (h : s' ≠ s) :
    (st.setSlot s v).slots s' = st.slots s' := by simp [State.setSlot, h]

@[simp] theorem State.setSlot_regs (st : State) (s : Slot) (v : Val) :
    (st.setSlot s v).regs = st.regs := rfl

/-- Linear x86-64 IR instructions with explicit spill-slot stores and reloads. -/
inductive Instr where
  | spill   (src : Reg) (dst : Slot)
  | reload  (dst : Reg) (src : Slot)
  | mov     (dst src : Reg)
  | loadImm (dst : Reg) (imm : Val)
  | alu     (dst lhs rhs : Reg) (fn : Val → Val → Val)
  | nop

/-- Single-instruction operational semantics. -/
def step (ins : Instr) (st : State) : State :=
  match ins with
  | .spill src dst      => st.setSlot dst (st.regs src)
  | .reload dst src     => st.setReg dst (st.slots src)
  | .mov dst src        => st.setReg dst (st.regs src)
  | .loadImm dst imm    => st.setReg dst imm
  | .alu dst lhs rhs fn => st.setReg dst (fn (st.regs lhs) (st.regs rhs))
  | .nop                => st

/-- Sequential execution of an instruction list. -/
def execList : List Instr → State → State
  | [], st          => st
  | ins :: rest, st => execList rest (step ins st)

/-- State at program point `k` (after executing the first `k` instructions). -/
def execPrefix (prog : List Instr) (k : Nat) (st : State) : State :=
  execList (prog.take k) st

/-- Full-program execution. -/
def execProg (prog : List Instr) (st : State) : State :=
  execList prog st

theorem execList_append (xs ys : List Instr) (st : State) :
    execList (xs ++ ys) st = execList ys (execList xs st) := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => simp [execList, ih]

theorem execPrefix_length (prog : List Instr) (st : State) :
    execPrefix prog prog.length st = execProg prog st := by
  simp [execPrefix, execProg]

theorem take_succ_eq_append (xs : List α) (k : Nat) :
    xs.take (k + 1) =
      match xs[k]? with
      | some x => xs.take k ++ [x]
      | none   => xs.take k := by
  induction xs generalizing k with
  | nil => simp
  | cons a as ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp [List.take, ih k']
      cases as[k']? <;> simp

theorem execPrefix_succ (prog : List Instr) (k : Nat) (st : State) :
    execPrefix prog (k + 1) st =
      match prog[k]? with
      | some ins => step ins (execPrefix prog k st)
      | none     => execPrefix prog k st := by
  unfold execPrefix
  rw [take_succ_eq_append]
  cases prog[k]? with
  | none => rfl
  | some ins => simp [execList_append, execList]

/-- Closed live interval `[lo, hi]` over program points (`lo > hi` denotes empty). -/
structure Interval where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

def Interval.contains (iv : Interval) (p : Nat) : Prop :=
  iv.lo ≤ p ∧ p ≤ iv.hi

def Interval.nonEmpty (iv : Interval) : Prop :=
  iv.lo ≤ iv.hi

def Interval.disjoint (a b : Interval) : Prop :=
  ∀ p, ¬ (a.contains p ∧ b.contains p)

/-- Decidable Boolean check for interval disjointness. -/
def Interval.disjointBool (a b : Interval) : Bool :=
  (a.hi < a.lo) || (b.hi < b.lo) || (a.hi < b.lo) || (b.hi < a.lo)

/-- Exact soundness and completeness of `Interval.disjointBool`. -/
theorem disjointBool_iff_disjoint (a b : Interval) :
    a.disjointBool b = true ↔ a.disjoint b := by
  unfold Interval.disjointBool Interval.disjoint Interval.contains
  constructor
  · intro h p ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ((h1 | h2) | h3) | h4 <;> omega
  · intro h
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    by_cases h1 : a.hi < a.lo
    · exact Or.inl (Or.inl (Or.inl h1))
    · by_cases h2 : b.hi < b.lo
      · exact Or.inl (Or.inl (Or.inr h2))
      · by_cases h3 : a.hi < b.lo
        · exact Or.inl (Or.inr h3)
        · by_cases h4 : b.hi < a.lo
          · exact Or.inr h4
          · exfalso
            by_cases hle : a.lo ≤ b.lo
            · exact h b.lo ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
            · exact h a.lo ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem Interval.disjoint_symm {a b : Interval} (h : a.disjoint b) : b.disjoint a :=
  fun p ⟨hb, ha⟩ => h p ⟨ha, hb⟩

/--
  Soundness specification for a local stack spill slot's live interval `iv`:
  - `initDef`: any non-empty interval starts at `lo ≥ 1` with `spill _ s` at `lo - 1`.
  - `spillInLive`: every `spill _ s` at PC `k` has post-state `k + 1 ∈ iv`.
  - `reloadInLive`: every `reload _ s` at PC `k` has pre-state `k ∈ iv`.
-/
structure SlotLivenessValid (prog : List Instr) (s : Slot) (iv : Interval) : Prop where
  initDef      : iv.nonEmpty → 1 ≤ iv.lo ∧ ∃ r, prog[iv.lo - 1]? = some (Instr.spill r s)
  spillInLive  : ∀ k r, prog[k]? = some (Instr.spill r s) → iv.contains (k + 1)
  reloadInLive : ∀ k r, prog[k]? = some (Instr.reload r s) → iv.contains k

theorem SlotLivenessValid.not_live_zero {prog : List Instr} {s : Slot} {iv : Interval}
    (hv : SlotLivenessValid prog s iv) : ¬ iv.contains 0 := by
  intro ⟨hlo, hhi⟩
  have ⟨h1, _⟩ := hv.initDef (Nat.le_trans hlo hhi)
  omega

theorem SlotLivenessValid.live_pred {prog : List Instr} {s : Slot} {iv : Interval}
    (hv : SlotLivenessValid prog s iv) {k : Nat}
    (hlive : iv.contains (k + 1))
    (hnotSpill : ∀ r, prog[k]? ≠ some (Instr.spill r s)) :
    iv.contains k := by
  rcases hlive with ⟨hlo, hhi⟩
  have ⟨h1, r, hdef⟩ := hv.initDef (Nat.le_trans hlo hhi)
  have hneq : iv.lo ≠ k + 1 := fun heq => by rw [heq] at hdef; exact hnotSpill r hdef
  exact ⟨by omega, by omega⟩

/-- Rewrite an instruction by mapping every spill slot through `color`. -/
def colorInstr (color : Slot → Slot) : Instr → Instr
  | .spill src dst      => .spill src (color dst)
  | .reload dst src     => .reload dst (color src)
  | .mov dst src        => .mov dst src
  | .loadImm dst imm    => .loadImm dst imm
  | .alu dst lhs rhs fn => .alu dst lhs rhs fn
  | .nop                => .nop

def colorProg (color : Slot → Slot) (prog : List Instr) : List Instr :=
  prog.map (colorInstr color)

theorem colorProg_getElem? (color : Slot → Slot) (prog : List Instr) (k : Nat) :
    (colorProg color prog)[k]? = (prog[k]?).map (colorInstr color) := by
  simp [colorProg]

theorem colorProg_length (color : Slot → Slot) (prog : List Instr) :
    (colorProg color prog).length = prog.length := by
  simp [colorProg]

/-- Pairwise non-interference: distinct slots sharing a physical slot have disjoint intervals. -/
def NonInterfering (color : Slot → Slot) (ivs : Slot → Interval) : Prop :=
  ∀ s1 s2, s1 ≠ s2 → color s1 = color s2 → (ivs s1).disjoint (ivs s2)

/-- Program-point simulation relation between original and coalesced execution. -/
structure ColorRel (color : Slot → Slot) (ivs : Slot → Interval) (k : Nat)
    (st st' : State) : Prop where
  regsEq      : st.regs = st'.regs
  liveSlotsEq : ∀ s, (ivs s).contains k → st.slots s = st'.slots (color s)

/--
  Main Inductive Simulation Theorem:
  Under valid spill-slot live intervals and pairwise non-interference, the
  coalesced program maintains exact architectural register equality and exact
  value equality for every live spill slot at EVERY program point `k`.
-/
theorem coloring_simulation
    (prog : List Instr) (ivs : Slot → Interval) (color : Slot → Slot)
    (hValid : ∀ s, SlotLivenessValid prog s (ivs s))
    (hNonInterf : NonInterfering color ivs)
    (st0 : State) :
    ∀ k, ColorRel color ivs k (execPrefix prog k st0)
                              (execPrefix (colorProg color prog) k st0) := by
  intro k
  induction k with
  | zero =>
    exact ⟨rfl, fun s hlive => False.elim ((hValid s).not_live_zero hlive)⟩
  | succ k ih =>
    rw [execPrefix_succ, execPrefix_succ, colorProg_getElem?]
    cases hget : prog[k]? with
    | none =>
      simp only [Option.map_none]
      refine ⟨ih.regsEq, fun s hlive => ih.liveSlotsEq s ?_⟩
      exact (hValid s).live_pred hlive (fun _ h => by rw [hget] at h; cases h)
    | some ins =>
      simp only [Option.map_some]
      cases ins with
      | spill src dst =>
        constructor
        · simp [step, colorInstr, ih.regsEq]
        · intro s hlive
          by_cases hsd : s = dst
          · subst hsd; simp [step, colorInstr, ih.regsEq]
          · have hdstLive := (hValid dst).spillInLive k src hget
            have hcolNeq : color s ≠ color dst := fun hceq =>
              hNonInterf s dst hsd hceq (k + 1) ⟨hlive, hdstLive⟩
            have hpred := (hValid s).live_pred hlive (fun _ h => by
              rw [hget] at h; injection h with hEq; injection hEq with _ hD; exact hsd hD.symm)
            simp [step, colorInstr, hsd, hcolNeq]
            exact ih.liveSlotsEq s hpred
      | reload dst src =>
        have hvalEq := ih.liveSlotsEq src ((hValid src).reloadInLive k dst hget)
        constructor
        · funext r
          simp only [step, colorInstr, State.setReg]
          by_cases hr : r = dst <;> simp [hr, hvalEq, ih.regsEq]
        · intro s hlive
          have hpred := (hValid s).live_pred hlive (fun _ h => by rw [hget] at h; cases h)
          simp [step, colorInstr]; exact ih.liveSlotsEq s hpred
      | mov dst src =>
        refine ⟨by simp [step, colorInstr, State.setReg, ih.regsEq], fun s hlive => ?_⟩
        simp [step, colorInstr]
        exact ih.liveSlotsEq s ((hValid s).live_pred hlive (fun _ h => by rw [hget] at h; cases h))
      | loadImm dst imm =>
        refine ⟨by simp [step, colorInstr, State.setReg, ih.regsEq], fun s hlive => ?_⟩
        simp [step, colorInstr]
        exact ih.liveSlotsEq s ((hValid s).live_pred hlive (fun _ h => by rw [hget] at h; cases h))
      | alu dst lhs rhs fn =>
        refine ⟨by simp [step, colorInstr, State.setReg, ih.regsEq], fun s hlive => ?_⟩
        simp [step, colorInstr]
        exact ih.liveSlotsEq s ((hValid s).live_pred hlive (fun _ h => by rw [hget] at h; cases h))
      | nop =>
        refine ⟨by simp [step, colorInstr, ih.regsEq], fun s hlive => ?_⟩
        simp [step, colorInstr]
        exact ih.liveSlotsEq s ((hValid s).live_pred hlive (fun _ h => by rw [hget] at h; cases h))

/-- Architectural registers are identical at EVERY program point `k`. -/
theorem coloring_preserves_regs_everywhere
    (prog : List Instr) (ivs : Slot → Interval) (color : Slot → Slot)
    (hValid : ∀ s, SlotLivenessValid prog s (ivs s))
    (hNonInterf : NonInterfering color ivs)
    (st0 : State) (k : Nat) :
    (execPrefix (colorProg color prog) k st0).regs = (execPrefix prog k st0).regs :=
  ((coloring_simulation prog ivs color hValid hNonInterf st0 k).regsEq).symm

/-- Every `reload` instruction reads the EXACT same 64-bit value after coalescing. -/
theorem coloring_preserves_reload_values
    (prog : List Instr) (ivs : Slot → Interval) (color : Slot → Slot)
    (hValid : ∀ s, SlotLivenessValid prog s (ivs s))
    (hNonInterf : NonInterfering color ivs)
    (st0 : State) {k : Nat} {dst : Reg} {s : Slot}
    (hReload : prog[k]? = some (Instr.reload dst s)) :
    (execPrefix (colorProg color prog) k st0).slots (color s) =
      (execPrefix prog k st0).slots s := by
  have hlive := (hValid s).reloadInLive k dst hReload
  exact ((coloring_simulation prog ivs color hValid hNonInterf st0 k).liveSlotsEq s hlive).symm

/-- Full-program execution preserves all final architectural register values. -/
theorem coloring_preserves_final_regs
    (prog : List Instr) (ivs : Slot → Interval) (color : Slot → Slot)
    (hValid : ∀ s, SlotLivenessValid prog s (ivs s))
    (hNonInterf : NonInterfering color ivs)
    (st0 : State) :
    (execProg (colorProg color prog) st0).regs = (execProg prog st0).regs := by
  rw [← execPrefix_length, ← execPrefix_length, colorProg_length]
  exact coloring_preserves_regs_everywhere prog ivs color hValid hNonInterf st0 prog.length

/-! ### Pairwise Two-Slot Coalescing Specialization -/

def mergeSlot (s1 s2 : Slot) (s : Slot) : Slot :=
  if s = s2 then s1 else s

def coalescePair (s1 s2 : Slot) (prog : List Instr) : List Instr :=
  colorProg (mergeSlot s1 s2) prog

theorem mergeSlot_nonInterfering (s1 s2 : Slot) (ivs : Slot → Interval)
    (hDisj : (ivs s1).disjoint (ivs s2)) :
    NonInterfering (mergeSlot s1 s2) ivs := by
  intro a b hab hEq
  unfold mergeSlot at hEq
  by_cases ha : a = s2 <;> by_cases hb : b = s2
  · exact False.elim (hab (ha.trans hb.symm))
  · simp [ha, hb] at hEq; subst ha; subst hEq; exact Interval.disjoint_symm hDisj
  · simp [ha, hb] at hEq; subst hb; subst hEq; exact hDisj
  · simp [ha, hb] at hEq; exact False.elim (hab hEq)

/-- Pairwise spill-slot coalescing preserves all register values at every PC. -/
theorem pairwise_coalesce_regs_everywhere
    (prog : List Instr) (ivs : Slot → Interval) (s1 s2 : Slot)
    (hValid : ∀ s, SlotLivenessValid prog s (ivs s))
    (hDisj : (ivs s1).disjoint (ivs s2))
    (st0 : State) (k : Nat) :
    (execPrefix (coalescePair s1 s2 prog) k st0).regs = (execPrefix prog k st0).regs :=
  coloring_preserves_regs_everywhere prog ivs (mergeSlot s1 s2) hValid
    (mergeSlot_nonInterfering s1 s2 ivs hDisj) st0 k

/-- Pairwise spill-slot coalescing preserves every reload's exact loaded value. -/
theorem pairwise_coalesce_reload_values
    (prog : List Instr) (ivs : Slot → Interval) (s1 s2 : Slot)
    (hValid : ∀ s, SlotLivenessValid prog s (ivs s))
    (hDisj : (ivs s1).disjoint (ivs s2))
    (st0 : State) {k : Nat} {dst : Reg} {s : Slot}
    (hReload : prog[k]? = some (Instr.reload dst s)) :
    (execPrefix (coalescePair s1 s2 prog) k st0).slots (mergeSlot s1 s2 s) =
      (execPrefix prog k st0).slots s :=
  coloring_preserves_reload_values prog ivs (mergeSlot s1 s2) hValid
    (mergeSlot_nonInterfering s1 s2 ivs hDisj) st0 hReload

/-- Pairwise spill-slot coalescing preserves full-program final registers. -/
theorem pairwise_coalesce_final_regs
    (prog : List Instr) (ivs : Slot → Interval) (s1 s2 : Slot)
    (hValid : ∀ s, SlotLivenessValid prog s (ivs s))
    (hDisj : (ivs s1).disjoint (ivs s2))
    (st0 : State) :
    (execProg (coalescePair s1 s2 prog) st0).regs = (execProg prog st0).regs :=
  coloring_preserves_final_regs prog ivs (mergeSlot s1 s2) hValid
    (mergeSlot_nonInterfering s1 s2 ivs hDisj) st0

/-! ### x86-64 Stack Frame Offset & 16-Byte SysV ABI Alignment -/

/-- x86-64 RBP-relative byte offset for spill slot `s`: `[rbp - 8*(s+1)]`. -/
def x64SlotOffset (s : Slot) : Int :=
  -8 * ((s : Int) + 1)

theorem x64SlotOffset_injective {s1 s2 : Slot} (h : x64SlotOffset s1 = x64SlotOffset s2) :
    s1 = s2 := by
  unfold x64SlotOffset at h
  have hInt : (s1 : Int) = (s2 : Int) := by omega
  exact Int.ofNat.inj hInt

theorem x64SlotOffset_aligned_neg (s : Slot) :
    x64SlotOffset s % 8 = 0 ∧ x64SlotOffset s ≤ -8 := by
  unfold x64SlotOffset; omega

/-- SysV AMD64 ABI 16-byte aligned stack frame size for `n` 8-byte spill slots. -/
def x64FrameBytes (numSlots : Nat) : Nat :=
  ((numSlots * 8 + 15) / 16) * 16

theorem x64FrameBytes_aligned16 (n : Nat) : x64FrameBytes n % 16 = 0 := by
  unfold x64FrameBytes; omega

theorem x64FrameBytes_covers (n : Nat) : n * 8 ≤ x64FrameBytes n := by
  unfold x64FrameBytes; omega

theorem x64FrameBytes_mono {m n : Nat} (h : m ≤ n) :
    x64FrameBytes m ≤ x64FrameBytes n := by
  unfold x64FrameBytes; omega

/-! ### Necessity Counterexample & Positive Witness -/

def zeroState : State :=
  { regs := fun _ => 0, slots := fun _ => 0 }

/-- Overlapping live intervals: slot 0 live on `[2, 4]`, slot 1 spilled at PC 3. -/
def overlapProg : List Instr :=
  [ .loadImm 0 11, .spill 0 0, .loadImm 1 22, .spill 1 1, .reload 2 0 ]

/-- Coalescing overlapping slots 0 and 1 corrupts r2 (reads 22 instead of 11). -/
theorem overlapping_coalesce_unsound :
    (execProg overlapProg zeroState).regs 2 = 11 ∧
    (execProg (coalescePair 0 1 overlapProg) zeroState).regs 2 = 22 ∧
    (execProg (coalescePair 0 1 overlapProg) zeroState).regs 2 ≠
      (execProg overlapProg zeroState).regs 2 := by
  decide

/-- Disjoint live intervals: slot 0 live on `[2, 2]`, slot 1 live on `[5, 5]`. -/
def disjointProg : List Instr :=
  [ .loadImm 0 42, .spill 0 0, .reload 2 0, .loadImm 1 99, .spill 1 1, .reload 3 1 ]

theorem disjoint_intervals_check :
    Interval.disjointBool { lo := 2, hi := 2 } { lo := 5, hi := 5 } = true := by
  decide

theorem disjoint_coalesce_witness :
    (execProg (coalescePair 0 1 disjointProg) zeroState).regs 2 = 42 ∧
    (execProg (coalescePair 0 1 disjointProg) zeroState).regs 3 = 99 ∧
    (execProg (coalescePair 0 1 disjointProg) zeroState).regs 2 =
      (execProg disjointProg zeroState).regs 2 ∧
    (execProg (coalescePair 0 1 disjointProg) zeroState).regs 3 =
      (execProg disjointProg zeroState).regs 3 := by
  decide

end ZedX64SpillCoalesce
