/-
  Wave 91 Formal Proof (`w91_lean_08_rv64_callee_save`):
  Soundness of RV64 LP64/LP64D ABI Prologue/Epilogue Callee-Saved Register (`s0`–`s11`)
  Preservation Across Spills, Large Frames, and Arbitrarily Nested Calls.

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/w91/Rv64CalleeSavedSRegPreservationSound.lean
  Mirrors:
    - `zed/backend/mcu_full/rv64_regalloc.zed` (`rv64_callee_saved_reg`, `rv64_alloc_pool_reg`,
      `rv64_plan_frame`, `validate_frame`, `rv64_emit_prologue`, `rv64_emit_epilogue`,
      `rv64_emit_spill`, `rv64_emit_reload`, large-frame `> 2032 B` `t0` lowering)
    - `zed/backend/riscv64_full/isa_tiers.zed` (`#gpr_callee_mask = 0x0FFC0300`)

  Standalone zero-trust Lean 4 mechanization (`Init` only; zero Mathlib/Std imports,
  zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`, zero `implemented_by`,
  zero `partial`, zero `native_decide`).

  Verified with:
    lean --trust=0 -DwarningAsError=true verify/lean/w91/Rv64CalleeSavedSRegPreservationSound.lean

  Contents:
    Part 1 — RV64 GPR Classification, `s0`–`s11` Bitmask Equivalence & Pool Alignment
    Part 2 — 16-Byte Aligned Frame Planner (`planFrame`) & Region Disjointness Theorems
    Part 3 — Operational Machine State, Small/Large-Frame Prologue & Epilogue Semantics
    Part 4 — Inductive Call-Tree Body Semantics, Well-Formedness & Peak Stack Depth
    Part 5 — Main Soundness & Preservation Theorems (Arbitrary Nesting, Spills & Large Frames)
    Part 6 — Concrete Executable Witnesses (`decide` / `rfl`)
    Part 7 — Negative-Control Counterexample Theorems (Necessity of Every Precondition)
-/

namespace ZedVerify.W91.Rv64CalleeSavedSRegPreservationSound

/-! ============================================================================
    Part 1: RV64 GPR Classification, `s0`–`s11` Bitmask & Pool Alignment
    ============================================================================ -/

/-- 64-bit architectural word (GPR value or 8-byte aligned stack doubleword). -/
abbrev Word64 := BitVec 64

/-- 5-bit RV64 general-purpose register index (`x0`..`x31`). -/
abbrev GprIdx := Fin 32

-- Special / fixed-purpose GPRs
def REG_ZERO : GprIdx := ⟨0, by decide⟩
def REG_RA   : GprIdx := ⟨1, by decide⟩
def REG_SP   : GprIdx := ⟨2, by decide⟩
def REG_GP   : GprIdx := ⟨3, by decide⟩
def REG_TP   : GprIdx := ⟨4, by decide⟩

-- Caller-saved temporary GPRs (`t0`..`t6`)
def REG_T0   : GprIdx := ⟨5, by decide⟩
def REG_T1   : GprIdx := ⟨6, by decide⟩
def REG_T2   : GprIdx := ⟨7, by decide⟩
def REG_T3   : GprIdx := ⟨28, by decide⟩
def REG_T4   : GprIdx := ⟨29, by decide⟩
def REG_T5   : GprIdx := ⟨30, by decide⟩
def REG_T6   : GprIdx := ⟨31, by decide⟩

-- Caller-saved argument / return GPRs (`a0`..`a7`)
def REG_A0   : GprIdx := ⟨10, by decide⟩
def REG_A1   : GprIdx := ⟨11, by decide⟩
def REG_A2   : GprIdx := ⟨12, by decide⟩
def REG_A3   : GprIdx := ⟨13, by decide⟩
def REG_A4   : GprIdx := ⟨14, by decide⟩
def REG_A5   : GprIdx := ⟨15, by decide⟩
def REG_A6   : GprIdx := ⟨16, by decide⟩
def REG_A7   : GprIdx := ⟨17, by decide⟩

-- Callee-saved GPRs (`s0`/`fp`, `s1`, `s2`..`s11`)
def REG_S0   : GprIdx := ⟨8, by decide⟩
def REG_S1   : GprIdx := ⟨9, by decide⟩
def REG_S2   : GprIdx := ⟨18, by decide⟩
def REG_S3   : GprIdx := ⟨19, by decide⟩
def REG_S4   : GprIdx := ⟨20, by decide⟩
def REG_S5   : GprIdx := ⟨21, by decide⟩
def REG_S6   : GprIdx := ⟨22, by decide⟩
def REG_S7   : GprIdx := ⟨23, by decide⟩
def REG_S8   : GprIdx := ⟨24, by decide⟩
def REG_S9   : GprIdx := ⟨25, by decide⟩
def REG_S10  : GprIdx := ⟨26, by decide⟩
def REG_S11  : GprIdx := ⟨27, by decide⟩

/-- RV64 LP64 callee-saved GPR predicate (`x8`, `x9`, `x18`..`x27`, i.e. `s0`..`s11`). -/
def isCalleeSaved (r : GprIdx) : Bool :=
  r.val == 8 || r.val == 9 || (18 ≤ r.val && r.val ≤ 27)

/-- Bitmask constant `#gpr_callee_mask` from `zed/backend/riscv64_full/isa_tiers.zed`. -/
def GPR_CALLEE_MASK : Nat := 0x0FFC0300

/-- Equivalence between `isCalleeSaved` and bit `r` of `GPR_CALLEE_MASK = 0x0FFC0300`. -/
theorem calleeSavedMask_bit_iff :
    ∀ r : GprIdx, (((GPR_CALLEE_MASK >>> r.val) &&& 1) == 1) = isCalleeSaved r := by
  decide

/-- Mirrors `rv64_callee_saved_reg(idx)` in `rv64_regalloc.zed`:
    `0..10` -> `s1..s11`, `11` -> `s0`, matching the allocatable pool order. -/
def calleeSavedReg (idx : Nat) : Option GprIdx :=
  match idx with
  | 0  => some REG_S1
  | 1  => some REG_S2
  | 2  => some REG_S3
  | 3  => some REG_S4
  | 4  => some REG_S5
  | 5  => some REG_S6
  | 6  => some REG_S7
  | 7  => some REG_S8
  | 8  => some REG_S9
  | 9  => some REG_S10
  | 10 => some REG_S11
  | 11 => some REG_S0
  | _  => none

/-- Total inverse index for callee-saved GPRs (`0..11` for `s1..s11, s0`; `12` otherwise). -/
def calleeSavedIdx (r : GprIdx) : Nat :=
  match r.val with
  | 9  => 0
  | 18 => 1
  | 19 => 2
  | 20 => 3
  | 21 => 4
  | 22 => 5
  | 23 => 6
  | 24 => 7
  | 25 => 8
  | 26 => 9
  | 27 => 10
  | 8  => 11
  | _  => 12

/-- Mirrors `rv64_alloc_pool_reg(idx)` in `rv64_regalloc.zed`:
    `0..6` -> `t0..t6`, `7..14` -> `a0..a7`, `15..25` -> `s1..s11`. -/
def allocPoolReg (idx : Nat) : Option GprIdx :=
  match idx with
  | 0  => some REG_T0
  | 1  => some REG_T1
  | 2  => some REG_T2
  | 3  => some REG_T3
  | 4  => some REG_T4
  | 5  => some REG_T5
  | 6  => some REG_T6
  | 7  => some REG_A0
  | 8  => some REG_A1
  | 9  => some REG_A2
  | 10 => some REG_A3
  | 11 => some REG_A4
  | 12 => some REG_A5
  | 13 => some REG_A6
  | 14 => some REG_A7
  | 15 => some REG_S1
  | 16 => some REG_S2
  | 17 => some REG_S3
  | 18 => some REG_S4
  | 19 => some REG_S5
  | 20 => some REG_S6
  | 21 => some REG_S7
  | 22 => some REG_S8
  | 23 => some REG_S9
  | 24 => some REG_S10
  | 25 => some REG_S11
  | _  => none

/-- Every callee-saved pool entry `15 + k` (`0 ≤ k < 11`) matches `calleeSavedReg k`. -/
theorem allocPool_callee_alignment :
    ∀ k : Fin 11, allocPoolReg (15 + k.val) = calleeSavedReg k.val := by
  decide

/-- `calleeSavedReg` is defined and returns a callee-saved register for all `k < 12`. -/
theorem calleeSavedReg_isCalleeSaved :
    ∀ k : Fin 12,
      ∃ r : GprIdx, calleeSavedReg k.val = some r ∧ isCalleeSaved r = true := by
  decide

/-- `calleeSavedReg` is injective on `Fin 12`: no two save indices alias the same register. -/
theorem calleeSavedReg_injective :
    ∀ k1 k2 : Fin 12, calleeSavedReg k1.val = calleeSavedReg k2.val → k1 = k2 := by
  decide

/-- `calleeSavedIdx` is a left inverse of `calleeSavedReg` on `Fin 12`. -/
theorem calleeSavedIdx_left_inv :
    ∀ k : Fin 12, (calleeSavedReg k.val).map calleeSavedIdx = some k.val := by
  decide

/-- `calleeSavedIdx r < 12` iff `isCalleeSaved r = true`. -/
theorem calleeSavedIdx_lt_12_iff :
    ∀ r : GprIdx, (calleeSavedIdx r < 12) ↔ isCalleeSaved r = true := by
  decide

/-- For any callee-saved register `r`, `calleeSavedReg (calleeSavedIdx r) = some r`. -/
theorem calleeSavedReg_calleeSavedIdx :
    ∀ r : GprIdx, isCalleeSaved r = true → calleeSavedReg (calleeSavedIdx r) = some r := by
  decide

/-- No callee-saved register is `x0`, `ra`, `sp`, or `t0`. -/
theorem calleeSaved_disjoint_special :
    ∀ r : GprIdx, isCalleeSaved r = true →
      r ≠ REG_ZERO ∧ r ≠ REG_RA ∧ r ≠ REG_SP ∧ r ≠ REG_T0 := by
  decide

/-- For any `k ≥ 12`, `calleeSavedReg k = none`. -/
theorem calleeSavedReg_none_of_ge {k : Nat} (hk : 12 ≤ k) : calleeSavedReg k = none := by
  unfold calleeSavedReg
  split <;> first | rfl | omega

/-! ============================================================================
    Part 2: 16-Byte Aligned Frame Planner & Region Disjointness
    ============================================================================ -/

def STACK_ALIGN     : Nat := 16
def SLOT_BYTES      : Nat := 8
def MAX_SMALL_FRAME : Nat := 2032
def MAX_FRAME_BYTES : Nat := 1048576
def MAX_SAVED_REGS  : Nat := 12

/-- Rounds `n` up to the nearest 8-byte doubleword boundary. -/
def align8 (n : Nat) : Nat :=
  if n % SLOT_BYTES = 0 then n else n + (SLOT_BYTES - n % SLOT_BYTES)

/-- Rounds `n` up to the nearest 16-byte LP64 stack boundary. -/
def align16 (n : Nat) : Nat :=
  if n % STACK_ALIGN = 0 then n else n + (STACK_ALIGN - n % STACK_ALIGN)

theorem align8_ge (n : Nat) : n ≤ align8 n := by
  unfold align8 SLOT_BYTES
  split <;> omega

theorem align8_mod8 (n : Nat) : align8 n % 8 = 0 := by
  unfold align8 SLOT_BYTES
  split <;> omega

theorem align16_ge (n : Nat) : n ≤ align16 n := by
  unfold align16 STACK_ALIGN
  split <;> omega

theorem align16_mod16 (n : Nat) : align16 n % 16 = 0 := by
  unfold align16 STACK_ALIGN
  split <;> omega

theorem align16_mod8 (n : Nat) : align16 n % 8 = 0 := by
  have h := align16_mod16 n
  omega

/-- Planned 16-byte aligned RV64 stack frame layout, mirroring `Rv64FramePlan`. -/
structure FramePlan where
  localBytes   : Nat
  spillSlots   : Nat
  savedRegs    : Nat
  hasCalls     : Bool
  frameBytes   : Nat
  spillBaseOff : Nat
  saveBaseOff  : Nat
  deriving DecidableEq, Repr

/-- Number of bytes reserved for `ra` (when `hasCalls = true`). -/
def FramePlan.raBytes (fp : FramePlan) : Nat :=
  if fp.hasCalls then SLOT_BYTES else 0

/-- Total bytes reserved for the prologue/epilogue save area (`ra` + `s`-regs). -/
def FramePlan.saveBytes (fp : FramePlan) : Nat :=
  fp.raBytes + fp.savedRegs * SLOT_BYTES

/-- Relative stack offset (from callee's `sp`) of the `k`-th callee-saved slot. -/
def FramePlan.sRegSlotOff (fp : FramePlan) (k : Nat) : Nat :=
  fp.saveBaseOff + fp.raBytes + k * SLOT_BYTES

/-- Relative stack offset (from callee's `sp`) of the `j`-th spill slot. -/
def FramePlan.spillSlotOff (fp : FramePlan) (j : Nat) : Nat :=
  fp.spillBaseOff + j * SLOT_BYTES

/-- Whether the frame requires large-frame (`> 2032 B`) `t0` immediate materialization. -/
def FramePlan.isLargeFrame (fp : FramePlan) : Bool :=
  fp.frameBytes > MAX_SMALL_FRAME

/-- Mirrors `rv64_plan_frame` in `zed/backend/mcu_full/rv64_regalloc.zed`. -/
def planFrame (localBytes spillSlots savedRegs : Nat) (hasCalls : Bool) : Option FramePlan :=
  if savedRegs > MAX_SAVED_REGS then
    none
  else
    let spillBase := align8 localBytes
    let spillBytes := spillSlots * SLOT_BYTES
    let raBytes := if hasCalls then SLOT_BYTES else 0
    let saveBytes := raBytes + savedRegs * SLOT_BYTES
    let rawBytes := spillBase + spillBytes + saveBytes
    let aligned := align16 rawBytes
    if aligned > MAX_FRAME_BYTES then
      none
    else
      some {
        localBytes   := localBytes
        spillSlots   := spillSlots
        savedRegs    := savedRegs
        hasCalls     := hasCalls
        frameBytes   := aligned
        spillBaseOff := spillBase
        saveBaseOff  := aligned - saveBytes
      }

/-- Structural validity predicate for a `FramePlan`, guaranteeing 16-byte stack alignment
    and strict disjointness of locals, spill slots, and save slots within `[0, frameBytes)`. -/
structure ValidFramePlan (fp : FramePlan) : Prop where
  frame_align16       : fp.frameBytes % 16 = 0
  frame_bound         : fp.frameBytes ≤ MAX_FRAME_BYTES
  saved_bound         : fp.savedRegs ≤ MAX_SAVED_REGS
  spillBase_align8    : fp.spillBaseOff % 8 = 0
  saveBase_align8     : fp.saveBaseOff % 8 = 0
  locals_before_spill : fp.localBytes ≤ fp.spillBaseOff
  spills_before_save  : fp.spillBaseOff + fp.spillSlots * SLOT_BYTES ≤ fp.saveBaseOff
  saves_within_frame  : fp.saveBaseOff + fp.saveBytes ≤ fp.frameBytes

/-- Every frame produced by `planFrame` satisfies `ValidFramePlan`. -/
theorem planFrame_valid
    (localBytes spillSlots savedRegs : Nat) (hasCalls : Bool) (fp : FramePlan)
    (h : planFrame localBytes spillSlots savedRegs hasCalls = some fp) :
    ValidFramePlan fp := by
  unfold planFrame at h
  dsimp only at h
  by_cases hSaved : savedRegs > MAX_SAVED_REGS
  · simp [hSaved] at h
  · simp only [hSaved, ↓reduceIte] at h
    let raBytes := if hasCalls = true then SLOT_BYTES else 0
    let saveBytes := raBytes + savedRegs * SLOT_BYTES
    let rawBytes := align8 localBytes + spillSlots * SLOT_BYTES + saveBytes
    let aligned := align16 rawBytes
    by_cases hMax : aligned > MAX_FRAME_BYTES
    · simp only [aligned, rawBytes, saveBytes, raBytes] at hMax
      simp [hMax] at h
    · have hMax' : ¬ align16 (align8 localBytes + spillSlots * SLOT_BYTES +
          ((if hasCalls = true then SLOT_BYTES else 0) + savedRegs * SLOT_BYTES)) > MAX_FRAME_BYTES := hMax
      simp only [hMax', ↓reduceIte, Option.some.injEq] at h
      subst h
      have hAlign16 : aligned % 16 = 0 := align16_mod16 rawBytes
      have hAlignGe : rawBytes ≤ aligned := align16_ge rawBytes
      have hAlign8Ge : localBytes ≤ align8 localBytes := align8_ge localBytes
      have hAlign8Mod : align8 localBytes % 8 = 0 := align8_mod8 localBytes
      refine {
        frame_align16       := hAlign16
        frame_bound         := by dsimp only; omega
        saved_bound         := by dsimp only; omega
        spillBase_align8    := hAlign8Mod
        saveBase_align8     := ?_
        locals_before_spill := hAlign8Ge
        spills_before_save  := ?_
        saves_within_frame  := ?_
      }
      · have hra8 : raBytes % 8 = 0 := by
          dsimp only [raBytes, SLOT_BYTES]
          cases hasCalls <;> decide
        have hsb8 : saveBytes % 8 = 0 := by
          dsimp only [saveBytes, SLOT_BYTES]
          omega
        change (aligned - saveBytes) % 8 = 0
        omega
      · change align8 localBytes + spillSlots * SLOT_BYTES ≤ aligned - saveBytes
        dsimp only [rawBytes, saveBytes, SLOT_BYTES] at hAlignGe ⊢
        omega
      · change (aligned - saveBytes) + saveBytes ≤ aligned
        dsimp only [rawBytes, saveBytes, raBytes, SLOT_BYTES] at hAlignGe ⊢
        omega

/-- Every spill slot lies strictly below `saveBaseOff`, hence disjoint from all save slots. -/
theorem ValidFramePlan.spill_lt_saveBase {fp : FramePlan} (hv : ValidFramePlan fp)
    {j : Nat} (hj : j < fp.spillSlots) :
    fp.spillSlotOff j + SLOT_BYTES ≤ fp.saveBaseOff := by
  have h1 := hv.spills_before_save
  unfold FramePlan.spillSlotOff SLOT_BYTES at *
  omega

/-- Every callee-saved slot lies within `[saveBaseOff, frameBytes)`. -/
theorem ValidFramePlan.sRegSlot_bounds {fp : FramePlan} (hv : ValidFramePlan fp)
    {k : Nat} (hk : k < fp.savedRegs) :
    fp.saveBaseOff ≤ fp.sRegSlotOff k ∧ fp.sRegSlotOff k + SLOT_BYTES ≤ fp.frameBytes := by
  have h1 := hv.saves_within_frame
  unfold FramePlan.sRegSlotOff FramePlan.saveBytes FramePlan.raBytes SLOT_BYTES at *
  cases hcall : fp.hasCalls <;>
    simp only [hcall, Bool.false_eq_true, ite_true, ite_false] at h1 ⊢ <;> omega

/-- When `hasCalls = true`, the `ra` save slot is strictly below every `s`-reg save slot. -/
theorem ValidFramePlan.raSlot_lt_sRegSlot {fp : FramePlan}
    (hcall : fp.hasCalls = true) (k : Nat) :
    fp.saveBaseOff + SLOT_BYTES ≤ fp.sRegSlotOff k := by
  unfold FramePlan.sRegSlotOff FramePlan.raBytes SLOT_BYTES
  rw [hcall]
  simp only [ite_true]
  omega

/-- Distinct callee-saved indices `k1 ≠ k2` map to distinct save-slot byte offsets. -/
theorem ValidFramePlan.sRegSlot_injective {fp : FramePlan} {k1 k2 : Nat}
    (h : fp.sRegSlotOff k1 = fp.sRegSlotOff k2) : k1 = k2 := by
  unfold FramePlan.sRegSlotOff SLOT_BYTES at h
  omega

/-! ============================================================================
    Part 3: Operational Machine State, Prologue & Epilogue Semantics
    ============================================================================ -/

/-- Architectural RV64 state: 32 GPRs (`x0` hardwired to 0), byte-addressed `sp`,
    and 64-bit word-granular memory indexed by byte address. -/
structure MachineState where
  regs : GprIdx → Word64
  sp   : Nat
  mem  : Nat → Word64

/-- Write a GPR, respecting RV64's hardwired-zero `x0`. -/
def MachineState.writeReg (st : MachineState) (rd : GprIdx) (v : Word64) : MachineState :=
  if rd = REG_ZERO then st
  else { st with regs := fun r => if r = rd then v else st.regs r }

/-- Store a 64-bit word to memory at byte address `addr`. -/
def MachineState.writeMem (st : MachineState) (addr : Nat) (v : Word64) : MachineState :=
  { st with mem := fun a => if a = addr then v else st.mem a }

theorem MachineState.writeReg_self (st : MachineState) {rd : GprIdx} (hne : rd ≠ REG_ZERO)
    (v : Word64) :
    (st.writeReg rd v).regs rd = v := by
  unfold MachineState.writeReg
  simp [hne]

theorem MachineState.writeReg_other (st : MachineState) {rd r : GprIdx} (hne : r ≠ rd)
    (v : Word64) :
    (st.writeReg rd v).regs r = st.regs r := by
  unfold MachineState.writeReg
  split
  · rfl
  · simp [hne]

theorem MachineState.writeReg_zero (st : MachineState) (v : Word64) :
    (st.writeReg REG_ZERO v).regs REG_ZERO = st.regs REG_ZERO := by
  unfold MachineState.writeReg
  simp

theorem MachineState.writeReg_sp (st : MachineState) (rd : GprIdx) (v : Word64) :
    (st.writeReg rd v).sp = st.sp := by
  unfold MachineState.writeReg
  split <;> rfl

theorem MachineState.writeReg_mem (st : MachineState) (rd : GprIdx) (v : Word64) :
    (st.writeReg rd v).mem = st.mem := by
  unfold MachineState.writeReg
  split <;> rfl

theorem MachineState.writeMem_self (st : MachineState) (addr : Nat) (v : Word64) :
    (st.writeMem addr v).mem addr = v := by
  unfold MachineState.writeMem
  simp

theorem MachineState.writeMem_other (st : MachineState) {addr a : Nat} (hne : a ≠ addr)
    (v : Word64) :
    (st.writeMem addr v).mem a = st.mem a := by
  unfold MachineState.writeMem
  simp [hne]

/-- Save `calleeSavedReg 0 .. calleeSavedReg (n - 1)` onto the stack frame at `sp`. -/
def saveSRegs (fp : FramePlan) : Nat → MachineState → MachineState
  | 0, st     => st
  | n + 1, st =>
      let st1 := saveSRegs fp n st
      match calleeSavedReg n with
      | some r => st1.writeMem (st1.sp + fp.sRegSlotOff n) (st1.regs r)
      | none   => st1

/-- Restore `calleeSavedReg 0 .. calleeSavedReg (n - 1)` from the stack frame at `sp`. -/
def restoreSRegs (fp : FramePlan) : Nat → MachineState → MachineState
  | 0, st     => st
  | n + 1, st =>
      let st1 := restoreSRegs fp n st
      match calleeSavedReg n with
      | some r => st1.writeReg r (st1.mem (st1.sp + fp.sRegSlotOff n))
      | none   => st1

/-- Deterministic scratch value placed in `t0` by large-frame (`> 2032 B`) `lui`/`addi`
    materialization in `append_sp_adjust` / `prep_save_base`. -/
def largeFrameScratch (delta : Nat) : Word64 :=
  BitVec.ofNat 64 delta

/-- Helper: optional `t0` clobber during large-frame lowering. -/
def clobberT0IfLarge (fp : FramePlan) (delta : Nat) (st : MachineState) : MachineState :=
  if fp.isLargeFrame then st.writeReg REG_T0 (largeFrameScratch delta) else st

theorem clobberT0IfLarge_sp (fp : FramePlan) (delta : Nat) (st : MachineState) :
    (clobberT0IfLarge fp delta st).sp = st.sp := by
  unfold clobberT0IfLarge
  split
  · exact MachineState.writeReg_sp st REG_T0 _
  · rfl

theorem clobberT0IfLarge_mem (fp : FramePlan) (delta : Nat) (st : MachineState) :
    (clobberT0IfLarge fp delta st).mem = st.mem := by
  unfold clobberT0IfLarge
  split
  · exact MachineState.writeReg_mem st REG_T0 _
  · rfl

theorem clobberT0IfLarge_reg_non_t0 (fp : FramePlan) (delta : Nat) (st : MachineState)
    {r : GprIdx} (hne : r ≠ REG_T0) :
    (clobberT0IfLarge fp delta st).regs r = st.regs r := by
  unfold clobberT0IfLarge
  split
  · exact MachineState.writeReg_other st hne _
  · rfl

/-- Helper: optional `ra` save in prologue when `hasCalls = true`. -/
def saveRaIfCalls (fp : FramePlan) (st : MachineState) : MachineState :=
  if fp.hasCalls then st.writeMem (st.sp + fp.saveBaseOff) (st.regs REG_RA) else st

/-- Helper: optional `ra` restore in epilogue when `hasCalls = true`. -/
def restoreRaIfCalls (fp : FramePlan) (st : MachineState) : MachineState :=
  if fp.hasCalls then st.writeReg REG_RA (st.mem (st.sp + fp.saveBaseOff)) else st

/-- Prologue execution mirroring `rv64_emit_prologue`:
    1. Adjust `sp := sp - frameBytes` (clobbering `t0` if `frameBytes > 2032`).
    2. If `hasCalls`, store `ra` at `sp + saveBaseOff`.
    3. Store `calleeSavedReg 0 .. calleeSavedReg (savedRegs - 1)` at `sp + sRegSlotOff k`. -/
def execPrologue (fp : FramePlan) (st : MachineState) : MachineState :=
  let st0 := { st with sp := st.sp - fp.frameBytes }
  let st1 := clobberT0IfLarge fp fp.frameBytes st0
  let st2 := saveRaIfCalls fp st1
  saveSRegs fp fp.savedRegs st2

/-- Epilogue execution mirroring `rv64_emit_epilogue`:
    1. If large frame, materialize base offset in `t0` (clobbering `t0`).
    2. Restore `calleeSavedReg 0 .. calleeSavedReg (savedRegs - 1)` from `sp + sRegSlotOff k`.
    3. If `hasCalls`, restore `ra` from `sp + saveBaseOff`.
    4. Restore `sp := sp + frameBytes` (clobbering `t0` if large frame). -/
def execEpilogue (fp : FramePlan) (st : MachineState) : MachineState :=
  let st0 := clobberT0IfLarge fp fp.saveBaseOff st
  let st1 := restoreSRegs fp fp.savedRegs st0
  let st2 := restoreRaIfCalls fp st1
  let st3 := clobberT0IfLarge fp fp.frameBytes st2
  { st3 with sp := st3.sp + fp.frameBytes }

-- Preservation lemmas for `saveSRegs` and `restoreSRegs`

theorem saveSRegs_sp (fp : FramePlan) (n : Nat) (st : MachineState) :
    (saveSRegs fp n st).sp = st.sp := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [saveSRegs]
      cases calleeSavedReg k <;> simp [MachineState.writeMem, ih]

theorem saveSRegs_regs (fp : FramePlan) (n : Nat) (st : MachineState) :
    (saveSRegs fp n st).regs = st.regs := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [saveSRegs]
      cases calleeSavedReg k <;> simp [MachineState.writeMem, ih]

theorem saveSRegs_mem_slot (fp : FramePlan) (n k : Nat) (st : MachineState)
    (hk : k < n) (r : GprIdx) (hr : calleeSavedReg k = some r) :
    (saveSRegs fp n st).mem (st.sp + fp.sRegSlotOff k) = st.regs r := by
  induction n with
  | zero => omega
  | succ m ih =>
      simp only [saveSRegs]
      by_cases hkm : k = m
      · subst hkm
        rw [hr]
        simp only [saveSRegs_sp, saveSRegs_regs, MachineState.writeMem_self]
      · have hklt : k < m := by omega
        cases hrm : calleeSavedReg m with
        | none => exact ih hklt
        | some rm =>
            have hne : st.sp + fp.sRegSlotOff k ≠ st.sp + fp.sRegSlotOff m := by
              intro heq
              have hslot : fp.sRegSlotOff k = fp.sRegSlotOff m := by omega
              exact hkm (ValidFramePlan.sRegSlot_injective hslot)
            rw [saveSRegs_sp, MachineState.writeMem_other _ hne]
            exact ih hklt

theorem saveSRegs_mem_outside (fp : FramePlan) (n : Nat) (st : MachineState) (addr : Nat)
    (hout : ∀ k, k < n → addr ≠ st.sp + fp.sRegSlotOff k) :
    (saveSRegs fp n st).mem addr = st.mem addr := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [saveSRegs]
      have hout' : ∀ k, k < m → addr ≠ st.sp + fp.sRegSlotOff k := fun k hk => hout k (by omega)
      cases calleeSavedReg m with
      | none => exact ih hout'
      | some _ =>
          rw [saveSRegs_sp, MachineState.writeMem_other _ (hout m (by omega))]
          exact ih hout'

theorem restoreSRegs_sp (fp : FramePlan) (n : Nat) (st : MachineState) :
    (restoreSRegs fp n st).sp = st.sp := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [restoreSRegs]
      cases calleeSavedReg k <;> simp [MachineState.writeReg_sp, ih]

theorem restoreSRegs_mem (fp : FramePlan) (n : Nat) (st : MachineState) :
    (restoreSRegs fp n st).mem = st.mem := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [restoreSRegs]
      cases calleeSavedReg k <;> simp [MachineState.writeReg_mem, ih]

theorem restoreSRegs_reg_saved (fp : FramePlan) (n k : Nat) (st : MachineState)
    (hn : n ≤ MAX_SAVED_REGS) (hk : k < n) (r : GprIdx) (hr : calleeSavedReg k = some r) :
    (restoreSRegs fp n st).regs r = st.mem (st.sp + fp.sRegSlotOff k) := by
  induction n with
  | zero => omega
  | succ m ih =>
      simp only [restoreSRegs]
      by_cases hkm : k = m
      · subst hkm
        rw [hr]
        have hcs : isCalleeSaved r = true := by
          have h12 : k < 12 := by unfold MAX_SAVED_REGS at hn; omega
          have ⟨r', hr', hcs'⟩ := calleeSavedReg_isCalleeSaved ⟨k, h12⟩
          rw [hr] at hr'
          cases hr'
          exact hcs'
        have hne0 : r ≠ REG_ZERO := (calleeSaved_disjoint_special r hcs).1
        rw [restoreSRegs_sp, restoreSRegs_mem, MachineState.writeReg_self _ hne0]
      · have hklt : k < m := by omega
        have hmle : m ≤ MAX_SAVED_REGS := by omega
        cases hrm : calleeSavedReg m with
        | none => exact ih hmle hklt
        | some rm =>
            have hne : r ≠ rm := by
              intro heq
              subst heq
              have hk12 : k < 12 := by unfold MAX_SAVED_REGS at hn; omega
              have hm12 : m < 12 := by unfold MAX_SAVED_REGS at hn; omega
              have hfin := calleeSavedReg_injective ⟨k, hk12⟩ ⟨m, hm12⟩ (by rw [hr, hrm])
              exact hkm (congrArg Fin.val hfin)
            rw [MachineState.writeReg_other _ hne]
            exact ih hmle hklt

theorem restoreSRegs_reg_other (fp : FramePlan) (n : Nat) (st : MachineState) (r : GprIdx)
    (hout : ∀ k, k < n → calleeSavedReg k ≠ some r) :
    (restoreSRegs fp n st).regs r = st.regs r := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [restoreSRegs]
      have hout' : ∀ k, k < m → calleeSavedReg k ≠ some r := fun k hk => hout k (by omega)
      cases hrm : calleeSavedReg m with
      | none => exact ih hout'
      | some rm =>
          have hne : r ≠ rm := by
            intro heq
            subst heq
            exact hout m (by omega) hrm
          rw [MachineState.writeReg_other _ hne]
          exact ih hout'

-- Prologue & Epilogue summary lemmas

theorem saveRaIfCalls_sp (fp : FramePlan) (st : MachineState) :
    (saveRaIfCalls fp st).sp = st.sp := by
  unfold saveRaIfCalls
  split <;> rfl

theorem saveRaIfCalls_regs (fp : FramePlan) (st : MachineState) :
    (saveRaIfCalls fp st).regs = st.regs := by
  unfold saveRaIfCalls
  split <;> rfl

theorem restoreRaIfCalls_sp (fp : FramePlan) (st : MachineState) :
    (restoreRaIfCalls fp st).sp = st.sp := by
  unfold restoreRaIfCalls
  split
  · exact MachineState.writeReg_sp st REG_RA _
  · rfl

theorem restoreRaIfCalls_mem (fp : FramePlan) (st : MachineState) :
    (restoreRaIfCalls fp st).mem = st.mem := by
  unfold restoreRaIfCalls
  split
  · exact MachineState.writeReg_mem st REG_RA _
  · rfl

theorem restoreRaIfCalls_reg_non_ra (fp : FramePlan) (st : MachineState)
    {r : GprIdx} (hne : r ≠ REG_RA) :
    (restoreRaIfCalls fp st).regs r = st.regs r := by
  unfold restoreRaIfCalls
  split
  · exact MachineState.writeReg_other st hne _
  · rfl

theorem execPrologue_sp (fp : FramePlan) (st : MachineState) :
    (execPrologue fp st).sp = st.sp - fp.frameBytes := by
  unfold execPrologue
  rw [saveSRegs_sp, saveRaIfCalls_sp, clobberT0IfLarge_sp]

theorem execPrologue_regs_non_t0 (fp : FramePlan) (st : MachineState)
    {r : GprIdx} (hne : r ≠ REG_T0) :
    (execPrologue fp st).regs r = st.regs r := by
  unfold execPrologue
  rw [saveSRegs_regs, saveRaIfCalls_regs, clobberT0IfLarge_reg_non_t0 fp fp.frameBytes _ hne]

theorem execPrologue_mem_sReg (fp : FramePlan) (hv : ValidFramePlan fp) (st : MachineState)
    {k : Nat} (hk : k < fp.savedRegs) {r : GprIdx} (hr : calleeSavedReg k = some r) :
    (execPrologue fp st).mem ((st.sp - fp.frameBytes) + fp.sRegSlotOff k) = st.regs r := by
  have hcs : isCalleeSaved r = true := by
    have hk12 : k < 12 := by have := hv.saved_bound; unfold MAX_SAVED_REGS at this; omega
    have ⟨r', hr', hcs'⟩ := calleeSavedReg_isCalleeSaved ⟨k, hk12⟩
    rw [hr] at hr'
    cases hr'
    exact hcs'
  have hneT0 : r ≠ REG_T0 := (calleeSaved_disjoint_special r hcs).2.2.2
  unfold execPrologue
  dsimp only
  let st2 := saveRaIfCalls fp (clobberT0IfLarge fp fp.frameBytes { st with sp := st.sp - fp.frameBytes })
  have hsp : st2.sp = st.sp - fp.frameBytes := by
    dsimp only [st2]
    rw [saveRaIfCalls_sp, clobberT0IfLarge_sp]
  have hreg : st2.regs r = st.regs r := by
    dsimp only [st2]
    rw [saveRaIfCalls_regs, clobberT0IfLarge_reg_non_t0 fp fp.frameBytes _ hneT0]
  calc
    (saveSRegs fp fp.savedRegs st2).mem ((st.sp - fp.frameBytes) + fp.sRegSlotOff k)
      = (saveSRegs fp fp.savedRegs st2).mem (st2.sp + fp.sRegSlotOff k) := by rw [hsp]
    _ = st2.regs r := saveSRegs_mem_slot fp fp.savedRegs k st2 hk r hr
    _ = st.regs r := hreg

theorem execPrologue_mem_ra (fp : FramePlan) (st : MachineState) (hcall : fp.hasCalls = true) :
    (execPrologue fp st).mem ((st.sp - fp.frameBytes) + fp.saveBaseOff) = st.regs REG_RA := by
  have hneT0 : REG_RA ≠ REG_T0 := by decide
  unfold execPrologue
  dsimp only
  have hsp : (saveRaIfCalls fp (clobberT0IfLarge fp fp.frameBytes { st with sp := st.sp - fp.frameBytes })).sp =
      st.sp - fp.frameBytes := by
    rw [saveRaIfCalls_sp, clobberT0IfLarge_sp]
  have hout : ∀ k, k < fp.savedRegs →
      (st.sp - fp.frameBytes) + fp.saveBaseOff ≠
      (saveRaIfCalls fp (clobberT0IfLarge fp fp.frameBytes { st with sp := st.sp - fp.frameBytes })).sp +
        fp.sRegSlotOff k := by
    intro k _
    rw [hsp]
    have hlt := ValidFramePlan.raSlot_lt_sRegSlot hcall k
    unfold SLOT_BYTES at hlt
    omega
  rw [saveSRegs_mem_outside fp fp.savedRegs _ _ hout]
  unfold saveRaIfCalls
  rw [hcall]
  simp only [ite_true]
  rw [clobberT0IfLarge_sp, clobberT0IfLarge_reg_non_t0 fp fp.frameBytes _ hneT0]
  exact MachineState.writeMem_self _ _ _

theorem execPrologue_mem_above_sp (fp : FramePlan) (hv : ValidFramePlan fp) (st : MachineState)
    (hhead : fp.frameBytes ≤ st.sp) {addr : Nat} (haddr : st.sp ≤ addr) :
    (execPrologue fp st).mem addr = st.mem addr := by
  unfold execPrologue
  dsimp only
  have hsp : (saveRaIfCalls fp (clobberT0IfLarge fp fp.frameBytes { st with sp := st.sp - fp.frameBytes })).sp =
      st.sp - fp.frameBytes := by
    rw [saveRaIfCalls_sp, clobberT0IfLarge_sp]
  have houtS : ∀ k, k < fp.savedRegs →
      addr ≠ (saveRaIfCalls fp (clobberT0IfLarge fp fp.frameBytes { st with sp := st.sp - fp.frameBytes })).sp +
        fp.sRegSlotOff k := by
    intro k hk
    rw [hsp]
    have hbd := (hv.sRegSlot_bounds hk).2
    unfold SLOT_BYTES at hbd
    omega
  rw [saveSRegs_mem_outside fp fp.savedRegs _ _ houtS]
  unfold saveRaIfCalls
  cases hcall : fp.hasCalls
  · simp only [Bool.false_eq_true, ite_false]
    rw [clobberT0IfLarge_mem]
  · simp only [ite_true]
    rw [clobberT0IfLarge_sp]
    have hneRa : addr ≠ (st.sp - fp.frameBytes) + fp.saveBaseOff := by
      have hbd := hv.saves_within_frame
      unfold FramePlan.saveBytes FramePlan.raBytes SLOT_BYTES at hbd
      rw [hcall] at hbd
      simp only [ite_true] at hbd
      omega
    rw [MachineState.writeMem_other _ hneRa, clobberT0IfLarge_mem]

theorem execEpilogue_sp (fp : FramePlan) (st : MachineState) :
    (execEpilogue fp st).sp = st.sp + fp.frameBytes := by
  unfold execEpilogue
  dsimp only
  rw [clobberT0IfLarge_sp, restoreRaIfCalls_sp, restoreSRegs_sp, clobberT0IfLarge_sp]

theorem execEpilogue_mem (fp : FramePlan) (st : MachineState) :
    (execEpilogue fp st).mem = st.mem := by
  unfold execEpilogue
  dsimp only
  rw [clobberT0IfLarge_mem, restoreRaIfCalls_mem, restoreSRegs_mem, clobberT0IfLarge_mem]

theorem execEpilogue_regs_saved (fp : FramePlan) (hv : ValidFramePlan fp) (st : MachineState)
    {k : Nat} (hk : k < fp.savedRegs) {r : GprIdx} (hr : calleeSavedReg k = some r) :
    (execEpilogue fp st).regs r = st.mem (st.sp + fp.sRegSlotOff k) := by
  have hcs : isCalleeSaved r = true := by
    have hk12 : k < 12 := by have := hv.saved_bound; unfold MAX_SAVED_REGS at this; omega
    have ⟨r', hr', hcs'⟩ := calleeSavedReg_isCalleeSaved ⟨k, hk12⟩
    rw [hr] at hr'
    cases hr'
    exact hcs'
  have hneRa : r ≠ REG_RA := (calleeSaved_disjoint_special r hcs).2.1
  have hneT0 : r ≠ REG_T0 := (calleeSaved_disjoint_special r hcs).2.2.2
  unfold execEpilogue
  dsimp only
  rw [clobberT0IfLarge_reg_non_t0 fp fp.frameBytes _ hneT0]
  rw [restoreRaIfCalls_reg_non_ra fp _ hneRa]
  rw [restoreSRegs_reg_saved fp fp.savedRegs k _ hv.saved_bound hk r hr]
  rw [clobberT0IfLarge_sp, clobberT0IfLarge_mem]

theorem execEpilogue_regs_unsaved (fp : FramePlan) (st : MachineState)
    {r : GprIdx} (hcs : isCalleeSaved r = true) (hge : fp.savedRegs ≤ calleeSavedIdx r) :
    (execEpilogue fp st).regs r = st.regs r := by
  have hneRa : r ≠ REG_RA := (calleeSaved_disjoint_special r hcs).2.1
  have hneT0 : r ≠ REG_T0 := (calleeSaved_disjoint_special r hcs).2.2.2
  have hout : ∀ k, k < fp.savedRegs → calleeSavedReg k ≠ some r := by
    intro k hk heq
    have hk12 : k < 12 := by
      have hidx := (calleeSavedIdx_lt_12_iff r).2 hcs
      omega
    have hinv := calleeSavedIdx_left_inv ⟨k, hk12⟩
    rw [heq] at hinv
    simp only [Option.map_some, Option.some.injEq] at hinv
    omega
  unfold execEpilogue
  dsimp only
  rw [clobberT0IfLarge_reg_non_t0 fp fp.frameBytes _ hneT0]
  rw [restoreRaIfCalls_reg_non_ra fp _ hneRa]
  rw [restoreSRegs_reg_other fp fp.savedRegs _ r hout]
  exact clobberT0IfLarge_reg_non_t0 fp fp.saveBaseOff st hneT0

theorem execEpilogue_regs_ra_calls (fp : FramePlan) (st : MachineState)
    (hcall : fp.hasCalls = true) :
    (execEpilogue fp st).regs REG_RA = st.mem (st.sp + fp.saveBaseOff) := by
  have hne0 : REG_RA ≠ REG_ZERO := by decide
  have hneT0 : REG_RA ≠ REG_T0 := by decide
  unfold execEpilogue
  dsimp only
  rw [clobberT0IfLarge_reg_non_t0 fp fp.frameBytes _ hneT0]
  unfold restoreRaIfCalls
  rw [hcall]
  simp only [ite_true]
  rw [MachineState.writeReg_self _ hne0]
  rw [restoreSRegs_sp, restoreSRegs_mem, clobberT0IfLarge_sp, clobberT0IfLarge_mem]

theorem execEpilogue_regs_ra_leaf (fp : FramePlan) (st : MachineState)
    (hleaf : fp.hasCalls = false) :
    (execEpilogue fp st).regs REG_RA = st.regs REG_RA := by
  have hneT0 : REG_RA ≠ REG_T0 := by decide
  have hout : ∀ k, k < fp.savedRegs → calleeSavedReg k ≠ some REG_RA := by
    intro k _ heq
    by_cases hlt : k < 12
    · have ⟨r, hr, hcs⟩ := calleeSavedReg_isCalleeSaved ⟨k, hlt⟩
      rw [heq] at hr
      cases hr
      exact (calleeSaved_disjoint_special REG_RA hcs).2.1 rfl
    · have hnone := calleeSavedReg_none_of_ge (by omega : 12 ≤ k)
      rw [hnone] at heq
      cases heq
  unfold execEpilogue
  dsimp only
  rw [clobberT0IfLarge_reg_non_t0 fp fp.frameBytes _ hneT0]
  unfold restoreRaIfCalls
  rw [hleaf]
  simp only [Bool.false_eq_true, ite_false]
  rw [restoreSRegs_reg_other fp fp.savedRegs _ REG_RA hout]
  exact clobberT0IfLarge_reg_non_t0 fp fp.saveBaseOff st hneT0

theorem execEpilogue_regs_zero (fp : FramePlan) (st : MachineState) :
    (execEpilogue fp st).regs REG_ZERO = st.regs REG_ZERO := by
  have hneT0 : REG_ZERO ≠ REG_T0 := by decide
  have hneRa : REG_ZERO ≠ REG_RA := by decide
  have houtZ : ∀ k, k < fp.savedRegs → calleeSavedReg k ≠ some REG_ZERO := by
    intro k _ heq
    by_cases hlt : k < 12
    · have ⟨r, hr, hcs⟩ := calleeSavedReg_isCalleeSaved ⟨k, hlt⟩
      rw [heq] at hr
      cases hr
      exact (calleeSaved_disjoint_special REG_ZERO hcs).1 rfl
    · have hnone := calleeSavedReg_none_of_ge (by omega : 12 ≤ k)
      rw [hnone] at heq
      cases heq
  unfold execEpilogue
  dsimp only
  rw [clobberT0IfLarge_reg_non_t0 fp fp.frameBytes _ hneT0]
  rw [restoreRaIfCalls_reg_non_ra fp _ hneRa]
  rw [restoreSRegs_reg_other fp fp.savedRegs _ REG_ZERO houtZ]
  exact clobberT0IfLarge_reg_non_t0 fp fp.saveBaseOff st hneT0

/-! ============================================================================
    Part 4: Inductive Call-Tree Body Semantics, Well-Formedness & Peak Depth
    ============================================================================ -/

mutual
  /-- Structured RV64 function body supporting arbitrary register writes, spill stores,
      spill reloads, local-frame stores, sequential composition, and arbitrarily nested calls. -/
  inductive FnBody where
    | nop : FnBody
    | writeReg (dst : GprIdx) (val : Word64) : FnBody
    | spill (slotIdx : Nat) (src : GprIdx) : FnBody
    | reload (dst : GprIdx) (slotIdx : Nat) : FnBody
    | localStore (off : Nat) (val : Word64) : FnBody
    | seq (b1 b2 : FnBody) : FnBody
    | call (callee : CompiledFn) (retRa : Word64) : FnBody

  /-- A compiled RV64 function pairing a planned stack frame with its body. -/
  inductive CompiledFn where
    | mk (plan : FramePlan) (body : FnBody) : CompiledFn
end

mutual
  /-- Peak additional stack bytes required by `body` during execution. -/
  def maxBodyDepth : FnBody → Nat
    | .nop            => 0
    | .writeReg _ _   => 0
    | .spill _ _      => 0
    | .reload _ _     => 0
    | .localStore _ _ => 0
    | .seq b1 b2      => Nat.max (maxBodyDepth b1) (maxBodyDepth b2)
    | .call callee _  => maxStackDepth callee

  /-- Peak total stack bytes required to execute `fn` without stack underflow. -/
  def maxStackDepth : CompiledFn → Nat
    | .mk fp body => fp.frameBytes + maxBodyDepth body
end

mutual
  /-- Operational semantics of an RV64 function body under active frame `fp`. -/
  def execBody (fp : FramePlan) : FnBody → MachineState → MachineState
    | .nop, st => st
    | .writeReg dst val, st => st.writeReg dst val
    | .spill slotIdx src, st =>
        st.writeMem (st.sp + fp.spillSlotOff slotIdx) (st.regs src)
    | .reload dst slotIdx, st =>
        st.writeReg dst (st.mem (st.sp + fp.spillSlotOff slotIdx))
    | .localStore off val, st =>
        st.writeMem (st.sp + off) val
    | .seq b1 b2, st =>
        execBody fp b2 (execBody fp b1 st)
    | .call callee retRa, st =>
        -- `jal`/`jalr` writes the return address into `ra`, then transfers control to `callee`.
        execFn callee (st.writeReg REG_RA retRa)

  /-- Full function execution: prologue -> body -> epilogue. -/
  def execFn : CompiledFn → MachineState → MachineState
    | .mk fp body, st =>
        execEpilogue fp (execBody fp body (execPrologue fp st))
end

/-- Well-formedness predicate for a register write inside frame `fp`:
    - Never writes `sp` directly (only prologue/epilogue adjust `sp`).
    - Never writes `ra` directly in the body (calls set `ra` via `.call`).
    - Any write to a callee-saved register `s0..s11` must be covered by `fp.savedRegs`. -/
def AllowedBodyDst (fp : FramePlan) (dst : GprIdx) : Prop :=
  dst ≠ REG_SP ∧
  dst ≠ REG_RA ∧
  (isCalleeSaved dst = true → calleeSavedIdx dst < fp.savedRegs)

mutual
  /-- Structural ABI well-formedness of a function body under frame `fp`. -/
  inductive WellFormedBody : FramePlan → FnBody → Prop where
    | nop {fp : FramePlan} : WellFormedBody fp .nop
    | writeReg {fp : FramePlan} {dst : GprIdx} {val : Word64}
        (hdst : AllowedBodyDst fp dst) :
        WellFormedBody fp (.writeReg dst val)
    | spill {fp : FramePlan} {slotIdx : Nat} {src : GprIdx}
        (hslot : slotIdx < fp.spillSlots) :
        WellFormedBody fp (.spill slotIdx src)
    | reload {fp : FramePlan} {dst : GprIdx} {slotIdx : Nat}
        (hdst : AllowedBodyDst fp dst)
        (hslot : slotIdx < fp.spillSlots) :
        WellFormedBody fp (.reload dst slotIdx)
    | localStore {fp : FramePlan} {off : Nat} {val : Word64}
        (hoff : off < fp.localBytes) :
        WellFormedBody fp (.localStore off val)
    | seq {fp : FramePlan} {b1 b2 : FnBody}
        (h1 : WellFormedBody fp b1)
        (h2 : WellFormedBody fp b2) :
        WellFormedBody fp (.seq b1 b2)
    | call {fp : FramePlan} {callee : CompiledFn} {retRa : Word64}
        (hcall : fp.hasCalls = true)
        (hcallee : WellFormedFn callee) :
        WellFormedBody fp (.call callee retRa)

  /-- Structural ABI well-formedness of a compiled RV64 function. -/
  inductive WellFormedFn : CompiledFn → Prop where
    | mk {fp : FramePlan} {body : FnBody}
        (hfp : ValidFramePlan fp)
        (hbody : WellFormedBody fp body) :
        WellFormedFn (.mk fp body)
end

/-! ============================================================================
    Part 5: Main Soundness & Preservation Theorems (Arbitrary Call Trees)
    ============================================================================ -/

/-- Full ABI postcondition for a compiled RV64 function `fn` on initial state `st`. -/
def FnPreservesAbi (fn : CompiledFn) (st : MachineState) : Prop :=
  let st' := execFn fn st
  (∀ r : GprIdx, isCalleeSaved r = true → st'.regs r = st.regs r) ∧
  st'.regs REG_RA = st.regs REG_RA ∧
  st'.sp = st.sp ∧
  st'.sp % 16 = 0 ∧
  (∀ addr : Nat, st.sp ≤ addr → st'.mem addr = st.mem addr) ∧
  st'.regs REG_ZERO = st.regs REG_ZERO

/-- Full body-level invariant for `body` executing inside valid frame `fp` on state `st`:
    preserves `sp`, 16-byte `sp` alignment, all memory at or above `sp + saveBaseOff`,
    all unsaved callee-saved registers, `ra` when `hasCalls = false`, and `x0`. -/
def BodyPreservesFrame (fp : FramePlan) (body : FnBody) (st : MachineState) : Prop :=
  let st' := execBody fp body st
  st'.sp = st.sp ∧
  st'.sp % 16 = 0 ∧
  (∀ addr : Nat, st.sp + fp.saveBaseOff ≤ addr → st'.mem addr = st.mem addr) ∧
  (∀ r : GprIdx, isCalleeSaved r = true → fp.savedRegs ≤ calleeSavedIdx r →
      st'.regs r = st.regs r) ∧
  (fp.hasCalls = false → st'.regs REG_RA = st.regs REG_RA) ∧
  st'.regs REG_ZERO = st.regs REG_ZERO

mutual
  /-- Structural induction on `FnBody`: every well-formed body preserves `sp`, 16-byte
      alignment, its save area (`≥ sp + saveBaseOff`), unsaved `s`-regs, leaf `ra`, and `x0`. -/
  theorem execBody_preserves_frame :
      ∀ (fp : FramePlan) (body : FnBody),
        ValidFramePlan fp → WellFormedBody fp body →
        ∀ st : MachineState, maxBodyDepth body ≤ st.sp → st.sp % 16 = 0 →
          BodyPreservesFrame fp body st
    | _, .nop, _, _, _, _, halign =>
        ⟨rfl, halign, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, rfl⟩
    | fp, .writeReg dst val, _, hwf, st, _, halign => by
        cases hwf with
        | writeReg hdst =>
          refine ⟨MachineState.writeReg_sp st dst val, ?_, ?_, ?_, ?_, ?_⟩
          · rw [execBody, MachineState.writeReg_sp]; exact halign
          · intro addr _
            rw [execBody, MachineState.writeReg_mem]
          · intro r hcs hge
            have hne : r ≠ dst := by
              intro heq
              subst heq
              have hlt := hdst.2.2 hcs
              omega
            exact MachineState.writeReg_other st hne val
          · intro _
            have hne : REG_RA ≠ dst := fun h => hdst.2.1 h.symm
            exact MachineState.writeReg_other st hne val
          · by_cases hz : dst = REG_ZERO
            · subst hz; exact MachineState.writeReg_zero st val
            · exact MachineState.writeReg_other st (Ne.symm hz) val
    | fp, .spill slotIdx src, hfp, hwf, st, _, halign => by
        cases hwf with
        | spill hslot =>
          refine ⟨rfl, halign, ?_, fun _ _ _ => rfl, fun _ => rfl, rfl⟩
          intro addr haddr
          have hlt := hfp.spill_lt_saveBase hslot
          unfold SLOT_BYTES at hlt
          have hne : addr ≠ st.sp + fp.spillSlotOff slotIdx := by omega
          exact MachineState.writeMem_other st hne (st.regs src)
    | fp, .reload dst slotIdx, _, hwf, st, _, halign => by
        cases hwf with
        | reload hdst _ =>
          refine ⟨MachineState.writeReg_sp st dst _, ?_, ?_, ?_, ?_, ?_⟩
          · rw [execBody, MachineState.writeReg_sp]; exact halign
          · intro addr _
            rw [execBody, MachineState.writeReg_mem]
          · intro r hcs hge
            have hne : r ≠ dst := by
              intro heq
              subst heq
              have hlt := hdst.2.2 hcs
              omega
            exact MachineState.writeReg_other st hne _
          · intro _
            have hne : REG_RA ≠ dst := fun h => hdst.2.1 h.symm
            exact MachineState.writeReg_other st hne _
          · by_cases hz : dst = REG_ZERO
            · subst hz; exact MachineState.writeReg_zero st _
            · exact MachineState.writeReg_other st (Ne.symm hz) _
    | fp, .localStore off val, hfp, hwf, st, _, halign => by
        cases hwf with
        | localStore hoff =>
          refine ⟨rfl, halign, ?_, fun _ _ _ => rfl, fun _ => rfl, rfl⟩
          intro addr haddr
          have h1 := hfp.locals_before_spill
          have h2 := hfp.spills_before_save
          have hne : addr ≠ st.sp + off := by omega
          exact MachineState.writeMem_other st hne val
    | fp, .seq b1 b2, hfp, hwf, st, hdepth, halign => by
        cases hwf with
        | seq hw1 hw2 =>
          simp only [maxBodyDepth] at hdepth
          have hd1 : maxBodyDepth b1 ≤ st.sp := Nat.le_trans (Nat.le_max_left _ _) hdepth
          have hd2 : maxBodyDepth b2 ≤ st.sp := Nat.le_trans (Nat.le_max_right _ _) hdepth
          have ih1 := execBody_preserves_frame fp b1 hfp hw1 st hd1 halign
          rcases ih1 with ⟨hsp1, hal1, hmem1, huns1, hra1, hz1⟩
          have hd2' : maxBodyDepth b2 ≤ (execBody fp b1 st).sp := by rw [hsp1]; exact hd2
          have ih2 := execBody_preserves_frame fp b2 hfp hw2 (execBody fp b1 st) hd2' hal1
          rcases ih2 with ⟨hsp2, hal2, hmem2, huns2, hra2, hz2⟩
          refine ⟨?_, hal2, ?_, ?_, ?_, ?_⟩
          · rw [execBody, hsp2, hsp1]
          · intro addr haddr
            have haddr1 : (execBody fp b1 st).sp + fp.saveBaseOff ≤ addr := by
              rw [hsp1]; exact haddr
            rw [execBody, hmem2 addr haddr1, hmem1 addr haddr]
          · intro r hcs hge
            rw [execBody, huns2 r hcs hge, huns1 r hcs hge]
          · intro hleaf
            rw [execBody, hra2 hleaf, hra1 hleaf]
          · rw [execBody, hz2, hz1]
    | fp, .call callee retRa, _, hwf, st, hdepth, halign => by
        cases hwf with
        | call hcall hcallee =>
          simp only [maxBodyDepth] at hdepth
          have hspRa : (st.writeReg REG_RA retRa).sp = st.sp :=
            MachineState.writeReg_sp st REG_RA retRa
          have hdepth' : maxStackDepth callee ≤ (st.writeReg REG_RA retRa).sp := by
            rw [hspRa]; exact hdepth
          have halign' : (st.writeReg REG_RA retRa).sp % 16 = 0 := by
            rw [hspRa]; exact halign
          have ih := execFn_callee_saved_sound callee hcallee (st.writeReg REG_RA retRa) hdepth' halign'
          rcases ih with ⟨hcsCal, _, hspCal, halCal, hmemCal, hzCal⟩
          refine ⟨?_, halCal, ?_, ?_, ?_, ?_⟩
          · rw [execBody, hspCal, hspRa]
          · intro addr haddr
            have hgeSp : (st.writeReg REG_RA retRa).sp ≤ addr := by rw [hspRa]; omega
            rw [execBody, hmemCal addr hgeSp, MachineState.writeReg_mem]
          · intro r hcs _
            have hneRa : r ≠ REG_RA := (calleeSaved_disjoint_special r hcs).2.1
            rw [execBody, hcsCal r hcs, MachineState.writeReg_other st hneRa retRa]
          · intro hleaf
            rw [hcall] at hleaf
            cases hleaf
          · have hne0 : REG_ZERO ≠ REG_RA := by decide
            rw [execBody, hzCal, MachineState.writeReg_other st hne0 retRa]

  /-- Master soundness theorem for compiled RV64 functions:
      Every well-formed `CompiledFn` (of arbitrary call-tree nesting depth, with arbitrary
      spills, reloads, local stores, small or large frames) preserves all 12 callee-saved
      registers `s0`–`s11`, `ra`, `sp`, 16-byte `sp` alignment, caller stack memory (`≥ sp`),
      and `x0`. -/
  theorem execFn_callee_saved_sound :
      ∀ (fn : CompiledFn),
        WellFormedFn fn →
        ∀ st : MachineState, maxStackDepth fn ≤ st.sp → st.sp % 16 = 0 →
          FnPreservesAbi fn st
    | .mk fp body, hwf, st, hdepth, halign => by
        cases hwf with
        | mk hfp hbody =>
          simp only [maxStackDepth] at hdepth
          have hhead : fp.frameBytes ≤ st.sp := by omega
          let stP := execPrologue fp st
          have hspP : stP.sp = st.sp - fp.frameBytes := execPrologue_sp fp st
          have hdepthB : maxBodyDepth body ≤ stP.sp := by rw [hspP]; omega
          have halignP : stP.sp % 16 = 0 := by
            rw [hspP]
            have hfa := hfp.frame_align16
            omega
          have hb := execBody_preserves_frame fp body hfp hbody stP hdepthB halignP
          rcases hb with ⟨hspB, _, hmemB, hunsB, hraB, hzB⟩
          let stB := execBody fp body stP
          let stE := execEpilogue fp stB
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · -- (a) All 12 callee-saved registers `s0`–`s11` are preserved
            intro r hcs
            by_cases hsaved : calleeSavedIdx r < fp.savedRegs
            · have hr := calleeSavedReg_calleeSavedIdx r hcs
              have hE := execEpilogue_regs_saved fp hfp stB hsaved hr
              have hslotGe : stP.sp + fp.saveBaseOff ≤ stP.sp + fp.sRegSlotOff (calleeSavedIdx r) := by
                have := (hfp.sRegSlot_bounds hsaved).1
                omega
              have hmemEq : stB.mem (stB.sp + fp.sRegSlotOff (calleeSavedIdx r)) =
                            stP.mem (stP.sp + fp.sRegSlotOff (calleeSavedIdx r)) := by
                rw [hspB]
                exact hmemB (stP.sp + fp.sRegSlotOff (calleeSavedIdx r)) hslotGe
              have hP := execPrologue_mem_sReg fp hfp st hsaved hr
              calc
                (execFn (.mk fp body) st).regs r
                  = stE.regs r := rfl
                _ = stB.mem (stB.sp + fp.sRegSlotOff (calleeSavedIdx r)) := hE
                _ = stP.mem (stP.sp + fp.sRegSlotOff (calleeSavedIdx r)) := hmemEq
                _ = stP.mem ((st.sp - fp.frameBytes) + fp.sRegSlotOff (calleeSavedIdx r)) := by rw [hspP]
                _ = st.regs r := hP
            · have hge : fp.savedRegs ≤ calleeSavedIdx r := by omega
              have hE := execEpilogue_regs_unsaved fp stB hcs hge
              have hU := hunsB r hcs hge
              have hneT0 : r ≠ REG_T0 := (calleeSaved_disjoint_special r hcs).2.2.2
              have hP := execPrologue_regs_non_t0 fp st hneT0
              calc
                (execFn (.mk fp body) st).regs r
                  = stE.regs r := rfl
                _ = stB.regs r := hE
                _ = stP.regs r := hU
                _ = st.regs r := hP
          · -- (b) Return address `ra` is preserved
            cases hcall : fp.hasCalls
            · have hE := execEpilogue_regs_ra_leaf fp stB hcall
              have hB := hraB hcall
              have hneT0 : REG_RA ≠ REG_T0 := by decide
              have hP := execPrologue_regs_non_t0 fp st hneT0
              calc
                (execFn (.mk fp body) st).regs REG_RA
                  = stE.regs REG_RA := rfl
                _ = stB.regs REG_RA := hE
                _ = stP.regs REG_RA := hB
                _ = st.regs REG_RA := hP
            · have hE := execEpilogue_regs_ra_calls fp stB hcall
              have hmemEq : stB.mem (stB.sp + fp.saveBaseOff) = stP.mem (stP.sp + fp.saveBaseOff) := by
                rw [hspB]
                exact hmemB (stP.sp + fp.saveBaseOff) (Nat.le_refl _)
              have hP := execPrologue_mem_ra fp st hcall
              calc
                (execFn (.mk fp body) st).regs REG_RA
                  = stE.regs REG_RA := rfl
                _ = stB.mem (stB.sp + fp.saveBaseOff) := hE
                _ = stP.mem (stP.sp + fp.saveBaseOff) := hmemEq
                _ = stP.mem ((st.sp - fp.frameBytes) + fp.saveBaseOff) := by rw [hspP]
                _ = st.regs REG_RA := hP
          · -- (c1) Stack pointer `sp` is restored
            have hE : stE.sp = stB.sp + fp.frameBytes := execEpilogue_sp fp stB
            show stE.sp = st.sp
            rw [hE, hspB, hspP]
            omega
          · -- (c2) Stack pointer `sp` remains 16-byte aligned
            have hE : stE.sp = stB.sp + fp.frameBytes := execEpilogue_sp fp stB
            show stE.sp % 16 = 0
            rw [hE, hspB, hspP]
            omega
          · -- (d) Caller stack memory (`addr ≥ st.sp`) is untouched
            intro addr haddr
            have hE : stE.mem addr = stB.mem addr := congrFun (execEpilogue_mem fp stB) addr
            have hgeSave : stP.sp + fp.saveBaseOff ≤ addr := by
              have hsv := hfp.saves_within_frame
              rw [hspP]
              omega
            have hB : stB.mem addr = stP.mem addr := hmemB addr hgeSave
            have hP : stP.mem addr = st.mem addr := execPrologue_mem_above_sp fp hfp st hhead haddr
            exact Eq.trans hE (Eq.trans hB hP)
          · -- (e) `x0` remains unchanged
            have hneT0 : REG_ZERO ≠ REG_T0 := by decide
            have hE : stE.regs REG_ZERO = stB.regs REG_ZERO := execEpilogue_regs_zero fp stB
            have hP := execPrologue_regs_non_t0 fp st hneT0
            exact Eq.trans hE (Eq.trans hzB hP)
end

/-- Corollary: A caller's spill slot value survives an arbitrarily nested well-formed call
    and is recovered bit-for-bit by a subsequent reload into any `dst ≠ x0`. -/
theorem spill_survives_nested_call
    (fp : FramePlan) (callee : CompiledFn) (hcallee : WellFormedFn callee)
    (slotIdx : Nat) (src dst : GprIdx) (retRa : Word64)
    (hdst : dst ≠ REG_ZERO)
    (st : MachineState) (hdepth : maxStackDepth callee ≤ st.sp) (halign : st.sp % 16 = 0) :
    let body := FnBody.seq (.spill slotIdx src)
                  (FnBody.seq (.call callee retRa) (.reload dst slotIdx))
    (execBody fp body st).regs dst = st.regs src := by
  dsimp only [execBody]
  let stSpilled := st.writeMem (st.sp + fp.spillSlotOff slotIdx) (st.regs src)
  let stCallIn := stSpilled.writeReg REG_RA retRa
  have hspIn : stCallIn.sp = st.sp := by
    show (stSpilled.writeReg REG_RA retRa).sp = st.sp
    rw [MachineState.writeReg_sp]
    rfl
  have habi := execFn_callee_saved_sound callee hcallee stCallIn
    (by rw [hspIn]; exact hdepth) (by rw [hspIn]; exact halign)
  rcases habi with ⟨_, _, hspOut, _, hmemOut, _⟩
  rw [MachineState.writeReg_self _ hdst]
  have hspEq : (execFn callee stCallIn).sp = st.sp := by rw [hspOut, hspIn]
  rw [hspEq]
  have hge : stCallIn.sp ≤ st.sp + fp.spillSlotOff slotIdx := by rw [hspIn]; omega
  rw [hmemOut (st.sp + fp.spillSlotOff slotIdx) hge]
  change (stSpilled.writeReg REG_RA retRa).mem (st.sp + fp.spillSlotOff slotIdx) = st.regs src
  rw [MachineState.writeReg_mem]
  exact MachineState.writeMem_self st (st.sp + fp.spillSlotOff slotIdx) (st.regs src)

/-- Corollary: Every `planFrame`-planned function with a well-formed body preserves all
    12 callee-saved registers `s0`–`s11`, `ra`, `sp`, 16-byte alignment, and caller stack. -/
theorem planned_fn_callee_saved_sound
    (localBytes spillSlots savedRegs : Nat) (hasCalls : Bool) (fp : FramePlan)
    (hplan : planFrame localBytes spillSlots savedRegs hasCalls = some fp)
    (body : FnBody) (hbody : WellFormedBody fp body)
    (st : MachineState) (hdepth : maxStackDepth (.mk fp body) ≤ st.sp) (halign : st.sp % 16 = 0) :
    FnPreservesAbi (.mk fp body) st :=
  execFn_callee_saved_sound (.mk fp body) (.mk (planFrame_valid _ _ _ _ _ hplan) hbody) st hdepth halign

/-! ============================================================================
    Part 6: Concrete Executable Witnesses (`decide` / `rfl`)
    ============================================================================ -/

/-- Initial test state with distinct 64-bit bit patterns in every register and caller stack. -/
def witnessInitState : MachineState :=
  { regs := fun r =>
      if r = REG_ZERO then 0
      else BitVec.ofNat 64 (0x10000000 + r.val * 0x1111)
    sp   := 8192
    mem  := fun addr => BitVec.ofNat 64 (0xCAFE0000 + addr) }

/-- Inner leaf function saving all 12 `s`-regs (`s1..s11, s0`) and clobbering all of them. -/
def innerPlan : FramePlan :=
  { localBytes   := 16
    spillSlots   := 2
    savedRegs    := 12
    hasCalls     := false
    frameBytes   := 128
    spillBaseOff := 16
    saveBaseOff  := 32 }

theorem innerPlan_from_planFrame : planFrame 16 2 12 false = some innerPlan := by rfl

def innerBody : FnBody :=
  .seq (.writeReg REG_S0 0xDEAD0000)
  (.seq (.writeReg REG_S1 0xDEAD0001)
  (.seq (.writeReg REG_S5 0xDEAD0005)
  (.seq (.writeReg REG_S11 0xDEAD000B)
  (.seq (.spill 0 REG_S11)
  (.seq (.localStore 0 0xBEEF0001)
        (.reload REG_A0 0))))))

def innerFn : CompiledFn := .mk innerPlan innerBody

/-- Middle function with a LARGE frame (`localBytes = 2048` -> `frameBytes = 2128 > 2032`),
    exercising `t0` large-frame materialization, saving `s1..s6`, and calling `innerFn`. -/
def midPlan : FramePlan :=
  { localBytes   := 2048
    spillSlots   := 2
    savedRegs    := 6
    hasCalls     := true
    frameBytes   := 2128
    spillBaseOff := 2048
    saveBaseOff  := 2072 }

theorem midPlan_from_planFrame : planFrame 2048 2 6 true = some midPlan := by rfl

theorem midPlan_isLargeFrame : midPlan.isLargeFrame = true := by rfl

def midBody : FnBody :=
  .seq (.writeReg REG_S1 0xAAAA1111)
  (.seq (.writeReg REG_S6 0xAAAA6666)
  (.seq (.writeReg REG_T0 0xAAAA0000)
  (.seq (.spill 1 REG_S6)
  (.seq (.call innerFn 0x400100)
        (.reload REG_T1 1)))))

def midFn : CompiledFn := .mk midPlan midBody

/-- Outer function saving `s1..s4`, spilling a marker value across the nested `midFn -> innerFn`
    call chain, reloading it into `a0`, and returning. -/
def outerPlan : FramePlan :=
  { localBytes   := 8
    spillSlots   := 2
    savedRegs    := 4
    hasCalls     := true
    frameBytes   := 64
    spillBaseOff := 8
    saveBaseOff  := 24 }

theorem outerPlan_from_planFrame : planFrame 8 2 4 true = some outerPlan := by rfl

def outerBody : FnBody :=
  .seq (.writeReg REG_S1 0x55551111)
  (.seq (.writeReg REG_S4 0x55554444)
  (.seq (.spill 0 REG_S4)
  (.seq (.call midFn 0x400080)
        (.reload REG_A0 0))))

def outerFn : CompiledFn := .mk outerPlan outerBody

/-- Concrete witness 1: All 12 callee-saved registers (`s0`–`s11`) are bit-for-bit preserved
    across the 3-level nested call (`outerFn -> midFn [large frame] -> innerFn [12 s-regs]`). -/
theorem witness_nested_all_sregs_preserved :
    ∀ r : GprIdx, isCalleeSaved r = true →
      (execFn outerFn witnessInitState).regs r = witnessInitState.regs r := by
  decide

/-- Concrete witness 2: `ra`, `sp`, `x0`, and caller stack word at `sp = 8192` are preserved,
    AND `outerFn`'s spilled value (`0x55554444`) survived `midFn -> innerFn` and reloaded into `a0`. -/
theorem witness_nested_ra_sp_spill_preserved :
    (execFn outerFn witnessInitState).regs REG_RA = witnessInitState.regs REG_RA ∧
    (execFn outerFn witnessInitState).sp = 8192 ∧
    (execFn outerFn witnessInitState).regs REG_ZERO = 0 ∧
    (execFn outerFn witnessInitState).mem 8192 = witnessInitState.mem 8192 ∧
    (execFn outerFn witnessInitState).regs REG_A0 = 0x55554444 := by
  decide

/-! ============================================================================
    Part 7: Negative-Control Counterexample Theorems
    ============================================================================ -/

/-- Counterexample 1 (Unsaved `s`-register clobber):
    If `savedRegs = 1` (only `s1` saved) and the body writes `s2`, then `s2` is NOT preserved. -/
theorem neg_unsaved_sreg_clobbered :
    ∃ (fp : FramePlan) (body : FnBody) (st : MachineState),
      ValidFramePlan fp ∧
      maxStackDepth (.mk fp body) ≤ st.sp ∧
      st.sp % 16 = 0 ∧
      (execFn (.mk fp body) st).regs REG_S2 ≠ st.regs REG_S2 := by
  let fp : FramePlan :=
    { localBytes := 0, spillSlots := 0, savedRegs := 1, hasCalls := false,
      frameBytes := 16, spillBaseOff := 0, saveBaseOff := 8 }
  have hplan : planFrame 0 0 1 false = some fp := rfl
  refine ⟨fp, .writeReg REG_S2 0xBAD00002, witnessInitState,
    planFrame_valid 0 0 1 false fp hplan, by decide, by decide, by decide⟩

/-- Counterexample 2 (Spill-slot / save-area overlap):
    If `saveBaseOff` illegally overlaps spill slot 0 (`spillBaseOff = 0`, `saveBaseOff = 0`),
    then spilling into slot 0 overwrites the saved `s1` slot and corrupts `s1` on epilogue reload. -/
theorem neg_spill_save_overlap_corrupts_sreg :
    ∃ (fp : FramePlan) (body : FnBody) (st : MachineState),
      fp.frameBytes % 16 = 0 ∧
      fp.savedRegs = 1 ∧
      maxStackDepth (.mk fp body) ≤ st.sp ∧
      st.sp % 16 = 0 ∧
      (execFn (.mk fp body) st).regs REG_S1 ≠ st.regs REG_S1 := by
  let badFp : FramePlan :=
    { localBytes := 0, spillSlots := 1, savedRegs := 1, hasCalls := false,
      frameBytes := 16, spillBaseOff := 0, saveBaseOff := 0 }
  let body : FnBody := .seq (.writeReg REG_T0 0xDEADBEEF) (.spill 0 REG_T0)
  refine ⟨badFp, body, witnessInitState, by decide, rfl, by decide, by decide, by decide⟩

/-- Counterexample 3 (Nested call with `hasCalls = false`):
    Calling a well-formed callee without reserving/saving `ra` clobbers the caller's `ra`. -/
theorem neg_nested_call_without_ra_save_clobbers_ra :
    ∃ (fp : FramePlan) (body : FnBody) (st : MachineState),
      ValidFramePlan fp ∧
      fp.hasCalls = false ∧
      maxStackDepth (.mk fp body) ≤ st.sp ∧
      st.sp % 16 = 0 ∧
      (execFn (.mk fp body) st).regs REG_RA ≠ st.regs REG_RA := by
  let fp : FramePlan :=
    { localBytes := 0, spillSlots := 0, savedRegs := 1, hasCalls := false,
      frameBytes := 16, spillBaseOff := 0, saveBaseOff := 8 }
  have hplan : planFrame 0 0 1 false = some fp := rfl
  refine ⟨fp, .call innerFn 0x99998888, witnessInitState,
    planFrame_valid 0 0 1 false fp hplan, rfl, by decide, by decide, by decide⟩

/-- Counterexample 4 (Stack underflow / insufficient headroom):
    When `st.sp < fp.frameBytes`, subtracting `frameBytes` saturates at `0`, so `sp` is NOT
    restored to its caller value. -/
theorem neg_stack_underflow_breaks_sp_restore :
    ∃ (fp : FramePlan) (body : FnBody) (st : MachineState),
      ValidFramePlan fp ∧
      WellFormedBody fp body ∧
      st.sp % 16 = 0 ∧
      (execFn (.mk fp body) st).sp ≠ st.sp := by
  let fp : FramePlan :=
    { localBytes := 16, spillSlots := 0, savedRegs := 2, hasCalls := false,
      frameBytes := 32, spillBaseOff := 16, saveBaseOff := 16 }
  have hplan : planFrame 16 0 2 false = some fp := rfl
  let stLow : MachineState := { witnessInitState with sp := 16 }
  refine ⟨fp, .nop, stLow, planFrame_valid 16 0 2 false fp hplan, .nop, by decide, by decide⟩

/-- Counterexample 5 (Misaligned `frameBytes = 8`):
    Violating the 16-byte LP64 `frameBytes` alignment produces a misaligned `sp` inside the callee. -/
theorem neg_misaligned_frame_breaks_sp_align16 :
    ∃ (fp : FramePlan) (st : MachineState),
      st.sp % 16 = 0 ∧
      fp.frameBytes ≤ st.sp ∧
      (execPrologue fp st).sp % 16 ≠ 0 := by
  let badFp : FramePlan :=
    { localBytes := 0, spillSlots := 0, savedRegs := 1, hasCalls := false,
      frameBytes := 8, spillBaseOff := 0, saveBaseOff := 0 }
  refine ⟨badFp, witnessInitState, by decide, by decide, by decide⟩

/-- Counterexample 6 (Local store exceeding `localBytes` into save area):
    Writing a local variable past `localBytes` into `saveBaseOff` corrupts the saved `s1` slot. -/
theorem neg_local_overflow_corrupts_saved_sreg :
    ∃ (fp : FramePlan) (body : FnBody) (st : MachineState),
      ValidFramePlan fp ∧
      maxStackDepth (.mk fp body) ≤ st.sp ∧
      st.sp % 16 = 0 ∧
      (execFn (.mk fp body) st).regs REG_S1 ≠ st.regs REG_S1 := by
  let fp : FramePlan :=
    { localBytes := 8, spillSlots := 0, savedRegs := 1, hasCalls := false,
      frameBytes := 16, spillBaseOff := 8, saveBaseOff := 8 }
  have hplan : planFrame 8 0 1 false = some fp := rfl
  -- `localStore 8` violates `off < fp.localBytes` and overwrites `s1` at `saveBaseOff = 8`.
  refine ⟨fp, .localStore 8 0xBAD10CA1, witnessInitState,
    planFrame_valid 8 0 1 false fp hplan, by decide, by decide, by decide⟩

end ZedVerify.W91.Rv64CalleeSavedSRegPreservationSound
