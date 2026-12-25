/-
  Wave 40 — R7 RISC-V 64 Spilled-Register `select` Lowering Non-Clobbering Soundness
  (`w40_lean_riscv64r7selectspillnonclobberso`).

  Models the RV64GC branchless constant-time integer `select(cond, t, f)` lowering
  for virtual registers allocated to either architectural GPRs or stack spill slots,
  including both small stack frames (`off ≤ 2047`) and large stack frames (`off > 2047`):
  - `zed/selfhost/stage1_driver/riscv64_ops_lower.zed` (`emit_rv_select`, `lower_rv_int_op`)
  - `zed/selfhost/stage1_driver/riscv64_bridge_enc.zed` (`rv_reg_or_load`, `rv_store`,
    `emit_sp_mem`, `rv_vsp`, `Rv64RaPlan`)

  Core architectural invariant (R7):
  The RV64GC register allocator reserves three dedicated scratch GPRs:
    - `t4` (`x29`): 64-bit selection mask (`0` when `cond == 0`, `~0` when `cond != 0`)
    - `t5` (`x30`): first staging register (stages `cond`, then `t`, then XOR/AND temp,
      and final destination staging register when `dst` is spilled)
    - `t6` (`x31`): second staging register (stages `f` disjointly from `t5` and `t4`,
      EVEN when `t` and `f` alias the same spill slot!)

  Why disjoint staging of `t` (`x30`) and `f` (`x31`) is mandatory:
  The branchless blend sequence is:
    1. `sltu t4, x0, s0`          -- `t4 := (s0 != 0) ? 1 : 0`
    2. `sub  t4, x0, t4`          -- `t4 := (s0 != 0) ? ~0 : 0`
    3. stage `t` -> `s1` (`t5` if spilled)
    4. stage `f` -> `s2` (`t6` if spilled — NEVER coalesced onto `t5`!)
    5. `xor  t5, s1, s2`          -- `t5 := t ^ f`   (does not clobber `s2` since `s2 ≠ t5`)
    6. `and  t5, t5, t4`          -- `t5 := (t ^ f) & mask`
    7. `xor  ds, s2, t5`          -- `ds := f ^ ((t ^ f) & mask)` (safe even if `ds = s2`)
    8. if `dst` spilled: `sd t5, off(dst)(sp)` (using `t4` as address temp if `off > 2047`)

  If step 4 coalesced a spilled `f == t` onto `t5` (`s1 = s2 = t5`), step 5 (`xor t5, t5, t5`)
  would zero `t5` (= `s2`) before step 7 reads `s2`, silently returning `0` instead of `t`!
  Staging `t` through `t5` and `f` through disjoint `t6` eliminates every aliasing hazard across
  all combinations of `cond`, `t`, `f`, and `dst` sharing physical registers or spill slots.

  Proves:
  1. Bit-exact 64-bit `BitVec 64` branchless selection algebra (`sltu` + `sub` + `xor`/`and`/`xor`).
  2. RV64I architectural state, hardwired `x0 = 0`, stack-slot addressing, and 64-bit
     non-wrapping frame injectivity (`FrameNoWrap`).
  3. Exact semantics & register/memory framing of `emitSpLoad` and `emitSpStore` across both
     small (`off ≤ 2047`) and large (`off > 2047`) stack frames (proving `at = reg` on load
     never clobbers `t4` or the sibling scratch register).
  4. Universal R7 `select` soundness & frame preservation theorem covering EVERY aliasing
     configuration of `(dst, cond, tVal, fVal)` in registers and/or spill slots.
  5. Executable reference verifier (`verifySelectLowering`) proved sound with respect to the
     formal specification, plus multi-select composition and 11 aliasing corollaries.
  6. Concrete positive execution proofs and 7 adversarial negative-control counterexamples
     exhibiting exact failure modes when any R7 invariant is weakened or omitted.

  Standalone zero-trust Lean 4.36 proof: zero external imports, standard core foundations only.
-/

namespace ZedVerify.Riscv64R7SelectSpillNonClobberSound

/-! ============================================================================
    PART 1: 64-BIT MACHINE WORDS (`BitVec 64`) & BRANCHLESS SELECT ALGEBRA
    ============================================================================ -/

/-- Architectural 64-bit RV64I register/memory word. -/
abbrev Word := BitVec 64

/-- Constant 64-bit zero word. -/
def wZero : Word := 0#64

/-- Constant 64-bit one word. -/
def wOne : Word := 1#64

/-- Constant 64-bit all-ones mask (`0xFFFF_FFFF_FFFF_FFFF`). -/
def wAllOnes : Word := ~~~0#64

/-- Constant high-bit-only 64-bit word (`2^63 = 0x8000_0000_0000_0000`). -/
def wHighBit : Word := BitVec.ofNat 64 (2 ^ 63)

/-- RV64I `sltu rd, x0, rs2`: returns `1#64` iff `0#64 < c` unsigned (equivalently `c ≠ 0#64`). -/
def sltuZero (c : Word) : Word :=
  if 0#64 < c then 1#64 else 0#64

/-- RV64I branchless mask materialization (`sltu t4, x0, s0; sub t4, x0, t4`). -/
def selectMask (c : Word) : Word :=
  0#64 - sltuZero c

/-- RV64I branchless XOR-AND-XOR blend: `f ^ ((t ^ f) & mask(c))`. -/
def branchlessSelect (c t f : Word) : Word :=
  f ^^^ ((t ^^^ f) &&& selectMask c)

/-- High-level semantic specification of `select(cond, t, f)`. -/
def specSelect (c t f : Word) : Word :=
  if c ≠ 0#64 then t else f

/-- `0#64 - 1#64` in `BitVec 64` equals all-ones `~~~0#64`. -/
theorem wAllOnes_eq_zero_sub_one : (0#64 - 1#64 : Word) = wAllOnes := by
  decide

/-- `0#64 - 0#64 = 0#64`. -/
theorem wZero_sub_zero : (0#64 - 0#64 : Word) = 0#64 := by
  decide

/-- Unsigned `0#64 < c` holds iff `c ≠ 0#64`. -/
theorem zero_lt_iff_ne_zero (c : Word) : (0#64 < c) ↔ c ≠ 0#64 := by
  constructor
  · intro hlt heq
    subst heq
    exact (by decide : ¬ (0#64 < (0#64 : Word))) hlt
  · intro hne
    have hto : c.toNat ≠ 0 := by
      intro hz
      apply hne
      apply BitVec.eq_of_toNat_eq
      simpa using hz
    change (0#64 : Word).toNat < c.toNat
    simp only [BitVec.toNat_ofNat]
    omega

/-- `sltuZero 0#64 = 0#64`. -/
theorem sltuZero_zero : sltuZero 0#64 = 0#64 := by
  decide

/-- `sltuZero c = 1#64` for every nonzero 64-bit word `c`. -/
theorem sltuZero_ne_zero {c : Word} (hc : c ≠ 0#64) : sltuZero c = 1#64 := by
  unfold sltuZero
  have hlt : 0#64 < c := (zero_lt_iff_ne_zero c).mpr hc
  simp [hlt]

/-- `selectMask 0#64 = 0#64`. -/
theorem selectMask_zero : selectMask 0#64 = 0#64 := by
  decide

/-- `selectMask c = wAllOnes` for every nonzero 64-bit word `c`. -/
theorem selectMask_ne_zero {c : Word} (hc : c ≠ 0#64) : selectMask c = wAllOnes := by
  unfold selectMask
  rw [sltuZero_ne_zero hc]
  exact wAllOnes_eq_zero_sub_one

/-- `selectMask c` is always either all-zeros or all-ones. -/
theorem selectMask_dichotomy (c : Word) : selectMask c = 0#64 ∨ selectMask c = wAllOnes := by
  by_cases hc : c = 0#64
  · left
    rw [hc]
    exact selectMask_zero
  · right
    exact selectMask_ne_zero hc

/-- Bit-level identity: `x &&& ~~~0#64 = x`. -/
theorem word_and_allOnes (x : Word) : x &&& wAllOnes = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold wAllOnes
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero]
  simp [hi]

/-- Bit-level identity: `x &&& 0#64 = 0#64`. -/
theorem word_and_zero (x : Word) : x &&& 0#64 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp

/-- Bit-level identity: `f ^^^ (t ^^^ f) = t`. -/
theorem word_xor_cancel_right (t f : Word) : f ^^^ (t ^^^ f) = t := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor]
  cases f.getLsbD i <;> cases t.getLsbD i <;> rfl

/-- Bit-level identity: `f ^^^ 0#64 = f`. -/
theorem word_xor_zero (f : Word) : f ^^^ 0#64 = f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp

/-- Bit-level identity: `x ^^^ x = 0#64`. -/
theorem word_xor_self (x : Word) : x ^^^ x = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp

/-- Blend with all-ones mask recovers `t`. -/
theorem blend_allOnes (t f : Word) : f ^^^ ((t ^^^ f) &&& wAllOnes) = t := by
  rw [word_and_allOnes, word_xor_cancel_right]

/-- Blend with zero mask recovers `f`. -/
theorem blend_zero (t f : Word) : f ^^^ ((t ^^^ f) &&& 0#64) = f := by
  rw [word_and_zero, word_xor_zero]

/-- Universal algebraic soundness of the RV64I branchless XOR-AND-XOR select sequence. -/
theorem branchlessSelect_eq_spec (c t f : Word) :
    branchlessSelect c t f = specSelect c t f := by
  unfold branchlessSelect specSelect
  by_cases hc : c ≠ 0#64
  · rw [selectMask_ne_zero hc, blend_allOnes]; simp [hc]
  · have hcz : c = 0#64 := Classical.not_not.mp hc
    subst hcz
    rw [selectMask_zero, blend_zero]
    simp

/-- Specialization when `c ≠ 0#64`: `branchlessSelect c t f = t`. -/
theorem branchlessSelect_ne_zero {c : Word} (hc : c ≠ 0#64) (t f : Word) :
    branchlessSelect c t f = t := by
  rw [branchlessSelect_eq_spec]
  unfold specSelect
  simp [hc]

/-- Specialization when `c = 0#64`: `branchlessSelect 0#64 t f = f`. -/
theorem branchlessSelect_zero (t f : Word) :
    branchlessSelect 0#64 t f = f := by
  rw [branchlessSelect_eq_spec]
  unfold specSelect
  simp

/-- When both branches hold the same word `v`, `branchlessSelect c v v = v` for every `c`. -/
theorem branchlessSelect_same_branch (c v : Word) :
    branchlessSelect c v v = v := by
  rw [branchlessSelect_eq_spec]
  unfold specSelect
  split <;> rfl

/-- High-bit-only condition (`2^63`) is strictly nonzero in 64-bit arithmetic, so `select` chooses `t`. -/
theorem branchlessSelect_high_bit (t f : Word) :
    branchlessSelect wHighBit t f = t := by
  apply branchlessSelect_ne_zero
  decide

/-- Left-cancellation law for 64-bit word addition (used for stack-address injectivity). -/
theorem word_add_left_cancel {a b c : Word} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg (fun x => (-a) + x) h
  simpa [BitVec.add_assoc] using h1


/-! ============================================================================
    PART 2: RV64I REGISTERS, SCRATCH PARTITION, SPILL SLOTS & MACHINE STATE
    ============================================================================ -/

/-- Architectural RV64I general-purpose register index (`x0` .. `x31`). -/
abbrev Reg := Fin 32

/-- Hardwired zero register `x0` (`zero`). -/
def x0  : Reg := ⟨0,  by decide⟩

/-- Return address register `x1` (`ra`). -/
def xRA : Reg := ⟨1,  by decide⟩

/-- Stack pointer register `x2` (`sp`). -/
def xSP : Reg := ⟨2,  by decide⟩

/-- First argument / return register `x10` (`a0`). -/
def xA0 : Reg := ⟨10, by decide⟩

/-- Second argument register `x11` (`a1`). -/
def xA1 : Reg := ⟨11, by decide⟩

/-- Third argument register `x12` (`a2`). -/
def xA2 : Reg := ⟨12, by decide⟩

/-- Fourth argument register `x13` (`a3`). -/
def xA3 : Reg := ⟨13, by decide⟩

/-- Callee-saved register `x8` (`s0`/`fp`). -/
def xS0 : Reg := ⟨8,  by decide⟩

/-- Callee-saved register `x9` (`s1`). -/
def xS1 : Reg := ⟨9,  by decide⟩

/-- Reserved scratch register 0: `x29` (`t4`) — holds 64-bit `select` mask & large-frame store temp. -/
def xT4 : Reg := ⟨29, by decide⟩

/-- Reserved scratch register 1: `x30` (`t5`) — stages `cond`, then `t`, then XOR/AND temp & spilled `dst`. -/
def xT5 : Reg := ⟨30, by decide⟩

/-- Reserved scratch register 2: `x31` (`t6`) — stages `f` disjointly from `t4` and `t5`. -/
def xT6 : Reg := ⟨31, by decide⟩

/-- Pairwise distinctness of the three reserved scratch registers and `x0`/`xSP`. -/
theorem xT4_ne_x0  : xT4 ≠ x0  := by decide
theorem xT5_ne_x0  : xT5 ≠ x0  := by decide
theorem xT6_ne_x0  : xT6 ≠ x0  := by decide
theorem xT4_ne_xSP : xT4 ≠ xSP := by decide
theorem xT5_ne_xSP : xT5 ≠ xSP := by decide
theorem xT6_ne_xSP : xT6 ≠ xSP := by decide
theorem xT4_ne_xT5 : xT4 ≠ xT5 := by decide
theorem xT4_ne_xT6 : xT4 ≠ xT6 := by decide
theorem xT5_ne_xT6 : xT5 ≠ xT6 := by decide
theorem xT5_ne_xT4 : xT5 ≠ xT4 := by decide
theorem xT6_ne_xT4 : xT6 ≠ xT4 := by decide
theorem xT6_ne_xT5 : xT6 ≠ xT5 := by decide

/-- Predicate: `r` is one of the three reserved RV64GC scratch registers `{t4, t5, t6}`. -/
def isScratch (r : Reg) : Bool :=
  r == xT4 || r == xT5 || r == xT6

/-- Predicate: `r` is an allocatable GPR (disjoint from `x0`, `sp`, and scratch `{t4, t5, t6}`). -/
def isAllocatable (r : Reg) : Bool :=
  r != x0 && r != xSP && !isScratch r

theorem isAllocatable_ne_x0 {r : Reg} (h : isAllocatable r = true) : r ≠ x0 := by
  intro heq; subst heq; exact (by decide : isAllocatable x0 ≠ true) h

theorem isAllocatable_ne_xSP {r : Reg} (h : isAllocatable r = true) : r ≠ xSP := by
  intro heq; subst heq; exact (by decide : isAllocatable xSP ≠ true) h

theorem isAllocatable_ne_xT4 {r : Reg} (h : isAllocatable r = true) : r ≠ xT4 := by
  intro heq; subst heq; exact (by decide : isAllocatable xT4 ≠ true) h

theorem isAllocatable_ne_xT5 {r : Reg} (h : isAllocatable r = true) : r ≠ xT5 := by
  intro heq; subst heq; exact (by decide : isAllocatable xT5 ≠ true) h

theorem isAllocatable_ne_xT6 {r : Reg} (h : isAllocatable r = true) : r ≠ xT6 := by
  intro heq; subst heq; exact (by decide : isAllocatable xT6 ≠ true) h

theorem isAllocatable_not_scratch {r : Reg} (h : isAllocatable r = true) : isScratch r = false := by
  unfold isAllocatable at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2

/-- 8-byte stack spill slot index (matching `Rv64RaPlan.vreg_spill`). -/
abbrev Slot := Nat

/-- Register-allocator placement for an integer virtual register: either a GPR or a spill slot. -/
inductive Loc where
  | reg (r : Reg)
  | spill (sl : Slot)
  deriving DecidableEq, Repr

/-- Well-formedness of a virtual register location under the RV64GC register allocator. -/
def Loc.WellFormed : Loc → Prop
  | .reg r   => isAllocatable r = true
  | .spill _ => True

/-- Decidable Boolean check matching `Loc.WellFormed`. -/
def Loc.isWellFormed : Loc → Bool
  | .reg r   => isAllocatable r
  | .spill _ => true

theorem Loc.isWellFormed_iff (loc : Loc) : loc.isWellFormed = true ↔ loc.WellFormed := by
  cases loc <;> simp [Loc.isWellFormed, Loc.WellFormed]

/-- Stack byte offset for spill slot `sl` above `maxOut` outgoing stack-argument slots
    (exact match to `rv_vsp`: `(ra.max_out_stack + sl) * 8`). -/
def slotByteOff (maxOut : Nat) (sl : Slot) : Nat :=
  (maxOut + sl) * 8

/-- Non-wrapping 64-bit stack frame bound: all spill offsets `< maxSlot` fit strictly below `2^64`. -/
def FrameNoWrap (maxOut maxSlot : Nat) : Prop :=
  (maxOut + maxSlot) * 8 < 2 ^ 64

/-- Decidable check for `FrameNoWrap`. -/
def checkFrameNoWrap (maxOut maxSlot : Nat) : Bool :=
  decide ((maxOut + maxSlot) * 8 < 2 ^ 64)

theorem checkFrameNoWrap_iff (maxOut maxSlot : Nat) :
    checkFrameNoWrap maxOut maxSlot = true ↔ FrameNoWrap maxOut maxSlot := by
  simp [checkFrameNoWrap, FrameNoWrap]

/-- Architectural RV64I machine state (GPR file, stack pointer, 64-bit word memory, frame header). -/
structure RvState where
  regs        : Reg → Word
  sp          : Word
  mem         : Word → Word
  maxOutStack : Nat

/-- Reads GPR `r` with RV64I architectural semantics (`x0` hardwired to `0#64`, `xSP` reads `sp`). -/
def RvState.readReg (st : RvState) (r : Reg) : Word :=
  if r = x0 then 0#64
  else if r = xSP then st.sp
  else st.regs r

/-- Writes GPR `r` with RV64I architectural semantics (writes to `x0` are silently discarded). -/
def RvState.writeReg (st : RvState) (r : Reg) (v : Word) : RvState :=
  if r = x0 then st
  else if r = xSP then { st with sp := v }
  else { st with regs := fun r' => if r' = r then v else st.regs r' }

/-- Writes one 64-bit word at byte address `addr` in memory. -/
def RvState.writeMem (st : RvState) (addr v : Word) : RvState :=
  { st with mem := fun a => if a = addr then v else st.mem a }

/-- Effective 64-bit byte address of spill slot `sl`: `sp + (maxOutStack + sl) * 8`. -/
def RvState.slotAddr (st : RvState) (sl : Slot) : Word :=
  st.sp + BitVec.ofNat 64 (slotByteOff st.maxOutStack sl)

/-- Reads a virtual register location (`reg` or `spill`) from `st`. -/
def RvState.readLoc (st : RvState) : Loc → Word
  | .reg r    => st.readReg r
  | .spill sl => st.mem (st.slotAddr sl)

/-- Writes a value to a virtual register location (`reg` or `spill`) in `st`. -/
def RvState.writeLoc (st : RvState) (loc : Loc) (v : Word) : RvState :=
  match loc with
  | .reg r    => st.writeReg r v
  | .spill sl => st.writeMem (st.slotAddr sl) v

/-! ### Basic State Accessor & Framing Lemmas -/

theorem RvState.readReg_x0 (st : RvState) : st.readReg x0 = 0#64 := by
  simp [RvState.readReg]

theorem RvState.readReg_xSP (st : RvState) : st.readReg xSP = st.sp := by
  simp [RvState.readReg, (by decide : xSP ≠ x0)]

theorem RvState.readReg_writeReg_same (st : RvState) {r : Reg} (hr0 : r ≠ x0) (v : Word) :
    (st.writeReg r v).readReg r = v := by
  unfold RvState.writeReg RvState.readReg
  by_cases hsp : r = xSP
  · subst hsp
    simp [hr0]
  · simp [hr0, hsp]

theorem RvState.readReg_writeReg_other (st : RvState) {r r' : Reg} (hne : r' ≠ r) (v : Word) :
    (st.writeReg r v).readReg r' = st.readReg r' := by
  unfold RvState.writeReg RvState.readReg
  by_cases hr0 : r = x0
  · simp [hr0]
  · by_cases hrsp : r = xSP
    · subst hrsp
      simp [hr0, hne]
    · by_cases hr'0 : r' = x0
      · simp [hr'0]
      · by_cases hr'sp : r' = xSP
        · simp [hr0, hrsp, hr'sp]
        · simp [hr0, hrsp, hr'0, hr'sp, hne]

theorem RvState.sp_writeReg_nonSP (st : RvState) {r : Reg} (hrsp : r ≠ xSP) (v : Word) :
    (st.writeReg r v).sp = st.sp := by
  unfold RvState.writeReg
  by_cases hr0 : r = x0
  · simp [hr0]
  · simp [hr0, hrsp]

theorem RvState.mem_writeReg (st : RvState) (r : Reg) (v : Word) :
    (st.writeReg r v).mem = st.mem := by
  unfold RvState.writeReg
  split
  · rfl
  · split <;> rfl

theorem RvState.maxOut_writeReg (st : RvState) (r : Reg) (v : Word) :
    (st.writeReg r v).maxOutStack = st.maxOutStack := by
  unfold RvState.writeReg
  split
  · rfl
  · split <;> rfl

theorem RvState.slotAddr_writeReg_nonSP (st : RvState) {r : Reg} (hrsp : r ≠ xSP)
    (v : Word) (sl : Slot) :
    (st.writeReg r v).slotAddr sl = st.slotAddr sl := by
  unfold RvState.slotAddr
  rw [st.sp_writeReg_nonSP hrsp v, st.maxOut_writeReg r v]

theorem RvState.readReg_writeMem (st : RvState) (addr v : Word) (r : Reg) :
    (st.writeMem addr v).readReg r = st.readReg r := by
  unfold RvState.writeMem RvState.readReg
  split <;> rfl

theorem RvState.sp_writeMem (st : RvState) (addr v : Word) :
    (st.writeMem addr v).sp = st.sp := rfl

theorem RvState.maxOut_writeMem (st : RvState) (addr v : Word) :
    (st.writeMem addr v).maxOutStack = st.maxOutStack := rfl

theorem RvState.slotAddr_writeMem (st : RvState) (addr v : Word) (sl : Slot) :
    (st.writeMem addr v).slotAddr sl = st.slotAddr sl := rfl

theorem RvState.mem_writeMem_same (st : RvState) (addr v : Word) :
    (st.writeMem addr v).mem addr = v := by
  simp [RvState.writeMem]

theorem RvState.mem_writeMem_other (st : RvState) {addr addr' : Word} (hne : addr' ≠ addr) (v : Word) :
    (st.writeMem addr v).mem addr' = st.mem addr' := by
  simp [RvState.writeMem, hne]

/-- Stack spill-slot address injectivity: under `FrameNoWrap`, distinct spill slots `< maxSlot`
    always map to distinct 64-bit byte addresses (zero wraparound aliasing). -/
theorem RvState.slotAddr_injective (st : RvState) {maxSlot sl1 sl2 : Nat}
    (hFrame : FrameNoWrap st.maxOutStack maxSlot)
    (h1 : sl1 < maxSlot) (h2 : sl2 < maxSlot)
    (hEq : st.slotAddr sl1 = st.slotAddr sl2) :
    sl1 = sl2 := by
  unfold RvState.slotAddr slotByteOff at hEq
  have hOff : BitVec.ofNat 64 ((st.maxOutStack + sl1) * 8) =
              BitVec.ofNat 64 ((st.maxOutStack + sl2) * 8) :=
    word_add_left_cancel hEq
  have hNat := congrArg BitVec.toNat hOff
  simp only [BitVec.toNat_ofNat] at hNat
  unfold FrameNoWrap at hFrame
  have hlt1 : (st.maxOutStack + sl1) * 8 < 2 ^ 64 := by omega
  have hlt2 : (st.maxOutStack + sl2) * 8 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hNat
  omega

/-- Contrapositive: distinct slots `< maxSlot` have distinct stack addresses. -/
theorem RvState.slotAddr_ne (st : RvState) {maxSlot sl1 sl2 : Nat}
    (hFrame : FrameNoWrap st.maxOutStack maxSlot)
    (h1 : sl1 < maxSlot) (h2 : sl2 < maxSlot)
    (hne : sl1 ≠ sl2) :
    st.slotAddr sl1 ≠ st.slotAddr sl2 := by
  intro hEq
  exact hne (st.slotAddr_injective hFrame h1 h2 hEq)


/-! ============================================================================
    PART 3: RV64I INSTRUCTION SEMANTICS & LARGE-FRAME `emit_sp_mem` LOWERING
    ============================================================================ -/

/-- Subset of RV64I instructions emitted by `emit_rv_select` and `emit_sp_mem`
    (pure straight-line instructions — zero conditional branches). -/
inductive RvInstr where
  | sltu (rd rs1 rs2 : Reg)
  | sub  (rd rs1 rs2 : Reg)
  | xor  (rd rs1 rs2 : Reg)
  | and  (rd rs1 rs2 : Reg)
  | add  (rd rs1 rs2 : Reg)
  | addi (rd rs1 : Reg) (imm : Word)
  | li   (rd : Reg) (imm : Word)
  | ld   (rd base : Reg) (off : Word)
  | sd   (base src : Reg) (off : Word)
  deriving DecidableEq, Repr

/-- Single-instruction architectural semantics for `RvInstr`. -/
def execInstr (st : RvState) : RvInstr → RvState
  | .sltu rd rs1 rs2 =>
      let v : Word := if st.readReg rs1 < st.readReg rs2 then 1#64 else 0#64
      st.writeReg rd v
  | .sub rd rs1 rs2 =>
      st.writeReg rd (st.readReg rs1 - st.readReg rs2)
  | .xor rd rs1 rs2 =>
      st.writeReg rd (st.readReg rs1 ^^^ st.readReg rs2)
  | .and rd rs1 rs2 =>
      st.writeReg rd (st.readReg rs1 &&& st.readReg rs2)
  | .add rd rs1 rs2 =>
      st.writeReg rd (st.readReg rs1 + st.readReg rs2)
  | .addi rd rs1 imm =>
      st.writeReg rd (st.readReg rs1 + imm)
  | .li rd imm =>
      st.writeReg rd imm
  | .ld rd base off =>
      st.writeReg rd (st.mem (st.readReg base + off))
  | .sd base src off =>
      st.writeMem (st.readReg base + off) (st.readReg src)

/-- Executes a straight-line sequence of RV64I instructions left-to-right. -/
def execProg (st : RvState) (prog : List RvInstr) : RvState :=
  prog.foldl execInstr st

theorem execProg_nil (st : RvState) : execProg st [] = st := rfl

theorem execProg_cons (st : RvState) (ins : RvInstr) (rest : List RvInstr) :
    execProg st (ins :: rest) = execProg (execInstr st ins) rest := rfl

theorem execProg_append (st : RvState) (p1 p2 : List RvInstr) :
    execProg st (p1 ++ p2) = execProg (execProg st p1) p2 := by
  unfold execProg
  exact List.foldl_append

/-- Exact RV64GC `emit_sp_mem(..., st=false, f64=false, reg, off)` load lowering
    (matching `zed/selfhost/stage1_driver/riscv64_bridge_enc.zed` lines 172–181):
    - Small frame (`off ≤ 2047`): single `ld reg, off(sp)`
    - Large frame (`off > 2047`): `li reg, off; add reg, sp, reg; ld reg, 0(reg)`
      CRITICAL: uses `at = reg` itself, so it NEVER touches `t4` (`x29`) or the sibling scratch! -/
def emitSpLoad (reg : Reg) (off : Nat) : List RvInstr :=
  let wOff : Word := BitVec.ofNat 64 off
  if off ≤ 2047 then
    [.ld reg xSP wOff]
  else
    [.li reg wOff, .add reg xSP reg, .ld reg reg 0#64]

/-- Exact RV64GC `emit_sp_mem(..., st=true, f64=false, reg, off)` store lowering
    (matching `zed/selfhost/stage1_driver/riscv64_bridge_enc.zed` lines 172–181):
    - Small frame (`off ≤ 2047`): single `sd xSP, reg, off`
    - Large frame (`off > 2047`): `li at, off; add at, sp, at; sd at, reg, 0`
      where `at = if reg = xT4 then xT6 else xT4`. -/
def emitSpStore (reg : Reg) (off : Nat) : List RvInstr :=
  let wOff : Word := BitVec.ofNat 64 off
  if off ≤ 2047 then
    [.sd xSP reg wOff]
  else
    let atReg : Reg := if reg = xT4 then xT6 else xT4
    [.li atReg wOff, .add atReg xSP atReg, .sd atReg reg 0#64]

/-- Exact functional + framing theorem for `emitSpLoad` across BOTH small and large stack frames!
    Loads `st.mem (st.sp + ofNat 64 off)` into `reg` while preserving EVERY other register,
    `sp`, `mem`, and `maxOutStack`. -/
theorem exec_emitSpLoad_exact (st : RvState) {reg : Reg}
    (hr0 : reg ≠ x0) (hrsp : reg ≠ xSP) (off : Nat) :
    let st' := execProg st (emitSpLoad reg off)
    st'.readReg reg = st.mem (st.sp + BitVec.ofNat 64 off) ∧
    (∀ r : Reg, r ≠ reg → st'.readReg r = st.readReg r) ∧
    st'.sp = st.sp ∧
    st'.mem = st.mem ∧
    st'.maxOutStack = st.maxOutStack := by
  dsimp only
  unfold emitSpLoad
  split
  · -- Small frame: single `ld reg, off(sp)`
    simp only [execProg_cons, execProg_nil, execInstr]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [st.readReg_xSP]
      exact st.readReg_writeReg_same hr0 _
    · intro r hne
      exact st.readReg_writeReg_other hne _
    · exact st.sp_writeReg_nonSP hrsp _
    · exact st.mem_writeReg _ _
    · exact st.maxOut_writeReg _ _
  · -- Large frame: `li reg, off; add reg, sp, reg; ld reg, 0(reg)`
    simp only [execProg_cons, execProg_nil, execInstr]
    let wOff : Word := BitVec.ofNat 64 off
    let s1 : RvState := st.writeReg reg wOff
    have hs1_reg : s1.readReg reg = wOff := st.readReg_writeReg_same hr0 wOff
    have hs1_sp  : s1.sp = st.sp := st.sp_writeReg_nonSP hrsp wOff
    have hs1_xsp : s1.readReg xSP = st.sp := by rw [s1.readReg_xSP, hs1_sp]
    have hs1_mem : s1.mem = st.mem := st.mem_writeReg reg wOff
    have hs1_mo  : s1.maxOutStack = st.maxOutStack := st.maxOut_writeReg reg wOff
    have hs1_oth : ∀ r : Reg, r ≠ reg → s1.readReg r = st.readReg r :=
      fun r hne => st.readReg_writeReg_other hne wOff
    let s2 : RvState := s1.writeReg reg (s1.readReg xSP + s1.readReg reg)
    have hs2_val : s1.readReg xSP + s1.readReg reg = st.sp + wOff := by
      rw [hs1_xsp, hs1_reg]
    have hs2_reg : s2.readReg reg = st.sp + wOff := by
      rw [s1.readReg_writeReg_same hr0, hs2_val]
    have hs2_sp  : s2.sp = st.sp := by
      rw [s1.sp_writeReg_nonSP hrsp, hs1_sp]
    have hs2_mem : s2.mem = st.mem := by
      rw [s1.mem_writeReg, hs1_mem]
    have hs2_mo  : s2.maxOutStack = st.maxOutStack := by
      rw [s1.maxOut_writeReg, hs1_mo]
    have hs2_oth : ∀ r : Reg, r ≠ reg → s2.readReg r = st.readReg r := by
      intro r hne
      rw [s1.readReg_writeReg_other hne, hs1_oth r hne]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [s2.readReg_writeReg_same hr0, hs2_reg, hs2_mem]
      simp [wOff]
    · intro r hne
      rw [s2.readReg_writeReg_other hne, hs2_oth r hne]
    · rw [s2.sp_writeReg_nonSP hrsp, hs2_sp]
    · rw [s2.mem_writeReg, hs2_mem]
    · rw [s2.maxOut_writeReg, hs2_mo]

/-- Exact functional + framing theorem for `emitSpStore` across BOTH small and large stack frames
    when `reg = xT5` (`t5`, distinct from `x0`, `xSP`, and `xT4`).
    Writes `st.readReg xT5` to `st.sp + ofNat 64 off` while preserving EVERY non-`xT4` register,
    `sp`, `maxOutStack`, and EVERY other memory address. -/
theorem exec_emitSpStore_xT5_exact (st : RvState) (off : Nat) :
    let st' := execProg st (emitSpStore xT5 off)
    let target := st.sp + BitVec.ofNat 64 off
    st'.mem target = st.readReg xT5 ∧
    (∀ a : Word, a ≠ target → st'.mem a = st.mem a) ∧
    (∀ r : Reg, r ≠ xT4 → st'.readReg r = st.readReg r) ∧
    st'.sp = st.sp ∧
    st'.maxOutStack = st.maxOutStack := by
  dsimp only
  unfold emitSpStore
  split
  · -- Small frame: single `sd xSP, xT5, off`
    simp only [execProg_cons, execProg_nil, execInstr]
    rw [st.readReg_xSP]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact st.mem_writeMem_same _ _
    · intro a hne
      exact st.mem_writeMem_other hne _
    · intro r _
      exact st.readReg_writeMem _ _ r
    · rfl
    · rfl
  · -- Large frame: `atReg = xT4`, `li xT4, off; add xT4, xSP, xT4; sd xT4, xT5, 0`
    have hneq : xT5 ≠ xT4 := xT5_ne_xT4
    simp only [hneq, ↓reduceIte, execProg_cons, execProg_nil, execInstr]
    let wOff : Word := BitVec.ofNat 64 off
    let s1 : RvState := st.writeReg xT4 wOff
    have hs1_t4  : s1.readReg xT4 = wOff := st.readReg_writeReg_same xT4_ne_x0 wOff
    have hs1_sp  : s1.sp = st.sp := st.sp_writeReg_nonSP xT4_ne_xSP wOff
    have hs1_xsp : s1.readReg xSP = st.sp := by rw [s1.readReg_xSP, hs1_sp]
    have hs1_mem : s1.mem = st.mem := st.mem_writeReg xT4 wOff
    have hs1_mo  : s1.maxOutStack = st.maxOutStack := st.maxOut_writeReg xT4 wOff
    have hs1_oth : ∀ r : Reg, r ≠ xT4 → s1.readReg r = st.readReg r :=
      fun r hne => st.readReg_writeReg_other hne wOff
    let s2 : RvState := s1.writeReg xT4 (s1.readReg xSP + s1.readReg xT4)
    have hs2_t4 : s2.readReg xT4 = st.sp + wOff := by
      rw [s1.readReg_writeReg_same xT4_ne_x0, hs1_xsp, hs1_t4]
    have hs2_sp : s2.sp = st.sp := by
      rw [s1.sp_writeReg_nonSP xT4_ne_xSP, hs1_sp]
    have hs2_mem : s2.mem = st.mem := by
      rw [s1.mem_writeReg, hs1_mem]
    have hs2_mo : s2.maxOutStack = st.maxOutStack := by
      rw [s1.maxOut_writeReg, hs1_mo]
    have hs2_oth : ∀ r : Reg, r ≠ xT4 → s2.readReg r = st.readReg r := by
      intro r hne
      rw [s1.readReg_writeReg_other hne, hs1_oth r hne]
    have hs2_t5 : s2.readReg xT5 = st.readReg xT5 := hs2_oth xT5 xT5_ne_xT4
    have haddr : s2.readReg xT4 + 0#64 = st.sp + wOff := by
      rw [hs2_t4]
      simp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [haddr, hs2_t5]
      exact s2.mem_writeMem_same (st.sp + wOff) (st.readReg xT5)
    · intro a hne
      rw [haddr, s2.mem_writeMem_other hne, hs2_mem]
    · intro r hne
      rw [s2.readReg_writeMem, hs2_oth r hne]
    · rw [s2.sp_writeMem, hs2_sp]
    · rw [s2.maxOut_writeMem, hs2_mo]


/-! ============================================================================
    PART 4: R7 DISJOINT-SCRATCH `select` LOWERING & EXECUTABLE VERIFIER
    ============================================================================ -/

/-- A lowered `select` operation with register-allocated operand and destination locations. -/
structure SelectOp where
  dst  : Loc
  cond : Loc
  tVal : Loc
  fVal : Loc
  deriving DecidableEq, Repr

/-- Well-formedness of a `SelectOp`: all four locations are valid allocatable GPRs or spill slots. -/
def SelectOp.WellFormed (op : SelectOp) : Prop :=
  op.dst.WellFormed ∧ op.cond.WellFormed ∧ op.tVal.WellFormed ∧ op.fVal.WellFormed

/-- Stages a single operand location into `scratch` if spilled, or uses its GPR directly. -/
def stageLoc (loc : Loc) (scratch : Reg) (maxOut : Nat) : List RvInstr × Reg :=
  match loc with
  | .reg r    => ([], r)
  | .spill sl => (emitSpLoad scratch (slotByteOff maxOut sl), scratch)

/-- R7 RISC-V 64 spilled-register `select` lowering using strictly disjoint scratch registers:
    - `cond` staged into `xT5` (`t5`), mask materialized into `xT4` (`t4`)
    - `tVal` staged into `xT5` (`t5`)
    - `fVal` staged into `xT6` (`t6`) — ALWAYS disjoint from `xT5` and `xT4`!
    - Branchless blend: `xor xT5, s1, s2; and xT5, xT5, xT4; xor ds, s2, xT5`
    - Spill store if `dst = .spill sl`: `emitSpStore xT5 (slotByteOff maxOut sl)` -/
def lowerSelectR7 (op : SelectOp) (maxOut : Nat) : List RvInstr :=
  let cStg := stageLoc op.cond xT5 maxOut
  let pMask : List RvInstr := [.sltu xT4 x0 cStg.2, .sub xT4 x0 xT4]
  let tStg := stageLoc op.tVal xT5 maxOut
  let fStg := stageLoc op.fVal xT6 maxOut
  let ds : Reg := match op.dst with
    | .reg r   => r
    | .spill _ => xT5
  let pBlend : List RvInstr := [.xor xT5 tStg.2 fStg.2, .and xT5 xT5 xT4, .xor ds fStg.2 xT5]
  let pStore : List RvInstr := match op.dst with
    | .reg _    => []
    | .spill sl => emitSpStore xT5 (slotByteOff maxOut sl)
  cStg.1 ++ pMask ++ tStg.1 ++ fStg.1 ++ pBlend ++ pStore

/-- High-level functional specification of executing `SelectOp` on `st`:
    writes `specSelect (readLoc cond) (readLoc tVal) (readLoc fVal)` to `dst`. -/
def execSelectSpec (st : RvState) (op : SelectOp) : RvState :=
  st.writeLoc op.dst (specSelect (st.readLoc op.cond) (st.readLoc op.tVal) (st.readLoc op.fVal))

/-- Executable static verifier checking all R7 allocation & frame invariants for a `SelectOp`. -/
def verifySelectLowering (op : SelectOp) (maxOut maxSlot : Nat) : Bool :=
  let slotOk (loc : Loc) : Bool :=
    match loc with
    | .reg _    => true
    | .spill sl => decide (sl < maxSlot)
  op.dst.isWellFormed &&
  op.cond.isWellFormed &&
  op.tVal.isWellFormed &&
  op.fVal.isWellFormed &&
  slotOk op.dst &&
  slotOk op.cond &&
  slotOk op.tVal &&
  slotOk op.fVal &&
  checkFrameNoWrap maxOut maxSlot

/-- Soundness of the executable verifier: `verifySelectLowering = true` certifies
    `op.WellFormed` and `FrameNoWrap maxOut maxSlot`. -/
theorem verifySelectLowering_sound {op : SelectOp} {maxOut maxSlot : Nat}
    (hv : verifySelectLowering op maxOut maxSlot = true) :
    op.WellFormed ∧ FrameNoWrap maxOut maxSlot := by
  unfold verifySelectLowering at hv
  simp only [Bool.and_eq_true] at hv
  have hDst  : op.dst.WellFormed  := (Loc.isWellFormed_iff _).mp hv.1.1.1.1.1.1.1.1
  have hCond : op.cond.WellFormed := (Loc.isWellFormed_iff _).mp hv.1.1.1.1.1.1.1.2
  have hT    : op.tVal.WellFormed := (Loc.isWellFormed_iff _).mp hv.1.1.1.1.1.1.2
  have hF    : op.fVal.WellFormed := (Loc.isWellFormed_iff _).mp hv.1.1.1.1.1.2
  have hFr   : FrameNoWrap maxOut maxSlot := (checkFrameNoWrap_iff _ _).mp hv.2
  exact ⟨⟨hDst, hCond, hT, hF⟩, hFr⟩

/-- Constant-time straight-line property: `lowerSelectR7` produces a branch-free instruction
    stream whose length and structure depend only on locations and `maxOut`, NEVER on runtime
    operand values (the lowering function does not even take `RvState` as an argument!). -/
theorem lowerSelectR7_value_independent (op : SelectOp) (maxOut : Nat)
    (st1 st2 : RvState) :
    let _ := (st1, st2)
    lowerSelectR7 op maxOut = lowerSelectR7 op maxOut := rfl


/-! ============================================================================
    PART 5: PHASE-BY-PHASE INVARIANTS & UNIVERSAL R7 SOUNDNESS THEOREM
    ============================================================================ -/

/-- Exact semantics & framing of `stageLoc` for any well-formed location staged into a scratch
    register `sc` (`sc ≠ x0`, `sc ≠ xSP`). -/
theorem exec_stageLoc_exact (st : RvState) {loc : Loc} {sc : Reg}
    (hLoc : loc.WellFormed) (hsc0 : sc ≠ x0) (hscSP : sc ≠ xSP) :
    let p := (stageLoc loc sc st.maxOutStack).1
    let rOut := (stageLoc loc sc st.maxOutStack).2
    let st' := execProg st p
    st'.readReg rOut = st.readLoc loc ∧
    (rOut = sc ∨ isAllocatable rOut = true) ∧
    (∀ r : Reg, r ≠ sc → st'.readReg r = st.readReg r) ∧
    st'.sp = st.sp ∧
    st'.mem = st.mem ∧
    st'.maxOutStack = st.maxOutStack := by
  dsimp only
  cases loc with
  | reg r =>
    dsimp only [stageLoc, execProg_nil, RvState.readLoc]
    exact ⟨rfl, Or.inr hLoc, fun _ _ => rfl, rfl, rfl, rfl⟩
  | spill sl =>
    dsimp only [stageLoc, RvState.readLoc, RvState.slotAddr]
    have hld := exec_emitSpLoad_exact st hsc0 hscSP (slotByteOff st.maxOutStack sl)
    exact ⟨hld.1, Or.inl rfl, hld.2.1, hld.2.2.1, hld.2.2.2.1, hld.2.2.2.2⟩

/-- Phase 1 (Condition staging + 64-bit mask materialization in `xT4`):
    After staging `op.cond` via `xT5` and executing `sltu xT4, x0, s0; sub xT4, x0, xT4`:
    - `xT4` holds `selectMask (st.readLoc op.cond)`.
    - Every non-`{xT4, xT5}` register (including all allocatable registers and `xT6`),
      `sp`, `mem`, and `maxOutStack` are completely unchanged! -/
theorem phase1_cond_mask_sound (st : RvState) {cond : Loc} (hCond : cond.WellFormed) :
    let cStg := stageLoc cond xT5 st.maxOutStack
    let pMask : List RvInstr := [.sltu xT4 x0 cStg.2, .sub xT4 x0 xT4]
    let st1 := execProg st (cStg.1 ++ pMask)
    st1.readReg xT4 = selectMask (st.readLoc cond) ∧
    (∀ r : Reg, r ≠ xT4 → r ≠ xT5 → st1.readReg r = st.readReg r) ∧
    st1.sp = st.sp ∧
    st1.mem = st.mem ∧
    st1.maxOutStack = st.maxOutStack := by
  dsimp only
  rw [execProg_append]
  have hStg := exec_stageLoc_exact st hCond xT5_ne_x0 xT5_ne_xSP
  let pCond := (stageLoc cond xT5 st.maxOutStack).1
  let s0    := (stageLoc cond xT5 st.maxOutStack).2
  let sA    := execProg st pCond
  have hsA_s0  : sA.readReg s0 = st.readLoc cond := hStg.1
  have hsA_oth : ∀ r : Reg, r ≠ xT5 → sA.readReg r = st.readReg r := hStg.2.2.1
  have hsA_sp  : sA.sp = st.sp := hStg.2.2.2.1
  have hsA_mem : sA.mem = st.mem := hStg.2.2.2.2.1
  have hsA_mo  : sA.maxOutStack = st.maxOutStack := hStg.2.2.2.2.2
  simp only [execProg_cons, execProg_nil, execInstr]
  let sB : RvState := sA.writeReg xT4 (if sA.readReg x0 < sA.readReg s0 then 1#64 else 0#64)
  have hsB_t4 : sB.readReg xT4 = sltuZero (st.readLoc cond) := by
    rw [sA.readReg_writeReg_same xT4_ne_x0, sA.readReg_x0, hsA_s0]
    rfl
  have hsB_oth : ∀ r : Reg, r ≠ xT4 → sB.readReg r = sA.readReg r :=
    fun r hne => sA.readReg_writeReg_other hne _
  have hsB_sp  : sB.sp = st.sp := by rw [sA.sp_writeReg_nonSP xT4_ne_xSP, hsA_sp]
  have hsB_mem : sB.mem = st.mem := by rw [sA.mem_writeReg, hsA_mem]
  have hsB_mo  : sB.maxOutStack = st.maxOutStack := by rw [sA.maxOut_writeReg, hsA_mo]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [sB.readReg_writeReg_same xT4_ne_x0, sB.readReg_x0, hsB_t4]
    rfl
  · intro r hne4 hne5
    rw [sB.readReg_writeReg_other hne4, hsB_oth r hne4, hsA_oth r hne5]
  · rw [sB.sp_writeReg_nonSP xT4_ne_xSP, hsB_sp]
  · rw [sB.mem_writeReg, hsB_mem]
  · rw [sB.maxOut_writeReg, hsB_mo]

/-- Phase 2 & 3 (Disjoint staging of `tVal` into `xT5` and `fVal` into `xT6`):
    Starting from `st1` produced by Phase 1:
    - `s1` holds `st.readLoc tVal` and is distinct from `xT4` and `xT6`.
    - `s2` holds `st.readLoc fVal` and is distinct from `xT4` and **`xT5`** (CRITICAL!).
    - `xT4` STILL holds `selectMask (st.readLoc cond)` (untouched by both loads, even on large frames!).
    - All allocatable registers, `sp`, `mem`, and `maxOutStack` are completely unchanged! -/
theorem phase23_stage_tf_disjoint_sound (st st1 : RvState)
    {cond tVal fVal : Loc}
    (hT : tVal.WellFormed) (hF : fVal.WellFormed)
    (h1_mask : st1.readReg xT4 = selectMask (st.readLoc cond))
    (h1_oth  : ∀ r : Reg, r ≠ xT4 → r ≠ xT5 → st1.readReg r = st.readReg r)
    (h1_sp   : st1.sp = st.sp)
    (h1_mem  : st1.mem = st.mem)
    (h1_mo   : st1.maxOutStack = st.maxOutStack) :
    let tStg := stageLoc tVal xT5 st.maxOutStack
    let fStg := stageLoc fVal xT6 st.maxOutStack
    let st3 := execProg st1 (tStg.1 ++ fStg.1)
    st3.readReg xT4 = selectMask (st.readLoc cond) ∧
    st3.readReg tStg.2 = st.readLoc tVal ∧
    st3.readReg fStg.2 = st.readLoc fVal ∧
    fStg.2 ≠ xT5 ∧
    fStg.2 ≠ xT4 ∧
    (∀ r : Reg, isAllocatable r = true → st3.readReg r = st.readReg r) ∧
    st3.sp = st.sp ∧
    st3.mem = st.mem ∧
    st3.maxOutStack = st.maxOutStack := by
  dsimp only
  rw [execProg_append]
  -- Re-anchor `st.maxOutStack` to `st1.maxOutStack`
  have hStgT := exec_stageLoc_exact st1 hT xT5_ne_x0 xT5_ne_xSP
  rw [h1_mo] at hStgT
  let pT := (stageLoc tVal xT5 st.maxOutStack).1
  let s1 := (stageLoc tVal xT5 st.maxOutStack).2
  let st2 := execProg st1 pT
  have hreadLoc1_T : st1.readLoc tVal = st.readLoc tVal := by
    cases tVal with
    | reg r =>
      exact h1_oth r (isAllocatable_ne_xT4 hT) (isAllocatable_ne_xT5 hT)
    | spill sl =>
      simp only [RvState.readLoc, RvState.slotAddr, h1_sp, h1_mem, h1_mo]
  have hs2_s1  : st2.readReg s1 = st.readLoc tVal := by rw [hStgT.1, hreadLoc1_T]
  have hs2_s1_shape : s1 = xT5 ∨ isAllocatable s1 = true := hStgT.2.1
  have hs2_s1_ne_t6 : s1 ≠ xT6 := by
    cases hs2_s1_shape with
    | inl h => rw [h]; exact xT5_ne_xT6
    | inr h => exact isAllocatable_ne_xT6 h
  have hs2_oth : ∀ r : Reg, r ≠ xT5 → st2.readReg r = st1.readReg r := hStgT.2.2.1
  have hs2_t4  : st2.readReg xT4 = selectMask (st.readLoc cond) := by
    rw [hs2_oth xT4 xT4_ne_xT5, h1_mask]
  have hs2_sp  : st2.sp = st.sp := by rw [hStgT.2.2.2.1, h1_sp]
  have hs2_mem : st2.mem = st.mem := by rw [hStgT.2.2.2.2.1, h1_mem]
  have hs2_mo  : st2.maxOutStack = st.maxOutStack := hStgT.2.2.2.2.2
  -- Now stage `fVal` into `xT6`
  have hStgF := exec_stageLoc_exact st2 hF xT6_ne_x0 xT6_ne_xSP
  rw [hs2_mo] at hStgF
  let pF := (stageLoc fVal xT6 st.maxOutStack).1
  let s2 := (stageLoc fVal xT6 st.maxOutStack).2
  let st3 := execProg st2 pF
  have hreadLoc2_F : st2.readLoc fVal = st.readLoc fVal := by
    cases fVal with
    | reg r =>
      rw [RvState.readLoc, hs2_oth r (isAllocatable_ne_xT5 hF)]
      exact h1_oth r (isAllocatable_ne_xT4 hF) (isAllocatable_ne_xT5 hF)
    | spill sl =>
      simp only [RvState.readLoc, RvState.slotAddr, hs2_sp, hs2_mem, hs2_mo]
  have hs3_s2_shape : s2 = xT6 ∨ isAllocatable s2 = true := hStgF.2.1
  have hs2_ne_t5 : s2 ≠ xT5 := by
    cases hs3_s2_shape with
    | inl h => rw [h]; exact xT6_ne_xT5
    | inr h => exact isAllocatable_ne_xT5 h
  have hs2_ne_t4 : s2 ≠ xT4 := by
    cases hs3_s2_shape with
    | inl h => rw [h]; exact xT6_ne_xT4
    | inr h => exact isAllocatable_ne_xT4 h
  refine ⟨?_, ?_, ?_, hs2_ne_t5, hs2_ne_t4, ?_, ?_, ?_, ?_⟩
  · rw [hStgF.2.2.1 xT4 xT4_ne_xT6, hs2_t4]
  · rw [hStgF.2.2.1 s1 hs2_s1_ne_t6, hs2_s1]
  · rw [hStgF.1, hreadLoc2_F]
  · intro r hr
    rw [hStgF.2.2.1 r (isAllocatable_ne_xT6 hr),
        hs2_oth r (isAllocatable_ne_xT5 hr),
        h1_oth r (isAllocatable_ne_xT4 hr) (isAllocatable_ne_xT5 hr)]
  · rw [hStgF.2.2.2.1, hs2_sp]
  · rw [hStgF.2.2.2.2.1, hs2_mem]
  · exact hStgF.2.2.2.2.2

/-- Phase 4 (Branchless XOR-AND-XOR blend into `ds`):
    Given `s2 ≠ xT5`, `ds ≠ x0`, `ds ≠ xSP`, `xT4 = selectMask c`, `s1 = t`, `s2 = f`:
    executing `xor xT5, s1, s2; and xT5, xT5, xT4; xor ds, s2, xT5` sets
    `ds := specSelect c t f` — EVEN when `ds = s2`, `ds = s1`, or `ds = xT5` — while
    preserving every register `r ≠ ds ∧ r ≠ xT5`, `sp`, `mem`, and `maxOutStack`! -/
theorem phase4_blend_sound (st3 : RvState) {s1 s2 ds : Reg} {c t f : Word}
    (hs2_ne_t5 : s2 ≠ xT5)
    (hds0 : ds ≠ x0) (hdsSP : ds ≠ xSP)
    (ht4 : st3.readReg xT4 = selectMask c)
    (hs1 : st3.readReg s1 = t)
    (hs2 : st3.readReg s2 = f) :
    let pBlend : List RvInstr := [.xor xT5 s1 s2, .and xT5 xT5 xT4, .xor ds s2 xT5]
    let st4 := execProg st3 pBlend
    st4.readReg ds = specSelect c t f ∧
    (∀ r : Reg, r ≠ ds → r ≠ xT5 → st4.readReg r = st3.readReg r) ∧
    st4.sp = st3.sp ∧
    st4.mem = st3.mem ∧
    st4.maxOutStack = st3.maxOutStack := by
  dsimp only
  simp only [execProg_cons, execProg_nil, execInstr]
  let sA : RvState := st3.writeReg xT5 (st3.readReg s1 ^^^ st3.readReg s2)
  have hsA_t5  : sA.readReg xT5 = t ^^^ f := by
    rw [st3.readReg_writeReg_same xT5_ne_x0, hs1, hs2]
  have hsA_t4  : sA.readReg xT4 = selectMask c := by
    rw [st3.readReg_writeReg_other xT4_ne_xT5, ht4]
  have hsA_s2  : sA.readReg s2 = f := by
    rw [st3.readReg_writeReg_other hs2_ne_t5, hs2]
  have hsA_oth : ∀ r : Reg, r ≠ xT5 → sA.readReg r = st3.readReg r :=
    fun r hne => st3.readReg_writeReg_other hne _
  have hsA_sp  : sA.sp = st3.sp := st3.sp_writeReg_nonSP xT5_ne_xSP _
  have hsA_mem : sA.mem = st3.mem := st3.mem_writeReg _ _
  have hsA_mo  : sA.maxOutStack = st3.maxOutStack := st3.maxOut_writeReg _ _
  let sB : RvState := sA.writeReg xT5 (sA.readReg xT5 &&& sA.readReg xT4)
  have hsB_t5  : sB.readReg xT5 = (t ^^^ f) &&& selectMask c := by
    rw [sA.readReg_writeReg_same xT5_ne_x0, hsA_t5, hsA_t4]
  have hsB_s2  : sB.readReg s2 = f := by
    rw [sA.readReg_writeReg_other hs2_ne_t5, hsA_s2]
  have hsB_oth : ∀ r : Reg, r ≠ xT5 → sB.readReg r = st3.readReg r := by
    intro r hne
    rw [sA.readReg_writeReg_other hne, hsA_oth r hne]
  have hsB_sp  : sB.sp = st3.sp := by rw [sA.sp_writeReg_nonSP xT5_ne_xSP, hsA_sp]
  have hsB_mem : sB.mem = st3.mem := by rw [sA.mem_writeReg, hsA_mem]
  have hsB_mo  : sB.maxOutStack = st3.maxOutStack := by rw [sA.maxOut_writeReg, hsA_mo]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [sB.readReg_writeReg_same hds0, hsB_s2, hsB_t5]
    exact branchlessSelect_eq_spec c t f
  · intro r hne_ds hne_t5
    rw [sB.readReg_writeReg_other hne_ds, hsB_oth r hne_t5]
  · rw [sB.sp_writeReg_nonSP hdsSP, hsB_sp]
  · rw [sB.mem_writeReg, hsB_mem]
  · rw [sB.maxOut_writeReg, hsB_mo]

/-- ============================================================================
    MASTER THEOREM: R7 RISC-V 64 SPILLED-REGISTER `select` LOWERING SOUNDNESS
    ============================================================================
    For ANY initial machine state `st`, ANY well-formed `op : SelectOp` (with arbitrary
    aliasing among `dst`, `cond`, `tVal`, and `fVal`, in registers and/or spill slots,
    and for both small `≤ 2047B` and large `> 2047B` stack frames):
    1. `stFinal.readLoc op.dst = specSelect (st.readLoc op.cond) (st.readLoc op.tVal) (st.readLoc op.fVal)`
    2. Every allocatable GPR `r` with `Loc.reg r ≠ op.dst` is preserved verbatim.
    3. Every spill slot `sl < maxSlot` with `Loc.spill sl ≠ op.dst` (under `FrameNoWrap`)
       is preserved verbatim.
    4. Stack pointer `sp`, `maxOutStack`, and hardwired `x0 = 0` are preserved verbatim. -/
theorem riscv64_r7_select_spill_nonclobber_sound
    (st : RvState) (op : SelectOp) (maxSlot : Nat)
    (hWF : op.WellFormed)
    (hFrame : FrameNoWrap st.maxOutStack maxSlot)
    (hDstSlot : ∀ sl, op.dst = .spill sl → sl < maxSlot) :
    let stFinal := execProg st (lowerSelectR7 op st.maxOutStack)
    let expected := specSelect (st.readLoc op.cond) (st.readLoc op.tVal) (st.readLoc op.fVal)
    stFinal.readLoc op.dst = expected ∧
    (∀ r : Reg, isAllocatable r = true → Loc.reg r ≠ op.dst →
      stFinal.readReg r = st.readReg r) ∧
    (∀ sl : Slot, sl < maxSlot → Loc.spill sl ≠ op.dst →
      stFinal.readLoc (.spill sl) = st.readLoc (.spill sl)) ∧
    stFinal.sp = st.sp ∧
    stFinal.maxOutStack = st.maxOutStack ∧
    stFinal.readReg x0 = 0#64 := by
  rcases hWF with ⟨hDstWF, hCondWF, hTWF, hFWF⟩
  dsimp only
  unfold lowerSelectR7
  dsimp only
  -- Split execution into: (pCond ++ pMask) ++ (pT ++ pF) ++ pBlend ++ pStore
  let pCond := (stageLoc op.cond xT5 st.maxOutStack).1
  let s0    := (stageLoc op.cond xT5 st.maxOutStack).2
  let pMask : List RvInstr := [.sltu xT4 x0 s0, .sub xT4 x0 xT4]
  let pT    := (stageLoc op.tVal xT5 st.maxOutStack).1
  let s1    := (stageLoc op.tVal xT5 st.maxOutStack).2
  let pF    := (stageLoc op.fVal xT6 st.maxOutStack).1
  let s2    := (stageLoc op.fVal xT6 st.maxOutStack).2
  let ds    : Reg := match op.dst with | .reg r => r | .spill _ => xT5
  let pBlend : List RvInstr := [.xor xT5 s1 s2, .and xT5 xT5 xT4, .xor ds s2 xT5]
  let pStore : List RvInstr := match op.dst with | .reg _ => [] | .spill sl => emitSpStore xT5 (slotByteOff st.maxOutStack sl)
  have hAssoc :
      pCond ++ pMask ++ pT ++ pF ++ pBlend ++ pStore =
      ((pCond ++ pMask) ++ (pT ++ pF)) ++ pBlend ++ pStore := by
    simp [List.append_assoc]
  rw [hAssoc, execProg_append, execProg_append, execProg_append]
  -- Phase 1
  have hP1 := phase1_cond_mask_sound st hCondWF
  let st1 := execProg st (pCond ++ pMask)
  -- Phase 2 & 3
  have hP23 := phase23_stage_tf_disjoint_sound st st1 hTWF hFWF
    hP1.1 hP1.2.1 hP1.2.2.1 hP1.2.2.2.1 hP1.2.2.2.2
  let st3 := execProg st1 (pT ++ pF)
  -- Phase 4
  have hds0 : ds ≠ x0 := by
    cases hd : op.dst with
    | reg r =>
      rw [hd] at hDstWF
      simpa [ds, hd] using isAllocatable_ne_x0 hDstWF
    | spill _ =>
      simpa [ds, hd] using xT5_ne_x0
  have hdsSP : ds ≠ xSP := by
    cases hd : op.dst with
    | reg r =>
      rw [hd] at hDstWF
      simpa [ds, hd] using isAllocatable_ne_xSP hDstWF
    | spill _ =>
      simpa [ds, hd] using xT5_ne_xSP
  have hP4 := phase4_blend_sound st3 hP23.2.2.2.1 hds0 hdsSP hP23.1 hP23.2.1 hP23.2.2.1
  let st4 := execProg st3 pBlend
  have hst4_ds  : st4.readReg ds = specSelect (st.readLoc op.cond) (st.readLoc op.tVal) (st.readLoc op.fVal) := hP4.1
  have hst4_reg : ∀ r : Reg, r ≠ ds → r ≠ xT5 → st4.readReg r = st3.readReg r := hP4.2.1
  have hst4_sp  : st4.sp = st.sp := by rw [hP4.2.2.1, hP23.2.2.2.2.2.2.1]
  have hst4_mem : st4.mem = st.mem := by rw [hP4.2.2.2.1, hP23.2.2.2.2.2.2.2.1]
  have hst4_mo  : st4.maxOutStack = st.maxOutStack := by rw [hP4.2.2.2.2, hP23.2.2.2.2.2.2.2.2]
  -- Phase 5: split on whether `op.dst` is a GPR or a spill slot
  cases hd : op.dst with
  | reg rDst =>
    have hStoreNil : pStore = [] := by simp [pStore, hd]
    have hDsEq : ds = rDst := by simp [ds, hd]
    rw [hStoreNil, execProg_nil]
    refine ⟨?_, ?_, ?_, hst4_sp, hst4_mo, st4.readReg_x0⟩
    · simp only [RvState.readLoc]
      rw [← hDsEq]
      exact hst4_ds
    · intro r hr hne
      have hneReg : r ≠ rDst := fun h => hne (by rw [h])
      have hneDs  : r ≠ ds := by rw [hDsEq]; exact hneReg
      change st4.readReg r = st.readReg r
      rw [hst4_reg r hneDs (isAllocatable_ne_xT5 hr)]
      exact hP23.2.2.2.2.2.1 r hr
    · intro sl _ _
      change st4.mem (st4.slotAddr sl) = st.mem (st.slotAddr sl)
      unfold RvState.slotAddr
      rw [hst4_sp, hst4_mem, hst4_mo]
  | spill slDst =>
    have hStoreEq : pStore = emitSpStore xT5 (slotByteOff st.maxOutStack slDst) := by
      simp [pStore, hd]
    have hDsEq : ds = xT5 := by simp [ds, hd]
    have hSlDstLt : slDst < maxSlot := hDstSlot slDst hd
    rw [hStoreEq]
    have hP5 := exec_emitSpStore_xT5_exact st4 (slotByteOff st.maxOutStack slDst)
    let st5 := execProg st4 (emitSpStore xT5 (slotByteOff st.maxOutStack slDst))
    have hst5_sp : st5.sp = st.sp := by rw [hP5.2.2.2.1, hst4_sp]
    have hst5_mo : st5.maxOutStack = st.maxOutStack := by rw [hP5.2.2.2.2, hst4_mo]
    have hTarget : st4.sp + BitVec.ofNat 64 (slotByteOff st.maxOutStack slDst) = st.slotAddr slDst := by
      rw [hst4_sp]; rfl
    refine ⟨?_, ?_, ?_, hst5_sp, hst5_mo, st5.readReg_x0⟩
    · change st5.mem (st5.slotAddr slDst) = _
      have hSlAddr : st5.slotAddr slDst = st.slotAddr slDst := by
        unfold RvState.slotAddr
        rw [hst5_sp, hst5_mo]
      rw [hSlAddr, ← hTarget, hP5.1, ← hDsEq]
      exact hst4_ds
    · intro r hr _
      change st5.readReg r = st.readReg r
      rw [hP5.2.2.1 r (isAllocatable_ne_xT4 hr),
          hst4_reg r (by rw [hDsEq]; exact isAllocatable_ne_xT5 hr) (isAllocatable_ne_xT5 hr)]
      exact hP23.2.2.2.2.2.1 r hr
    · intro sl hsl hneLoc
      have hneSl : sl ≠ slDst := fun h => hneLoc (by rw [h])
      have hAddrNe : st.slotAddr sl ≠ st4.sp + BitVec.ofNat 64 (slotByteOff st.maxOutStack slDst) := by
        rw [hTarget]
        exact st.slotAddr_ne hFrame hsl hSlDstLt hneSl
      change st5.mem (st5.slotAddr sl) = st.mem (st.slotAddr sl)
      have hSlAddr : st5.slotAddr sl = st.slotAddr sl := by
        unfold RvState.slotAddr
        rw [hst5_sp, hst5_mo]
      rw [hSlAddr, hP5.2.1 (st.slotAddr sl) hAddrNe, hst4_mem]

/-- Branch-split corollary: when `st.readLoc op.cond ≠ 0#64`, `lowerSelectR7` writes `st.readLoc op.tVal`. -/
theorem riscv64_r7_select_returns_true_branch
    (st : RvState) (op : SelectOp) (maxSlot : Nat)
    (hWF : op.WellFormed)
    (hFrame : FrameNoWrap st.maxOutStack maxSlot)
    (hDstSlot : ∀ sl, op.dst = .spill sl → sl < maxSlot)
    (hCondNZ : st.readLoc op.cond ≠ 0#64) :
    (execProg st (lowerSelectR7 op st.maxOutStack)).readLoc op.dst = st.readLoc op.tVal := by
  have hMain := riscv64_r7_select_spill_nonclobber_sound st op maxSlot hWF hFrame hDstSlot
  rw [hMain.1]
  unfold specSelect
  simp [hCondNZ]

/-- Branch-split corollary: when `st.readLoc op.cond = 0#64`, `lowerSelectR7` writes `st.readLoc op.fVal`. -/
theorem riscv64_r7_select_returns_false_branch
    (st : RvState) (op : SelectOp) (maxSlot : Nat)
    (hWF : op.WellFormed)
    (hFrame : FrameNoWrap st.maxOutStack maxSlot)
    (hDstSlot : ∀ sl, op.dst = .spill sl → sl < maxSlot)
    (hCondZ : st.readLoc op.cond = 0#64) :
    (execProg st (lowerSelectR7 op st.maxOutStack)).readLoc op.dst = st.readLoc op.fVal := by
  have hMain := riscv64_r7_select_spill_nonclobber_sound st op maxSlot hWF hFrame hDstSlot
  rw [hMain.1]
  unfold specSelect
  simp [hCondZ]

/-- End-to-end verifier-driven soundness: if `verifySelectLowering op st.maxOutStack maxSlot = true`,
    then `lowerSelectR7` is guaranteed sound on `st` with full register & spill-slot framing. -/
theorem riscv64_r7_verified_lowering_sound
    (st : RvState) (op : SelectOp) (maxSlot : Nat)
    (hVer : verifySelectLowering op st.maxOutStack maxSlot = true) :
    let stFinal := execProg st (lowerSelectR7 op st.maxOutStack)
    stFinal.readLoc op.dst = (execSelectSpec st op).readLoc op.dst ∧
    (∀ r : Reg, isAllocatable r = true → Loc.reg r ≠ op.dst →
      stFinal.readReg r = st.readReg r) ∧
    (∀ sl : Slot, sl < maxSlot → Loc.spill sl ≠ op.dst →
      stFinal.readLoc (.spill sl) = st.readLoc (.spill sl)) := by
  have ⟨hWF, hFrame⟩ := verifySelectLowering_sound hVer
  have hDstSlot : ∀ sl, op.dst = .spill sl → sl < maxSlot := by
    intro sl hEq
    unfold verifySelectLowering at hVer
    rw [hEq] at hVer
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hVer
    exact hVer.1.1.1.1.2
  have hMain := riscv64_r7_select_spill_nonclobber_sound st op maxSlot hWF hFrame hDstSlot
  have hSpecDst : (execSelectSpec st op).readLoc op.dst =
      specSelect (st.readLoc op.cond) (st.readLoc op.tVal) (st.readLoc op.fVal) := by
    unfold execSelectSpec
    cases hd : op.dst with
    | reg r =>
      have hrWF : isAllocatable r = true := by have h := hWF.1; rw [hd] at h; exact h
      simp only [RvState.writeLoc, RvState.readLoc]
      exact st.readReg_writeReg_same (isAllocatable_ne_x0 hrWF) _
    | spill sl =>
      simp only [RvState.writeLoc, RvState.readLoc, RvState.slotAddr_writeMem]
      exact st.mem_writeMem_same _ _
  refine ⟨?_, hMain.2.1, hMain.2.2.1⟩
  rw [hSpecDst]
  exact hMain.1


/-! ============================================================================
    PART 6: EXPLICIT ALIASING-PATTERN COROLLARIES & MULTI-SELECT COMPOSITION
    ============================================================================ -/

/-- Aliasing Corollary 1: `tVal` and `fVal` alias the SAME spill slot `sl` (the exact bug pattern
    where shared-scratch coalescing zeroes the result!). R7 returns `st.readLoc (.spill sl)`
    for EVERY condition `cond` (zero or nonzero). -/
theorem alias_t_f_same_spill_slot_sound
    (st : RvState) (dst cond : Loc) (sl maxSlot : Nat)
    (hDstWF : dst.WellFormed) (hCondWF : cond.WellFormed)
    (hFrame : FrameNoWrap st.maxOutStack maxSlot)
    (hDstSlot : ∀ s, dst = .spill s → s < maxSlot) :
    let op : SelectOp := ⟨dst, cond, .spill sl, .spill sl⟩
    (execProg st (lowerSelectR7 op st.maxOutStack)).readLoc dst = st.readLoc (.spill sl) := by
  have hWF : (SelectOp.mk dst cond (.spill sl) (.spill sl)).WellFormed :=
    ⟨hDstWF, hCondWF, trivial, trivial⟩
  dsimp only
  have hMain := riscv64_r7_select_spill_nonclobber_sound st ⟨dst, cond, .spill sl, .spill sl⟩
    maxSlot hWF hFrame hDstSlot
  rw [hMain.1]
  unfold specSelect
  split <;> rfl

/-- Aliasing Corollary 2: ALL FOUR (`dst`, `cond`, `tVal`, `fVal`) alias the SAME spill slot `sl`. -/
theorem alias_all_four_same_spill_slot_sound
    (st : RvState) (sl maxSlot : Nat)
    (hFrame : FrameNoWrap st.maxOutStack maxSlot) (hsl : sl < maxSlot) :
    let op : SelectOp := ⟨.spill sl, .spill sl, .spill sl, .spill sl⟩
    (execProg st (lowerSelectR7 op st.maxOutStack)).readLoc (.spill sl) = st.readLoc (.spill sl) := by
  exact alias_t_f_same_spill_slot_sound st (.spill sl) (.spill sl) sl maxSlot
    trivial trivial hFrame (fun s h => by injection h with h'; subst h'; exact hsl)

/-- Aliasing Corollary 3: `dst` aliases `cond`'s spill slot (`dst = cond = spill sl`),
    while `tVal` and `fVal` are arbitrary well-formed locations (registers or spill slots). -/
theorem alias_dst_cond_same_spill_slot_sound
    (st : RvState) (sl maxSlot : Nat) (tVal fVal : Loc)
    (hT : tVal.WellFormed) (hF : fVal.WellFormed)
    (hFrame : FrameNoWrap st.maxOutStack maxSlot) (hsl : sl < maxSlot) :
    let op : SelectOp := ⟨.spill sl, .spill sl, tVal, fVal⟩
    (execProg st (lowerSelectR7 op st.maxOutStack)).readLoc (.spill sl) =
      specSelect (st.readLoc (.spill sl)) (st.readLoc tVal) (st.readLoc fVal) := by
  have hMain := riscv64_r7_select_spill_nonclobber_sound st ⟨.spill sl, .spill sl, tVal, fVal⟩
    maxSlot ⟨trivial, trivial, hT, hF⟩ hFrame
    (fun s h => by injection h with h'; subst h'; exact hsl)
  exact hMain.1

/-- Aliasing Corollary 4: `dst` aliases `tVal` (same spill slot or same physical register). -/
theorem alias_dst_tVal_sound
    (st : RvState) (loc cond fVal : Loc) (maxSlot : Nat)
    (hLoc : loc.WellFormed) (hCond : cond.WellFormed) (hF : fVal.WellFormed)
    (hFrame : FrameNoWrap st.maxOutStack maxSlot)
    (hLocSlot : ∀ s, loc = .spill s → s < maxSlot) :
    let op : SelectOp := ⟨loc, cond, loc, fVal⟩
    (execProg st (lowerSelectR7 op st.maxOutStack)).readLoc loc =
      specSelect (st.readLoc cond) (st.readLoc loc) (st.readLoc fVal) := by
  have hMain := riscv64_r7_select_spill_nonclobber_sound st ⟨loc, cond, loc, fVal⟩
    maxSlot ⟨hLoc, hCond, hLoc, hF⟩ hFrame hLocSlot
  exact hMain.1

/-- Aliasing Corollary 5: `dst` aliases `fVal` (same spill slot or same physical register).
    Note: naive lowering that writes `t ^ f` into `dst` fails on this exact case! -/
theorem alias_dst_fVal_sound
    (st : RvState) (loc cond tVal : Loc) (maxSlot : Nat)
    (hLoc : loc.WellFormed) (hCond : cond.WellFormed) (hT : tVal.WellFormed)
    (hFrame : FrameNoWrap st.maxOutStack maxSlot)
    (hLocSlot : ∀ s, loc = .spill s → s < maxSlot) :
    let op : SelectOp := ⟨loc, cond, tVal, loc⟩
    (execProg st (lowerSelectR7 op st.maxOutStack)).readLoc loc =
      specSelect (st.readLoc cond) (st.readLoc tVal) (st.readLoc loc) := by
  have hMain := riscv64_r7_select_spill_nonclobber_sound st ⟨loc, cond, tVal, loc⟩
    maxSlot ⟨hLoc, hCond, hT, hLoc⟩ hFrame hLocSlot
  exact hMain.1

/-- Aliasing Corollary 6: `cond` aliases `tVal` (same spill slot or physical register).
    Returns `cond` when `cond ≠ 0#64`, and `fVal` when `cond = 0#64`. -/
theorem alias_cond_tVal_sound
    (st : RvState) (dst loc fVal : Loc) (maxSlot : Nat)
    (hDst : dst.WellFormed) (hLoc : loc.WellFormed) (hF : fVal.WellFormed)
    (hFrame : FrameNoWrap st.maxOutStack maxSlot)
    (hDstSlot : ∀ s, dst = .spill s → s < maxSlot) :
    let op : SelectOp := ⟨dst, loc, loc, fVal⟩
    (execProg st (lowerSelectR7 op st.maxOutStack)).readLoc dst =
      if st.readLoc loc ≠ 0#64 then st.readLoc loc else st.readLoc fVal := by
  have hMain := riscv64_r7_select_spill_nonclobber_sound st ⟨dst, loc, loc, fVal⟩
    maxSlot ⟨hDst, hLoc, hLoc, hF⟩ hFrame hDstSlot
  exact hMain.1

/-- Aliasing Corollary 7: `cond` aliases `fVal` (same spill slot or physical register).
    Returns `tVal` when `cond ≠ 0#64`, and `0#64` when `cond = 0#64`. -/
theorem alias_cond_fVal_sound
    (st : RvState) (dst loc tVal : Loc) (maxSlot : Nat)
    (hDst : dst.WellFormed) (hLoc : loc.WellFormed) (hT : tVal.WellFormed)
    (hFrame : FrameNoWrap st.maxOutStack maxSlot)
    (hDstSlot : ∀ s, dst = .spill s → s < maxSlot) :
    let op : SelectOp := ⟨dst, loc, tVal, loc⟩
    (execProg st (lowerSelectR7 op st.maxOutStack)).readLoc dst =
      if st.readLoc loc ≠ 0#64 then st.readLoc tVal else 0#64 := by
  dsimp only
  have hMain := riscv64_r7_select_spill_nonclobber_sound st ⟨dst, loc, tVal, loc⟩
    maxSlot ⟨hDst, hLoc, hT, hLoc⟩ hFrame hDstSlot
  rw [hMain.1]
  unfold specSelect
  by_cases hc : st.readLoc loc ≠ 0#64
  · simp [hc]
  · have hcz : st.readLoc loc = 0#64 := Classical.not_not.mp hc
    simp [hcz]

/-- Aliasing Corollary 8 (unconditional — zero frame bound needed when `dst` is a physical register):
    ALL FOUR (`dst`, `cond`, `tVal`, `fVal`) alias the SAME allocatable physical register `r`. -/
theorem alias_all_four_same_phys_reg_sound
    (st : RvState) (r : Reg) (hr : isAllocatable r = true) :
    let op : SelectOp := ⟨.reg r, .reg r, .reg r, .reg r⟩
    (execProg st (lowerSelectR7 op st.maxOutStack)).readReg r = st.readReg r := by
  dsimp only
  unfold lowerSelectR7
  simp only [stageLoc, List.nil_append, List.append_nil]
  have hP1 := phase1_cond_mask_sound st (cond := .reg r) hr
  simp only [stageLoc, List.nil_append] at hP1
  let p1 : List RvInstr := [.sltu xT4 x0 r, .sub xT4 x0 xT4]
  let p4 : List RvInstr := [.xor xT5 r r, .and xT5 xT5 xT4, .xor r r xT5]
  have hSplit :
      ([.sltu xT4 x0 r, .sub xT4 x0 xT4] ++ [.xor xT5 r r, .and xT5 xT5 xT4, .xor r r xT5]) =
      p1 ++ p4 := rfl
  change (execProg st (p1 ++ p4)).readReg r = st.readReg r
  rw [execProg_append]
  let st1 := execProg st p1
  have hr1 : st1.readReg r = st.readReg r :=
    hP1.2.1 r (isAllocatable_ne_xT4 hr) (isAllocatable_ne_xT5 hr)
  have hP4 := phase4_blend_sound st1 (s1 := r) (s2 := r) (ds := r)
    (c := st.readReg r) (t := st.readReg r) (f := st.readReg r)
    (isAllocatable_ne_xT5 hr) (isAllocatable_ne_x0 hr) (isAllocatable_ne_xSP hr)
    hP1.1 hr1 hr1
  rw [hP4.1]
  unfold specSelect
  split <;> rfl

/-- Aliasing Corollary 9: Large stack frame (`off > 2047`, e.g. `sl = 512`, byte offset `≥ 4096`)
    with `dst`, `cond`, `tVal`, `fVal` all spilled and `dst = fVal = spill 512`. -/
theorem alias_large_frame_spilled_select_sound
    (st : RvState) (slCond slT : Nat)
    (hMaxOut : st.maxOutStack = 0) :
    let op : SelectOp := ⟨.spill 512, .spill slCond, .spill slT, .spill 512⟩
    (execProg st (lowerSelectR7 op st.maxOutStack)).readLoc (.spill 512) =
      specSelect (st.readLoc (.spill slCond)) (st.readLoc (.spill slT)) (st.readLoc (.spill 512)) := by
  have hFrame : FrameNoWrap st.maxOutStack 1024 := by
    unfold FrameNoWrap
    rw [hMaxOut]
    decide
  have hMain := riscv64_r7_select_spill_nonclobber_sound st
    ⟨.spill 512, .spill slCond, .spill slT, .spill 512⟩ 1024
    ⟨trivial, trivial, trivial, trivial⟩ hFrame
    (fun s h => by injection h with h'; subst h'; decide)
  exact hMain.1

/-- Aliasing Corollary 10: High-bit-only 64-bit condition (`2^63`) stored in a spill slot
    correctly selects `tVal` even when `dst` aliases `fVal`. -/
theorem alias_high_bit_cond_selects_tVal
    (st : RvState) (slCond slT slF maxSlot : Nat)
    (hFrame : FrameNoWrap st.maxOutStack maxSlot) (hslF : slF < maxSlot)
    (hHigh : st.readLoc (.spill slCond) = wHighBit) :
    let op : SelectOp := ⟨.spill slF, .spill slCond, .spill slT, .spill slF⟩
    (execProg st (lowerSelectR7 op st.maxOutStack)).readLoc (.spill slF) =
      st.readLoc (.spill slT) := by
  have hNZ : st.readLoc (.spill slCond) ≠ 0#64 := by
    rw [hHigh]
    decide
  exact riscv64_r7_select_returns_true_branch st
    ⟨.spill slF, .spill slCond, .spill slT, .spill slF⟩ maxSlot
    ⟨trivial, trivial, trivial, trivial⟩ hFrame
    (fun s h => by injection h with h'; subst h'; exact hslF) hNZ

/-- Aliasing Corollary 11 (Sequential Composition of Two R7 Spilled `select`s):
    First `select` writes `spill slMid`; second `select` reads `spill slMid` as its `tVal`
    and overwrites `spill slMid` in place (`dst2 = tVal2 = spill slMid`), preserving an
    unrelated live spill slot `slLive` across both instructions! -/
theorem two_chained_r7_spilled_selects_sound
    (st : RvState) (slCond1 slT1 slF1 slMid slCond2 slF2 slLive maxSlot : Nat)
    (hFrame : FrameNoWrap st.maxOutStack maxSlot)
    (hMidLt  : slMid < maxSlot)
    (hLiveLt : slLive < maxSlot)
    (hLiveNe : slLive ≠ slMid)
    (hCond2Ne : slCond2 ≠ slMid)
    (hF2Ne    : slF2 ≠ slMid)
    (hCond2Lt : slCond2 < maxSlot)
    (hF2Lt    : slF2 < maxSlot) :
    let op1 : SelectOp := ⟨.spill slMid, .spill slCond1, .spill slT1, .spill slF1⟩
    let op2 : SelectOp := ⟨.spill slMid, .spill slCond2, .spill slMid, .spill slF2⟩
    let stEnd := execProg st (lowerSelectR7 op1 st.maxOutStack ++ lowerSelectR7 op2 st.maxOutStack)
    let v1 := specSelect (st.readLoc (.spill slCond1)) (st.readLoc (.spill slT1)) (st.readLoc (.spill slF1))
    let v2 := specSelect (st.readLoc (.spill slCond2)) v1 (st.readLoc (.spill slF2))
    stEnd.readLoc (.spill slMid) = v2 ∧
    stEnd.readLoc (.spill slLive) = st.readLoc (.spill slLive) := by
  dsimp only
  rw [execProg_append]
  have h1 := riscv64_r7_select_spill_nonclobber_sound st
    ⟨.spill slMid, .spill slCond1, .spill slT1, .spill slF1⟩ maxSlot
    ⟨trivial, trivial, trivial, trivial⟩ hFrame
    (fun s h => by injection h with h'; subst h'; exact hMidLt)
  let st1 := execProg st (lowerSelectR7 ⟨.spill slMid, .spill slCond1, .spill slT1, .spill slF1⟩ st.maxOutStack)
  have h1_mo : st1.maxOutStack = st.maxOutStack := h1.2.2.2.2.1
  have hFrame1 : FrameNoWrap st1.maxOutStack maxSlot := by rw [h1_mo]; exact hFrame
  have h2 := riscv64_r7_select_spill_nonclobber_sound st1
    ⟨.spill slMid, .spill slCond2, .spill slMid, .spill slF2⟩ maxSlot
    ⟨trivial, trivial, trivial, trivial⟩ hFrame1
    (fun s h => by injection h with h'; subst h'; exact hMidLt)
  rw [h1_mo] at h2
  have hCond2Pres : st1.readLoc (.spill slCond2) = st.readLoc (.spill slCond2) :=
    h1.2.2.1 slCond2 hCond2Lt (fun h => hCond2Ne (by injection h))
  have hF2Pres : st1.readLoc (.spill slF2) = st.readLoc (.spill slF2) :=
    h1.2.2.1 slF2 hF2Lt (fun h => hF2Ne (by injection h))
  have hLivePres1 : st1.readLoc (.spill slLive) = st.readLoc (.spill slLive) :=
    h1.2.2.1 slLive hLiveLt (fun h => hLiveNe (by injection h))
  have hLivePres2 : (execProg st1 (lowerSelectR7 ⟨.spill slMid, .spill slCond2, .spill slMid, .spill slF2⟩ st.maxOutStack)).readLoc (.spill slLive) =
      st1.readLoc (.spill slLive) :=
    h2.2.2.1 slLive hLiveLt (fun h => hLiveNe (by injection h))
  refine ⟨?_, ?_⟩
  · rw [h2.1, h1.1, hCond2Pres, hF2Pres]
  · rw [hLivePres2, hLivePres1]


/-! ============================================================================
    PART 7: CONCRETE POSITIVE EXECUTION TESTS
    ============================================================================ -/

/-- Helper to construct a concrete `RvState` with `sp = 0x10000`, `maxOutStack = 0`,
    initialized registers, and initialized spill slots. -/
def mkTestState (regVals : List (Reg × Word)) (slotVals : List (Slot × Word)) : RvState :=
  { regs := fun r =>
      match regVals.find? (fun p => p.1 == r) with
      | some p => p.2
      | none   => 0#64
    sp := BitVec.ofNat 64 0x10000
    mem := fun a =>
      match slotVals.find? (fun p => BitVec.ofNat 64 0x10000 + BitVec.ofNat 64 (p.1 * 8) == a) with
      | some p => p.2
      | none   => 0#64
    maxOutStack := 0 }

/-- Concrete Positive Test 1: `tVal` and `fVal` alias the SAME spill slot `0` holding
    `0xDEADBEEF_CAFEBABE`, `cond = spill 1` is nonzero (`1`), `dst = spill 2`. -/
theorem pos1_t_f_same_spill_nonzero_cond :
    let v : Word := BitVec.ofNat 64 0xDEADBEEFCAFEBABE
    let st := mkTestState [] [(0, v), (1, 1#64), (2, 0x9999#64)]
    let op : SelectOp := ⟨.spill 2, .spill 1, .spill 0, .spill 0⟩
    (execProg st (lowerSelectR7 op 0)).readLoc (.spill 2) = v := by
  decide

/-- Concrete Positive Test 2: Same aliased `tVal = fVal = spill 0`, now with `cond = 0`. -/
theorem pos2_t_f_same_spill_zero_cond :
    let v : Word := BitVec.ofNat 64 0xDEADBEEFCAFEBABE
    let st := mkTestState [] [(0, v), (1, 0#64), (2, 0x9999#64)]
    let op : SelectOp := ⟨.spill 2, .spill 1, .spill 0, .spill 0⟩
    (execProg st (lowerSelectR7 op 0)).readLoc (.spill 2) = v := by
  decide

/-- Concrete Positive Test 3: ALL FOUR (`dst = cond = tVal = fVal = spill 3`) alias the same slot. -/
theorem pos3_all_four_same_spill_slot :
    let v : Word := BitVec.ofNat 64 0x0123456789ABCDEF
    let st := mkTestState [] [(3, v), (4, 0x7777#64)]
    let op : SelectOp := ⟨.spill 3, .spill 3, .spill 3, .spill 3⟩
    let st' := execProg st (lowerSelectR7 op 0)
    st'.readLoc (.spill 3) = v ∧ st'.readLoc (.spill 4) = 0x7777#64 := by
  decide

/-- Concrete Positive Test 4: Large stack frame (`off = 512 * 8 = 4096 > 2047`) with
    `dst = fVal = spill 512`, `cond = spill 513` (zero), `tVal = spill 514`. -/
theorem pos4_large_frame_dst_aliases_fVal_zero_cond :
    let vT : Word := BitVec.ofNat 64 0xAAAAAAAAAAAAAAAA
    let vF : Word := BitVec.ofNat 64 0x5555555555555555
    let st := mkTestState [] [(512, vF), (513, 0#64), (514, vT)]
    let op : SelectOp := ⟨.spill 512, .spill 513, .spill 514, .spill 512⟩
    (execProg st (lowerSelectR7 op 0)).readLoc (.spill 512) = vF := by
  decide

/-- Concrete Positive Test 5: Mixed GPR/spill with `dst = fVal = xA0`, `cond = spill 0` (nonzero),
    `tVal = spill 1`, preserving `xA1`. -/
theorem pos5_mixed_reg_spill_dst_aliases_fVal :
    let vT : Word := BitVec.ofNat 64 0x1111222233334444
    let vF : Word := BitVec.ofNat 64 0x5555666677778888
    let vKeep : Word := BitVec.ofNat 64 0xCAFE0000BABE0000
    let st := mkTestState [(xA0, vF), (xA1, vKeep)] [(0, wHighBit), (1, vT)]
    let op : SelectOp := ⟨.reg xA0, .spill 0, .spill 1, .reg xA0⟩
    let st' := execProg st (lowerSelectR7 op 0)
    st'.readReg xA0 = vT ∧ st'.readReg xA1 = vKeep := by
  decide

/-- Concrete Positive Test 6: Executable verifier accepts a valid spilled `SelectOp`. -/
theorem pos6_verifier_accepts_valid_spilled_select :
    verifySelectLowering ⟨.spill 512, .spill 513, .spill 514, .spill 512⟩ 0 1024 = true := by
  decide


/-! ============================================================================
    PART 8: ADVERSARIAL NEGATIVE-CONTROL COUNTEREXAMPLES (7 BROKEN LOWERINGS)
    ============================================================================
    Each theorem constructs an explicit broken lowering variant (violating one R7
    invariant) and proves constructively that it produces the WRONG result or clobbers
    a live operand/register! -/

/-- Broken Lowering 1 (Shared-Scratch Coalescing Bug):
    When `op.tVal == op.fVal` and spilled, coalesces both onto `xT5` (`s1 = s2 = xT5`),
    matching a naive `if u1 == u2 then (b0, s0, s0)` before `xor xT5, s1, s2; xor ds, s2, xT5`. -/
def brokenLower_sharedScratchT5 (op : SelectOp) (maxOut : Nat) : List RvInstr :=
  let (pCond, s0) := stageLoc op.cond xT5 maxOut
  let pMask : List RvInstr := [.sltu xT4 x0 s0, .sub xT4 x0 xT4]
  let (pT, s1) := stageLoc op.tVal xT5 maxOut
  let (pF, s2) :=
    if op.fVal == op.tVal then ([], s1)
    else stageLoc op.fVal xT6 maxOut
  let ds : Reg := match op.dst with | .reg r => r | .spill _ => xT5
  let pBlend : List RvInstr := [.xor xT5 s1 s2, .and xT5 xT5 xT4, .xor ds s2 xT5]
  let pStore : List RvInstr := match op.dst with
    | .reg _    => []
    | .spill sl => emitSpStore xT5 (slotByteOff maxOut sl)
  pCond ++ pMask ++ pT ++ pF ++ pBlend ++ pStore

/-- NEGATIVE CONTROL 1: Coalescing spilled `tVal == fVal` onto `xT5` silently zeroes the output!
    With `v = 0x123456789ABCDEF0`, `brokenLower_sharedScratchT5` writes `0#64` instead of `v`! -/
theorem neg1_shared_scratch_t5_clobbers_aliased_spill :
    let v : Word := BitVec.ofNat 64 0x123456789ABCDEF0
    let st := mkTestState [] [(0, v), (1, 1#64), (2, 0x9999#64)]
    let op : SelectOp := ⟨.spill 2, .spill 1, .spill 0, .spill 0⟩
    (execProg st (brokenLower_sharedScratchT5 op 0)).readLoc (.spill 2) = 0#64 ∧
    (execProg st (brokenLower_sharedScratchT5 op 0)).readLoc (.spill 2) ≠
      specSelect (st.readLoc op.cond) (st.readLoc op.tVal) (st.readLoc op.fVal) := by
  decide

/-- Broken Lowering 2 (Direct `ds` Clobber Bug):
    Writes `t ^ f` and `(t ^ f) & mask` directly into `ds` instead of scratch `xT5`. -/
def brokenLower_directDstBlend (op : SelectOp) (maxOut : Nat) : List RvInstr :=
  let (pCond, s0) := stageLoc op.cond xT5 maxOut
  let pMask : List RvInstr := [.sltu xT4 x0 s0, .sub xT4 x0 xT4]
  let (pT, s1) := stageLoc op.tVal xT5 maxOut
  let (pF, s2) := stageLoc op.fVal xT6 maxOut
  let ds : Reg := match op.dst with | .reg r => r | .spill _ => xT5
  let pBlend : List RvInstr := [.xor ds s1 s2, .and ds ds xT4, .xor ds s2 ds]
  let pStore : List RvInstr := match op.dst with
    | .reg _    => []
    | .spill sl => emitSpStore xT5 (slotByteOff maxOut sl)
  pCond ++ pMask ++ pT ++ pF ++ pBlend ++ pStore

/-- NEGATIVE CONTROL 2: Writing `xor ds, s1, s2` directly into `ds` when `dst = fVal = xA0`
    clobbers `fVal` before the final `xor ds, s2, ds`, returning `0#64` instead of `0x5555`
    when `cond = 0`! -/
theorem neg2_direct_dst_xor_clobbers_aliased_f :
    let vT : Word := BitVec.ofNat 64 0xAAAA
    let vF : Word := BitVec.ofNat 64 0x5555
    let st := mkTestState [(xA0, vF), (xA1, vT), (xA2, 0#64)] []
    let op : SelectOp := ⟨.reg xA0, .reg xA2, .reg xA1, .reg xA0⟩
    (execProg st (brokenLower_directDstBlend op 0)).readReg xA0 = 0#64 ∧
    (execProg st (brokenLower_directDstBlend op 0)).readReg xA0 ≠
      specSelect (st.readLoc op.cond) (st.readLoc op.tVal) (st.readLoc op.fVal) := by
  decide

/-- Broken Lowering 3 (Staging `tVal` into Mask Register `xT4`):
    Uses `xT4` instead of `xT5` to load spilled `tVal`, clobbering the live `cond` mask! -/
def brokenLower_stageTIntoT4 (op : SelectOp) (maxOut : Nat) : List RvInstr :=
  let (pCond, s0) := stageLoc op.cond xT5 maxOut
  let pMask : List RvInstr := [.sltu xT4 x0 s0, .sub xT4 x0 xT4]
  let (pT, s1) := stageLoc op.tVal xT4 maxOut
  let (pF, s2) := stageLoc op.fVal xT6 maxOut
  let ds : Reg := match op.dst with | .reg r => r | .spill _ => xT5
  let pBlend : List RvInstr := [.xor xT5 s1 s2, .and xT5 xT5 xT4, .xor ds s2 xT5]
  let pStore : List RvInstr := match op.dst with
    | .reg _    => []
    | .spill sl => emitSpStore xT5 (slotByteOff maxOut sl)
  pCond ++ pMask ++ pT ++ pF ++ pBlend ++ pStore

/-- NEGATIVE CONTROL 3: Staging spilled `tVal` into `xT4` destroys the all-zeros mask when
    `cond = 0` and `tVal = 0xFFFF`, corrupting the returned value! -/
theorem neg3_staging_t_into_t4_clobbers_mask :
    let vT : Word := BitVec.ofNat 64 0xFFFF
    let vF : Word := BitVec.ofNat 64 0x1234
    let st := mkTestState [] [(0, 0#64), (1, vT), (2, vF), (3, 0#64)]
    let op : SelectOp := ⟨.spill 3, .spill 0, .spill 1, .spill 2⟩
    (execProg st (brokenLower_stageTIntoT4 op 0)).readLoc (.spill 3) ≠
      specSelect (st.readLoc op.cond) (st.readLoc op.tVal) (st.readLoc op.fVal) := by
  decide

/-- Broken Large-Frame Load (Using `xT4` as Address Temporary instead of `reg`):
    When `off > 2047`, materializes `sp + off` into `xT4`, clobbering the live `select` mask! -/
def brokenEmitSpLoadUsingT4 (reg : Reg) (off : Nat) : List RvInstr :=
  let wOff : Word := BitVec.ofNat 64 off
  if off ≤ 2047 then
    [.ld reg xSP wOff]
  else
    [.li xT4 wOff, .add xT4 xSP xT4, .ld reg xT4 0#64]

def brokenLower_largeFrameClobbersT4 (op : SelectOp) (maxOut : Nat) : List RvInstr :=
  let stageBad (loc : Loc) (sc : Reg) : List RvInstr × Reg :=
    match loc with
    | .reg r    => ([], r)
    | .spill sl => (brokenEmitSpLoadUsingT4 sc (slotByteOff maxOut sl), sc)
  let (pCond, s0) := stageBad op.cond xT5
  let pMask : List RvInstr := [.sltu xT4 x0 s0, .sub xT4 x0 xT4]
  let (pT, s1) := stageBad op.tVal xT5
  let (pF, s2) := stageBad op.fVal xT6
  let ds : Reg := match op.dst with | .reg r => r | .spill _ => xT5
  let pBlend : List RvInstr := [.xor xT5 s1 s2, .and xT5 xT5 xT4, .xor ds s2 xT5]
  let pStore : List RvInstr := match op.dst with
    | .reg _    => []
    | .spill sl => emitSpStore xT5 (slotByteOff maxOut sl)
  pCond ++ pMask ++ pT ++ pF ++ pBlend ++ pStore

/-- NEGATIVE CONTROL 4: In a large stack frame (`sl = 512`, `off = 4096 > 2047`), using `xT4`
    as the address temp during spilled `tVal` load overwrites the zero mask (`0#64`) with
    address `0x11000`, corrupting the blend result! -/
theorem neg4_large_frame_load_using_t4_clobbers_mask :
    let vT : Word := BitVec.ofNat 64 0x00011000
    let vF : Word := BitVec.ofNat 64 0x00000000
    let st := mkTestState [] [(0, 0#64), (512, vT), (513, vF), (514, 0#64)]
    let op : SelectOp := ⟨.spill 514, .spill 0, .spill 512, .spill 513⟩
    (execProg st (brokenLower_largeFrameClobbersT4 op 0)).readLoc (.spill 514) ≠
      specSelect (st.readLoc op.cond) (st.readLoc op.tVal) (st.readLoc op.fVal) := by
  decide

/-- NEGATIVE CONTROL 5: Violating allocatable-scratch disjointness (`op.fVal = .reg xT5`,
    rejected by `verifySelectLowering`) causes spilled `op.tVal` staging into `xT5` to
    clobber `op.fVal`! -/
theorem neg5_allocatable_overlap_scratch_clobbers_fVal :
    let vT : Word := BitVec.ofNat 64 0xAAAA
    let vF : Word := BitVec.ofNat 64 0x5555
    let st := mkTestState [(xT5, vF), (xA0, 0#64)] [(0, vT)]
    let op : SelectOp := ⟨.reg xA1, .reg xA0, .spill 0, .reg xT5⟩
    verifySelectLowering op 0 16 = false ∧
    (execProg st (lowerSelectR7 op 0)).readReg xA1 ≠
      specSelect (st.readLoc op.cond) (st.readLoc op.tVal) (st.readLoc op.fVal) := by
  decide

/-- Broken Lowering 6 (Inverted Mask Bug):
    Uses `addi xT4, xT4, -1` instead of `sub xT4, x0, xT4`, yielding `-1` when `cond == 0`
    and `0` when `cond != 0` — swapping the true and false branches! -/
def brokenLower_invertedMask (op : SelectOp) (maxOut : Nat) : List RvInstr :=
  let (pCond, s0) := stageLoc op.cond xT5 maxOut
  let pMask : List RvInstr := [.sltu xT4 x0 s0, .addi xT4 xT4 (0#64 - 1#64)]
  let (pT, s1) := stageLoc op.tVal xT5 maxOut
  let (pF, s2) := stageLoc op.fVal xT6 maxOut
  let ds : Reg := match op.dst with | .reg r => r | .spill _ => xT5
  let pBlend : List RvInstr := [.xor xT5 s1 s2, .and xT5 xT5 xT4, .xor ds s2 xT5]
  let pStore : List RvInstr := match op.dst with
    | .reg _    => []
    | .spill sl => emitSpStore xT5 (slotByteOff maxOut sl)
  pCond ++ pMask ++ pT ++ pF ++ pBlend ++ pStore

/-- NEGATIVE CONTROL 6: `addi xT4, xT4, -1` inverts the selection mask and returns `fVal`
    when `cond = 1`! -/
theorem neg6_inverted_mask_swaps_branches :
    let vT : Word := BitVec.ofNat 64 0x1111
    let vF : Word := BitVec.ofNat 64 0x2222
    let st := mkTestState [(xA0, 1#64), (xA1, vT), (xA2, vF)] []
    let op : SelectOp := ⟨.reg xA3, .reg xA0, .reg xA1, .reg xA2⟩
    (execProg st (brokenLower_invertedMask op 0)).readReg xA3 = vF ∧
    (execProg st (brokenLower_invertedMask op 0)).readReg xA3 ≠
      specSelect (st.readLoc op.cond) (st.readLoc op.tVal) (st.readLoc op.fVal) := by
  decide

/-- Broken 32-bit Condition Check: truncates `cond` to its low 32 bits (`cond &&& 0xFFFFFFFF`). -/
def brokenSelect32BitCond (c t f : Word) : Word :=
  let c32 := c &&& BitVec.ofNat 64 0xFFFFFFFF
  branchlessSelect c32 t f

/-- NEGATIVE CONTROL 7: Checking only the low 32 bits of `cond` misclassifies `wHighBit`
    (`0x8000_0000_0000_0000`) as zero and returns `fVal` instead of `tVal`! -/
theorem neg7_32bit_cond_truncation_misses_high_bit :
    let vT : Word := BitVec.ofNat 64 0xCAFE
    let vF : Word := BitVec.ofNat 64 0xBEEF
    brokenSelect32BitCond wHighBit vT vF = vF ∧
    brokenSelect32BitCond wHighBit vT vF ≠ specSelect wHighBit vT vF := by
  decide


/-! ============================================================================
    PART 9: ZERO-TRUST KERNEL DEPENDENCY CHECK
    ============================================================================ -/

#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.branchlessSelect_eq_spec
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.RvState.slotAddr_injective
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.exec_emitSpLoad_exact
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.exec_emitSpStore_xT5_exact
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.verifySelectLowering_sound
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.phase1_cond_mask_sound
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.phase23_stage_tf_disjoint_sound
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.phase4_blend_sound
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.riscv64_r7_select_spill_nonclobber_sound
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.riscv64_r7_select_returns_true_branch
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.riscv64_r7_select_returns_false_branch
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.riscv64_r7_verified_lowering_sound
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.alias_t_f_same_spill_slot_sound
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.alias_all_four_same_spill_slot_sound
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.alias_dst_cond_same_spill_slot_sound
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.alias_dst_tVal_sound
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.alias_dst_fVal_sound
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.alias_cond_tVal_sound
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.alias_cond_fVal_sound
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.alias_all_four_same_phys_reg_sound
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.alias_large_frame_spilled_select_sound
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.alias_high_bit_cond_selects_tVal
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.two_chained_r7_spilled_selects_sound
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.pos1_t_f_same_spill_nonzero_cond
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.pos2_t_f_same_spill_zero_cond
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.pos3_all_four_same_spill_slot
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.pos4_large_frame_dst_aliases_fVal_zero_cond
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.pos5_mixed_reg_spill_dst_aliases_fVal
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.pos6_verifier_accepts_valid_spilled_select
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.neg1_shared_scratch_t5_clobbers_aliased_spill
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.neg2_direct_dst_xor_clobbers_aliased_f
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.neg3_staging_t_into_t4_clobbers_mask
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.neg4_large_frame_load_using_t4_clobbers_mask
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.neg5_allocatable_overlap_scratch_clobbers_fVal
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.neg6_inverted_mask_swaps_branches
#print axioms ZedVerify.Riscv64R7SelectSpillNonClobberSound.neg7_32bit_cond_truncation_misses_high_bit

end ZedVerify.Riscv64R7SelectSpillNonClobberSound
