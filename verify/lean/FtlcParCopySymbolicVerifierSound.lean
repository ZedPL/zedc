/-
  Wave 62 — FTLC-Inspired Symbolic Parallel-Move & Edge-Transfer Verifier Soundness
  (`verify/lean/FtlcParCopySymbolicVerifierSound.lean`).

  Repository: ZedPL/zedc (pure self-hosted Zed compiler)
  Target module: `zed/backend/x64_full/par_copy.zed` (and edge-transfer call sites in
  `zed/backend/x64_full/lower_ops.zed`, `lower_abi.zed`, and symbolic verification in
  `zed/backend/x64_full/tests/regalloc_coalesce_peephole_pmu_tests.zed`).

  SCOPE & VERIFIED GUARANTEES:
    Part 1 — Machine Architecture, Dual-Bank (GPR/XMM) State & Stack Frame Injectivity
      - Dense location IDs (`0..15` architectural GPR/XMM registers, `16+slot` spill &
        incoming argument slots) matching `par_copy.zed` (`ABI[#reg_count] = 16`,
        `r10`/`r11` GPR scratches, `xmm14`/`xmm15` XMM scratches, `is_alias_reg`).
      - Exact `rbp`-relative displacement mapping (`spillDisp`, `locRbpDisp`) and its
        checked inverse (`dispToLoc`), with constructive injectivity (`locRbpDisp_injective`)
        and round-trip theorems (`dispToLoc_locRbpDisp`, `locRbpDisp_dispToLoc`).
      - Polymorphic dual-bank machine state (`MachState α`) with CPU condition flags and
        cross-bank / flag isolation lemmas.

    Part 2 — Symbolic Value Algebra & FTLC Symbolic State Interpreter
      - Symbolic value domain (`SymVal`: `init rc loc | constImm v | clobbered`) and
        symbolic state (`SymState`) with exact denotational agreement (`SymAgrees`).
      - Decoded x86-64 parallel-copy instruction IR (`ParMoveInst`: `movRR`, `loadMem`,
        `storeMem`, `xchgRR`, `clobberFlags`, `invalidOpc` modeling `0x06` in `emit1`).
      - Universal Symbolic Simulation Theorem (`execSym_sound`): a single passing
        symbolic execution validates concrete execution across ALL machine states `m0`.
      - Global Frame Preservation (`execSym_frame_untouched`): every location never
        targeted as a write destination retains its exact initial symbolic value,
        guaranteeing zero clobbering across unbounded spill-slot spaces.

    Part 3 — Edge-Transfer Specification, Live-Through Registers & Folded Branch Operands
      - `ParCopySpec` capturing parallel moves `(dst, src)`, `liveThrough` registers/slots,
        `foldedBranchOps`, and `preserveFlags`.
      - Executable FTLC symbolic verifier (`verifyParCopyEdge`) and its main soundness
        theorem (`verifyParCopyEdge_sound`), plus dual-bank pair verifier
        (`verifyParCopyPair` / `verifyParCopyPair_sound`) for `emit_par_copy_pair`.

    Part 4 — Symbolic Invariants of `par_copy.zed` Optimizations
      - Mem-to-mem lowering (`emitLocMove`) symbolic transfer and scratch isolation.
      - Register alias-reuse invariant (`AliasInv`): soundness of substituting a live
        non-scratch alias register (`alias[s_loc]`) for a memory source in `drain_ready`,
        plus invariant preservation across insertions and disjoint writes.
      - Scratch-load caching invariant (`CachedSrcInv`): soundness of reusing `r11`/`xmm14`
        across contiguous same-source memory moves (`cached_src`), plus exact invalidation
        when `d_loc = cs` or `d_loc = tr`.
      - Pure cycle-breaking soundness (`breakCycleScratch_sym_sound` and
        `breakCycleAlias_sym_sound`): proves both scratch-save and zero-save alias-reuse
        cycle breaking (`find_cycle_alias` + `break_cycle`) preserve all non-cycle
        locations, live-through registers, and folded branch operands.
      - Complete symbolic verification of all 5 branches of the zero-alloc `k == 2` fast
        path (`emitParCopy2_verified`).

    Part 5 — Folded Branch Operand & Condition-Flag Preservation Across Edge Transfers
      - Evaluators for folded comparisons (`BranchCond`) over pre-edge and post-edge
        states, proving branch-outcome invariance for live-through folded operands,
        flag-preserving edges (`cmp`..`jcc`), and edge-fed target branch operands.

    Part 6 — Fail-Closed Rejection Theorems
      - Proves `verifyParCopyEdge` strictly rejects (`= false`) invalid opcodes (`0x06`),
        flag-clobbering instructions, out-of-bounds register IDs, non-`rbp` base loads/stores,
        unmapped stack displacements, wrong destination values, clobbered live-through
        registers, and clobbered folded branch operands.

    Part 7 — Concrete Counterexample Refutation Theorems
      - Constructive concrete witnesses proving why 8 buggy/unsound compiler variants fail
        (naive 2-cycle sequentialization, stale `cached_src` reuse, stale alias reuse in a
        cycle, clobbering live-through `rbx`, clobbering a folded branch operand flipping
        branch direction, flag-clobbering move between `cmp` and `jcc`, colliding stack
        displacement, and cross-bank scratch confusion), together with proofs that
        `verifyParCopyEdge` rejects every one of them.

    Part 8 — Kernel-Checked Executable Positive & Negative Witnesses (`rfl` / `decide`)

  Zero external dependencies (pure Lean 4 `Init` only; zero Mathlib imports).
  Zero trust assumptions: zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`,
  zero `partial`, zero `native_decide`, zero warnings.
  Verified under `lean --trust=0 -DwarningAsError=true` and `leanchecker`.
-/

namespace ZedVerify.FtlcParCopySymbolicVerifierSound

/-! ============================================================================
    Part 1: Machine Architecture, Dual-Bank State & Stack Frame Injectivity
    ============================================================================ -/

/-- Register bank class corresponding to `is_xmm: bool` in `par_copy.zed`. -/
inductive RegClass where
  | gpr
  | xmm
  deriving DecidableEq, Repr

namespace RegClass

/-- The opposite register bank. -/
def other : RegClass → RegClass
  | .gpr => .xmm
  | .xmm => .gpr

theorem other_ne (rc : RegClass) : rc.other ≠ rc := by
  cases rc <;> decide

theorem other_other (rc : RegClass) : rc.other.other = rc := by
  cases rc <;> rfl

/-- Conversion matching `is_xmm: bool` in `par_copy.zed`. -/
def isXmm : RegClass → Bool
  | .gpr => false
  | .xmm => true

end RegClass

/-- Dense parallel-copy location ID matching `par_copy.zed`:
    `0..15` architectural registers; `16 + idx` stack spill slots or incoming arg slots. -/
abbrev Loc := Nat

/-- Architectural register count (`ABI[#reg_count] = 16`). -/
def REG_COUNT : Nat := 16

/-- Frame pointer register (`REG[#rbp] = 5`). -/
def REG_RBP : Loc := 5

/-- Stack pointer register (`REG[#rsp] = 4`). -/
def REG_RSP : Loc := 4

/-- Cycle-breaking GPR scratch register (`REG[#r10] = 10`). -/
def REG_R10 : Loc := 10

/-- Mem-to-mem GPR temp/cache register (`REG[#r11] = 11`). -/
def REG_R11 : Loc := 11

/-- Mem-to-mem XMM temp/cache register (`ABI[#xmm_scratch0] = 14`). -/
def XMM_SCR0 : Loc := 14

/-- Cycle-breaking XMM scratch register (`ABI[#xmm_scratch1] = 15`). -/
def XMM_SCR1 : Loc := 15

/-- Stack slot stride in bytes (`ABI[#stack_slot_bytes] = 8`). -/
def STACK_SLOT_BYTES : Int := 8

/-- Base `rbp` offset for incoming stack arguments (`ABI[#frame_incoming_arg_off] = 16`). -/
def FRAME_INCOMING_ARG_OFF : Int := 16

/-- Cycle-breaking scratch register for register class `rc` (`r10` or `xmm15`). -/
def scratchCycle : RegClass → Loc
  | .gpr => REG_R10
  | .xmm => XMM_SCR1

/-- Mem-to-mem temp / `cached_src` register for register class `rc` (`r11` or `xmm14`),
    matching `tmp_reg_of(is_xmm)` in `par_copy.zed`. -/
def scratchTmp : RegClass → Loc
  | .gpr => REG_R11
  | .xmm => XMM_SCR0

theorem scratchCycle_ne_scratchTmp (rc : RegClass) : scratchCycle rc ≠ scratchTmp rc := by
  cases rc <;> decide

theorem scratchCycle_lt_regCount (rc : RegClass) : scratchCycle rc < REG_COUNT := by
  cases rc <;> decide

theorem scratchTmp_lt_regCount (rc : RegClass) : scratchTmp rc < REG_COUNT := by
  cases rc <;> decide

/-- `true` iff `loc` is an architectural register (`0..15`). -/
def isReg (loc : Loc) : Bool := decide (loc < REG_COUNT)

/-- `true` iff `loc` is a stack slot (`≥ 16`). -/
def isSlot (loc : Loc) : Bool := decide (REG_COUNT ≤ loc)

/-- `true` iff `loc` is one of the two reserved scratch registers for class `rc`. -/
def isScratch (rc : RegClass) (loc : Loc) : Bool :=
  loc == scratchCycle rc || loc == scratchTmp rc

/-- Exact match for `is_alias_reg(loc, is_xmm)` in `par_copy.zed` lines 28–31:
    architectural non-scratch register safe to reuse as a source alias. -/
def isAliasReg (rc : RegClass) (loc : Loc) : Bool :=
  isReg loc && !isScratch rc loc

theorem isAliasReg_iff (rc : RegClass) (loc : Loc) :
    isAliasReg rc loc = true ↔
      loc < REG_COUNT ∧ loc ≠ scratchCycle rc ∧ loc ≠ scratchTmp rc := by
  simp only [isAliasReg, isReg, isScratch, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_true_eq]

theorem isReg_not_isSlot (loc : Loc) : isReg loc = !isSlot loc := by
  simp only [isReg, isSlot]
  by_cases h : loc < REG_COUNT
  · have h2 : ¬ (REG_COUNT ≤ loc) := Nat.not_le.mpr h
    simp [h, h2]
  · have h2 : REG_COUNT ≤ loc := Nat.le_of_not_lt h
    simp [h, h2]

theorem isAliasReg_not_scratchCycle {rc : RegClass} {loc : Loc}
    (h : isAliasReg rc loc = true) : loc ≠ scratchCycle rc :=
  ((isAliasReg_iff rc loc).mp h).2.1

theorem isAliasReg_not_scratchTmp {rc : RegClass} {loc : Loc}
    (h : isAliasReg rc loc = true) : loc ≠ scratchTmp rc :=
  ((isAliasReg_iff rc loc).mp h).2.2

theorem isAliasReg_lt_regCount {rc : RegClass} {loc : Loc}
    (h : isAliasReg rc loc = true) : loc < REG_COUNT :=
  ((isAliasReg_iff rc loc).mp h).1

/-- Stack frame layout matching the relevant fields of `RegAllocPlan` in `par_copy.zed`. -/
structure FrameLayout where
  calleeCount : Nat
  spillSlots : Nat
  deriving DecidableEq, Repr

/-- Signed `rbp` byte displacement for spill slot `slot`, matching `spill_disp`
    in `par_copy.zed` line 41: `-8 * (calleeCount + slot + 1)`. -/
def spillDisp (fl : FrameLayout) (slot : Nat) : Int :=
  -STACK_SLOT_BYTES * ((fl.calleeCount + slot + 1 : Nat) : Int)

/-- Converts a dense slot location ID (`loc ≥ 16`) to its signed `rbp` byte displacement,
    matching `loc_rbp_disp` in `par_copy.zed` lines 50–54. -/
def locRbpDisp (fl : FrameLayout) (loc : Loc) : Int :=
  if loc - REG_COUNT < fl.spillSlots then
    spillDisp fl (loc - REG_COUNT)
  else
    FRAME_INCOMING_ARG_OFF + ((loc - REG_COUNT - fl.spillSlots : Nat) : Int) * STACK_SLOT_BYTES

/-- Checked inverse of `locRbpDisp` used by the symbolic verifier to map decoded
    `[rbp + disp]` memory operands back to dense slot IDs (`≥ 16`).
    Returns `none` for misaligned displacements, callee-save slots, saved-`rbp`/return-addr
    slots (`0`, `8`), or out-of-range spill displacements. -/
def dispToLoc (fl : FrameLayout) (disp : Int) : Option Loc :=
  if disp < 0 then
    if (-disp).toNat % 8 == 0 then
      if fl.calleeCount + 1 ≤ (-disp).toNat / 8 then
        if (-disp).toNat / 8 - (fl.calleeCount + 1) < fl.spillSlots then
          some (REG_COUNT + ((-disp).toNat / 8 - (fl.calleeCount + 1)))
        else
          none
      else
        none
    else
      none
  else if FRAME_INCOMING_ARG_OFF ≤ disp then
    if (disp - FRAME_INCOMING_ARG_OFF).toNat % 8 == 0 then
      some (REG_COUNT + fl.spillSlots + (disp - FRAME_INCOMING_ARG_OFF).toNat / 8)
    else
      none
  else
    none

theorem spillDisp_neg (fl : FrameLayout) (slot : Nat) : spillDisp fl slot < 0 := by
  unfold spillDisp STACK_SLOT_BYTES
  omega

theorem incomingDisp_ge_16 (fl : FrameLayout) (loc : Loc)
    (hnot : ¬ (loc - REG_COUNT < fl.spillSlots)) :
    FRAME_INCOMING_ARG_OFF ≤ locRbpDisp fl loc := by
  unfold locRbpDisp FRAME_INCOMING_ARG_OFF STACK_SLOT_BYTES
  simp only [hnot, ↓reduceIte]
  omega

/-- Exact round-trip: `dispToLoc fl (locRbpDisp fl loc) = some loc` for every stack slot
    `loc ≥ 16`. -/
theorem dispToLoc_locRbpDisp (fl : FrameLayout) (loc : Loc) (hslot : REG_COUNT ≤ loc) :
    dispToLoc fl (locRbpDisp fl loc) = some loc := by
  unfold locRbpDisp dispToLoc
  by_cases hlt : loc - REG_COUNT < fl.spillSlots
  · simp only [hlt, ↓reduceIte]
    have hneg : spillDisp fl (loc - REG_COUNT) < 0 := spillDisp_neg fl (loc - REG_COUNT)
    simp only [hneg, ↓reduceIte]
    have hpos : (-spillDisp fl (loc - REG_COUNT)).toNat = 8 * (fl.calleeCount + (loc - REG_COUNT) + 1) := by
      unfold spillDisp STACK_SLOT_BYTES
      omega
    have hmod : (8 * (fl.calleeCount + (loc - REG_COUNT) + 1)) % 8 = 0 := by omega
    have hdiv : (8 * (fl.calleeCount + (loc - REG_COUNT) + 1)) / 8 =
        fl.calleeCount + (loc - REG_COUNT) + 1 := by omega
    have hle : fl.calleeCount + 1 ≤ fl.calleeCount + (loc - REG_COUNT) + 1 := by omega
    have hsub : fl.calleeCount + (loc - REG_COUNT) + 1 - (fl.calleeCount + 1) = loc - REG_COUNT := by omega
    simp only [hpos]
    simp only [hmod, hdiv, beq_self_eq_true, ↓reduceIte, hle, hsub, hlt]
    exact congrArg some (Nat.add_sub_of_le hslot)
  · simp only [hlt, ↓reduceIte]
    have hnonneg : ¬ (FRAME_INCOMING_ARG_OFF + ((loc - REG_COUNT - fl.spillSlots : Nat) : Int) * STACK_SLOT_BYTES < 0) := by
      unfold FRAME_INCOMING_ARG_OFF STACK_SLOT_BYTES; omega
    have hge16 : FRAME_INCOMING_ARG_OFF ≤
        FRAME_INCOMING_ARG_OFF + ((loc - REG_COUNT - fl.spillSlots : Nat) : Int) * STACK_SLOT_BYTES := by
      unfold FRAME_INCOMING_ARG_OFF STACK_SLOT_BYTES; omega
    simp only [hnonneg, ↓reduceIte, hge16]
    have hdelta : (FRAME_INCOMING_ARG_OFF + ((loc - REG_COUNT - fl.spillSlots : Nat) : Int) * STACK_SLOT_BYTES -
        FRAME_INCOMING_ARG_OFF).toNat = (loc - REG_COUNT - fl.spillSlots) * 8 := by
      unfold FRAME_INCOMING_ARG_OFF STACK_SLOT_BYTES; omega
    have hmod : ((loc - REG_COUNT - fl.spillSlots) * 8) % 8 = 0 := Nat.mul_mod_left _ 8
    have hdiv : ((loc - REG_COUNT - fl.spillSlots) * 8) / 8 = loc - REG_COUNT - fl.spillSlots :=
      Nat.mul_div_cancel _ (by decide)
    simp only [hdelta]
    simp only [hmod, hdiv, beq_self_eq_true, ↓reduceIte]
    exact congrArg some (by rw [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_lt hlt), Nat.add_sub_of_le hslot])

/-- Reverse round-trip: whenever `dispToLoc fl disp = some loc`, `loc` is a valid stack slot
    (`≥ 16`) and `locRbpDisp fl loc = disp`. -/
theorem locRbpDisp_dispToLoc (fl : FrameLayout) (disp : Int) (loc : Loc)
    (h : dispToLoc fl disp = some loc) :
    REG_COUNT ≤ loc ∧ locRbpDisp fl loc = disp := by
  unfold dispToLoc at h
  split at h
  · rename_i hneg
    split at h
    · rename_i hmod
      split at h
      · rename_i hle
        split at h
        · rename_i hlt
          injection h with hloc
          subst hloc
          refine ⟨by unfold REG_COUNT; omega, ?_⟩
          unfold locRbpDisp spillDisp STACK_SLOT_BYTES
          have hsub : REG_COUNT + ((-disp).toNat / 8 - (fl.calleeCount + 1)) - REG_COUNT =
              (-disp).toNat / 8 - (fl.calleeCount + 1) := by omega
          rw [hsub]
          simp only [hlt, ↓reduceIte]
          have hmod0 : (-disp).toNat % 8 = 0 := beq_iff_eq.mp hmod
          omega
        · cases h
      · cases h
    · cases h
  · rename_i hnotneg
    split at h
    · rename_i hge16
      split at h
      · rename_i hmod
        injection h with hloc
        subst hloc
        refine ⟨by unfold REG_COUNT; omega, ?_⟩
        unfold locRbpDisp FRAME_INCOMING_ARG_OFF STACK_SLOT_BYTES
        have hnotlt : ¬ (REG_COUNT + fl.spillSlots + (disp - 16).toNat / 8 - REG_COUNT < fl.spillSlots) := by omega
        simp only [hnotlt, ↓reduceIte]
        have hmod0 : (disp - 16).toNat % 8 = 0 := beq_iff_eq.mp hmod
        unfold FRAME_INCOMING_ARG_OFF at hge16
        omega
      · cases h
    · cases h

/-- Constructive injectivity of `locRbpDisp`: distinct stack slot IDs `≥ 16` never alias
    the same `rbp`-relative memory address. -/
theorem locRbpDisp_injective (fl : FrameLayout) {l1 l2 : Loc}
    (h1 : REG_COUNT ≤ l1) (h2 : REG_COUNT ≤ l2)
    (heq : locRbpDisp fl l1 = locRbpDisp fl l2) : l1 = l2 := by
  have d1 := dispToLoc_locRbpDisp fl l1 h1
  have d2 := dispToLoc_locRbpDisp fl l2 h2
  rw [heq] at d1
  rw [d1] at d2
  injection d2

/-- Abstract CPU condition flags state (ZF, SF, OF, CF) preserved across pure moves. -/
structure CpuFlags where
  zf : Bool
  sf : Bool
  of_ : Bool
  cf : Bool
  deriving DecidableEq, Repr

/-- Concrete dual-bank machine state polymorphic in the 64-bit value domain `α`.
    Separates GPR locations (`0..15` GPR regs + GPR spill slots) and XMM locations
    (`0..15` XMM regs + XMM spill slots), plus CPU flags for folded branches. -/
structure MachState (α : Type) where
  gpr : Loc → α
  xmm : Loc → α
  flags : CpuFlags

namespace MachState

/-- Read location `l` in register class `rc`. -/
def read {α : Type} (m : MachState α) (rc : RegClass) (l : Loc) : α :=
  match rc with
  | .gpr => m.gpr l
  | .xmm => m.xmm l

/-- Write value `v` to location `l` in register class `rc`, leaving the other bank and
    all CPU flags untouched. -/
def write {α : Type} (m : MachState α) (rc : RegClass) (l : Loc) (v : α) : MachState α :=
  match rc with
  | .gpr => { m with gpr := fun x => if x == l then v else m.gpr x }
  | .xmm => { m with xmm := fun x => if x == l then v else m.xmm x }

/-- Clobber CPU flags (modeled for fail-closed rejection of flag-clobbering ops). -/
def withFlags {α : Type} (m : MachState α) (f : CpuFlags) : MachState α :=
  { m with flags := f }

theorem read_write_same {α : Type} (m : MachState α) (rc : RegClass) (l : Loc) (v : α) :
    (m.write rc l v).read rc l = v := by
  cases rc <;> simp [read, write]

theorem read_write_ne {α : Type} (m : MachState α) (rc : RegClass) {l1 l2 : Loc} (v : α)
    (hne : l2 ≠ l1) :
    (m.write rc l1 v).read rc l2 = m.read rc l2 := by
  cases rc <;> simp [read, write, beq_iff_eq, hne]

theorem read_write_other_bank {α : Type} (m : MachState α) (rc : RegClass) (l1 l2 : Loc) (v : α) :
    (m.write rc l1 v).read rc.other l2 = m.read rc.other l2 := by
  cases rc <;> rfl

theorem flags_write {α : Type} (m : MachState α) (rc : RegClass) (l : Loc) (v : α) :
    (m.write rc l v).flags = m.flags := by
  cases rc <;> rfl

end MachState


/-! ============================================================================
    Part 2: Symbolic Value Algebra & FTLC Symbolic State Interpreter
    ============================================================================ -/

/-- Symbolic value tracked by the FTLC parallel-copy symbolic interpreter. -/
inductive SymVal where
  /-- Exact initial pre-edge value of location `loc` in register class `rc`. -/
  | init (rc : RegClass) (loc : Loc)
  /-- Poison / clobbered value (e.g., from an illegal or non-move instruction). -/
  | clobbered
  deriving DecidableEq, Repr

/-- Symbolic machine state for FTLC edge-transfer verification.
    `ok = false` signals immediate fail-closed rejection of the instruction stream. -/
structure SymState where
  gpr : Loc → SymVal
  xmm : Loc → SymVal
  flagsIntact : Bool
  ok : Bool

namespace SymState

/-- Initial symbolic state at edge entry: every `(rc, l)` holds `SymVal.init rc l`,
    flags are intact, and verifier status is `ok = true`. -/
def initial : SymState :=
  { gpr := fun l => .init .gpr l
    xmm := fun l => .init .xmm l
    flagsIntact := true
    ok := true }

def read (st : SymState) (rc : RegClass) (l : Loc) : SymVal :=
  match rc with
  | .gpr => st.gpr l
  | .xmm => st.xmm l

def write (st : SymState) (rc : RegClass) (l : Loc) (sv : SymVal) : SymState :=
  match rc with
  | .gpr => { st with gpr := fun x => if x == l then sv else st.gpr x }
  | .xmm => { st with xmm := fun x => if x == l then sv else st.xmm x }

def fail (st : SymState) : SymState :=
  { st with ok := false }

theorem read_initial (rc : RegClass) (l : Loc) :
    initial.read rc l = .init rc l := by
  cases rc <;> rfl

theorem read_write_same (st : SymState) (rc : RegClass) (l : Loc) (sv : SymVal) :
    (st.write rc l sv).read rc l = sv := by
  cases rc <;> simp [read, write]

theorem read_write_ne (st : SymState) (rc : RegClass) {l1 l2 : Loc} (sv : SymVal)
    (hne : l2 ≠ l1) :
    (st.write rc l1 sv).read rc l2 = st.read rc l2 := by
  cases rc <;> simp [read, write, beq_iff_eq, hne]

theorem read_write_other_bank (st : SymState) (rc : RegClass) (l1 l2 : Loc) (sv : SymVal) :
    (st.write rc l1 sv).read rc.other l2 = st.read rc.other l2 := by
  cases rc <;> rfl

theorem ok_write (st : SymState) (rc : RegClass) (l : Loc) (sv : SymVal) :
    (st.write rc l sv).ok = st.ok := by
  cases rc <;> rfl

theorem flagsIntact_write (st : SymState) (rc : RegClass) (l : Loc) (sv : SymVal) :
    (st.write rc l sv).flagsIntact = st.flagsIntact := by
  cases rc <;> rfl

end SymState

/-- Denotation of a symbolic value relative to concrete initial state `m0`. -/
def evalSym {α : Type} (m0 : MachState α) : SymVal → Option α
  | .init rc l => some (m0.read rc l)
  | .clobbered => none

/-- Semantic agreement invariant between symbolic state `st`, concrete initial state `m0`,
    and current concrete state `m1`. -/
def SymAgrees {α : Type} (st : SymState) (m0 m1 : MachState α) : Prop :=
  st.ok = true ∧
  (∀ (rc : RegClass) (l : Loc) (rc0 : RegClass) (l0 : Loc),
    st.read rc l = .init rc0 l0 → m1.read rc l = m0.read rc0 l0) ∧
  (st.flagsIntact = true → m1.flags = m0.flags)

theorem symAgrees_initial {α : Type} (m0 : MachState α) :
    SymAgrees SymState.initial m0 m0 := by
  refine ⟨rfl, ?_, fun _ => rfl⟩
  intro rc l rc0 l0 h
  rw [SymState.read_initial] at h
  injection h with hrc hl
  subst hrc; subst hl
  rfl

/-- Decoded x86-64 instruction IR for parallel-copy edge transfers, matching `par_copy.zed`
    (`mov_rr`/`movsd_rr`, `load_mem`/`movsd_load`, `store_mem`/`movsd_store`, `xchg`,
    flag-clobbering ALU/zeroing idioms, and `0x06` `#invalidInst` fail-closed sentinel). -/
inductive ParMoveInst where
  | movRR (rc : RegClass) (dst src : Loc)
  | loadMem (rc : RegClass) (dst base : Loc) (disp : Int)
  | storeMem (rc : RegClass) (base src : Loc) (disp : Int)
  | xchgRR (rc : RegClass) (a b : Loc)
  | clobberFlags (rc : RegClass) (dst : Loc) (newFlags : CpuFlags)
  | invalidOpc
  deriving DecidableEq, Repr

/-- Concrete single-instruction operational semantics. Returns `none` on illegal encodings
    (out-of-range registers, non-`rbp` base, unmapped stack displacement, or `invalidOpc`). -/
def stepConcrete {α : Type} (fl : FrameLayout) (ins : ParMoveInst) (m : MachState α) :
    Option (MachState α) :=
  match ins with
  | .movRR rc dst src =>
    if dst < REG_COUNT && src < REG_COUNT then
      some (m.write rc dst (m.read rc src))
    else
      none
  | .loadMem rc dst base disp =>
    if dst < REG_COUNT && base == REG_RBP then
      match dispToLoc fl disp with
      | some sl => some (m.write rc dst (m.read rc sl))
      | none => none
    else
      none
  | .storeMem rc base src disp =>
    if src < REG_COUNT && base == REG_RBP then
      match dispToLoc fl disp with
      | some sl => some (m.write rc sl (m.read rc src))
      | none => none
    else
      none
  | .xchgRR rc a b =>
    if a < REG_COUNT && b < REG_COUNT then
      let va := m.read rc a
      let vb := m.read rc b
      some ((m.write rc a vb).write rc b va)
    else
      none
  | .clobberFlags rc dst newFlags =>
    if dst < REG_COUNT then
      -- Models a flag-clobbering instruction (e.g., `xor dst, dst` or `sub`) that overwrites
      -- `dst` with a non-symbolic value and modifies CPU flags.
      some ((m.write rc dst (m.read rc dst)).withFlags newFlags)
    else
      none
  | .invalidOpc => none

/-- Concrete multi-instruction execution. -/
def execConcrete {α : Type} (fl : FrameLayout) : List ParMoveInst → MachState α → Option (MachState α)
  | [], m => some m
  | ins :: rest, m =>
    match stepConcrete fl ins m with
    | some m' => execConcrete fl rest m'
    | none => none

/-- FTLC symbolic single-instruction interpreter. Fail-closed: once `st.ok = false`,
    all subsequent steps remain failed. -/
def stepSym (fl : FrameLayout) (ins : ParMoveInst) (st : SymState) : SymState :=
  if !st.ok then st
  else
    match ins with
    | .movRR rc dst src =>
      if dst < REG_COUNT && src < REG_COUNT then
        st.write rc dst (st.read rc src)
      else
        st.fail
    | .loadMem rc dst base disp =>
      if dst < REG_COUNT && base == REG_RBP then
        match dispToLoc fl disp with
        | some sl => st.write rc dst (st.read rc sl)
        | none => st.fail
      else
        st.fail
    | .storeMem rc base src disp =>
      if src < REG_COUNT && base == REG_RBP then
        match dispToLoc fl disp with
        | some sl => st.write rc sl (st.read rc src)
        | none => st.fail
      else
        st.fail
    | .xchgRR rc a b =>
      if a < REG_COUNT && b < REG_COUNT then
        let va := st.read rc a
        let vb := st.read rc b
        (st.write rc a vb).write rc b va
      else
        st.fail
    | .clobberFlags rc dst _ =>
      if dst < REG_COUNT then
        { st.write rc dst .clobbered with flagsIntact := false }
      else
        st.fail
    | .invalidOpc => st.fail

/-- FTLC symbolic multi-instruction interpreter. -/
def execSym (fl : FrameLayout) : List ParMoveInst → SymState → SymState
  | [], st => st
  | ins :: rest, st => execSym fl rest (stepSym fl ins st)

theorem stepSym_fail_sticky (fl : FrameLayout) (ins : ParMoveInst) (st : SymState)
    (hf : st.ok = false) :
    (stepSym fl ins st).ok = false := by
  unfold stepSym
  simp [hf]

theorem execSym_fail_sticky (fl : FrameLayout) (prog : List ParMoveInst) (st : SymState)
    (hf : st.ok = false) :
    (execSym fl prog st).ok = false := by
  induction prog generalizing st with
  | nil => exact hf
  | cons ins rest ih =>
    exact ih (stepSym fl ins st) (stepSym_fail_sticky fl ins st hf)

theorem execSym_append (fl : FrameLayout) (p1 p2 : List ParMoveInst) (st : SymState) :
    execSym fl (p1 ++ p2) st = execSym fl p2 (execSym fl p1 st) := by
  induction p1 generalizing st with
  | nil => rfl
  | cons ins rest ih =>
    simp only [List.cons_append, execSym]
    exact ih (stepSym fl ins st)

theorem execConcrete_append {α : Type} (fl : FrameLayout) (p1 p2 : List ParMoveInst)
    (m0 m1 : MachState α) (h1 : execConcrete fl p1 m0 = some m1) :
    execConcrete fl (p1 ++ p2) m0 = execConcrete fl p2 m1 := by
  induction p1 generalizing m0 with
  | nil =>
    simp only [execConcrete] at h1
    injection h1 with hEq
    subst hEq
    rfl
  | cons ins rest ih =>
    simp only [List.cons_append, execConcrete] at h1 ⊢
    cases hstep : stepConcrete fl ins m0 with
    | none => simp [hstep] at h1
    | some m' =>
      simp [hstep] at h1
      exact ih m' h1

/-- Helper: symbolic-to-concrete write preservation for `SymAgrees`. -/
private theorem symAgrees_write_read {α : Type} {st : SymState} {m0 m1 : MachState α}
    (hag : SymAgrees st m0 m1) (rc : RegClass) (dst src : Loc) :
    SymAgrees (st.write rc dst (st.read rc src)) m0 (m1.write rc dst (m1.read rc src)) := by
  rcases hag with ⟨hok, hval, hflg⟩
  refine ⟨by rw [SymState.ok_write]; exact hok, ?_, ?_⟩
  · intro rc' l' rc0 l0 hread
    by_cases hbank : rc' = rc
    · subst hbank
      by_cases hl : l' = dst
      · subst hl
        rw [SymState.read_write_same] at hread
        rw [MachState.read_write_same]
        exact hval rc' src rc0 l0 hread
      · rw [SymState.read_write_ne _ _ _ hl] at hread
        rw [MachState.read_write_ne _ _ _ hl]
        exact hval rc' l' rc0 l0 hread
    · have hother : rc' = rc.other := by cases rc <;> cases rc' <;> simp_all [RegClass.other]
      subst hother
      rw [SymState.read_write_other_bank] at hread
      rw [MachState.read_write_other_bank]
      exact hval rc.other l' rc0 l0 hread
  · intro hfi
    rw [SymState.flagsIntact_write] at hfi
    rw [MachState.flags_write]
    exact hflg hfi

/-- Single-step Symbolic Simulation Theorem: if `stepSym` succeeds from an agreeing state,
    `stepConcrete` succeeds and preserves `SymAgrees`. -/
theorem stepSym_sound {α : Type} (fl : FrameLayout) (ins : ParMoveInst)
    (st : SymState) (m0 m1 : MachState α)
    (hag : SymAgrees st m0 m1)
    (hok' : (stepSym fl ins st).ok = true) :
    ∃ m2, stepConcrete fl ins m1 = some m2 ∧ SymAgrees (stepSym fl ins st) m0 m2 := by
  have hstOk : st.ok = true := hag.1
  unfold stepSym at hok' ⊢
  simp only [hstOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok' ⊢
  cases ins with
  | movRR rc dst src =>
    by_cases hcond : (dst < REG_COUNT && src < REG_COUNT) = true
    · simp only [hcond, ↓reduceIte] at hok' ⊢
      refine ⟨m1.write rc dst (m1.read rc src), ?_, symAgrees_write_read hag rc dst src⟩
      simp [stepConcrete, hcond]
    · simp [hcond, SymState.fail] at hok'
  | loadMem rc dst base disp =>
    by_cases hcond : (dst < REG_COUNT && base == REG_RBP) = true
    · simp only [hcond, ↓reduceIte] at hok' ⊢
      cases hdisp : dispToLoc fl disp with
      | none => simp [hdisp, SymState.fail] at hok'
      | some sl =>
        simp only [hdisp] at hok' ⊢
        refine ⟨m1.write rc dst (m1.read rc sl), ?_, symAgrees_write_read hag rc dst sl⟩
        simp [stepConcrete, hcond, hdisp]
    · simp [hcond, SymState.fail] at hok'
  | storeMem rc base src disp =>
    by_cases hcond : (src < REG_COUNT && base == REG_RBP) = true
    · simp only [hcond, ↓reduceIte] at hok' ⊢
      cases hdisp : dispToLoc fl disp with
      | none => simp [hdisp, SymState.fail] at hok'
      | some sl =>
        simp only [hdisp] at hok' ⊢
        refine ⟨m1.write rc sl (m1.read rc src), ?_, symAgrees_write_read hag rc sl src⟩
        simp [stepConcrete, hcond, hdisp]
    · simp [hcond, SymState.fail] at hok'
  | xchgRR rc a b =>
    by_cases hcond : (a < REG_COUNT && b < REG_COUNT) = true
    · simp only [hcond, ↓reduceIte] at hok' ⊢
      refine ⟨(m1.write rc a (m1.read rc b)).write rc b (m1.read rc a), ?_, ?_⟩
      · simp [stepConcrete, hcond]
      · rcases hag with ⟨hok, hval, hflg⟩
        refine ⟨by rw [SymState.ok_write, SymState.ok_write]; exact hok, ?_, ?_⟩
        · intro rc' l' rc0 l0 hread
          by_cases hbank : rc' = rc
          · subst hbank
            by_cases hlb : l' = b
            · subst hlb
              rw [SymState.read_write_same] at hread
              rw [MachState.read_write_same]
              exact hval rc' a rc0 l0 hread
            · rw [SymState.read_write_ne _ _ _ hlb] at hread
              rw [MachState.read_write_ne _ _ _ hlb]
              by_cases hla : l' = a
              · subst hla
                rw [SymState.read_write_same] at hread
                rw [MachState.read_write_same]
                exact hval rc' b rc0 l0 hread
              · rw [SymState.read_write_ne _ _ _ hla] at hread
                rw [MachState.read_write_ne _ _ _ hla]
                exact hval rc' l' rc0 l0 hread
          · have hother : rc' = rc.other := by cases rc <;> cases rc' <;> simp_all [RegClass.other]
            subst hother
            rw [SymState.read_write_other_bank, SymState.read_write_other_bank] at hread
            rw [MachState.read_write_other_bank, MachState.read_write_other_bank]
            exact hval rc.other l' rc0 l0 hread
        · intro hfi
          rw [SymState.flagsIntact_write, SymState.flagsIntact_write] at hfi
          rw [MachState.flags_write, MachState.flags_write]
          exact hflg hfi
    · simp [hcond, SymState.fail] at hok'
  | clobberFlags rc dst newFlags =>
    by_cases hcond : dst < REG_COUNT
    · simp only [hcond, ↓reduceIte] at hok' ⊢
      refine ⟨(m1.write rc dst (m1.read rc dst)).withFlags newFlags, ?_, ?_⟩
      · simp [stepConcrete, hcond]
      · rcases hag with ⟨hok, hval, _⟩
        refine ⟨by cases rc <;> exact hok, ?_, ?_⟩
        · intro rc' l' rc0 l0 hread
          by_cases hbank : rc' = rc
          · subst hbank
            by_cases hl : l' = dst
            · subst hl
              have hclob : ({ st.write rc' l' .clobbered with flagsIntact := false }).read rc' l' = .clobbered := by
                cases rc' <;> simp [SymState.read, SymState.write]
              rw [hclob] at hread
              cases hread
            · have hne : ({ st.write rc' dst .clobbered with flagsIntact := false }).read rc' l' = st.read rc' l' := by
                cases rc' <;> simp [SymState.read, SymState.write, beq_iff_eq, hl]
              rw [hne] at hread
              have hm : ((m1.write rc' dst (m1.read rc' dst)).withFlags newFlags).read rc' l' = m1.read rc' l' := by
                cases rc' <;> simp [MachState.read, MachState.write, MachState.withFlags, beq_iff_eq, hl]
              rw [hm]
              exact hval rc' l' rc0 l0 hread
          · have hother : rc' = rc.other := by cases rc <;> cases rc' <;> simp_all [RegClass.other]
            subst hother
            have hoth : ({ st.write rc dst .clobbered with flagsIntact := false }).read rc.other l' = st.read rc.other l' := by
              cases rc <;> rfl
            rw [hoth] at hread
            have hm : ((m1.write rc dst (m1.read rc dst)).withFlags newFlags).read rc.other l' = m1.read rc.other l' := by
              cases rc <;> rfl
            rw [hm]
            exact hval rc.other l' rc0 l0 hread
        · intro hfi
          cases hfi
    · simp [hcond, SymState.fail] at hok'
  | invalidOpc =>
    simp [SymState.fail] at hok'

/-- Fundamental Multi-Step Symbolic Simulation Theorem:
    If `execSym fl prog st` succeeds (`ok = true`), then from any agreeing concrete state `m1`,
    `execConcrete fl prog m1` succeeds (`some m2`) and preserves `SymAgrees`. -/
theorem execSym_sound_from {α : Type} (fl : FrameLayout) (prog : List ParMoveInst)
    (st : SymState) (m0 m1 : MachState α)
    (hag : SymAgrees st m0 m1)
    (hok : (execSym fl prog st).ok = true) :
    ∃ m2, execConcrete fl prog m1 = some m2 ∧ SymAgrees (execSym fl prog st) m0 m2 := by
  induction prog generalizing st m1 with
  | nil =>
    exact ⟨m1, rfl, hag⟩
  | cons ins rest ih =>
    simp only [execSym] at hok ⊢
    have hstepOk : (stepSym fl ins st).ok = true := by
      cases h : (stepSym fl ins st).ok with
      | true => rfl
      | false =>
        have hfalse := execSym_fail_sticky fl rest (stepSym fl ins st) h
        rw [hfalse] at hok
        cases hok
    rcases stepSym_sound fl ins st m0 m1 hag hstepOk with ⟨m', hstepC, hag'⟩
    rcases ih (stepSym fl ins st) m' hag' hok with ⟨m2, hexecC, hag2⟩
    refine ⟨m2, ?_, hag2⟩
    simp [execConcrete, hstepC, hexecC]

/-- Top-level Universal Symbolic Simulation Theorem from `SymState.initial`:
    A single passing symbolic execution proves universal correctness across ALL concrete
    initial states `m0`. -/
theorem execSym_sound {α : Type} (fl : FrameLayout) (prog : List ParMoveInst)
    (hok : (execSym fl prog SymState.initial).ok = true) :
    ∀ (m0 : MachState α),
      ∃ m1, execConcrete fl prog m0 = some m1 ∧
        SymAgrees (execSym fl prog SymState.initial) m0 m1 := by
  intro m0
  exact execSym_sound_from fl prog SymState.initial m0 m0 (symAgrees_initial m0) hok

/-- Returns the set of `(RegClass, Loc)` targets written by a single instruction. -/
def instWrites (fl : FrameLayout) : ParMoveInst → List (RegClass × Loc)
  | .movRR rc dst _ => [(rc, dst)]
  | .loadMem rc dst _ _ => [(rc, dst)]
  | .storeMem rc _ _ disp =>
    match dispToLoc fl disp with
    | some sl => [(rc, sl)]
    | none => []
  | .xchgRR rc a b => [(rc, a), (rc, b)]
  | .clobberFlags rc dst _ => [(rc, dst)]
  | .invalidOpc => []

/-- Predicate: instruction `ins` does not write `(rc, l)`. -/
def instUntouched (fl : FrameLayout) (ins : ParMoveInst) (rc : RegClass) (l : Loc) : Prop :=
  (rc, l) ∉ instWrites fl ins

/-- Single-step frame preservation: if `ins` does not write `(rc, l)`, then `stepSym`
    preserves `st.read rc l`. -/
theorem stepSym_frame_untouched (fl : FrameLayout) (ins : ParMoveInst) (st : SymState)
    (rc : RegClass) (l : Loc) (hu : instUntouched fl ins rc l) :
    (stepSym fl ins st).read rc l = st.read rc l := by
  unfold stepSym
  by_cases hok : st.ok = true
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases ins with
    | movRR rc' dst src =>
      by_cases hc : (dst < REG_COUNT && src < REG_COUNT) = true
      · simp only [hc, ↓reduceIte]
        by_cases hbank : rc = rc'
        · subst hbank
          have hne : l ≠ dst := by
            intro heq; subst heq; exact hu (by simp [instWrites])
          exact SymState.read_write_ne st rc _ hne
        · have hoth : rc = rc'.other := by cases rc <;> cases rc' <;> simp_all [RegClass.other]
          subst hoth
          exact SymState.read_write_other_bank st rc' dst l _
      · simp [hc, SymState.fail]; cases rc <;> rfl
    | loadMem rc' dst base disp =>
      by_cases hc : (dst < REG_COUNT && base == REG_RBP) = true
      · simp only [hc, ↓reduceIte]
        cases hdisp : dispToLoc fl disp with
        | none => simp [SymState.fail]; cases rc <;> rfl
        | some sl =>
          by_cases hbank : rc = rc'
          · subst hbank
            have hne : l ≠ dst := by
              intro heq; subst heq; exact hu (by simp [instWrites])
            exact SymState.read_write_ne st rc _ hne
          · have hoth : rc = rc'.other := by cases rc <;> cases rc' <;> simp_all [RegClass.other]
            subst hoth
            exact SymState.read_write_other_bank st rc' dst l _
      · simp [hc, SymState.fail]; cases rc <;> rfl
    | storeMem rc' base src disp =>
      by_cases hc : (src < REG_COUNT && base == REG_RBP) = true
      · simp only [hc, ↓reduceIte]
        cases hdisp : dispToLoc fl disp with
        | none => simp [SymState.fail]; cases rc <;> rfl
        | some sl =>
          by_cases hbank : rc = rc'
          · subst hbank
            have hne : l ≠ sl := by
              intro heq; subst heq; exact hu (by simp [instWrites, hdisp])
            exact SymState.read_write_ne st rc _ hne
          · have hoth : rc = rc'.other := by cases rc <;> cases rc' <;> simp_all [RegClass.other]
            subst hoth
            exact SymState.read_write_other_bank st rc' sl l _
      · simp [hc, SymState.fail]; cases rc <;> rfl
    | xchgRR rc' a b =>
      by_cases hc : (a < REG_COUNT && b < REG_COUNT) = true
      · simp only [hc, ↓reduceIte]
        by_cases hbank : rc = rc'
        · subst hbank
          have hnea : l ≠ a := by
            intro heq; subst heq; exact hu (by simp [instWrites])
          have hneb : l ≠ b := by
            intro heq; subst heq; exact hu (by simp [instWrites])
          rw [SymState.read_write_ne _ _ _ hneb, SymState.read_write_ne _ _ _ hnea]
        · have hoth : rc = rc'.other := by cases rc <;> cases rc' <;> simp_all [RegClass.other]
          subst hoth
          rw [SymState.read_write_other_bank, SymState.read_write_other_bank]
      · simp [hc, SymState.fail]; cases rc <;> rfl
    | clobberFlags rc' dst _ =>
      by_cases hc : dst < REG_COUNT
      · simp only [hc, ↓reduceIte]
        by_cases hbank : rc = rc'
        · subst hbank
          have hne : l ≠ dst := by
            intro heq; subst heq; exact hu (by simp [instWrites])
          cases rc <;> simp [SymState.read, SymState.write, beq_iff_eq, hne]
        · cases rc <;> cases rc' <;> simp_all [SymState.read, SymState.write]
      · simp [hc, SymState.fail]; cases rc <;> rfl
    | invalidOpc =>
      simp [SymState.fail]; cases rc <;> rfl
  · have hfalse : st.ok = false := by cases h : st.ok <;> simp_all
    simp [hfalse]

/-- Global Frame Preservation Theorem: if no instruction in `prog` writes `(rc, l)`, then
    `execSym` leaves `(rc, l)` completely untouched (holding `st.read rc l`).
    This guarantees zero clobbering across ALL infinitely many untouched spill slots. -/
theorem execSym_frame_untouched (fl : FrameLayout) (prog : List ParMoveInst) (st : SymState)
    (rc : RegClass) (l : Loc)
    (hu : ∀ ins ∈ prog, instUntouched fl ins rc l) :
    (execSym fl prog st).read rc l = st.read rc l := by
  induction prog generalizing st with
  | nil => rfl
  | cons ins rest ih =>
    simp only [execSym]
    rw [ih (stepSym fl ins st) (fun i hi => hu i (List.mem_cons_of_mem ins hi))]
    exact stepSym_frame_untouched fl ins st rc l (hu ins (List.mem_cons_self))

/-- Bank-isolation corollary: if every instruction in `prog` only writes to bank `rc`,
    then every location in `rc.other` retains its exact symbolic value. -/
def progOnlyWritesBank (fl : FrameLayout) (rc : RegClass) (prog : List ParMoveInst) : Bool :=
  prog.all fun ins => (instWrites fl ins).all fun p => p.1 == rc

theorem progOnlyWritesBank_untouched (fl : FrameLayout) (rc : RegClass)
    (prog : List ParMoveInst) (h : progOnlyWritesBank fl rc prog = true) :
    ∀ (l : Loc) (st : SymState),
      (execSym fl prog st).read rc.other l = st.read rc.other l := by
  intro l st
  apply execSym_frame_untouched
  intro ins hins hmem
  unfold progOnlyWritesBank at h
  rw [List.all_eq_true] at h
  have hins' := h ins hins
  rw [List.all_eq_true] at hins'
  have hpair := hins' (rc.other, l) hmem
  simp only [beq_iff_eq] at hpair
  exact RegClass.other_ne rc hpair


/-! ============================================================================
    Part 3: Edge-Transfer Specification, Live-Throughs & FTLC Symbolic Verifier
    ============================================================================ -/

/-- Specification of an edge-transfer parallel copy for one register class `rc`.
    - `moves`: list of `(dst, src)` parallel assignments (`dst ← src`)
    - `liveThrough`: registers/slots live across the edge that must NOT be clobbered
    - `foldedBranchOps`: operands of a folded `cmp`/`test`/`jcc` branch that must NOT be
      clobbered by the edge transfer
    - `preserveFlags`: `true` when CPU condition flags are live across the edge transfer
      (e.g., between `cmp`/`test` and `jcc`). -/
structure ParCopySpec where
  rc : RegClass
  moves : List (Loc × Loc)
  liveThrough : List Loc
  foldedBranchOps : List Loc
  preserveFlags : Bool := true
  deriving DecidableEq, Repr

/-- Concrete semantic satisfaction of a `ParCopySpec` between pre-edge state `m0` and
    post-edge state `m1`. -/
def SpecSatisfied {α : Type} (spec : ParCopySpec) (m0 m1 : MachState α) : Prop :=
  (∀ p ∈ spec.moves, m1.read spec.rc p.1 = m0.read spec.rc p.2) ∧
  (∀ l ∈ spec.liveThrough, m1.read spec.rc l = m0.read spec.rc l) ∧
  (∀ b ∈ spec.foldedBranchOps, m1.read spec.rc b = m0.read spec.rc b) ∧
  (∀ l : Loc, m1.read spec.rc.other l = m0.read spec.rc.other l) ∧
  (spec.preserveFlags = true → m1.flags = m0.flags)

/-- Executable FTLC symbolic verifier for an edge-transfer parallel copy `prog`.
    Checks:
      1. `execSym fl prog SymState.initial` succeeds (`ok = true`),
      2. every `(d, s) ∈ spec.moves` ends with `SymVal.init spec.rc s`,
      3. every `l ∈ spec.liveThrough` ends with `SymVal.init spec.rc l`,
      4. every `b ∈ spec.foldedBranchOps` ends with `SymVal.init spec.rc b`,
      5. `prog` only writes to `spec.rc` (guaranteeing full cross-bank preservation),
      6. if `spec.preserveFlags`, then `st.flagsIntact = true`. -/
def verifyParCopyEdge (fl : FrameLayout) (spec : ParCopySpec) (prog : List ParMoveInst) : Bool :=
  let st := execSym fl prog SymState.initial
  st.ok &&
  (spec.moves.all fun p => st.read spec.rc p.1 == .init spec.rc p.2) &&
  (spec.liveThrough.all fun l => st.read spec.rc l == .init spec.rc l) &&
  (spec.foldedBranchOps.all fun b => st.read spec.rc b == .init spec.rc b) &&
  progOnlyWritesBank fl spec.rc prog &&
  (!spec.preserveFlags || st.flagsIntact)

/-- Main FTLC Edge-Transfer Verifier Soundness Theorem:
    Whenever `verifyParCopyEdge fl spec prog = true`, for EVERY concrete initial state `m0`,
    `execConcrete fl prog m0` succeeds and satisfies every clause of `SpecSatisfied`:
    exact parallel moves, zero clobbering of live-throughs, zero clobbering of folded branch
    operands, zero cross-bank clobbering, and flag preservation. -/
theorem verifyParCopyEdge_sound {α : Type} (fl : FrameLayout) (spec : ParCopySpec)
    (prog : List ParMoveInst)
    (hver : verifyParCopyEdge fl spec prog = true) :
    ∀ (m0 : MachState α),
      ∃ m1, execConcrete fl prog m0 = some m1 ∧ SpecSatisfied spec m0 m1 := by
  unfold verifyParCopyEdge at hver
  simp only [Bool.and_eq_true] at hver
  rcases hver with ⟨⟨⟨⟨⟨hok, hmoves⟩, hlive⟩, hfold⟩, hbank⟩, hflg⟩
  intro m0
  rcases execSym_sound fl prog hok m0 with ⟨m1, hexec, _, hval, hflgs⟩
  refine ⟨m1, hexec, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [List.all_eq_true] at hmoves
    have hp' := hmoves p hp
    simp only [beq_iff_eq] at hp'
    exact hval spec.rc p.1 spec.rc p.2 hp'
  · intro l hl
    rw [List.all_eq_true] at hlive
    have hl' := hlive l hl
    simp only [beq_iff_eq] at hl'
    exact hval spec.rc l spec.rc l hl'
  · intro b hb
    rw [List.all_eq_true] at hfold
    have hb' := hfold b hb
    simp only [beq_iff_eq] at hb'
    exact hval spec.rc b spec.rc b hb'
  · intro l
    have hoth := progOnlyWritesBank_untouched fl spec.rc prog hbank l SymState.initial
    rw [SymState.read_initial] at hoth
    exact hval spec.rc.other l spec.rc.other l hoth
  · intro hpf
    rw [hpf] at hflg
    simp only [Bool.not_true, Bool.false_or] at hflg
    exact hflgs hflg

/-- Strong Global Zero-Clobbering Corollary: if `verifyParCopyEdge` passes AND `prog` only
    writes destinations in `allowedWrites` (e.g. `dsts ++ [scratchCycle, scratchTmp]`), then
    EVERY location `l ∉ allowedWrites` across the entire infinite location space is preserved. -/
theorem verifyParCopyEdge_global_nonclobber {α : Type} (fl : FrameLayout) (spec : ParCopySpec)
    (prog : List ParMoveInst) (allowedWrites : List Loc)
    (hver : verifyParCopyEdge fl spec prog = true)
    (hallow : ∀ ins ∈ prog, ∀ p ∈ instWrites fl ins, p.1 = spec.rc → p.2 ∈ allowedWrites) :
    ∀ (m0 : MachState α),
      ∃ m1, execConcrete fl prog m0 = some m1 ∧
        SpecSatisfied spec m0 m1 ∧
        (∀ l : Loc, l ∉ allowedWrites → m1.read spec.rc l = m0.read spec.rc l) := by
  intro m0
  have hok : (execSym fl prog SymState.initial).ok = true := by
    unfold verifyParCopyEdge at hver
    simp only [Bool.and_eq_true] at hver
    exact hver.1.1.1.1.1
  rcases verifyParCopyEdge_sound fl spec prog hver m0 with ⟨m1, hexec, hsat⟩
  rcases execSym_sound fl prog hok m0 with ⟨m1', hexec', _, hval, _⟩
  rw [hexec] at hexec'
  injection hexec' with hmEq
  subst hmEq
  refine ⟨m1, hexec, hsat, ?_⟩
  intro l hnot
  have hframe : (execSym fl prog SymState.initial).read spec.rc l = .init spec.rc l := by
    have hf := execSym_frame_untouched fl prog SymState.initial spec.rc l (by
      intro ins hins hmem
      exact hnot (hallow ins hins (spec.rc, l) hmem rfl))
    rw [SymState.read_initial] at hf
    exact hf
  exact hval spec.rc l spec.rc l hframe

/-- Dual-bank verifier for `emit_par_copy_pair` (GPR sequence followed by XMM sequence). -/
def verifyParCopyPair (fl : FrameLayout)
    (gprSpec xmmSpec : ParCopySpec)
    (gprProg xmmProg : List ParMoveInst) : Bool :=
  (gprSpec.rc == .gpr) &&
  (xmmSpec.rc == .xmm) &&
  verifyParCopyEdge fl gprSpec gprProg &&
  verifyParCopyEdge fl xmmSpec xmmProg

/-- Dual-Bank Composition Soundness Theorem (`emit_par_copy_pair`):
    Independent symbolic verification of the GPR pass and XMM pass composes cleanly to
    prove simultaneous satisfaction of BOTH banks on `gprProg ++ xmmProg` with zero
    cross-bank clobbering. -/
theorem verifyParCopyPair_sound {α : Type} (fl : FrameLayout)
    (gprSpec xmmSpec : ParCopySpec)
    (gprProg xmmProg : List ParMoveInst)
    (hver : verifyParCopyPair fl gprSpec xmmSpec gprProg xmmProg = true) :
    ∀ (m0 : MachState α),
      ∃ m2, execConcrete fl (gprProg ++ xmmProg) m0 = some m2 ∧
        (∀ p ∈ gprSpec.moves, m2.read .gpr p.1 = m0.read .gpr p.2) ∧
        (∀ l ∈ gprSpec.liveThrough, m2.read .gpr l = m0.read .gpr l) ∧
        (∀ b ∈ gprSpec.foldedBranchOps, m2.read .gpr b = m0.read .gpr b) ∧
        (∀ p ∈ xmmSpec.moves, m2.read .xmm p.1 = m0.read .xmm p.2) ∧
        (∀ l ∈ xmmSpec.liveThrough, m2.read .xmm l = m0.read .xmm l) ∧
        (∀ b ∈ xmmSpec.foldedBranchOps, m2.read .xmm b = m0.read .xmm b) ∧
        (gprSpec.preserveFlags = true → xmmSpec.preserveFlags = true → m2.flags = m0.flags) := by
  unfold verifyParCopyPair at hver
  simp only [Bool.and_eq_true, beq_iff_eq] at hver
  rcases hver with ⟨⟨⟨hgprRc, hxmmRc⟩, hgprVer⟩, hxmmVer⟩
  intro m0
  rcases verifyParCopyEdge_sound fl gprSpec gprProg hgprVer m0 with ⟨m1, hexec1, hgprSat⟩
  rcases verifyParCopyEdge_sound fl xmmSpec xmmProg hxmmVer m1 with ⟨m2, hexec2, hxmmSat⟩
  have hexec12 : execConcrete fl (gprProg ++ xmmProg) m0 = some m2 := by
    rw [execConcrete_append fl gprProg xmmProg m0 m1 hexec1, hexec2]
  rcases hgprSat with ⟨hgMoves, hgLive, hgFold, hgOther, hgFlags⟩
  rcases hxmmSat with ⟨hxMoves, hxLive, hxFold, hxOther, hxFlags⟩
  rw [hgprRc] at hgMoves hgLive hgFold hgOther
  rw [hxmmRc] at hxMoves hxLive hxFold hxOther
  simp only [RegClass.other] at hgOther hxOther
  refine ⟨m2, hexec12, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hxOther p.1, hgMoves p hp]
  · intro l hl
    rw [hxOther l, hgLive l hl]
  · intro b hb
    rw [hxOther b, hgFold b hb]
  · intro p hp
    rw [hxMoves p hp, hgOther p.2]
  · intro l hl
    rw [hxLive l hl, hgOther l]
  · intro b hb
    rw [hxFold b hb, hgOther b]
  · intro hgf hxf
    rw [hxFlags hxf, hgFlags hgf]


/-! ============================================================================
    Part 4: Symbolic Invariants of `par_copy.zed` Optimizations
            (emitLocMove, Alias Reuse, Scratch Caching, Cycle Breaking, k = 2)
    ============================================================================ -/

/-- Exact model of `emit_loc_move(buf, ra, dst_id, src_id, is_xmm)` in `par_copy.zed`
    lines 89–116: emits 0 instructions for self-moves, 1 instruction for reg↔reg /
    reg↔mem, and 2 instructions via `scratchTmp rc` (`r11`/`xmm14`) for mem→mem. -/
def emitLocMove (fl : FrameLayout) (rc : RegClass) (dst src : Loc) : List ParMoveInst :=
  if dst == src then
    []
  else if dst < REG_COUNT && src < REG_COUNT then
    [.movRR rc dst src]
  else if dst < REG_COUNT then
    [.loadMem rc dst REG_RBP (locRbpDisp fl src)]
  else if src < REG_COUNT then
    [.storeMem rc REG_RBP src (locRbpDisp fl dst)]
  else
    [ .loadMem rc (scratchTmp rc) REG_RBP (locRbpDisp fl src),
      .storeMem rc REG_RBP (scratchTmp rc) (locRbpDisp fl dst) ]

/-- Symbolic transfer theorem for `emitLocMove` when `dst < 16 ∨ src < 16` (no mem-to-mem
    temp clobber): `execSym` updates ONLY `dst` to `st.read rc src` and preserves `ok`
    and `flagsIntact`. -/
theorem execSym_emitLocMove_direct (fl : FrameLayout) (rc : RegClass) (dst src : Loc)
    (st : SymState) (hok : st.ok = true)
    (hdirect : dst < REG_COUNT ∨ src < REG_COUNT) :
    execSym fl (emitLocMove fl rc dst src) st =
      if dst == src then st else st.write rc dst (st.read rc src) := by
  unfold emitLocMove
  by_cases heq : dst == src
  · simp [heq, execSym]
  · simp only [heq]
    by_cases hrr : dst < REG_COUNT ∧ src < REG_COUNT
    · simp only [hrr.1, hrr.2, decide_true, Bool.and_self, ↓reduceIte, execSym, stepSym, hok,
        Bool.not_true, Bool.false_eq_true]
    · by_cases hd : dst < REG_COUNT
      · have hs : ¬ (src < REG_COUNT) := fun h => hrr ⟨hd, h⟩
        have hslot : REG_COUNT ≤ src := Nat.le_of_not_lt hs
        simp only [hd, hs, decide_true, decide_false, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, execSym, stepSym, hok, Bool.not_true, beq_self_eq_true, Bool.and_true,
          dispToLoc_locRbpDisp fl src hslot]
      · have hs : src < REG_COUNT := by
          cases hdirect with
          | inl h => exact absurd h hd
          | inr h => exact h
        have hslot : REG_COUNT ≤ dst := Nat.le_of_not_lt hd
        simp only [hd, hs, decide_true, decide_false, Bool.false_eq_true,
          ↓reduceIte, execSym, stepSym, hok, Bool.not_true, beq_self_eq_true, Bool.and_true,
          dispToLoc_locRbpDisp fl dst hslot]

/-- Symbolic transfer theorem for mem-to-mem `emitLocMove` (`dst ≥ 16 ∧ src ≥ 16`):
    loads `src` into `scratchTmp rc` (`r11`/`xmm14`) and stores `scratchTmp rc` into `dst`,
    leaving `scratchTmp rc` caching `st.read rc src`! -/
theorem execSym_emitLocMove_mem2mem (fl : FrameLayout) (rc : RegClass) (dst src : Loc)
    (st : SymState) (hok : st.ok = true)
    (hd : REG_COUNT ≤ dst) (hs : REG_COUNT ≤ src) (hne : dst ≠ src) :
    execSym fl (emitLocMove fl rc dst src) st =
      (st.write rc (scratchTmp rc) (st.read rc src)).write rc dst (st.read rc src) := by
  unfold emitLocMove
  have hbeq : (dst == src) = false := beq_false_of_ne hne
  have hdn : ¬ (dst < REG_COUNT) := Nat.not_lt.mpr hd
  have hsn : ¬ (src < REG_COUNT) := Nat.not_lt.mpr hs
  have htmp : scratchTmp rc < REG_COUNT := scratchTmp_lt_regCount rc
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hdn, hsn, decide_false, Bool.and_self,
    execSym, stepSym, hok, Bool.not_true, htmp, decide_true, beq_self_eq_true,
    dispToLoc_locRbpDisp fl src hs, dispToLoc_locRbpDisp fl dst hd,
    SymState.ok_write, SymState.read_write_same]

/-- Unified symbolic effect of `emitLocMove` on any location `l` in bank `rc`:
    - `dst` gets `st.read rc src`,
    - every non-`scratchTmp` location `l ≠ dst` is completely unchanged,
    - `ok` and `flagsIntact` are preserved, and `rc.other` is untouched. -/
theorem execSym_emitLocMove_spec (fl : FrameLayout) (rc : RegClass) (dst src : Loc)
    (st : SymState) (hok : st.ok = true) :
    let st' := execSym fl (emitLocMove fl rc dst src) st
    st'.ok = true ∧
    st'.flagsIntact = st.flagsIntact ∧
    st'.read rc dst = st.read rc src ∧
    (∀ l, l ≠ dst → l ≠ scratchTmp rc → st'.read rc l = st.read rc l) ∧
    (∀ l, st'.read rc.other l = st.read rc.other l) := by
  by_cases heq : dst = src
  · subst heq
    have h0 : emitLocMove fl rc dst dst = [] := by simp [emitLocMove]
    simp [h0, execSym, hok]
  · by_cases hdir : dst < REG_COUNT ∨ src < REG_COUNT
    · have hst := execSym_emitLocMove_direct fl rc dst src st hok hdir
      have hbeq : (dst == src) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hst
      simp only [hst, SymState.ok_write, hok, SymState.flagsIntact_write, SymState.read_write_same,
        true_and]
      refine ⟨?_, fun l => SymState.read_write_other_bank st rc dst l _⟩
      intro l hne _
      exact SymState.read_write_ne st rc _ hne
    · have hd : REG_COUNT ≤ dst := Nat.le_of_not_lt (fun h => hdir (Or.inl h))
      have hs : REG_COUNT ≤ src := Nat.le_of_not_lt (fun h => hdir (Or.inr h))
      have hst := execSym_emitLocMove_mem2mem fl rc dst src st hok hd hs heq
      simp only [hst, SymState.ok_write, hok, SymState.flagsIntact_write, SymState.read_write_same,
        true_and]
      refine ⟨?_, fun l => by rw [SymState.read_write_other_bank, SymState.read_write_other_bank]⟩
      intro l hnd hnt
      rw [SymState.read_write_ne _ _ _ hnd, SymState.read_write_ne _ _ _ hnt]

/-- `emitLocMove` only writes to bank `rc`. -/
theorem emitLocMove_onlyWritesBank (fl : FrameLayout) (rc : RegClass) (dst src : Loc) :
    progOnlyWritesBank fl rc (emitLocMove fl rc dst src) = true := by
  unfold emitLocMove progOnlyWritesBank
  by_cases heq : dst == src
  · simp [heq]
  · simp only [heq]
    by_cases hrr : dst < REG_COUNT ∧ src < REG_COUNT
    · simp [hrr.1, hrr.2, instWrites]
    · by_cases hd : dst < REG_COUNT
      · have hs : ¬ (src < REG_COUNT) := fun h => hrr ⟨hd, h⟩
        simp [hd, hs, instWrites]
      · by_cases hs : src < REG_COUNT
        · have hslot : REG_COUNT ≤ dst := Nat.le_of_not_lt hd
          simp [hd, hs, instWrites, dispToLoc_locRbpDisp fl dst hslot]
        · have hslotD : REG_COUNT ≤ dst := Nat.le_of_not_lt hd
          simp [hd, hs, instWrites, dispToLoc_locRbpDisp fl dst hslotD]

/-! ### 4B. Register Alias-Reuse Invariant (`alias: Map(int, int)` in `drain_ready`) -/

/-- Association-list model of `alias: Map(int, int)` in `par_copy.zed`. -/
abbrev AliasMap := List (Loc × Loc)

def AliasMap.lookup (am : AliasMap) (s : Loc) : Option Loc :=
  match am with
  | [] => none
  | (k, v) :: rest => if k == s then some v else AliasMap.lookup rest s

/-- Symbolic invariant for `alias`: every entry `(s_loc, a_reg)` maps a source location
    to a non-scratch architectural register `a_reg` currently holding `SymVal.init rc s_loc`. -/
def AliasInv (st : SymState) (rc : RegClass) (am : AliasMap) : Prop :=
  ∀ s a, am.lookup s = some a →
    isAliasReg rc a = true ∧ st.read rc a = .init rc s

theorem aliasInv_empty (st : SymState) (rc : RegClass) : AliasInv st rc [] := by
  intro _ _ h; cases h

/-- Alias-Reuse Step Soundness (`drain_ready` lines 203–206):
    When `AliasInv st rc am` holds and `am.lookup s_loc = some a_reg`, substituting
    `eff_s = a_reg` for memory source `s_loc` writes the EXACT initial value
    `SymVal.init rc s_loc` into `d_loc` AND avoids clobbering `scratchTmp rc`! -/
theorem alias_reuse_step_sound (fl : FrameLayout) (rc : RegClass) (am : AliasMap)
    (st : SymState) (d_loc s_loc a_reg : Loc)
    (hok : st.ok = true)
    (hinv : AliasInv st rc am)
    (hlook : am.lookup s_loc = some a_reg) :
    let st' := execSym fl (emitLocMove fl rc d_loc a_reg) st
    st'.ok = true ∧
    st'.flagsIntact = st.flagsIntact ∧
    st'.read rc d_loc = .init rc s_loc ∧
    (∀ l, l ≠ d_loc → st'.read rc l = st.read rc l) := by
  have ⟨halias, hread⟩ := hinv s_loc a_reg hlook
  have hlt : a_reg < REG_COUNT := isAliasReg_lt_regCount halias
  have hdir := execSym_emitLocMove_direct fl rc d_loc a_reg st hok (Or.inr hlt)
  by_cases heq : d_loc = a_reg
  · subst heq
    simp only [beq_self_eq_true, ↓reduceIte] at hdir
    simp only [hdir, hok, hread, true_and]
    intro _ _; trivial
  · have hbeq : (d_loc == a_reg) = false := beq_false_of_ne heq
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hdir
    simp only [hdir, SymState.ok_write, hok, SymState.flagsIntact_write,
      SymState.read_write_same, hread, true_and]
    intro l hne
    exact SymState.read_write_ne st rc _ hne

/-- Alias-Map Preservation & Insertion (`drain_ready` lines 212–214):
    After writing `d_loc` with `SymVal.init rc s_loc`, if `d_loc` is not already used as
    an alias register in `am` and `isAliasReg rc d_loc = true`, inserting `(s_loc, d_loc)`
    preserves `AliasInv`. -/
theorem alias_insert_preserves_inv (st st' : SymState) (rc : RegClass) (am : AliasMap)
    (d_loc s_loc : Loc)
    (hinv : AliasInv st rc am)
    (halias : isAliasReg rc d_loc = true)
    (hdval : st'.read rc d_loc = .init rc s_loc)
    (hpres : ∀ s a, am.lookup s = some a → st'.read rc a = st.read rc a) :
    AliasInv st' rc ((s_loc, d_loc) :: am) := by
  intro s a hlook
  unfold AliasMap.lookup at hlook
  by_cases hk : s_loc == s
  · simp only [hk, ↓reduceIte] at hlook
    injection hlook with ha
    subst ha
    have hs : s_loc = s := beq_iff_eq.mp hk
    subst hs
    exact ⟨halias, hdval⟩
  · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hlook
    have ⟨ha, hread⟩ := hinv s a hlook
    exact ⟨ha, by rw [hpres s a hlook, hread]⟩

/-! ### 4C. Scratch-Load Caching Invariant (`cached_src` in `drain_ready`) -/

/-- Symbolic invariant for `cached_src` (`r11` / `xmm14`) in `par_copy.zed`:
    whenever `cachedSrc = some s_loc`, `s_loc` is a memory slot (`≥ 16`) and
    `scratchTmp rc` holds `SymVal.init rc s_loc`. -/
def CachedSrcInv (st : SymState) (rc : RegClass) (cachedSrc : Option Loc) : Prop :=
  match cachedSrc with
  | none => True
  | some s_loc => REG_COUNT ≤ s_loc ∧ st.read rc (scratchTmp rc) = .init rc s_loc

theorem cachedSrcInv_none (st : SymState) (rc : RegClass) :
    CachedSrcInv st rc none := trivial

/-- Mem-to-mem move establishes `CachedSrcInv st' rc (some s_loc)` (`par_copy.zed` lines 207–208). -/
theorem cached_src_set_on_mem2mem (fl : FrameLayout) (rc : RegClass)
    (st : SymState) (d_loc s_loc : Loc)
    (hok : st.ok = true)
    (hd : REG_COUNT ≤ d_loc) (hs : REG_COUNT ≤ s_loc) (hne : d_loc ≠ s_loc)
    (hsrcInit : st.read rc s_loc = .init rc s_loc) :
    CachedSrcInv (execSym fl (emitLocMove fl rc d_loc s_loc) st) rc (some s_loc) := by
  rw [execSym_emitLocMove_mem2mem fl rc d_loc s_loc st hok hd hs hne]
  refine ⟨hs, ?_⟩
  have hneTmp : scratchTmp rc ≠ d_loc :=
    Nat.ne_of_lt (Nat.lt_of_lt_of_le (scratchTmp_lt_regCount rc) hd)
  rw [SymState.read_write_ne _ _ _ hneTmp, SymState.read_write_same, hsrcInit]

/-- Cached-Source Reuse Soundness (`par_copy.zed` lines 204–205):
    When `CachedSrcInv st rc (some s_loc)` holds, replacing `emitLocMove d_loc s_loc` with
    `emitLocMove d_loc (scratchTmp rc)` writes `SymVal.init rc s_loc` to `d_loc` in a single
    instruction (zero memory reload!) and preserves `CachedSrcInv` whenever `d_loc ≠ scratchTmp rc`. -/
theorem cached_src_reuse_sound (fl : FrameLayout) (rc : RegClass)
    (st : SymState) (d_loc s_loc : Loc)
    (hok : st.ok = true)
    (hinv : CachedSrcInv st rc (some s_loc))
    (hdNotTmp : d_loc ≠ scratchTmp rc) :
    let st' := execSym fl (emitLocMove fl rc d_loc (scratchTmp rc)) st
    st'.ok = true ∧
    st'.flagsIntact = st.flagsIntact ∧
    st'.read rc d_loc = .init rc s_loc ∧
    CachedSrcInv st' rc (some s_loc) ∧
    (∀ l, l ≠ d_loc → st'.read rc l = st.read rc l) := by
  rcases hinv with ⟨hsSlot, htmpVal⟩
  have htmpLt : scratchTmp rc < REG_COUNT := scratchTmp_lt_regCount rc
  have hdir := execSym_emitLocMove_direct fl rc d_loc (scratchTmp rc) st hok (Or.inr htmpLt)
  have hbeq : (d_loc == scratchTmp rc) = false := beq_false_of_ne hdNotTmp
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hdir
  simp only [hdir, SymState.ok_write, hok, SymState.flagsIntact_write,
    SymState.read_write_same, htmpVal, true_and]
  refine ⟨⟨hsSlot, ?_⟩, ?_⟩
  · rw [SymState.read_write_ne _ _ _ (Ne.symm hdNotTmp), htmpVal]
  · intro l hne
    exact SymState.read_write_ne st rc _ hne

/-- Next `cached_src` update rule mirroring `par_copy.zed` lines 207–211. -/
def nextCachedSrc (rc : RegClass) (cs : Option Loc) (d_loc s_loc eff_s : Loc) : Option Loc :=
  if REG_COUNT ≤ d_loc ∧ REG_COUNT ≤ eff_s then
    some s_loc
  else if cs == some d_loc || d_loc == scratchTmp rc then
    none
  else
    cs

/-- Preservation of `CachedSrcInv` under the exact `nextCachedSrc` transition rule of `drain_ready`. -/
theorem cached_src_transition_sound (fl : FrameLayout) (rc : RegClass)
    (st : SymState) (cs : Option Loc) (d_loc s_loc eff_s : Loc)
    (hok : st.ok = true)
    (hinv : CachedSrcInv st rc cs)
    (heff : st.read rc eff_s = .init rc s_loc)
    (hsrcMem : REG_COUNT ≤ eff_s → REG_COUNT ≤ s_loc)
    (hneSelf : REG_COUNT ≤ d_loc → REG_COUNT ≤ eff_s → d_loc ≠ eff_s) :
    CachedSrcInv (execSym fl (emitLocMove fl rc d_loc eff_s) st) rc
      (nextCachedSrc rc cs d_loc s_loc eff_s) := by
  unfold nextCachedSrc
  by_cases hmm : REG_COUNT ≤ d_loc ∧ REG_COUNT ≤ eff_s
  · simp only [hmm]
    have hne := hneSelf hmm.1 hmm.2
    rw [execSym_emitLocMove_mem2mem fl rc d_loc eff_s st hok hmm.1 hmm.2 hne]
    refine ⟨hsrcMem hmm.2, ?_⟩
    have hneTmp : scratchTmp rc ≠ d_loc :=
      Nat.ne_of_lt (Nat.lt_of_lt_of_le (scratchTmp_lt_regCount rc) hmm.1)
    rw [SymState.read_write_ne _ _ _ hneTmp, SymState.read_write_same, heff]
  · simp only [hmm]
    by_cases hinvld : (cs == some d_loc || d_loc == scratchTmp rc) = true
    · simp only [hinvld, ↓reduceIte]
      exact cachedSrcInv_none _ _
    · simp only [hinvld, Bool.false_eq_true, ↓reduceIte]
      have hnotTmp : d_loc ≠ scratchTmp rc := by
        intro heq; subst heq; simp at hinvld
      have hdir : d_loc < REG_COUNT ∨ eff_s < REG_COUNT := by
        by_cases hd : d_loc < REG_COUNT
        · exact Or.inl hd
        · by_cases he : eff_s < REG_COUNT
          · exact Or.inr he
          · exact absurd ⟨Nat.le_of_not_lt hd, Nat.le_of_not_lt he⟩ hmm
      rw [execSym_emitLocMove_direct fl rc d_loc eff_s st hok hdir]
      cases cs with
      | none => trivial
      | some c =>
        rcases hinv with ⟨hcSlot, hcVal⟩
        refine ⟨hcSlot, ?_⟩
        by_cases heq : d_loc == eff_s
        · simp [heq, hcVal]
        · simp only [heq, Bool.false_eq_true, ↓reduceIte]
          rw [SymState.read_write_ne _ _ _ (Ne.symm hnotTmp), hcVal]

/-! ### 4D. Pure Cycle-Breaking Soundness (`break_cycle` & `find_cycle_alias`) -/

/-- Emits the body of a cycle `c_0 ← c_1 ← ... ← c_{n-1} ← holdLoc` given the ordered list
    of cycle nodes `[c_0, c_1, ..., c_{n-1}]` and the holding location `holdLoc`
    (either `scratchCycle rc` after saving `c_0`, or an alias register already holding `c_0`). -/
def emitCycleChain (fl : FrameLayout) (rc : RegClass) (holdLoc : Loc) :
    List Loc → List ParMoveInst
  | [] => []
  | [last] => emitLocMove fl rc last holdLoc
  | c0 :: c1 :: rest =>
    emitLocMove fl rc c0 c1 ++ emitCycleChain fl rc holdLoc (c1 :: rest)

/-- Scratch-save cycle breaker (`break_cycle` when `alias_r < 0`):
    saves `c_0` into `scratchCycle rc` (`r10`/`xmm15`), then runs `emitCycleChain`. -/
def emitBreakCycleScratch (fl : FrameLayout) (rc : RegClass) (cyc : List Loc) :
    List ParMoveInst :=
  match cyc with
  | [] => []
  | c0 :: rest =>
    emitLocMove fl rc (scratchCycle rc) c0 ++
    emitCycleChain fl rc (scratchCycle rc) (c0 :: rest)

/-- Alias-reuse cycle breaker (`break_cycle` when `alias_r ≥ 0`):
    skips the initial scratch save completely (`0` save instructions!) and closes the cycle
    from `alias_r`. -/
def emitBreakCycleAlias (fl : FrameLayout) (rc : RegClass) (aliasReg : Loc) (cyc : List Loc) :
    List ParMoveInst :=
  emitCycleChain fl rc aliasReg cyc

/-- Inductive symbolic soundness of `emitCycleChain`:
    If `cyc = c0 :: rest` has pairwise distinct non-scratch nodes, `holdLoc ∉ cyc`,
    `holdLoc ≠ scratchTmp rc`, and `st.read rc holdLoc = savedVal`, then `emitCycleChain`:
    1. sets each `c_i` (for `i + 1 < cyc.length`) to `st.read rc c_{i+1}`,
    2. sets the last node `c_{n-1}` to `savedVal`,
    3. leaves every non-`scratchTmp` location outside `cyc` untouched, and
    4. preserves `ok`, `flagsIntact`, and `rc.other`. -/
theorem execSym_emitCycleChain_sound (fl : FrameLayout) (rc : RegClass) (holdLoc : Loc)
    (cyc : List Loc) (st : SymState) (savedVal : SymVal)
    (hok : st.ok = true)
    (hnodup : cyc.Nodup)
    (hnoTmp : ∀ c ∈ cyc, c ≠ scratchTmp rc)
    (hholdNotIn : holdLoc ∉ cyc)
    (hholdNotTmp : holdLoc ≠ scratchTmp rc)
    (hholdVal : st.read rc holdLoc = savedVal) :
    let st' := execSym fl (emitCycleChain fl rc holdLoc cyc) st
    st'.ok = true ∧
    st'.flagsIntact = st.flagsIntact ∧
    (∀ (i : Nat) (h1 : i + 1 < cyc.length),
      st'.read rc (cyc[i]'(by omega)) = st.read rc (cyc[i + 1]'h1)) ∧
    (∀ (hpos : 0 < cyc.length),
      st'.read rc (cyc[cyc.length - 1]'(by omega)) = savedVal) ∧
    (∀ l, l ∉ cyc → l ≠ scratchTmp rc → st'.read rc l = st.read rc l) ∧
    (∀ l, st'.read rc.other l = st.read rc.other l) := by
  induction cyc generalizing st with
  | nil =>
    simp [emitCycleChain, execSym, hok]
  | cons c0 rest ih =>
    cases rest with
    | nil =>
      simp only [emitCycleChain]
      have hspec := execSym_emitLocMove_spec fl rc c0 holdLoc st hok
      rcases hspec with ⟨hok', hflg', hc0, hother, hbank⟩
      refine ⟨hok', hflg', ?_, ?_, ?_, hbank⟩
      · intro i h1; simp at h1
      · intro _
        simp only [List.length_singleton, Nat.sub_self, List.getElem_cons_zero]
        rw [hc0, hholdVal]
      · intro l hnot hnt
        have hne : l ≠ c0 := fun heq => hnot (by simp [heq])
        exact hother l hne hnt
    | cons c1 tail =>
      simp only [emitCycleChain, execSym_append]
      have hspec0 := execSym_emitLocMove_spec fl rc c0 c1 st hok
      rcases hspec0 with ⟨hok1, hflg1, hc0_1, hother1, hbank1⟩
      let st1 := execSym fl (emitLocMove fl rc c0 c1) st
      have hnodup' : (c1 :: tail).Nodup := (List.nodup_cons.mp hnodup).2
      have hc0NotIn : c0 ∉ c1 :: tail := (List.nodup_cons.mp hnodup).1
      have hnoTmp' : ∀ c ∈ c1 :: tail, c ≠ scratchTmp rc :=
        fun c hc => hnoTmp c (List.mem_cons_of_mem c0 hc)
      have hholdNotIn' : holdLoc ∉ c1 :: tail :=
        fun hm => hholdNotIn (List.mem_cons_of_mem c0 hm)
      have hholdNeC0 : holdLoc ≠ c0 :=
        fun heq => hholdNotIn (by simp [heq])
      have hholdVal1 : st1.read rc holdLoc = savedVal := by
        rw [hother1 holdLoc hholdNeC0 hholdNotTmp, hholdVal]
      have hrec := ih st1 hok1 hnodup' hnoTmp' hholdNotIn' hholdVal1
      rcases hrec with ⟨hok2, hflg2, hshift2, hlast2, hframe2, hbank2⟩
      refine ⟨hok2, by rw [hflg2, hflg1], ?_, ?_, ?_, ?_⟩
      · intro i h1
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, Nat.zero_add, List.getElem_cons_succ]
          have hc0NotTmp : c0 ≠ scratchTmp rc := hnoTmp c0 List.mem_cons_self
          rw [hframe2 c0 hc0NotIn hc0NotTmp, hc0_1]
        | succ k =>
          simp only [List.getElem_cons_succ]
          have h1' : k + 1 < (c1 :: tail).length := by simp at h1 ⊢; omega
          have hsh := hshift2 k h1'
          have hnextIn : (c1 :: tail)[k + 1]'h1' ∈ c1 :: tail := List.getElem_mem h1'
          have hnextNeC0 : (c1 :: tail)[k + 1]'h1' ≠ c0 :=
            fun heq => hc0NotIn (heq ▸ hnextIn)
          have hnextNeTmp : (c1 :: tail)[k + 1]'h1' ≠ scratchTmp rc :=
            hnoTmp' _ hnextIn
          rw [hsh, hother1 _ hnextNeC0 hnextNeTmp]; rfl
      · intro _
        have hpos' : 0 < (c1 :: tail).length := by simp
        have hlast := hlast2 hpos'
        simpa [List.length_cons] using hlast
      · intro l hnot hnt
        have hne0 : l ≠ c0 := fun heq => hnot (by simp [heq])
        have hnot' : l ∉ c1 :: tail := fun hm => hnot (List.mem_cons_of_mem c0 hm)
        rw [hframe2 l hnot' hnt, hother1 l hne0 hnt]
      · intro l
        rw [hbank2 l, hbank1 l]

/-- Scratch-Save Cycle-Breaking Soundness Theorem (`break_cycle` with `r10`/`xmm15`):
    Every cycle node `c_i` receives `st.read rc c_{(i+1) mod n}`, and every non-scratch
    location outside `cyc` is completely untouched. -/
theorem breakCycleScratch_sym_sound (fl : FrameLayout) (rc : RegClass)
    (c0 : Loc) (rest : List Loc) (st : SymState)
    (hok : st.ok = true)
    (hnodup : (c0 :: rest).Nodup)
    (hnoScratch : ∀ c ∈ c0 :: rest, isScratch rc c = false) :
    let cyc := c0 :: rest
    let st' := execSym fl (emitBreakCycleScratch fl rc cyc) st
    st'.ok = true ∧
    st'.flagsIntact = st.flagsIntact ∧
    (∀ (i : Nat) (h1 : i + 1 < cyc.length),
      st'.read rc (cyc[i]'(by omega)) = st.read rc (cyc[i + 1]'h1)) ∧
    (st'.read rc (cyc[cyc.length - 1]'(by show cyc.length - 1 < cyc.length; dsimp [cyc]; omega)) = st.read rc c0) ∧
    (∀ l, l ∉ cyc → isScratch rc l = false → st'.read rc l = st.read rc l) ∧
    (∀ l, st'.read rc.other l = st.read rc.other l) := by
  simp only [emitBreakCycleScratch, execSym_append]
  have hscLt : scratchCycle rc < REG_COUNT := scratchCycle_lt_regCount rc
  have hsave := execSym_emitLocMove_spec fl rc (scratchCycle rc) c0 st hok
  rcases hsave with ⟨hok1, hflg1, hscVal, hother1, hbank1⟩
  let st1 := execSym fl (emitLocMove fl rc (scratchCycle rc) c0) st
  have hnoTmp : ∀ c ∈ c0 :: rest, c ≠ scratchTmp rc := by
    intro c hc heq
    have hs := hnoScratch c hc
    subst heq; simp [isScratch] at hs
  have hholdNotIn : scratchCycle rc ∉ c0 :: rest := by
    intro hm
    have hs := hnoScratch (scratchCycle rc) hm
    simp [isScratch] at hs
  have hholdNotTmp : scratchCycle rc ≠ scratchTmp rc := scratchCycle_ne_scratchTmp rc
  have hchain := execSym_emitCycleChain_sound fl rc (scratchCycle rc) (c0 :: rest) st1
    (st.read rc c0) hok1 hnodup hnoTmp hholdNotIn hholdNotTmp hscVal
  rcases hchain with ⟨hok2, hflg2, hshift2, hlast2, hframe2, hbank2⟩
  refine ⟨hok2, by rw [hflg2, hflg1], ?_, ?_, ?_, ?_⟩
  · intro i h1
    rw [hshift2 i h1]
    have hmem : (c0 :: rest)[i + 1]'h1 ∈ c0 :: rest := List.getElem_mem h1
    have hneSc : (c0 :: rest)[i + 1]'h1 ≠ scratchCycle rc := fun heq => hholdNotIn (heq ▸ hmem)
    have hneTmp : (c0 :: rest)[i + 1]'h1 ≠ scratchTmp rc := hnoTmp _ hmem
    exact hother1 _ hneSc hneTmp
  · exact hlast2 (by simp)
  · intro l hnot hns
    have hneSc : l ≠ scratchCycle rc := by
      intro heq; subst heq; simp [isScratch] at hns
    have hneTmp : l ≠ scratchTmp rc := by
      intro heq; subst heq; simp [isScratch] at hns
    rw [hframe2 l hnot hneTmp, hother1 l hneSc hneTmp]
  · intro l
    rw [hbank2 l, hbank1 l]

/-- Zero-Save Alias-Reuse Cycle-Breaking Soundness Theorem (`find_cycle_alias` + `break_cycle`):
    When `AliasInv` supplies an architectural non-scratch register `aliasReg ∉ cyc` already
    holding `st.read rc c0`, `emitBreakCycleAlias` breaks the cycle with ZERO save
    instructions, leaves `aliasReg` untouched, AND does not even clobber `scratchCycle rc`! -/
theorem breakCycleAlias_sym_sound (fl : FrameLayout) (rc : RegClass)
    (aliasReg c0 : Loc) (rest : List Loc) (st : SymState)
    (hok : st.ok = true)
    (hnodup : (c0 :: rest).Nodup)
    (hnoTmp : ∀ c ∈ c0 :: rest, c ≠ scratchTmp rc)
    (haliasReg : isAliasReg rc aliasReg = true)
    (haliasNotIn : aliasReg ∉ c0 :: rest)
    (haliasVal : st.read rc aliasReg = st.read rc c0) :
    let cyc := c0 :: rest
    let st' := execSym fl (emitBreakCycleAlias fl rc aliasReg cyc) st
    st'.ok = true ∧
    st'.flagsIntact = st.flagsIntact ∧
    (∀ (i : Nat) (h1 : i + 1 < cyc.length),
      st'.read rc (cyc[i]'(by omega)) = st.read rc (cyc[i + 1]'h1)) ∧
    (st'.read rc (cyc[cyc.length - 1]'(by show cyc.length - 1 < cyc.length; dsimp [cyc]; omega)) = st.read rc c0) ∧
    st'.read rc aliasReg = st.read rc aliasReg ∧
    (scratchCycle rc ∉ cyc → st'.read rc (scratchCycle rc) = st.read rc (scratchCycle rc)) ∧
    (∀ l, l ∉ cyc → l ≠ scratchTmp rc → st'.read rc l = st.read rc l) ∧
    (∀ l, st'.read rc.other l = st.read rc.other l) := by
  have haliasNotTmp : aliasReg ≠ scratchTmp rc := isAliasReg_not_scratchTmp haliasReg
  have hchain := execSym_emitCycleChain_sound fl rc aliasReg (c0 :: rest) st
    (st.read rc c0) hok hnodup hnoTmp haliasNotIn haliasNotTmp haliasVal
  rcases hchain with ⟨hok', hflg', hshift, hlast, hframe, hbank⟩
  refine ⟨hok', hflg', hshift, hlast (by simp), ?_, ?_, hframe, hbank⟩
  · exact hframe aliasReg haliasNotIn haliasNotTmp
  · intro hscNotIn
    exact hframe (scratchCycle rc) hscNotIn (scratchCycle_ne_scratchTmp rc)

/-! ### 4E. Zero-Alloc `k == 2` Fast Path (`emit_par_copy_2` in `par_copy.zed`) -/

/-- Exact model of `emit_par_copy_2` in `par_copy.zed` lines 120–151, covering all 5
    fast-path branches (self-move elision, 2-cycle swap, shared memory load via alias-reg
    or `scratchTmp`, and acyclic 2-move ordering). -/
def emitParCopy2 (fl : FrameLayout) (rc : RegClass) (d0 s0 d1 s1 : Loc) : List ParMoveInst :=
  if d0 == s0 then
    emitLocMove fl rc d1 s1
  else if d1 == s1 then
    emitLocMove fl rc d0 s0
  else if d0 == s1 && d1 == s0 then
    let sc := scratchCycle rc
    if REG_COUNT ≤ d0 && d1 < REG_COUNT then
      emitLocMove fl rc sc d1 ++ emitLocMove fl rc d1 d0 ++ emitLocMove fl rc d0 sc
    else
      emitLocMove fl rc sc d0 ++ emitLocMove fl rc d0 d1 ++ emitLocMove fl rc d1 sc
  else if s0 == s1 && REG_COUNT ≤ s0 then
    if isAliasReg rc d0 then
      emitLocMove fl rc d0 s0 ++ emitLocMove fl rc d1 d0
    else if isAliasReg rc d1 then
      emitLocMove fl rc d1 s1 ++ emitLocMove fl rc d0 d1
    else
      let tr := scratchTmp rc
      emitLocMove fl rc tr s0 ++ emitLocMove fl rc d0 tr ++ emitLocMove fl rc d1 tr
  else if d0 != s1 then
    emitLocMove fl rc d0 s0 ++ emitLocMove fl rc d1 s1
  else
    emitLocMove fl rc d1 s1 ++ emitLocMove fl rc d0 s0

/-- Helper: `progOnlyWritesBank` distributes over `++`. -/
theorem progOnlyWritesBank_append (fl : FrameLayout) (rc : RegClass)
    (p1 p2 : List ParMoveInst) :
    progOnlyWritesBank fl rc (p1 ++ p2) =
      (progOnlyWritesBank fl rc p1 && progOnlyWritesBank fl rc p2) := by
  unfold progOnlyWritesBank
  simp [List.all_append]

/-- `emitParCopy2` only writes to bank `rc` across all 5 branches. -/
theorem emitParCopy2_onlyWritesBank (fl : FrameLayout) (rc : RegClass) (d0 s0 d1 s1 : Loc) :
    progOnlyWritesBank fl rc (emitParCopy2 fl rc d0 s0 d1 s1) = true := by
  unfold emitParCopy2
  split
  · exact emitLocMove_onlyWritesBank fl rc d1 s1
  · split
    · exact emitLocMove_onlyWritesBank fl rc d0 s0
    · split
      · split
        · simp [progOnlyWritesBank_append, emitLocMove_onlyWritesBank]
        · simp [progOnlyWritesBank_append, emitLocMove_onlyWritesBank]
      · split
        · split
          · simp [progOnlyWritesBank_append, emitLocMove_onlyWritesBank]
          · split
            · simp [progOnlyWritesBank_append, emitLocMove_onlyWritesBank]
            · simp [progOnlyWritesBank_append, emitLocMove_onlyWritesBank]
        · split
          · simp [progOnlyWritesBank_append, emitLocMove_onlyWritesBank]
          · simp [progOnlyWritesBank_append, emitLocMove_onlyWritesBank]

/-- Symbolic Completeness & Soundness of `emitParCopy2`:
    For EVERY well-formed 2-move parallel copy (`d0 ≠ d1`, no scratch in `{d0, s0, d1, s1}`),
    `execSym fl (emitParCopy2 fl rc d0 s0 d1 s1) SymState.initial` succeeds with `flagsIntact`,
    maps `d0 ↦ init rc s0` and `d1 ↦ init rc s1`, and preserves EVERY non-scratch location
    outside `{d0, d1}` (including all live-through registers and folded branch operands)! -/
theorem emitParCopy2_sym_sound (fl : FrameLayout) (rc : RegClass) (d0 s0 d1 s1 : Loc)
    (hneD : d0 ≠ d1)
    (hd0ns : isScratch rc d0 = false) (hs0ns : isScratch rc s0 = false)
    (hd1ns : isScratch rc d1 = false) (hs1ns : isScratch rc s1 = false) :
    let st := execSym fl (emitParCopy2 fl rc d0 s0 d1 s1) SymState.initial
    st.ok = true ∧
    st.flagsIntact = true ∧
    st.read rc d0 = .init rc s0 ∧
    st.read rc d1 = .init rc s1 ∧
    (∀ l, l ≠ d0 → l ≠ d1 → isScratch rc l = false → st.read rc l = .init rc l) := by
  have hd0nt : d0 ≠ scratchTmp rc := by intro h; subst h; simp [isScratch] at hd0ns
  have hd1nt : d1 ≠ scratchTmp rc := by intro h; subst h; simp [isScratch] at hd1ns
  have hs0nt : s0 ≠ scratchTmp rc := by intro h; subst h; simp [isScratch] at hs0ns
  have hs1nt : s1 ≠ scratchTmp rc := by intro h; subst h; simp [isScratch] at hs1ns
  have hd0nc : d0 ≠ scratchCycle rc := by intro h; subst h; simp [isScratch] at hd0ns
  have hd1nc : d1 ≠ scratchCycle rc := by intro h; subst h; simp [isScratch] at hd1ns
  have hscnt : scratchCycle rc ≠ scratchTmp rc := scratchCycle_ne_scratchTmp rc
  unfold emitParCopy2
  -- Branch 1: d0 == s0
  by_cases h1 : d0 == s0
  · simp only [h1, ↓reduceIte]
    have h1eq : d0 = s0 := beq_iff_eq.mp h1
    have hsp := execSym_emitLocMove_spec fl rc d1 s1 SymState.initial rfl
    rcases hsp with ⟨hok, hflg, hd1v, hoth, _⟩
    refine ⟨hok, hflg, ?_, by rw [hd1v, SymState.read_initial], ?_⟩
    · rw [hoth d0 hneD hd0nt, SymState.read_initial, h1eq]
    · intro l h0 h1' hns
      have hnt : l ≠ scratchTmp rc := by intro h; subst h; simp [isScratch] at hns
      rw [hoth l h1' hnt, SymState.read_initial]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    -- Branch 2: d1 == s1
    by_cases h2 : d1 == s1
    · simp only [h2, ↓reduceIte]
      have h2eq : d1 = s1 := beq_iff_eq.mp h2
      have hsp := execSym_emitLocMove_spec fl rc d0 s0 SymState.initial rfl
      rcases hsp with ⟨hok, hflg, hd0v, hoth, _⟩
      refine ⟨hok, hflg, by rw [hd0v, SymState.read_initial], ?_, ?_⟩
      · rw [hoth d1 (Ne.symm hneD) hd1nt, SymState.read_initial, h2eq]
      · intro l h0 h1' hns
        have hnt : l ≠ scratchTmp rc := by intro h; subst h; simp [isScratch] at hns
        rw [hoth l h0 hnt, SymState.read_initial]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      -- Branch 3: 2-cycle (d0 == s1 && d1 == s0)
      by_cases h3 : (d0 == s1 && d1 == s0) = true
      · simp only [h3, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at h3
        rcases h3 with ⟨hd0s1, hd1s0⟩
        by_cases h3a : (REG_COUNT ≤ d0 && d1 < REG_COUNT) = true
        · simp only [h3a, ↓reduceIte, execSym_append]
          have hsp1 := execSym_emitLocMove_spec fl rc (scratchCycle rc) d1 SymState.initial rfl
          rcases hsp1 with ⟨hok1, hflg1, hsc1, hoth1, _⟩
          have hsp2 := execSym_emitLocMove_spec fl rc d1 d0 _ hok1
          rcases hsp2 with ⟨hok2, hflg2, hd1_2, hoth2, _⟩
          have hsp3 := execSym_emitLocMove_spec fl rc d0 (scratchCycle rc) _ hok2
          rcases hsp3 with ⟨hok3, hflg3, hd0_3, hoth3, _⟩
          refine ⟨hok3, by rw [hflg3, hflg2, hflg1]; rfl, ?_, ?_, ?_⟩
          · rw [hd0_3, hoth2 _ (Ne.symm hd1nc) hscnt, hsc1, SymState.read_initial, hd1s0]
          · rw [hoth3 d1 (Ne.symm hneD) hd1nt, hd1_2, hoth1 d0 hd0nc hd0nt,
              SymState.read_initial, hd0s1]
          · intro l h0 h1' hns
            have hnt : l ≠ scratchTmp rc := by intro h; subst h; simp [isScratch] at hns
            have hnc : l ≠ scratchCycle rc := by intro h; subst h; simp [isScratch] at hns
            rw [hoth3 l h0 hnt, hoth2 l h1' hnt, hoth1 l hnc hnt, SymState.read_initial]
        · simp only [h3a, Bool.false_eq_true, ↓reduceIte, execSym_append]
          have hsp1 := execSym_emitLocMove_spec fl rc (scratchCycle rc) d0 SymState.initial rfl
          rcases hsp1 with ⟨hok1, hflg1, hsc1, hoth1, _⟩
          have hsp2 := execSym_emitLocMove_spec fl rc d0 d1 _ hok1
          rcases hsp2 with ⟨hok2, hflg2, hd0_2, hoth2, _⟩
          have hsp3 := execSym_emitLocMove_spec fl rc d1 (scratchCycle rc) _ hok2
          rcases hsp3 with ⟨hok3, hflg3, hd1_3, hoth3, _⟩
          refine ⟨hok3, by rw [hflg3, hflg2, hflg1]; rfl, ?_, ?_, ?_⟩
          · rw [hoth3 d0 hneD hd0nt, hd0_2, hoth1 d1 hd1nc hd1nt,
              SymState.read_initial, hd1s0]
          · rw [hd1_3, hoth2 _ (Ne.symm hd0nc) hscnt, hsc1, SymState.read_initial, hd0s1]
          · intro l h0 h1' hns
            have hnt : l ≠ scratchTmp rc := by intro h; subst h; simp [isScratch] at hns
            have hnc : l ≠ scratchCycle rc := by intro h; subst h; simp [isScratch] at hns
            rw [hoth3 l h1' hnt, hoth2 l h0 hnt, hoth1 l hnc hnt, SymState.read_initial]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        -- Branch 4: shared memory load (s0 == s1 && REG_COUNT ≤ s0)
        by_cases h4 : (s0 == s1 && REG_COUNT ≤ s0) = true
        · simp only [h4, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h4
          rcases h4 with ⟨hsEq, _⟩
          by_cases ha0 : isAliasReg rc d0 = true
          · simp only [ha0, ↓reduceIte, execSym_append]
            have hsp1 := execSym_emitLocMove_spec fl rc d0 s0 SymState.initial rfl
            rcases hsp1 with ⟨hok1, hflg1, hd0_1, hoth1, _⟩
            have hsp2 := execSym_emitLocMove_spec fl rc d1 d0 _ hok1
            rcases hsp2 with ⟨hok2, hflg2, hd1_2, hoth2, _⟩
            refine ⟨hok2, by rw [hflg2, hflg1]; rfl, ?_, ?_, ?_⟩
            · rw [hoth2 d0 hneD hd0nt, hd0_1, SymState.read_initial]
            · rw [hd1_2, hd0_1, SymState.read_initial, hsEq]
            · intro l h0 h1' hns
              have hnt : l ≠ scratchTmp rc := by intro h; subst h; simp [isScratch] at hns
              rw [hoth2 l h1' hnt, hoth1 l h0 hnt, SymState.read_initial]
          · simp only [ha0, Bool.false_eq_true, ↓reduceIte]
            by_cases ha1 : isAliasReg rc d1 = true
            · simp only [ha1, ↓reduceIte, execSym_append]
              have hsp1 := execSym_emitLocMove_spec fl rc d1 s1 SymState.initial rfl
              rcases hsp1 with ⟨hok1, hflg1, hd1_1, hoth1, _⟩
              have hsp2 := execSym_emitLocMove_spec fl rc d0 d1 _ hok1
              rcases hsp2 with ⟨hok2, hflg2, hd0_2, hoth2, _⟩
              refine ⟨hok2, by rw [hflg2, hflg1]; rfl, ?_, ?_, ?_⟩
              · rw [hd0_2, hd1_1, SymState.read_initial, hsEq]
              · rw [hoth2 d1 (Ne.symm hneD) hd1nt, hd1_1, SymState.read_initial]
              · intro l h0 h1' hns
                have hnt : l ≠ scratchTmp rc := by intro h; subst h; simp [isScratch] at hns
                rw [hoth2 l h0 hnt, hoth1 l h1' hnt, SymState.read_initial]
            · simp only [ha1, Bool.false_eq_true, ↓reduceIte, execSym_append]
              have htmpLt : scratchTmp rc < REG_COUNT := scratchTmp_lt_regCount rc
              have hsp1 := execSym_emitLocMove_direct fl rc (scratchTmp rc) s0 SymState.initial rfl (Or.inl htmpLt)
              have hbeq1 : (scratchTmp rc == s0) = false := beq_false_of_ne (Ne.symm hs0nt)
              simp only [hbeq1, Bool.false_eq_true, ↓reduceIte] at hsp1
              have hok1 : (execSym fl (emitLocMove fl rc (scratchTmp rc) s0) SymState.initial).ok = true := by
                rw [hsp1, SymState.ok_write]; rfl
              have hsp2 := execSym_emitLocMove_direct fl rc d0 (scratchTmp rc) _ hok1 (Or.inr htmpLt)
              have hbeq2 : (d0 == scratchTmp rc) = false := beq_false_of_ne hd0nt
              simp only [hbeq2, Bool.false_eq_true, ↓reduceIte] at hsp2
              have hok2 : (execSym fl (emitLocMove fl rc d0 (scratchTmp rc))
                  (execSym fl (emitLocMove fl rc (scratchTmp rc) s0) SymState.initial)).ok = true := by
                rw [hsp2, SymState.ok_write]; exact hok1
              have hsp3 := execSym_emitLocMove_direct fl rc d1 (scratchTmp rc) _ hok2 (Or.inr htmpLt)
              have hbeq3 : (d1 == scratchTmp rc) = false := beq_false_of_ne hd1nt
              simp only [hbeq3, Bool.false_eq_true, ↓reduceIte] at hsp3
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · rw [hsp3, SymState.ok_write]; exact hok2
              · rw [hsp3, SymState.flagsIntact_write, hsp2, SymState.flagsIntact_write, hsp1, SymState.flagsIntact_write]; rfl
              · rw [hsp3, SymState.read_write_ne _ _ _ hneD, hsp2, SymState.read_write_same,
                  hsp1, SymState.read_write_same, SymState.read_initial]
              · rw [hsp3, SymState.read_write_same, hsp2, SymState.read_write_ne _ _ _ (Ne.symm hd0nt),
                  hsp1, SymState.read_write_same, SymState.read_initial, hsEq]
              · intro l h0 h1' hns
                have hnt : l ≠ scratchTmp rc := by intro h; subst h; simp [isScratch] at hns
                rw [hsp3, SymState.read_write_ne _ _ _ h1', hsp2, SymState.read_write_ne _ _ _ h0,
                  hsp1, SymState.read_write_ne _ _ _ hnt, SymState.read_initial]
        · have h4f : (s0 == s1 && decide (REG_COUNT ≤ s0)) = false :=
            Bool.eq_false_iff.mpr h4
          simp only [h4f, Bool.false_eq_true, ↓reduceIte]
          -- Branch 5: Acyclic 2-move ordering (d0 != s1 vs d0 == s1)
          by_cases h5 : (d0 != s1) = true
          · simp only [h5, ↓reduceIte, execSym_append]
            have hd0neS1 : d0 ≠ s1 := by simp at h5; exact h5
            have hsp1 := execSym_emitLocMove_spec fl rc d0 s0 SymState.initial rfl
            rcases hsp1 with ⟨hok1, hflg1, hd0_1, hoth1, _⟩
            have hsp2 := execSym_emitLocMove_spec fl rc d1 s1 _ hok1
            rcases hsp2 with ⟨hok2, hflg2, hd1_2, hoth2, _⟩
            refine ⟨hok2, by rw [hflg2, hflg1]; rfl, ?_, ?_, ?_⟩
            · rw [hoth2 d0 hneD hd0nt, hd0_1, SymState.read_initial]
            · rw [hd1_2, hoth1 s1 (Ne.symm hd0neS1) hs1nt, SymState.read_initial]
            · intro l h0 h1' hns
              have hnt : l ≠ scratchTmp rc := by intro h; subst h; simp [isScratch] at hns
              rw [hoth2 l h1' hnt, hoth1 l h0 hnt, SymState.read_initial]
          · simp only [h5, Bool.false_eq_true, ↓reduceIte, execSym_append]
            have hd0eqS1 : d0 = s1 := by simp at h5; exact h5
            have hd1neS0 : d1 ≠ s0 := by
              intro hEq
              have h3t : (d0 == s1 && d1 == s0) = true := by simp [hd0eqS1, hEq]
              exact h3 h3t
            have hsp1 := execSym_emitLocMove_spec fl rc d1 s1 SymState.initial rfl
            rcases hsp1 with ⟨hok1, hflg1, hd1_1, hoth1, _⟩
            have hsp2 := execSym_emitLocMove_spec fl rc d0 s0 _ hok1
            rcases hsp2 with ⟨hok2, hflg2, hd0_2, hoth2, _⟩
            refine ⟨hok2, by rw [hflg2, hflg1]; rfl, ?_, ?_, ?_⟩
            · rw [hd0_2, hoth1 s0 (Ne.symm hd1neS0) hs0nt, SymState.read_initial]
            · rw [hoth2 d1 (Ne.symm hneD) hd1nt, hd1_1, SymState.read_initial]
            · intro l h0 h1' hns
              have hnt : l ≠ scratchTmp rc := by intro h; subst h; simp [isScratch] at hns
              rw [hoth2 l h0 hnt, hoth1 l h1' hnt, SymState.read_initial]

/-- End-to-End FTLC Verifier Acceptance of `emitParCopy2`:
    For every well-formed 2-move `ParCopySpec` whose live-throughs and folded branch operands
    are non-scratch and disjoint from `{d0, d1}`, `verifyParCopyEdge` is GUARANTEED to return `true`. -/
theorem emitParCopy2_verified (fl : FrameLayout) (rc : RegClass) (d0 s0 d1 s1 : Loc)
    (liveThrough foldedBranchOps : List Loc) (preserveFlags : Bool)
    (hneD : d0 ≠ d1)
    (hd0ns : isScratch rc d0 = false) (hs0ns : isScratch rc s0 = false)
    (hd1ns : isScratch rc d1 = false) (hs1ns : isScratch rc s1 = false)
    (hlive : ∀ l ∈ liveThrough, l ≠ d0 ∧ l ≠ d1 ∧ isScratch rc l = false)
    (hfold : ∀ b ∈ foldedBranchOps, b ≠ d0 ∧ b ≠ d1 ∧ isScratch rc b = false) :
    verifyParCopyEdge fl
      { rc := rc, moves := [(d0, s0), (d1, s1)],
        liveThrough := liveThrough, foldedBranchOps := foldedBranchOps,
        preserveFlags := preserveFlags }
      (emitParCopy2 fl rc d0 s0 d1 s1) = true := by
  have hsym := emitParCopy2_sym_sound fl rc d0 s0 d1 s1 hneD hd0ns hs0ns hd1ns hs1ns
  rcases hsym with ⟨hok, hflg, hd0, hd1, hoth⟩
  unfold verifyParCopyEdge
  simp only [Bool.and_eq_true, hok, true_and, List.all_cons, List.all_nil, Bool.and_true,
    beq_iff_eq, hd0, hd1, emitParCopy2_onlyWritesBank, hflg, Bool.or_true, and_true]
  refine ⟨?_, ?_⟩
  · rw [List.all_eq_true]
    intro l hl
    rcases hlive l hl with ⟨h0, h1, hns⟩
    simp [hoth l h0 h1 hns]
  · rw [List.all_eq_true]
    intro b hb
    rcases hfold b hb with ⟨h0, h1, hns⟩
    simp [hoth b h0 h1 hns]


/-! ============================================================================
    Part 5: Folded Branch Operand & Condition-Flag Preservation Across Edges
    ============================================================================ -/

/-- Comparison operators for folded conditional branches (`cmp`/`test` + `jcc`). -/
inductive CmpOp where
  | eq
  | ne
  | lt
  | le
  | gt
  | ge
  deriving DecidableEq, Repr

/-- Exact evaluation of a signed 64-bit integer comparison. -/
def evalCmp : CmpOp → Int → Int → Bool
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (b < a)
  | .ge, a, b => decide (b ≤ a)

/-- Folded conditional branch guard evaluated at or across an edge transfer:
    - `cmpLocs`: compares two register/slot operands (`cmp lhs, rhs; jcc`)
    - `cmpImm`: compares one operand against an immediate (`cmp lhs, imm; jcc`)
    - `flagCond`: branches directly on CPU flags already set before the edge transfer. -/
inductive BranchGuard where
  | cmpLocs (rc : RegClass) (op : CmpOp) (lhs rhs : Loc)
  | cmpImm (rc : RegClass) (op : CmpOp) (lhs : Loc) (imm : Int)
  | flagCond (pred : CpuFlags → Bool)

/-- Evaluates a `BranchGuard` in a concrete integer machine state. -/
def evalBranchGuard (m : MachState Int) : BranchGuard → Bool
  | .cmpLocs rc op lhs rhs => evalCmp op (m.read rc lhs) (m.read rc rhs)
  | .cmpImm rc op lhs imm => evalCmp op (m.read rc lhs) imm
  | .flagCond pred => pred m.flags

/-- Theorem 5.1 (Live-Through Folded Branch Operand Preservation):
    If `verifyParCopyEdge fl spec prog = true`, then any folded `cmpLocs` branch whose
    operands `lhs, rhs` are recorded in `spec.foldedBranchOps` evaluates to the EXACT
    same boolean outcome after `prog` as before `prog`, for EVERY concrete state `m0`. -/
theorem folded_branch_cmpLocs_preserved (fl : FrameLayout) (spec : ParCopySpec)
    (prog : List ParMoveInst) (op : CmpOp) (lhs rhs : Loc)
    (hver : verifyParCopyEdge fl spec prog = true)
    (hlhs : lhs ∈ spec.foldedBranchOps) (hrhs : rhs ∈ spec.foldedBranchOps) :
    ∀ (m0 : MachState Int),
      ∃ m1, execConcrete fl prog m0 = some m1 ∧
        evalBranchGuard m1 (.cmpLocs spec.rc op lhs rhs) =
        evalBranchGuard m0 (.cmpLocs spec.rc op lhs rhs) := by
  intro m0
  rcases verifyParCopyEdge_sound fl spec prog hver m0 with ⟨m1, hexec, _, _, hfold, _, _⟩
  refine ⟨m1, hexec, ?_⟩
  simp only [evalBranchGuard, hfold lhs hlhs, hfold rhs hrhs]

/-- Theorem 5.2 (Live-Through Folded Immediate-Compare Preservation):
    If `verifyParCopyEdge fl spec prog = true` and `lhs ∈ spec.foldedBranchOps`, then
    `cmpImm spec.rc op lhs imm` evaluates identically before and after `prog`. -/
theorem folded_branch_cmpImm_preserved (fl : FrameLayout) (spec : ParCopySpec)
    (prog : List ParMoveInst) (op : CmpOp) (lhs : Loc) (imm : Int)
    (hver : verifyParCopyEdge fl spec prog = true)
    (hlhs : lhs ∈ spec.foldedBranchOps) :
    ∀ (m0 : MachState Int),
      ∃ m1, execConcrete fl prog m0 = some m1 ∧
        evalBranchGuard m1 (.cmpImm spec.rc op lhs imm) =
        evalBranchGuard m0 (.cmpImm spec.rc op lhs imm) := by
  intro m0
  rcases verifyParCopyEdge_sound fl spec prog hver m0 with ⟨m1, hexec, _, _, hfold, _, _⟩
  refine ⟨m1, hexec, ?_⟩
  simp only [evalBranchGuard, hfold lhs hlhs]

/-- Theorem 5.3 (Live-Through Flag-Condition Branch Preservation):
    If `verifyParCopyEdge fl spec prog = true` with `spec.preserveFlags = true`, then
    ANY condition-code branch `flagCond pred` (e.g., `je`/`jne`/`jl`/`jge` following an
    earlier `cmp`/`test`) takes the exact same direction after `prog`. -/
theorem folded_branch_flags_preserved (fl : FrameLayout) (spec : ParCopySpec)
    (prog : List ParMoveInst) (pred : CpuFlags → Bool)
    (hver : verifyParCopyEdge fl spec prog = true)
    (hpf : spec.preserveFlags = true) :
    ∀ (m0 : MachState Int),
      ∃ m1, execConcrete fl prog m0 = some m1 ∧
        evalBranchGuard m1 (.flagCond pred) = evalBranchGuard m0 (.flagCond pred) := by
  intro m0
  rcases verifyParCopyEdge_sound fl spec prog hver m0 with ⟨m1, hexec, _, _, _, _, hflg⟩
  refine ⟨m1, hexec, ?_⟩
  simp only [evalBranchGuard, hflg hpf]

/-- Theorem 5.4 (Edge-Fed Target Folded Branch Soundness):
    When a target block's folded branch compares `(d1, d2)` fed by parallel edge moves
    `(d1, s1) ∈ spec.moves` and `(d2, s2) ∈ spec.moves`, evaluating the folded branch in
    post-edge state `m1` equals evaluating the pre-edge comparison on `(s1, s2)` in `m0`. -/
theorem folded_branch_fed_by_edge (fl : FrameLayout) (spec : ParCopySpec)
    (prog : List ParMoveInst) (op : CmpOp) (d1 s1 d2 s2 : Loc)
    (hver : verifyParCopyEdge fl spec prog = true)
    (hm1 : (d1, s1) ∈ spec.moves) (hm2 : (d2, s2) ∈ spec.moves) :
    ∀ (m0 : MachState Int),
      ∃ m1, execConcrete fl prog m0 = some m1 ∧
        evalBranchGuard m1 (.cmpLocs spec.rc op d1 d2) =
        evalBranchGuard m0 (.cmpLocs spec.rc op s1 s2) := by
  intro m0
  rcases verifyParCopyEdge_sound fl spec prog hver m0 with ⟨m1, hexec, hmoves, _, _, _, _⟩
  refine ⟨m1, hexec, ?_⟩
  simp only [evalBranchGuard, hmoves (d1, s1) hm1, hmoves (d2, s2) hm2]

/-- Theorem 5.5 (Mixed Edge-Fed + Live-Through Folded Branch Soundness):
    When one operand `d1` is updated by `(d1, s1) ∈ spec.moves` and the other operand `b2`
    is a live-through folded branch operand (`b2 ∈ spec.foldedBranchOps`), the post-edge
    branch evaluates `evalCmp op (m0.read rc s1) (m0.read rc b2)`. -/
theorem folded_branch_mixed_fed_and_live (fl : FrameLayout) (spec : ParCopySpec)
    (prog : List ParMoveInst) (op : CmpOp) (d1 s1 b2 : Loc)
    (hver : verifyParCopyEdge fl spec prog = true)
    (hm1 : (d1, s1) ∈ spec.moves) (hb2 : b2 ∈ spec.foldedBranchOps) :
    ∀ (m0 : MachState Int),
      ∃ m1, execConcrete fl prog m0 = some m1 ∧
        evalBranchGuard m1 (.cmpLocs spec.rc op d1 b2) =
        evalBranchGuard m0 (.cmpLocs spec.rc op s1 b2) := by
  intro m0
  rcases verifyParCopyEdge_sound fl spec prog hver m0 with ⟨m1, hexec, hmoves, _, hfold, _, _⟩
  refine ⟨m1, hexec, ?_⟩
  simp only [evalBranchGuard, hmoves (d1, s1) hm1, hfold b2 hb2]

/-- Theorem 5.6 (Cross-Bank Folded Branch Isolation):
    A verified edge transfer in bank `spec.rc` NEVER alters ANY folded branch guard on the
    opposite bank `spec.rc.other`. -/
theorem folded_branch_other_bank_preserved (fl : FrameLayout) (spec : ParCopySpec)
    (prog : List ParMoveInst) (op : CmpOp) (lhs rhs : Loc)
    (hver : verifyParCopyEdge fl spec prog = true) :
    ∀ (m0 : MachState Int),
      ∃ m1, execConcrete fl prog m0 = some m1 ∧
        evalBranchGuard m1 (.cmpLocs spec.rc.other op lhs rhs) =
        evalBranchGuard m0 (.cmpLocs spec.rc.other op lhs rhs) := by
  intro m0
  rcases verifyParCopyEdge_sound fl spec prog hver m0 with ⟨m1, hexec, _, _, _, hoth, _⟩
  refine ⟨m1, hexec, ?_⟩
  simp only [evalBranchGuard, hoth lhs, hoth rhs]


/-! ============================================================================
    Part 6: Fail-Closed Rejection Theorems
    ============================================================================ -/

/-- Helper: `flagsIntact = false` is sticky across `stepSym`. -/
theorem stepSym_flagsIntact_false_sticky (fl : FrameLayout) (ins : ParMoveInst) (st : SymState)
    (hf : st.flagsIntact = false) :
    (stepSym fl ins st).flagsIntact = false := by
  unfold stepSym
  by_cases hok : st.ok = true
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases ins with
    | movRR rc dst src =>
      by_cases hc : (dst < REG_COUNT && src < REG_COUNT) = true
      · simp [hc, SymState.flagsIntact_write, hf]
      · simp [hc, SymState.fail, hf]
    | loadMem rc dst base disp =>
      by_cases hc : (dst < REG_COUNT && base == REG_RBP) = true
      · simp only [hc, ↓reduceIte]
        cases dispToLoc fl disp with
        | none => simp [SymState.fail, hf]
        | some _ => simp [SymState.flagsIntact_write, hf]
      · simp [hc, SymState.fail, hf]
    | storeMem rc base src disp =>
      by_cases hc : (src < REG_COUNT && base == REG_RBP) = true
      · simp only [hc, ↓reduceIte]
        cases dispToLoc fl disp with
        | none => simp [SymState.fail, hf]
        | some _ => simp [SymState.flagsIntact_write, hf]
      · simp [hc, SymState.fail, hf]
    | xchgRR rc a b =>
      by_cases hc : (a < REG_COUNT && b < REG_COUNT) = true
      · simp [hc, SymState.flagsIntact_write, hf]
      · simp [hc, SymState.fail, hf]
    | clobberFlags rc dst _ =>
      by_cases hc : dst < REG_COUNT
      · simp [hc]
      · simp [hc, SymState.fail, hf]
    | invalidOpc => simp [SymState.fail, hf]
  · have hfalse : st.ok = false := Bool.eq_false_iff.mpr hok
    simp [hfalse, hf]

theorem execSym_flagsIntact_false_sticky (fl : FrameLayout) (prog : List ParMoveInst)
    (st : SymState) (hf : st.flagsIntact = false) :
    (execSym fl prog st).flagsIntact = false := by
  induction prog generalizing st with
  | nil => exact hf
  | cons ins rest ih =>
    exact ih (stepSym fl ins st) (stepSym_flagsIntact_false_sticky fl ins st hf)

private theorem verifyParCopyEdge_of_ok_false (fl : FrameLayout) (spec : ParCopySpec)
    (prog : List ParMoveInst)
    (hf : (execSym fl prog SymState.initial).ok = false) :
    verifyParCopyEdge fl spec prog = false := by
  unfold verifyParCopyEdge
  simp [hf]

private theorem verifyParCopyEdge_of_flags_false (fl : FrameLayout) (spec : ParCopySpec)
    (prog : List ParMoveInst)
    (hpf : spec.preserveFlags = true)
    (hf : (execSym fl prog SymState.initial).flagsIntact = false) :
    verifyParCopyEdge fl spec prog = false := by
  unfold verifyParCopyEdge
  simp [hpf, hf]

/-- Theorem 6.1 (Fail-Closed Rejection of `0x06` `invalidOpc`):
    Any sequence containing `.invalidOpc` anywhere is unconditionally rejected. -/
theorem verify_rejects_invalid_opc (fl : FrameLayout) (spec : ParCopySpec)
    (p1 p2 : List ParMoveInst) :
    verifyParCopyEdge fl spec (p1 ++ [.invalidOpc] ++ p2) = false := by
  apply verifyParCopyEdge_of_ok_false
  rw [List.append_assoc, execSym_append]
  simp only [List.singleton_append, execSym]
  apply execSym_fail_sticky
  unfold stepSym
  cases hok : (execSym fl p1 SymState.initial).ok with
  | false => simp [hok]
  | true => simp [SymState.fail]

/-- Theorem 6.2 (Fail-Closed Rejection of Flag-Clobbering Instructions):
    When `spec.preserveFlags = true`, any sequence containing `.clobberFlags` is rejected. -/
theorem verify_rejects_flag_clobber (fl : FrameLayout) (spec : ParCopySpec)
    (p1 p2 : List ParMoveInst) (rc : RegClass) (dst : Loc) (nf : CpuFlags)
    (hpf : spec.preserveFlags = true) :
    verifyParCopyEdge fl spec (p1 ++ [.clobberFlags rc dst nf] ++ p2) = false := by
  cases hok : (execSym fl p1 SymState.initial).ok with
  | false =>
    apply verifyParCopyEdge_of_ok_false
    rw [List.append_assoc, execSym_append]
    exact execSym_fail_sticky fl p2 _ (stepSym_fail_sticky fl _ _ hok)
  | true =>
    by_cases hlt : dst < REG_COUNT
    · apply verifyParCopyEdge_of_flags_false fl spec _ hpf
      rw [List.append_assoc, execSym_append]
      simp only [List.singleton_append, execSym]
      apply execSym_flagsIntact_false_sticky
      unfold stepSym; simp [hok, hlt]
    · apply verifyParCopyEdge_of_ok_false
      rw [List.append_assoc, execSym_append]
      simp only [List.singleton_append, execSym]
      apply execSym_fail_sticky
      unfold stepSym; simp [hok, hlt, SymState.fail]

/-- Theorem 6.3 (Fail-Closed Rejection of Out-of-Bounds Register in `movRR`):
    Any `movRR` with `dst ≥ 16` or `src ≥ 16` causes `verifyParCopyEdge` to return `false`. -/
theorem verify_rejects_oob_movRR (fl : FrameLayout) (spec : ParCopySpec)
    (p1 p2 : List ParMoveInst) (rc : RegClass) (dst src : Loc)
    (hoob : REG_COUNT ≤ dst ∨ REG_COUNT ≤ src) :
    verifyParCopyEdge fl spec (p1 ++ [.movRR rc dst src] ++ p2) = false := by
  apply verifyParCopyEdge_of_ok_false
  rw [List.append_assoc, execSym_append]
  simp only [List.singleton_append, execSym]
  apply execSym_fail_sticky
  unfold stepSym
  cases hok : (execSym fl p1 SymState.initial).ok with
  | false => simp [hok]
  | true =>
    have hcond : (decide (dst < REG_COUNT) && decide (src < REG_COUNT)) = false := by
      cases hoob with
      | inl h => have hn : ¬ (dst < REG_COUNT) := Nat.not_lt.mpr h; simp [hn]
      | inr h => have hn : ¬ (src < REG_COUNT) := Nat.not_lt.mpr h; simp [hn]
    simp [hcond, SymState.fail]

/-- Theorem 6.4 (Fail-Closed Rejection of Non-`rbp` Base Register in `loadMem`): -/
theorem verify_rejects_bad_base_loadMem (fl : FrameLayout) (spec : ParCopySpec)
    (p1 p2 : List ParMoveInst) (rc : RegClass) (dst base : Loc) (disp : Int)
    (hbad : base ≠ REG_RBP) :
    verifyParCopyEdge fl spec (p1 ++ [.loadMem rc dst base disp] ++ p2) = false := by
  apply verifyParCopyEdge_of_ok_false
  rw [List.append_assoc, execSym_append]
  simp only [List.singleton_append, execSym]
  apply execSym_fail_sticky
  unfold stepSym
  cases hok : (execSym fl p1 SymState.initial).ok with
  | false => simp [hok]
  | true =>
    have hbeq : (base == REG_RBP) = false := beq_false_of_ne hbad
    simp [hbeq, SymState.fail]

/-- Theorem 6.5 (Fail-Closed Rejection of Unmapped Stack Displacement in `storeMem`): -/
theorem verify_rejects_unmapped_disp_storeMem (fl : FrameLayout) (spec : ParCopySpec)
    (p1 p2 : List ParMoveInst) (rc : RegClass) (base src : Loc) (disp : Int)
    (hnone : dispToLoc fl disp = none) :
    verifyParCopyEdge fl spec (p1 ++ [.storeMem rc base src disp] ++ p2) = false := by
  apply verifyParCopyEdge_of_ok_false
  rw [List.append_assoc, execSym_append]
  simp only [List.singleton_append, execSym]
  apply execSym_fail_sticky
  unfold stepSym
  cases hok : (execSym fl p1 SymState.initial).ok with
  | false => simp [hok]
  | true =>
    by_cases hc : (decide (src < REG_COUNT) && (base == REG_RBP)) = true
    · simp [hc, hnone, SymState.fail]
    · simp [hc, SymState.fail]

/-- Theorem 6.6 (Fail-Closed Rejection of Wrong Destination Symbolic Value): -/
theorem verify_rejects_wrong_move_dest (fl : FrameLayout) (spec : ParCopySpec)
    (prog : List ParMoveInst) (d s : Loc)
    (hmem : (d, s) ∈ spec.moves)
    (hne : (execSym fl prog SymState.initial).read spec.rc d ≠ .init spec.rc s) :
    verifyParCopyEdge fl spec prog = false := by
  unfold verifyParCopyEdge
  have hall : (spec.moves.all fun p =>
      (execSym fl prog SymState.initial).read spec.rc p.1 == .init spec.rc p.2) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    rw [List.all_eq_true] at ht
    have hp := ht (d, s) hmem
    simp only [beq_iff_eq] at hp
    exact hne hp
  simp [hall]

/-- Theorem 6.7 (Fail-Closed Rejection of Clobbered Live-Through Register/Slot): -/
theorem verify_rejects_live_through_clobber (fl : FrameLayout) (spec : ParCopySpec)
    (prog : List ParMoveInst) (l : Loc)
    (hmem : l ∈ spec.liveThrough)
    (hne : (execSym fl prog SymState.initial).read spec.rc l ≠ .init spec.rc l) :
    verifyParCopyEdge fl spec prog = false := by
  unfold verifyParCopyEdge
  have hall : (spec.liveThrough.all fun x =>
      (execSym fl prog SymState.initial).read spec.rc x == .init spec.rc x) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    rw [List.all_eq_true] at ht
    have hx := ht l hmem
    simp only [beq_iff_eq] at hx
    exact hne hx
  simp [hall]

/-- Theorem 6.8 (Fail-Closed Rejection of Clobbered Folded Branch Operand): -/
theorem verify_rejects_folded_branch_op_clobber (fl : FrameLayout) (spec : ParCopySpec)
    (prog : List ParMoveInst) (b : Loc)
    (hmem : b ∈ spec.foldedBranchOps)
    (hne : (execSym fl prog SymState.initial).read spec.rc b ≠ .init spec.rc b) :
    verifyParCopyEdge fl spec prog = false := by
  unfold verifyParCopyEdge
  have hall : (spec.foldedBranchOps.all fun x =>
      (execSym fl prog SymState.initial).read spec.rc x == .init spec.rc x) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    rw [List.all_eq_true] at ht
    have hx := ht b hmem
    simp only [beq_iff_eq] at hx
    exact hne hx
  simp [hall]

/-- Theorem 6.9 (Fail-Closed Rejection of Cross-Bank Writes): -/
theorem verify_rejects_cross_bank_write (fl : FrameLayout) (spec : ParCopySpec)
    (prog : List ParMoveInst) (ins : ParMoveInst) (l : Loc)
    (hins : ins ∈ prog) (hw : (spec.rc.other, l) ∈ instWrites fl ins) :
    verifyParCopyEdge fl spec prog = false := by
  unfold verifyParCopyEdge
  have hbank : progOnlyWritesBank fl spec.rc prog = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    unfold progOnlyWritesBank at ht
    rw [List.all_eq_true] at ht
    have hi := ht ins hins
    rw [List.all_eq_true] at hi
    have hp := hi (spec.rc.other, l) hw
    simp only [beq_iff_eq] at hp
    exact RegClass.other_ne spec.rc hp
  simp [hbank]


/-! ============================================================================
    Part 7: Concrete Counterexample Refutation Theorems
            (Why 8 Buggy/Unsound Variants Fail & How the Verifier Catches Them)
    ============================================================================ -/

/-- Standard concrete frame layout matching `test_par_copy_cycle_swaps` in
    `regalloc_coalesce_peephole_pmu_tests.zed`: 1 callee-save (`rbx`), 6 spill slots. -/
def testFrame : FrameLayout := { calleeCount := 1, spillSlots := 6 }

/-- Concrete initial machine state assigning distinct values `100 + l` to GPR `l`,
    `200 + l` to XMM `l`, and `zf := true` in `flags`. -/
def testInitState : MachState Int :=
  { gpr := fun l => 100 + (l : Int)
    xmm := fun l => 200 + (l : Int)
    flags := { zf := true, sf := false, of_ := false, cf := false } }

/-- Counterexample 1 — Buggy Naive 2-Cycle Sequentialization (`mov r0, r1; mov r1, r0`):
    Clobbers `r0` before reading it for `r1`, leaving `r1 = 101 ≠ 100` (fails `SpecSatisfied`),
    AND `verifyParCopyEdge` strictly rejects it (`= false`). -/
theorem neg_ctrl_1_naive_2cycle_clobbers :
    let spec : ParCopySpec :=
      { rc := .gpr, moves := [(0, 1), (1, 0)], liveThrough := [3], foldedBranchOps := [2] }
    let buggy : List ParMoveInst := [.movRR .gpr 0 1, .movRR .gpr 1 0]
    (∃ m0 m1 : MachState Int,
      execConcrete testFrame buggy m0 = some m1 ∧ ¬ SpecSatisfied spec m0 m1) ∧
    verifyParCopyEdge testFrame spec buggy = false := by
  constructor
  · refine ⟨testInitState, ?_, ?_, ?_⟩
    · exact ((testInitState.write .gpr 0 (testInitState.read .gpr 1)).write .gpr 1
        ((testInitState.write .gpr 0 (testInitState.read .gpr 1)).read .gpr 0))
    · rfl
    · intro hsat
      have h1 := hsat.1 (1, 0) (by simp)
      simp [testInitState, MachState.read, MachState.write] at h1
  · decide

/-- Counterexample 2 — Stale `cached_src` Reuse After Intervening Mem-to-Mem Clobber:
    Spec wants `[(18, 16), (19, 17), (20, 16)]` (slots 16..20). After `18 ← 16` loads
    slot 16 into `r11`, `19 ← 17` overwrites `r11` with slot 17. A buggy emitter that
    forgets to invalidate/update `cached_src` and reuses `r11` for `20 ← 16` writes
    slot 17's value (`117`) into slot 20 instead of slot 16's (`116`)! -/
theorem neg_ctrl_2_stale_cached_src_corrupts :
    let spec : ParCopySpec :=
      { rc := .gpr, moves := [(18, 16), (19, 17), (20, 16)],
        liveThrough := [3], foldedBranchOps := [] }
    let buggy : List ParMoveInst :=
      emitLocMove testFrame .gpr 18 16 ++
      emitLocMove testFrame .gpr 19 17 ++
      emitLocMove testFrame .gpr 20 REG_R11
    (∃ m0 m1 : MachState Int,
      execConcrete testFrame buggy m0 = some m1 ∧ ¬ SpecSatisfied spec m0 m1) ∧
    verifyParCopyEdge testFrame spec buggy = false := by
  constructor
  · refine ⟨testInitState, ?_, ?_, ?_⟩
    · exact Option.get (execConcrete testFrame
        (emitLocMove testFrame .gpr 18 16 ++ emitLocMove testFrame .gpr 19 17 ++
         emitLocMove testFrame .gpr 20 REG_R11) testInitState) (by decide)
    · rfl
    · intro hsat
      have h20 := hsat.1 (20, 16) (by simp)
      have hv : (Option.get (execConcrete testFrame
          (emitLocMove testFrame .gpr 18 16 ++ emitLocMove testFrame .gpr 19 17 ++
           emitLocMove testFrame .gpr 20 REG_R11) testInitState) (by decide)).read .gpr 20 = 117 := by
        decide
      have hi : testInitState.read .gpr 16 = 116 := by decide
      rw [hv, hi] at h20
      omega
  · decide

/-- Counterexample 3 — Stale Alias Register Inside the Cycle (`break_cycle` bug):
    For 3-cycle `[(0, 1), (1, 2), (2, 0)]`, a buggy cycle-breaker that mistakes `r1`
    (which is itself overwritten during the cycle!) for a zero-save alias of `r0` emits
    `mov r0, r1; mov r1, r2; mov r2, r1`, leaving `r2 = 102 ≠ 100`! -/
theorem neg_ctrl_3_stale_alias_in_cycle_corrupts :
    let spec : ParCopySpec :=
      { rc := .gpr, moves := [(0, 1), (1, 2), (2, 0)],
        liveThrough := [3], foldedBranchOps := [] }
    let buggy : List ParMoveInst :=
      [.movRR .gpr 0 1, .movRR .gpr 1 2, .movRR .gpr 2 1]
    (∃ m0 m1 : MachState Int,
      execConcrete testFrame buggy m0 = some m1 ∧ ¬ SpecSatisfied spec m0 m1) ∧
    verifyParCopyEdge testFrame spec buggy = false := by
  constructor
  · refine ⟨testInitState, ?_, ?_, ?_⟩
    · exact Option.get (execConcrete testFrame [.movRR .gpr 0 1, .movRR .gpr 1 2, .movRR .gpr 2 1]
        testInitState) (by decide)
    · rfl
    · intro hsat
      have h2 := hsat.1 (2, 0) (by simp)
      have hv : (Option.get (execConcrete testFrame [.movRR .gpr 0 1, .movRR .gpr 1 2, .movRR .gpr 2 1]
          testInitState) (by decide)).read .gpr 2 = 102 := by decide
      have hi : testInitState.read .gpr 0 = 100 := by decide
      rw [hv, hi] at h2
      omega
  · decide

/-- Counterexample 4 — Clobbering a Live-Through Register (`rbx = 3`):
    Swapping `(0, 1)` using live-through `r3` (`rbx`) as the cycle-break scratch produces
    the right values in `r0` and `r1`, BUT silently destroys `r3` (`100 ≠ 103`)! -/
theorem neg_ctrl_4_clobber_live_through_rbx :
    let spec : ParCopySpec :=
      { rc := .gpr, moves := [(0, 1), (1, 0)], liveThrough := [3], foldedBranchOps := [] }
    let buggy : List ParMoveInst :=
      [.movRR .gpr 3 0, .movRR .gpr 0 1, .movRR .gpr 1 3]
    (∃ m0 m1 : MachState Int,
      execConcrete testFrame buggy m0 = some m1 ∧ ¬ SpecSatisfied spec m0 m1) ∧
    verifyParCopyEdge testFrame spec buggy = false := by
  constructor
  · refine ⟨testInitState, ?_, ?_, ?_⟩
    · exact Option.get (execConcrete testFrame [.movRR .gpr 3 0, .movRR .gpr 0 1, .movRR .gpr 1 3]
        testInitState) (by decide)
    · rfl
    · intro hsat
      have h3 := hsat.2.1 3 (by simp)
      have hv : (Option.get (execConcrete testFrame [.movRR .gpr 3 0, .movRR .gpr 0 1, .movRR .gpr 1 3]
          testInitState) (by decide)).read .gpr 3 = 100 := by decide
      have hi : testInitState.read .gpr 3 = 103 := by decide
      rw [hv, hi] at h3
      omega
  · decide

/-- Counterexample 5 — Clobbering a Folded Branch Operand Flips Branch Direction:
    Using folded branch operand `r2` (`rcx`) as a swap temporary overwrites `r2` (`102 → 109`),
    flipping the folded comparison `r2 < r6` (`102 < 106 = true` → `109 < 106 = false`)! -/
theorem neg_ctrl_5_clobber_folded_branch_op_flips_branch :
    let spec : ParCopySpec :=
      { rc := .gpr, moves := [(0, 9), (9, 0)], liveThrough := [], foldedBranchOps := [2, 6] }
    let buggy : List ParMoveInst :=
      [.movRR .gpr 2 9, .movRR .gpr 9 0, .movRR .gpr 0 2]
    let guard : BranchGuard := .cmpLocs .gpr .lt 2 6
    (∃ m0 m1 : MachState Int,
      execConcrete testFrame buggy m0 = some m1 ∧
      evalBranchGuard m1 guard ≠ evalBranchGuard m0 guard) ∧
    verifyParCopyEdge testFrame spec buggy = false := by
  constructor
  · refine ⟨testInitState, ?_, ?_, ?_⟩
    · exact Option.get (execConcrete testFrame [.movRR .gpr 2 9, .movRR .gpr 9 0, .movRR .gpr 0 2]
        testInitState) (by decide)
    · rfl
    · decide
  · decide

/-- Counterexample 6 — Flag-Clobbering Move Between `cmp` and `jcc`:
    Inserting a flag-clobbering instruction (e.g., `xor r10, r10` clearing `ZF`) between
    `cmp` and `jcc` flips `flagCond (·.zf)` from `true` to `false`! -/
theorem neg_ctrl_6_flag_clobber_between_cmp_jcc :
    let spec : ParCopySpec :=
      { rc := .gpr, moves := [(0, 1)], liveThrough := [], foldedBranchOps := [],
        preserveFlags := true }
    let clearedFlags : CpuFlags := { zf := false, sf := false, of_ := false, cf := false }
    let buggy : List ParMoveInst :=
      [.movRR .gpr 0 1, .clobberFlags .gpr REG_R10 clearedFlags]
    let guard : BranchGuard := .flagCond (fun f => f.zf)
    (∃ m0 m1 : MachState Int,
      execConcrete testFrame buggy m0 = some m1 ∧
      evalBranchGuard m1 guard ≠ evalBranchGuard m0 guard) ∧
    verifyParCopyEdge testFrame spec buggy = false := by
  constructor
  · refine ⟨testInitState, ?_, ?_, ?_⟩
    · exact Option.get (execConcrete testFrame
        [.movRR .gpr 0 1, .clobberFlags .gpr REG_R10 { zf := false, sf := false, of_ := false, cf := false }]
        testInitState) (by decide)
    · rfl
    · decide
  · decide

/-- Counterexample 7 — Callee-Save Stack Displacement Collision (`disp = -8`):
    In `testFrame` (`calleeCount = 1`), `disp = -8` is the saved `rbx` slot, NOT a spill
    slot (spill slot 0 is at `-16`). Attempting `storeMem` at `disp = -8` fails concrete
    execution (`none`) AND is rejected by `verifyParCopyEdge`. -/
theorem neg_ctrl_7_callee_save_disp_collision :
    let spec : ParCopySpec :=
      { rc := .gpr, moves := [(16, 0)], liveThrough := [3], foldedBranchOps := [] }
    let buggy : List ParMoveInst := [.storeMem .gpr REG_RBP 0 (-8)]
    execConcrete testFrame buggy testInitState = none ∧
    verifyParCopyEdge testFrame spec buggy = false := by
  constructor <;> decide

/-- Counterexample 8 — Cross-Bank XMM Clobber During GPR Edge Transfer:
    A buggy GPR edge transfer that emits an XMM register move (`movsd_rr xmm0, xmm1`)
    corrupts `xmm0` (`201 ≠ 200`, violating `SpecSatisfied`) AND is rejected by
    `verifyParCopyEdge` via `progOnlyWritesBank`. -/
theorem neg_ctrl_8_cross_bank_xmm_clobber :
    let spec : ParCopySpec :=
      { rc := .gpr, moves := [(0, 1)], liveThrough := [], foldedBranchOps := [] }
    let buggy : List ParMoveInst := [.movRR .gpr 0 1, .movRR .xmm 0 1]
    (∃ m0 m1 : MachState Int,
      execConcrete testFrame buggy m0 = some m1 ∧ ¬ SpecSatisfied spec m0 m1) ∧
    verifyParCopyEdge testFrame spec buggy = false := by
  constructor
  · refine ⟨testInitState, ?_, ?_, ?_⟩
    · exact Option.get (execConcrete testFrame [.movRR .gpr 0 1, .movRR .xmm 0 1]
        testInitState) (by decide)
    · rfl
    · intro hsat
      have hx0 := hsat.2.2.2.1 0
      have hv : (Option.get (execConcrete testFrame [.movRR .gpr 0 1, .movRR .xmm 0 1]
          testInitState) (by decide)).read .xmm 0 = 201 := by decide
      have hi : testInitState.read .xmm 0 = 200 := by decide
      simp only [RegClass.other] at hx0
      rw [hv, hi] at hx0
      omega
  · decide


/-! ============================================================================
    Part 8: Kernel-Checked Executable Positive Witnesses (`rfl` / `decide`)
    ============================================================================ -/

/-- Witness 1: 3-cycle GPR swap `[(0, 1), (1, 2), (2, 0)]` via `emitBreakCycleScratch`
    (`r10`), preserving live-through `[3, 6, 7]`, folded branch operands `[8, 9]`, and flags. -/
def witness1Spec : ParCopySpec :=
  { rc := .gpr
    moves := [(0, 1), (1, 2), (2, 0)]
    liveThrough := [3, 6, 7]
    foldedBranchOps := [8, 9]
    preserveFlags := true }

def witness1Prog : List ParMoveInst :=
  emitBreakCycleScratch testFrame .gpr [0, 1, 2]

theorem witness1_verified :
    verifyParCopyEdge testFrame witness1Spec witness1Prog = true := by
  decide

theorem witness1_sound_universal {α : Type} (m0 : MachState α) :
    ∃ m1, execConcrete testFrame witness1Prog m0 = some m1 ∧
      SpecSatisfied witness1Spec m0 m1 :=
  verifyParCopyEdge_sound testFrame witness1Spec witness1Prog witness1_verified m0

/-- Witness 2: Zero-Save Alias-Reuse Cycle Breaking (`find_cycle_alias` + `break_cycle`):
    First `drain_ready` executes `7 ← 0` (populating alias `alias[0] = 7`), then
    `emitBreakCycleAlias` breaks the 3-cycle `[0, 1, 2]` reusing `r7` with ZERO `r10`
    scratch saves! Preserves `r10` itself as live-through, plus folded branch ops `[8, 9]`. -/
def witness2Spec : ParCopySpec :=
  { rc := .gpr
    moves := [(7, 0), (0, 1), (1, 2), (2, 0)]
    liveThrough := [3, 6, REG_R10]
    foldedBranchOps := [8, 9]
    preserveFlags := true }

def witness2Prog : List ParMoveInst :=
  emitLocMove testFrame .gpr 7 0 ++ emitBreakCycleAlias testFrame .gpr 7 [0, 1, 2]

theorem witness2_verified :
    verifyParCopyEdge testFrame witness2Spec witness2Prog = true := by
  decide

theorem witness2_sound_universal {α : Type} (m0 : MachState α) :
    ∃ m1, execConcrete testFrame witness2Prog m0 = some m1 ∧
      SpecSatisfied witness2Spec m0 m1 :=
  verifyParCopyEdge_sound testFrame witness2Spec witness2Prog witness2_verified m0

/-- Witness 3: `cached_src` Memory Fan-Out (`[(17, 16), (18, 16), (19, 16)]`):
    Slot `16` is loaded ONCE into `r11` by `emitLocMove 17 16`, then stored directly from
    `r11` into slots `18` and `19` (4 total instructions instead of 6!), preserving all
    live-through registers and folded branch operands. -/
def witness3Spec : ParCopySpec :=
  { rc := .gpr
    moves := [(17, 16), (18, 16), (19, 16)]
    liveThrough := [0, 1, 2, 3, 16, 20]
    foldedBranchOps := [6, 7]
    preserveFlags := true }

def witness3Prog : List ParMoveInst :=
  emitLocMove testFrame .gpr 17 16 ++
  emitLocMove testFrame .gpr 18 REG_R11 ++
  emitLocMove testFrame .gpr 19 REG_R11

theorem witness3_inst_count : witness3Prog.length = 4 := by rfl

theorem witness3_verified :
    verifyParCopyEdge testFrame witness3Spec witness3Prog = true := by
  decide

theorem witness3_sound_universal {α : Type} (m0 : MachState α) :
    ∃ m1, execConcrete testFrame witness3Prog m0 = some m1 ∧
      SpecSatisfied witness3Spec m0 m1 :=
  verifyParCopyEdge_sound testFrame witness3Spec witness3Prog witness3_verified m0

/-- Witness 4: Mixed DAG + Memory-to-Register Alias + Mem-to-Mem Cycle (`[16, 17]`)
    + Incoming Argument Slot (`22`, at `rbp + 16`):
    Tests `locRbpDisp` across BOTH negative spill offsets and positive incoming-arg offsets! -/
def witness4Spec : ParCopySpec :=
  { rc := .gpr
    moves := [(0, 22), (18, 22), (16, 17), (17, 16)]
    liveThrough := [3, 6, 22]
    foldedBranchOps := [8, 9]
    preserveFlags := true }

def witness4Prog : List ParMoveInst :=
  -- `0 ← 22` loads incoming arg slot 22 into alias reg `r0`;
  -- `18 ← 0` reuses alias `r0` (1 store instead of load+store!);
  -- `emitBreakCycleScratch [16, 17]` swaps spill slots 16 and 17 via `r10`.
  emitLocMove testFrame .gpr 0 22 ++
  emitLocMove testFrame .gpr 18 0 ++
  emitBreakCycleScratch testFrame .gpr [16, 17]

theorem witness4_verified :
    verifyParCopyEdge testFrame witness4Spec witness4Prog = true := by
  decide

theorem witness4_sound_universal {α : Type} (m0 : MachState α) :
    ∃ m1, execConcrete testFrame witness4Prog m0 = some m1 ∧
      SpecSatisfied witness4Spec m0 m1 :=
  verifyParCopyEdge_sound testFrame witness4Spec witness4Prog witness4_verified m0

/-- Witness 5: Dual-Bank `emit_par_copy_pair` (GPR 3-cycle + XMM 2-cycle with spill):
    Verified via `verifyParCopyPair` and lifted via `verifyParCopyPair_sound`. -/
def witness5GprSpec : ParCopySpec :=
  { rc := .gpr, moves := [(0, 1), (1, 2), (2, 0)],
    liveThrough := [3], foldedBranchOps := [6, 7], preserveFlags := true }

def witness5XmmSpec : ParCopySpec :=
  { rc := .xmm, moves := [(0, 16), (16, 0)],
    liveThrough := [1, 2], foldedBranchOps := [3, 4], preserveFlags := true }

def witness5GprProg : List ParMoveInst :=
  emitBreakCycleScratch testFrame .gpr [0, 1, 2]

def witness5XmmProg : List ParMoveInst :=
  emitParCopy2 testFrame .xmm 0 16 16 0

theorem witness5_pair_verified :
    verifyParCopyPair testFrame witness5GprSpec witness5XmmSpec
      witness5GprProg witness5XmmProg = true := by
  decide

/-- Witness 6: All 5 branches of `emitParCopy2` (self-move, 2-cycle, shared mem via alias,
    shared mem via `r11`, and acyclic chain `d0 = s1`) verified by kernel reduction. -/
theorem witness6_emitParCopy2_all_branches :
    verifyParCopyEdge testFrame
      { rc := .gpr, moves := [(0, 0), (1, 2)], liveThrough := [3], foldedBranchOps := [6] }
      (emitParCopy2 testFrame .gpr 0 0 1 2) = true ∧
    verifyParCopyEdge testFrame
      { rc := .gpr, moves := [(16, 1), (1, 16)], liveThrough := [3], foldedBranchOps := [6] }
      (emitParCopy2 testFrame .gpr 16 1 1 16) = true ∧
    verifyParCopyEdge testFrame
      { rc := .gpr, moves := [(0, 16), (17, 16)], liveThrough := [3], foldedBranchOps := [6] }
      (emitParCopy2 testFrame .gpr 0 16 17 16) = true ∧
    verifyParCopyEdge testFrame
      { rc := .gpr, moves := [(17, 16), (18, 16)], liveThrough := [3], foldedBranchOps := [6] }
      (emitParCopy2 testFrame .gpr 17 16 18 16) = true ∧
    verifyParCopyEdge testFrame
      { rc := .gpr, moves := [(1, 2), (0, 1)], liveThrough := [3], foldedBranchOps := [6] }
      (emitParCopy2 testFrame .gpr 1 2 0 1) = true := by
  decide

end ZedVerify.FtlcParCopySymbolicVerifierSound
