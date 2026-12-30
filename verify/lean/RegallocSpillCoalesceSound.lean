/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Register Allocation Live-Range Splitting, Copy Coalescing, Parallel-Copy
  Sequentialization, and Caller/Callee-Saved Spill Slot Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/RegallocSpillCoalesceSound.lean
  Mirrors:
    - `zed/backend/x64_full/regalloc.zed`
        (`GPR_POOL_REG`, `ra_gpr_pool_reg`, `gpr_slot_of`, `ra_alloc_spill_slot`,
         `slot_ok`, `dying_slot`, `expire_before`, `pick_victim`, `pick_gpr_slot`,
         `run_scan`, `run_scan_best`, `regalloc_fn`;
         former helpers compute_imm_only, analyze_fused_cmps, commit_slot were removed/refactored)
    - `zed/backend/x64_full/regalloc_call_edge.zed` (`ra_alloc_spill_slot`)
    - `zed/backend/x64_full/par_copy.zed`
        (`spill_disp`, `vreg_loc_id`, `loc_rbp_disp`, `is_alias_reg`,
         `tmp_reg_of`, `emit_loc_move`, `emit_par_copy_2`, cycle-breaking
         parallel-copy sequentializer)
    - `zed/backend/abi/regalloc_split.zed`
        (`REMAT_KIND`, `spill_weight_for_depth`, `vreg_spill_cost`,
         `any_call_saturates`, `split_at_call_boundaries`, `run_call_split`)
    - `zed/backend/abi/regalloc_slot.zed`
        (`ra_find_weighted_victim`, `ra_pick_weighted_slot`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Machine ABI, Register Pools, Dense Location IDs & Stack Frame Layout
    Part 2 — Live-Interval Model, Call-Crossing ABI Safety & Pool-Slot Selection
    Part 3 — Spill-Slot Recycling (`alloc_spill_slot`), Active Expiration & Dying-Operand Reuse
    Part 4 — Call-Boundary Live-Range Splitting, Rematerialization & Callee-Save Frame Preservation
    Part 5 — Parallel-Copy Sequentialization (`par_copy.zed`) & Copy-Coalescing Soundness
    Part 6 — End-to-End Composed Pipeline Soundness Theorem
    Part 7 — Constructive Negative-Control Counterexamples (9 guards proven strictly necessary)
    Part 8 — Executable Kernel-Checked Witnesses

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/RegallocSpillCoalesceSound.lean
-/

namespace ZedVerify.RegallocSpillCoalesceSound

-- ============================================================================
-- Part 1: Machine ABI, Register Pools, Dense Location IDs & Stack Frame Layout
-- ============================================================================

/-- Physical x86-64 architectural register count (`0..15` for both GPR and XMM). -/
def REG_COUNT : Nat := 16

/-- Maximum callee-saved GPRs in the x64 allocator pool (`rbx, r12..r15`). -/
def MAX_CALLEE_GPRS : Nat := 5

/-- Maximum caller-saved GPRs in the x64 allocator pool (`rdi, rsi, r8, r9`). -/
def MAX_CALLER_GPRS : Nat := 4

/-- Total allocatable GPR pool size (`5 + 4 = 9`). -/
def GPR_POOL_SIZE : Nat := 9

/-- Maximum allocatable XMM registers (`xmm0..xmm13`; `xmm14`/`xmm15` are scratch). -/
def MAX_XMMS : Nat := 14

/-- Stack slot width in bytes (`8` bytes on x86-64). -/
def STACK_SLOT_BYTES : Nat := 8

/-- SysV AMD64 stack alignment requirement in bytes (`16` bytes). -/
def STACK_ALIGN_BYTES : Nat := 16

/-- Positive `rbp` offset of the first incoming stack argument (`saved rbp` + `ret addr`). -/
def FRAME_INCOMING_ARG_OFF : Int := 16

/-- x86-64 architectural register encodings used as fixed/scratch registers. -/
def REG_RSP : Nat := 4
def REG_RBP : Nat := 5
def REG_R10 : Nat := 10
def REG_R11 : Nat := 11
def XMM_SCRATCH0 : Nat := 14
def XMM_SCRATCH1 : Nat := 15

/-- Register class distinguishing integer GPRs from floating-point XMM registers. -/
inductive RegClass where
  | gpr : RegClass
  | xmm : RegClass
  deriving DecidableEq, Repr

/-- Exact x64 GPR pool mapping mirroring `GPR_POOL_REG` in `zed/backend/x64_full/regalloc.zed`.
    Slots `0..4` are callee-saved (`rbx=3, r12=12, r13=13, r14=14, r15=15`).
    Slots `5..8` are caller-saved (`rdi=7, rsi=6, r8=8, r9=9`). -/
def gprPoolReg : Nat → Option Nat
  | 0 => some 3
  | 1 => some 12
  | 2 => some 13
  | 3 => some 14
  | 4 => some 15
  | 5 => some 7
  | 6 => some 6
  | 7 => some 8
  | 8 => some 9
  | _ => none

/-- Exact inverse mapping mirroring `gpr_slot_of` in `zed/backend/x64_full/regalloc.zed`. -/
def gprSlotOf : Nat → Option Nat
  | 3  => some 0
  | 12 => some 1
  | 13 => some 2
  | 14 => some 3
  | 15 => some 4
  | 7  => some 5
  | 6  => some 6
  | 8  => some 7
  | 9  => some 8
  | _  => none

/-- Returns `true` iff `r` is a SysV AMD64 callee-saved GPR in the allocator pool. -/
def isCalleeSavedReg (rc : RegClass) (r : Nat) : Bool :=
  match rc with
  | .gpr => r == 3 || r == 12 || r == 13 || r == 14 || r == 15
  | .xmm => false

/-- Returns `true` iff `r` is a SysV AMD64 caller-saved register (`r < 16` and not callee-saved/frame). -/
def isCallerSavedReg (rc : RegClass) (r : Nat) : Bool :=
  match rc with
  | .gpr => r < REG_COUNT && !isCalleeSavedReg .gpr r && r != REG_RSP && r != REG_RBP
  | .xmm => r < REG_COUNT

/-- Returns `true` iff `r` is a reserved parallel-copy scratch register (`r10`/`r11` or `xmm14`/`xmm15`). -/
def isScratchReg (rc : RegClass) (r : Nat) : Bool :=
  match rc with
  | .gpr => r == REG_R10 || r == REG_R11
  | .xmm => r == XMM_SCRATCH0 || r == XMM_SCRATCH1

/-- Returns `true` iff `r` is a reserved frame/stack register (`rsp`/`rbp`). -/
def isFrameReg (rc : RegClass) (r : Nat) : Bool :=
  match rc with
  | .gpr => r == REG_RSP || r == REG_RBP
  | .xmm => false

/-- Mirrors `is_alias_reg` in `zed/backend/x64_full/par_copy.zed`. -/
def isAliasReg (rc : RegClass) (locId : Nat) : Bool :=
  locId < REG_COUNT && !isScratchReg rc locId

/-- Mirrors `tmp_reg_of` in `zed/backend/x64_full/par_copy.zed` (`r11` for GPR, `xmm14` for XMM). -/
def tmpRegOf (rc : RegClass) : Nat :=
  match rc with
  | .gpr => REG_R11
  | .xmm => XMM_SCRATCH0

/-- Cycle-breaking scratch register in `par_copy.zed` (`r10` for GPR, `xmm15` for XMM). -/
def cycleScratchOf (rc : RegClass) : Nat :=
  match rc with
  | .gpr => REG_R10
  | .xmm => XMM_SCRATCH1

theorem gprSlotOf_gprPoolReg (s : Nat) (r : Nat) (h : gprPoolReg s = some r) :
    gprSlotOf r = some s := by
  match s with
  | 0 => simp [gprPoolReg] at h; subst h; rfl
  | 1 => simp [gprPoolReg] at h; subst h; rfl
  | 2 => simp [gprPoolReg] at h; subst h; rfl
  | 3 => simp [gprPoolReg] at h; subst h; rfl
  | 4 => simp [gprPoolReg] at h; subst h; rfl
  | 5 => simp [gprPoolReg] at h; subst h; rfl
  | 6 => simp [gprPoolReg] at h; subst h; rfl
  | 7 => simp [gprPoolReg] at h; subst h; rfl
  | 8 => simp [gprPoolReg] at h; subst h; rfl
  | n + 9 => simp [gprPoolReg] at h

theorem gprPoolReg_gprSlotOf (r : Nat) (s : Nat) (h : gprSlotOf r = some s) :
    gprPoolReg s = some r := by
  match r with
  | 3  => simp [gprSlotOf] at h; subst h; rfl
  | 12 => simp [gprSlotOf] at h; subst h; rfl
  | 13 => simp [gprSlotOf] at h; subst h; rfl
  | 14 => simp [gprSlotOf] at h; subst h; rfl
  | 15 => simp [gprSlotOf] at h; subst h; rfl
  | 7  => simp [gprSlotOf] at h; subst h; rfl
  | 6  => simp [gprSlotOf] at h; subst h; rfl
  | 8  => simp [gprSlotOf] at h; subst h; rfl
  | 9  => simp [gprSlotOf] at h; subst h; rfl
  | 0 | 1 | 2 | 4 | 5 | 10 | 11 | n + 16 => simp [gprSlotOf] at h

theorem gprPoolReg_injective {s1 s2 r : Nat}
    (h1 : gprPoolReg s1 = some r) (h2 : gprPoolReg s2 = some r) : s1 = s2 := by
  have hs1 := gprSlotOf_gprPoolReg s1 r h1
  have hs2 := gprSlotOf_gprPoolReg s2 r h2
  rw [hs1] at hs2
  exact Option.some.inj hs2

theorem gprPoolReg_lt_reg_count {s r : Nat} (h : gprPoolReg s = some r) :
    r < REG_COUNT := by
  match s with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
    simp [gprPoolReg] at h; subst h; decide
  | n + 9 => simp [gprPoolReg] at h

theorem gprPoolReg_some_iff_lt (s : Nat) :
    (∃ r, gprPoolReg s = some r) ↔ s < GPR_POOL_SIZE := by
  constructor
  · intro ⟨r, h⟩
    match s with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
    | n + 9 => simp [gprPoolReg] at h
  · intro hlt
    match s with
    | 0 => exact ⟨3, rfl⟩
    | 1 => exact ⟨12, rfl⟩
    | 2 => exact ⟨13, rfl⟩
    | 3 => exact ⟨14, rfl⟩
    | 4 => exact ⟨15, rfl⟩
    | 5 => exact ⟨7, rfl⟩
    | 6 => exact ⟨6, rfl⟩
    | 7 => exact ⟨8, rfl⟩
    | 8 => exact ⟨9, rfl⟩
    | n + 9 => simp only [GPR_POOL_SIZE] at hlt; omega

theorem gprPoolReg_not_scratch {s r : Nat} (h : gprPoolReg s = some r) :
    isScratchReg .gpr r = false := by
  match s with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
    simp [gprPoolReg] at h; subst h; rfl
  | n + 9 => simp [gprPoolReg] at h

theorem gprPoolReg_not_frame {s r : Nat} (h : gprPoolReg s = some r) :
    isFrameReg .gpr r = false := by
  match s with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
    simp [gprPoolReg] at h; subst h; rfl
  | n + 9 => simp [gprPoolReg] at h

theorem gprPoolReg_callee_iff {s r : Nat} (h : gprPoolReg s = some r) :
    isCalleeSavedReg .gpr r = true ↔ s < MAX_CALLEE_GPRS := by
  match s with
  | 0 | 1 | 2 | 3 | 4 =>
    simp [gprPoolReg] at h; subst h; decide
  | 5 | 6 | 7 | 8 =>
    simp [gprPoolReg] at h; subst h; decide
  | n + 9 => simp [gprPoolReg] at h

theorem gprPoolReg_caller_iff {s r : Nat} (h : gprPoolReg s = some r) :
    isCallerSavedReg .gpr r = true ↔ MAX_CALLEE_GPRS ≤ s ∧ s < GPR_POOL_SIZE := by
  match s with
  | 0 | 1 | 2 | 3 | 4 =>
    simp [gprPoolReg] at h; subst h; decide
  | 5 | 6 | 7 | 8 =>
    simp [gprPoolReg] at h; subst h; decide
  | n + 9 => simp [gprPoolReg] at h

theorem tmpReg_ne_cycleScratch (rc : RegClass) :
    tmpRegOf rc ≠ cycleScratchOf rc := by
  cases rc <;> decide

theorem tmpReg_is_scratch (rc : RegClass) :
    isScratchReg rc (tmpRegOf rc) = true := by
  cases rc <;> rfl

theorem cycleScratch_is_scratch (rc : RegClass) :
    isScratchReg rc (cycleScratchOf rc) = true := by
  cases rc <;> rfl

theorem aliasReg_not_scratch (rc : RegClass) (id : Nat) (h : isAliasReg rc id = true) :
    id ≠ tmpRegOf rc ∧ id ≠ cycleScratchOf rc := by
  cases rc <;> simp [isAliasReg, isScratchReg, tmpRegOf, cycleScratchOf,
    REG_R10, REG_R11, XMM_SCRATCH0, XMM_SCRATCH1] at h ⊢ <;> omega

-- ----------------------------------------------------------------------------
-- Dense Location IDs (`vreg_loc_id` / `loc_rbp_disp` in `par_copy.zed`)
-- ----------------------------------------------------------------------------

/-- Abstract machine location for parallel copies and register allocation. -/
inductive Loc where
  | reg (r : Nat) : Loc
  | spill (slot : Nat) : Loc
  | incoming (argIdx : Nat) : Loc
  deriving DecidableEq, Repr

/-- Well-formedness of a location relative to `spillSlots`. -/
def LocValid (spillSlots : Nat) : Loc → Prop
  | .reg r => r < REG_COUNT
  | .spill s => s < spillSlots
  | .incoming _ => True

/-- Dense location ID encoding mirroring `vreg_loc_id` and `loc_rbp_disp`:
    - `0..15`: physical registers
    - `16 .. 16 + spillSlots - 1`: spill slots
    - `16 + spillSlots + k`: incoming stack arguments. -/
def locToId (spillSlots : Nat) : Loc → Nat
  | .reg r => r
  | .spill s => REG_COUNT + s
  | .incoming k => REG_COUNT + spillSlots + k

/-- Exact inverse decoding of dense location IDs. -/
def idToLoc (spillSlots : Nat) (id : Nat) : Loc :=
  if id < REG_COUNT then
    .reg id
  else if id - REG_COUNT < spillSlots then
    .spill (id - REG_COUNT)
  else
    .incoming (id - REG_COUNT - spillSlots)

theorem idToLoc_locToId (spillSlots : Nat) (l : Loc) (hv : LocValid spillSlots l) :
    idToLoc spillSlots (locToId spillSlots l) = l := by
  cases l with
  | reg r =>
    simp only [LocValid] at hv
    simp only [locToId, idToLoc, hv, ↓reduceIte]
  | spill s =>
    simp only [LocValid] at hv
    have h1 : ¬ (REG_COUNT + s < REG_COUNT) := by omega
    have h3 : REG_COUNT + s - REG_COUNT = s := by omega
    simp only [locToId, idToLoc, h1, ↓reduceIte, h3, hv]
  | incoming k =>
    have h1 : ¬ (REG_COUNT + spillSlots + k < REG_COUNT) := by omega
    have h2 : ¬ (REG_COUNT + spillSlots + k - REG_COUNT < spillSlots) := by omega
    have h3 : REG_COUNT + spillSlots + k - REG_COUNT - spillSlots = k := by omega
    simp only [locToId, idToLoc, h1, ↓reduceIte, h2, h3]

theorem locToId_injective (spillSlots : Nat) {l1 l2 : Loc}
    (hv1 : LocValid spillSlots l1) (hv2 : LocValid spillSlots l2)
    (heq : locToId spillSlots l1 = locToId spillSlots l2) : l1 = l2 := by
  have h1 := idToLoc_locToId spillSlots l1 hv1
  have h2 := idToLoc_locToId spillSlots l2 hv2
  rw [heq] at h1
  rw [← h1, h2]

theorem locToId_reg_lt_spill (spillSlots r s : Nat) (hr : r < REG_COUNT) :
    locToId spillSlots (.reg r) < locToId spillSlots (.spill s) := by
  simp only [locToId]; omega

theorem locToId_spill_lt_incoming (spillSlots s k : Nat) (hs : s < spillSlots) :
    locToId spillSlots (.spill s) < locToId spillSlots (.incoming k) := by
  simp only [locToId]; omega

-- ----------------------------------------------------------------------------
-- Stack Frame Layout, `rbp` Displacements & 16-Byte Alignment
-- ----------------------------------------------------------------------------

/-- Mirrors `align_pad(raw, 16)` in `bytes_util.zed` / `regalloc.zed`. -/
def alignPad (raw align : Nat) : Nat :=
  if align == 0 then 0
  else
    let rem := raw % align
    if rem == 0 then 0 else align - rem

/-- Signed `rbp` byte displacement of callee-saved register save slot `i` (`0 ≤ i < calleeCount`). -/
def calleeSaveDisp (i : Nat) : Int :=
  -(STACK_SLOT_BYTES : Int) * ((i + 1 : Nat) : Int)

/-- Signed `rbp` byte displacement of spill slot `slot`, mirroring `spill_disp` in `par_copy.zed`:
    `-8 * (calleeCount + slot + 1)`. -/
def spillDisp (calleeCount slot : Nat) : Int :=
  -(STACK_SLOT_BYTES : Int) * ((calleeCount + slot + 1 : Nat) : Int)

/-- Signed `rbp` byte displacement of incoming stack argument `k`, mirroring `loc_rbp_disp`:
    `16 + k * 8`. -/
def incomingArgDisp (k : Nat) : Int :=
  FRAME_INCOMING_ARG_OFF + (k : Int) * (STACK_SLOT_BYTES : Int)

/-- Mirrors `loc_rbp_disp` in `par_copy.zed` on memory location IDs `id ≥ REG_COUNT`. -/
def locRbpDisp (calleeCount spillSlots locId : Nat) : Int :=
  let idx := locId - REG_COUNT
  if idx < spillSlots then
    spillDisp calleeCount idx
  else
    incomingArgDisp (idx - spillSlots)

/-- Total frame bytes and `sub rsp, imm` size mirroring `regalloc_fn` in `regalloc.zed`. -/
structure FrameLayout where
  calleeCount : Nat
  spillSlots  : Nat
  coldSlots   : Nat
  maxOutStack : Nat
  deriving DecidableEq, Repr

def FrameLayout.rawBytes (f : FrameLayout) : Nat :=
  (f.calleeCount + f.spillSlots + f.coldSlots + f.maxOutStack) * STACK_SLOT_BYTES

def FrameLayout.alignedTotal (f : FrameLayout) : Nat :=
  f.rawBytes + alignPad f.rawBytes STACK_ALIGN_BYTES

def FrameLayout.subRsp (f : FrameLayout) : Nat :=
  f.alignedTotal - f.calleeCount * STACK_SLOT_BYTES

/-- Two 8-byte stack slots at displacements `d1` and `d2` are byte-disjoint iff `|d1 - d2| ≥ 8`. -/
def SlotsDisjoint (d1 d2 : Int) : Prop :=
  d1 + (STACK_SLOT_BYTES : Int) ≤ d2 ∨ d2 + (STACK_SLOT_BYTES : Int) ≤ d1

theorem alignPad_aligned (raw align : Nat) (ha : align > 0) :
    (raw + alignPad raw align) % align = 0 := by
  have hne : (align == 0) = false := by
    cases align with
    | zero => omega
    | succ k => rfl
  simp only [alignPad, hne, Bool.false_eq_true, ↓reduceIte]
  by_cases hrem : raw % align = 0
  · simp [hrem]
  · have hbeq : (raw % align == 0) = false := by simp [hrem]
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hlt : raw % align < align := Nat.mod_lt raw ha
    have hdiv := Nat.div_add_mod raw align
    have hmul : align * (raw / align + 1) = align * (raw / align) + align := Nat.mul_succ align (raw / align)
    have hsum : raw + (align - raw % align) = align * (raw / align + 1) := by omega
    rw [hsum]
    exact Nat.mul_mod_right align (raw / align + 1)

theorem frame_alignedTotal_mod_16 (f : FrameLayout) :
    f.alignedTotal % STACK_ALIGN_BYTES = 0 :=
  alignPad_aligned f.rawBytes STACK_ALIGN_BYTES (by decide)

theorem frame_callee_plus_subRsp_eq_alignedTotal (f : FrameLayout) :
    f.calleeCount * STACK_SLOT_BYTES + f.subRsp = f.alignedTotal := by
  have hle : f.calleeCount * STACK_SLOT_BYTES ≤ f.alignedTotal := by
    simp only [FrameLayout.alignedTotal, FrameLayout.rawBytes, STACK_SLOT_BYTES]
    omega
  simp only [FrameLayout.subRsp]
  omega

theorem frame_total_rsp_shift_aligned_16 (f : FrameLayout) :
    (f.calleeCount * STACK_SLOT_BYTES + f.subRsp) % STACK_ALIGN_BYTES = 0 := by
  rw [frame_callee_plus_subRsp_eq_alignedTotal]
  exact frame_alignedTotal_mod_16 f

theorem calleeSaveDisp_disjoint {i j : Nat} (hne : i ≠ j) :
    SlotsDisjoint (calleeSaveDisp i) (calleeSaveDisp j) := by
  simp only [SlotsDisjoint, calleeSaveDisp, STACK_SLOT_BYTES]
  omega

theorem spillDisp_disjoint (calleeCount : Nat) {s1 s2 : Nat} (hne : s1 ≠ s2) :
    SlotsDisjoint (spillDisp calleeCount s1) (spillDisp calleeCount s2) := by
  simp only [SlotsDisjoint, spillDisp, STACK_SLOT_BYTES]
  omega

theorem incomingArgDisp_disjoint {k1 k2 : Nat} (hne : k1 ≠ k2) :
    SlotsDisjoint (incomingArgDisp k1) (incomingArgDisp k2) := by
  simp only [SlotsDisjoint, incomingArgDisp, FRAME_INCOMING_ARG_OFF, STACK_SLOT_BYTES]
  omega

theorem callee_and_spill_disjoint {calleeCount i s : Nat} (hi : i < calleeCount) :
    SlotsDisjoint (calleeSaveDisp i) (spillDisp calleeCount s) := by
  simp only [SlotsDisjoint, calleeSaveDisp, spillDisp, STACK_SLOT_BYTES]
  omega

theorem callee_and_incoming_disjoint (i k : Nat) :
    SlotsDisjoint (calleeSaveDisp i) (incomingArgDisp k) := by
  simp only [SlotsDisjoint, calleeSaveDisp, incomingArgDisp,
    FRAME_INCOMING_ARG_OFF, STACK_SLOT_BYTES]
  omega

theorem spill_and_incoming_disjoint (calleeCount s k : Nat) :
    SlotsDisjoint (spillDisp calleeCount s) (incomingArgDisp k) := by
  simp only [SlotsDisjoint, spillDisp, incomingArgDisp,
    FRAME_INCOMING_ARG_OFF, STACK_SLOT_BYTES]
  omega

theorem spillDisp_injective (calleeCount : Nat) {s1 s2 : Nat}
    (h : spillDisp calleeCount s1 = spillDisp calleeCount s2) : s1 = s2 := by
  simp only [spillDisp, STACK_SLOT_BYTES] at h
  omega

theorem locRbpDisp_spill (calleeCount spillSlots s : Nat) (hs : s < spillSlots) :
    locRbpDisp calleeCount spillSlots (locToId spillSlots (.spill s)) =
      spillDisp calleeCount s := by
  have h1 : REG_COUNT + s - REG_COUNT = s := by omega
  simp only [locRbpDisp, locToId, h1, hs, ↓reduceIte]

theorem locRbpDisp_incoming (calleeCount spillSlots k : Nat) :
    locRbpDisp calleeCount spillSlots (locToId spillSlots (.incoming k)) =
      incomingArgDisp k := by
  have h1 : REG_COUNT + spillSlots + k - REG_COUNT = spillSlots + k := by omega
  have h2 : ¬ (spillSlots + k < spillSlots) := by omega
  have h3 : spillSlots + k - spillSlots = k := by omega
  simp only [locRbpDisp, locToId, h1, h2, ↓reduceIte, h3]

theorem locRbpDisp_disjoint_distinct_mem {calleeCount spillSlots id1 id2 : Nat}
    (h1 : REG_COUNT ≤ id1) (h2 : REG_COUNT ≤ id2) (hne : id1 ≠ id2) :
    SlotsDisjoint (locRbpDisp calleeCount spillSlots id1)
                  (locRbpDisp calleeCount spillSlots id2) := by
  simp only [locRbpDisp]
  split
  · rename_i hlt1
    split
    · rename_i hlt2
      apply spillDisp_disjoint
      omega
    · exact spill_and_incoming_disjoint calleeCount _ _
  · split
    · exact Or.symm (spill_and_incoming_disjoint calleeCount _ _)
    · apply incomingArgDisp_disjoint
      omega

-- ============================================================================
-- Part 2: Live-Interval Model, Call-Crossing ABI Safety & Pool-Slot Selection
-- ============================================================================

/-- Rematerialization kind mirroring `REMAT_KIND` in `zed/backend/abi/regalloc_split.zed`. -/
inductive RematKind where
  | none  : RematKind
  | const (val : Int) : RematKind
  | addr  (off : Int) : RematKind
  deriving DecidableEq, Repr

/-- A single SSA virtual register live interval. -/
structure Interval where
  vreg      : Nat
  startPos  : Nat
  endPos    : Nat
  regClass  : RegClass
  fixedReg  : Option Nat := none
  remat     : RematKind := .none
  loopDepth : Nat := 0
  deriving DecidableEq, Repr

/-- Well-formedness of a live interval (`startPos ≤ endPos`). -/
def Interval.wf (iv : Interval) : Prop :=
  iv.startPos ≤ iv.endPos

/-- Closed-interval overlap predicate (`[s1, e1] ∩ [s2, e2] ≠ ∅`). -/
def Overlaps (a b : Interval) : Prop :=
  a.startPos ≤ b.endPos ∧ b.startPos ≤ a.endPos

/-- Decidable boolean version of `Overlaps`. -/
def overlapsB (a b : Interval) : Bool :=
  a.startPos ≤ b.endPos && b.startPos ≤ a.endPos

theorem overlapsB_true_iff (a b : Interval) :
    overlapsB a b = true ↔ Overlaps a b := by
  simp [overlapsB, Overlaps]

theorem overlaps_symm {a b : Interval} (h : Overlaps a b) : Overlaps b a :=
  ⟨h.2, h.1⟩

theorem overlaps_refl {a : Interval} (hwf : a.wf) : Overlaps a a :=
  ⟨hwf, hwf⟩

theorem not_overlaps_of_lt {a b : Interval} (h : a.endPos < b.startPos) :
    ¬ Overlaps a b := by
  intro ⟨_, h2⟩
  omega

/-- Strict interior call crossing: a call at `c` lies strictly between `startPos` and `endPos`
    (matching `first_call_idx_in_range` in `regalloc_split.zed` and `live.crosses_call`). -/
def CrossesCall (iv : Interval) (calls : List Nat) : Prop :=
  ∃ c ∈ calls, iv.startPos < c ∧ c < iv.endPos

/-- Decidable boolean version of `CrossesCall`. -/
def crossesCallB (iv : Interval) (calls : List Nat) : Bool :=
  calls.any (fun c => iv.startPos < c && c < iv.endPos)

theorem crossesCallB_true_iff (iv : Interval) (calls : List Nat) :
    crossesCallB iv calls = true ↔ CrossesCall iv calls := by
  induction calls with
  | nil => simp [crossesCallB, CrossesCall]
  | cons c cs ih =>
    simp only [crossesCallB, List.any_cons, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, CrossesCall, List.mem_cons]
    constructor
    · intro h
      cases h with
      | inl h1 => exact ⟨c, Or.inl rfl, h1⟩
      | inr h2 =>
        have ⟨c', hmem, hlt⟩ := ih.mp h2
        exact ⟨c', Or.inr hmem, hlt⟩
    · intro ⟨c', hmem, hlt⟩
      cases hmem with
      | inl heq => subst heq; exact Or.inl hlt
      | inr hmem' => exact Or.inr (ih.mpr ⟨c', hmem', hlt⟩)

/-- Allocation assignment for a virtual register interval. -/
inductive AllocTarget where
  | reg   (r : Nat) : AllocTarget
  | spill (slot : Nat) : AllocTarget
  | remat (val : Int) : AllocTarget
  deriving DecidableEq, Repr

/-- Complete validity predicate for a register allocation assignment `alloc : Nat → AllocTarget`
    over a list of intervals `ivs` and call sites `calls`. -/
structure RegAllocValid (ivs : List Interval) (calls : List Nat)
    (alloc : Nat → AllocTarget) : Prop where
  /-- Assigned physical registers are in bounds and never scratch or frame registers. -/
  regValid : ∀ iv ∈ ivs, ∀ r, alloc iv.vreg = .reg r →
    r < REG_COUNT ∧ isScratchReg iv.regClass r = false ∧ isFrameReg iv.regClass r = false
  /-- Call-crossing intervals never receive a caller-saved register. -/
  callSafe : ∀ iv ∈ ivs, CrossesCall iv calls → ∀ r, alloc iv.vreg = .reg r →
    isCallerSavedReg iv.regClass r = false
  /-- Overlapping intervals of the same register class never share a physical register. -/
  regDisjoint : ∀ iv1 ∈ ivs, ∀ iv2 ∈ ivs, iv1.vreg ≠ iv2.vreg →
    iv1.regClass = iv2.regClass → Overlaps iv1 iv2 →
    ∀ r1 r2, alloc iv1.vreg = .reg r1 → alloc iv2.vreg = .reg r2 → r1 ≠ r2
  /-- Overlapping intervals (even across GPR/XMM) never share a spill slot. -/
  spillDisjoint : ∀ iv1 ∈ ivs, ∀ iv2 ∈ ivs, iv1.vreg ≠ iv2.vreg →
    Overlaps iv1 iv2 →
    ∀ s1 s2, alloc iv1.vreg = .spill s1 → alloc iv2.vreg = .spill s2 → s1 ≠ s2
  /-- Fixed-register constraints are honored when assigned a register. -/
  fixedOk : ∀ iv ∈ ivs, ∀ fr, iv.fixedReg = some fr → ∀ r, alloc iv.vreg = .reg r → r = fr
  /-- Rematerialization targets only apply to intervals with matching `.const v` remat kind. -/
  rematOk : ∀ iv ∈ ivs, ∀ v, alloc iv.vreg = .remat v → iv.remat = .const v

-- ----------------------------------------------------------------------------
-- Pool Slot Selection (`slot_ok` in `regalloc.zed`) & Loop-Depth Spill Weights
-- ----------------------------------------------------------------------------

/-- Mirrors `slot_ok(cx, sl, cc)` in `zed/backend/x64_full/regalloc.zed`. -/
def slotOk (kCal kClr : Nat) (sl : Nat) (crossesCall : Bool) : Bool :=
  (sl < kCal) || (!crossesCall && MAX_CALLEE_GPRS ≤ sl && sl < MAX_CALLEE_GPRS + kClr)

theorem slotOk_implies_callee_when_crossing {kCal kClr sl : Nat}
    (hkCal : kCal ≤ MAX_CALLEE_GPRS)
    (h : slotOk kCal kClr sl true = true) :
    sl < MAX_CALLEE_GPRS := by
  simp only [slotOk, Bool.not_true, Bool.false_and, Bool.or_false, decide_eq_true_eq] at h
  omega

theorem slotOk_implies_call_safe {kCal kClr sl r : Nat}
    (hkCal : kCal ≤ MAX_CALLEE_GPRS)
    (hpool : gprPoolReg sl = some r)
    (hok : slotOk kCal kClr sl true = true) :
    isCalleeSavedReg .gpr r = true ∧ isCallerSavedReg .gpr r = false := by
  have hlt : sl < MAX_CALLEE_GPRS := slotOk_implies_callee_when_crossing hkCal hok
  have hcal : isCalleeSavedReg .gpr r = true := (gprPoolReg_callee_iff hpool).mpr hlt
  have hclr : isCallerSavedReg .gpr r = false := by
    cases h : isCallerSavedReg .gpr r with
    | false => rfl
    | true =>
      have ⟨hge, _⟩ := (gprPoolReg_caller_iff hpool).mp h
      omega
  exact ⟨hcal, hclr⟩

theorem slotOk_implies_valid_pool_slot {kCal kClr sl : Nat} (cc : Bool)
    (hkCal : kCal ≤ MAX_CALLEE_GPRS)
    (hkClr : kClr ≤ MAX_CALLER_GPRS)
    (hok : slotOk kCal kClr sl cc = true) :
    sl < GPR_POOL_SIZE := by
  simp only [slotOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  cases hok with
  | inl h1 =>
    simp only [GPR_POOL_SIZE, MAX_CALLEE_GPRS] at *; omega
  | inr h2 =>
    simp only [GPR_POOL_SIZE, MAX_CALLEE_GPRS, MAX_CALLER_GPRS] at *; omega

/-- Maximum loop depth exponent (`5`, giving `8^5 = 32768`) mirroring `RA_MAX_LOOP_DEPTH`. -/
def RA_MAX_LOOP_DEPTH : Nat := 5

/-- Clamped loop-depth spill weight (`8^min(depth, 5)`) mirroring `spill_weight_for_depth`. -/
def spillWeightForDepth (depth : Nat) : Nat :=
  let d := min depth RA_MAX_LOOP_DEPTH
  1 <<< (d * 3)

/-- Effective spill cost mirroring `vreg_spill_cost` in `regalloc_split.zed`. -/
def vregSpillCost (iv : Interval) : Nat :=
  match iv.remat with
  | .none => spillWeightForDepth iv.loopDepth
  | .const _ => 0
  | .addr _ => 0

theorem spillWeightForDepth_pos (d : Nat) : 0 < spillWeightForDepth d := by
  unfold spillWeightForDepth RA_MAX_LOOP_DEPTH
  match d with
  | 0 | 1 | 2 | 3 | 4 => decide
  | n + 5 =>
    have hmin : min (n + 5) 5 = 5 := by omega
    rw [hmin]
    decide

theorem spillWeightForDepth_le_max (d : Nat) : spillWeightForDepth d ≤ 32768 := by
  unfold spillWeightForDepth RA_MAX_LOOP_DEPTH
  match d with
  | 0 | 1 | 2 | 3 | 4 => decide
  | n + 5 =>
    have hmin : min (n + 5) 5 = 5 := by omega
    rw [hmin]
    decide

theorem spillWeightForDepth_mono {d1 d2 : Nat} (h : d1 ≤ d2) :
    spillWeightForDepth d1 ≤ spillWeightForDepth d2 := by
  unfold spillWeightForDepth RA_MAX_LOOP_DEPTH
  have h1 : min d1 5 ≤ min d2 5 := by omega
  have h2 : min d2 5 ≤ 5 := by omega
  generalize min d1 5 = a at h1
  generalize min d2 5 = b at h1 h2
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | decide | omega

theorem vregSpillCost_remat_le_nonremat (iv1 iv2 : Interval)
    (h1 : iv1.remat ≠ .none) :
    vregSpillCost iv1 ≤ vregSpillCost iv2 := by
  cases hr : iv1.remat with
  | none => exact absurd hr h1
  | const _ => simp [vregSpillCost, hr]
  | addr _ => simp [vregSpillCost, hr]

-- ============================================================================
-- Part 3: Spill-Slot Recycling (`alloc_spill_slot`), Active Expiration &
--         Dying-Operand Reuse
-- ============================================================================

/-- Entry in the spill-slot recycling pool recording `(slotId, lastEndPos)`. -/
structure SpillEntry where
  slot   : Nat
  endPos : Nat
  deriving DecidableEq, Repr

/-- Spill-slot allocator state mirroring `(sh: MinHeap, next_sp: int)` in `regalloc.zed`. -/
structure SpillAllocState where
  entries  : List SpillEntry
  nextSlot : Nat
  deriving DecidableEq, Repr

/-- Finds and extracts an expired spill entry with `entry.endPos < sPos`, if any. -/
def takeExpiredSpill (sPos : Nat) : List SpillEntry → Option (SpillEntry × List SpillEntry)
  | [] => none
  | e :: rest =>
    if e.endPos < sPos then
      some (e, rest)
    else
      match takeExpiredSpill sPos rest with
      | none => none
      | some (found, rest') => some (found, e :: rest')

/-- Allocates a spill slot for an interval `[sPos, ePos]`, mirroring `alloc_spill_slot`
    in `zed/backend/x64_full/regalloc.zed`. -/
def allocSpillSlot (st : SpillAllocState) (sPos ePos : Nat) : Nat × SpillAllocState :=
  match takeExpiredSpill sPos st.entries with
  | some (e, rest) =>
    (e.slot, { entries := { slot := e.slot, endPos := ePos } :: rest, nextSlot := st.nextSlot })
  | none =>
    (st.nextSlot, { entries := { slot := st.nextSlot, endPos := ePos } :: st.entries,
                    nextSlot := st.nextSlot + 1 })

/-- Recorded spill assignment history `(interval, assignedSlot)`. -/
abbrev SpillHistory := List (Interval × Nat)

/-- Core invariant of the spill-slot recycling pool relative to historical assignments:
    1. Every entry's slot is `< nextSlot`.
    2. Entry slot IDs are pairwise distinct (`List.Pairwise`).
    3. Every historical assignment `(iv, sl)` has a corresponding entry in `entries`
       whose recorded `endPos` is `≥ iv.endPos`. -/
structure SpillPoolInv (st : SpillAllocState) (hist : SpillHistory) : Prop where
  entriesBounded : ∀ e ∈ st.entries, e.slot < st.nextSlot
  entriesUnique  : List.Pairwise (fun a b => a.slot ≠ b.slot) st.entries
  histCovered    : ∀ p ∈ hist,
    ∃ e ∈ st.entries, e.slot = p.2 ∧ p.1.endPos ≤ e.endPos

theorem spillPoolInv_init : SpillPoolInv { entries := [], nextSlot := 0 } [] where
  entriesBounded := by intro e he; cases he
  entriesUnique  := List.Pairwise.nil
  histCovered    := by intro p hp; cases hp

theorem pairwise_slot_unique {es : List SpillEntry}
    (hpw : List.Pairwise (fun a b => a.slot ≠ b.slot) es)
    {a b : SpillEntry} (ha : a ∈ es) (hb : b ∈ es) (hslot : a.slot = b.slot) : a = b := by
  induction es with
  | nil => cases ha
  | cons hd tl ih =>
    cases hpw with
    | cons hne hpw_tl =>
      cases ha with
      | head =>
        cases hb with
        | head => rfl
        | tail _ hbt => exact absurd hslot (hne b hbt)
      | tail _ hat =>
        cases hb with
        | head => exact absurd hslot.symm (hne a hat)
        | tail _ hbt => exact ih hpw_tl hat hbt

theorem takeExpiredSpill_sound {sPos : Nat} {es rest : List SpillEntry} {found : SpillEntry}
    (hpw : List.Pairwise (fun a b => a.slot ≠ b.slot) es)
    (h : takeExpiredSpill sPos es = some (found, rest)) :
    found ∈ es ∧ found.endPos < sPos ∧
    List.Pairwise (fun a b => a.slot ≠ b.slot) rest ∧
    (∀ x ∈ rest, x ∈ es ∧ x.slot ≠ found.slot) ∧
    (∀ x ∈ es, x.slot ≠ found.slot → x ∈ rest) := by
  induction es generalizing rest with
  | nil => simp [takeExpiredSpill] at h
  | cons e tl ih =>
    cases hpw with
    | cons hne hpw_tl =>
      simp only [takeExpiredSpill] at h
      split at h
      · rename_i hlt
        injection h with hpair
        have hf : found = e := by cases hpair; rfl
        have hr : rest = tl := by cases hpair; rfl
        subst hf; subst hr
        refine ⟨List.mem_cons_self, hlt, hpw_tl, ?_, ?_⟩
        · intro x hx
          exact ⟨List.mem_cons_of_mem found hx, fun heq => hne x hx heq.symm⟩
        · intro x hx hslot
          cases hx with
          | head => exact absurd rfl hslot
          | tail _ htl => exact htl
      · cases hrec : takeExpiredSpill sPos tl with
        | none => simp [hrec] at h
        | some p =>
          rcases p with ⟨f', r'⟩
          simp only [hrec] at h
          injection h with hpair
          have hf : found = f' := by cases hpair; rfl
          have hr : rest = e :: r' := by cases hpair; rfl
          subst hf; subst hr
          have ⟨hmem, hlt, hpw_r, hsub, hcov⟩ := ih hpw_tl hrec
          have hne_ef : e.slot ≠ found.slot := hne found hmem
          refine ⟨List.mem_cons_of_mem e hmem, hlt, ?_, ?_, ?_⟩
          · exact List.Pairwise.cons (fun x hx => hne x (hsub x hx).1) hpw_r
          · intro x hx
            cases hx with
            | head => exact ⟨List.mem_cons_self, hne_ef⟩
            | tail _ htl =>
              have ⟨hm, hs⟩ := hsub x htl
              exact ⟨List.mem_cons_of_mem e hm, hs⟩
          · intro x hx hslot
            cases hx with
            | head => exact List.mem_cons_self
            | tail _ htl => exact List.mem_cons_of_mem e (hcov x htl hslot)

/-- Main spill-slot recycling invariant preservation and non-overlap theorem:
    allocating a spill slot for well-formed interval `iv` (`iv.startPos ≤ iv.endPos`):
    1. Preserves `SpillPoolInv`.
    2. Assigns a slot `< st'.nextSlot`.
    3. Guarantees that every historical interval assigned the same slot `sl` has
       `prev.endPos < iv.startPos`, so it CANNOT overlap `iv`. -/
theorem allocSpillSlot_sound {st : SpillAllocState} {hist : SpillHistory}
    (hinv : SpillPoolInv st hist) (iv : Interval) (hwf : iv.wf) :
    let (sl, st') := allocSpillSlot st iv.startPos iv.endPos
    SpillPoolInv st' ((iv, sl) :: hist) ∧
    sl < st'.nextSlot ∧
    (∀ p ∈ hist, p.2 = sl → p.1.endPos < iv.startPos ∧ ¬ Overlaps p.1 iv) := by
  simp only [allocSpillSlot]
  cases htake : takeExpiredSpill iv.startPos st.entries with
  | some pair =>
    rcases pair with ⟨e, rest⟩
    have ⟨hmem, hlt, hpw_r, hsub, hcov⟩ := takeExpiredSpill_sound hinv.entriesUnique htake
    have he_lt : e.slot < st.nextSlot := hinv.entriesBounded e hmem
    refine ⟨?_, he_lt, ?_⟩
    · constructor
      · intro x hx
        cases hx with
        | head => exact he_lt
        | tail _ htl => exact hinv.entriesBounded x (hsub x htl).1
      · exact List.Pairwise.cons (fun x hx hEq => (hsub x hx).2 hEq.symm) hpw_r
      · intro p hp
        cases hp with
        | head =>
          exact ⟨{ slot := e.slot, endPos := iv.endPos }, List.mem_cons_self, rfl, Nat.le_refl _⟩
        | tail _ htl =>
          have ⟨ep, hep_mem, hep_sl, hep_le⟩ := hinv.histCovered p htl
          by_cases hsame : ep.slot = e.slot
          · have hep_eq : ep = e := pairwise_slot_unique hinv.entriesUnique hep_mem hmem hsame
            have hep_end : ep.endPos < iv.startPos := by rw [hep_eq]; exact hlt
            have hle_new : p.1.endPos ≤ iv.endPos := by
              simp only [Interval.wf] at hwf; omega
            exact ⟨{ slot := e.slot, endPos := iv.endPos }, List.mem_cons_self,
              by rw [← hsame, hep_sl], hle_new⟩
          · exact ⟨ep, List.mem_cons_of_mem _ (hcov ep hep_mem hsame), hep_sl, hep_le⟩
    · intro p hp hpsl
      have ⟨ep, hep_mem, hep_sl, hep_le⟩ := hinv.histCovered p hp
      have hsame : ep.slot = e.slot := by rw [hep_sl, hpsl]
      have hep_eq : ep = e := pairwise_slot_unique hinv.entriesUnique hep_mem hmem hsame
      have hlt_p : p.1.endPos < iv.startPos := by rw [← hep_eq] at hlt; omega
      exact ⟨hlt_p, not_overlaps_of_lt hlt_p⟩
  | none =>
    refine ⟨?_, Nat.lt_succ_self _, ?_⟩
    · constructor
      · intro x hx
        cases hx with
        | head => exact Nat.lt_succ_self _
        | tail _ htl => exact Nat.lt_succ_of_lt (hinv.entriesBounded x htl)
      · exact List.Pairwise.cons
          (fun x hx hEq => by
            have hlt := hinv.entriesBounded x hx
            dsimp at hEq
            omega)
          hinv.entriesUnique
      · intro p hp
        cases hp with
        | head =>
          exact ⟨{ slot := st.nextSlot, endPos := iv.endPos }, List.mem_cons_self, rfl, Nat.le_refl _⟩
        | tail _ htl =>
          have ⟨ep, hep_mem, hep_sl, hep_le⟩ := hinv.histCovered p htl
          exact ⟨ep, List.mem_cons_of_mem _ hep_mem, hep_sl, hep_le⟩
    · intro p hp hpsl
      have ⟨ep, hep_mem, hep_sl, _⟩ := hinv.histCovered p hp
      have hlt := hinv.entriesBounded ep hep_mem
      have heq : ep.slot = st.nextSlot := by rw [hep_sl, hpsl]
      exfalso
      omega

theorem allocSpillSlot_reuses_when_expired {st : SpillAllocState} {sPos ePos : Nat}
    {found : SpillEntry} {rest : List SpillEntry}
    (htake : takeExpiredSpill sPos st.entries = some (found, rest)) :
    (allocSpillSlot st sPos ePos).1 = found.slot ∧
    (allocSpillSlot st sPos ePos).2.nextSlot = st.nextSlot := by
  simp [allocSpillSlot, htake]

-- ----------------------------------------------------------------------------
-- Active Register Pool Expiration (`expire_before`) & Dying-Operand Reuse
-- ----------------------------------------------------------------------------

/-- Active register entry `(vreg, endPos, physReg)`. -/
structure ActiveReg where
  vreg    : Nat
  endPos  : Nat
  physReg : Nat
  deriving DecidableEq, Repr

/-- Mirrors `expire_before(st, pos)` in `zed/backend/x64_full/regalloc.zed`:
    removes all active entries with `endPos < pos`. -/
def expireBefore (pos : Nat) (active : List ActiveReg) : List ActiveReg :=
  active.filter (fun a => !(a.endPos < pos))

/-- Active pool invariant: every active entry has distinct physical register. -/
def ActivePoolValid (active : List ActiveReg) : Prop :=
  List.Pairwise (fun a b => a.physReg ≠ b.physReg) active

theorem expireBefore_preserves_valid (pos : Nat) (active : List ActiveReg)
    (hv : ActivePoolValid active) : ActivePoolValid (expireBefore pos active) := by
  unfold ActivePoolValid expireBefore
  exact List.Pairwise.filter _ hv

theorem expireBefore_retains_ge (pos : Nat) (active : List ActiveReg) (a : ActiveReg)
    (h : a ∈ expireBefore pos active) : pos ≤ a.endPos := by
  simp only [expireBefore, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at h
  omega

theorem expireBefore_drops_lt (pos : Nat) (active : List ActiveReg) (a : ActiveReg)
    (hlt : a.endPos < pos) : a ∉ expireBefore pos active := by
  simp only [expireBefore, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  intro ⟨_, hnot⟩
  exact hnot hlt

/-- If a register `r` is free in `expireBefore pos active`, then every interval in `active`
    that previously held `r` had `endPos < pos`, so it cannot overlap any interval starting at `pos`. -/
theorem free_after_expire_disjoint {pos r : Nat} {active : List ActiveReg}
    (hfree : ∀ a ∈ expireBefore pos active, a.physReg ≠ r)
    {a : ActiveReg} (hmem : a ∈ active) (hr : a.physReg = r) :
    a.endPos < pos := by
  by_cases hlt : a.endPos < pos
  · exact hlt
  · have hin : a ∈ expireBefore pos active := by
      simp only [expireBefore, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨hmem, hlt⟩
    exact absurd hr (hfree a hin)

/-- Mirrors `dying_slot` in `zed/backend/x64_full/regalloc.zed`:
    an operand `u` is eligible for in-place dying-operand register reuse at instruction `i`
    iff `u < i` and `u.endPos = i` (its last use is instruction `i` itself). -/
def DyingOperandEligible (uStart uEnd i : Nat) : Prop :=
  uStart < i ∧ uEnd = i

/-- Two-address x86-64 in-place ALU semantics (`dst := op(dst, src)`):
    when operand `u` dies at instruction `i` (`uEnd = i`), reusing `u`'s register `r`
    for `i`'s output computes `op(state r, rhs)` before overwriting `r`, preserving all
    other registers `r' ≠ r` and all live values whose `endPos > i`. -/
def execInPlaceAlu (op : Int → Int → Int) (rDst : Nat) (rhsVal : Int)
    (regs : Nat → Int) : Nat → Int :=
  fun r => if r == rDst then op (regs rDst) rhsVal else regs r

theorem dying_operand_reuse_sound (op : Int → Int → Int) (rDst : Nat) (rhsVal : Int)
    (regs : Nat → Int) :
    execInPlaceAlu op rDst rhsVal regs rDst = op (regs rDst) rhsVal ∧
    ∀ r', r' ≠ rDst → execInPlaceAlu op rDst rhsVal regs r' = regs r' := by
  constructor
  · simp [execInPlaceAlu]
  · intro r' hne
    have hbeq : (r' == rDst) = false := beq_false_of_ne hne
    simp [execInPlaceAlu, hbeq]


-- ============================================================================
-- Part 4: Call-Boundary Live-Range Splitting, Rematerialization &
--         Callee-Saved Prologue/Epilogue Frame Preservation
-- ============================================================================

/-- Operational machine state with architectural GPRs, XMMs, and `rbp`-relative stack memory. -/
structure MachState where
  gpr   : Nat → Int
  xmm   : Nat → Int
  stack : Int → Int

/-- Functional update helper for `Nat → Int`. -/
def updNat (f : Nat → Int) (k : Nat) (v : Int) : Nat → Int :=
  fun x => if x == k then v else f x

/-- Functional update helper for `Int → Int`. -/
def updInt (f : Int → Int) (k : Int) (v : Int) : Int → Int :=
  fun x => if x == k then v else f x

theorem updNat_eq (f : Nat → Int) (k : Nat) (v : Int) : updNat f k v k = v := by
  simp [updNat]

theorem updNat_ne (f : Nat → Int) {k x : Nat} (v : Int) (h : x ≠ k) :
    updNat f k v x = f x := by
  have hbeq : (x == k) = false := beq_false_of_ne h
  simp [updNat, hbeq]

theorem updInt_eq (f : Int → Int) (k : Int) (v : Int) : updInt f k v k = v := by
  simp [updInt]

theorem updInt_ne (f : Int → Int) {k x : Int} (v : Int) (h : x ≠ k) :
    updInt f k v x = f x := by
  have hbeq : (x == k) = false := beq_false_of_ne h
  simp [updInt, hbeq]

/-- Abstract x86-64 machine instructions for register allocation, spill/reload,
    rematerialization, callee-save prologue/epilogue, and SysV AMD64 calls. -/
inductive MachInstr where
  | movGprRR      (dst src : Nat) : MachInstr
  | movXmmRR      (dst src : Nat) : MachInstr
  | movGprImm     (dst : Nat) (imm : Int) : MachInstr
  | loadGprStack  (dst : Nat) (disp : Int) : MachInstr
  | storeGprStack (disp : Int) (src : Nat) : MachInstr
  | loadXmmStack  (dst : Nat) (disp : Int) : MachInstr
  | storeXmmStack (disp : Int) (src : Nat) : MachInstr
  | callClobber   (clobGpr : Nat → Int) (clobXmm : Nat → Int) : MachInstr

/-- Single-step operational semantics of `MachInstr`.
    Crucially, `callClobber` arbitrarily overwrites ALL caller-saved GPRs and ALL XMMs,
    while preserving EVERY callee-saved GPR (`isCalleeSavedReg .gpr r = true`), `rsp`/`rbp`,
    and the entire caller stack frame `st.stack`. -/
def execMachInstr (st : MachState) : MachInstr → MachState
  | .movGprRR dst src =>
    { st with gpr := updNat st.gpr dst (st.gpr src) }
  | .movXmmRR dst src =>
    { st with xmm := updNat st.xmm dst (st.xmm src) }
  | .movGprImm dst imm =>
    { st with gpr := updNat st.gpr dst imm }
  | .loadGprStack dst disp =>
    { st with gpr := updNat st.gpr dst (st.stack disp) }
  | .storeGprStack disp src =>
    { st with stack := updInt st.stack disp (st.gpr src) }
  | .loadXmmStack dst disp =>
    { st with xmm := updNat st.xmm dst (st.stack disp) }
  | .storeXmmStack disp src =>
    { st with stack := updInt st.stack disp (st.xmm src) }
  | .callClobber clobGpr clobXmm =>
    { gpr := fun r => if isCallerSavedReg .gpr r then clobGpr r else st.gpr r
      xmm := fun r => if isCallerSavedReg .xmm r then clobXmm r else st.xmm r
      stack := st.stack }

/-- Multi-step operational semantics of a machine instruction sequence. -/
def execMachProg (prog : List MachInstr) (st : MachState) : MachState :=
  prog.foldl execMachInstr st

theorem execMachProg_nil (st : MachState) : execMachProg [] st = st := rfl

theorem execMachProg_cons (i : MachInstr) (is : List MachInstr) (st : MachState) :
    execMachProg (i :: is) st = execMachProg is (execMachInstr st i) := rfl

theorem execMachProg_append (p1 p2 : List MachInstr) (st : MachState) :
    execMachProg (p1 ++ p2) st = execMachProg p2 (execMachProg p1 st) := by
  induction p1 generalizing st with
  | nil => rfl
  | cons i is ih =>
    simp only [List.cons_append, execMachProg_cons]
    exact ih (execMachInstr st i)

-- ----------------------------------------------------------------------------
-- Call-Boundary Live-Range Splitting (`split_at_call_boundaries` in `regalloc_split.zed`)
-- ----------------------------------------------------------------------------

/-- Splits a call-crossing interval `iv = [s, e]` around call position `c` (`s < c < e`)
    into pre-call `[s, c - 1]` and post-call `[c + 1, e]` segments with fresh vreg ID `postVreg`,
    mirroring `run_call_split` in `zed/backend/abi/regalloc_split.zed`. -/
def splitIntervalAtCall (iv : Interval) (callPos postVreg : Nat) : Interval × Interval :=
  ( { iv with endPos := callPos - 1 },
    { iv with vreg := postVreg, startPos := callPos + 1 } )

theorem splitIntervalAtCall_wf {iv : Interval} {c postVreg : Nat}
    (hs : iv.startPos < c) (he : c < iv.endPos) :
    let (ivPre, ivPost) := splitIntervalAtCall iv c postVreg
    ivPre.wf ∧ ivPost.wf := by
  simp only [splitIntervalAtCall, Interval.wf]
  omega

theorem splitIntervalAtCall_disjoint {iv : Interval} {c postVreg : Nat}
    (hs : iv.startPos < c) :
    let (ivPre, ivPost) := splitIntervalAtCall iv c postVreg
    ivPre.endPos < c ∧ c < ivPost.startPos ∧ ¬ Overlaps ivPre ivPost := by
  simp only [splitIntervalAtCall]
  refine ⟨by omega, by omega, ?_⟩
  apply not_overlaps_of_lt
  dsimp
  omega

theorem splitIntervalAtCall_neither_crosses_c {iv : Interval} {c postVreg : Nat}
    (hs : iv.startPos < c) :
    let (ivPre, ivPost) := splitIntervalAtCall iv c postVreg
    ¬ (ivPre.startPos < c ∧ c < ivPre.endPos) ∧
    ¬ (ivPost.startPos < c ∧ c < ivPost.endPos) := by
  simp only [splitIntervalAtCall]
  omega

theorem splitIntervalAtCall_eliminates_sole_call {iv : Interval} {c postVreg : Nat}
    {calls : List Nat}
    (hsole : ∀ c' ∈ calls, iv.startPos < c' ∧ c' < iv.endPos → c' = c)
    (hs : iv.startPos < c) (he : c ≤ iv.endPos) :
    let (ivPre, ivPost) := splitIntervalAtCall iv c postVreg
    ¬ CrossesCall ivPre calls ∧ ¬ CrossesCall ivPost calls := by
  simp only [splitIntervalAtCall, CrossesCall]
  constructor
  · intro ⟨c', hmem, h1, h2⟩
    have hc : c' = c := hsole c' hmem ⟨h1, by omega⟩
    omega
  · intro ⟨c', hmem, h1, h2⟩
    have hc : c' = c := hsole c' hmem ⟨by omega, h2⟩
    omega

theorem splitIntervalAtCall_subinterval {iv other : Interval} {c postVreg : Nat}
    (hdisj : ¬ Overlaps iv other) :
    let (ivPre, ivPost) := splitIntervalAtCall iv c postVreg
    (c ≤ iv.endPos → ¬ Overlaps ivPre other) ∧
    (iv.startPos ≤ c → ¬ Overlaps ivPost other) := by
  simp only [splitIntervalAtCall, Overlaps] at *
  constructor
  · intro hce ⟨h1, h2⟩
    exact hdisj ⟨h1, by omega⟩
  · intro hsc ⟨h1, h2⟩
    exact hdisj ⟨by omega, h2⟩

/-- Operational call-boundary split lowering for GPRs:
    saves `rPre` to `spillDisp calleeCount slot` before the call, executes `callClobber`,
    and reloads into `rPost` after the call. Both `rPre` and `rPost` may be caller-saved! -/
def gprSplitAroundCall (calleeCount slot rPre rPost : Nat)
    (clobGpr clobXmm : Nat → Int) : List MachInstr :=
  [ .storeGprStack (spillDisp calleeCount slot) rPre,
    .callClobber clobGpr clobXmm,
    .loadGprStack rPost (spillDisp calleeCount slot) ]

/-- Master call-boundary GPR split soundness theorem:
    even when `rPre` and `rPost` are caller-saved registers (and may differ),
    the split sequence preserves:
    1. Exact value survival: `st'.gpr rPost = st.gpr rPre`.
    2. All callee-saved GPRs `r ≠ rPost` are untouched.
    3. All callee-save stack slots `calleeSaveDisp i` (`i < calleeCount`) are untouched.
    4. All other spill slots `slot' ≠ slot` are untouched.
    5. All incoming stack arguments `incomingArgDisp k` are untouched. -/
theorem call_boundary_split_gpr_sound
    (calleeCount slot rPre rPost : Nat) (clobGpr clobXmm : Nat → Int) (st : MachState) :
    let st' := execMachProg (gprSplitAroundCall calleeCount slot rPre rPost clobGpr clobXmm) st
    st'.gpr rPost = st.gpr rPre ∧
    (∀ r, isCalleeSavedReg .gpr r = true → r ≠ rPost → st'.gpr r = st.gpr r) ∧
    (∀ i, i < calleeCount → st'.stack (calleeSaveDisp i) = st.stack (calleeSaveDisp i)) ∧
    (∀ s', s' ≠ slot → st'.stack (spillDisp calleeCount s') = st.stack (spillDisp calleeCount s')) ∧
    (∀ k, st'.stack (incomingArgDisp k) = st.stack (incomingArgDisp k)) := by
  simp only [gprSplitAroundCall, execMachProg_cons, execMachProg_nil, execMachInstr]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [updNat_eq, updInt_eq]
  · intro r hcal hne
    rw [updNat_ne _ _ hne]
    have hnotclr : isCallerSavedReg .gpr r = false := by
      simp [isCallerSavedReg, hcal]
    simp [hnotclr]
  · intro i hi
    have hdisj := callee_and_spill_disjoint (s := slot) hi
    have hne : calleeSaveDisp i ≠ spillDisp calleeCount slot := by
      simp only [SlotsDisjoint, STACK_SLOT_BYTES] at hdisj; omega
    exact updInt_ne _ _ hne
  · intro s' hne_s
    have hdisj := spillDisp_disjoint calleeCount hne_s
    have hne : spillDisp calleeCount s' ≠ spillDisp calleeCount slot := by
      simp only [SlotsDisjoint, STACK_SLOT_BYTES] at hdisj; omega
    exact updInt_ne _ _ hne
  · intro k
    have hdisj := spill_and_incoming_disjoint calleeCount slot k
    have hne : incomingArgDisp k ≠ spillDisp calleeCount slot := by
      simp only [SlotsDisjoint, STACK_SLOT_BYTES] at hdisj; omega
    exact updInt_ne _ _ hne

/-- Operational call-boundary split lowering for XMM registers (all XMMs are caller-saved on SysV). -/
def xmmSplitAroundCall (calleeCount slot xPre xPost : Nat)
    (clobGpr clobXmm : Nat → Int) : List MachInstr :=
  [ .storeXmmStack (spillDisp calleeCount slot) xPre,
    .callClobber clobGpr clobXmm,
    .loadXmmStack xPost (spillDisp calleeCount slot) ]

theorem call_boundary_split_xmm_sound
    (calleeCount slot xPre xPost : Nat) (clobGpr clobXmm : Nat → Int) (st : MachState) :
    let st' := execMachProg (xmmSplitAroundCall calleeCount slot xPre xPost clobGpr clobXmm) st
    st'.xmm xPost = st.xmm xPre ∧
    (∀ r, isCalleeSavedReg .gpr r = true → st'.gpr r = st.gpr r) ∧
    (∀ i, i < calleeCount → st'.stack (calleeSaveDisp i) = st.stack (calleeSaveDisp i)) ∧
    (∀ s', s' ≠ slot → st'.stack (spillDisp calleeCount s') = st.stack (spillDisp calleeCount s')) := by
  simp only [xmmSplitAroundCall, execMachProg_cons, execMachProg_nil, execMachInstr]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [updNat_eq, updInt_eq]
  · intro r hcal
    have hnotclr : isCallerSavedReg .gpr r = false := by
      simp [isCallerSavedReg, hcal]
    simp [hnotclr]
  · intro i hi
    have hdisj := callee_and_spill_disjoint (s := slot) hi
    have hne : calleeSaveDisp i ≠ spillDisp calleeCount slot := by
      simp only [SlotsDisjoint, STACK_SLOT_BYTES] at hdisj; omega
    exact updInt_ne _ _ hne
  · intro s' hne_s
    have hdisj := spillDisp_disjoint calleeCount hne_s
    have hne : spillDisp calleeCount s' ≠ spillDisp calleeCount slot := by
      simp only [SlotsDisjoint, STACK_SLOT_BYTES] at hdisj; omega
    exact updInt_ne _ _ hne

/-- Constant rematerialization across a call (`REMAT_KIND = #const` in `regalloc_split.zed`):
    when a vreg holds pure constant `k`, rematerializing after the call produces `k` in `rPost`
    with ZERO stack writes and preserves every callee-saved register `r ≠ rPost`. -/
def constRematAroundCall (rPost : Nat) (k : Int) (clobGpr clobXmm : Nat → Int) : List MachInstr :=
  [ .callClobber clobGpr clobXmm, .movGprImm rPost k ]

theorem const_remat_across_call_sound
    (rPost : Nat) (k : Int) (clobGpr clobXmm : Nat → Int) (st : MachState) :
    let st' := execMachProg (constRematAroundCall rPost k clobGpr clobXmm) st
    st'.gpr rPost = k ∧
    st'.stack = st.stack ∧
    (∀ r, isCalleeSavedReg .gpr r = true → r ≠ rPost → st'.gpr r = st.gpr r) := by
  simp only [constRematAroundCall, execMachProg_cons, execMachProg_nil, execMachInstr]
  refine ⟨updNat_eq _ _ _, trivial, ?_⟩
  intro r hcal hne
  rw [updNat_ne _ _ hne]
  have hnotclr : isCallerSavedReg .gpr r = false := by
    simp [isCallerSavedReg, hcal]
  simp [hnotclr]

-- ----------------------------------------------------------------------------
-- Callee-Saved Prologue / Epilogue Preservation
-- ----------------------------------------------------------------------------

/-- Emits prologue saves for `calleeRegs` at `calleeSaveDisp idx, calleeSaveDisp (idx+1), ...`. -/
def emitCalleeSaves (idx : Nat) : List Nat → List MachInstr
  | [] => []
  | r :: rs => .storeGprStack (calleeSaveDisp idx) r :: emitCalleeSaves (idx + 1) rs

/-- Emits epilogue restores for `calleeRegs` from `calleeSaveDisp idx, ...`. -/
def emitCalleeRestores (idx : Nat) : List Nat → List MachInstr
  | [] => []
  | r :: rs => .loadGprStack r (calleeSaveDisp idx) :: emitCalleeRestores (idx + 1) rs

theorem emitCalleeSaves_preserves_gpr (idx : Nat) (rs : List Nat) (st : MachState) :
    (execMachProg (emitCalleeSaves idx rs) st).gpr = st.gpr := by
  induction rs generalizing idx st with
  | nil => rfl
  | cons r rest ih =>
    simp only [emitCalleeSaves, execMachProg_cons]
    rw [ih (idx + 1) (execMachInstr st (.storeGprStack (calleeSaveDisp idx) r))]
    rfl

theorem emitCalleeSaves_preserves_other_stack (idx : Nat) (rs : List Nat) (st : MachState)
    (d : Int) (h : ∀ j, idx ≤ j → j < idx + rs.length → d ≠ calleeSaveDisp j) :
    (execMachProg (emitCalleeSaves idx rs) st).stack d = st.stack d := by
  induction rs generalizing idx st with
  | nil => rfl
  | cons r rest ih =>
    simp only [emitCalleeSaves, execMachProg_cons]
    have hrest : ∀ j, idx + 1 ≤ j → j < idx + 1 + rest.length → d ≠ calleeSaveDisp j := by
      intro j hlo hhi
      exact h j (by omega) (by simp only [List.length_cons]; omega)
    rw [ih (idx + 1) _ hrest]
    simp only [execMachInstr]
    exact updInt_ne _ _ (h idx (Nat.le_refl _) (by simp only [List.length_cons]; omega))

theorem emitCalleeSaves_records_slot (idx : Nat) (rs : List Nat) (st : MachState)
    (k : Nat) (hk : k < rs.length) :
    (execMachProg (emitCalleeSaves idx rs) st).stack (calleeSaveDisp (idx + k)) =
      st.gpr (rs[k]'hk) := by
  induction rs generalizing idx st k with
  | nil => cases hk
  | cons r rest ih =>
    cases k with
    | zero =>
      simp only [emitCalleeSaves, execMachProg_cons, Nat.add_zero, List.getElem_cons_zero]
      rw [emitCalleeSaves_preserves_other_stack (idx + 1) rest _ (calleeSaveDisp idx)]
      · simp [execMachInstr, updInt_eq]
      · intro j hlo _
        have hdisj := calleeSaveDisp_disjoint (i := idx) (j := j) (by omega)
        simp only [SlotsDisjoint, STACK_SLOT_BYTES] at hdisj
        omega
    | succ k' =>
      simp only [emitCalleeSaves, execMachProg_cons, List.getElem_cons_succ]
      have hidx : idx + (k' + 1) = (idx + 1) + k' := by omega
      rw [hidx]
      have hk' : k' < rest.length := by simp only [List.length_cons] at hk; omega
      rw [ih (idx + 1) _ k' hk']
      rfl

theorem emitCalleeRestores_preserves_stack (idx : Nat) (rs : List Nat) (st : MachState) :
    (execMachProg (emitCalleeRestores idx rs) st).stack = st.stack := by
  induction rs generalizing idx st with
  | nil => rfl
  | cons r rest ih =>
    simp only [emitCalleeRestores, execMachProg_cons]
    rw [ih (idx + 1) _]
    rfl

theorem emitCalleeRestores_preserves_non_member (idx : Nat) (rs : List Nat) (st : MachState)
    (r : Nat) (hnot : r ∉ rs) :
    (execMachProg (emitCalleeRestores idx rs) st).gpr r = st.gpr r := by
  induction rs generalizing idx st with
  | nil => rfl
  | cons hd tl ih =>
    simp only [emitCalleeRestores, execMachProg_cons]
    have hne : r ≠ hd := fun heq => hnot (by subst heq; exact List.mem_cons_self)
    have hnot_tl : r ∉ tl := fun hin => hnot (List.mem_cons_of_mem hd hin)
    rw [ih (idx + 1) _ hnot_tl]
    simp only [execMachInstr]
    exact updNat_ne _ _ hne

theorem emitCalleeRestores_restores_slot (idx : Nat) (rs : List Nat) (st : MachState)
    (hnodup : rs.Nodup) (k : Nat) (hk : k < rs.length) :
    (execMachProg (emitCalleeRestores idx rs) st).gpr (rs[k]'hk) =
      st.stack (calleeSaveDisp (idx + k)) := by
  induction rs generalizing idx st k with
  | nil => cases hk
  | cons hd tl ih =>
    have ⟨hnot, hnodup_tl⟩ := List.nodup_cons.mp hnodup
    cases k with
    | zero =>
      simp only [emitCalleeRestores, execMachProg_cons, Nat.add_zero, List.getElem_cons_zero]
      rw [emitCalleeRestores_preserves_non_member (idx + 1) tl _ hd hnot]
      simp [execMachInstr, updNat_eq]
    | succ k' =>
      simp only [emitCalleeRestores, execMachProg_cons, List.getElem_cons_succ]
      have hidx : idx + (k' + 1) = (idx + 1) + k' := by omega
      rw [hidx]
      have hk' : k' < tl.length := by simp only [List.length_cons] at hk; omega
      rw [ih (idx + 1) _ hnodup_tl k' hk']
      rfl

/-- Predicate stating that a function body never writes to any callee-save stack slot
    `calleeSaveDisp j` (`j < calleeCount`). Automatically satisfied whenever all body
    stack writes target `spillDisp calleeCount s` (by `callee_and_spill_disjoint`). -/
def BodyPreservesCalleeSaveArea (calleeCount : Nat) (body : List MachInstr) : Prop :=
  ∀ st j, j < calleeCount →
    (execMachProg body st).stack (calleeSaveDisp j) = st.stack (calleeSaveDisp j)

theorem body_spill_writes_preserve_callee_area (calleeCount : Nat) (body : List MachInstr)
    (honly : ∀ ins ∈ body,
      (∀ d r, ins = .storeGprStack d r → ∃ s, d = spillDisp calleeCount s) ∧
      (∀ d r, ins = .storeXmmStack d r → ∃ s, d = spillDisp calleeCount s)) :
    BodyPreservesCalleeSaveArea calleeCount body := by
  intro st j hj
  induction body generalizing st with
  | nil => rfl
  | cons ins rest ih =>
    simp only [execMachProg_cons]
    have hrest : ∀ ins' ∈ rest,
        (∀ d r, ins' = .storeGprStack d r → ∃ s, d = spillDisp calleeCount s) ∧
        (∀ d r, ins' = .storeXmmStack d r → ∃ s, d = spillDisp calleeCount s) :=
      fun ins' hm => honly ins' (List.mem_cons_of_mem ins hm)
    rw [ih hrest (execMachInstr st ins)]
    have ⟨hg, hx⟩ := honly ins List.mem_cons_self
    cases ins with
    | movGprRR _ _ => rfl
    | movXmmRR _ _ => rfl
    | movGprImm _ _ => rfl
    | loadGprStack _ _ => rfl
    | loadXmmStack _ _ => rfl
    | callClobber _ _ => rfl
    | storeGprStack d r =>
      have ⟨s, hs⟩ := hg d r rfl
      subst hs
      simp only [execMachInstr]
      have hdisj := callee_and_spill_disjoint (s := s) hj
      have hne : calleeSaveDisp j ≠ spillDisp calleeCount s := by
        simp only [SlotsDisjoint, STACK_SLOT_BYTES] at hdisj; omega
      exact updInt_ne _ _ hne
    | storeXmmStack d r =>
      have ⟨s, hs⟩ := hx d r rfl
      subst hs
      simp only [execMachInstr]
      have hdisj := callee_and_spill_disjoint (s := s) hj
      have hne : calleeSaveDisp j ≠ spillDisp calleeCount s := by
        simp only [SlotsDisjoint, STACK_SLOT_BYTES] at hdisj; omega
      exact updInt_ne _ _ hne

/-- Master Callee-Saved Prologue/Epilogue Preservation Theorem:
    for any distinct list `calleeRegs` of saved callee-saved registers and any function body
    that preserves the callee-save stack area (e.g., only writing to `spillDisp`),
    wrapping `body` with `emitCalleeSaves 0 calleeRegs` and `emitCalleeRestores 0 calleeRegs`
    restores EVERY saved register `r ∈ calleeRegs` to its exact entry value! -/
theorem callee_save_prologue_epilogue_sound
    (calleeRegs : List Nat) (hnodup : calleeRegs.Nodup)
    (body : List MachInstr)
    (hbody : BodyPreservesCalleeSaveArea calleeRegs.length body)
    (st : MachState) :
    let full := emitCalleeSaves 0 calleeRegs ++ body ++ emitCalleeRestores 0 calleeRegs
    ∀ k (hk : k < calleeRegs.length),
      (execMachProg full st).gpr (calleeRegs[k]'hk) = st.gpr (calleeRegs[k]'hk) := by
  dsimp only
  intro k hk
  rw [execMachProg_append, execMachProg_append]
  rw [emitCalleeRestores_restores_slot 0 calleeRegs _ hnodup k hk]
  have h0 : 0 + k = k := Nat.zero_add k
  rw [h0]
  rw [hbody (execMachProg (emitCalleeSaves 0 calleeRegs) st) k hk]
  have hrec := emitCalleeSaves_records_slot 0 calleeRegs st k hk
  rw [h0] at hrec
  exact hrec

-- ============================================================================
-- Part 5: Parallel-Copy Sequentialization (`par_copy.zed`) &
--         Interference-Free Copy Coalescing Soundness
-- ============================================================================

/-- Machine location state mapping dense location IDs (`0..15` regs, `16+` memory) to values. -/
abbrev LocState := Nat → Int

/-- Simultaneous (parallel) copy semantics: all sources are read from the input state `st`,
    then all destinations in `copies` are updated simultaneously. -/
def parCopyLookup (copies : List (Nat × Nat)) (loc : Nat) : Option Nat :=
  match copies with
  | [] => none
  | (d, s) :: rest => if d == loc then some s else parCopyLookup rest loc

def execParCopy (copies : List (Nat × Nat)) (st : LocState) : LocState :=
  fun loc =>
    match parCopyLookup copies loc with
    | some src => st src
    | none => st loc

/-- Sequential micro-operations emitted by `par_copy.zed`. -/
inductive SeqOp where
  | mov  (dst src : Nat) : SeqOp
  | xchg (a b : Nat) : SeqOp
  deriving DecidableEq, Repr

def execSeqOp (st : LocState) : SeqOp → LocState
  | .mov dst src => updNat st dst (st src)
  | .xchg a b =>
    fun loc =>
      if loc == a then st b
      else if loc == b then st a
      else st loc

def execSeqProg (ops : List SeqOp) (st : LocState) : LocState :=
  ops.foldl execSeqOp st

theorem execSeqProg_nil (st : LocState) : execSeqProg [] st = st := rfl

theorem execSeqProg_cons (op : SeqOp) (ops : List SeqOp) (st : LocState) :
    execSeqProg (op :: ops) st = execSeqProg ops (execSeqOp st op) := rfl

theorem execSeqProg_append (p1 p2 : List SeqOp) (st : LocState) :
    execSeqProg (p1 ++ p2) st = execSeqProg p2 (execSeqProg p1 st) := by
  induction p1 generalizing st with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.cons_append, execSeqProg_cons]
    exact ih (execSeqOp st op)

theorem parCopyLookup_not_dst {copies : List (Nat × Nat)} {loc : Nat}
    (h : loc ∉ copies.map Prod.fst) : parCopyLookup copies loc = none := by
  induction copies with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨d, s⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hbeq : (d == loc) = false := beq_false_of_ne (Ne.symm h.1)
    simp only [parCopyLookup, hbeq, Bool.false_eq_true, ↓reduceIte]
    exact ih h.2

theorem parCopyLookup_of_mem_nodup {copies : List (Nat × Nat)}
    (hdst : (copies.map Prod.fst).Nodup) {d s : Nat} (hmem : (d, s) ∈ copies) :
    parCopyLookup copies d = some s := by
  induction copies with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨d0, s0⟩
    simp only [List.map_cons, List.nodup_cons] at hdst
    cases hmem with
    | head => simp [parCopyLookup]
    | tail _ htl =>
      have hne : d0 ≠ d := by
        intro heq
        subst heq
        exact hdst.1 (List.mem_map.mpr ⟨(d0, s), htl, rfl⟩)
      have hbeq : (d0 == d) = false := beq_false_of_ne hne
      simp only [parCopyLookup, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact ih hdst.2 htl

theorem xchg_swap_sound (a b : Nat) (st : LocState) :
    execSeqOp st (.xchg a b) a = st b ∧
    execSeqOp st (.xchg a b) b = st a ∧
    ∀ loc, loc ≠ a → loc ≠ b → execSeqOp st (.xchg a b) loc = st loc := by
  refine ⟨?_, ?_, ?_⟩
  · simp [execSeqOp]
  · by_cases hab : b = a
    · subst hab; simp [execSeqOp]
    · have hbeq : (b == a) = false := beq_false_of_ne hab
      simp [execSeqOp, hbeq]
  · intro loc ha hb
    have h1 : (loc == a) = false := beq_false_of_ne ha
    have h2 : (loc == b) = false := beq_false_of_ne hb
    simp [execSeqOp, h1, h2]

-- ----------------------------------------------------------------------------
-- Mem-to-Mem Temp Lowering (`emit_loc_move` in `par_copy.zed`)
-- ----------------------------------------------------------------------------

/-- Mirrors `emit_loc_move` in `zed/backend/x64_full/par_copy.zed`:
    - Self-move `d = s` emits `[]`.
    - Mem-to-mem move (`d ≥ 16 ∧ s ≥ 16`) lowers to `[mov tmp s, mov d tmp]`.
    - All other moves emit `[mov d s]`. -/
def lowerLocMove (tmp dst src : Nat) : List SeqOp :=
  if dst == src then []
  else if REG_COUNT ≤ dst && REG_COUNT ≤ src then
    [.mov tmp src, .mov dst tmp]
  else
    [.mov dst src]

theorem lowerLocMove_sound (tmp dst src : Nat) (hdt : dst ≠ tmp) (hst : src ≠ tmp)
    (st : LocState) (loc : Nat) (hloc : loc ≠ tmp) :
    execSeqProg (lowerLocMove tmp dst src) st loc = execSeqOp st (.mov dst src) loc := by
  unfold lowerLocMove
  by_cases hds : dst = src
  · subst hds
    simp only [beq_self_eq_true, ↓reduceIte, execSeqProg_nil, execSeqOp]
    by_cases hld : loc = dst
    · subst hld; simp [updNat_eq]
    · simp [updNat_ne _ _ hld]
  · have hbeq : (dst == src) = false := beq_false_of_ne hds
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    split
    · simp only [execSeqProg_cons, execSeqProg_nil, execSeqOp]
      by_cases hld : loc = dst
      · subst hld
        rw [updNat_eq, updNat_eq, updNat_eq]
      · rw [updNat_ne _ _ hld, updNat_ne _ _ hloc, updNat_ne _ _ hld]
    · simp only [execSeqProg_cons, execSeqProg_nil]

/-- Lifts `lowerLocMove` across an entire sequential `mov` program. -/
def lowerSeqProg (tmp : Nat) : List SeqOp → List SeqOp
  | [] => []
  | .mov d s :: rest => lowerLocMove tmp d s ++ lowerSeqProg tmp rest
  | .xchg a b :: rest => .xchg a b :: lowerSeqProg tmp rest

def SeqProgAvoidsTmp (tmp : Nat) (ops : List SeqOp) : Prop :=
  ∀ op ∈ ops, match op with
    | .mov d s => d ≠ tmp ∧ s ≠ tmp
    | .xchg a b => a ≠ tmp ∧ b ≠ tmp

theorem lowerSeqProg_sound (tmp : Nat) (ops : List SeqOp)
    (havoid : SeqProgAvoidsTmp tmp ops) :
    ∀ st1 st2 : LocState,
      (∀ loc, loc ≠ tmp → st1 loc = st2 loc) →
      ∀ loc, loc ≠ tmp →
        execSeqProg (lowerSeqProg tmp ops) st1 loc = execSeqProg ops st2 loc := by
  induction ops with
  | nil =>
    intro st1 st2 heq loc hloc
    exact heq loc hloc
  | cons op rest ih =>
    intro st1 st2 heq loc hloc
    have hrest : SeqProgAvoidsTmp tmp rest := fun o hm => havoid o (List.mem_cons_of_mem op hm)
    have hop := havoid op List.mem_cons_self
    cases op with
    | mov d s =>
      simp only [lowerSeqProg, execSeqProg_append, execSeqProg_cons]
      apply ih hrest
      intro x hx
      rw [lowerLocMove_sound tmp d s hop.1 hop.2 st1 x hx]
      simp only [execSeqOp]
      by_cases hxd : x = d
      · subst hxd; rw [updNat_eq, updNat_eq]; exact heq s hop.2
      · rw [updNat_ne _ _ hxd, updNat_ne _ _ hxd]; exact heq x hx
      exact hloc
    | xchg a b =>
      simp only [lowerSeqProg, execSeqProg_cons]
      apply ih hrest
      intro x hx
      simp only [execSeqOp]
      split
      · exact heq b hop.2
      · split
        · exact heq a hop.1
        · exact heq x hx
      exact hloc

-- ----------------------------------------------------------------------------
-- Zero-Alloc `k = 2` Fast Path (`emit_par_copy_2` in `par_copy.zed`)
-- ----------------------------------------------------------------------------

/-- Mirrors `emit_par_copy_2` in `zed/backend/x64_full/par_copy.zed` verbatim:
    handles self-moves, 2-cycles via cycle scratch `sc`, shared memory sources via
    alias-reg or temp `tmp`, and acyclic 2-move orderings. -/
def emitParCopy2 (rc : RegClass) (sc tmp d0 s0 d1 s1 : Nat) : List SeqOp :=
  if d0 == s0 then
    [.mov d1 s1]
  else if d1 == s1 then
    [.mov d0 s0]
  else if d0 == s1 && d1 == s0 then
    if REG_COUNT ≤ d0 && d1 < REG_COUNT then
      [.mov sc d1, .mov d1 d0, .mov d0 sc]
    else
      [.mov sc d0, .mov d0 d1, .mov d1 sc]
  else if s0 == s1 && REG_COUNT ≤ s0 then
    if isAliasReg rc d0 then
      [.mov d0 s0, .mov d1 d0]
    else if isAliasReg rc d1 then
      [.mov d1 s1, .mov d0 d1]
    else
      [.mov tmp s0, .mov d0 tmp, .mov d1 tmp]
  else if d0 == s1 then
    [.mov d1 s1, .mov d0 s0]
  else
    [.mov d0 s0, .mov d1 s1]

/-- Exact soundness of the zero-alloc `k = 2` fast path `emitParCopy2` for all valid
    2-move parallel copies (`d0 ≠ d1`, disjoint from `sc` and `tmp`). -/
theorem emitParCopy2_sound (rc : RegClass) (sc tmp d0 s0 d1 s1 : Nat)
    (hdist : d0 ≠ d1)
    (hsc_d0 : d0 ≠ sc) (hsc_s0 : s0 ≠ sc) (hsc_d1 : d1 ≠ sc) (hsc_s1 : s1 ≠ sc)
    (htmp_d0 : d0 ≠ tmp) (htmp_s0 : s0 ≠ tmp) (htmp_d1 : d1 ≠ tmp) (htmp_s1 : s1 ≠ tmp)
    (st : LocState) (loc : Nat) (hloc_sc : loc ≠ sc) (hloc_tmp : loc ≠ tmp) :
    execSeqProg (emitParCopy2 rc sc tmp d0 s0 d1 s1) st loc =
      execParCopy [(d0, s0), (d1, s1)] st loc := by
  unfold emitParCopy2
  by_cases h0 : d0 = s0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte, execSeqProg_cons, execSeqProg_nil, execSeqOp,
      execParCopy, parCopyLookup]
    by_cases hl0 : loc = d0
    · subst hl0
      have hne : loc ≠ d1 := hdist
      simp [updNat_ne _ _ hne]
    · have hbeq0 : (d0 == loc) = false := beq_false_of_ne (Ne.symm hl0)
      simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
      by_cases hl1 : loc = d1
      · subst hl1; simp [updNat_eq]
      · have hbeq1 : (d1 == loc) = false := beq_false_of_ne (Ne.symm hl1)
        simp [hbeq1, updNat_ne _ _ hl1]
  · have hb0 : (d0 == s0) = false := beq_false_of_ne h0
    simp only [hb0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : d1 = s1
    · subst h1
      simp only [beq_self_eq_true, ↓reduceIte, execSeqProg_cons, execSeqProg_nil, execSeqOp,
        execParCopy, parCopyLookup]
      by_cases hl0 : loc = d0
      · subst hl0; simp [updNat_eq]
      · have hbeq0 : (d0 == loc) = false := beq_false_of_ne (Ne.symm hl0)
        simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
        by_cases hl1 : loc = d1
        · subst hl1; simp [updNat_ne _ _ hl0]
        · have hbeq1 : (d1 == loc) = false := beq_false_of_ne (Ne.symm hl1)
          simp [hbeq1, updNat_ne _ _ hl0]
    · have hb1 : (d1 == s1) = false := beq_false_of_ne h1
      simp only [hb1, Bool.false_eq_true, ↓reduceIte]
      by_cases hcyc : d0 = s1 ∧ d1 = s0
      · rcases hcyc with ⟨rfl, rfl⟩
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, execParCopy, parCopyLookup]
        split
        · -- [mov sc d1, mov d1 d0, mov d0 sc]
          simp only [execSeqProg_cons, execSeqProg_nil, execSeqOp]
          by_cases hl0 : loc = d0
          · subst hl0
            rw [updNat_eq, updNat_ne _ _ hsc_d1.symm, updNat_eq]
            simp
          · have hbeq0 : (d0 == loc) = false := beq_false_of_ne (Ne.symm hl0)
            simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
            by_cases hl1 : loc = d1
            · subst hl1
              rw [updNat_ne _ _ hdist.symm, updNat_eq, updNat_ne _ _ hsc_d0]
              simp
            · have hbeq1 : (d1 == loc) = false := beq_false_of_ne (Ne.symm hl1)
              simp only [hbeq1, Bool.false_eq_true, ↓reduceIte]
              rw [updNat_ne _ _ hl0, updNat_ne _ _ hl1, updNat_ne _ _ hloc_sc]
        · -- [mov sc d0, mov d0 d1, mov d1 sc]
          simp only [execSeqProg_cons, execSeqProg_nil, execSeqOp]
          by_cases hl0 : loc = d0
          · subst hl0
            rw [updNat_ne _ _ hdist, updNat_eq, updNat_ne _ _ hsc_d1]
            simp
          · have hbeq0 : (d0 == loc) = false := beq_false_of_ne (Ne.symm hl0)
            simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
            by_cases hl1 : loc = d1
            · subst hl1
              rw [updNat_eq, updNat_ne _ _ hsc_d0.symm, updNat_eq]
              simp
            · have hbeq1 : (d1 == loc) = false := beq_false_of_ne (Ne.symm hl1)
              simp only [hbeq1, Bool.false_eq_true, ↓reduceIte]
              rw [updNat_ne _ _ hl1, updNat_ne _ _ hl0, updNat_ne _ _ hloc_sc]
      · have hcyc_b : ((d0 == s1) && (d1 == s0)) = false := by
          cases hds1 : (d0 == s1) <;> cases hd1s : (d1 == s0) <;> simp_all
        simp only [hcyc_b, Bool.false_eq_true, ↓reduceIte]
        by_cases hsh : s0 = s1 ∧ REG_COUNT ≤ s0
        · rcases hsh with ⟨rfl, hge⟩
          have hsh_b : ((s0 == s0) && decide (REG_COUNT ≤ s0)) = true := by simp [hge]
          simp only [hsh_b, ↓reduceIte, execParCopy, parCopyLookup]
          split
          · -- [mov d0 s0, mov d1 d0]
            simp only [execSeqProg_cons, execSeqProg_nil, execSeqOp]
            by_cases hl0 : loc = d0
            · subst hl0
              rw [updNat_ne _ _ hdist, updNat_eq]; simp
            · have hbeq0 : (d0 == loc) = false := beq_false_of_ne (Ne.symm hl0)
              simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
              by_cases hl1 : loc = d1
              · subst hl1
                rw [updNat_eq, updNat_eq]; simp
              · have hbeq1 : (d1 == loc) = false := beq_false_of_ne (Ne.symm hl1)
                simp only [hbeq1, Bool.false_eq_true, ↓reduceIte]
                rw [updNat_ne _ _ hl1, updNat_ne _ _ hl0]
          · split
            · -- [mov d1 s0, mov d0 d1]
              simp only [execSeqProg_cons, execSeqProg_nil, execSeqOp]
              by_cases hl0 : loc = d0
              · subst hl0
                rw [updNat_eq, updNat_eq]; simp
              · have hbeq0 : (d0 == loc) = false := beq_false_of_ne (Ne.symm hl0)
                simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
                by_cases hl1 : loc = d1
                · subst hl1
                  rw [updNat_ne _ _ hdist.symm, updNat_eq]; simp
                · have hbeq1 : (d1 == loc) = false := beq_false_of_ne (Ne.symm hl1)
                  simp only [hbeq1, Bool.false_eq_true, ↓reduceIte]
                  rw [updNat_ne _ _ hl0, updNat_ne _ _ hl1]
            · -- [mov tmp s0, mov d0 tmp, mov d1 tmp]
              simp only [execSeqProg_cons, execSeqProg_nil, execSeqOp]
              by_cases hl0 : loc = d0
              · subst hl0
                rw [updNat_ne _ _ hdist, updNat_eq, updNat_eq]; simp
              · have hbeq0 : (d0 == loc) = false := beq_false_of_ne (Ne.symm hl0)
                simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
                by_cases hl1 : loc = d1
                · subst hl1
                  rw [updNat_eq, updNat_ne _ _ htmp_d0.symm, updNat_eq]; simp
                · have hbeq1 : (d1 == loc) = false := beq_false_of_ne (Ne.symm hl1)
                  simp only [hbeq1, Bool.false_eq_true, ↓reduceIte]
                  rw [updNat_ne _ _ hl1, updNat_ne _ _ hl0, updNat_ne _ _ hloc_tmp]
        · have hsh_b : ((s0 == s1) && decide (REG_COUNT ≤ s0)) = false := by
            cases hs01 : (s0 == s1) with
            | false => rfl
            | true =>
              have hs_eq : s0 = s1 := beq_iff_eq.mp hs01
              cases hge : decide (REG_COUNT ≤ s0) with
              | false => rfl
              | true =>
                have hle : REG_COUNT ≤ s0 := of_decide_eq_true hge
                exact absurd ⟨hs_eq, hle⟩ hsh
          simp only [hsh_b, Bool.false_eq_true, ↓reduceIte]
          by_cases hd0s1 : d0 = s1
          · subst hd0s1
            have hd1s0 : d1 ≠ s0 := fun heq => hcyc ⟨rfl, heq⟩
            simp only [beq_self_eq_true, ↓reduceIte, execSeqProg_cons, execSeqProg_nil,
              execSeqOp, execParCopy, parCopyLookup]
            by_cases hl0 : loc = d0
            · subst hl0
              rw [updNat_eq, updNat_ne _ _ hd1s0.symm]; simp
            · have hbeq0 : (d0 == loc) = false := beq_false_of_ne (Ne.symm hl0)
              simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
              by_cases hl1 : loc = d1
              · subst hl1
                rw [updNat_ne _ _ hdist.symm, updNat_eq]; simp
              · have hbeq1 : (d1 == loc) = false := beq_false_of_ne (Ne.symm hl1)
                simp only [hbeq1, Bool.false_eq_true, ↓reduceIte]
                rw [updNat_ne _ _ hl0, updNat_ne _ _ hl1]
          · have hb_d0s1 : (d0 == s1) = false := beq_false_of_ne hd0s1
            simp only [hb_d0s1, Bool.false_eq_true, ↓reduceIte, execSeqProg_cons, execSeqProg_nil,
              execSeqOp, execParCopy, parCopyLookup]
            by_cases hl0 : loc = d0
            · subst hl0
              rw [updNat_ne _ _ hdist, updNat_eq]; simp
            · have hbeq0 : (d0 == loc) = false := beq_false_of_ne (Ne.symm hl0)
              simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
              by_cases hl1 : loc = d1
              · subst hl1
                rw [updNat_eq, updNat_ne _ _ (Ne.symm hd0s1)]; simp
              · have hbeq1 : (d1 == loc) = false := beq_false_of_ne (Ne.symm hl1)
                simp only [hbeq1, Bool.false_eq_true, ↓reduceIte]
                rw [updNat_ne _ _ hl1, updNat_ne _ _ hl0]

-- ----------------------------------------------------------------------------
-- General Arbitrary-k Cycle-Breaking & DAG Parallel-Copy Sequentializer
-- ----------------------------------------------------------------------------

/-- Well-formedness of a general parallel copy list with cycle-breaking scratch `sc`. -/
structure ValidParCopy (sc : Nat) (copies : List (Nat × Nat)) : Prop where
  dstsNodup  : (copies.map Prod.fst).Nodup
  scNotDst   : sc ∉ copies.map Prod.fst
  scNotSrc   : sc ∉ copies.map Prod.snd

/-- Removes trivial self-moves `(d, d)` from a parallel copy list. -/
def elimSelfLoops (copies : List (Nat × Nat)) : List (Nat × Nat) :=
  copies.filter (fun p => p.1 != p.2)

theorem elimSelfLoops_sound (copies : List (Nat × Nat))
    (hdst : (copies.map Prod.fst).Nodup) (st : LocState) (loc : Nat) :
    execParCopy (elimSelfLoops copies) st loc = execParCopy copies st loc := by
  induction copies with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨d, s⟩
    simp only [List.map_cons, List.nodup_cons] at hdst
    by_cases hds : d = s
    · subst hds
      have hfil : elimSelfLoops ((d, d) :: rest) = elimSelfLoops rest := by
        simp [elimSelfLoops]
      rw [hfil, ih hdst.2]
      by_cases hdl : d = loc
      · subst hdl
        simp only [execParCopy, parCopyLookup, beq_self_eq_true, ↓reduceIte]
        rw [parCopyLookup_not_dst hdst.1]
      · have hbeq : (d == loc) = false := beq_false_of_ne hdl
        simp only [execParCopy, parCopyLookup, hbeq, Bool.false_eq_true, ↓reduceIte]
    · have hbne : (d != s) = true := bne_iff_ne.mpr hds
      simp only [elimSelfLoops, List.filter_cons, hbne, ↓reduceIte]
      by_cases hdl : d = loc
      · subst hdl
        simp only [execParCopy, parCopyLookup, beq_self_eq_true, ↓reduceIte]
      · have hbeq : (d == loc) = false := beq_false_of_ne hdl
        simp only [execParCopy, parCopyLookup, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih hdst.2

/-- Extracts a "ready" move `(d, s)` whose destination `d` is NOT a source of any move in `copies`. -/
def extractReady (allSrcs : List Nat) : List (Nat × Nat) → Option ((Nat × Nat) × List (Nat × Nat))
  | [] => none
  | p :: rest =>
    if !allSrcs.contains p.1 then
      some (p, rest)
    else
      match extractReady allSrcs rest with
      | none => none
      | some (found, rest') => some (found, p :: rest')

/-- Rewrites all source occurrences of `oldSrc` to `newSrc` in a copy list. -/
def rewriteSrc (oldSrc newSrc : Nat) (copies : List (Nat × Nat)) : List (Nat × Nat) :=
  copies.map (fun p => (p.1, if p.2 == oldSrc then newSrc else p.2))

/-- Fuel-indexed general parallel-copy sequentializer (total, structural recursion on `fuel`):
    - At each step, if a ready move `(d, s)` exists (`d` not read by any remaining move),
      emit `mov d s` and recurse on `rest`.
    - Otherwise, break the cycle at the head move `(d0, s0)` by emitting `mov sc d0`,
      rewriting all source occurrences of `d0` to `sc`, emitting `mov d0 s0`, and
      recursing on the remaining `rest` (strictly decreasing `copies.length` every step!). -/
def seqParCopyGo (sc : Nat) : Nat → List (Nat × Nat) → List SeqOp
  | 0, _ => []
  | _, [] => []
  | fuel + 1, copies =>
    let allSrcs := copies.map Prod.snd
    match extractReady allSrcs copies with
    | some ((d, s), rest) =>
      .mov d s :: seqParCopyGo sc fuel rest
    | none =>
      match copies with
      | [] => []
      | (d0, s0) :: rest =>
        if d0 == s0 then
          seqParCopyGo sc fuel rest
        else
          let rest' := rewriteSrc d0 sc rest
          .mov sc d0 :: .mov d0 s0 :: seqParCopyGo sc fuel rest'

/-- Top-level general parallel-copy sequentializer using exact fuel `copies.length`. -/
def seqParCopy (sc : Nat) (copies : List (Nat × Nat)) : List SeqOp :=
  seqParCopyGo sc copies.length copies

theorem extractReady_sound {allSrcs : List Nat} {copies rest : List (Nat × Nat)} {p : Nat × Nat}
    (h : extractReady allSrcs copies = some (p, rest)) :
    p ∈ copies ∧
    p.1 ∉ allSrcs ∧
    rest.length + 1 = copies.length ∧
    (∀ q ∈ rest, q ∈ copies) ∧
    (∀ q ∈ copies, q = p ∨ q ∈ rest) := by
  induction copies generalizing rest with
  | nil => simp [extractReady] at h
  | cons hd tl ih =>
    simp only [extractReady] at h
    split at h
    · rename_i hnot
      injection h with hpair
      have hp : p = hd := by cases hpair; rfl
      have hr : rest = tl := by cases hpair; rfl
      subst hp; subst hr
      have hnotin : p.1 ∉ allSrcs := by
        simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hnot
        exact hnot
      refine ⟨List.mem_cons_self, hnotin, by simp, ?_, ?_⟩
      · intro q hq; exact List.mem_cons_of_mem p hq
      · intro q hq
        cases hq with
        | head => exact Or.inl rfl
        | tail _ htl => exact Or.inr htl
    · cases hrec : extractReady allSrcs tl with
      | none => simp [hrec] at h
      | some res =>
        rcases res with ⟨f', r'⟩
        simp only [hrec] at h
        injection h with hpair
        have hp : p = f' := by cases hpair; rfl
        have hr : rest = hd :: r' := by cases hpair; rfl
        subst hp; subst hr
        have ⟨hm, hn, hlen, hsub, hcov⟩ := ih hrec
        refine ⟨List.mem_cons_of_mem hd hm, hn, by simp [hlen], ?_, ?_⟩
        · intro q hq
          cases hq with
          | head => exact List.mem_cons_self
          | tail _ htl => exact List.mem_cons_of_mem hd (hsub q htl)
        · intro q hq
          cases hq with
          | head => exact Or.inr List.mem_cons_self
          | tail _ htl =>
            cases hcov q htl with
            | inl heq => exact Or.inl heq
            | inr hin => exact Or.inr (List.mem_cons_of_mem hd hin)

theorem extractReady_preserves_nodup {allSrcs : List Nat} {copies rest : List (Nat × Nat)}
    {p : Nat × Nat} (hdst : (copies.map Prod.fst).Nodup)
    (h : extractReady allSrcs copies = some (p, rest)) :
    (rest.map Prod.fst).Nodup ∧ p.1 ∉ rest.map Prod.fst := by
  induction copies generalizing rest with
  | nil => simp [extractReady] at h
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hdst
    simp only [extractReady] at h
    split at h
    · injection h with hpair
      have hp : p = hd := by cases hpair; rfl
      have hr : rest = tl := by cases hpair; rfl
      subst hp; subst hr
      exact ⟨hdst.2, hdst.1⟩
    · cases hrec : extractReady allSrcs tl with
      | none => simp [hrec] at h
      | some res =>
        rcases res with ⟨f', r'⟩
        simp only [hrec] at h
        injection h with hpair
        have hp : p = f' := by cases hpair; rfl
        have hr : rest = hd :: r' := by cases hpair; rfl
        subst hp; subst hr
        have ⟨hnd, hnot⟩ := ih hdst.2 hrec
        have ⟨hm, _, _, hsub, _⟩ := extractReady_sound hrec
        have hhd_not_r' : hd.1 ∉ r'.map Prod.fst := by
          intro hin
          have ⟨q, hq_mem, hq_eq⟩ := List.mem_map.mp hin
          exact hdst.1 (List.mem_map.mpr ⟨q, hsub q hq_mem, hq_eq⟩)
        have hp_ne_hd : p.1 ≠ hd.1 := by
          intro heq
          exact hdst.1 (List.mem_map.mpr ⟨p, hm, heq⟩)
        refine ⟨?_, ?_⟩
        · simp only [List.map_cons, List.nodup_cons]
          exact ⟨hhd_not_r', hnd⟩
        · simp only [List.map_cons, List.mem_cons, not_or]
          exact ⟨hp_ne_hd, hnot⟩

theorem rewriteSrc_map_fst (oldSrc newSrc : Nat) (copies : List (Nat × Nat)) :
    (rewriteSrc oldSrc newSrc copies).map Prod.fst = copies.map Prod.fst := by
  induction copies with
  | nil => rfl
  | cons p rest ih =>
    unfold rewriteSrc at ih ⊢
    simp only [List.map_cons, ih]

theorem rewriteSrc_length (oldSrc newSrc : Nat) (copies : List (Nat × Nat)) :
    (rewriteSrc oldSrc newSrc copies).length = copies.length := by
  simp [rewriteSrc]

theorem rewriteSrc_parCopyLookup (oldSrc newSrc : Nat) (copies : List (Nat × Nat)) (loc : Nat) :
    parCopyLookup (rewriteSrc oldSrc newSrc copies) loc =
      (parCopyLookup copies loc).map (fun s => if s == oldSrc then newSrc else s) := by
  induction copies with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨d, s⟩
    simp only [rewriteSrc, List.map_cons, parCopyLookup]
    split
    · rfl
    · exact ih

theorem seqParCopyGo_preserves_non_dst (sc : Nat) (fuel : Nat) (copies : List (Nat × Nat))
    (st : LocState) (loc : Nat) (hloc_sc : loc ≠ sc) (hnot : loc ∉ copies.map Prod.fst) :
    execSeqProg (seqParCopyGo sc fuel copies) st loc = st loc := by
  induction fuel generalizing copies st with
  | zero => rfl
  | succ f ih =>
    cases copies with
    | nil => rfl
    | cons p rest =>
      simp only [seqParCopyGo]
      cases hex : extractReady ((p :: rest).map Prod.snd) (p :: rest) with
      | some res =>
        rcases res with ⟨⟨d, s⟩, rest'⟩
        have ⟨hm, _, _, hsub, _⟩ := extractReady_sound hex
        have hloc_ne_d : loc ≠ d := by
          intro heq; subst heq
          exact hnot (List.mem_map.mpr ⟨(loc, s), hm, rfl⟩)
        have hloc_not_r : loc ∉ rest'.map Prod.fst := by
          intro hin
          have ⟨q, hq, hqe⟩ := List.mem_map.mp hin
          exact hnot (List.mem_map.mpr ⟨q, hsub q hq, hqe⟩)
        simp only [execSeqProg_cons]
        rw [ih rest' _ hloc_not_r]
        simp only [execSeqOp]
        exact updNat_ne _ _ hloc_ne_d
      | none =>
        rcases p with ⟨d0, s0⟩
        simp only [List.map_cons, List.mem_cons, not_or] at hnot
        by_cases hds : d0 = s0
        · subst hds
          simp only [beq_self_eq_true, ↓reduceIte]
          exact ih rest st hnot.2
        · have hb : (d0 == s0) = false := beq_false_of_ne hds
          simp only [hb, Bool.false_eq_true, ↓reduceIte, execSeqProg_cons]
          have hnot_rw : loc ∉ (rewriteSrc d0 sc rest).map Prod.fst := by
            rw [rewriteSrc_map_fst]; exact hnot.2
          rw [ih (rewriteSrc d0 sc rest) _ hnot_rw]
          simp only [execSeqOp]
          rw [updNat_ne _ _ hnot.1, updNat_ne _ _ hloc_sc]

/-- Helper: `parCopyLookup` returning `some s` implies `(loc, s) ∈ copies`. -/
theorem parCopyLookup_some_mem {copies : List (Nat × Nat)} {loc s : Nat}
    (h : parCopyLookup copies loc = some s) : (loc, s) ∈ copies := by
  induction copies with
  | nil => simp [parCopyLookup] at h
  | cons q qs ih =>
    rcases q with ⟨dq, sq⟩
    simp only [parCopyLookup] at h
    split at h
    · rename_i hbeq
      have h1 : dq = loc := beq_iff_eq.mp hbeq
      have h2 : sq = s := Option.some.inj h
      subst h1; subst h2
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- Helper: when `extractReady allSrcs copies = none`, every destination in `copies`
    belongs to `allSrcs`. -/
theorem extractReady_none_implies_all_dst_in_srcs {allSrcs : List Nat} {copies : List (Nat × Nat)}
    (h : extractReady allSrcs copies = none) :
    ∀ d ∈ copies.map Prod.fst, d ∈ allSrcs := by
  induction copies with
  | nil => intro d hd; cases hd
  | cons p rest ih =>
    simp only [extractReady] at h
    split at h
    · cases h
    · rename_i hmem_b
      have hp_in : p.1 ∈ allSrcs := by
        simp only [Bool.not_eq_true', List.contains_eq_mem] at hmem_b
        cases hdec : decide (p.1 ∈ allSrcs) with
        | true => exact of_decide_eq_true hdec
        | false => exact absurd hdec hmem_b
      cases hrec : extractReady allSrcs rest with
      | some _ => simp [hrec] at h
      | none =>
        intro d hd
        simp only [List.map_cons, List.mem_cons] at hd
        cases hd with
        | inl heq => subst heq; exact hp_in
        | inr htl => exact ih hrec d htl

/-- Helper: removing one occurrence of `x` from `l` decreases length by 1 when `x ∈ l`. -/
def eraseOne (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y == x then ys else y :: eraseOne x ys

theorem eraseOne_length {x : Nat} {l : List Nat} (h : x ∈ l) :
    (eraseOne x l).length + 1 = l.length := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    simp only [eraseOne]
    by_cases hxy : y = x
    · subst hxy; simp
    · have hb : (y == x) = false := beq_false_of_ne hxy
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      cases h with
      | head => exact absurd rfl hxy
      | tail _ htl =>
        have := ih htl
        omega

theorem mem_eraseOne_of_ne {x z : Nat} {l : List Nat} (hz : z ∈ l) (hne : z ≠ x) :
    z ∈ eraseOne x l := by
  induction l with
  | nil => cases hz
  | cons y ys ih =>
    simp only [eraseOne]
    by_cases hxy : y = x
    · subst hxy
      simp only [beq_self_eq_true, ↓reduceIte]
      cases hz with
      | head => exact absurd rfl hne
      | tail _ htl => exact htl
    · have hb : (y == x) = false := beq_false_of_ne hxy
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      cases hz with
      | head => exact List.mem_cons_self
      | tail _ htl => exact List.mem_cons_of_mem y (ih htl)

theorem mem_of_mem_eraseOne {x z : Nat} {l : List Nat} (hz : z ∈ eraseOne x l) : z ∈ l := by
  induction l with
  | nil => simp [eraseOne] at hz
  | cons y ys ih =>
    simp only [eraseOne] at hz
    split at hz
    · exact List.mem_cons_of_mem y hz
    · cases hz with
      | head => exact List.mem_cons_self
      | tail _ htl => exact List.mem_cons_of_mem y (ih htl)

/-- Finite pigeonhole lemma: if `l1` has no duplicates, `l1.length = l2.length`, and every
    element of `l1` appears in `l2`, then every element of `l2` appears in `l1`! -/
theorem nodup_subset_same_len_surj {l1 l2 : List Nat}
    (hnd : l1.Nodup) (hlen : l1.length = l2.length) (hsub : ∀ x ∈ l1, x ∈ l2) :
    ∀ y ∈ l2, y ∈ l1 := by
  induction l1 generalizing l2 with
  | nil =>
    intro y hy
    cases l2 with
    | nil => cases hy
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    have ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
    have hx_in : x ∈ l2 := hsub x List.mem_cons_self
    have hlen' : xs.length = (eraseOne x l2).length := by
      have he := eraseOne_length hx_in
      simp only [List.length_cons] at hlen
      omega
    have hsub' : ∀ z ∈ xs, z ∈ eraseOne x l2 := by
      intro z hz
      have hne : z ≠ x := fun heq => hx_not (heq ▸ hz)
      exact mem_eraseOne_of_ne (hsub z (List.mem_cons_of_mem x hz)) hne
    intro y hy
    by_cases hyx : y = x
    · subst hyx; exact List.mem_cons_self
    · have hy' : y ∈ eraseOne x l2 := mem_eraseOne_of_ne hy hyx
      exact List.mem_cons_of_mem x (ih hxs_nd hlen' hsub' y hy')

/-- Crucial cycle-break safety corollary: when `extractReady` returns `none`, `dsts` is a
    bijection with `srcs`, so any scratch location `sc ∉ dsts` is AUTOMATICALLY not in `srcs`!
    Therefore `mov sc d0` NEVER clobbers a live cycle-breaking value! -/
theorem no_ready_implies_sc_not_src {sc : Nat} {copies : List (Nat × Nat)}
    (hdst : (copies.map Prod.fst).Nodup)
    (hsc_dst : sc ∉ copies.map Prod.fst)
    (hnone : extractReady (copies.map Prod.snd) copies = none) :
    sc ∉ copies.map Prod.snd := by
  have hsub := extractReady_none_implies_all_dst_in_srcs hnone
  have hlen : (copies.map Prod.fst).length = (copies.map Prod.snd).length := by simp
  have hsurj := nodup_subset_same_len_surj hdst hlen hsub
  intro hsc_in
  exact hsc_dst (hsurj sc hsc_in)

/-- Master Soundness Theorem for General Parallel-Copy Sequentialization (`seqParCopyGo`):
    for ANY list `copies` with distinct destinations (`dstsNodup`) and `sc ∉ dsts`,
    whenever `copies.length ≤ fuel`, `seqParCopyGo sc fuel copies` computes the EXACT
    simultaneous parallel copy semantics `execParCopy copies st loc` on EVERY `loc ≠ sc`! -/
theorem seqParCopyGo_sound (sc : Nat) (fuel : Nat) (copies : List (Nat × Nat))
    (hlen : copies.length ≤ fuel)
    (hdst : (copies.map Prod.fst).Nodup)
    (hsc_dst : sc ∉ copies.map Prod.fst)
    (st : LocState) (loc : Nat) (hloc_sc : loc ≠ sc) :
    execSeqProg (seqParCopyGo sc fuel copies) st loc = execParCopy copies st loc := by
  induction fuel generalizing copies st with
  | zero =>
    cases copies with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ f ih =>
    cases copies with
    | nil => rfl
    | cons p rest =>
      simp only [seqParCopyGo]
      cases hex : extractReady ((p :: rest).map Prod.snd) (p :: rest) with
      | some res =>
        rcases res with ⟨⟨d, s⟩, rest'⟩
        have ⟨hm, hnot_src, hlen_r, hsub, hcov⟩ := extractReady_sound hex
        have ⟨hnd_r, hd_not_r⟩ := extractReady_preserves_nodup hdst hex
        have hlen' : rest'.length ≤ f := by omega
        have hsc_r : sc ∉ rest'.map Prod.fst := by
          intro hin
          have ⟨q, hq, hqe⟩ := List.mem_map.mp hin
          exact hsc_dst (List.mem_map.mpr ⟨q, hsub q hq, hqe⟩)
        simp only [execSeqProg_cons]
        rw [ih rest' hlen' hnd_r hsc_r (execSeqOp st (.mov d s))]
        by_cases hld : loc = d
        · subst hld
          simp only [execParCopy]
          rw [parCopyLookup_not_dst hd_not_r]
          rw [parCopyLookup_of_mem_nodup hdst hm]
          simp [execSeqOp, updNat_eq]
        · simp only [execParCopy]
          cases hlk : parCopyLookup rest' loc with
          | none =>
            have hlk_orig : parCopyLookup (p :: rest) loc = none := by
              apply parCopyLookup_not_dst
              intro hin
              have ⟨q, hq, hqe⟩ := List.mem_map.mp hin
              cases hcov q hq with
              | inl heq => subst heq; exact hld hqe.symm
              | inr hin_r =>
                have hsome := parCopyLookup_of_mem_nodup hnd_r hin_r
                rw [hqe] at hsome
                rw [hlk] at hsome
                cases hsome
            rw [hlk_orig]
            simp only [execSeqOp]
            exact updNat_ne _ _ hld
          | some src' =>
            have hmem_r : (loc, src') ∈ rest' := parCopyLookup_some_mem hlk
            have hmem_orig : (loc, src') ∈ p :: rest := hsub _ hmem_r
            rw [parCopyLookup_of_mem_nodup hdst hmem_orig]
            have hsrc_ne_d : src' ≠ d := by
              intro heq; subst heq
              exact hnot_src (List.mem_map.mpr ⟨(loc, src'), hmem_orig, rfl⟩)
            simp only [execSeqOp]
            exact updNat_ne _ _ hsrc_ne_d
      | none =>
        have hsc_not_src : sc ∉ (p :: rest).map Prod.snd :=
          no_ready_implies_sc_not_src hdst hsc_dst hex
        rcases p with ⟨d0, s0⟩
        simp only [List.map_cons, List.nodup_cons] at hdst
        simp only [List.map_cons, List.mem_cons, not_or] at hsc_dst hsc_not_src
        by_cases hds : d0 = s0
        · subst hds
          simp only [beq_self_eq_true, ↓reduceIte]
          have hlen' : rest.length ≤ f := by simp at hlen; omega
          rw [ih rest hlen' hdst.2 hsc_dst.2 st]
          by_cases hld : loc = d0
          · subst hld
            simp only [execParCopy, parCopyLookup, beq_self_eq_true, ↓reduceIte]
            rw [parCopyLookup_not_dst hdst.1]
          · have hbeq : (d0 == loc) = false := beq_false_of_ne (Ne.symm hld)
            simp only [execParCopy, parCopyLookup, hbeq, Bool.false_eq_true, ↓reduceIte]
        · have hb : (d0 == s0) = false := beq_false_of_ne hds
          simp only [hb, Bool.false_eq_true, ↓reduceIte, execSeqProg_cons]
          have hlen' : (rewriteSrc d0 sc rest).length ≤ f := by
            rw [rewriteSrc_length]; simp at hlen; omega
          have hnd' : ((rewriteSrc d0 sc rest).map Prod.fst).Nodup := by
            rw [rewriteSrc_map_fst]; exact hdst.2
          have hsc' : sc ∉ (rewriteSrc d0 sc rest).map Prod.fst := by
            rw [rewriteSrc_map_fst]; exact hsc_dst.2
          let st1 := execSeqOp (execSeqOp st (.mov sc d0)) (.mov d0 s0)
          rw [ih (rewriteSrc d0 sc rest) hlen' hnd' hsc' st1]
          by_cases hld : loc = d0
          · subst hld
            simp only [execParCopy]
            have hnot_rw : loc ∉ (rewriteSrc loc sc rest).map Prod.fst := by
              rw [rewriteSrc_map_fst]; exact hdst.1
            rw [parCopyLookup_not_dst hnot_rw]
            simp only [parCopyLookup, beq_self_eq_true, ↓reduceIte]
            show st1 loc = st s0
            simp only [st1, execSeqOp, updNat_eq]
            exact updNat_ne _ _ (Ne.symm hsc_not_src.1)
          · have hbeq_d0 : (d0 == loc) = false := beq_false_of_ne (Ne.symm hld)
            simp only [execParCopy, rewriteSrc_parCopyLookup, parCopyLookup, hbeq_d0,
              Bool.false_eq_true, ↓reduceIte]
            cases hlk : parCopyLookup rest loc with
            | none =>
              simp only [Option.map_none]
              show st1 loc = st loc
              simp only [st1, execSeqOp]
              rw [updNat_ne _ _ hld, updNat_ne _ _ hloc_sc]
            | some sr =>
              simp only [Option.map_some]
              have hmem_sr : (loc, sr) ∈ rest := parCopyLookup_some_mem hlk
              have hsr_ne_sc : sr ≠ sc := by
                intro heq; subst heq
                exact hsc_not_src.2 (List.mem_map.mpr ⟨(loc, sr), hmem_sr, rfl⟩)
              by_cases hsrd0 : sr = d0
              · simp only [hsrd0, beq_self_eq_true, ↓reduceIte]
                show st1 sc = st d0
                simp only [st1, execSeqOp]
                rw [updNat_ne _ _ hsc_dst.1, updNat_eq]
              · have hbsr : (sr == d0) = false := beq_false_of_ne hsrd0
                simp only [hbsr, Bool.false_eq_true, ↓reduceIte]
                show st1 sr = st sr
                simp only [st1, execSeqOp]
                rw [updNat_ne _ _ hsrd0, updNat_ne _ _ hsr_ne_sc]

/-- Top-level general parallel-copy sequentialization soundness (`seqParCopy`):
    works for arbitrary finite combinations of self-loops, DAGs, trees, and disjoint cycles! -/
theorem seqParCopy_sound {sc : Nat} {copies : List (Nat × Nat)}
    (hv : ValidParCopy sc copies) (st : LocState) (loc : Nat) (hloc_sc : loc ≠ sc) :
    execSeqProg (seqParCopy sc copies) st loc = execParCopy copies st loc :=
  seqParCopyGo_sound sc copies.length copies (Nat.le_refl _) hv.dstsNodup hv.scNotDst st loc hloc_sc

-- ----------------------------------------------------------------------------
-- Interference-Free Copy Coalescing & Forward-PHI Hinting Soundness
-- ----------------------------------------------------------------------------

/-- Reassigns `dstVreg` to share `srcVreg`'s allocation target (`coalesceAlloc`). -/
def coalesceAlloc (alloc : Nat → AllocTarget) (dstVreg srcVreg : Nat) : Nat → AllocTarget :=
  fun v => if v == dstVreg then alloc srcVreg else alloc v

/-- Preconditions for interference-free copy coalescing of `dst` into `src`'s location:
    1. Same register class (`dst.regClass = src.regClass`).
    2. `dst` has no conflicting fixed register (`dst.fixedReg = none` or matches `src`'s reg).
    3. If `dst` crosses a call, `alloc src.vreg` cannot be a caller-saved register.
    4. No interval `other ∈ ivs` (`other.vreg ≠ dst.vreg`) that overlaps `dst` holds the
       same physical register (same class) or same spill slot as `alloc src.vreg`.
    5. If `alloc src.vreg = .remat v`, then `dst.remat = .const v`. -/
structure CoalesceSafe (ivs : List Interval) (calls : List Nat)
    (alloc : Nat → AllocTarget) (dst src : Interval) : Prop where
  dstMem     : dst ∈ ivs
  srcMem     : src ∈ ivs
  sameClass  : dst.regClass = src.regClass
  noRegClash : ∀ r, alloc src.vreg = .reg r →
    ∀ other ∈ ivs, other.vreg ≠ dst.vreg → other.regClass = dst.regClass →
      Overlaps other dst → alloc other.vreg ≠ .reg r
  noSpillClash : ∀ s, alloc src.vreg = .spill s →
    ∀ other ∈ ivs, other.vreg ≠ dst.vreg → Overlaps other dst → alloc other.vreg ≠ .spill s
  callSafeDst : CrossesCall dst calls → ∀ r, alloc src.vreg = .reg r →
    isCallerSavedReg dst.regClass r = false
  fixedOkDst : ∀ fr, dst.fixedReg = some fr → ∀ r, alloc src.vreg = .reg r → r = fr
  rematOkDst : ∀ v, alloc src.vreg = .remat v → dst.remat = .const v

/-- Master Interference-Free Copy Coalescing Soundness Theorem:
    under `CoalesceSafe`, coalescing `dst` into `src`'s location:
    1. Preserves `RegAllocValid` for all intervals in `ivs`.
    2. Eliminates the copy `dst ← src` (making `alloc' dst.vreg = alloc' src.vreg`,
       so `lowerLocMove tmp loc loc = []`, a zero-instruction semantic no-op!). -/
theorem coalesce_preserves_valid {ivs : List Interval} {calls : List Nat}
    {alloc : Nat → AllocTarget} {dst src : Interval}
    (hv : RegAllocValid ivs calls alloc)
    (huniqVreg : ∀ iv1 ∈ ivs, ∀ iv2 ∈ ivs, iv1.vreg = iv2.vreg → iv1 = iv2)
    (hsafe : CoalesceSafe ivs calls alloc dst src) :
    RegAllocValid ivs calls (coalesceAlloc alloc dst.vreg src.vreg) ∧
    coalesceAlloc alloc dst.vreg src.vreg dst.vreg =
      coalesceAlloc alloc dst.vreg src.vreg src.vreg := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro iv hiv r hr
      simp only [coalesceAlloc] at hr
      by_cases hvd : iv.vreg = dst.vreg
      · have hiv_eq : iv = dst := huniqVreg iv hiv dst hsafe.dstMem hvd
        subst hiv_eq
        simp only [beq_self_eq_true, ↓reduceIte] at hr
        rw [hsafe.sameClass]
        exact hv.regValid src hsafe.srcMem r hr
      · have hb : (iv.vreg == dst.vreg) = false := beq_false_of_ne hvd
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hr
        exact hv.regValid iv hiv r hr
    · intro iv hiv hcc r hr
      simp only [coalesceAlloc] at hr
      by_cases hvd : iv.vreg = dst.vreg
      · have hiv_eq : iv = dst := huniqVreg iv hiv dst hsafe.dstMem hvd
        subst hiv_eq
        simp only [beq_self_eq_true, ↓reduceIte] at hr
        exact hsafe.callSafeDst hcc r hr
      · have hb : (iv.vreg == dst.vreg) = false := beq_false_of_ne hvd
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hr
        exact hv.callSafe iv hiv hcc r hr
    · intro iv1 h1 iv2 h2 hne hrc hov r1 r2 hr1 hr2
      simp only [coalesceAlloc] at hr1 hr2
      by_cases h1d : iv1.vreg = dst.vreg
      · have hiv1 : iv1 = dst := huniqVreg iv1 h1 dst hsafe.dstMem h1d
        have h2d : iv2.vreg ≠ dst.vreg := by rw [← h1d]; exact Ne.symm hne
        have hb2 : (iv2.vreg == dst.vreg) = false := beq_false_of_ne h2d
        simp only [h1d, beq_self_eq_true, ↓reduceIte] at hr1
        simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hr2
        intro heq; subst heq
        rw [hiv1] at hrc hov
        exact hsafe.noRegClash r1 hr1 iv2 h2 h2d hrc.symm (overlaps_symm hov) hr2
      · have hb1 : (iv1.vreg == dst.vreg) = false := beq_false_of_ne h1d
        simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hr1
        by_cases h2d : iv2.vreg = dst.vreg
        · have hiv2 : iv2 = dst := huniqVreg iv2 h2 dst hsafe.dstMem h2d
          subst hiv2
          simp only [beq_self_eq_true, ↓reduceIte] at hr2
          intro heq; subst heq
          exact hsafe.noRegClash r1 hr2 iv1 h1 h1d hrc hov hr1
        · have hb2 : (iv2.vreg == dst.vreg) = false := beq_false_of_ne h2d
          simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hr2
          exact hv.regDisjoint iv1 h1 iv2 h2 hne hrc hov r1 r2 hr1 hr2
    · intro iv1 h1 iv2 h2 hne hov s1 s2 hs1 hs2
      simp only [coalesceAlloc] at hs1 hs2
      by_cases h1d : iv1.vreg = dst.vreg
      · have hiv1 : iv1 = dst := huniqVreg iv1 h1 dst hsafe.dstMem h1d
        have h2d : iv2.vreg ≠ dst.vreg := by rw [← h1d]; exact Ne.symm hne
        have hb2 : (iv2.vreg == dst.vreg) = false := beq_false_of_ne h2d
        simp only [h1d, beq_self_eq_true, ↓reduceIte] at hs1
        simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hs2
        intro heq; subst heq
        rw [hiv1] at hov
        exact hsafe.noSpillClash s1 hs1 iv2 h2 h2d (overlaps_symm hov) hs2
      · have hb1 : (iv1.vreg == dst.vreg) = false := beq_false_of_ne h1d
        simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hs1
        by_cases h2d : iv2.vreg = dst.vreg
        · have hiv2 : iv2 = dst := huniqVreg iv2 h2 dst hsafe.dstMem h2d
          subst hiv2
          simp only [beq_self_eq_true, ↓reduceIte] at hs2
          intro heq; subst heq
          exact hsafe.noSpillClash s1 hs2 iv1 h1 h1d hov hs1
        · have hb2 : (iv2.vreg == dst.vreg) = false := beq_false_of_ne h2d
          simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hs2
          exact hv.spillDisjoint iv1 h1 iv2 h2 hne hov s1 s2 hs1 hs2
    · intro iv hiv fr hfr r hr
      simp only [coalesceAlloc] at hr
      by_cases hvd : iv.vreg = dst.vreg
      · have hiv_eq : iv = dst := huniqVreg iv hiv dst hsafe.dstMem hvd
        subst hiv_eq
        simp only [beq_self_eq_true, ↓reduceIte] at hr
        exact hsafe.fixedOkDst fr hfr r hr
      · have hb : (iv.vreg == dst.vreg) = false := beq_false_of_ne hvd
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hr
        exact hv.fixedOk iv hiv fr hfr r hr
    · intro iv hiv v hvrem
      simp only [coalesceAlloc] at hvrem
      by_cases hvd : iv.vreg = dst.vreg
      · have hiv_eq : iv = dst := huniqVreg iv hiv dst hsafe.dstMem hvd
        subst hiv_eq
        simp only [beq_self_eq_true, ↓reduceIte] at hvrem
        exact hsafe.rematOkDst v hvrem
      · have hb : (iv.vreg == dst.vreg) = false := beq_false_of_ne hvd
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hvrem
        exact hv.rematOk iv hiv v hvrem
  · simp only [coalesceAlloc, beq_self_eq_true, ↓reduceIte]
    by_cases hsd : src.vreg = dst.vreg
    · simp [hsd]
    · have hb : (src.vreg == dst.vreg) = false := beq_false_of_ne hsd
      simp [hb]

/-- Coalesced copy is a zero-instruction no-op under `lowerLocMove`. -/
theorem coalesced_copy_is_noop (tmp loc : Nat) (st : LocState) :
    lowerLocMove tmp loc loc = [] ∧ execSeqProg (lowerLocMove tmp loc loc) st = st := by
  simp [lowerLocMove, execSeqProg_nil]

/-- Forward-PHI interval disjointness (`fwd_h` in `regalloc.zed`):
    when `src.endPos < dst.startPos`, `src` and `dst` are strictly non-overlapping. -/
theorem fwdPhi_intervals_disjoint {src dst : Interval} (h : src.endPos < dst.startPos) :
    ¬ Overlaps src dst :=
  not_overlaps_of_lt h

/-- `@cryptosafe` fail-closed policy mirroring `fn.cryptosafe` in `zed/backend/x64_full/regalloc.zed`:
    when `cryptosafe = true`, immediate-only elision, dying-operand coalescing, and
    ghost-eviction pre-spill reruns are all disabled. -/
structure OptFlags where
  immOnlyElide    : Bool
  dyingReuse      : Bool
  preSpillRerun   : Bool
  deriving DecidableEq, Repr

def effectiveOptFlags (cryptosafe : Bool) (req : OptFlags) : OptFlags :=
  if cryptosafe then
    { immOnlyElide := false, dyingReuse := false, preSpillRerun := false }
  else
    req

theorem cryptosafe_disables_all_speculative_opts (req : OptFlags) :
    effectiveOptFlags true req =
      { immOnlyElide := false, dyingReuse := false, preSpillRerun := false } := rfl


-- ============================================================================
-- Part 6: End-to-End Composed Pipeline Soundness Theorem
-- ============================================================================

/-- Complete end-to-end register allocation, call-boundary splitting, copy coalescing,
    parallel-copy edge sequentialization, and stack-frame ABI contract. -/
structure RegallocPipelineBundle where
  frame      : FrameLayout
  calleeRegs : List Nat
  intervals  : List Interval
  calls      : List Nat
  alloc      : Nat → AllocTarget
  edgeCopies : List (Nat × Nat)
  rc         : RegClass

/-- Well-formedness of a complete `RegallocPipelineBundle`. -/
structure RegallocPipelineValid (b : RegallocPipelineBundle) : Prop where
  calleeLen    : b.calleeRegs.length = b.frame.calleeCount
  calleeNodup  : b.calleeRegs.Nodup
  allocValid   : RegAllocValid b.intervals b.calls b.alloc
  edgeValid    : ValidParCopy (cycleScratchOf b.rc) b.edgeCopies
  edgeNoTmp    : tmpRegOf b.rc ∉ b.edgeCopies.map Prod.fst ∧
                 tmpRegOf b.rc ∉ b.edgeCopies.map Prod.snd

/-- Helper: `seqParCopyGo` preserves `SeqProgAvoidsTmp tmp` whenever `tmp` is disjoint
    from `sc` and from all destinations and sources in `copies`. -/
theorem seqParCopyGo_avoids_tmp (sc tmp : Nat) (hsc_tmp : sc ≠ tmp)
    (fuel : Nat) (copies : List (Nat × Nat))
    (hdt : tmp ∉ copies.map Prod.fst) (hst : tmp ∉ copies.map Prod.snd) :
    SeqProgAvoidsTmp tmp (seqParCopyGo sc fuel copies) := by
  induction fuel generalizing copies with
  | zero => intro op hop; cases hop
  | succ f ih =>
    cases copies with
    | nil => intro op hop; cases hop
    | cons p rest =>
      simp only [seqParCopyGo]
      cases hex : extractReady ((p :: rest).map Prod.snd) (p :: rest) with
      | some res =>
        rcases res with ⟨⟨d, s⟩, rest'⟩
        have ⟨hm, _, _, hsub, _⟩ := extractReady_sound hex
        have hd_ne : d ≠ tmp := fun heq => by
          subst heq; exact hdt (List.mem_map.mpr ⟨(d, s), hm, rfl⟩)
        have hs_ne : s ≠ tmp := fun heq => by
          subst heq; exact hst (List.mem_map.mpr ⟨(d, s), hm, rfl⟩)
        have hdt_r : tmp ∉ rest'.map Prod.fst := fun hin => by
          have ⟨q, hq, hqe⟩ := List.mem_map.mp hin
          exact hdt (List.mem_map.mpr ⟨q, hsub q hq, hqe⟩)
        have hst_r : tmp ∉ rest'.map Prod.snd := fun hin => by
          have ⟨q, hq, hqe⟩ := List.mem_map.mp hin
          exact hst (List.mem_map.mpr ⟨q, hsub q hq, hqe⟩)
        intro op hop
        cases hop with
        | head => exact ⟨hd_ne, hs_ne⟩
        | tail _ htl => exact ih rest' hdt_r hst_r op htl
      | none =>
        rcases p with ⟨d0, s0⟩
        simp only [List.map_cons, List.mem_cons, not_or] at hdt hst
        by_cases hds : d0 = s0
        · subst hds
          simp only [beq_self_eq_true, ↓reduceIte]
          exact ih rest hdt.2 hst.2
        · have hb : (d0 == s0) = false := beq_false_of_ne hds
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          have hdt_rw : tmp ∉ (rewriteSrc d0 sc rest).map Prod.fst := by
            rw [rewriteSrc_map_fst]; exact hdt.2
          have hst_rw : tmp ∉ (rewriteSrc d0 sc rest).map Prod.snd := by
            intro hin
            have ⟨q, hq_mem, hq_eq⟩ := List.mem_map.mp hin
            have ⟨r, hr_mem, hr_eq⟩ := List.mem_map.mp hq_mem
            subst hr_eq
            dsimp at hq_eq
            split at hq_eq
            · exact hsc_tmp hq_eq
            · exact hst.2 (List.mem_map.mpr ⟨r, hr_mem, hq_eq⟩)
          intro op hop
          cases hop with
          | head => exact ⟨hsc_tmp, Ne.symm hdt.1⟩
          | tail _ htl1 =>
            cases htl1 with
            | head => exact ⟨Ne.symm hdt.1, Ne.symm hst.1⟩
            | tail _ htl2 => exact ih (rewriteSrc d0 sc rest) hdt_rw hst_rw op htl2

/-- End-to-End Composed Pipeline Soundness Theorem (`regalloc_spill_coalesce_pipeline_sound`):
    for any valid `RegallocPipelineBundle`:
    1. **16-Byte Stack Alignment**: `(calleeCount * 8 + subRsp) % 16 = 0`.
    2. **Strict Frame Region Disjointness**: every callee-save slot `i < calleeCount`,
       every spill slot `s`, and every incoming stack argument `k` occupy pairwise
       byte-disjoint 8-byte `rbp`-relative slots (`|d1 - d2| ≥ 8`).
    3. **Callee-Saved Register Preservation**: wrapping any spill-only body with prologue
       saves and epilogue restores preserves every saved callee-saved register verbatim.
    4. **Parallel-Copy + Mem-to-Mem Lowering Exactness**: sequentializing `edgeCopies` with
       `cycleScratchOf rc` and lowering mem-to-mem moves via `tmpRegOf rc` computes the EXACT
       parallel copy semantics `execParCopy edgeCopies st loc` on EVERY non-scratch location! -/
theorem regalloc_spill_coalesce_pipeline_sound
    (b : RegallocPipelineBundle) (hv : RegallocPipelineValid b) :
    -- (1) 16-byte stack frame alignment
    (b.frame.calleeCount * STACK_SLOT_BYTES + b.frame.subRsp) % STACK_ALIGN_BYTES = 0 ∧
    -- (2) Strict pairwise disjointness of callee-save, spill, and incoming-arg frame regions
    (∀ i s k, i < b.frame.calleeCount →
      SlotsDisjoint (calleeSaveDisp i) (spillDisp b.frame.calleeCount s) ∧
      SlotsDisjoint (calleeSaveDisp i) (incomingArgDisp k) ∧
      SlotsDisjoint (spillDisp b.frame.calleeCount s) (incomingArgDisp k)) ∧
    -- (3) Callee-saved prologue/epilogue preservation for any body preserving callee-save area
    (∀ body, BodyPreservesCalleeSaveArea b.frame.calleeCount body →
      ∀ st k (hk : k < b.calleeRegs.length),
        (execMachProg
          (emitCalleeSaves 0 b.calleeRegs ++ body ++ emitCalleeRestores 0 b.calleeRegs)
          st).gpr (b.calleeRegs[k]'hk) = st.gpr (b.calleeRegs[k]'hk)) ∧
    -- (4) Exact parallel-copy sequentialization + mem-to-mem temp lowering on all non-scratch locs
    (∀ st loc, loc ≠ cycleScratchOf b.rc → loc ≠ tmpRegOf b.rc →
      execSeqProg
        (lowerSeqProg (tmpRegOf b.rc) (seqParCopy (cycleScratchOf b.rc) b.edgeCopies))
        st loc =
      execParCopy b.edgeCopies st loc) := by
  refine ⟨frame_total_rsp_shift_aligned_16 b.frame, ?_, ?_, ?_⟩
  · intro i s k hi
    exact ⟨callee_and_spill_disjoint hi,
           callee_and_incoming_disjoint i k,
           spill_and_incoming_disjoint b.frame.calleeCount s k⟩
  · intro body hbody st k hk
    have hbody' : BodyPreservesCalleeSaveArea b.calleeRegs.length body := by
      rw [hv.calleeLen]; exact hbody
    exact callee_save_prologue_epilogue_sound b.calleeRegs hv.calleeNodup body hbody' st k hk
  · intro st loc hsc htmp
    have havoid : SeqProgAvoidsTmp (tmpRegOf b.rc)
        (seqParCopy (cycleScratchOf b.rc) b.edgeCopies) :=
      seqParCopyGo_avoids_tmp (cycleScratchOf b.rc) (tmpRegOf b.rc)
        (Ne.symm (tmpReg_ne_cycleScratch b.rc))
        b.edgeCopies.length b.edgeCopies hv.edgeNoTmp.1 hv.edgeNoTmp.2
    rw [lowerSeqProg_sound (tmpRegOf b.rc) _ havoid st st (fun _ _ => rfl) loc htmp]
    exact seqParCopy_sound hv.edgeValid st loc hsc

-- ============================================================================
-- Part 7: Constructive Negative-Control Counterexamples (9 Guards Necessary)
-- ============================================================================

/-- Negative Control 1: Assigning a caller-saved GPR (`rdi = 7`) to a call-crossing
    live interval WITHOUT splitting/spilling allows `callClobber` to corrupt the value. -/
theorem neg_ctrl_caller_saved_across_call_clobbered :
    ¬ (∀ (st : MachState) (clobGpr clobXmm : Nat → Int),
        (execMachInstr st (.callClobber clobGpr clobXmm)).gpr 7 = st.gpr 7) := by
  intro hall
  let st : MachState := { gpr := fun _ => 42, xmm := fun _ => 0, stack := fun _ => 0 }
  let clobG : Nat → Int := fun _ => 999
  have h := hall st clobG (fun _ => 0)
  simp [execMachInstr, isCallerSavedReg, isCalleeSavedReg, REG_COUNT, REG_RSP, REG_RBP, st, clobG] at h

/-- Negative Control 2: Reusing a spill slot when `prev.endPos = iv.startPos` (violating
    the strict `prev.endPos < iv.startPos` guard in `alloc_spill_slot`) causes two
    overlapping live intervals to collide on the same spill slot! -/
theorem neg_ctrl_spill_slot_reuse_while_live_corrupts :
    ¬ (∀ (iv1 iv2 : Interval), iv1.endPos ≤ iv2.startPos → ¬ Overlaps iv1 iv2) := by
  intro hall
  let iv1 : Interval := { vreg := 0, startPos := 1, endPos := 5, regClass := .gpr }
  let iv2 : Interval := { vreg := 1, startPos := 5, endPos := 9, regClass := .gpr }
  have h := hall iv1 iv2 (by decide)
  exact h ⟨by decide, by decide⟩

/-- Negative Control 3: Computing spill displacement as `-8 * (slot + 1)` instead of
    `-8 * (calleeCount + slot + 1)` (dropping the `calleeCount` offset in `spill_disp`)
    collides with callee-saved register save slot `0`, corrupting the restored register! -/
theorem neg_ctrl_callee_spill_overlap_corrupts :
    ¬ (∀ (calleeCount slot : Nat) (st : MachState),
        let buggyDisp := -(STACK_SLOT_BYTES : Int) * ((slot + 1 : Nat) : Int)
        let body := [MachInstr.movGprImm 3 777, MachInstr.storeGprStack buggyDisp 3]
        let full := emitCalleeSaves 0 [3] ++ body ++ emitCalleeRestores 0 [3]
        calleeCount = 1 → (execMachProg full st).gpr 3 = st.gpr 3) := by
  intro hall
  let st : MachState := { gpr := fun _ => 111, xmm := fun _ => 0, stack := fun _ => 0 }
  have h := hall 1 0 st rfl
  simp [emitCalleeSaves, emitCalleeRestores, execMachProg, execMachInstr,
    calleeSaveDisp, STACK_SLOT_BYTES, updNat, updInt, st] at h

/-- Negative Control 4: Naive sequentialization of a 2-cycle `(r0 ← r1, r1 ← r0)`
    without a scratch register or `xchg` clobbers `r0` before copying it to `r1`! -/
theorem neg_ctrl_naive_parcopy_cycle_clobbers :
    ¬ (∀ (st : LocState) (loc : Nat),
        execSeqProg [.mov 0 1, .mov 1 0] st loc =
          execParCopy [(0, 1), (1, 0)] st loc) := by
  intro hall
  let st : LocState := fun l => if l == 0 then 10 else 20
  have h := hall st 1
  simp [execSeqProg, execSeqOp, execParCopy, parCopyLookup, updNat, st] at h

/-- Negative Control 5: Using a cycle-breaking scratch register `sc` that collides with
    one of the parallel-copy destinations (`sc = 0`) corrupts the parallel copy result! -/
theorem neg_ctrl_scratch_collision_corrupts_parcopy :
    ¬ (∀ (st : LocState) (loc : Nat),
        loc ≠ 10 →
        execSeqProg (seqParCopy 0 [(0, 1), (1, 0)]) st loc =
          execParCopy [(0, 1), (1, 0)] st loc) := by
  intro hall
  let st : LocState := fun l => if l == 0 then 10 else 20
  have h := hall st 1 (by decide)
  simp [seqParCopy, seqParCopyGo, extractReady, rewriteSrc,
    execSeqProg, execSeqOp, execParCopy, parCopyLookup, updNat, st] at h

/-- Negative Control 6: Lowering a mem-to-mem move `(16 ← 17)` using a temp register `tmp`
    that holds a live value clobbers `tmp`! -/
theorem neg_ctrl_mem_temp_collision_corrupts :
    ¬ (∀ (st : LocState),
        execSeqProg (lowerLocMove 11 16 17) st 11 = st 11) := by
  intro hall
  let st : LocState := fun l => if l == 11 then 55 else 88
  have h := hall st
  simp [lowerLocMove, REG_COUNT, execSeqProg, execSeqOp, updNat, st] at h

/-- Negative Control 7: Coalescing two overlapping live ranges (`[1, 6]` and `[4, 8]`)
    into the same register violates `RegAllocValid`! -/
theorem neg_ctrl_coalesce_interfering_vregs_corrupts :
    let iv1 : Interval := { vreg := 0, startPos := 1, endPos := 6, regClass := .gpr }
    let iv2 : Interval := { vreg := 1, startPos := 4, endPos := 8, regClass := .gpr }
    let alloc : Nat → AllocTarget := fun v => if v == 0 then .reg 3 else .reg 12
    ¬ RegAllocValid [iv1, iv2] [] (coalesceAlloc alloc 1 0) := by
  intro iv1 iv2 alloc hv
  have hdisj := hv.regDisjoint iv1 List.mem_cons_self iv2 (List.mem_cons_of_mem _ List.mem_cons_self)
    (by decide) rfl ⟨by decide, by decide⟩ 3 3 rfl rfl
  exact hdisj rfl

/-- Negative Control 8: Splitting a live range across a call into caller-saved `rPre = 7`
    and `rPost = 7` WITHOUT reloading from the spill slot after the call observes the
    clobbered value! -/
theorem neg_ctrl_split_without_reload_corrupts :
    ¬ (∀ (st : MachState) (clobGpr clobXmm : Nat → Int),
        let buggy := [MachInstr.storeGprStack (spillDisp 0 0) 7,
                      MachInstr.callClobber clobGpr clobXmm]
        (execMachProg buggy st).gpr 7 = st.gpr 7) := by
  intro hall
  let st : MachState := { gpr := fun _ => 314, xmm := fun _ => 0, stack := fun _ => 0 }
  have h := hall st (fun _ => -1) (fun _ => 0)
  simp [execMachProg, execMachInstr, isCallerSavedReg, isCalleeSavedReg,
    REG_COUNT, REG_RSP, REG_RBP, st] at h

/-- Negative Control 9: Omitting `alignPad` on an odd total slot count (e.g., 1 callee-save
    + 2 spill slots = 24 bytes) violates the 16-byte SysV AMD64 stack alignment ABI! -/
theorem neg_ctrl_unaligned_frame_violates_abi :
    let f : FrameLayout := { calleeCount := 1, spillSlots := 2, coldSlots := 0, maxOutStack := 0 }
    f.rawBytes % STACK_ALIGN_BYTES ≠ 0 ∧ f.alignedTotal % STACK_ALIGN_BYTES = 0 := by
  decide

-- ============================================================================
-- Part 8: Executable Kernel-Checked Witnesses (`decide` / `rfl`)
-- ============================================================================

/-- Witness 1: Exact GPR pool round-trip across all 9 pool slots (`0..8`). -/
theorem witness_gpr_pool_bijection :
    [0, 1, 2, 3, 4, 5, 6, 7, 8].all (fun s =>
      match gprPoolReg s with
      | some r => gprSlotOf r == some s && !isScratchReg .gpr r && !isFrameReg .gpr r
      | none => false) = true := by
  decide

/-- Witness 2: Spill-slot recycling reuses slot `0` when `[1, 4]` expires before `[6, 10]`,
    keeping `nextSlot = 1` instead of `2`. -/
theorem witness_spill_slot_recycling :
    let (s0, st1) := allocSpillSlot { entries := [], nextSlot := 0 } 1 4
    let (s1, st2) := allocSpillSlot st1 6 10
    s0 = 0 ∧ s1 = 0 ∧ st2.nextSlot = 1 := by
  decide

/-- Witness 3: Overlapping spilled intervals `[1, 7]` and `[4, 10]` receive distinct slots `0` and `1`. -/
theorem witness_spill_slot_overlap_fresh :
    let (s0, st1) := allocSpillSlot { entries := [], nextSlot := 0 } 1 7
    let (s1, st2) := allocSpillSlot st1 4 10
    s0 = 0 ∧ s1 = 1 ∧ st2.nextSlot = 2 := by
  decide

/-- Witness 4: 3-cycle `(0 ← 1, 1 ← 2, 2 ← 0)` sequentialized with scratch `10`
    computes the exact cyclic permutation on concrete values `(100, 200, 300)`. -/
theorem witness_parcopy_3cycle :
    let st : LocState := fun l => if l == 0 then 100 else if l == 1 then 200 else if l == 2 then 300 else 0
    let ops := seqParCopy 10 [(0, 1), (1, 2), (2, 0)]
    let out := execSeqProg ops st
    out 0 = 200 ∧ out 1 = 300 ∧ out 2 = 100 := by
  decide

/-- Witness 5: Two disjoint 2-cycles `(0 ← 1, 1 ← 0, 2 ← 3, 3 ← 2)` sequentialized with
    a single scratch `10` compute the exact dual swap without clobbering! -/
theorem witness_parcopy_disjoint_2cycles :
    let st : LocState := fun l =>
      if l == 0 then 11 else if l == 1 then 22 else if l == 2 then 33 else if l == 3 then 44 else 0
    let ops := seqParCopy 10 [(0, 1), (1, 0), (2, 3), (3, 2)]
    let out := execSeqProg ops st
    out 0 = 22 ∧ out 1 = 11 ∧ out 2 = 44 ∧ out 3 = 33 := by
  decide

/-- Witness 6: Mem-to-mem 2-cycle `(16 ← 17, 17 ← 16)` lowered through `tmp = 11` and
    `sc = 10` preserves both spill slots accurately. -/
theorem witness_parcopy_mem_to_mem_swap :
    let st : LocState := fun l => if l == 16 then 501 else if l == 17 then 602 else 0
    let ops := lowerSeqProg 11 (emitParCopy2 .gpr 10 11 16 17 17 16)
    let out := execSeqProg ops st
    out 16 = 602 ∧ out 17 = 501 := by
  decide

/-- Witness 7: Frame layout with 3 callee-saved regs, 2 spill slots, 1 cold slot, 1 out-stack slot
    has `rawBytes = 56`, `alignedTotal = 64` (16-byte aligned), and `subRsp = 40`. -/
theorem witness_frame_layout_aligned :
    let f : FrameLayout := { calleeCount := 3, spillSlots := 2, coldSlots := 1, maxOutStack := 1 }
    f.rawBytes = 56 ∧ f.alignedTotal = 64 ∧ f.subRsp = 40 ∧
    (f.calleeCount * STACK_SLOT_BYTES + f.subRsp) % STACK_ALIGN_BYTES = 0 := by
  decide

end ZedVerify.RegallocSpillCoalesceSound
