/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  x86-64 If-Conversion `load_gpr_imm` Rematerialization & `arm_ops_located`
  Frame-Preservation Soundness (`if_convert.zed` & `clever_opt.zed`, commit `e2527d97`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/IfConvertImmRematSound.lean

  Complete zero-trust formal proofs covering three soundness pillars plus
  explicit fail-closed negative-control counterexamples:

    Part 1 — Frame Layout, `vloc`/`spill_disp`, & `load_gpr_imm` Rematerialization
      - `vloc_neg_one_iff`, `vloc_nonneg_iff`
      - `spillDisp_nonneg_slot_lt_frame`, `spillDisp_neg_one_zero_when_no_callees`
      - `loadGprImmClever_remat_eq_materialized`
      - `loadGprImmIfConv_remat_eq_materialized`
      - `loadGprImm_preserves_other_regs_mem_flags`

    Part 2 — `arm_ops_located` Frame-Preservation & Branchless `cmovcc` Diamond Soundness
      - `storeGpr_located_preserves_saved_rbp`
      - `armOpsLocated_preserves_mem_and_rbp`
      - `direct_const_cmov_diamond_sound`
      - `general_cmov_1target_diamond_sound`
      - `general_cmov_2target_diamond_sound`

    Part 3 — Negative Controls (Pre-`e2527d97` Unsoundness Counterexamples)
      - `neg_bare_load_gpr_unallocated_reads_saved_rbp`
      - `neg_bare_load_gpr_causes_branch_inversion`
      - `neg_missing_arm_ops_located_corrupts_saved_rbp`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/IfConvertImmRematSound.lean
-/

namespace ZedVerify.IfConvertImmRematSound

/-! ============================================================================
    Part 1: x86-64 Abstract Machine, Frame Layout, & `load_gpr_imm` Soundness
    ============================================================================ -/

/-- Canonical x86-64 physical GPR indices (`zed/backend/x64_full/inst.zed`). -/
def regRax : Nat := 0
def regRcx : Nat := 1
def regRdx : Nat := 2
def regRbp : Nat := 5
def regR10 : Nat := 10
def regR11 : Nat := 11

/-- x86-64 condition codes (`cc` in `cmovcc`, with `invertCC` modeling `bitXor(cc, 1)`). -/
inductive CondCode where
  | eq
  | ne
  | lt
  | ge
  | le
  | gt
  deriving DecidableEq, Repr

def invertCC : CondCode → CondCode
  | .eq => .ne
  | .ne => .eq
  | .lt => .ge
  | .ge => .lt
  | .le => .gt
  | .gt => .le

def evalCC (cc : CondCode) (lhs rhs : Int) : Bool :=
  match cc with
  | .eq => decide (lhs = rhs)
  | .ne => decide (lhs ≠ rhs)
  | .lt => decide (lhs < rhs)
  | .ge => decide (lhs ≥ rhs)
  | .le => decide (lhs ≤ rhs)
  | .gt => decide (lhs > rhs)

theorem evalCC_invert (cc : CondCode) (lhs rhs : Int) :
    evalCC (invertCC cc) lhs rhs = !evalCC cc lhs rhs := by
  cases cc <;> simp only [invertCC, evalCC]
  · by_cases h : lhs = rhs <;> simp [h]
  · by_cases h : lhs = rhs <;> simp [h]
  · by_cases h : lhs < rhs
    · have hge : ¬ (lhs ≥ rhs) := by omega
      simp [h, hge]
    · have hge : lhs ≥ rhs := by omega
      simp [h, hge]
  · by_cases h : lhs ≥ rhs
    · have hlt : ¬ (lhs < rhs) := by omega
      simp [h, hlt]
    · have hlt : lhs < rhs := by omega
      simp [h, hlt]
  · by_cases h : lhs ≤ rhs
    · have hgt : ¬ (lhs > rhs) := by omega
      simp [h, hgt]
    · have hgt : lhs > rhs := by omega
      simp [h, hgt]
  · by_cases h : lhs > rhs
    · have hle : ¬ (lhs ≤ rhs) := by omega
      simp [h, hle]
    · have hle : lhs ≤ rhs := by omega
      simp [h, hle]

/-- Pure trap-free binary integer ALU operations permitted in if-conversion arms. -/
inductive PureAluOp where
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

def evalPureAlu : PureAluOp → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b

/-- Minimal x86-64 machine instruction subset emitted by `par_copy.zed`, `if_convert.zed`,
    and `clever_opt.zed`. -/
inductive X64Op where
  | movRR (dst src : Nat)
  | movImm (dst : Nat) (imm : Int)
  | loadMem (dst base : Nat) (disp : Int)
  | storeMem (base src : Nat) (disp : Int)
  | cmpRR (lhs rhs : Nat)
  | cmovCC (cc : CondCode) (dst src : Nat)
  | aluBin (op : PureAluOp) (dst src : Nat)
  deriving DecidableEq, Repr

/-- x86-64 machine state: GPR file, byte-addressed memory, and `RFLAGS` comparison pair. -/
structure X64State where
  regs : Nat → Int
  mem : Int → Int
  flagsLhs : Int
  flagsRhs : Int

def writeReg (s : X64State) (r : Nat) (v : Int) : X64State :=
  { s with regs := fun k => if k = r then v else s.regs k }

def writeMem (s : X64State) (addr : Int) (v : Int) : X64State :=
  { s with mem := fun a => if a = addr then v else s.mem a }

def execOp (s : X64State) : X64Op → X64State
  | .movRR dst src => writeReg s dst (s.regs src)
  | .movImm dst imm => writeReg s dst imm
  | .loadMem dst base disp => writeReg s dst (s.mem (s.regs base + disp))
  | .storeMem base src disp => writeMem s (s.regs base + disp) (s.regs src)
  | .cmpRR lhs rhs => { s with flagsLhs := s.regs lhs, flagsRhs := s.regs rhs }
  | .cmovCC cc dst src =>
      if evalCC cc s.flagsLhs s.flagsRhs then writeReg s dst (s.regs src) else s
  | .aluBin op dst src =>
      { writeReg s dst (evalPureAlu op (s.regs dst) (s.regs src)) with
        flagsLhs := evalPureAlu op (s.regs dst) (s.regs src), flagsRhs := 0 }

def execProg (s : X64State) : List X64Op → X64State
  | [] => s
  | op :: rest => execProg (execOp s op) rest

theorem execProg_append (s : X64State) (p1 p2 : List X64Op) :
    execProg s (p1 ++ p2) = execProg (execProg s p1) p2 := by
  induction p1 generalizing s with
  | nil => rfl
  | cons op rest ih => exact ih (execOp s op)

@[simp] theorem writeReg_same (s : X64State) (r : Nat) (v : Int) :
    (writeReg s r v).regs r = v := by
  simp [writeReg]

@[simp] theorem writeReg_other (s : X64State) (r k : Nat) (v : Int) (h : k ≠ r) :
    (writeReg s r v).regs k = s.regs k := by
  simp [writeReg, h]

@[simp] theorem writeReg_mem (s : X64State) (r : Nat) (v : Int) :
    (writeReg s r v).mem = s.mem := rfl

@[simp] theorem writeReg_flagsLhs (s : X64State) (r : Nat) (v : Int) :
    (writeReg s r v).flagsLhs = s.flagsLhs := rfl

@[simp] theorem writeReg_flagsRhs (s : X64State) (r : Nat) (v : Int) :
    (writeReg s r v).flagsRhs = s.flagsRhs := rfl

@[simp] theorem writeMem_same (s : X64State) (a : Int) (v : Int) :
    (writeMem s a v).mem a = v := by
  simp [writeMem]

@[simp] theorem writeMem_other (s : X64State) (a b : Int) (v : Int) (h : b ≠ a) :
    (writeMem s a v).mem b = s.mem b := by
  simp [writeMem, h]

@[simp] theorem writeMem_regs (s : X64State) (a : Int) (v : Int) :
    (writeMem s a v).regs = s.regs := rfl

@[simp] theorem writeMem_flagsLhs (s : X64State) (a : Int) (v : Int) :
    (writeMem s a v).flagsLhs = s.flagsLhs := rfl

@[simp] theorem writeMem_flagsRhs (s : X64State) (a : Int) (v : Int) :
    (writeMem s a v).flagsRhs = s.flagsRhs := rfl

/-- Register allocation plan (`zed/backend/x64_full/ir.zed`). -/
structure RegAllocPlan where
  calleeCount : Nat
  vregReg : Nat → Int
  vregSpill : Nat → Int

/-- Exact model of `par_copy.zed:spill_disp`: `-8 * (ra.callee_count + slot + 1)`. -/
def spillDisp (ra : RegAllocPlan) (slot : Int) : Int :=
  -8 * ((ra.calleeCount : Int) + slot + 1)

/-- Exact model of `if_convert.zed:vloc`:
    physical register (`>= 0`), spill slot (`<= -100`), or unallocated (`-1`). -/
def vloc (ra : RegAllocPlan) (v : Nat) : Int :=
  let r := ra.vregReg v
  if r ≥ 0 then r
  else
    let sp := ra.vregSpill v
    if sp ≥ 0 then -(sp + 100) else -1

/-- Predicate: `v` has a valid physical register or non-negative spill slot. -/
def vregLocated (ra : RegAllocPlan) (v : Nat) : Prop :=
  ra.vregReg v ≥ 0 ∨ ra.vregSpill v ≥ 0

/-- Predicate: `v` is unallocated (`vreg_reg < 0 && vreg_spill < 0`), e.g. elided `imm_only`. -/
def vregUnallocated (ra : RegAllocPlan) (v : Nat) : Prop :=
  ra.vregReg v < 0 ∧ ra.vregSpill v < 0

theorem vloc_neg_one_iff (ra : RegAllocPlan) (v : Nat) :
    vloc ra v = -1 ↔ vregUnallocated ra v := by
  unfold vloc vregUnallocated
  constructor
  · intro h
    by_cases hr : ra.vregReg v ≥ 0
    · simp [hr] at h; omega
    · simp [hr] at h
      by_cases hs : ra.vregSpill v ≥ 0
      · simp [hs] at h; omega
      · omega
  · rintro ⟨hr, hs⟩
    have h1 : ¬ (ra.vregReg v ≥ 0) := by omega
    have h2 : ¬ (ra.vregSpill v ≥ 0) := by omega
    simp [h1, h2]

theorem vloc_nonneg_iff (ra : RegAllocPlan) (v : Nat) :
    vloc ra v ≥ 0 ↔ ra.vregReg v ≥ 0 := by
  unfold vloc
  constructor
  · intro h
    by_cases hr : ra.vregReg v ≥ 0
    · exact hr
    · simp [hr] at h
      by_cases hs : ra.vregSpill v ≥ 0
      · simp [hs] at h; omega
      · simp [hs] at h
  · intro hr
    simp [hr]

/-- Every non-negative spill slot lies strictly below `[rbp + 0]` (saved `rbp`)
    and strictly below all callee-saved register slots `-8 * (k + 1)` (`k < calleeCount`). -/
theorem spillDisp_nonneg_slot_lt_frame (ra : RegAllocPlan) (slot : Int) (hslot : slot ≥ 0) :
    spillDisp ra slot ≤ -8 * ((ra.calleeCount : Int) + 1) ∧
    spillDisp ra slot < 0 ∧
    (∀ k : Nat, k < ra.calleeCount → spillDisp ra slot ≠ -8 * ((k : Int) + 1)) := by
  unfold spillDisp
  refine ⟨by omega, by omega, ?_⟩
  intro k hk
  omega

/-- When `calleeCount = 0` and `slot = -1`, `spillDisp` evaluates to `0`, targeting `[rbp + 0]`. -/
theorem spillDisp_neg_one_zero_when_no_callees (ra : RegAllocPlan) (hcal : ra.calleeCount = 0) :
    spillDisp ra (-1) = 0 := by
  simp [spillDisp, hcal]

/-- Simplified IR function representation for if-conversion & `load_gpr_imm`. -/
inductive IrOp where
  | constI64
  | alu (op : PureAluOp)
  | other
  deriving DecidableEq, Repr

structure IrFunc where
  ops : Nat → IrOp
  imm : Nat → Int
  a0 : Nat → Nat
  a1 : Nat → Nat

/-- Exact model of `par_copy.zed:load_gpr`. -/
def loadGpr (ra : RegAllocPlan) (v : Nat) (dst : Nat) : List X64Op :=
  let r := ra.vregReg v
  if r ≥ 0 then
    if r.toNat == dst then [] else [.movRR dst r.toNat]
  else
    [.loadMem dst regRbp (spillDisp ra (ra.vregSpill v))]

/-- Exact model of `par_copy.zed:store_gpr`. -/
def storeGpr (ra : RegAllocPlan) (v : Nat) (src : Nat) : List X64Op :=
  let r := ra.vregReg v
  if r ≥ 0 then
    if r.toNat == src then [] else [.movRR r.toNat src]
  else
    [.storeMem regRbp src (spillDisp ra (ra.vregSpill v))]

/-- Exact model of `clever_opt.zed:load_gpr_imm` (commit `e2527d97`). -/
def loadGprImmClever (fn : IrFunc) (ra : RegAllocPlan) (v : Nat) (dst : Nat) : List X64Op :=
  if ra.vregReg v < 0 && ra.vregSpill v < 0 && fn.ops v == .constI64 then
    [.movImm dst (fn.imm v)]
  else
    loadGpr ra v dst

/-- Exact model of `if_convert.zed:load_gpr_imm` (commit `e2527d97`). -/
def loadGprImmIfConv (fn : IrFunc) (ra : RegAllocPlan) (v : Nat) (dst : Nat) : List X64Op :=
  if vloc ra v < 0 && fn.ops v == .constI64 then
    [.movImm dst (fn.imm v)]
  else
    loadGpr ra v dst

/-- Value stored in `s` for a located vreg `v` under allocation plan `ra`. -/
def readLocatedVreg (s : X64State) (ra : RegAllocPlan) (v : Nat) : Int :=
  if ra.vregReg v ≥ 0 then
    s.regs (ra.vregReg v).toNat
  else
    s.mem (s.regs regRbp + spillDisp ra (ra.vregSpill v))

/-- Semantic value of vreg `v` in state `s`: rematerialized `fn.imm v` if `v` is an elided
    `imm_only` `IR_CONST_I64`, otherwise `readLocatedVreg s ra v`. -/
def evalVreg (s : X64State) (fn : IrFunc) (ra : RegAllocPlan) (v : Nat) : Int :=
  if ra.vregReg v < 0 && ra.vregSpill v < 0 && fn.ops v == .constI64 then
    fn.imm v
  else
    readLocatedVreg s ra v

/-- Executing `loadGpr` always writes `readLocatedVreg s ra v` into `dst`
    and leaves all other registers, memory, and flags unchanged. -/
theorem exec_loadGpr_eq_writeReg (s : X64State) (ra : RegAllocPlan) (v dst : Nat) :
    execProg s (loadGpr ra v dst) = writeReg s dst (readLocatedVreg s ra v) := by
  unfold loadGpr readLocatedVreg
  by_cases hr : ra.vregReg v ≥ 0
  · simp only [hr, ↓reduceIte]
    by_cases hEq : (ra.vregReg v).toNat = dst
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte, execProg, writeReg]
      cases s with
      | mk regs mem fl fr =>
        simp only [X64State.mk.injEq, and_true]
        funext k
        by_cases hk : k = (ra.vregReg v).toNat
        · subst hk; simp
        · simp [hk]
    · have hBeq : ((ra.vregReg v).toNat == dst) = false := beq_false_of_ne hEq
      simp [hBeq, execProg, execOp]
  · simp [hr, execProg, execOp]

/-- **Main Theorem 1A (`clever_opt.zed` `load_gpr_imm` Rematerialization Soundness)**:
    For any elided `imm_only` `IR_CONST_I64` (`vreg_reg < 0 && vreg_spill < 0`),
    executing `loadGprImmClever fn ra v dst` yields the EXACT same machine state
    (all registers, memory, and flags) as executing `loadGpr raMat v dst` against
    any materialized register/spill allocation `raMat` holding `fn.imm v`. -/
theorem loadGprImmClever_remat_eq_materialized
    (s : X64State) (fn : IrFunc) (ra raMat : RegAllocPlan) (v dst : Nat)
    (hUnalloc : vregUnallocated ra v)
    (hConst : fn.ops v = .constI64)
    (hMat : readLocatedVreg s raMat v = fn.imm v) :
    execProg s (loadGprImmClever fn ra v dst) = execProg s (loadGpr raMat v dst) := by
  rw [exec_loadGpr_eq_writeReg, hMat]
  unfold loadGprImmClever
  have h1 : decide (ra.vregReg v < 0) = true := decide_eq_true hUnalloc.1
  have h2 : decide (ra.vregSpill v < 0) = true := decide_eq_true hUnalloc.2
  simp [h1, h2, hConst, execProg, execOp]

/-- **Main Theorem 1B (`if_convert.zed` `load_gpr_imm` Rematerialization Soundness)**:
    For any `IR_CONST_I64` with `vloc ra v < 0` (covering both elided `imm_only`
    `vreg_reg < 0 && vreg_spill < 0` AND spilled `vreg_reg < 0 && vreg_spill >= 0`),
    executing `loadGprImmIfConv fn ra v dst` yields the EXACT same machine state
    as executing `loadGpr raMat v dst` against any materialized allocation `raMat`
    holding `fn.imm v`. -/
theorem loadGprImmIfConv_remat_eq_materialized
    (s : X64State) (fn : IrFunc) (ra raMat : RegAllocPlan) (v dst : Nat)
    (hRegNeg : ra.vregReg v < 0)
    (hConst : fn.ops v = .constI64)
    (hMat : readLocatedVreg s raMat v = fn.imm v) :
    execProg s (loadGprImmIfConv fn ra v dst) = execProg s (loadGpr raMat v dst) := by
  rw [exec_loadGpr_eq_writeReg, hMat]
  have hVlocNeg : vloc ra v < 0 := by
    unfold vloc
    have hnr : ¬ (ra.vregReg v ≥ 0) := by omega
    simp only [hnr, ↓reduceIte]
    by_cases hs : ra.vregSpill v ≥ 0
    · simp only [hs, ↓reduceIte]; omega
    · simp only [hs, ↓reduceIte]; omega
  unfold loadGprImmIfConv
  have h1 : decide (vloc ra v < 0) = true := decide_eq_true hVlocNeg
  simp [h1, hConst, execProg, execOp]

/-- Helper: `loadGprImmClever` always equals `writeReg s dst (evalVreg s fn ra v)`. -/
theorem exec_loadGprImmClever_eq_writeReg
    (s : X64State) (fn : IrFunc) (ra : RegAllocPlan) (v dst : Nat) :
    execProg s (loadGprImmClever fn ra v dst) = writeReg s dst (evalVreg s fn ra v) := by
  unfold loadGprImmClever evalVreg
  by_cases h : (decide (ra.vregReg v < 0) && decide (ra.vregSpill v < 0) && (fn.ops v == .constI64)) = true
  · simp [h, execProg, execOp]
  · simp [h, exec_loadGpr_eq_writeReg]

/-- Helper: `loadGprImmIfConv` equals `writeReg s dst (evalVreg s fn ra v)` whenever
    spilled `IR_CONST_I64` vregs actually hold their constant in their spill slot. -/
theorem exec_loadGprImmIfConv_eq_writeReg
    (s : X64State) (fn : IrFunc) (ra : RegAllocPlan) (v dst : Nat)
    (hSpillConst : ra.vregReg v < 0 → ra.vregSpill v ≥ 0 → fn.ops v = .constI64 →
      readLocatedVreg s ra v = fn.imm v) :
    execProg s (loadGprImmIfConv fn ra v dst) = writeReg s dst (evalVreg s fn ra v) := by
  unfold loadGprImmIfConv evalVreg
  by_cases hReg : ra.vregReg v ≥ 0
  · have hv : ¬ (vloc ra v < 0) := by
      have hge := (vloc_nonneg_iff ra v).mpr hReg
      omega
    have h1 : decide (vloc ra v < 0) = false := decide_eq_false hv
    have h2 : decide (ra.vregReg v < 0) = false := decide_eq_false (by omega)
    simp [h1, h2, exec_loadGpr_eq_writeReg]
  · have hRegLt : ra.vregReg v < 0 := by omega
    have hvLt : vloc ra v < 0 := by
      unfold vloc
      simp only [hReg, ↓reduceIte]
      by_cases hs : ra.vregSpill v ≥ 0
      · simp only [hs, ↓reduceIte]; omega
      · simp only [hs, ↓reduceIte]; omega
    have h1 : decide (vloc ra v < 0) = true := decide_eq_true hvLt
    by_cases hOp : fn.ops v = .constI64
    · simp only [h1, hOp, beq_self_eq_true, Bool.and_self, ↓reduceIte, execProg, execOp]
      by_cases hSp : ra.vregSpill v < 0
      · have h2 : decide (ra.vregReg v < 0) = true := decide_eq_true hRegLt
        have h3 : decide (ra.vregSpill v < 0) = true := decide_eq_true hSp
        simp [h2, h3]
      · have hSpGe : ra.vregSpill v ≥ 0 := by omega
        have h3 : decide (ra.vregSpill v < 0) = false := decide_eq_false hSp
        simp [h3, hSpillConst hRegLt hSpGe hOp]
    · have hOpF : (fn.ops v == .constI64) = false := beq_false_of_ne hOp
      simp [hOpF, exec_loadGpr_eq_writeReg]

/-- **Main Theorem 1C (Frame & Register Isolation of `load_gpr_imm`)**:
    Both `loadGprImmClever` and `loadGprImmIfConv` modify ONLY `dst`, preserving
    every other register `r ≠ dst`, the entire memory (including saved `rbp`), and `RFLAGS`. -/
theorem loadGprImm_preserves_other_regs_mem_flags
    (s : X64State) (fn : IrFunc) (ra : RegAllocPlan) (v dst : Nat)
    (hSpillConst : ra.vregReg v < 0 → ra.vregSpill v ≥ 0 → fn.ops v = .constI64 →
      readLocatedVreg s ra v = fn.imm v) :
    let sC := execProg s (loadGprImmClever fn ra v dst)
    let sI := execProg s (loadGprImmIfConv fn ra v dst)
    sC = sI ∧
    (∀ r, r ≠ dst → sC.regs r = s.regs r) ∧
    sC.mem = s.mem ∧
    sC.flagsLhs = s.flagsLhs ∧
    sC.flagsRhs = s.flagsRhs := by
  simp only []
  rw [exec_loadGprImmClever_eq_writeReg, exec_loadGprImmIfConv_eq_writeReg s fn ra v dst hSpillConst]
  refine ⟨rfl, ?_, rfl, rfl, rfl⟩
  intro r hr
  exact writeReg_other s dst r _ hr

/-! ============================================================================
    Part 2: `arm_ops_located` Frame-Preservation & Branchless `cmovcc` Soundness
    ============================================================================ -/

/-- Exact model of `if_convert.zed:arm_ops_located` for pure arm slice `[st .. st + ln)`. -/
def armOpsLocated (fn : IrFunc) (ra : RegAllocPlan) (st ln : Nat) : Prop :=
  ∀ k, k < ln →
    let i := st + k
    vloc ra i ≥ 0 ∧
    match fn.ops i with
    | .constI64 => True
    | .alu _ => vloc ra (fn.a0 i) ≥ 0 ∧ vloc ra (fn.a1 i) ≥ 0
    | .other => False

/-- Lowering of a single pure arm instruction (`const_i64` or pure binary ALU). -/
def lowerPureArmOp (fn : IrFunc) (ra : RegAllocPlan) (idx : Nat) : List X64Op :=
  match fn.ops idx with
  | .constI64 => [.movImm regRax (fn.imm idx)] ++ storeGpr ra idx regRax
  | .alu op =>
      loadGpr ra (fn.a0 idx) regRax ++
      loadGpr ra (fn.a1 idx) regRdx ++
      [.aluBin op regRax regRdx] ++
      storeGpr ra idx regRax
  | .other => []

/-- Lowering of pure arm slice `[st .. st + ln)` (`if_convert.zed:lower_pure_arm_slice`
    and `clever_opt.zed:lower_pure_arm`). -/
def lowerPureArmSlice (fn : IrFunc) (ra : RegAllocPlan) (st : Nat) : Nat → List X64Op
  | 0 => []
  | ln + 1 => lowerPureArmSlice fn ra st ln ++ lowerPureArmOp fn ra (st + ln)

/-- Executing `storeGpr` when `ra.vregReg v ≥ 0` only updates that register and never touches memory. -/
theorem exec_storeGpr_reg (s : X64State) (ra : RegAllocPlan) (v src : Nat)
    (hr : ra.vregReg v ≥ 0) :
    execProg s (storeGpr ra v src) = writeReg s (ra.vregReg v).toNat (s.regs src) := by
  unfold storeGpr
  simp only [hr, ↓reduceIte]
  by_cases hEq : (ra.vregReg v).toNat = src
  · subst hEq
    simp only [beq_self_eq_true, ↓reduceIte, execProg, writeReg]
    cases s with
    | mk regs mem fl fr =>
      simp only [X64State.mk.injEq, and_true]
      funext k
      by_cases hk : k = (ra.vregReg v).toNat
      · subst hk; simp
      · simp [hk]
  · have hBeq : ((ra.vregReg v).toNat == src) = false := beq_false_of_ne hEq
    simp [hBeq, execProg, execOp]

/-- `storeGpr` never modifies `RFLAGS`. -/
theorem exec_storeGpr_flags (s : X64State) (ra : RegAllocPlan) (v src : Nat) :
    (execProg s (storeGpr ra v src)).flagsLhs = s.flagsLhs ∧
    (execProg s (storeGpr ra v src)).flagsRhs = s.flagsRhs := by
  by_cases hr : ra.vregReg v ≥ 0
  · rw [exec_storeGpr_reg s ra v src hr]; exact ⟨rfl, rfl⟩
  · unfold storeGpr
    simp [hr, execProg, execOp]

/-- **Main Theorem 2A (`storeGpr` Frame-Preservation for Located Vregs)**:
    Whenever `v` is located (`vreg_reg >= 0` or `vreg_spill >= 0`) and not assigned to `rbp`,
    `storeGpr ra v src` preserves `regs regRbp`, saved `rbp` at `mem (s.regs regRbp + 0)`,
    and all callee-saved register save slots `mem (s.regs regRbp + (-8 * (k + 1)))`. -/
theorem storeGpr_located_preserves_saved_rbp
    (s : X64State) (ra : RegAllocPlan) (v src : Nat)
    (hLoc : vregLocated ra v)
    (hNotRbp : ra.vregReg v ≠ (regRbp : Int)) :
    let s' := execProg s (storeGpr ra v src)
    s'.regs regRbp = s.regs regRbp ∧
    s'.mem (s.regs regRbp + 0) = s.mem (s.regs regRbp + 0) ∧
    (∀ k : Nat, k < ra.calleeCount →
      s'.mem (s.regs regRbp + (-8 * ((k : Int) + 1))) =
      s.mem (s.regs regRbp + (-8 * ((k : Int) + 1)))) := by
  simp only []
  rcases hLoc with hr | hsp
  · rw [exec_storeGpr_reg s ra v src hr]
    have hNe : regRbp ≠ (ra.vregReg v).toNat := by omega
    refine ⟨writeReg_other s _ regRbp _ hNe, rfl, fun _ _ => rfl⟩
  · by_cases hr : ra.vregReg v ≥ 0
    · rw [exec_storeGpr_reg s ra v src hr]
      have hNe : regRbp ≠ (ra.vregReg v).toNat := by omega
      refine ⟨writeReg_other s _ regRbp _ hNe, rfl, fun _ _ => rfl⟩
    · unfold storeGpr
      simp only [hr, ↓reduceIte, execProg, execOp]
      have hDisp := spillDisp_nonneg_slot_lt_frame ra (ra.vregSpill v) hsp
      refine ⟨rfl, ?_, ?_⟩
      · exact writeMem_other s _ _ _ (by omega)
      · intro k hk
        have hNe := hDisp.2.2 k hk
        exact writeMem_other s _ _ _ (by omega)

/-- Helper: one `lowerPureArmOp` step under `armOpsLocated` preserves `mem` and `rbp`. -/
theorem lowerPureArmOp_preserves_mem_and_rbp
    (s : X64State) (fn : IrFunc) (ra : RegAllocPlan) (idx : Nat)
    (hLoc : vloc ra idx ≥ 0)
    (hNotRbp : ra.vregReg idx ≠ (regRbp : Int)) :
    let s' := execProg s (lowerPureArmOp fn ra idx)
    s'.mem = s.mem ∧ s'.regs regRbp = s.regs regRbp := by
  have hr : ra.vregReg idx ≥ 0 := (vloc_nonneg_iff ra idx).mp hLoc
  have hNeRbp : regRbp ≠ (ra.vregReg idx).toNat := by omega
  have hNe5 : 5 ≠ (ra.vregReg idx).toNat := hNeRbp
  unfold lowerPureArmOp
  cases hOp : fn.ops idx with
  | constI64 =>
    simp only [execProg_append, execProg, execOp]
    rw [exec_storeGpr_reg _ ra idx regRax hr]
    exact ⟨rfl, by simp [writeReg, regRbp, regRax, hNe5]⟩
  | alu op =>
    simp only [execProg_append, exec_loadGpr_eq_writeReg, execProg, execOp]
    rw [exec_storeGpr_reg _ ra idx regRax hr]
    exact ⟨rfl, by simp [writeReg, regRbp, regRax, regRdx, hNe5]⟩
  | other =>
    exact ⟨rfl, rfl⟩

/-- **Main Theorem 2B (`arm_ops_located` Preserves Entire Stack Frame & Saved `rbp`)**:
    When `armOpsLocated fn ra st ln` holds and no arm instruction targets `rbp`,
    `lowerPureArmSlice` emits zero stack writes, leaving `mem` (including saved `rbp`
    at `[rbp + 0]` and every callee-saved/spill slot) and `regs regRbp` identically preserved. -/
theorem armOpsLocated_preserves_mem_and_rbp
    (s : X64State) (fn : IrFunc) (ra : RegAllocPlan) (st ln : Nat)
    (hLoc : armOpsLocated fn ra st ln)
    (hNotRbp : ∀ k, k < ln → ra.vregReg (st + k) ≠ (regRbp : Int)) :
    let s' := execProg s (lowerPureArmSlice fn ra st ln)
    s'.mem = s.mem ∧ s'.regs regRbp = s.regs regRbp := by
  induction ln with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hLocInit : armOpsLocated fn ra st n := fun k hk => hLoc k (Nat.lt_succ_of_lt hk)
    have hNotRbpInit : ∀ k, k < n → ra.vregReg (st + k) ≠ (regRbp : Int) :=
      fun k hk => hNotRbp k (Nat.lt_succ_of_lt hk)
    have hPrev := ih hLocInit hNotRbpInit
    have hLast := lowerPureArmOp_preserves_mem_and_rbp
      (execProg s (lowerPureArmSlice fn ra st n)) fn ra (st + n)
      (hLoc n (Nat.lt_succ_self n)).1 (hNotRbp n (Nat.lt_succ_self n))
    simp only [lowerPureArmSlice, execProg_append]
    exact ⟨hLast.1.trans hPrev.1, hLast.2.trans hPrev.2⟩

/-- Helper: executing `storeGpr` on `v` writes `s.regs src` into `v`'s allocated location. -/
theorem readLocatedVreg_after_storeGpr
    (s : X64State) (ra : RegAllocPlan) (v src : Nat) :
    readLocatedVreg (execProg s (storeGpr ra v src)) ra v = s.regs src := by
  unfold readLocatedVreg
  by_cases hr : ra.vregReg v ≥ 0
  · rw [exec_storeGpr_reg s ra v src hr]
    simp [hr]
  · unfold storeGpr
    simp [hr, execProg, execOp]

/-- Disjoint physical/spill locations for two distinct located vregs `u` and `w`. -/
def vregsDisjoint (ra : RegAllocPlan) (u w : Nat) : Prop :=
  (ra.vregReg u ≥ 0 ∧ ra.vregReg w ≥ 0 ∧ (ra.vregReg u).toNat ≠ (ra.vregReg w).toNat) ∨
  (ra.vregReg u ≥ 0 ∧ ra.vregReg w < 0) ∨
  (ra.vregReg u < 0 ∧ ra.vregReg w ≥ 0) ∨
  (ra.vregReg u < 0 ∧ ra.vregReg w < 0 ∧ ra.vregSpill u ≠ ra.vregSpill w)

/-- Storing to `w` does not disturb `readLocatedVreg` of a disjoint vreg `u`. -/
theorem readLocatedVreg_after_storeGpr_disjoint
    (s : X64State) (ra : RegAllocPlan) (u w src : Nat)
    (hDisj : vregsDisjoint ra u w)
    (hNotRbpW : ra.vregReg w ≠ (regRbp : Int)) :
    readLocatedVreg (execProg s (storeGpr ra w src)) ra u = readLocatedVreg s ra u := by
  rcases hDisj with ⟨hru, hrw, hne⟩ | ⟨hru, hrw⟩ | ⟨hru, hrw⟩ | ⟨hru, hrw, hsp⟩
  · rw [exec_storeGpr_reg s ra w src hrw]
    unfold readLocatedVreg
    simp [hru, writeReg_other s _ _ _ hne]
  · unfold storeGpr readLocatedVreg
    have hnrw : ¬ (ra.vregReg w ≥ 0) := by omega
    simp [hru, hnrw, execProg, execOp]
  · rw [exec_storeGpr_reg s ra w src hrw]
    unfold readLocatedVreg
    have hnru : ¬ (ra.vregReg u ≥ 0) := by omega
    have hNeRbp : regRbp ≠ (ra.vregReg w).toNat := by omega
    simp [hnru, writeReg_other s _ regRbp _ hNeRbp]
  · unfold storeGpr readLocatedVreg
    have hnru : ¬ (ra.vregReg u ≥ 0) := by omega
    have hnrw : ¬ (ra.vregReg w ≥ 0) := by omega
    simp only [hnru, hnrw, ↓reduceIte, execProg, execOp, writeMem_regs]
    have hDispNe : spillDisp ra (ra.vregSpill u) ≠ spillDisp ra (ra.vregSpill w) := by
      unfold spillDisp; omega
    exact writeMem_other s _ _ _ (by omega)

/-- Scratch registers reserved by `if_convert.zed` & `clever_opt.zed` (`rax`, `rcx`, `rdx`, `r10`, `r11`). -/
def isScratchReg (r : Nat) : Prop :=
  r = regRax ∨ r = regRcx ∨ r = regRdx ∨ r = regR10 ∨ r = regR11

/-- Predicate: a located vreg `v` does not alias any scratch register or `rbp`. -/
def vregNotScratchOrRbp (ra : RegAllocPlan) (v : Nat) : Prop :=
  (ra.vregReg v ≥ 0 → ¬ isScratchReg (ra.vregReg v).toNat ∧ (ra.vregReg v).toNat ≠ regRbp)

theorem readLocatedVreg_writeReg_scratch
    (s : X64State) (ra : RegAllocPlan) (v r : Nat) (val : Int)
    (hScratch : isScratchReg r)
    (hNoAlias : vregNotScratchOrRbp ra v) :
    readLocatedVreg (writeReg s r val) ra v = readLocatedVreg s ra v := by
  unfold readLocatedVreg
  by_cases hr : ra.vregReg v ≥ 0
  · simp only [hr, ↓reduceIte]
    have hNe : (ra.vregReg v).toNat ≠ r := by
      intro hEq
      exact (hNoAlias hr).1 (hEq ▸ hScratch)
    exact writeReg_other s r _ val hNe
  · simp only [hr, ↓reduceIte, writeReg_mem]
    have hNeRbp : regRbp ≠ r := by
      rcases hScratch with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [writeReg_other s r regRbp val hNeRbp]

theorem evalVreg_writeReg_scratch
    (s : X64State) (fn : IrFunc) (ra : RegAllocPlan) (v r : Nat) (val : Int)
    (hScratch : isScratchReg r)
    (hNoAlias : vregNotScratchOrRbp ra v) :
    evalVreg (writeReg s r val) fn ra v = evalVreg s fn ra v := by
  unfold evalVreg
  by_cases h : (decide (ra.vregReg v < 0) && decide (ra.vregSpill v < 0) &&
                (fn.ops v == .constI64)) = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact readLocatedVreg_writeReg_scratch s ra v r val hScratch hNoAlias

/-- Direct-const 1-target `cmovcc` lowering (`if_convert.zed:460`):
    rematerializes `cmp_lhs`/`cmp_rhs` via `loadGprImmIfConv` into `r10`/`r11`,
    loads `elseVal` into `rax`, `thenVal` into `rdx`, emits `cmp r10, r11; cmovcc rax, rdx`,
    and stores `rax` into `dstX`. -/
def lowerDirectConstCmov
    (fn : IrFunc) (ra : RegAllocPlan) (cc : CondCode)
    (cmpLhs cmpRhs : Nat) (thenVal elseVal : Int) (dstX : Nat) : List X64Op :=
  loadGprImmIfConv fn ra cmpLhs regR10 ++
  loadGprImmIfConv fn ra cmpRhs regR11 ++
  [.movImm regRax elseVal,
   .movImm regRdx thenVal,
   .cmpRR regR10 regR11,
   .cmovCC cc regRax regRdx] ++
  storeGpr ra dstX regRax

/-- **Main Theorem 2C (Direct-Const Branchless `cmovcc` Diamond & Frame Soundness)**:
    Even when `cmp_lhs` and/or `cmp_rhs` are elided `imm_only` `IR_CONST_I64` (`reg = -1, spill = -1`),
    `lowerDirectConstCmov` produces the EXACT CFG diamond result in `dstX` AND preserves
    `regs regRbp`, saved `rbp` at `[rbp + 0]`, and all callee-saved frame slots. -/
theorem direct_const_cmov_diamond_sound
    (s : X64State) (fn : IrFunc) (ra : RegAllocPlan) (cc : CondCode)
    (cmpLhs cmpRhs dstX : Nat) (thenVal elseVal : Int)
    (hLhsSpill : ra.vregReg cmpLhs < 0 → ra.vregSpill cmpLhs ≥ 0 → fn.ops cmpLhs = .constI64 →
      readLocatedVreg s ra cmpLhs = fn.imm cmpLhs)
    (hRhsSpill : ra.vregReg cmpRhs < 0 → ra.vregSpill cmpRhs ≥ 0 → fn.ops cmpRhs = .constI64 →
      readLocatedVreg s ra cmpRhs = fn.imm cmpRhs)
    (hRhsNotScratch : vregNotScratchOrRbp ra cmpRhs)
    (hDstLoc : vregLocated ra dstX)
    (hDstNotRbp : ra.vregReg dstX ≠ (regRbp : Int)) :
    let s' := execProg s (lowerDirectConstCmov fn ra cc cmpLhs cmpRhs thenVal elseVal dstX)
    let cond := evalCC cc (evalVreg s fn ra cmpLhs) (evalVreg s fn ra cmpRhs)
    readLocatedVreg s' ra dstX = (if cond then thenVal else elseVal) ∧
    s'.regs regRbp = s.regs regRbp ∧
    s'.mem (s.regs regRbp + 0) = s.mem (s.regs regRbp + 0) ∧
    (∀ k : Nat, k < ra.calleeCount →
      s'.mem (s.regs regRbp + (-8 * ((k : Int) + 1))) =
      s.mem (s.regs regRbp + (-8 * ((k : Int) + 1)))) := by
  simp only [lowerDirectConstCmov, execProg_append]
  let s1 := execProg s (loadGprImmIfConv fn ra cmpLhs regR10)
  have hs1 : s1 = writeReg s regR10 (evalVreg s fn ra cmpLhs) :=
    exec_loadGprImmIfConv_eq_writeReg s fn ra cmpLhs regR10 hLhsSpill
  have hRhsEval1 : evalVreg s1 fn ra cmpRhs = evalVreg s fn ra cmpRhs := by
    rw [hs1]
    exact evalVreg_writeReg_scratch s fn ra cmpRhs regR10 _
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hRhsNotScratch
  have hRhsSpill1 : ra.vregReg cmpRhs < 0 → ra.vregSpill cmpRhs ≥ 0 → fn.ops cmpRhs = .constI64 →
      readLocatedVreg s1 ra cmpRhs = fn.imm cmpRhs := by
    intro h1 h2 h3
    rw [hs1, readLocatedVreg_writeReg_scratch s ra cmpRhs regR10 _
        (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hRhsNotScratch]
    exact hRhsSpill h1 h2 h3
  let s2 := execProg s1 (loadGprImmIfConv fn ra cmpRhs regR11)
  have hs2 : s2 = writeReg s1 regR11 (evalVreg s fn ra cmpRhs) := by
    dsimp only [s2]
    rw [exec_loadGprImmIfConv_eq_writeReg s1 fn ra cmpRhs regR11 hRhsSpill1, hRhsEval1]
  let sMid := execProg s2 [.movImm regRax elseVal, .movImm regRdx thenVal,
                           .cmpRR regR10 regR11, .cmovCC cc regRax regRdx]
  have hR10_s2 : s2.regs regR10 = evalVreg s fn ra cmpLhs := by
    rw [hs2, writeReg_other s1 regR11 regR10 _ (by decide), hs1, writeReg_same]
  have hR11_s2 : s2.regs regR11 = evalVreg s fn ra cmpRhs := by
    rw [hs2, writeReg_same]
  have hMidRax : sMid.regs regRax =
      if evalCC cc (evalVreg s fn ra cmpLhs) (evalVreg s fn ra cmpRhs) then thenVal else elseVal := by
    change (execProg s2 [.movImm regRax elseVal, .movImm regRdx thenVal,
                         .cmpRR regR10 regR11, .cmovCC cc regRax regRdx]).regs regRax = _
    simp only [execProg, execOp, writeReg_other _ _ _ _ (show regR10 ≠ regRdx by decide),
               writeReg_other _ _ _ _ (show regR10 ≠ regRax by decide),
               writeReg_other _ _ _ _ (show regR11 ≠ regRdx by decide),
               writeReg_other _ _ _ _ (show regR11 ≠ regRax by decide),
               hR10_s2, hR11_s2]
    by_cases hc : evalCC cc (evalVreg s fn ra cmpLhs) (evalVreg s fn ra cmpRhs) = true
    · simp [hc, writeReg, regRax, regRdx]
    · simp [hc, writeReg, regRax, regRdx]
  have hMidMem : sMid.mem = s.mem := by
    change (execProg s2 [.movImm regRax elseVal, .movImm regRdx thenVal,
                         .cmpRR regR10 regR11, .cmovCC cc regRax regRdx]).mem = s.mem
    simp only [execProg, execOp, writeReg_other _ _ _ _ (show regR10 ≠ regRdx by decide),
               writeReg_other _ _ _ _ (show regR10 ≠ regRax by decide),
               writeReg_other _ _ _ _ (show regR11 ≠ regRdx by decide),
               writeReg_other _ _ _ _ (show regR11 ≠ regRax by decide),
               hR10_s2, hR11_s2]
    by_cases hc : evalCC cc (evalVreg s fn ra cmpLhs) (evalVreg s fn ra cmpRhs) = true <;>
      simp [hc, hs2, hs1, writeReg]
  have hMidRbp : sMid.regs regRbp = s.regs regRbp := by
    change (execProg s2 [.movImm regRax elseVal, .movImm regRdx thenVal,
                         .cmpRR regR10 regR11, .cmovCC cc regRax regRdx]).regs regRbp = s.regs regRbp
    simp only [execProg, execOp, writeReg_other _ _ _ _ (show regR10 ≠ regRdx by decide),
               writeReg_other _ _ _ _ (show regR10 ≠ regRax by decide),
               writeReg_other _ _ _ _ (show regR11 ≠ regRdx by decide),
               writeReg_other _ _ _ _ (show regR11 ≠ regRax by decide),
               hR10_s2, hR11_s2]
    by_cases hc : evalCC cc (evalVreg s fn ra cmpLhs) (evalVreg s fn ra cmpRhs) = true <;>
      simp [hc, hs2, hs1, writeReg, regRbp, regRax, regRdx, regR10, regR11]
  have hStoreFrame := storeGpr_located_preserves_saved_rbp sMid ra dstX regRax hDstLoc hDstNotRbp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [readLocatedVreg_after_storeGpr sMid ra dstX regRax, hMidRax]
  · rw [hStoreFrame.1, hMidRbp]
  · rw [← hMidRbp, hStoreFrame.2.1, hMidMem, hMidRbp]
  · intro k hk
    rw [← hMidRbp, hStoreFrame.2.2 k hk, hMidMem, hMidRbp]

/-- General 1-target branchless `cmovcc` lowering (`if_convert.zed:479` & `clever_opt.zed:107`):
    lowers both pure arms before `cmp`, loads `cmp_lhs`/`cmp_rhs` via `loadGprImmClever`,
    loads `elseX`/`thenX` into `rax`/`rdx`, emits `cmovcc`, and stores `dstX`. -/
def lowerGeneralCmov1
    (fn : IrFunc) (ra : RegAllocPlan) (cc : CondCode)
    (thenSt thenLn elseSt elseLn : Nat)
    (cmpLhs cmpRhs thenX elseX dstX : Nat) : List X64Op :=
  lowerPureArmSlice fn ra thenSt thenLn ++
  lowerPureArmSlice fn ra elseSt elseLn ++
  loadGprImmClever fn ra cmpLhs regR10 ++
  loadGprImmClever fn ra cmpRhs regR11 ++
  [.cmpRR regR10 regR11] ++
  loadGpr ra elseX regRax ++
  loadGpr ra thenX regRdx ++
  [.cmovCC cc regRax regRdx] ++
  storeGpr ra dstX regRax

/-- General 2-target branchless `cmovcc` lowering (`clever_opt.zed:121` using `cmovcc` + `inv_cc`):
    lowers both pure arms before `cmp`, rematerializes `cmp_lhs`/`cmp_rhs` via `loadGprImmClever`,
    selects `dstX := if cond then thenX else dstX` via `cmovcc`, then selects
    `dstY := if !cond then elseY else dstY` via `cmov (invertCC cc)`. -/
def lowerGeneralCmov2
    (fn : IrFunc) (ra : RegAllocPlan) (cc : CondCode)
    (thenSt thenLn elseSt elseLn : Nat)
    (cmpLhs cmpRhs thenX elseY dstX dstY : Nat) : List X64Op :=
  lowerPureArmSlice fn ra thenSt thenLn ++
  lowerPureArmSlice fn ra elseSt elseLn ++
  loadGpr ra dstX regRax ++
  loadGpr ra thenX regRdx ++
  loadGprImmClever fn ra cmpLhs regR10 ++
  loadGprImmClever fn ra cmpRhs regR11 ++
  [.cmpRR regR10 regR11,
   .cmovCC cc regRax regRdx] ++
  storeGpr ra dstX regRax ++
  loadGpr ra dstY regRax ++
  loadGpr ra elseY regRdx ++
  [.cmovCC (invertCC cc) regRax regRdx] ++
  storeGpr ra dstY regRax

/-- **Main Theorem 2D (General 1-Target `cmovcc` Diamond & Frame Soundness)**:
    Under `armOpsLocated` for both pure arms and RA non-clobbering (so hoisted arm slices
    do not clobber `cmp_lhs`/`cmp_rhs`), `lowerGeneralCmov1` matches exact CFG diamond
    semantics on `dstX` AND preserves `regs regRbp`, saved `rbp` at `[rbp + 0]`, and all
    callee-saved frame slots. -/
theorem general_cmov_1target_diamond_sound
    (s : X64State) (fn : IrFunc) (ra : RegAllocPlan) (cc : CondCode)
    (thenSt thenLn elseSt elseLn cmpLhs cmpRhs thenX elseX dstX : Nat)
    (hThenLoc : armOpsLocated fn ra thenSt thenLn)
    (hElseLoc : armOpsLocated fn ra elseSt elseLn)
    (hThenNotRbp : ∀ k, k < thenLn → ra.vregReg (thenSt + k) ≠ (regRbp : Int))
    (hElseNotRbp : ∀ k, k < elseLn → ra.vregReg (elseSt + k) ≠ (regRbp : Int))
    (hRhsNotScratch : vregNotScratchOrRbp ra cmpRhs)
    (hElseXNotScratch : vregNotScratchOrRbp ra elseX)
    (hThenXNotScratch : vregNotScratchOrRbp ra thenX)
    (hDstLoc : vregLocated ra dstX)
    (hDstNotRbp : ra.vregReg dstX ≠ (regRbp : Int))
    (sArms : X64State)
    (hsArms : sArms = execProg (execProg s (lowerPureArmSlice fn ra thenSt thenLn))
                               (lowerPureArmSlice fn ra elseSt elseLn))
    (hCmpLhsPreserved : evalVreg sArms fn ra cmpLhs = evalVreg s fn ra cmpLhs)
    (hCmpRhsPreserved : evalVreg sArms fn ra cmpRhs = evalVreg s fn ra cmpRhs) :
    let s' := execProg s (lowerGeneralCmov1 fn ra cc thenSt thenLn elseSt elseLn
                                            cmpLhs cmpRhs thenX elseX dstX)
    let cond := evalCC cc (evalVreg s fn ra cmpLhs) (evalVreg s fn ra cmpRhs)
    readLocatedVreg s' ra dstX =
      (if cond then readLocatedVreg sArms ra thenX else readLocatedVreg sArms ra elseX) ∧
    s'.regs regRbp = s.regs regRbp ∧
    s'.mem (s.regs regRbp + 0) = s.mem (s.regs regRbp + 0) ∧
    (∀ k : Nat, k < ra.calleeCount →
      s'.mem (s.regs regRbp + (-8 * ((k : Int) + 1))) =
      s.mem (s.regs regRbp + (-8 * ((k : Int) + 1)))) := by
  have hArm1 := armOpsLocated_preserves_mem_and_rbp s fn ra thenSt thenLn hThenLoc hThenNotRbp
  have hArm2 := armOpsLocated_preserves_mem_and_rbp
    (execProg s (lowerPureArmSlice fn ra thenSt thenLn)) fn ra elseSt elseLn hElseLoc hElseNotRbp
  have hArmsMem : sArms.mem = s.mem := by rw [hsArms]; exact hArm2.1.trans hArm1.1
  have hArmsRbp : sArms.regs regRbp = s.regs regRbp := by rw [hsArms]; exact hArm2.2.trans hArm1.2
  simp only [lowerGeneralCmov1, execProg_append]
  rw [← hsArms]
  let s1 := execProg sArms (loadGprImmClever fn ra cmpLhs regR10)
  have hs1 : s1 = writeReg sArms regR10 (evalVreg s fn ra cmpLhs) := by
    dsimp only [s1]
    rw [exec_loadGprImmClever_eq_writeReg, hCmpLhsPreserved]
  have hRhsEval1 : evalVreg s1 fn ra cmpRhs = evalVreg s fn ra cmpRhs := by
    rw [hs1, ← hCmpRhsPreserved]
    exact evalVreg_writeReg_scratch sArms fn ra cmpRhs regR10 _
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hRhsNotScratch
  let s2 := execProg s1 (loadGprImmClever fn ra cmpRhs regR11)
  have hs2 : s2 = writeReg s1 regR11 (evalVreg s fn ra cmpRhs) := by
    dsimp only [s2]
    rw [exec_loadGprImmClever_eq_writeReg, hRhsEval1]
  let s3 := execProg s2 [.cmpRR regR10 regR11]
  have hs3_flagsLhs : s3.flagsLhs = evalVreg s fn ra cmpLhs := by
    change (execOp s2 (.cmpRR regR10 regR11)).flagsLhs = _
    simp only [execOp]
    rw [hs2, writeReg_other s1 regR11 regR10 _ (by decide), hs1, writeReg_same]
  have hs3_flagsRhs : s3.flagsRhs = evalVreg s fn ra cmpRhs := by
    change (execOp s2 (.cmpRR regR10 regR11)).flagsRhs = _
    simp only [execOp]
    rw [hs2, writeReg_same]
  have hs3_elseX : readLocatedVreg s3 ra elseX = readLocatedVreg sArms ra elseX := by
    change readLocatedVreg { s2 with flagsLhs := s2.regs regR10, flagsRhs := s2.regs regR11 } ra elseX = _
    have hCmpSame : readLocatedVreg { s2 with flagsLhs := s2.regs regR10, flagsRhs := s2.regs regR11 } ra elseX =
        readLocatedVreg s2 ra elseX := by unfold readLocatedVreg; rfl
    rw [hCmpSame, hs2,
        readLocatedVreg_writeReg_scratch s1 ra elseX regR11 _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hElseXNotScratch,
        hs1,
        readLocatedVreg_writeReg_scratch sArms ra elseX regR10 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hElseXNotScratch]
  have hs3_thenX : readLocatedVreg s3 ra thenX = readLocatedVreg sArms ra thenX := by
    change readLocatedVreg { s2 with flagsLhs := s2.regs regR10, flagsRhs := s2.regs regR11 } ra thenX = _
    have hCmpSame : readLocatedVreg { s2 with flagsLhs := s2.regs regR10, flagsRhs := s2.regs regR11 } ra thenX =
        readLocatedVreg s2 ra thenX := by unfold readLocatedVreg; rfl
    rw [hCmpSame, hs2,
        readLocatedVreg_writeReg_scratch s1 ra thenX regR11 _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hThenXNotScratch,
        hs1,
        readLocatedVreg_writeReg_scratch sArms ra thenX regR10 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hThenXNotScratch]
  let s4 := execProg s3 (loadGpr ra elseX regRax)
  have hs4 : s4 = writeReg s3 regRax (readLocatedVreg sArms ra elseX) := by
    dsimp only [s4]
    rw [exec_loadGpr_eq_writeReg, hs3_elseX]
  let s5 := execProg s4 (loadGpr ra thenX regRdx)
  have hs5 : s5 = writeReg s4 regRdx (readLocatedVreg sArms ra thenX) := by
    dsimp only [s5]
    rw [exec_loadGpr_eq_writeReg, hs4,
        readLocatedVreg_writeReg_scratch s3 ra thenX regRax _ (Or.inl rfl) hThenXNotScratch,
        hs3_thenX]
  let s6 := execProg s5 [.cmovCC cc regRax regRdx]
  have hs6_rax : s6.regs regRax =
      if evalCC cc (evalVreg s fn ra cmpLhs) (evalVreg s fn ra cmpRhs)
      then readLocatedVreg sArms ra thenX else readLocatedVreg sArms ra elseX := by
    change (execOp s5 (.cmovCC cc regRax regRdx)).regs regRax = _
    simp only [execOp]
    have hfl : s5.flagsLhs = evalVreg s fn ra cmpLhs := by
      rw [hs5, writeReg_flagsLhs, hs4, writeReg_flagsLhs, hs3_flagsLhs]
    have hfr : s5.flagsRhs = evalVreg s fn ra cmpRhs := by
      rw [hs5, writeReg_flagsRhs, hs4, writeReg_flagsRhs, hs3_flagsRhs]
    rw [hfl, hfr]
    by_cases hc : evalCC cc (evalVreg s fn ra cmpLhs) (evalVreg s fn ra cmpRhs) = true
    · simp only [hc, ↓reduceIte, writeReg_same, hs5]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rw [hs5, writeReg_other s4 regRdx regRax _ (by decide), hs4, writeReg_same]
  have hs6_mem : s6.mem = s.mem := by
    change (execOp s5 (.cmovCC cc regRax regRdx)).mem = s.mem
    have hMem5 : s5.mem = s.mem := by
      rw [hs5, writeReg_mem, hs4, writeReg_mem]
      change s2.mem = s.mem
      rw [hs2, writeReg_mem, hs1, writeReg_mem, hArmsMem]
    simp only [execOp]
    by_cases hc : evalCC cc s5.flagsLhs s5.flagsRhs = true <;> simp [hc, hMem5]
  have hs6_rbp : s6.regs regRbp = s.regs regRbp := by
    change (execOp s5 (.cmovCC cc regRax regRdx)).regs regRbp = s.regs regRbp
    have hRbp5 : s5.regs regRbp = s.regs regRbp := by
      rw [hs5, writeReg_other s4 regRdx regRbp _ (by decide),
          hs4, writeReg_other s3 regRax regRbp _ (by decide)]
      change s2.regs regRbp = s.regs regRbp
      rw [hs2, writeReg_other s1 regR11 regRbp _ (by decide),
          hs1, writeReg_other sArms regR10 regRbp _ (by decide), hArmsRbp]
    simp only [execOp]
    by_cases hc : evalCC cc s5.flagsLhs s5.flagsRhs = true
    · simp [hc, writeReg_other s5 regRax regRbp _ (by decide), hRbp5]
    · simp [hc, hRbp5]
  have hStoreFrame := storeGpr_located_preserves_saved_rbp s6 ra dstX regRax hDstLoc hDstNotRbp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [readLocatedVreg_after_storeGpr s6 ra dstX regRax, hs6_rax]
  · rw [hStoreFrame.1, hs6_rbp]
  · rw [← hs6_rbp, hStoreFrame.2.1, hs6_mem, hs6_rbp]
  · intro k hk
    rw [← hs6_rbp, hStoreFrame.2.2 k hk, hs6_mem, hs6_rbp]

/-- **Main Theorem 2E (General 2-Target `cmovcc` + `inv_cc` Diamond & Frame Soundness)**:
    Under `armOpsLocated`, disjoint `dstX`/`dstY` (and `dstX` disjoint from `elseY`),
    and RA non-clobbering, `lowerGeneralCmov2` (`clever_opt.zed:121`) computes the exact
    CFG diamond results for BOTH `dstX` and `dstY` AND preserves `regs regRbp`, saved `rbp`
    at `[rbp + 0]`, and all callee-saved frame slots. -/
theorem general_cmov_2target_diamond_sound
    (s : X64State) (fn : IrFunc) (ra : RegAllocPlan) (cc : CondCode)
    (thenSt thenLn elseSt elseLn cmpLhs cmpRhs thenX elseY dstX dstY : Nat)
    (hThenLoc : armOpsLocated fn ra thenSt thenLn)
    (hElseLoc : armOpsLocated fn ra elseSt elseLn)
    (hThenNotRbp : ∀ k, k < thenLn → ra.vregReg (thenSt + k) ≠ (regRbp : Int))
    (hElseNotRbp : ∀ k, k < elseLn → ra.vregReg (elseSt + k) ≠ (regRbp : Int))
    (hLhsNotScratch : vregNotScratchOrRbp ra cmpLhs)
    (hRhsNotScratch : vregNotScratchOrRbp ra cmpRhs)
    (hThenXNotScratch : vregNotScratchOrRbp ra thenX)
    (hElseYNotScratch : vregNotScratchOrRbp ra elseY)
    (hDstXNotScratch : vregNotScratchOrRbp ra dstX)
    (hDstYNotScratch : vregNotScratchOrRbp ra dstY)
    (hDstXLoc : vregLocated ra dstX)
    (hDstYLoc : vregLocated ra dstY)
    (hDstXNotRbp : ra.vregReg dstX ≠ (regRbp : Int))
    (hDstYNotRbp : ra.vregReg dstY ≠ (regRbp : Int))
    (hDstXYDisj : vregsDisjoint ra dstX dstY)
    (hDstYXDisj : vregsDisjoint ra dstY dstX)
    (hElseYDstXDisj : vregsDisjoint ra elseY dstX)
    (sArms : X64State)
    (hsArms : sArms = execProg (execProg s (lowerPureArmSlice fn ra thenSt thenLn))
                               (lowerPureArmSlice fn ra elseSt elseLn))
    (hCmpLhsPreserved : evalVreg sArms fn ra cmpLhs = evalVreg s fn ra cmpLhs)
    (hCmpRhsPreserved : evalVreg sArms fn ra cmpRhs = evalVreg s fn ra cmpRhs) :
    let s' := execProg s (lowerGeneralCmov2 fn ra cc thenSt thenLn elseSt elseLn
                                            cmpLhs cmpRhs thenX elseY dstX dstY)
    let cond := evalCC cc (evalVreg s fn ra cmpLhs) (evalVreg s fn ra cmpRhs)
    readLocatedVreg s' ra dstX =
      (if cond then readLocatedVreg sArms ra thenX else readLocatedVreg sArms ra dstX) ∧
    readLocatedVreg s' ra dstY =
      (if cond then readLocatedVreg sArms ra dstY else readLocatedVreg sArms ra elseY) ∧
    s'.regs regRbp = s.regs regRbp ∧
    s'.mem (s.regs regRbp + 0) = s.mem (s.regs regRbp + 0) ∧
    (∀ k : Nat, k < ra.calleeCount →
      s'.mem (s.regs regRbp + (-8 * ((k : Int) + 1))) =
      s.mem (s.regs regRbp + (-8 * ((k : Int) + 1)))) := by
  have hArm1 := armOpsLocated_preserves_mem_and_rbp s fn ra thenSt thenLn hThenLoc hThenNotRbp
  have hArm2 := armOpsLocated_preserves_mem_and_rbp
    (execProg s (lowerPureArmSlice fn ra thenSt thenLn)) fn ra elseSt elseLn hElseLoc hElseNotRbp
  have hArmsMem : sArms.mem = s.mem := by rw [hsArms]; exact hArm2.1.trans hArm1.1
  have hArmsRbp : sArms.regs regRbp = s.regs regRbp := by rw [hsArms]; exact hArm2.2.trans hArm1.2
  simp only [lowerGeneralCmov2, execProg_append]
  rw [← hsArms]
  let s1 := execProg sArms (loadGpr ra dstX regRax)
  have hs1 : s1 = writeReg sArms regRax (readLocatedVreg sArms ra dstX) :=
    exec_loadGpr_eq_writeReg sArms ra dstX regRax
  let s2 := execProg s1 (loadGpr ra thenX regRdx)
  have hs2 : s2 = writeReg s1 regRdx (readLocatedVreg sArms ra thenX) := by
    dsimp only [s2]
    rw [exec_loadGpr_eq_writeReg, hs1,
        readLocatedVreg_writeReg_scratch sArms ra thenX regRax _ (Or.inl rfl) hThenXNotScratch]
  let s3 := execProg s2 (loadGprImmClever fn ra cmpLhs regR10)
  have hs3 : s3 = writeReg s2 regR10 (evalVreg s fn ra cmpLhs) := by
    dsimp only [s3]
    rw [exec_loadGprImmClever_eq_writeReg, hs2,
        evalVreg_writeReg_scratch s1 fn ra cmpLhs regRdx _ (Or.inr (Or.inr (Or.inl rfl))) hLhsNotScratch,
        hs1,
        evalVreg_writeReg_scratch sArms fn ra cmpLhs regRax _ (Or.inl rfl) hLhsNotScratch,
        hCmpLhsPreserved]
  let s4 := execProg s3 (loadGprImmClever fn ra cmpRhs regR11)
  have hs4 : s4 = writeReg s3 regR11 (evalVreg s fn ra cmpRhs) := by
    dsimp only [s4]
    rw [exec_loadGprImmClever_eq_writeReg, hs3,
        evalVreg_writeReg_scratch s2 fn ra cmpRhs regR10 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hRhsNotScratch,
        hs2,
        evalVreg_writeReg_scratch s1 fn ra cmpRhs regRdx _ (Or.inr (Or.inr (Or.inl rfl))) hRhsNotScratch,
        hs1,
        evalVreg_writeReg_scratch sArms fn ra cmpRhs regRax _ (Or.inl rfl) hRhsNotScratch,
        hCmpRhsPreserved]
  let s5 := execProg s4 [.cmpRR regR10 regR11, .cmovCC cc regRax regRdx]
  have hR10_s4 : s4.regs regR10 = evalVreg s fn ra cmpLhs := by
    rw [hs4, writeReg_other s3 regR11 regR10 _ (by decide), hs3, writeReg_same]
  have hR11_s4 : s4.regs regR11 = evalVreg s fn ra cmpRhs := by
    rw [hs4, writeReg_same]
  have hRax_s4 : s4.regs regRax = readLocatedVreg sArms ra dstX := by
    rw [hs4, writeReg_other s3 regR11 regRax _ (by decide),
        hs3, writeReg_other s2 regR10 regRax _ (by decide),
        hs2, writeReg_other s1 regRdx regRax _ (by decide), hs1, writeReg_same]
  have hRdx_s4 : s4.regs regRdx = readLocatedVreg sArms ra thenX := by
    rw [hs4, writeReg_other s3 regR11 regRdx _ (by decide),
        hs3, writeReg_other s2 regR10 regRdx _ (by decide), hs2, writeReg_same]
  have hs5_flags : s5.flagsLhs = evalVreg s fn ra cmpLhs ∧ s5.flagsRhs = evalVreg s fn ra cmpRhs := by
    change (execProg s4 [.cmpRR regR10 regR11, .cmovCC cc regRax regRdx]).flagsLhs = _ ∧
           (execProg s4 [.cmpRR regR10 regR11, .cmovCC cc regRax regRdx]).flagsRhs = _
    simp only [execProg, execOp, hR10_s4, hR11_s4]
    by_cases hc : evalCC cc (evalVreg s fn ra cmpLhs) (evalVreg s fn ra cmpRhs) = true <;>
    · simp [hc, writeReg]
  have hs5_rax : s5.regs regRax =
      if evalCC cc (evalVreg s fn ra cmpLhs) (evalVreg s fn ra cmpRhs)
      then readLocatedVreg sArms ra thenX else readLocatedVreg sArms ra dstX := by
    change (execProg s4 [.cmpRR regR10 regR11, .cmovCC cc regRax regRdx]).regs regRax = _
    simp only [execProg, execOp, hR10_s4, hR11_s4]
    by_cases hc : evalCC cc (evalVreg s fn ra cmpLhs) (evalVreg s fn ra cmpRhs) = true
    · simp [hc, writeReg, hRdx_s4]
    · simp [hc, hRax_s4]
  have hs5_mem : s5.mem = s.mem := by
    change (execProg s4 [.cmpRR regR10 regR11, .cmovCC cc regRax regRdx]).mem = s.mem
    have hMem4 : s4.mem = s.mem := by
      rw [hs4, writeReg_mem, hs3, writeReg_mem, hs2, writeReg_mem, hs1, writeReg_mem, hArmsMem]
    simp only [execProg, execOp]
    by_cases hc : evalCC cc (s4.regs regR10) (s4.regs regR11) = true <;> simp [hc, hMem4]
  have hs5_rbp : s5.regs regRbp = s.regs regRbp := by
    change (execProg s4 [.cmpRR regR10 regR11, .cmovCC cc regRax regRdx]).regs regRbp = s.regs regRbp
    have hRbp4 : s4.regs regRbp = s.regs regRbp := by
      rw [hs4, writeReg_other s3 regR11 regRbp _ (by decide),
          hs3, writeReg_other s2 regR10 regRbp _ (by decide),
          hs2, writeReg_other s1 regRdx regRbp _ (by decide),
          hs1, writeReg_other sArms regRax regRbp _ (by decide), hArmsRbp]
    simp only [execProg, execOp]
    by_cases hc : evalCC cc (s4.regs regR10) (s4.regs regR11) = true
    · simp only [hc, ↓reduceIte]
      rw [writeReg_other _ regRax regRbp _ (by decide)]
      exact hRbp4
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact hRbp4
  have hPreserveNoScratch : ∀ v, vregNotScratchOrRbp ra v →
      readLocatedVreg s5 ra v = readLocatedVreg sArms ra v := by
    intro v hNS
    have h4 : readLocatedVreg s4 ra v = readLocatedVreg sArms ra v := by
      rw [hs4, readLocatedVreg_writeReg_scratch s3 ra v regR11 _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hNS,
          hs3, readLocatedVreg_writeReg_scratch s2 ra v regR10 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hNS,
          hs2, readLocatedVreg_writeReg_scratch s1 ra v regRdx _ (Or.inr (Or.inr (Or.inl rfl))) hNS,
          hs1, readLocatedVreg_writeReg_scratch sArms ra v regRax _ (Or.inl rfl) hNS]
    change readLocatedVreg (execProg s4 [.cmpRR regR10 regR11, .cmovCC cc regRax regRdx]) ra v = _
    simp only [execProg, execOp]
    by_cases hc : evalCC cc (s4.regs regR10) (s4.regs regR11) = true
    · simp only [hc, ↓reduceIte]
      rw [readLocatedVreg_writeReg_scratch _ ra v regRax _ (Or.inl rfl) hNS]
      exact h4
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact h4
  let s6 := execProg s5 (storeGpr ra dstX regRax)
  have hs6_dstX : readLocatedVreg s6 ra dstX =
      if evalCC cc (evalVreg s fn ra cmpLhs) (evalVreg s fn ra cmpRhs)
      then readLocatedVreg sArms ra thenX else readLocatedVreg sArms ra dstX := by
    rw [readLocatedVreg_after_storeGpr s5 ra dstX regRax, hs5_rax]
  have hs6_dstY : readLocatedVreg s6 ra dstY = readLocatedVreg sArms ra dstY := by
    rw [readLocatedVreg_after_storeGpr_disjoint s5 ra dstY dstX regRax hDstYXDisj hDstXNotRbp,
        hPreserveNoScratch dstY hDstYNotScratch]
  have hs6_elseY : readLocatedVreg s6 ra elseY = readLocatedVreg sArms ra elseY := by
    rw [readLocatedVreg_after_storeGpr_disjoint s5 ra elseY dstX regRax hElseYDstXDisj hDstXNotRbp,
        hPreserveNoScratch elseY hElseYNotScratch]
  have hs6_flags : s6.flagsLhs = evalVreg s fn ra cmpLhs ∧ s6.flagsRhs = evalVreg s fn ra cmpRhs := by
    have hf := exec_storeGpr_flags s5 ra dstX regRax
    exact ⟨hf.1.trans hs5_flags.1, hf.2.trans hs5_flags.2⟩
  have hStoreXFrame := storeGpr_located_preserves_saved_rbp s5 ra dstX regRax hDstXLoc hDstXNotRbp
  have hs6_rbp : s6.regs regRbp = s.regs regRbp := by rw [hStoreXFrame.1, hs5_rbp]
  have hs6_savedRbp : s6.mem (s.regs regRbp + 0) = s.mem (s.regs regRbp + 0) := by
    rw [← hs5_rbp, hStoreXFrame.2.1, hs5_mem, hs5_rbp]
  have hs6_callees : ∀ k : Nat, k < ra.calleeCount →
      s6.mem (s.regs regRbp + (-8 * ((k : Int) + 1))) =
      s.mem (s.regs regRbp + (-8 * ((k : Int) + 1))) := by
    intro k hk
    rw [← hs5_rbp, hStoreXFrame.2.2 k hk, hs5_mem, hs5_rbp]
  let s7 := execProg s6 (loadGpr ra dstY regRax)
  have hs7 : s7 = writeReg s6 regRax (readLocatedVreg sArms ra dstY) := by
    dsimp only [s7]
    rw [exec_loadGpr_eq_writeReg, hs6_dstY]
  let s8 := execProg s7 (loadGpr ra elseY regRdx)
  have hs8 : s8 = writeReg s7 regRdx (readLocatedVreg sArms ra elseY) := by
    dsimp only [s8]
    rw [exec_loadGpr_eq_writeReg, hs7,
        readLocatedVreg_writeReg_scratch s6 ra elseY regRax _ (Or.inl rfl) hElseYNotScratch,
        hs6_elseY]
  let s9 := execProg s8 [.cmovCC (invertCC cc) regRax regRdx]
  have hs9_rax : s9.regs regRax =
      if evalCC cc (evalVreg s fn ra cmpLhs) (evalVreg s fn ra cmpRhs)
      then readLocatedVreg sArms ra dstY else readLocatedVreg sArms ra elseY := by
    change (execOp s8 (.cmovCC (invertCC cc) regRax regRdx)).regs regRax = _
    simp only [execOp]
    have hfl : s8.flagsLhs = evalVreg s fn ra cmpLhs := by
      rw [hs8, writeReg_flagsLhs, hs7, writeReg_flagsLhs, hs6_flags.1]
    have hfr : s8.flagsRhs = evalVreg s fn ra cmpRhs := by
      rw [hs8, writeReg_flagsRhs, hs7, writeReg_flagsRhs, hs6_flags.2]
    rw [hfl, hfr, evalCC_invert]
    by_cases hc : evalCC cc (evalVreg s fn ra cmpLhs) (evalVreg s fn ra cmpRhs) = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hs8, writeReg_other s7 regRdx regRax _ (by decide), hs7, writeReg_same]
    · simp only [hc, Bool.false_eq_true, Bool.not_false, ↓reduceIte, writeReg_same, hs8]
  have hs9_dstX : readLocatedVreg s9 ra dstX = readLocatedVreg s6 ra dstX := by
    have h8 : readLocatedVreg s8 ra dstX = readLocatedVreg s6 ra dstX := by
      rw [hs8, readLocatedVreg_writeReg_scratch s7 ra dstX regRdx _ (Or.inr (Or.inr (Or.inl rfl))) hDstXNotScratch,
          hs7, readLocatedVreg_writeReg_scratch s6 ra dstX regRax _ (Or.inl rfl) hDstXNotScratch]
    change readLocatedVreg (execOp s8 (.cmovCC (invertCC cc) regRax regRdx)) ra dstX = _
    simp only [execOp]
    by_cases hc : evalCC (invertCC cc) s8.flagsLhs s8.flagsRhs = true
    · simp only [hc, ↓reduceIte]
      rw [readLocatedVreg_writeReg_scratch s8 ra dstX regRax _ (Or.inl rfl) hDstXNotScratch, h8]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, h8]
  have hs9_mem : s9.mem = s6.mem := by
    change (execOp s8 (.cmovCC (invertCC cc) regRax regRdx)).mem = s6.mem
    have hMem8 : s8.mem = s6.mem := by rw [hs8, writeReg_mem, hs7, writeReg_mem]
    simp only [execOp]
    by_cases hc : evalCC (invertCC cc) s8.flagsLhs s8.flagsRhs = true <;> simp [hc, hMem8]
  have hs9_rbp : s9.regs regRbp = s.regs regRbp := by
    change (execOp s8 (.cmovCC (invertCC cc) regRax regRdx)).regs regRbp = s.regs regRbp
    have hRbp8 : s8.regs regRbp = s.regs regRbp := by
      rw [hs8, writeReg_other s7 regRdx regRbp _ (by decide),
          hs7, writeReg_other s6 regRax regRbp _ (by decide), hs6_rbp]
    simp only [execOp]
    by_cases hc : evalCC (invertCC cc) s8.flagsLhs s8.flagsRhs = true
    · simp [hc, writeReg_other s8 regRax regRbp _ (by decide), hRbp8]
    · simp [hc, hRbp8]
  have hStoreYFrame := storeGpr_located_preserves_saved_rbp s9 ra dstY regRax hDstYLoc hDstYNotRbp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [readLocatedVreg_after_storeGpr_disjoint s9 ra dstX dstY regRax hDstXYDisj hDstYNotRbp,
        hs9_dstX, hs6_dstX]
  · rw [readLocatedVreg_after_storeGpr s9 ra dstY regRax, hs9_rax]
  · rw [hStoreYFrame.1, hs9_rbp]
  · rw [← hs9_rbp, hStoreYFrame.2.1, hs9_mem, hs9_rbp, hs6_savedRbp]
  · intro k hk
    rw [← hs9_rbp, hStoreYFrame.2.2 k hk, hs9_mem, hs9_rbp, hs6_callees k hk]

/-! ============================================================================
    Part 3: Negative Controls (Pre-`e2527d97` Unsoundness Counterexamples)
    ============================================================================ -/

/-- **Negative Control 3A**:
    Bare `loadGpr` on an elided `imm_only` `IR_CONST_I64` (`vreg_reg = -1, vreg_spill = -1`,
    `calleeCount = 0`) computes `spillDisp ra (-1) = 0`, emitting `loadMem dst rbp 0` and
    reading `[rbp + 0]` (saved frame pointer) instead of `fn.imm v`! -/
theorem neg_bare_load_gpr_unallocated_reads_saved_rbp :
    ∃ (s : X64State) (fn : IrFunc) (ra : RegAllocPlan) (v : Nat),
      vregUnallocated ra v ∧
      fn.ops v = .constI64 ∧
      loadGpr ra v regR11 = [.loadMem regR11 regRbp 0] ∧
      (execProg s (loadGpr ra v regR11)).regs regR11 = s.mem (s.regs regRbp + 0) ∧
      (execProg s (loadGpr ra v regR11)).regs regR11 ≠ fn.imm v ∧
      (execProg s (loadGprImmClever fn ra v regR11)).regs regR11 = fn.imm v := by
  let savedRbp : Int := 140733193388032 -- 0x7fff_0000_0000 (saved caller frame pointer)
  let rbpVal : Int := 140733193387968
  let s : X64State := {
    regs := fun r => if r = regRbp then rbpVal else 0
    mem := fun a => if a = rbpVal then savedRbp else 0
    flagsLhs := 0
    flagsRhs := 0
  }
  let fn : IrFunc := {
    ops := fun _ => .constI64
    imm := fun _ => 0
    a0 := fun _ => 0
    a1 := fun _ => 0
  }
  let ra : RegAllocPlan := {
    calleeCount := 0
    vregReg := fun _ => -1
    vregSpill := fun _ => -1
  }
  refine ⟨s, fn, ra, 0, ⟨by decide, by decide⟩, rfl, ?_, ?_, ?_, ?_⟩
  · rfl
  · decide
  · decide
  · decide

/-- Pre-`e2527d97` buggy direct-const lowering using bare `loadGpr` for `cmp_lhs`/`cmp_rhs`. -/
def buggyLowerDirectConstCmov
    (ra : RegAllocPlan) (cc : CondCode)
    (cmpLhs cmpRhs : Nat) (thenVal elseVal : Int) (dstX : Nat) : List X64Op :=
  loadGpr ra cmpLhs regR10 ++
  loadGpr ra cmpRhs regR11 ++
  [.movImm regRax elseVal,
   .movImm regRdx thenVal,
   .cmpRR regR10 regR11,
   .cmovCC cc regRax regRdx] ++
  storeGpr ra dstX regRax

/-- **Negative Control 3B (Branch Inversion from Bare `load_gpr`)**:
    Comparing `cmp_lhs = 5` against elided `imm_only` `cmp_rhs = const 0` under `cc = .lt`:
    the true CFG diamond evaluates `5 < 0 = false` and selects `elseVal = 200`.
    Pre-`e2527d97` bare `load_gpr` reads saved `rbp` (`0x7fff_0000_0000`) from `[rbp + 0]`
    into `r11`, evaluates `5 < 0x7fff_0000_0000 = true`, and writes `thenVal = 100 ≠ 200`
    (branch inversion), whereas `loadGprImmIfConv` writes the exact `200`! -/
theorem neg_bare_load_gpr_causes_branch_inversion :
    ∃ (s : X64State) (fn : IrFunc) (ra : RegAllocPlan),
      let cmpLhs := 0
      let cmpRhs := 1
      let dstX := 2
      let thenVal : Int := 100
      let elseVal : Int := 200
      vregUnallocated ra cmpRhs ∧
      fn.ops cmpRhs = .constI64 ∧
      evalCC .lt (evalVreg s fn ra cmpLhs) (evalVreg s fn ra cmpRhs) = false ∧
      readLocatedVreg (execProg s (buggyLowerDirectConstCmov ra .lt cmpLhs cmpRhs thenVal elseVal dstX)) ra dstX = thenVal ∧
      readLocatedVreg (execProg s (lowerDirectConstCmov fn ra .lt cmpLhs cmpRhs thenVal elseVal dstX)) ra dstX = elseVal ∧
      thenVal ≠ elseVal := by
  let savedRbp : Int := 140733193388032
  let rbpVal : Int := 140733193387968
  let s : X64State := {
    regs := fun r =>
      if r = regRbp then rbpVal
      else if r = 3 then 5 -- rbx holds cmpLhs = 5
      else 0
    mem := fun a => if a = rbpVal then savedRbp else 0
    flagsLhs := 0
    flagsRhs := 0
  }
  let fn : IrFunc := {
    ops := fun v => if v = 1 then .constI64 else .other
    imm := fun _ => 0
    a0 := fun _ => 0
    a1 := fun _ => 0
  }
  let ra : RegAllocPlan := {
    calleeCount := 0
    vregReg := fun v =>
      if v = 0 then 3        -- cmpLhs in rbx (3)
      else if v = 1 then -1  -- cmpRhs elided imm_only
      else 6                 -- dstX in rsi (6)
    vregSpill := fun _ => -1
  }
  refine ⟨s, fn, ra, ⟨by decide, by decide⟩, rfl, ?_, ?_, ?_, by decide⟩
  · decide
  · decide
  · decide

/-- **Negative Control 3C (Frame Corruption when `arm_ops_located` Is Missing)**:
    If an arm contains an unallocated `IR_CONST_I64` (`vreg_reg = -1, vreg_spill = -1`,
    `calleeCount = 0`), `armOpsLocated` rejects the site (`¬ armOpsLocated fn ra 0 1`).
    Bypassing `arm_ops_located` and executing `lowerPureArmSlice` runs `storeGpr` with
    `spillDisp ra (-1) = 0`, emitting `storeMem rbp rax 0` and OVERWRITING saved `rbp`
    at `[rbp + 0]` with `42 ≠ savedRbp` (stack-frame corruption)! -/
theorem neg_missing_arm_ops_located_corrupts_saved_rbp :
    ∃ (s : X64State) (fn : IrFunc) (ra : RegAllocPlan),
      ¬ armOpsLocated fn ra 0 1 ∧
      (execProg s (lowerPureArmSlice fn ra 0 1)).mem (s.regs regRbp + 0) = 42 ∧
      (execProg s (lowerPureArmSlice fn ra 0 1)).mem (s.regs regRbp + 0) ≠
        s.mem (s.regs regRbp + 0) := by
  let savedRbp : Int := 140733193388032
  let rbpVal : Int := 140733193387968
  let s : X64State := {
    regs := fun r => if r = regRbp then rbpVal else 0
    mem := fun a => if a = rbpVal then savedRbp else 0
    flagsLhs := 0
    flagsRhs := 0
  }
  let fn : IrFunc := {
    ops := fun _ => .constI64
    imm := fun _ => 42
    a0 := fun _ => 0
    a1 := fun _ => 0
  }
  let ra : RegAllocPlan := {
    calleeCount := 0
    vregReg := fun _ => -1
    vregSpill := fun _ => -1
  }
  refine ⟨s, fn, ra, ?_, ?_, ?_⟩
  · intro hLoc
    have h0 := (hLoc 0 (by decide)).1
    have hv : vloc ra 0 = -1 := rfl
    rw [hv] at h0
    omega
  · decide
  · decide

/-! ============================================================================
    Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.IfConvertImmRematSound.vloc_neg_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertImmRematSound.vloc_neg_one_iff

/--
info: 'ZedVerify.IfConvertImmRematSound.vloc_nonneg_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertImmRematSound.vloc_nonneg_iff

/--
info: 'ZedVerify.IfConvertImmRematSound.spillDisp_nonneg_slot_lt_frame' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertImmRematSound.spillDisp_nonneg_slot_lt_frame

/--
info: 'ZedVerify.IfConvertImmRematSound.spillDisp_neg_one_zero_when_no_callees' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertImmRematSound.spillDisp_neg_one_zero_when_no_callees

/--
info: 'ZedVerify.IfConvertImmRematSound.loadGprImmClever_remat_eq_materialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertImmRematSound.loadGprImmClever_remat_eq_materialized

/--
info: 'ZedVerify.IfConvertImmRematSound.loadGprImmIfConv_remat_eq_materialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertImmRematSound.loadGprImmIfConv_remat_eq_materialized

/--
info: 'ZedVerify.IfConvertImmRematSound.loadGprImm_preserves_other_regs_mem_flags' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertImmRematSound.loadGprImm_preserves_other_regs_mem_flags

/--
info: 'ZedVerify.IfConvertImmRematSound.storeGpr_located_preserves_saved_rbp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertImmRematSound.storeGpr_located_preserves_saved_rbp

/--
info: 'ZedVerify.IfConvertImmRematSound.armOpsLocated_preserves_mem_and_rbp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertImmRematSound.armOpsLocated_preserves_mem_and_rbp

/--
info: 'ZedVerify.IfConvertImmRematSound.direct_const_cmov_diamond_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertImmRematSound.direct_const_cmov_diamond_sound

/--
info: 'ZedVerify.IfConvertImmRematSound.general_cmov_1target_diamond_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertImmRematSound.general_cmov_1target_diamond_sound

/--
info: 'ZedVerify.IfConvertImmRematSound.general_cmov_2target_diamond_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertImmRematSound.general_cmov_2target_diamond_sound

/--
info: 'ZedVerify.IfConvertImmRematSound.neg_bare_load_gpr_unallocated_reads_saved_rbp' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertImmRematSound.neg_bare_load_gpr_unallocated_reads_saved_rbp

/--
info: 'ZedVerify.IfConvertImmRematSound.neg_bare_load_gpr_causes_branch_inversion' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertImmRematSound.neg_bare_load_gpr_causes_branch_inversion

/--
info: 'ZedVerify.IfConvertImmRematSound.neg_missing_arm_ops_located_corrupts_saved_rbp' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertImmRematSound.neg_missing_arm_ops_located_corrupts_saved_rbp

end ZedVerify.IfConvertImmRematSound
