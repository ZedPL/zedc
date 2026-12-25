/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Diamond-Branch If-Conversion to Branchless `cmovcc`, Trap/Side-Effect Refusal,
  `RFLAGS` Preservation, Perceus RC Conservation, & `@cryptosafe` Constant-Time
  Non-Interference (`agy5d`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/IfConvertCmovSound.lean
  Mirrors:
    - zed/backend/x64_full/if_convert.zed
      (`X64IfConvSite`, `x64_if_op_is_pure_trap_free`, `x64_if_arm_is_pure_trap_free`,
       `x64_if_conv_site_ra_safe`, `x64_lower_if_conv_site`)
    - zed/backend/x64_full/x64_shrink_ifconv_helpers.zed
      (`CC_SWAP_MAP`, `ifconv_emit_cmp`, `ifconv_emit_select1`, `ifconv_lower_arm_slice`)
    - zed/backend/x64/switch_lut.zed
      (`@cryptosafe` zero-branch `cmove`/`cmovne` selection)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering:

    Part 1 — x86-64 Condition Codes, Concrete `RFLAGS` Semantics, & Algebraic Laws
      - `CondCode` (10 signed & unsigned x86-64 condition codes)
      - `RFlags` (`zf`, `sf`, `of`, `cf`), `computeCmpFlags`, `computeTestFlags`, `evalFlags`
      - `invertCC_involutive`, `swapCC_involutive`, `evalFlags_invertCC`
      - `evalFlags_cmp_eq_evalCC`, `evalFlags_cmp_swapCC`, `evalFlags_test_eq_cmp_zero`

    Part 2 — Low-ZIR Operational Semantics, Heap/Perceus RC Model, & Purity/Trap-Freedom Gate
      - Full `IrOp` (pure ALU/const/shift/select vs trapping `sdiv`/`srem`/`checkedAdd`/
        `checkedSub`/`checkedMul`, memory `loadMem`/`storeMem`, Perceus `rcDup`/`rcDrop`, `call`)
      - Inductive big-step operational semantics `EvalArm` + total functional evaluator `execArm`
      - `execArm_iff_evalArm` equivalence
      - `armIsPureTrapFree` gate & refusal theorems for every trapping/side-effecting opcode
      - `pure_arm_never_traps`, `pure_arm_preserves_heap`, `pure_arm_preserves_rc_counts`,
        `pure_arm_preserves_unwritten_regs`, `pure_arm_depends_only_on_reads`

    Part 3 — x86-64 Machine Semantics, `RFLAGS` Preservation, & `cmovcc` Lowering
      - `X64Inst`, `X64State`, `execX64Inst`, `execX64Prog`
      - `FlagsPreserving` predicate (`movRR`, `movImm`, `loadSpill`, `storeSpill`, `cmovCC`, `nop`)
      - `execX64Prog_preserves_rflags`, `cmovCC_preserves_rflags`,
        `select2_preserves_rflags_between_cmovs`
      - Hoisted pure-arm lowering + `cmp`/`test` + 1-target (general, `dst == else`, `dst == then`
        with `invertCC`) and 2-target (`dstX ≠ dstY`) `cmovcc` emission

    Part 4 — Register-Allocation Non-Clobber (`SiteRaSafe`) & Diamond If-Conversion Soundness
      - `SiteRaSafe` mirroring `x64_if_conv_site_ra_safe`
      - `ifConvert_1target_sound`, `ifConvert_1target_coalesced_else_sound`,
        `ifConvert_1target_coalesced_then_sound`, `ifConvert_2target_sound`,
        `ifConvert_1arm_sound`

    Part 5 — `@cryptosafe` Constant-Time Non-Interference (DOIT Microarchitectural Leakage Model)
      - `LeakEvent`, `SecLevel`, `TaintEnv`, `LowEquiv`, `CryptoSafeArmOk`
      - `pure_arm_doit_leakage_noninterference`
      - `cmovcc_diamond_1target_ct_noninterference`, `cmovcc_diamond_2target_ct_noninterference`
      - `cmovcc_diamond_no_branch_or_mem_leak`

    Part 6 — Perceus RC-Balance & Heap Well-Formedness Conservation
      - `HeapWF`, `liveRcSum`, `RcBalanced`
      - `ifConvert_1target_preserves_heap_wf_and_rc`, `ifConvert_2target_preserves_heap_wf_and_rc`

    Part 7 — Executable Decidable Negative-Control Counterexample Theorems (`¬ ...`)
      - 8 concrete counterexamples proving every single precondition is necessary:
        `sdiv` speculative trap, `checkedAdd` overflow speculative trap, `storeMem` heap corruption,
        `rcDrop` Perceus RC-balance violation, ALU between `cmp` and `cmovcc` RFLAGS clobber,
        RA clobber of `cmpLhs`, branching diamond secret-condition leak, and `@cryptosafe`
        secret shift-amount leak

    Part 8 — Executable Kernel-Checked Positive Witnesses & Zero-Trust Axiom Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/IfConvertCmovSound.lean
-/

namespace ZedVerify.IfConvertCmovSound

/-! ============================================================================
    Part 1: x86-64 Condition Codes, Concrete `RFLAGS` Model, & Algebraic Laws
    ============================================================================ -/

/-- Virtual / physical register identifier. -/
abbrev Reg := Nat

/-- Heap object address. -/
abbrev Addr := Nat

/-- Stack spill-slot index. -/
abbrev SpillSlot := Nat

/-- x86-64 condition codes (`zed/backend/x64_full/inst.zed` `CC` & `CC_SWAP_MAP`).
    Covers equality, signed ordering, and unsigned ordering. -/
inductive CondCode where
  | eq   -- E / Z    (ZF = 1)
  | ne   -- NE / NZ  (ZF = 0)
  | lt   -- L        (SF ≠ OF)
  | ge   -- GE       (SF = OF)
  | le   -- LE       (ZF = 1 ∨ SF ≠ OF)
  | gt   -- G        (ZF = 0 ∧ SF = OF)
  | ult  -- B / C    (CF = 1)
  | uge  -- AE / NC  (CF = 0)
  | ule  -- BE       (CF = 1 ∨ ZF = 1)
  | ugt  -- A        (CF = 0 ∧ ZF = 0)
  deriving DecidableEq, Repr

/-- Condition-code negation (`bitXor(cc, 1)` in `if_convert.zed`). -/
def invertCC : CondCode → CondCode
  | .eq  => .ne
  | .ne  => .eq
  | .lt  => .ge
  | .ge  => .lt
  | .le  => .gt
  | .gt  => .le
  | .ult => .uge
  | .uge => .ult
  | .ule => .ugt
  | .ugt => .ule

/-- Condition-code operand-swap involution (`CC_SWAP_MAP` in `x64_shrink_ifconv_helpers.zed`),
    converting `C cmp x` into `x (swapCC cmp) C`. -/
def swapCC : CondCode → CondCode
  | .eq  => .eq
  | .ne  => .ne
  | .lt  => .gt
  | .gt  => .lt
  | .le  => .ge
  | .ge  => .le
  | .ult => .ugt
  | .ugt => .ult
  | .ule => .uge
  | .uge => .ule

/-- Concrete x86-64 architectural `RFLAGS` arithmetic status flags. -/
structure RFlags where
  zf : Bool  -- Zero Flag
  sf : Bool  -- Sign Flag
  of : Bool  -- Overflow Flag
  cf : Bool  -- Carry Flag
  deriving DecidableEq, Repr

/-- Default cleared `RFLAGS`. -/
def RFlags.zero : RFlags := { zf := false, sf := false, of := false, cf := false }

/-- Architectural x86-64 `Jcc`/`CMOVcc`/`SETcc` condition evaluation from `RFLAGS`. -/
def evalFlags (cc : CondCode) (fl : RFlags) : Bool :=
  match cc with
  | .eq  => fl.zf
  | .ne  => !fl.zf
  | .lt  => fl.sf != fl.of
  | .ge  => fl.sf == fl.of
  | .le  => fl.zf || (fl.sf != fl.of)
  | .gt  => (!fl.zf) && (fl.sf == fl.of)
  | .ult => fl.cf
  | .uge => !fl.cf
  | .ule => fl.cf || fl.zf
  | .ugt => (!fl.cf) && (!fl.zf)

/-- High-level mathematical comparison semantics over unbounded signed integers,
    with unsigned ordering modeled via non-negative magnitude comparison (`toNat` on
    2's-complement bit patterns, represented here by `uval : Int → Nat`). -/
def uval64 (x : Int) : Nat :=
  (x % (2 ^ 64 : Int)).toNat

/-- Semantic comparison predicate for `CondCode` on `(lhs, rhs)`. -/
def evalCC (cc : CondCode) (lhs rhs : Int) : Bool :=
  match cc with
  | .eq  => decide (lhs = rhs)
  | .ne  => decide (lhs ≠ rhs)
  | .lt  => decide (lhs < rhs)
  | .ge  => decide (lhs ≥ rhs)
  | .le  => decide (lhs ≤ rhs)
  | .gt  => decide (lhs > rhs)
  | .ult => decide (uval64 lhs < uval64 rhs)
  | .uge => decide (uval64 lhs ≥ uval64 rhs)
  | .ule => decide (uval64 lhs ≤ uval64 rhs)
  | .ugt => decide (uval64 lhs > uval64 rhs)

/-- Computes the x86-64 `RFLAGS` produced by `cmp lhs, rhs` (`lhs - rhs`).
    In the exact integer abstraction, `of = false`, `sf = (lhs < rhs)`,
    `zf = (lhs == rhs)`, and `cf = (uval64 lhs < uval64 rhs)`. -/
def computeCmpFlags (lhs rhs : Int) : RFlags :=
  { zf := decide (lhs = rhs)
  , sf := decide (lhs < rhs)
  , of := false
  , cf := decide (uval64 lhs < uval64 rhs) }

/-- Computes the x86-64 `RFLAGS` produced by `test x, x` (`x & x`).
    On x86-64, `test r, r` sets `ZF = (x == 0)`, `SF = (x < 0)`, `OF = 0`, `CF = 0`. -/
def computeTestFlags (x : Int) : RFlags :=
  { zf := decide (x = 0)
  , sf := decide (x < 0)
  , of := false
  , cf := false }

theorem invertCC_involutive (cc : CondCode) : invertCC (invertCC cc) = cc := by
  cases cc <;> rfl

theorem swapCC_involutive (cc : CondCode) : swapCC (swapCC cc) = cc := by
  cases cc <;> rfl

theorem swapCC_invertCC_comm (cc : CondCode) :
    swapCC (invertCC cc) = invertCC (swapCC cc) := by
  cases cc <;> rfl

theorem evalFlags_invertCC (cc : CondCode) (fl : RFlags) :
    evalFlags (invertCC cc) fl = !evalFlags cc fl := by
  cases cc <;> cases fl with
  | mk zf sf of cf =>
    cases zf <;> cases sf <;> cases of <;> cases cf <;> rfl

theorem evalCC_invertCC (cc : CondCode) (lhs rhs : Int) :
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
  · by_cases h : uval64 lhs < uval64 rhs
    · have hge : ¬ (uval64 lhs ≥ uval64 rhs) := by omega
      simp [h, hge]
    · have hge : uval64 lhs ≥ uval64 rhs := by omega
      simp [h, hge]
  · by_cases h : uval64 lhs ≥ uval64 rhs
    · have hlt : ¬ (uval64 lhs < uval64 rhs) := by omega
      simp [h, hlt]
    · have hlt : uval64 lhs < uval64 rhs := by omega
      simp [h, hlt]
  · by_cases h : uval64 lhs ≤ uval64 rhs
    · have hgt : ¬ (uval64 lhs > uval64 rhs) := by omega
      simp [h, hgt]
    · have hgt : uval64 lhs > uval64 rhs := by omega
      simp [h, hgt]
  · by_cases h : uval64 lhs > uval64 rhs
    · have hle : ¬ (uval64 lhs ≤ uval64 rhs) := by omega
      simp [h, hle]
    · have hle : uval64 lhs ≤ uval64 rhs := by omega
      simp [h, hle]

/-- Helper: when `lhs` and `rhs` are in 64-bit signed range (`[-2^63, 2^63 - 1]`),
    `lhs = rhs ↔ uval64 lhs = uval64 rhs`. -/
def InI64Range (x : Int) : Prop :=
  -(2 ^ 63 : Int) ≤ x ∧ x < (2 ^ 63 : Int)

theorem uval64_eq_iff_of_inI64Range {lhs rhs : Int}
    (hl : InI64Range lhs) (hr : InI64Range rhs) :
    uval64 lhs = uval64 rhs ↔ lhs = rhs := by
  constructor
  · intro h
    unfold uval64 at h
    unfold InI64Range at hl hr
    have hmod_nonneg_l : 0 ≤ lhs % (2 ^ 64 : Int) :=
      Int.emod_nonneg lhs (by decide)
    have hmod_nonneg_r : 0 ≤ rhs % (2 ^ 64 : Int) :=
      Int.emod_nonneg rhs (by decide)
    have hmod_eq : lhs % (2 ^ 64 : Int) = rhs % (2 ^ 64 : Int) := by
      omega
    have hsub : (lhs - rhs) % (2 ^ 64 : Int) = 0 := by omega
    have hdvd : (2 ^ 64 : Int) ∣ (lhs - rhs) := Int.dvd_of_emod_eq_zero hsub
    rcases hdvd with ⟨k, hk⟩
    have hbound1 : -(2 ^ 64 : Int) < lhs - rhs := by omega
    have hbound2 : lhs - rhs < (2 ^ 64 : Int) := by omega
    have hk0 : k = 0 := by omega
    omega
  · intro h
    rw [h]

/-- Exact bridge theorem: for all 64-bit signed integers `lhs, rhs`, evaluating any x86-64
    `CondCode` on `computeCmpFlags lhs rhs` equals `evalCC cc lhs rhs`. -/
theorem evalFlags_cmp_eq_evalCC (cc : CondCode) {lhs rhs : Int}
    (hl : InI64Range lhs) (hr : InI64Range rhs) :
    evalFlags cc (computeCmpFlags lhs rhs) = evalCC cc lhs rhs := by
  have heq : (lhs = rhs) ↔ (uval64 lhs = uval64 rhs) :=
    (uval64_eq_iff_of_inI64Range hl hr).symm
  cases cc with
  | eq => rfl
  | ne =>
    simp only [evalFlags, computeCmpFlags, evalCC]
    by_cases h : lhs = rhs <;> simp [h]
  | lt =>
    simp only [evalFlags, computeCmpFlags, evalCC]
    by_cases h : lhs < rhs <;> simp [h]
  | ge =>
    simp only [evalFlags, computeCmpFlags, evalCC]
    by_cases h : lhs < rhs
    · have hge : ¬ (lhs ≥ rhs) := by omega
      simp [h, hge]
    · have hge : lhs ≥ rhs := by omega
      simp [h, hge]
  | le =>
    simp only [evalFlags, computeCmpFlags, evalCC]
    by_cases h1 : lhs = rhs
    · simp [h1]
    · by_cases h2 : lhs < rhs
      · have hle : lhs ≤ rhs := by omega
        simp [h1, h2, hle]
      · have hle : ¬ (lhs ≤ rhs) := by omega
        simp [h1, h2, hle]
  | gt =>
    simp only [evalFlags, computeCmpFlags, evalCC]
    by_cases h1 : lhs = rhs
    · simp [h1]
    · by_cases h2 : lhs < rhs
      · have hgt : ¬ (lhs > rhs) := by omega
        simp [h1, h2, hgt]
      · have hgt : lhs > rhs := by omega
        simp [h1, h2, hgt]
  | ult => rfl
  | uge =>
    simp only [evalFlags, computeCmpFlags, evalCC]
    by_cases h : uval64 lhs < uval64 rhs
    · have hge : ¬ (uval64 lhs ≥ uval64 rhs) := by omega
      simp [h, hge]
    · have hge : uval64 lhs ≥ uval64 rhs := by omega
      simp [h, hge]
  | ule =>
    simp only [evalFlags, computeCmpFlags, evalCC]
    by_cases h1 : uval64 lhs < uval64 rhs
    · have hle : uval64 lhs ≤ uval64 rhs := by omega
      simp [h1, hle]
    · by_cases h2 : lhs = rhs
      · simp [h2]
      · have hu2 : uval64 lhs ≠ uval64 rhs := fun hc => h2 (heq.mpr hc)
        have hle : ¬ (uval64 lhs ≤ uval64 rhs) := by omega
        simp [h1, h2, hle]
  | ugt =>
    simp only [evalFlags, computeCmpFlags, evalCC]
    by_cases h1 : uval64 lhs < uval64 rhs
    · have hgt : ¬ (uval64 lhs > uval64 rhs) := by omega
      simp [h1, hgt]
    · by_cases h2 : lhs = rhs
      · simp [h2]
      · have hu2 : uval64 lhs ≠ uval64 rhs := fun hc => h2 (heq.mpr hc)
        have hgt : uval64 lhs > uval64 rhs := by omega
        simp [h1, h2, hgt]

/-- Swapping `cmp` operands with `swapCC` preserves the branch condition identically.
    Mirrors `ifconv_emit_cmp` rewriting `C cmp x` → `x swapCC(cmp) C`. -/
theorem evalFlags_cmp_swapCC (cc : CondCode) {lhs rhs : Int}
    (hl : InI64Range lhs) (hr : InI64Range rhs) :
    evalFlags (swapCC cc) (computeCmpFlags rhs lhs) =
      evalFlags cc (computeCmpFlags lhs rhs) := by
  rw [evalFlags_cmp_eq_evalCC (swapCC cc) hr hl,
      evalFlags_cmp_eq_evalCC cc hl hr]
  cases cc with
  | eq =>
    simp only [swapCC, evalCC]
    by_cases h : lhs = rhs
    · subst h; simp
    · have h' : rhs ≠ lhs := Ne.symm h
      simp [h, h']
  | ne =>
    simp only [swapCC, evalCC]
    by_cases h : lhs = rhs
    · subst h; simp
    · have h' : rhs ≠ lhs := Ne.symm h
      simp [h, h']
  | lt | ge | le | gt | ult | uge | ule | ugt =>
    simp only [swapCC, evalCC]

/-- `test x, x` is exact for `cmp x, 0` on all equality and signed condition codes. -/
theorem computeTestFlags_eq_computeCmpFlags_zero (x : Int) :
    computeTestFlags x = computeCmpFlags x 0 := by
  unfold computeTestFlags computeCmpFlags
  have hcf : ¬ (uval64 x < uval64 0) := by
    have hz : uval64 0 = 0 := by decide
    omega
  simp [hcf]

theorem evalFlags_test_eq_cmp_zero (cc : CondCode) (x : Int) :
    evalFlags cc (computeTestFlags x) = evalFlags cc (computeCmpFlags x 0) := by
  rw [computeTestFlags_eq_computeCmpFlags_zero]

/-! ============================================================================
    Part 2: Low-ZIR Operational Semantics, Heap/Perceus RC Model, & Purity Gate
    ============================================================================ -/

/-- Perceus reference-count state on a heap object (`S1RcHdr`). -/
inductive RcState where
  | live (n : Nat) : RcState
  | immortal : RcState
  deriving DecidableEq, Repr

/-- Increment RC (`s1_rc_dup`). -/
def RcState.inc : RcState → RcState
  | .live n   => .live (n + 1)
  | .immortal => .immortal

/-- Decrement RC (`s1_rc_drop`). -/
def RcState.dec : RcState → RcState
  | .live (n + 1) => .live n
  | .live 0       => .live 0
  | .immortal     => .immortal

/-- Heap object carrying a Perceus reference count and payload word. -/
structure HeapObj where
  rc      : RcState
  payload : Int
  deriving DecidableEq, Repr

/-- Heap mapping addresses to optional live objects. -/
abbrev Heap := Addr → Option HeapObj

/-- Register file mapping virtual/physical register IDs to `i64` values. -/
abbrev RegFile := Reg → Int

/-- Functional register update. -/
def regSet (rf : RegFile) (r : Reg) (v : Int) : RegFile :=
  fun r' => if r' = r then v else rf r'

theorem regSet_self (rf : RegFile) (r : Reg) (v : Int) :
    regSet rf r v r = v := by
  simp [regSet]

theorem regSet_other (rf : RegFile) (r r' : Reg) (v : Int) (hne : r' ≠ r) :
    regSet rf r v r' = rf r' := by
  simp [regSet, hne]

/-- Functional heap update. -/
def heapSet (h : Heap) (a : Addr) (obj : Option HeapObj) : Heap :=
  fun a' => if a' = a then obj else h a'

/-- Microarchitectural side-channel leakage events (DOIT constant-time model).
    An attacker observing timing, branch predictors, and data caches observes the
    exact sequence of `LeakEvent`s emitted during execution. -/
inductive LeakEvent where
  | ctOp         (tag : Nat)     -- Constant-time DOIT opcode (data-independent)
  | branch       (taken : Bool)  -- Conditional branch outcome (BTB/PHT leak)
  | memAddr      (addr : Addr)   -- Memory load/store address (D-cache leak)
  | varTimeDiv   (divisor : Int) -- Variable-latency division operand
  | varTimeShift (amount : Int)  -- Non-DOIT variable-time shift amount
  | fnCall (fnId : Nat)    -- External function call
  deriving DecidableEq, Repr

/-- Trap kinds in Low-ZIR operational semantics. -/
inductive TrapKind where
  | divByZero
  | intOverflow
  | memFault
  | useAfterFree
  | callTrap
  deriving DecidableEq, Repr

/-- Low-ZIR instruction set for if-conversion arm analysis.
    Includes BOTH pure trap-free ALU/const/shift/cmp/select instructions AND
    trapping, memory-accessing, Perceus RC-mutating, and call instructions. -/
inductive IrStmt where
  -- Pure, trap-free `i64` instructions permitted in if-conversion arms
  | constI64   (dst : Reg) (imm : Int)
  | add        (dst lhs rhs : Reg)
  | sub        (dst lhs rhs : Reg)
  | mul        (dst lhs rhs : Reg)
  | neg        (dst src : Reg)
  | shl        (dst src amt : Reg)
  | sar        (dst src amt : Reg)
  | shr        (dst src amt : Reg)
  | cmp        (dst lhs rhs : Reg) (cc : CondCode)
  | select     (dst cond tVal fVal : Reg)
  -- Trapping / checked / side-effecting / RC-mutating instructions (MUST be refused)
  | sdiv       (dst lhs rhs : Reg)
  | srem       (dst lhs rhs : Reg)
  | checkedAdd (dst lhs rhs : Reg)
  | checkedSub (dst lhs rhs : Reg)
  | checkedMul (dst lhs rhs : Reg)
  | loadMem    (dst addrReg : Reg)
  | storeMem   (addrReg valReg : Reg)
  | rcDup      (addrReg : Reg)
  | rcDrop     (addrReg : Reg)
  | call       (dst : Reg) (fnId : Nat) (arg : Reg)
  deriving DecidableEq, Repr

/-- Machine-level Low-ZIR state. -/
structure IrState where
  regs  : RegFile
  heap  : Heap
  flags : RFlags

/-- Outcome of executing a Low-ZIR statement or arm, paired with its leakage trace. -/
inductive IrOutcome where
  | ok   (st : IrState) (trace : List LeakEvent)
  | trap (kind : TrapKind) (trace : List LeakEvent)

/-- Maximum number of instructions permitted in an if-conversion arm
    (`X64_IF_CONV_K[#max_arm_insns] = 4` in `if_convert.zed`). -/
def maxArmInsns : Nat := 4

/-- Static purity & trap-freedom opcode gate mirroring `x64_if_op_is_pure_trap_free`
    and `chk_ok` in `zed/backend/x64_full/if_convert.zed`. -/
def stmtIsPureTrapFree : IrStmt → Bool
  | .constI64 .. => true
  | .add ..      => true
  | .sub ..      => true
  | .mul ..      => true
  | .neg ..      => true
  | .shl ..      => true
  | .sar ..      => true
  | .shr ..      => true
  | .cmp ..      => true
  | .select ..   => true
  -- All trapping, checked, memory, RC, and call instructions are strictly refused:
  | .sdiv ..       => false
  | .srem ..       => false
  | .checkedAdd .. => false
  | .checkedSub .. => false
  | .checkedMul .. => false
  | .loadMem ..    => false
  | .storeMem ..   => false
  | .rcDup ..      => false
  | .rcDrop ..     => false
  | .call ..       => false

/-- Static arm gate mirroring `x64_if_arm_is_pure_trap_free` in `if_convert.zed`:
    length `≤ maxArmInsns` (4) and every instruction passes `stmtIsPureTrapFree`. -/
def armIsPureTrapFree (arm : List IrStmt) : Bool :=
  decide (arm.length ≤ maxArmInsns) && arm.all stmtIsPureTrapFree

/-- Destination register written by an `IrStmt` (if any). -/
def stmtWrittenReg : IrStmt → Option Reg
  | .constI64 dst _     => some dst
  | .add dst _ _        => some dst
  | .sub dst _ _        => some dst
  | .mul dst _ _        => some dst
  | .neg dst _          => some dst
  | .shl dst _ _        => some dst
  | .sar dst _ _        => some dst
  | .shr dst _ _        => some dst
  | .cmp dst _ _ _      => some dst
  | .select dst _ _ _   => some dst
  | .sdiv dst _ _       => some dst
  | .srem dst _ _       => some dst
  | .checkedAdd dst _ _ => some dst
  | .checkedSub dst _ _ => some dst
  | .checkedMul dst _ _ => some dst
  | .loadMem dst _      => some dst
  | .storeMem _ _       => none
  | .rcDup _            => none
  | .rcDrop _           => none
  | .call dst _ _       => some dst

/-- Registers read by an `IrStmt`. -/
def stmtReadRegs : IrStmt → List Reg
  | .constI64 _ _       => []
  | .add _ a b          => [a, b]
  | .sub _ a b          => [a, b]
  | .mul _ a b          => [a, b]
  | .neg _ a            => [a]
  | .shl _ a b          => [a, b]
  | .sar _ a b          => [a, b]
  | .shr _ a b          => [a, b]
  | .cmp _ a b _        => [a, b]
  | .select _ c t f     => [c, t, f]
  | .sdiv _ a b         => [a, b]
  | .srem _ a b         => [a, b]
  | .checkedAdd _ a b   => [a, b]
  | .checkedSub _ a b   => [a, b]
  | .checkedMul _ a b   => [a, b]
  | .loadMem _ a        => [a]
  | .storeMem a v       => [a, v]
  | .rcDup a            => [a]
  | .rcDrop a           => [a]
  | .call _ _ a         => [a]

/-- All registers written by an arm. -/
def armWrittenRegs (arm : List IrStmt) : List Reg :=
  arm.filterMap stmtWrittenReg

/-- All registers read by an arm. -/
def armReadRegs (arm : List IrStmt) : List Reg :=
  arm.flatMap stmtReadRegs

/-- Shift helper (masked mod 64, matching x86-64 `shl/sar/shr` 64-bit shift count semantics). -/
def evalShl64 (x amt : Int) : Int :=
  x * (2 ^ (amt.toNat % 64) : Int)

def evalSar64 (x amt : Int) : Int :=
  x / (2 ^ (amt.toNat % 64) : Int)

def evalShr64 (x amt : Int) : Int :=
  Int.ofNat (uval64 x / (2 ^ (amt.toNat % 64)))

/-- Signed 64-bit overflow check for `checkedAdd` / `checkedSub` / `checkedMul`. -/
def fitsI64 (x : Int) : Bool :=
  decide (-(2 ^ 63 : Int) ≤ x ∧ x < (2 ^ 63 : Int))

/-- Deterministic operational semantics of a single Low-ZIR statement,
    producing both the next state (or trap) and its microarchitectural leakage event.
    `doitShift` tracks whether shift instructions run on a non-DOIT target where shift
    amounts leak (`varTimeShift`); under `@cryptosafe` DOIT enforcement, shift amounts
    must be public so the emitted `.varTimeShift` event is identical across low-equivalent
    states. -/
def execStmt (s : IrStmt) (st : IrState) : IrOutcome :=
  match s with
  | .constI64 dst imm =>
    .ok { st with regs := regSet st.regs dst imm } [.ctOp 0]
  | .add dst a b =>
    let v := st.regs a + st.regs b
    .ok { st with regs := regSet st.regs dst v, flags := computeCmpFlags v 0 } [.ctOp 1]
  | .sub dst a b =>
    let v := st.regs a - st.regs b
    .ok { st with regs := regSet st.regs dst v, flags := computeCmpFlags (st.regs a) (st.regs b) } [.ctOp 2]
  | .mul dst a b =>
    let v := st.regs a * st.regs b
    .ok { st with regs := regSet st.regs dst v, flags := computeCmpFlags v 0 } [.ctOp 3]
  | .neg dst a =>
    let v := -(st.regs a)
    .ok { st with regs := regSet st.regs dst v, flags := computeCmpFlags v 0 } [.ctOp 4]
  | .shl dst a b =>
    let amt := st.regs b
    let v := evalShl64 (st.regs a) amt
    .ok { st with regs := regSet st.regs dst v, flags := computeCmpFlags v 0 } [.varTimeShift amt]
  | .sar dst a b =>
    let amt := st.regs b
    let v := evalSar64 (st.regs a) amt
    .ok { st with regs := regSet st.regs dst v, flags := computeCmpFlags v 0 } [.varTimeShift amt]
  | .shr dst a b =>
    let amt := st.regs b
    let v := evalShr64 (st.regs a) amt
    .ok { st with regs := regSet st.regs dst v, flags := computeCmpFlags v 0 } [.varTimeShift amt]
  | .cmp dst a b cc =>
    let fl := computeCmpFlags (st.regs a) (st.regs b)
    let res : Int := if evalFlags cc fl then 1 else 0
    .ok { st with regs := regSet st.regs dst res, flags := fl } [.ctOp 5]
  | .select dst c t f =>
    let fl := computeTestFlags (st.regs c)
    let res := if evalFlags .ne fl then st.regs t else st.regs f
    .ok { st with regs := regSet st.regs dst res, flags := fl } [.ctOp 6]
  | .sdiv dst a b =>
    let bv := st.regs b
    let av := st.regs a
    if bv == 0 then
      .trap .divByZero [.varTimeDiv bv]
    else if av == -(2 ^ 63 : Int) && bv == -1 then
      .trap .intOverflow [.varTimeDiv bv]
    else
      .ok { st with regs := regSet st.regs dst (av / bv) } [.varTimeDiv bv]
  | .srem dst a b =>
    let bv := st.regs b
    let av := st.regs a
    if bv == 0 then
      .trap .divByZero [.varTimeDiv bv]
    else if av == -(2 ^ 63 : Int) && bv == -1 then
      .trap .intOverflow [.varTimeDiv bv]
    else
      .ok { st with regs := regSet st.regs dst (av % bv) } [.varTimeDiv bv]
  | .checkedAdd dst a b =>
    let v := st.regs a + st.regs b
    if fitsI64 v then
      .ok { st with regs := regSet st.regs dst v, flags := computeCmpFlags v 0 } [.ctOp 11]
    else
      .trap .intOverflow [.ctOp 11]
  | .checkedSub dst a b =>
    let v := st.regs a - st.regs b
    if fitsI64 v then
      .ok { st with regs := regSet st.regs dst v, flags := computeCmpFlags v 0 } [.ctOp 12]
    else
      .trap .intOverflow [.ctOp 12]
  | .checkedMul dst a b =>
    let v := st.regs a * st.regs b
    if fitsI64 v then
      .ok { st with regs := regSet st.regs dst v, flags := computeCmpFlags v 0 } [.ctOp 13]
    else
      .trap .intOverflow [.ctOp 13]
  | .loadMem dst addrReg =>
    let a := (st.regs addrReg).toNat
    match st.heap a with
    | some obj =>
      .ok { st with regs := regSet st.regs dst obj.payload } [.memAddr a]
    | none =>
      .trap .memFault [.memAddr a]
  | .storeMem addrReg valReg =>
    let a := (st.regs addrReg).toNat
    match st.heap a with
    | some obj =>
      let obj' := { obj with payload := st.regs valReg }
      .ok { st with heap := heapSet st.heap a (some obj') } [.memAddr a]
    | none =>
      .trap .memFault [.memAddr a]
  | .rcDup addrReg =>
    let a := (st.regs addrReg).toNat
    match st.heap a with
    | some obj =>
      let obj' := { obj with rc := obj.rc.inc }
      .ok { st with heap := heapSet st.heap a (some obj') } [.memAddr a]
    | none =>
      .trap .useAfterFree [.memAddr a]
  | .rcDrop addrReg =>
    let a := (st.regs addrReg).toNat
    match st.heap a with
    | some obj =>
      match obj.rc with
      | .live 0 => .trap .useAfterFree [.memAddr a]
      | _ =>
        let obj' := { obj with rc := obj.rc.dec }
        .ok { st with heap := heapSet st.heap a (some obj') } [.memAddr a]
    | none =>
      .trap .useAfterFree [.memAddr a]
  | .call _ fnId _ =>
    .trap .callTrap [.fnCall fnId]

/-- Multi-step functional operational semantics for an `IrStmt` arm. -/
def execArm : List IrStmt → IrState → IrOutcome
  | [], st => .ok st []
  | s :: rest, st =>
    match execStmt s st with
    | .trap k tr => .trap k tr
    | .ok st1 tr1 =>
      match execArm rest st1 with
      | .trap k tr2 => .trap k (tr1 ++ tr2)
      | .ok st2 tr2 => .ok st2 (tr1 ++ tr2)

/-- Inductive big-step operational semantics relation for Low-ZIR arms. -/
inductive EvalArm : List IrStmt → IrState → IrOutcome → Prop where
  | nil (st : IrState) :
      EvalArm [] st (.ok st [])
  | consTrap (s : IrStmt) (rest : List IrStmt) (st : IrState)
      (k : TrapKind) (tr : List LeakEvent)
      (h : execStmt s st = .trap k tr) :
      EvalArm (s :: rest) st (.trap k tr)
  | consOkTrap (s : IrStmt) (rest : List IrStmt) (st st1 : IrState)
      (k : TrapKind) (tr1 tr2 : List LeakEvent)
      (h1 : execStmt s st = .ok st1 tr1)
      (h2 : EvalArm rest st1 (.trap k tr2)) :
      EvalArm (s :: rest) st (.trap k (tr1 ++ tr2))
  | consOkOk (s : IrStmt) (rest : List IrStmt) (st st1 st2 : IrState)
      (tr1 tr2 : List LeakEvent)
      (h1 : execStmt s st = .ok st1 tr1)
      (h2 : EvalArm rest st1 (.ok st2 tr2)) :
      EvalArm (s :: rest) st (.ok st2 (tr1 ++ tr2))

/-- Exact equivalence between the inductive big-step relation `EvalArm` and `execArm`. -/
theorem evalArm_iff_execArm (arm : List IrStmt) (st : IrState) (out : IrOutcome) :
    EvalArm arm st out ↔ execArm arm st = out := by
  constructor
  · intro h
    induction h with
    | nil st => rfl
    | consTrap s rest st k tr hs => simp [execArm, hs]
    | consOkTrap s rest st st1 k tr1 tr2 hs _ ih => simp [execArm, hs, ih]
    | consOkOk s rest st st1 st2 tr1 tr2 hs _ ih => simp [execArm, hs, ih]
  · intro h
    induction arm generalizing st out with
    | nil =>
      simp [execArm] at h
      subst h
      exact EvalArm.nil st
    | cons s rest ih =>
      simp only [execArm] at h
      cases hs : execStmt s st with
      | trap k tr =>
        simp [hs] at h
        subst h
        exact EvalArm.consTrap s rest st k tr hs
      | ok st1 tr1 =>
        simp [hs] at h
        cases hr : execArm rest st1 with
        | trap k tr2 =>
          simp [hr] at h
          subst h
          exact EvalArm.consOkTrap s rest st st1 k tr1 tr2 hs (ih st1 (.trap k tr2) hr)
        | ok st2 tr2 =>
          simp [hr] at h
          subst h
          exact EvalArm.consOkOk s rest st st1 st2 tr1 tr2 hs (ih st1 (.ok st2 tr2) hr)

/-- Every pure trap-free statement always succeeds without trapping, leaves `heap` untouched,
    and modifies at most `stmtWrittenReg s`. -/
theorem pure_stmt_ok_heap_regs (s : IrStmt) (st : IrState)
    (hp : stmtIsPureTrapFree s = true) :
    ∃ st' tr,
      execStmt s st = .ok st' tr ∧
      st'.heap = st.heap ∧
      (∀ r, stmtWrittenReg s ≠ some r → st'.regs r = st.regs r) := by
  cases s with
  | constI64 dst imm =>
    refine ⟨_, _, rfl, rfl, ?_⟩
    intro r hne
    have hne' : r ≠ dst := fun h => hne (by simp [stmtWrittenReg, h])
    exact regSet_other st.regs dst r imm hne'
  | add dst a b =>
    refine ⟨_, _, rfl, rfl, ?_⟩
    intro r hne
    have hne' : r ≠ dst := fun h => hne (by simp [stmtWrittenReg, h])
    exact regSet_other st.regs dst r _ hne'
  | sub dst a b =>
    refine ⟨_, _, rfl, rfl, ?_⟩
    intro r hne
    have hne' : r ≠ dst := fun h => hne (by simp [stmtWrittenReg, h])
    exact regSet_other st.regs dst r _ hne'
  | mul dst a b =>
    refine ⟨_, _, rfl, rfl, ?_⟩
    intro r hne
    have hne' : r ≠ dst := fun h => hne (by simp [stmtWrittenReg, h])
    exact regSet_other st.regs dst r _ hne'
  | neg dst a =>
    refine ⟨_, _, rfl, rfl, ?_⟩
    intro r hne
    have hne' : r ≠ dst := fun h => hne (by simp [stmtWrittenReg, h])
    exact regSet_other st.regs dst r _ hne'
  | shl dst a b =>
    refine ⟨_, _, rfl, rfl, ?_⟩
    intro r hne
    have hne' : r ≠ dst := fun h => hne (by simp [stmtWrittenReg, h])
    exact regSet_other st.regs dst r _ hne'
  | sar dst a b =>
    refine ⟨_, _, rfl, rfl, ?_⟩
    intro r hne
    have hne' : r ≠ dst := fun h => hne (by simp [stmtWrittenReg, h])
    exact regSet_other st.regs dst r _ hne'
  | shr dst a b =>
    refine ⟨_, _, rfl, rfl, ?_⟩
    intro r hne
    have hne' : r ≠ dst := fun h => hne (by simp [stmtWrittenReg, h])
    exact regSet_other st.regs dst r _ hne'
  | cmp dst a b cc =>
    refine ⟨_, _, rfl, rfl, ?_⟩
    intro r hne
    have hne' : r ≠ dst := fun h => hne (by simp [stmtWrittenReg, h])
    exact regSet_other st.regs dst r _ hne'
  | select dst c t f =>
    refine ⟨_, _, rfl, rfl, ?_⟩
    intro r hne
    have hne' : r ≠ dst := fun h => hne (by simp [stmtWrittenReg, h])
    exact regSet_other st.regs dst r _ hne'
  | sdiv _ _ _       => simp [stmtIsPureTrapFree] at hp
  | srem _ _ _       => simp [stmtIsPureTrapFree] at hp
  | checkedAdd _ _ _ => simp [stmtIsPureTrapFree] at hp
  | checkedSub _ _ _ => simp [stmtIsPureTrapFree] at hp
  | checkedMul _ _ _ => simp [stmtIsPureTrapFree] at hp
  | loadMem _ _      => simp [stmtIsPureTrapFree] at hp
  | storeMem _ _     => simp [stmtIsPureTrapFree] at hp
  | rcDup _          => simp [stmtIsPureTrapFree] at hp
  | rcDrop _         => simp [stmtIsPureTrapFree] at hp
  | call _ _ _       => simp [stmtIsPureTrapFree] at hp

/-- Inductive multi-step theorem: any arm whose instructions all pass `stmtIsPureTrapFree`
    never traps, strictly preserves `heap`, and preserves every register not in `armWrittenRegs`. -/
theorem pure_arm_ok_heap_regs (arm : List IrStmt) (st : IrState)
    (hp : arm.all stmtIsPureTrapFree = true) :
    ∃ st' tr,
      execArm arm st = .ok st' tr ∧
      st'.heap = st.heap ∧
      (∀ r, r ∉ armWrittenRegs arm → st'.regs r = st.regs r) := by
  induction arm generalizing st with
  | nil =>
    exact ⟨st, [], rfl, rfl, fun _ _ => rfl⟩
  | cons s rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hp
    rcases pure_stmt_ok_heap_regs s st hp.1 with ⟨st1, tr1, hs, hheap1, hregs1⟩
    rcases ih st1 hp.2 with ⟨st2, tr2, hrest, hheap2, hregs2⟩
    refine ⟨st2, tr1 ++ tr2, ?_, ?_, ?_⟩
    · simp [execArm, hs, hrest]
    · exact hheap2.trans hheap1
    · intro r hr
      have hr1 : stmtWrittenReg s ≠ some r := by
        intro heq
        apply hr
        simp [armWrittenRegs, List.filterMap, heq]
      have hr2 : r ∉ armWrittenRegs rest := by
        intro hmem
        apply hr
        unfold armWrittenRegs at hmem ⊢
        cases hsw : stmtWrittenReg s with
        | none => simp [List.filterMap, hsw, hmem]
        | some d => simp [List.filterMap, hsw, hmem]
      exact (hregs2 r hr2).trans (hregs1 r hr1)

/-- Corollary for arms passing `armIsPureTrapFree`: guaranteed trap-free, heap-preserving,
    and non-interfering on unwritten registers. -/
theorem armIsPureTrapFree_ok_heap_regs (arm : List IrStmt) (st : IrState)
    (hp : armIsPureTrapFree arm = true) :
    ∃ st' tr,
      execArm arm st = .ok st' tr ∧
      st'.heap = st.heap ∧
      (∀ r, r ∉ armWrittenRegs arm → st'.regs r = st.regs r) := by
  unfold armIsPureTrapFree at hp
  simp only [Bool.and_eq_true] at hp
  exact pure_arm_ok_heap_regs arm st hp.2

/-- Determinism of `execStmt` under register agreement on `stmtReadRegs s`:
    if two states agree on all registers read by a pure statement `s`, then executing `s`
    writes the exact same value to `stmtWrittenReg s`. -/
theorem pure_stmt_depends_only_on_reads (s : IrStmt) (st1 st2 : IrState)
    (hp : stmtIsPureTrapFree s = true)
    (hagree : ∀ r, r ∈ stmtReadRegs s → st1.regs r = st2.regs r) :
    ∀ st1' tr1 st2' tr2,
      execStmt s st1 = .ok st1' tr1 →
      execStmt s st2 = .ok st2' tr2 →
      (∀ d, stmtWrittenReg s = some d → st1'.regs d = st2'.regs d) := by
  intro st1' tr1 st2' tr2 h1 h2 d hd
  cases s with
  | constI64 dst imm =>
    simp [execStmt] at h1 h2
    simp [stmtWrittenReg] at hd
    rcases h1 with ⟨rfl, _⟩; rcases h2 with ⟨rfl, _⟩; subst hd
    simp [regSet]
  | add dst a b =>
    have ha := hagree a (by simp [stmtReadRegs])
    have hb := hagree b (by simp [stmtReadRegs])
    simp [execStmt] at h1 h2; simp [stmtWrittenReg] at hd
    rcases h1 with ⟨rfl, _⟩; rcases h2 with ⟨rfl, _⟩; subst hd
    simp [regSet, ha, hb]
  | sub dst a b =>
    have ha := hagree a (by simp [stmtReadRegs])
    have hb := hagree b (by simp [stmtReadRegs])
    simp [execStmt] at h1 h2; simp [stmtWrittenReg] at hd
    rcases h1 with ⟨rfl, _⟩; rcases h2 with ⟨rfl, _⟩; subst hd
    simp [regSet, ha, hb]
  | mul dst a b =>
    have ha := hagree a (by simp [stmtReadRegs])
    have hb := hagree b (by simp [stmtReadRegs])
    simp [execStmt] at h1 h2; simp [stmtWrittenReg] at hd
    rcases h1 with ⟨rfl, _⟩; rcases h2 with ⟨rfl, _⟩; subst hd
    simp [regSet, ha, hb]
  | neg dst a =>
    have ha := hagree a (by simp [stmtReadRegs])
    simp [execStmt] at h1 h2; simp [stmtWrittenReg] at hd
    rcases h1 with ⟨rfl, _⟩; rcases h2 with ⟨rfl, _⟩; subst hd
    simp [regSet, ha]
  | shl dst a b =>
    have ha := hagree a (by simp [stmtReadRegs])
    have hb := hagree b (by simp [stmtReadRegs])
    simp [execStmt] at h1 h2; simp [stmtWrittenReg] at hd
    rcases h1 with ⟨rfl, _⟩; rcases h2 with ⟨rfl, _⟩; subst hd
    simp [regSet, ha, hb]
  | sar dst a b =>
    have ha := hagree a (by simp [stmtReadRegs])
    have hb := hagree b (by simp [stmtReadRegs])
    simp [execStmt] at h1 h2; simp [stmtWrittenReg] at hd
    rcases h1 with ⟨rfl, _⟩; rcases h2 with ⟨rfl, _⟩; subst hd
    simp [regSet, ha, hb]
  | shr dst a b =>
    have ha := hagree a (by simp [stmtReadRegs])
    have hb := hagree b (by simp [stmtReadRegs])
    simp [execStmt] at h1 h2; simp [stmtWrittenReg] at hd
    rcases h1 with ⟨rfl, _⟩; rcases h2 with ⟨rfl, _⟩; subst hd
    simp [regSet, ha, hb]
  | cmp dst a b cc =>
    have ha := hagree a (by simp [stmtReadRegs])
    have hb := hagree b (by simp [stmtReadRegs])
    simp [execStmt] at h1 h2; simp [stmtWrittenReg] at hd
    rcases h1 with ⟨rfl, _⟩; rcases h2 with ⟨rfl, _⟩; subst hd
    simp [regSet, ha, hb]
  | select dst c t f =>
    have hc := hagree c (by simp [stmtReadRegs])
    have ht := hagree t (by simp [stmtReadRegs])
    have hf := hagree f (by simp [stmtReadRegs])
    simp [execStmt] at h1 h2; simp [stmtWrittenReg] at hd
    rcases h1 with ⟨rfl, _⟩; rcases h2 with ⟨rfl, _⟩; subst hd
    simp [regSet, hc, ht, hf]
  | sdiv _ _ _       => simp [stmtIsPureTrapFree] at hp
  | srem _ _ _       => simp [stmtIsPureTrapFree] at hp
  | checkedAdd _ _ _ => simp [stmtIsPureTrapFree] at hp
  | checkedSub _ _ _ => simp [stmtIsPureTrapFree] at hp
  | checkedMul _ _ _ => simp [stmtIsPureTrapFree] at hp
  | loadMem _ _      => simp [stmtIsPureTrapFree] at hp
  | storeMem _ _     => simp [stmtIsPureTrapFree] at hp
  | rcDup _          => simp [stmtIsPureTrapFree] at hp
  | rcDrop _         => simp [stmtIsPureTrapFree] at hp
  | call _ _ _       => simp [stmtIsPureTrapFree] at hp

/-- Frame-inductive agreement theorem: if two states agree on every register in a set `S`
    containing all registers read by a pure arm `arm`, then executing `arm` on both states
    preserves agreement on `S ∪ armWrittenRegs arm`. -/
theorem pure_arm_preserves_agreement (arm : List IrStmt) (S : Reg → Prop)
    (hp : arm.all stmtIsPureTrapFree = true)
    (hreads : ∀ r, r ∈ armReadRegs arm → S r)
    (st1 st2 : IrState)
    (hagree : ∀ r, S r → st1.regs r = st2.regs r) :
    ∀ st1' tr1 st2' tr2,
      execArm arm st1 = .ok st1' tr1 →
      execArm arm st2 = .ok st2' tr2 →
      ∀ r, (S r ∨ r ∈ armWrittenRegs arm) → st1'.regs r = st2'.regs r := by
  induction arm generalizing S st1 st2 with
  | nil =>
    intro st1' tr1 st2' tr2 h1 h2 r hr
    simp [execArm] at h1 h2
    rcases h1 with ⟨rfl, _⟩; rcases h2 with ⟨rfl, _⟩
    rcases hr with hS | hW
    · exact hagree r hS
    · simp [armWrittenRegs] at hW
  | cons s rest ih =>
    intro st1' tr1 st2' tr2 h1 h2 r hr
    simp only [List.all_cons, Bool.and_eq_true] at hp
    rcases pure_stmt_ok_heap_regs s st1 hp.1 with ⟨m1, t1, hm1, _, hregs1⟩
    rcases pure_stmt_ok_heap_regs s st2 hp.1 with ⟨m2, t2, hm2, _, hregs2⟩
    simp only [execArm, hm1] at h1
    simp only [execArm, hm2] at h2
    cases hrest1 : execArm rest m1 with
    | trap k tr => simp [hrest1] at h1
    | ok f1 tf1 =>
      simp [hrest1] at h1
      cases hrest2 : execArm rest m2 with
      | trap k tr => simp [hrest2] at h2
      | ok f2 tf2 =>
        simp [hrest2] at h2
        rcases h1 with ⟨rfl, _⟩; rcases h2 with ⟨rfl, _⟩
        let S' : Reg → Prop := fun x => S x ∨ stmtWrittenReg s = some x
        have hagree_s : ∀ x, x ∈ stmtReadRegs s → st1.regs x = st2.regs x := by
          intro x hx
          apply hagree x
          apply hreads x
          simp [armReadRegs, hx]
        have hagree_m : ∀ x, S' x → m1.regs x = m2.regs x := by
          intro x hx
          rcases hx with hSx | hWx
          · by_cases hw : stmtWrittenReg s = some x
            · exact pure_stmt_depends_only_on_reads s st1 st2 hp.1 hagree_s m1 t1 m2 t2 hm1 hm2 x hw
            · rw [hregs1 x hw, hregs2 x hw]
              exact hagree x hSx
          · exact pure_stmt_depends_only_on_reads s st1 st2 hp.1 hagree_s m1 t1 m2 t2 hm1 hm2 x hWx
        have hreads_rest : ∀ x, x ∈ armReadRegs rest → S' x := by
          intro x hx
          left
          apply hreads x
          unfold armReadRegs at hx ⊢
          simp [List.flatMap_cons, hx]
        have hr' : S' r ∨ r ∈ armWrittenRegs rest := by
          rcases hr with hSr | hWr
          · exact Or.inl (Or.inl hSr)
          · unfold armWrittenRegs at hWr ⊢
            cases hsw : stmtWrittenReg s with
            | none =>
              simp only [List.filterMap_cons, hsw] at hWr
              exact Or.inr hWr
            | some d =>
              simp only [List.filterMap_cons, hsw, List.mem_cons] at hWr
              rcases hWr with rfl | hrestW
              · exact Or.inl (Or.inr hsw)
              · exact Or.inr hrestW
        exact ih S' hp.2 hreads_rest m1 m2 hagree_m f1 tf1 f2 tf2 hrest1 hrest2 r hr'

/-! ### Explicit Refusal Theorems for Trapping & Side-Effecting Operations -/

theorem arm_refuses_if_contains_impure (arm : List IrStmt) (s : IrStmt)
    (hmem : s ∈ arm) (himpure : stmtIsPureTrapFree s = false) :
    armIsPureTrapFree arm = false := by
  unfold armIsPureTrapFree
  have hall : arm.all stmtIsPureTrapFree = false := by
    cases h : arm.all stmtIsPureTrapFree with
    | false => rfl
    | true =>
      have := List.all_eq_true.mp h s hmem
      rw [himpure] at this
      exact absurd this (by decide)
  simp [hall]

theorem refuses_sdiv (arm : List IrStmt) (d a b : Reg) (h : IrStmt.sdiv d a b ∈ arm) :
    armIsPureTrapFree arm = false :=
  arm_refuses_if_contains_impure arm (.sdiv d a b) h rfl

theorem refuses_srem (arm : List IrStmt) (d a b : Reg) (h : IrStmt.srem d a b ∈ arm) :
    armIsPureTrapFree arm = false :=
  arm_refuses_if_contains_impure arm (.srem d a b) h rfl

theorem refuses_checkedAdd (arm : List IrStmt) (d a b : Reg) (h : IrStmt.checkedAdd d a b ∈ arm) :
    armIsPureTrapFree arm = false :=
  arm_refuses_if_contains_impure arm (.checkedAdd d a b) h rfl

theorem refuses_checkedSub (arm : List IrStmt) (d a b : Reg) (h : IrStmt.checkedSub d a b ∈ arm) :
    armIsPureTrapFree arm = false :=
  arm_refuses_if_contains_impure arm (.checkedSub d a b) h rfl

theorem refuses_checkedMul (arm : List IrStmt) (d a b : Reg) (h : IrStmt.checkedMul d a b ∈ arm) :
    armIsPureTrapFree arm = false :=
  arm_refuses_if_contains_impure arm (.checkedMul d a b) h rfl

theorem refuses_loadMem (arm : List IrStmt) (d a : Reg) (h : IrStmt.loadMem d a ∈ arm) :
    armIsPureTrapFree arm = false :=
  arm_refuses_if_contains_impure arm (.loadMem d a) h rfl

theorem refuses_storeMem (arm : List IrStmt) (a v : Reg) (h : IrStmt.storeMem a v ∈ arm) :
    armIsPureTrapFree arm = false :=
  arm_refuses_if_contains_impure arm (.storeMem a v) h rfl

theorem refuses_rcDup (arm : List IrStmt) (a : Reg) (h : IrStmt.rcDup a ∈ arm) :
    armIsPureTrapFree arm = false :=
  arm_refuses_if_contains_impure arm (.rcDup a) h rfl

theorem refuses_rcDrop (arm : List IrStmt) (a : Reg) (h : IrStmt.rcDrop a ∈ arm) :
    armIsPureTrapFree arm = false :=
  arm_refuses_if_contains_impure arm (.rcDrop a) h rfl

theorem refuses_call (arm : List IrStmt) (d fnId a : Reg) (h : IrStmt.call d fnId a ∈ arm) :
    armIsPureTrapFree arm = false :=
  arm_refuses_if_contains_impure arm (.call d fnId a) h rfl

theorem refuses_overlong_arm (arm : List IrStmt) (hlen : arm.length > maxArmInsns) :
    armIsPureTrapFree arm = false := by
  unfold armIsPureTrapFree
  have hle : ¬ (arm.length ≤ maxArmInsns) := by omega
  simp [hle]

/-! ============================================================================
    Part 3: x86-64 Machine Semantics, `RFLAGS` Preservation, & `cmovcc` Lowering
    ============================================================================ -/

/-- Canonical x86-64 scratch registers used by `x64_lower_if_conv_site` and
    `ifconv_emit_select1` (`zed/backend/x64_full/if_convert.zed`). -/
def scratchRax : Reg := 1000
def scratchRcx : Reg := 1001
def scratchRdx : Reg := 1002
def scratchR10 : Reg := 1010
def scratchR11 : Reg := 1011

/-- Minimal x86-64 instruction set emitted by branchless `cmovcc` if-conversion,
    modeling explicit `RFLAGS` mutation vs preservation on every instruction. -/
inductive X64Inst where
  | movRR      (dst src : Reg)
  | movImm     (dst : Reg) (imm : Int)
  | loadSpill  (dst : Reg) (slot : SpillSlot)
  | storeSpill (slot : SpillSlot) (src : Reg)
  | cmpRR      (lhs rhs : Reg)
  | cmpRI      (lhs : Reg) (imm : Int)
  | testRR     (src : Reg)
  | cmovCC     (cc : CondCode) (dst src : Reg)
  | addRR      (dst src : Reg)
  | subRR      (dst src : Reg)
  | mulRR      (dst src : Reg)
  | negR       (dst : Reg)
  | shlRR      (dst amt : Reg)
  | sarRR      (dst amt : Reg)
  | shrRR      (dst amt : Reg)
  | setCC      (cc : CondCode) (dst : Reg)
  | nop
  deriving DecidableEq, Repr

/-- Spill-slot memory mapping for x86-64 stack frame slots. -/
abbrev SpillMem := SpillSlot → Int

def spillSet (sm : SpillMem) (slot : SpillSlot) (v : Int) : SpillMem :=
  fun s' => if s' = slot then v else sm s'

/-- Concrete x86-64 machine state for lowered branchless `cmovcc` sequences. -/
structure X64State where
  regs   : RegFile
  spills : SpillMem
  heap   : Heap
  flags  : RFlags

/-- Predicate identifying x86-64 instructions that strictly preserve architectural `RFLAGS`.
    Crucially, `movRR`, `movImm`, `loadSpill`, `storeSpill`, `cmovCC`, `setCC`, and `nop`
    NEVER modify `RFLAGS`, whereas `cmpRR`, `cmpRI`, `testRR`, and ALU instructions do. -/
def instPreservesFlags : X64Inst → Bool
  | .movRR ..      => true
  | .movImm ..     => true
  | .loadSpill ..  => true
  | .storeSpill .. => true
  | .cmovCC ..     => true
  | .setCC ..      => true
  | .nop           => true
  | .cmpRR ..      => false
  | .cmpRI ..      => false
  | .testRR ..     => false
  | .addRR ..      => false
  | .subRR ..      => false
  | .mulRR ..      => false
  | .negR ..       => false
  | .shlRR ..      => false
  | .sarRR ..      => false
  | .shrRR ..      => false

/-- Single-step x86-64 operational semantics, returning `(nextState, leakageEvent)`.
    Notice that `cmovCC`, `movRR`, `movImm`, `cmpRR`, `cmpRI`, `testRR`, and `setCC`
    emit ONLY data-independent `.ctOp` leakage events (zero `.branch`, zero `.memAddr`
    on registers). -/
def execX64Inst (ins : X64Inst) (st : X64State) : X64State × LeakEvent :=
  match ins with
  | .movRR dst src =>
    ({ st with regs := regSet st.regs dst (st.regs src) }, .ctOp 100)
  | .movImm dst imm =>
    ({ st with regs := regSet st.regs dst imm }, .ctOp 101)
  | .loadSpill dst slot =>
    ({ st with regs := regSet st.regs dst (st.spills slot) }, .ctOp 102)
  | .storeSpill slot src =>
    ({ st with spills := spillSet st.spills slot (st.regs src) }, .ctOp 103)
  | .cmpRR lhs rhs =>
    ({ st with flags := computeCmpFlags (st.regs lhs) (st.regs rhs) }, .ctOp 104)
  | .cmpRI lhs imm =>
    ({ st with flags := computeCmpFlags (st.regs lhs) imm }, .ctOp 105)
  | .testRR src =>
    ({ st with flags := computeTestFlags (st.regs src) }, .ctOp 106)
  | .cmovCC cc dst src =>
    let v := if evalFlags cc st.flags then st.regs src else st.regs dst
    ({ st with regs := regSet st.regs dst v }, .ctOp 107)
  | .addRR dst src =>
    let v := st.regs dst + st.regs src
    ({ st with regs := regSet st.regs dst v, flags := computeCmpFlags v 0 }, .ctOp 108)
  | .subRR dst src =>
    let v := st.regs dst - st.regs src
    ({ st with regs := regSet st.regs dst v, flags := computeCmpFlags (st.regs dst) (st.regs src) }, .ctOp 109)
  | .mulRR dst src =>
    let v := st.regs dst * st.regs src
    ({ st with regs := regSet st.regs dst v, flags := computeCmpFlags v 0 }, .ctOp 110)
  | .negR dst =>
    let v := -(st.regs dst)
    ({ st with regs := regSet st.regs dst v, flags := computeCmpFlags v 0 }, .ctOp 111)
  | .shlRR dst amt =>
    let a := st.regs amt
    let v := evalShl64 (st.regs dst) a
    ({ st with regs := regSet st.regs dst v, flags := computeCmpFlags v 0 }, .varTimeShift a)
  | .sarRR dst amt =>
    let a := st.regs amt
    let v := evalSar64 (st.regs dst) a
    ({ st with regs := regSet st.regs dst v, flags := computeCmpFlags v 0 }, .varTimeShift a)
  | .shrRR dst amt =>
    let a := st.regs amt
    let v := evalShr64 (st.regs dst) a
    ({ st with regs := regSet st.regs dst v, flags := computeCmpFlags v 0 }, .varTimeShift a)
  | .setCC cc dst =>
    let v : Int := if evalFlags cc st.flags then 1 else 0
    ({ st with regs := regSet st.regs dst v }, .ctOp 112)
  | .nop =>
    (st, .ctOp 113)

/-- Multi-step execution of an x86-64 instruction sequence, accumulating the full
    microarchitectural leakage trace. -/
def execX64Prog : List X64Inst → X64State → X64State × List LeakEvent
  | [], st => (st, [])
  | ins :: rest, st =>
    let (st1, ev) := execX64Inst ins st
    let (st2, evs) := execX64Prog rest st1
    (st2, ev :: evs)

theorem execX64Prog_append (p1 p2 : List X64Inst) (st : X64State) :
    execX64Prog (p1 ++ p2) st =
      let (st1, tr1) := execX64Prog p1 st
      let (st2, tr2) := execX64Prog p2 st1
      (st2, tr1 ++ tr2) := by
  induction p1 generalizing st with
  | nil => rfl
  | cons ins rest ih =>
    simp only [List.cons_append, execX64Prog]
    rw [ih (execX64Inst ins st).1]

/-- Every `X64Inst` in our branchless subset strictly preserves the Perceus heap. -/
theorem execX64Inst_preserves_heap (ins : X64Inst) (st : X64State) :
    (execX64Inst ins st).1.heap = st.heap := by
  cases ins <;> rfl

theorem execX64Prog_preserves_heap (prog : List X64Inst) (st : X64State) :
    (execX64Prog prog st).1.heap = st.heap := by
  induction prog generalizing st with
  | nil => rfl
  | cons ins rest ih =>
    simp only [execX64Prog]
    exact (ih (execX64Inst ins st).1).trans (execX64Inst_preserves_heap ins st)

/-- Single-step `RFLAGS` preservation theorem: any instruction satisfying
    `instPreservesFlags` leaves `st.flags` bit-for-bit unchanged. -/
theorem execX64Inst_preserves_rflags (ins : X64Inst) (st : X64State)
    (hp : instPreservesFlags ins = true) :
    (execX64Inst ins st).1.flags = st.flags := by
  cases ins <;> first | rfl | simp [instPreservesFlags] at hp

/-- Multi-step `RFLAGS` preservation theorem: any sequence of flag-preserving x86-64
    instructions (such as `movRR`, `movImm`, `loadSpill`, `storeSpill`, and arbitrarily
    many `cmovCC` instructions) strictly preserves `RFLAGS`. -/
theorem execX64Prog_preserves_rflags (prog : List X64Inst) (st : X64State)
    (hp : prog.all instPreservesFlags = true) :
    (execX64Prog prog st).1.flags = st.flags := by
  induction prog generalizing st with
  | nil => rfl
  | cons ins rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hp
    simp only [execX64Prog]
    exact (ih (execX64Inst ins st).1 hp.2).trans (execX64Inst_preserves_rflags ins st hp.1)

/-- Corollary: `cmovCC` itself strictly preserves `RFLAGS`. -/
theorem cmovCC_preserves_rflags (cc : CondCode) (dst src : Reg) (st : X64State) :
    (execX64Inst (.cmovCC cc dst src) st).1.flags = st.flags := rfl

/-- Lowering of a single pure `IrStmt` to a flag-free-after-arm x86-64 instruction sequence.
    Notice `select` uses `testRR` + `cmovCC` inside the hoisted arm, which runs strictly
    BEFORE the diamond's `cmp`/`test` instruction! -/
def lowerPureStmt (s : IrStmt) : List X64Inst :=
  match s with
  | .constI64 dst imm => [.movImm dst imm]
  | .add dst a b      => [.movRR scratchRax a, .addRR scratchRax b, .movRR dst scratchRax]
  | .sub dst a b      => [.movRR scratchRax a, .subRR scratchRax b, .movRR dst scratchRax]
  | .mul dst a b      => [.movRR scratchRax a, .mulRR scratchRax b, .movRR dst scratchRax]
  | .neg dst a        => [.movRR scratchRax a, .negR scratchRax, .movRR dst scratchRax]
  | .shl dst a b      => [.movRR scratchRax a, .shlRR scratchRax b, .movRR dst scratchRax]
  | .sar dst a b      => [.movRR scratchRax a, .sarRR scratchRax b, .movRR dst scratchRax]
  | .shr dst a b      => [.movRR scratchRax a, .shrRR scratchRax b, .movRR dst scratchRax]
  | .cmp dst a b cc   => [.cmpRR a b, .setCC cc dst]
  | .select dst c t f => [.movRR scratchRax f, .testRR c, .cmovCC .ne scratchRax t, .movRR dst scratchRax]
  | _                 => []

/-- Lowering of a pure arm slice `[s_0, ..., s_{k-1}]` mirroring `ifconv_lower_arm_slice`. -/
def lowerPureArm (arm : List IrStmt) : List X64Inst :=
  arm.flatMap lowerPureStmt

/-- Predicate stating that no instruction in `arm` reads or writes the reserved scratch
    registers (`scratchRax`, `scratchRcx`, `scratchRdx`, `scratchR10`, `scratchR11`). -/
def isScratchReg (r : Reg) : Bool :=
  r == scratchRax || r == scratchRcx || r == scratchRdx || r == scratchR10 || r == scratchR11

def stmtNoScratch (s : IrStmt) : Prop :=
  (∀ r, r ∈ stmtReadRegs s → isScratchReg r = false) ∧
  (∀ d, stmtWrittenReg s = some d → isScratchReg d = false)

def armNoScratch (arm : List IrStmt) : Prop :=
  ∀ s, s ∈ arm → stmtNoScratch s

theorem reg_ne_scratchRax {r : Reg} (h : isScratchReg r = false) : r ≠ scratchRax := by
  intro heq
  subst heq
  simp [isScratchReg] at h

theorem reg_ne_scratchRcx {r : Reg} (h : isScratchReg r = false) : r ≠ scratchRcx := by
  intro heq
  subst heq
  simp [isScratchReg] at h

theorem reg_ne_scratchRdx {r : Reg} (h : isScratchReg r = false) : r ≠ scratchRdx := by
  intro heq
  subst heq
  simp [isScratchReg] at h

/-- Simulation lemma for a single pure `IrStmt`: lowering `s` with `lowerPureStmt`
    faithfully computes the exact same register values on all non-scratch registers
    as `execStmt s`. -/
theorem lowerPureStmt_simulates (s : IrStmt) (hp : stmtIsPureTrapFree s = true)
    (hns : stmtNoScratch s) (stIr : IrState) (stX64 : X64State)
    (hagree : ∀ r, isScratchReg r = false → stX64.regs r = stIr.regs r) :
    ∀ stIr' trIr,
      execStmt s stIr = .ok stIr' trIr →
      ∀ r, isScratchReg r = false →
        (execX64Prog (lowerPureStmt s) stX64).1.regs r = stIr'.regs r := by
  intro stIr' trIr hs r hr
  rcases hns with ⟨hreadNS, hwriteNS⟩
  cases s with
  | constI64 dst imm =>
    simp [execStmt] at hs
    rcases hs with ⟨rfl, _⟩
    simp [lowerPureStmt, execX64Prog, execX64Inst, regSet]
    by_cases h : r = dst
    · simp [h]
    · simp [h, hagree r hr]
  | add dst a b =>
    have haNS : isScratchReg a = false := hreadNS a (by simp [stmtReadRegs])
    have hbNS : isScratchReg b = false := hreadNS b (by simp [stmtReadRegs])
    have hbNe : b ≠ scratchRax := reg_ne_scratchRax hbNS
    simp [execStmt] at hs
    rcases hs with ⟨rfl, _⟩
    simp only [lowerPureStmt, execX64Prog, execX64Inst]
    by_cases h : r = dst
    · subst h
      simp [regSet, hbNe, hagree a haNS, hagree b hbNS]
    · have hrNe : r ≠ scratchRax := reg_ne_scratchRax hr
      simp [regSet, h, hrNe, hagree r hr]
  | sub dst a b =>
    have haNS : isScratchReg a = false := hreadNS a (by simp [stmtReadRegs])
    have hbNS : isScratchReg b = false := hreadNS b (by simp [stmtReadRegs])
    have hbNe : b ≠ scratchRax := reg_ne_scratchRax hbNS
    simp [execStmt] at hs
    rcases hs with ⟨rfl, _⟩
    simp only [lowerPureStmt, execX64Prog, execX64Inst]
    by_cases h : r = dst
    · subst h
      simp [regSet, hbNe, hagree a haNS, hagree b hbNS]
    · have hrNe : r ≠ scratchRax := reg_ne_scratchRax hr
      simp [regSet, h, hrNe, hagree r hr]
  | mul dst a b =>
    have haNS : isScratchReg a = false := hreadNS a (by simp [stmtReadRegs])
    have hbNS : isScratchReg b = false := hreadNS b (by simp [stmtReadRegs])
    have hbNe : b ≠ scratchRax := reg_ne_scratchRax hbNS
    simp [execStmt] at hs
    rcases hs with ⟨rfl, _⟩
    simp only [lowerPureStmt, execX64Prog, execX64Inst]
    by_cases h : r = dst
    · subst h
      simp [regSet, hbNe, hagree a haNS, hagree b hbNS]
    · have hrNe : r ≠ scratchRax := reg_ne_scratchRax hr
      simp [regSet, h, hrNe, hagree r hr]
  | neg dst a =>
    have haNS : isScratchReg a = false := hreadNS a (by simp [stmtReadRegs])
    simp [execStmt] at hs
    rcases hs with ⟨rfl, _⟩
    simp only [lowerPureStmt, execX64Prog, execX64Inst]
    by_cases h : r = dst
    · subst h
      simp [regSet, hagree a haNS]
    · have hrNe : r ≠ scratchRax := reg_ne_scratchRax hr
      simp [regSet, h, hrNe, hagree r hr]
  | shl dst a b =>
    have haNS : isScratchReg a = false := hreadNS a (by simp [stmtReadRegs])
    have hbNS : isScratchReg b = false := hreadNS b (by simp [stmtReadRegs])
    have hbNe : b ≠ scratchRax := reg_ne_scratchRax hbNS
    simp [execStmt] at hs
    rcases hs with ⟨rfl, _⟩
    simp only [lowerPureStmt, execX64Prog, execX64Inst]
    by_cases h : r = dst
    · subst h
      simp [regSet, hbNe, hagree a haNS, hagree b hbNS]
    · have hrNe : r ≠ scratchRax := reg_ne_scratchRax hr
      simp [regSet, h, hrNe, hagree r hr]
  | sar dst a b =>
    have haNS : isScratchReg a = false := hreadNS a (by simp [stmtReadRegs])
    have hbNS : isScratchReg b = false := hreadNS b (by simp [stmtReadRegs])
    have hbNe : b ≠ scratchRax := reg_ne_scratchRax hbNS
    simp [execStmt] at hs
    rcases hs with ⟨rfl, _⟩
    simp only [lowerPureStmt, execX64Prog, execX64Inst]
    by_cases h : r = dst
    · subst h
      simp [regSet, hbNe, hagree a haNS, hagree b hbNS]
    · have hrNe : r ≠ scratchRax := reg_ne_scratchRax hr
      simp [regSet, h, hrNe, hagree r hr]
  | shr dst a b =>
    have haNS : isScratchReg a = false := hreadNS a (by simp [stmtReadRegs])
    have hbNS : isScratchReg b = false := hreadNS b (by simp [stmtReadRegs])
    have hbNe : b ≠ scratchRax := reg_ne_scratchRax hbNS
    simp [execStmt] at hs
    rcases hs with ⟨rfl, _⟩
    simp only [lowerPureStmt, execX64Prog, execX64Inst]
    by_cases h : r = dst
    · subst h
      simp [regSet, hbNe, hagree a haNS, hagree b hbNS]
    · have hrNe : r ≠ scratchRax := reg_ne_scratchRax hr
      simp [regSet, h, hrNe, hagree r hr]
  | cmp dst a b cc =>
    have haNS : isScratchReg a = false := hreadNS a (by simp [stmtReadRegs])
    have hbNS : isScratchReg b = false := hreadNS b (by simp [stmtReadRegs])
    simp [execStmt] at hs
    rcases hs with ⟨rfl, _⟩
    simp only [lowerPureStmt, execX64Prog, execX64Inst]
    by_cases h : r = dst
    · subst h
      simp [regSet, hagree a haNS, hagree b hbNS]
    · simp [regSet, h, hagree r hr]
  | select dst c t f =>
    have hcNS : isScratchReg c = false := hreadNS c (by simp [stmtReadRegs])
    have htNS : isScratchReg t = false := hreadNS t (by simp [stmtReadRegs])
    have hfNS : isScratchReg f = false := hreadNS f (by simp [stmtReadRegs])
    have hcNe : c ≠ scratchRax := reg_ne_scratchRax hcNS
    have htNe : t ≠ scratchRax := reg_ne_scratchRax htNS
    simp [execStmt] at hs
    rcases hs with ⟨rfl, _⟩
    simp only [lowerPureStmt, execX64Prog, execX64Inst]
    by_cases h : r = dst
    · subst h
      simp [regSet, hcNe, htNe, hagree c hcNS, hagree t htNS, hagree f hfNS]
    · have hrNe : r ≠ scratchRax := reg_ne_scratchRax hr
      simp [regSet, h, hrNe, hagree r hr]
  | sdiv _ _ _       => simp [stmtIsPureTrapFree] at hp
  | srem _ _ _       => simp [stmtIsPureTrapFree] at hp
  | checkedAdd _ _ _ => simp [stmtIsPureTrapFree] at hp
  | checkedSub _ _ _ => simp [stmtIsPureTrapFree] at hp
  | checkedMul _ _ _ => simp [stmtIsPureTrapFree] at hp
  | loadMem _ _      => simp [stmtIsPureTrapFree] at hp
  | storeMem _ _     => simp [stmtIsPureTrapFree] at hp
  | rcDup _          => simp [stmtIsPureTrapFree] at hp
  | rcDrop _         => simp [stmtIsPureTrapFree] at hp
  | call _ _ _       => simp [stmtIsPureTrapFree] at hp

/-- Inductive multi-step simulation theorem for `lowerPureArm`: lowering an entire pure
    arm to x86-64 instructions computes the exact same non-scratch register file as
    `execArm`. -/
theorem lowerPureArm_simulates (arm : List IrStmt)
    (hp : arm.all stmtIsPureTrapFree = true)
    (hns : armNoScratch arm)
    (stIr : IrState) (stX64 : X64State)
    (hagree : ∀ r, isScratchReg r = false → stX64.regs r = stIr.regs r) :
    ∀ stIr' trIr,
      execArm arm stIr = .ok stIr' trIr →
      ∀ r, isScratchReg r = false →
        (execX64Prog (lowerPureArm arm) stX64).1.regs r = stIr'.regs r := by
  induction arm generalizing stIr stX64 with
  | nil =>
    intro stIr' trIr harm r hr
    simp [execArm] at harm
    rcases harm with ⟨rfl, _⟩
    exact hagree r hr
  | cons s rest ih =>
    intro stIr' trIr harm r hr
    simp only [List.all_cons, Bool.and_eq_true] at hp
    rcases pure_stmt_ok_heap_regs s stIr hp.1 with ⟨mIr, t1, hmIr, _, _⟩
    simp only [execArm, hmIr] at harm
    cases hrest : execArm rest mIr with
    | trap k tr => simp [hrest] at harm
    | ok fIr tf =>
      simp [hrest] at harm
      rcases harm with ⟨rfl, _⟩
      have hsNS : stmtNoScratch s := hns s (List.mem_cons_self)
      have hrestNS : armNoScratch rest := fun s' hs' => hns s' (List.mem_cons_of_mem s hs')
      simp only [lowerPureArm, List.flatMap_cons]
      rw [execX64Prog_append]
      have hagree1 : ∀ r', isScratchReg r' = false →
          (execX64Prog (lowerPureStmt s) stX64).1.regs r' = mIr.regs r' :=
        lowerPureStmt_simulates s hp.1 hsNS stIr stX64 hagree mIr t1 hmIr
      exact ih hp.2 hrestNS mIr (execX64Prog (lowerPureStmt s) stX64).1 hagree1 fIr tf hrest r hr

/-! ============================================================================
    Part 4: Register-Allocation Non-Clobber (`SiteRaSafe`) & Diamond Soundness
    ============================================================================ -/

/-- Specification of a 1-target or 2-target CFG diamond site rooted at `br_if`
    (mirroring `X64IfConvSite` in `zed/backend/x64_full/if_convert.zed`). -/
structure DiamondSite where
  cmpLhs     : Reg
  cmpRhs     : Reg
  cc         : CondCode
  thenArm    : List IrStmt
  elseArm    : List IrStmt
  dstX       : Reg
  thenX      : Reg
  elseX      : Reg
  dstY       : Reg
  thenY      : Reg
  elseY      : Reg
  twoTargets : Bool
  cryptosafe : Bool
  deriving DecidableEq, Repr

/-- Original branching diamond operational semantics:
    1. Evaluate `cmp(cmpLhs, cmpRhs)` and `cond = evalFlags cc (computeCmpFlags lhs rhs)`.
    2. Emit `.branch cond` (microarchitecturally visible branch outcome!).
    3. Execute ONLY the taken arm (`thenArm` if `cond`, else `elseArm`).
    4. Commit phi destination(s): `dstX` (and `dstY` when `twoTargets = true`). -/
def evalDiamondBranch (site : DiamondSite) (st : IrState) : IrOutcome :=
  let fl := computeCmpFlags (st.regs site.cmpLhs) (st.regs site.cmpRhs)
  let cond := evalFlags site.cc fl
  if cond then
    match execArm site.thenArm { st with flags := fl } with
    | .trap k tr => .trap k (.branch true :: tr)
    | .ok stT tr =>
      let r1 := regSet stT.regs site.dstX (stT.regs site.thenX)
      let r2 := if site.twoTargets then regSet r1 site.dstY (stT.regs site.thenY) else r1
      .ok { stT with regs := r2 } (.branch true :: tr)
  else
    match execArm site.elseArm { st with flags := fl } with
    | .trap k tr => .trap k (.branch false :: tr)
    | .ok stE tr =>
      let r1 := regSet stE.regs site.dstX (stE.regs site.elseX)
      let r2 := if site.twoTargets then regSet r1 site.dstY (stE.regs site.elseY) else r1
      .ok { stE with regs := r2 } (.branch false :: tr)

/-- Branchless 1-target `cmovcc` select sequence (general non-coalesced path):
    `mov rax, elseX; cmovcc rax, thenX; mov dstX, rax` — strictly `RFLAGS`-preserving! -/
def emitSelect1General (cc : CondCode) (dstX thenX elseX : Reg) : List X64Inst :=
  [.movRR scratchRax elseX, .cmovCC cc scratchRax thenX, .movRR dstX scratchRax]

/-- Branchless 1-target `cmovcc` select sequence (coalesced `dstX == elseX` path in
    `ifconv_emit_select1`): single `cmovcc dstX, thenX`! -/
def emitSelect1CoalescedElse (cc : CondCode) (dstX thenX : Reg) : List X64Inst :=
  [.cmovCC cc dstX thenX]

/-- Branchless 1-target `cmovcc` select sequence (coalesced `dstX == thenX` path in
    `ifconv_emit_select1`): single `cmovcc (invertCC cc) dstX, elseX`! -/
def emitSelect1CoalescedThen (cc : CondCode) (dstX elseX : Reg) : List X64Inst :=
  [.cmovCC (invertCC cc) dstX elseX]

/-- Branchless 2-target `cmovcc` select sequence (`x64_lower_if_conv_site` `num_targets == 2`):
    `mov rax, elseX; cmovcc rax, thenX; mov rcx, elseY; cmovcc rcx, thenY; mov dstX, rax; mov dstY, rcx`.
    Every single instruction after `cmp` is `RFLAGS`-preserving, so the second `cmovcc`
    reads the exact same `RFLAGS` as the first! -/
def emitSelect2 (cc : CondCode) (dstX thenX elseX dstY thenY elseY : Reg) : List X64Inst :=
  [ .movRR scratchRax elseX
  , .cmovCC cc scratchRax thenX
  , .movRR scratchRcx elseY
  , .cmovCC cc scratchRcx thenY
  , .movRR dstX scratchRax
  , .movRR dstY scratchRcx ]

theorem emitSelect1General_preserves_rflags (cc : CondCode) (dstX thenX elseX : Reg) :
    (emitSelect1General cc dstX thenX elseX).all instPreservesFlags = true := rfl

theorem emitSelect1CoalescedElse_preserves_rflags (cc : CondCode) (dstX thenX : Reg) :
    (emitSelect1CoalescedElse cc dstX thenX).all instPreservesFlags = true := rfl

theorem emitSelect1CoalescedThen_preserves_rflags (cc : CondCode) (dstX elseX : Reg) :
    (emitSelect1CoalescedThen cc dstX elseX).all instPreservesFlags = true := rfl

theorem emitSelect2_preserves_rflags (cc : CondCode) (dstX thenX elseX dstY thenY elseY : Reg) :
    (emitSelect2 cc dstX thenX elseX dstY thenY elseY).all instPreservesFlags = true := rfl

/-- Full branchless 1-target diamond lowering (general):
    hoist `thenArm`, hoist `elseArm`, emit `cmpRR cmpLhs cmpRhs`, emit `emitSelect1General`. -/
def lowerDiamond1Target (site : DiamondSite) : List X64Inst :=
  lowerPureArm site.thenArm ++
  lowerPureArm site.elseArm ++
  [.cmpRR site.cmpLhs site.cmpRhs] ++
  emitSelect1General site.cc site.dstX site.thenX site.elseX

/-- Full branchless 1-target diamond lowering (coalesced `dstX == elseX`). -/
def lowerDiamond1CoalescedElse (site : DiamondSite) : List X64Inst :=
  lowerPureArm site.thenArm ++
  lowerPureArm site.elseArm ++
  [.cmpRR site.cmpLhs site.cmpRhs] ++
  emitSelect1CoalescedElse site.cc site.dstX site.thenX

/-- Full branchless 1-target diamond lowering (coalesced `dstX == thenX` with `invertCC`). -/
def lowerDiamond1CoalescedThen (site : DiamondSite) : List X64Inst :=
  lowerPureArm site.thenArm ++
  lowerPureArm site.elseArm ++
  [.cmpRR site.cmpLhs site.cmpRhs] ++
  emitSelect1CoalescedThen site.cc site.dstX site.elseX

/-- Full branchless 2-target diamond lowering (`dstX ≠ dstY`):
    hoist `thenArm`, hoist `elseArm`, emit `cmpRR cmpLhs cmpRhs`, emit `emitSelect2`. -/
def lowerDiamond2Target (site : DiamondSite) : List X64Inst :=
  lowerPureArm site.thenArm ++
  lowerPureArm site.elseArm ++
  [.cmpRR site.cmpLhs site.cmpRhs] ++
  emitSelect2 site.cc site.dstX site.thenX site.elseX site.dstY site.thenY site.elseY

/-- Register-allocation non-clobber precondition mirroring `x64_if_conv_site_ra_safe`
    in `zed/backend/x64_full/if_convert.zed`:
    - Neither arm touches scratch registers; site operands are non-scratch.
    - `thenArm` writes do not clobber `cmpLhs`, `cmpRhs`, `elseX`, `elseY`, or any register
      read by `elseArm`.
    - `elseArm` writes do not clobber `cmpLhs`, `cmpRhs`, `thenX`, `thenY`. -/
structure SiteRaSafe (site : DiamondSite) : Prop where
  thenNoScratch   : armNoScratch site.thenArm
  elseNoScratch   : armNoScratch site.elseArm
  cmpLhsNoScratch : isScratchReg site.cmpLhs = false
  cmpRhsNoScratch : isScratchReg site.cmpRhs = false
  dstXNoScratch   : isScratchReg site.dstX = false
  thenXNoScratch  : isScratchReg site.thenX = false
  elseXNoScratch  : isScratchReg site.elseX = false
  dstYNoScratch   : isScratchReg site.dstY = false
  thenYNoScratch  : isScratchReg site.thenY = false
  elseYNoScratch  : isScratchReg site.elseY = false
  -- `thenArm` writes do not clobber `cmp`, `else` outputs, or `else` reads:
  thenNoClobCmpLhs : site.cmpLhs ∉ armWrittenRegs site.thenArm
  thenNoClobCmpRhs : site.cmpRhs ∉ armWrittenRegs site.thenArm
  thenNoClobElseX  : site.elseX ∉ armWrittenRegs site.thenArm
  thenNoClobElseY  : site.elseY ∉ armWrittenRegs site.thenArm
  thenNoClobElseRd : ∀ r, r ∈ armReadRegs site.elseArm → r ∉ armWrittenRegs site.thenArm
  -- `elseArm` writes do not clobber `cmp` or `then` outputs:
  elseNoClobCmpLhs : site.cmpLhs ∉ armWrittenRegs site.elseArm
  elseNoClobCmpRhs : site.cmpRhs ∉ armWrittenRegs site.elseArm
  elseNoClobThenX  : site.thenX ∉ armWrittenRegs site.elseArm
  elseNoClobThenY  : site.thenY ∉ armWrittenRegs site.elseArm

/-- Helper lemma: executing both hoisted pure arms sequentially in `X64State` computes:
    - `cmpLhs`, `cmpRhs` equal to their initial values,
    - `thenX`, `thenY` equal to their values after executing `thenArm` alone,
    - `elseX`, `elseY` equal to their values after executing `elseArm` alone,
    - every register outside `armWrittenRegs thenArm ∪ armWrittenRegs elseArm` unchanged. -/
theorem hoisted_arms_x64_values (site : DiamondSite)
    (hpT : armIsPureTrapFree site.thenArm = true)
    (hpE : armIsPureTrapFree site.elseArm = true)
    (hRa : SiteRaSafe site)
    (stIr : IrState) (stX64 : X64State)
    (hagree : ∀ r, isScratchReg r = false → stX64.regs r = stIr.regs r) :
    ∃ stT trT stE trE,
      execArm site.thenArm { stIr with flags := computeCmpFlags (stIr.regs site.cmpLhs) (stIr.regs site.cmpRhs) } = .ok stT trT ∧
      execArm site.elseArm { stIr with flags := computeCmpFlags (stIr.regs site.cmpLhs) (stIr.regs site.cmpRhs) } = .ok stE trE ∧
      let stHoist := (execX64Prog (lowerPureArm site.thenArm ++ lowerPureArm site.elseArm) stX64).1
      stHoist.regs site.cmpLhs = stIr.regs site.cmpLhs ∧
      stHoist.regs site.cmpRhs = stIr.regs site.cmpRhs ∧
      stHoist.regs site.thenX = stT.regs site.thenX ∧
      stHoist.regs site.thenY = stT.regs site.thenY ∧
      stHoist.regs site.elseX = stE.regs site.elseX ∧
      stHoist.regs site.elseY = stE.regs site.elseY ∧
      stHoist.heap = stX64.heap ∧
      (∀ r, isScratchReg r = false →
            r ∉ armWrittenRegs site.thenArm →
            r ∉ armWrittenRegs site.elseArm →
            stHoist.regs r = stIr.regs r) := by
  have hpT_all : site.thenArm.all stmtIsPureTrapFree = true := by
    unfold armIsPureTrapFree at hpT; simp only [Bool.and_eq_true] at hpT; exact hpT.2
  have hpE_all : site.elseArm.all stmtIsPureTrapFree = true := by
    unfold armIsPureTrapFree at hpE; simp only [Bool.and_eq_true] at hpE; exact hpE.2
  let st0 := { stIr with flags := computeCmpFlags (stIr.regs site.cmpLhs) (stIr.regs site.cmpRhs) }
  rcases pure_arm_ok_heap_regs site.thenArm st0 hpT_all with ⟨stT, trT, hExecT, _, hUnwT⟩
  rcases pure_arm_ok_heap_regs site.elseArm st0 hpE_all with ⟨stE, trE, hExecE, _, hUnwE⟩
  -- Also run `elseArm` starting from `stT` (simulating sequential hoisting)
  rcases pure_arm_ok_heap_regs site.elseArm stT hpE_all with ⟨stTE, trTE, hExecTE, _, hUnwTE⟩
  refine ⟨stT, trT, stE, trE, hExecT, hExecE, ?_⟩
  -- Step 1: `lowerPureArm thenArm` simulates `execArm thenArm` on `st0`
  have hSimT : ∀ r, isScratchReg r = false →
      (execX64Prog (lowerPureArm site.thenArm) stX64).1.regs r = stT.regs r :=
    lowerPureArm_simulates site.thenArm hpT_all hRa.thenNoScratch st0 stX64 hagree stT trT hExecT
  -- Step 2: `lowerPureArm elseArm` after `thenArm` simulates `execArm elseArm` on `stT`
  have hSimTE : ∀ r, isScratchReg r = false →
      (execX64Prog (lowerPureArm site.thenArm ++ lowerPureArm site.elseArm) stX64).1.regs r =
        stTE.regs r := by
    intro r hr
    rw [execX64Prog_append]
    exact lowerPureArm_simulates site.elseArm hpE_all hRa.elseNoScratch stT
      (execX64Prog (lowerPureArm site.thenArm) stX64).1 hSimT stTE trTE hExecTE r hr
  -- Step 3: `stT` and `st0` agree on all registers read by `elseArm` (plus `elseX`, `elseY`)
  let S : Reg → Prop := fun r => r ∉ armWrittenRegs site.thenArm
  have hAgreeS : ∀ r, S r → stT.regs r = st0.regs r := fun r hr => hUnwT r hr
  have hElseReadsInS : ∀ r, r ∈ armReadRegs site.elseArm → S r := hRa.thenNoClobElseRd
  have hAgreeTE_E : ∀ r, (S r ∨ r ∈ armWrittenRegs site.elseArm) → stTE.regs r = stE.regs r :=
    pure_arm_preserves_agreement site.elseArm S hpE_all hElseReadsInS stT st0 hAgreeS
      stTE trTE stE trE hExecTE hExecE
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- cmpLhs
    rw [hSimTE site.cmpLhs hRa.cmpLhsNoScratch,
        hUnwTE site.cmpLhs hRa.elseNoClobCmpLhs,
        hUnwT site.cmpLhs hRa.thenNoClobCmpLhs]
  · -- cmpRhs
    rw [hSimTE site.cmpRhs hRa.cmpRhsNoScratch,
        hUnwTE site.cmpRhs hRa.elseNoClobCmpRhs,
        hUnwT site.cmpRhs hRa.thenNoClobCmpRhs]
  · -- thenX
    rw [hSimTE site.thenX hRa.thenXNoScratch,
        hUnwTE site.thenX hRa.elseNoClobThenX]
  · -- thenY
    rw [hSimTE site.thenY hRa.thenYNoScratch,
        hUnwTE site.thenY hRa.elseNoClobThenY]
  · -- elseX
    rw [hSimTE site.elseX hRa.elseXNoScratch]
    exact hAgreeTE_E site.elseX (Or.inl hRa.thenNoClobElseX)
  · -- elseY
    rw [hSimTE site.elseY hRa.elseYNoScratch]
    exact hAgreeTE_E site.elseY (Or.inl hRa.thenNoClobElseY)
  · -- heap preserved
    exact execX64Prog_preserves_heap (lowerPureArm site.thenArm ++ lowerPureArm site.elseArm) stX64
  · -- unwritten non-scratch regs preserved
    intro r hr hnt hne
    rw [hSimTE r hr, hUnwTE r hne, hUnwT r hnt]

/-- **Master Theorem 1 (1-Target Diamond If-Conversion Soundness + RFLAGS Preservation)**:
    For any 1-target diamond site whose arms pass `armIsPureTrapFree` and `SiteRaSafe`,
    branchless `lowerDiamond1Target` (`thenArm ++ elseArm ++ [cmp] ++ emitSelect1General`):
    1. Matches `evalDiamondBranch` on `dstX` (both `cond = true` and `cond = false`),
    2. Strictly preserves the Perceus heap (`heap' = stX64.heap`),
    3. Strictly preserves `RFLAGS = computeCmpFlags (stIr.regs cmpLhs) (stIr.regs cmpRhs)`
       across the entire `cmovcc` select sequence and at diamond exit,
    4. Strictly preserves every live-out non-scratch register outside `dstX` and arm-local defs. -/
theorem ifConvert_1target_sound (site : DiamondSite)
    (h1 : site.twoTargets = false)
    (hpT : armIsPureTrapFree site.thenArm = true)
    (hpE : armIsPureTrapFree site.elseArm = true)
    (hRa : SiteRaSafe site)
    (stIr : IrState) (stX64 : X64State)
    (hagree : ∀ r, isScratchReg r = false → stX64.regs r = stIr.regs r) :
    ∃ stB trB,
      evalDiamondBranch site stIr = .ok stB trB ∧
      let stC := (execX64Prog (lowerDiamond1Target site) stX64).1
      stC.regs site.dstX = stB.regs site.dstX ∧
      stC.flags = computeCmpFlags (stIr.regs site.cmpLhs) (stIr.regs site.cmpRhs) ∧
      stC.heap = stX64.heap ∧
      (∀ r, isScratchReg r = false →
            r ≠ site.dstX →
            r ∉ armWrittenRegs site.thenArm →
            r ∉ armWrittenRegs site.elseArm →
            stC.regs r = stB.regs r) := by
  rcases hoisted_arms_x64_values site hpT hpE hRa stIr stX64 hagree with
    ⟨stT, trT, stE, trE, hExecT, hExecE, hLhs, hRhs, hThenX, _, hElseX, _, hHeapH, hUnwH⟩
  let fl := computeCmpFlags (stIr.regs site.cmpLhs) (stIr.regs site.cmpRhs)
  have hThenXNeRax : site.thenX ≠ scratchRax := reg_ne_scratchRax hRa.thenXNoScratch
  have hDstXNeRax : site.dstX ≠ scratchRax := reg_ne_scratchRax hRa.dstXNoScratch
  cases hcond : evalFlags site.cc fl with
  | true =>
    refine ⟨{ stT with regs := regSet stT.regs site.dstX (stT.regs site.thenX) }, .branch true :: trT, ?_, ?_⟩
    · simp [evalDiamondBranch, fl, hcond, hExecT, h1]
    · simp only [lowerDiamond1Target]
      rw [execX64Prog_append, execX64Prog_append]
      simp only [execX64Prog, execX64Inst, emitSelect1General]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [regSet, hLhs, hRhs, fl, hcond, hThenXNeRax, hThenX]
      · simp [hLhs, hRhs]
      · exact hHeapH
      · intro r hr hneD hnt hne
        have hrNeRax : r ≠ scratchRax := reg_ne_scratchRax hr
        have hpT_all : site.thenArm.all stmtIsPureTrapFree = true := by
          unfold armIsPureTrapFree at hpT; simp only [Bool.and_eq_true] at hpT; exact hpT.2
        rcases pure_arm_ok_heap_regs site.thenArm { stIr with flags := fl } hpT_all with
          ⟨stT', trT', hExecT', _, hUnwT'⟩
        rw [hExecT] at hExecT'
        injection hExecT' with hEqT _
        subst hEqT
        simp only [regSet, hneD, hrNeRax, ↓reduceIte]
        rw [hUnwH r hr hnt hne, hUnwT' r hnt]
  | false =>
    refine ⟨{ stE with regs := regSet stE.regs site.dstX (stE.regs site.elseX) }, .branch false :: trE, ?_, ?_⟩
    · simp [evalDiamondBranch, fl, hcond, hExecE, h1]
    · simp only [lowerDiamond1Target]
      rw [execX64Prog_append, execX64Prog_append]
      simp only [execX64Prog, execX64Inst, emitSelect1General]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [regSet, hLhs, hRhs, fl, hcond, hElseX]
      · simp [hLhs, hRhs]
      · exact hHeapH
      · intro r hr hneD hnt hne
        have hrNeRax : r ≠ scratchRax := reg_ne_scratchRax hr
        have hpE_all : site.elseArm.all stmtIsPureTrapFree = true := by
          unfold armIsPureTrapFree at hpE; simp only [Bool.and_eq_true] at hpE; exact hpE.2
        rcases pure_arm_ok_heap_regs site.elseArm { stIr with flags := fl } hpE_all with
          ⟨stE', trE', hExecE', _, hUnwE'⟩
        rw [hExecE] at hExecE'
        injection hExecE' with hEqE _
        subst hEqE
        simp only [regSet, hneD, hrNeRax, ↓reduceIte]
        rw [hUnwH r hr hnt hne, hUnwE' r hne]

/-- **Master Theorem 2 (1-Target Coalesced `dstX == elseX` Soundness)**:
    Single `cmovcc dstX, thenX` directly updates `dstX` in-place with zero scratch moves
    and preserves `RFLAGS` and heap. -/
theorem ifConvert_1target_coalesced_else_sound (site : DiamondSite)
    (h1 : site.twoTargets = false)
    (hCoal : site.dstX = site.elseX)
    (hpT : armIsPureTrapFree site.thenArm = true)
    (hpE : armIsPureTrapFree site.elseArm = true)
    (hRa : SiteRaSafe site)
    (stIr : IrState) (stX64 : X64State)
    (hagree : ∀ r, isScratchReg r = false → stX64.regs r = stIr.regs r) :
    ∃ stB trB,
      evalDiamondBranch site stIr = .ok stB trB ∧
      let stC := (execX64Prog (lowerDiamond1CoalescedElse site) stX64).1
      stC.regs site.dstX = stB.regs site.dstX ∧
      stC.flags = computeCmpFlags (stIr.regs site.cmpLhs) (stIr.regs site.cmpRhs) ∧
      stC.heap = stX64.heap := by
  rcases hoisted_arms_x64_values site hpT hpE hRa stIr stX64 hagree with
    ⟨stT, trT, stE, trE, hExecT, hExecE, hLhs, hRhs, hThenX, _, hElseX, _, hHeapH, _⟩
  let fl := computeCmpFlags (stIr.regs site.cmpLhs) (stIr.regs site.cmpRhs)
  cases hcond : evalFlags site.cc fl with
  | true =>
    refine ⟨{ stT with regs := regSet stT.regs site.dstX (stT.regs site.thenX) }, .branch true :: trT, ?_, ?_⟩
    · simp [evalDiamondBranch, fl, hcond, hExecT, h1]
    · simp only [lowerDiamond1CoalescedElse]
      rw [execX64Prog_append, execX64Prog_append]
      simp [execX64Prog, execX64Inst, emitSelect1CoalescedElse, regSet, hLhs, hRhs, fl, hcond, hThenX, hHeapH]
  | false =>
    refine ⟨{ stE with regs := regSet stE.regs site.dstX (stE.regs site.elseX) }, .branch false :: trE, ?_, ?_⟩
    · simp [evalDiamondBranch, fl, hcond, hExecE, h1]
    · simp only [lowerDiamond1CoalescedElse]
      rw [execX64Prog_append, execX64Prog_append]
      simp [execX64Prog, execX64Inst, emitSelect1CoalescedElse, regSet, hLhs, hRhs, fl, hcond, hCoal, hElseX, hHeapH]

/-- **Master Theorem 3 (1-Target Coalesced `dstX == thenX` with `invertCC` Soundness)**:
    Single `cmovcc (invertCC cc) dstX, elseX` uses `evalFlags_invertCC` to select `elseX`
    when `cond = false` and retain `dstX (= thenX)` when `cond = true`, preserving `RFLAGS`. -/
theorem ifConvert_1target_coalesced_then_sound (site : DiamondSite)
    (h1 : site.twoTargets = false)
    (hCoal : site.dstX = site.thenX)
    (hpT : armIsPureTrapFree site.thenArm = true)
    (hpE : armIsPureTrapFree site.elseArm = true)
    (hRa : SiteRaSafe site)
    (stIr : IrState) (stX64 : X64State)
    (hagree : ∀ r, isScratchReg r = false → stX64.regs r = stIr.regs r) :
    ∃ stB trB,
      evalDiamondBranch site stIr = .ok stB trB ∧
      let stC := (execX64Prog (lowerDiamond1CoalescedThen site) stX64).1
      stC.regs site.dstX = stB.regs site.dstX ∧
      stC.flags = computeCmpFlags (stIr.regs site.cmpLhs) (stIr.regs site.cmpRhs) ∧
      stC.heap = stX64.heap := by
  rcases hoisted_arms_x64_values site hpT hpE hRa stIr stX64 hagree with
    ⟨stT, trT, stE, trE, hExecT, hExecE, hLhs, hRhs, hThenX, _, hElseX, _, hHeapH, _⟩
  let fl := computeCmpFlags (stIr.regs site.cmpLhs) (stIr.regs site.cmpRhs)
  have hInv := evalFlags_invertCC site.cc fl
  cases hcond : evalFlags site.cc fl with
  | true =>
    have hInvF : evalFlags (invertCC site.cc) fl = false := by rw [hInv, hcond]; rfl
    refine ⟨{ stT with regs := regSet stT.regs site.dstX (stT.regs site.thenX) }, .branch true :: trT, ?_, ?_⟩
    · simp [evalDiamondBranch, fl, hcond, hExecT, h1]
    · simp only [lowerDiamond1CoalescedThen]
      rw [execX64Prog_append, execX64Prog_append]
      simp [execX64Prog, execX64Inst, emitSelect1CoalescedThen, regSet, hLhs, hRhs, fl, hInvF, hCoal, hThenX, hHeapH]
  | false =>
    have hInvT : evalFlags (invertCC site.cc) fl = true := by rw [hInv, hcond]; rfl
    refine ⟨{ stE with regs := regSet stE.regs site.dstX (stE.regs site.elseX) }, .branch false :: trE, ?_, ?_⟩
    · simp [evalDiamondBranch, fl, hcond, hExecE, h1]
    · simp only [lowerDiamond1CoalescedThen]
      rw [execX64Prog_append, execX64Prog_append]
      simp [execX64Prog, execX64Inst, emitSelect1CoalescedThen, regSet, hLhs, hRhs, fl, hInvT, hElseX, hHeapH]

/-- **Master Theorem 4 (2-Target Dual-`cmovcc` Diamond Soundness + RFLAGS Preservation)**:
    For any 2-target diamond (`dstX ≠ dstY`), `lowerDiamond2Target` evaluates both arms,
    emits a single `cmpRR`, and executes two consecutive `cmovCC` instructions via
    `scratchRax` and `scratchRcx`. Because the first `cmovCC` and `movRR scratchRcx, elseY`
    strictly preserve `RFLAGS`, the second `cmovCC` observes the exact same `RFLAGS`, and
    both `dstX` and `dstY` match `evalDiamondBranch`. -/
theorem ifConvert_2target_sound (site : DiamondSite)
    (h2 : site.twoTargets = true)
    (hNeDst : site.dstX ≠ site.dstY)
    (hpT : armIsPureTrapFree site.thenArm = true)
    (hpE : armIsPureTrapFree site.elseArm = true)
    (hRa : SiteRaSafe site)
    (stIr : IrState) (stX64 : X64State)
    (hagree : ∀ r, isScratchReg r = false → stX64.regs r = stIr.regs r) :
    ∃ stB trB,
      evalDiamondBranch site stIr = .ok stB trB ∧
      let stC := (execX64Prog (lowerDiamond2Target site) stX64).1
      stC.regs site.dstX = stB.regs site.dstX ∧
      stC.regs site.dstY = stB.regs site.dstY ∧
      stC.flags = computeCmpFlags (stIr.regs site.cmpLhs) (stIr.regs site.cmpRhs) ∧
      stC.heap = stX64.heap ∧
      (∀ r, isScratchReg r = false →
            r ≠ site.dstX →
            r ≠ site.dstY →
            r ∉ armWrittenRegs site.thenArm →
            r ∉ armWrittenRegs site.elseArm →
            stC.regs r = stB.regs r) := by
  rcases hoisted_arms_x64_values site hpT hpE hRa stIr stX64 hagree with
    ⟨stT, trT, stE, trE, hExecT, hExecE, hLhs, hRhs, hThenX, hThenY, hElseX, hElseY, hHeapH, hUnwH⟩
  let fl := computeCmpFlags (stIr.regs site.cmpLhs) (stIr.regs site.cmpRhs)
  have hThenXNeRax : site.thenX ≠ scratchRax := reg_ne_scratchRax hRa.thenXNoScratch
  have hElseYNeRax : site.elseY ≠ scratchRax := reg_ne_scratchRax hRa.elseYNoScratch
  have hThenYNeRax : site.thenY ≠ scratchRax := reg_ne_scratchRax hRa.thenYNoScratch
  have hThenYNeRcx : site.thenY ≠ scratchRcx := reg_ne_scratchRcx hRa.thenYNoScratch
  have hDstXNeRax : site.dstX ≠ scratchRax := reg_ne_scratchRax hRa.dstXNoScratch
  have hRcxNeDstX : scratchRcx ≠ site.dstX := Ne.symm (reg_ne_scratchRcx hRa.dstXNoScratch)
  have hDstYNeRax : site.dstY ≠ scratchRax := reg_ne_scratchRax hRa.dstYNoScratch
  have hDstYNeRcx : site.dstY ≠ scratchRcx := reg_ne_scratchRcx hRa.dstYNoScratch
  have hRaxNeRcx : scratchRax ≠ scratchRcx := by decide
  have hRcxNeRax : scratchRcx ≠ scratchRax := by decide
  cases hcond : evalFlags site.cc fl with
  | true =>
    refine ⟨{ stT with regs := regSet (regSet stT.regs site.dstX (stT.regs site.thenX)) site.dstY (stT.regs site.thenY) },
            .branch true :: trT, ?_, ?_⟩
    · simp [evalDiamondBranch, fl, hcond, hExecT, h2]
    · simp only [lowerDiamond2Target]
      rw [execX64Prog_append, execX64Prog_append]
      simp only [execX64Prog, execX64Inst, emitSelect2]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [regSet, hNeDst, hRaxNeRcx, hThenXNeRax, hLhs, hRhs, fl, hcond, hThenX]
      · simp [regSet, hRcxNeDstX, hThenYNeRax, hThenYNeRcx, hLhs, hRhs, fl, hcond, hThenY]
      · simp [hLhs, hRhs]
      · exact hHeapH
      · intro r hr hneX hneY hnt hne
        have hrNeRax : r ≠ scratchRax := reg_ne_scratchRax hr
        have hrNeRcx : r ≠ scratchRcx := reg_ne_scratchRcx hr
        have hpT_all : site.thenArm.all stmtIsPureTrapFree = true := by
          unfold armIsPureTrapFree at hpT; simp only [Bool.and_eq_true] at hpT; exact hpT.2
        rcases pure_arm_ok_heap_regs site.thenArm { stIr with flags := fl } hpT_all with
          ⟨stT', trT', hExecT', _, hUnwT'⟩
        rw [hExecT] at hExecT'
        injection hExecT' with hEqT _
        subst hEqT
        simp only [regSet, hneX, hneY, hrNeRax, hrNeRcx, ↓reduceIte]
        rw [hUnwH r hr hnt hne, hUnwT' r hnt]
  | false =>
    refine ⟨{ stE with regs := regSet (regSet stE.regs site.dstX (stE.regs site.elseX)) site.dstY (stE.regs site.elseY) },
            .branch false :: trE, ?_, ?_⟩
    · simp [evalDiamondBranch, fl, hcond, hExecE, h2]
    · simp only [lowerDiamond2Target]
      rw [execX64Prog_append, execX64Prog_append]
      simp only [execX64Prog, execX64Inst, emitSelect2]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [regSet, hNeDst, hRaxNeRcx, hLhs, hRhs, fl, hcond, hElseX]
      · simp [regSet, hRcxNeDstX, hElseYNeRax, hLhs, hRhs, fl, hcond, hElseY]
      · simp [hLhs, hRhs]
      · exact hHeapH
      · intro r hr hneX hneY hnt hne
        have hrNeRax : r ≠ scratchRax := reg_ne_scratchRax hr
        have hrNeRcx : r ≠ scratchRcx := reg_ne_scratchRcx hr
        have hpE_all : site.elseArm.all stmtIsPureTrapFree = true := by
          unfold armIsPureTrapFree at hpE; simp only [Bool.and_eq_true] at hpE; exact hpE.2
        rcases pure_arm_ok_heap_regs site.elseArm { stIr with flags := fl } hpE_all with
          ⟨stE', trE', hExecE', _, hUnwE'⟩
        rw [hExecE] at hExecE'
        injection hExecE' with hEqE _
        subst hEqE
        simp only [regSet, hneX, hneY, hrNeRax, hrNeRcx, ↓reduceIte]
        rw [hUnwH r hr hnt hne, hUnwE' r hne]

/-- **Corollary (1-Arm `if-then` Soundness)**:
    Specializing `ifConvert_1target_coalesced_else_sound` to `elseArm = []` and `elseX = dstX`
    proves soundness of 1-arm `if c { x = A }` lowering into `A; cmp; cmovcc x, thenX`. -/
theorem ifConvert_1arm_sound (site : DiamondSite)
    (h1 : site.twoTargets = false)
    (hEmptyElse : site.elseArm = [])
    (hElseIsDst : site.dstX = site.elseX)
    (hpT : armIsPureTrapFree site.thenArm = true)
    (hRa : SiteRaSafe site)
    (stIr : IrState) (stX64 : X64State)
    (hagree : ∀ r, isScratchReg r = false → stX64.regs r = stIr.regs r) :
    ∃ stB trB,
      evalDiamondBranch site stIr = .ok stB trB ∧
      let stC := (execX64Prog (lowerDiamond1CoalescedElse site) stX64).1
      stC.regs site.dstX = stB.regs site.dstX ∧
      stC.flags = computeCmpFlags (stIr.regs site.cmpLhs) (stIr.regs site.cmpRhs) ∧
      stC.heap = stX64.heap := by
  have hpE : armIsPureTrapFree site.elseArm = true := by
    rw [hEmptyElse]; rfl
  exact ifConvert_1target_coalesced_else_sound site h1 hElseIsDst hpT hpE hRa stIr stX64 hagree

/-! ============================================================================
    Part 5: `@cryptosafe` Constant-Time Non-Interference (DOIT Leakage Model)
    ============================================================================ -/

/-- Security sensitivity level for `@cryptosafe` constant-time information flow. -/
inductive SecLevel where
  | pub
  | secret
  deriving DecidableEq, Repr

/-- Join in the two-point security lattice (`pub ⊑ secret`). -/
def SecLevel.join : SecLevel → SecLevel → SecLevel
  | .pub, .pub => .pub
  | _, _       => .secret

/-- Taint environment assigning a security level to every register. -/
abbrev TaintEnv := Reg → SecLevel

def taintSet (t : TaintEnv) (r : Reg) (lvl : SecLevel) : TaintEnv :=
  fun r' => if r' = r then lvl else t r'

/-- Low-equivalence of two x86-64 states: they agree on every `.pub` non-scratch register
    and on the heap, while `.secret` registers (including secret branch conditions or
    secret cryptographic keys/limbs) may hold arbitrary distinct values. -/
def LowEquivX64 (taint : TaintEnv) (s1 s2 : X64State) : Prop :=
  (∀ r, isScratchReg r = false → taint r = .pub → s1.regs r = s2.regs r) ∧
  s1.heap = s2.heap

/-- `@cryptosafe` DOIT legality check for a single `IrStmt`, mirroring `doit_ok` in
    `zed/backend/x64_full/if_convert.zed`:
    - Must be pure & trap-free (`stmtIsPureTrapFree s = true`), AND
    - For any shift opcode (`shl`/`sar`/`shr`), the shift-amount operand `amt` MUST be `.pub`
      (mirroring `gi(fn.secret, gi(fn.a1, idx, -1), 0) == 0`). -/
def stmtCryptoSafe (taint : TaintEnv) (s : IrStmt) : Bool :=
  stmtIsPureTrapFree s &&
  match s with
  | .shl _ _ amt => taint amt == .pub
  | .sar _ _ amt => taint amt == .pub
  | .shr _ _ amt => taint amt == .pub
  | _            => true

/-- Sound taint-propagation transfer function for a single pure `IrStmt`. -/
def taintStepStmt (taint : TaintEnv) (s : IrStmt) : TaintEnv :=
  match s with
  | .constI64 dst _    => taintSet taint dst .pub
  | .add dst a b       => taintSet taint dst ((taint a).join (taint b))
  | .sub dst a b       => taintSet taint dst ((taint a).join (taint b))
  | .mul dst a b       => taintSet taint dst ((taint a).join (taint b))
  | .neg dst a         => taintSet taint dst (taint a)
  | .shl dst a b       => taintSet taint dst ((taint a).join (taint b))
  | .sar dst a b       => taintSet taint dst ((taint a).join (taint b))
  | .shr dst a b       => taintSet taint dst ((taint a).join (taint b))
  | .cmp dst a b _     => taintSet taint dst ((taint a).join (taint b))
  | .select dst c t f  => taintSet taint dst ((taint c).join ((taint t).join (taint f)))
  | _                  => taint

/-- Arm-level `@cryptosafe` DOIT check with sound forward taint propagation. -/
def armCryptoSafe : TaintEnv → List IrStmt → Bool
  | _, [] => true
  | taint, s :: rest => stmtCryptoSafe taint s && armCryptoSafe (taintStepStmt taint s) rest

/-- Taint environment resulting from executing `arm`. -/
def taintAfterArm : TaintEnv → List IrStmt → TaintEnv
  | taint, []        => taint
  | taint, s :: rest => taintAfterArm (taintStepStmt taint s) rest

theorem SecLevel.join_eq_pub {a b : SecLevel} (h : a.join b = .pub) :
    a = .pub ∧ b = .pub := by
  cases a <;> cases b <;> simp [SecLevel.join] at h <;> exact ⟨rfl, rfl⟩

/-- Single-statement DOIT constant-time non-interference:
    lowering a `@cryptosafe` statement emits **bit-for-bit identical leakage traces** on any
    two low-equivalent states `s1, s2` and preserves `LowEquivX64` under `taintStepStmt`. -/
theorem lowerPureStmt_ct_noninterference (taint : TaintEnv) (s : IrStmt)
    (hcs : stmtCryptoSafe taint s = true) (hns : stmtNoScratch s)
    (s1 s2 : X64State) (hlow : LowEquivX64 taint s1 s2) :
    (execX64Prog (lowerPureStmt s) s1).2 = (execX64Prog (lowerPureStmt s) s2).2 ∧
    LowEquivX64 (taintStepStmt taint s)
      (execX64Prog (lowerPureStmt s) s1).1
      (execX64Prog (lowerPureStmt s) s2).1 := by
  rcases hlow with ⟨hreg, hheap⟩
  rcases hns with ⟨hreadNS, _⟩
  cases s with
  | constI64 dst imm =>
    refine ⟨rfl, ?_, hheap⟩
    intro r hr hpub
    simp only [lowerPureStmt, execX64Prog, execX64Inst, regSet]
    by_cases h : r = dst
    · simp [h]
    · simp only [taintStepStmt, taintSet, h, ↓reduceIte] at hpub
      simp [h, hreg r hr hpub]
  | add dst a b =>
    have haNS := hreadNS a (by simp [stmtReadRegs])
    have hbNS := hreadNS b (by simp [stmtReadRegs])
    have hbNe : b ≠ scratchRax := reg_ne_scratchRax hbNS
    refine ⟨rfl, ?_, hheap⟩
    intro r hr hpub
    simp only [lowerPureStmt, execX64Prog, execX64Inst]
    by_cases h : r = dst
    · subst h
      simp only [taintStepStmt, taintSet, ↓reduceIte] at hpub
      rcases SecLevel.join_eq_pub hpub with ⟨haP, hbP⟩
      simp [regSet, hbNe, hreg a haNS haP, hreg b hbNS hbP]
    · simp only [taintStepStmt, taintSet, h, ↓reduceIte] at hpub
      have hrNe : r ≠ scratchRax := reg_ne_scratchRax hr
      simp [regSet, h, hrNe, hreg r hr hpub]
  | sub dst a b =>
    have haNS := hreadNS a (by simp [stmtReadRegs])
    have hbNS := hreadNS b (by simp [stmtReadRegs])
    have hbNe : b ≠ scratchRax := reg_ne_scratchRax hbNS
    refine ⟨rfl, ?_, hheap⟩
    intro r hr hpub
    simp only [lowerPureStmt, execX64Prog, execX64Inst]
    by_cases h : r = dst
    · subst h
      simp only [taintStepStmt, taintSet, ↓reduceIte] at hpub
      rcases SecLevel.join_eq_pub hpub with ⟨haP, hbP⟩
      simp [regSet, hbNe, hreg a haNS haP, hreg b hbNS hbP]
    · simp only [taintStepStmt, taintSet, h, ↓reduceIte] at hpub
      have hrNe : r ≠ scratchRax := reg_ne_scratchRax hr
      simp [regSet, h, hrNe, hreg r hr hpub]
  | mul dst a b =>
    have haNS := hreadNS a (by simp [stmtReadRegs])
    have hbNS := hreadNS b (by simp [stmtReadRegs])
    have hbNe : b ≠ scratchRax := reg_ne_scratchRax hbNS
    refine ⟨rfl, ?_, hheap⟩
    intro r hr hpub
    simp only [lowerPureStmt, execX64Prog, execX64Inst]
    by_cases h : r = dst
    · subst h
      simp only [taintStepStmt, taintSet, ↓reduceIte] at hpub
      rcases SecLevel.join_eq_pub hpub with ⟨haP, hbP⟩
      simp [regSet, hbNe, hreg a haNS haP, hreg b hbNS hbP]
    · simp only [taintStepStmt, taintSet, h, ↓reduceIte] at hpub
      have hrNe : r ≠ scratchRax := reg_ne_scratchRax hr
      simp [regSet, h, hrNe, hreg r hr hpub]
  | neg dst a =>
    have haNS := hreadNS a (by simp [stmtReadRegs])
    refine ⟨rfl, ?_, hheap⟩
    intro r hr hpub
    simp only [lowerPureStmt, execX64Prog, execX64Inst]
    by_cases h : r = dst
    · subst h
      simp only [taintStepStmt, taintSet, ↓reduceIte] at hpub
      simp [regSet, hreg a haNS hpub]
    · simp only [taintStepStmt, taintSet, h, ↓reduceIte] at hpub
      have hrNe : r ≠ scratchRax := reg_ne_scratchRax hr
      simp [regSet, h, hrNe, hreg r hr hpub]
  | shl dst a b =>
    have haNS := hreadNS a (by simp [stmtReadRegs])
    have hbNS := hreadNS b (by simp [stmtReadRegs])
    have hbNe : b ≠ scratchRax := reg_ne_scratchRax hbNS
    have hbPub : taint b = .pub := by
      simp [stmtCryptoSafe, stmtIsPureTrapFree] at hcs
      exact hcs
    have hbEq : s1.regs b = s2.regs b := hreg b hbNS hbPub
    refine ⟨?_, ?_, hheap⟩
    · simp [lowerPureStmt, execX64Prog, execX64Inst, regSet, hbNe, hbEq]
    · intro r hr hpub
      simp only [lowerPureStmt, execX64Prog, execX64Inst]
      by_cases h : r = dst
      · subst h
        simp only [taintStepStmt, taintSet, ↓reduceIte] at hpub
        rcases SecLevel.join_eq_pub hpub with ⟨haP, hbP⟩
        simp [regSet, hbNe, hreg a haNS haP, hreg b hbNS hbP]
      · simp only [taintStepStmt, taintSet, h, ↓reduceIte] at hpub
        have hrNe : r ≠ scratchRax := reg_ne_scratchRax hr
        simp [regSet, h, hrNe, hreg r hr hpub]
  | sar dst a b =>
    have haNS := hreadNS a (by simp [stmtReadRegs])
    have hbNS := hreadNS b (by simp [stmtReadRegs])
    have hbNe : b ≠ scratchRax := reg_ne_scratchRax hbNS
    have hbPub : taint b = .pub := by
      simp [stmtCryptoSafe, stmtIsPureTrapFree] at hcs
      exact hcs
    have hbEq : s1.regs b = s2.regs b := hreg b hbNS hbPub
    refine ⟨?_, ?_, hheap⟩
    · simp [lowerPureStmt, execX64Prog, execX64Inst, regSet, hbNe, hbEq]
    · intro r hr hpub
      simp only [lowerPureStmt, execX64Prog, execX64Inst]
      by_cases h : r = dst
      · subst h
        simp only [taintStepStmt, taintSet, ↓reduceIte] at hpub
        rcases SecLevel.join_eq_pub hpub with ⟨haP, hbP⟩
        simp [regSet, hbNe, hreg a haNS haP, hreg b hbNS hbP]
      · simp only [taintStepStmt, taintSet, h, ↓reduceIte] at hpub
        have hrNe : r ≠ scratchRax := reg_ne_scratchRax hr
        simp [regSet, h, hrNe, hreg r hr hpub]
  | shr dst a b =>
    have haNS := hreadNS a (by simp [stmtReadRegs])
    have hbNS := hreadNS b (by simp [stmtReadRegs])
    have hbNe : b ≠ scratchRax := reg_ne_scratchRax hbNS
    have hbPub : taint b = .pub := by
      simp [stmtCryptoSafe, stmtIsPureTrapFree] at hcs
      exact hcs
    have hbEq : s1.regs b = s2.regs b := hreg b hbNS hbPub
    refine ⟨?_, ?_, hheap⟩
    · simp [lowerPureStmt, execX64Prog, execX64Inst, regSet, hbNe, hbEq]
    · intro r hr hpub
      simp only [lowerPureStmt, execX64Prog, execX64Inst]
      by_cases h : r = dst
      · subst h
        simp only [taintStepStmt, taintSet, ↓reduceIte] at hpub
        rcases SecLevel.join_eq_pub hpub with ⟨haP, hbP⟩
        simp [regSet, hbNe, hreg a haNS haP, hreg b hbNS hbP]
      · simp only [taintStepStmt, taintSet, h, ↓reduceIte] at hpub
        have hrNe : r ≠ scratchRax := reg_ne_scratchRax hr
        simp [regSet, h, hrNe, hreg r hr hpub]
  | cmp dst a b cc =>
    have haNS := hreadNS a (by simp [stmtReadRegs])
    have hbNS := hreadNS b (by simp [stmtReadRegs])
    refine ⟨rfl, ?_, hheap⟩
    intro r hr hpub
    simp only [lowerPureStmt, execX64Prog, execX64Inst]
    by_cases h : r = dst
    · subst h
      simp only [taintStepStmt, taintSet, ↓reduceIte] at hpub
      rcases SecLevel.join_eq_pub hpub with ⟨haP, hbP⟩
      simp [regSet, hreg a haNS haP, hreg b hbNS hbP]; rfl
    · simp only [taintStepStmt, taintSet, h, ↓reduceIte] at hpub
      simp [regSet, h, hreg r hr hpub]
  | select dst c t f =>
    have hcNS := hreadNS c (by simp [stmtReadRegs])
    have htNS := hreadNS t (by simp [stmtReadRegs])
    have hfNS := hreadNS f (by simp [stmtReadRegs])
    have hcNe : c ≠ scratchRax := reg_ne_scratchRax hcNS
    have htNe : t ≠ scratchRax := reg_ne_scratchRax htNS
    refine ⟨rfl, ?_, hheap⟩
    intro r hr hpub
    simp only [lowerPureStmt, execX64Prog, execX64Inst]
    by_cases h : r = dst
    · subst h
      simp only [taintStepStmt, taintSet, ↓reduceIte] at hpub
      rcases SecLevel.join_eq_pub hpub with ⟨hcP, htfP⟩
      rcases SecLevel.join_eq_pub htfP with ⟨htP, hfP⟩
      simp [regSet, hcNe, htNe, hreg c hcNS hcP, hreg t htNS htP, hreg f hfNS hfP]
    · simp only [taintStepStmt, taintSet, h, ↓reduceIte] at hpub
      have hrNe : r ≠ scratchRax := reg_ne_scratchRax hr
      simp [regSet, h, hrNe, hreg r hr hpub]
  | sdiv _ _ _       => simp [stmtCryptoSafe, stmtIsPureTrapFree] at hcs
  | srem _ _ _       => simp [stmtCryptoSafe, stmtIsPureTrapFree] at hcs
  | checkedAdd _ _ _ => simp [stmtCryptoSafe, stmtIsPureTrapFree] at hcs
  | checkedSub _ _ _ => simp [stmtCryptoSafe, stmtIsPureTrapFree] at hcs
  | checkedMul _ _ _ => simp [stmtCryptoSafe, stmtIsPureTrapFree] at hcs
  | loadMem _ _      => simp [stmtCryptoSafe, stmtIsPureTrapFree] at hcs
  | storeMem _ _     => simp [stmtCryptoSafe, stmtIsPureTrapFree] at hcs
  | rcDup _          => simp [stmtCryptoSafe, stmtIsPureTrapFree] at hcs
  | rcDrop _         => simp [stmtCryptoSafe, stmtIsPureTrapFree] at hcs
  | call _ _ _       => simp [stmtCryptoSafe, stmtIsPureTrapFree] at hcs

/-- Multi-step DOIT constant-time non-interference for an entire lowered pure arm. -/
theorem lowerPureArm_ct_noninterference (taint : TaintEnv) (arm : List IrStmt)
    (hcs : armCryptoSafe taint arm = true) (hns : armNoScratch arm)
    (s1 s2 : X64State) (hlow : LowEquivX64 taint s1 s2) :
    (execX64Prog (lowerPureArm arm) s1).2 = (execX64Prog (lowerPureArm arm) s2).2 ∧
    LowEquivX64 (taintAfterArm taint arm)
      (execX64Prog (lowerPureArm arm) s1).1
      (execX64Prog (lowerPureArm arm) s2).1 := by
  induction arm generalizing taint s1 s2 with
  | nil =>
    exact ⟨rfl, hlow⟩
  | cons s rest ih =>
    simp only [armCryptoSafe, Bool.and_eq_true] at hcs
    have hsNS : stmtNoScratch s := hns s List.mem_cons_self
    have hrestNS : armNoScratch rest := fun s' hs' => hns s' (List.mem_cons_of_mem s hs')
    rcases lowerPureStmt_ct_noninterference taint s hcs.1 hsNS s1 s2 hlow with ⟨htr1, hlow1⟩
    rcases ih (taintStepStmt taint s) hcs.2 hrestNS
      (execX64Prog (lowerPureStmt s) s1).1
      (execX64Prog (lowerPureStmt s) s2).1 hlow1 with ⟨htr2, hlow2⟩
    simp only [lowerPureArm, List.flatMap_cons, taintAfterArm]
    rw [execX64Prog_append, execX64Prog_append]
    exact ⟨by simp only [htr1]; exact congrArg _ htr2, hlow2⟩

/-- **Master Theorem 5 (`@cryptosafe` Constant-Time Non-Interference for 1-Target `cmovcc`)**:
    For ANY two low-equivalent states `s1, s2` — even when `cmpLhs`, `cmpRhs`, `thenX`, and
    `elseX` are ALL `.secret` and take opposite branch directions — the lowered branchless
    `cmovcc` program emits **bit-for-bit identical microarchitectural leakage traces**. -/
theorem cmovcc_diamond_1target_ct_noninterference (taint : TaintEnv) (site : DiamondSite)
    (hcsT : armCryptoSafe taint site.thenArm = true)
    (hcsE : armCryptoSafe (taintAfterArm taint site.thenArm) site.elseArm = true)
    (hnsT : armNoScratch site.thenArm) (hnsE : armNoScratch site.elseArm)
    (s1 s2 : X64State) (hlow : LowEquivX64 taint s1 s2) :
    (execX64Prog (lowerDiamond1Target site) s1).2 =
      (execX64Prog (lowerDiamond1Target site) s2).2 := by
  rcases lowerPureArm_ct_noninterference taint site.thenArm hcsT hnsT s1 s2 hlow with
    ⟨htrT, hlowT⟩
  rcases lowerPureArm_ct_noninterference (taintAfterArm taint site.thenArm) site.elseArm hcsE hnsE
    (execX64Prog (lowerPureArm site.thenArm) s1).1
    (execX64Prog (lowerPureArm site.thenArm) s2).1 hlowT with ⟨htrE, _⟩
  simp only [lowerDiamond1Target]
  rw [execX64Prog_append, execX64Prog_append, execX64Prog_append,
      execX64Prog_append, execX64Prog_append, execX64Prog_append]
  simp [htrT, htrE, execX64Prog, execX64Inst, emitSelect1General]

/-- **Master Theorem 6 (`@cryptosafe` Constant-Time Non-Interference for 2-Target `cmovcc`)**:
    Dual-target branchless `cmovcc` lowering emits bit-for-bit identical leakage traces
    across all low-equivalent states regardless of secret comparison outcomes. -/
theorem cmovcc_diamond_2target_ct_noninterference (taint : TaintEnv) (site : DiamondSite)
    (hcsT : armCryptoSafe taint site.thenArm = true)
    (hcsE : armCryptoSafe (taintAfterArm taint site.thenArm) site.elseArm = true)
    (hnsT : armNoScratch site.thenArm) (hnsE : armNoScratch site.elseArm)
    (s1 s2 : X64State) (hlow : LowEquivX64 taint s1 s2) :
    (execX64Prog (lowerDiamond2Target site) s1).2 =
      (execX64Prog (lowerDiamond2Target site) s2).2 := by
  rcases lowerPureArm_ct_noninterference taint site.thenArm hcsT hnsT s1 s2 hlow with
    ⟨htrT, hlowT⟩
  rcases lowerPureArm_ct_noninterference (taintAfterArm taint site.thenArm) site.elseArm hcsE hnsE
    (execX64Prog (lowerPureArm site.thenArm) s1).1
    (execX64Prog (lowerPureArm site.thenArm) s2).1 hlowT with ⟨htrE, _⟩
  simp only [lowerDiamond2Target]
  rw [execX64Prog_append, execX64Prog_append, execX64Prog_append,
      execX64Prog_append, execX64Prog_append, execX64Prog_append]
  simp [htrT, htrE, execX64Prog, execX64Inst, emitSelect2]

/-- Predicate identifying leakage events forbidden in branchless constant-time code:
    branches, memory addresses, variable-time divisions, and external calls. -/
def isBranchOrMemLeak : LeakEvent → Bool
  | .branch _       => true
  | .memAddr _      => true
  | .varTimeDiv _   => true
  | .fnCall _ => true
  | .ctOp _         => false
  | .varTimeShift _ => false

theorem execX64Inst_no_branch_or_mem_leak (ins : X64Inst) (st : X64State) :
    isBranchOrMemLeak (execX64Inst ins st).2 = false := by
  cases ins <;> rfl

theorem execX64Prog_no_branch_or_mem_leak (prog : List X64Inst) (st : X64State) :
    ∀ ev, ev ∈ (execX64Prog prog st).2 → isBranchOrMemLeak ev = false := by
  induction prog generalizing st with
  | nil =>
    intro ev hev
    simp [execX64Prog] at hev
  | cons ins rest ih =>
    intro ev hev
    simp only [execX64Prog, List.mem_cons] at hev
    rcases hev with rfl | hrest
    · exact execX64Inst_no_branch_or_mem_leak ins st
    · exact ih (execX64Inst ins st).1 ev hrest

/-- Every lowered 1-target or 2-target `cmovcc` diamond emits ZERO `.branch`, ZERO `.memAddr`,
    ZERO `.varTimeDiv`, and ZERO `.fnCall` events. -/
theorem cmovcc_diamond_no_branch_or_mem_leak (site : DiamondSite) (st : X64State) :
    (∀ ev, ev ∈ (execX64Prog (lowerDiamond1Target site) st).2 → isBranchOrMemLeak ev = false) ∧
    (∀ ev, ev ∈ (execX64Prog (lowerDiamond2Target site) st).2 → isBranchOrMemLeak ev = false) :=
  ⟨execX64Prog_no_branch_or_mem_leak (lowerDiamond1Target site) st,
   execX64Prog_no_branch_or_mem_leak (lowerDiamond2Target site) st⟩

/-! ============================================================================
    Part 6: Perceus RC-Balance & Heap Well-Formedness Conservation
    ============================================================================ -/

/-- Well-formedness of a Perceus heap: every allocated live object has positive RC (`n ≥ 1`)
    or is `.immortal`. -/
def HeapWF (h : Heap) : Prop :=
  ∀ a obj, h a = some obj →
    match obj.rc with
    | .live n   => n ≥ 1
    | .immortal => True

/-- Total live Perceus reference count summed across a finite address domain `dom`. -/
def rcWeight : Option HeapObj → Nat
  | some ⟨.live n, _⟩ => n
  | _                 => 0

def liveRcSum (dom : List Addr) (h : Heap) : Nat :=
  dom.foldl (fun acc a => acc + rcWeight (h a)) 0

/-- **Perceus RC-Balance & Memory-Safety Conservation Theorem**:
    Both 1-target and 2-target branchless `cmovcc` lowering strictly conserve `HeapWF`,
    every individual heap object's Perceus RC state, and the exact `liveRcSum` over any
    address domain `dom` — matching the original branching diamond. -/
theorem cmovcc_diamond_conserves_perceus_rc (site : DiamondSite)
    (st : X64State) (dom : List Addr) (hwf : HeapWF st.heap) :
    let h1 := (execX64Prog (lowerDiamond1Target site) st).1.heap
    let h2 := (execX64Prog (lowerDiamond2Target site) st).1.heap
    HeapWF h1 ∧ HeapWF h2 ∧
    liveRcSum dom h1 = liveRcSum dom st.heap ∧
    liveRcSum dom h2 = liveRcSum dom st.heap := by
  have heq1 : (execX64Prog (lowerDiamond1Target site) st).1.heap = st.heap :=
    execX64Prog_preserves_heap (lowerDiamond1Target site) st
  have heq2 : (execX64Prog (lowerDiamond2Target site) st).1.heap = st.heap :=
    execX64Prog_preserves_heap (lowerDiamond2Target site) st
  exact ⟨heq1 ▸ hwf, heq2 ▸ hwf, by rw [heq1], by rw [heq2]⟩

/-! ============================================================================
    Part 7: Executable Decidable Negative-Control Counterexample Theorems
    ============================================================================ -/

/-- Empty initial heap for counterexample witnesses. -/
def emptyHeap : Heap := fun _ => none

/-- Helper: single-object heap with object `obj` at address `a`. -/
def singleHeap (a : Addr) (obj : HeapObj) : Heap :=
  heapSet emptyHeap a (some obj)

/-- **Negative Control 1 (`sdiv` in untaken arm → speculative division-by-zero trap)**:
    If `sdiv` were allowed in an untaken `elseArm` when `cond = true` and divisor = 0,
    the original branching diamond succeeds cleanly (`dst = 100`), whereas speculative
    execution of both arms traps with `.divByZero`! Hence `armIsPureTrapFree` MUST refuse `sdiv`. -/
theorem neg_ctrl_sdiv_in_untaken_arm_speculative_trap :
    let rCond : Reg := 0
    let rZero : Reg := 1
    let rDst  : Reg := 2
    let rTmp  : Reg := 3
    let st : IrState :=
      { regs  := fun r => if r = rCond then 1 else if r = rZero then 0 else 42
      , heap  := emptyHeap
      , flags := RFlags.zero }
    let thenArm : List IrStmt := [.constI64 rTmp 100]
    let elseArm : List IrStmt := [.sdiv rTmp rCond rZero]
    let site : DiamondSite :=
      { cmpLhs := rCond, cmpRhs := rZero, cc := .ne
      , thenArm := thenArm, elseArm := elseArm
      , dstX := rDst, thenX := rTmp, elseX := rTmp
      , dstY := rDst, thenY := rTmp, elseY := rTmp
      , twoTargets := false, cryptosafe := false }
    armIsPureTrapFree elseArm = false ∧
    (∃ stB trB, evalDiamondBranch site st = .ok stB trB ∧ stB.regs rDst = 100) ∧
    (∃ tr, execArm (thenArm ++ elseArm) st = .trap .divByZero tr) := by
  refine ⟨rfl, ?_, ?_⟩
  · refine ⟨_, _, rfl, rfl⟩
  · exact ⟨_, rfl⟩

/-- **Negative Control 2 (`checkedAdd` overflow in untaken arm → speculative overflow trap)**:
    Allowing `checkedAdd` in an untaken arm causes speculative `.intOverflow` trap when
    the original branching diamond succeeds cleanly. Hence `armIsPureTrapFree` MUST refuse
    checked-overflow arithmetic. -/
theorem neg_ctrl_checked_add_overflow_speculative_trap :
    let rCond : Reg := 0
    let rMax  : Reg := 1
    let rOne  : Reg := 2
    let rDst  : Reg := 3
    let rTmp  : Reg := 4
    let st : IrState :=
      { regs  := fun r =>
          if r = rCond then 1
          else if r = rMax then (2 ^ 63 : Int) - 1
          else if r = rOne then 1
          else 0
      , heap  := emptyHeap
      , flags := RFlags.zero }
    let thenArm : List IrStmt := [.constI64 rTmp 7]
    let elseArm : List IrStmt := [.checkedAdd rTmp rMax rOne]
    let site : DiamondSite :=
      { cmpLhs := rCond, cmpRhs := rOne, cc := .eq
      , thenArm := thenArm, elseArm := elseArm
      , dstX := rDst, thenX := rTmp, elseX := rTmp
      , dstY := rDst, thenY := rTmp, elseY := rTmp
      , twoTargets := false, cryptosafe := false }
    armIsPureTrapFree elseArm = false ∧
    (∃ stB trB, evalDiamondBranch site st = .ok stB trB ∧ stB.regs rDst = 7) ∧
    (∃ tr, execArm (thenArm ++ elseArm) st = .trap .intOverflow tr) := by
  refine ⟨rfl, ?_, ?_⟩
  · refine ⟨_, _, rfl, rfl⟩
  · exact ⟨_, rfl⟩

/-- **Negative Control 3 (`storeMem` in untaken arm → heap corruption)**:
    Allowing `storeMem` in an untaken arm mutates heap address 0 from payload `11` to `999`
    even though the original branching diamond leaves address 0 at `11`. -/
theorem neg_ctrl_storeMem_in_untaken_arm_corrupts_heap :
    let rCond : Reg := 0
    let rAddr : Reg := 1
    let rBad  : Reg := 2
    let rDst  : Reg := 3
    let rTmp  : Reg := 4
    let h0 : Heap := singleHeap 0 ⟨.live 1, 11⟩
    let st : IrState :=
      { regs  := fun r =>
          if r = rCond then 1
          else if r = rAddr then 0
          else if r = rBad then 999
          else 0
      , heap  := h0
      , flags := RFlags.zero }
    let thenArm : List IrStmt := [.constI64 rTmp 5]
    let elseArm : List IrStmt := [.storeMem rAddr rBad]
    let site : DiamondSite :=
      { cmpLhs := rCond, cmpRhs := rAddr, cc := .ne
      , thenArm := thenArm, elseArm := elseArm
      , dstX := rDst, thenX := rTmp, elseX := rTmp
      , dstY := rDst, thenY := rTmp, elseY := rTmp
      , twoTargets := false, cryptosafe := false }
    armIsPureTrapFree elseArm = false ∧
    (∃ stB trB, evalDiamondBranch site st = .ok stB trB ∧
      stB.heap 0 = some ⟨.live 1, 11⟩) ∧
    (∃ stS trS, execArm (thenArm ++ elseArm) st = .ok stS trS ∧
      stS.heap 0 = some ⟨.live 1, 999⟩) := by
  refine ⟨rfl, ?_, ?_⟩
  · refine ⟨_, _, rfl, rfl⟩
  · refine ⟨_, _, rfl, rfl⟩

/-- **Negative Control 4 (`rcDrop` in untaken arm → Perceus RC-balance violation)**:
    Allowing `rcDrop` in an untaken arm decrements a live object's Perceus RC from `1` to `0`
    (violating `HeapWF` and `liveRcSum`), while the original diamond leaves `rc = 1`. -/
theorem neg_ctrl_rcDrop_in_untaken_arm_breaks_rc_balance :
    let rCond : Reg := 0
    let rAddr : Reg := 1
    let rDst  : Reg := 2
    let rTmp  : Reg := 3
    let h0 : Heap := singleHeap 0 ⟨.live 1, 55⟩
    let st : IrState :=
      { regs  := fun r => if r = rCond then 1 else 0
      , heap  := h0
      , flags := RFlags.zero }
    let thenArm : List IrStmt := [.constI64 rTmp 10]
    let elseArm : List IrStmt := [.rcDrop rAddr]
    let site : DiamondSite :=
      { cmpLhs := rCond, cmpRhs := rAddr, cc := .ne
      , thenArm := thenArm, elseArm := elseArm
      , dstX := rDst, thenX := rTmp, elseX := rTmp
      , dstY := rDst, thenY := rTmp, elseY := rTmp
      , twoTargets := false, cryptosafe := false }
    armIsPureTrapFree elseArm = false ∧
    (∃ stB trB, evalDiamondBranch site st = .ok stB trB ∧
      liveRcSum [0] stB.heap = 1) ∧
    (∃ stS trS, execArm (thenArm ++ elseArm) st = .ok stS trS ∧
      liveRcSum [0] stS.heap = 0 ∧ ¬ HeapWF stS.heap) := by
  refine ⟨rfl, ?_, ?_⟩
  · refine ⟨_, _, rfl, rfl⟩
  · refine ⟨_, _, rfl, rfl, ?_⟩
    intro hwf
    have h0 := hwf 0 ⟨.live 0, 55⟩ rfl
    omega

/-- **Negative Control 5 (ALU instruction between `cmp` and `cmovcc` clobbers `RFLAGS`)**:
    Inserting `addRR` between `cmpRR` and `cmovCC` clobbers `ZF` (turning `ZF = true` into
    `ZF = false`), causing `cmovCC .eq` to select the WRONG arm (`20` instead of `10`). -/
theorem neg_ctrl_alu_between_cmp_and_cmov_clobbers_rflags :
    let rA : Reg := 0
    let rB : Reg := 1
    let rThen : Reg := 2
    let rElse : Reg := 3
    let rDst : Reg := 4
    let rScratch : Reg := 5
    let st : X64State :=
      { regs := fun r =>
          if r = rA then 5
          else if r = rB then 5
          else if r = rThen then 10
          else if r = rElse then 20
          else if r = rScratch then 1
          else 0
      , spills := fun _ => 0
      , heap := emptyHeap
      , flags := RFlags.zero }
    let goodProg : List X64Inst := [.cmpRR rA rB, .movRR rDst rElse, .cmovCC .eq rDst rThen]
    let badProg  : List X64Inst := [.cmpRR rA rB, .movRR rDst rElse, .addRR rScratch rA, .cmovCC .eq rDst rThen]
    (execX64Prog goodProg st).1.regs rDst = 10 ∧
    (execX64Prog badProg st).1.regs rDst = 20 ∧
    (execX64Prog goodProg st).1.regs rDst ≠ (execX64Prog badProg st).1.regs rDst := by
  decide

/-- **Negative Control 6 (Dropping `SiteRaSafe` when `thenArm` clobbers `cmpLhs`)**:
    If `thenArm` writes to `cmpLhs` (`r0 := 0`) before `cmpRR r0, r1`, then even though
    initially `r0 = 5 ≠ 0 = r1`, the hoisted `thenArm` overwrites `r0` with `0`, flipping
    the `cmp` outcome and selecting the WRONG arm (`99` instead of `10`)! -/
theorem neg_ctrl_ra_clobber_then_overwrites_cmp_lhs :
    let rLhs : Reg := 0
    let rRhs : Reg := 1
    let rThen : Reg := 2
    let rElse : Reg := 3
    let rDst : Reg := 4
    let site : DiamondSite :=
      { cmpLhs := rLhs, cmpRhs := rRhs, cc := .ne
      , thenArm := [.constI64 rLhs 0, .constI64 rThen 10]
      , elseArm := [.constI64 rElse 99]
      , dstX := rDst, thenX := rThen, elseX := rElse
      , dstY := rDst, thenY := rThen, elseY := rElse
      , twoTargets := false, cryptosafe := false }
    let stIr : IrState :=
      { regs := fun r => if r = rLhs then 5 else 0
      , heap := emptyHeap
      , flags := RFlags.zero }
    let stX64 : X64State :=
      { regs := stIr.regs, spills := fun _ => 0, heap := emptyHeap, flags := RFlags.zero }
    ¬ SiteRaSafe site ∧
    (∃ stB trB, evalDiamondBranch site stIr = .ok stB trB ∧ stB.regs rDst = 10) ∧
    (execX64Prog (lowerDiamond1Target site) stX64).1.regs rDst = 99 := by
  refine ⟨?_, ⟨_, _, rfl, rfl⟩, rfl⟩
  intro hRa
  have hmem : (0 : Reg) ∈ armWrittenRegs [.constI64 0 0, .constI64 2 10] := by decide
  exact hRa.thenNoClobCmpLhs hmem

/-- **Negative Control 7 (Original branching diamond leaks secret branch condition)**:
    On two low-equivalent states differing ONLY in `.secret` register `rSec` (`1` vs `0`),
    `evalDiamondBranch` emits `.branch true` vs `.branch false` (`tr1 ≠ tr2`), violating
    constant-time non-interference — whereas `lowerDiamond1Target` emits identical traces! -/
theorem neg_ctrl_branching_diamond_leaks_secret_condition :
    let rSec : Reg := 0
    let rZero : Reg := 1
    let rThen : Reg := 2
    let rElse : Reg := 3
    let rDst : Reg := 4
    let taint : TaintEnv := fun r => if r = rSec then .secret else .pub
    let site : DiamondSite :=
      { cmpLhs := rSec, cmpRhs := rZero, cc := .ne
      , thenArm := [.constI64 rThen 10]
      , elseArm := [.constI64 rElse 20]
      , dstX := rDst, thenX := rThen, elseX := rElse
      , dstY := rDst, thenY := rThen, elseY := rElse
      , twoTargets := false, cryptosafe := true }
    let s1 : IrState := { regs := fun r => if r = rSec then 1 else 0, heap := emptyHeap, flags := RFlags.zero }
    let s2 : IrState := { regs := fun _ => 0, heap := emptyHeap, flags := RFlags.zero }
    let x1 : X64State := { regs := s1.regs, spills := fun _ => 0, heap := emptyHeap, flags := RFlags.zero }
    let x2 : X64State := { regs := s2.regs, spills := fun _ => 0, heap := emptyHeap, flags := RFlags.zero }
    LowEquivX64 taint x1 x2 ∧
    (∃ st1 tr1 st2 tr2,
      evalDiamondBranch site s1 = .ok st1 tr1 ∧
      evalDiamondBranch site s2 = .ok st2 tr2 ∧
      tr1 ≠ tr2) ∧
    (execX64Prog (lowerDiamond1Target site) x1).2 =
      (execX64Prog (lowerDiamond1Target site) x2).2 := by
  refine ⟨⟨?_, rfl⟩, ⟨_, _, _, _, rfl, rfl, by decide⟩, rfl⟩
  intro r _ hpub
  by_cases h : r = 0
  · subst h; simp at hpub
  · simp [h]

/-- **Negative Control 8 (Secret shift amount violates `@cryptosafe` DOIT non-interference)**:
    Dropping the `@cryptosafe` shift-amount check (`taint amt = .pub`) allows `shl` with a
    `.secret` shift amount (`3` vs `7`), leaking `.varTimeShift 3 ≠ .varTimeShift 7` in the
    lowered trace! Hence `armCryptoSafe` MUST refuse secret shift amounts. -/
theorem neg_ctrl_cryptosafe_secret_shift_leaks :
    let rVal : Reg := 0
    let rSecAmt : Reg := 1
    let rDst : Reg := 2
    let taint : TaintEnv := fun r => if r = rSecAmt then .secret else .pub
    let arm : List IrStmt := [.shl rDst rVal rSecAmt]
    let x1 : X64State :=
      { regs := fun r => if r = rSecAmt then 3 else 1
      , spills := fun _ => 0, heap := emptyHeap, flags := RFlags.zero }
    let x2 : X64State :=
      { regs := fun r => if r = rSecAmt then 7 else 1
      , spills := fun _ => 0, heap := emptyHeap, flags := RFlags.zero }
    LowEquivX64 taint x1 x2 ∧
    armCryptoSafe taint arm = false ∧
    (execX64Prog (lowerPureArm arm) x1).2 ≠ (execX64Prog (lowerPureArm arm) x2).2 := by
  refine ⟨⟨?_, rfl⟩, rfl, by decide⟩
  intro r _ hpub
  by_cases h : r = 1
  · subst h; simp at hpub
  · simp [h]

/-! ============================================================================
    Part 8: Executable Kernel-Checked Positive Witnesses
    ============================================================================ -/

/-- Positive Witness 1: 2-target branchless `cmovcc` diamond (conditional swap `(x, y)`)
    produces identical results to `evalDiamondBranch` on both `cond = true` and `cond = false`
    while preserving `RFLAGS` across both `cmovCC` instructions. -/
theorem witness_2target_conditional_swap_cmov :
    let rA : Reg := 0
    let rB : Reg := 1
    let rDstX : Reg := 2
    let rDstY : Reg := 3
    let site : DiamondSite :=
      { cmpLhs := rA, cmpRhs := rB, cc := .gt
      , thenArm := [], elseArm := []
      , dstX := rDstX, thenX := rB, elseX := rA
      , dstY := rDstY, thenY := rA, elseY := rB
      , twoTargets := true, cryptosafe := true }
    let sGt : X64State :=
      { regs := fun r => if r = rA then 9 else if r = rB then 4 else 0
      , spills := fun _ => 0, heap := emptyHeap, flags := RFlags.zero }
    let sLe : X64State :=
      { regs := fun r => if r = rA then 3 else if r = rB then 8 else 0
      , spills := fun _ => 0, heap := emptyHeap, flags := RFlags.zero }
    let outGt := (execX64Prog (lowerDiamond2Target site) sGt).1
    let outLe := (execX64Prog (lowerDiamond2Target site) sLe).1
    outGt.regs rDstX = 4 ∧ outGt.regs rDstY = 9 ∧
    outLe.regs rDstX = 3 ∧ outLe.regs rDstY = 8 ∧
    outGt.flags = computeCmpFlags 9 4 ∧
    outLe.flags = computeCmpFlags 3 8 ∧
    (execX64Prog (lowerDiamond2Target site) sGt).2 =
      (execX64Prog (lowerDiamond2Target site) sLe).2 := by
  decide

/-- Positive Witness 2: Coalesced `dstX == thenX` with `invertCC` selects correctly on
    both branch outcomes with a single `cmovCC (invertCC cc)` instruction. -/
theorem witness_coalesced_then_invertCC :
    let rA : Reg := 0
    let rB : Reg := 1
    let rX : Reg := 2
    let rAlt : Reg := 3
    let site : DiamondSite :=
      { cmpLhs := rA, cmpRhs := rB, cc := .lt
      , thenArm := [.add rX rA rB]
      , elseArm := [.sub rAlt rA rB]
      , dstX := rX, thenX := rX, elseX := rAlt
      , dstY := rX, thenY := rX, elseY := rAlt
      , twoTargets := false, cryptosafe := true }
    let sLt : X64State :=
      { regs := fun r => if r = rA then 2 else if r = rB then 5 else 0
      , spills := fun _ => 0, heap := emptyHeap, flags := RFlags.zero }
    let sGe : X64State :=
      { regs := fun r => if r = rA then 8 else if r = rB then 3 else 0
      , spills := fun _ => 0, heap := emptyHeap, flags := RFlags.zero }
    (execX64Prog (lowerDiamond1CoalescedThen site) sLt).1.regs rX = 7 ∧
    (execX64Prog (lowerDiamond1CoalescedThen site) sGe).1.regs rX = 5 := by
  decide

end ZedVerify.IfConvertCmovSound

/-! Zero-Trust Axiom Audit: every major theorem must depend ONLY on Lean core axioms
    (zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms). -/

/--
info: 'ZedVerify.IfConvertCmovSound.evalFlags_cmp_eq_evalCC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertCmovSound.evalFlags_cmp_eq_evalCC

/--
info: 'ZedVerify.IfConvertCmovSound.evalFlags_cmp_swapCC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertCmovSound.evalFlags_cmp_swapCC

/--
info: 'ZedVerify.IfConvertCmovSound.pure_arm_ok_heap_regs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertCmovSound.pure_arm_ok_heap_regs

/--
info: 'ZedVerify.IfConvertCmovSound.execX64Prog_preserves_rflags' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertCmovSound.execX64Prog_preserves_rflags

/--
info: 'ZedVerify.IfConvertCmovSound.ifConvert_1target_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertCmovSound.ifConvert_1target_sound

/--
info: 'ZedVerify.IfConvertCmovSound.ifConvert_1target_coalesced_then_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertCmovSound.ifConvert_1target_coalesced_then_sound

/--
info: 'ZedVerify.IfConvertCmovSound.ifConvert_2target_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertCmovSound.ifConvert_2target_sound

/--
info: 'ZedVerify.IfConvertCmovSound.cmovcc_diamond_1target_ct_noninterference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertCmovSound.cmovcc_diamond_1target_ct_noninterference

/--
info: 'ZedVerify.IfConvertCmovSound.cmovcc_diamond_2target_ct_noninterference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertCmovSound.cmovcc_diamond_2target_ct_noninterference

/--
info: 'ZedVerify.IfConvertCmovSound.cmovcc_diamond_conserves_perceus_rc' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertCmovSound.cmovcc_diamond_conserves_perceus_rc

/--
info: 'ZedVerify.IfConvertCmovSound.neg_ctrl_sdiv_in_untaken_arm_speculative_trap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertCmovSound.neg_ctrl_sdiv_in_untaken_arm_speculative_trap

/--
info: 'ZedVerify.IfConvertCmovSound.neg_ctrl_branching_diamond_leaks_secret_condition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertCmovSound.neg_ctrl_branching_diamond_leaks_secret_condition

/--
info: 'ZedVerify.IfConvertCmovSound.neg_ctrl_cryptosafe_secret_shift_leaks' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IfConvertCmovSound.neg_ctrl_cryptosafe_secret_shift_leaks
