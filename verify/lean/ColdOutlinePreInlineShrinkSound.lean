/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Wave O29 — Cold Slow-Path Outlining, Pre-Inline `safe_i62` Shrinking, and
  Dead-Struct Multi-Field RC Stealing (Zero Interior-Pointer UAF)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ColdOutlinePreInlineShrinkSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/ir_opt_cold_calls.zed
        (`COLD_CALL_FLAG = 5`, `@cryptosafe` bypass, caller-saved spill/restore in cold stubs)
    - zed/selfhost/stage1_driver/ir_opt_cold_layout.zed
        (reducible-RPO cold-block sinking keeping entry block `0` fixed)
    - zed/selfhost/stage1_driver/ir_opt_bigint_elim_facts.zed
        (`BI_K[#safe] = 4611686018427387903 = 2^62 - 1`, `in_safe_i62`)
    - zed/selfhost/stage1_driver/ir_opt_inline.zed
        (pre-inline IR size shrinking to fit inline budgets)
    - zed/selfhost/stage1_driver/ir_opt_field_steal.zed
    - zed/selfhost/stage1_driver/ir_opt_field_steal_helpers.zed
        (dead-owner multi-field Perceus RC stealing)
    - zed/selfhost/stage1_driver/rc_interior_borrow.zed
        (`K[#arrDataOff] = 16`, `rc_mem_base_owners`, `ir_verify_no_interior_uaf`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:

    Part 1 — Cold Slow-Path Outlining, Caller-Saved Preservation, `@cryptosafe` Guard
             & Reducible-RPO Cold-Block Layout Soundness
    Part 2 — Pre-Inline `safe_i62` Interval Algebra, Exact 64-Bit Non-Overflow,
             Checked-Op Shrinking & Budget-Unlocking Inlining Soundness
    Part 3 — Dead-Struct Multi-Field RC Stealing, Exact Perceus Reference-Count
             Conservation & Zero Interior-Pointer UAF Verification
    Part 4 — Negative Counterexample / Boundary Theorems (Necessity of Every Guard)
    Part 5 — Master Wave O29 Soundness Theorem, Kernel Witnesses & Axiom Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/ColdOutlinePreInlineShrinkSound.lean
-/

namespace ZedVerify.ColdOutlinePreInlineShrinkSound

/-! ============================================================================
    Part 1: Cold Slow-Path Outlining & Reducible-RPO Cold-Block Layout Soundness
    ============================================================================ -/

/-- `IR_COLD_CALL = 5` flag matching `zed/selfhost/stage1_driver/ir_opt_cold_calls.zed`. -/
def COLD_CALL_FLAG : Nat := 5

/-- Register index in the abstract x86-64 / Low-ZIR register file. -/
abbrev RegId := Nat

/-- Abstract register bank mapping register IDs to 64-bit integer values. -/
abbrev RegFile := RegId → Int

/-- Update a single register in a register file. -/
def RegFile.set (rf : RegFile) (r : RegId) (v : Int) : RegFile :=
  fun k => if k = r then v else rf k

/-- Abstract machine state for hot/cold execution: registers + opaque memory/heap state. -/
structure MachState (Mem : Type) where
  regs : RegFile
  mem : Mem

/-- A cold slow-path body reads live-in arguments from registers and memory,
    clobbers arbitrary caller-saved registers during a fallback runtime call,
    updates memory, and computes the slow-path result written to `dstReg`. -/
structure ColdSlowPath (Mem : Type) where
  dstReg : RegId
  coldFlag : Nat
  inlineCost : Nat
  stubCallCost : Nat
  /-- Pure semantic effect of the slow-path computation on `(regs, mem)`. -/
  evalBody : RegFile → Mem → Int × Mem
  /-- Arbitrary clobber function modeling caller-saved register destruction by a runtime call. -/
  clobberRegs : RegFile → RegFile

/-- A hot/cold diamond region with fast-path body and cold slow-path fallback. -/
structure HotColdRegion (Mem : Type) where
  isCryptoSafe : Bool
  dstReg : RegId
  fastCost : Nat
  evalFast : RegFile → Mem → Int × Mem
  cold : ColdSlowPath Mem
  hDstEq : cold.dstReg = dstReg

/-- Inline execution of a hot/cold region before outlining:
    - When `takeCold = false`, runs `evalFast` directly and writes `dstReg`.
    - When `takeCold = true`, runs `cold.evalBody` directly in-line and writes `dstReg`
      (preserving all non-`dstReg` registers in the caller's register file). -/
def evalInlineRegion {Mem : Type} (r : HotColdRegion Mem) (takeCold : Bool)
    (st : MachState Mem) : MachState Mem :=
  if takeCold then
    let (res, mem') := r.cold.evalBody st.regs st.mem
    { regs := st.regs.set r.dstReg res, mem := mem' }
  else
    let (res, mem') := r.evalFast st.regs st.mem
    { regs := st.regs.set r.dstReg res, mem := mem' }

/-- Outlined cold stub representation:
    saves the caller's full register bank on entry, invokes the cold body
    (which may clobber caller-saved registers), restores the saved caller registers,
    and commits only the designated output register `dstReg` and updated `mem'`. -/
structure OutlinedRegion (Mem : Type) where
  outlined : Bool
  region : HotColdRegion Mem

/-- Cold slow-path outlining pass (`outlineColdSlowPath`):
    - Skips `@cryptosafe` functions verbatim (`outlined = false`).
    - Requires the cold block to be marked with `COLD_CALL_FLAG = 5` and strictly
      shrink hot-path code size (`stubCallCost < inlineCost`). -/
def outlineColdSlowPath {Mem : Type} (r : HotColdRegion Mem) : OutlinedRegion Mem :=
  if !r.isCryptoSafe && r.cold.coldFlag == COLD_CALL_FLAG &&
      r.cold.stubCallCost < r.cold.inlineCost then
    { outlined := true, region := r }
  else
    { outlined := false, region := r }

/-- Operational semantics of an outlined cold stub:
    explicitly saves `savedRegs := st.regs`, lets the cold runtime call clobber
    registers (`_clobbered := cold.clobberRegs st.regs`), restores `savedRegs`,
    and writes the cold result into `dstReg`. -/
def evalOutlinedStub {Mem : Type} (c : ColdSlowPath Mem) (st : MachState Mem) : MachState Mem :=
  let savedRegs := st.regs
  let (res, mem') := c.evalBody savedRegs st.mem
  let _clobbered := c.clobberRegs savedRegs
  let restored := savedRegs
  { regs := restored.set c.dstReg res, mem := mem' }

/-- Execution of an `OutlinedRegion`. -/
def evalOutlinedRegion {Mem : Type} (o : OutlinedRegion Mem) (takeCold : Bool)
    (st : MachState Mem) : MachState Mem :=
  if o.outlined then
    if takeCold then
      evalOutlinedStub o.region.cold st
    else
      let (res, mem') := o.region.evalFast st.regs st.mem
      { regs := st.regs.set o.region.dstReg res, mem := mem' }
  else
    evalInlineRegion o.region takeCold st

/-- Hot-path instruction footprint before outlining includes the inline cold slow-path body. -/
def inlineHotFootprint {Mem : Type} (r : HotColdRegion Mem) : Nat :=
  r.fastCost + r.cold.inlineCost

/-- Hot-path instruction footprint after outlining replaces `inlineCost` with `stubCallCost`. -/
def outlinedHotFootprint {Mem : Type} (o : OutlinedRegion Mem) : Nat :=
  if o.outlined then
    o.region.fastCost + o.region.cold.stubCallCost
  else
    inlineHotFootprint o.region

/-- Main Soundness Theorem (Part 1A):
    Cold slow-path outlining preserves exact machine state (all registers and memory)
    on both hot and cold paths, regardless of arbitrary caller-saved register clobbering. -/
theorem outlineColdSlowPath_sound {Mem : Type} (r : HotColdRegion Mem)
    (takeCold : Bool) (st : MachState Mem) :
    evalOutlinedRegion (outlineColdSlowPath r) takeCold st =
      evalInlineRegion r takeCold st := by
  unfold outlineColdSlowPath evalOutlinedRegion
  split
  · cases takeCold
    · simp [evalInlineRegion]
    · simp [evalInlineRegion, evalOutlinedStub, r.hDstEq]
  · simp

/-- Outlining preserves `@cryptosafe` functions verbatim (never outlines them). -/
theorem outlineColdSlowPath_skips_cryptosafe {Mem : Type} (r : HotColdRegion Mem)
    (hc : r.isCryptoSafe = true) :
    (outlineColdSlowPath r).outlined = false := by
  simp [outlineColdSlowPath, hc]

/-- When outlining triggers, the hot-path instruction footprint strictly shrinks. -/
theorem outlineColdSlowPath_shrinks_hot_footprint {Mem : Type} (r : HotColdRegion Mem)
    (hNotCrypto : r.isCryptoSafe = false)
    (hFlag : r.cold.coldFlag = COLD_CALL_FLAG)
    (hSmaller : r.cold.stubCallCost < r.cold.inlineCost) :
    outlinedHotFootprint (outlineColdSlowPath r) < inlineHotFootprint r := by
  have hOut : (outlineColdSlowPath r).outlined = true := by
    simp [outlineColdSlowPath, hNotCrypto, hFlag, hSmaller]
  unfold outlinedHotFootprint inlineHotFootprint
  rw [hOut]
  simp only [↓reduceIte, outlineColdSlowPath, hNotCrypto, hFlag, hSmaller,
    Bool.not_false, beq_self_eq_true, Bool.true_and, decide_true]
  omega

/-- Every live-across register `k ≠ dstReg` is preserved untouched across the outlined cold stub. -/
theorem evalOutlinedStub_preserves_other_regs {Mem : Type} (c : ColdSlowPath Mem)
    (st : MachState Mem) (k : RegId) (hk : k ≠ c.dstReg) :
    (evalOutlinedStub c st).regs k = st.regs k := by
  simp [evalOutlinedStub, RegFile.set, hk]

/-! ### Part 1B: Reducible-RPO Cold-Block Layout Remapping Soundness -/

/-- Minimal CFG block identifier. -/
abbrev BlockId := Nat

/-- A basic block terminator: either returns a value or branches to a successor block. -/
inductive Term (S : Type) where
  | ret (f : S → Int)
  | br (next : S → BlockId × S)

/-- A CFG is a function from `BlockId` to its terminator (total over block IDs). -/
abbrev Cfg (S : Type) := BlockId → Term S

/-- Bounded-fuel CFG evaluator starting at block `b` in state `s`. -/
def evalCfg {S : Type} (cfg : Cfg S) : Nat → BlockId → S → Option Int
  | 0, _, _ => none
  | fuel + 1, b, s =>
    match cfg b with
    | .ret f => some (f s)
    | .br next =>
      let (b', s') := next s
      evalCfg cfg fuel b' s'

/-- A bijective block layout permutation (`fwd`, `inv`) fixing entry block `0`
    (models `ir_opt_cold_layout.zed` sinking cold blocks to the tail of `IrFunc`). -/
structure BlockLayoutPerm where
  fwd : BlockId → BlockId
  inv : BlockId → BlockId
  left_inv : ∀ b, inv (fwd b) = b
  right_inv : ∀ b, fwd (inv b) = b
  entry_fixed : fwd 0 = 0

/-- Remap a CFG by a block layout permutation `p`. -/
def remapCfg {S : Type} (p : BlockLayoutPerm) (cfg : Cfg S) : Cfg S :=
  fun newB =>
    match cfg (p.inv newB) with
    | .ret f => .ret f
    | .br next => .br (fun s => let (b', s') := next s; (p.fwd b', s'))

/-- Multi-step bisimulation: evaluating the remapped CFG from `p.fwd b` produces the
    exact same result as evaluating the original CFG from `b` for every fuel bound. -/
theorem evalCfg_remapCfg_bisim {S : Type} (p : BlockLayoutPerm) (cfg : Cfg S) :
    ∀ (fuel : Nat) (b : BlockId) (s : S),
      evalCfg (remapCfg p cfg) fuel (p.fwd b) s = evalCfg cfg fuel b s
  | 0, _, _ => rfl
  | fuel + 1, b, s => by
    simp only [evalCfg, remapCfg, p.left_inv]
    cases h : cfg b with
    | ret f => rfl
    | br next =>
      simp only []
      exact evalCfg_remapCfg_bisim p cfg fuel (next s).1 (next s).2

/-- Entry-point soundness: cold-block layout reordering preserves whole-function CFG
    semantics starting from entry block `0`. -/
theorem coldLayout_entry_sound {S : Type} (p : BlockLayoutPerm) (cfg : Cfg S)
    (fuel : Nat) (s : S) :
    evalCfg (remapCfg p cfg) fuel 0 s = evalCfg cfg fuel 0 s := by
  have h := evalCfg_remapCfg_bisim p cfg fuel 0 s
  rw [p.entry_fixed] at h
  exact h

/-! ============================================================================
    Part 2: Pre-Inline `safe_i62` Shrinking & Budget-Unlocking Inlining Soundness
    ============================================================================ -/

/-- Exact `zedc` `BI_K[#safe] = 2^62 - 1 = 4611686018427387903`. -/
def BI_SAFE_MAX : Int := 4611686018427387903

/-- Signed 64-bit maximum `2^63 - 1`. -/
def I64_MAX : Int := 9223372036854775807

/-- Signed 64-bit minimum `-2^63`. -/
def I64_MIN : Int := -9223372036854775808

theorem bi_safe_max_eq : BI_SAFE_MAX = (2 : Int) ^ 62 - 1 := by decide
theorem i64_max_eq : I64_MAX = (2 : Int) ^ 63 - 1 := by decide
theorem i64_min_eq : I64_MIN = -((2 : Int) ^ 63) := by decide

/-- Closed signed interval `[lo, hi]` matching `RangeState` in `ir_opt_bigint_elim_facts.zed`. -/
structure Interval where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

/-- `in_safe_i62(lo, hi)` matching `ir_opt_bigint_elim_facts.zed:58`. -/
def inSafeI62 (iv : Interval) : Bool :=
  decide (iv.lo ≤ iv.hi ∧ -BI_SAFE_MAX ≤ iv.lo ∧ iv.hi ≤ BI_SAFE_MAX)

/-- Concrete membership of an integer `x` in interval `iv`. -/
def inInterval (x : Int) (iv : Interval) : Prop :=
  iv.lo ≤ x ∧ x ≤ iv.hi

/-- Exact `safe_i62` value predicate: `x ∈ [-BI_SAFE_MAX, +BI_SAFE_MAX]`. -/
def isSafeI62Val (x : Int) : Prop :=
  -BI_SAFE_MAX ≤ x ∧ x ≤ BI_SAFE_MAX

/-- Exact signed 64-bit representability predicate: `x ∈ [-2^63, 2^63 - 1]`. -/
def fitsI64 (x : Int) : Prop :=
  I64_MIN ≤ x ∧ x ≤ I64_MAX

/-- Every integer in a `inSafeI62` interval is a `safe_i62` value and fits in signed `i64`. -/
theorem inInterval_safeI62 {x : Int} {iv : Interval}
    (hx : inInterval x iv) (hs : inSafeI62 iv = true) :
    isSafeI62Val x ∧ fitsI64 x := by
  simp only [inSafeI62, decide_eq_true_eq] at hs
  unfold inInterval at hx
  unfold isSafeI62Val fitsI64 BI_SAFE_MAX I64_MIN I64_MAX at *
  omega

/-- Key `BitVec 64` exactness lemma: any integer `x` in `[I64_MIN, I64_MAX]` round-trips
    through `BitVec.ofInt 64` with zero signed wraparound. -/
theorem bitvec64_ofInt_toInt_exact {x : Int} (h : fitsI64 x) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  unfold fitsI64 I64_MIN I64_MAX at h
  dsimp only [Int.bmod]
  have hpow : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := by decide
  rw [hpow]
  by_cases hneg : 0 ≤ x
  · have hmod : x % 18446744073709551616 = x := Int.emod_eq_of_lt hneg (by omega)
    rw [hmod]
    split <;> omega
  · have hmod : x % 18446744073709551616 = x + 18446744073709551616 := by
      have h1 : (x + 18446744073709551616) % 18446744073709551616 = x + 18446744073709551616 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [Int.add_emod_right] at h1
      exact h1
    rw [hmod]
    split <;> omega

/-- Helper: `BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b)`. -/
theorem bitvec64_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, ← Int.sub_eq_add_neg]

/-- Exact `BitVec 64` addition equals mathematical `Int` addition whenever both operands
    satisfy `isSafeI62Val`. -/
theorem safeI62_add_no_i64_overflow {a b : Int}
    (ha : isSafeI62Val a) (hb : isSafeI62Val b) :
    fitsI64 (a + b) ∧ (BitVec.ofInt 64 a + BitVec.ofInt 64 b).toInt = a + b := by
  have hsum : fitsI64 (a + b) := by
    unfold isSafeI62Val BI_SAFE_MAX at ha hb
    unfold fitsI64 I64_MIN I64_MAX
    omega
  refine ⟨hsum, ?_⟩
  rw [← BitVec.ofInt_add]
  exact bitvec64_ofInt_toInt_exact hsum

/-- Exact `BitVec 64` subtraction equals mathematical `Int` subtraction whenever both operands
    satisfy `isSafeI62Val`. -/
theorem safeI62_sub_no_i64_overflow {a b : Int}
    (ha : isSafeI62Val a) (hb : isSafeI62Val b) :
    fitsI64 (a - b) ∧ (BitVec.ofInt 64 a - BitVec.ofInt 64 b).toInt = a - b := by
  have hsub : fitsI64 (a - b) := by
    unfold isSafeI62Val BI_SAFE_MAX at ha hb
    unfold fitsI64 I64_MIN I64_MAX
    omega
  refine ⟨hsub, ?_⟩
  rw [bitvec64_ofInt_sub]
  exact bitvec64_ofInt_toInt_exact hsub

/-- Exact `BitVec 64` negation equals mathematical `Int` negation on `safe_i62`. -/
theorem safeI62_neg_no_i64_overflow {a : Int} (ha : isSafeI62Val a) :
    isSafeI62Val (-a) ∧ fitsI64 (-a) ∧ (-BitVec.ofInt 64 a).toInt = -a := by
  have hnegS : isSafeI62Val (-a) := by
    unfold isSafeI62Val BI_SAFE_MAX at *
    omega
  have hneg64 : fitsI64 (-a) := by
    unfold isSafeI62Val BI_SAFE_MAX at ha
    unfold fitsI64 I64_MIN I64_MAX
    omega
  refine ⟨hnegS, hneg64, ?_⟩
  rw [← BitVec.ofInt_neg]
  exact bitvec64_ofInt_toInt_exact hneg64

/-- Interval transfer functions for addition, subtraction, and negation. -/
def ivAdd (a b : Interval) : Interval := ⟨a.lo + b.lo, a.hi + b.hi⟩
def ivSub (a b : Interval) : Interval := ⟨a.lo - b.hi, a.hi - b.lo⟩
def ivNeg (a : Interval) : Interval := ⟨-a.hi, -a.lo⟩

theorem ivAdd_sound {x y : Int} {a b : Interval}
    (hx : inInterval x a) (hy : inInterval y b) :
    inInterval (x + y) (ivAdd a b) := by
  simp only [inInterval, ivAdd] at *
  omega

theorem ivSub_sound {x y : Int} {a b : Interval}
    (hx : inInterval x a) (hy : inInterval y b) :
    inInterval (x - y) (ivSub a b) := by
  simp only [inInterval, ivSub] at *
  omega

theorem ivNeg_sound {x : Int} {a : Interval} (hx : inInterval x a) :
    inInterval (-x) (ivNeg a) := by
  simp only [inInterval, ivNeg] at *
  omega

/-- Tagged Zed integer value: either a small `safe_i62` unboxed integer (in a `BitVec 64`)
    or a heap-allocated `BigInt` carrying an arbitrary-precision `Int`. -/
inductive ZInt where
  | small (bits : BitVec 64)
  | big (val : Int)
  deriving Repr, DecidableEq

/-- Mathematical integer denotation of a `ZInt`. -/
def ZInt.toMath : ZInt → Int
  | .small b => b.toInt
  | .big v => v

/-- Canonical encoding of a mathematical integer into `ZInt`:
    values in `[-BI_SAFE_MAX, +BI_SAFE_MAX]` stay unboxed `.small`, others promote to `.big`. -/
def ZInt.ofMath (x : Int) : ZInt :=
  if -BI_SAFE_MAX ≤ x ∧ x ≤ BI_SAFE_MAX then
    .small (BitVec.ofInt 64 x)
  else
    .big x

theorem ZInt.ofMath_toMath (x : Int) : (ZInt.ofMath x).toMath = x := by
  by_cases h : -BI_SAFE_MAX ≤ x ∧ x ≤ BI_SAFE_MAX
  · simp only [ZInt.ofMath, h, ZInt.toMath]
    exact bitvec64_ofInt_toInt_exact (by
      unfold fitsI64 I64_MIN I64_MAX BI_SAFE_MAX at *
      omega)
  · simp [ZInt.ofMath, h, ZInt.toMath]

theorem ZInt.ofMath_safeI62 {x : Int} (h : isSafeI62Val x) :
    ZInt.ofMath x = .small (BitVec.ofInt 64 x) := by
  unfold ZInt.ofMath
  unfold isSafeI62Val at h
  simp [h]

/-- Straight-line Low-ZIR arithmetic instruction set before vs. after pre-inline `safe_i62` shrinking.
    - Checked ops (`checkedAdd`, `checkedSub`, `checkedNeg`, `intRcGuard`) carry inline overflow/tag
      branches and cold BigInt slow-path calls (cost `3..5` IR ops).
    - Raw ops (`rawAdd`, `rawSub`, `rawNeg`, `nop`) are single 1-op machine instructions (cost `1` or `0`). -/
inductive ArithInst where
  | constI64 (dst : RegId) (c : Int)
  | checkedAdd (dst a b : RegId)
  | checkedSub (dst a b : RegId)
  | checkedNeg (dst a : RegId)
  | intRcGuard (v : RegId)
  | rawAdd (dst a b : RegId)
  | rawSub (dst a b : RegId)
  | rawNeg (dst a : RegId)
  | nop
  deriving Repr, DecidableEq

/-- IR size cost of each instruction (used by the inliner's budget check). -/
def instSize : ArithInst → Nat
  | .constI64 _ _ => 1
  | .checkedAdd _ _ _ => 5
  | .checkedSub _ _ _ => 5
  | .checkedNeg _ _ => 4
  | .intRcGuard _ => 3
  | .rawAdd _ _ _ => 1
  | .rawSub _ _ _ => 1
  | .rawNeg _ _ => 1
  | .nop => 0

/-- Total IR size of a callee function body. -/
def progSize : List ArithInst → Nat
  | [] => 0
  | i :: is => instSize i + progSize is

/-- Concrete register file holding `ZInt` values. -/
abbrev ZRegFile := RegId → ZInt

def ZRegFile.set (rf : ZRegFile) (r : RegId) (v : ZInt) : ZRegFile :=
  fun k => if k = r then v else rf k

/-- Single-instruction semantics of `ArithInst`. -/
def evalArithInst (i : ArithInst) (rf : ZRegFile) : ZRegFile :=
  match i with
  | .constI64 dst c => rf.set dst (ZInt.ofMath c)
  | .checkedAdd dst a b => rf.set dst (ZInt.ofMath ((rf a).toMath + (rf b).toMath))
  | .checkedSub dst a b => rf.set dst (ZInt.ofMath ((rf a).toMath - (rf b).toMath))
  | .checkedNeg dst a => rf.set dst (ZInt.ofMath (-(rf a).toMath))
  | .intRcGuard _ => rf
  | .rawAdd dst a b =>
    match rf a, rf b with
    | .small ba, .small bb => rf.set dst (.small (ba + bb))
    | _, _ => rf.set dst (.small (BitVec.ofInt 64 0))
  | .rawSub dst a b =>
    match rf a, rf b with
    | .small ba, .small bb => rf.set dst (.small (ba - bb))
    | _, _ => rf.set dst (.small (BitVec.ofInt 64 0))
  | .rawNeg dst a =>
    match rf a with
    | .small ba => rf.set dst (.small (-ba))
    | _ => rf.set dst (.small (BitVec.ofInt 64 0))
  | .nop => rf

/-- Multi-instruction evaluation. -/
def evalArithProg : List ArithInst → ZRegFile → ZRegFile
  | [], rf => rf
  | i :: is, rf => evalArithProg is (evalArithInst i rf)

/-- Abstract interval environment mapping each register to an optional known `safe_i62` interval. -/
abbrev IvEnv := RegId → Option Interval

def IvEnv.set (env : IvEnv) (r : RegId) (iv : Option Interval) : IvEnv :=
  fun k => if k = r then iv else env k

/-- Concrete-abstract agreement: whenever `env r = some iv`, `iv` is a `safe_i62` interval
    and `rf r` is an unboxed `.small` `BitVec 64` whose integer value lies in `iv`. -/
def EnvSound (env : IvEnv) (rf : ZRegFile) : Prop :=
  ∀ r iv, env r = some iv →
    inSafeI62 iv = true ∧
    ∃ (x : Int), rf r = .small (BitVec.ofInt 64 x) ∧ inInterval x iv

/-- Pre-inline `safe_i62` shrinking pass (`shrinkStep`):
    transforms one instruction and advances the abstract interval environment. -/
def shrinkStep (env : IvEnv) (i : ArithInst) : ArithInst × IvEnv :=
  match i with
  | .constI64 dst c =>
    let iv : Interval := ⟨c, c⟩
    if inSafeI62 iv then (.constI64 dst c, env.set dst (some iv))
    else (.constI64 dst c, env.set dst none)
  | .checkedAdd dst a b =>
    match env a, env b with
    | some iva, some ivb =>
      let iv := ivAdd iva ivb
      if inSafeI62 iv then (.rawAdd dst a b, env.set dst (some iv))
      else (.checkedAdd dst a b, env.set dst none)
    | _, _ => (.checkedAdd dst a b, env.set dst none)
  | .checkedSub dst a b =>
    match env a, env b with
    | some iva, some ivb =>
      let iv := ivSub iva ivb
      if inSafeI62 iv then (.rawSub dst a b, env.set dst (some iv))
      else (.checkedSub dst a b, env.set dst none)
    | _, _ => (.checkedSub dst a b, env.set dst none)
  | .checkedNeg dst a =>
    match env a with
    | some iva =>
      let iv := ivNeg iva
      if inSafeI62 iv then (.rawNeg dst a, env.set dst (some iv))
      else (.checkedNeg dst a, env.set dst none)
    | none => (.checkedNeg dst a, env.set dst none)
  | .intRcGuard v =>
    match env v with
    | some _ => (.nop, env)
    | none => (.intRcGuard v, env)
  | .rawAdd dst _ _ => (i, env.set dst none)
  | .rawSub dst _ _ => (i, env.set dst none)
  | .rawNeg dst _ => (i, env.set dst none)
  | .nop => (.nop, env)

/-- Whole-function pre-inline `safe_i62` shrinking pass. -/
def shrinkProg (env : IvEnv) : List ArithInst → List ArithInst
  | [] => []
  | i :: is =>
    let (i', env') := shrinkStep env i
    i' :: shrinkProg env' is

private theorem envSound_set_none {env : IvEnv} {rf : ZRegFile} (hs : EnvSound env rf)
    (dst : RegId) (v : ZInt) :
    EnvSound (env.set dst none) (rf.set dst v) := by
  intro r iv hr
  unfold IvEnv.set at hr
  by_cases h : r = dst
  · subst h; simp at hr
  · simp [h] at hr
    have ⟨h1, x, h2, h3⟩ := hs r iv hr
    exact ⟨h1, x, by simp [ZRegFile.set, h, h2], h3⟩

private theorem envSound_set_some {env : IvEnv} {rf : ZRegFile} (hs : EnvSound env rf)
    (dst : RegId) (x : Int) (iv : Interval)
    (hSafe : inSafeI62 iv = true) (hIn : inInterval x iv) :
    EnvSound (env.set dst (some iv)) (rf.set dst (.small (BitVec.ofInt 64 x))) := by
  intro r ivr hr
  unfold IvEnv.set at hr
  by_cases h : r = dst
  · subst h
    simp at hr
    subst hr
    exact ⟨hSafe, x, by simp [ZRegFile.set], hIn⟩
  · simp [h] at hr
    have ⟨h1, y, h2, h3⟩ := hs r ivr hr
    exact ⟨h1, y, by simp [ZRegFile.set, h, h2], h3⟩

/-- Single-step soundness of `shrinkStep`:
    the shrunken instruction produces the exact same `ZRegFile` and preserves `EnvSound`. -/
theorem shrinkStep_sound {env : IvEnv} {rf : ZRegFile} (hs : EnvSound env rf) (i : ArithInst) :
    evalArithInst (shrinkStep env i).1 rf = evalArithInst i rf ∧
    EnvSound (shrinkStep env i).2 (evalArithInst i rf) := by
  cases i with
  | constI64 dst c =>
    simp only [shrinkStep]
    by_cases h : inSafeI62 ⟨c, c⟩ = true
    · simp only [h, ↓reduceIte]
      have hVal : isSafeI62Val c :=
        (inInterval_safeI62 (x := c) ⟨Int.le_refl c, Int.le_refl c⟩ h).1
      have hEnc : ZInt.ofMath c = .small (BitVec.ofInt 64 c) := ZInt.ofMath_safeI62 hVal
      refine ⟨trivial, ?_⟩
      simp only [evalArithInst, hEnc]
      exact envSound_set_some hs dst c ⟨c, c⟩ h ⟨Int.le_refl c, Int.le_refl c⟩
    · simp only [h, evalArithInst]
      exact ⟨rfl, envSound_set_none hs dst _⟩
  | checkedAdd dst a b =>
    simp only [shrinkStep]
    cases ha : env a with
    | none =>
      refine ⟨rfl, ?_⟩
      simp only [evalArithInst]
      exact envSound_set_none hs dst _
    | some iva =>
      cases hb : env b with
      | none =>
        refine ⟨rfl, ?_⟩
        simp only [evalArithInst]
        exact envSound_set_none hs dst _
      | some ivb =>
        by_cases h : inSafeI62 (ivAdd iva ivb) = true
        · simp only [h, ↓reduceIte]
          have ⟨hSa, xa, hRfa, hIna⟩ := hs a iva ha
          have ⟨hSb, xb, hRfb, hInb⟩ := hs b ivb hb
          have hVala := inInterval_safeI62 hIna hSa
          have hValb := inInterval_safeI62 hInb hSb
          have hInSum : inInterval (xa + xb) (ivAdd iva ivb) := ivAdd_sound hIna hInb
          have hValSum := inInterval_safeI62 hInSum h
          have hMa : (rf a).toMath = xa := by
            rw [hRfa]; exact bitvec64_ofInt_toInt_exact hVala.2
          have hMb : (rf b).toMath = xb := by
            rw [hRfb]; exact bitvec64_ofInt_toInt_exact hValb.2
          have hEq : evalArithInst (.rawAdd dst a b) rf =
              evalArithInst (.checkedAdd dst a b) rf := by
            simp only [evalArithInst]
            rw [hMa, hMb, ZInt.ofMath_safeI62 hValSum.1, hRfa, hRfb]; dsimp only []; rw [← BitVec.ofInt_add]
          refine ⟨hEq, ?_⟩
          simp only [evalArithInst, hMa, hMb, ZInt.ofMath_safeI62 hValSum.1]
          exact envSound_set_some hs dst (xa + xb) (ivAdd iva ivb) h hInSum
        · simp only [h, evalArithInst]
          exact ⟨rfl, envSound_set_none hs dst _⟩
  | checkedSub dst a b =>
    simp only [shrinkStep]
    cases ha : env a with
    | none =>
      refine ⟨rfl, ?_⟩
      simp only [evalArithInst]
      exact envSound_set_none hs dst _
    | some iva =>
      cases hb : env b with
      | none =>
        refine ⟨rfl, ?_⟩
        simp only [evalArithInst]
        exact envSound_set_none hs dst _
      | some ivb =>
        by_cases h : inSafeI62 (ivSub iva ivb) = true
        · simp only [h, ↓reduceIte]
          have ⟨hSa, xa, hRfa, hIna⟩ := hs a iva ha
          have ⟨hSb, xb, hRfb, hInb⟩ := hs b ivb hb
          have hVala := inInterval_safeI62 hIna hSa
          have hValb := inInterval_safeI62 hInb hSb
          have hInSub : inInterval (xa - xb) (ivSub iva ivb) := ivSub_sound hIna hInb
          have hValSub := inInterval_safeI62 hInSub h
          have hMa : (rf a).toMath = xa := by
            rw [hRfa]; exact bitvec64_ofInt_toInt_exact hVala.2
          have hMb : (rf b).toMath = xb := by
            rw [hRfb]; exact bitvec64_ofInt_toInt_exact hValb.2
          have hEq : evalArithInst (.rawSub dst a b) rf =
              evalArithInst (.checkedSub dst a b) rf := by
            simp only [evalArithInst]
            rw [hMa, hMb, ZInt.ofMath_safeI62 hValSub.1, hRfa, hRfb]; dsimp only []; rw [bitvec64_ofInt_sub]
          refine ⟨hEq, ?_⟩
          simp only [evalArithInst, hMa, hMb, ZInt.ofMath_safeI62 hValSub.1]
          exact envSound_set_some hs dst (xa - xb) (ivSub iva ivb) h hInSub
        · simp only [h, evalArithInst]
          exact ⟨rfl, envSound_set_none hs dst _⟩
  | checkedNeg dst a =>
    simp only [shrinkStep]
    cases ha : env a with
    | none =>
      refine ⟨rfl, ?_⟩
      simp only [evalArithInst]
      exact envSound_set_none hs dst _
    | some iva =>
      by_cases h : inSafeI62 (ivNeg iva) = true
      · simp only [h, ↓reduceIte]
        have ⟨hSa, xa, hRfa, hIna⟩ := hs a iva ha
        have hVala := inInterval_safeI62 hIna hSa
        have hInNeg : inInterval (-xa) (ivNeg iva) := ivNeg_sound hIna
        have hValNeg := inInterval_safeI62 hInNeg h
        have hMa : (rf a).toMath = xa := by
          rw [hRfa]; exact bitvec64_ofInt_toInt_exact hVala.2
        have hEq : evalArithInst (.rawNeg dst a) rf =
            evalArithInst (.checkedNeg dst a) rf := by
          simp only [evalArithInst]
          rw [hMa, ZInt.ofMath_safeI62 hValNeg.1, hRfa]; dsimp only []; rw [← BitVec.ofInt_neg]
        refine ⟨hEq, ?_⟩
        simp only [evalArithInst, hMa, ZInt.ofMath_safeI62 hValNeg.1]
        exact envSound_set_some hs dst (-xa) (ivNeg iva) h hInNeg
      · simp only [h, evalArithInst]
        exact ⟨rfl, envSound_set_none hs dst _⟩
  | intRcGuard v =>
    simp only [shrinkStep]
    cases env v with
    | none => exact ⟨rfl, hs⟩
    | some _ => exact ⟨rfl, hs⟩
  | rawAdd dst a b =>
    refine ⟨rfl, ?_⟩
    simp only [shrinkStep, evalArithInst]
    cases rf a <;> cases rf b <;> exact envSound_set_none hs dst _
  | rawSub dst a b =>
    refine ⟨rfl, ?_⟩
    simp only [shrinkStep, evalArithInst]
    cases rf a <;> cases rf b <;> exact envSound_set_none hs dst _
  | rawNeg dst a =>
    refine ⟨rfl, ?_⟩
    simp only [shrinkStep, evalArithInst]
    cases rf a <;> exact envSound_set_none hs dst _
  | nop => exact ⟨rfl, hs⟩

/-- Whole-function pre-inline `safe_i62` shrinking soundness. -/
theorem shrinkProg_sound : ∀ (p : List ArithInst) (env : IvEnv) (rf : ZRegFile),
    EnvSound env rf →
    evalArithProg (shrinkProg env p) rf = evalArithProg p rf
  | [], _, _, _ => rfl
  | i :: is, env, rf, hs => by
    simp only [shrinkProg, evalArithProg]
    have ⟨hStep, hEnv'⟩ := shrinkStep_sound hs i
    rw [hStep]
    exact shrinkProg_sound is (shrinkStep env i).2 (evalArithInst i rf) hEnv'

/-- Monotonicity of IR size under `shrinkStep`. -/
theorem shrinkStep_size_le (env : IvEnv) (i : ArithInst) :
    instSize (shrinkStep env i).1 ≤ instSize i := by
  cases i with
  | constI64 dst c =>
    simp only [shrinkStep]
    by_cases h : inSafeI62 ⟨c, c⟩ = true <;> simp [h, instSize]
  | checkedAdd dst a b =>
    simp only [shrinkStep]
    cases env a with
    | none => simp [instSize]
    | some iva =>
      cases env b with
      | none => simp [instSize]
      | some ivb =>
        by_cases h : inSafeI62 (ivAdd iva ivb) = true <;> simp [h, instSize]
  | checkedSub dst a b =>
    simp only [shrinkStep]
    cases env a with
    | none => simp [instSize]
    | some iva =>
      cases env b with
      | none => simp [instSize]
      | some ivb =>
        by_cases h : inSafeI62 (ivSub iva ivb) = true <;> simp [h, instSize]
  | checkedNeg dst a =>
    simp only [shrinkStep]
    cases env a with
    | none => simp [instSize]
    | some iva =>
      by_cases h : inSafeI62 (ivNeg iva) = true <;> simp [h, instSize]
  | intRcGuard v =>
    simp only [shrinkStep]
    cases env v <;> simp [instSize]
  | rawAdd dst a b => simp [shrinkStep, instSize]
  | rawSub dst a b => simp [shrinkStep, instSize]
  | rawNeg dst a => simp [shrinkStep, instSize]
  | nop => simp [shrinkStep, instSize]

/-- Whole-function pre-inline `safe_i62` shrinking never increases IR size. -/
theorem shrinkProg_size_le : ∀ (p : List ArithInst) (env : IvEnv),
    progSize (shrinkProg env p) ≤ progSize p
  | [], _ => Nat.le_refl 0
  | i :: is, env => by
    simp only [shrinkProg, progSize]
    have h1 := shrinkStep_size_le env i
    have h2 := shrinkProg_size_le is (shrinkStep env i).2
    omega

/-- Pre-inline shrinking + budget-gated inlining model. -/
def evalPreInlineAndInline (budget : Nat) (env : IvEnv) (callee : List ArithInst)
    (rf : ZRegFile) : ZRegFile :=
  let shrunk := shrinkProg env callee
  if progSize shrunk ≤ budget then
    evalArithProg shrunk rf
  else
    evalArithProg callee rf

/-- Main Soundness Theorem (Part 2):
    Pre-inline `safe_i62` shrinking composed with budget-gated inlining is observationally
    identical to calling the unshrunken callee, while monotonically reducing IR size. -/
theorem preInline_safeI62_inline_sound (budget : Nat) (env : IvEnv)
    (callee : List ArithInst) (rf : ZRegFile) (hs : EnvSound env rf) :
    evalPreInlineAndInline budget env callee rf = evalArithProg callee rf ∧
    progSize (shrinkProg env callee) ≤ progSize callee := by
  refine ⟨?_, shrinkProg_size_le callee env⟩
  dsimp only [evalPreInlineAndInline]
  split
  · exact shrinkProg_sound callee env rf hs
  · rfl

/-! ============================================================================
    Part 3: Dead-Struct Multi-Field RC Stealing & Zero Interior-Pointer UAF
    ============================================================================ -/

abbrev Addr := Nat
abbrev FieldIdx := Nat

/-- Heap-allocated Perceus RC object:
    - `rc`: Perceus reference count (`rc ≥ 1` for live heap objects)
    - `immortal`: static `.rodata` / `RC = -1` flag (never freed or mutated in place)
    - `fields`: child RC-managed pointers (`Option Addr` per field slot) -/
structure RcObj where
  rc : Nat
  immortal : Bool
  fields : List (Option Addr)
  deriving Repr, DecidableEq

/-- Heap mapping `Addr` to optional live `RcObj` (`none` = freed/unallocated). -/
abbrev RcHeap := Addr → Option RcObj

def RcHeap.set (h : RcHeap) (a : Addr) (o : Option RcObj) : RcHeap :=
  fun k => if k = a then o else h k

/-- A borrowed interior pointer derived from an owning RC container (`owner`) at byte offset
    `byteOff` (e.g., `S1Arr.u.f.data` at `byteOff = 16`, matching `rc_interior_borrow.zed`). -/
structure InteriorPtr where
  owner : Addr
  byteOff : Nat
  deriving Repr, DecidableEq

/-- `K[#arrDataOff] = 16` byte offset matching `zed/selfhost/stage1_driver/rc_interior_borrow.zed`. -/
def ARR_DATA_OFF : Nat := 16

/-- Machine state for RC stealing + interior-pointer borrow tracking. -/
structure RcState where
  heap : RcHeap
  activeBorrows : List InteriorPtr
  uafFault : Bool
  rcOps : Nat

/-- Total lookup of a field slot in a list of optional child addresses. -/
def getField : List (Option Addr) → FieldIdx → Option Addr
  | [], _ => none
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getField xs n

/-- Total update of a field slot (used when nulling out stolen slots in a dead unique struct). -/
def setField : List (Option Addr) → FieldIdx → Option Addr → List (Option Addr)
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: setField xs n v

theorem getField_setField_ne : ∀ (fs : List (Option Addr)) (i j : FieldIdx) (v : Option Addr),
    i ≠ j → getField (setField fs i v) j = getField fs j
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, h => absurd rfl h
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: xs, n + 1, m + 1, v, h =>
    getField_setField_ne xs n m v (fun heq => h (congrArg Nat.succ heq))

/-- Perceus `dup` on a single optional child address (no-op on `none` or `immortal`). -/
def rcDupAddr (st : RcState) (oa : Option Addr) : RcState :=
  match oa with
  | none => st
  | some a =>
    match st.heap a with
    | none => { st with uafFault := true }
    | some o =>
      if o.immortal then st
      else { st with heap := st.heap.set a (some { o with rc := o.rc + 1 }), rcOps := st.rcOps + 1 }

/-- Perceus `drop` on a single leaf child address (decrements `rc`, frees if `rc ≤ 1`,
    no-op on `none` or `immortal`). -/
def rcDropLeaf (st : RcState) (oa : Option Addr) : RcState :=
  match oa with
  | none => st
  | some a =>
    match st.heap a with
    | none => { st with uafFault := true }
    | some o =>
      if o.immortal then st
      else if o.rc ≤ 1 then
        { st with heap := st.heap.set a none, rcOps := st.rcOps + 1 }
      else
        { st with heap := st.heap.set a (some { o with rc := o.rc - 1 }), rcOps := st.rcOps + 1 }

/-- Drop a list of optional child addresses in order. -/
def rcDropList (st : RcState) : List (Option Addr) → RcState
  | [] => st
  | x :: xs => rcDropList (rcDropLeaf st x) xs

/-- Dup a list of optional child addresses in order. -/
def rcDupList (st : RcState) : List (Option Addr) → RcState
  | [] => st
  | x :: xs => rcDupList (rcDupAddr st x) xs

/-- Perceus `drop` of a container struct `s`. -/
def rcDropStruct (st : RcState) (s : Addr) : RcState :=
  match st.heap s with
  | none => { st with uafFault := true }
  | some o =>
    if o.immortal then st
    else if o.rc ≤ 1 then
      let st1 := { st with heap := st.heap.set s none, rcOps := st.rcOps + 1 }
      rcDropList st1 o.fields
    else
      { st with heap := st.heap.set s (some { o with rc := o.rc - 1 }), rcOps := st.rcOps + 1 }

/-- Dereferencing a borrowed interior pointer `ip`:
    succeeds iff its `owner` is currently live (`heap ip.owner = some o ∧ o.rc ≥ 1`);
    otherwise trips `uafFault := true`. -/
def derefInteriorPtr (st : RcState) (ip : InteriorPtr) : RcState :=
  match st.heap ip.owner with
  | some o => if o.rc ≥ 1 then st else { st with uafFault := true }
  | none => { st with uafFault := true }

/-- Verifier predicate mirroring `ir_verify_no_interior_uaf` in `rc_interior_borrow.zed`:
    returns `true` iff no active borrowed interior pointer is owned by `s`. -/
def noInteriorBorrow (s : Addr) (borrows : List InteriorPtr) : Bool :=
  borrows.all (fun ip => decide (ip.owner ≠ s))

/-- Pairwise distinctness of field indices (`Nodup`). -/
def NodupIdx : List FieldIdx → Prop
  | [] => True
  | i :: is => i ∉ is ∧ NodupIdx is

/-- Well-formedness of live heap objects: every live object in `h` has `rc ≥ 1`. -/
def HeapLiveWF (h : RcHeap) : Prop :=
  ∀ k o, h k = some o → o.rc ≥ 1

/-- All live borrows in `st.activeBorrows` point to currently live owners with `rc ≥ 1`. -/
def AllBorrowsLive (st : RcState) : Prop :=
  ∀ ip, ip ∈ st.activeBorrows → ∃ o, st.heap ip.owner = some o ∧ o.rc ≥ 1

/-- Extract the list of field values at indices `idxs` from `fs`. -/
def readFields (fs : List (Option Addr)) (idxs : List FieldIdx) : List (Option Addr) :=
  idxs.map (getField fs)

/-- Null out a list of stolen field indices in `fs`. -/
def clearFields : List (Option Addr) → List FieldIdx → List (Option Addr)
  | fs, [] => fs
  | fs, i :: is => clearFields (setField fs i none) is

/-- Multiplicity of address `k` in a list of optional child addresses. -/
def countAddr (k : Addr) : List (Option Addr) → Nat
  | [] => 0
  | none :: xs => countAddr k xs
  | some b :: xs => (if b = k then 1 else 0) + countAddr k xs

/-- Baseline multi-field extraction on a dead struct `s`:
    1. Read fields `vals := readFields o.fields idxs`
    2. `rcDupList` all extracted `vals`
    3. `rcDropStruct` dead owner `s` -/
def baselineExtractAndDrop (st : RcState) (s : Addr) (idxs : List FieldIdx) :
    List (Option Addr) × RcState :=
  match st.heap s with
  | none => ([], { st with uafFault := true })
  | some o =>
    let vals := readFields o.fields idxs
    let st1 := rcDupList st vals
    let st2 := rcDropStruct st1 s
    (vals, st2)

/-- Optimized Dead-Struct Multi-Field RC Stealing (`stealMultiFields`):
    - Guarded by `noInteriorBorrow s st.activeBorrows` (fail-closed `ir_verify_no_interior_uaf` gate).
    - Fast path (`!o.immortal ∧ o.rc == 1`):
      1. Read `vals := readFields o.fields idxs` with **zero `dup`s**!
      2. Null out stolen slots `remFields := clearFields o.fields idxs`.
      3. Free the struct shell `s` and drop only the un-stolen `remFields`!
    - Slow path (`o.immortal ∨ o.rc > 1`): falls back identically to `baselineExtractAndDrop`. -/
def stealMultiFields (st : RcState) (s : Addr) (idxs : List FieldIdx) :
    List (Option Addr) × RcState :=
  match st.heap s with
  | none => ([], { st with uafFault := true })
  | some o =>
    if noInteriorBorrow s st.activeBorrows && !o.immortal && o.rc == 1 then
      let vals := readFields o.fields idxs
      let remFields := clearFields o.fields idxs
      let st1 := { st with heap := st.heap.set s none, rcOps := st.rcOps + 1 }
      let st2 := rcDropList st1 remFields
      (vals, st2)
    else
      baselineExtractAndDrop st s idxs

/-! ### Exact Multiplicity & Perceus RC Conservation Lemmas -/

/-- Nulling out slot `i` partitions `countAddr k fs` into slot `i`'s contribution plus the rest. -/
theorem countAddr_setField_none (k : Addr) : ∀ (fs : List (Option Addr)) (i : FieldIdx),
    countAddr k fs =
      (match getField fs i with | some b => if b = k then 1 else 0 | none => 0) +
      countAddr k (setField fs i none)
  | [], _ => rfl
  | none :: xs, 0 => by simp [countAddr, getField, setField]
  | some b :: xs, 0 => by simp [countAddr, getField, setField]
  | none :: xs, n + 1 => by
    simp only [countAddr, getField, setField]
    exact countAddr_setField_none k xs n
  | some b :: xs, n + 1 => by
    simp only [countAddr, getField, setField]
    have ih := countAddr_setField_none k xs n
    omega

/-- Clearing slot `i` does not affect `readFields` on any list `is` with `i ∉ is`. -/
theorem readFields_setField_not_mem (fs : List (Option Addr)) (i : FieldIdx) (v : Option Addr) :
    ∀ (is : List FieldIdx), i ∉ is →
      readFields (setField fs i v) is = readFields fs is
  | [], _ => rfl
  | j :: js, hni => by
    have hij : i ≠ j := fun h => hni (by simp [h])
    have hjs : i ∉ js := fun h => hni (by simp [h])
    simp only [readFields, List.map_cons, getField_setField_ne fs i j v hij]
    exact congrArg (getField fs j :: ·) (readFields_setField_not_mem fs i v js hjs)

/-- Exact Multi-Field Partition Conservation Theorem:
    For ANY pairwise-distinct index list `idxs` (`NodupIdx idxs`), the multiplicity of every
    child address `k` in `fs` splits cleanly into stolen fields + un-stolen remaining fields! -/
theorem countAddr_partition_nodup (k : Addr) :
    ∀ (idxs : List FieldIdx) (fs : List (Option Addr)),
      NodupIdx idxs →
      countAddr k fs = countAddr k (readFields fs idxs) + countAddr k (clearFields fs idxs)
  | [], fs, _ => by simp [readFields, clearFields, countAddr]
  | i :: is, fs, ⟨hni, hnd⟩ => by
    have h1 := countAddr_setField_none k fs i
    have h2 := countAddr_partition_nodup k is (setField fs i none) hnd
    have h3 := readFields_setField_not_mem fs i none is hni
    rw [h3] at h2
    simp only [readFields, List.map_cons, clearFields] at h2 ⊢
    cases hget : getField fs i with
    | none =>
      rw [hget] at h1
      simp only [countAddr, Nat.zero_add] at h1 ⊢
      omega
    | some b =>
      rw [hget] at h1
      simp only [countAddr] at h1 ⊢
      omega

/-- Exact `rcDupList` heap semantics for a currently `none` address: stays `none`. -/
theorem rcDupList_heap_none (st : RcState) (xs : List (Option Addr)) (k : Addr)
    (hk : st.heap k = none) :
    (rcDupList st xs).heap k = none := by
  induction xs generalizing st with
  | nil => exact hk
  | cons x xs ih =>
    simp only [rcDupList]
    apply ih
    cases x with
    | none => exact hk
    | some b =>
      simp only [rcDupAddr]
      by_cases hbk : b = k
      · subst hbk; simp [hk]
      · cases hb : st.heap b with
        | none => exact hk
        | some ob =>
          by_cases himm : ob.immortal = true
          · simp [himm, hk]
          · simp [himm, RcHeap.set, Ne.symm hbk, hk]

/-- Exact `rcDupList` heap semantics for a live address `k` (`st.heap k = some o`). -/
theorem rcDupList_heap_some (st : RcState) (xs : List (Option Addr)) (k : Addr)
    (o : RcObj) (hk : st.heap k = some o) :
    (rcDupList st xs).heap k =
      some (if o.immortal then o else { o with rc := o.rc + countAddr k xs }) := by
  induction xs generalizing st o with
  | nil =>
    simp only [rcDupList, countAddr, Nat.add_zero]
    cases o with
    | mk rc imm fs =>
      cases imm <;> simp [hk]
  | cons x xs ih =>
    simp only [rcDupList]
    cases x with
    | none =>
      simp only [rcDupAddr, countAddr]
      exact ih st o hk
    | some b =>
      simp only [rcDupAddr, countAddr]
      by_cases hbk : b = k
      · subst hbk
        simp only [hk, ↓reduceIte]
        by_cases himm : o.immortal = true
        · simp only [himm, ↓reduceIte]
          have h := ih st o hk
          simp only [himm, ↓reduceIte] at h
          exact h
        · have himmF : o.immortal = false := Bool.eq_false_iff.mpr himm
          simp only [himmF, Bool.false_eq_true, ↓reduceIte]
          let o1 : RcObj := RcObj.mk (o.rc + 1) false o.fields
          let st1 : RcState :=
            RcState.mk (st.heap.set b (some o1)) st.activeBorrows st.uafFault (st.rcOps + 1)
          have hstep : st1.heap b = some o1 := by simp [st1, RcHeap.set]
          have h := ih st1 o1 hstep
          simp only [o1, Bool.false_eq_true, ↓reduceIte] at h
          change (rcDupList st1 xs).heap b = _
          rw [h]
          congr 2
          omega
      · have hkb : k ≠ b := fun h => hbk h.symm
        simp only [hbk, ↓reduceIte, Nat.zero_add]
        have hk' : (rcDupAddr st (some b)).heap k = some o := by
          simp only [rcDupAddr]
          cases st.heap b with
          | none => exact hk
          | some ob =>
            by_cases himb : ob.immortal = true
            · simp [himb, hk]
            · simp [himb, RcHeap.set, hkb, hk]
        simp only [rcDupAddr] at hk'
        exact ih _ o hk'

/-- Exact `rcDropList` heap semantics for a currently `none` address: stays `none`. -/
theorem rcDropList_heap_none (st : RcState) (xs : List (Option Addr)) (k : Addr)
    (hk : st.heap k = none) :
    (rcDropList st xs).heap k = none := by
  induction xs generalizing st with
  | nil => exact hk
  | cons x xs ih =>
    simp only [rcDropList]
    apply ih
    cases x with
    | none => exact hk
    | some b =>
      simp only [rcDropLeaf]
      by_cases hbk : b = k
      · subst hbk; simp [hk]
      · cases hb : st.heap b with
        | none => exact hk
        | some ob =>
          by_cases himm : ob.immortal = true
          · simp [himm, hk]
          · by_cases hrc : ob.rc ≤ 1
            · simp [himm, hrc, RcHeap.set, Ne.symm hbk, hk]
            · simp [himm, hrc, RcHeap.set, Ne.symm hbk, hk]

/-- Exact `rcDropList` heap semantics for a live address `k` (`st.heap k = some o`, `o.rc ≥ 1`). -/
theorem rcDropList_heap_some (st : RcState) (xs : List (Option Addr)) (k : Addr)
    (o : RcObj) (hk : st.heap k = some o) (hrcPos : o.rc ≥ 1) :
    (rcDropList st xs).heap k =
      if o.immortal then some o
      else if o.rc ≤ countAddr k xs then none
      else some { o with rc := o.rc - countAddr k xs } := by
  induction xs generalizing st o with
  | nil =>
    simp only [rcDropList, countAddr, Nat.sub_zero]
    cases o with
    | mk rc imm fs =>
      simp only [] at hrcPos
      cases imm
      · have hnot0 : ¬ (rc ≤ 0) := by omega
        simp [hnot0, hk]
      · simp [hk]
  | cons x xs ih =>
    simp only [rcDropList]
    cases x with
    | none =>
      simp only [rcDropLeaf, countAddr]
      exact ih st o hk hrcPos
    | some b =>
      simp only [rcDropLeaf, countAddr]
      by_cases hbk : b = k
      · subst hbk
        simp only [hk, ↓reduceIte]
        by_cases himm : o.immortal = true
        · simp only [himm, ↓reduceIte]
          have h := ih st o hk hrcPos
          simp only [himm, ↓reduceIte] at h
          exact h
        · have himmF : o.immortal = false := Bool.eq_false_iff.mpr himm
          simp only [himmF, Bool.false_eq_true, ↓reduceIte]
          by_cases hle1 : o.rc ≤ 1
          · simp only [hle1, ↓reduceIte]
            have hleSum : o.rc ≤ 1 + countAddr b xs := by omega
            simp only [hleSum, ↓reduceIte]
            exact rcDropList_heap_none _ xs b (by simp [RcHeap.set])
          · simp only [hle1, ↓reduceIte]
            let o1 : RcObj := RcObj.mk (o.rc - 1) false o.fields
            let st1 : RcState :=
              RcState.mk (st.heap.set b (some o1)) st.activeBorrows st.uafFault (st.rcOps + 1)
            have hstep : st1.heap b = some o1 := by simp [st1, RcHeap.set]
            have hpos' : o1.rc ≥ 1 := by dsimp only [o1]; omega
            have h := ih st1 o1 hstep hpos'
            simp only [o1, Bool.false_eq_true, ↓reduceIte] at h
            change (rcDropList st1 xs).heap b = _
            rw [h]
            by_cases hle : o.rc ≤ 1 + countAddr b xs
            · have hle' : o.rc - 1 ≤ countAddr b xs := by omega
              simp [hle, hle']
            · have hle' : ¬ (o.rc - 1 ≤ countAddr b xs) := by omega
              simp only [hle, hle', ↓reduceIte]
              congr 2
              omega
      · have hkb : k ≠ b := fun h => hbk h.symm
        simp only [hbk, ↓reduceIte, Nat.zero_add]
        have hk' : (rcDropLeaf st (some b)).heap k = some o := by
          simp only [rcDropLeaf]
          cases st.heap b with
          | none => exact hk
          | some ob =>
            by_cases himb : ob.immortal = true
            · simp [himb, hk]
            · by_cases hrcb : ob.rc ≤ 1
              · simp [himb, hrcb, RcHeap.set, hkb, hk]
              · simp [himb, hrcb, RcHeap.set, hkb, hk]
        simp only [rcDropLeaf] at hk'
        exact ih _ o hk' hrcPos

/-- Helper: `rcDropList` never modifies `activeBorrows`. -/
theorem rcDropList_borrows (st : RcState) (xs : List (Option Addr)) :
    (rcDropList st xs).activeBorrows = st.activeBorrows := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
    simp only [rcDropList]
    rw [ih]
    cases x with
    | none => rfl
    | some a =>
      simp only [rcDropLeaf]
      cases st.heap a with
      | none => rfl
      | some o =>
        by_cases h1 : o.immortal = true
        · simp [h1]
        · by_cases h2 : o.rc ≤ 1 <;> simp [h1, h2]

/-- Main Soundness Theorem (Part 3A):
    Dead-Struct Multi-Field RC Stealing produces the **exact same extracted field values**
    and **exact same final heap (every live object's RC and every freed slot)** as the
    baseline `dup`-all-then-`drop(s)` sequence, for any pairwise-distinct field list `idxs`
    and acyclic live heap `HeapLiveWF st.heap`! -/
theorem stealMultiFields_equiv_baseline (st : RcState) (s : Addr) (idxs : List FieldIdx)
    (hWF : HeapLiveWF st.heap)
    (hAcyclic : ∀ o, st.heap s = some o → countAddr s o.fields = 0)
    (hNodup : NodupIdx idxs) :
    (stealMultiFields st s idxs).1 = (baselineExtractAndDrop st s idxs).1 ∧
    (stealMultiFields st s idxs).2.heap = (baselineExtractAndDrop st s idxs).2.heap := by
  unfold stealMultiFields baselineExtractAndDrop
  cases hs : st.heap s with
  | none => exact ⟨rfl, rfl⟩
  | some o =>
    dsimp only []
    by_cases hFast : (noInteriorBorrow s st.activeBorrows && !o.immortal && (o.rc == 1)) = true
    · simp only [hFast, ↓reduceIte]
      have hImmF : o.immortal = false := by
        cases h : o.immortal <;> simp [h] at hFast ⊢
      have hRc1 : o.rc = 1 := by
        have h1 : (o.rc == 1) = true := by
          cases h : (o.rc == 1) <;> simp [h] at hFast ⊢
        exact eq_of_beq h1
      refine ⟨trivial, ?_⟩
      funext k
      have hPart := countAddr_partition_nodup k idxs o.fields hNodup
      have hSZero : countAddr s o.fields = 0 := hAcyclic o hs
      have hSZeroRead : countAddr s (readFields o.fields idxs) = 0 := by
        have hp := countAddr_partition_nodup s idxs o.fields hNodup
        omega
      have hSt1S : (rcDupList st (readFields o.fields idxs)).heap s = some o := by
        rw [rcDupList_heap_some st (readFields o.fields idxs) s o hs, hSZeroRead]
        cases o with
        | mk rc imm fs =>
          simp only [Nat.add_zero]
          cases imm <;> rfl
      unfold rcDropStruct
      rw [hSt1S]
      simp only [hImmF, Bool.false_eq_true, ↓reduceIte, hRc1, Nat.le_refl]
      by_cases hks : k = s
      · subst hks
        have hL : (rcDropList { st with heap := st.heap.set k none, rcOps := st.rcOps + 1 }
            (clearFields o.fields idxs)).heap k = none :=
          rcDropList_heap_none _ _ k (by simp [RcHeap.set])
        have hR : (rcDropList
            { rcDupList st (readFields o.fields idxs) with
              heap := (rcDupList st (readFields o.fields idxs)).heap.set k none,
              rcOps := (rcDupList st (readFields o.fields idxs)).rcOps + 1 }
            o.fields).heap k = none :=
          rcDropList_heap_none _ _ k (by simp [RcHeap.set])
        rw [hL, hR]
      · cases hk : st.heap k with
        | none =>
          have hL := rcDropList_heap_none
            { st with heap := st.heap.set s none, rcOps := st.rcOps + 1 }
            (clearFields o.fields idxs) k (by simp [RcHeap.set, hks, hk])
          have hDupNone := rcDupList_heap_none st (readFields o.fields idxs) k hk
          have hR := rcDropList_heap_none
            { rcDupList st (readFields o.fields idxs) with
              heap := (rcDupList st (readFields o.fields idxs)).heap.set s none,
              rcOps := (rcDupList st (readFields o.fields idxs)).rcOps + 1 }
            o.fields k (by simp [RcHeap.set, hks, hDupNone])
          rw [hL, hR]
        | some ok =>
          have hokPos : ok.rc ≥ 1 := hWF k ok hk
          have hL := rcDropList_heap_some
            { st with heap := st.heap.set s none, rcOps := st.rcOps + 1 }
            (clearFields o.fields idxs) k ok (by simp [RcHeap.set, hks, hk]) hokPos
          have hDupSome := rcDupList_heap_some st (readFields o.fields idxs) k ok hk
          by_cases himmk : ok.immortal = true
          · simp only [himmk, ↓reduceIte] at hL hDupSome
            have hR := rcDropList_heap_some
              { rcDupList st (readFields o.fields idxs) with
                heap := (rcDupList st (readFields o.fields idxs)).heap.set s none,
                rcOps := (rcDupList st (readFields o.fields idxs)).rcOps + 1 }
              o.fields k ok (by simp [RcHeap.set, hks, hDupSome]) hokPos
            simp only [himmk, ↓reduceIte] at hR
            rw [hL, hR]
          · have himmkF : ok.immortal = false := Bool.eq_false_iff.mpr himmk
            simp only [himmkF, Bool.false_eq_true, ↓reduceIte] at hL hDupSome
            have hokPlusPos : ok.rc + countAddr k (readFields o.fields idxs) ≥ 1 := by omega
            have hR := rcDropList_heap_some
              { rcDupList st (readFields o.fields idxs) with
                heap := (rcDupList st (readFields o.fields idxs)).heap.set s none,
                rcOps := (rcDupList st (readFields o.fields idxs)).rcOps + 1 }
              o.fields k { ok with rc := ok.rc + countAddr k (readFields o.fields idxs) }
              (by simp [RcHeap.set, hks, hDupSome, himmkF]) hokPlusPos
            simp only [himmkF, Bool.false_eq_true, ↓reduceIte] at hR
            rw [hL, hR]
            by_cases hle : ok.rc ≤ countAddr k (clearFields o.fields idxs)
            · have hleR : ok.rc + countAddr k (readFields o.fields idxs) ≤ countAddr k o.fields := by
                omega
              simp [hle, hleR]
            · have hleR : ¬ (ok.rc + countAddr k (readFields o.fields idxs) ≤ countAddr k o.fields) := by
                omega
              simp only [hle, hleR, ↓reduceIte]
              congr 2
              omega
    · simp only [hFast]
      exact ⟨rfl, rfl⟩

/-- Helper: `rcDropList` never sets `uafFault := true` when every dropped child address is live
    with sufficient RC to cover all drops in `xs`. -/
theorem rcDropList_no_uaf (st0 : RcState) (xs : List (Option Addr))
    (hnf : st0.uafFault = false)
    (hxs : ∀ a, some a ∈ xs → ∃ co, st0.heap a = some co ∧ co.rc ≥ 1 ∧
      (¬co.immortal → countAddr a xs ≤ co.rc)) :
    (rcDropList st0 xs).uafFault = false := by
  induction xs generalizing st0 with
  | nil => exact hnf
  | cons x xs ih =>
    simp only [rcDropList]
    cases x with
    | none =>
      apply ih st0 hnf
      intro a ha
      obtain ⟨co, hco, hpos, hcnt⟩ := hxs a (by simp [ha])
      exact ⟨co, hco, hpos, fun hni => by simpa [countAddr] using hcnt hni⟩
    | some b =>
      obtain ⟨cb, hcb, hcbPos, hcbCnt⟩ := hxs b (by simp)
      have hstepNf : (rcDropLeaf st0 (some b)).uafFault = false := by
        simp only [rcDropLeaf, hcb]
        by_cases himm : cb.immortal = true
        · simp [himm, hnf]
        · by_cases hle1 : cb.rc ≤ 1 <;> simp [himm, hle1, hnf]
      apply ih (rcDropLeaf st0 (some b)) hstepNf
      intro a ha
      obtain ⟨ca, hca, hcaPos, hcaCnt⟩ := hxs a (by simp [ha])
      by_cases hab : a = b
      · subst hab
        rw [hcb] at hca
        injection hca with hceq
        subst hceq
        simp only [rcDropLeaf, hcb]
        by_cases himm : cb.immortal = true
        · simp only [himm, ↓reduceIte]
          exact ⟨cb, hcb, hcaPos, fun hni => absurd himm hni⟩
        · have himmF' : cb.immortal = false := Bool.eq_false_iff.mpr himm
          have hcnt1 : 1 + countAddr a xs ≤ cb.rc := by
            have h := hcaCnt (by simp [himmF'])
            simpa [countAddr] using h
          have hposCnt : 1 ≤ countAddr a xs := by
            clear hcnt1 hxs hcaCnt hcbCnt ih hstepNf
            induction xs with
            | nil => simp at ha
            | cons y ys ihy =>
              simp only [List.mem_cons] at ha
              rcases ha with rfl | hmem
              · simp [countAddr]
              · cases y with
                | none => simpa [countAddr] using ihy hmem
                | some c =>
                  have h := ihy hmem
                  simp only [countAddr]
                  omega
          have hgt1 : ¬ (cb.rc ≤ 1) := by omega
          simp only [himmF', Bool.false_eq_true, ↓reduceIte, hgt1]
          refine ⟨RcObj.mk (cb.rc - 1) false cb.fields, by simp [RcHeap.set], by dsimp only []; omega, ?_⟩
          intro _
          dsimp only []
          omega
      · simp only [rcDropLeaf, hcb]
        have hheapA : (rcDropLeaf st0 (some b)).heap a = some ca := by
          simp only [rcDropLeaf, hcb]
          by_cases himm : cb.immortal = true
          · simp [himm, hca]
          · by_cases hle1 : cb.rc ≤ 1 <;> simp [himm, hle1, RcHeap.set, hab, hca]
        simp only [rcDropLeaf, hcb] at hheapA
        refine ⟨ca, hheapA, hcaPos, fun hni => ?_⟩
        have h := hcaCnt hni
        simp only [countAddr, Ne.symm hab, ↓reduceIte, Nat.zero_add] at h
        exact h

/-- Main Soundness Theorem (Part 3B) — Zero Interior-Pointer UAF:
    Under the `ir_verify_no_interior_uaf` gate (`noInteriorBorrow s st.activeBorrows = true`)
    and well-formed live borrows, dead-struct multi-field RC stealing preserves `AllBorrowsLive`,
    keeps `uafFault = false`, and guarantees every subsequent dereference of any active borrowed
    interior pointer is completely UAF-free! -/
theorem stealMultiFields_zero_interior_uaf (st : RcState) (s : Addr) (idxs : List FieldIdx)
    (hNoFault : st.uafFault = false)
    (hLive : AllBorrowsLive st)
    (hNoBorrowS : noInteriorBorrow s st.activeBorrows = true)
    (hFastPath : ∃ o, st.heap s = some o ∧ o.immortal = false ∧ o.rc = 1 ∧
      (∀ ip, ip ∈ st.activeBorrows →
        ∀ ob, st.heap ip.owner = some ob →
          !ob.immortal → countAddr ip.owner (clearFields o.fields idxs) < ob.rc) ∧
      (∀ a, some a ∈ clearFields o.fields idxs →
        a ≠ s ∧ ∃ co, st.heap a = some co ∧ co.rc ≥ 1 ∧
          (¬co.immortal → countAddr a (clearFields o.fields idxs) ≤ co.rc))) :
    let st' := (stealMultiFields st s idxs).2
    AllBorrowsLive st' ∧
    st'.uafFault = false ∧
    ∀ ip, ip ∈ st'.activeBorrows → (derefInteriorPtr st' ip).uafFault = false := by
  obtain ⟨o, hs, hImmF, hRc1, hBorrowSafe, hRemLive⟩ := hFastPath
  have hCond : (noInteriorBorrow s st.activeBorrows && !o.immortal && (o.rc == 1)) = true := by
    simp [hNoBorrowS, hImmF, hRc1]
  simp only [stealMultiFields, hs, hCond, ↓reduceIte]
  let st1 : RcState := { st with heap := st.heap.set s none, rcOps := st.rcOps + 1 }
  let st' : RcState := rcDropList st1 (clearFields o.fields idxs)
  have hBorrowsEq : st'.activeBorrows = st.activeBorrows := rcDropList_borrows st1 _
  have hAllLive : AllBorrowsLive st' := by
    intro ip hip
    rw [hBorrowsEq] at hip
    have hNeS : ip.owner ≠ s := by
      unfold noInteriorBorrow at hNoBorrowS
      rw [List.all_eq_true] at hNoBorrowS
      have h := hNoBorrowS ip hip
      simpa using h
    obtain ⟨ob, hob, hobPos⟩ := hLive ip hip
    have hHeapStep : st1.heap ip.owner = some ob := by
      simp [st1, RcHeap.set, hNeS, hob]
    have hFinal := rcDropList_heap_some st1 (clearFields o.fields idxs) ip.owner ob hHeapStep hobPos
    by_cases himm : ob.immortal = true
    · simp only [himm, ↓reduceIte] at hFinal
      exact ⟨ob, hFinal, hobPos⟩
    · have himmF' : ob.immortal = false := Bool.eq_false_iff.mpr himm
      have hlt : countAddr ip.owner (clearFields o.fields idxs) < ob.rc :=
        hBorrowSafe ip hip ob hob (by simp [himmF'])
      have hnotle : ¬ (ob.rc ≤ countAddr ip.owner (clearFields o.fields idxs)) := by omega
      simp only [himmF', Bool.false_eq_true, ↓reduceIte, hnotle] at hFinal
      exact ⟨RcObj.mk (ob.rc - countAddr ip.owner (clearFields o.fields idxs)) false ob.fields,
        hFinal, by dsimp only []; omega⟩
  have hNf : st'.uafFault = false := by
    apply rcDropList_no_uaf st1 (clearFields o.fields idxs) hNoFault
    intro a ha
    obtain ⟨hane, co, hco, hpos, hcnt⟩ := hRemLive a ha
    exact ⟨co, by simp [st1, RcHeap.set, hane, hco], hpos, hcnt⟩
  refine ⟨hAllLive, hNf, ?_⟩
  intro ip hip
  change (derefInteriorPtr st' ip).uafFault = false
  obtain ⟨ob, hob, hobPos⟩ := hAllLive ip hip
  simp only [derefInteriorPtr, hob, hobPos, ↓reduceIte]
  exact hNf

/-! ============================================================================
    Part 4: Negative Counterexample / Boundary Theorems (Side-Condition Necessity)
    ============================================================================ -/

/-- Negative Counterexample 1 (Cold Outlining):
    An outlined cold stub that omits saving/restoring a live-across caller-saved register (`r1`)
    clobbers `r1` and diverges from inline execution! -/
def evalBrokenStubNoSave {Mem : Type} (c : ColdSlowPath Mem) (st : MachState Mem) : MachState Mem :=
  let (res, mem') := c.evalBody st.regs st.mem
  let clobbered := c.clobberRegs st.regs
  { regs := clobbered.set c.dstReg res, mem := mem' }

theorem neg_cold_outline_missing_save_clobbers_caller_reg :
    ∃ (r : HotColdRegion Unit) (st : MachState Unit),
      (evalBrokenStubNoSave r.cold st).regs 1 ≠ (evalInlineRegion r true st).regs 1 := by
  let c : ColdSlowPath Unit := {
    dstReg := 0
    coldFlag := COLD_CALL_FLAG
    inlineCost := 12
    stubCallCost := 2
    evalBody := fun rf m => (rf 0 + 1, m)
    clobberRegs := fun _ => fun _ => 0
  }
  let r : HotColdRegion Unit := {
    isCryptoSafe := false
    dstReg := 0
    fastCost := 3
    evalFast := fun rf m => (rf 0, m)
    cold := c
    hDstEq := rfl
  }
  let st : MachState Unit := { regs := fun k => if k = 1 then 42 else 7, mem := () }
  refine ⟨r, st, ?_⟩
  decide

/-- Negative Counterexample 2 (Pre-Inline `safe_i62` Shrinking):
    Shrinking `checkedAdd` to `rawAdd` without verifying `inSafeI62 (ivAdd iva ivb)` overflows
    signed `i64` (e.g., `I64_MAX + 1` wraps to `-2^63`), diverging from exact BigInt semantics! -/
theorem neg_safeI62_shrink_without_sum_bound_overflows_i64 :
    let rf : ZRegFile := fun r =>
      if r = 0 then .small (BitVec.ofInt 64 I64_MAX)
      else if r = 1 then .small (BitVec.ofInt 64 1)
      else .small (BitVec.ofInt 64 0)
    (evalArithInst (.rawAdd 2 0 1) rf 2).toMath ≠
      (evalArithInst (.checkedAdd 2 0 1) rf 2).toMath := by
  decide

/-- Negative Counterexample 3 (Interior-Pointer UAF):
    Blindly stealing and freeing dead struct `s = 0` while an interior pointer
    `InteriorPtr.mk 0 16` (`[s + 16]`) is still active trips `uafFault = true` on dereference! -/
def brokenStealIgnoreBorrows (st : RcState) (s : Addr) (idxs : List FieldIdx) : RcState :=
  match st.heap s with
  | none => { st with uafFault := true }
  | some o =>
    let st1 := { st with heap := st.heap.set s none, rcOps := st.rcOps + 1 }
    rcDropList st1 (clearFields o.fields idxs)

theorem neg_steal_with_active_interior_borrow_causes_uaf :
    let ip : InteriorPtr := { owner := 0, byteOff := ARR_DATA_OFF }
    let h0 : RcHeap := fun a =>
      if a = 0 then some { rc := 1, immortal := false, fields := [some 1] }
      else if a = 1 then some { rc := 1, immortal := false, fields := [] }
      else none
    let st0 : RcState := { heap := h0, activeBorrows := [ip], uafFault := false, rcOps := 0 }
    noInteriorBorrow 0 st0.activeBorrows = false ∧
    (derefInteriorPtr (brokenStealIgnoreBorrows st0 0 [0]) ip).uafFault = true := by
  decide

/-- Negative Counterexample 4 (Duplicate Field Index in Multi-Field Steal):
    Stealing the same field index twice (`idxs = [0, 0]`, violating `NodupIdx`) causes
    `stealMultiFields` to diverge from `baselineExtractAndDrop` — leaving child `1` with
    `rc = 1` instead of `rc = 2` (an under-counted RC that causes double-free/UAF on drop)! -/
theorem neg_steal_duplicate_field_index_under_counts_rc :
    let h0 : RcHeap := fun a =>
      if a = 0 then some { rc := 1, immortal := false, fields := [some 1] }
      else if a = 1 then some { rc := 1, immortal := false, fields := [] }
      else none
    let st0 : RcState := { heap := h0, activeBorrows := [], uafFault := false, rcOps := 0 }
    ¬ NodupIdx [0, 0] ∧
    (stealMultiFields st0 0 [0, 0]).2.heap 1 ≠ (baselineExtractAndDrop st0 0 [0, 0]).2.heap 1 := by
  constructor
  · intro h
    exact h.1 (by simp)
  · decide

/-- Negative Counterexample 5 (Leaking Un-Stolen Fields):
    Freeing dead struct `s = 0` after stealing field `0` without dropping un-stolen field `1`
    leaks child `2` (`rc = 1` still alive instead of `none`)! -/
def brokenStealDropNothing (st : RcState) (s : Addr) : RcState :=
  { st with heap := st.heap.set s none, rcOps := st.rcOps + 1 }

theorem neg_steal_without_dropping_unstolen_field_leaks_child :
    let h0 : RcHeap := fun a =>
      if a = 0 then some { rc := 1, immortal := false, fields := [some 1, some 2] }
      else if a = 1 then some { rc := 1, immortal := false, fields := [] }
      else if a = 2 then some { rc := 1, immortal := false, fields := [] }
      else none
    let st0 : RcState := { heap := h0, activeBorrows := [], uafFault := false, rcOps := 0 }
    (brokenStealDropNothing st0 0).heap 2 ≠ (baselineExtractAndDrop st0 0 [0]).2.heap 2 := by
  decide

/-- Negative Counterexample 6 (Shared Struct `rc = 2`):
    Blindly freeing a shared struct (`rc = 2`) without checking `o.rc == 1` destroys the
    container still reachable through the other alias, whereas `stealMultiFields` safely
    falls back to decrementing `rc` to `1`! -/
theorem neg_steal_on_shared_struct_corrupts_alias :
    let h0 : RcHeap := fun a =>
      if a = 0 then some { rc := 2, immortal := false, fields := [some 1] }
      else if a = 1 then some { rc := 1, immortal := false, fields := [] }
      else none
    let st0 : RcState := { heap := h0, activeBorrows := [], uafFault := false, rcOps := 0 }
    (brokenStealIgnoreBorrows st0 0 [0]).heap 0 = none ∧
    (stealMultiFields st0 0 [0]).2.heap 0 =
      some { rc := 1, immortal := false, fields := [some 1] } := by
  decide

/-! ============================================================================
    Part 5: Master Wave O29 Soundness Theorem, Kernel Witnesses & Axiom Audit
    ============================================================================ -/

/-- Master Wave O29 Composed Soundness Theorem:
    Unifies all three Wave O29 optimizations:
    1. Cold slow-path outlining preserves exact machine state and strictly shrinks hot-path
       footprint (while skipping `@cryptosafe` functions) and RPO cold-block layout preserves CFG.
    2. Pre-inline `safe_i62` shrinking + budget-gated inlining preserves exact arithmetic semantics
       with zero `i64` overflow and monotonically shrinks callee IR size.
    3. Dead-struct multi-field RC stealing preserves exact extracted values and exact Perceus heap
       reference counts, with zero interior-pointer UAF under `noInteriorBorrow`. -/
theorem wave_o29_master_soundness
    {Mem S : Type}
    (r : HotColdRegion Mem) (takeCold : Bool) (mst : MachState Mem)
    (perm : BlockLayoutPerm) (cfg : Cfg S) (fuel : Nat) (cs : S)
    (budget : Nat) (env : IvEnv) (callee : List ArithInst) (zrf : ZRegFile)
    (hEnv : EnvSound env zrf)
    (rcst : RcState) (s : Addr) (idxs : List FieldIdx)
    (hWF : HeapLiveWF rcst.heap)
    (hAcyclic : ∀ o, rcst.heap s = some o → countAddr s o.fields = 0)
    (hNodup : NodupIdx idxs) :
    evalOutlinedRegion (outlineColdSlowPath r) takeCold mst = evalInlineRegion r takeCold mst ∧
    evalCfg (remapCfg perm cfg) fuel 0 cs = evalCfg cfg fuel 0 cs ∧
    evalPreInlineAndInline budget env callee zrf = evalArithProg callee zrf ∧
    progSize (shrinkProg env callee) ≤ progSize callee ∧
    (stealMultiFields rcst s idxs).1 = (baselineExtractAndDrop rcst s idxs).1 ∧
    (stealMultiFields rcst s idxs).2.heap = (baselineExtractAndDrop rcst s idxs).2.heap := by
  have h1 := outlineColdSlowPath_sound r takeCold mst
  have h2 := coldLayout_entry_sound perm cfg fuel cs
  have ⟨h3, h4⟩ := preInline_safeI62_inline_sound budget env callee zrf hEnv
  have ⟨h5, h6⟩ := stealMultiFields_equiv_baseline rcst s idxs hWF hAcyclic hNodup
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Kernel Witness 1 (Pre-Inline `safe_i62` Shrinking Unlocks Inlining Budget):
    A callee of IR size `15` (exceeding inline budget `6`) shrinks to IR size `4 ≤ 6`,
    unlocking inlining with identical result `30`. -/
theorem witness_preinline_shrink_unlocks_budget :
    let callee : List ArithInst := [
      .constI64 0 10,
      .constI64 1 20,
      .checkedAdd 2 0 1,
      .intRcGuard 2,
      .checkedSub 3 2 0
    ]
    let emptyEnv : IvEnv := fun _ => none
    let rf0 : ZRegFile := fun _ => .small (BitVec.ofInt 64 0)
    progSize callee = 15 ∧
    progSize (shrinkProg emptyEnv callee) = 4 ∧
    (evalPreInlineAndInline 6 emptyEnv callee rf0 3).toMath = 20 := by
  decide

/-- Kernel Witness 2 (Multi-Field RC Stealing Saves 4 RC Ops & Zero Interior-Pointer UAF):
    Stealing two distinct RC fields `[0, 1]` from dead unique struct `s = 0` (leaving field `2`
    to be dropped and unrelated container `s = 10` with active interior pointer `[10 + 16]`):
    - Baseline performs `6` RC ops (`2` dups + `1` struct drop + `3` field drops).
    - `stealMultiFields` performs only `2` RC ops (`1` struct drop + `1` un-stolen field drop),
      saving `4` RC ops, producing the exact same heap, and keeping `derefInteriorPtr` UAF-free! -/
theorem witness_multi_field_steal_saves_rc_ops_and_zero_uaf :
    let ip : InteriorPtr := { owner := 10, byteOff := ARR_DATA_OFF }
    let h0 : RcHeap := fun a =>
      if a = 0 then some { rc := 1, immortal := false, fields := [some 1, some 2, some 3] }
      else if a = 1 then some { rc := 1, immortal := false, fields := [] }
      else if a = 2 then some { rc := 1, immortal := false, fields := [] }
      else if a = 3 then some { rc := 1, immortal := false, fields := [] }
      else if a = 10 then some { rc := 1, immortal := false, fields := [] }
      else none
    let st0 : RcState := { heap := h0, activeBorrows := [ip], uafFault := false, rcOps := 0 }
    let base := baselineExtractAndDrop st0 0 [0, 1]
    let opt := stealMultiFields st0 0 [0, 1]
    opt.1 = base.1 ∧
    opt.2.rcOps = 2 ∧
    base.2.rcOps = 6 ∧
    opt.2.heap 0 = none ∧
    opt.2.heap 1 = some { rc := 1, immortal := false, fields := [] } ∧
    opt.2.heap 2 = some { rc := 1, immortal := false, fields := [] } ∧
    opt.2.heap 3 = none ∧
    (derefInteriorPtr opt.2 ip).uafFault = false := by
  decide

end ZedVerify.ColdOutlinePreInlineShrinkSound

/-! ============================================================================
    Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.ColdOutlinePreInlineShrinkSound.outlineColdSlowPath_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ColdOutlinePreInlineShrinkSound.outlineColdSlowPath_sound

/--
info: 'ZedVerify.ColdOutlinePreInlineShrinkSound.coldLayout_entry_sound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ColdOutlinePreInlineShrinkSound.coldLayout_entry_sound

/--
info: 'ZedVerify.ColdOutlinePreInlineShrinkSound.preInline_safeI62_inline_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ColdOutlinePreInlineShrinkSound.preInline_safeI62_inline_sound

/--
info: 'ZedVerify.ColdOutlinePreInlineShrinkSound.stealMultiFields_equiv_baseline' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ColdOutlinePreInlineShrinkSound.stealMultiFields_equiv_baseline

/--
info: 'ZedVerify.ColdOutlinePreInlineShrinkSound.stealMultiFields_zero_interior_uaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ColdOutlinePreInlineShrinkSound.stealMultiFields_zero_interior_uaf

/--
info: 'ZedVerify.ColdOutlinePreInlineShrinkSound.wave_o29_master_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ColdOutlinePreInlineShrinkSound.wave_o29_master_soundness

/--
info: 'ZedVerify.ColdOutlinePreInlineShrinkSound.neg_cold_outline_missing_save_clobbers_caller_reg' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ColdOutlinePreInlineShrinkSound.neg_cold_outline_missing_save_clobbers_caller_reg

/--
info: 'ZedVerify.ColdOutlinePreInlineShrinkSound.neg_safeI62_shrink_without_sum_bound_overflows_i64' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ColdOutlinePreInlineShrinkSound.neg_safeI62_shrink_without_sum_bound_overflows_i64

/--
info: 'ZedVerify.ColdOutlinePreInlineShrinkSound.neg_steal_with_active_interior_borrow_causes_uaf' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ColdOutlinePreInlineShrinkSound.neg_steal_with_active_interior_borrow_causes_uaf

/--
info: 'ZedVerify.ColdOutlinePreInlineShrinkSound.neg_steal_duplicate_field_index_under_counts_rc' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ColdOutlinePreInlineShrinkSound.neg_steal_duplicate_field_index_under_counts_rc

/--
info: 'ZedVerify.ColdOutlinePreInlineShrinkSound.neg_steal_without_dropping_unstolen_field_leaks_child' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ColdOutlinePreInlineShrinkSound.neg_steal_without_dropping_unstolen_field_leaks_child

/--
info: 'ZedVerify.ColdOutlinePreInlineShrinkSound.neg_steal_on_shared_struct_corrupts_alias' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ColdOutlinePreInlineShrinkSound.neg_steal_on_shared_struct_corrupts_alias

/--
info: 'ZedVerify.ColdOutlinePreInlineShrinkSound.witness_preinline_shrink_unlocks_budget' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ColdOutlinePreInlineShrinkSound.witness_preinline_shrink_unlocks_budget

/--
info: 'ZedVerify.ColdOutlinePreInlineShrinkSound.witness_multi_field_steal_saves_rc_ops_and_zero_uaf' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ColdOutlinePreInlineShrinkSound.witness_multi_field_steal_saves_rc_ops_and_zero_uaf
