/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Low-ZIR V3 Optimization Pipeline Soundness —
    (1) Induction-Variable Strength Reduction (`ir_opt_iv_sr.zed`)
    (2) Strict-IEEE-754 `f64` SLP Vectorization (`ir_opt_slp_f64.zed`)
    (3) Intra-Block Dead-Store Elimination & Loop-Invariant Scalar Accumulator
        Store Sinking (`ir_opt_store_sink.zed`)
    (4) String/Bytes Scan Hoisting, Immutability Provenance, Body-Dominated BCE,
        Inline Word-Load Byte Extraction & Bump-Arena Non-Escape Reset
        (`ir_opt_str_bytes_scan.zed`, `ir_opt_str_bytes.zed`, `ir_opt_bump_arena.zed`)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/IrIvsrSlpSinkStrArenaV3Sound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formalization covering:
    Part 1 — 64-Bit Modular Word Algebra (`BitVec 64`), Exact Slot/Address Memory
             Model, Abstract Strict-IEEE-754 `f64` Algebra, and `@cryptosafe`
             Constant-Time Leakage Traces
    Part 2 — Induction-Variable Strength Reduction (IV-SR): All 5 Derived-IV Forms
             (`srMul`, `srAff`, `srAddIv`, `srShl3`, `srPtrShl3`), Wrapping `BitVec 64`
             Simulation Across Arbitrary Trip Counts, Register-Pressure Guarding,
             and `@cryptosafe` Verbatim Skip
    Part 3 — Strict-IEEE-754 `f64` SLP Vectorization: 2-Lane XMM & 4-Lane YMM
             Contiguous/Broadcast/In-Place Vector Equivalence, Strict Left-to-Right
             `dot4` Horizontal Reduction Without FP Associativity, 4-Lane Independent
             `outer4` Accumulators, and AVX2/FMA/`@cryptosafe` Gating
    Part 4 — Intra-Block Dead-Store Elimination (DSE) with Load/Call/Wipe/Secret
             Barriers and Loop-Invariant Scalar Accumulator Store Sinking (0-Trip
             and N-Trip Exit Memory Equivalence)
    Part 5 — String/Bytes Scan Hoisting (`NONNULL_CTORS`, `READONLY_SYMS`, `LEN_SYMS`),
             Handle Immutability & Length Hoisting, Body-Dominated BCE (`i < len - k`),
             Inline 64-Bit Word-Load Byte Extraction, and Bump-Arena Non-Escape Reset
    Part 6 — Unified V3 Pass Pipeline Composition, Fail-Closed `ir_validate` Gate,
             and `@cryptosafe` Constant-Time Non-Interference Preservation
    Part 7 — Constructive Negative-Control Counterexamples (14 Theorems Proving
             Strict Necessity of Every Guard & Precondition)
    Part 8 — Kernel-Checked Executable Positive & Negative Witnesses (`decide` / `rfl`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/IrIvsrSlpSinkStrArenaV3Sound.lean
-/

namespace ZedVerify.IrIvsrSlpSinkStrArenaV3Sound

/-! ============================================================================
    Part 1: 64-Bit Modular Word Algebra (`BitVec 64`), Exact Memory Model,
            Strict-IEEE-754 `f64` Operations, and `@cryptosafe` Leakage Traces
    ============================================================================ -/

/-- Machine 64-bit word (exact two's-complement / modular $2^{64}$ arithmetic). -/
abbrev Word64 := BitVec 64

/-- Byte address in flat linear memory. -/
abbrev Addr := Nat

/-- Base-register identifier in Low-ZIR SSA IR. -/
abbrev VReg := Nat

/-- Memory slot addressed by `(base_vreg, signed_imm_offset)`. -/
structure SlotId where
  base : VReg
  off  : Int
  deriving DecidableEq, Repr

/-- Flat word-addressed memory mapping byte addresses to 64-bit words. -/
abbrev WordMem := Addr → Word64

/-- Write a 64-bit word at byte address `a` in memory `m`. -/
def memWrite (m : WordMem) (a : Addr) (v : Word64) : WordMem :=
  fun x => if x == a then v else m x

/-- Read a 64-bit word at byte address `a` in memory `m`. -/
def memRead (m : WordMem) (a : Addr) : Word64 := m a

theorem memRead_write_same (m : WordMem) (a : Addr) (v : Word64) :
    memRead (memWrite m a v) a = v := by
  simp [memRead, memWrite]

theorem memRead_write_other (m : WordMem) (a b : Addr) (v : Word64) (h : b ≠ a) :
    memRead (memWrite m a v) b = memRead m b := by
  have hne : (b == a) = false := beq_false_of_ne h
  simp [memRead, memWrite, hne]

theorem memWrite_overwrite (m : WordMem) (a : Addr) (v1 v2 : Word64) :
    memWrite (memWrite m a v1) a v2 = memWrite m a v2 := by
  funext x
  by_cases hx : x = a
  · subst hx; simp [memWrite]
  · have hne : (x == a) = false := beq_false_of_ne hx
    simp [memWrite, hne]

theorem memWrite_comm (m : WordMem) (a b : Addr) (va vb : Word64) (h : a ≠ b) :
    memWrite (memWrite m a va) b vb = memWrite (memWrite m b vb) a va := by
  funext x
  by_cases hxb : x = b
  · have hxa : x ≠ a := fun h1 => h (h1.symm.trans hxb)
    have h1 : (x == a) = false := beq_false_of_ne hxa
    have h2 : (x == b) = true := beq_iff_eq.mpr hxb
    simp [memWrite, h1, h2]
  · by_cases hxa : x = a
    · have h1 : (x == a) = true := beq_iff_eq.mpr hxa
      have h2 : (x == b) = false := beq_false_of_ne hxb
      simp [memWrite, h1, h2]
    · have h1 : (x == a) = false := beq_false_of_ne hxa
      have h2 : (x == b) = false := beq_false_of_ne hxb
      simp [memWrite, h1, h2]

theorem memWrite_self_noop (m : WordMem) (a : Addr) :
    memWrite m a (memRead m a) = m := by
  funext x
  by_cases hx : x = a
  · subst hx; simp [memWrite, memRead]
  · have hne : (x == a) = false := beq_false_of_ne hx
    simp [memWrite, hne]

/-- Address `x` lies in the half-open byte range `[lo, lo + len)`. -/
def inByteRange (x lo len : Addr) : Prop :=
  lo ≤ x ∧ x < lo + len

/-- Two byte ranges `[lo1, lo1 + len1)` and `[lo2, lo2 + len2)` are disjoint. -/
def disjointByteRange (lo1 len1 lo2 len2 : Addr) : Prop :=
  lo1 + len1 ≤ lo2 ∨ lo2 + len2 ≤ lo1

theorem disjointByteRange_symm {lo1 len1 lo2 len2 : Addr}
    (h : disjointByteRange lo1 len1 lo2 len2) :
    disjointByteRange lo2 len2 lo1 len1 := by
  cases h with
  | inl h1 => exact Or.inr h1
  | inr h2 => exact Or.inl h2

theorem disjointByteRange_ne {lo1 len1 lo2 len2 x y : Addr}
    (hd : disjointByteRange lo1 len1 lo2 len2)
    (hx : inByteRange x lo1 len1) (hy : inByteRange y lo2 len2) : x ≠ y := by
  intro heq
  subst heq
  cases hd with
  | inl h1 => exact Nat.not_lt_of_ge (Nat.le_trans h1 hy.1) hx.2
  | inr h2 => exact Nat.not_lt_of_ge (Nat.le_trans h2 hx.1) hy.2

/-- Exact `BitVec 64` wrapping-arithmetic identities used by IV-SR. -/
theorem bv64_add_mul_step (a b c : Word64) :
    (a + b) * c = a * c + b * c :=
  BitVec.add_mul

theorem bv64_mul_add_step (a b c : Word64) :
    a * (b + c) = a * b + a * c :=
  BitVec.mul_add

theorem bv64_ofNat_succ_mul (k : Nat) (step : Word64) :
    BitVec.ofNat 64 (k + 1) * step = BitVec.ofNat 64 k * step + step := by
  have h1 : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k + BitVec.ofNat 64 1 := by
    rw [BitVec.ofNat_add]
  rw [h1, BitVec.add_mul]
  have h2 : BitVec.ofNat 64 1 * step = step := BitVec.one_mul step
  rw [h2]

/-- Exact equivalence between left shift by 3 and multiplication by 8 in `BitVec 64`. -/
theorem bv64_shl3_eq_mul8 (x : Word64) :
    x <<< (3 : Nat) = x * (8#64) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]

/-- Distributivity of left shift by 3 over wrapping 64-bit addition. -/
theorem bv64_shl3_add (x y : Word64) :
    (x + y) <<< (3 : Nat) = (x <<< (3 : Nat)) + (y <<< (3 : Nat)) := by
  rw [bv64_shl3_eq_mul8, bv64_shl3_eq_mul8, bv64_shl3_eq_mul8]
  exact BitVec.add_mul

/-- Parametric IEEE-754 `f64` operation table. Crucially, NO associativity or
    commutativity is assumed, mirroring strict IEEE-754 semantics in `zedc`. -/
structure F64Ops (F : Type) where
  zero : F
  add  : F → F → F
  sub  : F → F → F
  mul  : F → F → F
  div  : F → F → F
  sqrt : F → F
  neg  : F → F
  fma  : F → F → F → F

/-- Flat `f64` memory mapping byte addresses to IEEE-754 values of type `F`. -/
abbrev F64Mem (F : Type) := Addr → F

def f64Write {F : Type} (m : F64Mem F) (a : Addr) (v : F) : F64Mem F :=
  fun x => if x == a then v else m x

def f64Read {F : Type} (m : F64Mem F) (a : Addr) : F := m a

theorem f64Read_write_same {F : Type} (m : F64Mem F) (a : Addr) (v : F) :
    f64Read (f64Write m a v) a = v := by
  simp [f64Read, f64Write]

theorem f64Read_write_other {F : Type} (m : F64Mem F) (a b : Addr) (v : F) (h : b ≠ a) :
    f64Read (f64Write m a v) b = f64Read m b := by
  have hne : (b == a) = false := beq_false_of_ne h
  simp [f64Read, f64Write, hne]

/-- Observable side-channel leakage event for `@cryptosafe` constant-time analysis. -/
inductive LeakEvent where
  | leakBranch  (cond : Bool)
  | leakMemAddr (addr : Addr)
  | leakCall    (sym : Nat)
  | leakSimdOp  (width : Nat) (opCode : Nat)
  deriving DecidableEq, Repr

/-- Leakage trace emitted during execution of a function. -/
abbrev LeakTrace := List LeakEvent

/-- Security label of an SSA value or memory operation. -/
inductive SecLevel where
  | pub
  | sec
  deriving DecidableEq, Repr

/-- Constant-time non-interference predicate: for any two inputs that agree on
    public data (`lowEq`), execution emits bit-identical leakage traces. -/
def CTNonInterf {State : Type} (lowEq : State → State → Prop)
    (traceOf : State → LeakTrace) : Prop :=
  ∀ s1 s2, lowEq s1 s2 → traceOf s1 = traceOf s2

theorem ct_noninterf_preserved_by_trace_eq {State : Type}
    {lowEq : State → State → Prop} {t1 t2 : State → LeakTrace}
    (hct : CTNonInterf lowEq t1) (heq : ∀ s, t2 s = t1 s) :
    CTNonInterf lowEq t2 := by
  intro s1 s2 hlow
  rw [heq s1, heq s2]
  exact hct s1 s2 hlow


/-! ============================================================================
    Part 2: Induction-Variable Strength Reduction (`ir_opt_iv_sr.zed`)
    ============================================================================ -/

/-- Exact IV-SR constants from `zed/selfhost/stage1_driver/ir_opt_iv_sr.zed`. -/
def IVSR_MAX_IV_PER_LOOP : Nat := 2
def IVSR_MAX_HEADER_PHIS : Nat := 10
def IVSR_MAX_LIVE_INS    : Nat := 12
def IVSR_MAX_TOTAL_RP    : Nat := 14
def IVSR_SHIFT_3         : Nat := 3

/-- The five derived induction-variable candidate forms in `ir_opt_iv_sr.zed` (`SK`). -/
inductive IvSrKind where
  | srMul     -- `i * a`
  | srAff     -- `i * a + b + c` (with `c = 0` for 1-add affine `i * a + b`)
  | srAddIv   -- `i + b`
  | srShl3    -- `i << 3`
  | srPtrShl3 -- `b + (i << 3)`
  deriving DecidableEq, Repr

/-- Basic induction variable in a single-preheader, single-latch natural loop:
    `i_0 = init`, `i_{k+1} = i_k + step` (mod $2^{64}$). -/
structure BasicIv where
  init     : Word64
  step     : Word64
  stepInv  : Bool
  stepSec  : SecLevel
  ivSec    : SecLevel
  deriving DecidableEq, Repr

/-- Register-pressure measurements for a candidate loop header (`loop_high_rp`). -/
structure LoopRpInfo where
  headerPhis : Nat
  liveIns    : Nat
  deriving DecidableEq, Repr

/-- Exact register-pressure rejection predicate from `loop_high_rp` in `ir_opt_iv_sr.zed`. -/
def loopHighRp (rp : LoopRpInfo) : Bool :=
  (rp.headerPhis > IVSR_MAX_HEADER_PHIS) ||
  (rp.liveIns > IVSR_MAX_LIVE_INS) ||
  (rp.headerPhis + rp.liveIns > IVSR_MAX_TOTAL_RP)

/-- A derived IV candidate referencing a basic IV and loop-invariant coefficients. -/
structure DerivedIvCand where
  kind     : IvSrKind
  a        : Word64
  b        : Word64
  c        : Word64
  invA     : Bool
  invB     : Bool
  invC     : Bool
  candSec  : SecLevel
  deriving DecidableEq, Repr

/-- Admissibility guard for a single derived IV candidate (`ir_opt_iv_sr.zed`). -/
def ivSrCandAdmissible (cryptosafe : Bool) (rp : LoopRpInfo)
    (iv : BasicIv) (cand : DerivedIvCand) : Bool :=
  (!cryptosafe) &&
  (!loopHighRp rp) &&
  iv.stepInv &&
  (iv.step != 0#64) &&
  (iv.ivSec == SecLevel.pub) &&
  (iv.stepSec == SecLevel.pub) &&
  (cand.candSec == SecLevel.pub) &&
  cand.invA && cand.invB && cand.invC

/-- Admissibility guard for a batch of derived IV candidates in one loop (`<= 2` cap). -/
def ivSrBatchAdmissible (cryptosafe : Bool) (rp : LoopRpInfo)
    (iv : BasicIv) (cands : List DerivedIvCand) : Bool :=
  (cands.length ≤ IVSR_MAX_IV_PER_LOOP) &&
  cands.all (ivSrCandAdmissible cryptosafe rp iv)

/-- Operational value of basic induction variable `iv` at iteration `k`. -/
def evalBasicIv (iv : BasicIv) : Nat → Word64
  | 0     => iv.init
  | k + 1 => evalBasicIv iv k + iv.step

/-- Closed-form theorem for basic IV at arbitrary iteration `k` (exact mod $2^{64}$). -/
theorem evalBasicIv_closed_form (iv : BasicIv) (k : Nat) :
    evalBasicIv iv k = iv.init + BitVec.ofNat 64 k * iv.step := by
  induction k with
  | zero =>
    simp [evalBasicIv]
  | succ k ih =>
    simp only [evalBasicIv, ih]
    rw [bv64_ofNat_succ_mul, BitVec.add_assoc]

/-- Direct (unreduced) evaluation of a derived IV expression at iteration `k`. -/
def evalOrigDerived (iv : BasicIv) (cand : DerivedIvCand) (k : Nat) : Word64 :=
  let i := evalBasicIv iv k
  match cand.kind with
  | IvSrKind.srMul     => i * cand.a
  | IvSrKind.srAff     => i * cand.a + cand.b + cand.c
  | IvSrKind.srAddIv   => i + cand.b
  | IvSrKind.srShl3    => i <<< IVSR_SHIFT_3
  | IvSrKind.srPtrShl3 => cand.b + (i <<< IVSR_SHIFT_3)

/-- Preheader initial value emitted by `emit_pre` in `ir_opt_iv_sr.zed`. -/
def srPreheaderInit (iv : BasicIv) (cand : DerivedIvCand) : Word64 :=
  match cand.kind with
  | IvSrKind.srMul     => iv.init * cand.a
  | IvSrKind.srAff     => iv.init * cand.a + cand.b + cand.c
  | IvSrKind.srAddIv   => iv.init + cand.b
  | IvSrKind.srShl3    => iv.init <<< IVSR_SHIFT_3
  | IvSrKind.srPtrShl3 => cand.b + (iv.init <<< IVSR_SHIFT_3)

/-- Latch additive stride emitted by `emit_pre` / `rewrite_loop` in `ir_opt_iv_sr.zed`. -/
def srLatchStride (iv : BasicIv) (cand : DerivedIvCand) : Word64 :=
  match cand.kind with
  | IvSrKind.srMul     => iv.step * cand.a
  | IvSrKind.srAff     => iv.step * cand.a
  | IvSrKind.srAddIv   => iv.step
  | IvSrKind.srShl3    => iv.step <<< IVSR_SHIFT_3
  | IvSrKind.srPtrShl3 => iv.step <<< IVSR_SHIFT_3

/-- Operational value of the strength-reduced derived PHI at iteration `k`:
    `d_0 = srPreheaderInit`, `d_{k+1} = d_k + srLatchStride`. -/
def evalSrDerived (iv : BasicIv) (cand : DerivedIvCand) : Nat → Word64
  | 0     => srPreheaderInit iv cand
  | k + 1 => evalSrDerived iv cand k + srLatchStride iv cand

/-- Exact `BitVec 64` simulation for `srMul` (`i * a`). -/
theorem ivsr_mul_equiv (iv : BasicIv) (a b c : Word64) (iA iB iC : Bool) (sl : SecLevel) (k : Nat) :
    let cand : DerivedIvCand := ⟨IvSrKind.srMul, a, b, c, iA, iB, iC, sl⟩
    evalSrDerived iv cand k = evalOrigDerived iv cand k := by
  induction k with
  | zero =>
    rfl
  | succ k ih =>
    simp only [evalSrDerived, evalOrigDerived, evalBasicIv, srLatchStride] at ih ⊢
    rw [ih, BitVec.add_mul]

/-- Exact `BitVec 64` simulation for `srAff` (`i * a + b + c`). -/
theorem ivsr_aff_equiv (iv : BasicIv) (a b c : Word64) (iA iB iC : Bool) (sl : SecLevel) (k : Nat) :
    let cand : DerivedIvCand := ⟨IvSrKind.srAff, a, b, c, iA, iB, iC, sl⟩
    evalSrDerived iv cand k = evalOrigDerived iv cand k := by
  induction k with
  | zero =>
    rfl
  | succ k ih =>
    simp only [evalSrDerived, evalOrigDerived, evalBasicIv, srLatchStride] at ih ⊢
    rw [ih, BitVec.add_mul]
    bv_omega

/-- Exact `BitVec 64` simulation for `srAddIv` (`i + b`). -/
theorem ivsr_add_iv_equiv (iv : BasicIv) (a b c : Word64) (iA iB iC : Bool) (sl : SecLevel) (k : Nat) :
    let cand : DerivedIvCand := ⟨IvSrKind.srAddIv, a, b, c, iA, iB, iC, sl⟩
    evalSrDerived iv cand k = evalOrigDerived iv cand k := by
  induction k with
  | zero =>
    rfl
  | succ k ih =>
    simp only [evalSrDerived, evalOrigDerived, evalBasicIv, srLatchStride] at ih ⊢
    rw [ih]
    bv_omega

/-- Exact `BitVec 64` simulation for `srShl3` (`i <<< 3`). -/
theorem ivsr_shl3_equiv (iv : BasicIv) (a b c : Word64) (iA iB iC : Bool) (sl : SecLevel) (k : Nat) :
    let cand : DerivedIvCand := ⟨IvSrKind.srShl3, a, b, c, iA, iB, iC, sl⟩
    evalSrDerived iv cand k = evalOrigDerived iv cand k := by
  induction k with
  | zero =>
    rfl
  | succ k ih =>
    simp only [evalSrDerived, evalOrigDerived, evalBasicIv, srLatchStride, IVSR_SHIFT_3] at ih ⊢
    rw [ih, bv64_shl3_add]

/-- Exact `BitVec 64` simulation for `srPtrShl3` (`b + (i <<< 3)`). -/
theorem ivsr_ptr_shl3_equiv (iv : BasicIv) (a b c : Word64) (iA iB iC : Bool) (sl : SecLevel) (k : Nat) :
    let cand : DerivedIvCand := ⟨IvSrKind.srPtrShl3, a, b, c, iA, iB, iC, sl⟩
    evalSrDerived iv cand k = evalOrigDerived iv cand k := by
  induction k with
  | zero =>
    rfl
  | succ k ih =>
    simp only [evalSrDerived, evalOrigDerived, evalBasicIv, srLatchStride, IVSR_SHIFT_3] at ih ⊢
    rw [ih, bv64_shl3_add, BitVec.add_assoc]

/-- Unified IV-SR Simulation Theorem: for EVERY derived IV kind and EVERY iteration
    `k` (including arbitrary 64-bit modular wraparound), the strength-reduced loop
    produces the exact same 64-bit word as the original loop. -/
theorem ivsr_unified_simulation (iv : BasicIv) (cand : DerivedIvCand) (k : Nat) :
    evalSrDerived iv cand k = evalOrigDerived iv cand k := by
  cases cand with
  | mk kind a b c iA iB iC sl =>
    cases kind with
    | srMul     => exact ivsr_mul_equiv iv a b c iA iB iC sl k
    | srAff     => exact ivsr_aff_equiv iv a b c iA iB iC sl k
    | srAddIv   => exact ivsr_add_iv_equiv iv a b c iA iB iC sl k
    | srShl3    => exact ivsr_shl3_equiv iv a b c iA iB iC sl k
    | srPtrShl3 => exact ivsr_ptr_shl3_equiv iv a b c iA iB iC sl k

/-- Closed-form invariant for the strength-reduced accumulator:
    `evalSrDerived iv cand k = srPreheaderInit iv cand + k * srLatchStride iv cand`. -/
theorem evalSrDerived_closed_form (iv : BasicIv) (cand : DerivedIvCand) (k : Nat) :
    evalSrDerived iv cand k =
      srPreheaderInit iv cand + BitVec.ofNat 64 k * srLatchStride iv cand := by
  induction k with
  | zero =>
    simp [evalSrDerived]
  | succ k ih =>
    simp only [evalSrDerived, ih]
    rw [bv64_ofNat_succ_mul, BitVec.add_assoc]

/-- Register-pressure cap theorem: when `loopHighRp rp = false` and batch size is
    at most `IVSR_MAX_IV_PER_LOOP`, total header PHIs after IV-SR never exceed 12
    and total register pressure never exceeds 16. -/
theorem ivsr_rp_budget_bounded (rp : LoopRpInfo) (cands : List DerivedIvCand)
    (hlow : loopHighRp rp = false)
    (hcap : cands.length ≤ IVSR_MAX_IV_PER_LOOP) :
    rp.headerPhis + cands.length ≤ 12 ∧
    rp.headerPhis + rp.liveIns + cands.length ≤ 16 := by
  simp only [loopHighRp, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at hlow
  rcases hlow with ⟨⟨hphi, _hli⟩, htot⟩
  simp only [IVSR_MAX_HEADER_PHIS, IVSR_MAX_TOTAL_RP, IVSR_MAX_IV_PER_LOOP] at hphi htot hcap
  constructor <;> omega

/-- `@cryptosafe` rejection theorem for IV-SR: any `@cryptosafe` function is
    strictly rejected by `ivSrCandAdmissible`. -/
theorem ivsr_cryptosafe_rejected (rp : LoopRpInfo) (iv : BasicIv) (cand : DerivedIvCand) :
    ivSrCandAdmissible true rp iv cand = false := by
  simp [ivSrCandAdmissible]

/-- Whole-pass IV-SR rewrite model returning `(transformed, stats_reduced)`. -/
structure IvSrLoopState where
  cryptosafe : Bool
  rp         : LoopRpInfo
  iv         : BasicIv
  cands      : List DerivedIvCand
  deriving DecidableEq, Repr

/-- Evaluates all candidate outputs of an `IvSrLoopState` at iteration `k` (original). -/
def evalOrigLoopAll (st : IvSrLoopState) (k : Nat) : List Word64 :=
  st.cands.map (fun c => evalOrigDerived st.iv c k)

/-- Evaluates all candidate outputs after running the gated IV-SR pass at iteration `k`. -/
def evalOptIvSrAll (st : IvSrLoopState) (k : Nat) : List Word64 :=
  if ivSrBatchAdmissible st.cryptosafe st.rp st.iv st.cands then
    st.cands.map (fun c => evalSrDerived st.iv c k)
  else
    st.cands.map (fun c => evalOrigDerived st.iv c k)

/-- End-to-end IV-SR pass equivalence theorem across all candidates in a loop. -/
theorem ivsr_pass_equiv (st : IvSrLoopState) (k : Nat) :
    evalOptIvSrAll st k = evalOrigLoopAll st k := by
  unfold evalOptIvSrAll evalOrigLoopAll
  split
  · apply List.map_congr_left
    intro c _
    exact ivsr_unified_simulation st.iv c k
  · rfl


/-! ============================================================================
    Part 3: Strict-IEEE-754 `f64` SLP Vectorization (`ir_opt_slp_f64.zed`)
    ============================================================================ -/

/-- Exact SLP constants from `zed/selfhost/stage1_driver/ir_opt_slp_f64.zed`. -/
def SLP_WIDTH_2    : Nat := 2
def SLP_WIDTH_4    : Nat := 4
def SLP_LANE_BYTES : Nat := 8

/-- SIMD lane width supported by `ir_opt_slp_f64.zed`. -/
inductive SlpWidth where
  | w2  -- 128-bit XMM (2 × f64)
  | w4  -- 256-bit YMM (4 × f64)
  deriving DecidableEq, Repr

def SlpWidth.lanes : SlpWidth → Nat
  | SlpWidth.w2 => SLP_WIDTH_2
  | SlpWidth.w4 => SLP_WIDTH_4

def SlpWidth.byteSpan (w : SlpWidth) : Nat :=
  w.lanes * SLP_LANE_BYTES

/-- Straight-line `f64` operations vectorized by `ir_opt_slp_f64.zed`. -/
inductive SlpOp where
  | fadd
  | fsub
  | fmul
  | fdiv
  | fsqrt
  | fneg
  deriving DecidableEq, Repr

/-- Apply a scalar/lane `SlpOp` using strict IEEE-754 operation table `ops`. -/
def evalSlpOp {F : Type} (ops : F64Ops F) (op : SlpOp) (x y : F) : F :=
  match op with
  | SlpOp.fadd  => ops.add x y
  | SlpOp.fsub  => ops.sub x y
  | SlpOp.fmul  => ops.mul x y
  | SlpOp.fdiv  => ops.div x y
  | SlpOp.fsqrt => ops.sqrt x
  | SlpOp.fneg  => ops.neg x

/-- Signed 32-bit x86-64 displacement range check (`fits_i32`). -/
def fitsI32 (d : Int) : Bool :=
  (-2147483648 ≤ d) && (d ≤ 2147483647)

/-- Target x86-64 SIMD ISA feature flags (`isa_has_features` / `AVX2_FMA_MASK`). -/
structure SlpIsaCaps where
  hasAvx  : Bool
  hasAvx2 : Bool
  hasFma  : Bool
  deriving DecidableEq, Repr

/-- Descriptor for a verified contiguous `f64` SLP bundle (`SlpBundle`). -/
structure SlpBundleSpec (F : Type) where
  width        : SlpWidth
  op           : SlpOp
  dstAddr      : Addr
  lhsAddr      : Addr
  rhsAddr      : Addr
  dstDisp      : Int
  lhsDisp      : Int
  rhsDisp      : Int
  rhsBroadcast : Bool
  rhsScalar    : F
  noAlias      : Bool
  cryptosafe   : Bool
  isa          : SlpIsaCaps

/-- Hardware ISA & `@cryptosafe` admissibility check for `SlpBundleSpec`. -/
def slpBundleAdmissible {F : Type} (b : SlpBundleSpec F) : Bool :=
  (!b.cryptosafe) &&
  (match b.width with
   | SlpWidth.w2 => b.isa.hasAvx
   | SlpWidth.w4 => b.isa.hasAvx2) &&
  fitsI32 b.dstDisp &&
  fitsI32 b.lhsDisp &&
  (b.rhsBroadcast || fitsI32 b.rhsDisp) &&
  b.noAlias

/-- Lane byte address `base + 8 * lane`. -/
def laneAddr (base : Addr) (lane : Nat) : Addr :=
  base + lane * SLP_LANE_BYTES

theorem laneAddr_in_range (base : Addr) (lane w : Nat) (h : lane < w) :
    inByteRange (laneAddr base lane) base (w * SLP_LANE_BYTES) := by
  show base ≤ base + lane * 8 ∧ base + lane * 8 < base + w * 8
  constructor
  · exact Nat.le_add_right base (lane * 8)
  · exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h (by decide)) base

theorem laneAddr_ne_of_ne (base : Addr) (i j : Nat) (h : i ≠ j) :
    laneAddr base i ≠ laneAddr base j := by
  show base + i * 8 ≠ base + j * 8
  intro heq
  have h1 : i * 8 = j * 8 := Nat.add_left_cancel heq
  exact h (Nat.eq_of_mul_eq_mul_right (by decide) h1)

/-- Sequential 2-lane scalar execution (lane 0 store then lane 1 store). -/
def evalSlp2Scalar {F : Type} (ops : F64Ops F) (b : SlpBundleSpec F)
    (m : F64Mem F) : F64Mem F :=
  let r0 := if b.rhsBroadcast then b.rhsScalar else f64Read m (laneAddr b.rhsAddr 0)
  let v0 := evalSlpOp ops b.op (f64Read m (laneAddr b.lhsAddr 0)) r0
  let m1 := f64Write m (laneAddr b.dstAddr 0) v0
  let r1 := if b.rhsBroadcast then b.rhsScalar else f64Read m1 (laneAddr b.rhsAddr 1)
  let v1 := evalSlpOp ops b.op (f64Read m1 (laneAddr b.lhsAddr 1)) r1
  f64Write m1 (laneAddr b.dstAddr 1) v1

/-- Parallel 2-lane SIMD execution (128-bit `vmovupd` load both lanes, vector op,
    128-bit `vmovupd` store both lanes). -/
def evalSlp2Vec {F : Type} (ops : F64Ops F) (b : SlpBundleSpec F)
    (m : F64Mem F) : F64Mem F :=
  let l0 := f64Read m (laneAddr b.lhsAddr 0)
  let l1 := f64Read m (laneAddr b.lhsAddr 1)
  let r0 := if b.rhsBroadcast then b.rhsScalar else f64Read m (laneAddr b.rhsAddr 0)
  let r1 := if b.rhsBroadcast then b.rhsScalar else f64Read m (laneAddr b.rhsAddr 1)
  let v0 := evalSlpOp ops b.op l0 r0
  let v1 := evalSlpOp ops b.op l1 r1
  f64Write (f64Write m (laneAddr b.dstAddr 0) v0) (laneAddr b.dstAddr 1) v1

/-- Soundness of 2-lane `f64` SLP vectorization when `dst[0]` does not alias
    `lhs[1]` or (when non-broadcast) `rhs[1]`. Notice this covers both disjoint
    arrays AND exact in-place `dst = lhs`! -/
theorem slp2_sound_general {F : Type} (ops : F64Ops F) (b : SlpBundleSpec F)
    (m : F64Mem F)
    (hl1 : laneAddr b.lhsAddr 1 ≠ laneAddr b.dstAddr 0)
    (hr1 : b.rhsBroadcast = true ∨ laneAddr b.rhsAddr 1 ≠ laneAddr b.dstAddr 0) :
    evalSlp2Vec ops b m = evalSlp2Scalar ops b m := by
  unfold evalSlp2Vec evalSlp2Scalar
  cases hb : b.rhsBroadcast
  · have hneR : laneAddr b.rhsAddr 1 ≠ laneAddr b.dstAddr 0 := by
      cases hr1 with
      | inl h => simp [hb] at h
      | inr h => exact h
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [f64Read_write_other _ _ _ _ hl1, f64Read_write_other _ _ _ _ hneR]
  · simp only [↓reduceIte]
    rw [f64Read_write_other _ _ _ _ hl1]

/-- Corollary: 2-lane SLP is exact when `dst` byte range is disjoint from `lhs`
    and (if non-broadcast) `rhs`. -/
theorem slp2_disjoint_sound {F : Type} (ops : F64Ops F) (b : SlpBundleSpec F)
    (m : F64Mem F)
    (hDL : disjointByteRange b.dstAddr 16 b.lhsAddr 16)
    (hDR : b.rhsBroadcast = true ∨ disjointByteRange b.dstAddr 16 b.rhsAddr 16) :
    evalSlp2Vec ops b m = evalSlp2Scalar ops b m := by
  apply slp2_sound_general ops b m
  · exact Ne.symm (disjointByteRange_ne hDL
      (laneAddr_in_range b.dstAddr 0 2 (by omega))
      (laneAddr_in_range b.lhsAddr 1 2 (by omega)))
  · cases hDR with
    | inl h => exact Or.inl h
    | inr h =>
      exact Or.inr (Ne.symm (disjointByteRange_ne h
        (laneAddr_in_range b.dstAddr 0 2 (by omega))
        (laneAddr_in_range b.rhsAddr 1 2 (by omega))))

/-- Corollary: 2-lane SLP is exact for in-place `dst = lhs` (e.g. `a[i] += b[i]`
    or `a[i] *= s`). -/
theorem slp2_inplace_lhs_sound {F : Type} (ops : F64Ops F) (b : SlpBundleSpec F)
    (m : F64Mem F) (hInplace : b.dstAddr = b.lhsAddr)
    (hDR : b.rhsBroadcast = true ∨ disjointByteRange b.dstAddr 16 b.rhsAddr 16) :
    evalSlp2Vec ops b m = evalSlp2Scalar ops b m := by
  apply slp2_sound_general ops b m
  · rw [hInplace]; exact laneAddr_ne_of_ne b.lhsAddr 1 0 (by omega)
  · cases hDR with
    | inl h => exact Or.inl h
    | inr h =>
      exact Or.inr (Ne.symm (disjointByteRange_ne h
        (laneAddr_in_range b.dstAddr 0 2 (by omega))
        (laneAddr_in_range b.rhsAddr 1 2 (by omega))))

/-- Sequential 4-lane scalar execution (lanes 0, 1, 2, 3 in program order). -/
def evalSlp4Scalar {F : Type} (ops : F64Ops F) (b : SlpBundleSpec F)
    (m : F64Mem F) : F64Mem F :=
  let step := fun (cur : F64Mem F) (lane : Nat) =>
    let r := if b.rhsBroadcast then b.rhsScalar else f64Read cur (laneAddr b.rhsAddr lane)
    let v := evalSlpOp ops b.op (f64Read cur (laneAddr b.lhsAddr lane)) r
    f64Write cur (laneAddr b.dstAddr lane) v
  step (step (step (step m 0) 1) 2) 3

/-- Parallel 4-lane AVX2 SIMD execution (256-bit `vmovupd` load 4 lanes, vector op,
    256-bit `vmovupd` store 4 lanes). -/
def evalSlp4Vec {F : Type} (ops : F64Ops F) (b : SlpBundleSpec F)
    (m : F64Mem F) : F64Mem F :=
  let v := fun (lane : Nat) =>
    let r := if b.rhsBroadcast then b.rhsScalar else f64Read m (laneAddr b.rhsAddr lane)
    evalSlpOp ops b.op (f64Read m (laneAddr b.lhsAddr lane)) r
  let m1 := f64Write m  (laneAddr b.dstAddr 0) (v 0)
  let m2 := f64Write m1 (laneAddr b.dstAddr 1) (v 1)
  let m3 := f64Write m2 (laneAddr b.dstAddr 2) (v 2)
  f64Write m3 (laneAddr b.dstAddr 3) (v 3)

/-- Helper: reading an address after `k` earlier lane writes when it differs from
    all earlier written lane addresses. -/
theorem f64Read_after_3_writes {F : Type} (m : F64Mem F) (a0 a1 a2 x : Addr)
    (v0 v1 v2 : F) (h0 : x ≠ a0) (h1 : x ≠ a1) (h2 : x ≠ a2) :
    f64Read (f64Write (f64Write (f64Write m a0 v0) a1 v1) a2 v2) x = f64Read m x := by
  rw [f64Read_write_other _ _ _ _ h2]
  rw [f64Read_write_other _ _ _ _ h1]
  exact f64Read_write_other _ _ _ _ h0

/-- General 4-lane AVX2 `f64` SLP soundness: whenever no earlier lane store `dst[i]`
    (`i < j`) aliases a later lane load `lhs[j]` or (non-broadcast) `rhs[j]`,
    parallel 256-bit SIMD produces the EXACT same memory as 4 sequential scalar ops. -/
theorem slp4_sound_general {F : Type} (ops : F64Ops F) (b : SlpBundleSpec F)
    (m : F64Mem F)
    (hL : ∀ i j, i < j → j < 4 → laneAddr b.lhsAddr j ≠ laneAddr b.dstAddr i)
    (hR : b.rhsBroadcast = true ∨
          ∀ i j, i < j → j < 4 → laneAddr b.rhsAddr j ≠ laneAddr b.dstAddr i) :
    evalSlp4Vec ops b m = evalSlp4Scalar ops b m := by
  unfold evalSlp4Vec evalSlp4Scalar
  dsimp only
  have hl10 := hL 0 1 (by omega) (by omega)
  have hl20 := hL 0 2 (by omega) (by omega)
  have hl21 := hL 1 2 (by omega) (by omega)
  have hl30 := hL 0 3 (by omega) (by omega)
  have hl31 := hL 1 3 (by omega) (by omega)
  have hl32 := hL 2 3 (by omega) (by omega)
  cases hb : b.rhsBroadcast
  · have hR' : ∀ i j, i < j → j < 4 → laneAddr b.rhsAddr j ≠ laneAddr b.dstAddr i := by
      cases hR with
      | inl h => simp [hb] at h
      | inr h => exact h
    have hr10 := hR' 0 1 (by omega) (by omega)
    have hr20 := hR' 0 2 (by omega) (by omega)
    have hr21 := hR' 1 2 (by omega) (by omega)
    have hr30 := hR' 0 3 (by omega) (by omega)
    have hr31 := hR' 1 3 (by omega) (by omega)
    have hr32 := hR' 2 3 (by omega) (by omega)
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [f64Read_write_other _ _ _ _ hl10, f64Read_write_other _ _ _ _ hr10]
    rw [f64Read_write_other _ _ _ _ hl21, f64Read_write_other _ _ _ _ hl20]
    rw [f64Read_write_other _ _ _ _ hr21, f64Read_write_other _ _ _ _ hr20]
    rw [f64Read_after_3_writes _ _ _ _ _ _ _ _ hl30 hl31 hl32]
    rw [f64Read_after_3_writes _ _ _ _ _ _ _ _ hr30 hr31 hr32]
  · simp only [↓reduceIte]
    rw [f64Read_write_other _ _ _ _ hl10]
    rw [f64Read_write_other _ _ _ _ hl21, f64Read_write_other _ _ _ _ hl20]
    rw [f64Read_after_3_writes _ _ _ _ _ _ _ _ hl30 hl31 hl32]

/-- Corollary: 4-lane AVX2 SLP is exact for disjoint 32-byte ranges. -/
theorem slp4_disjoint_sound {F : Type} (ops : F64Ops F) (b : SlpBundleSpec F)
    (m : F64Mem F)
    (hDL : disjointByteRange b.dstAddr 32 b.lhsAddr 32)
    (hDR : b.rhsBroadcast = true ∨ disjointByteRange b.dstAddr 32 b.rhsAddr 32) :
    evalSlp4Vec ops b m = evalSlp4Scalar ops b m := by
  apply slp4_sound_general ops b m
  · intro i j hij hj
    exact Ne.symm (disjointByteRange_ne hDL
      (laneAddr_in_range b.dstAddr i 4 (by omega))
      (laneAddr_in_range b.lhsAddr j 4 hj))
  · cases hDR with
    | inl h => exact Or.inl h
    | inr h =>
      refine Or.inr (fun i j hij hj => ?_)
      exact Ne.symm (disjointByteRange_ne h
        (laneAddr_in_range b.dstAddr i 4 (by omega))
        (laneAddr_in_range b.rhsAddr j 4 hj))

/-- Corollary: 4-lane AVX2 SLP is exact for in-place `dst = lhs`. -/
theorem slp4_inplace_lhs_sound {F : Type} (ops : F64Ops F) (b : SlpBundleSpec F)
    (m : F64Mem F) (hInplace : b.dstAddr = b.lhsAddr)
    (hDR : b.rhsBroadcast = true ∨ disjointByteRange b.dstAddr 32 b.rhsAddr 32) :
    evalSlp4Vec ops b m = evalSlp4Scalar ops b m := by
  apply slp4_sound_general ops b m
  · intro i j hij _
    rw [hInplace]
    exact laneAddr_ne_of_ne b.lhsAddr j i (by omega)
  · cases hDR with
    | inl h => exact Or.inl h
    | inr h =>
      refine Or.inr (fun i j hij hj => ?_)
      exact Ne.symm (disjointByteRange_ne h
        (laneAddr_in_range b.dstAddr i 4 (by omega))
        (laneAddr_in_range b.rhsAddr j 4 hj))

/-- Frame preservation: 4-lane SLP vector execution leaves every memory address
    outside `[dstAddr, dstAddr + 32)` untouched. -/
theorem slp4_vec_frame_preserved {F : Type} (ops : F64Ops F) (b : SlpBundleSpec F)
    (m : F64Mem F) (x : Addr) (hx : ¬ inByteRange x b.dstAddr 32) :
    f64Read (evalSlp4Vec ops b m) x = f64Read m x := by
  unfold evalSlp4Vec
  have hne : ∀ k, k < 4 → x ≠ laneAddr b.dstAddr k := by
    intro k hk heq
    apply hx
    rw [heq]
    exact laneAddr_in_range b.dstAddr k 4 hk
  rw [f64Read_write_other _ _ _ _ (hne 3 (by omega))]
  rw [f64Read_write_other _ _ _ _ (hne 2 (by omega))]
  rw [f64Read_write_other _ _ _ _ (hne 1 (by omega))]
  exact f64Read_write_other _ _ _ _ (hne 0 (by omega))

/-- Descriptor for a 4-lane strict-IEEE-754 dot-product bundle (`SlpDot4Bundle`). -/
structure SlpDot4Spec where
  lhsAddr    : Addr
  rhsAddr    : Addr
  sameAddr   : Bool
  cryptosafe : Bool
  isa        : SlpIsaCaps
  deriving DecidableEq, Repr

/-- Original 4-iteration scalar dot product:
    `(((acc + lhs[0]*rhs[0]) + lhs[1]*rhs[1]) + lhs[2]*rhs[2]) + lhs[3]*rhs[3]`. -/
def evalDot4Scalar {F : Type} (ops : F64Ops F) (spec : SlpDot4Spec)
    (m : F64Mem F) (acc : F) : F :=
  let p0 := ops.mul (f64Read m (laneAddr spec.lhsAddr 0)) (f64Read m (laneAddr spec.rhsAddr 0))
  let p1 := ops.mul (f64Read m (laneAddr spec.lhsAddr 1)) (f64Read m (laneAddr spec.rhsAddr 1))
  let p2 := ops.mul (f64Read m (laneAddr spec.lhsAddr 2)) (f64Read m (laneAddr spec.rhsAddr 2))
  let p3 := ops.mul (f64Read m (laneAddr spec.lhsAddr 3)) (f64Read m (laneAddr spec.rhsAddr 3))
  ops.add (ops.add (ops.add (ops.add acc p0) p1) p2) p3

/-- Vectorized AVX2 4-lane dot product with strict left-to-right horizontal
    reduction (`x64_append_dot4_strict_hred` in `ir_opt_slp_f64.zed`):
    computes `vmulpd` into 4 lanes `(p0, p1, p2, p3)` (reusing the single load when
    `sameAddr = true`), then extracts lanes strictly in order 0 → 1 → 2 → 3. -/
def evalDot4VecStrict {F : Type} (ops : F64Ops F) (spec : SlpDot4Spec)
    (m : F64Mem F) (acc : F) : F :=
  let l0 := f64Read m (laneAddr spec.lhsAddr 0)
  let l1 := f64Read m (laneAddr spec.lhsAddr 1)
  let l2 := f64Read m (laneAddr spec.lhsAddr 2)
  let l3 := f64Read m (laneAddr spec.lhsAddr 3)
  let r0 := if spec.sameAddr then l0 else f64Read m (laneAddr spec.rhsAddr 0)
  let r1 := if spec.sameAddr then l1 else f64Read m (laneAddr spec.rhsAddr 1)
  let r2 := if spec.sameAddr then l2 else f64Read m (laneAddr spec.rhsAddr 2)
  let r3 := if spec.sameAddr then l3 else f64Read m (laneAddr spec.rhsAddr 3)
  let p0 := ops.mul l0 r0
  let p1 := ops.mul l1 r1
  let p2 := ops.mul l2 r2
  let p3 := ops.mul l3 r3
  let a1 := ops.add acc p0
  let a2 := ops.add a1 p1
  let a3 := ops.add a2 p2
  ops.add a3 p3

/-- Strict-IEEE-754 `dot4` Soundness Theorem: `evalDot4VecStrict` is bit-for-bit
    identical to `evalDot4Scalar` WITHOUT assuming `ops.add` associativity or
    commutativity! -/
theorem slp_dot4_strict_ieee754_equiv {F : Type} (ops : F64Ops F)
    (spec : SlpDot4Spec) (m : F64Mem F) (acc : F)
    (hsame : spec.sameAddr = true → spec.lhsAddr = spec.rhsAddr) :
    evalDot4VecStrict ops spec m acc = evalDot4Scalar ops spec m acc := by
  unfold evalDot4VecStrict evalDot4Scalar
  cases hs : spec.sameAddr
  · simp
  · have hEq := hsame hs
    simp [hEq]

/-- 4-lane independent-accumulator outer-product descriptor (`SlpOuter4Bundle`):
    `acc_j' = acc_j ± (s_or_a[j] * B[j])` for `j ∈ {0,1,2,3}`. -/
structure SlpOuter4Spec (F : Type) where
  isSub        : Bool
  lhsBroadcast : Bool
  lhsScalar    : F
  lhsAddr      : Addr
  rhsAddr      : Addr
  cryptosafe   : Bool
  isa          : SlpIsaCaps

/-- 4-tuple of independent `f64` accumulators. -/
structure Acc4 (F : Type) where
  a0 : F
  a1 : F
  a2 : F
  a3 : F
  deriving DecidableEq, Repr

/-- Original 4-step scalar outer-product accumulator update. -/
def evalOuter4Scalar {F : Type} (ops : F64Ops F) (spec : SlpOuter4Spec F)
    (m : F64Mem F) (acc : Acc4 F) : Acc4 F :=
  let combine := fun (a x y : F) =>
    let prod := ops.mul x y
    if spec.isSub then ops.sub a prod else ops.add a prod
  let l := fun (j : Nat) =>
    if spec.lhsBroadcast then spec.lhsScalar else f64Read m (laneAddr spec.lhsAddr j)
  { a0 := combine acc.a0 (l 0) (f64Read m (laneAddr spec.rhsAddr 0))
    a1 := combine acc.a1 (l 1) (f64Read m (laneAddr spec.rhsAddr 1))
    a2 := combine acc.a2 (l 2) (f64Read m (laneAddr spec.rhsAddr 2))
    a3 := combine acc.a3 (l 3) (f64Read m (laneAddr spec.rhsAddr 3)) }

/-- Vectorized AVX2 4-lane outer-product (non-FMA strict IEEE-754: `vmulpd` then
    `vaddpd`/`vsubpd` on the 4-lane YMM accumulator register). -/
def evalOuter4Vec {F : Type} (ops : F64Ops F) (spec : SlpOuter4Spec F)
    (m : F64Mem F) (acc : Acc4 F) : Acc4 F :=
  let l0 := if spec.lhsBroadcast then spec.lhsScalar else f64Read m (laneAddr spec.lhsAddr 0)
  let l1 := if spec.lhsBroadcast then spec.lhsScalar else f64Read m (laneAddr spec.lhsAddr 1)
  let l2 := if spec.lhsBroadcast then spec.lhsScalar else f64Read m (laneAddr spec.lhsAddr 2)
  let l3 := if spec.lhsBroadcast then spec.lhsScalar else f64Read m (laneAddr spec.lhsAddr 3)
  let p0 := ops.mul l0 (f64Read m (laneAddr spec.rhsAddr 0))
  let p1 := ops.mul l1 (f64Read m (laneAddr spec.rhsAddr 1))
  let p2 := ops.mul l2 (f64Read m (laneAddr spec.rhsAddr 2))
  let p3 := ops.mul l3 (f64Read m (laneAddr spec.rhsAddr 3))
  if spec.isSub then
    { a0 := ops.sub acc.a0 p0, a1 := ops.sub acc.a1 p1
      a2 := ops.sub acc.a2 p2, a3 := ops.sub acc.a3 p3 }
  else
    { a0 := ops.add acc.a0 p0, a1 := ops.add acc.a1 p1
      a2 := ops.add acc.a2 p2, a3 := ops.add acc.a3 p3 }

/-- Exact 4-lane `outer4` Soundness Theorem (strict IEEE-754, both add and sub,
    both broadcast and lane-wise LHS). -/
theorem slp_outer4_equiv {F : Type} (ops : F64Ops F) (spec : SlpOuter4Spec F)
    (m : F64Mem F) (acc : Acc4 F) :
    evalOuter4Vec ops spec m acc = evalOuter4Scalar ops spec m acc := by
  unfold evalOuter4Vec evalOuter4Scalar
  cases spec.isSub <;> rfl

/-- `@cryptosafe` and missing-AVX2 gating theorems for `SlpBundleSpec`. -/
theorem slp_cryptosafe_rejected {F : Type} (b : SlpBundleSpec F)
    (hcs : b.cryptosafe = true) :
    slpBundleAdmissible b = false := by
  simp [slpBundleAdmissible, hcs]

theorem slp4_missing_avx2_rejected {F : Type} (b : SlpBundleSpec F)
    (hw : b.width = SlpWidth.w4) (hno : b.isa.hasAvx2 = false) :
    slpBundleAdmissible b = false := by
  simp [slpBundleAdmissible, hw, hno]


/-! ============================================================================
    Part 4: Intra-Block Dead-Store Elimination (DSE) & Loop-Invariant Scalar
            Accumulator Store Sinking (`ir_opt_store_sink.zed`)
    ============================================================================ -/

/-- Exact constants from `zed/selfhost/stage1_driver/ir_opt_store_sink.zed`. -/
def SINK_SLOT_BYTES : Nat := 8
def SINK_MAX_PROMOS : Nat := 8

/-- Slot-addressed memory mapping `(base_vreg, imm_off)` to 64-bit words. -/
abbrev SlotMem := SlotId → Word64

def slotWrite (m : SlotMem) (s : SlotId) (v : Word64) : SlotMem :=
  fun x => if x == s then v else m x

def slotRead (m : SlotMem) (s : SlotId) : Word64 := m s

theorem slotRead_write_same (m : SlotMem) (s : SlotId) (v : Word64) :
    slotRead (slotWrite m s v) s = v := by
  simp [slotRead, slotWrite]

theorem slotRead_write_other (m : SlotMem) (s t : SlotId) (v : Word64) (h : t ≠ s) :
    slotRead (slotWrite m s v) t = slotRead m t := by
  have hne : (t == s) = false := beq_false_of_ne h
  simp [slotRead, slotWrite, hne]

theorem slotWrite_overwrite (m : SlotMem) (s : SlotId) (v1 v2 : Word64) :
    slotWrite (slotWrite m s v1) s v2 = slotWrite m s v2 := by
  funext x
  by_cases hx : x = s
  · subst hx; simp [slotWrite]
  · have hne : (x == s) = false := beq_false_of_ne hx
    simp [slotWrite, hne]

theorem slotWrite_comm (m : SlotMem) (s t : SlotId) (vs vt : Word64) (h : s ≠ t) :
    slotWrite (slotWrite m s vs) t vt = slotWrite (slotWrite m t vt) s vs := by
  funext x
  by_cases hxt : x = t
  · have hxs : x ≠ s := fun h1 => h (h1.symm.trans hxt)
    have h1 : (x == s) = false := beq_false_of_ne hxs
    have h2 : (x == t) = true := beq_iff_eq.mpr hxt
    simp [slotWrite, h1, h2]
  · by_cases hxs : x = s
    · have h1 : (x == s) = true := beq_iff_eq.mpr hxs
      have h2 : (x == t) = false := beq_false_of_ne hxt
      simp [slotWrite, h1, h2]
    · have h1 : (x == s) = false := beq_false_of_ne hxs
      have h2 : (x == t) = false := beq_false_of_ne hxt
      simp [slotWrite, h1, h2]

theorem slotWrite_self_noop (m : SlotMem) (s : SlotId) :
    slotWrite m s (slotRead m s) = m := by
  funext x
  by_cases hx : x = s
  · subst hx; simp [slotWrite, slotRead]
  · have hne : (x == s) = false := beq_false_of_ne hx
    simp [slotWrite, hne]

/-- Straight-line Low-ZIR memory/barrier instruction model for `run_intra_block_dse`. -/
inductive DseInst where
  | store (slot : SlotId) (val : Word64) (isSecret : Bool)
  | load  (slot : SlotId) (isSecret : Bool)
  | pure  (tag : Nat)
  | call  (sym : Nat)
  | wipe  (slot : SlotId)
  deriving DecidableEq, Repr

/-- Execution state for an intra-block sequence of `DseInst`:
    final slot memory plus observable loaded values and call/wipe events. -/
structure DseState where
  mem    : SlotMem
  loads  : List Word64
  events : List (Nat × Word64)

/-- Single-instruction operational semantics of `DseInst`. -/
def execDseInst (inst : DseInst) (st : DseState) : DseState :=
  match inst with
  | DseInst.store s v _ => { st with mem := slotWrite st.mem s v }
  | DseInst.load s _    => { st with loads := st.loads ++ [slotRead st.mem s] }
  | DseInst.pure _      => st
  | DseInst.call sym    => { st with events := st.events ++ [(sym, 0#64)] }
  | DseInst.wipe s      =>
      { mem := slotWrite st.mem s 0#64
        loads := st.loads
        events := st.events ++ [(999, slotRead st.mem s)] }

/-- Operational semantics of a basic block (`List DseInst`). -/
def execDseBlock : List DseInst → DseState → DseState
  | [], st      => st
  | i :: is, st => execDseBlock is (execDseInst i st)

/-- Backward intra-block DSE pass mirroring `run_intra_block_dse` in
    `ir_opt_store_sink.zed`. Returns `(killed_slots_after, optimized_block)`.
    Any `load`, `call`, `wipe`, or `isSecret = true` instruction clears the
    `killed` set, acting as an impenetrable memory/security barrier. -/
def dseFilterRight : List DseInst → List SlotId × List DseInst
  | [] => ([], [])
  | inst :: rest =>
      let (killed, rest') := dseFilterRight rest
      match inst with
      | DseInst.store s _v false =>
          if s ∈ killed then
            (killed, rest')
          else
            (s :: killed, inst :: rest')
      | DseInst.store _ _ true => ([], inst :: rest')
      | DseInst.load _ _       => ([], inst :: rest')
      | DseInst.pure _         => (killed, inst :: rest')
      | DseInst.call _         => ([], inst :: rest')
      | DseInst.wipe _         => ([], inst :: rest')

/-- Top-level gated intra-block DSE pass (skips `@cryptosafe` functions verbatim). -/
def runIntraBlockDse (cryptosafe : Bool) (blk : List DseInst) : List DseInst :=
  if cryptosafe then blk else (dseFilterRight blk).2

/-- Key DSE Invariant Lemma: if slot `s` is in the backward `killed` set of `rest`,
    then writing any value `v` to `s` right before `rest` is completely unobservable
    in both final memory and all observable loads/events of `rest`! -/
theorem dse_killed_write_noop (rest : List DseInst) :
    ∀ s v st, s ∈ (dseFilterRight rest).1 →
      execDseBlock rest { st with mem := slotWrite st.mem s v } = execDseBlock rest st := by
  induction rest with
  | nil =>
    intro s v st hs
    simp [dseFilterRight] at hs
  | cons inst tl ih =>
    intro s v st hs
    unfold dseFilterRight at hs
    cases inst with
    | store s0 v0 isSec =>
      cases isSec with
      | false =>
        dsimp only at hs
        split at hs
        · -- `s0 ∈ (dseFilterRight tl).1`, so `s ∈ (dseFilterRight tl).1`
          simp only [execDseBlock, execDseInst]
          by_cases hEq : s = s0
          · subst hEq
            rw [slotWrite_overwrite]
          · rw [slotWrite_comm st.mem s s0 v v0 hEq]
            exact ih s v { st with mem := slotWrite st.mem s0 v0 } hs
        · -- `s ∈ s0 :: (dseFilterRight tl).1`
          simp only [execDseBlock, execDseInst]
          cases List.mem_cons.mp hs with
          | inl hEq =>
            subst hEq
            rw [slotWrite_overwrite]
          | inr hMem =>
            by_cases hEq : s = s0
            · subst hEq
              rw [slotWrite_overwrite]
            · rw [slotWrite_comm st.mem s s0 v v0 hEq]
              exact ih s v { st with mem := slotWrite st.mem s0 v0 } hMem
      | true =>
        simp at hs
    | load _ _ =>
      simp at hs
    | pure _ =>
      dsimp only at hs
      simp only [execDseBlock, execDseInst]
      exact ih s v st hs
    | call _ =>
      simp at hs
    | wipe _ =>
      simp at hs

/-- Full Intra-Block DSE Soundness Theorem: for ANY straight-line block `blk` and
    ANY initial state `st`, `dseFilterRight` preserves exact final memory, all
    loaded values, and all call/wipe events. -/
theorem dse_filter_sound (blk : List DseInst) :
    ∀ st, execDseBlock (dseFilterRight blk).2 st = execDseBlock blk st := by
  induction blk with
  | nil =>
    intro st; rfl
  | cons inst tl ih =>
    intro st
    unfold dseFilterRight
    cases inst with
    | store s v isSec =>
      cases isSec with
      | false =>
        dsimp only
        split
        · rename_i hKilled
          simp only [execDseBlock, execDseInst]
          rw [ih st]
          exact (dse_killed_write_noop tl s v st hKilled).symm
        · simp only [execDseBlock, execDseInst]
          exact ih { st with mem := slotWrite st.mem s v }
      | true =>
        simp only [execDseBlock, execDseInst]
        exact ih { st with mem := slotWrite st.mem s v }
    | load s isSec =>
      simp only [execDseBlock, execDseInst]
      exact ih { st with loads := st.loads ++ [slotRead st.mem s] }
    | pure tag =>
      simp only [execDseBlock, execDseInst]
      exact ih st
    | call sym =>
      simp only [execDseBlock, execDseInst]
      exact ih { st with events := st.events ++ [(sym, 0#64)] }
    | wipe s =>
      simp only [execDseBlock, execDseInst]
      exact ih { mem := slotWrite st.mem s 0#64
                 loads := st.loads
                 events := st.events ++ [(999, slotRead st.mem s)] }

/-- End-to-end gated `runIntraBlockDse` soundness theorem. -/
theorem runIntraBlockDse_sound (cryptosafe : Bool) (blk : List DseInst) (st : DseState) :
    execDseBlock (runIntraBlockDse cryptosafe blk) st = execDseBlock blk st := by
  unfold runIntraBlockDse
  split
  · rfl
  · exact dse_filter_sound blk st

/-- Barrier theorem: a `wipe` or `isSecret = true` store resets the killed set
    to empty, so no preceding store can be eliminated across it. -/
theorem dse_wipe_barrier (s : SlotId) (tl : List DseInst) :
    (dseFilterRight (DseInst.wipe s :: tl)).1 = [] := by
  simp [dseFilterRight]

theorem dse_secret_store_barrier (s : SlotId) (v : Word64) (tl : List DseInst) :
    (dseFilterRight (DseInst.store s v true :: tl)).1 = [] := by
  simp [dseFilterRight]

/-! ### Loop-Invariant Scalar Accumulator Store Sinking (`ir_opt_store_sink.zed`) -/

/-- Admissibility descriptor for promoting a loop-invariant scalar accumulator
    slot `(base, off)` to a header `IR_BLOCK_PARAM` and sinking its store to the
    unique loop exit block (`SinkPlan` / `validate_cand`). -/
structure SinkLoopSpec where
  slot            : SlotId
  isF64           : Bool
  uniquePreheader : Bool
  uniqueExit      : Bool
  baseInvariant   : Bool
  noAliasingMem   : Bool
  noCallsOrWipes  : Bool
  cryptosafe      : Bool
  promoIndex      : Nat
  deriving DecidableEq, Repr

/-- Exact admissibility predicate mirroring `validate_cand` and `SK[#max_promos]`. -/
def sinkPlanAdmissible (p : SinkLoopSpec) : Bool :=
  (!p.cryptosafe) &&
  p.uniquePreheader &&
  p.uniqueExit &&
  p.baseInvariant &&
  p.noAliasingMem &&
  p.noCallsOrWipes &&
  (p.promoIndex < SINK_MAX_PROMOS)

/-- Abstract loop body for a single iteration of a scalar-accumulator loop:
    - `stepAcc v m` computes the next accumulator value from current accumulator `v`
      and memory `m` (independent of `m slot` once `v` is loaded).
    - `stepMem v m` updates non-accumulator memory slots (never reading or writing `slot`). -/
structure AccLoopBody where
  stepAcc : Word64 → SlotMem → Word64
  stepMem : Word64 → SlotMem → SlotMem

/-- Non-aliasing contract verified by `validate_cand` in `ir_opt_store_sink.zed`:
    1. `stepAcc` does not depend on the value stored at `slot` in memory.
    2. `stepMem` does not write to `slot`.
    3. `stepMem` on any other slot `t ≠ slot` does not depend on `m slot`. -/
structure AccNoAlias (slot : SlotId) (body : AccLoopBody) : Prop where
  accIndep : ∀ v m w, body.stepAcc v (slotWrite m slot w) = body.stepAcc v m
  memPresSlot : ∀ v m, slotRead (body.stepMem v m) slot = slotRead m slot
  memIndep : ∀ v m w t, t ≠ slot →
      slotRead (body.stepMem v (slotWrite m slot w)) t = slotRead (body.stepMem v m) t

/-- Original loop execution for `k` iterations: every iteration loads `slot`,
    computes `v'`, updates non-accumulator memory, and stores `v'` back to `slot`. -/
def runOrigAccLoop (slot : SlotId) (body : AccLoopBody) : Nat → SlotMem → SlotMem
  | 0, m     => m
  | k + 1, m =>
      let v  := slotRead m slot
      let v' := body.stepAcc v m
      let m1 := body.stepMem v m
      let m2 := slotWrite m1 slot v'
      runOrigAccLoop slot body k m2

/-- Promoted register-accumulator loop body for `k` iterations: threads `v` in a
    header `IR_BLOCK_PARAM` register without ever reading or writing `slot`! -/
def runSunkAccLoopBody (body : AccLoopBody) : Nat → Word64 → SlotMem → Word64 × SlotMem
  | 0, v, m     => (v, m)
  | k + 1, v, m =>
      let v' := body.stepAcc v m
      let m1 := body.stepMem v m
      runSunkAccLoopBody body k v' m1

/-- Full promoted & sunk loop:
    1. Preheader: hoist initial load `v0 := slotRead m slot`.
    2. Loop body: run `k` iterations in register `v`.
    3. Unique exit block: sink single store `slotWrite m_end slot v_end`. -/
def runSunkAccLoop (slot : SlotId) (body : AccLoopBody) (k : Nat) (m : SlotMem) : SlotMem :=
  let v0 := slotRead m slot
  let (vEnd, mEnd) := runSunkAccLoopBody body k v0 m
  slotWrite mEnd slot vEnd

/-- Helper: two memories that agree on all slots `t ≠ slot` differ at most by a
    single `slotWrite` at `slot`. -/
theorem slotMem_eq_write_of_agree_other (m1 m2 : SlotMem) (slot : SlotId)
    (h : ∀ t, t ≠ slot → slotRead m1 t = slotRead m2 t) :
    m1 = slotWrite m2 slot (slotRead m1 slot) := by
  funext t
  by_cases ht : t = slot
  · subst ht; simp [slotWrite, slotRead]
  · have hne : (t == slot) = false := beq_false_of_ne ht
    simp [slotWrite, hne]
    exact h t ht

/-- Core Inductive Simulation Lemma for Accumulator Store Sinking:
    for any `k`, starting from `(v, mSunk)` and `mOrig` that agree on all non-`slot`
    addresses and have `v = mOrig slot`, after `k` iterations:
    `slotWrite mEnd slot vEnd = runOrigAccLoop slot body k mOrig`. -/
theorem sink_loop_simulation (slot : SlotId) (body : AccLoopBody)
    (hna : AccNoAlias slot body) (k : Nat) :
    ∀ v mSunk mOrig,
      v = slotRead mOrig slot →
      (∀ t, t ≠ slot → slotRead mSunk t = slotRead mOrig t) →
      let res := runSunkAccLoopBody body k v mSunk
      slotWrite res.2 slot res.1 = runOrigAccLoop slot body k mOrig := by
  induction k with
  | zero =>
    intro v mSunk mOrig hv hAgree
    simp only [runSunkAccLoopBody, runOrigAccLoop]
    funext t
    by_cases ht : t = slot
    · subst ht; simp [slotWrite, hv, slotRead]
    · have hne : (t == slot) = false := beq_false_of_ne ht
      simp [slotWrite, hne]
      exact hAgree t ht
  | succ k ih =>
    intro v mSunk mOrig hv hAgree
    simp only [runSunkAccLoopBody, runOrigAccLoop]
    have hmSunkEq : mSunk = slotWrite mOrig slot (slotRead mSunk slot) :=
      slotMem_eq_write_of_agree_other mSunk mOrig slot hAgree
    have hv' : body.stepAcc v mSunk = body.stepAcc (slotRead mOrig slot) mOrig := by
      rw [hv, hmSunkEq]
      exact hna.accIndep (slotRead mOrig slot) mOrig (slotRead mSunk slot)
    apply ih (body.stepAcc v mSunk) (body.stepMem v mSunk)
      (slotWrite (body.stepMem (slotRead mOrig slot) mOrig) slot
        (body.stepAcc (slotRead mOrig slot) mOrig))
    · rw [slotRead_write_same, hv']
    · intro t ht
      rw [slotRead_write_other _ _ _ _ ht, hv, hmSunkEq]
      exact hna.memIndep (slotRead mOrig slot) mOrig (slotRead mSunk slot) t ht

/-- Main Accumulator Store-Sinking Soundness Theorem: for ANY trip count `k ≥ 0`
    and ANY initial memory `m`, hoisting the initial load to the preheader and
    sinking the store to the unique exit block produces the EXACT same memory state
    at every slot as the original loop! -/
theorem sink_loop_exit_equiv (slot : SlotId) (body : AccLoopBody)
    (hna : AccNoAlias slot body) (k : Nat) (m : SlotMem) :
    runSunkAccLoop slot body k m = runOrigAccLoop slot body k m := by
  unfold runSunkAccLoop
  exact sink_loop_simulation slot body hna k (slotRead m slot) m m rfl (fun _ _ => rfl)

/-- Explicit 0-trip corollary: even when the loop executes 0 iterations, hoisting
    `v0 := m[slot]` and sinking `m[slot] := v0` leaves memory identically unchanged. -/
theorem sink_loop_zero_trip_equiv (slot : SlotId) (body : AccLoopBody) (m : SlotMem) :
    runSunkAccLoop slot body 0 m = m := by
  simp [runSunkAccLoop, runSunkAccLoopBody, slotWrite_self_noop]

/-- Memory-traffic reduction count: original loop executes `2 * k` accumulator
    memory ops; sunk loop executes exactly `2` (1 preheader load + 1 exit store). -/
def origAccMemOps (k : Nat) : Nat := 2 * k
def sunkAccMemOps (_k : Nat) : Nat := 2

theorem sink_reduces_mem_ops (k : Nat) (hk : k ≥ 2) :
    sunkAccMemOps k < origAccMemOps k := by
  unfold sunkAccMemOps origAccMemOps
  omega

/-- `@cryptosafe` and promotion-cap gating theorems for `SinkLoopSpec`. -/
theorem sink_cryptosafe_rejected (p : SinkLoopSpec) (hcs : p.cryptosafe = true) :
    sinkPlanAdmissible p = false := by
  simp [sinkPlanAdmissible, hcs]

theorem sink_promo_cap_enforced (p : SinkLoopSpec) (hcap : p.promoIndex ≥ SINK_MAX_PROMOS) :
    sinkPlanAdmissible p = false := by
  have hlt : ¬ (p.promoIndex < SINK_MAX_PROMOS) := Nat.not_lt_of_ge hcap
  simp [sinkPlanAdmissible, hlt]


/-! ============================================================================
    Part 5: String/Bytes Scan Hoisting, Immutability Provenance, Body-Dominated
            BCE, Inline Word-Load Byte Extraction & Bump-Arena Non-Escape Reset
            (`ir_opt_str_bytes_scan.zed`, `ir_opt_str_bytes.zed`,
             `ir_opt_bump_arena.zed`)
    ============================================================================ -/

/-- Runtime representation of an immutable `S1Str` / `S1Bytes` heap object. -/
structure StrObj where
  data      : List UInt8
  isNull    : Bool
  immutable : Bool
  deriving DecidableEq, Repr

/-- Handle identifier pointing to a `StrObj` in the runtime string/bytes heap. -/
abbrev StrHandle := Nat

/-- Runtime string/bytes heap mapping handles to objects. -/
abbrev StrHeap := StrHandle → StrObj

/-- Runtime symbol classification mirroring `NONNULL_CTORS`, `READONLY_SYMS`,
    `LEN_SYMS`, and `ALLOC_SET` in `ir_opt_str_bytes_scan.zed` and `ir_opt_bump_arena.zed`. -/
inductive StrSymKind where
  | ctorNonNull   -- e.g. `s1_str_empty`, `s1_str_concat`, `s1_bytes_slice`
  | lenSym        -- `s1_str_len`, `s1_bytes_len`, `s1_str_byte_len`
  | readOnlySym   -- `s1_str_byte_at`, `s1_bytes_get`, `s1_str_eq`, `s1_str_cmp`, etc.
  | mutatingSym   -- arbitrary foreign call or store that may mutate heap objects
  deriving DecidableEq, Repr

/-- Returns `true` iff calling `sym` cannot mutate any existing `StrObj` in `StrHeap`. -/
def isReadOnlySym : StrSymKind → Bool
  | StrSymKind.ctorNonNull => true
  | StrSymKind.lenSym      => true
  | StrSymKind.readOnlySym => true
  | StrSymKind.mutatingSym => false

/-- Returns `true` iff the constructor guarantees a non-null immutable handle. -/
def isNonNullCtor : StrSymKind → Bool
  | StrSymKind.ctorNonNull => true
  | _                      => false

/-- Loop body operations over string/bytes handles. -/
inductive StrLoopOp where
  | callLen        (h : StrHandle)
  | byteAtChecked  (h : StrHandle) (idx : Nat)
  | byteAtUnchecked (h : StrHandle) (idx : Nat)
  | callSym        (kind : StrSymKind)
  | mutateLen      (h : StrHandle) (newData : List UInt8)
  deriving DecidableEq, Repr

/-- Outcome of a string/bytes operation: either a normal `Nat` value or a bounds/null trap. -/
inductive StrOutcome where
  | ok (val : Nat)
  | trap
  deriving DecidableEq, Repr

/-- Checked byte-at semantics: traps if handle is null or `idx ≥ data.length`. -/
def evalByteAtChecked (heap : StrHeap) (h : StrHandle) (idx : Nat) : StrOutcome :=
  let obj := heap h
  if obj.isNull then StrOutcome.trap
  else
    match obj.data[idx]? with
    | some b => StrOutcome.ok b.toNat
    | none   => StrOutcome.trap

/-- Unchecked byte-at semantics: reads `data[idx]` directly (defaults to 0 if OOB). -/
def evalByteAtUnchecked (heap : StrHeap) (h : StrHandle) (idx : Nat) : StrOutcome :=
  let obj := heap h
  match obj.data[idx]? with
  | some b => StrOutcome.ok b.toNat
  | none   => StrOutcome.ok 0

/-- Step semantics for a single `StrLoopOp` over `StrHeap`. -/
def stepStrOp (op : StrLoopOp) (heap : StrHeap) : StrHeap × StrOutcome :=
  match op with
  | StrLoopOp.callLen h =>
      let obj := heap h
      if obj.isNull then (heap, StrOutcome.trap)
      else (heap, StrOutcome.ok obj.data.length)
  | StrLoopOp.byteAtChecked h idx =>
      (heap, evalByteAtChecked heap h idx)
  | StrLoopOp.byteAtUnchecked h idx =>
      (heap, evalByteAtUnchecked heap h idx)
  | StrLoopOp.callSym kind =>
      if isReadOnlySym kind then (heap, StrOutcome.ok 0)
      else (heap, StrOutcome.ok 1)
  | StrLoopOp.mutateLen h newData =>
      let heap' : StrHeap := fun x =>
        if x == h then { (heap x) with data := newData } else heap x
      (heap', StrOutcome.ok newData.length)

/-- Predicate mirroring `handle_invariant_and_unmutated` in `ir_opt_str_bytes_scan.zed`:
    no op in the loop body mutates `StrHeap` (every op is read-only / len / byteAt). -/
def opPreservesStrHeap : StrLoopOp → Bool
  | StrLoopOp.callLen _           => true
  | StrLoopOp.byteAtChecked _ _   => true
  | StrLoopOp.byteAtUnchecked _ _ => true
  | StrLoopOp.callSym kind        => isReadOnlySym kind
  | StrLoopOp.mutateLen _ _       => false

def loopUnmutated (body : List StrLoopOp) : Bool :=
  body.all opPreservesStrHeap

/-- Execute a list of `StrLoopOp`s, collecting final heap and all outcomes. -/
def execStrOps : List StrLoopOp → StrHeap → StrHeap × List StrOutcome
  | [], heap => (heap, [])
  | op :: rest, heap =>
      let (heap1, out) := stepStrOp op heap
      let (heap2, outs) := execStrOps rest heap1
      (heap2, out :: outs)

/-- Single-step heap preservation for read-only string/bytes operations. -/
theorem stepStrOp_preserves_heap (op : StrLoopOp) (heap : StrHeap)
    (hro : opPreservesStrHeap op = true) :
    (stepStrOp op heap).1 = heap := by
  cases op with
  | callLen h =>
    simp only [stepStrOp]
    split <;> rfl
  | byteAtChecked h idx => rfl
  | byteAtUnchecked h idx => rfl
  | callSym kind =>
    simp only [opPreservesStrHeap] at hro
    simp only [stepStrOp, hro, ↓reduceIte]
  | mutateLen h nd =>
    simp [opPreservesStrHeap] at hro

/-- Multi-step heap preservation: any sequence of read-only / unmutated loop ops
    leaves the entire `StrHeap` completely unchanged! -/
theorem execStrOps_preserves_heap (body : List StrLoopOp) :
    ∀ heap, loopUnmutated body = true → (execStrOps body heap).1 = heap := by
  induction body with
  | nil =>
    intro heap _; rfl
  | cons op tl ih =>
    intro heap hUnmut
    simp only [loopUnmutated, List.all_cons, Bool.and_eq_true] at hUnmut
    rcases hUnmut with ⟨hOp, hTl⟩
    simp only [execStrOps]
    have h1 : (stepStrOp op heap).1 = heap := stepStrOp_preserves_heap op heap hOp
    rw [h1]
    exact ih heap hTl

/-- Length-Call Hoisting Soundness Theorem: if `h` is known non-null and the loop
    body satisfies `loopUnmutated`, then `s1_str_len(h)` evaluated at any iteration
    after executing `body` `k` times equals the preheader-hoisted length `(heap h).data.length`! -/
def runStrLoopIters (body : List StrLoopOp) : Nat → StrHeap → StrHeap
  | 0, heap     => heap
  | k + 1, heap => runStrLoopIters body k (execStrOps body heap).1

theorem runStrLoopIters_preserves_heap (body : List StrLoopOp)
    (hUnmut : loopUnmutated body = true) (k : Nat) (heap : StrHeap) :
    runStrLoopIters body k heap = heap := by
  induction k generalizing heap with
  | zero => rfl
  | succ k ih =>
    simp only [runStrLoopIters]
    rw [execStrOps_preserves_heap body heap hUnmut]
    exact ih heap

theorem str_len_hoist_sound (body : List StrLoopOp) (heap : StrHeap) (h : StrHandle)
    (k : Nat) (hNonNull : (heap h).isNull = false)
    (hUnmut : loopUnmutated body = true) :
    (stepStrOp (StrLoopOp.callLen h) (runStrLoopIters body k heap)).2 =
      StrOutcome.ok (heap h).data.length := by
  rw [runStrLoopIters_preserves_heap body hUnmut k heap]
  simp [stepStrOp, hNonNull]

/-- Body-Dominated BCE Soundness Theorem (`scan_bce`, `bound_sub_of_len`, `bound_le_len`
    in `ir_opt_str_bytes_scan.zed`): if handle `h` is non-null and loop index `idx`
    satisfies `idx < bound` with `bound ≤ (heap h).data.length`, then `byteAtChecked`
    never traps and produces the exact same outcome as `byteAtUnchecked`! -/
theorem str_bce_checked_eq_unchecked (heap : StrHeap) (h : StrHandle)
    (idx bound : Nat)
    (hNonNull : (heap h).isNull = false)
    (hIdxLt : idx < bound)
    (hBoundLe : bound ≤ (heap h).data.length) :
    evalByteAtChecked heap h idx = evalByteAtUnchecked heap h idx := by
  have hLt : idx < (heap h).data.length := Nat.lt_of_lt_of_le hIdxLt hBoundLe
  have hSome : (heap h).data[idx]? = some (heap h).data[idx] := List.getElem?_eq_getElem hLt
  unfold evalByteAtChecked evalByteAtUnchecked
  simp only [hNonNull, Bool.false_eq_true, ↓reduceIte, hSome]

/-- Sub-bound corollary mirroring `bound_sub_of_len`: when the loop bound is
    `len - subK` (with `subK : Nat`), any `idx < len - subK` satisfies `idx < len`,
    so BCE is strictly sound without underflow! -/
theorem str_bce_sub_bound_sound (heap : StrHeap) (h : StrHandle)
    (idx subK : Nat)
    (hNonNull : (heap h).isNull = false)
    (hIdxLt : idx < (heap h).data.length - subK) :
    evalByteAtChecked heap h idx = evalByteAtUnchecked heap h idx := by
  exact str_bce_checked_eq_unchecked heap h idx ((heap h).data.length - subK)
    hNonNull hIdxLt (Nat.sub_le (heap h).data.length subK)

/-- Combined Scan Hoisting + BCE Theorem across `k` iterations of a counted loop. -/
theorem str_scan_hoist_and_bce_equiv (body : List StrLoopOp) (heap : StrHeap)
    (h : StrHandle) (k idx subK : Nat)
    (hNonNull : (heap h).isNull = false)
    (hUnmut : loopUnmutated body = true)
    (hIdxLt : idx < (heap h).data.length - subK) :
    let heapK := runStrLoopIters body k heap
    evalByteAtChecked heapK h idx = evalByteAtUnchecked heap h idx := by
  simp only
  rw [runStrLoopIters_preserves_heap body hUnmut k heap]
  exact str_bce_sub_bound_sound heap h idx subK hNonNull hIdxLt

/-! ### Inline 64-Bit Word-Load Byte Extraction (`emit_byte_extract` in `ir_opt_str_bytes.zed`) -/

/-- Zero-extend an 8-bit byte to a 64-bit word. -/
def byteToWord64 (b : UInt8) : Word64 :=
  BitVec.zeroExtend 64 b.toBitVec

/-- Pack 8 little-endian bytes `(b0, ..., b7)` into a 64-bit word. -/
def packWord8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : Word64 :=
  (byteToWord64 b0) |||
  ((byteToWord64 b1) <<< 8) |||
  ((byteToWord64 b2) <<< 16) |||
  ((byteToWord64 b3) <<< 24) |||
  ((byteToWord64 b4) <<< 32) |||
  ((byteToWord64 b5) <<< 40) |||
  ((byteToWord64 b6) <<< 48) |||
  ((byteToWord64 b7) <<< 56)

/-- Inline byte extraction emitted by `emit_byte_extract`:
    `(word >>> ((lane % 8) * 8)) &&& 0xFF`. -/
def extractByte64 (w : Word64) (lane : Nat) : Word64 :=
  (w >>> ((lane % 8) * 8)) &&& (255#64)

/-- Select the `lane`-th byte from an 8-byte tuple (`lane < 8`). -/
def selectByte8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : Nat → UInt8
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | 3 => b3
  | 4 => b4
  | 5 => b5
  | 6 => b6
  | _ => b7

/-- Helper: bit `i` of `255#64` is `true` iff `i < 8`. -/
theorem mask255_getLsbD (i : Nat) : (255#64).getLsbD i = decide (i < 8) := by
  by_cases hi : i < 8
  · have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hge : 8 ≤ i := Nat.le_of_not_lt hi
    simp only [hi, decide_false]
    have hlt : (255#64).toNat < 2 ^ i := by
      have h1 : (255#64).toNat = 255 := rfl
      have h2 : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
      omega
    exact Nat.testBit_lt_two_pow hlt

/-- Helper: bit `k ≥ 8` of any `UInt8` is `false`. -/
theorem uint8_getLsbD_ge (b : UInt8) (k : Nat) (hk : 8 ≤ k) :
    b.toBitVec.getLsbD k = false := by
  have hlt : b.toBitVec.toNat < 2 ^ k :=
    Nat.lt_of_lt_of_le b.toBitVec.isLt (Nat.pow_le_pow_right (by decide) hk)
  exact Nat.testBit_lt_two_pow hlt

/-- Exact Inline Word-Load Byte Extraction Theorem: for ALL 8 byte values
    `b0..b7 : UInt8` and ALL lane indices `lane < 8`, extracting byte `lane` via
    `(packWord8 b0..b7 >>> (lane * 8)) &&& 0xFF` recovers `b_lane` bit-for-bit! -/
theorem str_byte_at_inline_word_extract_equiv
    (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (lane : Nat) (hlane : lane < 8) :
    extractByte64 (packWord8 b0 b1 b2 b3 b4 b5 b6 b7) lane =
      byteToWord64 (selectByte8 b0 b1 b2 b3 b4 b5 b6 b7 lane) := by
  have hcases : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 ∨
                lane = 4 ∨ lane = 5 ∨ lane = 6 ∨ lane = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    unfold extractByte64 packWord8 byteToWord64 selectByte8
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
               BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, mask255_getLsbD]
    by_cases hlt : i < 8
    · have h8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp
    · have hge : 8 ≤ i := Nat.le_of_not_lt hlt
      simp [hlt, uint8_getLsbD_ge _ _ hge]

/-! ### Bump-Arena Non-Escape Bulk Reset (`ir_opt_bump_arena.zed`) -/

/-- Exact `imm` annotation flags from `zed/selfhost/stage1_driver/ir_opt_bump_arena.zed`. -/
def IR_BUMP_ARENA_ALLOC : Nat := 6
def IR_BUMP_ARENA_MARK  : Nat := 7
def IR_BUMP_ARENA_RESET : Nat := 8

/-- Bump-arena memory model: a monotonically advancing `cursor` over a flat
    word memory `cells`, where pre-mark addresses `< mark` hold live caller data
    and arena-allocated addresses `[mark, cursor)` hold region-local temporaries. -/
structure BumpArenaState where
  cursor : Nat
  cells  : WordMem

/-- Allocate `sz` words from the bump arena, returning `(newState, ptr)`. -/
def bumpAlloc (st : BumpArenaState) (sz : Nat) : BumpArenaState × Addr :=
  ({ st with cursor := st.cursor + sz }, st.cursor)

/-- Write to a cell inside the bump-arena region (`addr ≥ mark`). -/
def bumpWrite (st : BumpArenaState) (a : Addr) (v : Word64) : BumpArenaState :=
  { st with cells := memWrite st.cells a v }

/-- O(1) bulk reset of the bump pointer back to `mark`. -/
def bumpReset (st : BumpArenaState) (mark : Nat) : BumpArenaState :=
  { st with cursor := mark }

/-- A region operation inside a closed SESE bump-arena scope. -/
inductive ArenaOp where
  | alloc (sz : Nat)
  | writeArena (off : Nat) (val : Word64)  -- writes at `mark + off`
  deriving DecidableEq, Repr

/-- Execute a sequence of non-escaping arena operations starting from `mark`. -/
def execArenaOps (mark : Nat) : List ArenaOp → BumpArenaState → BumpArenaState
  | [], st => st
  | ArenaOp.alloc sz :: rest, st =>
      execArenaOps mark rest (bumpAlloc st sz).1
  | ArenaOp.writeArena off val :: rest, st =>
      execArenaOps mark rest (bumpWrite st (mark + off) val)

/-- Non-Escape Frame Preservation Theorem: executing any sequence of region-local
    `ArenaOp`s (writes at `mark + off`) leaves EVERY pre-mark live address `a < mark`
    completely unmodified! -/
theorem bump_arena_ops_preserve_premark (mark : Nat) (ops : List ArenaOp) :
    ∀ st a, a < mark →
      memRead (execArenaOps mark ops st).cells a = memRead st.cells a := by
  induction ops with
  | nil =>
    intro st a _; rfl
  | cons op tl ih =>
    intro st a ha
    cases op with
    | alloc sz =>
      simp only [execArenaOps, bumpAlloc]
      exact ih { st with cursor := st.cursor + sz } a ha
    | writeArena off val =>
      simp only [execArenaOps, bumpWrite]
      rw [ih { st with cells := memWrite st.cells (mark + off) val } a ha]
      exact memRead_write_other st.cells (mark + off) a val (Nat.ne_of_lt (Nat.lt_of_lt_of_le ha (Nat.le_add_right mark off)))

/-- Bump-Arena Zero-Leak Reset Soundness Theorem: after marking `mark := st.cursor`,
    running arbitrary non-escaping arena allocations/writes, and resetting `cursor := mark`:
    (1) the bump cursor returns to exact `st.cursor` (zero bytes leaked), and
    (2) every pre-mark live cell `a < st.cursor` has its exact original value! -/
theorem bump_arena_non_escape_reset_sound (st : BumpArenaState) (ops : List ArenaOp) :
    let after := bumpReset (execArenaOps st.cursor ops st) st.cursor
    after.cursor = st.cursor ∧
    (∀ a, a < st.cursor → memRead after.cells a = memRead st.cells a) := by
  constructor
  · rfl
  · intro a ha
    exact bump_arena_ops_preserve_premark st.cursor ops st a ha

/-- `@cryptosafe` skip theorem for string/bytes scan hoisting & bump-arena pass. -/
def strScanAdmissible (cryptosafe : Bool) (nonNull : Bool) (unmut : Bool) : Bool :=
  (!cryptosafe) && nonNull && unmut

theorem str_scan_cryptosafe_rejected (nonNull unmut : Bool) :
    strScanAdmissible true nonNull unmut = false := by
  simp [strScanAdmissible]


/-! ============================================================================
    Part 6: Unified V3 Pass Pipeline Composition, Fail-Closed `ir_validate`
            Gate & `@cryptosafe` Constant-Time Non-Interference Preservation
    ============================================================================ -/

/-- Composite V3 optimization bundle representing a function subjected to the
    four passes in `ir_opt_pipeline.zed`:
      1. IV-SR (`ir_opt_iv_sr.zed`)
      2. `f64` SLP (`ir_opt_slp_f64.zed`)
      3. Intra-Block DSE + Accumulator Store Sinking (`ir_opt_store_sink.zed`)
      4. String/Bytes Scan Hoisting + Bump-Arena Reset (`ir_opt_str_bytes*.zed`,
         `ir_opt_bump_arena.zed`) -/
structure V3FuncBundle (F : Type) where
  cryptosafe : Bool
  ivLoop     : IvSrLoopState
  slpBundle  : SlpBundleSpec F
  dseBlock   : List DseInst
  sinkSpec   : SinkLoopSpec
  strBody    : List StrLoopOp
  strHandle  : StrHandle
  strNonNull : Bool

/-- Fail-closed `ir_validate` wrapper mirroring all four passes: if the post-pass
    validator returns `false`, the original IR `orig` is returned verbatim. -/
def failClosedGate {α : Type} (validate : α → Bool) (orig cand : α) : α :=
  if validate cand then cand else orig

theorem failClosedGate_preserves_sem {α β : Type} (sem : α → β)
    (validate : α → Bool) (orig cand : α)
    (hEquiv : sem cand = sem orig) :
    sem (failClosedGate validate orig cand) = sem orig := by
  unfold failClosedGate
  split
  · exact hEquiv
  · rfl

theorem failClosedGate_valid_or_orig {α : Type} (validate : α → Bool) (orig cand : α)
    (hOrigValid : validate orig = true) :
    validate (failClosedGate validate orig cand) = true := by
  unfold failClosedGate
  split
  · assumption
  · exact hOrigValid

/-- Per-pass rewrite stats aggregated across the V3 pipeline. -/
structure V3PipelineStats where
  ivSrReduced  : Nat
  slpApplied   : Nat
  dseElided    : Nat
  sunkLoops    : Nat
  strHoisted   : Nat
  skippedCs    : Nat
  deriving DecidableEq, Repr

/-- Unified V3 pipeline gate: when `cryptosafe = true`, every single pass is
    skipped verbatim, returning zero rewrites and `skippedCs = 1`. -/
def v3PipelineStats {F : Type} (fn : V3FuncBundle F) : V3PipelineStats :=
  if fn.cryptosafe then
    { ivSrReduced := 0, slpApplied := 0, dseElided := 0,
      sunkLoops := 0, strHoisted := 0, skippedCs := 1 }
  else
    let ivN  := if ivSrBatchAdmissible false fn.ivLoop.rp fn.ivLoop.iv fn.ivLoop.cands
                then fn.ivLoop.cands.length else 0
    let slpN := if slpBundleAdmissible fn.slpBundle then 1 else 0
    let dseN := fn.dseBlock.length - (dseFilterRight fn.dseBlock).2.length
    let snkN := if sinkPlanAdmissible fn.sinkSpec then 1 else 0
    let strN := if strScanAdmissible false fn.strNonNull (loopUnmutated fn.strBody)
                then 1 else 0
    { ivSrReduced := ivN, slpApplied := slpN, dseElided := dseN,
      sunkLoops := snkN, strHoisted := strN, skippedCs := 0 }

/-- `@cryptosafe` Zero-Rewrite Theorem for the Unified V3 Pipeline. -/
theorem v3_pipeline_cryptosafe_zero_rewrites {F : Type} (fn : V3FuncBundle F)
    (hcs : fn.cryptosafe = true) :
    v3PipelineStats fn =
      { ivSrReduced := 0, slpApplied := 0, dseElided := 0,
        sunkLoops := 0, strHoisted := 0, skippedCs := 1 } := by
  simp [v3PipelineStats, hcs]

/-- Unified V3 Pipeline Trace Function: when `cryptosafe = true`, the optimized
    function's leakage trace is definitionally identical to the original function's
    leakage trace (no IV-SR, no SLP SIMD width change, no DSE/sink memory schedule
    change, no string-scan hoisting/BCE branch removal). -/
def v3OptTrace {State : Type} (cryptosafe : Bool)
    (origTrace optTrace : State → LeakTrace) (s : State) : LeakTrace :=
  if cryptosafe then origTrace s else optTrace s

/-- End-to-End `@cryptosafe` Constant-Time Non-Interference Preservation Theorem:
    if the unoptimized `@cryptosafe` function satisfies `CTNonInterf lowEq origTrace`,
    then running the entire V3 pipeline preserves `CTNonInterf` identically! -/
theorem v3_pipeline_ct_noninterference {State : Type}
    (lowEq : State → State → Prop) (origTrace optTrace : State → LeakTrace)
    (hct : CTNonInterf lowEq origTrace) :
    CTNonInterf lowEq (v3OptTrace true origTrace optTrace) := by
  apply ct_noninterf_preserved_by_trace_eq hct
  intro s
  rfl

/-- Unified End-to-End V3 Semantic Equivalence Theorem:
    Combining all four passes under their verified guards preserves:
      (1) IV-SR derived values across arbitrary trip counts `kIv`,
      (2) 4-lane AVX2 `f64` SLP memory state under disjointness,
      (3) Intra-block DSE state (memory + loads + events),
      (4) Loop-invariant scalar accumulator store-sinking memory state across `kSink`,
      (5) String/bytes length hoisting & BCE across `kStr`, and
      (6) Bump-arena non-escape bulk reset frame & zero-leak invariant! -/
theorem v3_pipeline_unified_soundness {F : Type}
    (ops : F64Ops F)
    (ivSt : IvSrLoopState) (kIv : Nat)
    (slpB : SlpBundleSpec F) (fmem : F64Mem F)
    (hSlpDL : disjointByteRange slpB.dstAddr 32 slpB.lhsAddr 32)
    (hSlpDR : slpB.rhsBroadcast = true ∨ disjointByteRange slpB.dstAddr 32 slpB.rhsAddr 32)
    (dseCs : Bool) (dseBlk : List DseInst) (dseSt : DseState)
    (sinkSlot : SlotId) (sinkBody : AccLoopBody) (hSinkNA : AccNoAlias sinkSlot sinkBody)
    (kSink : Nat) (smem : SlotMem)
    (strBody : List StrLoopOp) (sheap : StrHeap) (sh : StrHandle)
    (kStr idx subK : Nat)
    (hStrNN : (sheap sh).isNull = false)
    (hStrUnmut : loopUnmutated strBody = true)
    (hStrIdx : idx < (sheap sh).data.length - subK)
    (arenaSt : BumpArenaState) (arenaOps : List ArenaOp) :
    evalOptIvSrAll ivSt kIv = evalOrigLoopAll ivSt kIv ∧
    evalSlp4Vec ops slpB fmem = evalSlp4Scalar ops slpB fmem ∧
    execDseBlock (runIntraBlockDse dseCs dseBlk) dseSt = execDseBlock dseBlk dseSt ∧
    runSunkAccLoop sinkSlot sinkBody kSink smem = runOrigAccLoop sinkSlot sinkBody kSink smem ∧
    evalByteAtChecked (runStrLoopIters strBody kStr sheap) sh idx =
      evalByteAtUnchecked sheap sh idx ∧
    (let after := bumpReset (execArenaOps arenaSt.cursor arenaOps arenaSt) arenaSt.cursor
     after.cursor = arenaSt.cursor ∧
     ∀ a, a < arenaSt.cursor → memRead after.cells a = memRead arenaSt.cells a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ivsr_pass_equiv ivSt kIv
  · exact slp4_disjoint_sound ops slpB fmem hSlpDL hSlpDR
  · exact runIntraBlockDse_sound dseCs dseBlk dseSt
  · exact sink_loop_exit_equiv sinkSlot sinkBody hSinkNA kSink smem
  · exact str_scan_hoist_and_bce_equiv strBody sheap sh kStr idx subK hStrNN hStrUnmut hStrIdx
  · exact bump_arena_non_escape_reset_sound arenaSt arenaOps


/-! ============================================================================
    Part 7: Constructive Negative-Control Counterexamples
            (14 Theorems Proving Strict Necessity of Every Guard & Precondition)
    ============================================================================ -/

/-- Counterexample 1 (IV-SR): If the multiplier `a` is NOT loop-invariant (varies
    per iteration `a_k = k + 1`), strength reduction with constant stride `step * a_0`
    diverges from the true expression `i_k * a_k` on iteration 1! -/
theorem neg_ivsr_non_invariant_coeff_unsound :
    ∃ (init step : Word64) (aFn : Nat → Word64) (k : Nat),
      let i_k := init + BitVec.ofNat 64 k * step
      let orig := i_k * aFn k
      let bogusSr := init * aFn 0 + BitVec.ofNat 64 k * (step * aFn 0)
      bogusSr ≠ orig := by
  refine ⟨0#64, 1#64, (fun k => BitVec.ofNat 64 (k + 1)), 1, ?_⟩
  decide

/-- Counterexample 2 (IV-SR): Omitting the additive offset `b` from the preheader
    initial value in `srAff` (`i * a + b`) immediately breaks soundness at `k = 0`. -/
theorem neg_ivsr_missing_preheader_offset_unsound :
    ∃ (iv : BasicIv) (cand : DerivedIvCand),
      cand.kind = IvSrKind.srAff ∧
      iv.init * cand.a ≠ evalOrigDerived iv cand 0 := by
  let iv : BasicIv := ⟨2#64, 1#64, true, SecLevel.pub, SecLevel.pub⟩
  let cand : DerivedIvCand := ⟨IvSrKind.srAff, 3#64, 7#64, 0#64, true, true, true, SecLevel.pub⟩
  exact ⟨iv, cand, rfl, by decide⟩

/-- Counterexample 3 (IV-SR): Register-pressure boundaries are tight — exceeding
    `MAX_HEADER_PHIS = 10`, `MAX_LIVE_INS = 12`, or `MAX_TOTAL_RP = 14` triggers
    `loopHighRp = true`. -/
theorem neg_ivsr_high_rp_boundaries :
    loopHighRp ⟨11, 0⟩ = true ∧
    loopHighRp ⟨0, 13⟩ = true ∧
    loopHighRp ⟨7, 8⟩ = true := by
  decide

/-- Counterexample 4 (IV-SR): Marking a basic IV or candidate as `SecLevel.sec`
    strictly disables IV-SR even when `!cryptosafe` and register pressure is low. -/
theorem neg_ivsr_secret_iv_rejected :
    let rp : LoopRpInfo := ⟨2, 3⟩
    let ivSec : BasicIv := ⟨0#64, 1#64, true, SecLevel.pub, SecLevel.sec⟩
    let cand : DerivedIvCand := ⟨IvSrKind.srMul, 8#64, 0#64, 0#64, true, true, true, SecLevel.pub⟩
    ivSrCandAdmissible false rp ivSec cand = false := by
  decide

/-- Counterexample 5 (`f64` SLP): Dropping the no-alias / disjointness guard on a
    2-lane SLP bundle with partial overlap `dstAddr = lhsAddr + 8` causes parallel
    SIMD execution (`evalSlp2Vec`) to disagree with sequential scalar execution
    (`evalSlp2Scalar`)! -/
theorem neg_slp2_partial_overlap_unsound :
    ∃ (ops : F64Ops Int) (b : SlpBundleSpec Int) (m : F64Mem Int),
      f64Read (evalSlp2Vec ops b m) (laneAddr b.dstAddr 1) ≠
      f64Read (evalSlp2Scalar ops b m) (laneAddr b.dstAddr 1) := by
  let ops : F64Ops Int :=
    { zero := 0, add := (· + ·), sub := (· - ·), mul := (· * ·),
      div := (· / ·), sqrt := id, neg := (- ·), fma := fun x y z => x * y + z }
  -- Partial overlap: `lhsAddr = 0` (lanes 0, 8), `dstAddr = 8` (lanes 8, 16)
  -- `dst[0] = 8` aliases `lhs[1] = 8`!
  let b : SlpBundleSpec Int :=
    { width := SlpWidth.w2, op := SlpOp.fadd,
      dstAddr := 8, lhsAddr := 0, rhsAddr := 64,
      dstDisp := 8, lhsDisp := 0, rhsDisp := 64,
      rhsBroadcast := true, rhsScalar := 10,
      noAlias := false, cryptosafe := false, isa := ⟨true, true, true⟩ }
  let m : F64Mem Int := fun a => if a == 0 then 1 else if a == 8 then 2 else 0
  refine ⟨ops, b, m, ?_⟩
  decide

/-- Counterexample 6 (`f64` SLP `dot4`): Reassociating 4-lane horizontal reduction
    into a balanced tree `(acc + (p0 + p1)) + (p2 + p3)` breaks strict IEEE-754
    left-to-right semantics `(((acc + p0) + p1) + p2) + p3` on non-associative FP
    addition (modeling exact IEEE-754 cancellation `(1e16 + (-1e16)) + 1.0 ≠ 1e16 + ((-1e16) + 1.0)`),
    whereas `evalDot4VecStrict` preserves it! -/
theorem neg_slp_dot4_tree_reassoc_breaks_strict_ieee754 :
    ∃ (ops : F64Ops Int) (spec : SlpDot4Spec) (m : F64Mem Int) (acc : Int),
      let l0 := f64Read m (laneAddr spec.lhsAddr 0)
      let l1 := f64Read m (laneAddr spec.lhsAddr 1)
      let l2 := f64Read m (laneAddr spec.lhsAddr 2)
      let l3 := f64Read m (laneAddr spec.lhsAddr 3)
      let r0 := f64Read m (laneAddr spec.rhsAddr 0)
      let r1 := f64Read m (laneAddr spec.rhsAddr 1)
      let r2 := f64Read m (laneAddr spec.rhsAddr 2)
      let r3 := f64Read m (laneAddr spec.rhsAddr 3)
      let p0 := ops.mul l0 r0
      let p1 := ops.mul l1 r1
      let p2 := ops.mul l2 r2
      let p3 := ops.mul l3 r3
      let treeRed := ops.add (ops.add acc (ops.add p0 p1)) (ops.add p2 p3)
      treeRed ≠ evalDot4Scalar ops spec m acc ∧
      evalDot4VecStrict ops spec m acc = evalDot4Scalar ops spec m acc := by
  -- Non-associative saturating-mantissa addition modeling IEEE-754 rounding:
  -- when `|x| ≥ 1000` and `|y| ≤ 1`, `add x y = x` (small addend absorbed).
  let ieeeAdd (x y : Int) : Int :=
    if (x ≥ 1000 ∨ x ≤ -1000) ∧ (-1 ≤ y ∧ y ≤ 1) then x
    else if (y ≥ 1000 ∨ y ≤ -1000) ∧ (-1 ≤ x ∧ x ≤ 1) then y
    else x + y
  let ops : F64Ops Int :=
    { zero := 0, add := ieeeAdd, sub := (· - ·), mul := (· * ·),
      div := (· / ·), sqrt := id, neg := (- ·), fma := fun x y z => ieeeAdd (x * y) z }
  let spec : SlpDot4Spec := ⟨0, 64, false, false, ⟨true, true, false⟩⟩
  -- `acc = 1000`, `p0 = -1000`, `p1 = 1`, `p2 = 0`, `p3 = 0`:
  -- Strict left-to-right: `(((1000 + (-1000)) + 1) + 0) + 0 = 1`.
  -- Tree reduction: `(1000 + ((-1000) + 1)) + (0 + 0) = (1000 + (-1000)) + 0 = 0`!
  let m : F64Mem Int := fun a =>
    if a == 0 then -1000
    else if a == 8 then 1
    else if a == 64 then 1
    else if a == 72 then 1
    else 0
  refine ⟨ops, spec, m, 1000, ?_, ?_⟩
  · decide
  · exact slp_dot4_strict_ieee754_equiv ops spec m 1000 (by decide)

/-- Counterexample 7 (`f64` SLP): Out-of-range x86-64 displacement (`> 2^31 - 1`)
    is rejected by `fitsI32` and `slpBundleAdmissible`. -/
theorem neg_slp_disp_overflow_rejected :
    let b : SlpBundleSpec Int :=
      { width := SlpWidth.w4, op := SlpOp.fadd,
        dstAddr := 0, lhsAddr := 64, rhsAddr := 128,
        dstDisp := 2147483648, lhsDisp := 0, rhsDisp := 0,
        rhsBroadcast := false, rhsScalar := 0,
        noAlias := true, cryptosafe := false, isa := ⟨true, true, true⟩ }
    fitsI32 b.dstDisp = false ∧ slpBundleAdmissible b = false := by
  decide

/-- Counterexample 8 (DSE): Dropping the intervening-load barrier in DSE changes
    the observable loaded value! -/
theorem neg_dse_dropping_load_barrier_unsound :
    let s : SlotId := ⟨0, 0⟩
    let origBlk : List DseInst :=
      [DseInst.store s 11#64 false, DseInst.load s false, DseInst.store s 22#64 false]
    let bogusBlk : List DseInst :=
      [DseInst.load s false, DseInst.store s 22#64 false]
    let initSt : DseState := ⟨fun _ => 0#64, [], []⟩
    (execDseBlock bogusBlk initSt).loads ≠ (execDseBlock origBlk initSt).loads ∧
    runIntraBlockDse false origBlk = origBlk := by
  decide

/-- Counterexample 9 (DSE): Dropping the `IR_WIPE` barrier changes the observed
    wipe event / pre-wipe state, whereas `runIntraBlockDse` strictly preserves it. -/
theorem neg_dse_dropping_wipe_barrier_unsound :
    let s : SlotId := ⟨0, 8⟩
    let origBlk : List DseInst :=
      [DseInst.store s 42#64 false, DseInst.wipe s, DseInst.store s 99#64 false]
    let bogusBlk : List DseInst :=
      [DseInst.wipe s, DseInst.store s 99#64 false]
    let initSt : DseState := ⟨fun _ => 0#64, [], []⟩
    (execDseBlock bogusBlk initSt).events ≠ (execDseBlock origBlk initSt).events ∧
    runIntraBlockDse false origBlk = origBlk := by
  decide

/-- Counterexample 10 (Store Sinking): Dropping the non-aliasing check (`AccNoAlias`)
    when another instruction in the loop body reads `slot` directly from memory
    causes the sunk loop to copy a stale value into another slot! -/
theorem neg_sink_aliasing_body_read_unsound :
    ∃ (slot other : SlotId) (body : AccLoopBody) (m : SlotMem),
      slot ≠ other ∧
      slotRead (runSunkAccLoop slot body 2 m) other ≠
      slotRead (runOrigAccLoop slot body 2 m) other := by
  let slot : SlotId := ⟨0, 0⟩
  let other : SlotId := ⟨0, 8⟩
  -- `stepAcc` increments `v` by 1, while `stepMem` illicitly reads `m slot` and copies to `other`!
  let body : AccLoopBody :=
    { stepAcc := fun v _ => v + 1#64
      stepMem := fun _ m => slotWrite m other (slotRead m slot) }
  let m : SlotMem := fun _ => 0#64
  -- In `orig` (2 iters): iter 1 writes `other := 0, slot := 1`; iter 2 writes `other := 1, slot := 2`.
  -- In `sunk` (2 iters): `m slot` stays `0` throughout the loop, so iter 2 writes `other := 0`!
  refine ⟨slot, other, body, m, by decide, ?_⟩
  decide

/-- Counterexample 11 (Store Sinking): Missing unique exit block (`uniqueExit = false`)
    or exceeding `SINK_MAX_PROMOS = 8` is rejected by `sinkPlanAdmissible`. -/
theorem neg_sink_multi_exit_and_cap_rejected :
    let pMultiExit : SinkLoopSpec := ⟨⟨0, 0⟩, false, true, false, true, true, true, false, 0⟩
    let pOverCap   : SinkLoopSpec := ⟨⟨0, 0⟩, false, true, true, true, true, true, false, 8⟩
    sinkPlanAdmissible pMultiExit = false ∧ sinkPlanAdmissible pOverCap = false := by
  decide

/-- Counterexample 12 (String/Bytes Scan Hoisting): If a mutating call alters the
    string inside the loop (`mutateLen`), hoisting `s1_str_len` to the preheader
    returns a stale length on iteration 1! -/
theorem neg_str_mutating_call_breaks_len_hoist :
    let h : StrHandle := 1
    let heap0 : StrHeap := fun x =>
      if x == 1 then ⟨[65, 66, 67], false, false⟩ else ⟨[], true, true⟩
    let body : List StrLoopOp := [StrLoopOp.mutateLen h [65]]
    loopUnmutated body = false ∧
    (stepStrOp (StrLoopOp.callLen h) (runStrLoopIters body 1 heap0)).2 ≠
      StrOutcome.ok (heap0 h).data.length := by
  decide

/-- Counterexample 13 (String/Bytes BCE): Off-by-one loop bound (`idx = data.length`)
    causes `evalByteAtChecked` to trap while `evalByteAtUnchecked` returns `ok 0`,
    proving the strict `< bound ≤ data.length` guard is mandatory! -/
theorem neg_str_bce_off_by_one_diverges :
    let h : StrHandle := 0
    let heap : StrHeap := fun _ => ⟨[10, 20, 30], false, true⟩
    evalByteAtChecked heap h 3 = StrOutcome.trap ∧
    evalByteAtUnchecked heap h 3 = StrOutcome.ok 0 ∧
    evalByteAtChecked heap h 3 ≠ evalByteAtUnchecked heap h 3 := by
  decide

/-- Counterexample 14 (Bump-Arena Reset): If a region-local write targets a
    pre-mark address (`a < mark`) or an arena pointer escapes past reset, subsequent
    allocation overwrites the escaped cell! -/
theorem neg_arena_escaping_ptr_overwritten_after_reset :
    let st0 : BumpArenaState := ⟨10, fun _ => 0#64⟩
    -- Allocate ptr `10` inside region, write `777#64`, then reset cursor to `10`
    let (st1, escapedPtr) := bumpAlloc st0 1
    let st2 := bumpWrite st1 escapedPtr 777#64
    let stReset := bumpReset st2 st0.cursor
    -- Subsequent allocation after reset reuses `escapedPtr = 10` and clobbers it!
    let (st3, newPtr) := bumpAlloc stReset 1
    let st4 := bumpWrite st3 newPtr 999#64
    newPtr = escapedPtr ∧ memRead st4.cells escapedPtr ≠ 777#64 := by
  decide


/-! ============================================================================
    Part 8: Kernel-Checked Executable Positive & Negative Witnesses (`decide`/`rfl`)
    ============================================================================ -/

/-- Witness 1 (IV-SR): Exact 64-bit modular wraparound test on `srMul` across
    `0xFFFF_FFFF_FFFF_FFFE` (`k = 0..5`) — strength reduction matches bit-for-bit! -/
theorem witness_ivsr_wraparound_mul :
    let iv : BasicIv := ⟨0xFFFFFFFFFFFFFFFE#64, 3#64, true, SecLevel.pub, SecLevel.pub⟩
    let c  : DerivedIvCand := ⟨IvSrKind.srMul, 5#64, 0#64, 0#64, true, true, true, SecLevel.pub⟩
    evalSrDerived iv c 0 = evalOrigDerived iv c 0 ∧
    evalSrDerived iv c 1 = evalOrigDerived iv c 1 ∧
    evalSrDerived iv c 2 = evalOrigDerived iv c 2 ∧
    evalSrDerived iv c 5 = evalOrigDerived iv c 5 := by
  decide

/-- Witness 2 (IV-SR): All 5 `IvSrKind` forms match on iteration 7 with non-trivial
    wrapping init, step, multiplier, and offsets. -/
theorem witness_ivsr_all_five_kinds :
    let iv : BasicIv := ⟨0xFFFFFFFFFFFFFFFC#64, 7#64, true, SecLevel.pub, SecLevel.pub⟩
    let cMul : DerivedIvCand := ⟨IvSrKind.srMul, 13#64, 0#64, 0#64, true, true, true, SecLevel.pub⟩
    let cAff : DerivedIvCand := ⟨IvSrKind.srAff, 13#64, 100#64, 25#64, true, true, true, SecLevel.pub⟩
    let cAdd : DerivedIvCand := ⟨IvSrKind.srAddIv, 0#64, 4096#64, 0#64, true, true, true, SecLevel.pub⟩
    let cShl : DerivedIvCand := ⟨IvSrKind.srShl3, 0#64, 0#64, 0#64, true, true, true, SecLevel.pub⟩
    let cPtr : DerivedIvCand := ⟨IvSrKind.srPtrShl3, 0#64, 0x1000#64, 0#64, true, true, true, SecLevel.pub⟩
    evalSrDerived iv cMul 7 = evalOrigDerived iv cMul 7 ∧
    evalSrDerived iv cAff 7 = evalOrigDerived iv cAff 7 ∧
    evalSrDerived iv cAdd 7 = evalOrigDerived iv cAdd 7 ∧
    evalSrDerived iv cShl 7 = evalOrigDerived iv cShl 7 ∧
    evalSrDerived iv cPtr 7 = evalOrigDerived iv cPtr 7 := by
  decide

/-- Witness 3 (IV-SR): Register-pressure admission at exact cap (`headerPhis = 10,
    liveIns = 4, sum = 14`, batch size `2`) vs rejection at `headerPhis = 11` or
    batch size `3`. -/
theorem witness_ivsr_rp_and_batch_cap :
    let iv : BasicIv := ⟨0#64, 1#64, true, SecLevel.pub, SecLevel.pub⟩
    let c  : DerivedIvCand := ⟨IvSrKind.srShl3, 0#64, 0#64, 0#64, true, true, true, SecLevel.pub⟩
    ivSrBatchAdmissible false ⟨10, 4⟩ iv [c, c] = true ∧
    ivSrBatchAdmissible false ⟨10, 4⟩ iv [c, c, c] = false ∧
    ivSrBatchAdmissible false ⟨11, 3⟩ iv [c] = false ∧
    ivSrBatchAdmissible true ⟨2, 2⟩ iv [c] = false := by
  decide

/-- Witness 4 (`f64` SLP): 4-lane disjoint vector `fadd` matches scalar lane-by-lane. -/
theorem witness_slp4_disjoint_add :
    let ops : F64Ops Int :=
      { zero := 0, add := (· + ·), sub := (· - ·), mul := (· * ·),
        div := (· / ·), sqrt := id, neg := (- ·), fma := fun x y z => x * y + z }
    let b : SlpBundleSpec Int :=
      { width := SlpWidth.w4, op := SlpOp.fadd,
        dstAddr := 0, lhsAddr := 64, rhsAddr := 128,
        dstDisp := 0, lhsDisp := 64, rhsDisp := 128,
        rhsBroadcast := false, rhsScalar := 0,
        noAlias := true, cryptosafe := false, isa := ⟨true, true, true⟩ }
    let m : F64Mem Int := fun a => a / 8 + 1
    let mv := evalSlp4Vec ops b m
    let ms := evalSlp4Scalar ops b m
    slpBundleAdmissible b = true ∧
    f64Read mv 0 = f64Read ms 0 ∧
    f64Read mv 8 = f64Read ms 8 ∧
    f64Read mv 16 = f64Read ms 16 ∧
    f64Read mv 24 = f64Read ms 24 := by
  decide

/-- Witness 5 (`f64` SLP): 4-lane in-place `dst = lhs` with scalar broadcast RHS. -/
theorem witness_slp4_inplace_broadcast :
    let ops : F64Ops Int :=
      { zero := 0, add := (· + ·), sub := (· - ·), mul := (· * ·),
        div := (· / ·), sqrt := id, neg := (- ·), fma := fun x y z => x * y + z }
    let b : SlpBundleSpec Int :=
      { width := SlpWidth.w4, op := SlpOp.fmul,
        dstAddr := 32, lhsAddr := 32, rhsAddr := 0,
        dstDisp := 32, lhsDisp := 32, rhsDisp := 0,
        rhsBroadcast := true, rhsScalar := 3,
        noAlias := true, cryptosafe := false, isa := ⟨true, true, false⟩ }
    let m : F64Mem Int := fun a => a + 5
    let mv := evalSlp4Vec ops b m
    let ms := evalSlp4Scalar ops b m
    f64Read mv 32 = f64Read ms 32 ∧
    f64Read mv 40 = f64Read ms 40 ∧
    f64Read mv 48 = f64Read ms 48 ∧
    f64Read mv 56 = f64Read ms 56 := by
  decide

/-- Witness 6 (`f64` SLP): `dot4` self-dot (`sameAddr = true`) and `outer4` sub mode. -/
theorem witness_slp_dot4_and_outer4 :
    let ops : F64Ops Int :=
      { zero := 0, add := (· + ·), sub := (· - ·), mul := (· * ·),
        div := (· / ·), sqrt := id, neg := (- ·), fma := fun x y z => x * y + z }
    let m : F64Mem Int := fun a => (a / 8) + 2
    let dSpec : SlpDot4Spec := ⟨0, 0, true, false, ⟨true, true, false⟩⟩
    let oSpec : SlpOuter4Spec Int := ⟨true, true, 5, 0, 0, false, ⟨true, true, false⟩⟩
    let acc4 : Acc4 Int := ⟨100, 200, 300, 400⟩
    evalDot4VecStrict ops dSpec m 10 = evalDot4Scalar ops dSpec m 10 ∧
    evalOuter4Vec ops oSpec m acc4 = evalOuter4Scalar ops oSpec m acc4 := by
  decide

/-- Witness 7 (DSE): Intra-block DSE eliminates 2 back-to-back dead stores to
    `(0, 0)` across a pure op and a disjoint-slot store, while preserving a store
    preceding a load and a store preceding a wipe. -/
theorem witness_dse_pos_and_barriers :
    let s0 : SlotId := ⟨0, 0⟩
    let s1 : SlotId := ⟨0, 8⟩
    let blk : List DseInst :=
      [ DseInst.store s0 1#64 false,
        DseInst.pure 7,
        DseInst.store s1 2#64 false,
        DseInst.store s0 3#64 false,
        DseInst.store s0 4#64 false,
        DseInst.load s0 false,
        DseInst.store s0 5#64 false,
        DseInst.wipe s0 ]
    let opt := runIntraBlockDse false blk
    let st0 : DseState := ⟨fun _ => 0#64, [], []⟩
    opt.length = 6 ∧
    (execDseBlock opt st0).loads = (execDseBlock blk st0).loads ∧
    (execDseBlock opt st0).events = (execDseBlock blk st0).events ∧
    slotRead (execDseBlock opt st0).mem s0 = slotRead (execDseBlock blk st0).mem s0 ∧
    slotRead (execDseBlock opt st0).mem s1 = slotRead (execDseBlock blk st0).mem s1 := by
  decide

/-- Witness 8 (Store Sinking): Accumulator store sinking matches original loop
    at `k = 0`, `k = 1`, and `k = 6` iterations on both accumulator and other slots. -/
theorem witness_sink_0_1_6_iters :
    let acc : SlotId := ⟨1, 0⟩
    let aux : SlotId := ⟨2, 0⟩
    let body : AccLoopBody :=
      { stepAcc := fun v m => v + slotRead m aux + 3#64
        stepMem := fun _ m => slotWrite m aux (slotRead m aux + 1#64) }
    let m0 : SlotMem := fun s => if s == acc then 10#64 else if s == aux then 1#64 else 0#64
    slotRead (runSunkAccLoop acc body 0 m0) acc = slotRead (runOrigAccLoop acc body 0 m0) acc ∧
    slotRead (runSunkAccLoop acc body 1 m0) acc = slotRead (runOrigAccLoop acc body 1 m0) acc ∧
    slotRead (runSunkAccLoop acc body 6 m0) acc = slotRead (runOrigAccLoop acc body 6 m0) acc ∧
    slotRead (runSunkAccLoop acc body 6 m0) aux = slotRead (runOrigAccLoop acc body 6 m0) aux := by
  decide

/-- Witness 9 (String/Bytes): Length hoisting, BCE, and all 8 byte lanes of
    `extractByte64 (packWord8 ...)` verified by kernel `decide`. -/
theorem witness_str_hoist_bce_and_word_extract :
    let w := packWord8 0x12 0x34 0x56 0x78 0x9A 0xBC 0xDE 0xF0
    extractByte64 w 0 = 0x12#64 ∧
    extractByte64 w 1 = 0x34#64 ∧
    extractByte64 w 2 = 0x56#64 ∧
    extractByte64 w 3 = 0x78#64 ∧
    extractByte64 w 4 = 0x9A#64 ∧
    extractByte64 w 5 = 0xBC#64 ∧
    extractByte64 w 6 = 0xDE#64 ∧
    extractByte64 w 7 = 0xF0#64 := by
  decide

/-- Witness 10 (Bump-Arena & V3 Pipeline): Non-escape bulk reset preserves all
    pre-mark cells and cursor, and `@cryptosafe` zeroes all V3 pipeline rewrites. -/
theorem witness_arena_reset_and_v3_cryptosafe :
    let st0 : BumpArenaState := ⟨4, fun a => BitVec.ofNat 64 (a * 11)⟩
    let ops : List ArenaOp :=
      [ArenaOp.alloc 2, ArenaOp.writeArena 0 999#64, ArenaOp.writeArena 1 888#64]
    let after := bumpReset (execArenaOps st0.cursor ops st0) st0.cursor
    after.cursor = 4 ∧
    memRead after.cells 0 = 0#64 ∧
    memRead after.cells 1 = 11#64 ∧
    memRead after.cells 2 = 22#64 ∧
    memRead after.cells 3 = 33#64 ∧
    strScanAdmissible true true true = false ∧
    strScanAdmissible false true true = true := by
  decide

/-- Witness 11 (Fail-Closed Gate): When `ir_validate` rejects a candidate rewrite,
    `failClosedGate` returns the original value untouched. -/
theorem witness_fail_closed_gate :
    failClosedGate (fun n : Nat => n < 10) 5 42 = 5 ∧
    failClosedGate (fun n : Nat => n < 10) 5 7 = 7 := by
  decide

end ZedVerify.IrIvsrSlpSinkStrArenaV3Sound
