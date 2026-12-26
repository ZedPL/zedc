/-
  Wave 63 — Formal Soundness of FTLC A3 Single-Scan O(n) `IrFuncSummary`
  Pass-Gate Bitmask, `AnalysisSnapshot` Cache Invalidation, and
  `@cryptosafe`-Preserving Structural Function Deduplication
  (`verify/lean/FtlcA3PassGateSummaryAndFnDedupSound.lean`).

  SCOPE & ALIGNMENT:
  This file is a standalone, zero-trust Lean 4.36 formalization proving:
    1. Low-ZIR Flat-Arena IR Model (`IrTy`, all 52 `IrOp` opcodes `0..=51`,
       `IrInst`, `IrFunc`) aligned with `zed/backend/x64_full/ir.zed` and
       `zed/selfhost/stage1_driver/ir_opt_pipeline.zed`.
    2. 16-Bit Feature Bitmask Algebra (`FeatureBit`, `FeatureMask := BitVec 16`)
       with exact bit-level soundness and completeness characterizations for
       both disjunctive (`anyOf`: `(mask &&& req) != 0`) and conjunctive
       (`allOf`: `(mask &&& req) == req`) pass gates.
    3. Single-Scan O(n) `IrFuncSummary` Computation (`computeSummary`,
       `scanInsts`, `scanSteps`):
         - Exact bitmask characterization:
           `hasBit (computeSummary f).mask b = true ↔ funcHasFeature f b`
         - Append homomorphism (`scanMask (xs ++ ys) = scanMask xs ||| scanMask ys`)
         - Exact O(n) single-pass step count (`scanSteps f = f.insts.length`)
    4. Pass-Gate Soundness (`gateAllows`, `gatedRun`, `PassRespectsGate`):
         - General theorem: every gated-out pass is an exact identity on
           functions lacking its required IR feature bit(s), below `minBlocks`,
           or marked `@cryptosafe` when `skipCryptoSafe = true`.
         - 8 concrete instantiated Low-ZIR optimization passes (`constDivModSr`,
           `f64MemFusion`, `devirtIndirect`, `phiSimplify`, `selectDeIfConv`,
           `tailCallNorm`, `storeSink`, `bitwiseIdiom`) with constructive
           structural-induction proofs of `PassRespectsGate`.
         - Multi-pass gated pipeline equivalence (`runPipelineGated = runPipelineUngated`).
    5. `AnalysisSnapshot` Cache Invalidation Exactness:
         - 6 cached analyses (`summary`, `cfgPreds`, `domTree`, `liveness`,
           `useCounts`, `secretTaint`) and fine-grained `MutationEffect`.
         - No-op / gated-out zero-invalidation preservation.
         - Soundness of selective invalidation (`invalidateSnapshot_preserves_valid`).
         - Exactness of `getOrCompute` (always agrees with ground-truth
           `computeAnalysis` and preserves `snapshotValid`).
         - No-stale-hit completeness: any ground-truth change forces invalidation.
         - Minimality: pure op-peepholes preserve `cfgPreds` and `domTree`.
         - Multi-pass inductive pipeline cache invariant.
    6. `@cryptosafe`-Preserving Structural Function Deduplication (`fn_dedup`):
         - Equivalence relation `fnStructEq`, `DedupPolicy` (both strict
           `@cryptosafe` skip mode and exact-match `@cryptosafe` mode).
         - Canonical representative selection (`findCanonical`, `buildRemap`):
           bounds, idempotence (`findCanonical (findCanonical i) = findCanonical i`),
           structural equivalence, and `@cryptosafe` preservation.
         - Structural hash-bucket pre-filter soundness
           (`fnStructEq f g = true → fnFingerprint f = fnFingerprint g`) with
           fail-closed full structural verification on bucket hits.
    7. Fuel-Bounded Module Operational Semantics with DOIT Leakage Traces:
         - Simulation theorem proving return-value AND DOIT leakage-trace
           equivalence between original module `m` and `dedupModule pol m`.
         - `@cryptosafe` DOIT non-interference preservation under deduplication.
         - End-to-end FTLC A3 master soundness theorem composing gated
           optimization, `AnalysisSnapshot` caching, and `fn_dedup`.
    8. Concrete Counterexample Refutation Theorems (`¬ ...`) and
       Kernel-Checked Executable Positive Witnesses (`decide` / `rfl`).

  Zero external dependencies (pure Lean 4 `Init` only; self-contained).
  Zero trust assumptions: pure total definitions and constructive kernel
  proofs only (zero proof holes, zero postulates, zero escape hatches, zero warnings).
  Verified under `lean --trust=0 -DwarningAsError=true` and `leanchecker`.
-/

namespace ZedVerify.FtlcA3PassGateSummaryAndFnDedupSound

/-! ============================================================================
    Part 1: Low-ZIR IR Model (`IrTy`, `IrOp`, `IrInst`, `IrFunc`)
    ============================================================================ -/

/-- Bijective Low-ZIR value type tags (`TY` in `zed/backend/x64_full/ir.zed`). -/
inductive IrTy where
  | i64     : IrTy
  | f64     : IrTy
  | wordPtr : IrTy
  deriving DecidableEq, Repr

/-- Complete Low-ZIR SSA opcode set (`0..=51` in `zed/backend/x64_full/ir.zed`). -/
inductive IrOp where
  | constI64         : IrOp  -- 0
  | constF64         : IrOp  -- 1
  | param            : IrOp  -- 2
  | blockParam       : IrOp  -- 3
  | add              : IrOp  -- 4
  | sub              : IrOp  -- 5
  | mul              : IrOp  -- 6
  | div              : IrOp  -- 7
  | mod              : IrOp  -- 8
  | band             : IrOp  -- 9
  | bor              : IrOp  -- 10
  | bxor             : IrOp  -- 11
  | neg              : IrOp  -- 12
  | shl              : IrOp  -- 13
  | sar              : IrOp  -- 14
  | shr              : IrOp  -- 15
  | cmp              : IrOp  -- 16
  | select           : IrOp  -- 17
  | fadd             : IrOp  -- 18
  | fsub             : IrOp  -- 19
  | fmul             : IrOp  -- 20
  | fdiv             : IrOp  -- 21
  | fsqrt            : IrOp  -- 22
  | fcmp             : IrOp  -- 23
  | i2f              : IrOp  -- 24
  | f2i              : IrOp  -- 25
  | fma              : IrOp  -- 26
  | popcnt           : IrOp  -- 27
  | lzcnt            : IrOp  -- 28
  | tzcnt            : IrOp  -- 29
  | loadI64          : IrOp  -- 30
  | storeI64         : IrOp  -- 31
  | rodataAddr       : IrOp  -- 32
  | rodataF64        : IrOp  -- 33
  | rodataLutLoad    : IrOp  -- 34
  | symAddrAbs64     : IrOp  -- 35
  | symAddrPc32      : IrOp  -- 36
  | call             : IrOp  -- 37
  | callIndirect     : IrOp  -- 38
  | callWord         : IrOp  -- 39
  | wordHi           : IrOp  -- 40
  | wipe             : IrOp  -- 41
  | jmp              : IrOp  -- 42
  | brIf             : IrOp  -- 43
  | ret              : IrOp  -- 44
  | retWord          : IrOp  -- 45
  | tailCall         : IrOp  -- 46
  | tailCallIndirect : IrOp  -- 47
  | f64ToBits        : IrOp  -- 48
  | f64FromBits      : IrOp  -- 49
  | loadF64          : IrOp  -- 50
  | storeF64         : IrOp  -- 51
  deriving DecidableEq, Repr

/-- Numeric Low-ZIR opcode tag (`0..=51`). -/
def IrOp.toTag : IrOp → Nat
  | .constI64         => 0
  | .constF64         => 1
  | .param            => 2
  | .blockParam       => 3
  | .add              => 4
  | .sub              => 5
  | .mul              => 6
  | .div              => 7
  | .mod              => 8
  | .band             => 9
  | .bor              => 10
  | .bxor             => 11
  | .neg              => 12
  | .shl              => 13
  | .sar              => 14
  | .shr              => 15
  | .cmp              => 16
  | .select           => 17
  | .fadd             => 18
  | .fsub             => 19
  | .fmul             => 20
  | .fdiv             => 21
  | .fsqrt            => 22
  | .fcmp             => 23
  | .i2f              => 24
  | .f2i              => 25
  | .fma              => 26
  | .popcnt           => 27
  | .lzcnt            => 28
  | .tzcnt            => 29
  | .loadI64          => 30
  | .storeI64         => 31
  | .rodataAddr       => 32
  | .rodataF64        => 33
  | .rodataLutLoad    => 34
  | .symAddrAbs64     => 35
  | .symAddrPc32      => 36
  | .call             => 37
  | .callIndirect     => 38
  | .callWord         => 39
  | .wordHi           => 40
  | .wipe             => 41
  | .jmp              => 42
  | .brIf             => 43
  | .ret              => 44
  | .retWord          => 45
  | .tailCall         => 46
  | .tailCallIndirect => 47
  | .f64ToBits        => 48
  | .f64FromBits      => 49
  | .loadF64          => 50
  | .storeF64         => 51

/-- Numeric Low-ZIR value type tag (`0..=2`). -/
def IrTy.toTag : IrTy → Nat
  | .i64     => 0
  | .f64     => 1
  | .wordPtr => 2

theorem IrOp.toTag_lt_52 (op : IrOp) : op.toTag < 52 := by
  cases op <;> decide

theorem IrOp.toTag_injective {a b : IrOp} (h : a.toTag = b.toTag) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem IrTy.toTag_injective {a b : IrTy} (h : a.toTag = b.toTag) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

/-- Whether an opcode is a basic-block terminator (`jmp..=tailCallIndirect`). -/
def IrOp.isTerm : IrOp → Bool
  | .jmp | .brIf | .ret | .retWord | .tailCall | .tailCallIndirect => true
  | _ => false

/-- Whether an opcode is a floating-point (`f64`) operation. -/
def IrOp.isF64Op : IrOp → Bool
  | .constF64 | .fadd | .fsub | .fmul | .fdiv | .fsqrt | .fcmp
  | .i2f | .f2i | .fma | .rodataF64 | .f64ToBits | .f64FromBits
  | .loadF64 | .storeF64 => true
  | _ => false

/-- Whether an opcode is an integer division or remainder. -/
def IrOp.isDivModOp : IrOp → Bool
  | .div | .mod => true
  | _ => false

/-- Whether an opcode performs a memory load. -/
def IrOp.isMemLoadOp : IrOp → Bool
  | .loadI64 | .loadF64 | .rodataLutLoad => true
  | _ => false

/-- Whether an opcode performs a memory store. -/
def IrOp.isMemStoreOp : IrOp → Bool
  | .storeI64 | .storeF64 => true
  | _ => false

/-- Whether an opcode is a direct call (`call`, `callWord`). -/
def IrOp.isDirectCallOp : IrOp → Bool
  | .call | .callWord => true
  | _ => false

/-- Whether an opcode is an indirect call (`callIndirect`, `tailCallIndirect`). -/
def IrOp.isIndirectCallOp : IrOp → Bool
  | .callIndirect | .tailCallIndirect => true
  | _ => false

/-- Whether an opcode is a tail call (`tailCall`, `tailCallIndirect`). -/
def IrOp.isTailCallOp : IrOp → Bool
  | .tailCall | .tailCallIndirect => true
  | _ => false

/-- Whether an opcode is a bitwise/shift/bit-count instruction. -/
def IrOp.isBitwiseOp : IrOp → Bool
  | .band | .bor | .bxor | .shl | .sar | .shr | .popcnt | .lzcnt | .tzcnt => true
  | _ => false

/-- Whether an opcode references `.rodata`. -/
def IrOp.isRodataOp : IrOp → Bool
  | .rodataAddr | .rodataF64 | .rodataLutLoad => true
  | _ => false

/-- Whether an opcode manipulates 128-bit `Word` values. -/
def IrOp.isWordOp : IrOp → Bool
  | .callWord | .wordHi | .retWord => true
  | _ => false

/-- Whether an opcode carries a direct function symbol index in `a0`. -/
def IrOp.usesFuncSymInA0 : IrOp → Bool
  | .call | .callWord | .tailCall | .symAddrAbs64 | .symAddrPc32 => true
  | _ => false

/-- Single Low-ZIR SSA instruction, aligned with `IrFunc` parallel arrays.
    `blockId` records the owning basic block index for single-scan back-edge detection. -/
structure IrInst where
  op       : IrOp
  ty       : IrTy := .i64
  blockId  : Nat  := 0
  a0       : Nat  := 0
  a1       : Nat  := 0
  a2       : Nat  := 0
  imm      : Int  := 0
  secret   : Bool := false
  callArgs : List Nat := []
  phiDsts  : List Nat := []
  phiSrcs  : List Nat := []
  deriving DecidableEq, Repr

/-- Low-ZIR function aligned with `IrFunc` in `zed/backend/x64_full/ir.zed`. -/
structure IrFunc where
  cryptosafe   : Bool := false
  exported     : Bool := false
  hostFeatures : Nat  := 0
  numBlocks    : Nat  := 1
  paramCount   : Nat  := 0
  blockRanges  : List (Nat × Nat) := [(0, 0)]
  insts        : List IrInst := []
  deriving DecidableEq, Repr

/-! ============================================================================
    Part 2: 16-Bit Feature Bitmask Algebra (`FeatureBit`, `FeatureMask`)
    ============================================================================ -/

/-- 16 orthogonal IR feature bits tracked by FTLC A3 `IrFuncSummary`. -/
inductive FeatureBit where
  | hasF64          : FeatureBit  -- bit 0
  | hasDivMod       : FeatureBit  -- bit 1
  | hasMemLoad      : FeatureBit  -- bit 2
  | hasMemStore     : FeatureBit  -- bit 3
  | hasDirectCall   : FeatureBit  -- bit 4
  | hasIndirectCall : FeatureBit  -- bit 5
  | hasTailCall     : FeatureBit  -- bit 6
  | hasPhi          : FeatureBit  -- bit 7
  | hasBranch       : FeatureBit  -- bit 8
  | hasSelect       : FeatureBit  -- bit 9
  | hasBitwise      : FeatureBit  -- bit 10
  | hasRodata       : FeatureBit  -- bit 11
  | hasWord         : FeatureBit  -- bit 12
  | hasSecret       : FeatureBit  -- bit 13
  | hasMultiBlock   : FeatureBit  -- bit 14
  | hasBackEdge     : FeatureBit  -- bit 15
  deriving DecidableEq, Repr

/-- 16-bit packed pass-gate feature bitmask. -/
abbrev FeatureMask := BitVec 16

/-- Bit position (`0..15`) of each `FeatureBit`. -/
def FeatureBit.idx : FeatureBit → Nat
  | .hasF64          => 0
  | .hasDivMod       => 1
  | .hasMemLoad      => 2
  | .hasMemStore     => 3
  | .hasDirectCall   => 4
  | .hasIndirectCall => 5
  | .hasTailCall     => 6
  | .hasPhi          => 7
  | .hasBranch       => 8
  | .hasSelect       => 9
  | .hasBitwise      => 10
  | .hasRodata       => 11
  | .hasWord         => 12
  | .hasSecret       => 13
  | .hasMultiBlock   => 14
  | .hasBackEdge     => 15

/-- Inverse decoding from bit index `< 16` to `FeatureBit`. -/
def FeatureBit.ofIdx : Nat → Option FeatureBit
  | 0  => some .hasF64
  | 1  => some .hasDivMod
  | 2  => some .hasMemLoad
  | 3  => some .hasMemStore
  | 4  => some .hasDirectCall
  | 5  => some .hasIndirectCall
  | 6  => some .hasTailCall
  | 7  => some .hasPhi
  | 8  => some .hasBranch
  | 9  => some .hasSelect
  | 10 => some .hasBitwise
  | 11 => some .hasRodata
  | 12 => some .hasWord
  | 13 => some .hasSecret
  | 14 => some .hasMultiBlock
  | 15 => some .hasBackEdge
  | _  => none

/-- All 16 feature bits in canonical order. -/
def allFeatureBits : List FeatureBit :=
  [ .hasF64, .hasDivMod, .hasMemLoad, .hasMemStore
  , .hasDirectCall, .hasIndirectCall, .hasTailCall, .hasPhi
  , .hasBranch, .hasSelect, .hasBitwise, .hasRodata
  , .hasWord, .hasSecret, .hasMultiBlock, .hasBackEdge ]

theorem FeatureBit.idx_lt_16 (b : FeatureBit) : b.idx < 16 := by
  cases b <;> decide

theorem FeatureBit.idx_injective {a b : FeatureBit} (h : a.idx = b.idx) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem FeatureBit.ofIdx_idx (b : FeatureBit) : FeatureBit.ofIdx b.idx = some b := by
  cases b <;> rfl

theorem FeatureBit.ofIdx_some_of_lt {i : Nat} (hi : i < 16) :
    ∃ b : FeatureBit, b.idx = i := by
  match i with
  | 0  => exact ⟨.hasF64, rfl⟩
  | 1  => exact ⟨.hasDivMod, rfl⟩
  | 2  => exact ⟨.hasMemLoad, rfl⟩
  | 3  => exact ⟨.hasMemStore, rfl⟩
  | 4  => exact ⟨.hasDirectCall, rfl⟩
  | 5  => exact ⟨.hasIndirectCall, rfl⟩
  | 6  => exact ⟨.hasTailCall, rfl⟩
  | 7  => exact ⟨.hasPhi, rfl⟩
  | 8  => exact ⟨.hasBranch, rfl⟩
  | 9  => exact ⟨.hasSelect, rfl⟩
  | 10 => exact ⟨.hasBitwise, rfl⟩
  | 11 => exact ⟨.hasRodata, rfl⟩
  | 12 => exact ⟨.hasWord, rfl⟩
  | 13 => exact ⟨.hasSecret, rfl⟩
  | 14 => exact ⟨.hasMultiBlock, rfl⟩
  | 15 => exact ⟨.hasBackEdge, rfl⟩
  | n + 16 => omega

/-- Singleton bitmask with only bit `b` set (`1 <<< b.idx`). -/
def bitOf (b : FeatureBit) : FeatureMask :=
  1#16 <<< b.idx

/-- Empty bitmask (`0`). -/
def emptyMask : FeatureMask := 0#16

/-- Tests whether bit `b` is set in `m`. -/
def hasBit (m : FeatureMask) (b : FeatureBit) : Bool :=
  m.getLsbD b.idx

/-- Conditional bitmask insertion: adds `bitOf b` when `cond = true`. -/
def addBitIf (cond : Bool) (b : FeatureBit) (m : FeatureMask) : FeatureMask :=
  if cond then m ||| bitOf b else m

theorem hasBit_zero (b : FeatureBit) : hasBit (0#16) b = false := by
  unfold hasBit; cases b <;> rfl

theorem hasBit_empty (b : FeatureBit) : hasBit emptyMask b = false := by
  unfold hasBit emptyMask
  cases b <;> rfl

theorem hasBit_bitOf_self (b : FeatureBit) : hasBit (bitOf b) b = true := by
  unfold hasBit bitOf
  cases b <;> rfl

theorem hasBit_bitOf_ne {a b : FeatureBit} (h : a ≠ b) : hasBit (bitOf a) b = false := by
  unfold hasBit bitOf
  cases a <;> cases b <;> first | exact absurd rfl h | rfl

theorem hasBit_bitOf (a b : FeatureBit) : hasBit (bitOf a) b = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp [hasBit_bitOf_self]
  · simp [hasBit_bitOf_ne h, h]

theorem hasBit_or (m1 m2 : FeatureMask) (b : FeatureBit) :
    hasBit (m1 ||| m2) b = (hasBit m1 b || hasBit m2 b) := by
  unfold hasBit
  exact BitVec.getLsbD_or

theorem hasBit_and (m1 m2 : FeatureMask) (b : FeatureBit) :
    hasBit (m1 &&& m2) b = (hasBit m1 b && hasBit m2 b) := by
  unfold hasBit
  exact BitVec.getLsbD_and

theorem hasBit_addBitIf (c : Bool) (a b : FeatureBit) (m : FeatureMask) :
    hasBit (addBitIf c a m) b = (hasBit m b || (c && decide (a = b))) := by
  unfold addBitIf
  cases c
  · simp
  · simp [hasBit_or, hasBit_bitOf]

theorem mask_eq_iff_hasBit (m1 m2 : FeatureMask) :
    m1 = m2 ↔ ∀ b : FeatureBit, hasBit m1 b = hasBit m2 b := by
  constructor
  · intro h b; rw [h]
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    obtain ⟨b, rfl⟩ := FeatureBit.ofIdx_some_of_lt hi
    exact h b

/-- Disjunctive bitmask check (`anyOf`): `(m &&& req) != 0` iff some required
    feature bit is present in `m`. -/
theorem mask_and_ne_zero_iff (m req : FeatureMask) :
    ((m &&& req) != 0#16) = true ↔ ∃ b : FeatureBit, hasBit req b = true ∧ hasBit m b = true := by
  constructor
  · intro h
    have hne : m &&& req ≠ 0#16 := by simpa using h
    have hfind : ∃ b ∈ allFeatureBits, (hasBit req b && hasBit m b) = true := by
      apply Decidable.byContradiction
      intro hall
      apply hne
      rw [mask_eq_iff_hasBit]
      intro b
      rw [hasBit_and, hasBit_zero]
      have hmem : b ∈ allFeatureBits := by cases b <;> decide
      cases hm : hasBit m b <;> cases hr : hasBit req b
      · rfl
      · rfl
      · rfl
      · exfalso; exact hall ⟨b, hmem, by simp [hr, hm]⟩
    rcases hfind with ⟨b, _, hbm⟩
    exact ⟨b, Bool.and_eq_true_iff.mp hbm⟩
  · rintro ⟨b, hr, hm⟩
    have hne : m &&& req ≠ 0#16 := by
      intro heq
      have hb := congrArg (fun x => hasBit x b) heq
      rw [hasBit_and, hasBit_zero, hm, hr] at hb
      contradiction
    simpa using hne

/-- Negated disjunctive check: `(m &&& req) != 0` is `false` iff NO required
    feature bit is present in `m`. -/
theorem mask_and_eq_zero_iff (m req : FeatureMask) :
    ((m &&& req) != 0#16) = false ↔ ∀ b : FeatureBit, hasBit req b = true → hasBit m b = false := by
  constructor
  · intro h b hr
    cases hm : hasBit m b
    · rfl
    · exfalso
      have ht : ((m &&& req) != 0#16) = true := (mask_and_ne_zero_iff m req).mpr ⟨b, hr, hm⟩
      rw [h] at ht; contradiction
  · intro h
    cases hchk : ((m &&& req) != 0#16)
    · rfl
    · exfalso
      obtain ⟨b, hr, hm⟩ := (mask_and_ne_zero_iff m req).mp hchk
      have hf := h b hr
      rw [hf] at hm; contradiction

/-- Conjunctive bitmask check (`allOf`): `(m &&& req) == req` iff EVERY required
    feature bit is present in `m`. -/
theorem mask_and_eq_req_iff (m req : FeatureMask) :
    ((m &&& req) == req) = true ↔ ∀ b : FeatureBit, hasBit req b = true → hasBit m b = true := by
  constructor
  · intro h b hr
    have heq : m &&& req = req := by simpa using h
    have hb := congrArg (fun x => hasBit x b) heq
    rw [hasBit_and, hr] at hb
    simpa using hb
  · intro h
    have heq : m &&& req = req := by
      rw [mask_eq_iff_hasBit]
      intro b
      rw [hasBit_and]
      cases hr : hasBit req b
      · simp
      · simp [h b hr]
    simpa using heq

/-- Negated conjunctive check: `(m &&& req) == req` is `false` iff SOME required
    feature bit is absent from `m`. -/
theorem mask_and_ne_req_iff (m req : FeatureMask) :
    ((m &&& req) == req) = false ↔ ∃ b : FeatureBit, hasBit req b = true ∧ hasBit m b = false := by
  constructor
  · intro h
    have hfind : ∃ b ∈ allFeatureBits, (hasBit req b && !hasBit m b) = true := by
      apply Decidable.byContradiction
      intro hno
      have hall : ∀ b : FeatureBit, hasBit req b = true → hasBit m b = true := by
        intro b hr
        have hmem : b ∈ allFeatureBits := by cases b <;> decide
        cases hm : hasBit m b
        · exfalso; exact hno ⟨b, hmem, by simp [hr, hm]⟩
        · rfl
      have ht : ((m &&& req) == req) = true := (mask_and_eq_req_iff m req).mpr hall
      rw [h] at ht; contradiction
    rcases hfind with ⟨b, _, hbm⟩
    have ⟨hr, hnm⟩ := Bool.and_eq_true_iff.mp hbm
    exact ⟨b, hr, by simpa using hnm⟩
  · rintro ⟨b, hr, hm⟩
    cases hchk : ((m &&& req) == req)
    · rfl
    · exfalso
      have ht := (mask_and_eq_req_iff m req).mp hchk b hr
      rw [hm] at ht; contradiction

/-! ============================================================================
    Part 3: Single-Scan O(n) `IrFuncSummary` & Exact Bitmask Soundness
    ============================================================================ -/

/-- Instruction-level feature predicate for each `FeatureBit`. -/
def instHasFeature (inst : IrInst) : FeatureBit → Bool
  | .hasF64          => inst.op.isF64Op || (inst.ty == .f64)
  | .hasDivMod       => inst.op.isDivModOp
  | .hasMemLoad      => inst.op.isMemLoadOp
  | .hasMemStore     => inst.op.isMemStoreOp
  | .hasDirectCall   => inst.op.isDirectCallOp
  | .hasIndirectCall => inst.op.isIndirectCallOp
  | .hasTailCall     => inst.op.isTailCallOp
  | .hasPhi          => (inst.op == .blockParam) || (inst.op == .jmp && !inst.phiDsts.isEmpty)
  | .hasBranch       => inst.op == .brIf
  | .hasSelect       => inst.op == .select
  | .hasBitwise      => inst.op.isBitwiseOp
  | .hasRodata       => inst.op.isRodataOp
  | .hasWord         => inst.op.isWordOp || (inst.ty == .wordPtr)
  | .hasSecret       => inst.secret || (inst.op == .wipe)
  | .hasMultiBlock   => (inst.op == .jmp && inst.a0 != 0)
                        || (inst.op == .brIf && (inst.a1 != 0 || inst.a2 != 0))
  | .hasBackEdge     => (inst.op == .jmp && decide (inst.a0 ≤ inst.blockId))
                        || (inst.op == .brIf && (decide (inst.a1 ≤ inst.blockId)
                                                 || decide (inst.a2 ≤ inst.blockId)))

/-- Function-level ground-truth semantic feature predicate. -/
def funcHasFeature (f : IrFunc) (b : FeatureBit) : Prop :=
  match b with
  | .hasMultiBlock => f.numBlocks > 1 ∨ ∃ inst ∈ f.insts, instHasFeature inst .hasMultiBlock = true
  | _              => ∃ inst ∈ f.insts, instHasFeature inst b = true

/-- Packed 16-bit feature mask emitted for a single instruction in O(1) time. -/
def instFeatureMask (inst : IrInst) : FeatureMask :=
  emptyMask
    |> addBitIf (instHasFeature inst .hasF64) .hasF64
    |> addBitIf (instHasFeature inst .hasDivMod) .hasDivMod
    |> addBitIf (instHasFeature inst .hasMemLoad) .hasMemLoad
    |> addBitIf (instHasFeature inst .hasMemStore) .hasMemStore
    |> addBitIf (instHasFeature inst .hasDirectCall) .hasDirectCall
    |> addBitIf (instHasFeature inst .hasIndirectCall) .hasIndirectCall
    |> addBitIf (instHasFeature inst .hasTailCall) .hasTailCall
    |> addBitIf (instHasFeature inst .hasPhi) .hasPhi
    |> addBitIf (instHasFeature inst .hasBranch) .hasBranch
    |> addBitIf (instHasFeature inst .hasSelect) .hasSelect
    |> addBitIf (instHasFeature inst .hasBitwise) .hasBitwise
    |> addBitIf (instHasFeature inst .hasRodata) .hasRodata
    |> addBitIf (instHasFeature inst .hasWord) .hasWord
    |> addBitIf (instHasFeature inst .hasSecret) .hasSecret
    |> addBitIf (instHasFeature inst .hasMultiBlock) .hasMultiBlock
    |> addBitIf (instHasFeature inst .hasBackEdge) .hasBackEdge

theorem hasBit_instFeatureMask (inst : IrInst) (b : FeatureBit) :
    hasBit (instFeatureMask inst) b = instHasFeature inst b := by
  unfold instFeatureMask
  cases b <;> simp [hasBit_addBitIf, hasBit_empty]

/-- FTLC A3 single-scan O(n) function summary. -/
structure IrFuncSummary where
  mask         : FeatureMask
  opCount      : Nat
  blockCount   : Nat
  callCount    : Nat
  isCryptoSafe : Bool
  deriving DecidableEq, Repr

/-- Single-scan accumulator state for O(n) summary computation. -/
structure ScanAcc where
  mask      : FeatureMask
  opCount   : Nat
  callCount : Nat
  steps     : Nat
  deriving DecidableEq, Repr

/-- Single-instruction step of the O(n) scanner. -/
def scanStep (acc : ScanAcc) (inst : IrInst) : ScanAcc :=
  { mask      := acc.mask ||| instFeatureMask inst
  , opCount   := acc.opCount + 1
  , callCount := acc.callCount + (if inst.op.isDirectCallOp || inst.op.isIndirectCallOp || inst.op.isTailCallOp then 1 else 0)
  , steps     := acc.steps + 1 }

/-- Single left-fold over `insts` visiting each instruction exactly once. -/
def scanInsts (init : ScanAcc) (insts : List IrInst) : ScanAcc :=
  insts.foldl scanStep init

/-- Initial scanner accumulator before scanning `f.insts`. -/
def initScanAcc (f : IrFunc) : ScanAcc :=
  { mask      := addBitIf (decide (f.numBlocks > 1)) .hasMultiBlock emptyMask
  , opCount   := 0
  , callCount := 0
  , steps     := 0 }

/-- Computes the FTLC A3 `IrFuncSummary` in a single O(n) scan of `f.insts`. -/
def computeSummary (f : IrFunc) : IrFuncSummary :=
  let res := scanInsts (initScanAcc f) f.insts
  { mask         := res.mask
  , opCount      := res.opCount
  , blockCount   := f.numBlocks
  , callCount    := res.callCount
  , isCryptoSafe := f.cryptosafe }

/-- Total scanner instruction visits for `computeSummary f`. -/
def scanStepCount (f : IrFunc) : Nat :=
  (scanInsts (initScanAcc f) f.insts).steps

/-- Pure list mask fold helper (for algebraic homomorphism laws). -/
def foldMask (init : FeatureMask) (insts : List IrInst) : FeatureMask :=
  insts.foldl (fun m inst => m ||| instFeatureMask inst) init

theorem scanInsts_mask_eq_foldMask (init : ScanAcc) (insts : List IrInst) :
    (scanInsts init insts).mask = foldMask init.mask insts := by
  induction insts generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [scanInsts, foldMask, List.foldl_cons, scanStep]
    exact ih _

theorem scanInsts_opCount (init : ScanAcc) (insts : List IrInst) :
    (scanInsts init insts).opCount = init.opCount + insts.length := by
  induction insts generalizing init with
  | nil => simp [scanInsts]
  | cons x xs ih =>
    have hstep : scanInsts init (x :: xs) = scanInsts (scanStep init x) xs := rfl
    rw [hstep, ih, List.length_cons]
    simp only [scanStep]
    omega

theorem scanInsts_steps (init : ScanAcc) (insts : List IrInst) :
    (scanInsts init insts).steps = init.steps + insts.length := by
  induction insts generalizing init with
  | nil => simp [scanInsts]
  | cons x xs ih =>
    have hstep : scanInsts init (x :: xs) = scanInsts (scanStep init x) xs := rfl
    rw [hstep, ih, List.length_cons]
    simp only [scanStep]
    omega

/-- Exact O(n) single-scan complexity theorem: `computeSummary f` visits each
    instruction in `f.insts` exactly once. -/
theorem scanStepCount_eq_length (f : IrFunc) : scanStepCount f = f.insts.length := by
  unfold scanStepCount
  rw [scanInsts_steps]
  simp [initScanAcc]

theorem computeSummary_opCount (f : IrFunc) : (computeSummary f).opCount = f.insts.length := by
  change (scanInsts (initScanAcc f) f.insts).opCount = f.insts.length
  rw [scanInsts_opCount]
  simp [initScanAcc]

theorem foldMask_or_left (m1 m2 : FeatureMask) (insts : List IrInst) :
    foldMask (m1 ||| m2) insts = m1 ||| foldMask m2 insts := by
  induction insts generalizing m1 m2 with
  | nil => rfl
  | cons x xs ih =>
    simp only [foldMask, List.foldl_cons]
    rw [BitVec.or_assoc]
    exact ih m1 (m2 ||| instFeatureMask x)

theorem foldMask_append (init : FeatureMask) (xs ys : List IrInst) :
    foldMask init (xs ++ ys) = foldMask init xs ||| foldMask emptyMask ys := by
  induction xs generalizing init with
  | nil =>
    change foldMask init ys = init ||| foldMask emptyMask ys
    have h := foldMask_or_left init emptyMask ys
    simpa [emptyMask] using h
  | cons x xs ih =>
    have h1 : foldMask init ((x :: xs) ++ ys) = foldMask (init ||| instFeatureMask x) (xs ++ ys) := rfl
    have h2 : foldMask init (x :: xs) = foldMask (init ||| instFeatureMask x) xs := rfl
    rw [h1, h2]
    exact ih (init ||| instFeatureMask x)

theorem hasBit_foldMask_iff (init : FeatureMask) (insts : List IrInst) (b : FeatureBit) :
    hasBit (foldMask init insts) b = true ↔
      hasBit init b = true ∨ ∃ inst ∈ insts, instHasFeature inst b = true := by
  induction insts generalizing init with
  | nil =>
    simp [foldMask]
  | cons x xs ih =>
    have hstep : foldMask init (x :: xs) = foldMask (init ||| instFeatureMask x) xs := rfl
    rw [hstep, ih (init ||| instFeatureMask x), hasBit_or, Bool.or_eq_true, hasBit_instFeatureMask]
    constructor
    · rintro ((hinit | hx) | ⟨y, hy, hfy⟩)
      · exact Or.inl hinit
      · exact Or.inr ⟨x, List.mem_cons_self, hx⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem x hy, hfy⟩
    · rintro (hinit | ⟨y, hy, hfy⟩)
      · exact Or.inl (Or.inl hinit)
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact Or.inl (Or.inr hfy)
        · exact Or.inr ⟨y, hy', hfy⟩

/-- **Master Single-Scan Bitmask Soundness & Completeness Theorem**:
    For every Low-ZIR function `f` and every feature bit `b : FeatureBit`,
    `computeSummary f` sets bit `b` if and only if `f` actually exhibits feature `b`. -/
theorem computeSummary_hasBit_iff (f : IrFunc) (b : FeatureBit) :
    hasBit (computeSummary f).mask b = true ↔ funcHasFeature f b := by
  change hasBit (scanInsts (initScanAcc f) f.insts).mask b = true ↔ funcHasFeature f b
  rw [scanInsts_mask_eq_foldMask, hasBit_foldMask_iff]
  unfold initScanAcc
  rw [hasBit_addBitIf, hasBit_empty]
  cases b <;> simp [funcHasFeature]

/-- Contrapositive: if bit `b` is `false` in `computeSummary f`, then `f` lacks feature `b`. -/
theorem not_funcHasFeature_of_hasBit_false (f : IrFunc) (b : FeatureBit)
    (h : hasBit (computeSummary f).mask b = false) : ¬ funcHasFeature f b := by
  intro hf
  have ht := (computeSummary_hasBit_iff f b).mpr hf
  rw [h] at ht
  contradiction

/-- Contrapositive: if `f` lacks feature `b`, then bit `b` is `false` in `computeSummary f`. -/
theorem hasBit_false_of_not_funcHasFeature (f : IrFunc) (b : FeatureBit)
    (h : ¬ funcHasFeature f b) : hasBit (computeSummary f).mask b = false := by
  cases hb : hasBit (computeSummary f).mask b
  · rfl
  · exfalso; exact h ((computeSummary_hasBit_iff f b).mp hb)

/-- Exact call-count characterization for `computeSummary`. -/
def countCalls (insts : List IrInst) : Nat :=
  insts.foldl (fun n i => n + (if i.op.isDirectCallOp || i.op.isIndirectCallOp || i.op.isTailCallOp then 1 else 0)) 0

theorem scanInsts_callCount (init : ScanAcc) (insts : List IrInst) :
    (scanInsts init insts).callCount =
      init.callCount + countCalls insts := by
  have hgen : ∀ (k : Nat) (acc : ScanAcc) (xs : List IrInst),
      acc.callCount = k →
      (scanInsts acc xs).callCount =
        xs.foldl (fun n i => n + (if i.op.isDirectCallOp || i.op.isIndirectCallOp || i.op.isTailCallOp then 1 else 0)) k := by
    intro k acc xs hEq
    induction xs generalizing k acc with
    | nil => simpa [scanInsts] using hEq
    | cons x xs ih =>
      simp only [scanInsts, List.foldl_cons, scanStep]
      exact ih _ _ (by rw [hEq])
  have hadd : ∀ (k : Nat) (xs : List IrInst),
      xs.foldl (fun n i => n + (if i.op.isDirectCallOp || i.op.isIndirectCallOp || i.op.isTailCallOp then 1 else 0)) k =
      k + xs.foldl (fun n i => n + (if i.op.isDirectCallOp || i.op.isIndirectCallOp || i.op.isTailCallOp then 1 else 0)) 0 := by
    intro k xs
    induction xs generalizing k with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih, ih (if x.op.isDirectCallOp || x.op.isIndirectCallOp || x.op.isTailCallOp then 1 else 0)]
      omega
  rw [hgen init.callCount init insts rfl, hadd, countCalls]

theorem computeSummary_callCount (f : IrFunc) :
    (computeSummary f).callCount = countCalls f.insts := by
  change (scanInsts (initScanAcc f) f.insts).callCount = countCalls f.insts
  rw [scanInsts_callCount]
  simp [initScanAcc]

/-! ============================================================================
    Part 4: Pass-Gate Soundness & Concrete Instantiated Low-ZIR Passes
    ============================================================================ -/

/-- Whether a pass requires ANY bit in `reqMask` (`anyOf`) or ALL bits (`allOf`). -/
inductive GateMode where
  | anyOf : GateMode
  | allOf : GateMode
  deriving DecidableEq, Repr

/-- Declarative pass-gate specification for an FTLC A3 optimization pass. -/
structure PassGate where
  reqMask        : FeatureMask
  mode           : GateMode := .anyOf
  minBlocks      : Nat      := 0
  skipCryptoSafe : Bool     := true
  deriving DecidableEq, Repr

/-- Evaluates whether `gate` permits a pass to run on a function with summary `s`. -/
def gateAllows (gate : PassGate) (s : IrFuncSummary) : Bool :=
  if gate.skipCryptoSafe && s.isCryptoSafe then
    false
  else if s.blockCount < gate.minBlocks then
    false
  else
    match gate.mode with
    | .anyOf => (s.mask &&& gate.reqMask) != 0#16
    | .allOf => (s.mask &&& gate.reqMask) == gate.reqMask

/-- An optimization pass paired with its declarative FTLC A3 `PassGate`. -/
structure OptPass where
  name : String
  gate : PassGate
  run  : IrFunc → IrFunc

/-- Gated pass execution: skips `p.run` (exact identity) whenever `gateAllows` is `false`. -/
def gatedRun (p : OptPass) (s : IrFuncSummary) (f : IrFunc) : IrFunc :=
  if gateAllows p.gate s then p.run f else f

/-- Semantic contract guaranteeing that pass `p` is an exact identity whenever
    its declarative `PassGate` does not match `f`. -/
structure PassRespectsGate (p : OptPass) : Prop where
  respectsCryptoSafe :
    p.gate.skipCryptoSafe = true → ∀ f : IrFunc, f.cryptosafe = true → p.run f = f
  respectsMinBlocks :
    ∀ f : IrFunc, f.numBlocks < p.gate.minBlocks → p.run f = f
  respectsAnyOf :
    p.gate.mode = .anyOf →
    ∀ f : IrFunc, (∀ b : FeatureBit, hasBit p.gate.reqMask b = true → ¬ funcHasFeature f b) →
      p.run f = f
  respectsAllOf :
    p.gate.mode = .allOf →
    ∀ f : IrFunc, (∃ b : FeatureBit, hasBit p.gate.reqMask b = true ∧ ¬ funcHasFeature f b) →
      p.run f = f

/-- **Theorem (Gated-Out Identity)**: Whenever `gateAllows p.gate (computeSummary f) = false`
    and `PassRespectsGate p`, the ungated pass `p.run f` is an exact identity (`p.run f = f`). -/
theorem pass_identity_when_gated_out (p : OptPass) (hResp : PassRespectsGate p)
    (f : IrFunc) (hSkip : gateAllows p.gate (computeSummary f) = false) :
    p.run f = f := by
  unfold gateAllows at hSkip
  by_cases hcs : (p.gate.skipCryptoSafe && (computeSummary f).isCryptoSafe) = true
  · have ⟨hskipCs, hfCs⟩ := Bool.and_eq_true_iff.mp hcs
    exact hResp.respectsCryptoSafe hskipCs f hfCs
  · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hSkip
    by_cases hmb : (computeSummary f).blockCount < p.gate.minBlocks
    · exact hResp.respectsMinBlocks f hmb
    · simp only [hmb, ↓reduceIte] at hSkip
      cases hmode : p.gate.mode
      · rw [hmode] at hSkip
        have hallFalse := (mask_and_eq_zero_iff (computeSummary f).mask p.gate.reqMask).mp hSkip
        apply hResp.respectsAnyOf hmode f
        intro b hr
        exact not_funcHasFeature_of_hasBit_false f b (hallFalse b hr)
      · rw [hmode] at hSkip
        obtain ⟨b, hr, hfalse⟩ := (mask_and_ne_req_iff (computeSummary f).mask p.gate.reqMask).mp hSkip
        apply hResp.respectsAllOf hmode f
        exact ⟨b, hr, not_funcHasFeature_of_hasBit_false f b hfalse⟩

/-- **Master Pass-Gate Bitmask Soundness Theorem**:
    On any function `f` with fresh single-scan summary `s = computeSummary f`,
    gated execution `gatedRun p s f` is bit-for-bit identical to ungated `p.run f`. -/
theorem gatedRun_eq_run (p : OptPass) (hResp : PassRespectsGate p) (f : IrFunc) :
    gatedRun p (computeSummary f) f = p.run f := by
  unfold gatedRun
  cases hgate : gateAllows p.gate (computeSummary f)
  · simp [pass_identity_when_gated_out p hResp f hgate]
  · simp

/-- Runs a pipeline of passes with live FTLC A3 pass-gate summaries. -/
def runPipelineGated (passes : List OptPass) (f : IrFunc) : IrFunc :=
  passes.foldl (fun cur p => gatedRun p (computeSummary cur) cur) f

/-- Runs the same pipeline unconditionally without pass-gating. -/
def runPipelineUngated (passes : List OptPass) (f : IrFunc) : IrFunc :=
  passes.foldl (fun cur p => p.run cur) f

/-- **Master Pipeline Bitmask Soundness Theorem**:
    For any sequence of passes satisfying `PassRespectsGate`, the gated pipeline
    produces the exact same `IrFunc` as the ungated pipeline. -/
theorem runPipelineGated_eq_ungated (passes : List OptPass)
    (hAll : ∀ p ∈ passes, PassRespectsGate p) (f : IrFunc) :
    runPipelineGated passes f = runPipelineUngated passes f := by
  induction passes generalizing f with
  | nil => rfl
  | cons p ps ih =>
    simp only [runPipelineGated, runPipelineUngated, List.foldl_cons]
    have hp : PassRespectsGate p := hAll p List.mem_cons_self
    rw [gatedRun_eq_run p hp f]
    exact ih (fun q hq => hAll q (List.mem_cons_of_mem p hq)) (p.run f)

/-! ### Concrete Instantiated Low-ZIR Passes & Constructive `PassRespectsGate` Proofs -/

/-- Helper lemma: `List.map` is the identity when `g x = x` for every `x ∈ xs`. -/
theorem list_map_id_of_mem {α : Type} (g : α → α) (xs : List α)
    (h : ∀ x ∈ xs, g x = x) : xs.map g = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, h x List.mem_cons_self,
               ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

/-- Helper to build an instruction-mapping pass that skips `@cryptosafe` functions. -/
def mkInstMapPass (skipCs : Bool) (minBlks : Nat) (rwInst : IrInst → IrInst) (f : IrFunc) : IrFunc :=
  if skipCs && f.cryptosafe then f
  else if f.numBlocks < minBlks then f
  else { f with insts := f.insts.map rwInst }

theorem mkInstMapPass_eq_self_of_forall (skipCs : Bool) (minBlks : Nat)
    (rwInst : IrInst → IrInst) (f : IrFunc)
    (h : ∀ inst ∈ f.insts, rwInst inst = inst) :
    mkInstMapPass skipCs minBlks rwInst f = f := by
  unfold mkInstMapPass
  split
  · rfl
  · split
    · rfl
    · rw [list_map_id_of_mem rwInst f.insts h]

/-- Pass 1: Constant Div/Mod Strength Reduction (`ir_opt_const_divmod_sr`).
    Requires `hasDivMod`; replaces power-of-2 constant `div` by `sar` and `mod` by `band`. -/
def rwConstDivModSr (inst : IrInst) : IrInst :=
  match inst.op with
  | .div => if inst.imm == 2 then { inst with op := .sar, imm := 1 } else inst
  | .mod => if inst.imm == 2 then { inst with op := .band, imm := 1 } else inst
  | _    => inst

def constDivModSrPass : OptPass :=
  { name := "const_divmod_sr"
  , gate := { reqMask := bitOf .hasDivMod, mode := .anyOf, minBlocks := 0, skipCryptoSafe := true }
  , run  := mkInstMapPass true 0 rwConstDivModSr }

theorem constDivModSrPass_respects_gate : PassRespectsGate constDivModSrPass where
  respectsCryptoSafe _ f hcs := by simp [constDivModSrPass, mkInstMapPass, hcs]
  respectsMinBlocks f hmb := by simp [constDivModSrPass] at hmb
  respectsAnyOf _ f hno := by
    apply mkInstMapPass_eq_self_of_forall
    intro inst hmem
    have hnd := hno .hasDivMod (by simp [constDivModSrPass, hasBit_bitOf_self])
    cases hop : inst.op <;> simp [rwConstDivModSr, hop]
    · exfalso; exact hnd ⟨inst, hmem, by simp [instHasFeature, IrOp.isDivModOp, hop]⟩
    · exfalso; exact hnd ⟨inst, hmem, by simp [instHasFeature, IrOp.isDivModOp, hop]⟩
  respectsAllOf h := by simp [constDivModSrPass] at h

/-- Pass 2: `f64` Memory / FMA Fusion (`ir_opt_f64_mem`).
    Requires `hasF64` (anyOf); canonicalizes `fsub x 0` or `fmul` annotations. -/
def rwF64MemFusion (inst : IrInst) : IrInst :=
  match inst.op with
  | .fadd => if inst.imm == 0 && inst.a0 == inst.a1 then { inst with op := .fmul, imm := 2 } else inst
  | .fsub => if inst.a0 == inst.a1 then { inst with op := .constF64, imm := 0 } else inst
  | _     => inst

def f64MemFusionPass : OptPass :=
  { name := "f64_mem_fusion"
  , gate := { reqMask := bitOf .hasF64, mode := .anyOf, minBlocks := 0, skipCryptoSafe := true }
  , run  := mkInstMapPass true 0 rwF64MemFusion }

theorem f64MemFusionPass_respects_gate : PassRespectsGate f64MemFusionPass where
  respectsCryptoSafe _ f hcs := by simp [f64MemFusionPass, mkInstMapPass, hcs]
  respectsMinBlocks f hmb := by simp [f64MemFusionPass] at hmb
  respectsAnyOf _ f hno := by
    apply mkInstMapPass_eq_self_of_forall
    intro inst hmem
    have hnf := hno .hasF64 (by simp [f64MemFusionPass, hasBit_bitOf_self])
    cases hop : inst.op <;> simp [rwF64MemFusion, hop]
    · exfalso; exact hnf ⟨inst, hmem, by simp [instHasFeature, IrOp.isF64Op, hop]⟩
    · exfalso; exact hnf ⟨inst, hmem, by simp [instHasFeature, IrOp.isF64Op, hop]⟩
  respectsAllOf h := by simp [f64MemFusionPass] at h

/-- Pass 3: Indirect Call Devirtualization (`ir_opt_devirt`).
    Requires `hasIndirectCall`; rewrites known-target `callIndirect` (imm > 0) to direct `call`. -/
def rwDevirtIndirect (inst : IrInst) : IrInst :=
  match inst.op with
  | .callIndirect     => if inst.imm > 0 then { inst with op := .call, a0 := inst.imm.toNat, imm := 0 } else inst
  | .tailCallIndirect => if inst.imm > 0 then { inst with op := .tailCall, a0 := inst.imm.toNat, imm := 0 } else inst
  | _                 => inst

def devirtIndirectPass : OptPass :=
  { name := "devirt_indirect"
  , gate := { reqMask := bitOf .hasIndirectCall, mode := .anyOf, minBlocks := 0, skipCryptoSafe := true }
  , run  := mkInstMapPass true 0 rwDevirtIndirect }

theorem devirtIndirectPass_respects_gate : PassRespectsGate devirtIndirectPass where
  respectsCryptoSafe _ f hcs := by simp [devirtIndirectPass, mkInstMapPass, hcs]
  respectsMinBlocks f hmb := by simp [devirtIndirectPass] at hmb
  respectsAnyOf _ f hno := by
    apply mkInstMapPass_eq_self_of_forall
    intro inst hmem
    have hni := hno .hasIndirectCall (by simp [devirtIndirectPass, hasBit_bitOf_self])
    cases hop : inst.op <;> simp [rwDevirtIndirect, hop]
    · exfalso; exact hni ⟨inst, hmem, by simp [instHasFeature, IrOp.isIndirectCallOp, hop]⟩
    · exfalso; exact hni ⟨inst, hmem, by simp [instHasFeature, IrOp.isIndirectCallOp, hop]⟩
  respectsAllOf h := by simp [devirtIndirectPass] at h

/-- Pass 4: SSA Block-Param / Phi Simplification (`ir_opt_phi_simplify`).
    Requires `hasPhi`; simplifies trivial single-source `blockParam`. -/
def rwPhiSimplify (inst : IrInst) : IrInst :=
  if inst.op == .blockParam && inst.a0 == inst.a1 && inst.imm == 1 then
    { inst with op := .add, a1 := 0, imm := 0 }
  else inst

def phiSimplifyPass : OptPass :=
  { name := "phi_simplify"
  , gate := { reqMask := bitOf .hasPhi, mode := .anyOf, minBlocks := 0, skipCryptoSafe := true }
  , run  := mkInstMapPass true 0 rwPhiSimplify }

theorem phiSimplifyPass_respects_gate : PassRespectsGate phiSimplifyPass where
  respectsCryptoSafe _ f hcs := by simp [phiSimplifyPass, mkInstMapPass, hcs]
  respectsMinBlocks f hmb := by simp [phiSimplifyPass] at hmb
  respectsAnyOf _ f hno := by
    apply mkInstMapPass_eq_self_of_forall
    intro inst hmem
    have hnp := hno .hasPhi (by simp [phiSimplifyPass, hasBit_bitOf_self])
    unfold rwPhiSimplify
    split
    · next hc =>
      have hop : inst.op = .blockParam := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact hc.1.1
      exfalso; exact hnp ⟨inst, hmem, by simp [instHasFeature, hop]⟩
    · rfl
  respectsAllOf h := by simp [phiSimplifyPass] at h

/-- Pass 5: Select Simplification / De-If-Conv Prep (`select_de_if_conv`).
    Requires `hasSelect`; folds identical-arm `select c x x -> add x 0`. -/
def rwSelectSimplify (inst : IrInst) : IrInst :=
  if inst.op == .select && inst.a1 == inst.a2 then
    { inst with op := .add, a0 := inst.a1, a1 := 0, a2 := 0, imm := 0 }
  else inst

def selectDeIfConvPass : OptPass :=
  { name := "select_de_if_conv"
  , gate := { reqMask := bitOf .hasSelect, mode := .anyOf, minBlocks := 0, skipCryptoSafe := true }
  , run  := mkInstMapPass true 0 rwSelectSimplify }

theorem selectDeIfConvPass_respects_gate : PassRespectsGate selectDeIfConvPass where
  respectsCryptoSafe _ f hcs := by simp [selectDeIfConvPass, mkInstMapPass, hcs]
  respectsMinBlocks f hmb := by simp [selectDeIfConvPass] at hmb
  respectsAnyOf _ f hno := by
    apply mkInstMapPass_eq_self_of_forall
    intro inst hmem
    have hns := hno .hasSelect (by simp [selectDeIfConvPass, hasBit_bitOf_self])
    unfold rwSelectSimplify
    split
    · next hc =>
      have hop : inst.op = .select := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact hc.1
      exfalso; exact hns ⟨inst, hmem, by simp [instHasFeature, hop]⟩
    · rfl
  respectsAllOf h := by simp [selectDeIfConvPass] at h

/-- Pass 6: Tail-Call Wrapper Normalization (`norm_tail_fn`).
    Requires `hasTailCall`; clears redundant immediate flags on `tailCall`. -/
def rwTailCallNorm (inst : IrInst) : IrInst :=
  if inst.op == .tailCall && inst.imm == 1 then
    { inst with imm := 0 }
  else inst

def tailCallNormPass : OptPass :=
  { name := "tail_call_norm"
  , gate := { reqMask := bitOf .hasTailCall, mode := .anyOf, minBlocks := 0, skipCryptoSafe := true }
  , run  := mkInstMapPass true 0 rwTailCallNorm }

theorem tailCallNormPass_respects_gate : PassRespectsGate tailCallNormPass where
  respectsCryptoSafe _ f hcs := by simp [tailCallNormPass, mkInstMapPass, hcs]
  respectsMinBlocks f hmb := by simp [tailCallNormPass] at hmb
  respectsAnyOf _ f hno := by
    apply mkInstMapPass_eq_self_of_forall
    intro inst hmem
    have hnt := hno .hasTailCall (by simp [tailCallNormPass, hasBit_bitOf_self])
    unfold rwTailCallNorm
    split
    · next hc =>
      have hop : inst.op = .tailCall := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact hc.1
      exfalso; exact hnt ⟨inst, hmem, by simp [instHasFeature, IrOp.isTailCallOp, hop]⟩
    · rfl
  respectsAllOf h := by simp [tailCallNormPass] at h

/-- Pass 7: Multi-Block Accumulator Store Sinking (`ir_opt_store_sink`).
    Conjunctive gate (`allOf`): requires BOTH `hasMemStore` AND `hasMultiBlock`,
    plus `minBlocks := 2`. -/
def rwStoreSink (inst : IrInst) : IrInst :=
  if inst.op == .storeI64 && inst.imm == -1 then
    { inst with imm := 0 }
  else inst

def storeSinkPass : OptPass :=
  { name := "store_sink"
  , gate := { reqMask := bitOf .hasMemStore ||| bitOf .hasMultiBlock
            , mode := .allOf
            , minBlocks := 2
            , skipCryptoSafe := true }
  , run  := mkInstMapPass true 2 rwStoreSink }

theorem storeSinkPass_respects_gate : PassRespectsGate storeSinkPass where
  respectsCryptoSafe _ f hcs := by simp [storeSinkPass, mkInstMapPass, hcs]
  respectsMinBlocks f hmb := by
    have hlt : f.numBlocks < 2 := hmb
    cases hcs : f.cryptosafe <;> simp [storeSinkPass, mkInstMapPass, hcs, hlt]
  respectsAnyOf h := by simp [storeSinkPass] at h
  respectsAllOf _ f hmiss := by
    rcases hmiss with ⟨b, hr, hnb⟩
    have hbCases : b = .hasMemStore ∨ b = .hasMultiBlock := by
      simp only [storeSinkPass, hasBit_or, hasBit_bitOf, Bool.or_eq_true, decide_eq_true_eq] at hr
      rcases hr with h1 | h2
      · exact Or.inl h1.symm
      · exact Or.inr h2.symm
    rcases hbCases with rfl | rfl
    · apply mkInstMapPass_eq_self_of_forall
      intro inst hmem
      unfold rwStoreSink
      split
      · next hc =>
        have hop : inst.op = .storeI64 := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          exact hc.1
        exfalso; exact hnb ⟨inst, hmem, by simp [instHasFeature, IrOp.isMemStoreOp, hop]⟩
      · rfl
    · have hle : f.numBlocks < 2 := by
        apply Decidable.byContradiction
        intro hge
        have hgt : f.numBlocks > 1 := by omega
        exact hnb (Or.inl hgt)
      cases hcs : f.cryptosafe <;> simp [storeSinkPass, mkInstMapPass, hcs, hle]

/-- Pass 8: Bitwise Idiom Peephole (`ir_opt_v9_bitwise_idioms`).
    Requires `hasBitwise`; folds `bxor x x -> constI64 0` and `band x x -> add x 0`. -/
def rwBitwiseIdiom (inst : IrInst) : IrInst :=
  match inst.op with
  | .bxor => if inst.a0 == inst.a1 then { inst with op := .constI64, a0 := 0, a1 := 0, imm := 0 } else inst
  | .band => if inst.a0 == inst.a1 then { inst with op := .add, a1 := 0, imm := 0 } else inst
  | _     => inst

def bitwiseIdiomPass : OptPass :=
  { name := "bitwise_idioms"
  , gate := { reqMask := bitOf .hasBitwise, mode := .anyOf, minBlocks := 0, skipCryptoSafe := true }
  , run  := mkInstMapPass true 0 rwBitwiseIdiom }

theorem bitwiseIdiomPass_respects_gate : PassRespectsGate bitwiseIdiomPass where
  respectsCryptoSafe _ f hcs := by simp [bitwiseIdiomPass, mkInstMapPass, hcs]
  respectsMinBlocks f hmb := by simp [bitwiseIdiomPass] at hmb
  respectsAnyOf _ f hno := by
    apply mkInstMapPass_eq_self_of_forall
    intro inst hmem
    have hnb := hno .hasBitwise (by simp [bitwiseIdiomPass, hasBit_bitOf_self])
    cases hop : inst.op <;> simp [rwBitwiseIdiom, hop]
    · exfalso; exact hnb ⟨inst, hmem, by simp [instHasFeature, IrOp.isBitwiseOp, hop]⟩
    · exfalso; exact hnb ⟨inst, hmem, by simp [instHasFeature, IrOp.isBitwiseOp, hop]⟩
  respectsAllOf h := by simp [bitwiseIdiomPass] at h

/-- Canonical 8-pass FTLC A3 gated optimization pipeline. -/
def ftlcA3CorePipeline : List OptPass :=
  [ constDivModSrPass
  , f64MemFusionPass
  , devirtIndirectPass
  , phiSimplifyPass
  , selectDeIfConvPass
  , tailCallNormPass
  , storeSinkPass
  , bitwiseIdiomPass ]

/-- Every pass in `ftlcA3CorePipeline` satisfies `PassRespectsGate`. -/
theorem ftlcA3CorePipeline_all_respect_gate :
    ∀ p ∈ ftlcA3CorePipeline, PassRespectsGate p := by
  intro p hp
  simp only [ftlcA3CorePipeline, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact constDivModSrPass_respects_gate
  · exact f64MemFusionPass_respects_gate
  · exact devirtIndirectPass_respects_gate
  · exact phiSimplifyPass_respects_gate
  · exact selectDeIfConvPass_respects_gate
  · exact tailCallNormPass_respects_gate
  · exact storeSinkPass_respects_gate
  · exact bitwiseIdiomPass_respects_gate

/-- **Concrete FTLC A3 Core Pipeline Soundness Theorem**:
    Gated execution of the 8-pass core pipeline is bit-for-bit identical to
    ungated execution on every Low-ZIR function `f`. -/
theorem ftlcA3CorePipeline_gated_eq_ungated (f : IrFunc) :
    runPipelineGated ftlcA3CorePipeline f = runPipelineUngated ftlcA3CorePipeline f :=
  runPipelineGated_eq_ungated ftlcA3CorePipeline ftlcA3CorePipeline_all_respect_gate f

/-- **Theorem (`@cryptosafe` Total Invariance Across Gated Pipeline)**:
    Every `@cryptosafe` function passes through `ftlcA3CorePipeline` completely unchanged. -/
theorem ftlcA3CorePipeline_preserves_cryptosafe (f : IrFunc) (hcs : f.cryptosafe = true) :
    runPipelineGated ftlcA3CorePipeline f = f := by
  have hskip : ∀ (ps : List OptPass) (g : IrFunc),
      (∀ p ∈ ps, p.gate.skipCryptoSafe = true) →
      g.cryptosafe = true →
      runPipelineGated ps g = g := by
    intro ps g hall hgc
    induction ps generalizing g with
    | nil => rfl
    | cons p ps ih =>
      simp only [runPipelineGated, List.foldl_cons]
      have hpcs : p.gate.skipCryptoSafe = true := hall p List.mem_cons_self
      have hgate : gateAllows p.gate (computeSummary g) = false := by
        simp [gateAllows, computeSummary, hpcs, hgc]
      simp only [gatedRun, hgate, Bool.false_eq_true, ↓reduceIte]
      exact ih g (fun q hq => hall q (List.mem_cons_of_mem p hq)) hgc
  apply hskip ftlcA3CorePipeline f _ hcs
  intro p hp
  simp only [ftlcA3CorePipeline, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl


/-! ============================================================================
    Part 5: `AnalysisSnapshot` Cache Invalidation Exactness
    ============================================================================ -/

/-- Cached per-function analyses managed by FTLC A3 `AnalysisSnapshot`. -/
inductive AnalysisKind where
  | summary     : AnalysisKind
  | cfgPreds    : AnalysisKind
  | domTree     : AnalysisKind
  | liveness    : AnalysisKind
  | useCounts   : AnalysisKind
  | secretTaint : AnalysisKind
  deriving DecidableEq, Repr

/-- Fine-grained mutation effect mask reported by an optimization pass. -/
structure MutationEffect where
  mutatedOps        : Bool := false
  mutatedCfg        : Bool := false
  mutatedOperands   : Bool := false
  mutatedSecret     : Bool := false
  mutatedCryptoSafe : Bool := false
  deriving DecidableEq, Repr

/-- No-op mutation effect (e.g., gated-out pass or unchanged function). -/
def MutationEffect.none : MutationEffect := {}

/-- Pure local peephole effect (changes opcodes/immediates, preserves CFG & secret). -/
def MutationEffect.peephole : MutationEffect :=
  { mutatedOps := true }

/-- CFG-rewriting effect (changes blocks, terminators, or edges). -/
def MutationEffect.cfgRewrite : MutationEffect :=
  { mutatedOps := true, mutatedCfg := true, mutatedOperands := true }

/-- Full conservative invalidation effect. -/
def MutationEffect.full : MutationEffect :=
  { mutatedOps := true, mutatedCfg := true, mutatedOperands := true
  , mutatedSecret := true, mutatedCryptoSafe := true }

/-- Whether any mutation flag is set in `eff`. -/
def MutationEffect.anyMutated (eff : MutationEffect) : Bool :=
  eff.mutatedOps || eff.mutatedCfg || eff.mutatedOperands ||
  eff.mutatedSecret || eff.mutatedCryptoSafe

/-- Exact dependency predicate: whether `eff` invalidates cached analysis `a`. -/
def invalidatedBy (eff : MutationEffect) : AnalysisKind → Bool
  | .summary     => eff.mutatedOps || eff.mutatedCfg || eff.mutatedSecret || eff.mutatedCryptoSafe
  | .cfgPreds    => eff.mutatedCfg
  | .domTree     => eff.mutatedCfg
  | .liveness    => eff.mutatedCfg || eff.mutatedOperands || eff.mutatedOps
  | .useCounts   => eff.mutatedOps || eff.mutatedOperands
  | .secretTaint => eff.mutatedOps || eff.mutatedOperands || eff.mutatedSecret || eff.mutatedCryptoSafe

/-- Ground-truth CFG edge extraction (`(srcBlock, dstBlock)`). -/
def instCfgEdges (inst : IrInst) : List (Nat × Nat) :=
  match inst.op with
  | .jmp  => [(inst.blockId, inst.a0)]
  | .brIf => [(inst.blockId, inst.a1), (inst.blockId, inst.a2)]
  | _     => []

def computeCfgPreds (f : IrFunc) : List (Nat × Nat) :=
  f.insts.flatMap instCfgEdges

/-- Ground-truth dominator skeleton derived from block count, ranges, and CFG edges. -/
def computeDomTree (f : IrFunc) : Nat × List (Nat × Nat) × List (Nat × Nat) :=
  (f.numBlocks, f.blockRanges, computeCfgPreds f)

/-- Ground-truth operand use-count summary (`(blockId, a0, a1, a2)` per instruction). -/
def computeUseCounts (f : IrFunc) : List (Nat × Nat × Nat) :=
  f.insts.map (fun i => (i.a0, i.a1, i.a2))

/-- Ground-truth liveness skeleton (`(blockId, a0, a1, isTerm)` per instruction). -/
def computeLiveness (f : IrFunc) : List (Nat × Nat × Nat × Bool) :=
  f.insts.map (fun i => (i.blockId, i.a0, i.a1, i.op.isTerm))

/-- Ground-truth `@cryptosafe` & per-instruction secret taint vector. -/
def computeSecretTaint (f : IrFunc) : Bool × List Bool :=
  (f.cryptosafe, f.insts.map (fun i => i.secret || (i.op == .wipe)))

/-- Dependent value type for each `AnalysisKind`. -/
def AnalysisVal : AnalysisKind → Type
  | .summary     => IrFuncSummary
  | .cfgPreds    => List (Nat × Nat)
  | .domTree     => Nat × List (Nat × Nat) × List (Nat × Nat)
  | .liveness    => List (Nat × Nat × Nat × Bool)
  | .useCounts   => List (Nat × Nat × Nat)
  | .secretTaint => Bool × List Bool

/-- Ground-truth computation for any analysis `a` on function `f`. -/
def computeAnalysis : (a : AnalysisKind) → IrFunc → AnalysisVal a
  | .summary,     f => computeSummary f
  | .cfgPreds,    f => computeCfgPreds f
  | .domTree,     f => computeDomTree f
  | .liveness,    f => computeLiveness f
  | .useCounts,   f => computeUseCounts f
  | .secretTaint, f => computeSecretTaint f

/-- FTLC A3 `AnalysisSnapshot`: caches per-function analyses across passes with
    an epoch counter and selective invalidation. -/
structure AnalysisSnapshot where
  epoch             : Nat := 0
  cachedSummary     : Option IrFuncSummary := none
  cachedCfgPreds    : Option (List (Nat × Nat)) := none
  cachedDomTree     : Option (Nat × List (Nat × Nat) × List (Nat × Nat)) := none
  cachedLiveness    : Option (List (Nat × Nat × Nat × Bool)) := none
  cachedUseCounts   : Option (List (Nat × Nat × Nat)) := none
  cachedSecretTaint : Option (Bool × List Bool) := none
  deriving DecidableEq, Repr

/-- Empty initial `AnalysisSnapshot`. -/
def AnalysisSnapshot.empty : AnalysisSnapshot := {}

/-- Typed cache lookup for analysis `a`. -/
def AnalysisSnapshot.lookup (snap : AnalysisSnapshot) : (a : AnalysisKind) → Option (AnalysisVal a)
  | .summary     => snap.cachedSummary
  | .cfgPreds    => snap.cachedCfgPreds
  | .domTree     => snap.cachedDomTree
  | .liveness    => snap.cachedLiveness
  | .useCounts   => snap.cachedUseCounts
  | .secretTaint => snap.cachedSecretTaint

/-- Typed cache insertion for analysis `a`. -/
def AnalysisSnapshot.store (snap : AnalysisSnapshot) :
    (a : AnalysisKind) → AnalysisVal a → AnalysisSnapshot
  | .summary,     v => { snap with cachedSummary := some v }
  | .cfgPreds,    v => { snap with cachedCfgPreds := some v }
  | .domTree,     v => { snap with cachedDomTree := some v }
  | .liveness,    v => { snap with cachedLiveness := some v }
  | .useCounts,   v => { snap with cachedUseCounts := some v }
  | .secretTaint, v => { snap with cachedSecretTaint := some v }

/-- Selective invalidation of `snap` under `MutationEffect` `eff`. -/
def invalidateSnapshot (snap : AnalysisSnapshot) (eff : MutationEffect) : AnalysisSnapshot :=
  if !eff.anyMutated then
    snap
  else
    { epoch             := snap.epoch + 1
    , cachedSummary     := if invalidatedBy eff .summary     then none else snap.cachedSummary
    , cachedCfgPreds    := if invalidatedBy eff .cfgPreds    then none else snap.cachedCfgPreds
    , cachedDomTree     := if invalidatedBy eff .domTree     then none else snap.cachedDomTree
    , cachedLiveness    := if invalidatedBy eff .liveness    then none else snap.cachedLiveness
    , cachedUseCounts   := if invalidatedBy eff .useCounts   then none else snap.cachedUseCounts
    , cachedSecretTaint := if invalidatedBy eff .secretTaint then none else snap.cachedSecretTaint }

/-- Cache-backed query: returns cached value on hit, or computes & populates on miss. -/
def getOrCompute (snap : AnalysisSnapshot) (a : AnalysisKind) (f : IrFunc) :
    AnalysisVal a × AnalysisSnapshot :=
  match snap.lookup a with
  | some v => (v, snap)
  | none   =>
    let v := computeAnalysis a f
    (v, snap.store a v)

/-- Snapshot validity invariant: every cached entry agrees exactly with ground truth on `f`. -/
def snapshotValid (snap : AnalysisSnapshot) (f : IrFunc) : Prop :=
  ∀ (a : AnalysisKind) (v : AnalysisVal a),
    snap.lookup a = some v → v = computeAnalysis a f

/-- Soundness contract for a pass's declared `MutationEffect`: any analysis NOT
    invalidated by `eff` has identical ground truth before and after `p.run`. -/
def PassEffectSound (p : OptPass) (eff : MutationEffect) : Prop :=
  ∀ (f : IrFunc) (a : AnalysisKind),
    invalidatedBy eff a = false →
    computeAnalysis a (p.run f) = computeAnalysis a f

theorem snapshotValid_empty (f : IrFunc) : snapshotValid AnalysisSnapshot.empty f := by
  intro a v h
  cases a <;> simp [AnalysisSnapshot.empty, AnalysisSnapshot.lookup] at h

/-- **No-Op Preservation**: `MutationEffect.none` leaves `AnalysisSnapshot` bit-for-bit
    unchanged (zero invalidations, unchanged epoch). -/
theorem invalidateSnapshot_none_eq_self (snap : AnalysisSnapshot) :
    invalidateSnapshot snap MutationEffect.none = snap := by
  rfl

/-- Exact lookup behavior of `AnalysisSnapshot.store` on the same key. -/
theorem AnalysisSnapshot.lookup_store_self (snap : AnalysisSnapshot) (a : AnalysisKind)
    (v : AnalysisVal a) : (snap.store a v).lookup a = some v := by
  cases a <;> rfl

/-- Exact lookup behavior of `AnalysisSnapshot.store` on a distinct key. -/
theorem AnalysisSnapshot.lookup_store_ne (snap : AnalysisSnapshot) {a b : AnalysisKind}
    (hne : a ≠ b) (v : AnalysisVal a) : (snap.store a v).lookup b = snap.lookup b := by
  cases a <;> cases b <;> first | exact absurd rfl hne | rfl

/-- Exact lookup behavior of `invalidateSnapshot`. -/
theorem lookup_invalidateSnapshot (snap : AnalysisSnapshot) (eff : MutationEffect)
    (a : AnalysisKind) :
    (invalidateSnapshot snap eff).lookup a =
      if invalidatedBy eff a then none else snap.lookup a := by
  unfold invalidateSnapshot
  cases hany : eff.anyMutated
  · have hallFalse : eff.mutatedOps = false ∧ eff.mutatedCfg = false ∧
        eff.mutatedOperands = false ∧ eff.mutatedSecret = false ∧
        eff.mutatedCryptoSafe = false := by
      unfold MutationEffect.anyMutated at hany
      cases h1 : eff.mutatedOps <;> cases h2 : eff.mutatedCfg <;>
      cases h3 : eff.mutatedOperands <;> cases h4 : eff.mutatedSecret <;>
      cases h5 : eff.mutatedCryptoSafe <;> simp [h1, h2, h3, h4, h5] at hany ⊢
    rcases hallFalse with ⟨h1, h2, h3, h4, h5⟩
    cases a <;> simp [invalidatedBy, h1, h2, h3, h4, h5]
  · cases a <;> rfl

/-- **Exact Invalidation Clearing**: every analysis invalidated by `eff` becomes `none`. -/
theorem invalidateSnapshot_clears_invalidated (snap : AnalysisSnapshot) (eff : MutationEffect)
    (a : AnalysisKind) (hinv : invalidatedBy eff a = true) :
    (invalidateSnapshot snap eff).lookup a = none := by
  rw [lookup_invalidateSnapshot, hinv]
  rfl

/-- **Exact Minimality (Unaffected Preservation)**: every analysis NOT invalidated by
    `eff` retains its exact cached value. -/
theorem invalidateSnapshot_preserves_unaffected (snap : AnalysisSnapshot) (eff : MutationEffect)
    (a : AnalysisKind) (hkeep : invalidatedBy eff a = false) :
    (invalidateSnapshot snap eff).lookup a = snap.lookup a := by
  rw [lookup_invalidateSnapshot, hkeep]
  rfl

/-- Concrete Minimality Corollary: a pure peephole mutation preserves `cfgPreds` and `domTree`. -/
theorem invalidateSnapshot_peephole_preserves_cfg_and_dom (snap : AnalysisSnapshot) :
    (invalidateSnapshot snap MutationEffect.peephole).cachedCfgPreds = snap.cachedCfgPreds ∧
    (invalidateSnapshot snap MutationEffect.peephole).cachedDomTree = snap.cachedDomTree := by
  constructor
  · exact invalidateSnapshot_preserves_unaffected snap MutationEffect.peephole .cfgPreds rfl
  · exact invalidateSnapshot_preserves_unaffected snap MutationEffect.peephole .domTree rfl

/-- **Master Cache Invalidation Soundness Theorem**:
    If `snap` is valid for `f` and `p` respects `eff`, then `invalidateSnapshot snap eff`
    is valid for `p.run f`. -/
theorem invalidateSnapshot_preserves_valid (snap : AnalysisSnapshot) (p : OptPass)
    (eff : MutationEffect) (f : IrFunc)
    (hValid : snapshotValid snap f) (hEff : PassEffectSound p eff) :
    snapshotValid (invalidateSnapshot snap eff) (p.run f) := by
  intro a v hlook
  rw [lookup_invalidateSnapshot] at hlook
  cases hinv : invalidatedBy eff a
  · rw [hinv] at hlook
    simp only [Bool.false_eq_true, ↓reduceIte] at hlook
    have hv := hValid a v hlook
    rw [hv, hEff f a hinv]
  · rw [hinv] at hlook
    simp only [↓reduceIte] at hlook
    contradiction

/-- **Master `getOrCompute` Exactness Theorem**:
    Whenever `snapshotValid snap f`, `getOrCompute snap a f` returns the exact
    ground-truth `computeAnalysis a f` AND its updated snapshot remains `snapshotValid`. -/
theorem getOrCompute_exact (snap : AnalysisSnapshot) (a : AnalysisKind) (f : IrFunc)
    (hValid : snapshotValid snap f) :
    (getOrCompute snap a f).1 = computeAnalysis a f ∧
    snapshotValid (getOrCompute snap a f).2 f := by
  unfold getOrCompute
  cases hlook : snap.lookup a with
  | some v =>
    refine ⟨hValid a v hlook, hValid⟩
  | none =>
    refine ⟨rfl, ?_⟩
    intro b w hw
    by_cases hba : a = b
    · subst hba
      rw [AnalysisSnapshot.lookup_store_self] at hw
      exact (Option.some.inj hw).symm
    · rw [AnalysisSnapshot.lookup_store_ne snap hba] at hw
      exact hValid b w hw

/-- **No-Stale-Hit Completeness Theorem**:
    If `p.run f` actually changes the ground truth of analysis `a` and `p` satisfies
    `PassEffectSound p eff`, then `eff` MUST invalidate `a` and `invalidateSnapshot`
    MUST clear `a` to `none` (stale cache hits are impossible). -/
theorem no_stale_hit_completeness (snap : AnalysisSnapshot) (p : OptPass)
    (eff : MutationEffect) (f : IrFunc) (a : AnalysisKind)
    (hEff : PassEffectSound p eff)
    (hChg : computeAnalysis a (p.run f) ≠ computeAnalysis a f) :
    invalidatedBy eff a = true ∧ (invalidateSnapshot snap eff).lookup a = none := by
  have hinv : invalidatedBy eff a = true := by
    cases h : invalidatedBy eff a
    · exfalso; exact hChg (hEff f a h)
    · rfl
  exact ⟨hinv, invalidateSnapshot_clears_invalidated snap eff a hinv⟩

/-- A pass bundled with its declared `MutationEffect`. -/
structure TrackedPass where
  pass   : OptPass
  effect : MutationEffect

/-- Executes a tracked pass using `AnalysisSnapshot`:
    1. Queries/populates `summary` via `getOrCompute`.
    2. If `gateAllows` is `false`, returns `(f, snap1)` with ZERO invalidation.
    3. If `gateAllows` is `true`, runs `tp.pass.run f` and selectively invalidates
       only analyses affected by `tp.effect`. -/
def runTrackedPass (tp : TrackedPass) (f : IrFunc) (snap : AnalysisSnapshot) :
    IrFunc × AnalysisSnapshot :=
  let (sum, snap1) := getOrCompute snap .summary f
  if gateAllows tp.pass.gate sum then
    (tp.pass.run f, invalidateSnapshot snap1 tp.effect)
  else
    (f, snap1)

/-- Runs a list of tracked passes threading `(f, snap)`. -/
def runTrackedPipeline (tps : List TrackedPass) (f : IrFunc) (snap : AnalysisSnapshot) :
    IrFunc × AnalysisSnapshot :=
  tps.foldl (fun st tp => runTrackedPass tp st.1 st.2) (f, snap)

/-- **Single-Step Tracked Pass Soundness**:
    Produces the exact same function as `tp.pass.run f` AND maintains `snapshotValid`. -/
theorem runTrackedPass_sound (tp : TrackedPass) (f : IrFunc) (snap : AnalysisSnapshot)
    (hGate : PassRespectsGate tp.pass) (hEff : PassEffectSound tp.pass tp.effect)
    (hValid : snapshotValid snap f) :
    (runTrackedPass tp f snap).1 = tp.pass.run f ∧
    snapshotValid (runTrackedPass tp f snap).2 (runTrackedPass tp f snap).1 := by
  unfold runTrackedPass
  have hget := getOrCompute_exact snap .summary f hValid
  rcases hget with ⟨hsum, hsnap1⟩
  have hsum' : (getOrCompute snap .summary f).1 = computeSummary f := hsum
  dsimp only
  rw [hsum']
  cases hg : gateAllows tp.pass.gate (computeSummary f)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨(pass_identity_when_gated_out tp.pass hGate f hg).symm, hsnap1⟩
  · simp only [↓reduceIte]
    exact ⟨trivial, invalidateSnapshot_preserves_valid _ tp.pass tp.effect f hsnap1 hEff⟩

/-- **Multi-Pass Inductive Cache & Pipeline Equivalence Theorem**:
    Across any sequence of tracked passes, `runTrackedPipeline` produces the exact
    same IR as `runPipelineUngated` AND maintains `snapshotValid` throughout. -/
theorem runTrackedPipeline_sound (tps : List TrackedPass) (f : IrFunc) (snap : AnalysisSnapshot)
    (hAll : ∀ tp ∈ tps, PassRespectsGate tp.pass ∧ PassEffectSound tp.pass tp.effect)
    (hValid : snapshotValid snap f) :
    (runTrackedPipeline tps f snap).1 = runPipelineUngated (tps.map (·.pass)) f ∧
    snapshotValid (runTrackedPipeline tps f snap).2 (runTrackedPipeline tps f snap).1 := by
  induction tps generalizing f snap with
  | nil => exact ⟨rfl, hValid⟩
  | cons tp rest ih =>
    have htp := hAll tp List.mem_cons_self
    have hstep := runTrackedPass_sound tp f snap htp.1 htp.2 hValid
    have hfold : runTrackedPipeline (tp :: rest) f snap =
        runTrackedPipeline rest (runTrackedPass tp f snap).1 (runTrackedPass tp f snap).2 := rfl
    rw [hfold]
    have hrest := ih (runTrackedPass tp f snap).1 (runTrackedPass tp f snap).2
      (fun q hq => hAll q (List.mem_cons_of_mem tp hq)) hstep.2
    refine ⟨?_, hrest.2⟩
    rw [hrest.1, hstep.1]
    rfl

/-- Concrete `PassEffectSound` proof: `constDivModSrPass` satisfies `MutationEffect.peephole`
    (preserves `cfgPreds` and `domTree` exactly!). -/
theorem constDivModSrPass_effect_peephole :
    PassEffectSound constDivModSrPass MutationEffect.peephole := by
  have hCfgEq : ∀ (xs : List IrInst),
      (xs.map rwConstDivModSr).flatMap instCfgEdges = xs.flatMap instCfgEdges := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.flatMap_cons, ih]
      congr 1
      unfold rwConstDivModSr
      cases hop : x.op
      all_goals first | rfl | (by_cases himm : x.imm == 2 <;> simp [himm, instCfgEdges, hop])
  intro f a hkeep
  cases a
  · simp [invalidatedBy, MutationEffect.peephole] at hkeep
  · change computeCfgPreds (constDivModSrPass.run f) = computeCfgPreds f
    cases hcs : f.cryptosafe
    · simp [constDivModSrPass, mkInstMapPass, hcs, computeCfgPreds, hCfgEq]
    · simp [constDivModSrPass, mkInstMapPass, hcs]
  · change computeDomTree (constDivModSrPass.run f) = computeDomTree f
    cases hcs : f.cryptosafe
    · simp [constDivModSrPass, mkInstMapPass, hcs, computeDomTree, computeCfgPreds, hCfgEq]
    · simp [constDivModSrPass, mkInstMapPass, hcs]
  · simp [invalidatedBy, MutationEffect.peephole] at hkeep
  · simp [invalidatedBy, MutationEffect.peephole] at hkeep
  · simp [invalidatedBy, MutationEffect.peephole] at hkeep

/-! ============================================================================
    Part 6: `@cryptosafe`-Preserving Structural Function Deduplication (`fn_dedup`)
    ============================================================================ -/

/-- Structural equivalence predicate for FTLC A3 identical-function deduplication.
    Requires exact equality of `cryptosafe`, `hostFeatures`, `numBlocks`, `paramCount`,
    `blockRanges`, and `insts` (including all `secret` flags and operands). -/
def fnStructEq (f g : IrFunc) : Bool :=
  (f.cryptosafe == g.cryptosafe) &&
  (f.hostFeatures == g.hostFeatures) &&
  (f.numBlocks == g.numBlocks) &&
  (f.paramCount == g.paramCount) &&
  (f.blockRanges == g.blockRanges) &&
  (f.insts == g.insts)

theorem fnStructEq_refl (f : IrFunc) : fnStructEq f f = true := by
  simp [fnStructEq]

theorem fnStructEq_symm {f g : IrFunc} (h : fnStructEq f g = true) : fnStructEq g f = true := by
  simp only [fnStructEq, Bool.and_eq_true, beq_iff_eq] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  exact ⟨⟨⟨⟨⟨h1.symm, h2.symm⟩, h3.symm⟩, h4.symm⟩, h5.symm⟩, h6.symm⟩

theorem fnStructEq_trans {f g h : IrFunc} (hfg : fnStructEq f g = true)
    (hgh : fnStructEq g h = true) : fnStructEq f h = true := by
  simp only [fnStructEq, Bool.and_eq_true, beq_iff_eq] at hfg hgh ⊢
  rcases hfg with ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩
  rcases hgh with ⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩
  exact ⟨⟨⟨⟨⟨a1.trans b1, a2.trans b2⟩, a3.trans b3⟩, a4.trans b4⟩, a5.trans b5⟩, a6.trans b6⟩

theorem fnStructEq_cryptosafe {f g : IrFunc} (h : fnStructEq f g = true) :
    f.cryptosafe = g.cryptosafe := by
  simp only [fnStructEq, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1

theorem fnStructEq_insts {f g : IrFunc} (h : fnStructEq f g = true) :
    f.insts = g.insts := by
  simp only [fnStructEq, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

theorem fnStructEq_summary_eq {f g : IrFunc} (h : fnStructEq f g = true) :
    computeSummary f = computeSummary g := by
  simp only [fnStructEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hcs, _⟩, hnb⟩, _⟩, _⟩, hinsts⟩
  simp [computeSummary, initScanAcc, hcs, hnb, hinsts]

/-- Policy controlling `@cryptosafe` isolation and exported-symbol handling in `fn_dedup`. -/
structure DedupPolicy where
  skipCryptoSafe       : Bool := true
  keepExportedDistinct : Bool := false
  deriving DecidableEq, Repr

/-- Default strict policy: skips `@cryptosafe` functions verbatim (`remap[i] = i`). -/
def DedupPolicy.strict : DedupPolicy :=
  { skipCryptoSafe := true, keepExportedDistinct := false }

/-- Exact-match policy: allows merging two identical `@cryptosafe` functions while
    strictly forbidding cross-merging `@cryptosafe` with non-`@cryptosafe`. -/
def DedupPolicy.exactMatch : DedupPolicy :=
  { skipCryptoSafe := false, keepExportedDistinct := false }

/-- Whether `f` and `g` may be merged under `pol`. -/
def canDedup (pol : DedupPolicy) (f g : IrFunc) : Bool :=
  if pol.skipCryptoSafe && (f.cryptosafe || g.cryptosafe) then
    false
  else if pol.keepExportedDistinct && (f.exported || g.exported) then
    false
  else
    fnStructEq f g

theorem canDedup_symm (pol : DedupPolicy) {f g : IrFunc} (h : canDedup pol f g = true) :
    canDedup pol g f = true := by
  unfold canDedup at h ⊢
  by_cases h1 : (pol.skipCryptoSafe && (f.cryptosafe || g.cryptosafe)) = true
  · rw [h1] at h; contradiction
  · have h1' : (pol.skipCryptoSafe && (g.cryptosafe || f.cryptosafe)) = false := by
      rw [Bool.or_comm]
      cases hchk : (pol.skipCryptoSafe && (f.cryptosafe || g.cryptosafe))
      · rfl
      · exact absurd hchk h1
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    simp only [h1', Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (pol.keepExportedDistinct && (f.exported || g.exported)) = true
    · rw [h2] at h; contradiction
    · have h2' : (pol.keepExportedDistinct && (g.exported || f.exported)) = false := by
        rw [Bool.or_comm]
        cases hchk : (pol.keepExportedDistinct && (f.exported || g.exported))
        · rfl
        · exact absurd hchk h2
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      simp only [h2', Bool.false_eq_true, ↓reduceIte]
      exact fnStructEq_symm h

theorem canDedup_implies_structEq (pol : DedupPolicy) {f g : IrFunc}
    (h : canDedup pol f g = true) : fnStructEq f g = true := by
  unfold canDedup at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · exact h

theorem canDedup_trans (pol : DedupPolicy) {f g h : IrFunc}
    (hfg : canDedup pol f g = true) (hgh : canDedup pol g h = true) :
    canDedup pol f h = true := by
  have hsfg := canDedup_implies_structEq pol hfg
  have hsgh := canDedup_implies_structEq pol hgh
  have hcsfg := fnStructEq_cryptosafe hsfg
  have hcsgh := fnStructEq_cryptosafe hsgh
  unfold canDedup at hfg hgh ⊢
  split at hfg
  · contradiction
  · split at hfg
    · contradiction
    · split at hgh
      · contradiction
      · split at hgh
        · contradiction
        · rename_i hfgCs hfgExp hghCs hghExp
          have h1 : (pol.skipCryptoSafe && (f.cryptosafe || h.cryptosafe)) = false := by
            cases hc : (pol.skipCryptoSafe && (f.cryptosafe || h.cryptosafe))
            · rfl
            · exfalso
              have ⟨hp, hor⟩ := Bool.and_eq_true_iff.mp hc
              rw [← hcsgh, ← hcsfg] at hor
              exact hfgCs (Bool.and_eq_true_iff.mpr ⟨hp, by simpa [hcsfg] using hor⟩)
          have h2 : (pol.keepExportedDistinct && (f.exported || h.exported)) = false := by
            cases hc : (pol.keepExportedDistinct && (f.exported || h.exported))
            · rfl
            · exfalso
              have ⟨hp, hor⟩ := Bool.and_eq_true_iff.mp hc
              rcases Bool.or_eq_true_iff.mp hor with hfe | hhe
              · exact hfgExp (Bool.and_eq_true_iff.mpr ⟨hp, by simp [hfe]⟩)
              · exact hghExp (Bool.and_eq_true_iff.mpr ⟨hp, by simp [hhe]⟩)
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
          exact fnStructEq_trans hsfg hsgh

/-- Total function lookup with empty fallback. -/
def getFunc (funcs : List IrFunc) (i : Nat) : IrFunc :=
  funcs.getD i {}

/-- Structurally recursive linear scan of `steps` positions starting at `j`,
    finding the smallest canonical index `< j + steps` deduplicable with `funcs[i]`,
    or returning `i` if none exists. Kernel-reducible under `decide` / `rfl`. -/
def findCanonicalSteps (pol : DedupPolicy) (funcs : List IrFunc) (i : Nat) : Nat → Nat → Nat
  | 0, _ => i
  | steps + 1, j =>
    if canDedup pol (getFunc funcs j) (getFunc funcs i) then
      j
    else
      findCanonicalSteps pol funcs i steps (j + 1)

/-- Canonical representative index for function `i` in module `funcs`. -/
def findCanonical (pol : DedupPolicy) (funcs : List IrFunc) (i : Nat) : Nat :=
  findCanonicalSteps pol funcs i i 0

theorem findCanonicalSteps_le (pol : DedupPolicy) (funcs : List IrFunc) (i steps j : Nat)
    (hbound : j + steps ≤ i) :
    findCanonicalSteps pol funcs i steps j ≤ i := by
  induction steps generalizing j with
  | zero => exact Nat.le_refl i
  | succ s ih =>
    unfold findCanonicalSteps
    split
    · omega
    · exact ih (j + 1) (by omega)

/-- **Bounds Theorem**: `findCanonical pol funcs i ≤ i`. -/
theorem findCanonical_le (pol : DedupPolicy) (funcs : List IrFunc) (i : Nat) :
    findCanonical pol funcs i ≤ i :=
  findCanonicalSteps_le pol funcs i i 0 (by omega)

/-- **In-Bounds Theorem**: `i < funcs.length → findCanonical pol funcs i < funcs.length`. -/
theorem findCanonical_lt (pol : DedupPolicy) (funcs : List IrFunc) (i : Nat)
    (hi : i < funcs.length) : findCanonical pol funcs i < funcs.length :=
  Nat.lt_of_le_of_lt (findCanonical_le pol funcs i) hi

/-- Exact specification of `findCanonicalSteps`: either returns `i` (and no index in
    `[j, j + steps)` is deduplicable with `i`), or returns the smallest index `r ∈ [j, j + steps)`
    with `canDedup pol funcs[r] funcs[i] = true`. -/
theorem findCanonicalSteps_spec (pol : DedupPolicy) (funcs : List IrFunc) (i steps j : Nat) :
    let r := findCanonicalSteps pol funcs i steps j
    (r = i ∧ ∀ m, j ≤ m → m < j + steps → canDedup pol (getFunc funcs m) (getFunc funcs i) = false) ∨
    (j ≤ r ∧ r < j + steps ∧ canDedup pol (getFunc funcs r) (getFunc funcs i) = true ∧
      ∀ m, j ≤ m → m < r → canDedup pol (getFunc funcs m) (getFunc funcs i) = false) := by
  induction steps generalizing j with
  | zero =>
    left
    refine ⟨rfl, fun m hjm hlt => by omega⟩
  | succ s ih =>
    unfold findCanonicalSteps
    cases hcd : canDedup pol (getFunc funcs j) (getFunc funcs i)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases ih (j + 1) with ⟨heq, hnone⟩ | ⟨hge, hlt2, hok, hmin⟩
      · left
        refine ⟨heq, fun m hjm hmi => ?_⟩
        by_cases hm : m = j
        · subst hm; exact hcd
        · exact hnone m (by omega) (by omega)
      · right
        refine ⟨by omega, by omega, hok, fun m hjm hmr => ?_⟩
        by_cases hm : m = j
        · subst hm; exact hcd
        · exact hmin m (by omega) hmr
    · simp only [↓reduceIte]
      right
      refine ⟨Nat.le_refl j, by omega, hcd, fun m hjm hmj => by omega⟩

/-- **Canonical Structural Equivalence Theorem**:
    Every function `i` is structurally equivalent to its canonical representative. -/
theorem findCanonical_structEq (pol : DedupPolicy) (funcs : List IrFunc) (i : Nat) :
    fnStructEq (getFunc funcs (findCanonical pol funcs i)) (getFunc funcs i) = true := by
  have hspec := findCanonicalSteps_spec pol funcs i i 0
  rcases hspec with ⟨heq, _⟩ | ⟨_, _, hcd, _⟩
  · change fnStructEq (getFunc funcs (findCanonicalSteps pol funcs i i 0)) (getFunc funcs i) = true
    rw [heq]
    exact fnStructEq_refl _
  · exact canDedup_implies_structEq pol hcd

/-- **Canonical Idempotence Theorem**:
    `findCanonical pol funcs (findCanonical pol funcs i) = findCanonical pol funcs i`
    (no redirect chains of length > 1). -/
theorem findCanonical_idempotent (pol : DedupPolicy) (funcs : List IrFunc) (i : Nat) :
    findCanonical pol funcs (findCanonical pol funcs i) = findCanonical pol funcs i := by
  have hspecI := findCanonicalSteps_spec pol funcs i i 0
  have hspecC := findCanonicalSteps_spec pol funcs (findCanonical pol funcs i) (findCanonical pol funcs i) 0
  rcases hspecC with ⟨heq, _⟩ | ⟨_, hlt, hcdC, _⟩
  · exact heq
  · exfalso
    have hlt' : findCanonical pol funcs (findCanonical pol funcs i) < findCanonical pol funcs i := by
      simpa [findCanonical] using hlt
    rcases hspecI with ⟨hci, _⟩ | ⟨_, _, hcdI, hminI⟩
    · have hci' : findCanonical pol funcs i = i := hci
      rw [hci'] at hlt'
      omega
    · have hcdC' : canDedup pol (getFunc funcs (findCanonical pol funcs (findCanonical pol funcs i)))
          (getFunc funcs (findCanonical pol funcs i)) = true := hcdC
      have hcdI' : canDedup pol (getFunc funcs (findCanonical pol funcs i)) (getFunc funcs i) = true := hcdI
      have htrans := canDedup_trans pol hcdC' hcdI'
      have hfalse := hminI (findCanonical pol funcs (findCanonical pol funcs i)) (Nat.zero_le _) hlt'
      rw [hfalse] at htrans
      contradiction

/-- **`@cryptosafe` Preservation Theorem (All Policies)**:
    Under EVERY `DedupPolicy`, `findCanonical` preserves the `@cryptosafe` flag
    bit-for-bit (`(funcs[canon(i)]).cryptosafe = (funcs[i]).cryptosafe`). -/
theorem findCanonical_preserves_cryptosafe (pol : DedupPolicy) (funcs : List IrFunc) (i : Nat) :
    (getFunc funcs (findCanonical pol funcs i)).cryptosafe = (getFunc funcs i).cryptosafe :=
  fnStructEq_cryptosafe (findCanonical_structEq pol funcs i)

/-- **Strict `@cryptosafe` Identity Theorem**:
    Under `pol.skipCryptoSafe = true`, every `@cryptosafe` function maps strictly
    to itself (`findCanonical pol funcs i = i`) and is never merged with any other function. -/
theorem findCanonical_strict_cryptosafe_id (pol : DedupPolicy) (funcs : List IrFunc) (i : Nat)
    (hpol : pol.skipCryptoSafe = true) (hcs : (getFunc funcs i).cryptosafe = true) :
    findCanonical pol funcs i = i := by
  have hspec := findCanonicalSteps_spec pol funcs i i 0
  rcases hspec with ⟨heq, _⟩ | ⟨_, _, hcd, _⟩
  · exact heq
  · exfalso
    unfold canDedup at hcd
    simp [hpol, hcs] at hcd

/-! ### Structural Hash-Bucket Pre-Filter Soundness -/

/-- Deterministic 64-bit FNV-1a style mixing step. -/
def fnvMix (h : UInt64) (v : UInt64) : UInt64 :=
  (h ^^^ v) * 1099511628211

def hashNatList (h : UInt64) (xs : List Nat) : UInt64 :=
  xs.foldl (fun acc x => fnvMix acc x.toUInt64) h

def hashPairList (h : UInt64) (xs : List (Nat × Nat)) : UInt64 :=
  xs.foldl (fun acc p => fnvMix (fnvMix acc p.1.toUInt64) p.2.toUInt64) h

def hashInst (h : UInt64) (i : IrInst) : UInt64 :=
  let h1 := fnvMix h i.op.toTag.toUInt64
  let h2 := fnvMix h1 i.ty.toTag.toUInt64
  let h3 := fnvMix h2 i.blockId.toUInt64
  let h4 := fnvMix h3 i.a0.toUInt64
  let h5 := fnvMix h4 i.a1.toUInt64
  let h6 := fnvMix h5 i.a2.toUInt64
  let h7 := fnvMix h6 i.imm.toNat.toUInt64
  let h8 := fnvMix h7 (if i.secret then 1 else 0)
  let h9 := hashNatList h8 i.callArgs
  let h10 := hashNatList h9 i.phiDsts
  hashNatList h10 i.phiSrcs

/-- Deterministic 64-bit structural fingerprint for O(1)-amortized hash-bucketed `fn_dedup`. -/
def fnFingerprint (f : IrFunc) : UInt64 :=
  let h0 : UInt64 := 14695981039346656037
  let h1 := fnvMix h0 (if f.cryptosafe then 1 else 0)
  let h2 := fnvMix h1 f.hostFeatures.toUInt64
  let h3 := fnvMix h2 f.numBlocks.toUInt64
  let h4 := fnvMix h3 f.paramCount.toUInt64
  let h5 := hashPairList h4 f.blockRanges
  f.insts.foldl hashInst h5

/-- **Hash-Bucket Pre-Filter Soundness**: structurally equal functions ALWAYS produce
    the exact same 64-bit fingerprint (zero false negatives). -/
theorem fnFingerprint_eq_of_structEq {f g : IrFunc} (h : fnStructEq f g = true) :
    fnFingerprint f = fnFingerprint g := by
  simp only [fnStructEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  simp [fnFingerprint, h1, h2, h3, h4, h5, h6]

/-- Bucketed deduplication check: fast fingerprint pre-filter followed by fail-closed
    full `canDedup` verification (immune to hash collisions). -/
def bucketedCanDedup (pol : DedupPolicy) (f g : IrFunc) : Bool :=
  (fnFingerprint f == fnFingerprint g) && canDedup pol f g

/-- **Exact Equivalence of Hash-Bucketed & Full Deduplication**:
    `bucketedCanDedup pol f g = canDedup pol f g` (zero false negatives, zero false positives). -/
theorem bucketedCanDedup_eq_canDedup (pol : DedupPolicy) (f g : IrFunc) :
    bucketedCanDedup pol f g = canDedup pol f g := by
  unfold bucketedCanDedup
  cases hcd : canDedup pol f g
  · simp
  · have hfp := fnFingerprint_eq_of_structEq (canDedup_implies_structEq pol hcd)
    simp [hfp]

/-! ### Module-Wide Call-Target Remapping & `dedupModule` -/

/-- Builds the canonical remap table `[findCanonical 0, ..., findCanonical (n-1)]`. -/
def buildRemap (pol : DedupPolicy) (funcs : List IrFunc) : List Nat :=
  (List.range funcs.length).map (findCanonical pol funcs)

theorem buildRemap_length (pol : DedupPolicy) (funcs : List IrFunc) :
    (buildRemap pol funcs).length = funcs.length := by
  simp [buildRemap]

theorem buildRemap_getD (pol : DedupPolicy) (funcs : List IrFunc) (i : Nat)
    (hi : i < funcs.length) :
    (buildRemap pol funcs).getD i i = findCanonical pol funcs i := by
  unfold buildRemap
  simp [List.getD, hi]

/-- Remaps a direct function symbol index through `remap`. -/
def remapSym (remap : List Nat) (sym : Nat) : Nat :=
  remap.getD sym sym

/-- Rewrites direct call / symbol targets in a single instruction through `remap`. -/
def remapInst (remap : List Nat) (inst : IrInst) : IrInst :=
  if inst.op.usesFuncSymInA0 then
    { inst with a0 := remapSym remap inst.a0 }
  else
    inst

/-- Rewrites all direct call targets in function `f` through `remap`. -/
def remapFunc (remap : List Nat) (f : IrFunc) : IrFunc :=
  { f with insts := f.insts.map (remapInst remap) }

/-- FTLC A3 module-wide structural function deduplication: computes the canonical
    remap table and rewrites every function's direct call targets to canonical IDs. -/
def dedupModule (pol : DedupPolicy) (m : List IrFunc) : List IrFunc × List Nat :=
  let remap := buildRemap pol m
  (m.map (remapFunc remap), remap)

theorem remapFunc_preserves_cryptosafe (remap : List Nat) (f : IrFunc) :
    (remapFunc remap f).cryptosafe = f.cryptosafe := rfl

theorem dedupModule_length (pol : DedupPolicy) (m : List IrFunc) :
    (dedupModule pol m).1.length = m.length := by
  simp [dedupModule]

theorem dedupModule_getFunc (pol : DedupPolicy) (m : List IrFunc) (i : Nat)
    (hi : i < m.length) :
    getFunc (dedupModule pol m).1 i = remapFunc (buildRemap pol m) (getFunc m i) := by
  unfold dedupModule getFunc
  simp [List.getD, hi]

theorem dedupModule_preserves_cryptosafe_at (pol : DedupPolicy) (m : List IrFunc) (i : Nat)
    (hi : i < m.length) :
    (getFunc (dedupModule pol m).1 (findCanonical pol m i)).cryptosafe =
      (getFunc m i).cryptosafe := by
  have hcLt := findCanonical_lt pol m i hi
  rw [dedupModule_getFunc pol m (findCanonical pol m i) hcLt, remapFunc_preserves_cryptosafe]
  exact findCanonical_preserves_cryptosafe pol m i


/-! ============================================================================
    Part 7: Fuel-Bounded Module Operational Semantics with DOIT Leakage Traces
            & End-to-End FTLC A3 Composition
    ============================================================================ -/

/-- Microarchitectural DOIT-observable leakage events emitted during execution. -/
inductive LeakEvent where
  | branch       (taken : Bool) : LeakEvent
  | memLoad      (addr : Int)   : LeakEvent
  | memStore     (addr : Int)   : LeakEvent
  | indirectCall (tgt : Nat)    : LeakEvent
  | cryptoWipe                  : LeakEvent
  deriving DecidableEq, Repr

/-- Intra-function execution state (SSA value table, leakage trace, last result). -/
structure EvalState where
  vals    : List Int       := []
  trace   : List LeakEvent := []
  lastVal : Int            := 0
  deriving DecidableEq, Repr

/-- Observable result of evaluating a function in a Low-ZIR module. -/
structure EvalOutcome where
  retVal       : Int
  trace        : List LeakEvent
  isCryptoSafe : Bool
  deriving DecidableEq, Repr

/-- Total SSA value lookup with zero default. -/
def valAt (vals : List Int) (idx : Nat) : Int :=
  vals.getD idx 0

/-- Single-instruction operational semantics parameterized by a callee evaluator. -/
def evalInstStep (evalCall : Nat → List Int → EvalOutcome)
    (st : EvalState) (inst : IrInst) : EvalState :=
  let v0 := valAt st.vals inst.a0
  let v1 := valAt st.vals inst.a1
  let v2 := valAt st.vals inst.a2
  match inst.op with
  | .constI64 =>
    { st with vals := st.vals ++ [inst.imm], lastVal := inst.imm }
  | .param =>
    { st with vals := st.vals ++ [v0], lastVal := v0 }
  | .add =>
    let r := v0 + v1
    { st with vals := st.vals ++ [r], lastVal := r }
  | .sub =>
    let r := v0 - v1
    { st with vals := st.vals ++ [r], lastVal := r }
  | .mul =>
    let r := v0 * v1
    { st with vals := st.vals ++ [r], lastVal := r }
  | .neg =>
    let r := -v0
    { st with vals := st.vals ++ [r], lastVal := r }
  | .select =>
    let r := if v0 != 0 then v1 else v2
    { st with vals := st.vals ++ [r], lastVal := r }
  | .loadI64 =>
    let addr := v0 + inst.imm
    { st with vals := st.vals ++ [addr], trace := st.trace ++ [.memLoad addr], lastVal := addr }
  | .storeI64 =>
    let addr := v0 + inst.imm
    { st with vals := st.vals ++ [0], trace := st.trace ++ [.memStore addr] }
  | .brIf =>
    { st with vals := st.vals ++ [0], trace := st.trace ++ [.branch (v0 != 0)] }
  | .wipe =>
    { st with vals := st.vals ++ [0], trace := st.trace ++ [.cryptoWipe] }
  | .call | .callWord | .tailCall =>
    let cArgs := inst.callArgs.map (valAt st.vals)
    let out := evalCall inst.a0 cArgs
    { vals := st.vals ++ [out.retVal], trace := st.trace ++ out.trace, lastVal := out.retVal }
  | .callIndirect | .tailCallIndirect =>
    { st with vals := st.vals ++ [0], trace := st.trace ++ [.indirectCall inst.a0] }
  | .ret | .retWord =>
    { st with vals := st.vals ++ [v0], lastVal := v0 }
  | _ =>
    { st with vals := st.vals ++ [inst.imm], lastVal := inst.imm }

/-- Fuel-bounded big-step module evaluator returning value, DOIT leakage trace,
    and `@cryptosafe` status. -/
def evalModule (m : List IrFunc) : Nat → Nat → List Int → EvalOutcome
  | 0, fid, _ =>
    let f := getFunc m fid
    { retVal := 0, trace := [], isCryptoSafe := f.cryptosafe }
  | fuel + 1, fid, args =>
    let f := getFunc m fid
    let initSt : EvalState := { vals := args, trace := [], lastVal := 0 }
    let finalSt := f.insts.foldl (evalInstStep (evalModule m fuel)) initSt
    { retVal := finalSt.lastVal, trace := finalSt.trace, isCryptoSafe := f.cryptosafe }

/-- Key simulation lemma for `evalInstStep` under call-target remapping. -/
theorem evalInstStep_remapInst (remap : List Nat)
    (evalCall1 evalCall2 : Nat → List Int → EvalOutcome)
    (hCall : ∀ sym args, evalCall1 (remapSym remap sym) args = evalCall2 sym args)
    (st : EvalState) (inst : IrInst) :
    evalInstStep evalCall1 st (remapInst remap inst) = evalInstStep evalCall2 st inst := by
  unfold remapInst
  cases hop : inst.op <;> simp [IrOp.usesFuncSymInA0, evalInstStep, hop, hCall]

/-- Fold simulation lemma across an entire remapped instruction stream. -/
theorem foldl_evalInstStep_remapInst (remap : List Nat)
    (evalCall1 evalCall2 : Nat → List Int → EvalOutcome)
    (hCall : ∀ sym args, evalCall1 (remapSym remap sym) args = evalCall2 sym args)
    (insts : List IrInst) (st : EvalState) :
    (insts.map (remapInst remap)).foldl (evalInstStep evalCall1) st =
      insts.foldl (evalInstStep evalCall2) st := by
  induction insts generalizing st with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [evalInstStep_remapInst remap evalCall1 evalCall2 hCall st x]
    exact ih _

/-- Helper: `remapSym (buildRemap pol m) fid` on out-of-bounds `fid ≥ m.length` is `fid`. -/
theorem remapSym_buildRemap_ge (pol : DedupPolicy) (m : List IrFunc) (fid : Nat)
    (hge : m.length ≤ fid) :
    remapSym (buildRemap pol m) fid = fid := by
  unfold remapSym buildRemap
  have hlen : ((List.range m.length).map (findCanonical pol m)).length ≤ fid := by
    simpa using hge
  have hget : ((List.range m.length).map (findCanonical pol m))[fid]? = none :=
    List.getElem?_eq_none hlen
  simp [List.getD, hget]

/-- Helper: `getFunc m fid = {}` when `m.length ≤ fid`. -/
theorem getFunc_eq_default_of_ge (m : List IrFunc) (fid : Nat) (hge : m.length ≤ fid) :
    getFunc m fid = {} := by
  unfold getFunc
  have hget : m[fid]? = none := List.getElem?_eq_none hge
  simp [List.getD, hget]

/-- **Master Deduplication Simulation & DOIT Trace-Equivalence Theorem**:
    For every policy `pol`, module `m`, recursion depth `fuel`, function index `fid`,
    and argument vector `args`, evaluating `remapSym (buildRemap pol m) fid` in
    `dedupModule pol m` produces the EXACT same return value, DOIT leakage trace,
    and `@cryptosafe` status as evaluating `fid` in `m`. -/
theorem dedupModule_eval_equiv_all (pol : DedupPolicy) (m : List IrFunc) (fuel : Nat) :
    ∀ (fid : Nat) (args : List Int),
      evalModule (dedupModule pol m).1 fuel (remapSym (buildRemap pol m) fid) args =
        evalModule m fuel fid args := by
  induction fuel with
  | zero =>
    intro fid args
    unfold evalModule
    by_cases hlt : fid < m.length
    · have hrem : remapSym (buildRemap pol m) fid = findCanonical pol m fid :=
        buildRemap_getD pol m fid hlt
      dsimp only
      rw [hrem, dedupModule_preserves_cryptosafe_at pol m fid hlt]
    · have hge : m.length ≤ fid := Nat.le_of_not_lt hlt
      have hge' : (dedupModule pol m).1.length ≤ fid := by
        rw [dedupModule_length]; exact hge
      rw [remapSym_buildRemap_ge pol m fid hge,
          getFunc_eq_default_of_ge (dedupModule pol m).1 fid hge',
          getFunc_eq_default_of_ge m fid hge]
  | succ fuel' ih =>
    intro fid args
    unfold evalModule
    by_cases hlt : fid < m.length
    · have hrem : remapSym (buildRemap pol m) fid = findCanonical pol m fid :=
        buildRemap_getD pol m fid hlt
      have hcLt : findCanonical pol m fid < m.length := findCanonical_lt pol m fid hlt
      rw [hrem, dedupModule_getFunc pol m (findCanonical pol m fid) hcLt]
      have hcs : (remapFunc (buildRemap pol m) (getFunc m (findCanonical pol m fid))).cryptosafe =
          (getFunc m fid).cryptosafe := by
        rw [remapFunc_preserves_cryptosafe]
        exact findCanonical_preserves_cryptosafe pol m fid
      have hinsts : (getFunc m (findCanonical pol m fid)).insts = (getFunc m fid).insts :=
        fnStructEq_insts (findCanonical_structEq pol m fid)
      have hfold :
          (remapFunc (buildRemap pol m) (getFunc m (findCanonical pol m fid))).insts.foldl
            (evalInstStep (evalModule (dedupModule pol m).1 fuel'))
            { vals := args, trace := [], lastVal := 0 } =
          (getFunc m fid).insts.foldl
            (evalInstStep (evalModule m fuel'))
            { vals := args, trace := [], lastVal := 0 } := by
        simp only [remapFunc, hinsts]
        exact foldl_evalInstStep_remapInst (buildRemap pol m)
          (evalModule (dedupModule pol m).1 fuel') (evalModule m fuel') ih
          (getFunc m fid).insts { vals := args, trace := [], lastVal := 0 }
      simp only [hfold, hcs]
    · have hge : m.length ≤ fid := Nat.le_of_not_lt hlt
      have hge' : (dedupModule pol m).1.length ≤ fid := by
        rw [dedupModule_length]; exact hge
      rw [remapSym_buildRemap_ge pol m fid hge,
          getFunc_eq_default_of_ge (dedupModule pol m).1 fid hge',
          getFunc_eq_default_of_ge m fid hge]
      rfl

/-- **In-Bounds Canonical Deduplication Equivalence Corollary**:
    For every `fid < m.length`, evaluating `findCanonical pol m fid` in
    `dedupModule pol m` equals evaluating `fid` in `m`. -/
theorem dedupModule_eval_equiv (pol : DedupPolicy) (m : List IrFunc) (fuel : Nat)
    (fid : Nat) (hLt : fid < m.length) (args : List Int) :
    evalModule (dedupModule pol m).1 fuel (findCanonical pol m fid) args =
      evalModule m fuel fid args := by
  have h := dedupModule_eval_equiv_all pol m fuel fid args
  unfold remapSym at h
  rw [buildRemap_getD pol m fid hLt] at h
  exact h

/-- DOIT constant-time non-interference predicate for function `fid` in module `m`:
    two secret-varying argument vectors `args1, args2` yield identical leakage traces. -/
def DoitNonInterference (m : List IrFunc) (fuel : Nat) (fid : Nat)
    (args1 args2 : List Int) : Prop :=
  (evalModule m fuel fid args1).trace = (evalModule m fuel fid args2).trace

/-- **`@cryptosafe` DOIT Non-Interference Preservation under `fn_dedup`**:
    Deduplicating a module preserves DOIT constant-time non-interference for every
    function `fid < m.length`. -/
theorem dedupModule_preserves_doit_noninterference (pol : DedupPolicy) (m : List IrFunc)
    (fuel fid : Nat) (hLt : fid < m.length) (args1 args2 : List Int)
    (hNi : DoitNonInterference m fuel fid args1 args2) :
    DoitNonInterference (dedupModule pol m).1 fuel (findCanonical pol m fid) args1 args2 := by
  unfold DoitNonInterference at hNi ⊢
  rw [dedupModule_eval_equiv pol m fuel fid hLt args1,
      dedupModule_eval_equiv pol m fuel fid hLt args2]
  exact hNi

/-- **Master End-to-End FTLC A3 Pipeline + Cache + Dedup Composition Theorem**:
    Given a module `m` and a tracked optimization pipeline `tps` whose passes satisfy
    `PassRespectsGate` and `PassEffectSound`, running `runTrackedPipeline` per function
    from `AnalysisSnapshot.empty` followed by `dedupModule pol`:
      1. Produces bit-for-bit identical optimized IR to ungated execution for every function.
      2. Preserves `snapshotValid` for every function's final `AnalysisSnapshot`.
      3. Preserves every `@cryptosafe` function's `cryptosafe` flag across optimization & dedup.
      4. Preserves exact operational semantics & DOIT leakage traces across `dedupModule`. -/
theorem ftlcA3_end_to_end_master_sound (tps : List TrackedPass) (pol : DedupPolicy)
    (m : List IrFunc)
    (hAll : ∀ tp ∈ tps, PassRespectsGate tp.pass ∧ PassEffectSound tp.pass tp.effect) :
    let optPairs := m.map (fun f => runTrackedPipeline tps f AnalysisSnapshot.empty)
    let optMod   := optPairs.map (·.1)
    let ungated  := m.map (runPipelineUngated (tps.map (·.pass)))
    optMod = ungated ∧
    (∀ pair ∈ optPairs, snapshotValid pair.2 pair.1) ∧
    (∀ fid, fid < optMod.length →
      (getFunc (dedupModule pol optMod).1 (findCanonical pol optMod fid)).cryptosafe =
        (getFunc optMod fid).cryptosafe) ∧
    (∀ fuel fid, fid < optMod.length → ∀ args,
      evalModule (dedupModule pol optMod).1 fuel (findCanonical pol optMod fid) args =
        evalModule optMod fuel fid args) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.map_map]
    apply List.map_congr_left
    intro f _
    exact (runTrackedPipeline_sound tps f AnalysisSnapshot.empty hAll (snapshotValid_empty f)).1
  · intro pair hmem
    rcases List.mem_map.mp hmem with ⟨f, _, rfl⟩
    exact (runTrackedPipeline_sound tps f AnalysisSnapshot.empty hAll (snapshotValid_empty f)).2
  · intro fid hLt
    exact dedupModule_preserves_cryptosafe_at pol _ fid hLt
  · intro fuel fid hLt args
    exact dedupModule_eval_equiv pol _ fuel fid hLt args

/-! ============================================================================
    Part 8: Counterexample Refutation Theorems & Executable Positive Witnesses
    ============================================================================ -/

/-- Sample function containing a power-of-2 constant division (`div imm=2`). -/
def fnWithDiv2 : IrFunc :=
  { cryptosafe := false, numBlocks := 1, paramCount := 1
  , insts := [{ op := .div, a0 := 0, a1 := 1, imm := 2 }] }

/-- Counterexample 1: Omitting `hasDivMod` from `constDivModSrPass`'s gate makes
    gated execution strictly diverge from ungated execution (`gatedRun ≠ run`). -/
theorem refute_missing_feature_bit_unsound :
    let brokenPass : OptPass :=
      { constDivModSrPass with gate := { reqMask := bitOf .hasF64, mode := .anyOf } }
    gatedRun brokenPass (computeSummary fnWithDiv2) fnWithDiv2 ≠ brokenPass.run fnWithDiv2 := by
  decide

/-- Sample `@cryptosafe` function containing a power-of-2 division. -/
def fnCryptoSafeDiv2 : IrFunc :=
  { fnWithDiv2 with cryptosafe := true }

/-- Counterexample 2: Dropping `skipCryptoSafe` allows a pass gate to fire on a
    `@cryptosafe` function (violating `@cryptosafe` pass-gate skip invariant). -/
theorem refute_missing_cryptosafe_gate_unsound :
    let unsafeGate : PassGate :=
      { reqMask := bitOf .hasDivMod, mode := .anyOf, skipCryptoSafe := false }
    gateAllows unsafeGate (computeSummary fnCryptoSafeDiv2) = true := by
  decide

/-- Sample 2-block function with a conditional branch. -/
def fnTwoBlockBranch : IrFunc :=
  { cryptosafe := false, numBlocks := 2, paramCount := 1
  , blockRanges := [(0, 1), (1, 1)]
  , insts := [ { op := .brIf, blockId := 0, a0 := 0, a1 := 1, a2 := 1 }
             , { op := .ret,  blockId := 1, a0 := 0 } ] }

/-- Sample CFG-mutating pass that rewrites `brIf` target from block `1` to block `0`. -/
def cfgMutatingPass : OptPass :=
  { name := "cfg_mutator"
  , gate := { reqMask := bitOf .hasBranch, mode := .anyOf }
  , run  := fun f => { f with insts := f.insts.map (fun i =>
      if i.op == .brIf then { i with a1 := 0 } else i) } }

/-- Counterexample 3: Failing to invalidate `domTree` on a CFG-mutating pass
    (using `peephole` instead of `cfgRewrite`) leaves a stale snapshot (`¬ snapshotValid`). -/
theorem refute_stale_domtree_without_cfg_invalidation :
    let snap0 := (getOrCompute AnalysisSnapshot.empty .domTree fnTwoBlockBranch).2
    let snapBad := invalidateSnapshot snap0 MutationEffect.peephole
    ¬ snapshotValid snapBad (cfgMutatingPass.run fnTwoBlockBranch) := by
  dsimp only
  intro hvalid
  have hlook : (invalidateSnapshot
      (getOrCompute AnalysisSnapshot.empty .domTree fnTwoBlockBranch).2
      MutationEffect.peephole).lookup .domTree =
      some (computeDomTree fnTwoBlockBranch) := rfl
  have heq := hvalid .domTree (computeDomTree fnTwoBlockBranch) hlook
  have hne : computeDomTree fnTwoBlockBranch ≠
      computeDomTree (cfgMutatingPass.run fnTwoBlockBranch) := by decide
  exact hne heq

/-- Counterexample 4: Failing to invalidate `useCounts` on an operand-mutating pass
    leaves a stale snapshot (`¬ snapshotValid`). -/
theorem refute_stale_usecounts_without_operand_invalidation :
    let snap0 := (getOrCompute AnalysisSnapshot.empty .useCounts fnTwoBlockBranch).2
    let snapBad := invalidateSnapshot snap0 MutationEffect.none
    ¬ snapshotValid snapBad (cfgMutatingPass.run fnTwoBlockBranch) := by
  dsimp only
  intro hvalid
  have hlook : (invalidateSnapshot
      (getOrCompute AnalysisSnapshot.empty .useCounts fnTwoBlockBranch).2
      MutationEffect.none).lookup .useCounts =
      some (computeUseCounts fnTwoBlockBranch) := rfl
  have heq := hvalid .useCounts (computeUseCounts fnTwoBlockBranch) hlook
  have hne : computeUseCounts fnTwoBlockBranch ≠
      computeUseCounts (cfgMutatingPass.run fnTwoBlockBranch) := by decide
  exact hne heq

/-- Counterexample 5: Ignoring `cryptosafe` in structural dedup would merge a
    `@cryptosafe` function with a public function, whereas `fnStructEq` rejects it. -/
theorem refute_cross_cryptosafe_merge_unsound :
    fnStructEq fnWithDiv2 fnCryptoSafeDiv2 = false ∧
    canDedup DedupPolicy.exactMatch fnWithDiv2 fnCryptoSafeDiv2 = false ∧
    canDedup DedupPolicy.strict fnWithDiv2 fnCryptoSafeDiv2 = false := by
  decide

/-- Counterexample 6: A naive fingerprint-only check using truncated 1-bit hash
    collides on distinct functions (`add` vs `sub`), whereas `bucketedCanDedup`
    rejects the collision fail-closed. -/
theorem refute_fingerprint_only_collision_unsound :
    let fAdd : IrFunc := { insts := [{ op := .add, a0 := 0, a1 := 1 }] }
    let fSub : IrFunc := { insts := [{ op := .sub, a0 := 0, a1 := 1 }] }
    (fAdd.insts.length == fSub.insts.length) = true ∧
    bucketedCanDedup DedupPolicy.exactMatch fAdd fSub = false := by
  decide

/-! ### Kernel-Checked Executable Positive Witnesses (`decide`) -/

/-- Rich multi-feature sample function (f64, memLoad, directCall, select, bitwise, backEdge). -/
def sampleMultiFeatureFn : IrFunc :=
  { cryptosafe := false, numBlocks := 2, paramCount := 2
  , blockRanges := [(0, 4), (4, 2)]
  , insts :=
      [ { op := .fadd, ty := .f64, blockId := 0, a0 := 0, a1 := 1 }
      , { op := .loadI64, blockId := 0, a0 := 0, imm := 8 }
      , { op := .call, blockId := 0, a0 := 0, callArgs := [0] }
      , { op := .select, blockId := 0, a0 := 0, a1 := 1, a2 := 2 }
      , { op := .bxor, blockId := 1, a0 := 1, a1 := 1 }
      , { op := .jmp, blockId := 1, a0 := 0 } ] }

/-- Witness 1: Single-scan `computeSummary` computes exact feature bits, `opCount`,
    `callCount`, and `scanStepCount = insts.length`. -/
theorem witness_single_scan_summary_exact :
    let s := computeSummary sampleMultiFeatureFn
    hasBit s.mask .hasF64 = true ∧
    hasBit s.mask .hasMemLoad = true ∧
    hasBit s.mask .hasDirectCall = true ∧
    hasBit s.mask .hasSelect = true ∧
    hasBit s.mask .hasBitwise = true ∧
    hasBit s.mask .hasMultiBlock = true ∧
    hasBit s.mask .hasBackEdge = true ∧
    hasBit s.mask .hasDivMod = false ∧
    hasBit s.mask .hasMemStore = false ∧
    s.opCount = 6 ∧
    s.callCount = 1 ∧
    scanStepCount sampleMultiFeatureFn = 6 := by
  decide

/-- Witness 2: Gated execution skips `constDivModSrPass` and `storeSinkPass` on
    `sampleMultiFeatureFn` while activating `bitwiseIdiomPass`, matching ungated execution. -/
theorem witness_gated_skip_and_activate :
    let s := computeSummary sampleMultiFeatureFn
    gateAllows constDivModSrPass.gate s = false ∧
    gateAllows storeSinkPass.gate s = false ∧
    gateAllows bitwiseIdiomPass.gate s = true ∧
    runPipelineGated ftlcA3CorePipeline sampleMultiFeatureFn =
      runPipelineUngated ftlcA3CorePipeline sampleMultiFeatureFn := by
  decide

/-- Witness 3: Conjunctive `storeSinkPass` gate (`allOf`: `hasMemStore && hasMultiBlock`,
    `minBlocks = 2`) skips 1-block store functions and activates on 2-block store functions. -/
theorem witness_conjunctive_store_sink_gate :
    let f1 : IrFunc := { numBlocks := 1, insts := [{ op := .storeI64, imm := -1 }] }
    let f2 : IrFunc := { numBlocks := 2, insts := [{ op := .storeI64, imm := -1 }] }
    gateAllows storeSinkPass.gate (computeSummary f1) = false ∧
    gateAllows storeSinkPass.gate (computeSummary f2) = true ∧
    gatedRun storeSinkPass (computeSummary f1) f1 = f1 ∧
    gatedRun storeSinkPass (computeSummary f2) f2 = storeSinkPass.run f2 := by
  decide

/-- Witness 4: `@cryptosafe` function is skipped verbatim by the entire 8-pass pipeline. -/
theorem witness_cryptosafe_pipeline_invariant :
    let fCs : IrFunc := { sampleMultiFeatureFn with cryptosafe := true }
    runPipelineGated ftlcA3CorePipeline fCs = fCs := by
  decide

/-- Witness 5: `invalidateSnapshot` under `peephole` clears `summary`, `useCounts`,
    `liveness`, `secretTaint`, increments `epoch`, and preserves `cfgPreds` & `domTree`. -/
theorem witness_snapshot_peephole_preserves_cfg_dom :
    let s1 := (getOrCompute AnalysisSnapshot.empty .summary fnTwoBlockBranch).2
    let s2 := (getOrCompute s1 .cfgPreds fnTwoBlockBranch).2
    let s3 := (getOrCompute s2 .domTree fnTwoBlockBranch).2
    let s4 := (getOrCompute s3 .useCounts fnTwoBlockBranch).2
    let s5 := invalidateSnapshot s4 MutationEffect.peephole
    s5.epoch = 1 ∧
    s5.cachedSummary = none ∧
    s5.cachedUseCounts = none ∧
    s5.cachedCfgPreds = some (computeCfgPreds fnTwoBlockBranch) ∧
    s5.cachedDomTree = some (computeDomTree fnTwoBlockBranch) := by
  decide

/-- Witness 6: Gated-out `runTrackedPass` preserves `epoch = 0` and all cached entries. -/
theorem witness_snapshot_noop_zero_invalidation :
    let tp : TrackedPass := { pass := constDivModSrPass, effect := MutationEffect.peephole }
    let s1 := (getOrCompute AnalysisSnapshot.empty .cfgPreds sampleMultiFeatureFn).2
    let res := runTrackedPass tp sampleMultiFeatureFn s1
    res.1 = sampleMultiFeatureFn ∧
    res.2.epoch = 0 ∧
    res.2.cachedCfgPreds = some (computeCfgPreds sampleMultiFeatureFn) ∧
    res.2.cachedSummary = some (computeSummary sampleMultiFeatureFn) := by
  decide

/-- Sample 4-function module with:
    - f0, f1: identical public helper functions (`add + loadI64 + ret`)
    - f2, f3: identical `@cryptosafe` functions (`wipe + add + ret`) -/
def sampleDedupModule : List IrFunc :=
  let pubFn : IrFunc :=
    { cryptosafe := false, numBlocks := 1, paramCount := 2
    , insts := [ { op := .add, a0 := 0, a1 := 1 }
               , { op := .loadI64, a0 := 2, imm := 4 }
               , { op := .ret, a0 := 3 } ] }
  let csFn : IrFunc :=
    { cryptosafe := true, numBlocks := 1, paramCount := 2
    , insts := [ { op := .wipe }
               , { op := .add, a0 := 0, a1 := 1, secret := true }
               , { op := .ret, a0 := 3 } ] }
  [pubFn, pubFn, csFn, csFn]

/-- Witness 7: Under `DedupPolicy.strict`, identical public functions merge (`1 ↦ 0`),
    while identical `@cryptosafe` functions stay isolated (`2 ↦ 2, 3 ↦ 3`).
    Under `DedupPolicy.exactMatch`, identical `@cryptosafe` functions merge (`3 ↦ 2`)
    while never cross-merging with public functions. -/
theorem witness_dedup_strict_and_exact_cryptosafe :
    buildRemap DedupPolicy.strict sampleDedupModule = [0, 0, 2, 3] ∧
    buildRemap DedupPolicy.exactMatch sampleDedupModule = [0, 0, 2, 2] := by
  decide

/-- Witness 8: Operational evaluation & DOIT leakage-trace equivalence across `dedupModule`
    on a caller calling duplicate public function `1` and `@cryptosafe` function `3`. -/
theorem witness_dedup_eval_and_trace_equiv :
    let caller : IrFunc :=
      { cryptosafe := false, numBlocks := 1, paramCount := 2
      , insts := [ { op := .call, a0 := 1, callArgs := [0, 1] }
                 , { op := .call, a0 := 3, callArgs := [0, 1] }
                 , { op := .add, a0 := 2, a1 := 3 }
                 , { op := .ret, a0 := 4 } ] }
    let mod := sampleDedupModule ++ [caller]
    let dStrict := (dedupModule DedupPolicy.strict mod).1
    let dExact  := (dedupModule DedupPolicy.exactMatch mod).1
    evalModule dStrict 4 (findCanonical DedupPolicy.strict mod 4) [10, 20] =
      evalModule mod 4 4 [10, 20] ∧
    evalModule dExact 4 (findCanonical DedupPolicy.exactMatch mod 4) [10, 20] =
      evalModule mod 4 4 [10, 20] ∧
    (evalModule mod 4 4 [10, 20]).retVal = 64 := by
  decide

end ZedVerify.FtlcA3PassGateSummaryAndFnDedupSound
