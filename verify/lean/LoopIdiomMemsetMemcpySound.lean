/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Counted-Loop Idiom Recognition & Lowering to Bulk `memset`, `strided_fill`,
  `memcpy`, `popcnt`, `rot`, and `unroll_2x` Primitives
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/LoopIdiomMemsetMemcpySound.lean
  Mirrors:
    - `zed/backend/x64_full/loop_idioms.zed` (`X64_LOOP_IDIOM`, `CFG_BLK`, `LOPC`,
      `has_counted_loop_cfg`, `body_is_call_free`, `x64_detect_const_fill`,
      `x64_detect_strided_fill`, `x64_detect_block_copy`, `x64_detect_unroll_2x`,
      `x64_emit_const_fill_vmovdqu`, `x64_emit_strided_fill_4x`,
      `x64_emit_block_copy_xmm`, `x64_emit_unroll_2x`, former match_canonical_fill (removed/refactored),
      `x64_try_loop_idiom_unit`)
    - `zed/backend/arm64_full/loop_idioms.zed` (`A64_LOOP_IDIOM`, `ALOP`,
      `arm64_detect_const_fill`, `arm64_detect_strided_fill`,
      `arm64_detect_block_copy`, `arm64_detect_unroll_2x`,
      `arm64_emit_const_fill_stp`, `arm64_emit_strided_fill_4x`,
      `arm64_emit_block_copy_ldp_stp`, `arm64_emit_unroll_2x`)
    - `zed/backend/x64_full/loop_idioms_simd.zed`

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Word/Byte Memory Model, Register File, Disjoint Ranges & Non-Overlap Algebra
    Part 2 — Counted-Loop IR, Canonical 4-Block CFG & Recognizer Guards (`loop_idioms*.zed`)
    Part 3 — Bulk `memset` (AVX2 32B / ARM64 16B) & 4x Strided Fill Soundness,
             Empty/Odd Trip-Count Handling & Frame Preservation
    Part 4 — Bulk `memcpy` (SSE2 16B / ARM64 `ldp`/`stp` / AVX2 32B), Non-Overlap
             Guards (`DisjointRanges` & `ForwardCopySafe`), & Element-Wise Equivalence
    Part 5 — Pure `popcnt` Loop Idioms (64-Step Shift-Test, Brian Kernighan Clear-LSB,
             & Chunked Array Popcnt Reduction)
    Part 6 — Pure `rot` Loop Idioms (Counted 1-Bit `rotl`/`rotr` to Bulk `rotateLeft`/
             `rotateRight` mod 64, Invertibility, Popcnt Invariance, & Chunked Array Rot)
    Part 7 — 2x Pure ALU Unrolling, Unified Small-Step Operational Semantics,
             Determinism, Progress, Preservation, & Master End-to-End Pass Soundness
    Part 8 — Explicit Negative-Control Counterexample Theorems (`¬ ...`),
             Kernel-Checked Executable Witnesses (`rfl`/`decide`), & Kernel Audits

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/LoopIdiomMemsetMemcpySound.lean
-/

namespace ZedVerify.LoopIdiomMemsetMemcpySound

/-! ============================================================================
    Part 1: Word/Byte Memory Model, Register File, Disjoint Ranges & Non-Overlap
    ============================================================================ -/

/-- 64-bit machine word (matching `i64` / 8-byte word granularity in `loop_idioms.zed`). -/
abbrev Word := BitVec 64

/-- Word-indexed linear memory (`Nat` word index -> 64-bit word).
    Byte address `addr` with 8-byte alignment (`addr % 8 = 0`) maps to word `addr / 8`. -/
abbrev Mem := Nat → Word

/-- General-purpose register identifier (`0..15` on x64, `0..30` on ARM64). -/
abbrev RegId := Nat

/-- Register file mapping register IDs to 64-bit words. -/
abbrev RegFile := RegId → Word

/-- Word-size and vector-chunk constants matching `LOPC` / `ALOP` in `loop_idioms.zed`. -/
def WORD_BYTES : Nat := 8
def VEC16_BYTES : Nat := 16
def VEC32_BYTES : Nat := 32
def CHUNK_2X : Nat := 2
def CHUNK_4X : Nat := 4
def MAX_STRIDE_BYTES : Nat := 1024
def MAX_STRIDE_WORDS : Nat := 128
def MAX_UNROLL_BODY : Nat := 8

/-- Alignment predicate for 8-byte word addresses. -/
def Aligned8 (byteAddr : Nat) : Prop := byteAddr % WORD_BYTES = 0

/-- Valid byte stride predicate matching `x64_detect_strided_fill`:
    `8 ≤ strideBytes ≤ 1024` and `strideBytes % 8 = 0`. -/
def ValidByteStride (strideBytes : Nat) : Prop :=
  WORD_BYTES ≤ strideBytes ∧ strideBytes ≤ MAX_STRIDE_BYTES ∧ strideBytes % WORD_BYTES = 0

/-- Valid word stride predicate (`1 ≤ stride ≤ 128`). -/
def ValidWordStride (stride : Nat) : Prop :=
  1 ≤ stride ∧ stride ≤ MAX_STRIDE_WORDS

theorem validByteStride_iff_wordStride (s : Nat) :
    ValidByteStride s ↔ ∃ w, ValidWordStride w ∧ s = w * WORD_BYTES := by
  constructor
  · intro ⟨hlo, hhi, hmod⟩
    refine ⟨s / WORD_BYTES, ?_, ?_⟩
    · constructor <;> simp [WORD_BYTES, MAX_STRIDE_BYTES, MAX_STRIDE_WORDS] at * <;> omega
    · simp [WORD_BYTES] at * ; omega
  · rintro ⟨w, ⟨hlo, hhi⟩, rfl⟩
    simp [ValidByteStride, WORD_BYTES, MAX_STRIDE_BYTES, MAX_STRIDE_WORDS] at *
    omega

/-- Single-word memory write. -/
def writeWord (m : Mem) (idx : Nat) (v : Word) : Mem :=
  fun i => if i = idx then v else m i

@[simp]
theorem writeWord_eq (m : Mem) (idx : Nat) (v : Word) :
    writeWord m idx v idx = v := by
  simp [writeWord]

theorem writeWord_ne (m : Mem) (idx j : Nat) (v : Word) (h : j ≠ idx) :
    writeWord m idx v j = m j := by
  simp [writeWord, h]

theorem writeWord_overwrite (m : Mem) (idx : Nat) (v1 v2 : Word) :
    writeWord (writeWord m idx v1) idx v2 = writeWord m idx v2 := by
  funext i
  by_cases h : i = idx
  · simp [writeWord, h]
  · simp [writeWord, h]

theorem writeWord_comm (m : Mem) (i1 i2 : Nat) (v1 v2 : Word) (hne : i1 ≠ i2) :
    writeWord (writeWord m i1 v1) i2 v2 = writeWord (writeWord m i2 v2) i1 v1 := by
  funext i
  by_cases h1 : i = i1
  · simp [writeWord, h1, hne]
  · by_cases h2 : i = i2
    · simp [writeWord, h2, Ne.symm hne]
    · simp [writeWord, h1, h2]

/-- Single-register update. -/
def writeReg (rf : RegFile) (r : RegId) (v : Word) : RegFile :=
  fun x => if x = r then v else rf x

@[simp]
theorem writeReg_eq (rf : RegFile) (r : RegId) (v : Word) :
    writeReg rf r v r = v := by
  simp [writeReg]

theorem writeReg_ne (rf : RegFile) (r1 r2 : RegId) (v : Word) (h : r2 ≠ r1) :
    writeReg rf r1 v r2 = rf r2 := by
  simp [writeReg, h]

/-- Contiguous half-open word range `[base, base + cnt)`. -/
def InRange (base cnt i : Nat) : Prop :=
  base ≤ i ∧ i < base + cnt

/-- Decidable check for `InRange`. -/
def inRangeBool (base cnt i : Nat) : Bool :=
  decide (base ≤ i ∧ i < base + cnt)

theorem inRangeBool_eq_true (base cnt i : Nat) :
    inRangeBool base cnt i = true ↔ InRange base cnt i := by
  simp [inRangeBool, InRange]

theorem not_inRange_zero (base i : Nat) : ¬ InRange base 0 i := by
  intro ⟨h1, h2⟩
  omega

/-- Strided index membership: `i = base + k * stride` for some `k < cnt`. -/
def InStridedRange (base cnt stride i : Nat) : Prop :=
  ∃ k, k < cnt ∧ i = base + k * stride

theorem inStridedRange_unit (base cnt i : Nat) :
    InStridedRange base cnt 1 i ↔ InRange base cnt i := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨by omega, by omega⟩
  · intro ⟨hlo, hhi⟩
    exact ⟨i - base, by omega, by omega⟩

theorem not_inStridedRange_zero (base stride i : Nat) :
    ¬ InStridedRange base 0 stride i := by
  rintro ⟨k, hk, _⟩
  omega

/-- Strictly non-overlapping contiguous ranges `[a, a + cnt)` and `[b, b + cnt)`. -/
def DisjointRanges (a b cnt : Nat) : Prop :=
  a + cnt ≤ b ∨ b + cnt ≤ a

/-- Decidable non-overlap check (runtime / static alias guard). -/
def disjointRangesBool (a b cnt : Nat) : Bool :=
  decide (a + cnt ≤ b ∨ b + cnt ≤ a)

theorem disjointRangesBool_iff (a b cnt : Nat) :
    disjointRangesBool a b cnt = true ↔ DisjointRanges a b cnt := by
  simp [disjointRangesBool, DisjointRanges]

theorem disjointRanges_symm {a b cnt : Nat} (h : DisjointRanges a b cnt) :
    DisjointRanges b a cnt := by
  rcases h with h1 | h2
  · exact Or.inr h1
  · exact Or.inl h2

theorem disjointRanges_zero (a b : Nat) : DisjointRanges a b 0 := by
  unfold DisjointRanges
  omega

theorem disjointRanges_no_common_elem {a b cnt i : Nat}
    (h : DisjointRanges a b cnt) (ha : InRange a cnt i) (hb : InRange b cnt i) : False := by
  unfold InRange at ha hb
  rcases h with h1 | h2 <;> omega

theorem disjointRanges_subrange {a b cnt cnt' : Nat}
    (h : DisjointRanges a b cnt) (hle : cnt' ≤ cnt) : DisjointRanges a b cnt' := by
  rcases h with h1 | h2
  · left; omega
  · right; omega

theorem disjointRanges_shift {a b cnt k : Nat}
    (h : DisjointRanges a b (k + cnt)) : DisjointRanges (a + k) (b + k) cnt := by
  rcases h with h1 | h2
  · left; omega
  · right; omega

/-- Forward-copy safety predicate: `dst ≤ src ∨ src + cnt ≤ dst`.
    Weaker than `DisjointRanges` (allows `dst ≤ src` overlap), yet still sufficient
    for forward sequential copy AND load-before-store chunked copy! -/
def ForwardCopySafe (dst src cnt : Nat) : Prop :=
  dst ≤ src ∨ src + cnt ≤ dst

theorem disjointRanges_implies_forwardCopySafe {dst src cnt : Nat}
    (h : DisjointRanges dst src cnt) : ForwardCopySafe dst src cnt := by
  rcases h with h1 | h2
  · left; omega
  · right; omega

theorem forwardCopySafe_shift {dst src cnt k : Nat}
    (h : ForwardCopySafe dst src (k + cnt)) : ForwardCopySafe (dst + k) (src + k) cnt := by
  rcases h with h1 | h2
  · left; omega
  · right; omega

theorem forwardCopySafe_zero (dst src : Nat) : ForwardCopySafe dst src 0 := by
  unfold ForwardCopySafe
  omega

/-! ============================================================================
    Part 2: Counted-Loop IR, Canonical 4-Block CFG & Recognizer Guards
    ============================================================================ -/

/-- Host CPU ISA feature flags matching `isa_tiers.FEAT`. -/
structure FeatureSet where
  hasSSE2 : Bool := false
  hasAVX2 : Bool := false
  hasPOPCNT : Bool := false
  hasBMI2 : Bool := false
  hasNEON : Bool := false
  deriving DecidableEq, Repr

/-- Target architecture backend selector (`x64_full` vs `arm64_full`). -/
inductive TargetArch where
  | x64
  | arm64
  deriving DecidableEq, Repr

/-- Pure straight-line ALU opcodes eligible for `unroll_2x` (`UNROLL_ALU_OP` in `loop_idioms.zed`). -/
inductive PureAluOp where
  | addImm (imm : Word)
  | subImm (imm : Word)
  | xorImm (imm : Word)
  | andImm (imm : Word)
  deriving DecidableEq, Repr

/-- Execute a single pure ALU operation on an accumulator register. -/
def evalPureAluOp (op : PureAluOp) (acc : Word) : Word :=
  match op with
  | .addImm imm => acc + imm
  | .subImm imm => acc - imm
  | .xorImm imm => acc ^^^ imm
  | .andImm imm => acc &&& imm

/-- Execute a list of pure ALU body instructions sequentially. -/
def evalPureAluBody (ops : List PureAluOp) (acc : Word) : Word :=
  ops.foldl (fun a op => evalPureAluOp op a) acc

theorem evalPureAluBody_nil (acc : Word) : evalPureAluBody [] acc = acc := rfl

theorem evalPureAluBody_append (ops1 ops2 : List PureAluOp) (acc : Word) :
    evalPureAluBody (ops1 ++ ops2) acc = evalPureAluBody ops2 (evalPureAluBody ops1 acc) := by
  simp [evalPureAluBody, List.foldl_append]

/-- Abstract loop-body instruction kinds for CFG/purity inspection. -/
inductive LoopBodyOp where
  | constI64 (imm : Word)
  | loadI64 (baseReg : RegId)
  | storeI64 (baseReg : RegId) (valReg : RegId)
  | addPtr (reg : RegId) (strideBytes : Nat)
  | pureAlu (op : PureAluOp)
  | bitTestShift
  | clearLowestBit
  | rotLeft1
  | rotRight1
  | call
  | callIndirect
  | callWord
  | wipe
  deriving DecidableEq, Repr

/-- Predicate matching `body_is_call_free` in `loop_idioms.zed`:
    rejects `call`, `call_indirect`, `call_word`, and secret `wipe` barriers. -/
def isCallOrWipe : LoopBodyOp → Bool
  | .call => true
  | .callIndirect => true
  | .callWord => true
  | .wipe => true
  | _ => false

def bodyIsCallFree (body : List LoopBodyOp) : Bool :=
  body.all (fun op => !isCallOrWipe op)

theorem bodyIsCallFree_iff (body : List LoopBodyOp) :
    bodyIsCallFree body = true ↔ ∀ op ∈ body, isCallOrWipe op = false := by
  simp [bodyIsCallFree, List.all_eq_true]

/-- Canonical 4-block counted-loop CFG (`entry=0`, `header=1`, `body=2`, `exit=3`)
    mirroring `CFG_BLK` and `has_counted_loop_cfg` in `loop_idioms.zed`. -/
structure CountedLoopCfg where
  numBlocks : Nat
  headerBrTrue : Nat
  headerBrFalse : Nat
  bodyBackedge : Nat
  bodyOps : List LoopBodyOp
  cryptosafe : Bool
  features : FeatureSet
  deriving DecidableEq, Repr

def CFG_ENTRY : Nat := 0
def CFG_HEADER : Nat := 1
def CFG_BODY : Nat := 2
def CFG_EXIT : Nat := 3
def CFG_MIN_BLOCKS : Nat := 4

/-- Mirrors `has_counted_loop_cfg` in `x64_full/loop_idioms.zed` and `arm64_full/loop_idioms.zed`. -/
def hasCountedLoopCfg (cfg : CountedLoopCfg) : Bool :=
  !cfg.cryptosafe &&
  decide (cfg.numBlocks ≥ CFG_MIN_BLOCKS) &&
  decide (cfg.headerBrTrue = CFG_BODY) &&
  decide (cfg.headerBrFalse = CFG_EXIT) &&
  decide (cfg.bodyBackedge = CFG_HEADER) &&
  decide (cfg.bodyOps.length ≥ 1)

theorem hasCountedLoopCfg_not_cryptosafe {cfg : CountedLoopCfg}
    (h : hasCountedLoopCfg cfg = true) : cfg.cryptosafe = false := by
  simp [hasCountedLoopCfg] at h
  exact h.1.1.1.1.1

theorem hasCountedLoopCfg_false_of_cryptosafe {cfg : CountedLoopCfg}
    (hc : cfg.cryptosafe = true) : hasCountedLoopCfg cfg = false := by
  simp [hasCountedLoopCfg, hc]

/-- Pairwise distinctness of a list of register IDs (matching `regs_ok` in `loop_idioms.zed`). -/
def regsDistinct : List RegId → Bool
  | [] => true
  | r :: rs => !rs.contains r && regsDistinct rs

theorem regsDistinct_pair (r1 r2 : RegId) :
    regsDistinct [r1, r2] = true ↔ r1 ≠ r2 := by
  simp [regsDistinct]

theorem regsDistinct_triple (r1 r2 r3 : RegId) :
    regsDistinct [r1, r2, r3] = true ↔ r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 := by
  simp [regsDistinct, and_assoc]

theorem regsDistinct_quad (r1 r2 r3 r4 : RegId) :
    regsDistinct [r1, r2, r3, r4] = true ↔
      r1 ≠ r2 ∧ r1 ≠ r3 ∧ r1 ≠ r4 ∧ r2 ≠ r3 ∧ r2 ≠ r4 ∧ r3 ≠ r4 := by
  simp [regsDistinct, and_assoc]

/-- Recognized loop-idiom lowering plans covering `memset`, `strided_fill`, `memcpy`,
    `popcnt`, `rot`, and `unroll_2x`. -/
inductive LoopIdiomPlan where
  | memsetPlan (chunk : Nat) (dstReg cntReg scratchReg : RegId) (val : Word) (isZero : Bool)
  | stridedFill4xPlan (dstReg cntReg valReg : RegId) (strideWords : Nat)
  | memcpyPlan (chunk : Nat) (dstReg srcReg cntReg scratchReg : RegId)
  | popcntScalarPlan (srcReg accReg : RegId)
  | popcntArrayPlan (chunk : Nat) (srcReg cntReg accReg : RegId)
  | rotLeftScalarPlan (valReg cntReg : RegId)
  | rotRightScalarPlan (valReg cntReg : RegId)
  | rotLeftArrayPlan (chunk : Nat) (dstReg srcReg cntReg : RegId) (shift : Nat)
  | unroll2xPlan (cntReg accReg : RegId) (bodyOps : List PureAluOp)
  deriving DecidableEq, Repr

/-- Recognizer for `memset` (constant fill): AVX2 4-word on x64, 2-word `stp` on ARM64. -/
def detectMemset (arch : TargetArch) (cfg : CountedLoopCfg)
    (dstReg cntReg scratchReg : RegId) (val : Word) : Option LoopIdiomPlan :=
  let featOk := match arch with
    | .x64 => cfg.features.hasAVX2
    | .arm64 => true
  let chunk := match arch with
    | .x64 => CHUNK_4X
    | .arm64 => CHUNK_2X
  if featOk && hasCountedLoopCfg cfg && bodyIsCallFree cfg.bodyOps &&
     regsDistinct [dstReg, cntReg, scratchReg] then
    some (.memsetPlan chunk dstReg cntReg scratchReg val (val == 0#64))
  else
    none

/-- Recognizer for 4x-unrolled strided fill (`strideBytes` in `8..=1024`, multiple of 8). -/
def detectStridedFill4x (cfg : CountedLoopCfg)
    (dstReg cntReg valReg : RegId) (strideBytes : Nat) : Option LoopIdiomPlan :=
  if hasCountedLoopCfg cfg && bodyIsCallFree cfg.bodyOps &&
     regsDistinct [dstReg, cntReg, valReg] &&
     decide (WORD_BYTES ≤ strideBytes ∧ strideBytes ≤ MAX_STRIDE_BYTES ∧
             strideBytes % WORD_BYTES = 0) then
    some (.stridedFill4xPlan dstReg cntReg valReg (strideBytes / WORD_BYTES))
  else
    none

/-- Recognizer for `memcpy` (unit-stride block copy): requires SSE2 (x64) or ARM64,
    distinct registers, call-free canonical loop, and explicit non-overlap proof at call site. -/
def detectMemcpy (arch : TargetArch) (cfg : CountedLoopCfg)
    (dstReg srcReg cntReg scratchReg : RegId) : Option LoopIdiomPlan :=
  let featOk := match arch with
    | .x64 => cfg.features.hasSSE2
    | .arm64 => true
  let chunk := match arch with
    | .x64 => if cfg.features.hasAVX2 then CHUNK_4X else CHUNK_2X
    | .arm64 => CHUNK_2X
  if featOk && hasCountedLoopCfg cfg && bodyIsCallFree cfg.bodyOps &&
     regsDistinct [dstReg, srcReg, cntReg, scratchReg] then
    some (.memcpyPlan chunk dstReg srcReg cntReg scratchReg)
  else
    none

/-- Recognizer for pure scalar `popcnt` counted loop. -/
def detectPopcntScalar (cfg : CountedLoopCfg) (srcReg accReg : RegId) : Option LoopIdiomPlan :=
  if cfg.features.hasPOPCNT && hasCountedLoopCfg cfg && bodyIsCallFree cfg.bodyOps &&
     regsDistinct [srcReg, accReg] then
    some (.popcntScalarPlan srcReg accReg)
  else
    none

/-- Recognizer for pure scalar `rotl` / `rotr` counted loop. -/
def detectRotScalar (isLeft : Bool) (cfg : CountedLoopCfg)
    (valReg cntReg : RegId) : Option LoopIdiomPlan :=
  if hasCountedLoopCfg cfg && bodyIsCallFree cfg.bodyOps &&
     regsDistinct [valReg, cntReg] then
    some (if isLeft then .rotLeftScalarPlan valReg cntReg else .rotRightScalarPlan valReg cntReg)
  else
    none

/-- Recognizer for 2x pure ALU straight-line counted-loop unrolling (`1 ≤ body.length ≤ 8`). -/
def detectUnroll2x (cfg : CountedLoopCfg) (cntReg accReg : RegId)
    (aluOps : List PureAluOp) : Option LoopIdiomPlan :=
  if hasCountedLoopCfg cfg && bodyIsCallFree cfg.bodyOps &&
     regsDistinct [cntReg, accReg] &&
     decide (1 ≤ aluOps.length ∧ aluOps.length ≤ MAX_UNROLL_BODY) then
    some (.unroll2xPlan cntReg accReg aluOps)
  else
    none

/-- Every recognizer rejects `cryptosafe` functions fail-closed. -/
theorem detectMemset_rejects_cryptosafe (arch : TargetArch) (cfg : CountedLoopCfg)
    (dstReg cntReg scratchReg : RegId) (val : Word) (hc : cfg.cryptosafe = true) :
    detectMemset arch cfg dstReg cntReg scratchReg val = none := by
  simp [detectMemset, hasCountedLoopCfg_false_of_cryptosafe hc]

theorem detectStridedFill4x_rejects_cryptosafe (cfg : CountedLoopCfg)
    (dstReg cntReg valReg : RegId) (s : Nat) (hc : cfg.cryptosafe = true) :
    detectStridedFill4x cfg dstReg cntReg valReg s = none := by
  simp [detectStridedFill4x, hasCountedLoopCfg_false_of_cryptosafe hc]

theorem detectMemcpy_rejects_cryptosafe (arch : TargetArch) (cfg : CountedLoopCfg)
    (dstReg srcReg cntReg scratchReg : RegId) (hc : cfg.cryptosafe = true) :
    detectMemcpy arch cfg dstReg srcReg cntReg scratchReg = none := by
  simp [detectMemcpy, hasCountedLoopCfg_false_of_cryptosafe hc]

theorem detectPopcntScalar_rejects_cryptosafe (cfg : CountedLoopCfg)
    (srcReg accReg : RegId) (hc : cfg.cryptosafe = true) :
    detectPopcntScalar cfg srcReg accReg = none := by
  simp [detectPopcntScalar, hasCountedLoopCfg_false_of_cryptosafe hc]

theorem detectRotScalar_rejects_cryptosafe (isLeft : Bool) (cfg : CountedLoopCfg)
    (valReg cntReg : RegId) (hc : cfg.cryptosafe = true) :
    detectRotScalar isLeft cfg valReg cntReg = none := by
  simp [detectRotScalar, hasCountedLoopCfg_false_of_cryptosafe hc]

theorem detectUnroll2x_rejects_cryptosafe (cfg : CountedLoopCfg)
    (cntReg accReg : RegId) (ops : List PureAluOp) (hc : cfg.cryptosafe = true) :
    detectUnroll2x cfg cntReg accReg ops = none := by
  simp [detectUnroll2x, hasCountedLoopCfg_false_of_cryptosafe hc]

/-! ============================================================================
    Part 3: Bulk `memset` (AVX2 32B / ARM64 16B) & 4x Strided Fill Soundness
    ============================================================================ -/

/-- Original scalar counted-loop `memset`:
    ```
    for k in 0..cnt:
      mem[dst + k] = val
    ```
    Written tail-recursively advancing `dst` by 1 and decrementing `cnt` by 1. -/
def scalarMemset (m : Mem) (dst : Nat) : Nat → Word → Mem
  | 0, _ => m
  | cnt + 1, val => scalarMemset (writeWord m dst val) (dst + 1) cnt val

/-- Pure functional specification of bulk `memset`. -/
def bulkMemset (m : Mem) (dst cnt : Nat) (val : Word) : Mem :=
  fun i => if dst ≤ i ∧ i < dst + cnt then val else m i

/-- Exact element-wise equivalence between `scalarMemset` and `bulkMemset`
    for all trip counts `cnt : Nat` (including `0`, odd, and arbitrary `N`). -/
theorem scalarMemset_eq_bulkMemset (m : Mem) (dst cnt : Nat) (val : Word) :
    scalarMemset m dst cnt val = bulkMemset m dst cnt val := by
  induction cnt generalizing m dst with
  | zero =>
    funext i
    simp [scalarMemset, bulkMemset]
    omega
  | succ n ih =>
    rw [scalarMemset, ih]
    funext i
    simp only [bulkMemset, writeWord]
    by_cases h1 : dst + 1 ≤ i ∧ i < dst + 1 + n
    · have h2 : dst ≤ i ∧ i < dst + (n + 1) := by omega
      simp [h1, h2]
    · by_cases h0 : i = dst
      · simp [h0]
      · have h2 : ¬ (dst ≤ i ∧ i < dst + (n + 1)) := by omega
        simp [h1, h0, h2]

theorem scalarMemset_add (m : Mem) (dst n1 n2 : Nat) (val : Word) :
    scalarMemset m dst (n1 + n2) val =
    scalarMemset (scalarMemset m dst n1 val) (dst + n1) n2 val := by
  induction n1 generalizing m dst with
  | zero =>
    simp [scalarMemset]
  | succ k ih =>
    have hEq : k + 1 + n2 = (k + n2) + 1 := by omega
    rw [hEq, scalarMemset, scalarMemset, ih]
    have hAddr : dst + 1 + k = dst + (k + 1) := by omega
    rw [hAddr]

/-- Single `chunk`-word vector store (models `vmovdqu [dst], ymm` for `chunk = 4`
    and ARM64 `stp xval, xval, [dst]` for `chunk = 2`). -/
def storeVecChunk (chunk : Nat) (m : Mem) (dst : Nat) (val : Word) : Mem :=
  scalarMemset m dst chunk val

/-- Main vectorized chunk loop: executes `q` iterations of `chunk`-word stores,
    advancing `dst` by `chunk` each iteration. -/
def vecMemsetMainLoop (chunk : Nat) (m : Mem) (dst : Nat) : Nat → Word → Mem
  | 0, _ => m
  | q + 1, val =>
    vecMemsetMainLoop chunk (storeVecChunk chunk m dst val) (dst + chunk) q val

theorem vecMemsetMainLoop_eq_scalarMemset (chunk : Nat) (m : Mem) (dst q : Nat) (val : Word) :
    vecMemsetMainLoop chunk m dst q val = scalarMemset m dst (q * chunk) val := by
  induction q generalizing m dst with
  | zero =>
    simp [vecMemsetMainLoop, scalarMemset]
  | succ q ih =>
    rw [vecMemsetMainLoop, ih, storeVecChunk]
    have hMul : (q + 1) * chunk = chunk + q * chunk := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hMul, scalarMemset_add]

/-- Lowered `memset` (main vectorized loop of `cnt / chunk` iterations + scalar tail
    of `cnt % chunk` iterations), mirroring `emit_two_loops` in `x64_emit_const_fill_vmovdqu`
    and `arm64_emit_const_fill_stp`. -/
def loweredMemset (chunk : Nat) (m : Mem) (dst cnt : Nat) (val : Word) : Mem :=
  let q := cnt / chunk
  let r := cnt % chunk
  let mAfterVec := vecMemsetMainLoop chunk m dst q val
  scalarMemset mAfterVec (dst + q * chunk) r val

/-- Exact element-wise soundness of `loweredMemset` for any positive vector width `chunk > 0`. -/
theorem loweredMemset_eq_scalarMemset (chunk : Nat) (_hchunk : 0 < chunk)
    (m : Mem) (dst cnt : Nat) (val : Word) :
    loweredMemset chunk m dst cnt val = scalarMemset m dst cnt val := by
  simp only [loweredMemset]
  rw [vecMemsetMainLoop_eq_scalarMemset, ← scalarMemset_add]
  have hdiv : cnt / chunk * chunk + cnt % chunk = cnt := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod cnt chunk
  rw [hdiv]

theorem loweredMemset_eq_bulkMemset (chunk : Nat) (hchunk : 0 < chunk)
    (m : Mem) (dst cnt : Nat) (val : Word) :
    loweredMemset chunk m dst cnt val = bulkMemset m dst cnt val := by
  rw [loweredMemset_eq_scalarMemset chunk hchunk, scalarMemset_eq_bulkMemset]

/-- Specific x64 AVX2 32-byte (`vmovdqu`, 4 words/iter + scalar tail) soundness. -/
theorem x64_avx2_memset_sound (m : Mem) (dst cnt : Nat) (val : Word) :
    loweredMemset CHUNK_4X m dst cnt val = bulkMemset m dst cnt val :=
  loweredMemset_eq_bulkMemset CHUNK_4X (by decide) m dst cnt val

/-- Specific ARM64 16-byte (`stp`, 2 words/iter + scalar tail) soundness. -/
theorem arm64_stp_memset_sound (m : Mem) (dst cnt : Nat) (val : Word) :
    loweredMemset CHUNK_2X m dst cnt val = bulkMemset m dst cnt val :=
  loweredMemset_eq_bulkMemset CHUNK_2X (by decide) m dst cnt val

/-- Empty trip-count (`cnt = 0`) leaves memory completely unchanged. -/
theorem loweredMemset_empty_trip (chunk : Nat) (hchunk : 0 < chunk)
    (m : Mem) (dst : Nat) (val : Word) :
    loweredMemset chunk m dst 0 val = m := by
  rw [loweredMemset_eq_bulkMemset chunk hchunk]
  funext i
  simp only [bulkMemset]
  split
  · omega
  · rfl

/-- Odd trip-count (`cnt = 2 * q + 1`) exact handling for 2-word ARM64 `stp` lowering. -/
theorem arm64_memset_odd_trip (m : Mem) (dst q : Nat) (val : Word) :
    loweredMemset CHUNK_2X m dst (2 * q + 1) val =
    writeWord (vecMemsetMainLoop CHUNK_2X m dst q val) (dst + 2 * q) val := by
  unfold loweredMemset CHUNK_2X
  have hq : (2 * q + 1) / 2 = q := by omega
  have hr : (2 * q + 1) % 2 = 1 := by omega
  rw [hq, hr]
  simp [scalarMemset, Nat.mul_comm]

/-- Remainder trip-count (`cnt = 4 * q + r`, `r < 4`) exact handling for x64 AVX2 lowering. -/
theorem x64_memset_rem_trip (m : Mem) (dst q r : Nat) (hr : r < 4) (val : Word) :
    loweredMemset CHUNK_4X m dst (4 * q + r) val =
    scalarMemset (vecMemsetMainLoop CHUNK_4X m dst q val) (dst + 4 * q) r val := by
  simp only [loweredMemset, CHUNK_4X]
  have hq : (4 * q + r) / 4 = q := by omega
  have hrem : (4 * q + r) % 4 = r := by omega
  rw [hq, hrem, Nat.mul_comm q 4]

/-- Frame preservation: `loweredMemset` never modifies any address outside `[dst, dst + cnt)`. -/
theorem loweredMemset_frame_preservation (chunk : Nat) (hchunk : 0 < chunk)
    (m : Mem) (dst cnt i : Nat) (val : Word) (hout : ¬ InRange dst cnt i) :
    loweredMemset chunk m dst cnt val i = m i := by
  rw [loweredMemset_eq_bulkMemset chunk hchunk]
  unfold InRange at hout
  simp [bulkMemset, hout]

/-- Zero-fill specialization (`vpxor ymm, ymm, ymm` / `stp xzr, xzr`). -/
theorem loweredMemset_zero_fill (chunk : Nat) (hchunk : 0 < chunk)
    (m : Mem) (dst cnt i : Nat) (hin : InRange dst cnt i) :
    loweredMemset chunk m dst cnt 0#64 i = 0#64 := by
  rw [loweredMemset_eq_bulkMemset chunk hchunk]
  unfold InRange at hin
  simp [bulkMemset, hin]

/-! --- 4x-Unrolled Strided Fill (`x64_emit_strided_fill_4x` / `arm64_emit_strided_fill_4x`) --- -/

/-- Original scalar counted-loop strided fill (`stride` in words, `stride ≥ 1`). -/
def scalarStridedFill (m : Mem) (dst : Nat) : Nat → Nat → Word → Mem
  | 0, _, _ => m
  | cnt + 1, stride, val =>
    scalarStridedFill (writeWord m dst val) (dst + stride) cnt stride val

/-- Pure functional specification of strided fill (for `stride > 0`). -/
def bulkStridedFill (m : Mem) (dst cnt stride : Nat) (val : Word) : Mem :=
  fun i =>
    if dst ≤ i ∧ (i - dst) % stride = 0 ∧ (i - dst) / stride < cnt then val else m i

theorem scalarStridedFill_add (m : Mem) (dst n1 n2 stride : Nat) (val : Word) :
    scalarStridedFill m dst (n1 + n2) stride val =
    scalarStridedFill (scalarStridedFill m dst n1 stride val)
      (dst + n1 * stride) n2 stride val := by
  induction n1 generalizing m dst with
  | zero =>
    simp [scalarStridedFill]
  | succ k ih =>
    have hEq : k + 1 + n2 = (k + n2) + 1 := by omega
    rw [hEq, scalarStridedFill, scalarStridedFill, ih]
    have hAddr : dst + stride + k * stride = dst + (k + 1) * stride := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [hAddr]

/-- Exact element-wise equivalence of `scalarStridedFill` with `bulkStridedFill` for `stride > 0`. -/
theorem scalarStridedFill_eq_bulkStridedFill (m : Mem) (dst cnt stride : Nat)
    (hs : 0 < stride) (val : Word) :
    scalarStridedFill m dst cnt stride val = bulkStridedFill m dst cnt stride val := by
  induction cnt generalizing m dst with
  | zero =>
    funext i
    simp [scalarStridedFill, bulkStridedFill]
  | succ n ih =>
    rw [scalarStridedFill, ih]
    funext i
    simp only [bulkStridedFill, writeWord]
    by_cases htail : dst + stride ≤ i ∧ (i - (dst + stride)) % stride = 0 ∧
        (i - (dst + stride)) / stride < n
    · have hfull : dst ≤ i ∧ (i - dst) % stride = 0 ∧ (i - dst) / stride < n + 1 := by
        obtain ⟨hge, hmod, hdiv⟩ := htail
        have hsub : i - dst = (i - (dst + stride)) + stride := by omega
        refine ⟨by omega, ?_, ?_⟩
        · rw [hsub, Nat.add_mod_right]; exact hmod
        · rw [hsub, Nat.add_div_right _ hs]; omega
      simp [htail, hfull]
    · by_cases h0 : i = dst
      · simp [h0]
      · have hfull : ¬ (dst ≤ i ∧ (i - dst) % stride = 0 ∧ (i - dst) / stride < n + 1) := by
          intro ⟨hge, hmod, hdiv⟩
          have hge_s : dst + stride ≤ i := by
            by_cases hlt : i < dst + stride
            · have h2 : i - dst < stride := by omega
              have h3 : (i - dst) % stride = i - dst := Nat.mod_eq_of_lt h2
              omega
            · omega
          have hsub : i - dst = (i - (dst + stride)) + stride := by omega
          have hmod' : (i - (dst + stride)) % stride = 0 := by
            rw [hsub, Nat.add_mod_right] at hmod
            exact hmod
          have hdiv' : (i - (dst + stride)) / stride < n := by
            rw [hsub, Nat.add_div_right _ hs] at hdiv
            omega
          exact htail ⟨hge_s, hmod', hdiv'⟩
        simp [htail, h0, hfull]

/-- One 4x-unrolled strided store body: stores `val` at `dst + 0*s, dst + 1*s, dst + 2*s, dst + 3*s`. -/
def stridedStore4x (m : Mem) (dst stride : Nat) (val : Word) : Mem :=
  let m0 := writeWord m dst val
  let m1 := writeWord m0 (dst + stride) val
  let m2 := writeWord m1 (dst + 2 * stride) val
  writeWord m2 (dst + 3 * stride) val

theorem stridedStore4x_eq_scalar4 (m : Mem) (dst stride : Nat) (val : Word) :
    stridedStore4x m dst stride val = scalarStridedFill m dst 4 stride val := by
  simp only [stridedStore4x, scalarStridedFill]
  have h2 : dst + stride + stride = dst + 2 * stride := by omega
  have h3 : dst + 2 * stride + stride = dst + 3 * stride := by omega
  rw [h2, h3]

/-- Main 4x-unrolled strided loop (`q = cnt / 4` iterations). -/
def stridedFill4xMainLoop (m : Mem) (dst : Nat) : Nat → Nat → Word → Mem
  | 0, _, _ => m
  | q + 1, stride, val =>
    stridedFill4xMainLoop (stridedStore4x m dst stride val) (dst + 4 * stride) q stride val

theorem stridedFill4xMainLoop_eq_scalar (m : Mem) (dst q stride : Nat) (val : Word) :
    stridedFill4xMainLoop m dst q stride val = scalarStridedFill m dst (4 * q) stride val := by
  induction q generalizing m dst with
  | zero =>
    simp [stridedFill4xMainLoop, scalarStridedFill]
  | succ q ih =>
    rw [stridedFill4xMainLoop, ih, stridedStore4x_eq_scalar4]
    have hEq : 4 * (q + 1) = 4 + 4 * q := by omega
    rw [hEq, scalarStridedFill_add]

/-- Lowered 4x-unrolled strided fill + scalar tail (`cnt % 4` iterations). -/
def loweredStridedFill4x (m : Mem) (dst cnt stride : Nat) (val : Word) : Mem :=
  let q := cnt / 4
  let r := cnt % 4
  let mMain := stridedFill4xMainLoop m dst q stride val
  scalarStridedFill mMain (dst + (4 * q) * stride) r stride val

/-- Exact equivalence of `loweredStridedFill4x` with `scalarStridedFill` for all `cnt` and `stride`. -/
theorem loweredStridedFill4x_eq_scalar (m : Mem) (dst cnt stride : Nat) (val : Word) :
    loweredStridedFill4x m dst cnt stride val = scalarStridedFill m dst cnt stride val := by
  simp only [loweredStridedFill4x]
  rw [stridedFill4xMainLoop_eq_scalar, ← scalarStridedFill_add]
  have hdiv : 4 * (cnt / 4) + cnt % 4 = cnt := Nat.div_add_mod cnt 4
  rw [hdiv]

/-- Frame preservation for strided fill: indices outside `{dst + k * stride | k < cnt}` are untouched. -/
theorem loweredStridedFill4x_preserves_off_stride (m : Mem) (dst cnt stride i : Nat)
    (hs : 0 < stride) (val : Word) (hout : ¬ InStridedRange dst cnt stride i) :
    loweredStridedFill4x m dst cnt stride val i = m i := by
  rw [loweredStridedFill4x_eq_scalar, scalarStridedFill_eq_bulkStridedFill m dst cnt stride hs]
  unfold bulkStridedFill
  have hneg : ¬ (dst ≤ i ∧ (i - dst) % stride = 0 ∧ (i - dst) / stride < cnt) := by
    intro ⟨hge, hmod, hdiv⟩
    apply hout
    refine ⟨(i - dst) / stride, hdiv, ?_⟩
    have hmul : stride * ((i - dst) / stride) + (i - dst) % stride = i - dst :=
      Nat.div_add_mod (i - dst) stride
    rw [hmod, Nat.add_zero, Nat.mul_comm] at hmul
    omega
  simp [hneg]



/-! ============================================================================
    Part 4: Bulk `memcpy` (SSE2 16B / ARM64 `ldp`/`stp` / AVX2 32B) & Non-Overlap
    ============================================================================ -/

/-- Original scalar forward copy counted loop:
    ```
    for k in 0..cnt:
      mem[dst + k] = mem[src + k]
    ``` -/
def scalarMemcpy (m : Mem) (dst src : Nat) : Nat → Mem
  | 0 => m
  | cnt + 1 => scalarMemcpy (writeWord m dst (m src)) (dst + 1) (src + 1) cnt

/-- Pure functional snapshot specification of bulk `memcpy`. -/
def bulkMemcpy (m : Mem) (dst src cnt : Nat) : Mem :=
  fun i => if dst ≤ i ∧ i < dst + cnt then m (src + (i - dst)) else m i

theorem scalarMemcpy_add (m : Mem) (dst src n1 n2 : Nat) :
    scalarMemcpy m dst src (n1 + n2) =
    scalarMemcpy (scalarMemcpy m dst src n1) (dst + n1) (src + n1) n2 := by
  induction n1 generalizing m dst src with
  | zero =>
    simp [scalarMemcpy]
  | succ k ih =>
    have hEq : k + 1 + n2 = (k + n2) + 1 := by omega
    rw [hEq, scalarMemcpy, scalarMemcpy, ih]
    have hd : dst + 1 + k = dst + (k + 1) := by omega
    have hs : src + 1 + k = src + (k + 1) := by omega
    rw [hd, hs]

/-- Exact element-wise equivalence between `scalarMemcpy` and snapshot `bulkMemcpy`
    under the forward-copy non-overlap guard `ForwardCopySafe dst src cnt`. -/
theorem scalarMemcpy_eq_bulkMemcpy_of_forwardSafe (m : Mem) (dst src cnt : Nat)
    (hsafe : ForwardCopySafe dst src cnt) :
    scalarMemcpy m dst src cnt = bulkMemcpy m dst src cnt := by
  induction cnt generalizing m dst src with
  | zero =>
    funext i
    simp only [scalarMemcpy, bulkMemcpy]
    split
    · omega
    · rfl
  | succ n ih =>
    rw [scalarMemcpy]
    have hsafe' : ForwardCopySafe (dst + 1) (src + 1) n := by
      rcases hsafe with h1 | h2
      · left; omega
      · right; omega
    rw [ih (writeWord m dst (m src)) (dst + 1) (src + 1) hsafe']
    funext i
    simp only [bulkMemcpy, writeWord]
    by_cases htail : dst + 1 ≤ i ∧ i < dst + 1 + n
    · have hfull : dst ≤ i ∧ i < dst + (n + 1) := by omega
      have hidx : src + 1 + (i - (dst + 1)) = src + (i - dst) := by omega
      have hne : src + (i - dst) ≠ dst := by
        rcases hsafe with h1 | h2 <;> omega
      simp [htail, hfull, hidx, hne]
    · by_cases h0 : i = dst
      · subst h0
        simp; intro h; omega
      · have hfull : ¬ (dst ≤ i ∧ i < dst + (n + 1)) := by omega
        simp [htail, h0, hfull]

/-- Corollary: strict non-overlap (`DisjointRanges dst src cnt`) guarantees exact
    equivalence between `scalarMemcpy` and `bulkMemcpy`. -/
theorem scalarMemcpy_eq_bulkMemcpy_of_disjoint (m : Mem) (dst src cnt : Nat)
    (hdisj : DisjointRanges dst src cnt) :
    scalarMemcpy m dst src cnt = bulkMemcpy m dst src cnt :=
  scalarMemcpy_eq_bulkMemcpy_of_forwardSafe m dst src cnt
    (disjointRanges_implies_forwardCopySafe hdisj)

/-- Two-phase vector chunk load: reads `chunk` contiguous words from `m` at `[src, src + chunk)`
    into a vector register / temporary buffer BEFORE any store occurs. -/
def loadVecChunk (m : Mem) (src : Nat) : Nat → List Word
  | 0 => []
  | k + 1 => m src :: loadVecChunk m (src + 1) k

/-- Two-phase vector chunk store: writes a loaded list of words to `[dst, dst + ws.length)`. -/
def storeVecList (m : Mem) (dst : Nat) : List Word → Mem
  | [] => m
  | w :: ws => storeVecList (writeWord m dst w) (dst + 1) ws

/-- Single vector chunk copy (`movdqu` load+store on x64 SSE2/AVX2, `ldp`+`stp` on ARM64). -/
def vecCopyChunk (chunk : Nat) (m : Mem) (dst src : Nat) : Mem :=
  storeVecList m dst (loadVecChunk m src chunk)

/-- Helper: storing `loadVecChunk mOrig src k` into `mCur` writes `mOrig (src + (i - dst))`
    at every `i ∈ [dst, dst + k)` and leaves all other locations as `mCur i`. -/
theorem storeVecList_loadVecChunk (mCur mOrig : Mem) (dst src k : Nat) :
    storeVecList mCur dst (loadVecChunk mOrig src k) =
    fun i => if dst ≤ i ∧ i < dst + k then mOrig (src + (i - dst)) else mCur i := by
  induction k generalizing mCur dst src with
  | zero =>
    funext i
    simp only [loadVecChunk, storeVecList]
    split
    · omega
    · rfl
  | succ n ih =>
    simp only [loadVecChunk, storeVecList]
    rw [ih]
    funext i
    simp only [writeWord]
    by_cases htail : dst + 1 ≤ i ∧ i < dst + 1 + n
    · have hfull : dst ≤ i ∧ i < dst + (n + 1) := by omega
      have hidx : src + 1 + (i - (dst + 1)) = src + (i - dst) := by omega
      simp [htail, hfull, hidx]
    · by_cases h0 : i = dst
      · subst h0
        simp; intro h; omega
      · have hfull : ¬ (dst ≤ i ∧ i < dst + (n + 1)) := by omega
        simp [htail, h0, hfull]

/-- Unconditional snapshot equivalence of a single two-phase vector chunk copy. -/
theorem vecCopyChunk_eq_bulkMemcpy (chunk : Nat) (m : Mem) (dst src : Nat) :
    vecCopyChunk chunk m dst src = bulkMemcpy m dst src chunk := by
  unfold vecCopyChunk bulkMemcpy
  exact storeVecList_loadVecChunk m m dst src chunk

/-- Under `ForwardCopySafe dst src chunk`, a single two-phase vector chunk copy equals
    `chunk` iterations of `scalarMemcpy`. -/
theorem vecCopyChunk_eq_scalarMemcpy_of_forwardSafe (chunk : Nat) (m : Mem) (dst src : Nat)
    (hsafe : ForwardCopySafe dst src chunk) :
    vecCopyChunk chunk m dst src = scalarMemcpy m dst src chunk := by
  rw [vecCopyChunk_eq_bulkMemcpy, scalarMemcpy_eq_bulkMemcpy_of_forwardSafe m dst src chunk hsafe]

/-- Main vectorized copy loop (`q = cnt / chunk` iterations of `vecCopyChunk`). -/
def vecMemcpyMainLoop (chunk : Nat) (m : Mem) (dst src : Nat) : Nat → Mem
  | 0 => m
  | q + 1 =>
    vecMemcpyMainLoop chunk (vecCopyChunk chunk m dst src) (dst + chunk) (src + chunk) q

theorem vecMemcpyMainLoop_eq_scalarMemcpy (chunk : Nat) (m : Mem) (dst src q : Nat)
    (hsafe : ForwardCopySafe dst src (q * chunk)) :
    vecMemcpyMainLoop chunk m dst src q = scalarMemcpy m dst src (q * chunk) := by
  induction q generalizing m dst src with
  | zero =>
    simp [vecMemcpyMainLoop, scalarMemcpy]
  | succ q ih =>
    rw [vecMemcpyMainLoop]
    have hMul : (q + 1) * chunk = chunk + q * chunk := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hsafeChunk : ForwardCopySafe dst src chunk := by
      rcases hsafe with h1 | h2
      · left; exact h1
      · right; omega
    have hsafeTail : ForwardCopySafe (dst + chunk) (src + chunk) (q * chunk) := by
      rw [hMul] at hsafe
      exact forwardCopySafe_shift hsafe
    rw [ih _ _ _ hsafeTail]
    rw [vecCopyChunk_eq_scalarMemcpy_of_forwardSafe chunk m dst src hsafeChunk]
    rw [hMul, scalarMemcpy_add]

/-- Lowered `memcpy` (vector main loop of `cnt / chunk` chunks + scalar tail of `cnt % chunk` words),
    mirroring `x64_emit_block_copy_xmm` (`chunk = 2`), `arm64_emit_block_copy_ldp_stp` (`chunk = 2`),
    and AVX2 32B copy (`chunk = 4`). -/
def loweredMemcpy (chunk : Nat) (m : Mem) (dst src cnt : Nat) : Mem :=
  let q := cnt / chunk
  let r := cnt % chunk
  let mVec := vecMemcpyMainLoop chunk m dst src q
  scalarMemcpy mVec (dst + q * chunk) (src + q * chunk) r

/-- Exact element-wise equivalence of `loweredMemcpy` and `scalarMemcpy` under `ForwardCopySafe`. -/
theorem loweredMemcpy_eq_scalarMemcpy_of_forwardSafe (chunk : Nat) (_hchunk : 0 < chunk)
    (m : Mem) (dst src cnt : Nat) (hsafe : ForwardCopySafe dst src cnt) :
    loweredMemcpy chunk m dst src cnt = scalarMemcpy m dst src cnt := by
  simp only [loweredMemcpy]
  have hdiv : cnt / chunk * chunk + cnt % chunk = cnt := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod cnt chunk
  have hsafeMain : ForwardCopySafe dst src (cnt / chunk * chunk) := by
    rcases hsafe with h1 | h2
    · left; exact h1
    · right; omega
  rw [vecMemcpyMainLoop_eq_scalarMemcpy chunk m dst src (cnt / chunk) hsafeMain]
  rw [← scalarMemcpy_add, hdiv]

/-- Exact element-wise equivalence of `loweredMemcpy` and bulk snapshot `bulkMemcpy`
    under `DisjointRanges dst src cnt` for any positive vector width `chunk > 0`. -/
theorem loweredMemcpy_eq_bulkMemcpy_of_disjoint (chunk : Nat) (hchunk : 0 < chunk)
    (m : Mem) (dst src cnt : Nat) (hdisj : DisjointRanges dst src cnt) :
    loweredMemcpy chunk m dst src cnt = bulkMemcpy m dst src cnt := by
  rw [loweredMemcpy_eq_scalarMemcpy_of_forwardSafe chunk hchunk m dst src cnt
        (disjointRanges_implies_forwardCopySafe hdisj)]
  exact scalarMemcpy_eq_bulkMemcpy_of_disjoint m dst src cnt hdisj

/-- Specific SSE2 16B (`movdqu` xmm) / ARM64 16B (`ldp`/`stp`) `memcpy` soundness. -/
theorem vec16_memcpy_sound (m : Mem) (dst src cnt : Nat) (hdisj : DisjointRanges dst src cnt) :
    loweredMemcpy CHUNK_2X m dst src cnt = bulkMemcpy m dst src cnt :=
  loweredMemcpy_eq_bulkMemcpy_of_disjoint CHUNK_2X (by decide) m dst src cnt hdisj

/-- Specific AVX2 32B (`vmovdqu` ymm) `memcpy` soundness. -/
theorem vec32_memcpy_sound (m : Mem) (dst src cnt : Nat) (hdisj : DisjointRanges dst src cnt) :
    loweredMemcpy CHUNK_4X m dst src cnt = bulkMemcpy m dst src cnt :=
  loweredMemcpy_eq_bulkMemcpy_of_disjoint CHUNK_4X (by decide) m dst src cnt hdisj

/-- Empty trip-count (`cnt = 0`): `loweredMemcpy` is the identity even if `dst = src`. -/
theorem loweredMemcpy_empty_trip (chunk : Nat) (hchunk : 0 < chunk)
    (m : Mem) (dst src : Nat) :
    loweredMemcpy chunk m dst src 0 = m := by
  rw [loweredMemcpy_eq_bulkMemcpy_of_disjoint chunk hchunk m dst src 0 (disjointRanges_zero dst src)]
  funext i
  simp only [bulkMemcpy]
  split
  · omega
  · rfl

/-- Odd trip-count (`cnt = 2 * q + 1`) exact handling for 16B SSE2 / ARM64 `ldp`/`stp` copy. -/
theorem vec16_memcpy_odd_trip (m : Mem) (dst src q : Nat) :
    loweredMemcpy CHUNK_2X m dst src (2 * q + 1) =
    let mVec := vecMemcpyMainLoop CHUNK_2X m dst src q
    writeWord mVec (dst + 2 * q) (mVec (src + 2 * q)) := by
  simp only [loweredMemcpy, CHUNK_2X]
  have hq : (2 * q + 1) / 2 = q := by omega
  have hr : (2 * q + 1) % 2 = 1 := by omega
  rw [hq, hr, Nat.mul_comm q 2]
  simp [scalarMemcpy]

/-- Frame preservation: `loweredMemcpy` leaves every address outside `[dst, dst + cnt)` untouched. -/
theorem loweredMemcpy_frame_preservation (chunk : Nat) (hchunk : 0 < chunk)
    (m : Mem) (dst src cnt i : Nat) (hdisj : DisjointRanges dst src cnt)
    (hout : ¬ InRange dst cnt i) :
    loweredMemcpy chunk m dst src cnt i = m i := by
  rw [loweredMemcpy_eq_bulkMemcpy_of_disjoint chunk hchunk m dst src cnt hdisj]
  unfold InRange at hout
  simp [bulkMemcpy, hout]

/-- Source preservation: under `DisjointRanges`, `loweredMemcpy` preserves the entire
    source region `[src, src + cnt)` verbatim. -/
theorem loweredMemcpy_preserves_source (chunk : Nat) (hchunk : 0 < chunk)
    (m : Mem) (dst src cnt i : Nat) (hdisj : DisjointRanges dst src cnt)
    (hsrc : InRange src cnt i) :
    loweredMemcpy chunk m dst src cnt i = m i := by
  apply loweredMemcpy_frame_preservation chunk hchunk m dst src cnt i hdisj
  intro hdst
  exact disjointRanges_no_common_elem hdisj hdst hsrc

/-! ============================================================================
    Part 5: Pure `popcnt` Loop Idioms (Shift-Test, Kernighan, & Array Reduction)
    ============================================================================ -/

/-- Exact bit-population count of the lowest `n` bits of a 64-bit word. -/
def popcntBits (x : Word) : Nat → Nat
  | 0 => 0
  | n + 1 => popcntBits x n + if x.getLsbD n then 1 else 0

/-- Bulk 64-bit hardware `popcnt` specification. -/
def popcnt64 (x : Word) : Nat := popcntBits x 64

theorem popcntBits_le (x : Word) (n : Nat) : popcntBits x n ≤ n := by
  induction n with
  | zero => simp [popcntBits]
  | succ k ih =>
    simp only [popcntBits]
    split <;> omega

theorem popcnt64_le_64 (x : Word) : popcnt64 x ≤ 64 :=
  popcntBits_le x 64

theorem popcntBits_zero_word (n : Nat) : popcntBits 0#64 n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [popcntBits, ih]

theorem popcnt64_zero : popcnt64 0#64 = 0 := popcntBits_zero_word 64

/-- Helper: shifting right by 1 shifts `popcntBits` indices by 1. -/
theorem popcntBits_ushiftRight_one (x : Word) (n : Nat) :
    popcntBits (x >>> 1) n + (if x.getLsbD 0 then 1 else 0) = popcntBits x (n + 1) := by
  induction n with
  | zero =>
    simp [popcntBits]
  | succ k ih =>
    rw [popcntBits, BitVec.getLsbD_ushiftRight]
    have h1 : 1 + k = k + 1 := by omega
    rw [h1]
    have h2 : popcntBits x (k + 1 + 1) =
        popcntBits x (k + 1) + if x.getLsbD (k + 1) then 1 else 0 := rfl
    omega

/-- Original counted shift-and-test `popcnt` loop:
    ```
    for i in 0..n:
      acc += (x & 1)
      x >>= 1
    ``` -/
def scalarPopcntShiftLoop (x : Word) (acc : Nat) : Nat → Nat
  | 0 => acc
  | n + 1 => scalarPopcntShiftLoop (x >>> 1) (acc + if x.getLsbD 0 then 1 else 0) n

theorem scalarPopcntShiftLoop_eq_popcntBits (x : Word) (acc n : Nat) :
    scalarPopcntShiftLoop x acc n = acc + popcntBits x n := by
  induction n generalizing x acc with
  | zero =>
    simp [scalarPopcntShiftLoop, popcntBits]
  | succ k ih =>
    rw [scalarPopcntShiftLoop, ih]
    have hshift := popcntBits_ushiftRight_one x k
    omega

/-- Exact equivalence of the 64-iteration shift-test loop with bulk `popcnt64`. -/
theorem scalarPopcntShiftLoop64_eq_popcnt64 (x : Word) :
    scalarPopcntShiftLoop x 0 64 = popcnt64 x := by
  rw [scalarPopcntShiftLoop_eq_popcntBits, Nat.zero_add]
  rfl

/-- Extensionality for `popcntBits`: words agreeing on bits `0..n-1` have equal `popcntBits`. -/
theorem popcntBits_congr (x y : Word) (n : Nat)
    (h : ∀ i, i < n → x.getLsbD i = y.getLsbD i) :
    popcntBits x n = popcntBits y n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [popcntBits]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

/-- If `x` and `y` agree on all bits `< n` except at a single index `p < n` where `x` has `true`
    and `y` has `false`, then `popcntBits y n + 1 = popcntBits x n`. -/
theorem popcntBits_clear_one_bit (x y : Word) (n p : Nat) (hp : p < n)
    (hx : x.getLsbD p = true) (hy : y.getLsbD p = false)
    (hother : ∀ i, i < n → i ≠ p → x.getLsbD i = y.getLsbD i) :
    popcntBits y n + 1 = popcntBits x n := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [popcntBits]
    by_cases hpk : p = k
    · subst hpk
      have hpre : popcntBits x p = popcntBits y p :=
        popcntBits_congr x y p (fun i hi => hother i (by omega) (by omega))
      rw [hpre, hx, hy]
      simp
    · have hp' : p < k := by omega
      have hih := ih hp' (fun i hi hne => hother i (by omega) hne)
      have hk := hother k (by omega) (Ne.symm hpk)
      rw [hk]
      omega

/-- Existence of the lowest set bit for any nonzero 64-bit word. -/
theorem exists_lowest_set_bit (x : Word) (hne : x ≠ 0#64) :
    ∃ p, p < 64 ∧ x.getLsbD p = true ∧ ∀ i, i < p → x.getLsbD i = false := by
  have hex : ∃ p, p < 64 ∧ x.getLsbD p = true := by
    by_cases h : ∃ p, p < 64 ∧ x.getLsbD p = true
    · exact h
    · exfalso
      apply hne
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_zero]
      cases hbit : x.getLsbD i
      · rfl
      · exfalso
        exact h ⟨i, hi, hbit⟩
  -- Find minimal `p` constructively by bounded search from `0` to `64`.
  suffices ∀ k, (∃ p, p < k ∧ x.getLsbD p = true) →
      ∃ p, p < k ∧ x.getLsbD p = true ∧ ∀ i, i < p → x.getLsbD i = false by
    exact this 64 hex
  intro k
  induction k with
  | zero =>
    rintro ⟨p, hp, _⟩; omega
  | succ m ih =>
    intro h
    by_cases hprev : ∃ p, p < m ∧ x.getLsbD p = true
    · obtain ⟨p, hp, ht, hmin⟩ := ih hprev
      exact ⟨p, by omega, ht, hmin⟩
    · obtain ⟨p, hp, ht⟩ := h
      have hpm : p = m := by
        by_cases hlt : p < m
        · exfalso; exact hprev ⟨p, hlt, ht⟩
        · omega
      subst hpm
      refine ⟨p, by omega, ht, ?_⟩
      intro i hi
      cases hbi : x.getLsbD i
      · rfl
      · exfalso; exact hprev ⟨i, hi, hbi⟩

/-- Helper relating `Nat.testBit` of `m` and `m - 1` when `p` is the lowest set bit of `m`. -/
theorem nat_testBit_pred_of_lowest_bit (m p : Nat)
    (hp : m.testBit p = true) (hlow : ∀ i, i < p → m.testBit i = false) :
    (m - 1).testBit p = false ∧ ∀ i, p < i → (m - 1).testBit i = m.testBit i := by
  -- Prove by induction on `p` using `m = 2 * (m / 2) + m % 2`.
  induction p generalizing m with
  | zero =>
    have hodd : m % 2 = 1 := by
      simp [Nat.testBit_zero] at hp
      exact hp
    have hm1 : m - 1 = 2 * (m / 2) := by omega
    constructor
    · rw [Nat.testBit_zero, hm1]
      simp
    · intro i hi
      cases i with
      | zero => omega
      | succ j =>
        rw [Nat.testBit_succ, Nat.testBit_succ, hm1]
        have hdiv : 2 * (m / 2) / 2 = m / 2 := by omega
        rw [hdiv]
  | succ q ih =>
    have heven : m % 2 = 0 := by
      have h0 := hlow 0 (by omega)
      simp [Nat.testBit_zero] at h0
      omega
    have hm_pos : 0 < m := by
      by_cases hz : m = 0
      · subst hz; simp at hp
      · omega
    have hdiv_eq : (m - 1) / 2 = m / 2 - 1 := by omega
    have hq_hp : (m / 2).testBit q = true := by
      rw [← Nat.testBit_succ]; exact hp
    have hq_low : ∀ i, i < q → (m / 2).testBit i = false := by
      intro i hi
      rw [← Nat.testBit_succ]
      exact hlow (i + 1) (by omega)
    obtain ⟨hpred_q, hpred_gt⟩ := ih (m / 2) hq_hp hq_low
    constructor
    · rw [Nat.testBit_succ, hdiv_eq]
      exact hpred_q
    · intro i hi
      cases i with
      | zero => omega
      | succ j =>
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv_eq]
        exact hpred_gt j (by omega)

/-- Bitwise characterization of `x &&& (x - 1#64)` for any nonzero 64-bit word `x`:
    it clears the unique lowest set bit `p` and preserves all other bits! -/
theorem clearLowestBit_spec (x : Word) (hne : x ≠ 0#64) :
    ∃ p, p < 64 ∧ x.getLsbD p = true ∧
      (x &&& (x - 1#64)).getLsbD p = false ∧
      ∀ i, i < 64 → i ≠ p → x.getLsbD i = (x &&& (x - 1#64)).getLsbD i := by
  obtain ⟨p, hp64, hxp, hlow⟩ := exists_lowest_set_bit x hne
  have hm_pos : 0 < x.toNat := by
    by_cases hz : x.toNat = 0
    · exfalso; apply hne
      apply BitVec.eq_of_toNat_eq
      simp [hz]
    · omega
  have hsub_toNat : (x - 1#64).toNat = x.toNat - 1 := by
    rw [BitVec.toNat_sub]
    have hlt : x.toNat < 2 ^ 64 := x.isLt
    simp only [BitVec.toNat_ofNat]
    omega
  have htest_p : x.toNat.testBit p = true := hxp
  have htest_low : ∀ i, i < p → x.toNat.testBit i = false := hlow
  obtain ⟨hpred_p, hpred_gt⟩ := nat_testBit_pred_of_lowest_bit x.toNat p htest_p htest_low
  refine ⟨p, hp64, hxp, ?_, ?_⟩
  · rw [BitVec.getLsbD_and, hxp]
    change (true && (x - 1#64).toNat.testBit p) = false
    rw [hsub_toNat, hpred_p]
    rfl
  · intro i _hi64 hne_p
    rw [BitVec.getLsbD_and]
    by_cases hlt : i < p
    · rw [hlow i hlt]; rfl
    · have hgt : p < i := by omega
      have heq : (x - 1#64).getLsbD i = x.getLsbD i := by
        change (x - 1#64).toNat.testBit i = x.toNat.testBit i
        rw [hsub_toNat]
        exact hpred_gt i hgt
      rw [heq]
      cases x.getLsbD i <;> rfl

/-- Clearing the lowest set bit reduces `popcnt64` by exactly `1`. -/
theorem popcnt64_clearLowestBit (x : Word) (hne : x ≠ 0#64) :
    popcnt64 (x &&& (x - 1#64)) + 1 = popcnt64 x := by
  obtain ⟨p, hp64, hxp, hclr, hother⟩ := clearLowestBit_spec x hne
  exact popcntBits_clear_one_bit x (x &&& (x - 1#64)) 64 p hp64 hxp hclr hother

/-- Brian Kernighan's counted/bounded popcnt loop:
    ```
    while x != 0:
      x = x & (x - 1)
      acc += 1
    ``` -/
def kernighanPopcnt : Nat → Word → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, x, acc =>
    if x == 0#64 then acc else kernighanPopcnt fuel (x &&& (x - 1#64)) (acc + 1)

/-- Exact soundness & termination of Brian Kernighan's loop whenever `fuel ≥ popcnt64 x`. -/
theorem kernighanPopcnt_eq_popcnt64 (fuel : Nat) (x : Word) (acc : Nat)
    (hfuel : popcnt64 x ≤ fuel) :
    kernighanPopcnt fuel x acc = acc + popcnt64 x := by
  induction fuel generalizing x acc with
  | zero =>
    have hz : popcnt64 x = 0 := by omega
    simp [kernighanPopcnt, hz]
  | succ f ih =>
    simp only [kernighanPopcnt]
    by_cases h0 : x = 0#64
    · subst h0
      simp [popcnt64_zero]
    · have hbeq : (x == 0#64) = false := by
        cases hb : (x == 0#64)
        · rfl
        · exfalso; exact h0 (eq_of_beq hb)
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hdec := popcnt64_clearLowestBit x h0
      rw [ih (x &&& (x - 1#64)) (acc + 1) (by omega)]
      omega

/-- Corollary: 64 iterations of Kernighan's loop ALWAYS suffice for any 64-bit word. -/
theorem kernighanPopcnt64_eq_popcnt64 (x : Word) :
    kernighanPopcnt 64 x 0 = popcnt64 x := by
  rw [kernighanPopcnt_eq_popcnt64 64 x 0 (popcnt64_le_64 x), Nat.zero_add]

/-! --- Array-Wide Popcnt Reduction with Chunking + Odd Trip-Count Tail --- -/

/-- Original scalar array popcnt reduction loop: `∑_{k=0}^{cnt-1} popcnt64(mem[base + k])`. -/
def scalarArrayPopcnt (m : Mem) (base : Nat) : Nat → Nat
  | 0 => 0
  | cnt + 1 => popcnt64 (m base) + scalarArrayPopcnt m (base + 1) cnt

theorem scalarArrayPopcnt_add (m : Mem) (base n1 n2 : Nat) :
    scalarArrayPopcnt m base (n1 + n2) =
    scalarArrayPopcnt m base n1 + scalarArrayPopcnt m (base + n1) n2 := by
  induction n1 generalizing base with
  | zero =>
    simp [scalarArrayPopcnt]
  | succ k ih =>
    have hEq : k + 1 + n2 = (k + n2) + 1 := by omega
    rw [hEq, scalarArrayPopcnt, scalarArrayPopcnt, ih]
    have hAddr : base + 1 + k = base + (k + 1) := by omega
    rw [hAddr, Nat.add_assoc]

/-- Chunked array popcnt main loop (`q = cnt / chunk` iterations of `chunk` words each). -/
def chunkArrayPopcntMain (chunk : Nat) (m : Mem) (base : Nat) : Nat → Nat
  | 0 => 0
  | q + 1 =>
    scalarArrayPopcnt m base chunk + chunkArrayPopcntMain chunk m (base + chunk) q

theorem chunkArrayPopcntMain_eq_scalar (chunk : Nat) (m : Mem) (base q : Nat) :
    chunkArrayPopcntMain chunk m base q = scalarArrayPopcnt m base (q * chunk) := by
  induction q generalizing base with
  | zero =>
    simp [chunkArrayPopcntMain, scalarArrayPopcnt]
  | succ q ih =>
    rw [chunkArrayPopcntMain, ih]
    have hMul : (q + 1) * chunk = chunk + q * chunk := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hMul, scalarArrayPopcnt_add]

/-- Lowered chunked array popcnt reduction + scalar odd/remainder tail. -/
def loweredArrayPopcnt (chunk : Nat) (m : Mem) (base cnt : Nat) : Nat :=
  let q := cnt / chunk
  let r := cnt % chunk
  chunkArrayPopcntMain chunk m base q + scalarArrayPopcnt m (base + q * chunk) r

theorem loweredArrayPopcnt_eq_scalar (chunk : Nat) (_hchunk : 0 < chunk)
    (m : Mem) (base cnt : Nat) :
    loweredArrayPopcnt chunk m base cnt = scalarArrayPopcnt m base cnt := by
  simp only [loweredArrayPopcnt]
  rw [chunkArrayPopcntMain_eq_scalar, ← scalarArrayPopcnt_add]
  have hdiv : cnt / chunk * chunk + cnt % chunk = cnt := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod cnt chunk
  rw [hdiv]

theorem loweredArrayPopcnt_empty_trip (chunk : Nat) (hchunk : 0 < chunk)
    (m : Mem) (base : Nat) :
    loweredArrayPopcnt chunk m base 0 = 0 := by
  rw [loweredArrayPopcnt_eq_scalar chunk hchunk]
  rfl



/-! ============================================================================
    Part 6: Pure `rot` Loop Idioms (`rotl`/`rotr` mod 64, Invertibility & Array Rot)
    ============================================================================ -/

/-- Any bit index `k ≥ 64` of a 64-bit word is `false`. -/
theorem word_getLsbD_ge64 (x : Word) (k : Nat) (hk : 64 ≤ k) :
    x.getLsbD k = false := by
  change x.toNat.testBit k = false
  apply Nat.testBit_lt_two_pow
  have hlt : x.toNat < 2 ^ 64 := x.isLt
  have hpow : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  omega

/-- Single-bit left rotation expressed as shift-OR `(x <<< 1) ||| (x >>> 63)`. -/
def rotl1 (x : Word) : Word := (x <<< 1) ||| (x >>> 63)

/-- Single-bit right rotation expressed as shift-OR `(x >>> 1) ||| (x <<< 63)`. -/
def rotr1 (x : Word) : Word := (x >>> 1) ||| (x <<< 63)

/-- Exact bit-level equivalence: `rotl1 x = x.rotateLeft 1`. -/
theorem rotl1_eq_rotateLeft_one (x : Word) : rotl1 x = x.rotateLeft 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [rotl1, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_ushiftRight, BitVec.getLsbD_rotateLeft]
  by_cases h0 : i = 0
  · subst h0
    simp
  · have hge : 64 ≤ 63 + i := by omega
    rw [word_getLsbD_ge64 x (63 + i) hge]
    have hlt1 : ¬ (i < 1) := by omega
    simp [hi, hlt1]

/-- Exact bit-level equivalence: `rotr1 x = x.rotateRight 1`. -/
theorem rotr1_eq_rotateRight_one (x : Word) : rotr1 x = x.rotateRight 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [rotr1, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_ushiftRight, BitVec.getLsbD_rotateRight]
  by_cases h63 : i < 63
  · have h1 : 1 + i = i + 1 := by omega
    simp [hi, h63, h1]
  · have hi63 : i = 63 := by omega
    subst hi63
    have hge : 64 ≤ 1 + 63 := by omega
    rw [word_getLsbD_ge64 x (1 + 63) hge]
    simp

theorem rotateLeft_zero_64 (x : Word) : x.rotateLeft 0 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

theorem rotateRight_zero_64 (x : Word) : x.rotateRight 0 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

theorem rotateLeft_mod64 (x : Word) (k : Nat) : x.rotateLeft (k % 64) = x.rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  simp [BitVec.getLsbD_rotateLeft]

theorem rotateRight_mod64 (x : Word) (k : Nat) : x.rotateRight (k % 64) = x.rotateRight k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  simp [BitVec.getLsbD_rotateRight]

/-- Composition law for 64-bit left rotation: `(x.rotateLeft a).rotateLeft b = x.rotateLeft (a + b)`. -/
theorem rotateLeft_add_64 (x : Word) (a b : Nat) :
    (x.rotateLeft a).rotateLeft b = x.rotateLeft (a + b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateLeft]
  have ha : a % 64 < 64 := Nat.mod_lt a (by omega)
  have hb : b % 64 < 64 := Nat.mod_lt b (by omega)
  have hab : (a + b) % 64 = (a % 64 + b % 64) % 64 := Nat.add_mod a b 64
  by_cases hsum : a % 64 + b % 64 < 64
  · have hab_lin : (a + b) % 64 = a % 64 + b % 64 := by
      rw [hab, Nat.mod_eq_of_lt hsum]
    by_cases h1 : i < b % 64
    · have h2 : ¬ (64 - b % 64 + i < a % 64) := by omega
      have h3 : i < (a + b) % 64 := by omega
      have hidx : 64 - b % 64 + i < 64 := by omega
      have harg : 64 - b % 64 + i - a % 64 = 64 - (a + b) % 64 + i := by omega
      simp [h1, h2, h3, hidx, harg]
    · by_cases h2 : i - b % 64 < a % 64
      · have h3 : i < (a + b) % 64 := by omega
        have harg : 64 - a % 64 + (i - b % 64) = 64 - (a + b) % 64 + i := by omega
        simp [h1, h2, h3, hi, harg]
      · have h3 : ¬ (i < (a + b) % 64) := by omega
        have hlt : i - b % 64 < 64 := by omega
        have harg : i - b % 64 - a % 64 = i - (a + b) % 64 := by omega
        simp [h1, h2, h3, hlt, hi, harg]
  · have hab_lin : (a + b) % 64 = a % 64 + b % 64 - 64 := by
      have hlt : a % 64 + b % 64 - 64 < 64 := by omega
      have hsub : a % 64 + b % 64 = (a % 64 + b % 64 - 64) + 64 := by omega
      rw [hab, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]; omega
    by_cases h1 : i < b % 64
    · by_cases h2 : 64 - b % 64 + i < a % 64
      · have h3 : i < (a + b) % 64 := by omega
        have harg : 64 - a % 64 + (64 - b % 64 + i) = 64 - (a + b) % 64 + i := by omega
        simp [h1, h2, h3, harg]
      · have h3 : ¬ (i < (a + b) % 64) := by omega
        have hidx : 64 - b % 64 + i < 64 := by omega
        have harg : 64 - b % 64 + i - a % 64 = i - (a + b) % 64 := by omega
        simp [h1, h2, h3, hidx, hi, harg]
    · have h2 : i - b % 64 < a % 64 := by omega
      have h3 : ¬ (i < (a + b) % 64) := by omega
      have harg : 64 - a % 64 + (i - b % 64) = i - (a + b) % 64 := by omega
      simp [h1, h2, h3, hi, harg]

/-- Composition law for 64-bit right rotation: `(x.rotateRight a).rotateRight b = x.rotateRight (a + b)`. -/
theorem rotateRight_add_64 (x : Word) (a b : Nat) :
    (x.rotateRight a).rotateRight b = x.rotateRight (a + b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateRight]
  have ha : a % 64 < 64 := Nat.mod_lt a (by omega)
  have hb : b % 64 < 64 := Nat.mod_lt b (by omega)
  have hab : (a + b) % 64 = (a % 64 + b % 64) % 64 := Nat.add_mod a b 64
  by_cases hsum : a % 64 + b % 64 < 64
  · have hab_lin : (a + b) % 64 = a % 64 + b % 64 := by
      rw [hab, Nat.mod_eq_of_lt hsum]
    by_cases h1 : i < 64 - b % 64
    · by_cases h2 : b % 64 + i < 64 - a % 64
      · have h3 : i < 64 - (a + b) % 64 := by omega
        have harg : a % 64 + (b % 64 + i) = (a + b) % 64 + i := by omega
        simp [h1, h2, h3, harg]
      · have h3 : ¬ (i < 64 - (a + b) % 64) := by omega
        have hidx : b % 64 + i < 64 := by omega
        have harg : b % 64 + i - (64 - a % 64) = i - (64 - (a + b) % 64) := by omega
        simp [h1, h2, h3, hidx, hi, harg]
    · have h2 : i - (64 - b % 64) < 64 - a % 64 := by omega
      have h3 : ¬ (i < 64 - (a + b) % 64) := by omega
      have harg : a % 64 + (i - (64 - b % 64)) = i - (64 - (a + b) % 64) := by omega
      simp [h1, h2, h3, hi, harg]
  · have hab_lin : (a + b) % 64 = a % 64 + b % 64 - 64 := by
      have hlt : a % 64 + b % 64 - 64 < 64 := by omega
      have hsub : a % 64 + b % 64 = (a % 64 + b % 64 - 64) + 64 := by omega
      rw [hab, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]; omega
    by_cases h1 : i < 64 - b % 64
    · have h2 : ¬ (b % 64 + i < 64 - a % 64) := by omega
      have h3 : i < 64 - (a + b) % 64 := by omega
      have hidx : b % 64 + i < 64 := by omega
      have harg : b % 64 + i - (64 - a % 64) = (a + b) % 64 + i := by omega
      simp [h1, h2, h3, hidx, harg]
    · by_cases h2 : i - (64 - b % 64) < 64 - a % 64
      · have h3 : i < 64 - (a + b) % 64 := by omega
        have harg : a % 64 + (i - (64 - b % 64)) = (a + b) % 64 + i := by omega
        simp [h1, h2, h3, hi, harg]
      · have h3 : ¬ (i < 64 - (a + b) % 64) := by omega
        have hidx : i - (64 - b % 64) < 64 := by omega
        have harg : i - (64 - b % 64) - (64 - a % 64) = i - (64 - (a + b) % 64) := by omega
        simp [h1, h2, h3, hidx, hi, harg]

/-- Invertibility: rotating left by `k` then right by `k` recovers `x`. -/
theorem rotateRight_rotateLeft_64 (x : Word) (k : Nat) :
    (x.rotateLeft k).rotateRight k = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateLeft]
  have hk : k % 64 < 64 := Nat.mod_lt k (by omega)
  by_cases h1 : i < 64 - k % 64
  · have h2 : ¬ (k % 64 + i < k % 64) := by omega
    have hlt : k % 64 + i < 64 := by omega
    have hsub : k % 64 + i - k % 64 = i := by omega
    simp [h1, h2, hlt, hsub]
  · have h2 : i - (64 - k % 64) < k % 64 := by omega
    have harg : 64 - k % 64 + (i - (64 - k % 64)) = i := by omega
    simp [h1, h2, hi, harg]

/-- Counted 1-bit left-rotate loop:
    ```
    for _ in 0..cnt:
      x = (x << 1) | (x >> 63)
    ``` -/
def scalarRotlLoop (x : Word) : Nat → Word
  | 0 => x
  | n + 1 => scalarRotlLoop (rotl1 x) n

/-- Counted 1-bit right-rotate loop:
    ```
    for _ in 0..cnt:
      x = (x >> 1) | (x << 63)
    ``` -/
def scalarRotrLoop (x : Word) : Nat → Word
  | 0 => x
  | n + 1 => scalarRotrLoop (rotr1 x) n

/-- Bulk `rotl` primitive (`rol x, (cnt & 63)`). -/
def bulkRotl (x : Word) (cnt : Nat) : Word := x.rotateLeft (cnt % 64)

/-- Bulk `rotr` primitive (`ror x, (cnt & 63)`). -/
def bulkRotr (x : Word) (cnt : Nat) : Word := x.rotateRight (cnt % 64)

/-- Exact bit-for-bit soundness of `scalarRotlLoop` lowering to `bulkRotl` for ALL `cnt : Nat`
    (including `cnt = 0`, odd `cnt`, and `cnt ≥ 64` wrap-around). -/
theorem scalarRotlLoop_eq_bulkRotl (x : Word) (cnt : Nat) :
    scalarRotlLoop x cnt = bulkRotl x cnt := by
  unfold bulkRotl
  rw [rotateLeft_mod64]
  induction cnt generalizing x with
  | zero =>
    simp [scalarRotlLoop, rotateLeft_zero_64]
  | succ n ih =>
    rw [scalarRotlLoop, ih, rotl1_eq_rotateLeft_one, rotateLeft_add_64, Nat.add_comm]

/-- Exact bit-for-bit soundness of `scalarRotrLoop` lowering to `bulkRotr` for ALL `cnt : Nat`. -/
theorem scalarRotrLoop_eq_bulkRotr (x : Word) (cnt : Nat) :
    scalarRotrLoop x cnt = bulkRotr x cnt := by
  unfold bulkRotr
  rw [rotateRight_mod64]
  induction cnt generalizing x with
  | zero =>
    simp [scalarRotrLoop, rotateRight_zero_64]
  | succ n ih =>
    rw [scalarRotrLoop, ih, rotr1_eq_rotateRight_one, rotateRight_add_64, Nat.add_comm]

/-- Empty trip-count (`cnt = 0`) leaves `x` untouched for both `rotl` and `rotr`. -/
theorem rot_empty_trip (x : Word) :
    bulkRotl x 0 = x ∧ bulkRotr x 0 = x := by
  exact ⟨rotateLeft_zero_64 x, rotateRight_zero_64 x⟩

/-- Cross-idiom conservation law: rotating a 64-bit word preserves `popcnt64`! -/
theorem popcntBits_rotl1_aux (x : Word) (n : Nat) (hn : n ≤ 63) :
    popcntBits (rotl1 x) (n + 1) = (if x.getLsbD 63 then 1 else 0) + popcntBits x n := by
  induction n with
  | zero =>
    simp only [popcntBits, rotl1_eq_rotateLeft_one, BitVec.getLsbD_rotateLeft]
    simp
  | succ k ih =>
    have hk : k ≤ 63 := by omega
    rw [popcntBits, ih hk, popcntBits]
    have hbit : (rotl1 x).getLsbD (k + 1) = x.getLsbD k := by
      rw [rotl1_eq_rotateLeft_one, BitVec.getLsbD_rotateLeft]
      have hlt : k + 1 < 64 := by omega
      simp [hlt]
    rw [hbit]
    omega

theorem popcnt64_rotl1 (x : Word) : popcnt64 (rotl1 x) = popcnt64 x := by
  unfold popcnt64
  have h : popcntBits (rotl1 x) 64 = (if x.getLsbD 63 then 1 else 0) + popcntBits x 63 :=
    popcntBits_rotl1_aux x 63 (by omega)
  have h64 : popcntBits x 64 = popcntBits x 63 + if x.getLsbD 63 then 1 else 0 := rfl
  omega

theorem popcnt64_scalarRotlLoop (x : Word) (k : Nat) :
    popcnt64 (scalarRotlLoop x k) = popcnt64 x := by
  induction k generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [scalarRotlLoop, ih, popcnt64_rotl1]

theorem popcnt64_rotateLeft (x : Word) (k : Nat) :
    popcnt64 (x.rotateLeft k) = popcnt64 x := by
  have h : x.rotateLeft k = scalarRotlLoop x k := by
    rw [scalarRotlLoop_eq_bulkRotl, bulkRotl, rotateLeft_mod64]
  rw [h]
  exact popcnt64_scalarRotlLoop x k

/-! --- Array-Wide Element-Wise `rotl` with Chunking + Odd Trip-Count Tail --- -/

/-- Original scalar array element-wise `rotl` loop:
    ```
    for k in 0..cnt:
      mem[dst + k] = rotl(mem[src + k], shift)
    ``` -/
def scalarArrayRotl (m : Mem) (dst src : Nat) : Nat → Nat → Mem
  | 0, _ => m
  | cnt + 1, shift =>
    scalarArrayRotl (writeWord m dst (bulkRotl (m src) shift)) (dst + 1) (src + 1) cnt shift

/-- Pure functional snapshot specification of bulk array `rotl`. -/
def bulkArrayRotl (m : Mem) (dst src cnt shift : Nat) : Mem :=
  fun i => if dst ≤ i ∧ i < dst + cnt then bulkRotl (m (src + (i - dst))) shift else m i

theorem scalarArrayRotl_add (m : Mem) (dst src n1 n2 shift : Nat) :
    scalarArrayRotl m dst src (n1 + n2) shift =
    scalarArrayRotl (scalarArrayRotl m dst src n1 shift) (dst + n1) (src + n1) n2 shift := by
  induction n1 generalizing m dst src with
  | zero => simp [scalarArrayRotl]
  | succ k ih =>
    have hEq : k + 1 + n2 = (k + n2) + 1 := by omega
    rw [hEq, scalarArrayRotl, scalarArrayRotl, ih]
    have hd : dst + 1 + k = dst + (k + 1) := by omega
    have hs : src + 1 + k = src + (k + 1) := by omega
    rw [hd, hs]

theorem scalarArrayRotl_eq_bulkArrayRotl (m : Mem) (dst src cnt shift : Nat)
    (hsafe : ForwardCopySafe dst src cnt) :
    scalarArrayRotl m dst src cnt shift = bulkArrayRotl m dst src cnt shift := by
  induction cnt generalizing m dst src with
  | zero =>
    funext i
    simp only [scalarArrayRotl, bulkArrayRotl]
    split
    · omega
    · rfl
  | succ n ih =>
    rw [scalarArrayRotl]
    have hsafe' : ForwardCopySafe (dst + 1) (src + 1) n := by
      rcases hsafe with h1 | h2
      · left; omega
      · right; omega
    rw [ih _ (dst + 1) (src + 1) hsafe']
    funext i
    simp only [bulkArrayRotl, writeWord]
    by_cases htail : dst + 1 ≤ i ∧ i < dst + 1 + n
    · have hfull : dst ≤ i ∧ i < dst + (n + 1) := by omega
      have hidx : src + 1 + (i - (dst + 1)) = src + (i - dst) := by omega
      have hne : src + (i - dst) ≠ dst := by
        rcases hsafe with h1 | h2 <;> omega
      simp [htail, hfull, hidx, hne]
    · by_cases h0 : i = dst
      · subst h0
        simp; intro h; omega
      · have hfull : ¬ (dst ≤ i ∧ i < dst + (n + 1)) := by omega
        simp [htail, h0, hfull]

/-- Chunked array `rotl` (load chunk, rotate each lane, store chunk) + scalar odd tail. -/
def vecRotlChunk (chunk : Nat) (m : Mem) (dst src shift : Nat) : Mem :=
  storeVecList m dst ((loadVecChunk m src chunk).map (fun w => bulkRotl w shift))

theorem storeVecList_map_loadVecChunk (f : Word → Word) (mCur mOrig : Mem) (dst src k : Nat) :
    storeVecList mCur dst ((loadVecChunk mOrig src k).map f) =
    fun i => if dst ≤ i ∧ i < dst + k then f (mOrig (src + (i - dst))) else mCur i := by
  induction k generalizing mCur dst src with
  | zero =>
    funext i
    simp only [loadVecChunk, List.map_nil, storeVecList]
    split
    · omega
    · rfl
  | succ n ih =>
    simp only [loadVecChunk, List.map_cons, storeVecList]
    rw [ih]
    funext i
    simp only [writeWord]
    by_cases htail : dst + 1 ≤ i ∧ i < dst + 1 + n
    · have hfull : dst ≤ i ∧ i < dst + (n + 1) := by omega
      have hidx : src + 1 + (i - (dst + 1)) = src + (i - dst) := by omega
      simp [htail, hfull, hidx]
    · by_cases h0 : i = dst
      · subst h0
        simp; intro h; omega
      · have hfull : ¬ (dst ≤ i ∧ i < dst + (n + 1)) := by omega
        simp [htail, h0, hfull]

def vecArrayRotlMain (chunk : Nat) (m : Mem) (dst src : Nat) : Nat → Nat → Mem
  | 0, _ => m
  | q + 1, shift =>
    vecArrayRotlMain chunk (vecRotlChunk chunk m dst src shift) (dst + chunk) (src + chunk) q shift

theorem vecArrayRotlMain_eq_scalar (chunk : Nat) (m : Mem) (dst src q shift : Nat)
    (hsafe : ForwardCopySafe dst src (q * chunk)) :
    vecArrayRotlMain chunk m dst src q shift = scalarArrayRotl m dst src (q * chunk) shift := by
  induction q generalizing m dst src with
  | zero => simp [vecArrayRotlMain, scalarArrayRotl]
  | succ q ih =>
    rw [vecArrayRotlMain]
    have hMul : (q + 1) * chunk = chunk + q * chunk := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hsafeChunk : ForwardCopySafe dst src chunk := by
      rcases hsafe with h1 | h2
      · left; exact h1
      · right; omega
    have hsafeTail : ForwardCopySafe (dst + chunk) (src + chunk) (q * chunk) := by
      rw [hMul] at hsafe
      exact forwardCopySafe_shift hsafe
    rw [ih _ _ _ hsafeTail]
    have hchunkEq : vecRotlChunk chunk m dst src shift = scalarArrayRotl m dst src chunk shift := by
      unfold vecRotlChunk
      rw [storeVecList_map_loadVecChunk, scalarArrayRotl_eq_bulkArrayRotl m dst src chunk shift hsafeChunk]
      rfl
    rw [hchunkEq, hMul, scalarArrayRotl_add]

def loweredArrayRotl (chunk : Nat) (m : Mem) (dst src cnt shift : Nat) : Mem :=
  let q := cnt / chunk
  let r := cnt % chunk
  let mVec := vecArrayRotlMain chunk m dst src q shift
  scalarArrayRotl mVec (dst + q * chunk) (src + q * chunk) r shift

/-- Exact soundness of chunked `loweredArrayRotl` (including in-place `dst = src` and disjoint). -/
theorem loweredArrayRotl_eq_bulk (chunk : Nat) (_hchunk : 0 < chunk)
    (m : Mem) (dst src cnt shift : Nat) (hsafe : ForwardCopySafe dst src cnt) :
    loweredArrayRotl chunk m dst src cnt shift = bulkArrayRotl m dst src cnt shift := by
  simp only [loweredArrayRotl]
  have hdiv : cnt / chunk * chunk + cnt % chunk = cnt := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod cnt chunk
  have hsafeMain : ForwardCopySafe dst src (cnt / chunk * chunk) := by
    rcases hsafe with h1 | h2
    · left; exact h1
    · right; omega
  rw [vecArrayRotlMain_eq_scalar chunk m dst src (cnt / chunk) shift hsafeMain]
  rw [← scalarArrayRotl_add, hdiv]
  exact scalarArrayRotl_eq_bulkArrayRotl m dst src cnt shift hsafe

/-! ============================================================================
    Part 7: 2x Pure ALU Unrolling, Small-Step Operational Semantics, Progress,
            Preservation & Master End-to-End Pass Soundness
    ============================================================================ -/

/-- Original scalar pure-ALU counted loop (`x64_detect_unroll_2x` / `arm64_detect_unroll_2x`). -/
def scalarAluLoop (body : List PureAluOp) (acc : Word) : Nat → Word
  | 0 => acc
  | cnt + 1 => scalarAluLoop body (evalPureAluBody body acc) cnt

theorem scalarAluLoop_add (body : List PureAluOp) (acc : Word) (n1 n2 : Nat) :
    scalarAluLoop body acc (n1 + n2) = scalarAluLoop body (scalarAluLoop body acc n1) n2 := by
  induction n1 generalizing acc with
  | zero => simp [scalarAluLoop]
  | succ k ih =>
    have hEq : k + 1 + n2 = (k + n2) + 1 := by omega
    rw [hEq, scalarAluLoop, scalarAluLoop, ih]

/-- 2x-unrolled main loop (`body ++ body` per iteration for `q = cnt / 2`). -/
def unroll2xAluMain (body : List PureAluOp) (acc : Word) : Nat → Word
  | 0 => acc
  | q + 1 => unroll2xAluMain body (evalPureAluBody (body ++ body) acc) q

theorem unroll2xAluMain_eq_scalar (body : List PureAluOp) (acc : Word) (q : Nat) :
    unroll2xAluMain body acc q = scalarAluLoop body acc (2 * q) := by
  induction q generalizing acc with
  | zero => simp [unroll2xAluMain, scalarAluLoop]
  | succ q ih =>
    rw [unroll2xAluMain, evalPureAluBody_append, ih]
    have hEq : 2 * (q + 1) = 2 + 2 * q := by omega
    rw [hEq, scalarAluLoop_add]
    rfl

/-- Lowered 2x-unrolled ALU loop + 1-iteration odd epilogue (`cnt % 2`). -/
def loweredUnroll2xAlu (body : List PureAluOp) (acc : Word) (cnt : Nat) : Word :=
  let q := cnt / 2
  let r := cnt % 2
  let accMain := unroll2xAluMain body acc q
  if r = 1 then evalPureAluBody body accMain else accMain

theorem loweredUnroll2xAlu_eq_scalar (body : List PureAluOp) (acc : Word) (cnt : Nat) :
    loweredUnroll2xAlu body acc cnt = scalarAluLoop body acc cnt := by
  simp only [loweredUnroll2xAlu]
  rw [unroll2xAluMain_eq_scalar]
  have hmod : cnt % 2 = 0 ∨ cnt % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · have hEq : 2 * (cnt / 2) = cnt := by omega
    simp [h0, hEq]
  · have hEq : cnt = 2 * (cnt / 2) + 1 := by omega
    simp only [h1, ↓reduceIte]
    conv => rhs; rw [hEq, scalarAluLoop_add]
    rfl

/-! --- Unified Small-Step Operational Semantics for Canonical 4-Block Counted Loops --- -/

/-- Canonical 4-block CFG program counter (`0=entry`, `1=header`, `2=body`, `3=exit`). -/
inductive CfgBlock where
  | entry
  | header
  | body
  | exit
  deriving DecidableEq, Repr

/-- Pure counted-loop kernel executed in `body`. -/
inductive LoopKernel where
  | memsetK (dst : Nat) (val : Word)
  | stridedFillK (dst stride : Nat) (val : Word)
  | memcpyK (dst src : Nat)
  | popcntShiftK
  | rotlK
  | rotrK
  | aluK (ops : List PureAluOp)
  deriving DecidableEq, Repr

/-- Operational state of a canonical 4-block counted loop. -/
structure LoopExecState where
  blk : CfgBlock
  done : Nat
  rem : Nat
  mem : Mem
  acc : Word
  accNat : Nat

/-- Single body-iteration state transition for a `LoopKernel`. -/
def stepBodyKernel (k : LoopKernel) (s : LoopExecState) : LoopExecState :=
  match k with
  | .memsetK dst val =>
    { s with blk := .header, done := s.done + 1, rem := s.rem - 1,
             mem := writeWord s.mem (dst + s.done) val }
  | .stridedFillK dst stride val =>
    { s with blk := .header, done := s.done + 1, rem := s.rem - 1,
             mem := writeWord s.mem (dst + s.done * stride) val }
  | .memcpyK dst src =>
    { s with blk := .header, done := s.done + 1, rem := s.rem - 1,
             mem := writeWord s.mem (dst + s.done) (s.mem (src + s.done)) }
  | .popcntShiftK =>
    { s with blk := .header, done := s.done + 1, rem := s.rem - 1,
             acc := s.acc >>> 1,
             accNat := s.accNat + if s.acc.getLsbD 0 then 1 else 0 }
  | .rotlK =>
    { s with blk := .header, done := s.done + 1, rem := s.rem - 1,
             acc := rotl1 s.acc }
  | .rotrK =>
    { s with blk := .header, done := s.done + 1, rem := s.rem - 1,
             acc := rotr1 s.acc }
  | .aluK ops =>
    { s with blk := .header, done := s.done + 1, rem := s.rem - 1,
             acc := evalPureAluBody ops s.acc }

/-- Small-step operational semantics relation `LoopStep k s s'`. -/
inductive LoopStep (k : LoopKernel) : LoopExecState → LoopExecState → Prop where
  | entryToHeader (s : LoopExecState) (h : s.blk = .entry) :
      LoopStep k s { s with blk := .header }
  | headerToExit (s : LoopExecState) (h : s.blk = .header) (h0 : s.rem = 0) :
      LoopStep k s { s with blk := .exit }
  | headerToBody (s : LoopExecState) (h : s.blk = .header) (hpos : 0 < s.rem) :
      LoopStep k s { s with blk := .body }
  | bodyToHeader (s : LoopExecState) (h : s.blk = .body) (hpos : 0 < s.rem) :
      LoopStep k s (stepBodyKernel k s)

/-- Reflexive-transitive closure with exact step count (`LoopStepsN k n s s'`). -/
inductive LoopStepsN (k : LoopKernel) : Nat → LoopExecState → LoopExecState → Prop where
  | refl (s : LoopExecState) : LoopStepsN k 0 s s
  | step {n : Nat} {s1 s2 s3 : LoopExecState} :
      LoopStep k s1 s2 → LoopStepsN k n s2 s3 → LoopStepsN k (n + 1) s1 s3

/-- Determinism of small-step operational semantics. -/
theorem loopStep_deterministic {k : LoopKernel} {s s1 s2 : LoopExecState}
    (h1 : LoopStep k s s1) (h2 : LoopStep k s s2) : s1 = s2 := by
  cases h1 <;> cases h2 <;> simp_all <;> omega

/-- Progress theorem: every non-`exit` state with `blk = .body → 0 < rem` can take a step. -/
theorem loopStep_progress (k : LoopKernel) (s : LoopExecState)
    (hwf : s.blk = .body → 0 < s.rem) (hne : s.blk ≠ .exit) :
    ∃ s', LoopStep k s s' := by
  cases hblk : s.blk with
  | entry => exact ⟨{ s with blk := .header }, LoopStep.entryToHeader s hblk⟩
  | header =>
    cases hrem : s.rem with
    | zero => exact ⟨{ s with blk := .exit }, LoopStep.headerToExit s hblk hrem⟩
    | succ r => exact ⟨{ s with blk := .body }, LoopStep.headerToBody s hblk (by omega)⟩
  | body => exact ⟨stepBodyKernel k s, LoopStep.bodyToHeader s hblk (hwf hblk)⟩
  | exit => exact absurd hblk hne

/-- Terminal state theorem: `exit` states take no further steps. -/
theorem loopStep_exit_terminal (k : LoopKernel) (s : LoopExecState) (h : s.blk = .exit) :
    ¬ ∃ s', LoopStep k s s' := by
  rintro ⟨s', hs⟩
  cases hs <;> simp_all

/-- Preservation of total trip count `done + rem` across every single small step. -/
theorem loopStep_preserves_trip_sum {k : LoopKernel} {s s' : LoopExecState}
    (hstep : LoopStep k s s') : s'.done + s'.rem = s.done + s.rem := by
  cases hstep with
  | entryToHeader _ => rfl
  | headerToExit _ _ => rfl
  | headerToBody _ _ => rfl
  | bodyToHeader _ hpos =>
    cases k <;> simp [stepBodyKernel] <;> omega

/-- Preservation of well-formedness invariant (`blk = .body → 0 < rem`). -/
theorem loopStep_preserves_wf {k : LoopKernel} {s s' : LoopExecState}
    (hstep : LoopStep k s s') : s'.blk = .body → 0 < s'.rem := by
  cases hstep with
  | entryToHeader _ => intro h; cases h
  | headerToExit _ _ => intro h; cases h
  | headerToBody _ hpos => intro _; exact hpos
  | bodyToHeader _ _ => cases k <;> (intro h; cases h)

/-- Step-level memory frame preservation for `memsetK`: every step leaves memory
    outside `[dst, dst + (done + rem))` untouched. -/
theorem loopStep_memset_frame {dst : Nat} {val : Word} {s s' : LoopExecState}
    (hstep : LoopStep (.memsetK dst val) s s') (i : Nat)
    (hout : ¬ InRange dst (s.done + s.rem) i) :
    s'.mem i = s.mem i := by
  cases hstep with
  | entryToHeader _ => rfl
  | headerToExit _ _ => rfl
  | headerToBody _ _ => rfl
  | bodyToHeader _ hpos =>
    simp only [stepBodyKernel, writeWord]
    have hne : i ≠ dst + s.done := by
      intro heq
      apply hout
      unfold InRange
      omega
    simp [hne]

/-- Step-level memory frame preservation for `memcpyK`. -/
theorem loopStep_memcpy_frame {dst src : Nat} {s s' : LoopExecState}
    (hstep : LoopStep (.memcpyK dst src) s s') (i : Nat)
    (hout : ¬ InRange dst (s.done + s.rem) i) :
    s'.mem i = s.mem i := by
  cases hstep with
  | entryToHeader _ => rfl
  | headerToExit _ _ => rfl
  | headerToBody _ _ => rfl
  | bodyToHeader _ hpos =>
    simp only [stepBodyKernel, writeWord]
    have hne : i ≠ dst + s.done := by
      intro heq
      apply hout
      unfold InRange
      omega
    simp [hne]

/-- Exact multi-step termination & big-step equivalence for `memsetK`:
    from `header` with `rem` iterations left, reaches `exit` in `2 * rem + 1` steps
    with memory `scalarMemset s.mem (dst + s.done) s.rem val`. -/
theorem loopSteps_memset_header (dst : Nat) (val : Word) (rem : Nat) :
    ∀ (done : Nat) (m : Mem) (acc : Word) (accNat : Nat),
      LoopStepsN (.memsetK dst val) (2 * rem + 1)
        ⟨.header, done, rem, m, acc, accNat⟩
        ⟨.exit, done + rem, 0, scalarMemset m (dst + done) rem val, acc, accNat⟩ := by
  induction rem with
  | zero =>
    intro done m acc accNat
    refine LoopStepsN.step (LoopStep.headerToExit _ rfl rfl) (LoopStepsN.refl _)
  | succ r ih =>
    intro done m acc accNat
    have h1 : LoopStep (.memsetK dst val)
        ⟨.header, done, r + 1, m, acc, accNat⟩
        ⟨.body, done, r + 1, m, acc, accNat⟩ :=
      LoopStep.headerToBody _ rfl (Nat.zero_lt_succ r)
    have h2 : LoopStep (.memsetK dst val)
        ⟨.body, done, r + 1, m, acc, accNat⟩
        ⟨.header, done + 1, r, writeWord m (dst + done) val, acc, accNat⟩ :=
      LoopStep.bodyToHeader _ rfl (Nat.zero_lt_succ r)
    have htail := ih (done + 1) (writeWord m (dst + done) val) acc accNat
    have hdone : done + 1 + r = done + (r + 1) := by omega
    have haddr : dst + (done + 1) = dst + done + 1 := by omega
    have hsteps : (2 * r + 1) + 1 + 1 = 2 * (r + 1) + 1 := by omega
    rw [hdone, haddr] at htail
    rw [← hsteps]
    exact LoopStepsN.step h1 (LoopStepsN.step h2 htail)

/-- Exact multi-step termination & big-step equivalence for `memcpyK`. -/
theorem loopSteps_memcpy_header (dst src : Nat) (rem : Nat) :
    ∀ (done : Nat) (m : Mem) (acc : Word) (accNat : Nat),
      LoopStepsN (.memcpyK dst src) (2 * rem + 1)
        ⟨.header, done, rem, m, acc, accNat⟩
        ⟨.exit, done + rem, 0, scalarMemcpy m (dst + done) (src + done) rem, acc, accNat⟩ := by
  induction rem with
  | zero =>
    intro done m acc accNat
    refine LoopStepsN.step (LoopStep.headerToExit _ rfl rfl) (LoopStepsN.refl _)
  | succ r ih =>
    intro done m acc accNat
    have h1 : LoopStep (.memcpyK dst src)
        ⟨.header, done, r + 1, m, acc, accNat⟩
        ⟨.body, done, r + 1, m, acc, accNat⟩ :=
      LoopStep.headerToBody _ rfl (Nat.zero_lt_succ r)
    have h2 : LoopStep (.memcpyK dst src)
        ⟨.body, done, r + 1, m, acc, accNat⟩
        ⟨.header, done + 1, r, writeWord m (dst + done) (m (src + done)), acc, accNat⟩ :=
      LoopStep.bodyToHeader _ rfl (Nat.zero_lt_succ r)
    have htail := ih (done + 1) (writeWord m (dst + done) (m (src + done))) acc accNat
    have hdone : done + 1 + r = done + (r + 1) := by omega
    have hd : dst + (done + 1) = dst + done + 1 := by omega
    have hs : src + (done + 1) = src + done + 1 := by omega
    have hsteps : (2 * r + 1) + 1 + 1 = 2 * (r + 1) + 1 := by omega
    rw [hdone, hd, hs] at htail
    rw [← hsteps]
    exact LoopStepsN.step h1 (LoopStepsN.step h2 htail)

/-- Exact multi-step termination & big-step equivalence for `rotlK`. -/
theorem loopSteps_rotl_header (rem : Nat) :
    ∀ (done : Nat) (m : Mem) (acc : Word) (accNat : Nat),
      LoopStepsN .rotlK (2 * rem + 1)
        ⟨.header, done, rem, m, acc, accNat⟩
        ⟨.exit, done + rem, 0, m, scalarRotlLoop acc rem, accNat⟩ := by
  induction rem with
  | zero =>
    intro done m acc accNat
    refine LoopStepsN.step (LoopStep.headerToExit _ rfl rfl) (LoopStepsN.refl _)
  | succ r ih =>
    intro done m acc accNat
    have h1 : LoopStep .rotlK
        ⟨.header, done, r + 1, m, acc, accNat⟩
        ⟨.body, done, r + 1, m, acc, accNat⟩ :=
      LoopStep.headerToBody _ rfl (Nat.zero_lt_succ r)
    have h2 : LoopStep .rotlK
        ⟨.body, done, r + 1, m, acc, accNat⟩
        ⟨.header, done + 1, r, m, rotl1 acc, accNat⟩ :=
      LoopStep.bodyToHeader _ rfl (Nat.zero_lt_succ r)
    have htail := ih (done + 1) m (rotl1 acc) accNat
    have hdone : done + 1 + r = done + (r + 1) := by omega
    have hsteps : (2 * r + 1) + 1 + 1 = 2 * (r + 1) + 1 := by omega
    rw [hdone] at htail
    rw [← hsteps]
    exact LoopStepsN.step h1 (LoopStepsN.step h2 htail)

/-- Exact multi-step termination & big-step equivalence for `popcntShiftK`. -/
theorem loopSteps_popcnt_header (rem : Nat) :
    ∀ (done : Nat) (m : Mem) (acc : Word) (accNat : Nat),
      ∃ accFinal,
        LoopStepsN .popcntShiftK (2 * rem + 1)
          ⟨.header, done, rem, m, acc, accNat⟩
          ⟨.exit, done + rem, 0, m, accFinal, scalarPopcntShiftLoop acc accNat rem⟩ := by
  induction rem with
  | zero =>
    intro done m acc accNat
    exact ⟨acc, LoopStepsN.step (LoopStep.headerToExit _ rfl rfl) (LoopStepsN.refl _)⟩
  | succ r ih =>
    intro done m acc accNat
    have h1 : LoopStep .popcntShiftK
        ⟨.header, done, r + 1, m, acc, accNat⟩
        ⟨.body, done, r + 1, m, acc, accNat⟩ :=
      LoopStep.headerToBody _ rfl (Nat.zero_lt_succ r)
    have h2 : LoopStep .popcntShiftK
        ⟨.body, done, r + 1, m, acc, accNat⟩
        ⟨.header, done + 1, r, m, acc >>> 1, accNat + if acc.getLsbD 0 then 1 else 0⟩ :=
      LoopStep.bodyToHeader _ rfl (Nat.zero_lt_succ r)
    obtain ⟨accF, htail⟩ := ih (done + 1) m (acc >>> 1) (accNat + if acc.getLsbD 0 then 1 else 0)
    have hdone : done + 1 + r = done + (r + 1) := by omega
    have hsteps : (2 * r + 1) + 1 + 1 = 2 * (r + 1) + 1 := by omega
    rw [hdone] at htail
    refine ⟨accF, ?_⟩
    rw [← hsteps]
    exact LoopStepsN.step h1 (LoopStepsN.step h2 htail)

/-! --- Master End-to-End Loop-Idiom Lowering Soundness Theorems --- -/

/-- Master Theorem 1 (`memset` end-to-end):
    Whenever `detectMemset` succeeds for `arch` (`x64` AVX2 4-word or `arm64` 2-word `stp`),
    the original canonical 4-block small-step loop terminates in `2 * cnt + 2` steps with
    final memory identically equal to `loweredMemset chunk m dst cnt val` (and `bulkMemset`),
    preserving every address outside `[dst, dst + cnt)` and rejecting `cryptosafe`. -/
theorem master_memset_idiom_sound (arch : TargetArch) (cfg : CountedLoopCfg)
    (dstReg cntReg scratchReg : RegId) (val : Word)
    (chunk : Nat) (isZero : Bool)
    (hdet : detectMemset arch cfg dstReg cntReg scratchReg val =
            some (.memsetPlan chunk dstReg cntReg scratchReg val isZero))
    (m : Mem) (dst cnt : Nat) :
    cfg.cryptosafe = false ∧
    0 < chunk ∧
    LoopStepsN (.memsetK dst val) (2 * cnt + 2)
      ⟨.entry, 0, cnt, m, 0#64, 0⟩
      ⟨.exit, cnt, 0, loweredMemset chunk m dst cnt val, 0#64, 0⟩ ∧
    loweredMemset chunk m dst cnt val = bulkMemset m dst cnt val ∧
    (∀ i, ¬ InRange dst cnt i → loweredMemset chunk m dst cnt val i = m i) := by
  have hmain : cfg.cryptosafe = false ∧ 0 < chunk := by
    cases arch <;> simp only [detectMemset] at hdet <;> split at hdet
    · rename_i hcond
      injection hdet with hplan
      injection hplan with hch _
      subst hch
      simp only [Bool.and_eq_true] at hcond
      exact ⟨hasCountedLoopCfg_not_cryptosafe hcond.1.1.2, by decide⟩
    · cases hdet
    · rename_i hcond
      injection hdet with hplan
      injection hplan with hch _
      subst hch
      simp only [Bool.and_eq_true] at hcond
      exact ⟨hasCountedLoopCfg_not_cryptosafe hcond.1.1.2, by decide⟩
    · cases hdet
  obtain ⟨hcrypto, hchunk⟩ := hmain
  have hbulk := loweredMemset_eq_bulkMemset chunk hchunk m dst cnt val
  have hscalar := loweredMemset_eq_scalarMemset chunk hchunk m dst cnt val
  have hsteps : LoopStepsN (.memsetK dst val) (2 * cnt + 2)
      ⟨.entry, 0, cnt, m, 0#64, 0⟩
      ⟨.exit, cnt, 0, loweredMemset chunk m dst cnt val, 0#64, 0⟩ := by
    rw [hscalar]
    have hentry := LoopStep.entryToHeader (k := .memsetK dst val) ⟨.entry, 0, cnt, m, 0#64, 0⟩ rfl
    have hhdr := loopSteps_memset_header dst val cnt 0 m 0#64 0
    simp only [Nat.zero_add, Nat.add_zero] at hhdr
    exact LoopStepsN.step hentry hhdr
  exact ⟨hcrypto, hchunk, hsteps, hbulk,
         fun i hout => loweredMemset_frame_preservation chunk hchunk m dst cnt i val hout⟩

/-- Master Theorem 2 (`memcpy` end-to-end):
    Whenever `detectMemcpy` succeeds AND the non-overlap guard `DisjointRanges dst src cnt` holds,
    the original canonical 4-block small-step copy loop terminates in `2 * cnt + 2` steps with
    final memory identically equal to `loweredMemcpy chunk m dst src cnt` (and `bulkMemcpy`),
    preserving both the source region and all out-of-range addresses. -/
theorem master_memcpy_idiom_sound (arch : TargetArch) (cfg : CountedLoopCfg)
    (dstReg srcReg cntReg scratchReg : RegId) (chunk : Nat)
    (hdet : detectMemcpy arch cfg dstReg srcReg cntReg scratchReg =
            some (.memcpyPlan chunk dstReg srcReg cntReg scratchReg))
    (m : Mem) (dst src cnt : Nat)
    (hdisj : DisjointRanges dst src cnt) :
    cfg.cryptosafe = false ∧
    0 < chunk ∧
    LoopStepsN (.memcpyK dst src) (2 * cnt + 2)
      ⟨.entry, 0, cnt, m, 0#64, 0⟩
      ⟨.exit, cnt, 0, loweredMemcpy chunk m dst src cnt, 0#64, 0⟩ ∧
    loweredMemcpy chunk m dst src cnt = bulkMemcpy m dst src cnt ∧
    (∀ i, InRange src cnt i → loweredMemcpy chunk m dst src cnt i = m i) := by
  have hmain : cfg.cryptosafe = false ∧ 0 < chunk := by
    cases arch <;> simp only [detectMemcpy] at hdet <;> split at hdet
    · rename_i hcond
      injection hdet with hplan
      injection hplan with hch _
      simp only [Bool.and_eq_true] at hcond
      refine ⟨hasCountedLoopCfg_not_cryptosafe hcond.1.1.2, ?_⟩
      cases havx : cfg.features.hasAVX2 <;> simp [havx] at hch <;> subst hch <;> decide
    · cases hdet
    · rename_i hcond
      injection hdet with hplan
      injection hplan with hch _
      subst hch
      simp only [Bool.and_eq_true] at hcond
      exact ⟨hasCountedLoopCfg_not_cryptosafe hcond.1.1.2, by decide⟩
    · cases hdet
  obtain ⟨hcrypto, hchunk⟩ := hmain
  have hbulk := loweredMemcpy_eq_bulkMemcpy_of_disjoint chunk hchunk m dst src cnt hdisj
  have hscalar := loweredMemcpy_eq_scalarMemcpy_of_forwardSafe chunk hchunk m dst src cnt
                    (disjointRanges_implies_forwardCopySafe hdisj)
  have hsteps : LoopStepsN (.memcpyK dst src) (2 * cnt + 2)
      ⟨.entry, 0, cnt, m, 0#64, 0⟩
      ⟨.exit, cnt, 0, loweredMemcpy chunk m dst src cnt, 0#64, 0⟩ := by
    rw [hscalar]
    have hentry := LoopStep.entryToHeader (k := .memcpyK dst src) ⟨.entry, 0, cnt, m, 0#64, 0⟩ rfl
    have hhdr := loopSteps_memcpy_header dst src cnt 0 m 0#64 0
    simp only [Nat.zero_add, Nat.add_zero] at hhdr
    exact LoopStepsN.step hentry hhdr
  exact ⟨hcrypto, hchunk, hsteps, hbulk,
         fun i hsrc => loweredMemcpy_preserves_source chunk hchunk m dst src cnt i hdisj hsrc⟩

/-- Master Theorem 3 (`popcnt` & `rot` end-to-end):
    Whenever `detectPopcntScalar` or `detectRotScalar` succeeds, the canonical 4-block
    counted loop executes to `exit` in exact step count with final result identically equal
    to `popcnt64` / `bulkRotl` / `bulkRotr` while leaving memory untouched. -/
theorem master_popcnt_rot_idiom_sound (cfg : CountedLoopCfg)
    (srcReg accReg : RegId)
    (hpop : detectPopcntScalar cfg srcReg accReg = some (.popcntScalarPlan srcReg accReg))
    (m : Mem) (x : Word) (cnt : Nat) :
    cfg.cryptosafe = false ∧
    (∃ accF, LoopStepsN .popcntShiftK (2 * 64 + 2)
      ⟨.entry, 0, 64, m, x, 0⟩
      ⟨.exit, 64, 0, m, accF, popcnt64 x⟩) ∧
    kernighanPopcnt 64 x 0 = popcnt64 x ∧
    LoopStepsN .rotlK (2 * cnt + 2)
      ⟨.entry, 0, cnt, m, x, 0⟩
      ⟨.exit, cnt, 0, m, bulkRotl x cnt, 0⟩ ∧
    popcnt64 (bulkRotl x cnt) = popcnt64 x := by
  unfold detectPopcntScalar at hpop
  split at hpop
  · rename_i hcond
    have hcfg : hasCountedLoopCfg cfg = true := by
      simp only [Bool.and_eq_true] at hcond
      exact hcond.1.1.2
    have hcrypto : cfg.cryptosafe = false := hasCountedLoopCfg_not_cryptosafe hcfg
    refine ⟨hcrypto, ?_, kernighanPopcnt64_eq_popcnt64 x, ?_, ?_⟩
    · obtain ⟨accF, hhdr⟩ := loopSteps_popcnt_header 64 0 m x 0
      rw [Nat.zero_add, scalarPopcntShiftLoop64_eq_popcnt64] at hhdr
      exact ⟨accF, LoopStepsN.step (LoopStep.entryToHeader _ rfl) hhdr⟩
    · have hhdr := loopSteps_rotl_header cnt 0 m x 0
      rw [Nat.zero_add, scalarRotlLoop_eq_bulkRotl] at hhdr
      exact LoopStepsN.step (LoopStep.entryToHeader _ rfl) hhdr
    · unfold bulkRotl
      exact popcnt64_rotateLeft x (cnt % 64)
  · cases hpop



/-! ============================================================================
    Part 8: Explicit Negative-Control Counterexample Theorems (`¬ ...`),
            Kernel-Checked Executable Witnesses (`rfl` / `decide`), & Audits
    ============================================================================ -/

/-- Negative Control 1: Omitting the non-overlap guard (`DisjointRanges` / `ForwardCopySafe`)
    breaks equivalence between `scalarMemcpy` and `bulkMemcpy`.
    Witness: `m = [10, 20, 30, ...]`, `dst = 1`, `src = 0`, `cnt = 2`.
    `scalarMemcpy` propagates `10` into both slot 1 and slot 2, while `bulkMemcpy` copies `20` to slot 2. -/
theorem neg_ctrl_memcpy_overlap_breaks_bulk_equiv :
    ¬ (∀ m dst src cnt, scalarMemcpy m dst src cnt = bulkMemcpy m dst src cnt) := by
  intro hall
  let m : Mem := fun i => if i = 0 then 10#64 else if i = 1 then 20#64 else 30#64
  have h := congrFun (hall m 1 0 2) 2
  have hne : scalarMemcpy m 1 0 2 2 ≠ bulkMemcpy m 1 0 2 2 := by decide
  exact hne h

/-- Negative Control 2: Without `ForwardCopySafe`, chunked 16B `loweredMemcpy` (`chunk = 2`)
    diverges from `scalarMemcpy` because the 2-word vector load reads `[src, src+1]` BEFORE
    writing `[dst, dst+1]`. Witness: `dst = 1, src = 0, cnt = 2`. -/
theorem neg_ctrl_memcpy_overlap_breaks_chunk_vs_scalar :
    ¬ (∀ m dst src cnt, loweredMemcpy CHUNK_2X m dst src cnt = scalarMemcpy m dst src cnt) := by
  intro hall
  let m : Mem := fun i => if i = 0 then 10#64 else if i = 1 then 20#64 else 30#64
  have h := congrFun (hall m 1 0 2) 2
  have hne : loweredMemcpy CHUNK_2X m 1 0 2 2 ≠ scalarMemcpy m 1 0 2 2 := by decide
  exact hne h

/-- Negative Control 3: Omitting the scalar odd/remainder tail loop on AVX2 `memset` (`chunk = 4`)
    leaves index `dst + 4` unwritten when `cnt = 5`. -/
theorem neg_ctrl_missing_odd_tail_corrupts_memset :
    ¬ (∀ m dst cnt val,
        vecMemsetMainLoop CHUNK_4X m dst (cnt / CHUNK_4X) val = bulkMemset m dst cnt val) := by
  intro hall
  let m : Mem := fun _ => 0#64
  have h := congrFun (hall m 0 5 99#64) 4
  have hne : vecMemsetMainLoop CHUNK_4X m 0 (5 / CHUNK_4X) 99#64 4 ≠ bulkMemset m 0 5 99#64 4 := by
    decide
  exact hne h

/-- Negative Control 4: Omitting the scalar odd tail loop on 16B `memcpy` (`chunk = 2`)
    leaves index `dst + 2` uncopied when `cnt = 3`, even when ranges are strictly disjoint. -/
theorem neg_ctrl_missing_odd_tail_corrupts_memcpy :
    ¬ (∀ m dst src cnt, DisjointRanges dst src cnt →
        vecMemcpyMainLoop CHUNK_2X m dst src (cnt / CHUNK_2X) = bulkMemcpy m dst src cnt) := by
  intro hall
  let m : Mem := fun i => BitVec.ofNat 64 (i + 1)
  have hdisj : DisjointRanges 10 0 3 := by unfold DisjointRanges; omega
  have h := congrFun (hall m 10 0 3 hdisj) 12
  have hne : vecMemcpyMainLoop CHUNK_2X m 10 0 (3 / CHUNK_2X) 12 ≠ bulkMemcpy m 10 0 3 12 := by
    decide
  exact hne h

/-- Negative Control 5: Omitting the empty trip-count (`cnt = 0`) entry guard
    (executing an unguarded do-while vector store) corrupts memory at `dst`. -/
theorem neg_ctrl_unguarded_zero_trip_corrupts_memory :
    ¬ (∀ m dst val, storeVecChunk CHUNK_4X m dst val = bulkMemset m dst 0 val) := by
  intro hall
  let m : Mem := fun _ => 7#64
  have h := congrFun (hall m 0 42#64) 0
  have hne : storeVecChunk CHUNK_4X m 0 42#64 0 ≠ bulkMemset m 0 0 42#64 0 := by decide
  exact hne h

/-- Negative Control 6: Zero stride (`strideBytes = 0`) is rejected fail-closed by
    `detectStridedFill4x`, and fails `ValidByteStride`. -/
theorem neg_ctrl_zero_stride_rejected (cfg : CountedLoopCfg) (d c v : RegId) :
    ¬ ValidByteStride 0 ∧ detectStridedFill4x cfg d c v 0 = none := by
  constructor
  · intro ⟨hlo, _, _⟩
    simp [WORD_BYTES] at hlo
  · simp [detectStridedFill4x, WORD_BYTES]

/-- Negative Control 7: Unaligned stride (`strideBytes = 12`, not a multiple of 8) is rejected
    fail-closed by `detectStridedFill4x`. -/
theorem neg_ctrl_unaligned_stride_rejected (cfg : CountedLoopCfg) (d c v : RegId) :
    ¬ ValidByteStride 12 ∧ detectStridedFill4x cfg d c v 12 = none := by
  constructor
  · intro ⟨_, _, hmod⟩
    simp [WORD_BYTES] at hmod
  · simp [detectStridedFill4x, WORD_BYTES]

/-- Negative Control 8: Aliased register operands (`dstReg = cntReg`) are rejected fail-closed
    by `detectMemset` and `detectMemcpy`. -/
theorem neg_ctrl_aliased_regs_rejected (arch : TargetArch) (cfg : CountedLoopCfg)
    (r srcReg scratchReg : RegId) (val : Word) :
    detectMemset arch cfg r r scratchReg val = none ∧
    detectMemcpy arch cfg r srcReg r scratchReg = none := by
  constructor
  · cases arch <;> simp [detectMemset, regsDistinct]
  · cases arch <;> simp [detectMemcpy, regsDistinct]

/-- Negative Control 9: Constant-time `cryptosafe` functions MUST NOT be rewritten to any
    bulk/vectorized idiom (strict security barrier). -/
theorem neg_ctrl_cryptosafe_rejected_all_idioms (arch : TargetArch) (cfg : CountedLoopCfg)
    (r0 r1 r2 r3 : RegId) (val : Word) (ops : List PureAluOp) (hc : cfg.cryptosafe = true) :
    detectMemset arch cfg r0 r1 r2 val = none ∧
    detectStridedFill4x cfg r0 r1 r2 16 = none ∧
    detectMemcpy arch cfg r0 r1 r2 r3 = none ∧
    detectPopcntScalar cfg r0 r1 = none ∧
    detectRotScalar true cfg r0 r1 = none ∧
    detectUnroll2x cfg r0 r1 ops = none :=
  ⟨detectMemset_rejects_cryptosafe arch cfg r0 r1 r2 val hc,
   detectStridedFill4x_rejects_cryptosafe cfg r0 r1 r2 16 hc,
   detectMemcpy_rejects_cryptosafe arch cfg r0 r1 r2 r3 hc,
   detectPopcntScalar_rejects_cryptosafe cfg r0 r1 hc,
   detectRotScalar_rejects_cryptosafe true cfg r0 r1 hc,
   detectUnroll2x_rejects_cryptosafe cfg r0 r1 ops hc⟩

/-- Negative Control 10: Loop bodies containing `call` or secret `wipe` barriers are rejected
    fail-closed by `bodyIsCallFree` and `detectMemset` / `detectMemcpy`. -/
theorem neg_ctrl_call_or_wipe_body_rejected (arch : TargetArch) (cfg : CountedLoopCfg)
    (r0 r1 r2 r3 : RegId) (val : Word)
    (hbad : .call ∈ cfg.bodyOps ∨ .wipe ∈ cfg.bodyOps) :
    bodyIsCallFree cfg.bodyOps = false ∧
    detectMemset arch cfg r0 r1 r2 val = none ∧
    detectMemcpy arch cfg r0 r1 r2 r3 = none := by
  have hcf : bodyIsCallFree cfg.bodyOps = false := by
    cases h : bodyIsCallFree cfg.bodyOps
    · rfl
    · exfalso
      rw [bodyIsCallFree_iff] at h
      rcases hbad with hcall | hwipe
      · have h1 := h .call hcall; simp [isCallOrWipe] at h1
      · have h1 := h .wipe hwipe; simp [isCallOrWipe] at h1
  refine ⟨hcf, ?_, ?_⟩
  · cases arch <;> simp [detectMemset, hcf]
  · cases arch <;> simp [detectMemcpy, hcf]

/-- Negative Control 11: Lowering `rotl` to naive left shift `x <<< cnt` (without wrap-around)
    fails at `cnt = 1` when the MSB is set (and at `cnt = 64`). -/
theorem neg_ctrl_rot_naive_shift_fails :
    ¬ (∀ x cnt, scalarRotlLoop x cnt = x <<< cnt) := by
  intro hall
  have h := hall (1#64 <<< 63) 1
  have hne : scalarRotlLoop (1#64 <<< 63) 1 ≠ (1#64 <<< 63) <<< 1 := by decide
  exact hne h

/-- Negative Control 12: Truncating the shift-test `popcnt` loop to 63 iterations misses bit 63
    (`1#64 <<< 63`), breaking equivalence with `popcnt64`. -/
theorem neg_ctrl_popcnt_truncated_63_misses_msb :
    ¬ (∀ x, scalarPopcntShiftLoop x 0 63 = popcnt64 x) := by
  intro hall
  have h := hall (1#64 <<< 63)
  have hne : scalarPopcntShiftLoop (1#64 <<< 63) 0 63 ≠ popcnt64 (1#64 <<< 63) := by decide
  exact hne h

/-- Negative Control 13: Omitting the odd-trip epilogue in `unroll_2x` fails for `cnt = 3`. -/
theorem neg_ctrl_unroll2x_missing_odd_epilogue_fails :
    ¬ (∀ body acc cnt, unroll2xAluMain body acc (cnt / 2) = scalarAluLoop body acc cnt) := by
  intro hall
  have h := hall [.addImm 1#64] 0#64 3
  have hne : unroll2xAluMain [.addImm 1#64] 0#64 (3 / 2) ≠ scalarAluLoop [.addImm 1#64] 0#64 3 := by
    decide
  exact hne h

/-! --- Kernel-Checked Executable Positive Witnesses (`rfl` / `decide`) --- -/

theorem witness_memset_avx2_odd_5 :
    loweredMemset CHUNK_4X (fun _ => 0#64) 2 5 42#64 6 = 42#64 ∧
    loweredMemset CHUNK_4X (fun _ => 0#64) 2 5 42#64 7 = 0#64 ∧
    loweredMemset CHUNK_4X (fun _ => 0#64) 2 5 42#64 1 = 0#64 := by
  decide

theorem witness_memset_empty_0 :
    loweredMemset CHUNK_4X (fun i => BitVec.ofNat 64 i) 3 0 99#64 3 = 3#64 := by
  decide

theorem witness_strided_fill_4x_odd_5 :
    loweredStridedFill4x (fun _ => 0#64) 1 5 3 77#64 13 = 77#64 ∧
    loweredStridedFill4x (fun _ => 0#64) 1 5 3 77#64 12 = 0#64 ∧
    loweredStridedFill4x (fun _ => 0#64) 1 5 3 77#64 16 = 0#64 := by
  decide

theorem witness_memcpy_sse2_odd_5 :
    let m : Mem := fun i => BitVec.ofNat 64 (i + 100)
    loweredMemcpy CHUNK_2X m 20 5 5 24 = 109#64 ∧
    loweredMemcpy CHUNK_2X m 20 5 5 25 = 125#64 ∧
    loweredMemcpy CHUNK_2X m 20 5 5 5 = 105#64 := by
  decide

theorem witness_popcnt_shift_and_kernighan :
    popcnt64 0#64 = 0 ∧
    popcnt64 1#64 = 1 ∧
    popcnt64 (0x8000000000000001#64) = 2 ∧
    popcnt64 (0xAAAAAAAAAAAAAAAA#64) = 32 ∧
    popcnt64 (0xFFFFFFFFFFFFFFFF#64) = 64 ∧
    kernighanPopcnt 64 (0xAAAAAAAAAAAAAAAA#64) 0 = 32 ∧
    scalarPopcntShiftLoop (0x8000000000000001#64) 0 64 = 2 := by
  decide

theorem witness_rotl_rotr_wrap64 :
    scalarRotlLoop (1#64 <<< 63) 1 = 1#64 ∧
    scalarRotlLoop (0x123456789ABCDEF0#64) 64 = 0x123456789ABCDEF0#64 ∧
    scalarRotlLoop (0x123456789ABCDEF0#64) 65 = bulkRotl (0x123456789ABCDEF0#64) 1 ∧
    bulkRotr (bulkRotl (0x123456789ABCDEF0#64) 19) 19 = 0x123456789ABCDEF0#64 := by
  simp only [scalarRotlLoop_eq_bulkRotl]
  decide

theorem witness_unroll2x_odd_5 :
    loweredUnroll2xAlu [.addImm 3#64, .xorImm 1#64] 10#64 5 =
    scalarAluLoop [.addImm 3#64, .xorImm 1#64] 10#64 5 := by
  decide

end ZedVerify.LoopIdiomMemsetMemcpySound

/-! --- Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`) --- -/

/-- info: 'ZedVerify.LoopIdiomMemsetMemcpySound.master_memset_idiom_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LoopIdiomMemsetMemcpySound.master_memset_idiom_sound

/-- info: 'ZedVerify.LoopIdiomMemsetMemcpySound.master_memcpy_idiom_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LoopIdiomMemsetMemcpySound.master_memcpy_idiom_sound

/-- info: 'ZedVerify.LoopIdiomMemsetMemcpySound.master_popcnt_rot_idiom_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LoopIdiomMemsetMemcpySound.master_popcnt_rot_idiom_sound

/-- info: 'ZedVerify.LoopIdiomMemsetMemcpySound.loweredStridedFill4x_eq_scalar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LoopIdiomMemsetMemcpySound.loweredStridedFill4x_eq_scalar

/-- info: 'ZedVerify.LoopIdiomMemsetMemcpySound.kernighanPopcnt64_eq_popcnt64' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LoopIdiomMemsetMemcpySound.kernighanPopcnt64_eq_popcnt64

/-- info: 'ZedVerify.LoopIdiomMemsetMemcpySound.scalarRotlLoop_eq_bulkRotl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LoopIdiomMemsetMemcpySound.scalarRotlLoop_eq_bulkRotl

/-- info: 'ZedVerify.LoopIdiomMemsetMemcpySound.loweredArrayRotl_eq_bulk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LoopIdiomMemsetMemcpySound.loweredArrayRotl_eq_bulk

/-- info: 'ZedVerify.LoopIdiomMemsetMemcpySound.loweredUnroll2xAlu_eq_scalar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LoopIdiomMemsetMemcpySound.loweredUnroll2xAlu_eq_scalar

/-- info: 'ZedVerify.LoopIdiomMemsetMemcpySound.loopStep_deterministic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LoopIdiomMemsetMemcpySound.loopStep_deterministic

/-- info: 'ZedVerify.LoopIdiomMemsetMemcpySound.loopStep_progress' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LoopIdiomMemsetMemcpySound.loopStep_progress

/-- info: 'ZedVerify.LoopIdiomMemsetMemcpySound.neg_ctrl_memcpy_overlap_breaks_bulk_equiv' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.LoopIdiomMemsetMemcpySound.neg_ctrl_memcpy_overlap_breaks_bulk_equiv

/-- info: 'ZedVerify.LoopIdiomMemsetMemcpySound.neg_ctrl_cryptosafe_rejected_all_idioms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LoopIdiomMemsetMemcpySound.neg_ctrl_cryptosafe_rejected_all_idioms
