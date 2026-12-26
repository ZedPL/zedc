/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  ARM64 NEON Non-Contracting `f64x2` + Adjacent `LDP`/`STP` Fusion +
  Branchless `CSEL`/`CSINC`/`CSINV` + Integer `MADD`/`MSUB` Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Arm64NeonLdpStpCselSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing four AArch64 backend optimization invariants:

    Part 1 — AArch64 Architectural Machine State & Register/Memory Primitives
      - Models 64-bit GPRs (`X0..X30` + `XZR`/`SP`), 128-bit NEON/FP registers
        (`V0..V31` as 2x64-bit `f64x2` lanes), `NZCV` condition flags, and
        64-bit address-indexed memory (`BitVec 64 -> BitVec 64`).
      - Models `@cryptosafe` function preservation (constant-time DIT guard).

    Part 2 — Adjacent Load/Store Pair Fusion into `LDP` / `STP`
      - Models ARMv8-A signed 7-bit scaled offset (`imm in [-512, 504]`, `imm % 8 = 0`)
        with exact 7-bit two's-complement encode/decode round-trip.
      - Proves full machine-state equivalence between adjacent `LDR; LDR` and `LDP`
        (both normal and reversed order, for both GPR `X` and FP `D` pairs) under
        the exact architectural guards (`rt1 != rt2`, `rt1 != rn`, aligned in-range
        offset, no barrier, non-`@cryptosafe`).
      - Proves full machine-state equivalence between adjacent `STR; STR` and `STP`
        (both normal and reversed order, for both GPR `X` and FP `D` pairs), proving
        non-aliasing of `base + imm` and `base + (imm + 8)` in `BitVec 64` for all
        bases and offsets.
      - Proves SP writeback prologue (`SUB SP, SP, #f; STR; STR` -> `STP [SP, #-f]!`)
        and epilogue (`LDR; LDR; ADD SP, SP, #f` -> `LDP [SP], #f`) equivalence.
      - Constructive negative-control counterexamples proving base-clobber (`rt1 = rn`),
        duplicate load target (`rt1 = rt2`), unaligned/out-of-range offsets, and
        `@cryptosafe` functions must be rejected fail-closed.

    Part 3 — Branchless `CSEL` / `CSINC` / `CSINV` (and `CSET`) Lowering Soundness
      - Models all 16 AArch64 condition codes (`Cond`), `evalCond`, and `invertCond`.
      - Proves exact condition-inversion duality (`evalCond (invertCond c) f = !(evalCond c f)`
        for all branch conditions `c != .al, .nv`) and involution.
      - Proves full machine-state equivalence (including `NZCV` and memory preservation)
        between two-arm/one-arm branch diamonds and branchless `CSEL`, `CSINC`, `CSINV`,
        and `CSET`, including register aliasing (`rd = rn`, `rd = rm`, `rn = rm`, `XZR`).
      - Constructive negative-control counterexample proving side-effecting branch arms
        cannot be fused into `CSEL`.

    Part 4 — Integer `MADD` / `MSUB` Fusion & Exact 32-Bit Encoding Soundness
      - Proves exact modulo-2^64 (`BitVec 64`) equivalence of `MUL; ADD` (both operand
        orders) -> `MADD` and `MUL; SUB` (`Xa - Xn*Xm`) -> `MSUB` on full machine state
        (exact equality when `xd = xt`, and exact equality on all live registers `r != xt`
        when `xt` is dead).
      - Models exact ARMv8-A 32-bit `MADD` (`0x9B000000`) and `MSUB` (`0x9B008000`)
        encoders and round-trip decoder, proving lossless decode and opcode disjointness.
      - Constructive negative-control counterexamples for reversed subtraction
        (`Xn*Xm - Xa` != `MSUB`), checked-overflow arithmetic, and live-temp clobber.

    Part 5 — Strict Non-Contracting NEON `FMUL.2D` + `FADD.2D` Soundness
      - Models exact 64-bit IEEE-754 bit-patterns (`F64Bits := BitVec 64`) and 128-bit
        NEON `v.2d` registers (`NeonV2`) over an opaque non-associative `F64Oracle`
        with zero algebraic axioms.
      - Proves the contraction gate (`-ffp-contract=off` and `@approx` guard) rejects
        silent `FMLA.2D` whenever strict IEEE-754 mode or `-ffp-contract=off` is active.
      - Proves exact 32-bit ARMv8-A NEON `FMUL.2D`, `FADD.2D`, `FMLA.2D` encoding
        round-trip and pairwise opcode disjointness.
      - Proves bit-exact array equivalence between strip-mined 2-wide NEON
        (`n / 2` vector pairs + `n % 2` scalar tail) and scalar reference loops for
        every array length `n : Nat`.
      - Constructive IEEE-754 binary64 cancellation counterexample
        (`(1 + 2^-52) * (1 - 2^-52) + (-1.0)`): non-contracting `FMUL.2D` + `FADD.2D`
        yields `+0.0` (`0x0000000000000000`) whereas contracted `FMLA.2D` yields
        `-2^-104` (`0xB970000000000000`), proving silent `FMLA.2D` breaks IEEE-754
        bit-exactness.

    Part 6 — Master Composition Theorem & Zero-Trust Axiom Audit
-/

namespace ZedVerify.Arm64NeonLdpStpCselSound

-- ============================================================================
-- PART 1: AArch64 Architectural State & Basic Primitives
-- ============================================================================

/-- 64-bit machine word (exact modulo 2^64). -/
abbrev Word64 := BitVec 64

/-- Exact 64-bit IEEE-754 binary64 bit pattern (preserves `-0.0`, subnormals, NaN payloads). -/
abbrev F64Bits := BitVec 64

/-- AArch64 5-bit register index (`0..30` = X0..X30, `31` = XZR in data-processing or SP in base). -/
abbrev Reg := Fin 32

/-- Register index 31 (XZR / SP depending on instruction context). -/
def regZR : Reg := ⟨31, by decide⟩

/-- 128-bit AArch64 NEON `V.2D` vector register holding two 64-bit `f64` lanes. -/
structure NeonV2 where
  lo : F64Bits
  hi : F64Bits
  deriving DecidableEq, Repr

/-- AArch64 NZCV processor condition flags. -/
structure Nzcv where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving DecidableEq, Repr

/-- Function-level constant-time protection mode (`@cryptosafe` / ARMv8.4-DIT). -/
inductive CryptoSafeMode where
  | normal
  | cryptosafe
  deriving DecidableEq, Repr

/-- Architectural AArch64 machine state. -/
structure ArmState where
  regs  : Reg → Word64
  sp    : Word64
  vregs : Reg → NeonV2
  mem   : Word64 → Word64
  nzcv  : Nzcv

/-- Read GPR `r` in data-processing context (`r = 31` reads `XZR = 0`). -/
def ArmState.readGpr (s : ArmState) (r : Reg) : Word64 :=
  if r = regZR then 0#64 else s.regs r

/-- Write GPR `r` in data-processing context (writes to `XZR = 31` are discarded). -/
def ArmState.writeGpr (s : ArmState) (r : Reg) (v : Word64) : ArmState :=
  if r = regZR then s
  else { s with regs := fun r' => if r' = r then v else s.regs r' }

/-- Read base register `rn` in load/store addressing context (`rn = 31` reads `SP`). -/
def ArmState.readBase (s : ArmState) (rn : Reg) : Word64 :=
  if rn = regZR then s.sp else s.regs rn

/-- Read low 64-bit lane (`D` scalar register) of NEON register `vt`. -/
def ArmState.readD (s : ArmState) (vt : Reg) : F64Bits :=
  (s.vregs vt).lo

/-- Write low 64-bit lane (`D` scalar register) of NEON register `vt`, zeroing upper 64 bits
    per ARMv8-A `LDR Dt` / `LDP Dt1, Dt2` architectural semantics. -/
def ArmState.writeD (s : ArmState) (vt : Reg) (v : F64Bits) : ArmState :=
  { s with vregs := fun r' => if r' = vt then ⟨v, 0#64⟩ else s.vregs r' }

/-- Write 64-bit memory slot at address `addr`. -/
def ArmState.writeMem (s : ArmState) (addr : Word64) (v : Word64) : ArmState :=
  { s with mem := fun a => if a = addr then v else s.mem a }

/-- Update stack pointer `SP`. -/
def ArmState.writeSp (s : ArmState) (newSp : Word64) : ArmState :=
  { s with sp := newSp }

/-- Convert signed integer byte offset to 64-bit two's-complement `BitVec 64`. -/
def intToWord64 (k : Int) : Word64 :=
  BitVec.ofInt 64 k

theorem armState_ext (s1 s2 : ArmState)
    (hregs : s1.regs = s2.regs)
    (hsp : s1.sp = s2.sp)
    (hvregs : s1.vregs = s2.vregs)
    (hmem : s1.mem = s2.mem)
    (hnzcv : s1.nzcv = s2.nzcv) : s1 = s2 := by
  cases s1; cases s2
  simp only at hregs hsp hvregs hmem hnzcv
  subst hregs; subst hsp; subst hvregs; subst hmem; subst hnzcv
  rfl

theorem readBase_writeGpr_ne (s : ArmState) (rt rn : Reg) (v : Word64) (hne : rt ≠ rn) :
    (s.writeGpr rt v).readBase rn = s.readBase rn := by
  unfold ArmState.writeGpr ArmState.readBase
  by_cases hrt : rt = regZR
  · simp [hrt]
  · by_cases hrn : rn = regZR
    · simp [hrt, hrn]
    · have hne' : rn ≠ rt := Ne.symm hne
      simp [hrt, hrn, hne']

theorem readGpr_writeGpr_self (s : ArmState) (r : Reg) (v : Word64) (hne : r ≠ regZR) :
    (s.writeGpr r v).readGpr r = v := by
  unfold ArmState.writeGpr ArmState.readGpr
  simp [hne]

theorem readGpr_writeGpr_ne (s : ArmState) (r1 r2 : Reg) (v : Word64) (hne : r2 ≠ r1) :
    (s.writeGpr r1 v).readGpr r2 = s.readGpr r2 := by
  unfold ArmState.writeGpr ArmState.readGpr
  by_cases h1 : r1 = regZR
  · simp [h1]
  · by_cases h2 : r2 = regZR
    · simp [h2]
    · simp [h1, h2, hne]

/-- Crucial 64-bit address non-aliasing lemma: `base + imm` and `base + (imm + 8)`
    are ALWAYS distinct 64-bit addresses in `BitVec 64` for every `base` and `imm`. -/
theorem addr_plus8_ne (base : Word64) (imm : Int) :
    base + intToWord64 imm ≠ base + intToWord64 (imm + 8) := by
  intro h
  have h1 : intToWord64 (imm + 8) = intToWord64 imm + 8#64 := by
    unfold intToWord64
    rw [BitVec.ofInt_add]
    rfl
  rw [h1, ← BitVec.add_assoc] at h
  have hsub := congrArg (fun x => x - (base + intToWord64 imm)) h
  rw [BitVec.sub_self, BitVec.add_comm (base + intToWord64 imm) 8#64, BitVec.add_sub_cancel] at hsub
  exact absurd hsub (by decide)

-- ============================================================================
-- PART 2: Adjacent Load/Store Pair Fusion into `LDP` / `STP`
-- ============================================================================

/-- ARMv8-A 64-bit `LDP`/`STP` signed 7-bit scaled offset validity:
    `imm ∈ [-512, 504]` and `imm % 8 = 0` (i.e., `imm / 8 ∈ [-64, 63]`). -/
def validLdpStpImm (imm : Int) : Bool :=
  decide (-512 ≤ imm ∧ imm ≤ 504 ∧ imm % 8 = 0)

/-- Encode a valid 64-bit `LDP`/`STP` byte offset into its 7-bit signed `imm7` bitfield (`0..127`). -/
def encodeImm7 (imm : Int) : Option (BitVec 7) :=
  if validLdpStpImm imm then
    some (BitVec.ofInt 7 (imm / 8))
  else
    none

/-- Decode a 7-bit signed `imm7` bitfield back into a scaled byte offset (`imm7.toInt * 8`). -/
def decodeImm7 (imm7 : BitVec 7) : Int :=
  imm7.toInt * 8

/-- Exact round-trip soundness of ARMv8-A 7-bit signed scaled `LDP`/`STP` offset encoding. -/
theorem encodeImm7_decodeImm7_roundtrip (imm : Int) (h : validLdpStpImm imm = true) :
    ∃ imm7, encodeImm7 imm = some imm7 ∧ decodeImm7 imm7 = imm := by
  unfold validLdpStpImm at h
  have h' : -512 ≤ imm ∧ imm ≤ 504 ∧ imm % 8 = 0 := of_decide_eq_true h
  refine ⟨BitVec.ofInt 7 (imm / 8), ?_, ?_⟩
  · unfold encodeImm7
    simp [validLdpStpImm, h']
  · unfold decodeImm7
    rw [BitVec.toInt_ofInt]
    have hpow : (2 ^ 7 : Nat) = 128 := rfl
    rw [hpow]
    simp only [Int.bmod]
    omega

/-- Guard predicate for fusing two adjacent 64-bit GPR loads into `LDP Xt1, Xt2, [Xn, #imm]`.
    Matches `arm64_opt_ldp_stp_pair_helpers.zed`:
      - Non-`@cryptosafe`
      - No branch-target or relocation barrier on the second instruction
      - `imm` is 8-byte aligned and in `[-512, 504]`
      - `rt1 ≠ rt2` (ARMv8-A forbids duplicate load targets in `LDP`)
      - `rt1 ≠ rn` (first `LDR` must not clobber base register `rn` before second `LDR`). -/
def canFuseLdpGpr (cs : CryptoSafeMode) (hasBarrier : Bool)
    (rt1 rt2 rn : Reg) (imm : Int) : Bool :=
  (cs == .normal) && !hasBarrier && validLdpStpImm imm && (rt1 != rt2) && (rt1 != rn)

/-- Guard predicate for fusing two adjacent 64-bit GPR stores into `STP Xt1, Xt2, [Xn, #imm]`. -/
def canFuseStpGpr (cs : CryptoSafeMode) (hasBarrier : Bool) (imm : Int) : Bool :=
  (cs == .normal) && !hasBarrier && validLdpStpImm imm

/-- Guard predicate for fusing two adjacent 64-bit FP `D` loads into `LDP Dt1, Dt2, [Xn, #imm]`.
    FP loads never write GPRs, so base-register clobber (`rn`) is impossible; only `vt1 ≠ vt2`
    is required alongside alignment, range, barrier, and `@cryptosafe` guards. -/
def canFuseLdpFp (cs : CryptoSafeMode) (hasBarrier : Bool)
    (vt1 vt2 : Reg) (imm : Int) : Bool :=
  (cs == .normal) && !hasBarrier && validLdpStpImm imm && (vt1 != vt2)

/-- Guard predicate for fusing two adjacent 64-bit FP `D` stores into `STP Dt1, Dt2, [Xn, #imm]`. -/
def canFuseStpFp (cs : CryptoSafeMode) (hasBarrier : Bool) (imm : Int) : Bool :=
  (cs == .normal) && !hasBarrier && validLdpStpImm imm

-- Operational semantics of single and paired loads/stores

def execLdrGpr (rt rn : Reg) (imm : Int) (s : ArmState) : ArmState :=
  let addr := s.readBase rn + intToWord64 imm
  s.writeGpr rt (s.mem addr)

def execStrGpr (rt rn : Reg) (imm : Int) (s : ArmState) : ArmState :=
  let addr := s.readBase rn + intToWord64 imm
  s.writeMem addr (s.readGpr rt)

def execLdpGpr (rt1 rt2 rn : Reg) (imm : Int) (s : ArmState) : ArmState :=
  let base := s.readBase rn
  let v1 := s.mem (base + intToWord64 imm)
  let v2 := s.mem (base + intToWord64 (imm + 8))
  (s.writeGpr rt1 v1).writeGpr rt2 v2

def execStpGpr (rt1 rt2 rn : Reg) (imm : Int) (s : ArmState) : ArmState :=
  let base := s.readBase rn
  let v1 := s.readGpr rt1
  let v2 := s.readGpr rt2
  (s.writeMem (base + intToWord64 imm) v1).writeMem (base + intToWord64 (imm + 8)) v2

def execLdrFp (vt rn : Reg) (imm : Int) (s : ArmState) : ArmState :=
  let addr := s.readBase rn + intToWord64 imm
  s.writeD vt (s.mem addr)

def execStrFp (vt rn : Reg) (imm : Int) (s : ArmState) : ArmState :=
  let addr := s.readBase rn + intToWord64 imm
  s.writeMem addr (s.readD vt)

def execLdpFp (vt1 vt2 rn : Reg) (imm : Int) (s : ArmState) : ArmState :=
  let base := s.readBase rn
  let v1 := s.mem (base + intToWord64 imm)
  let v2 := s.mem (base + intToWord64 (imm + 8))
  (s.writeD vt1 v1).writeD vt2 v2

def execStpFp (vt1 vt2 rn : Reg) (imm : Int) (s : ArmState) : ArmState :=
  let base := s.readBase rn
  let v1 := s.readD vt1
  let v2 := s.readD vt2
  (s.writeMem (base + intToWord64 imm) v1).writeMem (base + intToWord64 (imm + 8)) v2

/-- Commutativity of two GPR writes to distinct registers. -/
theorem writeGpr_comm (s : ArmState) (r1 r2 : Reg) (v1 v2 : Word64) (hne : r1 ≠ r2) :
    (s.writeGpr r1 v1).writeGpr r2 v2 = (s.writeGpr r2 v2).writeGpr r1 v1 := by
  unfold ArmState.writeGpr
  by_cases h1 : r1 = regZR <;> by_cases h2 : r2 = regZR
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp only [h1, h2, ↓reduceIte]
    apply armState_ext <;> try rfl
    funext r
    by_cases hr1 : r = r1 <;> by_cases hr2 : r = r2
    · subst hr1; exact absurd hr2 hne
    · subst hr1; simp [hne]
    · subst hr2; simp [Ne.symm hne]
    · simp [hr1, hr2]

/-- Commutativity of two FP `D` writes to distinct vector registers. -/
theorem writeD_comm (s : ArmState) (v1Reg v2Reg : Reg) (x1 x2 : F64Bits) (hne : v1Reg ≠ v2Reg) :
    (s.writeD v1Reg x1).writeD v2Reg x2 = (s.writeD v2Reg x2).writeD v1Reg x1 := by
  unfold ArmState.writeD
  apply armState_ext <;> try rfl
  funext r
  by_cases h1 : r = v1Reg <;> by_cases h2 : r = v2Reg
  · subst h1; exact absurd h2 hne
  · subst h1; simp [hne]
  · subst h2; simp [Ne.symm hne]
  · simp [h1, h2]

/-- Commutativity of two memory writes to distinct 64-bit addresses. -/
theorem writeMem_comm (s : ArmState) (a1 a2 v1 v2 : Word64) (hne : a1 ≠ a2) :
    (s.writeMem a1 v1).writeMem a2 v2 = (s.writeMem a2 v2).writeMem a1 v1 := by
  unfold ArmState.writeMem
  apply armState_ext <;> try rfl
  funext a
  by_cases h1 : a = a1 <;> by_cases h2 : a = a2
  · subst h1; exact absurd h2 hne
  · subst h1; simp [hne]
  · subst h2; simp [Ne.symm hne]
  · simp [h1, h2]

/-- Theorem 2.1 (Normal-order GPR `LDP` Fusion Soundness):
    `LDR Xt1, [Xn, #imm]; LDR Xt2, [Xn, #(imm+8)]` is observationally identical to
    `LDP Xt1, Xt2, [Xn, #imm]` whenever `canFuseLdpGpr` holds. -/
theorem ldp_gpr_fusion_sound (cs : CryptoSafeMode) (hasBarrier : Bool)
    (rt1 rt2 rn : Reg) (imm : Int) (s : ArmState)
    (hguard : canFuseLdpGpr cs hasBarrier rt1 rt2 rn imm = true) :
    execLdpGpr rt1 rt2 rn imm s =
      execLdrGpr rt2 rn (imm + 8) (execLdrGpr rt1 rn imm s) := by
  unfold canFuseLdpGpr at hguard
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hguard
  rcases hguard with ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hrt1_ne_rn⟩
  unfold execLdpGpr execLdrGpr
  have hbase : (s.writeGpr rt1 (s.mem (s.readBase rn + intToWord64 imm))).readBase rn =
      s.readBase rn := readBase_writeGpr_ne s rt1 rn _ hrt1_ne_rn
  have hmem : (s.writeGpr rt1 (s.mem (s.readBase rn + intToWord64 imm))).mem = s.mem := by
    unfold ArmState.writeGpr
    by_cases h : rt1 = regZR <;> simp [h]
  rw [hbase, hmem]

/-- Theorem 2.2 (Reversed-order GPR `LDP` Fusion Soundness):
    `LDR Xt2, [Xn, #(imm+8)]; LDR Xt1, [Xn, #imm]` is observationally identical to
    `LDP Xt1, Xt2, [Xn, #imm]` when `rt1 ≠ rt2` and `rt2 ≠ rn`. -/
theorem ldp_gpr_reversed_fusion_sound (cs : CryptoSafeMode) (hasBarrier : Bool)
    (rt1 rt2 rn : Reg) (imm : Int) (s : ArmState)
    (hguard : canFuseLdpGpr cs hasBarrier rt2 rt1 rn imm = true) :
    execLdpGpr rt1 rt2 rn imm s =
      execLdrGpr rt1 rn imm (execLdrGpr rt2 rn (imm + 8) s) := by
  unfold canFuseLdpGpr at hguard
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hguard
  rcases hguard with ⟨⟨⟨⟨_, _⟩, _⟩, hrt2_ne_rt1⟩, hrt2_ne_rn⟩
  unfold execLdpGpr execLdrGpr
  have hbase : (s.writeGpr rt2 (s.mem (s.readBase rn + intToWord64 (imm + 8)))).readBase rn =
      s.readBase rn := readBase_writeGpr_ne s rt2 rn _ hrt2_ne_rn
  have hmem : (s.writeGpr rt2 (s.mem (s.readBase rn + intToWord64 (imm + 8)))).mem = s.mem := by
    unfold ArmState.writeGpr
    by_cases h : rt2 = regZR <;> simp [h]
  rw [hbase, hmem]
  exact writeGpr_comm s rt1 rt2 _ _ (Ne.symm hrt2_ne_rt1)

/-- Theorem 2.3 (Normal-order GPR `STP` Fusion Soundness):
    `STR Xt1, [Xn, #imm]; STR Xt2, [Xn, #(imm+8)]` is observationally identical to
    `STP Xt1, Xt2, [Xn, #imm]` whenever `canFuseStpGpr` holds (even if `rt1 = rt2` or `rt1 = rn`). -/
theorem stp_gpr_fusion_sound (cs : CryptoSafeMode) (hasBarrier : Bool)
    (rt1 rt2 rn : Reg) (imm : Int) (s : ArmState)
    (_hguard : canFuseStpGpr cs hasBarrier imm = true) :
    execStpGpr rt1 rt2 rn imm s =
      execStrGpr rt2 rn (imm + 8) (execStrGpr rt1 rn imm s) := by
  unfold execStpGpr execStrGpr ArmState.writeMem ArmState.readBase ArmState.readGpr
  rfl

/-- Theorem 2.4 (Reversed-order GPR `STP` Fusion Soundness):
    `STR Xt2, [Xn, #(imm+8)]; STR Xt1, [Xn, #imm]` is observationally identical to
    `STP Xt1, Xt2, [Xn, #imm]` because `base + imm ≠ base + (imm + 8)` in `BitVec 64`. -/
theorem stp_gpr_reversed_fusion_sound (cs : CryptoSafeMode) (hasBarrier : Bool)
    (rt1 rt2 rn : Reg) (imm : Int) (s : ArmState)
    (_hguard : canFuseStpGpr cs hasBarrier imm = true) :
    execStpGpr rt1 rt2 rn imm s =
      execStrGpr rt1 rn imm (execStrGpr rt2 rn (imm + 8) s) := by
  unfold execStpGpr execStrGpr
  have hne : s.readBase rn + intToWord64 imm ≠ s.readBase rn + intToWord64 (imm + 8) :=
    addr_plus8_ne (s.readBase rn) imm
  have h1 : (s.writeMem (s.readBase rn + intToWord64 (imm + 8)) (s.readGpr rt2)).readBase rn =
      s.readBase rn := by unfold ArmState.writeMem ArmState.readBase; rfl
  have h2 : (s.writeMem (s.readBase rn + intToWord64 (imm + 8)) (s.readGpr rt2)).readGpr rt1 =
      s.readGpr rt1 := by unfold ArmState.writeMem ArmState.readGpr; rfl
  rw [h1, h2]
  exact writeMem_comm s _ _ _ _ hne

/-- Theorem 2.5 (FP `D` Register `LDP`/`STP` Fusion Soundness — Normal & Reversed). -/
theorem ldp_stp_fp_fusion_sound (cs : CryptoSafeMode) (hasBarrier : Bool)
    (vt1 vt2 rn : Reg) (imm : Int) (s : ArmState)
    (hLdp : canFuseLdpFp cs hasBarrier vt1 vt2 imm = true)
    (_hStp : canFuseStpFp cs hasBarrier imm = true) :
    (execLdpFp vt1 vt2 rn imm s = execLdrFp vt2 rn (imm + 8) (execLdrFp vt1 rn imm s)) ∧
    (execLdpFp vt1 vt2 rn imm s = execLdrFp vt1 rn imm (execLdrFp vt2 rn (imm + 8) s)) ∧
    (execStpFp vt1 vt2 rn imm s = execStrFp vt2 rn (imm + 8) (execStrFp vt1 rn imm s)) ∧
    (execStpFp vt1 vt2 rn imm s = execStrFp vt1 rn imm (execStrFp vt2 rn (imm + 8) s)) := by
  unfold canFuseLdpFp at hLdp
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hLdp
  rcases hLdp with ⟨⟨⟨_, _⟩, _⟩, hvt_ne⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold execLdpFp execLdrFp ArmState.writeD ArmState.readBase; rfl
  · unfold execLdpFp execLdrFp
    have hbase : (s.writeD vt2 (s.mem (s.readBase rn + intToWord64 (imm + 8)))).readBase rn =
        s.readBase rn := by unfold ArmState.writeD ArmState.readBase; rfl
    have hmem : (s.writeD vt2 (s.mem (s.readBase rn + intToWord64 (imm + 8)))).mem = s.mem := by
      unfold ArmState.writeD; rfl
    rw [hbase, hmem]
    exact writeD_comm s vt1 vt2 _ _ hvt_ne
  · unfold execStpFp execStrFp ArmState.writeMem ArmState.readBase ArmState.readD; rfl
  · unfold execStpFp execStrFp
    have hne : s.readBase rn + intToWord64 imm ≠ s.readBase rn + intToWord64 (imm + 8) :=
      addr_plus8_ne (s.readBase rn) imm
    have h1 : (s.writeMem (s.readBase rn + intToWord64 (imm + 8)) (s.readD vt2)).readBase rn =
        s.readBase rn := by unfold ArmState.writeMem ArmState.readBase; rfl
    have h2 : (s.writeMem (s.readBase rn + intToWord64 (imm + 8)) (s.readD vt2)).readD vt1 =
        s.readD vt1 := by unfold ArmState.writeMem ArmState.readD; rfl
    rw [h1, h2]
    exact writeMem_comm s _ _ _ _ hne

/-- Prologue SP pre-indexed `STP Xt1, Xt2, [SP, #-frame]!` semantics. -/
def execStpSpPre (rt1 rt2 : Reg) (frame : Int) (s : ArmState) : ArmState :=
  let newSp := s.sp - intToWord64 frame
  let s' := s.writeSp newSp
  (s'.writeMem (newSp + 0#64) (s.readGpr rt1)).writeMem (newSp + 8#64) (s.readGpr rt2)

/-- Epilogue SP post-indexed `LDP Xt1, Xt2, [SP], #frame` semantics. -/
def execLdpSpPost (rt1 rt2 : Reg) (frame : Int) (s : ArmState) : ArmState :=
  let v1 := s.mem (s.sp + 0#64)
  let v2 := s.mem (s.sp + 8#64)
  ((s.writeGpr rt1 v1).writeGpr rt2 v2).writeSp (s.sp + intToWord64 frame)

/-- Theorem 2.6 (Prologue `STP [SP, #-frame]!` & Epilogue `LDP [SP], #frame` Fusion Soundness):
    When neither `rt1` nor `rt2` is `SP`/`XZR`, prologue `SUB SP, SP, #f; STR; STR`
    equals `STP [SP, #-f]!`, and epilogue `LDR; LDR; ADD SP, SP, #f` equals `LDP [SP], #f`. -/
theorem prologue_epilogue_sp_writeback_sound (rt1 rt2 : Reg) (frame : Int) (s : ArmState)
    (hrt1_ne_zr : rt1 ≠ regZR) (_hrt2_ne_zr : rt2 ≠ regZR) :
    (execStpSpPre rt1 rt2 frame s =
      execStrGpr rt2 regZR 8 (execStrGpr rt1 regZR 0 (s.writeSp (s.sp - intToWord64 frame)))) ∧
    (execLdpSpPost rt1 rt2 frame s =
      (execLdrGpr rt2 regZR 8 (execLdrGpr rt1 regZR 0 s)).writeSp (s.sp + intToWord64 frame)) := by
  constructor
  · unfold execStpSpPre execStrGpr ArmState.writeSp ArmState.writeMem ArmState.readBase
      ArmState.readGpr intToWord64
    rfl
  · unfold execLdpSpPost execLdrGpr ArmState.writeSp ArmState.writeGpr ArmState.readBase intToWord64
    simp [hrt1_ne_zr]

-- Negative-control counterexamples for Part 2

/-- Negative Control 2A: Dropping the base-clobber guard (`rt1 ≠ rn`) breaks `LDP` equivalence!
    With `rt1 = rn = X0`, `rt2 = X1`, `imm = 0`, `X0 = 100`, `mem[100] = 200`, `mem[108] = 11`,
    `mem[208] = 99`:
      - Sequential `LDR X0, [X0, #0]; LDR X1, [X0, #8]` loads `X1 = mem[208] = 99`.
      - Fused `LDP X0, X1, [X0, #0]` loads `X1 = mem[108] = 11`.
    Thus `execLdpGpr ≠ execSeqLdr`, and `canFuseLdpGpr` rejects it fail-closed. -/
theorem neg_control_ldp_base_clobber :
    let x0 : Reg := ⟨0, by decide⟩
    let x1 : Reg := ⟨1, by decide⟩
    let s : ArmState := {
      regs  := fun r => if r = x0 then 100#64 else 0#64
      sp    := 0#64
      vregs := fun _ => ⟨0#64, 0#64⟩
      mem   := fun a =>
        if a = 100#64 then 200#64
        else if a = 108#64 then 11#64
        else if a = 208#64 then 99#64
        else 0#64
      nzcv  := ⟨false, false, false, false⟩
    }
    (canFuseLdpGpr .normal false x0 x1 x0 0 = false) ∧
    ((execLdpGpr x0 x1 x0 0 s).readGpr x1 = 11#64) ∧
    ((execLdrGpr x1 x0 8 (execLdrGpr x0 x0 0 s)).readGpr x1 = 99#64) ∧
    ((execLdpGpr x0 x1 x0 0 s).readGpr x1 ≠
      (execLdrGpr x1 x0 8 (execLdrGpr x0 x0 0 s)).readGpr x1) := by
  decide

/-- Negative Control 2B: Duplicate load target (`rt1 = rt2`), unaligned offset (`imm = 4`),
    out-of-range offsets (`imm = -520`, `imm = 512`), branch-target barrier, and `@cryptosafe`
    are all rejected fail-closed by `canFuseLdpGpr` / `canFuseStpGpr` / `encodeImm7`. -/
theorem neg_control_ldp_stp_guards :
    let x0 : Reg := ⟨0, by decide⟩
    let x1 : Reg := ⟨1, by decide⟩
    let x2 : Reg := ⟨2, by decide⟩
    (canFuseLdpGpr .normal false x0 x0 x2 0 = false) ∧
    (canFuseLdpGpr .normal false x0 x1 x2 4 = false) ∧
    (canFuseLdpGpr .normal false x0 x1 x2 (-520) = false) ∧
    (canFuseLdpGpr .normal false x0 x1 x2 512 = false) ∧
    (canFuseLdpGpr .normal true  x0 x1 x2 0 = false) ∧
    (canFuseLdpGpr .cryptosafe false x0 x1 x2 0 = false) ∧
    (canFuseStpGpr .cryptosafe false 0 = false) ∧
    (encodeImm7 4 = none) ∧
    (encodeImm7 (-520) = none) ∧
    (encodeImm7 512 = none) := by
  decide

-- ============================================================================
-- PART 3: Branchless `CSEL` / `CSINC` / `CSINV` / `CSET` Lowering Soundness
-- ============================================================================

/-- Complete 16 AArch64 4-bit condition codes (`0x0..0xF`). -/
inductive Cond where
  | eq | ne | cs | cc | mi | pl | vs | vc
  | hi | ls | ge | lt | gt | le | al | nv
  deriving DecidableEq, Repr

/-- Exact ARMv8-A `ConditionHolds(cond, NZCV)` evaluation. -/
def evalCond (c : Cond) (f : Nzcv) : Bool :=
  match c with
  | .eq => f.z
  | .ne => !f.z
  | .cs => f.c
  | .cc => !f.c
  | .mi => f.n
  | .pl => !f.n
  | .vs => f.v
  | .vc => !f.v
  | .hi => f.c && !f.z
  | .ls => !f.c || f.z
  | .ge => f.n == f.v
  | .lt => f.n != f.v
  | .gt => !f.z && (f.n == f.v)
  | .le => f.z || (f.n != f.v)
  | .al => true
  | .nv => true

/-- Exact ARMv8-A condition inversion (flips bit 0 of the 4-bit condition code). -/
def invertCond (c : Cond) : Cond :=
  match c with
  | .eq => .ne | .ne => .eq
  | .cs => .cc | .cc => .cs
  | .mi => .pl | .pl => .mi
  | .vs => .vc | .vc => .vs
  | .hi => .ls | .ls => .hi
  | .ge => .lt | .lt => .ge
  | .gt => .le | .le => .gt
  | .al => .nv | .nv => .al

/-- Predicate identifying the 14 real conditional branch codes (`c ≠ .al ∧ c ≠ .nv`). -/
def isBranchCond (c : Cond) : Bool :=
  (c != .al) && (c != .nv)

/-- Theorem 3.1 (Condition Inversion Involution & Exact Boolean Duality). -/
theorem invertCond_involutive (c : Cond) : invertCond (invertCond c) = c := by
  cases c <;> rfl

theorem evalCond_invertCond (c : Cond) (f : Nzcv) (h : isBranchCond c = true) :
    evalCond (invertCond c) f = !(evalCond c f) := by
  cases c <;> cases f with
  | mk n z cflag v =>
    cases n <;> cases z <;> cases cflag <;> cases v <;> simp_all [isBranchCond, invertCond, evalCond]

/-- Pure register-only arm operation eligible for `CSEL`/`CSINC`/`CSINV` diamond fusion. -/
inductive PureArmOp where
  | mov (src : Reg)       -- `Xd = Xsrc`
  | inc (src : Reg)       -- `Xd = Xsrc + 1`
  | inv (src : Reg)       -- `Xd = ~~~Xsrc`
  deriving DecidableEq, Repr

/-- Execute a pure register-only arm writing `rd` (preserves `NZCV`, `mem`, `vregs`, `sp`). -/
def execPureArm (rd : Reg) (op : PureArmOp) (s : ArmState) : ArmState :=
  match op with
  | .mov src => s.writeGpr rd (s.readGpr src)
  | .inc src => s.writeGpr rd (s.readGpr src + 1#64)
  | .inv src => s.writeGpr rd (~~~(s.readGpr src))

/-- Two-arm branch diamond operational semantics:
    `B.(!c) else_lbl; <thenOp>; B join; else_lbl: <elseOp>; join:` -/
def execBranchDiamond (c : Cond) (rd : Reg) (thenOp elseOp : PureArmOp) (s : ArmState) :
    ArmState :=
  if evalCond (invertCond c) s.nzcv then
    execPureArm rd elseOp s
  else
    execPureArm rd thenOp s

/-- One-arm branch diamond operational semantics:
    `B.(!c) join; <thenOp>; join:` -/
def execOneArmBranch (c : Cond) (rd : Reg) (thenOp : PureArmOp) (s : ArmState) : ArmState :=
  if evalCond (invertCond c) s.nzcv then
    s
  else
    execPureArm rd thenOp s

/-- Branchless AArch64 `CSEL Xd, Xn, Xm, cond` semantics. -/
def execCsel (rd rn rm : Reg) (c : Cond) (s : ArmState) : ArmState :=
  let v := if evalCond c s.nzcv then s.readGpr rn else s.readGpr rm
  s.writeGpr rd v

/-- Branchless AArch64 `CSINC Xd, Xn, Xm, cond` semantics (`if c then Xn else Xm + 1`). -/
def execCsinc (rd rn rm : Reg) (c : Cond) (s : ArmState) : ArmState :=
  let v := if evalCond c s.nzcv then s.readGpr rn else s.readGpr rm + 1#64
  s.writeGpr rd v

/-- Branchless AArch64 `CSINV Xd, Xn, Xm, cond` semantics (`if c then Xn else ~Xm`). -/
def execCsinv (rd rn rm : Reg) (c : Cond) (s : ArmState) : ArmState :=
  let v := if evalCond c s.nzcv then s.readGpr rn else ~~~(s.readGpr rm)
  s.writeGpr rd v

/-- Branchless AArch64 `CSET Xd, cond` alias (`CSINC Xd, XZR, XZR, invertCond cond`). -/
def execCset (rd : Reg) (c : Cond) (s : ArmState) : ArmState :=
  execCsinc rd regZR regZR (invertCond c) s

/-- Guard for branch-to-CSEL peephole (matches `arm64_opt_branch_csel.zed`: skips `@cryptosafe`). -/
def canFuseBranchCsel (cs : CryptoSafeMode) (c : Cond) : Bool :=
  (cs == .normal) && isBranchCond c

theorem writeGpr_self_readGpr (s : ArmState) (rd : Reg) :
    s.writeGpr rd (s.readGpr rd) = s := by
  unfold ArmState.writeGpr ArmState.readGpr
  by_cases h : rd = regZR
  · simp [h]
  · simp only [h, ↓reduceIte]
    apply armState_ext <;> try rfl
    funext r
    by_cases hr : r = rd
    · subst hr; simp
    · simp [hr]

/-- Theorem 3.2 (Two-Arm & One-Arm Branch Diamond → `CSEL`/`CSINC`/`CSINV` Equivalence):
    For every real branch condition `c`, every register tuple `(rd, rn, rm)` (including
    aliasing `rd = rn`, `rd = rm`, `rn = rm`, or `XZR`), and every machine state `s`,
    the branchless `CSEL`/`CSINC`/`CSINV` instruction is bit-for-bit identical on the
    entire `ArmState` (registers, `SP`, `V` regs, memory, and `NZCV`) to the branch diamond. -/
theorem branch_diamond_csel_sound (cs : CryptoSafeMode) (c : Cond) (rd rn rm : Reg) (s : ArmState)
    (hguard : canFuseBranchCsel cs c = true) :
    (execCsel rd rn rm c s = execBranchDiamond c rd (.mov rn) (.mov rm) s) ∧
    (execCsel rd rn rd c s = execOneArmBranch c rd (.mov rn) s) ∧
    (execCsinc rd rn rm c s = execBranchDiamond c rd (.mov rn) (.inc rm) s) ∧
    (execCsinv rd rn rm c s = execBranchDiamond c rd (.mov rn) (.inv rm) s) := by
  unfold canFuseBranchCsel at hguard
  simp only [Bool.and_eq_true] at hguard
  have hbc : isBranchCond c = true := hguard.2
  have hinv := evalCond_invertCond c s.nzcv hbc
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold execCsel execBranchDiamond execPureArm
    rw [hinv]
    cases evalCond c s.nzcv <;> rfl
  · unfold execCsel execOneArmBranch execPureArm
    rw [hinv]
    cases evalCond c s.nzcv
    · simp [writeGpr_self_readGpr]
    · simp
  · unfold execCsinc execBranchDiamond execPureArm
    rw [hinv]
    cases evalCond c s.nzcv <;> rfl
  · unfold execCsinv execBranchDiamond execPureArm
    rw [hinv]
    cases evalCond c s.nzcv <;> rfl

/-- Theorem 3.3 (`CSET Xd, c` Materializes Exact `0`/`1` Boolean Without Modifying `NZCV`). -/
theorem cset_materializes_bool (c : Cond) (rd : Reg) (s : ArmState)
    (hbc : isBranchCond c = true) :
    execCset rd c s = s.writeGpr rd (if evalCond c s.nzcv then 1#64 else 0#64) ∧
    (execCset rd c s).nzcv = s.nzcv := by
  have hinv := evalCond_invertCond c s.nzcv hbc
  constructor
  · unfold execCset execCsinc ArmState.readGpr
    rw [hinv]
    cases evalCond c s.nzcv <;> simp
  · unfold execCset execCsinc ArmState.writeGpr
    by_cases h : rd = regZR <;> simp [h]

/-- Negative Control 3A: Side-effecting branch arm (memory store) breaks `CSEL` equivalence!
    If the taken arm stores `42` to `mem[0]` while the fall-through arm does not,
    any branchless `CSEL` leaves `mem[0] = 0` when the condition is true, diverging from
    the branch diamond. Also verifies `@cryptosafe` blocks the peephole. -/
theorem neg_control_csel_side_effect_and_cryptosafe :
    let x0 : Reg := ⟨0, by decide⟩
    let x1 : Reg := ⟨1, by decide⟩
    let x2 : Reg := ⟨2, by decide⟩
    let s : ArmState := {
      regs  := fun r => if r = x1 then 7#64 else if r = x2 then 9#64 else 0#64
      sp    := 0#64
      vregs := fun _ => ⟨0#64, 0#64⟩
      mem   := fun _ => 0#64
      nzcv  := ⟨false, true, false, false⟩ -- Z=1 so `eq` holds
    }
    let sBranchWithStore := (s.writeMem 0#64 42#64).writeGpr x0 (s.readGpr x1)
    let sCsel := execCsel x0 x1 x2 .eq s
    (sBranchWithStore.mem 0#64 ≠ sCsel.mem 0#64) ∧
    (canFuseBranchCsel .cryptosafe .eq = false) ∧
    (canFuseBranchCsel .normal .al = false) := by
  decide

-- ============================================================================
-- PART 4: Integer `MADD` / `MSUB` Fusion & Exact 32-Bit ARMv8-A Encoding
-- ============================================================================

/-- Operational semantics of 64-bit wrapping `MUL Xt, Xn, Xm`. -/
def execMul64 (xt xn xm : Reg) (s : ArmState) : ArmState :=
  s.writeGpr xt (s.readGpr xn * s.readGpr xm)

/-- Operational semantics of 64-bit wrapping `ADD Xd, Xl, Xr`. -/
def execAdd64 (xd xl xr : Reg) (s : ArmState) : ArmState :=
  s.writeGpr xd (s.readGpr xl + s.readGpr xr)

/-- Operational semantics of 64-bit wrapping `SUB Xd, Xl, Xr`. -/
def execSub64 (xd xl xr : Reg) (s : ArmState) : ArmState :=
  s.writeGpr xd (s.readGpr xl - s.readGpr xr)

/-- Operational semantics of AArch64 `MADD Xd, Xn, Xm, Xa` (`Xd = Xa + Xn * Xm`, exact mod 2^64). -/
def execMadd64 (xd xn xm xa : Reg) (s : ArmState) : ArmState :=
  s.writeGpr xd (s.readGpr xa + s.readGpr xn * s.readGpr xm)

/-- Operational semantics of AArch64 `MSUB Xd, Xn, Xm, Xa` (`Xd = Xa - Xn * Xm`, exact mod 2^64). -/
def execMsub64 (xd xn xm xa : Reg) (s : ArmState) : ArmState :=
  s.writeGpr xd (s.readGpr xa - s.readGpr xn * s.readGpr xm)

/-- Two machine states agree on all architectural state except possibly a dead temporary `xt`. -/
def eqModuloDeadTemp (xt : Reg) (s1 s2 : ArmState) : Prop :=
  (∀ r : Reg, r ≠ xt → s1.readGpr r = s2.readGpr r) ∧
  s1.sp = s2.sp ∧
  s1.vregs = s2.vregs ∧
  s1.mem = s2.mem ∧
  s1.nzcv = s2.nzcv

/-- Theorem 4.1 (Integer `MADD` Fusion Soundness — Both Operand Orders):
    When `xt ≠ regZR` and `xt ≠ xa`, fusing `MUL Xt, Xn, Xm; ADD Xd, Xa, Xt` OR
    `MUL Xt, Xn, Xm; ADD Xd, Xt, Xa` into `MADD Xd, Xn, Xm, Xa` is exact modulo 2^64
    on all live architectural state (`r ≠ xt`), and produces full state equality when `xd = xt`. -/
theorem madd_fusion_sound (xd xt xn xm xa : Reg) (s : ArmState)
    (hxt_nz : xt ≠ regZR) (hxt_ne_xa : xt ≠ xa) :
    eqModuloDeadTemp xt (execMadd64 xd xn xm xa s)
      (execAdd64 xd xa xt (execMul64 xt xn xm s)) ∧
    eqModuloDeadTemp xt (execMadd64 xd xn xm xa s)
      (execAdd64 xd xt xa (execMul64 xt xn xm s)) := by
  have hmul_xt : (execMul64 xt xn xm s).readGpr xt = s.readGpr xn * s.readGpr xm :=
    readGpr_writeGpr_self s xt _ hxt_nz
  have hmul_xa : (execMul64 xt xn xm s).readGpr xa = s.readGpr xa :=
    readGpr_writeGpr_ne s xt xa _ (Ne.symm hxt_ne_xa)
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      unfold execMadd64 execAdd64
      rw [hmul_xt, hmul_xa]
      by_cases hrd : r = xd
      · subst hrd
        by_cases hzr : r = regZR
        · unfold ArmState.writeGpr ArmState.readGpr; simp [hzr]
        · rw [readGpr_writeGpr_self s r _ hzr, readGpr_writeGpr_self _ r _ hzr]
      · rw [readGpr_writeGpr_ne s xd r _ hrd, readGpr_writeGpr_ne _ xd r _ hrd]
        unfold execMul64
        exact (readGpr_writeGpr_ne s xt r _ hr).symm
    · unfold execMadd64 execAdd64 execMul64 ArmState.writeGpr
      by_cases h1 : xd = regZR <;> by_cases h2 : xt = regZR <;> simp [h1, h2]
    · unfold execMadd64 execAdd64 execMul64 ArmState.writeGpr
      by_cases h1 : xd = regZR <;> by_cases h2 : xt = regZR <;> simp [h1, h2]
    · unfold execMadd64 execAdd64 execMul64 ArmState.writeGpr
      by_cases h1 : xd = regZR <;> by_cases h2 : xt = regZR <;> simp [h1, h2]
    · unfold execMadd64 execAdd64 execMul64 ArmState.writeGpr
      by_cases h1 : xd = regZR <;> by_cases h2 : xt = regZR <;> simp [h1, h2]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      unfold execMadd64 execAdd64
      rw [hmul_xt, hmul_xa, BitVec.add_comm (s.readGpr xn * s.readGpr xm) (s.readGpr xa)]
      by_cases hrd : r = xd
      · subst hrd
        by_cases hzr : r = regZR
        · unfold ArmState.writeGpr ArmState.readGpr; simp [hzr]
        · rw [readGpr_writeGpr_self s r _ hzr, readGpr_writeGpr_self _ r _ hzr]
      · rw [readGpr_writeGpr_ne s xd r _ hrd, readGpr_writeGpr_ne _ xd r _ hrd]
        unfold execMul64
        exact (readGpr_writeGpr_ne s xt r _ hr).symm
    · unfold execMadd64 execAdd64 execMul64 ArmState.writeGpr
      by_cases h1 : xd = regZR <;> by_cases h2 : xt = regZR <;> simp [h1, h2]
    · unfold execMadd64 execAdd64 execMul64 ArmState.writeGpr
      by_cases h1 : xd = regZR <;> by_cases h2 : xt = regZR <;> simp [h1, h2]
    · unfold execMadd64 execAdd64 execMul64 ArmState.writeGpr
      by_cases h1 : xd = regZR <;> by_cases h2 : xt = regZR <;> simp [h1, h2]
    · unfold execMadd64 execAdd64 execMul64 ArmState.writeGpr
      by_cases h1 : xd = regZR <;> by_cases h2 : xt = regZR <;> simp [h1, h2]

/-- Theorem 4.2 (Integer `MSUB` Fusion Soundness):
    When `xt ≠ regZR` and `xt ≠ xa`, fusing `MUL Xt, Xn, Xm; SUB Xd, Xa, Xt` into
    `MSUB Xd, Xn, Xm, Xa` (`Xa - Xn * Xm`) is exact modulo 2^64 on all live state (`r ≠ xt`). -/
theorem msub_fusion_sound (xd xt xn xm xa : Reg) (s : ArmState)
    (hxt_nz : xt ≠ regZR) (hxt_ne_xa : xt ≠ xa) :
    eqModuloDeadTemp xt (execMsub64 xd xn xm xa s)
      (execSub64 xd xa xt (execMul64 xt xn xm s)) := by
  have hmul_xt : (execMul64 xt xn xm s).readGpr xt = s.readGpr xn * s.readGpr xm :=
    readGpr_writeGpr_self s xt _ hxt_nz
  have hmul_xa : (execMul64 xt xn xm s).readGpr xa = s.readGpr xa :=
    readGpr_writeGpr_ne s xt xa _ (Ne.symm hxt_ne_xa)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    unfold execMsub64 execSub64
    rw [hmul_xt, hmul_xa]
    by_cases hrd : r = xd
    · subst hrd
      by_cases hzr : r = regZR
      · unfold ArmState.writeGpr ArmState.readGpr; simp [hzr]
      · rw [readGpr_writeGpr_self s r _ hzr, readGpr_writeGpr_self _ r _ hzr]
    · rw [readGpr_writeGpr_ne s xd r _ hrd, readGpr_writeGpr_ne _ xd r _ hrd]
      unfold execMul64
      exact (readGpr_writeGpr_ne s xt r _ hr).symm
  · unfold execMsub64 execSub64 execMul64 ArmState.writeGpr
    by_cases h1 : xd = regZR <;> by_cases h2 : xt = regZR <;> simp [h1, h2]
  · unfold execMsub64 execSub64 execMul64 ArmState.writeGpr
    by_cases h1 : xd = regZR <;> by_cases h2 : xt = regZR <;> simp [h1, h2]
  · unfold execMsub64 execSub64 execMul64 ArmState.writeGpr
    by_cases h1 : xd = regZR <;> by_cases h2 : xt = regZR <;> simp [h1, h2]
  · unfold execMsub64 execSub64 execMul64 ArmState.writeGpr
    by_cases h1 : xd = regZR <;> by_cases h2 : xt = regZR <;> simp [h1, h2]

/-- Exact full-state equality when destination reuses temporary register (`xd = xt`). -/
theorem madd_msub_in_place_exact (xt xn xm xa : Reg) (s : ArmState)
    (hxt_nz : xt ≠ regZR) (hxt_ne_xa : xt ≠ xa) :
    execMadd64 xt xn xm xa s = execAdd64 xt xa xt (execMul64 xt xn xm s) ∧
    execMsub64 xt xn xm xa s = execSub64 xt xa xt (execMul64 xt xn xm s) := by
  have hmul_xt : (execMul64 xt xn xm s).readGpr xt = s.readGpr xn * s.readGpr xm :=
    readGpr_writeGpr_self s xt _ hxt_nz
  have hmul_xa : (execMul64 xt xn xm s).readGpr xa = s.readGpr xa :=
    readGpr_writeGpr_ne s xt xa _ (Ne.symm hxt_ne_xa)
  constructor
  · unfold execMadd64 execAdd64
    rw [hmul_xt, hmul_xa]
    unfold execMul64 ArmState.writeGpr
    simp only [hxt_nz, ↓reduceIte]
    apply armState_ext <;> try rfl
    funext r
    by_cases hr : r = xt <;> simp [hr]
  · unfold execMsub64 execSub64
    rw [hmul_xt, hmul_xa]
    unfold execMul64 ArmState.writeGpr
    simp only [hxt_nz, ↓reduceIte]
    apply armState_ext <;> try rfl
    funext r
    by_cases hr : r = xt <;> simp [hr]

-- Exact 32-bit ARMv8-A MADD / MSUB encoding & round-trip decoding (matches `arm64_opt_madd_fmadd.zed`)

inductive MaddOp where
  | madd
  | msub
  deriving DecidableEq, Repr

/-- Exact ARMv8-A 64-bit `MADD` base word (`0x9B000000 = 2600468480`). -/
def maddBaseWord : BitVec 32 := 0x9B000000#32

/-- Exact ARMv8-A 64-bit `MSUB` base word (`0x9B008000 = 2600501248`). -/
def msubBaseWord : BitVec 32 := 0x9B008000#32

/-- Mask selecting opcode bits `[31:21]` and bit `15` (`0xFFE08000 = 4292902912`). -/
def maddBaseMask : BitVec 32 := 0xFFE08000#32

def pack4Reg32 (base : BitVec 32) (rd rn rm ra : Reg) : BitVec 32 :=
  base |||
    ((BitVec.ofNat 32 rm.val) <<< 16) |||
    ((BitVec.ofNat 32 ra.val) <<< 10) |||
    ((BitVec.ofNat 32 rn.val) <<< 5)  |||
    (BitVec.ofNat 32 rd.val)

def encodeMaddWord (op : MaddOp) (rd rn rm ra : Reg) : BitVec 32 :=
  match op with
  | .madd => pack4Reg32 maddBaseWord rd rn rm ra
  | .msub => pack4Reg32 msubBaseWord rd rn rm ra

def extractReg5 (w : BitVec 32) (shift : Nat) : Reg :=
  ⟨((w >>> shift) &&& 0x1F#32).toNat, by
    have h : (((w >>> shift) &&& 0x1F#32).toNat) < 32 := by
      rw [BitVec.toNat_and]
      have : (0x1F#32).toNat = 31 := rfl
      rw [this]
      exact Nat.lt_succ_of_le Nat.and_le_right
    exact h⟩

def decodeMaddWord (w : BitVec 32) : Option (MaddOp × Reg × Reg × Reg × Reg) :=
  let base := w &&& maddBaseMask
  let rd := extractReg5 w 0
  let rn := extractReg5 w 5
  let ra := extractReg5 w 10
  let rm := extractReg5 w 16
  if base = maddBaseWord then some (.madd, rd, rn, rm, ra)
  else if base = msubBaseWord then some (.msub, rd, rn, rm, ra)
  else none

/-- Bit-level helper: any 5-bit register value `r < 32` has zero bits at index `k ≥ 5`. -/
private theorem testBit_lt32_ge5 (r k : Nat) (hr : r < 32) (hk : 5 ≤ k) :
    Nat.testBit r k = false := by
  apply Nat.testBit_lt_two_pow
  have hpow : 32 ≤ 2 ^ k := by
    have h32 : 32 = 2 ^ 5 := rfl
    rw [h32]
    exact Nat.pow_le_pow_right (by omega) hk
  omega

/-- Bit-level helper: `BitVec.ofNat 32 r.val` has `getLsbD i = false` for `i ≥ 5`. -/
private theorem reg_ofNat_getLsbD_ge5 (r : Reg) (i : Nat) (hi : 5 ≤ i) :
    (BitVec.ofNat 32 r.val).getLsbD i = false := by
  rw [BitVec.getLsbD_ofNat]
  simp [testBit_lt32_ge5 r.val i r.isLt hi]

/-- Bit-level helper: shifted 5-bit field `((ofNat 32 r.val) <<< s)` is `false` outside `[s, s+5)`. -/
private theorem reg_shl_getLsbD_out (r : Reg) (s i : Nat) (hout : i < s ∨ s + 5 ≤ i) :
    ((BitVec.ofNat 32 r.val) <<< s).getLsbD i = false := by
  rw [BitVec.getLsbD_shiftLeft]
  rcases hout with hlt | hge
  · have : ¬(s ≤ i) := by omega
    simp [this]
  · by_cases hlt32 : i < 32
    · have hge5 : 5 ≤ i - s := by omega
      simp [hlt32, reg_ofNat_getLsbD_ge5 r (i - s) hge5]
    · simp [hlt32]

/-- Bit-level helper: if `w` matches `r` on bits `[s, s+5)`, then `extractReg5 w s = r`. -/
private theorem extractReg5_eq_of_bits (w : BitVec 32) (s : Nat) (r : Reg)
    (hbits : ∀ j : Nat, j < 5 → w.getLsbD (s + j) = (BitVec.ofNat 32 r.val).getLsbD j) :
    extractReg5 w s = r := by
  apply Fin.ext
  have hbv : ((w >>> s) &&& 0x1F#32) = BitVec.ofNat 32 r.val := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    by_cases h5 : i < 5
    · have hmask : (0x1F#32).getLsbD i = true := by
        revert i h5; decide
      rw [hmask, Bool.and_true, hbits i h5]
    · have hge5 : 5 ≤ i := by omega
      have hmask : (0x1F#32).getLsbD i = false := by
        revert i hi hge5; decide
      rw [hmask, Bool.and_false, reg_ofNat_getLsbD_ge5 r i hge5]
  change ((w >>> s) &&& 0x1F#32).toNat = r.val
  rw [hbv, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- Helper: bitfield extraction from a packed 4-register ARMv8-A `MADD`/`MSUB` word. -/
private theorem pack4Reg32_roundtrip (base : BitVec 32)
    (hbase_masked : base &&& maddBaseMask = base)
    (hbase_lo : ∀ j : Nat, j < 21 → j ≠ 15 → base.getLsbD j = false)
    (rd rn rm ra : Reg) :
    let w := pack4Reg32 base rd rn rm ra
    (w &&& maddBaseMask) = base ∧
    extractReg5 w 0 = rd ∧
    extractReg5 w 5 = rn ∧
    extractReg5 w 10 = ra ∧
    extractReg5 w 16 = rm := by
  dsimp only [pack4Reg32]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbm : (base &&& maddBaseMask).getLsbD i = base.getLsbD i := by rw [hbase_masked]
    rw [BitVec.getLsbD_and] at hbm
    rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_or,
        BitVec.getLsbD_or, BitVec.getLsbD_or]
    by_cases hmask : maddBaseMask.getLsbD i = true
    · have hi_out : i = 15 ∨ 21 ≤ i :=
        (by decide : ∀ k : Nat, k < 32 → maddBaseMask.getLsbD k = true → k = 15 ∨ 21 ≤ k) i hi hmask
      have hm_out : ((BitVec.ofNat 32 rm.val) <<< 16).getLsbD i = false :=
        reg_shl_getLsbD_out rm 16 i (by omega)
      have ha_out : ((BitVec.ofNat 32 ra.val) <<< 10).getLsbD i = false :=
        reg_shl_getLsbD_out ra 10 i (by omega)
      have hn_out : ((BitVec.ofNat 32 rn.val) <<< 5).getLsbD i = false :=
        reg_shl_getLsbD_out rn 5 i (by omega)
      have hd_out : (BitVec.ofNat 32 rd.val).getLsbD i = false :=
        reg_ofNat_getLsbD_ge5 rd i (by omega)
      rw [hm_out, ha_out, hn_out, hd_out, hmask]
      simp
    · simp only [Bool.not_eq_true] at hmask
      rw [hmask, Bool.and_false] at hbm ⊢
      exact hbm
  · apply extractReg5_eq_of_bits _ 0 rd
    intro j hj
    simp only [Nat.zero_add, BitVec.getLsbD_or]
    rw [hbase_lo j (by omega) (by omega),
        reg_shl_getLsbD_out rm 16 j (by omega),
        reg_shl_getLsbD_out ra 10 j (by omega),
        reg_shl_getLsbD_out rn 5 j (by omega)]
    simp
  · apply extractReg5_eq_of_bits _ 5 rn
    intro j hj
    simp only [BitVec.getLsbD_or]
    rw [hbase_lo (5 + j) (by omega) (by omega),
        reg_shl_getLsbD_out rm 16 (5 + j) (by omega),
        reg_shl_getLsbD_out ra 10 (5 + j) (by omega),
        reg_ofNat_getLsbD_ge5 rd (5 + j) (by omega),
        BitVec.getLsbD_shiftLeft]
    have hlt32 : 5 + j < 32 := by omega
    have hle : 5 ≤ 5 + j := by omega
    have hsub : 5 + j - 5 = j := by omega
    simp [hlt32, hle, hsub]
  · apply extractReg5_eq_of_bits _ 10 ra
    intro j hj
    simp only [BitVec.getLsbD_or]
    rw [hbase_lo (10 + j) (by omega) (by omega),
        reg_shl_getLsbD_out rm 16 (10 + j) (by omega),
        reg_shl_getLsbD_out rn 5 (10 + j) (by omega),
        reg_ofNat_getLsbD_ge5 rd (10 + j) (by omega),
        BitVec.getLsbD_shiftLeft]
    have hlt32 : 10 + j < 32 := by omega
    have hle : 10 ≤ 10 + j := by omega
    have hsub : 10 + j - 10 = j := by omega
    simp [hlt32, hle, hsub]
  · apply extractReg5_eq_of_bits _ 16 rm
    intro j hj
    simp only [BitVec.getLsbD_or]
    rw [hbase_lo (16 + j) (by omega) (by omega),
        reg_shl_getLsbD_out ra 10 (16 + j) (by omega),
        reg_shl_getLsbD_out rn 5 (16 + j) (by omega),
        reg_ofNat_getLsbD_ge5 rd (16 + j) (by omega),
        BitVec.getLsbD_shiftLeft]
    have hlt32 : 16 + j < 32 := by omega
    have hle : 16 ≤ 16 + j := by omega
    have hsub : 16 + j - 16 = j := by omega
    simp [hlt32, hle, hsub]

/-- Theorem 4.3 (Exact 32-Bit ARMv8-A `MADD`/`MSUB` Round-Trip & Opcode Disjointness):
    For every `op ∈ {madd, msub}` and every 4-tuple of 5-bit registers `(rd, rn, rm, ra)`,
    `decodeMaddWord (encodeMaddWord op rd rn rm ra) = some (op, rd, rn, rm, ra)`,
    and `MADD` and `MSUB` encodings never collide. -/
theorem madd_msub_encode_decode_roundtrip (op : MaddOp) (rd rn rm ra : Reg) :
    decodeMaddWord (encodeMaddWord op rd rn rm ra) = some (op, rd, rn, rm, ra) := by
  cases op
  · have hf := pack4Reg32_roundtrip maddBaseWord (by decide)
      (by intro j hj _; revert j hj; decide) rd rn rm ra
    rcases hf with ⟨hbase, hrd, hrn, hra, hrm⟩
    unfold decodeMaddWord encodeMaddWord
    simp [hbase, hrd, hrn, hra, hrm]
  · have hf := pack4Reg32_roundtrip msubBaseWord (by decide)
      (by intro j hj hne; revert j hj hne; decide) rd rn rm ra
    rcases hf with ⟨hbase, hrd, hrn, hra, hrm⟩
    unfold decodeMaddWord encodeMaddWord
    have hne : msubBaseWord ≠ maddBaseWord := by decide
    simp [hbase, hne, hrd, hrn, hra, hrm]

theorem madd_msub_disjoint (rd1 rn1 rm1 ra1 rd2 rn2 rm2 ra2 : Reg) :
    encodeMaddWord .madd rd1 rn1 rm1 ra1 ≠ encodeMaddWord .msub rd2 rn2 rm2 ra2 := by
  intro h
  have h1 := madd_msub_encode_decode_roundtrip .madd rd1 rn1 rm1 ra1
  have h2 := madd_msub_encode_decode_roundtrip .msub rd2 rn2 rm2 ra2
  rw [h] at h1
  rw [h1] at h2
  injection h2 with hpair
  cases hpair

/-- Negative Control 4A: Reversed subtraction (`MUL; SUB Xd, Xt, Xa` = `Xn*Xm - Xa`) is NOT
    equivalent to `MSUB Xd, Xn, Xm, Xa` (`Xa - Xn*Xm`); and if `Xt ≠ Xd` is live, fusing
    drops the write to `Xt`. -/
theorem neg_control_msub_reversed_and_live_temp :
    let x0 : Reg := ⟨0, by decide⟩
    let x1 : Reg := ⟨1, by decide⟩
    let x2 : Reg := ⟨2, by decide⟩
    let x3 : Reg := ⟨3, by decide⟩
    let x4 : Reg := ⟨4, by decide⟩
    let s : ArmState := {
      regs  := fun r =>
        if r = x1 then 2#64
        else if r = x2 then 3#64
        else if r = x3 then 1#64
        else 0#64
      sp    := 0#64
      vregs := fun _ => ⟨0#64, 0#64⟩
      mem   := fun _ => 0#64
      nzcv  := ⟨false, false, false, false⟩
    }
    -- `2 * 3 - 1 = 5`, whereas `MSUB` computes `1 - 2 * 3 = -5 (mod 2^64)`
    ((execSub64 x0 x4 x3 (execMul64 x4 x1 x2 s)).readGpr x0 = 5#64) ∧
    ((execMsub64 x0 x1 x2 x3 s).readGpr x0 ≠
      (execSub64 x0 x4 x3 (execMul64 x4 x1 x2 s)).readGpr x0) ∧
    -- Live temp `x4` holds `6` in unfused sequence, but `0` in fused `MADD`
    ((execAdd64 x0 x3 x4 (execMul64 x4 x1 x2 s)).readGpr x4 = 6#64) ∧
    ((execMadd64 x0 x1 x2 x3 s).readGpr x4 = 0#64) := by
  decide

-- ============================================================================
-- PART 5: Strict Non-Contracting NEON `FMUL.2D` + `FADD.2D` Soundness
--         (Rejecting Silent `FMLA.2D` on IEEE-754 `f64`)
-- ============================================================================

/-- Opaque IEEE-754 binary64 arithmetic oracle with ZERO algebraic assumptions.
    `fma` is intentionally unconstrained relative to `fadd (fmul a b) c` to model
    real IEEE-754 single-rounding vs double-rounding divergence. -/
structure F64Oracle where
  fadd : F64Bits → F64Bits → F64Bits
  fsub : F64Bits → F64Bits → F64Bits
  fmul : F64Bits → F64Bits → F64Bits
  fma  : F64Bits → F64Bits → F64Bits → F64Bits

/-- NEON 2-wide `fadd.2d` (lane-by-lane). -/
def neonFadd2d (ops : F64Oracle) (x y : NeonV2) : NeonV2 :=
  ⟨ops.fadd x.lo y.lo, ops.fadd x.hi y.hi⟩

/-- NEON 2-wide `fmul.2d` (lane-by-lane). -/
def neonFmul2d (ops : F64Oracle) (x y : NeonV2) : NeonV2 :=
  ⟨ops.fmul x.lo y.lo, ops.fmul x.hi y.hi⟩

/-- Non-contracting NEON `fmul.2d` followed by `fadd.2d` (strict IEEE-754 double rounding). -/
def neonFmulThenFadd2d (ops : F64Oracle) (a b c : NeonV2) : NeonV2 :=
  neonFadd2d ops (neonFmul2d ops a b) c

/-- Contracted NEON `fmla.2d` (single rounding FMA, forbidden under strict IEEE-754). -/
def neonFmla2d (ops : F64Oracle) (a b c : NeonV2) : NeonV2 :=
  ⟨ops.fma a.lo b.lo c.lo, ops.fma a.hi b.hi c.hi⟩

/-- Compiler FP contraction flag (`-ffp-contract=off` vs `-ffp-contract=fast`). -/
inductive FpContractMode where
  | off
  | fast
  deriving DecidableEq, Repr

/-- Function-level `@approx` annotation (`strict` = default IEEE-754 bit-exact). -/
inductive ApproxMode where
  | strict
  | approx
  deriving DecidableEq, Repr

/-- Complete NEON vectorization policy matching `arm64_neon_f64x2.zed`. -/
structure NeonPolicy where
  fpContract : FpContractMode
  approx     : ApproxMode
  cryptoSafe : CryptoSafeMode
  deriving DecidableEq, Repr

/-- Lowered multiply-add lowering choice for NEON `f64x2`. -/
inductive NeonMulAddLowering where
  | scalarFallback  -- `@cryptosafe`: preserve scalar loop verbatim
  | fmulThenFadd2d  -- strict non-contracting `FMUL.2D` + `FADD.2D`
  | fmla2d          -- contracted `FMLA.2D` (ONLY when `fast ∧ approx ∧ normal`)
  deriving DecidableEq, Repr

/-- Fail-closed NEON multiply-add lowering gate matching `arm64_neon_f64x2.zed`. -/
def lowerNeonMulAdd2d (pol : NeonPolicy) : NeonMulAddLowering :=
  match pol.cryptoSafe with
  | .cryptosafe => .scalarFallback
  | .normal =>
    match pol.fpContract, pol.approx with
    | .fast, .approx => .fmla2d
    | _, _           => .fmulThenFadd2d

/-- Theorem 5.1 (Strict Rejection of Silent `FMLA.2D`):
    `lowerNeonMulAdd2d pol = .fmla2d` if and only if ALL THREE opt-in conditions hold:
    `fpContract = .fast`, `approx = .approx`, and `cryptoSafe = .normal`.
    In particular, strict IEEE-754 (`approx = .strict`) OR `-ffp-contract=off` ALWAYS
    rejects `FMLA.2D`! -/
theorem fmla2d_strict_gate_iff (pol : NeonPolicy) :
    lowerNeonMulAdd2d pol = .fmla2d ↔
      (pol.fpContract = .fast ∧ pol.approx = .approx ∧ pol.cryptoSafe = .normal) := by
  cases pol with
  | mk fc ap cs =>
    cases cs <;> cases fc <;> cases ap <;> simp [lowerNeonMulAdd2d]

theorem strict_ieee_rejects_fmla2d (pol : NeonPolicy)
    (h : pol.fpContract = .off ∨ pol.approx = .strict ∨ pol.cryptoSafe = .cryptosafe) :
    lowerNeonMulAdd2d pol ≠ .fmla2d := by
  intro hEq
  rw [fmla2d_strict_gate_iff] at hEq
  rcases hEq with ⟨hfc, hap, hcs⟩
  rcases h with h1 | h2 | h3
  · rw [h1] at hfc; cases hfc
  · rw [h2] at hap; cases hap
  · rw [h3] at hcs; cases hcs

-- Exact 32-bit ARMv8-A NEON `FADD.2D`, `FMUL.2D`, `FMLA.2D` encoders & decoder
-- (matching `V2D_HDR` / `V2D_DEC` in `zed/backend/arm64_full/arm64_neon_f64x2.zed`)

inductive NeonV2dOp where
  | fadd2d
  | fmul2d
  | fmla2d
  deriving DecidableEq, Repr

/-- `FADD.2D`: `(0x273 <<< 21) ||| (0x35 <<< 10) = 0x4E60D400`. -/
def fadd2dHdr : BitVec 32 := 0x4E60D400#32
/-- `FMUL.2D`: `(0x373 <<< 21) ||| (0x37 <<< 10) = 0x6E60DC00`. -/
def fmul2dHdr : BitVec 32 := 0x6E60DC00#32
/-- `FMLA.2D`: `(0x273 <<< 21) ||| (0x33 <<< 10) = 0x4E60CC00`. -/
def fmla2dHdr : BitVec 32 := 0x4E60CC00#32
/-- Opcode mask for `[31:21]` and `[15:10]` (`0xFFE0FC00`). -/
def neonV2dMask : BitVec 32 := 0xFFE0FC00#32

def pack3VReg32 (hdr : BitVec 32) (vd vn vm : Reg) : BitVec 32 :=
  hdr |||
    ((BitVec.ofNat 32 vm.val) <<< 16) |||
    ((BitVec.ofNat 32 vn.val) <<< 5)  |||
    (BitVec.ofNat 32 vd.val)

def encodeNeonV2d (op : NeonV2dOp) (vd vn vm : Reg) : BitVec 32 :=
  match op with
  | .fadd2d => pack3VReg32 fadd2dHdr vd vn vm
  | .fmul2d => pack3VReg32 fmul2dHdr vd vn vm
  | .fmla2d => pack3VReg32 fmla2dHdr vd vn vm

def decodeNeonV2d (w : BitVec 32) : Option (NeonV2dOp × Reg × Reg × Reg) :=
  let hdr := w &&& neonV2dMask
  let vd := extractReg5 w 0
  let vn := extractReg5 w 5
  let vm := extractReg5 w 16
  if hdr = fadd2dHdr then some (.fadd2d, vd, vn, vm)
  else if hdr = fmul2dHdr then some (.fmul2d, vd, vn, vm)
  else if hdr = fmla2dHdr then some (.fmla2d, vd, vn, vm)
  else none

private theorem pack3VReg32_roundtrip (hdr : BitVec 32)
    (hhdr_masked : hdr &&& neonV2dMask = hdr)
    (hhdr_free : ∀ j : Nat, j < 21 → (j < 10 ∨ 16 ≤ j) → hdr.getLsbD j = false)
    (vd vn vm : Reg) :
    let w := pack3VReg32 hdr vd vn vm
    (w &&& neonV2dMask) = hdr ∧
    extractReg5 w 0 = vd ∧
    extractReg5 w 5 = vn ∧
    extractReg5 w 16 = vm := by
  dsimp only [pack3VReg32]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hhm : (hdr &&& neonV2dMask).getLsbD i = hdr.getLsbD i := by rw [hhdr_masked]
    rw [BitVec.getLsbD_and] at hhm
    rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_or]
    by_cases hmask : neonV2dMask.getLsbD i = true
    · have hi_out : (10 ≤ i ∧ i < 16) ∨ 21 ≤ i :=
        (by decide : ∀ k : Nat, k < 32 → neonV2dMask.getLsbD k = true → (10 ≤ k ∧ k < 16) ∨ 21 ≤ k) i hi hmask
      have hm_out : ((BitVec.ofNat 32 vm.val) <<< 16).getLsbD i = false :=
        reg_shl_getLsbD_out vm 16 i (by omega)
      have hn_out : ((BitVec.ofNat 32 vn.val) <<< 5).getLsbD i = false :=
        reg_shl_getLsbD_out vn 5 i (by omega)
      have hd_out : (BitVec.ofNat 32 vd.val).getLsbD i = false :=
        reg_ofNat_getLsbD_ge5 vd i (by omega)
      rw [hm_out, hn_out, hd_out, hmask]
      simp
    · simp only [Bool.not_eq_true] at hmask
      rw [hmask, Bool.and_false] at hhm ⊢
      exact hhm
  · apply extractReg5_eq_of_bits _ 0 vd
    intro j hj
    simp only [Nat.zero_add, BitVec.getLsbD_or]
    rw [hhdr_free j (by omega) (Or.inl (by omega)),
        reg_shl_getLsbD_out vm 16 j (by omega),
        reg_shl_getLsbD_out vn 5 j (by omega)]
    simp
  · apply extractReg5_eq_of_bits _ 5 vn
    intro j hj
    simp only [BitVec.getLsbD_or]
    rw [hhdr_free (5 + j) (by omega) (Or.inl (by omega)),
        reg_shl_getLsbD_out vm 16 (5 + j) (by omega),
        reg_ofNat_getLsbD_ge5 vd (5 + j) (by omega),
        BitVec.getLsbD_shiftLeft]
    have hlt32 : 5 + j < 32 := by omega
    have hle : 5 ≤ 5 + j := by omega
    have hsub : 5 + j - 5 = j := by omega
    simp [hlt32, hle, hsub]
  · apply extractReg5_eq_of_bits _ 16 vm
    intro j hj
    simp only [BitVec.getLsbD_or]
    rw [hhdr_free (16 + j) (by omega) (Or.inr (by omega)),
        reg_shl_getLsbD_out vn 5 (16 + j) (by omega),
        reg_ofNat_getLsbD_ge5 vd (16 + j) (by omega),
        BitVec.getLsbD_shiftLeft]
    have hlt32 : 16 + j < 32 := by omega
    have hle : 16 ≤ 16 + j := by omega
    have hsub : 16 + j - 16 = j := by omega
    simp [hlt32, hle, hsub]

/-- Theorem 5.2 (Exact 32-Bit NEON `FADD.2D`/`FMUL.2D`/`FMLA.2D` Round-Trip & Disjointness). -/
theorem neon_v2d_encode_decode_roundtrip (op : NeonV2dOp) (vd vn vm : Reg) :
    decodeNeonV2d (encodeNeonV2d op vd vn vm) = some (op, vd, vn, vm) := by
  cases op
  · have hf := pack3VReg32_roundtrip fadd2dHdr (by decide)
      (by intro j hj hcond; revert j hj hcond; decide) vd vn vm
    rcases hf with ⟨hhdr, hvd, hvn, hvm⟩
    unfold decodeNeonV2d encodeNeonV2d
    simp [hhdr, hvd, hvn, hvm]
  · have hf := pack3VReg32_roundtrip fmul2dHdr (by decide)
      (by intro j hj hcond; revert j hj hcond; decide) vd vn vm
    rcases hf with ⟨hhdr, hvd, hvn, hvm⟩
    unfold decodeNeonV2d encodeNeonV2d
    have hne : fmul2dHdr ≠ fadd2dHdr := by decide
    simp [hhdr, hne, hvd, hvn, hvm]
  · have hf := pack3VReg32_roundtrip fmla2dHdr (by decide)
      (by intro j hj hcond; revert j hj hcond; decide) vd vn vm
    rcases hf with ⟨hhdr, hvd, hvn, hvm⟩
    unfold decodeNeonV2d encodeNeonV2d
    have hne1 : fmla2dHdr ≠ fadd2dHdr := by decide
    have hne2 : fmla2dHdr ≠ fmul2dHdr := by decide
    simp [hhdr, hne1, hne2, hvd, hvn, hvm]

-- Checked-bounds array operational semantics for strip-mined 2-wide NEON vs scalar reference

def load1 (arr : Array F64Bits) (i : Nat) : Option F64Bits :=
  if h : i < arr.size then some arr[i] else none

def store1 (arr : Array F64Bits) (i : Nat) (v : F64Bits) : Option (Array F64Bits) :=
  if h : i < arr.size then some (arr.set i v h) else none

def vload2 (arr : Array F64Bits) (i : Nat) : Option NeonV2 := do
  let lo ← load1 arr i
  let hi ← load1 arr (i + 1)
  pure ⟨lo, hi⟩

def vstore2 (arr : Array F64Bits) (i : Nat) (v : NeonV2) : Option (Array F64Bits) := do
  let arr1 ← store1 arr i v.lo
  store1 arr1 (i + 1) v.hi

/-- Scalar reference step: `out[i] := fadd (fmul a[i] b[i]) c[i]`. -/
def scalarMulAddStep (ops : F64Oracle) (a b c out : Array F64Bits) (i : Nat) :
    Option (Array F64Bits) := do
  let ai ← load1 a i
  let bi ← load1 b i
  let ci ← load1 c i
  store1 out i (ops.fadd (ops.fmul ai bi) ci)

/-- Scalar reference loop over indices `[0, n)`. -/
def scalarMulAddLoop (ops : F64Oracle) (a b c out : Array F64Bits) :
    Nat → Option (Array F64Bits)
  | 0 => some out
  | k + 1 => do
      let out' ← scalarMulAddLoop ops a b c out k
      scalarMulAddStep ops a b c out' k

/-- Execute 2-wide NEON multiply-add step according to `NeonMulAddLowering`. -/
def neonMulAddPairStep (low : NeonMulAddLowering) (ops : F64Oracle)
    (a b c out : Array F64Bits) (i : Nat) : Option (Array F64Bits) := do
  let va ← vload2 a i
  let vb ← vload2 b i
  let vc ← vload2 c i
  let vr :=
    match low with
    | .fmla2d         => neonFmla2d ops va vb vc
    | .fmulThenFadd2d => neonFmulThenFadd2d ops va vb vc
    | .scalarFallback => neonFmulThenFadd2d ops va vb vc
  vstore2 out i vr

/-- NEON 2-wide vector body processing `m` pairs (`[0, 2*m)`). -/
def neonMulAddVecPairs (low : NeonMulAddLowering) (ops : F64Oracle)
    (a b c out : Array F64Bits) : Nat → Option (Array F64Bits)
  | 0 => some out
  | m + 1 => do
      let out' ← neonMulAddVecPairs low ops a b c out m
      neonMulAddPairStep low ops a b c out' (2 * m)

/-- Full strip-mined NEON `f64x2` loop (`n / 2` vector pairs + `n % 2` scalar tail).
    When `@cryptosafe` selects `.scalarFallback`, runs the scalar reference loop verbatim. -/
def neonMulAddLoop (pol : NeonPolicy) (ops : F64Oracle)
    (a b c out : Array F64Bits) (n : Nat) : Option (Array F64Bits) :=
  match lowerNeonMulAdd2d pol with
  | .scalarFallback => scalarMulAddLoop ops a b c out n
  | low => do
      let outVec ← neonMulAddVecPairs low ops a b c out (n / 2)
      if n % 2 = 1 then
        scalarMulAddStep ops a b c outVec (2 * (n / 2))
      else
        some outVec

/-- Key pair-step lemma: non-contracting `FMUL.2D` + `FADD.2D` on indices `(i, i+1)` is
    bit-exact with two consecutive scalar `fmul` + `fadd` steps on `i` then `i+1`. -/
theorem neon_noncontract_pair_eq_two_scalar (ops : F64Oracle)
    (a b c out : Array F64Bits) (i : Nat) :
    neonMulAddPairStep .fmulThenFadd2d ops a b c out i =
      (do
        let out1 ← scalarMulAddStep ops a b c out i
        scalarMulAddStep ops a b c out1 (i + 1)) := by
  unfold neonMulAddPairStep scalarMulAddStep vload2 vstore2 neonFmulThenFadd2d
    neonFadd2d neonFmul2d load1 store1
  by_cases ha0 : i < a.size
  · by_cases ha1 : i + 1 < a.size
    · by_cases hb0 : i < b.size
      · by_cases hb1 : i + 1 < b.size
        · by_cases hc0 : i < c.size
          · by_cases hc1 : i + 1 < c.size
            · by_cases ho0 : i < out.size
              · by_cases ho1 : i + 1 < out.size
                · simp [ha0, ha1, hb0, hb1, hc0, hc1, ho0, ho1]
                · simp [ha0, ha1, hb0, hb1, hc0, hc1, ho0, ho1]
              · simp [ha0, ha1, hb0, hb1, hc0, hc1, ho0]
            · by_cases ho0 : i < out.size <;> simp [ha0, ha1, hb0, hb1, hc0, hc1, ho0]
          · simp [ha0, ha1, hb0, hb1, hc0]
        · by_cases hc0 : i < c.size
          · by_cases ho0 : i < out.size <;> simp [ha0, ha1, hb0, hb1, hc0, ho0]
          · simp [ha0, ha1, hb0, hb1, hc0]
      · simp [ha0, ha1, hb0]
    · by_cases hb0 : i < b.size
      · by_cases hc0 : i < c.size
        · by_cases ho0 : i < out.size <;> simp [ha0, ha1, hb0, hc0, ho0]
        · simp [ha0, ha1, hb0, hc0]
      · simp [ha0, ha1, hb0]
  · simp [ha0]

/-- Induction over `m` vector pairs: `[0, 2*m)` non-contracting NEON equals scalar `[0, 2*m)`. -/
theorem neon_noncontract_vec_pairs_eq_scalar (ops : F64Oracle)
    (a b c out : Array F64Bits) (m : Nat) :
    neonMulAddVecPairs .fmulThenFadd2d ops a b c out m =
      scalarMulAddLoop ops a b c out (2 * m) := by
  induction m with
  | zero =>
    rfl
  | succ m ih =>
    have hmul : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hmul]
    simp only [neonMulAddVecPairs, scalarMulAddLoop, ih]
    cases h : scalarMulAddLoop ops a b c out (2 * m) with
    | none => rfl
    | some out' =>
      exact neon_noncontract_pair_eq_two_scalar ops a b c out' (2 * m)

/-- Theorem 5.3 (Full Strip-Mined Non-Contracting NEON `f64x2` Loop Bit-Exactness):
    For EVERY `F64Oracle` (zero algebraic assumptions), EVERY array length `n : Nat`,
    and EVERY policy that rejects `FMLA.2D` (`-ffp-contract=off`, `strict`, or `@cryptosafe`),
    the ARM64 NEON 2-wide loop produces the exact bit-for-bit same `Option (Array F64Bits)`
    as the scalar IEEE-754 reference loop. -/
theorem neon_noncontract_loop_bitexact (pol : NeonPolicy) (ops : F64Oracle)
    (a b c out : Array F64Bits) (n : Nat)
    (hNonContract : pol.fpContract = .off ∨ pol.approx = .strict ∨ pol.cryptoSafe = .cryptosafe) :
    neonMulAddLoop pol ops a b c out n = scalarMulAddLoop ops a b c out n := by
  unfold neonMulAddLoop
  have hnotFmla := strict_ieee_rejects_fmla2d pol hNonContract
  cases hlow : lowerNeonMulAdd2d pol with
  | scalarFallback => rfl
  | fmla2d => exact absurd hlow hnotFmla
  | fmulThenFadd2d =>
    simp only [neon_noncontract_vec_pairs_eq_scalar]
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have heq : 2 * (n / 2) = n := by omega
      simp [h0, heq]
    · have heq : n = 2 * (n / 2) + 1 := by omega
      simp only [h1, ↓reduceIte]
      generalize hm : n / 2 = m at heq ⊢
      rw [heq]
      rfl

-- Constructive IEEE-754 binary64 cancellation counterexample proving silent `FMLA.2D` is UNSOUND

/-- IEEE-754 binary64 `+0.0` (`0x0000000000000000`). -/
def f64PosZero : F64Bits := 0x0000000000000000#64
/-- IEEE-754 binary64 `+1.0` (`0x3FF0000000000000`). -/
def f64PosOne : F64Bits := 0x3FF0000000000000#64
/-- IEEE-754 binary64 `-1.0` (`0xBFF0000000000000`). -/
def f64NegOne : F64Bits := 0xBFF0000000000000#64
/-- IEEE-754 binary64 `1 + 2^-52` (`0x3FF0000000000001`). -/
def f64OnePlusUlp : F64Bits := 0x3FF0000000000001#64
/-- IEEE-754 binary64 `1 - 2^-52` (`0x3FEFFFFFFFFFFFFF`). -/
def f64OneMinusUlp : F64Bits := 0x3FEFFFFFFFFFFFFF#64
/-- IEEE-754 binary64 `-2^-104` (`0xB970000000000000`), exact `(1+2^-52)*(1-2^-52) - 1`. -/
def f64Neg2PowM104 : F64Bits := 0xB970000000000000#64

/-- Concrete IEEE-754 binary64 oracle capturing the exact cancellation witness:
    `fmul (1 + 2^-52) (1 - 2^-52) = 1.0`, `fadd 1.0 (-1.0) = +0.0`,
    whereas single-rounding `fma (1 + 2^-52) (1 - 2^-52) (-1.0) = -2^-104`. -/
def ieeeCancelOracle : F64Oracle := {
  fadd := fun x y =>
    if x = f64PosOne && y = f64NegOne then f64PosZero else x + y
  fsub := fun x y => x - y
  fmul := fun x y =>
    if x = f64OnePlusUlp && y = f64OneMinusUlp then f64PosOne else x * y
  fma  := fun x y z =>
    if x = f64OnePlusUlp && y = f64OneMinusUlp && z = f64NegOne then
      f64Neg2PowM104
    else
      x * y + z
}

/-- Theorem 5.4 (Negative Control — Silent `FMLA.2D` Breaks IEEE-754 `f64` Bit-Exactness):
    On the 2-element vector `[1 + 2^-52, 1 + 2^-52] * [1 - 2^-52, 1 - 2^-52] + [-1.0, -1.0]`:
      - Strict non-contracting `FMUL.2D` + `FADD.2D` matches scalar IEEE-754 (`[+0.0, +0.0]`).
      - Contracted `FMLA.2D` diverges on BOTH lanes (`[-2^-104, -2^-104] ≠ [+0.0, +0.0]`).
    Therefore silent contraction to `FMLA.2D` is formally unsound for strict IEEE-754 `f64`. -/
theorem neg_control_silent_fmla2d_breaks_ieee754 :
    let strictPol : NeonPolicy := { fpContract := .off, approx := .strict, cryptoSafe := .normal }
    let fastStrictPol : NeonPolicy := { fpContract := .fast, approx := .strict, cryptoSafe := .normal }
    let fastApproxPol : NeonPolicy := { fpContract := .fast, approx := .approx, cryptoSafe := .normal }
    let a : Array F64Bits := #[f64OnePlusUlp, f64OnePlusUlp]
    let b : Array F64Bits := #[f64OneMinusUlp, f64OneMinusUlp]
    let c : Array F64Bits := #[f64NegOne, f64NegOne]
    let out : Array F64Bits := #[0#64, 0#64]
    -- Both strict policies match scalar `[+0.0, +0.0]`
    (neonMulAddLoop strictPol ieeeCancelOracle a b c out 2 = some #[f64PosZero, f64PosZero]) ∧
    (neonMulAddLoop fastStrictPol ieeeCancelOracle a b c out 2 =
      scalarMulAddLoop ieeeCancelOracle a b c out 2) ∧
    -- Contracted `FMLA.2D` produces `[-2^-104, -2^-104]`, diverging from scalar
    (neonMulAddLoop fastApproxPol ieeeCancelOracle a b c out 2 =
      some #[f64Neg2PowM104, f64Neg2PowM104]) ∧
    (neonMulAddLoop fastApproxPol ieeeCancelOracle a b c out 2 ≠
      scalarMulAddLoop ieeeCancelOracle a b c out 2) := by
  decide

-- ============================================================================
-- PART 6: Master Composition Theorem & Zero-Trust Axiom Audit
-- ============================================================================

/-- Master Soundness Theorem composing all four AArch64 optimization invariants:
    1. Adjacent GPR/FP `LDP`/`STP` pair fusion (normal & reversed) + 7-bit scaled offset
       round-trip + SP writeback prologue/epilogue equivalence.
    2. Branchless `CSEL`/`CSINC`/`CSINV`/`CSET` diamond lowering equivalence & `NZCV` preservation.
    3. Integer wrapping `MADD`/`MSUB` modulo-2^64 fusion equivalence & 32-bit encoding round-trip.
    4. Strict non-contracting NEON `FMUL.2D` + `FADD.2D` bit-exact loop equivalence, 32-bit
       encoding round-trip, fail-closed `FMLA.2D` rejection gate, and IEEE-754 counterexample. -/
theorem arm64_neon_ldpstp_csel_madd_master_sound :
    -- (1) LDP/STP offset round-trip + GPR normal/reversed fusion + STP non-aliasing
    (∀ imm, validLdpStpImm imm = true →
      ∃ imm7, encodeImm7 imm = some imm7 ∧ decodeImm7 imm7 = imm) ∧
    (∀ cs hb rt1 rt2 rn imm s, canFuseLdpGpr cs hb rt1 rt2 rn imm = true →
      execLdpGpr rt1 rt2 rn imm s = execLdrGpr rt2 rn (imm + 8) (execLdrGpr rt1 rn imm s)) ∧
    (∀ cs hb rt1 rt2 rn imm s, canFuseStpGpr cs hb imm = true →
      execStpGpr rt1 rt2 rn imm s = execStrGpr rt2 rn (imm + 8) (execStrGpr rt1 rn imm s) ∧
      execStpGpr rt1 rt2 rn imm s = execStrGpr rt1 rn imm (execStrGpr rt2 rn (imm + 8) s)) ∧
    -- (2) Branchless CSEL/CSINC/CSINV diamond equivalence + condition duality
    (∀ cs c rd rn rm s, canFuseBranchCsel cs c = true →
      execCsel rd rn rm c s = execBranchDiamond c rd (.mov rn) (.mov rm) s ∧
      execCsinc rd rn rm c s = execBranchDiamond c rd (.mov rn) (.inc rm) s ∧
      execCsinv rd rn rm c s = execBranchDiamond c rd (.mov rn) (.inv rm) s) ∧
    -- (3) Integer MADD/MSUB modulo-2^64 fusion + 32-bit encoding round-trip
    (∀ xd xt xn xm xa s, xt ≠ regZR → xt ≠ xa →
      eqModuloDeadTemp xt (execMadd64 xd xn xm xa s)
        (execAdd64 xd xa xt (execMul64 xt xn xm s)) ∧
      eqModuloDeadTemp xt (execMsub64 xd xn xm xa s)
        (execSub64 xd xa xt (execMul64 xt xn xm s))) ∧
    (∀ op rd rn rm ra,
      decodeMaddWord (encodeMaddWord op rd rn rm ra) = some (op, rd, rn, rm, ra)) ∧
    -- (4) Strict non-contracting NEON FMUL.2D + FADD.2D bit-exactness, FMLA.2D rejection,
    --     32-bit NEON encoding round-trip, and concrete IEEE-754 divergence witness
    (∀ pol ops a b c out n,
      (pol.fpContract = .off ∨ pol.approx = .strict ∨ pol.cryptoSafe = .cryptosafe) →
      lowerNeonMulAdd2d pol ≠ .fmla2d ∧
      neonMulAddLoop pol ops a b c out n = scalarMulAddLoop ops a b c out n) ∧
    (∀ op vd vn vm,
      decodeNeonV2d (encodeNeonV2d op vd vn vm) = some (op, vd, vn, vm)) ∧
    (let fastApproxPol : NeonPolicy :=
      { fpContract := .fast, approx := .approx, cryptoSafe := .normal }
     neonMulAddLoop fastApproxPol ieeeCancelOracle
       #[f64OnePlusUlp, f64OnePlusUlp] #[f64OneMinusUlp, f64OneMinusUlp]
       #[f64NegOne, f64NegOne] #[0#64, 0#64] 2 ≠
     scalarMulAddLoop ieeeCancelOracle
       #[f64OnePlusUlp, f64OnePlusUlp] #[f64OneMinusUlp, f64OneMinusUlp]
       #[f64NegOne, f64NegOne] #[0#64, 0#64] 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact encodeImm7_decodeImm7_roundtrip
  · exact ldp_gpr_fusion_sound
  · intro cs hb rt1 rt2 rn imm s hg
    exact ⟨stp_gpr_fusion_sound cs hb rt1 rt2 rn imm s hg,
           stp_gpr_reversed_fusion_sound cs hb rt1 rt2 rn imm s hg⟩
  · intro cs c rd rn rm s hg
    have h := branch_diamond_csel_sound cs c rd rn rm s hg
    exact ⟨h.1, h.2.2.1, h.2.2.2⟩
  · intro xd xt xn xm xa s h1 h2
    exact ⟨(madd_fusion_sound xd xt xn xm xa s h1 h2).1,
           msub_fusion_sound xd xt xn xm xa s h1 h2⟩
  · exact madd_msub_encode_decode_roundtrip
  · intro pol ops a b c out n hnc
    exact ⟨strict_ieee_rejects_fmla2d pol hnc,
           neon_noncontract_loop_bitexact pol ops a b c out n hnc⟩
  · exact neon_v2d_encode_decode_roundtrip
  · exact neg_control_silent_fmla2d_breaks_ieee754.2.2.2

#print axioms ZedVerify.Arm64NeonLdpStpCselSound.arm64_neon_ldpstp_csel_madd_master_sound

end ZedVerify.Arm64NeonLdpStpCselSound
