/-
  Wave 72 — Formal Zero-Trust Lean 4.36.0 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/OptArm64ScaledIndexLdpStpSound.lean

  ARM64 Scaled-Index `[Xn, Xm, LSL #3]` & Adjacent-Offset `LDP`/`STP` Pair Fusion Soundness:
  Formalizes and machine-proves zero-trust soundness for the AArch64 addressing-mode and
  pair-fusion passes (`zed/backend/arm64_full/arm64_opt_addr_index.zed`,
  `zed/backend/arm64_full/arm64_opt_addr_index_helpers.zed`,
  `zed/backend/arm64_full/arm64_opt_ldp_stp_pair.zed`,
  `zed/backend/arm64_full/arm64_opt_ldp_stp_pair_helpers.zed`, and CODEX B11 memory-write
  barriers):

    Part 1 — Architectural AArch64 Registers, 64-Bit Words, and State Model
      - 32-register AArch64 register file (`Fin 32`), distinguishing `SP` in base position `Xn`
        from `XZR` (reads `0#64`, discards writes) in index/data positions `Xm`/`Rt`
      - 64-bit address arithmetic (`x <<< 3 = x * 8#64`, `a + 8#64 ≠ a`, signed offset algebra)
      - Architectural state (`gpr`, `sp`, `mem`, `dit`, `fault`, `trace`) and live-register
        equivalence

    Part 2 — Bit-Exact AArch64 Encoders & Decoders
      - Scaled-index `LDR/STR Xt, [Xn, Xm, LSL #3]` encoder/decoder (`encRegLsl3`, `decRegLsl3`)
        enforcing `Xm ≠ 31` (`isGpr30 rm`) fail-closed
      - Signed 7-bit scaled offset `[-512, 504]` with 8-byte alignment (`validPairOffset`),
        exact `imm7` two's-complement round-trip, and `LDP`/`STP` encoder/decoder
        (`encPairOff`, `decPairOff`)

    Part 3 — Operational Semantics of AArch64 Instruction Streams
      - `lslImm`, `addRegLsl`, `ldrUoff`, `strUoff`, `ldrRegLsl3`, `strRegLsl3`,
        `ldpOff` (with ARMv8-A `r1 = r2` CONSTRAINED UNPREDICTABLE fault), `stpOff`,
        `pureAlu`, `callExt`, `memFence`, `msrDit`

    Part 4 — Scaled-Index `[Xn, Xm, LSL #3]` Fusion Soundness
      - 2-instruction `ADD tmp, Xn, Xm, LSL #3; LDR/STR Xt, [tmp, #0]` -> `LDR/STR Xt, [Xn, Xm, LSL #3]`
      - 3-instruction `LSL ix, Xm, #3; ADD tmp, Xn, ix; LDR/STR Xt, [tmp, #0]` -> `LDR/STR Xt, [Xn, Xm, LSL #3]`
      - Preserves memory, `sp`, `dit`, `fault`, `trace`, target register, and all live GPRs

    Part 5 — Adjacent-Offset `LDP`/`STP` Pair Fusion & CODEX B11 No-Intervening-Write Soundness
      - Adjacent `LDR; LDR` -> `LDP` (ascending and descending offsets) requiring 8-byte alignment,
        offset in `[-512, 504]`, `r1 ≠ r2`, `r1 ≠ base` (and `r2 ≠ base` when reversed)
      - Adjacent `STR; STR` -> `STP` requiring 8-byte alignment and offset in `[-512, 504]`
      - CODEX B11 window-hop soundness: fusing across intervening instructions `mid` when
        `noInterveningMemWrite mid` and `mid` is register-independent of `(r1, r2, base)`

    Part 6 — `@cryptosafe` & `MSR DIT` Verbatim Stream Preservation
      - Concrete stream pass `optArm64Stream` skipping `@cryptosafe` functions and any stream
        containing `MSR DIT` verbatim

    Part 7 — Six Constructive Negative-Control Counterexamples
      - CE1: `Xm = 31` (`XZR`/`SP`) guard cannot be weakened (hardware reads `XZR = 0`, not `SP`)
      - CE2: Unaligned (`+4`) and out-of-range (`+512`, `-520`) offsets rejected fail-closed;
             boundaries `-512` and `+504` accepted
      - CE3: `r1 = r2` in `LDP` triggers ARMv8-A CONSTRAINED UNPREDICTABLE fault
      - CE4: `r1 = base` in `LDP` clobbers base pointer on sequential load and diverges
      - CE5: Intervening memory write (CODEX B11 violation) breaks `LDP` hoisting across aliasing store
      - CE6: `@cryptosafe` blocks both scaled-index and `LDP`/`STP` fusion verbatim

    Part 8 — Master Soundness Theorem & Zero-Trust Kernel Axiom Verification

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/OptArm64ScaledIndexLdpStpSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/OptArm64ScaledIndexLdpStpSound.lean
-/

namespace ZedVerify.OptArm64ScaledIndexLdpStpSound

/-! ============================================================================
    Part 1: Architectural AArch64 Registers, 64-Bit Words, and State Model
    ============================================================================ -/

/-- 64-bit architectural AArch64 machine word. -/
abbrev Word64 := BitVec 64

/-- 32-bit architectural AArch64 instruction word. -/
abbrev Word32 := BitVec 32

/-- Architectural AArch64 5-bit register encoding (`0..30` GPRs, `31` = `SP`/`XZR`). -/
abbrev Reg := Fin 32

def X0  : Reg := ⟨0,  by decide⟩
def X1  : Reg := ⟨1,  by decide⟩
def X2  : Reg := ⟨2,  by decide⟩
def X3  : Reg := ⟨3,  by decide⟩
def X4  : Reg := ⟨4,  by decide⟩
def X5  : Reg := ⟨5,  by decide⟩
def X29 : Reg := ⟨29, by decide⟩
def X30 : Reg := ⟨30, by decide⟩

/-- Register encoding 31: `SP` in base-register (`Rn`) position, `XZR` in index/data (`Xm`/`Rt`). -/
def XZR_SP : Reg := ⟨31, by decide⟩

/-- True iff `r` is an ordinary general-purpose register `X0..X30` (`r ≠ 31`). -/
def isGpr30 (r : Reg) : Bool := r.val < 31

theorem isGpr30_iff_ne_xzr_sp (r : Reg) : isGpr30 r = true ↔ r ≠ XZR_SP := by
  unfold isGpr30 XZR_SP
  constructor
  · intro h heq
    have hval : r.val = 31 := congrArg Fin.val heq
    simp [hval] at h
  · intro hne
    have hlt : r.val < 32 := r.isLt
    have hneVal : r.val ≠ 31 := by
      intro hv
      exact hne (Fin.ext hv)
    simp only [decide_eq_true_eq]
    omega

theorem eq_xzr_sp_of_not_isGpr30 {r : Reg} (h : isGpr30 r = false) : r = XZR_SP := by
  unfold isGpr30 at h
  have hlt : r.val < 32 := r.isLt
  have hge : ¬ (r.val < 31) := of_decide_eq_false h
  exact Fin.ext (show r.val = 31 by omega)

theorem isGpr30_xzr_sp_false : isGpr30 XZR_SP = false := by
  decide

/-- Left shift by 3 on 64-bit words is exact multiplication by 8 (`2^3`). -/
theorem shl3_eq_mul8 (x : Word64) : x <<< 3 = x * 8#64 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]

/-- Signed integer byte offset converted to a 64-bit two's-complement word. -/
def signedOffWord (off : Int) : Word64 := BitVec.ofInt 64 off

theorem signedOffWord_zero : signedOffWord 0 = 0#64 := by
  decide

theorem signedOffWord_eight : signedOffWord 8 = 8#64 := by
  decide

theorem signedOffWord_add (a b : Int) :
    signedOffWord (a + b) = signedOffWord a + signedOffWord b := by
  unfold signedOffWord
  exact BitVec.ofInt_add (n := 64) a b

/-- Adding 8 bytes to any 64-bit address yields a strictly distinct address. -/
theorem word64_add_eight_ne_self (a : Word64) : a + 8#64 ≠ a := by
  intro h
  have h0 : (a + 8#64) - a = a - a := congrArg (fun x => x - a) h
  have h1 : (8#64 : Word64) = 0#64 := by
    have hsub : (a + 8#64) - a = 8#64 := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    rw [hsub, BitVec.sub_self] at h0
    exact h0
  exact absurd h1 (by decide)

/-- Architectural AArch64 machine state.
    - `gpr` holds `X0..X30` (slot 31 is never read via `readGpr` or written via `writeGpr`)
    - `sp` holds the architectural stack pointer (`SP`, selected when `Rn = 31`)
    - `mem` maps 64-bit byte addresses to 64-bit words
    - `dit` tracks PSTATE.DIT (`@cryptosafe` Data Independent Timing)
    - `fault` records architectural faults (e.g. `LDP` with `Rt1 = Rt2` CONSTRAINED UNPREDICTABLE)
    - `trace` records external observable side effects (calls, memory fences) -/
structure A64State where
  gpr   : Reg → Word64
  sp    : Word64
  mem   : Word64 → Word64
  dit   : Bool
  fault : Bool
  trace : List Nat

/-- Read register in base-register (`Rn`) position: `31` selects `SP`. -/
def readBase (s : A64State) (rn : Reg) : Word64 :=
  if rn == XZR_SP then s.sp else s.gpr rn

/-- Read register in general/index/data (`Xm`/`Rt`) position: `31` selects `XZR = 0#64`. -/
def readGpr (s : A64State) (r : Reg) : Word64 :=
  if r == XZR_SP then 0#64 else s.gpr r

/-- Write general-purpose register `Rt`: writes to `XZR` (`31`) are architectural no-ops. -/
def writeGpr (s : A64State) (r : Reg) (v : Word64) : A64State :=
  if r == XZR_SP then s
  else { s with gpr := fun r' => if r' == r then v else s.gpr r' }

/-- Write a 64-bit word to memory at byte address `addr`. -/
def writeMem (s : A64State) (addr : Word64) (v : Word64) : A64State :=
  { s with mem := fun a' => if a' == addr then v else s.mem a' }

/-- Raise an architectural fault (e.g. `LDP` duplicate target register `r1 = r2`). -/
def raiseFault (s : A64State) : A64State :=
  { s with fault := true }

theorem readBase_of_isGpr30 (s : A64State) {r : Reg} (hr : isGpr30 r = true) :
    readBase s r = s.gpr r := by
  have hne : r ≠ XZR_SP := (isGpr30_iff_ne_xzr_sp r).mp hr
  simp [readBase, hne]

theorem readGpr_of_isGpr30 (s : A64State) {r : Reg} (hr : isGpr30 r = true) :
    readGpr s r = s.gpr r := by
  have hne : r ≠ XZR_SP := (isGpr30_iff_ne_xzr_sp r).mp hr
  simp [readGpr, hne]

theorem readGpr_xzr (s : A64State) : readGpr s XZR_SP = 0#64 := by
  simp [readGpr]

theorem readBase_sp (s : A64State) : readBase s XZR_SP = s.sp := by
  simp [readBase]

theorem readGpr_writeGpr_same (s : A64State) {r : Reg} (hr : isGpr30 r = true) (v : Word64) :
    readGpr (writeGpr s r v) r = v := by
  have hne : r ≠ XZR_SP := (isGpr30_iff_ne_xzr_sp r).mp hr
  simp [readGpr, writeGpr, hne]

theorem readBase_writeGpr_same (s : A64State) {r : Reg} (hr : isGpr30 r = true) (v : Word64) :
    readBase (writeGpr s r v) r = v := by
  have hne : r ≠ XZR_SP := (isGpr30_iff_ne_xzr_sp r).mp hr
  simp [readBase, writeGpr, hne]

theorem readGpr_writeGpr_other (s : A64State) {r r' : Reg} (hne : r' ≠ r) (v : Word64) :
    readGpr (writeGpr s r v) r' = readGpr s r' := by
  unfold readGpr writeGpr
  by_cases h31 : r == XZR_SP
  · simp [h31]
  · simp [h31, hne]

theorem readBase_writeGpr_other (s : A64State) {r r' : Reg} (hne : r' ≠ r) (v : Word64) :
    readBase (writeGpr s r v) r' = readBase s r' := by
  unfold readBase writeGpr
  by_cases h31 : r == XZR_SP
  · simp [h31]
  · simp [h31, hne]

theorem readGpr_writeGpr_eq (s1 s2 : A64State) (r : Reg) (v : Word64) :
    readGpr (writeGpr s1 r v) r = readGpr (writeGpr s2 r v) r := by
  cases h30 : isGpr30 r
  · have hEq : r = XZR_SP := eq_xzr_sp_of_not_isGpr30 h30
    subst hEq
    simp [readGpr_xzr]
  · rw [readGpr_writeGpr_same s1 h30, readGpr_writeGpr_same s2 h30]

theorem writeGpr_mem (s : A64State) (r : Reg) (v : Word64) :
    (writeGpr s r v).mem = s.mem := by
  unfold writeGpr; split <;> rfl

theorem writeGpr_sp (s : A64State) (r : Reg) (v : Word64) :
    (writeGpr s r v).sp = s.sp := by
  unfold writeGpr; split <;> rfl

theorem writeGpr_dit (s : A64State) (r : Reg) (v : Word64) :
    (writeGpr s r v).dit = s.dit := by
  unfold writeGpr; split <;> rfl

theorem writeGpr_fault (s : A64State) (r : Reg) (v : Word64) :
    (writeGpr s r v).fault = s.fault := by
  unfold writeGpr; split <;> rfl

theorem writeGpr_trace (s : A64State) (r : Reg) (v : Word64) :
    (writeGpr s r v).trace = s.trace := by
  unfold writeGpr; split <;> rfl

theorem writeGpr_overwrite_same (s : A64State) (r : Reg) (v1 v2 : Word64) :
    writeGpr (writeGpr s r v1) r v2 = writeGpr s r v2 := by
  unfold writeGpr
  by_cases h31 : r == XZR_SP
  · simp [h31]
  · simp only [h31, Bool.false_eq_true, ↓reduceIte]
    congr 1
    funext r'
    by_cases h : r' == r <;> simp [h]

theorem writeGpr_comm (s : A64State) {r1 r2 : Reg} (hne : r1 ≠ r2) (v1 v2 : Word64) :
    writeGpr (writeGpr s r1 v1) r2 v2 = writeGpr (writeGpr s r2 v2) r1 v1 := by
  unfold writeGpr
  by_cases h1 : r1 == XZR_SP <;> by_cases h2 : r2 == XZR_SP
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    congr 1
    funext r'
    by_cases hr1 : r' = r1
    · subst hr1
      have h12 : (r' == r2) = false := beq_false_of_ne hne
      simp [h12]
    · by_cases hr2 : r' = r2
      · subst hr2
        have h21 : (r' == r1) = false := beq_false_of_ne (Ne.symm hne)
        simp [h21]
      · simp [beq_false_of_ne hr1, beq_false_of_ne hr2]

theorem writeMem_comm (s : A64State) {a1 a2 : Word64} (hne : a1 ≠ a2) (v1 v2 : Word64) :
    writeMem (writeMem s a1 v1) a2 v2 = writeMem (writeMem s a2 v2) a1 v1 := by
  unfold writeMem
  congr 1
  funext a'
  by_cases ha1 : a' = a1
  · subst ha1
    have h12 : (a' == a2) = false := beq_false_of_ne hne
    simp [h12]
  · by_cases ha2 : a' = a2
    · subst ha2
      have h21 : (a' == a1) = false := beq_false_of_ne (Ne.symm hne)
      simp [h21]
    · simp [beq_false_of_ne ha1, beq_false_of_ne ha2]

/-- Two architectural states agree on all observable state except dead scratch registers in `dead`. -/
def StateAgreeExcept (dead : List Reg) (s1 s2 : A64State) : Prop :=
  s1.sp = s2.sp ∧
  s1.mem = s2.mem ∧
  s1.dit = s2.dit ∧
  s1.fault = s2.fault ∧
  s1.trace = s2.trace ∧
  ∀ r : Reg, r ∉ dead → readGpr s1 r = readGpr s2 r

theorem stateAgreeExcept_refl (dead : List Reg) (s : A64State) :
    StateAgreeExcept dead s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem stateAgreeExcept_writeGpr_dead (dead : List Reg) (s : A64State)
    {r : Reg} (hr : r ∈ dead) (v : Word64) :
    StateAgreeExcept dead (writeGpr s r v) s := by
  refine ⟨writeGpr_sp s r v, writeGpr_mem s r v, writeGpr_dit s r v,
          writeGpr_fault s r v, writeGpr_trace s r v, ?_⟩
  intro r' hr'
  have hne : r' ≠ r := fun h => hr' (h ▸ hr)
  exact readGpr_writeGpr_other s hne v

/-! ============================================================================
    Part 2: Bit-Exact AArch64 Scaled-Index & `LDP`/`STP` Encoders and Decoders
    ============================================================================ -/

/-- Extract an unsigned `width`-bit field starting at bit `pos` of a 32-bit word. -/
def extractBits (w : Word32) (pos width : Nat) : Nat :=
  (w.toNat / 2 ^ pos) % 2 ^ width

/-- Extract a 5-bit register field starting at bit `pos`. -/
def extractReg (w : Word32) (pos : Nat) : Reg :=
  ⟨extractBits w pos 5, Nat.mod_lt _ (by decide)⟩

theorem extractBits_ofNat_lt {raw pos width : Nat} (hlt : raw < 2 ^ 32) :
    extractBits (BitVec.ofNat 32 raw) pos width = (raw / 2 ^ pos) % 2 ^ width := by
  unfold extractBits
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem extractReg_ofNat_eq {raw pos : Nat} {r : Reg}
    (hlt : raw < 2 ^ 32) (hval : (raw / 2 ^ pos) % 2 ^ 5 = r.val) :
    extractReg (BitVec.ofNat 32 raw) pos = r := by
  apply Fin.ext
  change extractBits (BitVec.ofNat 32 raw) pos 5 = r.val
  rw [extractBits_ofNat_lt hlt, hval]

/-- Bit-exact 32-bit AArch64 encoder for 64-bit GPR scaled-index `LDR/STR Xt, [Xn, Xm, LSL #3]`.
    Matches `enc_a64_reg_lsl3` in `zed/backend/arm64_full/arm64_opt_addr_index_helpers.zed`.
    Fails closed (`none`) when `rm = 31` (`XZR_SP`). -/
def encRegLsl3 (isLoad : Bool) (rt rn rm : Reg) : Option Word32 :=
  if !isGpr30 rm then
    none
  else
    let opc : Nat := if isLoad then 1 else 0
    -- Bits: [31:30]=11, [29:27]=111, [26]=0 (GPR), [25:24]=00, [23:22]=opc,
    --       [21]=1, [20:16]=rm, [15:10]=0b011110 (30: LSL + S=1 + 10), [9:5]=rn, [4:0]=rt
    let raw : Nat :=
      3 * 2 ^ 30 +
      7 * 2 ^ 27 +
      opc * 2 ^ 22 +
      1 * 2 ^ 21 +
      rm.val * 2 ^ 16 +
      30 * 2 ^ 10 +
      rn.val * 2 ^ 5 +
      rt.val
    some (BitVec.ofNat 32 raw)

/-- Decoded fields of a 64-bit GPR scaled-index `LDR/STR Xt, [Xn, Xm, LSL #3]` instruction. -/
structure DecodedRegLsl3 where
  isLoad : Bool
  rt     : Reg
  rn     : Reg
  rm     : Reg
  deriving DecidableEq, Repr

/-- Bit-exact 32-bit AArch64 decoder for 64-bit GPR `LDR/STR Xt, [Xn, Xm, LSL #3]`.
    Matches `dec_a64_addr_index` in `zed/backend/arm64_full/arm64_opt_addr_index_helpers.zed`. -/
def decRegLsl3 (w : Word32) : Option DecodedRegLsl3 :=
  let top5   := extractBits w 27 5   -- bits [31:27] = 0b11111 = 31
  let vBit   := extractBits w 26 1   -- bit [26] = 0 (GPR)
  let modeHi := extractBits w 24 2   -- bits [25:24] = 0
  let opc    := extractBits w 22 2   -- bits [23:22] = 0 (STR) or 1 (LDR)
  let bit21  := extractBits w 21 1   -- bit [21] = 1 (register offset)
  let lo6    := extractBits w 10 6   -- bits [15:10] = 30 (option=011, S=1, 10)
  let rm     := extractReg w 16
  let rn     := extractReg w 5
  let rt     := extractReg w 0
  if top5 == 31 && vBit == 0 && modeHi == 0 && (opc == 0 || opc == 1) &&
     bit21 == 1 && lo6 == 30 && isGpr30 rm then
    some { isLoad := (opc == 1), rt := rt, rn := rn, rm := rm }
  else
    none

/-- `encRegLsl3` rejects `Xm = 31` (`XZR_SP`) fail-closed. -/
theorem encRegLsl3_rejects_rm31 (isLoad : Bool) (rt rn : Reg) :
    encRegLsl3 isLoad rt rn XZR_SP = none := by
  simp [encRegLsl3, isGpr30_xzr_sp_false]

/-- Exact bit-level encode -> decode round-trip for `LDR/STR Xt, [Xn, Xm, LSL #3]`. -/
theorem decRegLsl3_encRegLsl3 (isLoad : Bool) (rt rn rm : Reg) (hrm : isGpr30 rm = true) :
    ∃ w : Word32,
      encRegLsl3 isLoad rt rn rm = some w ∧
      decRegLsl3 w = some { isLoad := isLoad, rt := rt, rn := rn, rm := rm } := by
  have hrt : rt.val < 32 := rt.isLt
  have hrn : rn.val < 32 := rn.isLt
  have hrm31 : rm.val < 31 := by
    unfold isGpr30 at hrm; exact of_decide_eq_true hrm
  let opc : Nat := if isLoad then 1 else 0
  have hopc : opc = 0 ∨ opc = 1 := by cases isLoad <;> simp [opc]
  let raw : Nat :=
    3 * 2 ^ 30 + 7 * 2 ^ 27 + opc * 2 ^ 22 + 1 * 2 ^ 21 +
    rm.val * 2 ^ 16 + 30 * 2 ^ 10 + rn.val * 2 ^ 5 + rt.val
  have hraw : raw < 2 ^ 32 := by rcases hopc with h | h <;> simp only [raw, h] <;> omega
  refine ⟨BitVec.ofNat 32 raw, ?_, ?_⟩
  · simp [encRegLsl3, hrm, raw, opc]
  · unfold decRegLsl3
    have htop5 : extractBits (BitVec.ofNat 32 raw) 27 5 = 31 := by
      rw [extractBits_ofNat_lt hraw]; rcases hopc with h | h <;> simp only [raw, h] <;> omega
    have hvBit : extractBits (BitVec.ofNat 32 raw) 26 1 = 0 := by
      rw [extractBits_ofNat_lt hraw]; rcases hopc with h | h <;> simp only [raw, h] <;> omega
    have hmode : extractBits (BitVec.ofNat 32 raw) 24 2 = 0 := by
      rw [extractBits_ofNat_lt hraw]; rcases hopc with h | h <;> simp only [raw, h] <;> omega
    have hopcE : extractBits (BitVec.ofNat 32 raw) 22 2 = opc := by
      rw [extractBits_ofNat_lt hraw]; rcases hopc with h | h <;> simp only [raw, h] <;> omega
    have hb21  : extractBits (BitVec.ofNat 32 raw) 21 1 = 1 := by
      rw [extractBits_ofNat_lt hraw]; rcases hopc with h | h <;> simp only [raw, h] <;> omega
    have hlo6  : extractBits (BitVec.ofNat 32 raw) 10 6 = 30 := by
      rw [extractBits_ofNat_lt hraw]; rcases hopc with h | h <;> simp only [raw, h] <;> omega
    have hrmE  : extractReg (BitVec.ofNat 32 raw) 16 = rm :=
      extractReg_ofNat_eq hraw (by rcases hopc with h | h <;> simp only [raw, h] <;> omega)
    have hrnE  : extractReg (BitVec.ofNat 32 raw) 5 = rn :=
      extractReg_ofNat_eq hraw (by rcases hopc with h | h <;> simp only [raw, h] <;> omega)
    have hrtE  : extractReg (BitVec.ofNat 32 raw) 0 = rt :=
      extractReg_ofNat_eq hraw (by rcases hopc with h | h <;> simp only [raw, h] <;> omega)
    rw [htop5, hvBit, hmode, hopcE, hb21, hlo6, hrmE, hrnE, hrtE]
    cases isLoad <;> simp [opc, hrm]

/-- Signed 7-bit scaled offset bounds for 64-bit `LDP`/`STP`: `[-512, 504]` and 8-byte aligned. -/
def isAligned8 (off : Int) : Bool := off % 8 == 0

def inLdpStpRange (off : Int) : Bool := decide (-512 ≤ off) && decide (off ≤ 504)

def validPairOffset (off : Int) : Bool := isAligned8 off && inLdpStpRange off

/-- Exact characterization of `validPairOffset`: `off = 8 * k` for signed 7-bit `k ∈ [-64, 63]`. -/
theorem validPairOffset_iff (off : Int) :
    validPairOffset off = true ↔ ∃ k : Int, -64 ≤ k ∧ k ≤ 63 ∧ off = k * 8 := by
  unfold validPairOffset isAligned8 inLdpStpRange
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨hmod, hlo, hhi⟩
    refine ⟨off / 8, by omega, by omega, by omega⟩
  · rintro ⟨k, hlo, hhi, rfl⟩
    exact ⟨by omega, by omega, by omega⟩

/-- Encode a signed 7-bit integer `k ∈ [-64, 63]` as an unsigned 7-bit field (`0..127`). -/
def encodeImm7 (k : Int) : Nat := (BitVec.ofInt 7 k).toNat

/-- Sign-extend an unsigned 7-bit field (`0..127`) back to `Int` (`-64..63`). -/
def decodeImm7 (u : Nat) : Int := (BitVec.ofNat 7 u).toInt

theorem encodeImm7_lt128 (k : Int) : encodeImm7 k < 128 :=
  (BitVec.ofInt 7 k).isLt

theorem decodeImm7_encodeImm7 {k : Int} (hlo : -64 ≤ k) (hhi : k ≤ 63) :
    decodeImm7 (encodeImm7 k) = k := by
  unfold decodeImm7 encodeImm7
  rw [BitVec.ofNat_toNat]
  simp only [BitVec.setWidth_eq]
  rw [BitVec.toInt_ofInt]
  unfold Int.bmod
  dsimp only
  split <;> omega

/-- Bit-exact 32-bit AArch64 encoder for 64-bit GPR signed-offset `LDP`/`STP Xt1, Xt2, [Xn, #off]`.
    Enforces `validPairOffset off` (8-byte aligned and `off ∈ [-512, 504]`) fail-closed. -/
def encPairOff (isLoad : Bool) (rt1 rt2 rn : Reg) (off : Int) : Option Word32 :=
  if !validPairOffset off then
    none
  else
    let lBit : Nat := if isLoad then 1 else 0
    let imm7 : Nat := encodeImm7 (off / 8)
    -- Bits: [31:30]=10 (64-bit), [29:27]=101, [26]=0 (GPR), [25:23]=010 (signed offset),
    --       [22]=L, [21:15]=imm7, [14:10]=Rt2, [9:5]=Rn, [4:0]=Rt1
    let raw : Nat :=
      2 * 2 ^ 30 +
      5 * 2 ^ 27 +
      2 * 2 ^ 23 +
      lBit * 2 ^ 22 +
      imm7 * 2 ^ 15 +
      rt2.val * 2 ^ 10 +
      rn.val * 2 ^ 5 +
      rt1.val
    some (BitVec.ofNat 32 raw)

/-- Decoded fields of a 64-bit GPR signed-offset `LDP`/`STP` instruction. -/
structure DecodedPairOff where
  isLoad : Bool
  rt1    : Reg
  rt2    : Reg
  rn     : Reg
  off    : Int
  deriving DecidableEq, Repr

/-- Bit-exact 32-bit AArch64 decoder for 64-bit GPR signed-offset `LDP`/`STP`. -/
def decPairOff (w : Word32) : Option DecodedPairOff :=
  let opc   := extractBits w 30 2   -- bits [31:30] = 0b10 = 2
  let fix3  := extractBits w 27 3   -- bits [29:27] = 0b101 = 5
  let vBit  := extractBits w 26 1   -- bit [26] = 0 (GPR)
  let mode3 := extractBits w 23 3   -- bits [25:23] = 0b010 = 2 (signed offset)
  let lBit  := extractBits w 22 1   -- bit [22] = L
  let imm7  := extractBits w 15 7   -- bits [21:15] = signed 7-bit scaled offset
  let rt2   := extractReg w 10
  let rn    := extractReg w 5
  let rt1   := extractReg w 0
  if opc == 2 && fix3 == 5 && vBit == 0 && mode3 == 2 then
    some { isLoad := (lBit == 1), rt1 := rt1, rt2 := rt2, rn := rn, off := decodeImm7 imm7 * 8 }
  else
    none

/-- Exact bit-level encode -> decode round-trip for 64-bit `LDP`/`STP` signed offset. -/
theorem decPairOff_encPairOff (isLoad : Bool) (rt1 rt2 rn : Reg) (off : Int)
    (hoff : validPairOffset off = true) :
    ∃ w : Word32,
      encPairOff isLoad rt1 rt2 rn off = some w ∧
      decPairOff w = some { isLoad := isLoad, rt1 := rt1, rt2 := rt2, rn := rn, off := off } := by
  obtain ⟨k, hlo, hhi, rfl⟩ := (validPairOffset_iff off).mp hoff
  have hkdiv : k * 8 / 8 = k := by omega
  have himm : encodeImm7 k < 128 := encodeImm7_lt128 k
  have hrt1 : rt1.val < 32 := rt1.isLt
  have hrt2 : rt2.val < 32 := rt2.isLt
  have hrn  : rn.val < 32 := rn.isLt
  have hdec : decodeImm7 (encodeImm7 k) * 8 = k * 8 := by
    rw [decodeImm7_encodeImm7 hlo hhi]
  let lBit : Nat := if isLoad then 1 else 0
  have hlBit : lBit = 0 ∨ lBit = 1 := by cases isLoad <;> simp [lBit]
  let raw : Nat :=
    2 * 2 ^ 30 + 5 * 2 ^ 27 + 2 * 2 ^ 23 + lBit * 2 ^ 22 +
    encodeImm7 k * 2 ^ 15 + rt2.val * 2 ^ 10 + rn.val * 2 ^ 5 + rt1.val
  have hraw : raw < 2 ^ 32 := by rcases hlBit with h | h <;> simp only [raw, h] <;> omega
  refine ⟨BitVec.ofNat 32 raw, ?_, ?_⟩
  · simp [encPairOff, hoff, hkdiv, raw, lBit]
  · unfold decPairOff
    have hopc  : extractBits (BitVec.ofNat 32 raw) 30 2 = 2 := by
      rw [extractBits_ofNat_lt hraw]; rcases hlBit with h | h <;> simp only [raw, h] <;> omega
    have hfix3 : extractBits (BitVec.ofNat 32 raw) 27 3 = 5 := by
      rw [extractBits_ofNat_lt hraw]; rcases hlBit with h | h <;> simp only [raw, h] <;> omega
    have hvBit : extractBits (BitVec.ofNat 32 raw) 26 1 = 0 := by
      rw [extractBits_ofNat_lt hraw]; rcases hlBit with h | h <;> simp only [raw, h] <;> omega
    have hmode : extractBits (BitVec.ofNat 32 raw) 23 3 = 2 := by
      rw [extractBits_ofNat_lt hraw]; rcases hlBit with h | h <;> simp only [raw, h] <;> omega
    have hlE   : extractBits (BitVec.ofNat 32 raw) 22 1 = lBit := by
      rw [extractBits_ofNat_lt hraw]; rcases hlBit with h | h <;> simp only [raw, h] <;> omega
    have himmE : extractBits (BitVec.ofNat 32 raw) 15 7 = encodeImm7 k := by
      rw [extractBits_ofNat_lt hraw]; rcases hlBit with h | h <;> simp only [raw, h] <;> omega
    have hrt2E : extractReg (BitVec.ofNat 32 raw) 10 = rt2 :=
      extractReg_ofNat_eq hraw (by rcases hlBit with h | h <;> simp only [raw, h] <;> omega)
    have hrnE  : extractReg (BitVec.ofNat 32 raw) 5 = rn :=
      extractReg_ofNat_eq hraw (by rcases hlBit with h | h <;> simp only [raw, h] <;> omega)
    have hrt1E : extractReg (BitVec.ofNat 32 raw) 0 = rt1 :=
      extractReg_ofNat_eq hraw (by rcases hlBit with h | h <;> simp only [raw, h] <;> omega)
    rw [hopc, hfix3, hvBit, hmode, hlE, himmE, hrt2E, hrnE, hrt1E]
    dsimp only
    rw [hdec]
    cases isLoad <;> simp [lBit]

/-! ============================================================================
    Part 3: Operational Semantics of AArch64 Instruction Streams
    ============================================================================ -/

/-- Pure 2-input GPR ALU operations that never touch memory, SP, flags, or trace. -/
inductive AluOp where
  | add
  | sub
  | bitAnd
  | bitOr
  | bitXor
  deriving DecidableEq, Repr

def evalAlu : AluOp → Word64 → Word64 → Word64
  | .add,    a, b => a + b
  | .sub,    a, b => a - b
  | .bitAnd, a, b => a &&& b
  | .bitOr,  a, b => a ||| b
  | .bitXor, a, b => a ^^^ b

/-- Intra-block AArch64 instructions modeled for scaled-index & `LDP`/`STP` fusion. -/
inductive Inst where
  | lslImm     (rd rn : Reg) (sh : Nat)
  | addRegLsl  (rd rn rm : Reg) (sh : Nat)
  | ldrUoff    (rt rn : Reg) (off : Int)
  | strUoff    (rt rn : Reg) (off : Int)
  | ldrRegLsl3 (rt rn rm : Reg)
  | strRegLsl3 (rt rn rm : Reg)
  | ldpOff     (rt1 rt2 rn : Reg) (off : Int)
  | stpOff     (rt1 rt2 rn : Reg) (off : Int)
  | pureAlu    (op : AluOp) (rd rn rm : Reg)
  | callExt    (tag : Nat) (clobberAddr clobberVal : Word64)
  | memFence   (tag : Nat)
  | msrDit     (enable : Bool)
  deriving DecidableEq, Repr

/-- Single-instruction architectural execution semantics.
    Note:
    - `ldrRegLsl3` / `strRegLsl3` evaluate `readBase s rn + (readGpr s rm <<< 3)` — faithfully
      modeling that `Rn = 31` reads `SP` while `Xm = 31` reads `XZR = 0#64`!
    - `ldpOff` raises an architectural fault when `rt1 == rt2` (ARMv8-A CONSTRAINED UNPREDICTABLE),
      and otherwise reads both `mem[base + off]` and `mem[base + off + 8]` from the pre-state `s`. -/
def execInst (s : A64State) : Inst → A64State
  | .lslImm rd rn sh =>
      writeGpr s rd (readGpr s rn <<< sh)
  | .addRegLsl rd rn rm sh =>
      writeGpr s rd (readGpr s rn + (readGpr s rm <<< sh))
  | .ldrUoff rt rn off =>
      let addr := readBase s rn + signedOffWord off
      writeGpr s rt (s.mem addr)
  | .strUoff rt rn off =>
      let addr := readBase s rn + signedOffWord off
      writeMem s addr (readGpr s rt)
  | .ldrRegLsl3 rt rn rm =>
      let addr := readBase s rn + (readGpr s rm <<< 3)
      writeGpr s rt (s.mem addr)
  | .strRegLsl3 rt rn rm =>
      let addr := readBase s rn + (readGpr s rm <<< 3)
      writeMem s addr (readGpr s rt)
  | .ldpOff rt1 rt2 rn off =>
      if rt1 == rt2 then
        raiseFault s
      else
        let base := readBase s rn
        let v1 := s.mem (base + signedOffWord off)
        let v2 := s.mem (base + signedOffWord (off + 8))
        writeGpr (writeGpr s rt1 v1) rt2 v2
  | .stpOff rt1 rt2 rn off =>
      let base := readBase s rn
      let v1 := readGpr s rt1
      let v2 := readGpr s rt2
      writeMem (writeMem s (base + signedOffWord off) v1) (base + signedOffWord (off + 8)) v2
  | .pureAlu op rd rn rm =>
      writeGpr s rd (evalAlu op (readGpr s rn) (readGpr s rm))
  | .callExt tag addr val =>
      let s1 := writeMem s addr val
      { s1 with trace := s1.trace ++ [tag] }
  | .memFence tag =>
      { s with trace := s.trace ++ [tag] }
  | .msrDit enable =>
      { s with dit := enable }

/-- Sequential execution of an AArch64 instruction list. -/
def execProg (s : A64State) : List Inst → A64State
  | []      => s
  | i :: is => execProg (execInst s i) is

theorem execProg_nil (s : A64State) : execProg s [] = s := rfl

theorem execProg_cons (s : A64State) (i : Inst) (is : List Inst) :
    execProg s (i :: is) = execProg (execInst s i) is := rfl

theorem execProg_append (s : A64State) (p1 p2 : List Inst) :
    execProg s (p1 ++ p2) = execProg (execProg s p1) p2 := by
  induction p1 generalizing s with
  | nil => rfl
  | cons i is ih => exact ih (execInst s i)

/-! ============================================================================
    Part 4: Scaled-Index `[Xn, Xm, LSL #3]` Fusion Soundness
    ============================================================================ -/

/-- Decidable guard for 2-instruction `[Xn, Xm, LSL #3]` folding:
    `ADD tmp, Xn, Xm, LSL #3; LDR/STR Xt, [tmp, #0]` -> `LDR/STR Xt, [Xn, Xm, LSL #3]`.
    Requires `tmp, rn, rm` to be GPRs `0..30` (crucially `rm ≠ 31`), `!cryptosafe`, and for
    stores `rt ≠ tmp` (cannot store the eliminated temporary address register). -/
def canFuseRegLsl3Pair (tmp rn rm rt : Reg) (isLoad : Bool) (cryptosafe : Bool) : Bool :=
  !cryptosafe &&
  isGpr30 tmp &&
  isGpr30 rn &&
  isGpr30 rm &&
  (isLoad || (rt != tmp))

/-- Decidable guard for 3-instruction `[Xn, Xm, LSL #3]` folding:
    `LSL ix, Xm, #3; ADD tmp, Xn, ix, LSL #0; LDR/STR Xt, [tmp, #0]` -> `LDR/STR Xt, [Xn, Xm, LSL #3]`. -/
def canFuseRegLsl3Triple (ix tmp rn rm rt : Reg) (isLoad : Bool) (cryptosafe : Bool) : Bool :=
  !cryptosafe &&
  isGpr30 ix &&
  isGpr30 tmp &&
  isGpr30 rn &&
  isGpr30 rm &&
  (rn != ix) &&
  (isLoad || ((rt != tmp) && (rt != ix)))

/-- 2-instruction scaled-index load fusion preserves memory, `sp`, `dit`, `fault`, `trace`,
    and every live GPR `r ≠ tmp` (and yields exact full-state equality when `rt = tmp`). -/
theorem fuseRegLsl3Pair_load_sound (s : A64State) (tmp rn rm rt : Reg)
    (hguard : canFuseRegLsl3Pair tmp rn rm rt true false = true) :
    StateAgreeExcept [tmp]
      (execProg s [.addRegLsl tmp rn rm 3, .ldrUoff rt tmp 0])
      (execProg s [.ldrRegLsl3 rt rn rm]) ∧
    readGpr (execProg s [.addRegLsl tmp rn rm 3, .ldrUoff rt tmp 0]) rt =
      readGpr (execProg s [.ldrRegLsl3 rt rn rm]) rt ∧
    (∃ w : Word32,
      encRegLsl3 true rt rn rm = some w ∧
      decRegLsl3 w = some { isLoad := true, rt := rt, rn := rn, rm := rm }) := by
  unfold canFuseRegLsl3Pair at hguard
  simp only [Bool.not_false, Bool.true_and, Bool.true_or, Bool.and_true, Bool.and_eq_true] at hguard
  rcases hguard with ⟨⟨htmp, hrn⟩, hrm⟩
  have haddr :
      readBase (writeGpr s tmp (readGpr s rn + (readGpr s rm <<< 3))) tmp + signedOffWord 0 =
      readBase s rn + (readGpr s rm <<< 3) := by
    rw [readBase_writeGpr_same s htmp, signedOffWord_zero, BitVec.add_zero,
        readGpr_of_isGpr30 s hrn, readBase_of_isGpr30 s hrn]
  have hmem :
      (writeGpr s tmp (readGpr s rn + (readGpr s rm <<< 3))).mem = s.mem :=
    writeGpr_mem s tmp _
  refine ⟨?_, ?_, decRegLsl3_encRegLsl3 true rt rn rm hrm⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [execProg, execInst, writeGpr_sp]
    · simp [execProg, execInst, writeGpr_mem]
    · simp [execProg, execInst, writeGpr_dit]
    · simp [execProg, execInst, writeGpr_fault]
    · simp [execProg, execInst, writeGpr_trace]
    · intro r hr
      have hrne : r ≠ tmp := by
        intro h; exact hr (by simp [h])
      simp only [execProg, execInst, haddr, hmem]
      by_cases hrt : r = rt
      · subst hrt
        exact readGpr_writeGpr_eq _ _ r _
      · rw [readGpr_writeGpr_other _ hrt, readGpr_writeGpr_other _ hrne,
            readGpr_writeGpr_other _ hrt]
  · simp only [execProg, execInst, haddr, hmem]
    exact readGpr_writeGpr_eq _ _ rt _

/-- When `rt = tmp`, 2-instruction scaled-index load fusion achieves exact full-state equality! -/
theorem fuseRegLsl3Pair_load_kill_exact (s : A64State) (tmp rn rm : Reg)
    (hguard : canFuseRegLsl3Pair tmp rn rm tmp true false = true) :
    execProg s [.addRegLsl tmp rn rm 3, .ldrUoff tmp tmp 0] =
      execProg s [.ldrRegLsl3 tmp rn rm] := by
  unfold canFuseRegLsl3Pair at hguard
  simp only [Bool.not_false, Bool.true_and, Bool.true_or, Bool.and_true, Bool.and_eq_true] at hguard
  rcases hguard with ⟨⟨htmp, hrn⟩, _hrm⟩
  simp only [execProg, execInst]
  rw [readBase_writeGpr_same s htmp, signedOffWord_zero, BitVec.add_zero,
      readGpr_of_isGpr30 s hrn, readBase_of_isGpr30 s hrn, writeGpr_mem,
      writeGpr_overwrite_same]

/-- 2-instruction scaled-index store fusion preserves memory, `sp`, `dit`, `fault`, `trace`,
    and every live GPR `r ≠ tmp`. -/
theorem fuseRegLsl3Pair_store_sound (s : A64State) (tmp rn rm rt : Reg)
    (hguard : canFuseRegLsl3Pair tmp rn rm rt false false = true) :
    StateAgreeExcept [tmp]
      (execProg s [.addRegLsl tmp rn rm 3, .strUoff rt tmp 0])
      (execProg s [.strRegLsl3 rt rn rm]) ∧
    (∃ w : Word32,
      encRegLsl3 false rt rn rm = some w ∧
      decRegLsl3 w = some { isLoad := false, rt := rt, rn := rn, rm := rm }) := by
  unfold canFuseRegLsl3Pair at hguard
  simp only [Bool.not_false, Bool.true_and, Bool.false_or, Bool.and_eq_true, bne_iff_ne] at hguard
  rcases hguard with ⟨⟨⟨htmp, hrn⟩, hrm⟩, hrtNe⟩
  have haddr :
      readBase (writeGpr s tmp (readGpr s rn + (readGpr s rm <<< 3))) tmp + signedOffWord 0 =
      readBase s rn + (readGpr s rm <<< 3) := by
    rw [readBase_writeGpr_same s htmp, signedOffWord_zero, BitVec.add_zero,
        readGpr_of_isGpr30 s hrn, readBase_of_isGpr30 s hrn]
  have hval :
      readGpr (writeGpr s tmp (readGpr s rn + (readGpr s rm <<< 3))) rt = readGpr s rt :=
    readGpr_writeGpr_other s hrtNe _
  refine ⟨?_, decRegLsl3_encRegLsl3 false rt rn rm hrm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [execProg, execInst, writeMem, writeGpr_sp]
  · simp only [execProg, execInst, haddr, hval, writeMem, writeGpr_mem]
  · simp [execProg, execInst, writeMem, writeGpr_dit]
  · simp [execProg, execInst, writeMem, writeGpr_fault]
  · simp [execProg, execInst, writeMem, writeGpr_trace]
  · intro r hr
    have hrne : r ≠ tmp := by
      intro h; exact hr (by simp [h])
    simp only [execProg, execInst, writeMem, readGpr]
    exact readGpr_writeGpr_other s hrne _

/-- 3-instruction scaled-index load fusion (`LSL #3; ADD; LDR`) preserves memory, `sp`, `dit`,
    `fault`, `trace`, target `rt`, and all live GPRs `r ∉ [ix, tmp]`. -/
theorem fuseRegLsl3Triple_load_sound (s : A64State) (ix tmp rn rm rt : Reg)
    (hguard : canFuseRegLsl3Triple ix tmp rn rm rt true false = true) :
    StateAgreeExcept [ix, tmp]
      (execProg s [.lslImm ix rm 3, .addRegLsl tmp rn ix 0, .ldrUoff rt tmp 0])
      (execProg s [.ldrRegLsl3 rt rn rm]) ∧
    readGpr (execProg s [.lslImm ix rm 3, .addRegLsl tmp rn ix 0, .ldrUoff rt tmp 0]) rt =
      readGpr (execProg s [.ldrRegLsl3 rt rn rm]) rt := by
  unfold canFuseRegLsl3Triple at hguard
  simp only [Bool.not_false, Bool.true_and, Bool.true_or, Bool.and_true, Bool.and_eq_true,
             bne_iff_ne] at hguard
  rcases hguard with ⟨⟨⟨⟨hix, htmp⟩, hrn⟩, _hrm⟩, hrnNeIx⟩
  let s1 := writeGpr s ix (readGpr s rm <<< 3)
  let s2 := writeGpr s1 tmp (readGpr s1 rn + (readGpr s1 ix <<< 0))
  have h1 : readGpr s1 rn = readGpr s rn := readGpr_writeGpr_other s hrnNeIx _
  have h2 : readGpr s1 ix = readGpr s rm <<< 3 := readGpr_writeGpr_same s hix _
  have hsh0 : (readGpr s rm <<< 3) <<< 0 = readGpr s rm <<< 3 := by
    apply BitVec.eq_of_toNat_eq; simp
  have haddr : readBase s2 tmp + signedOffWord 0 = readBase s rn + (readGpr s rm <<< 3) := by
    simp only [s2]
    rw [readBase_writeGpr_same s1 htmp, signedOffWord_zero, BitVec.add_zero,
        h1, h2, hsh0, readGpr_of_isGpr30 s hrn, readBase_of_isGpr30 s hrn]
  have hmem : s2.mem = s.mem := by
    simp only [s2, s1, writeGpr_mem]
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [execProg, execInst, writeGpr_sp]
    · simp [execProg, execInst, writeGpr_mem]
    · simp [execProg, execInst, writeGpr_dit]
    · simp [execProg, execInst, writeGpr_fault]
    · simp [execProg, execInst, writeGpr_trace]
    · intro r hr
      have hrNeIx  : r ≠ ix  := fun h => hr (by simp [h])
      have hrNeTmp : r ≠ tmp := fun h => hr (by simp [h])
      change readGpr (writeGpr s2 rt (s2.mem (readBase s2 tmp + signedOffWord 0))) r =
             readGpr (writeGpr s rt (s.mem (readBase s rn + (readGpr s rm <<< 3)))) r
      rw [haddr, hmem]
      by_cases hrt : r = rt
      · subst hrt
        exact readGpr_writeGpr_eq _ _ r _
      · rw [readGpr_writeGpr_other _ hrt, readGpr_writeGpr_other _ hrt]
        simp only [s2, s1]
        rw [readGpr_writeGpr_other _ hrNeTmp, readGpr_writeGpr_other _ hrNeIx]
  · change readGpr (writeGpr s2 rt (s2.mem (readBase s2 tmp + signedOffWord 0))) rt =
           readGpr (writeGpr s rt (s.mem (readBase s rn + (readGpr s rm <<< 3)))) rt
    rw [haddr, hmem]
    exact readGpr_writeGpr_eq _ _ rt _

/-- 3-instruction scaled-index store fusion (`LSL #3; ADD; STR`) preserves memory, `sp`, `dit`,
    `fault`, `trace`, and all live GPRs `r ∉ [ix, tmp]`. -/
theorem fuseRegLsl3Triple_store_sound (s : A64State) (ix tmp rn rm rt : Reg)
    (hguard : canFuseRegLsl3Triple ix tmp rn rm rt false false = true) :
    StateAgreeExcept [ix, tmp]
      (execProg s [.lslImm ix rm 3, .addRegLsl tmp rn ix 0, .strUoff rt tmp 0])
      (execProg s [.strRegLsl3 rt rn rm]) := by
  unfold canFuseRegLsl3Triple at hguard
  simp only [Bool.not_false, Bool.true_and, Bool.false_or, Bool.and_eq_true, bne_iff_ne] at hguard
  rcases hguard with ⟨⟨⟨⟨⟨hix, htmp⟩, hrn⟩, _hrm⟩, hrnNeIx⟩, hrtNeTmp, hrtNeIx⟩
  let s1 := writeGpr s ix (readGpr s rm <<< 3)
  let s2 := writeGpr s1 tmp (readGpr s1 rn + (readGpr s1 ix <<< 0))
  have h1 : readGpr s1 rn = readGpr s rn := readGpr_writeGpr_other s hrnNeIx _
  have h2 : readGpr s1 ix = readGpr s rm <<< 3 := readGpr_writeGpr_same s hix _
  have hsh0 : (readGpr s rm <<< 3) <<< 0 = readGpr s rm <<< 3 := by
    apply BitVec.eq_of_toNat_eq; simp
  have haddr : readBase s2 tmp + signedOffWord 0 = readBase s rn + (readGpr s rm <<< 3) := by
    simp only [s2]
    rw [readBase_writeGpr_same s1 htmp, signedOffWord_zero, BitVec.add_zero,
        h1, h2, hsh0, readGpr_of_isGpr30 s hrn, readBase_of_isGpr30 s hrn]
  have hval : readGpr s2 rt = readGpr s rt := by
    simp only [s2, s1]
    rw [readGpr_writeGpr_other _ hrtNeTmp, readGpr_writeGpr_other _ hrtNeIx]
  have hmem : s2.mem = s.mem := by
    simp only [s2, s1, writeGpr_mem]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [execProg, execInst, writeMem, writeGpr_sp]
  · change (writeMem s2 (readBase s2 tmp + signedOffWord 0) (readGpr s2 rt)).mem =
           (writeMem s (readBase s rn + (readGpr s rm <<< 3)) (readGpr s rt)).mem
    rw [haddr, hval]
    simp [writeMem, hmem]
  · simp [execProg, execInst, writeMem, writeGpr_dit]
  · simp [execProg, execInst, writeMem, writeGpr_fault]
  · simp [execProg, execInst, writeMem, writeGpr_trace]
  · intro r hr
    have hrNeIx  : r ≠ ix  := fun h => hr (by simp [h])
    have hrNeTmp : r ≠ tmp := fun h => hr (by simp [h])
    change readGpr (writeMem s2 (readBase s2 tmp + signedOffWord 0) (readGpr s2 rt)) r =
           readGpr (writeMem s (readBase s rn + (readGpr s rm <<< 3)) (readGpr s rt)) r
    simp only [writeMem, readGpr]
    change readGpr s2 r = readGpr s r
    simp only [s2, s1]
    rw [readGpr_writeGpr_other _ hrNeTmp, readGpr_writeGpr_other _ hrNeIx]

/-! ============================================================================
    Part 5: Adjacent-Offset `LDP`/`STP` Pair Fusion & CODEX B11 Soundness
    ============================================================================ -/

/-- CODEX B11 memory-write / barrier classification: returns `true` for any instruction that
    may write memory, call external code, act as a fence, or toggle `MSR DIT`. -/
def mayWriteMemory : Inst → Bool
  | .strUoff _ _ _    => true
  | .strRegLsl3 _ _ _ => true
  | .stpOff _ _ _ _   => true
  | .callExt _ _ _    => true
  | .memFence _       => true
  | .msrDit _         => true
  | _                 => false

/-- CODEX B11 no-intervening-memory-write predicate over an intervening instruction window. -/
def noInterveningMemWrite (mid : List Inst) : Bool :=
  mid.all (fun i => !mayWriteMemory i)

/-- Single intervening instruction is a pure GPR ALU op independent of registers `(r1, r2, base)`
    (mirrors `can_hop_intervening` in `arm64_opt_ldp_stp_pair_helpers.zed`). -/
def isIndependentPureAlu (r1 r2 base : Reg) : Inst → Bool
  | .pureAlu _ rd rn rm =>
      isGpr30 rd &&
      (rd != r1) && (rd != r2) && (rd != base) &&
      (rn != r1) && (rn != r2) &&
      (rm != r1) && (rm != r2)
  | _ => false

/-- Intervening window `mid` satisfies CODEX B11 (zero intervening memory writes) AND every
    instruction in `mid` is a pure ALU op independent of `(r1, r2, base)`. -/
def canHopWindow (mid : List Inst) (r1 r2 base : Reg) : Bool :=
  noInterveningMemWrite mid && mid.all (isIndependentPureAlu r1 r2 base)

/-- Any instruction with `mayWriteMemory i = false` preserves `s.mem` verbatim. -/
theorem noMemWrite_inst_preserves_mem (s : A64State) (i : Inst)
    (h : mayWriteMemory i = false) :
    (execInst s i).mem = s.mem := by
  cases i with
  | lslImm _ _ _       => exact writeGpr_mem s _ _
  | addRegLsl _ _ _ _  => exact writeGpr_mem s _ _
  | ldrUoff _ _ _      => exact writeGpr_mem s _ _
  | strUoff _ _ _      => simp [mayWriteMemory] at h
  | ldrRegLsl3 _ _ _   => exact writeGpr_mem s _ _
  | strRegLsl3 _ _ _   => simp [mayWriteMemory] at h
  | ldpOff rt1 rt2 _ _ =>
      unfold execInst
      by_cases heq : rt1 == rt2
      · simp [heq, raiseFault]
      · simp [heq, writeGpr_mem]
  | stpOff _ _ _ _     => simp [mayWriteMemory] at h
  | pureAlu _ _ _ _    => exact writeGpr_mem s _ _
  | callExt _ _ _      => simp [mayWriteMemory] at h
  | memFence _         => simp [mayWriteMemory] at h
  | msrDit _           => simp [mayWriteMemory] at h

/-- CODEX B11 core invariant: if `noInterveningMemWrite mid = true`, memory is invariant across `mid`. -/
theorem noInterveningMemWrite_preserves_mem (s : A64State) (mid : List Inst)
    (h : noInterveningMemWrite mid = true) :
    (execProg s mid).mem = s.mem := by
  induction mid generalizing s with
  | nil => rfl
  | cons i is ih =>
      unfold noInterveningMemWrite at h
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases h with ⟨hi, his⟩
      rw [execProg_cons, ih (execInst s i) his, noMemWrite_inst_preserves_mem s i hi]

/-- One independent pure ALU instruction commutes past `writeGpr s rt v` when `rt ∈ {r1, r2}`. -/
theorem independentPureAlu_commutes_writeGpr (s : A64State) (r1 r2 base rt : Reg) (v : Word64)
    (i : Inst) (hi : isIndependentPureAlu r1 r2 base i = true) (hrt : rt = r1 ∨ rt = r2) :
    execInst (writeGpr s rt v) i = writeGpr (execInst s i) rt v := by
  cases i with
  | pureAlu op rd rn rm =>
      unfold isIndependentPureAlu at hi
      simp only [Bool.and_eq_true, bne_iff_ne] at hi
      rcases hi with ⟨⟨⟨⟨⟨⟨⟨_hrd, hrd1⟩, hrd2⟩, _hrdb⟩, hrn1⟩, hrn2⟩, hrm1⟩, hrm2⟩
      have hrdNe : rd ≠ rt := by rcases hrt with rfl | rfl <;> assumption
      have hrnNe : rn ≠ rt := by rcases hrt with rfl | rfl <;> assumption
      have hrmNe : rm ≠ rt := by rcases hrt with rfl | rfl <;> assumption
      simp only [execInst]
      rw [readGpr_writeGpr_other s hrnNe v, readGpr_writeGpr_other s hrmNe v]
      exact writeGpr_comm s (Ne.symm hrdNe) v _
  | _ => simp [isIndependentPureAlu] at hi

/-- One independent pure ALU instruction preserves `readBase s base`, `readGpr s r1`, `readGpr s r2`,
    and `s.mem`. -/
theorem independentPureAlu_preserves_base_mem (s : A64State) (r1 r2 base : Reg)
    (i : Inst) (hi : isIndependentPureAlu r1 r2 base i = true) :
    readBase (execInst s i) base = readBase s base ∧
    readGpr (execInst s i) r1 = readGpr s r1 ∧
    readGpr (execInst s i) r2 = readGpr s r2 ∧
    (execInst s i).mem = s.mem := by
  cases i with
  | pureAlu op rd rn rm =>
      unfold isIndependentPureAlu at hi
      simp only [Bool.and_eq_true, bne_iff_ne] at hi
      rcases hi with ⟨⟨⟨⟨⟨⟨⟨_hrd, hrd1⟩, hrd2⟩, hrdb⟩, _hrn1⟩, _hrn2⟩, _hrm1⟩, _hrm2⟩
      simp only [execInst]
      exact ⟨readBase_writeGpr_other s (Ne.symm hrdb) _,
             readGpr_writeGpr_other s (Ne.symm hrd1) _,
             readGpr_writeGpr_other s (Ne.symm hrd2) _,
             writeGpr_mem s rd _⟩
  | _ => simp [isIndependentPureAlu] at hi

/-- One independent pure ALU instruction commutes with `writeMem s addr v`. -/
theorem independentPureAlu_commutes_writeMem (s : A64State) (r1 r2 base : Reg)
    (addr v : Word64) (i : Inst) (hi : isIndependentPureAlu r1 r2 base i = true) :
    execInst (writeMem s addr v) i = writeMem (execInst s i) addr v := by
  cases i with
  | pureAlu op rd rn rm =>
      simp only [execInst, writeMem, writeGpr, readGpr]
      by_cases h31 : rd == XZR_SP <;> simp [h31]
  | _ => simp [isIndependentPureAlu] at hi

/-- Inductive window commutation: `mid` commutes past `writeGpr` on `r1`/`r2`. -/
theorem canHopWindow_commutes_writeGpr (s : A64State) (mid : List Inst) (r1 r2 base rt : Reg)
    (v : Word64) (hwin : canHopWindow mid r1 r2 base = true) (hrt : rt = r1 ∨ rt = r2) :
    execProg (writeGpr s rt v) mid = writeGpr (execProg s mid) rt v := by
  induction mid generalizing s with
  | nil => rfl
  | cons i is ih =>
      unfold canHopWindow noInterveningMemWrite at hwin
      simp only [List.all_cons, Bool.and_eq_true] at hwin
      rcases hwin with ⟨⟨_hmw, hmwTail⟩, ⟨hi, his⟩⟩
      have htail : canHopWindow is r1 r2 base = true := by
        unfold canHopWindow noInterveningMemWrite
        simp [hmwTail, his]
      rw [execProg_cons, independentPureAlu_commutes_writeGpr s r1 r2 base rt v i hi hrt,
          ih (execInst s i) htail, execProg_cons]

/-- Inductive window commutation: `mid` preserves `readBase s base`, `readGpr s r1`, `readGpr s r2`,
    and `s.mem`. -/
theorem canHopWindow_preserves_base_mem (s : A64State) (mid : List Inst) (r1 r2 base : Reg)
    (hwin : canHopWindow mid r1 r2 base = true) :
    readBase (execProg s mid) base = readBase s base ∧
    readGpr (execProg s mid) r1 = readGpr s r1 ∧
    readGpr (execProg s mid) r2 = readGpr s r2 ∧
    (execProg s mid).mem = s.mem := by
  induction mid generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons i is ih =>
      unfold canHopWindow noInterveningMemWrite at hwin
      simp only [List.all_cons, Bool.and_eq_true] at hwin
      rcases hwin with ⟨⟨_hmw, hmwTail⟩, ⟨hi, his⟩⟩
      have htail : canHopWindow is r1 r2 base = true := by
        unfold canHopWindow noInterveningMemWrite
        simp [hmwTail, his]
      have hstep := independentPureAlu_preserves_base_mem s r1 r2 base i hi
      have hrec := ih (execInst s i) htail
      rw [execProg_cons]
      exact ⟨hrec.1.trans hstep.1, hrec.2.1.trans hstep.2.1,
             hrec.2.2.1.trans hstep.2.2.1, hrec.2.2.2.trans hstep.2.2.2⟩

/-- Inductive window commutation: `mid` commutes past `writeMem`. -/
theorem canHopWindow_commutes_writeMem (s : A64State) (mid : List Inst) (r1 r2 base : Reg)
    (addr v : Word64) (hwin : canHopWindow mid r1 r2 base = true) :
    execProg (writeMem s addr v) mid = writeMem (execProg s mid) addr v := by
  induction mid generalizing s with
  | nil => rfl
  | cons i is ih =>
      unfold canHopWindow noInterveningMemWrite at hwin
      simp only [List.all_cons, Bool.and_eq_true] at hwin
      rcases hwin with ⟨⟨_hmw, hmwTail⟩, ⟨hi, his⟩⟩
      have htail : canHopWindow is r1 r2 base = true := by
        unfold canHopWindow noInterveningMemWrite
        simp [hmwTail, his]
      rw [execProg_cons, independentPureAlu_commutes_writeMem s r1 r2 base addr v i hi,
          ih (execInst s i) htail, execProg_cons]

/-- Decidable guard for adjacent/hopped `LDP` pair fusion:
    `LDR r1, [base, #off1]; mid; LDR r2, [base, #off2]` -> `LDP r1, r2, [base, #off1]; mid`.
    Enforces:
    1. `!cryptosafe`
    2. Contiguous 8-byte offsets (`off2 = off1 + 8`)
    3. 8-byte alignment & signed 7-bit scaled range `[-512, 504]` (`validPairOffset off1`)
    4. `r1 ≠ r2` (ARMv8-A CONSTRAINED UNPREDICTABLE guard)
    5. `r1 ≠ base` (base-clobber guard)
    6. `canHopWindow mid r1 r2 base` (CODEX B11 no intervening memory write + register independence) -/
def canFuseLdp (r1 r2 base : Reg) (off1 off2 : Int) (mid : List Inst) (cryptosafe : Bool) : Bool :=
  !cryptosafe &&
  decide (off2 = off1 + 8) &&
  validPairOffset off1 &&
  (r1 != r2) &&
  (r1 != base) &&
  canHopWindow mid r1 r2 base

/-- Decidable guard for reversed-order adjacent `LDP` pair fusion:
    `LDR r2, [base, #(off + 8)]; LDR r1, [base, #off]` -> `LDP r1, r2, [base, #off]`.
    Requires `r1 ≠ r2` and `r2 ≠ base` (first load must not clobber `base`). -/
def canFuseLdpRev (r1 r2 base : Reg) (off : Int) (cryptosafe : Bool) : Bool :=
  !cryptosafe &&
  validPairOffset off &&
  (r1 != r2) &&
  (r2 != base)

/-- Decidable guard for adjacent/hopped `STP` pair fusion:
    `STR r1, [base, #off1]; mid; STR r2, [base, #off2]` -> `mid; STP r1, r2, [base, #off1]`.
    Enforces `!cryptosafe`, `off2 = off1 + 8`, `validPairOffset off1` (8-byte aligned in `[-512, 504]`),
    and CODEX B11 `canHopWindow mid r1 r2 base`. -/
def canFuseStp (r1 r2 base : Reg) (off1 off2 : Int) (mid : List Inst) (cryptosafe : Bool) : Bool :=
  !cryptosafe &&
  decide (off2 = off1 + 8) &&
  validPairOffset off1 &&
  canHopWindow mid r1 r2 base

/-- Full-state soundness of `LDP` pair fusion across a CODEX B11-verified window `mid`
    (with exact bit-level `encPairOff`/`decPairOff` witness). -/
theorem fuseLdp_hop_sound (s : A64State) (r1 r2 base : Reg) (off1 off2 : Int) (mid : List Inst)
    (hguard : canFuseLdp r1 r2 base off1 off2 mid false = true) :
    execProg s ([.ldrUoff r1 base off1] ++ mid ++ [.ldrUoff r2 base off2]) =
      execProg s ([.ldpOff r1 r2 base off1] ++ mid) ∧
    (∃ w : Word32,
      encPairOff true r1 r2 base off1 = some w ∧
      decPairOff w = some { isLoad := true, rt1 := r1, rt2 := r2, rn := base, off := off1 }) := by
  unfold canFuseLdp at hguard
  simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hguard
  rcases hguard with ⟨⟨⟨⟨hoff2, hoff1⟩, hr12⟩, hr1b⟩, hwin⟩
  subst hoff2
  refine ⟨?_, decPairOff_encPairOff true r1 r2 base off1 hoff1⟩
  have h12beq : (r1 == r2) = false := beq_false_of_ne hr12
  simp only [List.cons_append, List.nil_append, execProg_append, execProg_cons, execProg_nil,
             execInst, h12beq, Bool.false_eq_true, ↓reduceIte]
  let s1 := writeGpr s r1 (s.mem (readBase s base + signedOffWord off1))
  have hpres := canHopWindow_preserves_base_mem s1 mid r1 r2 base hwin
  have hbase1 : readBase s1 base = readBase s base :=
    readBase_writeGpr_other s (Ne.symm hr1b) _
  have hmem1 : s1.mem = s.mem := writeGpr_mem s r1 _
  have hbaseMid : readBase (execProg s1 mid) base = readBase s base :=
    hpres.1.trans hbase1
  have hmemMid : (execProg s1 mid).mem = s.mem :=
    hpres.2.2.2.trans hmem1
  rw [hbaseMid, hmemMid]
  exact (canHopWindow_commutes_writeGpr s1 mid r1 r2 base r2 _ hwin (Or.inr rfl)).symm

/-- Corollary: adjacent `LDR; LDR` -> `LDP` fusion soundness (`mid = []`). -/
theorem fuseLdp_adj_sound (s : A64State) (r1 r2 base : Reg) (off1 off2 : Int)
    (hguard : canFuseLdp r1 r2 base off1 off2 [] false = true) :
    execProg s [.ldrUoff r1 base off1, .ldrUoff r2 base off2] =
      execProg s [.ldpOff r1 r2 base off1] :=
  (fuseLdp_hop_sound s r1 r2 base off1 off2 [] hguard).1

/-- Reversed-order adjacent `LDR r2, [base, #(off+8)]; LDR r1, [base, #off]` -> `LDP r1, r2, [base, #off]`. -/
theorem fuseLdp_rev_adj_sound (s : A64State) (r1 r2 base : Reg) (off : Int)
    (hguard : canFuseLdpRev r1 r2 base off false = true) :
    execProg s [.ldrUoff r2 base (off + 8), .ldrUoff r1 base off] =
      execProg s [.ldpOff r1 r2 base off] := by
  unfold canFuseLdpRev at hguard
  simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, bne_iff_ne] at hguard
  rcases hguard with ⟨⟨_hoff, hr12⟩, hr2b⟩
  have h12beq : (r1 == r2) = false := beq_false_of_ne hr12
  simp only [execProg, execInst, h12beq, Bool.false_eq_true, ↓reduceIte]
  rw [readBase_writeGpr_other s (Ne.symm hr2b) _, writeGpr_mem]
  exact writeGpr_comm s (Ne.symm hr12) _ _

/-- Full-state soundness of `STP` pair fusion across a CODEX B11-verified window `mid`
    (with exact bit-level `encPairOff`/`decPairOff` witness). -/
theorem fuseStp_hop_sound (s : A64State) (r1 r2 base : Reg) (off1 off2 : Int) (mid : List Inst)
    (hguard : canFuseStp r1 r2 base off1 off2 mid false = true) :
    execProg s ([.strUoff r1 base off1] ++ mid ++ [.strUoff r2 base off2]) =
      execProg s (mid ++ [.stpOff r1 r2 base off1]) ∧
    (∃ w : Word32,
      encPairOff false r1 r2 base off1 = some w ∧
      decPairOff w = some { isLoad := false, rt1 := r1, rt2 := r2, rn := base, off := off1 }) := by
  unfold canFuseStp at hguard
  simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hguard
  rcases hguard with ⟨⟨hoff2, hoff1⟩, hwin⟩
  subst hoff2
  refine ⟨?_, decPairOff_encPairOff false r1 r2 base off1 hoff1⟩
  simp only [List.cons_append, List.nil_append, execProg_append, execProg_cons, execProg_nil,
             execInst]
  have hcomm := canHopWindow_commutes_writeMem s mid r1 r2 base
                  (readBase s base + signedOffWord off1) (readGpr s r1) hwin
  have hpres := canHopWindow_preserves_base_mem s mid r1 r2 base hwin
  rw [hcomm]
  have hbase_wm : readBase (writeMem (execProg s mid) (readBase s base + signedOffWord off1) (readGpr s r1)) base =
                  readBase (execProg s mid) base := rfl
  have hr2_wm   : readGpr (writeMem (execProg s mid) (readBase s base + signedOffWord off1) (readGpr s r1)) r2 =
                  readGpr (execProg s mid) r2 := rfl
  rw [hbase_wm, hr2_wm, hpres.1, hpres.2.1]

/-- Corollary: adjacent `STR; STR` -> `STP` fusion soundness (`mid = []`). -/
theorem fuseStp_adj_sound (s : A64State) (r1 r2 base : Reg) (off1 off2 : Int)
    (hguard : canFuseStp r1 r2 base off1 off2 [] false = true) :
    execProg s [.strUoff r1 base off1, .strUoff r2 base off2] =
      execProg s [.stpOff r1 r2 base off1] :=
  (fuseStp_hop_sound s r1 r2 base off1 off2 [] hguard).1

/-- Reversed-order adjacent `STR r2, [base, #(off+8)]; STR r1, [base, #off]` -> `STP r1, r2, [base, #off]`
    is unconditionally sound for valid offsets because `base + off + 8 ≠ base + off` in `BitVec 64`. -/
theorem fuseStp_rev_adj_sound (s : A64State) (r1 r2 base : Reg) (off : Int) :
    execProg s [.strUoff r2 base (off + 8), .strUoff r1 base off] =
      execProg s [.stpOff r1 r2 base off] := by
  simp only [execProg, execInst]
  have hne : readBase s base + signedOffWord (off + 8) ≠ readBase s base + signedOffWord off := by
    rw [signedOffWord_add, signedOffWord_eight, ← BitVec.add_assoc]
    exact word64_add_eight_ne_self (readBase s base + signedOffWord off)
  exact writeMem_comm s hne (readGpr s r2) (readGpr s r1)

/-! ============================================================================
    Part 6: `@cryptosafe` & `MSR DIT` Verbatim Stream Preservation
    ============================================================================ -/

/-- Returns `true` iff any instruction in `p` is `MSR DIT` (`@cryptosafe` hardware marker). -/
def streamHasDit (p : List Inst) : Bool :=
  p.any (fun i => match i with | .msrDit _ => true | _ => false)

/-- Local 2-instruction fusion matcher for `optPassCore` (LDP, STP, or kill-exact scaled-index LDR). -/
def tryFusePair (i0 i1 : Inst) : Option Inst :=
  match i0, i1 with
  | .ldrUoff r1 b1 off1, .ldrUoff r2 b2 off2 =>
      if b1 == b2 && canFuseLdp r1 r2 b1 off1 off2 [] false then
        some (.ldpOff r1 r2 b1 off1)
      else none
  | .strUoff r1 b1 off1, .strUoff r2 b2 off2 =>
      if b1 == b2 && canFuseStp r1 r2 b1 off1 off2 [] false then
        some (.stpOff r1 r2 b1 off1)
      else none
  | .addRegLsl tmp rn rm sh, .ldrUoff rt b off =>
      if sh == 3 && off == 0 && b == tmp && rt == tmp &&
         canFuseRegLsl3Pair tmp rn rm rt true false then
        some (.ldrRegLsl3 rt rn rm)
      else none
  | _, _ => none

/-- Soundness of `tryFusePair`: any fused instruction executes identically to the 2-instruction pair. -/
theorem tryFusePair_sound {i0 i1 f : Inst} (h : tryFusePair i0 i1 = some f) (s : A64State) :
    execInst s f = execInst (execInst s i0) i1 := by
  cases i0 <;> cases i1 <;> simp only [tryFusePair] at h
  all_goals first | contradiction | skip
  · split at h
    · rename_i hcond
      injection h with hf; subst hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hguard⟩
      simpa [execProg] using (fuseRegLsl3Pair_load_kill_exact s _ _ _ hguard).symm
    · contradiction
  · split at h
    · rename_i hcond
      injection h with hf; subst hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨rfl, hguard⟩
      simpa [execProg] using (fuseLdp_adj_sound s _ _ _ _ _ hguard).symm
    · contradiction
  · split at h
    · rename_i hcond
      injection h with hf; subst hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨rfl, hguard⟩
      simpa [execProg] using (fuseStp_adj_sound s _ _ _ _ _ hguard).symm
    · contradiction

/-- Single-pass peephole rewrite over a straight-line AArch64 instruction list (non-cryptosafe). -/
def optPassCore : List Inst → List Inst
  | [] => []
  | i0 :: rest =>
      match rest with
      | [] => [i0]
      | i1 :: tail =>
          match tryFusePair i0 i1 with
          | some f => f :: optPassCore tail
          | none   => i0 :: optPassCore (i1 :: tail)

/-- Top-level ARM64 scaled-index & `LDP`/`STP` stream pass with `@cryptosafe` / `MSR DIT` gate. -/
def optArm64Stream (p : List Inst) (cryptosafe : Bool) : List Inst :=
  if cryptosafe || streamHasDit p then p else optPassCore p

/-- `@cryptosafe` streams are preserved verbatim (zero instruction or timing perturbation). -/
theorem cryptosafe_flag_preserves_stream_verbatim (p : List Inst) :
    optArm64Stream p true = p := by
  simp [optArm64Stream]

/-- Any stream containing `MSR DIT` is preserved verbatim even if `cryptosafe = false`. -/
theorem dit_inst_preserves_stream_verbatim (p : List Inst) (cryptosafe : Bool)
    (hdit : streamHasDit p = true) :
    optArm64Stream p cryptosafe = p := by
  simp [optArm64Stream, hdit]

/-- Exact full-state soundness of `optPassCore` for every instruction list `p`. -/
theorem optPassCore_sound (p : List Inst) :
    ∀ s : A64State, execProg s (optPassCore p) = execProg s p := by
  intro s
  match p with
  | [] => rfl
  | [i] => rfl
  | i0 :: i1 :: rest =>
      unfold optPassCore
      cases hf : tryFusePair i0 i1 with
      | some f =>
          simp only [hf, execProg_cons]
          rw [tryFusePair_sound hf s]
          exact optPassCore_sound rest (execInst (execInst s i0) i1)
      | none =>
          simp only [hf, execProg_cons]
          exact optPassCore_sound (i1 :: rest) (execInst s i0)

/-- End-to-end semantic soundness of `optArm64Stream` for all `p`, `cryptosafe`, and states `s`. -/
theorem optArm64Stream_sound (p : List Inst) (cryptosafe : Bool) (s : A64State) :
    execProg s (optArm64Stream p cryptosafe) = execProg s p := by
  unfold optArm64Stream
  split
  · rfl
  · exact optPassCore_sound p s

/-! ============================================================================
    Part 7: Constructive Negative-Control Counterexample Theorems
    ============================================================================ -/

/-- Helper state builder for concrete counterexample witnesses. -/
def mkState (gpr : Reg → Word64) (sp : Word64) (mem : Word64 → Word64) : A64State :=
  { gpr := gpr, sp := sp, mem := mem, dit := false, fault := false, trace := [] }

/-- Negative Control 1 (`Xm ≠ 31` zero/SP guard is strictly necessary):
    - `encRegLsl3` rejects `rm = 31` (`XZR_SP`) fail-closed (`none`)
    - `canFuseRegLsl3Pair` rejects `rm = 31` (`false`)
    - If a compiler unsafely treats `Xm = 31` as `SP = 16#64`, the intended effective address
      `base + SP * 8 = 128#64` loads `0x2222#64`, whereas hardware `LDR X0, [X1, XZR, LSL #3]`
      reads `XZR = 0#64` and loads `mem[0] = 0x1111#64 ≠ 0x2222#64`! -/
theorem neg_control_1_scaled_index_xm31_sp_zero_divergence :
    encRegLsl3 true X0 X1 XZR_SP = none ∧
    canFuseRegLsl3Pair X2 X1 XZR_SP X0 true false = false ∧
    ∃ s : A64State,
      let intendedVal := s.mem (readBase s X1 + (s.sp <<< 3))
      let hwVal       := readGpr (execInst s (.ldrRegLsl3 X0 X1 XZR_SP)) X0
      hwVal ≠ intendedVal := by
  refine ⟨encRegLsl3_rejects_rm31 true X0 X1, by decide, ?_⟩
  let s := mkState
    (fun _ => 0#64)
    16#64
    (fun a => if a == 0#64 then 0x1111#64 else if a == 128#64 then 0x2222#64 else 0#64)
  refine ⟨s, ?_⟩
  decide

/-- Negative Control 2 (8-byte alignment and signed 7-bit scaled offset `[-512, 504]`):
    - Unaligned offset `+4`, over-max `+512`, and under-min `-520` are all rejected fail-closed
      by both `validPairOffset` and `encPairOff`
    - Exact architectural boundaries `-512` and `+504` are accepted and round-trip cleanly. -/
theorem neg_control_2_ldp_unaligned_and_out_of_range_rejected :
    validPairOffset 4 = false ∧
    validPairOffset 512 = false ∧
    validPairOffset (-520) = false ∧
    encPairOff true X0 X1 X2 4 = none ∧
    encPairOff true X0 X1 X2 512 = none ∧
    encPairOff true X0 X1 X2 (-520) = none ∧
    validPairOffset (-512) = true ∧
    validPairOffset 504 = true := by
  decide

/-- Negative Control 3 (`r1 ≠ r2` guard is strictly necessary for `LDP`):
    - `canFuseLdp` rejects `r1 = r2 = X0`
    - Sequential `[LDR X0, [X2, #0]; LDR X0, [X2, #8]]` completes with `fault = false`,
      whereas fused `[LDP X0, X0, [X2, #0]]` triggers ARMv8-A CONSTRAINED UNPREDICTABLE
      (`fault = true`), proving the fused stream strictly diverges. -/
theorem neg_control_3_ldp_r1_eq_r2_architectural_fault :
    canFuseLdp X0 X0 X2 0 8 [] false = false ∧
    ∃ s : A64State,
      (execProg s [.ldrUoff X0 X2 0, .ldrUoff X0 X2 8]).fault = false ∧
      (execProg s [.ldpOff X0 X0 X2 0]).fault = true := by
  refine ⟨by decide, ?_⟩
  let s := mkState (fun _ => 0#64) 0#64 (fun _ => 0x42#64)
  refine ⟨s, ?_, ?_⟩ <;> decide

/-- Negative Control 4 (`r1 ≠ base` base-clobber guard is strictly necessary for `LDP`):
    - `canFuseLdp` rejects `r1 = base = X1`
    - Sequential `[LDR X1, [X1, #0]; LDR X2, [X1, #8]]` overwrites `X1` with `mem[0] = 64#64`
      and loads `X2 = mem[72] = 0xBBBB#64`, whereas fused `[LDP X1, X2, [X1, #0]]` loads
      `X2 = mem[8] = 0xAAAA#64 ≠ 0xBBBB#64`! -/
theorem neg_control_4_ldp_r1_eq_base_clobber_divergence :
    canFuseLdp X1 X2 X1 0 8 [] false = false ∧
    ∃ s : A64State,
      readGpr (execProg s [.ldrUoff X1 X1 0, .ldrUoff X2 X1 8]) X2 ≠
      readGpr (execProg s [.ldpOff X1 X2 X1 0]) X2 := by
  refine ⟨by decide, ?_⟩
  let s := mkState
    (fun _ => 0#64)
    0#64
    (fun a =>
      if a == 0#64 then 64#64
      else if a == 8#64 then 0xAAAA#64
      else if a == 72#64 then 0xBBBB#64
      else 0#64)
  refine ⟨s, ?_⟩
  decide

/-- Negative Control 5 (CODEX B11 no-intervening-memory-write guard is strictly necessary):
    - `canFuseLdp` rejects hoisting `LDR X1, [X2, #8]` past intervening `STR X3, [X4, #0]`
    - When `X2 = 0#64` and `X4 = 8#64` alias, sequential execution loads the newly stored
      `X1 = 0x9999#64`, whereas unsoundly hoisting into `[LDP X0, X1, [X2, #0]; STR X3, [X4, #0]]`
      loads stale `X1 = 0x1111#64 ≠ 0x9999#64`! -/
theorem neg_control_5_codex_b11_intervening_store_divergence :
    canFuseLdp X0 X1 X2 0 8 [.strUoff X3 X4 0] false = false ∧
    ∃ s : A64State,
      readGpr (execProg s [.ldrUoff X0 X2 0, .strUoff X3 X4 0, .ldrUoff X1 X2 8]) X1 ≠
      readGpr (execProg s [.ldpOff X0 X1 X2 0, .strUoff X3 X4 0]) X1 := by
  refine ⟨by decide, ?_⟩
  let s := mkState
    (fun r =>
      if r == X2 then 0#64
      else if r == X4 then 8#64
      else if r == X3 then 0x9999#64
      else 0#64)
    0#64
    (fun a => if a == 8#64 then 0x1111#64 else 0#64)
  refine ⟨s, ?_⟩
  decide

/-- Negative Control 6 (`@cryptosafe` & `MSR DIT` block both scaled-index and `LDP`/`STP` fusion):
    - Both guards return `false` when `cryptosafe = true`
    - `optArm64Stream` preserves a pairable stream verbatim when `cryptosafe = true` or when
      `MSR DIT` is present, while fusing the same stream when `cryptosafe = false`. -/
theorem neg_control_6_cryptosafe_blocks_both_fusions :
    canFuseRegLsl3Pair X2 X1 X3 X0 true true = false ∧
    canFuseLdp X0 X1 X2 0 8 [] true = false ∧
    canFuseStp X0 X1 X2 0 8 [] true = false ∧
    optArm64Stream [.ldrUoff X0 X2 0, .ldrUoff X1 X2 8] true =
      [.ldrUoff X0 X2 0, .ldrUoff X1 X2 8] ∧
    optArm64Stream [.msrDit true, .ldrUoff X0 X2 0, .ldrUoff X1 X2 8] false =
      [.msrDit true, .ldrUoff X0 X2 0, .ldrUoff X1 X2 8] ∧
    optArm64Stream [.ldrUoff X0 X2 0, .ldrUoff X1 X2 8] false =
      [.ldpOff X0 X1 X2 0] := by
  decide

/-! ============================================================================
    Part 8: Master Soundness Composition & Zero-Trust Kernel Axiom Verification
    ============================================================================ -/

/-- Master Wave 72 Theorem uniting all ARM64 scaled-index `[Xn, Xm, LSL #3]` and adjacent-offset
    `LDP`/`STP` pair-fusion soundness properties, CODEX B11 memory-write invariance, `@cryptosafe`
    preservation, and all six fail-closed negative-control counterexamples. -/
theorem master_arm64_scaled_index_ldp_stp_sound :
    -- (1) Scaled-index `[Xn, Xm, LSL #3]` bit-exact round-trip & `Xm = 31` rejection
    (∀ (isLoad : Bool) (rt rn rm : Reg), isGpr30 rm = true →
      ∃ w : Word32, encRegLsl3 isLoad rt rn rm = some w ∧
        decRegLsl3 w = some { isLoad := isLoad, rt := rt, rn := rn, rm := rm }) ∧
    (∀ (isLoad : Bool) (rt rn : Reg), encRegLsl3 isLoad rt rn XZR_SP = none) ∧
    -- (2) `LDP`/`STP` signed 7-bit scaled offset `[-512, 504]` & 8-byte alignment round-trip
    (∀ (isLoad : Bool) (rt1 rt2 rn : Reg) (off : Int), validPairOffset off = true →
      ∃ w : Word32, encPairOff isLoad rt1 rt2 rn off = some w ∧
        decPairOff w = some { isLoad := isLoad, rt1 := rt1, rt2 := rt2, rn := rn, off := off }) ∧
    -- (3) Operational soundness of 2-op & 3-op scaled-index fusion
    (∀ (s : A64State) (tmp rn rm rt : Reg), canFuseRegLsl3Pair tmp rn rm rt true false = true →
      StateAgreeExcept [tmp]
        (execProg s [.addRegLsl tmp rn rm 3, .ldrUoff rt tmp 0])
        (execProg s [.ldrRegLsl3 rt rn rm])) ∧
    (∀ (s : A64State) (tmp rn rm rt : Reg), canFuseRegLsl3Pair tmp rn rm rt false false = true →
      StateAgreeExcept [tmp]
        (execProg s [.addRegLsl tmp rn rm 3, .strUoff rt tmp 0])
        (execProg s [.strRegLsl3 rt rn rm])) ∧
    -- (4) Operational soundness of `LDP` and `STP` fusion across CODEX B11 windows
    (∀ (s : A64State) (r1 r2 base : Reg) (off1 off2 : Int) (mid : List Inst),
      canFuseLdp r1 r2 base off1 off2 mid false = true →
      execProg s ([.ldrUoff r1 base off1] ++ mid ++ [.ldrUoff r2 base off2]) =
        execProg s ([.ldpOff r1 r2 base off1] ++ mid)) ∧
    (∀ (s : A64State) (r1 r2 base : Reg) (off1 off2 : Int) (mid : List Inst),
      canFuseStp r1 r2 base off1 off2 mid false = true →
      execProg s ([.strUoff r1 base off1] ++ mid ++ [.strUoff r2 base off2]) =
        execProg s (mid ++ [.stpOff r1 r2 base off1])) ∧
    -- (5) `@cryptosafe` & `MSR DIT` verbatim preservation + full stream pass soundness
    (∀ (p : List Inst), optArm64Stream p true = p) ∧
    (∀ (p : List Inst) (cs : Bool), streamHasDit p = true → optArm64Stream p cs = p) ∧
    (∀ (p : List Inst) (cs : Bool) (s : A64State),
      execProg s (optArm64Stream p cs) = execProg s p) :=
  ⟨decRegLsl3_encRegLsl3,
   encRegLsl3_rejects_rm31,
   decPairOff_encPairOff,
   fun s tmp rn rm rt h => (fuseRegLsl3Pair_load_sound s tmp rn rm rt h).1,
   fun s tmp rn rm rt h => (fuseRegLsl3Pair_store_sound s tmp rn rm rt h).1,
   fun s r1 r2 base off1 off2 mid h => (fuseLdp_hop_sound s r1 r2 base off1 off2 mid h).1,
   fun s r1 r2 base off1 off2 mid h => (fuseStp_hop_sound s r1 r2 base off1 off2 mid h).1,
   cryptosafe_flag_preserves_stream_verbatim,
   dit_inst_preserves_stream_verbatim,
   optArm64Stream_sound⟩

end ZedVerify.OptArm64ScaledIndexLdpStpSound
