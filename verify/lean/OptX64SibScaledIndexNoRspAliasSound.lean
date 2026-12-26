/-
  Wave 71 — Formal Zero-Trust Lean 4.36.0 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/OptX64SibScaledIndexNoRspAliasSound.lean

  x86-64 SIB `[base + idx*8 + disp]` Address Fusion & ModRM/SIB Encoding Soundness:
  Formalizes and machine-proves that x86-64 SIB scaled-index address fusion
  (`[base + idx*8 + disp]`) preserves the exact 64-bit architectural effective address
  when `idx != 4 (rsp)` and respects the architectural `r12` (`low3 = 4`) and `r13`/`rbp`
  (`low3 = 5`) ModRM/SIB encoding rules, matching `zed/backend/x64_full/encode.zed`,
  `zed/backend/x64_full/decode_mem.zed`, and `zed/backend/abi/inst_x64.zed`:

    Part 1 — Architectural x86-64 GPRs, 64-Bit Words, and Signed 8/32-Bit Displacements
      - 16 GPRs (`Fin 16`), low-3-bit / REX-extension projections, `r12`/`r13`/`rsp`/`rbp`
        bit-level identities, signed `disp8`/`disp32` little-endian round-trips, and
        64-bit shift-by-3 (`<<< 3`) = multiply-by-8 (`* 8#64`) algebra

    Part 2 — Bit-Exact x86-64 REX + ModRM + SIB + Displacement Encoders
      - Canonical SIB encoder `encodeSibMemBytes` (`disp0`/`disp8`/`disp32`, fail-closed on
        `idx = rsp` or `¬ fitsI32 disp`, forcing `mod = 1, disp8 = 0` when `base3 = 5` and `disp = 0`)
      - Canonical base-only encoder `encodeBaseOnlyMemBytes` (forcing SIB `0x24` when `base3 = 4`
        for `rsp`/`r12` and `mod = 1, disp8 = 0` when `base3 = 5` for `rbp`/`r13`)

    Part 3 — Faithful x86-64 Hardware Decoder & Effective-Address Evaluator
      - Models Intel/AMD64 ModRM/SIB hardware semantics including the three hardware exceptions:
        (1) `REX.X = 0 ∧ SIB.index = 4` decodes as no-index (`none`), NOT `rsp`
        (2) `ModRM.mod = 0 ∧ SIB.base = 5` decodes as base-less `[idx*scale + disp32]`, NOT `rbp`/`r13`
        (3) `ModRM.rm = 4` (for `mod ≠ 3`) always consumes a SIB byte (`rsp`/`r12`)

    Part 4 — Positive Soundness Theorems
      - General REX/ModRM/SIB encode -> hardware-decode round-trip for all valid `(reg, base, idx, scale, disp)`
      - Exact 64-bit effective-address preservation for `[base + idx*8 + disp]` when `idx ≠ rsp`
      - `r12` as SIB index (`REX.X = 1, idx3 = 4`) does NOT alias `rsp` (no-index)
      - `r12` as both base and index (`[r12 + r12*8 + disp]`) is sound
      - `r13` and `rbp` with `disp = 0` force `mod = 1, disp8 = 0x00` and preserve exact EA
      - `r12` base-only `[r12 + disp]` emits SIB `0x24` and preserves exact EA
      - `r13` base-only `[r13 + 0]` forces `mod = 1, disp8 = 0x00` (never RIP-relative)
      - End-to-end operational address fusion (`mov/shl 3/add/load` -> encoded `load_sib`, and
        `lea_sib + load_mem` displacement combining -> encoded `load_sib`) preserves exact
        64-bit effective address, destination register, all live registers, and memory

    Part 5 — Fail-Closed Negative-Control Counterexample Theorems
      - CE1: `idx = rsp (4)` rejected fail-closed; bypassing the guard causes hardware to drop
        the index register and diverge from `rf base + rf rsp * 8 + disp`
      - CE2: Violating `r13` `mod = 0` rule drops `r13` base register and diverges
      - CE3: Violating `rbp` `mod = 0` rule drops `rbp` base register and diverges
      - CE4: Omitting SIB `0x24` for base-only `[r12 + disp]` causes hardware misdecode (`none`)
      - CE5: Out-of-range `disp32` (`2^31` and `-2^31 - 1`) rejected fail-closed
      - CE6: Violating `tmp ≠ base` in address fusion clobbers `base` and diverges

    Part 6 — Zero-Trust Kernel Axiom Verification (`#guard_msgs in #print axioms`)

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/OptX64SibScaledIndexNoRspAliasSound.lean
-/

namespace ZedVerify.OptX64SibScaledIndexNoRspAliasSound

/-! ============================================================================
    Part 1: Architectural x86-64 GPRs, 64-Bit Words & Signed Displacements
    ============================================================================ -/

/-- 64-bit architectural x86-64 machine word. -/
abbrev Word64 := BitVec 64

/-- Architectural x86-64 general-purpose register index (`0..15`). -/
abbrev Reg := Fin 16

/-- SIB scale shift exponent (`0 -> *1`, `1 -> *2`, `2 -> *4`, `3 -> *8`). -/
abbrev Scale := Fin 4

def RAX : Reg := ⟨0, by decide⟩
def RCX : Reg := ⟨1, by decide⟩
def RDX : Reg := ⟨2, by decide⟩
def RBX : Reg := ⟨3, by decide⟩
def RSP : Reg := ⟨4, by decide⟩
def RBP : Reg := ⟨5, by decide⟩
def RSI : Reg := ⟨6, by decide⟩
def RDI : Reg := ⟨7, by decide⟩
def R8  : Reg := ⟨8, by decide⟩
def R9  : Reg := ⟨9, by decide⟩
def R10 : Reg := ⟨10, by decide⟩
def R11 : Reg := ⟨11, by decide⟩
def R12 : Reg := ⟨12, by decide⟩
def R13 : Reg := ⟨13, by decide⟩
def R14 : Reg := ⟨14, by decide⟩
def R15 : Reg := ⟨15, by decide⟩

/-- Low 3 bits of an architectural GPR index (`0..7`). -/
def regLow3 (r : Reg) : Nat := r.val % 8

/-- High REX extension bit of an architectural GPR index (`0` for `rax..rdi`, `1` for `r8..r15`). -/
def regRexBit (r : Reg) : Nat := r.val / 8

/-- Reconstruct a 4-bit GPR number from its REX extension bit and low 3 bits. -/
def combineRegBits (hi low : Nat) : Nat := hi * 8 + low

theorem regLow3_lt8 (r : Reg) : regLow3 r < 8 := by
  unfold regLow3; omega

theorem regRexBit_lt2 (r : Reg) : regRexBit r < 2 := by
  unfold regRexBit; have := r.isLt; omega

theorem combineRegBits_lt16 {hi low : Nat} (hHi : hi < 2) (hLo : low < 8) :
    combineRegBits hi low < 16 := by
  unfold combineRegBits; omega

theorem combineRegBits_id (r : Reg) : combineRegBits (regRexBit r) (regLow3 r) = r.val := by
  unfold combineRegBits regRexBit regLow3; omega

theorem reg_bits_r12 : regLow3 R12 = 4 ∧ regRexBit R12 = 1 ∧ R12 ≠ RSP := by
  decide

theorem reg_bits_r13 : regLow3 R13 = 5 ∧ regRexBit R13 = 1 ∧ R13 ≠ RBP := by
  decide

theorem reg_bits_rsp : regLow3 RSP = 4 ∧ regRexBit RSP = 0 := by
  decide

theorem reg_bits_rbp : regLow3 RBP = 5 ∧ regRexBit RBP = 0 := by
  decide

/-- A GPR aliases the SIB "no-index" encoding (`REX.X = 0, SIB.index = 4`) iff it is `RSP`. -/
theorem is_rsp_iff_rex0_low4 (r : Reg) :
    r = RSP ↔ (regRexBit r = 0 ∧ regLow3 r = 4) := by
  constructor
  · intro h; subst h; decide
  · rintro ⟨hHi, hLo⟩
    apply Fin.ext
    have hid := combineRegBits_id r
    unfold combineRegBits at hid
    change r.val = 4
    omega

/-- `r12` has `low3 = 4` like `rsp`, yet `REX.X = 1`, so its combined index is `12 ≠ 4`. -/
theorem r12_never_aliases_rsp_index :
    combineRegBits (regRexBit R12) (regLow3 R12) = 12 ∧
    combineRegBits (regRexBit R12) (regLow3 R12) ≠ 4 := by
  decide

/-- Signed 8-bit and 32-bit two's-complement bounds. -/
def I8_MIN  : Int := -128
def I8_MAX  : Int :=  127
def I32_MIN : Int := -2147483648
def I32_MAX : Int :=  2147483647

def fitsI8 (d : Int) : Prop := I8_MIN ≤ d ∧ d ≤ I8_MAX
def fitsI32 (d : Int) : Prop := I32_MIN ≤ d ∧ d ≤ I32_MAX

instance instDecidableFitsI8 (d : Int) : Decidable (fitsI8 d) :=
  inferInstanceAs (Decidable (I8_MIN ≤ d ∧ d ≤ I8_MAX))

instance instDecidableFitsI32 (d : Int) : Decidable (fitsI32 d) :=
  inferInstanceAs (Decidable (I32_MIN ≤ d ∧ d ≤ I32_MAX))

theorem fitsI8_implies_fitsI32 {d : Int} (h : fitsI8 d) : fitsI32 d := by
  unfold fitsI8 fitsI32 I8_MIN I8_MAX I32_MIN I32_MAX at *; omega

/-- Encode a signed 8-bit displacement as an unsigned byte (`0..255`). -/
def encodeDisp8 (d : Int) : Nat := Int.toNat (d % 256)

/-- Sign-extend an unsigned byte (`0..255`) to a signed 8-bit displacement (`-128..127`). -/
def decodeDisp8 (b : Nat) : Int :=
  if b < 128 then (b : Int) else (b : Int) - 256

theorem encodeDisp8_lt256 (d : Int) : encodeDisp8 d < 256 := by
  unfold encodeDisp8
  have h0 : 0 ≤ d % 256 := Int.emod_nonneg d (by omega)
  have h1 : d % 256 < 256 := Int.emod_lt_of_pos d (by omega)
  omega

theorem decodeDisp8_encodeDisp8 {d : Int} (h : fitsI8 d) :
    decodeDisp8 (encodeDisp8 d) = d := by
  unfold decodeDisp8 encodeDisp8 fitsI8 I8_MIN I8_MAX at *
  have h0 : 0 ≤ d % 256 := Int.emod_nonneg d (by omega)
  have h1 : d % 256 < 256 := Int.emod_lt_of_pos d (by omega)
  by_cases hneg : d < 0
  · have hm : d % 256 = d + 256 := by
      have hq : d / 256 = -1 := by omega
      have := Int.emod_add_mul_ediv d 256
      omega
    have hge : ¬ Int.toNat (d % 256) < 128 := by omega
    simp only [hge, ↓reduceIte]; omega
  · have hm : d % 256 = d := Int.emod_eq_of_lt (by omega) (by omega)
    have hlt : Int.toNat (d % 256) < 128 := by omega
    simp only [hlt, ↓reduceIte]; omega

/-- Encode a signed 32-bit displacement into 4 little-endian bytes. -/
def encodeDisp32LE (d : Int) : List Nat :=
  let u : Nat := Int.toNat (d % 4294967296)
  [u % 256, (u / 256) % 256, (u / 65536) % 256, (u / 16777216) % 256]

/-- Decode 4 little-endian bytes into a signed 32-bit displacement. -/
def decodeDisp32LE (b0 b1 b2 b3 : Nat) : Int :=
  let u : Nat := b0 + b1 * 256 + b2 * 65536 + b3 * 16777216
  if u < 2147483648 then (u : Int) else (u : Int) - 4294967296

theorem decodeDisp32LE_encodeDisp32LE {d : Int} (h : fitsI32 d) :
    match encodeDisp32LE d with
    | [b0, b1, b2, b3] =>
        b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
        decodeDisp32LE b0 b1 b2 b3 = d
    | _ => False := by
  unfold encodeDisp32LE decodeDisp32LE fitsI32 I32_MIN I32_MAX at *
  dsimp only
  have h0 : 0 ≤ d % 4294967296 := Int.emod_nonneg d (by omega)
  have h1 : d % 4294967296 < 4294967296 := Int.emod_lt_of_pos d (by omega)
  have hu_lt : Int.toNat (d % 4294967296) < 4294967296 := by omega
  have hrecon :
      Int.toNat (d % 4294967296) % 256 +
      Int.toNat (d % 4294967296) / 256 % 256 * 256 +
      Int.toNat (d % 4294967296) / 65536 % 256 * 65536 +
      Int.toNat (d % 4294967296) / 16777216 % 256 * 16777216 =
      Int.toNat (d % 4294967296) := by omega
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  rw [hrecon]
  by_cases hneg : d < 0
  · have hm : d % 4294967296 = d + 4294967296 := by
      have hq : d / 4294967296 = -1 := by omega
      have := Int.emod_add_mul_ediv d 4294967296
      omega
    have hge : ¬ Int.toNat (d % 4294967296) < 2147483648 := by omega
    simp only [hge, ↓reduceIte]; omega
  · have hm : d % 4294967296 = d := Int.emod_eq_of_lt (by omega) (by omega)
    have hlt : Int.toNat (d % 4294967296) < 2147483648 := by omega
    simp only [hlt, ↓reduceIte]; omega

/-- Sign-extended 64-bit displacement word. -/
def disp64 (d : Int) : Word64 := BitVec.ofInt 64 d

theorem disp64_zero : disp64 0 = 0#64 := rfl

theorem disp64_add (d1 d2 : Int) : disp64 (d1 + d2) = disp64 d1 + disp64 d2 := by
  unfold disp64
  rw [BitVec.ofInt_add]

/-- Bit-exact 64-bit identity: left-shifting by 3 equals multiplying by 8. -/
theorem shl3_eq_mul8 (x : Word64) : (x <<< (3 : Nat)) = x * 8#64 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]

/-! ============================================================================
    Part 2: Bit-Exact x86-64 REX + ModRM + SIB + Displacement Encoders
    ============================================================================ -/

/-- Pack a REX prefix byte (`0x40 | W<<3 | R<<2 | X<<1 | B`). -/
def packRex (w r x b : Nat) : Nat := 64 + w * 8 + r * 4 + x * 2 + b

/-- Pack a ModRM byte (`mod<<6 | reg3<<3 | rm3`). -/
def packModRM (md reg3 rm3 : Nat) : Nat := md * 64 + reg3 * 8 + rm3

/-- Pack a SIB byte (`scale<<6 | idx3<<3 | base3`). -/
def packSIB (sc idx3 base3 : Nat) : Nat := sc * 64 + idx3 * 8 + base3

def isRexByte (b : Nat) : Bool := decide (64 ≤ b ∧ b < 80)
def rexW (b : Nat) : Nat := (b / 8) % 2
def rexR (b : Nat) : Nat := (b / 4) % 2
def rexX (b : Nat) : Nat := (b / 2) % 2
def rexB (b : Nat) : Nat := b % 2

def modrmMod (b : Nat) : Nat := (b / 64) % 4
def modrmReg (b : Nat) : Nat := (b / 8) % 8
def modrmRm  (b : Nat) : Nat := b % 8

def sibScale (b : Nat) : Nat := (b / 64) % 4
def sibIdx   (b : Nat) : Nat := (b / 8) % 8
def sibBase  (b : Nat) : Nat := b % 8

theorem rexR_lt2 (b : Nat) : rexR b < 2 := by unfold rexR; omega
theorem rexX_lt2 (b : Nat) : rexX b < 2 := by unfold rexX; omega
theorem rexB_lt2 (b : Nat) : rexB b < 2 := by unfold rexB; omega
theorem modrmReg_lt8 (b : Nat) : modrmReg b < 8 := by unfold modrmReg; omega
theorem modrmRm_lt8  (b : Nat) : modrmRm b < 8 := by unfold modrmRm; omega
theorem sibScale_lt4 (b : Nat) : sibScale b < 4 := by unfold sibScale; omega
theorem sibIdx_lt8   (b : Nat) : sibIdx b < 8 := by unfold sibIdx; omega
theorem sibBase_lt8  (b : Nat) : sibBase b < 8 := by unfold sibBase; omega

theorem packRex_roundtrip {w r x b : Nat} (hw : w < 2) (hr : r < 2) (hx : x < 2) (hb : b < 2) :
    let byte := packRex w r x b
    byte < 256 ∧ isRexByte byte = true ∧
    rexW byte = w ∧ rexR byte = r ∧ rexX byte = x ∧ rexB byte = b := by
  dsimp only
  unfold packRex isRexByte rexW rexR rexX rexB
  refine ⟨by omega, by simp; omega, by omega, by omega, by omega, by omega⟩

theorem packModRM_roundtrip {md reg3 rm3 : Nat} (hm : md < 4) (hr : reg3 < 8) (hrm : rm3 < 8) :
    let byte := packModRM md reg3 rm3
    byte < 256 ∧ modrmMod byte = md ∧ modrmReg byte = reg3 ∧ modrmRm byte = rm3 := by
  dsimp only
  unfold packModRM modrmMod modrmReg modrmRm
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem packSIB_roundtrip {sc idx3 base3 : Nat} (hs : sc < 4) (hi : idx3 < 8) (hb : base3 < 8) :
    let byte := packSIB sc idx3 base3
    byte < 256 ∧ sibScale byte = sc ∧ sibIdx byte = idx3 ∧ sibBase byte = base3 := by
  dsimp only
  unfold packSIB sibScale sibIdx sibBase
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- SIB memory operand encoding request: `reg`, `[base + idx*(1<<scale) + disp]`. -/
structure SibMemReq where
  reg   : Reg
  base  : Reg
  idx   : Reg
  scale : Scale
  disp  : Int
  deriving DecidableEq, Repr

/-- Fail-closed validity guard matching `zed/backend/x64_full/encode.zed`:
    rejects `idx = rsp (4)` and out-of-range signed 32-bit displacements. -/
def sibMemValid (req : SibMemReq) : Bool :=
  decide (req.idx ≠ RSP ∧ fitsI32 req.disp)

/-- Canonical shortest REX + ModRM + SIB + `disp0`/`disp8`/`disp32` encoder.
    Matches `emit_modrm_sib` in `zed/backend/x64_full/encode.zed`:
    - `ModRM.rm = 4` (SIB escape)
    - `REX = 0x48 | (reg[3]<<2) | (idx[3]<<1) | base[3]`
    - If `disp = 0 ∧ base3 ≠ 5` (`base ∉ {rbp, r13}`): `mod = 0` (`disp0`, 0 bytes)
    - Else if `fitsI8 disp` (including `disp = 0` for `rbp`/`r13`): `mod = 1` (`disp8`, 1 byte)
    - Else: `mod = 2` (`disp32`, 4 LE bytes). -/
def encodeSibMemBytes (req : SibMemReq) : Option (List Nat) :=
  if !sibMemValid req then none
  else
    let rex   := packRex 1 (regRexBit req.reg) (regRexBit req.idx) (regRexBit req.base)
    let reg3  := regLow3 req.reg
    let base3 := regLow3 req.base
    let idx3  := regLow3 req.idx
    let sib   := packSIB req.scale.val idx3 base3
    if req.disp == 0 && base3 != 5 then
      some [rex, packModRM 0 reg3 4, sib]
    else if decide (fitsI8 req.disp) then
      some [rex, packModRM 1 reg3 4, sib, encodeDisp8 req.disp]
    else
      some ([rex, packModRM 2 reg3 4, sib] ++ encodeDisp32LE req.disp)

/-- Canonical base-only memory operand encoder `[base + disp]` matching
    `zed/backend/abi/inst_x64.zed` and `zed/backend/x64_full/encode_simd.zed`:
    - When `base3 = 4` (`rsp` or `r12`): emits `ModRM.rm = 4` followed by SIB byte `0x24`
      (`scale = 0, idx = 4 (none), base = 4`) with `REX.X = 0, REX.B = base[3]`.
    - When `base3 = 5` (`rbp` or `r13`) and `disp = 0`: forces `mod = 1, disp8 = 0x00`
      (never `mod = 0, rm = 5`, which means RIP-relative `[rip + disp32]`). -/
def encodeBaseOnlyMemBytes (reg base : Reg) (disp : Int) : Option (List Nat) :=
  if !decide (fitsI32 disp) then none
  else
    let rex    := packRex 1 (regRexBit reg) 0 (regRexBit base)
    let reg3   := regLow3 reg
    let base3  := regLow3 base
    let sibOpt : List Nat := if base3 == 4 then [0x24] else []
    if disp == 0 && base3 != 5 then
      some ([rex, packModRM 0 reg3 base3] ++ sibOpt)
    else if decide (fitsI8 disp) then
      some ([rex, packModRM 1 reg3 base3] ++ sibOpt ++ [encodeDisp8 disp])
    else
      some ([rex, packModRM 2 reg3 base3] ++ sibOpt ++ encodeDisp32LE disp)

/-! ============================================================================
    Part 3: Faithful x86-64 Hardware Decoder & Effective-Address Semantics
    ============================================================================ -/

/-- Architectural hardware-decoded memory operand. -/
structure HwDecodedMem where
  reg      : Reg
  base     : Option Reg
  index    : Option Reg
  scale    : Scale
  disp     : Int
  isRipRel : Bool
  usedSib  : Bool
  deriving DecidableEq, Repr

/-- Helper to decode a displacement tail according to ModRM `mod` (`0`, `1`, `2`). -/
def hwDecodeDisp (md : Nat) (tail : List Nat) : Option Int :=
  match md, tail with
  | 0, [] => some 0
  | 1, [b0] => if b0 < 256 then some (decodeDisp8 b0) else none
  | 2, [b0, b1, b2, b3] =>
      if b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 then
        some (decodeDisp32LE b0 b1 b2 b3)
      else none
  | _, _ => none

/-- Faithful x86-64 hardware decoder for `[REX, ModRM, (SIB)?, (disp)?]`.
    Implements exact Intel/AMD64 SDM Vol. 2A ModRM & SIB rules:
    1. `mod = 3`: register-direct (rejected as memory operand).
    2. `mod = 0 ∧ rm = 5`: RIP-relative `[rip + disp32]` (`base = none, index = none, isRipRel = true`).
    3. `rm = 4` (for `mod ≠ 3`): consumes SIB byte:
       - `rawIdx = REX.X * 8 + SIB.index`; if `rawIdx = 4` (`REX.X = 0, idx3 = 4`), `index = none` (NO `rsp`!)
       - If `mod = 0 ∧ SIB.base = 5`: `base = none` (NO `rbp`/`r13`!), consumes `disp32`!
       - Otherwise: `base = some (REX.B * 8 + SIB.base)` and consumes `disp0`/`disp8`/`disp32`.
    4. `rm ≠ 4`: no SIB byte (`usedSib = false`, `index = none`, `base = some (REX.B * 8 + rm)`). -/
def hwDecodeMemBytes (bytes : List Nat) : Option HwDecodedMem :=
  match bytes with
  | rex :: modrm :: rest =>
      if !isRexByte rex || !(modrm < 256) then none
      else
        let rBit := rexR rex
        let xBit := rexX rex
        let bBit := rexB rex
        let md   := modrmMod modrm
        let r3   := modrmReg modrm
        let rm3  := modrmRm modrm
        let regVal : Reg :=
          ⟨combineRegBits rBit r3, combineRegBits_lt16 (rexR_lt2 rex) (modrmReg_lt8 modrm)⟩
        if md == 3 then none
        else if md == 0 && rm3 == 5 then
          match rest with
          | [b0, b1, b2, b3] =>
              if b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 then
                some { reg := regVal, base := none, index := none,
                       scale := ⟨0, by decide⟩, disp := decodeDisp32LE b0 b1 b2 b3,
                       isRipRel := true, usedSib := false }
              else none
          | _ => none
        else if rm3 == 4 then
          match rest with
          | sib :: tail =>
              if !(sib < 256) then none
              else
                let sc  := sibScale sib
                let i3  := sibIdx sib
                let bs3 := sibBase sib
                let rawIdx := combineRegBits xBit i3
                let idxOpt : Option Reg :=
                  if rawIdx == 4 then none
                  else some ⟨rawIdx, combineRegBits_lt16 (rexX_lt2 rex) (sibIdx_lt8 sib)⟩
                if md == 0 && bs3 == 5 then
                  match tail with
                  | [b0, b1, b2, b3] =>
                      if b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 then
                        some { reg := regVal, base := none, index := idxOpt,
                               scale := ⟨sc, sibScale_lt4 sib⟩,
                               disp := decodeDisp32LE b0 b1 b2 b3,
                               isRipRel := false, usedSib := true }
                      else none
                  | _ => none
                else
                  match hwDecodeDisp md tail with
                  | some d =>
                      some { reg := regVal,
                             base := some ⟨combineRegBits bBit bs3,
                                           combineRegBits_lt16 (rexB_lt2 rex) (sibBase_lt8 sib)⟩,
                             index := idxOpt,
                             scale := ⟨sc, sibScale_lt4 sib⟩,
                             disp := d,
                             isRipRel := false,
                             usedSib := true }
                  | none => none
          | [] => none
        else
          match hwDecodeDisp md rest with
          | some d =>
              some { reg := regVal,
                     base := some ⟨combineRegBits bBit rm3,
                                   combineRegBits_lt16 (rexB_lt2 rex) (modrmRm_lt8 modrm)⟩,
                     index := none,
                     scale := ⟨0, by decide⟩,
                     disp := d,
                     isRipRel := false,
                     usedSib := false }
          | none => none
  | _ => none

/-- Architectural 64-bit register file. -/
abbrev RegFile := Reg → Word64

/-- Architectural 64-bit effective-address evaluation of a hardware-decoded memory operand. -/
def hwEvalEA (rf : RegFile) (m : HwDecodedMem) : Word64 :=
  let baseW : Word64 := match m.base with | some b => rf b | none => 0#64
  let idxW  : Word64 := match m.index with | some i => rf i <<< m.scale.val | none => 0#64
  baseW + idxW + disp64 m.disp

/-- Specification effective address for `[base + idx*8 + disp]`. -/
def specSib8EA (rf : RegFile) (base idx : Reg) (disp : Int) : Word64 :=
  rf base + rf idx * 8#64 + disp64 disp

/-! ============================================================================
    Part 4: Positive Soundness Theorems
    ============================================================================ -/

/-- **Theorem 1 (Master SIB Encode-Decode Round-Trip):**
    For EVERY register triple `(reg, base, idx)`, scale `sc ∈ {0,1,2,3}`, and displacement `disp`
    satisfying `idx ≠ RSP` and `fitsI32 disp`, `encodeSibMemBytes` succeeds and the faithful
    x86-64 hardware decoder recovers the EXACT architectural operand `(reg, some base, some idx, sc, disp)`. -/
theorem encodeSibMem_hwDecode_roundtrip (req : SibMemReq)
    (hIdx : req.idx ≠ RSP) (hDisp : fitsI32 req.disp) :
    ∃ bytes,
      encodeSibMemBytes req = some bytes ∧
      hwDecodeMemBytes bytes = some {
        reg      := req.reg,
        base     := some req.base,
        index    := some req.idx,
        scale    := req.scale,
        disp     := req.disp,
        isRipRel := false,
        usedSib  := true
      } := by
  have hValid : sibMemValid req = true := by
    unfold sibMemValid; simp [hIdx, hDisp]
  have hRex := packRex_roundtrip (w := 1) (r := regRexBit req.reg)
    (x := regRexBit req.idx) (b := regRexBit req.base)
    (by omega) (regRexBit_lt2 req.reg) (regRexBit_lt2 req.idx) (regRexBit_lt2 req.base)
  rcases hRex with ⟨_, hIsRex, _, hRexR, hRexX, hRexB⟩
  have hSib := packSIB_roundtrip (sc := req.scale.val) (idx3 := regLow3 req.idx)
    (base3 := regLow3 req.base) req.scale.isLt (regLow3_lt8 req.idx) (regLow3_lt8 req.base)
  rcases hSib with ⟨hSibLt, hSibSc, hSibIdx, hSibBase⟩
  have hRegId  := combineRegBits_id req.reg
  have hIdxId  := combineRegBits_id req.idx
  have hBaseId := combineRegBits_id req.base
  have hIdxValNe4 : req.idx.val ≠ 4 := by
    intro h4; apply hIdx; exact Fin.ext h4
  unfold encodeSibMemBytes
  rw [hValid]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hZero : req.disp = 0 ∧ regLow3 req.base ≠ 5
  · rcases hZero with ⟨hd0, hb5⟩
    have hCond : (req.disp == 0 && regLow3 req.base != 5) = true := by
      simp [hd0, hb5]
    simp only [hCond, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    have hMod := packModRM_roundtrip (md := 0) (reg3 := regLow3 req.reg) (rm3 := 4)
      (by omega) (regLow3_lt8 req.reg) (by omega)
    rcases hMod with ⟨hModLt, hModM, hModR, hModRm⟩
    unfold hwDecodeMemBytes hwDecodeDisp
    simp only [hIsRex, hModLt, hRexR, hRexX, hRexB, hModM, hModR, hModRm,
      hSibLt, hSibSc, hSibIdx, hSibBase, hRegId, hIdxId, hBaseId,
      Bool.not_true, Bool.false_or, decide_true, ↓reduceIte,
      beq_iff_eq, Bool.and_eq_true, hd0]
    have h0ne3 : (0 : Nat) ≠ 3 := by omega
    have h4ne5 : (4 : Nat) ≠ 5 := by omega
    simp only [h0ne3, h4ne5, hb5, hIdxValNe4, and_false, Bool.false_eq_true, ↓reduceIte, Fin.eta]
  · have hCond : (req.disp == 0 && regLow3 req.base != 5) = false := by
      cases h : (req.disp == 0 && regLow3 req.base != 5)
      · rfl
      · exfalso; apply hZero
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
        exact h
    simp only [hCond, Bool.false_eq_true, ↓reduceIte]
    by_cases hI8 : fitsI8 req.disp
    · have hI8b : decide (fitsI8 req.disp) = true := decide_eq_true hI8
      simp only [hI8b, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      have hMod := packModRM_roundtrip (md := 1) (reg3 := regLow3 req.reg) (rm3 := 4)
        (by omega) (regLow3_lt8 req.reg) (by omega)
      rcases hMod with ⟨hModLt, hModM, hModR, hModRm⟩
      have hD8Lt := encodeDisp8_lt256 req.disp
      have hD8Rt := decodeDisp8_encodeDisp8 hI8
      unfold hwDecodeMemBytes hwDecodeDisp
      simp only [hIsRex, hModLt, hRexR, hRexX, hRexB, hModM, hModR, hModRm,
        hSibLt, hSibSc, hSibIdx, hSibBase, hRegId, hIdxId, hBaseId,
        hD8Lt, hD8Rt, Bool.not_true, Bool.false_or, decide_true, ↓reduceIte,
        beq_iff_eq, Bool.and_eq_true]
      have h1ne3 : (1 : Nat) ≠ 3 := by omega
      have h1ne0 : (1 : Nat) ≠ 0 := by omega
      simp only [h1ne3, h1ne0, hIdxValNe4, false_and, Bool.false_eq_true, ↓reduceIte, Fin.eta]
    · have hI8b : decide (fitsI8 req.disp) = false := decide_eq_false hI8
      simp only [hI8b, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      have hMod := packModRM_roundtrip (md := 2) (reg3 := regLow3 req.reg) (rm3 := 4)
        (by omega) (regLow3_lt8 req.reg) (by omega)
      rcases hMod with ⟨hModLt, hModM, hModR, hModRm⟩
      have hD32 := decodeDisp32LE_encodeDisp32LE hDisp
      revert hD32
      cases hList : encodeDisp32LE req.disp with
      | nil => intro hF; exact False.elim hF
      | cons b0 t1 =>
        cases t1 with
        | nil => intro hF; exact False.elim hF
        | cons b1 t2 =>
          cases t2 with
          | nil => intro hF; exact False.elim hF
          | cons b2 t3 =>
            cases t3 with
            | nil => intro hF; exact False.elim hF
            | cons b3 t4 =>
              cases t4 with
              | cons _ _ => intro hF; exact False.elim hF
              | nil =>
                rintro ⟨hb0, hb1, hb2, hb3, hDec32⟩
                unfold hwDecodeMemBytes hwDecodeDisp
                simp only [List.cons_append, List.nil_append,
                  hIsRex, hModLt, hRexR, hRexX, hRexB, hModM, hModR, hModRm,
                  hSibLt, hSibSc, hSibIdx, hSibBase, hRegId, hIdxId, hBaseId,
                  hb0, hb1, hb2, hb3, hDec32,
                  Bool.not_true, Bool.false_or, decide_true, ↓reduceIte,
                  beq_iff_eq, Bool.and_eq_true, and_self]
                have h2ne3 : (2 : Nat) ≠ 3 := by omega
                have h2ne0 : (2 : Nat) ≠ 0 := by omega
                simp only [h2ne3, h2ne0, hIdxValNe4, false_and, Bool.false_eq_true, ↓reduceIte, Fin.eta]

/-- **Theorem 2 (Exact `[base + idx*8 + disp]` Effective Address Preservation):**
    For all `reg, base, idx` with `idx ≠ RSP`, all `disp` with `fitsI32 disp`, and every 64-bit
    register file `rf`, encoding `[base + idx*8 + disp]` (`scale = 3`) and hardware-decoding +
    evaluating yields bit-exact `rf base + rf idx * 8#64 + disp64 disp`. -/
theorem encodeSib8_preserves_exact_ea (reg base idx : Reg) (disp : Int) (rf : RegFile)
    (hIdx : idx ≠ RSP) (hDisp : fitsI32 disp) :
    ∃ bytes dec,
      encodeSibMemBytes ⟨reg, base, idx, ⟨3, by decide⟩, disp⟩ = some bytes ∧
      hwDecodeMemBytes bytes = some dec ∧
      dec.reg = reg ∧
      hwEvalEA rf dec = specSib8EA rf base idx disp := by
  have ⟨bytes, hEnc, hDec⟩ :=
    encodeSibMem_hwDecode_roundtrip ⟨reg, base, idx, ⟨3, by decide⟩, disp⟩ hIdx hDisp
  refine ⟨bytes, _, hEnc, hDec, rfl, ?_⟩
  unfold hwEvalEA specSib8EA
  simp only [shl3_eq_mul8]

/-- **Theorem 3 (`r12` as SIB Index — No RSP Aliasing):**
    Even though `regLow3 R12 = 4 = regLow3 RSP`, `REX.X = 1` disambiguates `r12` from the
    no-index `rsp` encoding, so `[base + r12*8 + disp]` encodes, hardware-decodes with
    `index = some R12`, and computes exact `rf base + rf R12 * 8#64 + disp64 disp`. -/
theorem r12_as_sib_index_no_rsp_alias_sound (reg base : Reg) (disp : Int) (rf : RegFile)
    (hDisp : fitsI32 disp) :
    ∃ bytes dec,
      encodeSibMemBytes ⟨reg, base, R12, ⟨3, by decide⟩, disp⟩ = some bytes ∧
      hwDecodeMemBytes bytes = some dec ∧
      dec.base = some base ∧
      dec.index = some R12 ∧
      hwEvalEA rf dec = specSib8EA rf base R12 disp := by
  have hR12NeRsp : R12 ≠ RSP := by decide
  have ⟨bytes, hEnc, hDec⟩ :=
    encodeSibMem_hwDecode_roundtrip ⟨reg, base, R12, ⟨3, by decide⟩, disp⟩ hR12NeRsp hDisp
  refine ⟨bytes, _, hEnc, hDec, rfl, rfl, ?_⟩
  unfold hwEvalEA specSib8EA
  simp only [shl3_eq_mul8]

/-- **Theorem 4 (`r12` as Both Base and Index `[r12 + r12*8 + disp]`):**
    Simultaneously using `r12` as both `base` (`REX.B = 1, base3 = 4`) and `idx`
    (`REX.X = 1, idx3 = 4`) emits SIB byte `0xE4` (`3*64 + 4*8 + 4 = 228`), decodes both
    `base = some R12` and `index = some R12`, and evaluates to exact `rf R12 + rf R12 * 8#64 + disp64 disp`. -/
theorem r12_base_and_index_self_sib_sound (reg : Reg) (disp : Int) (rf : RegFile)
    (hDisp : fitsI32 disp) :
    packSIB 3 (regLow3 R12) (regLow3 R12) = 0xE4 ∧
    ∃ bytes dec,
      encodeSibMemBytes ⟨reg, R12, R12, ⟨3, by decide⟩, disp⟩ = some bytes ∧
      hwDecodeMemBytes bytes = some dec ∧
      dec.base = some R12 ∧
      dec.index = some R12 ∧
      hwEvalEA rf dec = specSib8EA rf R12 R12 disp := by
  refine ⟨by decide, ?_⟩
  exact r12_as_sib_index_no_rsp_alias_sound reg R12 disp rf hDisp

/-- **Theorem 5 (`r13` and `rbp` Zero-Displacement ModRM Rule):**
    When `base ∈ {RBP, R13}` (`base3 = 5`) and `disp = 0` (with `idx ≠ RSP`), `encodeSibMemBytes`
    NEVER emits `mod = 0` (which would become base-less `[idx*8 + disp32]`); instead it emits
    a 4-byte sequence with `mod = 1` and trailing `disp8 = 0x00`, and hardware decodes
    `base = some base, index = some idx, disp = 0` with exact EA `rf base + rf idx * 8#64`. -/
theorem r13_and_rbp_zero_disp_forces_mod1_disp8_sound (reg base idx : Reg) (rf : RegFile)
    (hBase : base = RBP ∨ base = R13) (hIdx : idx ≠ RSP) :
    ∃ rex modrm sib,
      encodeSibMemBytes ⟨reg, base, idx, ⟨3, by decide⟩, 0⟩ = some [rex, modrm, sib, 0] ∧
      modrmMod modrm = 1 ∧
      modrmRm modrm = 4 ∧
      ∃ dec,
        hwDecodeMemBytes [rex, modrm, sib, 0] = some dec ∧
        dec.base = some base ∧
        dec.index = some idx ∧
        dec.disp = 0 ∧
        hwEvalEA rf dec = specSib8EA rf base idx 0 := by
  have hBase5 : regLow3 base = 5 := by
    rcases hBase with rfl | rfl <;> decide
  have hDisp : fitsI32 0 := by unfold fitsI32 I32_MIN I32_MAX; omega
  have hI8 : fitsI8 0 := by unfold fitsI8 I8_MIN I8_MAX; omega
  have hValid : sibMemValid ⟨reg, base, idx, ⟨3, by decide⟩, 0⟩ = true := by
    unfold sibMemValid; simp [hIdx, hDisp]
  have ⟨bytes, hEnc, hDec⟩ :=
    encodeSibMem_hwDecode_roundtrip ⟨reg, base, idx, ⟨3, by decide⟩, 0⟩ hIdx hDisp
  have hBytesEq : bytes = [packRex 1 (regRexBit reg) (regRexBit idx) (regRexBit base),
                           packModRM 1 (regLow3 reg) 4,
                           packSIB 3 (regLow3 idx) 5, 0] := by
    unfold encodeSibMemBytes at hEnc
    rw [hValid] at hEnc
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hBase5,
      beq_self_eq_true, bne_self_eq_false, Bool.and_false] at hEnc
    have hI8b : decide (fitsI8 0) = true := decide_eq_true hI8
    have hD0 : encodeDisp8 0 = 0 := by decide
    simp only [hI8b, hD0, ↓reduceIte] at hEnc
    exact (Option.some.inj hEnc).symm
  subst hBytesEq
  have hMod := packModRM_roundtrip (md := 1) (reg3 := regLow3 reg) (rm3 := 4)
    (by omega) (regLow3_lt8 reg) (by omega)
  refine ⟨_, _, _, hEnc, hMod.2.1, hMod.2.2.2, _, hDec, rfl, rfl, rfl, ?_⟩
  unfold hwEvalEA specSib8EA
  simp only [shl3_eq_mul8]

/-- **Theorem 6 (`r12` Base-Only Addressing Emits Mandatory SIB `0x24`):**
    For base-only `[r12 + disp]` with `fitsI32 disp`, `encodeBaseOnlyMemBytes` emits `ModRM.rm = 4`
    followed by SIB byte `0x24` (`scale = 0, idx = 4 (none), base = 4`), and hardware decodes
    `base = some R12, index = none, disp = disp` with exact EA `rf R12 + disp64 disp`. -/
theorem r12_base_only_emits_sib_0x24_sound (reg : Reg) (disp : Int) (rf : RegFile)
    (hDisp : fitsI32 disp) :
    ∃ bytes dec,
      encodeBaseOnlyMemBytes reg R12 disp = some bytes ∧
      hwDecodeMemBytes bytes = some dec ∧
      dec.base = some R12 ∧
      dec.index = none ∧
      dec.usedSib = true ∧
      dec.disp = disp ∧
      hwEvalEA rf dec = rf R12 + disp64 disp := by
  have hR12Lo : regLow3 R12 = 4 := by decide
  have hR12Hi : regRexBit R12 = 1 := by decide
  have hRex := packRex_roundtrip (w := 1) (r := regRexBit reg) (x := 0) (b := 1)
    (by omega) (regRexBit_lt2 reg) (by omega) (by omega)
  rcases hRex with ⟨_, hIsRex, _, hRexR, hRexX, hRexB⟩
  have hRegId := combineRegBits_id reg
  let targetDec : HwDecodedMem :=
    { reg := reg, base := some R12, index := none, scale := ⟨0, by decide⟩,
      disp := disp, isRipRel := false, usedSib := true }
  unfold encodeBaseOnlyMemBytes
  have hDispB : decide (fitsI32 disp) = true := decide_eq_true hDisp
  rw [hDispB, hR12Lo, hR12Hi]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  by_cases h0 : disp = 0
  · subst h0
    have hMod := packModRM_roundtrip (md := 0) (reg3 := regLow3 reg) (rm3 := 4)
      (by omega) (regLow3_lt8 reg) (by omega)
    rcases hMod with ⟨hModLt, hModM, hModR, hModRm⟩
    refine ⟨_, targetDec, rfl, ?_, rfl, rfl, rfl, rfl, ?_⟩
    · unfold hwDecodeMemBytes hwDecodeDisp
      simp only [List.cons_append, List.nil_append,
        hIsRex, hModLt, hRexR, hRexX, hRexB, hModM, hModR, hModRm, hRegId,
        Bool.not_true, Bool.false_or, decide_true]
      have h03 : (0 == 3) = false := rfl
      have h45 : (4 == 5) = false := rfl
      have hSib : (0x24 < 256) := by decide
      have hSc  : sibScale 0x24 = 0 := by decide
      have hIx  : sibIdx 0x24 = 4 := by decide
      have hBs  : sibBase 0x24 = 4 := by decide
      have hC4  : combineRegBits 0 4 = 4 := by decide
      have hC12 : combineRegBits 1 4 = 12 := by decide
      simp only [h03, h45, hSib, hSc, hIx, hBs, hC4, hC12,
        Bool.and_false, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, Fin.eta]
      rfl
    · unfold hwEvalEA targetDec; simp [disp64_zero]
  · have hCond : (disp == 0 && (4 : Nat) != 5) = false := by
      simp [h0]
    simp only [hCond, Bool.false_eq_true, ↓reduceIte]
    by_cases hI8 : fitsI8 disp
    · have hI8b : decide (fitsI8 disp) = true := decide_eq_true hI8
      simp only [hI8b, ↓reduceIte]
      have hMod := packModRM_roundtrip (md := 1) (reg3 := regLow3 reg) (rm3 := 4)
        (by omega) (regLow3_lt8 reg) (by omega)
      rcases hMod with ⟨hModLt, hModM, hModR, hModRm⟩
      have hD8Lt := encodeDisp8_lt256 disp
      have hD8Rt := decodeDisp8_encodeDisp8 hI8
      refine ⟨_, targetDec, rfl, ?_, rfl, rfl, rfl, rfl, ?_⟩
      · unfold hwDecodeMemBytes hwDecodeDisp
        simp only [List.cons_append, List.nil_append,
          hIsRex, hModLt, hRexR, hRexX, hRexB, hModM, hModR, hModRm, hRegId,
          hD8Lt, hD8Rt, Bool.not_true, Bool.false_or, decide_true, ↓reduceIte]
        have h13 : (1 == 3) = false := rfl
        have h10 : (1 == 0) = false := rfl
        have hSib : (0x24 < 256) := by decide
        have hSc  : sibScale 0x24 = 0 := by decide
        have hIx  : sibIdx 0x24 = 4 := by decide
        have hBs  : sibBase 0x24 = 4 := by decide
        have hC4  : combineRegBits 0 4 = 4 := by decide
        have hC12 : combineRegBits 1 4 = 12 := by decide
        simp only [h13, h10, hSib, hSc, hIx, hBs, hC4, hC12,
          Bool.false_and, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, Fin.eta]
        rfl
      · unfold hwEvalEA targetDec; simp
    · have hI8b : decide (fitsI8 disp) = false := decide_eq_false hI8
      simp only [hI8b, Bool.false_eq_true, ↓reduceIte]
      have hMod := packModRM_roundtrip (md := 2) (reg3 := regLow3 reg) (rm3 := 4)
        (by omega) (regLow3_lt8 reg) (by omega)
      rcases hMod with ⟨hModLt, hModM, hModR, hModRm⟩
      have hD32 := decodeDisp32LE_encodeDisp32LE hDisp
      revert hD32
      cases hList : encodeDisp32LE disp with
      | nil => intro hF; exact False.elim hF
      | cons b0 t1 =>
        cases t1 with
        | nil => intro hF; exact False.elim hF
        | cons b1 t2 =>
          cases t2 with
          | nil => intro hF; exact False.elim hF
          | cons b2 t3 =>
            cases t3 with
            | nil => intro hF; exact False.elim hF
            | cons b3 t4 =>
              cases t4 with
              | cons _ _ => intro hF; exact False.elim hF
              | nil =>
                rintro ⟨hb0, hb1, hb2, hb3, hDec32⟩
                refine ⟨_, targetDec, rfl, ?_, rfl, rfl, rfl, rfl, ?_⟩
                · unfold hwDecodeMemBytes hwDecodeDisp
                  simp only [List.cons_append, List.nil_append,
                    hIsRex, hModLt, hRexR, hRexX, hRexB, hModM, hModR, hModRm, hRegId,
                    hb0, hb1, hb2, hb3, hDec32,
                    Bool.not_true, Bool.false_or, decide_true, ↓reduceIte, and_self]
                  have h23 : (2 == 3) = false := rfl
                  have h20 : (2 == 0) = false := rfl
                  have hSib : (0x24 < 256) := by decide
                  have hSc  : sibScale 0x24 = 0 := by decide
                  have hIx  : sibIdx 0x24 = 4 := by decide
                  have hBs  : sibBase 0x24 = 4 := by decide
                  have hC4  : combineRegBits 0 4 = 4 := by decide
                  have hC12 : combineRegBits 1 4 = 12 := by decide
                  simp only [h23, h20, hSib, hSc, hIx, hBs, hC4, hC12,
                    Bool.false_and, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, Fin.eta]
                  rfl
                · unfold hwEvalEA targetDec; simp

/-- **Theorem 7 (`r13` Base-Only Zero-Displacement Rule — Never RIP-Relative):**
    For base-only `[r13 + 0]`, `encodeBaseOnlyMemBytes` emits `mod = 1, rm = 5, disp8 = 0x00`
    (NOT `mod = 0, rm = 5`, which is RIP-relative), and hardware decodes `base = some R13`,
    `isRipRel = false`, `disp = 0`, evaluating to exact `rf R13`. -/
theorem r13_base_only_zero_disp_not_riprel_sound (reg : Reg) (rf : RegFile) :
    ∃ rex modrm,
      encodeBaseOnlyMemBytes reg R13 0 = some [rex, modrm, 0] ∧
      modrmMod modrm = 1 ∧
      modrmRm modrm = 5 ∧
      ∃ dec,
        hwDecodeMemBytes [rex, modrm, 0] = some dec ∧
        dec.base = some R13 ∧
        dec.isRipRel = false ∧
        dec.disp = 0 ∧
        hwEvalEA rf dec = rf R13 := by
  have hR13Lo : regLow3 R13 = 5 := by decide
  have hR13Hi : regRexBit R13 = 1 := by decide
  have hRex := packRex_roundtrip (w := 1) (r := regRexBit reg) (x := 0) (b := 1)
    (by omega) (regRexBit_lt2 reg) (by omega) (by omega)
  rcases hRex with ⟨_, hIsRex, _, hRexR, hRexX, hRexB⟩
  have hMod := packModRM_roundtrip (md := 1) (reg3 := regLow3 reg) (rm3 := 5)
    (by omega) (regLow3_lt8 reg) (by omega)
  rcases hMod with ⟨hModLt, hModM, hModR, hModRm⟩
  have hRegId := combineRegBits_id reg
  let targetDec : HwDecodedMem :=
    { reg := reg, base := some R13, index := none, scale := ⟨0, by decide⟩,
      disp := 0, isRipRel := false, usedSib := false }
  refine ⟨packRex 1 (regRexBit reg) 0 1, packModRM 1 (regLow3 reg) 5, ?_, hModM, hModRm, ?_⟩
  · unfold encodeBaseOnlyMemBytes
    have hD32 : decide (fitsI32 0) = true := by decide
    have hD8  : decide (fitsI8 0) = true := by decide
    have hE0  : encodeDisp8 0 = 0 := by decide
    rw [hD32, hR13Lo, hR13Hi, hD8, hE0]
    simp
  · refine ⟨targetDec, ?_, rfl, rfl, rfl, ?_⟩
    · unfold hwDecodeMemBytes hwDecodeDisp
      simp only [hIsRex, hModLt, hRexR, hRexB, hModM, hModR, hModRm, hRegId,
        Bool.not_true, Bool.false_or, decide_true]
      have h13  : (1 == 3) = false := rfl
      have h10  : (1 == 0) = false := rfl
      have h54  : (5 == 4) = false := rfl
      have h0lt : (0 < 256) := by decide
      have hD0  : decodeDisp8 0 = 0 := by decide
      have hC13 : combineRegBits 1 5 = 13 := by decide
      simp only [h13, h10, h54, h0lt, hD0, hC13, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Fin.eta]
      rfl
    · unfold hwEvalEA targetDec; simp [disp64_zero]

/-! ### Operational Machine State & End-to-End Address Fusion Soundness -/

/-- Architectural x86-64 machine state (register file + 64-bit byte-addressed memory). -/
structure MachState where
  rf  : RegFile
  mem : Word64 → Word64

/-- Update a single GPR in `MachState`. -/
def MachState.setReg (s : MachState) (r : Reg) (v : Word64) : MachState :=
  { s with rf := fun r' => if r' == r then v else s.rf r' }

/-- Unfused 4-instruction address-calculation + load sequence:
    `mov tmp, idx; shl tmp, 3; add tmp, base; load dst, [tmp + disp]`. -/
def execUnfusedSib8Load (s : MachState) (dst tmp base idx : Reg) (disp : Int) : MachState :=
  let s1 := s.setReg tmp (s.rf idx)
  let s2 := s1.setReg tmp (s1.rf tmp <<< (3 : Nat))
  let s3 := s2.setReg tmp (s2.rf tmp + s2.rf base)
  let ea := s3.rf tmp + disp64 disp
  s3.setReg dst (s3.mem ea)

/-- Fused single encoded SIB load instruction (`mov dst, [base + idx*8 + disp]`):
    encodes bytes via `encodeSibMemBytes`, decodes via faithful hardware decoder `hwDecodeMemBytes`,
    evaluates `hwEvalEA`, and loads `mem[ea]` into `dec.reg`. -/
def execEncodedSib8Load (s : MachState) (dst base idx : Reg) (disp : Int) : Option MachState :=
  match encodeSibMemBytes ⟨dst, base, idx, ⟨3, by decide⟩, disp⟩ with
  | none => none
  | some bytes =>
      match hwDecodeMemBytes bytes with
      | none => none
      | some dec =>
          let ea := hwEvalEA s.rf dec
          some (s.setReg dec.reg (s.mem ea))

/-- **Theorem 8 (End-to-End SIB `[base + idx*8 + disp]` Address Fusion Soundness):**
    When `idx ≠ RSP`, `fitsI32 disp`, and `tmp ≠ base`, fusing
    `mov tmp, idx; shl tmp, 3; add tmp, base; load dst, [tmp + disp]`
    into the single bit-encoded x86-64 SIB instruction `mov dst, [base + idx*8 + disp]`
    succeeds (`some sFused`) and preserves:
      - Exact destination register value (`sFused.rf dst = sUnfused.rf dst`)
      - Exact values of every register `r ≠ tmp` (i.e., all live registers when `tmp` is dead)
      - Exact memory (`sFused.mem = sUnfused.mem`). -/
theorem sib8_fusion_load_exact_sound (s : MachState) (dst tmp base idx : Reg) (disp : Int)
    (hIdx : idx ≠ RSP) (hDisp : fitsI32 disp) (hTmpBase : tmp ≠ base) :
    ∃ sFused,
      execEncodedSib8Load s dst base idx disp = some sFused ∧
      sFused.rf dst = (execUnfusedSib8Load s dst tmp base idx disp).rf dst ∧
      (∀ r : Reg, r ≠ tmp → sFused.rf r = (execUnfusedSib8Load s dst tmp base idx disp).rf r) ∧
      sFused.mem = (execUnfusedSib8Load s dst tmp base idx disp).mem := by
  have ⟨bytes, dec, hEnc, hDec, hReg, hEA⟩ :=
    encodeSib8_preserves_exact_ea dst base idx disp s.rf hIdx hDisp
  refine ⟨s.setReg dec.reg (s.mem (hwEvalEA s.rf dec)), ?_, ?_, ?_, rfl⟩
  · unfold execEncodedSib8Load
    rw [hEnc]; dsimp only; rw [hDec]
  · rw [hReg, hEA]
    unfold execUnfusedSib8Load MachState.setReg specSib8EA
    simp only [beq_self_eq_true, ↓reduceIte]
    have hBaseNeTmp : (base == tmp) = false := beq_false_of_ne hTmpBase.symm
    simp only [hBaseNeTmp, Bool.false_eq_true, ↓reduceIte]
    congr 1
    rw [shl3_eq_mul8, BitVec.add_comm (s.rf idx * 8#64) (s.rf base)]
  · intro r hr
    rw [hReg, hEA]
    unfold execUnfusedSib8Load MachState.setReg specSib8EA
    have hRNeTmp : (r == tmp) = false := beq_false_of_ne hr
    have hBaseNeTmp : (base == tmp) = false := beq_false_of_ne hTmpBase.symm
    by_cases hRDst : r = dst
    · subst hRDst
      simp only [beq_self_eq_true, hBaseNeTmp, Bool.false_eq_true, ↓reduceIte]
      congr 1
      rw [shl3_eq_mul8, BitVec.add_comm (s.rf idx * 8#64) (s.rf base)]
    · have hRNeDst : (r == dst) = false := beq_false_of_ne hRDst
      simp only [hRNeDst, hRNeTmp, Bool.false_eq_true, ↓reduceIte]

/-- Unfused 2-instruction `lea_sib` + `load_mem` sequence:
    `lea tmp, [base + idx*8 + d1]; load dst, [tmp + d2]`. -/
def execUnfusedLeaThenLoad (s : MachState) (dst tmp base idx : Reg) (d1 d2 : Int) : MachState :=
  let ea1 := specSib8EA s.rf base idx d1
  let s1  := s.setReg tmp ea1
  let ea2 := s1.rf tmp + disp64 d2
  s1.setReg dst (s1.mem ea2)

/-- **Theorem 9 (`lea_sib` + `load_mem` Displacement Combining Fusion Soundness):**
    Fusing `lea tmp, [base + idx*8 + d1]; load dst, [tmp + d2]` into encoded
    `load dst, [base + idx*8 + (d1 + d2)]` when `idx ≠ RSP` and `fitsI32 (d1 + d2)`
    preserves exact destination register, all live registers `r ≠ tmp`, and memory. -/
theorem sib8_lea_disp_combine_fusion_sound (s : MachState) (dst tmp base idx : Reg) (d1 d2 : Int)
    (hIdx : idx ≠ RSP) (hDisp : fitsI32 (d1 + d2)) :
    ∃ sFused,
      execEncodedSib8Load s dst base idx (d1 + d2) = some sFused ∧
      sFused.rf dst = (execUnfusedLeaThenLoad s dst tmp base idx d1 d2).rf dst ∧
      (∀ r : Reg, r ≠ tmp → sFused.rf r = (execUnfusedLeaThenLoad s dst tmp base idx d1 d2).rf r) ∧
      sFused.mem = (execUnfusedLeaThenLoad s dst tmp base idx d1 d2).mem := by
  have ⟨bytes, dec, hEnc, hDec, hReg, hEA⟩ :=
    encodeSib8_preserves_exact_ea dst base idx (d1 + d2) s.rf hIdx hDisp
  refine ⟨s.setReg dec.reg (s.mem (hwEvalEA s.rf dec)), ?_, ?_, ?_, rfl⟩
  · unfold execEncodedSib8Load
    rw [hEnc]; dsimp only; rw [hDec]
  · rw [hReg, hEA]
    unfold execUnfusedLeaThenLoad MachState.setReg specSib8EA
    simp only [beq_self_eq_true, ↓reduceIte]
    congr 1
    rw [disp64_add, ← BitVec.add_assoc]
  · intro r hr
    rw [hReg, hEA]
    unfold execUnfusedLeaThenLoad MachState.setReg specSib8EA
    have hRNeTmp : (r == tmp) = false := beq_false_of_ne hr
    by_cases hRDst : r = dst
    · subst hRDst
      simp only [beq_self_eq_true, ↓reduceIte]
      congr 1
      rw [disp64_add, ← BitVec.add_assoc]
    · have hRNeDst : (r == dst) = false := beq_false_of_ne hRDst
      simp only [hRNeDst, hRNeTmp, Bool.false_eq_true, ↓reduceIte]

/-! ============================================================================
    Part 5: Fail-Closed Negative-Control Counterexample Theorems
    ============================================================================ -/

/-- Concrete register file for negative-control counterexamples (`rsp = 0x20`, `r13 = 0x4000`,
    `rbp = 0x7000`, `rdi = 0x1000`, `rcx = 3`, `rdx = 2`). -/
def ceRegFile : RegFile := fun r =>
  match r.val with
  | 1  => 3#64       -- rcx
  | 2  => 2#64       -- rdx
  | 4  => 0x20#64    -- rsp
  | 5  => 0x7000#64  -- rbp
  | 7  => 0x1000#64  -- rdi
  | 12 => 0x2000#64  -- r12
  | 13 => 0x4000#64  -- r13
  | _  => 0#64

/-- **Negative Control CE1 (`idx = rsp` Aliasing):**
    1. `encodeSibMemBytes` rejects `idx = RSP (4)` fail-closed (`none`).
    2. If an unguarded encoder emits the raw SIB bytes for `[rdi + rsp*8 + 16]`
       (`REX = 0x48, ModRM = 0x44 (mod=1, reg=0, rm=4), SIB = 0xE7 (scale=3, idx=4, base=7), disp8 = 16`),
       x86-64 hardware decodes `index = none` (NO index!), silently dropping `rsp * 8`,
       so `hwEvalEA` yields `0x1010` instead of `specSib8EA = 0x1110`. -/
theorem neg_control_1_rsp_index_rejected_and_hw_drops_index :
    let req : SibMemReq := ⟨RAX, RDI, RSP, ⟨3, by decide⟩, 16⟩
    let rawBytes : List Nat :=
      [packRex 1 (regRexBit RAX) (regRexBit RSP) (regRexBit RDI),
       packModRM 1 (regLow3 RAX) 4,
       packSIB 3 (regLow3 RSP) (regLow3 RDI),
       encodeDisp8 16]
    let dec : HwDecodedMem :=
      { reg := RAX, base := some RDI, index := none, scale := ⟨3, by decide⟩,
        disp := 16, isRipRel := false, usedSib := true }
    sibMemValid req = false ∧
    encodeSibMemBytes req = none ∧
    hwDecodeMemBytes rawBytes = some dec ∧
    hwEvalEA ceRegFile dec = 0x1010#64 ∧
    specSib8EA ceRegFile RDI RSP 16 = 0x1110#64 ∧
    hwEvalEA ceRegFile dec ≠ specSib8EA ceRegFile RDI RSP 16 := by
  decide

/-- **Negative Control CE2 (`r13` `mod = 0` Base-Drop Bug):**
    If a buggy encoder ignores the `base3 ≠ 5` rule and emits `mod = 0` with SIB for
    `[r13 + rcx*8 + 0]` (followed by 4 zero disp32 bytes so decoding succeeds), hardware
    decodes `base = none` (base-less `[rcx*8 + 0]`), silently dropping `r13 = 0x4000`!
    `hwEvalEA` returns `0x18` whereas `specSib8EA` is `0x4018`. -/
theorem neg_control_2_r13_mod0_zero_disp_drops_base :
    let buggyBytes : List Nat :=
      [packRex 1 (regRexBit RAX) (regRexBit RCX) (regRexBit R13),
       packModRM 0 (regLow3 RAX) 4,
       packSIB 3 (regLow3 RCX) (regLow3 R13),
       0, 0, 0, 0]
    let dec : HwDecodedMem :=
      { reg := RAX, base := none, index := some RCX, scale := ⟨3, by decide⟩,
        disp := 0, isRipRel := false, usedSib := true }
    hwDecodeMemBytes buggyBytes = some dec ∧
    hwEvalEA ceRegFile dec = 0x18#64 ∧
    specSib8EA ceRegFile R13 RCX 0 = 0x4018#64 ∧
    hwEvalEA ceRegFile dec ≠ specSib8EA ceRegFile R13 RCX 0 := by
  decide

/-- **Negative Control CE3 (`rbp` `mod = 0` Base-Drop Bug):**
    Same architectural bug for `base = RBP` (`base3 = 5`): emitting `mod = 0` with SIB drops
    `rbp = 0x7000`, yielding `0x10` instead of `0x7010`. -/
theorem neg_control_3_rbp_mod0_zero_disp_drops_base :
    let buggyBytes : List Nat :=
      [packRex 1 (regRexBit RAX) (regRexBit RDX) (regRexBit RBP),
       packModRM 0 (regLow3 RAX) 4,
       packSIB 3 (regLow3 RDX) (regLow3 RBP),
       0, 0, 0, 0]
    let dec : HwDecodedMem :=
      { reg := RAX, base := none, index := some RDX, scale := ⟨3, by decide⟩,
        disp := 0, isRipRel := false, usedSib := true }
    hwDecodeMemBytes buggyBytes = some dec ∧
    hwEvalEA ceRegFile dec = 0x10#64 ∧
    specSib8EA ceRegFile RBP RDX 0 = 0x7010#64 ∧
    hwEvalEA ceRegFile dec ≠ specSib8EA ceRegFile RBP RDX 0 := by
  decide

/-- **Negative Control CE4 (`r12` Base-Only Without SIB `0x24` Misdecodes):**
    If a buggy encoder omits the mandatory `0x24` SIB byte for `[r12 + 16]` (`base3 = 4`),
    emitting `[REX=0x49, ModRM=0x44 (mod=1, reg=0, rm=4), disp8=16]`, hardware sees `rm = 4`,
    interprets `16` as a SIB byte, and fails to decode (`none`) for lack of the displacement byte. -/
theorem neg_control_4_r12_base_only_missing_sib_misdecodes :
    let buggyBytes : List Nat :=
      [packRex 1 (regRexBit RAX) 0 (regRexBit R12),
       packModRM 1 (regLow3 RAX) (regLow3 R12),
       encodeDisp8 16]
    hwDecodeMemBytes buggyBytes = none := by
  decide

/-- **Negative Control CE5 (Signed 32-bit Displacement Overflow Rejected Fail-Closed):**
    Displacements `2147483648` (`I32_MAX + 1`) and `-2147483649` (`I32_MIN - 1`) are both
    rejected fail-closed (`none`) by `encodeSibMemBytes`. -/
theorem neg_control_5_disp32_overflow_rejected :
    encodeSibMemBytes ⟨RAX, RDI, RCX, ⟨3, by decide⟩, 2147483648⟩ = none ∧
    encodeSibMemBytes ⟨RAX, RDI, RCX, ⟨3, by decide⟩, -2147483649⟩ = none := by
  decide

/-- **Negative Control CE6 (Fusion Clobber Hazard `tmp = base` Diverges):**
    When `tmp = base` (`RCX`), the unfused sequence `mov rcx, rdx; shl rcx, 3; add rcx, rcx`
    overwrites `base` before adding it, computing `rdx*16 = 32` instead of `rcx + rdx*8 = 19`. -/
theorem neg_control_6_fusion_tmp_eq_base_diverges :
    let s : MachState := { rf := ceRegFile, mem := fun addr => addr }
    (execEncodedSib8Load s RAX RCX RDX 0).map (fun sf => sf.rf RAX) = some 19#64 ∧
    (execUnfusedSib8Load s RAX RCX RCX RDX 0).rf RAX = 32#64 ∧
    (19#64 : Word64) ≠ 32#64 := by
  decide

end ZedVerify.OptX64SibScaledIndexNoRspAliasSound

/-! ============================================================================
    Part 6: Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.OptX64SibScaledIndexNoRspAliasSound.encodeSibMem_hwDecode_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptX64SibScaledIndexNoRspAliasSound.encodeSibMem_hwDecode_roundtrip

/--
info: 'ZedVerify.OptX64SibScaledIndexNoRspAliasSound.encodeSib8_preserves_exact_ea' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptX64SibScaledIndexNoRspAliasSound.encodeSib8_preserves_exact_ea

/--
info: 'ZedVerify.OptX64SibScaledIndexNoRspAliasSound.r12_as_sib_index_no_rsp_alias_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptX64SibScaledIndexNoRspAliasSound.r12_as_sib_index_no_rsp_alias_sound

/--
info: 'ZedVerify.OptX64SibScaledIndexNoRspAliasSound.r12_base_and_index_self_sib_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptX64SibScaledIndexNoRspAliasSound.r12_base_and_index_self_sib_sound

/--
info: 'ZedVerify.OptX64SibScaledIndexNoRspAliasSound.r13_and_rbp_zero_disp_forces_mod1_disp8_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptX64SibScaledIndexNoRspAliasSound.r13_and_rbp_zero_disp_forces_mod1_disp8_sound

/--
info: 'ZedVerify.OptX64SibScaledIndexNoRspAliasSound.r12_base_only_emits_sib_0x24_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptX64SibScaledIndexNoRspAliasSound.r12_base_only_emits_sib_0x24_sound

/--
info: 'ZedVerify.OptX64SibScaledIndexNoRspAliasSound.r13_base_only_zero_disp_not_riprel_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptX64SibScaledIndexNoRspAliasSound.r13_base_only_zero_disp_not_riprel_sound

/--
info: 'ZedVerify.OptX64SibScaledIndexNoRspAliasSound.sib8_fusion_load_exact_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptX64SibScaledIndexNoRspAliasSound.sib8_fusion_load_exact_sound

/--
info: 'ZedVerify.OptX64SibScaledIndexNoRspAliasSound.sib8_lea_disp_combine_fusion_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptX64SibScaledIndexNoRspAliasSound.sib8_lea_disp_combine_fusion_sound

/--
info: 'ZedVerify.OptX64SibScaledIndexNoRspAliasSound.neg_control_1_rsp_index_rejected_and_hw_drops_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptX64SibScaledIndexNoRspAliasSound.neg_control_1_rsp_index_rejected_and_hw_drops_index

/--
info: 'ZedVerify.OptX64SibScaledIndexNoRspAliasSound.neg_control_2_r13_mod0_zero_disp_drops_base' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptX64SibScaledIndexNoRspAliasSound.neg_control_2_r13_mod0_zero_disp_drops_base

/--
info: 'ZedVerify.OptX64SibScaledIndexNoRspAliasSound.neg_control_4_r12_base_only_missing_sib_misdecodes' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptX64SibScaledIndexNoRspAliasSound.neg_control_4_r12_base_only_missing_sib_misdecodes

/--
info: 'ZedVerify.OptX64SibScaledIndexNoRspAliasSound.neg_control_6_fusion_tmp_eq_base_diverges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.OptX64SibScaledIndexNoRspAliasSound.neg_control_6_fusion_tmp_eq_base_diverges
