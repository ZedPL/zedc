/-!
# AVR8 Harvard-Architecture 16/32-Bit Instruction Skip & SREG Carry/Overflow Arithmetic Soundness

Standalone zero-trust Lean 4.36 formalization for the Zed compiler's AVR8 backend
(`zed/backend/mcu_avr8/encode.zed`, `avr8_crt0.zed`), proving:

1. **Harvard Architecture Separation**: Program Flash (`PROGMEM`, 16-bit word-addressed) is
   strictly disjoint from Data SRAM (8-bit byte-addressed), General-Purpose Registers (`r0..r31`),
   I/O Register Space (`0..63`), and `SREG`. No data store (`STS`, `OUT`, ALU, skip, branch) can
   mutate `PROGMEM`.
2. **16-Bit vs. 32-Bit Opcode Classification & Disjointness**: Exact bitmask classification of the
   four 32-bit (2-word) AVR8 opcodes (`LDS`, `STS`, `JMP`, `CALL`) versus all 16-bit (1-word)
   opcodes, with encoder-classifier round-trip exactness.
3. **16/32-Bit Instruction Skip Boundary Soundness**: `CPSE`, `SBRC`, `SBRS`, `SBIC`, and `SBIS`
   advance `PC` by `1` (not taken), `2` (taken over a 1-word instruction), or `3` (taken over a
   2-word instruction), preserving `ValidInstructionBoundary`, preserving all architectural state
   (`regs`, `sram`, `io`, `sreg`, `progmem`), simulating the structured `List AvrInst` step, and
   never executing the second payload word `w1` of a skipped 32-bit instruction.
4. **SREG Carry (`C`), Overflow (`V`), Sign (`S = N ⊕ V`), Half-Carry (`H`), and Sticky Zero (`Z`)
   Arithmetic Soundness**: Exact equivalence between the AVR8 hardware gate equations for `ADD`,
   `ADC`, `SUB`, `SUBI`, `CP`, `CPI`, `SBC`, `SBCI`, `CPC` and mathematical unsigned/signed 8-bit
   and 16-bit arithmetic, plus conditional branch (`BREQ`, `BRNE`, `BRLO`/`BRCS`, `BRSH`/`BRCC`,
   `BRLT`, `BRGE`, `BRMI`, `BRPL`) and 7-bit signed displacement (`-64..63`) soundness.
5. **Negative-Control Counterexample / Refutation Theorems**: Five explicit counterexamples
   refuting naive 1-word skip advancement, `N`-vs-`S` signed-comparison confusion, non-sticky `Z`
   in 16-bit `CPC`, 1-word/2-word opcode misclassification, and Von Neumann `STS`-to-`PROGMEM`
   aliasing.

Zero external imports beyond Lean 4 core `Init`, zero `sorry`, zero `axiom`, zero `admit`,
zero `unsafe`, zero `implemented_by`, zero `native_decide`.
-/

namespace Avr8ProgmemTwoWordSkipSound

/-! ## Section 1: Bit-Level Helpers & 8-Bit / 16-Bit Signed/Unsigned Arithmetic -/

/-- Extract bit `k` (0-indexed) of a natural number as a `Bool`. -/
def bitAt (x k : Nat) : Bool :=
  (x / (2 ^ k)) % 2 == 1

/-- Boolean XOR. -/
def bxor (a b : Bool) : Bool :=
  a != b

/-- Convert `Bool` to `0` or `1`. -/
def b2n (b : Bool) : Nat :=
  if b then 1 else 0

/-- Unsigned 8-bit normalization (`x mod 256`). -/
def u8 (x : Nat) : Nat :=
  x % 256

/-- Signed 8-bit two's-complement interpretation in `[-128, 127]`. -/
def s8 (x : Nat) : Int :=
  if x % 256 < 128 then (x % 256 : Int) else (x % 256 : Int) - 256

/-- Unsigned 16-bit normalization (`x mod 65536`). -/
def u16 (x : Nat) : Nat :=
  x % 65536

/-- Signed 16-bit two's-complement interpretation in `[-32768, 32767]`. -/
def s16 (x : Nat) : Int :=
  if x % 65536 < 32768 then (x % 65536 : Int) else (x % 65536 : Int) - 65536

/-- Compose a 16-bit unsigned integer from low and high bytes. -/
def join16 (lo hi : Nat) : Nat :=
  (lo % 256) + 256 * (hi % 256)

/-- Low byte of a 16-bit value. -/
def lo8 (x : Nat) : Nat :=
  x % 256

/-- High byte of a 16-bit value. -/
def hi8 (x : Nat) : Nat :=
  (x / 256) % 256

theorem b2n_le_one (b : Bool) : b2n b ≤ 1 := by
  cases b <;> decide

theorem u8_lt (x : Nat) : u8 x < 256 := by
  unfold u8; omega

theorem s8_bounds (x : Nat) : -128 ≤ s8 x ∧ s8 x ≤ 127 := by
  unfold s8; split <;> omega

theorem s16_bounds (x : Nat) : -32768 ≤ s16 x ∧ s16 x ≤ 32767 := by
  unfold s16; split <;> omega

theorem join16_lt (lo hi : Nat) : join16 lo hi < 65536 := by
  unfold join16; omega

theorem join16_lo8_hi8 (x : Nat) (hx : x < 65536) : join16 (lo8 x) (hi8 x) = x := by
  unfold join16 lo8 hi8; omega

theorem lo8_join16 (lo hi : Nat) : lo8 (join16 lo hi) = lo % 256 := by
  unfold lo8 join16; omega

theorem hi8_join16 (lo hi : Nat) : hi8 (join16 lo hi) = hi % 256 := by
  unfold hi8 join16; omega

theorem bit7_eq_ge128 (x : Nat) (hx : x < 256) :
    bitAt x 7 = decide (x ≥ 128) := by
  unfold bitAt
  have hpow : (2 : Nat) ^ 7 = 128 := by decide
  rw [hpow]
  by_cases h : x ≥ 128
  · simp [h]; omega
  · simp [h]; omega

theorem bit3_eq_nibble_ge8 (x : Nat) :
    bitAt x 3 = decide (x % 16 ≥ 8) := by
  unfold bitAt
  have hpow : (2 : Nat) ^ 3 = 8 := by decide
  rw [hpow]
  by_cases h : x % 16 ≥ 8
  · simp [h]; omega
  · simp [h]; omega

/-- Sign-extension of a 7-bit unsigned displacement `v ∈ [0, 127]` into `[-64, 63]`,
matching `sign_ext7` in `zed/backend/mcu_avr8/encode.zed`. -/
def signExt7 (v : Nat) : Int :=
  if v % 128 ≥ 64 then (v % 128 : Int) - 128 else (v % 128 : Int)

/-- Encode a signed 7-bit branch displacement `k ∈ [-64, 63]` into `0..127`. -/
def encodeRel7 (k : Int) : Nat :=
  if k < 0 then (k + 128).toNat else k.toNat

theorem signExt7_bounds (v : Nat) : -64 ≤ signExt7 v ∧ signExt7 v ≤ 63 := by
  unfold signExt7; split <;> omega

theorem signExt7_encodeRel7_roundtrip (k : Int) (hlo : -64 ≤ k) (hhi : k ≤ 63) :
    signExt7 (encodeRel7 k) = k := by
  unfold signExt7 encodeRel7
  by_cases hk : k < 0
  · simp only [hk, ite_true]; split <;> omega
  · simp only [hk, ite_false]; split <;> omega

/-- Sign-extension of a 12-bit unsigned displacement `v ∈ [0, 4095]` into `[-2048, 2047]`,
matching `sign_ext12` in `zed/backend/mcu_avr8/encode.zed`. -/
def signExt12 (v : Nat) : Int :=
  if v % 4096 ≥ 2048 then (v % 4096 : Int) - 4096 else (v % 4096 : Int)

/-- Encode a signed 12-bit relative displacement `k ∈ [-2048, 2047]` into `0..4095`. -/
def encodeRel12 (k : Int) : Nat :=
  if k < 0 then (k + 4096).toNat else k.toNat

theorem signExt12_encodeRel12_roundtrip (k : Int) (hlo : -2048 ≤ k) (hhi : k ≤ 2047) :
    signExt12 (encodeRel12 k) = k := by
  unfold signExt12 encodeRel12
  by_cases hk : k < 0
  · simp only [hk, ite_true]; split <;> omega
  · simp only [hk, ite_false]; split <;> omega

/-- Right-distributivity of bitwise AND over bitwise OR on `Nat`. -/
private theorem or_and_right (a b c : Nat) :
    (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> rfl

/-! ## Section 2: AVR8 Status Register (`SREG`) & Bit-Packing Soundness -/

/-- Architectural AVR8 Status Register (`SREG`, I/O address `0x3F`). -/
structure Sreg where
  c : Bool := false  -- Bit 0: Carry Flag
  z : Bool := false  -- Bit 1: Zero Flag
  n : Bool := false  -- Bit 2: Negative Flag
  v : Bool := false  -- Bit 3: Two's Complement Overflow Flag
  s : Bool := false  -- Bit 4: Sign Bit (N ⊕ V)
  h : Bool := false  -- Bit 5: Half Carry Flag
  t : Bool := false  -- Bit 6: Bit Copy Storage
  i : Bool := false  -- Bit 7: Global Interrupt Enable
  deriving DecidableEq, Repr

/-- Pack `Sreg` into an 8-bit architectural byte. -/
def packSreg (sr : Sreg) : Nat :=
  b2n sr.c
  + 2 * b2n sr.z
  + 4 * b2n sr.n
  + 8 * b2n sr.v
  + 16 * b2n sr.s
  + 32 * b2n sr.h
  + 64 * b2n sr.t
  + 128 * b2n sr.i

/-- Unpack an 8-bit byte into `Sreg`. -/
def unpackSreg (b : Nat) : Sreg :=
  { c := bitAt b 0
    z := bitAt b 1
    n := bitAt b 2
    v := bitAt b 3
    s := bitAt b 4
    h := bitAt b 5
    t := bitAt b 6
    i := bitAt b 7 }

/-- Read SREG bit `idx ∈ [0, 7]` directly. -/
def getSregBit (sr : Sreg) (idx : Nat) : Bool :=
  match idx with
  | 0 => sr.c
  | 1 => sr.z
  | 2 => sr.n
  | 3 => sr.v
  | 4 => sr.s
  | 5 => sr.h
  | 6 => sr.t
  | 7 => sr.i
  | _ => false

theorem packSreg_lt256 (sr : Sreg) : packSreg sr < 256 := by
  unfold packSreg
  have h0 := b2n_le_one sr.c
  have h1 := b2n_le_one sr.z
  have h2 := b2n_le_one sr.n
  have h3 := b2n_le_one sr.v
  have h4 := b2n_le_one sr.s
  have h5 := b2n_le_one sr.h
  have h6 := b2n_le_one sr.t
  have h7 := b2n_le_one sr.i
  omega

theorem unpackSreg_packSreg (sr : Sreg) : unpackSreg (packSreg sr) = sr := by
  rcases sr with ⟨c, z, n, v, s, h, t, i⟩
  cases c <;> cases z <;> cases n <;> cases v <;>
    cases s <;> cases h <;> cases t <;> cases i <;> rfl

theorem bitAt_packSreg_eq_getSregBit (sr : Sreg) (idx : Nat) (hidx : idx < 8) :
    bitAt (packSreg sr) idx = getSregBit sr idx := by
  have h0 : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨
            idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by omega
  rcases sr with ⟨c, z, n, v, s, h, t, i⟩
  rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (cases c <;> cases z <;> cases n <;> cases v <;>
      cases s <;> cases h <;> cases t <;> cases i <;> rfl)

/-! ## Section 3: AVR8 16-Bit & 32-Bit Instruction Set & Opcode Width Classification -/

/-- Conditional SREG branch opcodes matching `AVR_BR_OP` in `zed/backend/mcu_avr8/encode.zed`. -/
inductive AvrBrOp where
  | brcs  -- Branch if Carry Set (BRLO, unsigned <)   : SREG.C == 1
  | breq  -- Branch if Equal                          : SREG.Z == 1
  | brmi  -- Branch if Minus                          : SREG.N == 1
  | brlt  -- Branch if Less Than (signed <)           : SREG.S == 1
  | brcc  -- Branch if Carry Cleared (BRSH, unsigned ≥): SREG.C == 0
  | brne  -- Branch if Not Equal                      : SREG.Z == 0
  | brpl  -- Branch if Plus                           : SREG.N == 0
  | brge  -- Branch if Greater or Equal (signed ≥)    : SREG.S == 0
  deriving DecidableEq, Repr

/-- SREG bit index tested by each conditional branch opcode. -/
def brSregBit : AvrBrOp → Nat
  | .brcs | .brcc => 0  -- C
  | .breq | .brne => 1  -- Z
  | .brmi | .brpl => 2  -- N
  | .brlt | .brge => 4  -- S

/-- Expected polarity (`true` = branch if set `BRBS`, `false` = branch if cleared `BRBC`). -/
def brPolarity : AvrBrOp → Bool
  | .brcs | .breq | .brmi | .brlt => true
  | .brcc | .brne | .brpl | .brge => false

/-- Evaluate whether conditional branch `op` is taken under status register `sr`. -/
def evalBranchCond (op : AvrBrOp) (sr : Sreg) : Bool :=
  getSregBit sr (brSregBit op) == brPolarity op

/-- Closed AVR8 instruction subset covering ALU, skip, branch, I/O, stack, and all 32-bit ops. -/
inductive AvrInst where
  -- 16-bit (1-word) zero-operand
  | nop
  | sec
  | clc
  -- 16-bit (1-word) two-register ALU & compare
  | add   (rd rr : Nat)
  | adc   (rd rr : Nat)
  | sub   (rd rr : Nat)
  | sbc   (rd rr : Nat)
  | cp    (rd rr : Nat)
  | cpc   (rd rr : Nat)
  | mov   (rd rr : Nat)
  | eor   (rd rr : Nat)
  -- 16-bit (1-word) upper-register immediate (`rd ∈ 16..31`, `k ∈ 0..255`)
  | ldi   (rd k : Nat)
  | subi  (rd k : Nat)
  | sbci  (rd k : Nat)
  | cpi   (rd k : Nat)
  -- 16-bit (1-word) unary & stack
  | inc   (rd : Nat)
  | dec   (rd : Nat)
  | pop   (rd : Nat)
  | push  (rd : Nat)
  -- 16-bit (1-word) I/O
  | inPort  (rd a : Nat)
  | outPort (rd a : Nat)
  -- 16-bit (1-word) skip instructions
  | cpse  (rd rr : Nat)
  | sbrc  (rr b : Nat)
  | sbrs  (rr b : Nat)
  | sbic  (a b : Nat)
  | sbis  (a b : Nat)
  -- 16-bit (1-word) relative jump & conditional SREG branch
  | rjmp  (k : Int)
  | branch (op : AvrBrOp) (k : Int)
  -- 32-bit (2-word) instructions (all 4 architectural 2-word AVR8 opcodes)
  | lds   (rd addr16 : Nat)
  | sts   (rd addr16 : Nat)
  | jmp   (addr22 : Nat)
  | call  (addr22 : Nat)
  deriving DecidableEq, Repr

/-- Operand well-formedness predicate matching `zed/backend/mcu_avr8/encode.zed`. -/
def wfInst : AvrInst → Prop
  | .nop | .sec | .clc => True
  | .add rd rr | .adc rd rr | .sub rd rr | .sbc rd rr
  | .cp rd rr | .cpc rd rr | .mov rd rr | .eor rd rr | .cpse rd rr =>
      rd < 32 ∧ rr < 32
  | .ldi rd k | .subi rd k | .sbci rd k | .cpi rd k =>
      16 ≤ rd ∧ rd < 32 ∧ k < 256
  | .inc rd | .dec rd | .pop rd | .push rd =>
      rd < 32
  | .inPort rd a | .outPort rd a =>
      rd < 32 ∧ a < 64
  | .sbrc rr b | .sbrs rr b =>
      rr < 32 ∧ b < 8
  | .sbic a b | .sbis a b =>
      a < 32 ∧ b < 8
  | .rjmp k =>
      -2048 ≤ k ∧ k ≤ 2047
  | .branch _ k =>
      -64 ≤ k ∧ k ≤ 63
  | .lds rd addr16 | .sts rd addr16 =>
      rd < 32 ∧ addr16 < 65536
  | .jmp addr22 | .call addr22 =>
      addr22 < 4194304

/-- Architectural word width of an `AvrInst`: `2` for `LDS`/`STS`/`JMP`/`CALL`, `1` otherwise. -/
def instWordWidth : AvrInst → Nat
  | .lds _ _ | .sts _ _ | .jmp _ | .call _ => 2
  | _ => 1

/-- Predicate identifying skip instructions. -/
def isSkipInst : AvrInst → Bool
  | .cpse _ _ | .sbrc _ _ | .sbrs _ _ | .sbic _ _ | .sbis _ _ => true
  | _ => false

/-- Exact 16-bit first-word encoding of each `AvrInst`, matching `zed/backend/mcu_avr8/encode.zed`. -/
def encodeWord0 : AvrInst → Nat
  | .nop => 0x0000
  | .sec => 0x9408
  | .clc => 0x9488
  | .cpc rd rr => (0x01 <<< 10) ||| (((rr >>> 4) &&& 1) <<< 9) ||| (rd <<< 4) ||| (rr &&& 0xF)
  | .sbc rd rr => (0x02 <<< 10) ||| (((rr >>> 4) &&& 1) <<< 9) ||| (rd <<< 4) ||| (rr &&& 0xF)
  | .add rd rr => (0x03 <<< 10) ||| (((rr >>> 4) &&& 1) <<< 9) ||| (rd <<< 4) ||| (rr &&& 0xF)
  | .cpse rd rr => (0x04 <<< 10) ||| (((rr >>> 4) &&& 1) <<< 9) ||| (rd <<< 4) ||| (rr &&& 0xF)
  | .cp rd rr  => (0x05 <<< 10) ||| (((rr >>> 4) &&& 1) <<< 9) ||| (rd <<< 4) ||| (rr &&& 0xF)
  | .sub rd rr => (0x06 <<< 10) ||| (((rr >>> 4) &&& 1) <<< 9) ||| (rd <<< 4) ||| (rr &&& 0xF)
  | .adc rd rr => (0x07 <<< 10) ||| (((rr >>> 4) &&& 1) <<< 9) ||| (rd <<< 4) ||| (rr &&& 0xF)
  | .eor rd rr => (0x09 <<< 10) ||| (((rr >>> 4) &&& 1) <<< 9) ||| (rd <<< 4) ||| (rr &&& 0xF)
  | .mov rd rr => (0x0B <<< 10) ||| (((rr >>> 4) &&& 1) <<< 9) ||| (rd <<< 4) ||| (rr &&& 0xF)
  | .cpi rd k  => (0x03 <<< 12) ||| (((k >>> 4) &&& 0xF) <<< 8) ||| ((rd - 16) <<< 4) ||| (k &&& 0xF)
  | .sbci rd k => (0x04 <<< 12) ||| (((k >>> 4) &&& 0xF) <<< 8) ||| ((rd - 16) <<< 4) ||| (k &&& 0xF)
  | .subi rd k => (0x05 <<< 12) ||| (((k >>> 4) &&& 0xF) <<< 8) ||| ((rd - 16) <<< 4) ||| (k &&& 0xF)
  | .ldi rd k  => (0x0E <<< 12) ||| (((k >>> 4) &&& 0xF) <<< 8) ||| ((rd - 16) <<< 4) ||| (k &&& 0xF)
  | .inc rd    => 0x9403 ||| (rd <<< 4)
  | .dec rd    => 0x940A ||| (rd <<< 4)
  | .pop rd    => 0x900F ||| (rd <<< 4)
  | .push rd   => 0x920F ||| (rd <<< 4)
  | .inPort rd a => 0xB000 ||| (((a >>> 4) &&& 3) <<< 9) ||| (rd <<< 4) ||| (a &&& 0xF)
  | .outPort rd a => 0xB800 ||| (((a >>> 4) &&& 3) <<< 9) ||| (rd <<< 4) ||| (a &&& 0xF)
  | .sbrc rr b => 0xFC00 ||| (rr <<< 4) ||| (b &&& 7)
  | .sbrs rr b => 0xFE00 ||| (rr <<< 4) ||| (b &&& 7)
  | .sbic a b  => 0x9900 ||| (a <<< 3) ||| (b &&& 7)
  | .sbis a b  => 0x9B00 ||| (a <<< 3) ||| (b &&& 7)
  | .rjmp k    => 0xC000 ||| (encodeRel12 k &&& 0xFFF)
  | .branch op k =>
      let pol := if brPolarity op then 0 else 1  -- BRBS = 0xF000, BRBC = 0xF400
      0xF000 ||| (pol <<< 10) ||| ((encodeRel7 k &&& 0x7F) <<< 3) ||| (brSregBit op &&& 7)
  | .lds rd _  => 0x9000 ||| (rd <<< 4)
  | .sts rd _  => 0x9200 ||| (rd <<< 4)
  | .jmp addr22 =>
      0x940C ||| (((addr22 >>> 17) &&& 0x1F) <<< 4) ||| ((addr22 >>> 16) &&& 1)
  | .call addr22 =>
      0x940E ||| (((addr22 >>> 17) &&& 0x1F) <<< 4) ||| ((addr22 >>> 16) &&& 1)

/-- Encode an `AvrInst` into a 1-word or 2-word PROGMEM slice. -/
def encodeInst (ins : AvrInst) : List Nat :=
  match ins with
  | .lds _ addr16  => [encodeWord0 ins, addr16 % 65536]
  | .sts _ addr16  => [encodeWord0 ins, addr16 % 65536]
  | .jmp addr22    => [encodeWord0 ins, addr22 % 65536]
  | .call addr22   => [encodeWord0 ins, addr22 % 65536]
  | _              => [encodeWord0 ins]

theorem encodeInst_length (ins : AvrInst) : (encodeInst ins).length = instWordWidth ins := by
  cases ins <;> rfl

/-- Hardware AVR8 32-bit (2-word) instruction detector on the first 16-bit word `w0`.
In AVR8, an instruction is 32-bit iff its first word matches one of:
- `LDS` : `(w0 &&& 0xFE0F) == 0x9000`
- `STS` : `(w0 &&& 0xFE0F) == 0x9200`
- `JMP` : `(w0 &&& 0xFE0E) == 0x940C`
- `CALL`: `(w0 &&& 0xFE0E) == 0x940E` -/
def isTwoWordOpcode (w0 : Nat) : Bool :=
  ((w0 &&& 0xFE0F) == 0x9000) ||
  ((w0 &&& 0xFE0F) == 0x9200) ||
  ((w0 &&& 0xFE0E) == 0x940C) ||
  ((w0 &&& 0xFE0E) == 0x940E)

/-- Architectural word width decoded purely from the first 16-bit PROGMEM word `w0`. -/
def wordWidthOfOpcode (w0 : Nat) : Nat :=
  if isTwoWordOpcode w0 then 2 else 1

theorem wordWidthOfOpcode_pos (w0 : Nat) :
    wordWidthOfOpcode w0 = 1 ∨ wordWidthOfOpcode w0 = 2 := by
  unfold wordWidthOfOpcode
  cases isTwoWordOpcode w0 <;> simp

/-- Helper: any 16-bit word whose top 4 bits are not `0x9000` cannot be a 2-word opcode. -/
private theorem isTwoWordOpcode_false_of_top4_ne9 (w0 : Nat) (h : (w0 &&& 0xF000) ≠ 0x9000) :
    isTwoWordOpcode w0 = false := by
  unfold isTwoWordOpcode
  have h1 : (w0 &&& 0xFE0F) ≠ 0x9000 := by
    intro heq
    apply h
    have : ((w0 &&& 0xFE0F) &&& 0xF000) = (0x9000 &&& 0xF000) := congrArg (· &&& 0xF000) heq
    simpa [Nat.and_assoc] using this
  have h2 : (w0 &&& 0xFE0F) ≠ 0x9200 := by
    intro heq
    apply h
    have : ((w0 &&& 0xFE0F) &&& 0xF000) = (0x9200 &&& 0xF000) := congrArg (· &&& 0xF000) heq
    simpa [Nat.and_assoc] using this
  have h3 : (w0 &&& 0xFE0E) ≠ 0x940C := by
    intro heq
    apply h
    have : ((w0 &&& 0xFE0E) &&& 0xF000) = (0x940C &&& 0xF000) := congrArg (· &&& 0xF000) heq
    simpa [Nat.and_assoc] using this
  have h4 : (w0 &&& 0xFE0E) ≠ 0x940E := by
    intro heq
    apply h
    have : ((w0 &&& 0xFE0E) &&& 0xF000) = (0x940E &&& 0xF000) := congrArg (· &&& 0xF000) heq
    simpa [Nat.and_assoc] using this
  simp [h1, h2, h3, h4]

private theorem and_rd_shift4 (rd : Nat) (hrd : rd < 32) :
    (rd <<< 4) &&& 0xFE0F = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_shiftLeft]
  by_cases hi : i < 4
  · simp [Nat.not_le.mpr hi]
  · by_cases hi9 : i < 9
    · have : Nat.testBit 0xFE0F i = false := by
        have : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
      simp [this]
    · have : Nat.testBit rd (i - 4) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 32 ≤ 2 ^ (i - 4) := by
          have h5 : 5 ≤ i - 4 := by omega
          calc 32 = 2 ^ 5 := by decide
            _ ≤ 2 ^ (i - 4) := Nat.pow_le_pow_right (by decide) h5
        have hdiv : rd / 2 ^ (i - 4) = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hrd hpow)
        simp [hdiv]
      simp [this]

private theorem and_rd_shift4_jmp (rd : Nat) (hrd : rd < 32) :
    (rd <<< 4) &&& 0xFE0E = 0 := by
  have h1 := and_rd_shift4 rd hrd
  have hmask : (0xFE0F &&& 0xFE0E) = 0xFE0E := by decide
  calc (rd <<< 4) &&& 0xFE0E
      = (rd <<< 4) &&& (0xFE0F &&& 0xFE0E) := by rw [hmask]
    _ = ((rd <<< 4) &&& 0xFE0F) &&& 0xFE0E := by rw [Nat.and_assoc]
    _ = 0 &&& 0xFE0E := by rw [h1]
    _ = 0 := by decide

private theorem and_lt512_0xFE00 (x : Nat) (hx : x < 512) : x &&& 0xFE00 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < 9
  · have : Nat.testBit 0xFE00 i = false := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
             i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [this]
  · have : Nat.testBit x i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 512 ≤ 2 ^ i := by
        have h9 : 9 ≤ i := by omega
        calc 512 = 2 ^ 9 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h9
      have hdiv : x / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx hpow)
      simp [hdiv]
    simp [this]

private theorem and_lt4096_0xF000 (x : Nat) (hx : x < 4096) : x &&& 0xF000 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < 12
  · have : Nat.testBit 0xF000 i = false := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
             i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [this]
  · have : Nat.testBit x i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 4096 ≤ 2 ^ i := by
        have h12 : 12 ≤ i := by omega
        calc 4096 = 2 ^ 12 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h12
      have hdiv : x / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx hpow)
      simp [hdiv]
    simp [this]

private theorem isTwoWordOpcode_lds (rd : Nat) (hrd : rd < 32) :
    isTwoWordOpcode (0x9000 ||| (rd <<< 4)) = true := by
  unfold isTwoWordOpcode
  have h : (0x9000 ||| (rd <<< 4)) &&& 0xFE0F = 0x9000 := by
    rw [or_and_right, and_rd_shift4 rd hrd]; decide
  simp [h]

private theorem isTwoWordOpcode_sts (rd : Nat) (hrd : rd < 32) :
    isTwoWordOpcode (0x9200 ||| (rd <<< 4)) = true := by
  unfold isTwoWordOpcode
  have h : (0x9200 ||| (rd <<< 4)) &&& 0xFE0F = 0x9200 := by
    rw [or_and_right, and_rd_shift4 rd hrd]; decide
  simp [h]

private theorem isTwoWordOpcode_jmp (addr22 : Nat) :
    isTwoWordOpcode (0x940C ||| (((addr22 >>> 17) &&& 0x1F) <<< 4) ||| ((addr22 >>> 16) &&& 1)) = true := by
  unfold isTwoWordOpcode
  have hhi : ((addr22 >>> 17) &&& 0x1F) < 32 := by
    have := Nat.and_le_right (n := addr22 >>> 17) (m := 0x1F); omega
  have hb0 : ((addr22 >>> 16) &&& 1) = 0 ∨ ((addr22 >>> 16) &&& 1) = 1 := by
    have := Nat.and_le_right (n := addr22 >>> 16) (m := 1); omega
  have h1 : (0x940C ||| (((addr22 >>> 17) &&& 0x1F) <<< 4) ||| ((addr22 >>> 16) &&& 1)) &&& 0xFE0E = 0x940C := by
    rw [or_and_right, or_and_right, and_rd_shift4_jmp _ hhi]
    rcases hb0 with hb | hb <;> rw [hb] <;> decide
  rw [h1]
  simp

private theorem isTwoWordOpcode_call (addr22 : Nat) :
    isTwoWordOpcode (0x940E ||| (((addr22 >>> 17) &&& 0x1F) <<< 4) ||| ((addr22 >>> 16) &&& 1)) = true := by
  unfold isTwoWordOpcode
  have hhi : ((addr22 >>> 17) &&& 0x1F) < 32 := by
    have := Nat.and_le_right (n := addr22 >>> 17) (m := 0x1F); omega
  have hb0 : ((addr22 >>> 16) &&& 1) = 0 ∨ ((addr22 >>> 16) &&& 1) = 1 := by
    have := Nat.and_le_right (n := addr22 >>> 16) (m := 1); omega
  have h1 : (0x940E ||| (((addr22 >>> 17) &&& 0x1F) <<< 4) ||| ((addr22 >>> 16) &&& 1)) &&& 0xFE0E = 0x940E := by
    rw [or_and_right, or_and_right, and_rd_shift4_jmp _ hhi]
    rcases hb0 with hb | hb <;> rw [hb] <;> decide
  rw [h1]
  simp

private theorem isTwoWordOpcode_one_word_9xxx (base rd : Nat) (hrd : rd < 32)
    (h1 : (base &&& 0xFE0F) ≠ 0x9000)
    (h2 : (base &&& 0xFE0F) ≠ 0x9200)
    (h3 : (base &&& 0xFE0E) ≠ 0x940C)
    (h4 : (base &&& 0xFE0E) ≠ 0x940E) :
    isTwoWordOpcode (base ||| (rd <<< 4)) = false := by
  unfold isTwoWordOpcode
  have ha : (base ||| (rd <<< 4)) &&& 0xFE0F = base &&& 0xFE0F := by
    rw [or_and_right, and_rd_shift4 rd hrd, Nat.or_zero]
  have hb : (base ||| (rd <<< 4)) &&& 0xFE0E = base &&& 0xFE0E := by
    rw [or_and_right, and_rd_shift4_jmp rd hrd, Nat.or_zero]
  rw [ha, hb]
  simp [h1, h2, h3, h4]

private theorem isTwoWordOpcode_false_of_top7_ne (w0 target : Nat)
    (htop : w0 &&& 0xFE00 = target)
    (h1 : target ≠ 0x9000) (h2 : target ≠ 0x9200) (h3 : target ≠ 0x9400) :
    isTwoWordOpcode w0 = false := by
  unfold isTwoWordOpcode
  have hn1 : w0 &&& 0xFE0F ≠ 0x9000 := by
    intro heq
    have := congrArg (· &&& 0xFE00) heq
    rw [Nat.and_assoc] at this
    have hm1 : (0xFE0F &&& 0xFE00) = 0xFE00 := by decide
    have hm2 : (0x9000 &&& 0xFE00) = 0x9000 := by decide
    rw [hm1, hm2, htop] at this
    exact h1 this
  have hn2 : w0 &&& 0xFE0F ≠ 0x9200 := by
    intro heq
    have := congrArg (· &&& 0xFE00) heq
    rw [Nat.and_assoc] at this
    have hm1 : (0xFE0F &&& 0xFE00) = 0xFE00 := by decide
    have hm2 : (0x9200 &&& 0xFE00) = 0x9200 := by decide
    rw [hm1, hm2, htop] at this
    exact h2 this
  have hn3 : w0 &&& 0xFE0E ≠ 0x940C := by
    intro heq
    have := congrArg (· &&& 0xFE00) heq
    rw [Nat.and_assoc] at this
    have hm1 : (0xFE0E &&& 0xFE00) = 0xFE00 := by decide
    have hm2 : (0x940C &&& 0xFE00) = 0x9400 := by decide
    rw [hm1, hm2, htop] at this
    exact h3 this
  have hn4 : w0 &&& 0xFE0E ≠ 0x940E := by
    intro heq
    have := congrArg (· &&& 0xFE00) heq
    rw [Nat.and_assoc] at this
    have hm1 : (0xFE0E &&& 0xFE00) = 0xFE00 := by decide
    have hm2 : (0x940E &&& 0xFE00) = 0x9400 := by decide
    rw [hm1, hm2, htop] at this
    exact h3 this
  simp [hn1, hn2, hn3, hn4]

private theorem isTwoWordOpcode_sbic (a b : Nat) (ha : a < 32) :
    isTwoWordOpcode (0x9900 ||| (a <<< 3) ||| (b &&& 7)) = false := by
  apply isTwoWordOpcode_false_of_top7_ne _ 0x9800 _ (by decide) (by decide) (by decide)
  have h1 : (a <<< 3) < 512 := by rw [Nat.shiftLeft_eq]; omega
  have h2 : (b &&& 7) < 512 := by have := Nat.and_le_right (n := b) (m := 7); omega
  rw [or_and_right, or_and_right, and_lt512_0xFE00 _ h1, and_lt512_0xFE00 _ h2]
  decide

private theorem isTwoWordOpcode_sbis (a b : Nat) (ha : a < 32) :
    isTwoWordOpcode (0x9B00 ||| (a <<< 3) ||| (b &&& 7)) = false := by
  apply isTwoWordOpcode_false_of_top7_ne _ 0x9A00 _ (by decide) (by decide) (by decide)
  have h1 : (a <<< 3) < 512 := by rw [Nat.shiftLeft_eq]; omega
  have h2 : (b &&& 7) < 512 := by have := Nat.and_le_right (n := b) (m := 7); omega
  rw [or_and_right, or_and_right, and_lt512_0xFE00 _ h1, and_lt512_0xFE00 _ h2]
  decide

private theorem isTwoWordOpcode_rr (prefix6 rd rr : Nat)
    (hpre : (prefix6 <<< 10) &&& 0xF000 ≠ 0x9000)
    (hrd : rd < 32) :
    isTwoWordOpcode ((prefix6 <<< 10) ||| (((rr >>> 4) &&& 1) <<< 9) ||| (rd <<< 4) ||| (rr &&& 0xF)) = false := by
  apply isTwoWordOpcode_false_of_top4_ne9
  have hlt1 : (((rr >>> 4) &&& 1) <<< 9) < 4096 := by
    have := Nat.and_le_right (n := rr >>> 4) (m := 1); rw [Nat.shiftLeft_eq]; omega
  have hlt2 : (rd <<< 4) < 4096 := by rw [Nat.shiftLeft_eq]; omega
  have hlt3 : (rr &&& 0xF) < 4096 := by
    have := Nat.and_le_right (n := rr) (m := 0xF); omega
  rw [or_and_right, or_and_right, or_and_right]
  rw [and_lt4096_0xF000 _ hlt1, and_lt4096_0xF000 _ hlt2, and_lt4096_0xF000 _ hlt3]
  simpa [Nat.or_zero] using hpre

private theorem isTwoWordOpcode_imm (prefix4 rd k : Nat)
    (hpre : (prefix4 <<< 12) &&& 0xF000 ≠ 0x9000)
    (hrd : 16 ≤ rd ∧ rd < 32) :
    isTwoWordOpcode ((prefix4 <<< 12) ||| (((k >>> 4) &&& 0xF) <<< 8) ||| ((rd - 16) <<< 4) ||| (k &&& 0xF)) = false := by
  apply isTwoWordOpcode_false_of_top4_ne9
  have hlt1 : (((k >>> 4) &&& 0xF) <<< 8) < 4096 := by
    have := Nat.and_le_right (n := k >>> 4) (m := 0xF); rw [Nat.shiftLeft_eq]; omega
  have hlt2 : ((rd - 16) <<< 4) < 4096 := by rw [Nat.shiftLeft_eq]; omega
  have hlt3 : (k &&& 0xF) < 4096 := by
    have := Nat.and_le_right (n := k) (m := 0xF); omega
  rw [or_and_right, or_and_right, or_and_right]
  rw [and_lt4096_0xF000 _ hlt1, and_lt4096_0xF000 _ hlt2, and_lt4096_0xF000 _ hlt3]
  simpa [Nat.or_zero] using hpre

/-- **Encoder–Classifier Exactness Theorem**: For every well-formed `AvrInst`, the hardware
16-bit first-word detector `wordWidthOfOpcode (encodeWord0 ins)` returns the exact architectural
instruction word width `instWordWidth ins` (`1` or `2`). -/
theorem wordWidthOfOpcode_encodeWord0_sound (ins : AvrInst) (hwf : wfInst ins) :
    wordWidthOfOpcode (encodeWord0 ins) = instWordWidth ins := by
  unfold wordWidthOfOpcode
  cases ins with
  | nop => rfl
  | sec => rfl
  | clc => rfl
  | add rd rr =>
      have h : isTwoWordOpcode (encodeWord0 (.add rd rr)) = false :=
        isTwoWordOpcode_rr 0x03 rd rr (by decide) hwf.1
      rw [h]; rfl
  | adc rd rr =>
      have h : isTwoWordOpcode (encodeWord0 (.adc rd rr)) = false :=
        isTwoWordOpcode_rr 0x07 rd rr (by decide) hwf.1
      rw [h]; rfl
  | sub rd rr =>
      have h : isTwoWordOpcode (encodeWord0 (.sub rd rr)) = false :=
        isTwoWordOpcode_rr 0x06 rd rr (by decide) hwf.1
      rw [h]; rfl
  | sbc rd rr =>
      have h : isTwoWordOpcode (encodeWord0 (.sbc rd rr)) = false :=
        isTwoWordOpcode_rr 0x02 rd rr (by decide) hwf.1
      rw [h]; rfl
  | cp rd rr =>
      have h : isTwoWordOpcode (encodeWord0 (.cp rd rr)) = false :=
        isTwoWordOpcode_rr 0x05 rd rr (by decide) hwf.1
      rw [h]; rfl
  | cpc rd rr =>
      have h : isTwoWordOpcode (encodeWord0 (.cpc rd rr)) = false :=
        isTwoWordOpcode_rr 0x01 rd rr (by decide) hwf.1
      rw [h]; rfl
  | mov rd rr =>
      have h : isTwoWordOpcode (encodeWord0 (.mov rd rr)) = false :=
        isTwoWordOpcode_rr 0x0B rd rr (by decide) hwf.1
      rw [h]; rfl
  | eor rd rr =>
      have h : isTwoWordOpcode (encodeWord0 (.eor rd rr)) = false :=
        isTwoWordOpcode_rr 0x09 rd rr (by decide) hwf.1
      rw [h]; rfl
  | cpse rd rr =>
      have h : isTwoWordOpcode (encodeWord0 (.cpse rd rr)) = false :=
        isTwoWordOpcode_rr 0x04 rd rr (by decide) hwf.1
      rw [h]; rfl
  | ldi rd k =>
      have h : isTwoWordOpcode (encodeWord0 (.ldi rd k)) = false :=
        isTwoWordOpcode_imm 0x0E rd k (by decide) ⟨hwf.1, hwf.2.1⟩
      rw [h]; rfl
  | subi rd k =>
      have h : isTwoWordOpcode (encodeWord0 (.subi rd k)) = false :=
        isTwoWordOpcode_imm 0x05 rd k (by decide) ⟨hwf.1, hwf.2.1⟩
      rw [h]; rfl
  | sbci rd k =>
      have h : isTwoWordOpcode (encodeWord0 (.sbci rd k)) = false :=
        isTwoWordOpcode_imm 0x04 rd k (by decide) ⟨hwf.1, hwf.2.1⟩
      rw [h]; rfl
  | cpi rd k =>
      have h : isTwoWordOpcode (encodeWord0 (.cpi rd k)) = false :=
        isTwoWordOpcode_imm 0x03 rd k (by decide) ⟨hwf.1, hwf.2.1⟩
      rw [h]; rfl
  | inc rd =>
      have h : isTwoWordOpcode (encodeWord0 (.inc rd)) = false :=
        isTwoWordOpcode_one_word_9xxx 0x9403 rd hwf (by decide) (by decide) (by decide) (by decide)
      rw [h]; rfl
  | dec rd =>
      have h : isTwoWordOpcode (encodeWord0 (.dec rd)) = false :=
        isTwoWordOpcode_one_word_9xxx 0x940A rd hwf (by decide) (by decide) (by decide) (by decide)
      rw [h]; rfl
  | pop rd =>
      have h : isTwoWordOpcode (encodeWord0 (.pop rd)) = false :=
        isTwoWordOpcode_one_word_9xxx 0x900F rd hwf (by decide) (by decide) (by decide) (by decide)
      rw [h]; rfl
  | push rd =>
      have h : isTwoWordOpcode (encodeWord0 (.push rd)) = false :=
        isTwoWordOpcode_one_word_9xxx 0x920F rd hwf (by decide) (by decide) (by decide) (by decide)
      rw [h]; rfl
  | inPort rd a =>
      have h : isTwoWordOpcode (encodeWord0 (.inPort rd a)) = false := by
        simp only [encodeWord0]
        apply isTwoWordOpcode_false_of_top4_ne9
        have h1 : (((a >>> 4) &&& 3) <<< 9) < 4096 := by
          have := Nat.and_le_right (n := a >>> 4) (m := 3); rw [Nat.shiftLeft_eq]; omega
        have h2 : (rd <<< 4) < 4096 := by rw [Nat.shiftLeft_eq]; have := hwf.1; omega
        have h3 : (a &&& 0xF) < 4096 := by have := Nat.and_le_right (n := a) (m := 0xF); omega
        rw [or_and_right, or_and_right, or_and_right]
        rw [and_lt4096_0xF000 _ h1, and_lt4096_0xF000 _ h2, and_lt4096_0xF000 _ h3]
        decide
      rw [h]; rfl
  | outPort rd a =>
      have h : isTwoWordOpcode (encodeWord0 (.outPort rd a)) = false := by
        simp only [encodeWord0]
        apply isTwoWordOpcode_false_of_top4_ne9
        have h1 : (((a >>> 4) &&& 3) <<< 9) < 4096 := by
          have := Nat.and_le_right (n := a >>> 4) (m := 3); rw [Nat.shiftLeft_eq]; omega
        have h2 : (rd <<< 4) < 4096 := by rw [Nat.shiftLeft_eq]; have := hwf.1; omega
        have h3 : (a &&& 0xF) < 4096 := by have := Nat.and_le_right (n := a) (m := 0xF); omega
        rw [or_and_right, or_and_right, or_and_right]
        rw [and_lt4096_0xF000 _ h1, and_lt4096_0xF000 _ h2, and_lt4096_0xF000 _ h3]
        decide
      rw [h]; rfl
  | sbrc rr b =>
      have h : isTwoWordOpcode (encodeWord0 (.sbrc rr b)) = false := by
        simp only [encodeWord0]
        apply isTwoWordOpcode_false_of_top4_ne9
        have h1 : (rr <<< 4) < 4096 := by rw [Nat.shiftLeft_eq]; have := hwf.1; omega
        have h2 : (b &&& 7) < 4096 := by have := Nat.and_le_right (n := b) (m := 7); omega
        rw [or_and_right, or_and_right]
        rw [and_lt4096_0xF000 _ h1, and_lt4096_0xF000 _ h2]
        decide
      rw [h]; rfl
  | sbrs rr b =>
      have h : isTwoWordOpcode (encodeWord0 (.sbrs rr b)) = false := by
        simp only [encodeWord0]
        apply isTwoWordOpcode_false_of_top4_ne9
        have h1 : (rr <<< 4) < 4096 := by rw [Nat.shiftLeft_eq]; have := hwf.1; omega
        have h2 : (b &&& 7) < 4096 := by have := Nat.and_le_right (n := b) (m := 7); omega
        rw [or_and_right, or_and_right]
        rw [and_lt4096_0xF000 _ h1, and_lt4096_0xF000 _ h2]
        decide
      rw [h]; rfl
  | sbic a b =>
      have h : isTwoWordOpcode (encodeWord0 (.sbic a b)) = false :=
        isTwoWordOpcode_sbic a b hwf.1
      rw [h]; rfl
  | sbis a b =>
      have h : isTwoWordOpcode (encodeWord0 (.sbis a b)) = false :=
        isTwoWordOpcode_sbis a b hwf.1
      rw [h]; rfl
  | rjmp k =>
      have h : isTwoWordOpcode (encodeWord0 (.rjmp k)) = false := by
        simp only [encodeWord0]
        apply isTwoWordOpcode_false_of_top4_ne9
        have h1 : (encodeRel12 k &&& 0xFFF) < 4096 := by
          have := Nat.and_le_right (n := encodeRel12 k) (m := 0xFFF); omega
        rw [or_and_right, and_lt4096_0xF000 _ h1]
        decide
      rw [h]; rfl
  | branch op k =>
      have h : isTwoWordOpcode (encodeWord0 (.branch op k)) = false := by
        simp only [encodeWord0]
        apply isTwoWordOpcode_false_of_top4_ne9
        have h1 : ((if brPolarity op then 0 else 1) <<< 10) < 4096 := by
          cases brPolarity op <;> decide
        have h2 : ((encodeRel7 k &&& 0x7F) <<< 3) < 4096 := by
          have := Nat.and_le_right (n := encodeRel7 k) (m := 0x7F); rw [Nat.shiftLeft_eq]; omega
        have h3 : (brSregBit op &&& 7) < 4096 := by
          have := Nat.and_le_right (n := brSregBit op) (m := 7); omega
        rw [or_and_right, or_and_right, or_and_right]
        rw [and_lt4096_0xF000 _ h1, and_lt4096_0xF000 _ h2, and_lt4096_0xF000 _ h3]
        decide
      rw [h]; rfl
  | lds rd addr16 =>
      have h : isTwoWordOpcode (encodeWord0 (.lds rd addr16)) = true :=
        isTwoWordOpcode_lds rd hwf.1
      rw [h]; rfl
  | sts rd addr16 =>
      have h : isTwoWordOpcode (encodeWord0 (.sts rd addr16)) = true :=
        isTwoWordOpcode_sts rd hwf.1
      rw [h]; rfl
  | jmp addr22 =>
      have h : isTwoWordOpcode (encodeWord0 (.jmp addr22)) = true :=
        isTwoWordOpcode_jmp addr22
      rw [h]; rfl
  | call addr22 =>
      have h : isTwoWordOpcode (encodeWord0 (.call addr22)) = true :=
        isTwoWordOpcode_call addr22
      rw [h]; rfl

/-! ## Section 4: PROGMEM Layout, Instruction Boundaries & Harvard State Machine -/

/-- Emit a list of AVR8 instructions into a flat 16-bit PROGMEM word stream. -/
def emitProgram : List AvrInst → List Nat
  | [] => []
  | ins :: rest => encodeInst ins ++ emitProgram rest

/-- Word offset (`PC`) of instruction index `idx` inside `prog`. -/
def pcOfIdx : List AvrInst → Nat → Nat
  | [], _ => 0
  | _, 0 => 0
  | ins :: rest, n + 1 => instWordWidth ins + pcOfIdx rest n

/-- A word address `pc` is a **valid instruction boundary** of `prog` iff `pc` equals the exact
word offset of some instruction index `idx ≤ prog.length` (never mid-instruction on word `w1` of
a 32-bit `LDS`/`STS`/`JMP`/`CALL`). -/
def ValidInstructionBoundary (prog : List AvrInst) (pc : Nat) : Prop :=
  ∃ idx, idx ≤ prog.length ∧ pc = pcOfIdx prog idx

theorem pcOfIdx_zero (prog : List AvrInst) : pcOfIdx prog 0 = 0 := by
  cases prog <;> rfl

theorem emitProgram_length_eq_pcOfIdx_end (prog : List AvrInst) :
    (emitProgram prog).length = pcOfIdx prog prog.length := by
  induction prog with
  | nil => rfl
  | cons ins rest ih =>
      simp only [emitProgram, List.length_append, encodeInst_length, List.length_cons, pcOfIdx, ih]

theorem pcOfIdx_succ (prog : List AvrInst) (idx : Nat) (hidx : idx < prog.length) :
    pcOfIdx prog (idx + 1) = pcOfIdx prog idx + instWordWidth (prog[idx]'hidx) := by
  induction prog generalizing idx with
  | nil => cases hidx
  | cons ins rest ih =>
      cases idx with
      | zero =>
          simp [pcOfIdx, pcOfIdx_zero]
      | succ n =>
          have hn : n < rest.length := Nat.lt_of_succ_lt_succ hidx
          simp only [pcOfIdx, List.getElem_cons_succ]
          rw [ih n hn]
          omega

theorem emitProgram_getElem_word0 (prog : List AvrInst) (idx : Nat) (hidx : idx < prog.length) :
    (emitProgram prog)[pcOfIdx prog idx]? = some (encodeWord0 (prog[idx]'hidx)) := by
  induction prog generalizing idx with
  | nil => cases hidx
  | cons ins rest ih =>
      cases idx with
      | zero =>
          cases ins <;> simp [emitProgram, encodeInst, pcOfIdx]
      | succ n =>
          have hn : n < rest.length := Nat.lt_of_succ_lt_succ hidx
          simp only [emitProgram, pcOfIdx, List.getElem_cons_succ]
          have hlen : (encodeInst ins).length = instWordWidth ins := encodeInst_length ins
          rw [List.getElem?_append_right (by omega)]
          have hsub : instWordWidth ins + pcOfIdx rest n - (encodeInst ins).length = pcOfIdx rest n := by
            omega
          rw [hsub]
          exact ih n hn

/-- Architectural AVR8 Harvard-architecture machine state.
Notice `progmem` (16-bit Flash words) is completely separate from `sram` (8-bit data memory),
`regs` (`r0..r31`), `io` (I/O ports `0..63`), and `sreg`. -/
structure AvrState where
  progmem : List Nat       -- Harvard Flash (16-bit instruction words, read-only during execution)
  pc      : Nat            -- Word-addressed Program Counter
  regs    : Nat → Nat      -- General-purpose registers `r0..r31` (values in `0..255`)
  sram    : Nat → Nat      -- Data SRAM (byte-addressed `0..65535`, values in `0..255`)
  io      : Nat → Nat      -- I/O Register space (`0..63`, values in `0..255`)
  sreg    : Sreg           -- Status Register (`C, Z, N, V, S, H, T, I`)
  cycles  : Nat            -- Architectural cycle counter

/-- Functional update for register/SRAM/IO maps. -/
def updMap (f : Nat → Nat) (k v : Nat) : Nat → Nat :=
  fun i => if i == k then u8 v else f i

/-! ## Section 5: AVR8 SREG Hardware Gate Equations & Arithmetic Soundness -/

/-- AVR8 hardware Carry flag equation for `ADD` / `ADC`:
`C = (Rd7 ∧ Rr7) ∨ (Rr7 ∧ ¬R7) ∨ (¬R7 ∧ Rd7)`. -/
def avrAddCarry (rd rr r : Nat) : Bool :=
  let d7 := bitAt (u8 rd) 7
  let s7 := bitAt (u8 rr) 7
  let r7 := bitAt (u8 r) 7
  (d7 && s7) || (s7 && !r7) || (!r7 && d7)

/-- AVR8 hardware Two's-Complement Overflow flag equation for `ADD` / `ADC`:
`V = (Rd7 ∧ Rr7 ∧ ¬R7) ∨ (¬Rd7 ∧ ¬Rr7 ∧ R7)`. -/
def avrAddOverflow (rd rr r : Nat) : Bool :=
  let d7 := bitAt (u8 rd) 7
  let s7 := bitAt (u8 rr) 7
  let r7 := bitAt (u8 r) 7
  (d7 && s7 && !r7) || (!d7 && !s7 && r7)

/-- AVR8 hardware Half-Carry flag equation for `ADD` / `ADC`:
`H = (Rd3 ∧ Rr3) ∨ (Rr3 ∧ ¬R3) ∨ (¬R3 ∧ Rd3)`. -/
def avrAddHalfCarry (rd rr r : Nat) : Bool :=
  let d3 := bitAt (u8 rd) 3
  let s3 := bitAt (u8 rr) 3
  let r3 := bitAt (u8 r) 3
  (d3 && s3) || (s3 && !r3) || (!r3 && d3)

/-- Compute updated `Sreg` and 8-bit result for `ADD` (`cin = false`) or `ADC` (`cin = sr.c`). -/
def execAddFlags (rd rr : Nat) (cin : Bool) (sr : Sreg) : Nat × Sreg :=
  let d := u8 rd
  let s := u8 rr
  let res := u8 (d + s + b2n cin)
  let c' := avrAddCarry d s res
  let v' := avrAddOverflow d s res
  let n' := bitAt res 7
  let s' := bxor n' v'
  let z' := res == 0
  let h' := avrAddHalfCarry d s res
  (res, { sr with c := c', z := z', n := n', v := v', s := s', h := h' })

/-- AVR8 hardware Borrow/Carry flag equation for `SUB` / `SUBI` / `CP` / `CPI` / `SBC` / `SBCI` / `CPC`:
`C = (¬Rd7 ∧ Rr7) ∨ (Rr7 ∧ R7) ∨ (R7 ∧ ¬Rd7)`. -/
def avrSubCarry (rd rr r : Nat) : Bool :=
  let d7 := bitAt (u8 rd) 7
  let s7 := bitAt (u8 rr) 7
  let r7 := bitAt (u8 r) 7
  (!d7 && s7) || (s7 && r7) || (r7 && !d7)

/-- AVR8 hardware Two's-Complement Overflow flag equation for subtraction/compare:
`V = (Rd7 ∧ ¬Rr7 ∧ ¬R7) ∨ (¬Rd7 ∧ Rr7 ∧ R7)`. -/
def avrSubOverflow (rd rr r : Nat) : Bool :=
  let d7 := bitAt (u8 rd) 7
  let s7 := bitAt (u8 rr) 7
  let r7 := bitAt (u8 r) 7
  (d7 && !s7 && !r7) || (!d7 && s7 && r7)

/-- Compute updated `Sreg` and 8-bit result for `SUB` / `SUBI` / `CP` / `CPI` (non-sticky `Z`). -/
def execSubFlags (rd rr : Nat) (sr : Sreg) : Nat × Sreg :=
  let d := u8 rd
  let s := u8 rr
  let res := u8 (d + 256 - s)
  let c' := avrSubCarry d s res
  let v' := avrSubOverflow d s res
  let n' := bitAt res 7
  let s' := bxor n' v'
  let z' := res == 0
  (res, { sr with c := c', z := z', n := n', v := v', s := s' })

/-- Compute updated `Sreg` and 8-bit result for `SBC` / `SBCI` / `CPC` (carry-in + **sticky `Z`**).
Per the AVR8 ISA specification: `Z' = (res == 0) && sr.z`. -/
def execSbcFlags (rd rr : Nat) (sr : Sreg) : Nat × Sreg :=
  let d := u8 rd
  let s := u8 rr
  let res := u8 (d + 512 - s - b2n sr.c)
  let c' := avrSubCarry d s res
  let v' := avrSubOverflow d s res
  let n' := bitAt res 7
  let s' := bxor n' v'
  let z' := (res == 0) && sr.z
  (res, { sr with c := c', z := z', n := n', v := v', s := s' })

/-- **Theorem (`ADD`/`ADC` Carry Soundness)**: The AVR8 hardware gate formula `avrAddCarry` holds
iff the unsigned 8-bit sum `u8 rd + u8 rr + b2n cin` overflows `256`. -/
theorem add_carry_iff_unsigned_overflow (rd rr : Nat) (cin : Bool) :
    avrAddCarry (u8 rd) (u8 rr) (u8 (u8 rd + u8 rr + b2n cin)) = true ↔
    u8 rd + u8 rr + b2n cin ≥ 256 := by
  unfold avrAddCarry
  simp only [u8, Nat.mod_mod]
  rw [bit7_eq_ge128 (rd % 256) (by omega),
      bit7_eq_ge128 (rr % 256) (by omega),
      bit7_eq_ge128 ((rd % 256 + rr % 256 + b2n cin) % 256) (by omega)]
  cases cin <;> simp [b2n] <;> omega

/-- **Theorem (`ADD`/`ADC` Two's-Complement Overflow Soundness)**: The AVR8 hardware gate formula
`avrAddOverflow` holds iff `s8 rd + s8 rr + b2n cin` lies outside `[-128, 127]`. -/
theorem add_overflow_iff_signed_oob (rd rr : Nat) (cin : Bool) :
    avrAddOverflow (u8 rd) (u8 rr) (u8 (u8 rd + u8 rr + b2n cin)) = true ↔
    (s8 rd + s8 rr + (b2n cin : Int) < -128 ∨ s8 rd + s8 rr + (b2n cin : Int) > 127) := by
  unfold avrAddOverflow s8
  simp only [u8, Nat.mod_mod]
  rw [bit7_eq_ge128 (rd % 256) (by omega),
      bit7_eq_ge128 (rr % 256) (by omega),
      bit7_eq_ge128 ((rd % 256 + rr % 256 + b2n cin) % 256) (by omega)]
  cases cin <;> simp [b2n] <;> omega

/-- **Theorem (`ADD`/`ADC` Half-Carry Soundness)**: `avrAddHalfCarry` holds iff the low-nibble
sum `(rd % 16) + (rr % 16) + b2n cin ≥ 16`. -/
theorem add_half_carry_iff_nibble_overflow (rd rr : Nat) (cin : Bool) :
    avrAddHalfCarry (u8 rd) (u8 rr) (u8 (u8 rd + u8 rr + b2n cin)) = true ↔
    (rd % 16) + (rr % 16) + b2n cin ≥ 16 := by
  unfold avrAddHalfCarry
  simp only [u8, Nat.mod_mod]
  rw [bit3_eq_nibble_ge8, bit3_eq_nibble_ge8, bit3_eq_nibble_ge8]
  cases cin <;> simp [b2n] <;> omega

/-- **Theorem (`ADD`/`ADC` Sign Flag Soundness)**: `S = N ⊕ V` holds iff the exact mathematical
signed sum `s8 rd + s8 rr + b2n cin < 0`. -/
theorem add_sign_flag_iff_neg (rd rr : Nat) (cin : Bool) (sr : Sreg) :
    (execAddFlags rd rr cin sr).2.s = true ↔
    s8 rd + s8 rr + (b2n cin : Int) < 0 := by
  unfold execAddFlags avrAddOverflow bxor s8
  simp only [u8, Nat.mod_mod]
  rw [bit7_eq_ge128 (rd % 256) (by omega),
      bit7_eq_ge128 (rr % 256) (by omega),
      bit7_eq_ge128 ((rd % 256 + rr % 256 + b2n cin) % 256) (by omega)]
  cases cin
  · simp only [b2n, Bool.false_eq_true, ite_false]
    by_cases hd : rd % 256 ≥ 128 <;> by_cases hs : rr % 256 ≥ 128 <;>
      by_cases hr : (rd % 256 + rr % 256) % 256 ≥ 128 <;>
      simp [hd, hs] <;> omega
  · simp only [b2n, ite_true]
    by_cases hd : rd % 256 ≥ 128 <;> by_cases hs : rr % 256 ≥ 128 <;>
      by_cases hr : (rd % 256 + rr % 256 + 1) % 256 ≥ 128 <;>
      simp [hd, hs, hr] <;> omega

/-- **Theorem (`SUB`/`CP`/`SUBI`/`CPI` Borrow/Carry Soundness)**: The AVR8 hardware borrow formula
`avrSubCarry` holds iff `u8 rd < u8 rr` (unsigned less-than). -/
theorem sub_carry_iff_unsigned_lt (rd rr : Nat) :
    avrSubCarry (u8 rd) (u8 rr) (u8 (u8 rd + 256 - u8 rr)) = true ↔
    u8 rd < u8 rr := by
  unfold avrSubCarry
  simp only [u8, Nat.mod_mod]
  rw [bit7_eq_ge128 (rd % 256) (by omega),
      bit7_eq_ge128 (rr % 256) (by omega),
      bit7_eq_ge128 ((rd % 256 + 256 - rr % 256) % 256) (by omega)]
  simp; omega

/-- **Theorem (`SUB`/`CP` Two's-Complement Overflow Soundness)**: `avrSubOverflow` holds iff
`s8 rd - s8 rr` lies outside `[-128, 127]`. -/
theorem sub_overflow_iff_signed_oob (rd rr : Nat) :
    avrSubOverflow (u8 rd) (u8 rr) (u8 (u8 rd + 256 - u8 rr)) = true ↔
    (s8 rd - s8 rr < -128 ∨ s8 rd - s8 rr > 127) := by
  unfold avrSubOverflow s8
  simp only [u8, Nat.mod_mod]
  rw [bit7_eq_ge128 (rd % 256) (by omega),
      bit7_eq_ge128 (rr % 256) (by omega),
      bit7_eq_ge128 ((rd % 256 + 256 - rr % 256) % 256) (by omega)]
  simp; omega

/-- **Theorem (`SUB`/`CP` Sign Flag Soundness)**: `S = N ⊕ V` holds iff `s8 rd < s8 rr` (exact
signed 8-bit less-than, even when two's-complement overflow occurs!). -/
theorem sub_sign_flag_iff_signed_lt (rd rr : Nat) (sr : Sreg) :
    (execSubFlags rd rr sr).2.s = true ↔ s8 rd < s8 rr := by
  unfold execSubFlags avrSubOverflow bxor s8
  simp only [u8, Nat.mod_mod]
  rw [bit7_eq_ge128 (rd % 256) (by omega),
      bit7_eq_ge128 (rr % 256) (by omega),
      bit7_eq_ge128 ((rd % 256 + 256 - rr % 256) % 256) (by omega)]
  by_cases hd : rd % 256 ≥ 128 <;> by_cases hs : rr % 256 ≥ 128 <;>
    by_cases hr : (rd % 256 + 256 - rr % 256) % 256 ≥ 128 <;>
    simp [hd, hs, hr] <;> omega

/-- **Theorem (`SBC`/`CPC` Borrow/Carry Soundness)**: With carry-in `cin`, `avrSubCarry` holds
iff `u8 rd < u8 rr + b2n cin`. -/
theorem sbc_carry_iff_unsigned_lt (rd rr : Nat) (cin : Bool) :
    avrSubCarry (u8 rd) (u8 rr) (u8 (u8 rd + 512 - u8 rr - b2n cin)) = true ↔
    u8 rd < u8 rr + b2n cin := by
  unfold avrSubCarry
  simp only [u8, Nat.mod_mod]
  rw [bit7_eq_ge128 (rd % 256) (by omega),
      bit7_eq_ge128 (rr % 256) (by omega),
      bit7_eq_ge128 ((rd % 256 + 512 - rr % 256 - b2n cin) % 256) (by omega)]
  cases cin <;> simp [b2n] <;> omega

/-- **Theorem (`SBC`/`CPC` Sign Flag Soundness)**: With carry-in `cin`, `S = N ⊕ V` holds iff
`s8 rd < s8 rr + b2n cin`. -/
theorem sbc_sign_flag_iff_signed_lt (rd rr : Nat) (sr : Sreg) :
    (execSbcFlags rd rr sr).2.s = true ↔
    s8 rd < s8 rr + (b2n sr.c : Int) := by
  unfold execSbcFlags avrSubOverflow bxor s8
  simp only [u8, Nat.mod_mod]
  rw [bit7_eq_ge128 (rd % 256) (by omega),
      bit7_eq_ge128 (rr % 256) (by omega),
      bit7_eq_ge128 ((rd % 256 + 512 - rr % 256 - b2n sr.c) % 256) (by omega)]
  cases sr.c
  · simp only [b2n, Bool.false_eq_true, ite_false]
    by_cases hd : rd % 256 ≥ 128 <;> by_cases hs : rr % 256 ≥ 128 <;>
      by_cases hr : (rd % 256 + 512 - rr % 256) % 256 ≥ 128 <;>
      simp [hd, hs, hr] <;> omega
  · simp only [b2n, ite_true]
    by_cases hd : rd % 256 ≥ 128 <;> by_cases hs : rr % 256 ≥ 128 <;>
      by_cases hr : (rd % 256 + 512 - rr % 256 - 1) % 256 ≥ 128 <;>
      simp [hd, hs, hr] <;> omega

/-! ## Section 6: Conditional Branch & 16-Bit Multi-Byte Carry/Sticky-Z Chaining Soundness -/

/-- **Theorem (8-Bit `CP` + Conditional Branch Exactness)**: After `CP rd, rr`, every AVR8
conditional branch (`BREQ`, `BRNE`, `BRCS`/`BRLO`, `BRCC`/`BRSH`, `BRLT`, `BRGE`) decides the
exact mathematical relation on `u8` / `s8`. -/
theorem cp_branch_sound (rd rr : Nat) (sr : Sreg) :
    let sr' := (execSubFlags rd rr sr).2
    (evalBranchCond .breq sr' = true ↔ u8 rd = u8 rr) ∧
    (evalBranchCond .brne sr' = true ↔ u8 rd ≠ u8 rr) ∧
    (evalBranchCond .brcs sr' = true ↔ u8 rd < u8 rr) ∧
    (evalBranchCond .brcc sr' = true ↔ u8 rd ≥ u8 rr) ∧
    (evalBranchCond .brlt sr' = true ↔ s8 rd < s8 rr) ∧
    (evalBranchCond .brge sr' = true ↔ s8 rd ≥ s8 rr) := by
  have hC := sub_carry_iff_unsigned_lt rd rr
  have hS := sub_sign_flag_iff_signed_lt rd rr sr
  have hZ : ((execSubFlags rd rr sr).2.z = true) ↔ u8 rd = u8 rr := by
    unfold execSubFlags u8; simp; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [evalBranchCond, getSregBit, brSregBit, brPolarity] using hZ
  · simp [evalBranchCond, getSregBit, brSregBit, brPolarity]
    constructor
    · intro h heq; exact Bool.false_ne_true (h.symm.trans (hZ.mpr heq))
    · intro hne
      cases hz : (execSubFlags rd rr sr).2.z
      · rfl
      · exact False.elim (hne (hZ.mp hz))
  · simpa [evalBranchCond, getSregBit, brSregBit, brPolarity, execSubFlags] using hC
  · simp [evalBranchCond, getSregBit, brSregBit, brPolarity, execSubFlags]
    constructor
    · intro h
      have : ¬ (u8 rd < u8 rr) := fun hlt => Bool.false_ne_true (h.symm.trans (hC.mpr hlt))
      omega
    · intro hge
      cases hc : avrSubCarry (u8 rd) (u8 rr) (u8 (u8 rd + 256 - u8 rr))
      · rfl
      · have := hC.mp hc; omega
  · simpa [evalBranchCond, getSregBit, brSregBit, brPolarity] using hS
  · simp [evalBranchCond, getSregBit, brSregBit, brPolarity]
    constructor
    · intro h
      have : ¬ (s8 rd < s8 rr) := fun hlt => Bool.false_ne_true (h.symm.trans (hS.mpr hlt))
      omega
    · intro hge
      cases hs : (execSubFlags rd rr sr).2.s
      · rfl
      · have := hS.mp hs; omega

/-- **Theorem (16-Bit `ADD` + `ADC` Chaining Soundness)**: Executing `ADD` on low bytes followed
by `ADC` on high bytes computes the exact 16-bit sum `(a + b) % 65536` and sets final `SREG.C`
iff `a + b ≥ 65536`. -/
theorem add16_chain_sound (a b : Nat) (ha : a < 65536) (hb : b < 65536) (sr : Sreg) :
    let (rLo, sr1) := execAddFlags (lo8 a) (lo8 b) false sr
    let (rHi, sr2) := execAddFlags (hi8 a) (hi8 b) sr1.c sr1
    join16 rLo rHi = (a + b) % 65536 ∧
    (sr2.c = true ↔ a + b ≥ 65536) := by
  dsimp only
  have hc1 : (execAddFlags (lo8 a) (lo8 b) false sr).2.c = true ↔ lo8 a + lo8 b ≥ 256 := by
    have h := add_carry_iff_unsigned_overflow (lo8 a) (lo8 b) false
    simpa [execAddFlags, lo8, u8, b2n] using h
  have hc2 : (execAddFlags (hi8 a) (hi8 b) (execAddFlags (lo8 a) (lo8 b) false sr).2.c
      (execAddFlags (lo8 a) (lo8 b) false sr).2).2.c = true ↔
      hi8 a + hi8 b + b2n (execAddFlags (lo8 a) (lo8 b) false sr).2.c ≥ 256 := by
    have h := add_carry_iff_unsigned_overflow (hi8 a) (hi8 b) (execAddFlags (lo8 a) (lo8 b) false sr).2.c
    simpa [execAddFlags, hi8, u8] using h
  have hcin : b2n (execAddFlags (lo8 a) (lo8 b) false sr).2.c = (lo8 a + lo8 b) / 256 := by
    cases h : (execAddFlags (lo8 a) (lo8 b) false sr).2.c
    · have hlt : ¬ (lo8 a + lo8 b ≥ 256) := fun hge => Bool.false_ne_true (h.symm.trans (hc1.mpr hge))
      unfold b2n lo8 at *; simp; omega
    · have hge : lo8 a + lo8 b ≥ 256 := hc1.mp h
      unfold b2n lo8 at *; simp; omega
  have hlo_res : (execAddFlags (lo8 a) (lo8 b) false sr).1 = (lo8 a + lo8 b) % 256 := by
    unfold execAddFlags u8 lo8 b2n; simp
  have hhi_res : (execAddFlags (hi8 a) (hi8 b) (execAddFlags (lo8 a) (lo8 b) false sr).2.c
      (execAddFlags (lo8 a) (lo8 b) false sr).2).1 =
      (hi8 a + hi8 b + b2n (execAddFlags (lo8 a) (lo8 b) false sr).2.c) % 256 := by
    simp [execAddFlags, u8, hi8]
  constructor
  · rw [hlo_res, hhi_res, hcin]
    unfold join16 lo8 hi8
    omega
  · rw [hc2, hcin]
    unfold lo8 hi8
    omega

/-- **Theorem (16-Bit `SUB`/`CP` + `SBC`/`CPC` Chaining Soundness)**: Executing `SUB`/`CP` on
low bytes followed by `SBC`/`CPC` on high bytes computes exact 16-bit subtraction `(a - b) mod 65536`
and sets:
- `C = true ↔ a < b` (unsigned 16-bit),
- `S = true ↔ s16 a < s16 b` (signed 16-bit),
- **sticky `Z`** `= true ↔ a = b` (exact 16-bit equality!). -/
theorem sub16_chain_sound (a b : Nat) (ha : a < 65536) (hb : b < 65536) (sr : Sreg) :
    let (rLo, sr1) := execSubFlags (lo8 a) (lo8 b) sr
    let (rHi, sr2) := execSbcFlags (hi8 a) (hi8 b) sr1
    join16 rLo rHi = (a + 65536 - b) % 65536 ∧
    (sr2.c = true ↔ a < b) ∧
    (sr2.s = true ↔ s16 a < s16 b) ∧
    (sr2.z = true ↔ a = b) := by
  dsimp only
  have hc1 : (execSubFlags (lo8 a) (lo8 b) sr).2.c = true ↔ lo8 a < lo8 b := by
    have h := sub_carry_iff_unsigned_lt (lo8 a) (lo8 b)
    simpa [execSubFlags, lo8, u8] using h
  have hcin : b2n (execSubFlags (lo8 a) (lo8 b) sr).2.c = if lo8 a < lo8 b then 1 else 0 := by
    cases h : (execSubFlags (lo8 a) (lo8 b) sr).2.c
    · have hge : ¬ (lo8 a < lo8 b) := fun hlt => Bool.false_ne_true (h.symm.trans (hc1.mpr hlt))
      simp [b2n, hge]
    · have hlt : lo8 a < lo8 b := hc1.mp h
      simp [b2n, hlt]
  have hc2 : (execSbcFlags (hi8 a) (hi8 b) (execSubFlags (lo8 a) (lo8 b) sr).2).2.c = true ↔
      hi8 a < hi8 b + b2n (execSubFlags (lo8 a) (lo8 b) sr).2.c := by
    have h := sbc_carry_iff_unsigned_lt (hi8 a) (hi8 b) (execSubFlags (lo8 a) (lo8 b) sr).2.c
    simpa [execSbcFlags, hi8, u8] using h
  have hs2 : (execSbcFlags (hi8 a) (hi8 b) (execSubFlags (lo8 a) (lo8 b) sr).2).2.s = true ↔
      s8 (hi8 a) < s8 (hi8 b) + (b2n (execSubFlags (lo8 a) (lo8 b) sr).2.c : Int) := by
    exact sbc_sign_flag_iff_signed_lt (hi8 a) (hi8 b) (execSubFlags (lo8 a) (lo8 b) sr).2
  have hlo_res : (execSubFlags (lo8 a) (lo8 b) sr).1 = (lo8 a + 256 - lo8 b) % 256 := by
    simp [execSubFlags, u8, lo8]
  have hhi_res : (execSbcFlags (hi8 a) (hi8 b) (execSubFlags (lo8 a) (lo8 b) sr).2).1 =
      (hi8 a + 512 - hi8 b - b2n (execSubFlags (lo8 a) (lo8 b) sr).2.c) % 256 := by
    simp [execSbcFlags, u8, hi8]
  have hz2 : (execSbcFlags (hi8 a) (hi8 b) (execSubFlags (lo8 a) (lo8 b) sr).2).2.z = true ↔
      ((hi8 a + 512 - hi8 b - b2n (execSubFlags (lo8 a) (lo8 b) sr).2.c) % 256 = 0 ∧
       (lo8 a + 256 - lo8 b) % 256 = 0) := by
    simp [execSbcFlags, execSubFlags, u8, lo8, hi8]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hlo_res, hhi_res, hcin]
    unfold join16 lo8 hi8
    split <;> omega
  · rw [hc2, hcin]
    unfold lo8 hi8
    split <;> omega
  · rw [hs2, hcin]
    unfold s16 s8 lo8 hi8
    have ha_mod : a % 65536 = a := Nat.mod_eq_of_lt ha
    have hb_mod : b % 65536 = b := Nat.mod_eq_of_lt hb
    rw [ha_mod, hb_mod]
    by_cases h1 : a % 256 < b % 256 <;>
      by_cases h2 : a / 256 % 256 < 128 <;>
      by_cases h3 : b / 256 % 256 < 128 <;>
      by_cases h4 : a < 32768 <;>
      by_cases h5 : b < 32768 <;>
      simp [h1, h2, h3, h4, h5] <;> omega
  · rw [hz2, hcin]
    unfold lo8 hi8
    split <;> omega

/-! ## Section 7: AVR8 Skip & Step Execution Semantics (Harvard Machine) -/

/-- Evaluate the skip predicate of a skip instruction on the current `AvrState`. -/
def evalSkipCond (st : AvrState) : AvrInst → Bool
  | .cpse rd rr => u8 (st.regs rd) == u8 (st.regs rr)
  | .sbrc rr b  => !(bitAt (u8 (st.regs rr)) (b % 8))
  | .sbrs rr b  => bitAt (u8 (st.regs rr)) (b % 8)
  | .sbic a b   => !(bitAt (u8 (st.io a)) (b % 8))
  | .sbis a b   => bitAt (u8 (st.io a)) (b % 8)
  | _           => false

/-- Execute a single AVR8 instruction at `st.pc` on the Harvard machine state `st`.
For skip instructions (`CPSE`, `SBRC`, `SBRS`, `SBIC`, `SBIS`), the next PC is computed directly
from `st.progmem[st.pc + 1]?` using the hardware 16/32-bit opcode width detector
`wordWidthOfOpcode`:
- Not taken: `pc' = pc + 1` (+1 cycle)
- Taken over 1-word instruction: `pc' = pc + 2` (+2 cycles)
- Taken over 2-word instruction (`LDS`/`STS`/`JMP`/`CALL`): `pc' = pc + 3` (+3 cycles) -/
def stepInst (st : AvrState) (ins : AvrInst) : AvrState :=
  match ins with
  | .nop => { st with pc := st.pc + 1, cycles := st.cycles + 1 }
  | .sec => { st with pc := st.pc + 1, sreg := { st.sreg with c := true }, cycles := st.cycles + 1 }
  | .clc => { st with pc := st.pc + 1, sreg := { st.sreg with c := false }, cycles := st.cycles + 1 }
  | .add rd rr =>
      let (r, sr') := execAddFlags (st.regs rd) (st.regs rr) false st.sreg
      { st with pc := st.pc + 1, regs := updMap st.regs rd r, sreg := sr', cycles := st.cycles + 1 }
  | .adc rd rr =>
      let (r, sr') := execAddFlags (st.regs rd) (st.regs rr) st.sreg.c st.sreg
      { st with pc := st.pc + 1, regs := updMap st.regs rd r, sreg := sr', cycles := st.cycles + 1 }
  | .sub rd rr =>
      let (r, sr') := execSubFlags (st.regs rd) (st.regs rr) st.sreg
      { st with pc := st.pc + 1, regs := updMap st.regs rd r, sreg := sr', cycles := st.cycles + 1 }
  | .sbc rd rr =>
      let (r, sr') := execSbcFlags (st.regs rd) (st.regs rr) st.sreg
      { st with pc := st.pc + 1, regs := updMap st.regs rd r, sreg := sr', cycles := st.cycles + 1 }
  | .cp rd rr =>
      let (_, sr') := execSubFlags (st.regs rd) (st.regs rr) st.sreg
      { st with pc := st.pc + 1, sreg := sr', cycles := st.cycles + 1 }
  | .cpc rd rr =>
      let (_, sr') := execSbcFlags (st.regs rd) (st.regs rr) st.sreg
      { st with pc := st.pc + 1, sreg := sr', cycles := st.cycles + 1 }
  | .mov rd rr =>
      { st with pc := st.pc + 1, regs := updMap st.regs rd (st.regs rr), cycles := st.cycles + 1 }
  | .eor rd rr =>
      let r := u8 (u8 (st.regs rd) ^^^ u8 (st.regs rr))
      let n' := bitAt r 7
      let sr' := { st.sreg with v := false, n := n', s := n', z := r == 0 }
      { st with pc := st.pc + 1, regs := updMap st.regs rd r, sreg := sr', cycles := st.cycles + 1 }
  | .ldi rd k =>
      { st with pc := st.pc + 1, regs := updMap st.regs rd k, cycles := st.cycles + 1 }
  | .subi rd k =>
      let (r, sr') := execSubFlags (st.regs rd) k st.sreg
      { st with pc := st.pc + 1, regs := updMap st.regs rd r, sreg := sr', cycles := st.cycles + 1 }
  | .sbci rd k =>
      let (r, sr') := execSbcFlags (st.regs rd) k st.sreg
      { st with pc := st.pc + 1, regs := updMap st.regs rd r, sreg := sr', cycles := st.cycles + 1 }
  | .cpi rd k =>
      let (_, sr') := execSubFlags (st.regs rd) k st.sreg
      { st with pc := st.pc + 1, sreg := sr', cycles := st.cycles + 1 }
  | .inc rd =>
      let d := u8 (st.regs rd)
      let r := u8 (d + 1)
      let v' := r == 0x80
      let n' := bitAt r 7
      let sr' := { st.sreg with v := v', n := n', s := bxor n' v', z := r == 0 }
      { st with pc := st.pc + 1, regs := updMap st.regs rd r, sreg := sr', cycles := st.cycles + 1 }
  | .dec rd =>
      let d := u8 (st.regs rd)
      let r := u8 (d + 255)
      let v' := r == 0x7F
      let n' := bitAt r 7
      let sr' := { st.sreg with v := v', n := n', s := bxor n' v', z := r == 0 }
      { st with pc := st.pc + 1, regs := updMap st.regs rd r, sreg := sr', cycles := st.cycles + 1 }
  | .pop rd =>
      { st with pc := st.pc + 1, regs := updMap st.regs rd (st.sram 0), cycles := st.cycles + 2 }
  | .push rd =>
      { st with pc := st.pc + 1, sram := updMap st.sram 0 (st.regs rd), cycles := st.cycles + 2 }
  | .inPort rd a =>
      { st with pc := st.pc + 1, regs := updMap st.regs rd (st.io a), cycles := st.cycles + 1 }
  | .outPort rd a =>
      { st with pc := st.pc + 1, io := updMap st.io a (st.regs rd), cycles := st.cycles + 1 }
  | .cpse _ _ | .sbrc _ _ | .sbrs _ _ | .sbic _ _ | .sbis _ _ =>
      if evalSkipCond st ins then
        let nextW0 := (st.progmem[st.pc + 1]?).getD 0
        let skipW := wordWidthOfOpcode nextW0
        { st with pc := st.pc + 1 + skipW, cycles := st.cycles + 1 + skipW }
      else
        { st with pc := st.pc + 1, cycles := st.cycles + 1 }
  | .rjmp k =>
      let target := ((st.pc : Int) + 1 + k).toNat
      { st with pc := target, cycles := st.cycles + 2 }
  | .branch op k =>
      if evalBranchCond op st.sreg then
        let target := ((st.pc : Int) + 1 + k).toNat
        { st with pc := target, cycles := st.cycles + 2 }
      else
        { st with pc := st.pc + 1, cycles := st.cycles + 1 }
  | .lds rd addr16 =>
      { st with pc := st.pc + 2, regs := updMap st.regs rd (st.sram (addr16 % 65536)), cycles := st.cycles + 2 }
  | .sts rd addr16 =>
      { st with pc := st.pc + 2, sram := updMap st.sram (addr16 % 65536) (st.regs rd), cycles := st.cycles + 2 }
  | .jmp addr22 =>
      { st with pc := addr22 % 4194304, cycles := st.cycles + 3 }
  | .call addr22 =>
      { st with pc := addr22 % 4194304, cycles := st.cycles + 4 }

/-- **Theorem (Harvard PROGMEM Immutability)**: No AVR8 instruction execution step ever modifies
`progmem` (Flash). -/
theorem stepInst_preserves_progmem (st : AvrState) (ins : AvrInst) :
    (stepInst st ins).progmem = st.progmem := by
  cases ins <;> simp [stepInst] <;> split <;> rfl

/-- **Theorem (Skip State Non-Interference)**: Executing any skip instruction (`CPSE`, `SBRC`,
`SBRS`, `SBIC`, `SBIS`) leaves `regs`, `sram`, `io`, `sreg`, and `progmem` completely unchanged. -/
theorem skip_preserves_all_data_and_sreg (st : AvrState) (ins : AvrInst) (hskip : isSkipInst ins = true) :
    (stepInst st ins).regs = st.regs ∧
    (stepInst st ins).sram = st.sram ∧
    (stepInst st ins).io = st.io ∧
    (stepInst st ins).sreg = st.sreg ∧
    (stepInst st ins).progmem = st.progmem := by
  cases ins <;> simp [isSkipInst] at hskip <;> simp [stepInst] <;> split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Theorem (16/32-Bit Skip Exact PC & Cycle Advancement)**: When `st.progmem = emitProgram prog`,
`st.pc = pcOfIdx prog idx`, `prog[idx]` is a skip instruction, and `prog[idx + 1]` is a well-formed
instruction `nextIns`, executing `prog[idx]`:
- if not taken: lands at `pcOfIdx prog (idx + 1)` with `+1` cycle,
- if taken: lands at `pcOfIdx prog (idx + 2) = pc + 1 + instWordWidth nextIns` with
  `+ (1 + instWordWidth nextIns)` cycles (`+2` for 1-word, `+3` for 2-word `LDS`/`STS`/`JMP`/`CALL`). -/
theorem skip_pc_and_cycles_exact (prog : List AvrInst) (st : AvrState) (idx : Nat)
    (hpm : st.progmem = emitProgram prog)
    (hpc : st.pc = pcOfIdx prog idx)
    (hidx1 : idx + 1 < prog.length)
    (hskip : isSkipInst (prog[idx]'(by omega)) = true)
    (hwf_next : wfInst (prog[idx + 1]'hidx1)) :
    let st' := stepInst st (prog[idx]'(by omega))
    if evalSkipCond st (prog[idx]'(by omega)) then
      st'.pc = pcOfIdx prog (idx + 2) ∧
      st'.cycles = st.cycles + 1 + instWordWidth (prog[idx + 1]'hidx1)
    else
      st'.pc = pcOfIdx prog (idx + 1) ∧
      st'.cycles = st.cycles + 1 := by
  have hidx0 : idx < prog.length := by omega
  have hskip_w : instWordWidth (prog[idx]'hidx0) = 1 := by
    cases h : prog[idx]'hidx0 <;> simp [h, isSkipInst] at hskip <;> rfl
  have hpc1 : pcOfIdx prog (idx + 1) = pcOfIdx prog idx + 1 := by
    rw [pcOfIdx_succ prog idx hidx0, hskip_w]
  have hpc2 : pcOfIdx prog (idx + 2) = pcOfIdx prog idx + 1 + instWordWidth (prog[idx + 1]'hidx1) := by
    rw [pcOfIdx_succ prog (idx + 1) hidx1, hpc1]
  have hfetch : st.progmem[st.pc + 1]? = some (encodeWord0 (prog[idx + 1]'hidx1)) := by
    rw [hpm, hpc, ← hpc1]
    exact emitProgram_getElem_word0 prog (idx + 1) hidx1
  have hwidth : wordWidthOfOpcode (encodeWord0 (prog[idx + 1]'hidx1)) =
                instWordWidth (prog[idx + 1]'hidx1) :=
    wordWidthOfOpcode_encodeWord0_sound (prog[idx + 1]'hidx1) hwf_next
  have hstep_skip :
      stepInst st (prog[idx]'hidx0) =
      if evalSkipCond st (prog[idx]'hidx0) then
        let nextW0 := (st.progmem[st.pc + 1]?).getD 0
        let skipW := wordWidthOfOpcode nextW0
        { st with pc := st.pc + 1 + skipW, cycles := st.cycles + 1 + skipW }
      else
        { st with pc := st.pc + 1, cycles := st.cycles + 1 } := by
    cases h : prog[idx]'hidx0 <;> simp [h, isSkipInst] at hskip <;> rfl
  dsimp only
  rw [hstep_skip]
  by_cases hcond : evalSkipCond st (prog[idx]'hidx0) = true
  · simp only [hcond, ite_true]
    rw [hfetch, Option.getD_some, hwidth, hpc, hpc2]
    exact ⟨rfl, rfl⟩
  · simp only [hcond, hpc, hpc1]
    exact ⟨rfl, rfl⟩

/-- **Theorem (Skip Preserves Valid Instruction Boundary)**: Executing any skip instruction at a
valid instruction boundary `idx` (with a well-formed successor `prog[idx + 1]`) always lands on a
valid instruction boundary of `prog` — never mid-instruction on word `w1` of a 32-bit instruction! -/
theorem skip_preserves_valid_boundary (prog : List AvrInst) (st : AvrState) (idx : Nat)
    (hpm : st.progmem = emitProgram prog)
    (hpc : st.pc = pcOfIdx prog idx)
    (hidx1 : idx + 1 < prog.length)
    (hskip : isSkipInst (prog[idx]'(by omega)) = true)
    (hwf_next : wfInst (prog[idx + 1]'hidx1)) :
    ValidInstructionBoundary prog (stepInst st (prog[idx]'(by omega))).pc := by
  have hex := skip_pc_and_cycles_exact prog st idx hpm hpc hidx1 hskip hwf_next
  dsimp only at hex
  split at hex
  · exact ⟨idx + 2, by omega, hex.1⟩
  · exact ⟨idx + 1, by omega, hex.1⟩

/-- **Theorem (Two-Word Skip Bypasses Arbitrary Payload Word `w1`)**: When a skip condition is true
and the immediately following instruction is any 32-bit instruction (`LDS`, `STS`, `JMP`, `CALL`)
with arbitrary 16-bit payload word `w1` (even if `w1` encodes a destructive opcode), the skip
advances `pc` by `3`, bypassing both `w0` and `w1` with zero side effects on `regs`, `sram`, `io`,
`sreg`, or `progmem`. -/
theorem skip_over_two_word_bypasses_payload (prog : List AvrInst) (st : AvrState) (idx : Nat)
    (hpm : st.progmem = emitProgram prog)
    (hpc : st.pc = pcOfIdx prog idx)
    (hidx1 : idx + 1 < prog.length)
    (hskip : isSkipInst (prog[idx]'(by omega)) = true)
    (hwf_next : wfInst (prog[idx + 1]'hidx1))
    (h2w : instWordWidth (prog[idx + 1]'hidx1) = 2)
    (htaken : evalSkipCond st (prog[idx]'(by omega)) = true) :
    let st' := stepInst st (prog[idx]'(by omega))
    st'.pc = st.pc + 3 ∧
    st'.cycles = st.cycles + 3 ∧
    st'.regs = st.regs ∧
    st'.sram = st.sram ∧
    st'.io = st.io ∧
    st'.sreg = st.sreg ∧
    st'.progmem = st.progmem := by
  have hex := skip_pc_and_cycles_exact prog st idx hpm hpc hidx1 hskip hwf_next
  have hpres := skip_preserves_all_data_and_sreg st (prog[idx]'(by omega)) hskip
  have hidx0 : idx < prog.length := by omega
  have hskip_w : instWordWidth (prog[idx]'hidx0) = 1 := by
    cases h : prog[idx]'hidx0 <;> simp [h, isSkipInst] at hskip <;> rfl
  have hpc2 : pcOfIdx prog (idx + 2) = st.pc + 3 := by
    rw [pcOfIdx_succ prog (idx + 1) hidx1, pcOfIdx_succ prog idx hidx0, hskip_w, h2w, hpc]
  simp only [htaken, ite_true, h2w] at hex
  exact ⟨hex.1.trans hpc2, hex.2, hpres.1, hpres.2.1, hpres.2.2.1, hpres.2.2.2.1, hpres.2.2.2.2⟩

/-! ## Section 8: Negative-Control Counterexample / Refutation Theorems -/

/-- **Negative Control 1 (`refute_naive_one_word_skip_on_two_word_inst`)**:
A buggy AVR8 simulator/lowering that assumes every skipped instruction is 1 word (`pc' = pc + 2`)
violates `ValidInstructionBoundary` when `CPSE r16, r16` skips a 32-bit `JMP 0x0100`:
`pc = 0` → naive `pc' = 2`, which is the 16-bit payload word `w1 = 0x0100` of `JMP`, NOT a valid
instruction boundary (`0`, `1`, `3`, `4`)! -/
theorem refute_naive_one_word_skip_on_two_word_inst :
    let prog : List AvrInst := [.cpse 16 16, .jmp 0x0100, .nop]
    ¬ ValidInstructionBoundary prog 2 := by
  intro prog h
  rcases h with ⟨idx, hle, hpc⟩
  have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by
    simp [prog] at hle; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> simp [prog, pcOfIdx, instWordWidth] at hpc

/-- **Negative Control 2 (`refute_using_n_instead_of_s_for_signed_lt`)**:
Using `SREG.N` (`BRMI`) instead of `SREG.S = N ⊕ V` (`BRLT`) to test signed 8-bit `<` after `CP`
is UNSOUND. Concrete counterexample: `Rd = 0x80` (`-128`), `Rr = 0x01` (`+1`).
Mathematically `-128 < 1` is TRUE, `SREG.S = true` (`BRLT` taken), yet `SREG.N = false` (`BRMI`
not taken) because `0x80 - 0x01 = 0x7F` overflows two's-complement! -/
theorem refute_using_n_instead_of_s_for_signed_lt :
    ¬ (∀ rd rr : Nat, ∀ sr : Sreg,
        evalBranchCond .brmi (execSubFlags rd rr sr).2 = true ↔ s8 rd < s8 rr) := by
  intro h
  have hspec := h 0x80 0x01 {}
  have hlt : s8 0x80 < s8 0x01 := by decide
  have hbrmi : evalBranchCond .brmi (execSubFlags 0x80 0x01 {}).2 = false := by decide
  have htrue := hspec.mpr hlt
  rw [hbrmi] at htrue
  exact Bool.false_ne_true htrue

/-- **Negative Control 3 (`refute_non_sticky_zero_flag_in_cpc_16bit`)**:
If `CPC` used non-sticky `Z' = (res == 0)` instead of AVR8's sticky `Z' = (res == 0) && prevZ`,
then 16-bit `CP + CPC` would falsely set `Z = true` for unequal 16-bit values `a = 0x0501` and
`b = 0x0500` (equal high bytes `0x05 == 0x05`, unequal low bytes `0x01 ≠ 0x00`)! -/
theorem refute_non_sticky_zero_flag_in_cpc_16bit :
    let nonStickyZ (a b : Nat) (sr : Sreg) : Bool :=
      let sr1 := (execSubFlags (lo8 a) (lo8 b) sr).2
      let resHi := u8 (hi8 a + 512 - hi8 b - b2n sr1.c)
      resHi == 0
    ¬ (∀ a b : Nat, a < 65536 → b < 65536 → ∀ sr : Sreg,
        nonStickyZ a b sr = true ↔ a = b) := by
  intro nonStickyZ h
  have hspec := h 0x0501 0x0500 (by decide) (by decide) {}
  have hz : nonStickyZ 0x0501 0x0500 {} = true := by decide
  have heq : (0x0501 : Nat) = 0x0500 := hspec.mp hz
  exact absurd heq (by decide)

/-- **Negative Control 4 (`refute_two_word_opcode_misclassification`)**:
Confusing a 1-word `0x9xxx` opcode (`POP r16 = 0x910F` or `INC r16 = 0x9503`) with a 2-word
opcode (`LDS r16, k = 0x9100` or `JMP = 0x940C`) is refuted by exact hardware bitmask witnesses. -/
theorem refute_two_word_opcode_misclassification :
    wordWidthOfOpcode (encodeWord0 (.pop 16)) ≠ 2 ∧
    wordWidthOfOpcode (encodeWord0 (.inc 16)) ≠ 2 ∧
    wordWidthOfOpcode (encodeWord0 (.lds 16 0x0200)) ≠ 1 ∧
    wordWidthOfOpcode (encodeWord0 (.jmp 0x000100)) ≠ 1 := by
  decide

/-- **Negative Control 5 (`refute_harvard_progmem_mutation_via_sts`)**:
Refutes Von Neumann unified-memory aliasing on AVR8: executing `STS r16, 0x0000` with `r16 = 0xFF`
updates `sram 0 = 0xFF` while leaving `progmem[0]` (`0x940C`) completely untouched. -/
theorem refute_harvard_progmem_mutation_via_sts :
    let st0 : AvrState :=
      { progmem := [0x940C, 0x0010]
        pc := 0
        regs := fun r => if r == 16 then 0xFF else 0
        sram := fun _ => 0x00
        io := fun _ => 0x00
        sreg := {}
        cycles := 0 }
    let st1 := stepInst st0 (.sts 16 0x0000)
    st1.sram 0 = 0xFF ∧ st1.progmem[0]? = some 0x940C ∧ st1.progmem[0]? ≠ some 0xFF := by
  decide

/-! ## Section 9: Master Soundness Theorem & Zero-Trust Axiom Verification -/

/-- **Master Soundness Theorem (`avr8_progmem_two_word_skip_and_sreg_master_sound`)**:
Bundles all verified AVR8 Harvard-architecture 16/32-bit skip, PROGMEM isolation, and SREG
carry/overflow/sticky-Z arithmetic guarantees into one closed theorem:
1. `SREG` 8-bit pack/unpack round-trip exactness.
2. Encoder–classifier exactness (`wordWidthOfOpcode (encodeWord0 ins) = instWordWidth ins`).
3. Harvard `PROGMEM` immutability across all instructions.
4. 16/32-bit skip boundary preservation & exact `pc + 3` / `+3` cycles bypass on 2-word targets.
5. `ADD`/`ADC` unsigned carry, signed overflow, half-carry, and sign-flag soundness.
6. `SUB`/`CP` conditional branch soundness (`BREQ`/`BRNE`/`BRLO`/`BRSH`/`BRLT`/`BRGE`).
7. 16-bit multi-byte `ADD+ADC` and `SUB+SBC` (including sticky `Z`) chaining soundness.
8. 7-bit signed branch displacement round-trip exactness. -/
theorem avr8_progmem_two_word_skip_and_sreg_master_sound :
    -- (1) SREG pack/unpack round-trip
    (∀ sr : Sreg, unpackSreg (packSreg sr) = sr) ∧
    -- (2) 16/32-bit opcode width classification exactness
    (∀ ins : AvrInst, wfInst ins → wordWidthOfOpcode (encodeWord0 ins) = instWordWidth ins) ∧
    -- (3) Harvard PROGMEM immutability
    (∀ st : AvrState, ∀ ins : AvrInst, (stepInst st ins).progmem = st.progmem) ∧
    -- (4) Skip preserves valid instruction boundaries
    (∀ (prog : List AvrInst) (st : AvrState) (idx : Nat),
      st.progmem = emitProgram prog →
      st.pc = pcOfIdx prog idx →
      (hidx1 : idx + 1 < prog.length) →
      isSkipInst (prog[idx]'(by omega)) = true →
      wfInst (prog[idx + 1]'hidx1) →
      ValidInstructionBoundary prog (stepInst st (prog[idx]'(by omega))).pc) ∧
    -- (5) 8-bit ADD/ADC carry, overflow, half-carry soundness
    (∀ (rd rr : Nat) (cin : Bool),
      (avrAddCarry (u8 rd) (u8 rr) (u8 (u8 rd + u8 rr + b2n cin)) = true ↔
        u8 rd + u8 rr + b2n cin ≥ 256) ∧
      (avrAddOverflow (u8 rd) (u8 rr) (u8 (u8 rd + u8 rr + b2n cin)) = true ↔
        (s8 rd + s8 rr + (b2n cin : Int) < -128 ∨ s8 rd + s8 rr + (b2n cin : Int) > 127)) ∧
      (avrAddHalfCarry (u8 rd) (u8 rr) (u8 (u8 rd + u8 rr + b2n cin)) = true ↔
        (rd % 16) + (rr % 16) + b2n cin ≥ 16)) ∧
    -- (6) 8-bit CP + conditional branch soundness
    (∀ (rd rr : Nat) (sr : Sreg),
      let sr' := (execSubFlags rd rr sr).2
      (evalBranchCond .breq sr' = true ↔ u8 rd = u8 rr) ∧
      (evalBranchCond .brne sr' = true ↔ u8 rd ≠ u8 rr) ∧
      (evalBranchCond .brcs sr' = true ↔ u8 rd < u8 rr) ∧
      (evalBranchCond .brcc sr' = true ↔ u8 rd ≥ u8 rr) ∧
      (evalBranchCond .brlt sr' = true ↔ s8 rd < s8 rr) ∧
      (evalBranchCond .brge sr' = true ↔ s8 rd ≥ s8 rr)) ∧
    -- (7) 16-bit ADD+ADC and SUB+SBC (sticky Z) chaining soundness
    (∀ (a b : Nat), a < 65536 → b < 65536 → ∀ sr : Sreg,
      (let (rLo, sr1) := execAddFlags (lo8 a) (lo8 b) false sr
       let (rHi, sr2) := execAddFlags (hi8 a) (hi8 b) sr1.c sr1
       join16 rLo rHi = (a + b) % 65536 ∧ (sr2.c = true ↔ a + b ≥ 65536)) ∧
      (let (rLo, sr1) := execSubFlags (lo8 a) (lo8 b) sr
       let (rHi, sr2) := execSbcFlags (hi8 a) (hi8 b) sr1
       join16 rLo rHi = (a + 65536 - b) % 65536 ∧
       (sr2.c = true ↔ a < b) ∧
       (sr2.s = true ↔ s16 a < s16 b) ∧
       (sr2.z = true ↔ a = b))) ∧
    -- (8) 7-bit signed branch displacement round-trip
    (∀ k : Int, -64 ≤ k → k ≤ 63 → signExt7 (encodeRel7 k) = k) := by
  refine ⟨unpackSreg_packSreg,
          wordWidthOfOpcode_encodeWord0_sound,
          stepInst_preserves_progmem,
          fun prog st idx hpm hpc hidx1 hskip hwf =>
            skip_preserves_valid_boundary prog st idx hpm hpc hidx1 hskip hwf,
          fun rd rr cin =>
            ⟨add_carry_iff_unsigned_overflow rd rr cin,
             add_overflow_iff_signed_oob rd rr cin,
             add_half_carry_iff_nibble_overflow rd rr cin⟩,
          cp_branch_sound,
          fun a b ha hb sr =>
            ⟨add16_chain_sound a b ha hb sr, sub16_chain_sound a b ha hb sr⟩,
          signExt7_encodeRel7_roundtrip⟩

end Avr8ProgmemTwoWordSkipSound

#print axioms Avr8ProgmemTwoWordSkipSound.avr8_progmem_two_word_skip_and_sreg_master_sound
