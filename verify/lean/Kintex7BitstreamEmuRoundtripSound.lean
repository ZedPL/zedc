/-
  Wave 95 — Formal Zero-Trust Lean 4.36 Soundness Proof (`w95_lean_01_k7_emu_roundtrip`)
  Repository: ZedPL/zedc
  Module: verify/lean/Kintex7BitstreamEmuRoundtripSound.lean

  Kintex-7 `.bit` Frame Encoding/Decoding & LUT6/CARRY4/FDRE Emulator Step Equivalence:
  Formalizes and machine-proves end-to-end round-trip soundness from a synchronous
  Kintex-7 source netlist (LUT6, CARRY4, FDRE slices) through Xilinx Series-7 `.bit`
  binary container framing, UG470 Type-1/Type-2 configuration packets, 32-bit FAR
  addressing, 101-word (`3232`-bit) CRAM frames with word-50 13-bit Hamming `icap_ecc`
  and 37-bit reflected Castagnoli `CRC-32C`, back to a decoded hardware emulator,
  proving single-step and arbitrary multi-cycle trace equivalence:

    1. Big-Endian Byte/Word Codec, `.bit` Container (`magic` + TLV `'a'..'e'`),
       UG470 Type-1/Type-2 Packet Headers, and 32-bit `FAR` Addressing:
         - Exact bijections for big-endian `BitVec 32` <-> 4 `UInt8` bytes and
           list-level lifting (`beBytesToWords_wordsToBeBytes`).
         - Xilinx 13-byte sync magic + TLV `'a'..'d'` NUL-terminated string records +
           `'e'` payload container (`decodeBitContainer_encodeBitContainer`).
         - UG470 Type-1 and Type-2 packet header codecs (`decodePacketHeader_encodeType1`,
           `decodePacketHeader_encodeType2`).
         - Exact 32-bit `FarAddr` (`blockType`, `topBottom`, `row`, `col`, `minor`)
           encoding/decoding bijection (`decodeFar_encodeFar`, `encodeFar_injective`).
    2. 101-Word (`3232`-bit) CRAM Frames, Segbits, Word-50 `icap_ecc`, & `CRC-32C`:
         - `Fin 3232` <-> `Fin 101 × Fin 32` coordinate bijection.
         - Single-bit frame read/write laws (`frameGetBit_set_same`, `frameGetBit_set_other`)
           and active-high / active-low segbit polarity round-trip (`cramReadSegbit_write_same`).
         - Xilinx Series-7 word-50 13-bit Hamming SEC-DED `icap_ecc` stamping and
           verification (`verifyFrameEcc_stampFrameEcc`), plus non-interference with all
           non-ECC configuration bits (`frameGetBit_stampFrameEcc_of_nonEcc`).
         - 37-bit reflected Castagnoli `CRC-32C` (`0x82F63B78`) packet-register step.
         - Full UG470 packet-stream encoder/decoder (`encodeFrameStream` /
           `decodeFrameStream`) with Sync `0xAA995566`, `IDCODE`, `FAR`, `CMD=WCFG`,
           `FDRI`, `CRC`, and `DESYNC` tail, proving lossless CRAM recovery
           (`decodeFrameStream_encodeFrameStream`).
    3. Kintex-7 Primitive Hardware Semantics (`LUT6`, `CARRY4`, `FDRE`):
         - `LUT6` 64-bit `INIT` LSB-first evaluation (`evalLut6`) and fracturable
           `LUT6_2` (`O5`/`O6`) projection.
         - `CARRY4` 4-stage `MUXCY`/`XORCY` ripple chain with `PRECYINIT` modes
           (`cyinitPin`, `const0`, `const1`, `cinCascade`) and 4-bit adder soundness
           (`evalCarry4_add4_sound`).
         - `FDRE` synchronous flip-flop with `CE`, synchronous `R` (reset dominates CE),
           polarity inversion (`ceInv`, `rInv`), and active-low `ZINI` (`!initVal`)
           CRAM encoding (`zini_roundtrip`).
    4. Source Netlist vs. Decoded `.bit` Hardware Emulator Equivalence:
         - Complete `SliceConfig` (4 `LUT6` + 1 `CARRY4` + 4 `FDRE` + output muxes)
           and multi-slice `SourceNetlist` synchronous step semantics (`netlistInit`,
           `netlistStep`, `netlistRun`).
         - Canonical disjoint non-ECC bit-coordinate layout (`encodeSliceToFrame`,
           `decodeFrameToSlice`, proved collision-free and ECC-disjoint).
         - Master end-to-end theorems:
             * `decodeBitToEmu_encodeNetlistToBit`: full `.bit` round-trip recovers
               exact emulator configuration.
             * `emuInit_eq_netlistInit`: initial/GRESTORE state equivalence.
             * `emuStep_eq_netlistStep`: single-cycle combinational + sequential
               step equivalence.
             * `emuRun_eq_netlistRun`: arbitrary multi-cycle trace equivalence.
    5. Concrete Kernel-Verified Witness & 6 Negative-Control Fault-Injection Refutations:
         - Concrete 3-bit saturating counter (`0..7`) round-trip `.bit` witness.
         - Six sharp negative-control refutations proving bit-flip, missing `ZINI`
           inversion, bad `IDCODE`, corrupted `icap_ecc`, corrupted `.bit` magic, and
           `PRECYINIT` mismatch are all caught.

  Zero external imports. Zero `sorry`, `admit`, `axiom`, `unsafe`, `partial`,
  `implemented_by`, or `native_decide`.
  Verified under `lean --trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.Kintex7BitstreamEmuRoundtripSound

/-! =========================================================================
    SECTION 1: BIG-ENDIAN WORD CODEC, `.bit` CONTAINER, PACKETS & FAR
    ========================================================================= -/

/-- Exact Kintex-7 (`xc7k70t`) device IDCODE (`0x03647093`). -/
def K7_IDCODE_XC7K70T : BitVec 32 := 0x03647093#32

/-- Xilinx Series-7 configuration bitstream sync word (`0xAA995566`). -/
def K7_SYNC_WORD : BitVec 32 := 0xAA995566#32

/-- Xilinx Series-7 dummy pad word (`0xFFFFFFFF`). -/
def K7_DUMMY_WORD : BitVec 32 := 0xFFFFFFFF#32

/-- Xilinx Series-7 Type-1 NOOP packet word (`0x20000000`). -/
def K7_NOOP_WORD : BitVec 32 := 0x20000000#32

/-- Reflected Castagnoli CRC-32C generator polynomial (`0x82F63B78`). -/
def K7_CRC32C_POLY : BitVec 32 := 0x82F63B78#32

/-- Xilinx Series-7 configuration frame length in 32-bit words (`101` words = `3232` bits). -/
abbrev K7_FRAME_WORDS : Nat := 101

/-- Xilinx Series-7 configuration frame length in bits (`3232` bits). -/
abbrev K7_FRAME_BITS : Nat := 3232

/-- Word index storing the 13-bit Hamming SEC-DED `icap_ecc` in bits `[12:0]`. -/
abbrev K7_ECC_WORD_IDX : Nat := 50

/-- UG470 configuration register addresses (5-bit active address). -/
abbrev K7_REG_CRC : Nat := 0
abbrev K7_REG_FAR : Nat := 1
abbrev K7_REG_FDRI : Nat := 2
abbrev K7_REG_CMD : Nat := 4
abbrev K7_REG_IDCODE : Nat := 12

/-- UG470 CMD register opcodes. -/
abbrev K7_CMD_WCFG : BitVec 32 := 0x00000001#32
abbrev K7_CMD_RCRC : BitVec 32 := 0x00000007#32
abbrev K7_CMD_GRESTORE : BitVec 32 := 0x0000000A#32
abbrev K7_CMD_DESYNC : BitVec 32 := 0x0000000D#32

/-- Encode a 32-bit word into 4 big-endian bytes. -/
def wordToBeBytes (w : BitVec 32) : List UInt8 :=
  [ UInt8.ofNat ((w.toNat / 16777216) % 256),
    UInt8.ofNat ((w.toNat / 65536) % 256),
    UInt8.ofNat ((w.toNat / 256) % 256),
    UInt8.ofNat (w.toNat % 256) ]

/-- Decode 4 big-endian bytes into a 32-bit word. -/
def beBytesToWord (b0 b1 b2 b3 : UInt8) : BitVec 32 :=
  BitVec.ofNat 32 (b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat)

private theorem u8_ofNat_toNat (n : Nat) (hn : n < 256) :
    (UInt8.ofNat n).toNat = n := by
  simp [UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem beBytesToWord_wordToBeBytes (w : BitVec 32) :
    beBytesToWord
      (UInt8.ofNat ((w.toNat / 16777216) % 256))
      (UInt8.ofNat ((w.toNat / 65536) % 256))
      (UInt8.ofNat ((w.toNat / 256) % 256))
      (UInt8.ofNat (w.toNat % 256)) = w := by
  have hlt : w.toNat < 2 ^ 32 := w.isLt
  unfold beBytesToWord
  rw [u8_ofNat_toNat _ (Nat.mod_lt _ (by decide)),
      u8_ofNat_toNat _ (Nat.mod_lt _ (by decide)),
      u8_ofNat_toNat _ (Nat.mod_lt _ (by decide)),
      u8_ofNat_toNat _ (Nat.mod_lt _ (by decide))]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

theorem wordToBeBytes_beBytesToWord (b0 b1 b2 b3 : UInt8) :
    wordToBeBytes (beBytesToWord b0 b1 b2 b3) = [b0, b1, b2, b3] := by
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt
  have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt
  have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have hsum : b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat < 2 ^ 32 := by
    omega
  unfold wordToBeBytes beBytesToWord
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
  have e0 : (b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat) / 16777216 % 256 =
      b0.toNat := by omega
  have e1 : (b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat) / 65536 % 256 =
      b1.toNat := by omega
  have e2 : (b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat) / 256 % 256 =
      b2.toNat := by omega
  have e3 : (b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat) % 256 =
      b3.toNat := by omega
  rw [e0, e1, e2, e3]
  have fix : ∀ b : UInt8, UInt8.ofNat b.toNat = b := fun b => by
    cases b with
    | ofBitVec v =>
      simp [UInt8.ofNat, UInt8.toNat]
  rw [fix b0, fix b1, fix b2, fix b3]

/-- Encode a list of 32-bit words into big-endian bytes. -/
def wordsToBeBytes : List (BitVec 32) → List UInt8
  | [] => []
  | w :: ws => wordToBeBytes w ++ wordsToBeBytes ws

/-- Decode big-endian bytes (multiple of 4) into 32-bit words. -/
def beBytesToWords : List UInt8 → Option (List (BitVec 32))
  | [] => some []
  | b0 :: b1 :: b2 :: b3 :: rest =>
    match beBytesToWords rest with
    | some ws => some (beBytesToWord b0 b1 b2 b3 :: ws)
    | none => none
  | _ => none

theorem wordsToBeBytes_length (ws : List (BitVec 32)) :
    (wordsToBeBytes ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp [wordsToBeBytes, wordToBeBytes, ih]
    omega

theorem beBytesToWords_wordsToBeBytes (ws : List (BitVec 32)) :
    beBytesToWords (wordsToBeBytes ws) = some ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [wordsToBeBytes, wordToBeBytes, List.cons_append, List.nil_append,
      beBytesToWords, ih]
    rw [beBytesToWord_wordToBeBytes]

/-- Exact 13-byte Xilinx `.bit` header magic (`00 09 0F F0 0F F0 0F F0 0F F0 00 00 01`). -/
def k7BitMagic : List UInt8 :=
  [0x00, 0x09, 0x0F, 0xF0, 0x0F, 0xF0, 0x0F, 0xF0, 0x0F, 0xF0, 0x00, 0x00, 0x01]

/-- Metadata carried in the Xilinx `.bit` header TLV sections `'a'..'d'`. -/
structure BitHeaderMeta where
  design : List UInt8
  part   : List UInt8
  date   : List UInt8
  time   : List UInt8
  deriving DecidableEq, Repr

/-- Valid TLV string field: length + 1 fits in `UInt16`. -/
def TlvStrValid (s : List UInt8) : Prop :=
  s.length + 1 < 65536

/-- Valid `.bit` metadata fields `'a'..'d'`. -/
def BitHeaderMetaValid (m : BitHeaderMeta) : Prop :=
  TlvStrValid m.design ∧ TlvStrValid m.part ∧ TlvStrValid m.date ∧ TlvStrValid m.time

/-- Encode one `.bit` TLV string section: tag, 2-byte BE length (including NUL), bytes, NUL. -/
def encodeTlvStr (tag : UInt8) (s : List UInt8) : List UInt8 :=
  let n := s.length + 1
  tag :: UInt8.ofNat ((n / 256) % 256) :: UInt8.ofNat (n % 256) :: (s ++ [0x00])

/-- Decode one `.bit` TLV string section from the head of a byte stream, returning
    `(payload_without_nul, remaining_bytes)` fail-closed. -/
def decodeTlvStr (expectedTag : UInt8) : List UInt8 → Option (List UInt8 × List UInt8)
  | tag :: hi :: lo :: rest =>
    if tag != expectedTag then none
    else
      let flen := hi.toNat * 256 + lo.toNat
      if flen == 0 || rest.length < flen then none
      else
        let body := rest.take (flen - 1)
        let afterBody := rest.drop (flen - 1)
        match afterBody with
        | nul :: tail =>
          if nul == 0x00 then some (body, tail) else none
        | [] => none
  | _ => none

theorem decodeTlvStr_encodeTlvStr (tag : UInt8) (s tail : List UInt8) (h : TlvStrValid s) :
    decodeTlvStr tag (encodeTlvStr tag s ++ tail) = some (s, tail) := by
  unfold TlvStrValid at h
  unfold encodeTlvStr decodeTlvStr
  simp only [List.cons_append, List.nil_append, List.append_assoc, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]
  rw [u8_ofNat_toNat _ (Nat.mod_lt _ (by decide)),
      u8_ofNat_toNat _ (Nat.mod_lt _ (by decide))]
  have hlen : (s.length + 1) / 256 % 256 * 256 + (s.length + 1) % 256 = s.length + 1 := by omega
  rw [hlen]
  have hcond : (s.length + 1 == 0 || decide ((s ++ 0x00 :: tail).length < s.length + 1)) = false := by
    simp [List.length_append]
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel,
    List.take_left, List.drop_left, beq_self_eq_true]

/-- Encode a complete Xilinx `.bit` binary container wrapping 32-bit payload words. -/
def encodeBitContainer (metaInfo : BitHeaderMeta) (words : List (BitVec 32)) : List UInt8 :=
  let payload := wordsToBeBytes words
  let plen := BitVec.ofNat 32 payload.length
  k7BitMagic
    ++ encodeTlvStr 0x61 metaInfo.design
    ++ encodeTlvStr 0x62 metaInfo.part
    ++ encodeTlvStr 0x63 metaInfo.date
    ++ encodeTlvStr 0x64 metaInfo.time
    ++ (0x65 :: wordToBeBytes plen)
    ++ payload

/-- Strip an exact expected prefix from a byte list, returning `none` on mismatch. -/
def stripPrefix : List UInt8 → List UInt8 → Option (List UInt8)
  | [], xs => some xs
  | p :: ps, x :: xs => if p == x then stripPrefix ps xs else none
  | _ :: _, [] => none

theorem stripPrefix_append (p tail : List UInt8) :
    stripPrefix p (p ++ tail) = some tail := by
  induction p with
  | nil => rfl
  | cons b bs ih =>
    simp [stripPrefix, ih]

/-- Strictly parse and validate a Xilinx `.bit` container into metadata + 32-bit payload words. -/
def decodeBitContainer (raw : List UInt8) : Option (BitHeaderMeta × List (BitVec 32)) := do
  let r0 ← stripPrefix k7BitMagic raw
  let (d, r1) ← decodeTlvStr 0x61 r0
  let (p, r2) ← decodeTlvStr 0x62 r1
  let (dt, r3) ← decodeTlvStr 0x63 r2
  let (tm, r4) ← decodeTlvStr 0x64 r3
  match r4 with
  | tag :: b0 :: b1 :: b2 :: b3 :: payload =>
    if tag != 0x65 then none
    else
      let plen := (beBytesToWord b0 b1 b2 b3).toNat
      if payload.length != plen then none
      else
        let ws ← beBytesToWords payload
        some ({ design := d, part := p, date := dt, time := tm }, ws)
  | _ => none

theorem decodeBitContainer_encodeBitContainer
    (metaInfo : BitHeaderMeta) (words : List (BitVec 32))
    (hm : BitHeaderMetaValid metaInfo)
    (hlen : 4 * words.length < 2 ^ 32) :
    decodeBitContainer (encodeBitContainer metaInfo words) = some (metaInfo, words) := by
  rcases hm with ⟨hd, hp, hdt, htm⟩
  unfold encodeBitContainer decodeBitContainer
  simp only [List.append_assoc, bind, Option.bind, stripPrefix_append,
    decodeTlvStr_encodeTlvStr 0x61 metaInfo.design _ hd,
    decodeTlvStr_encodeTlvStr 0x62 metaInfo.part _ hp,
    decodeTlvStr_encodeTlvStr 0x63 metaInfo.date _ hdt,
    decodeTlvStr_encodeTlvStr 0x64 metaInfo.time _ htm,
    wordToBeBytes, List.cons_append, List.nil_append, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, beBytesToWord_wordToBeBytes]
  have hplen : (BitVec.ofNat 32 (wordsToBeBytes words).length).toNat = (wordsToBeBytes words).length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    rw [wordsToBeBytes_length]
    exact hlen
  rw [hplen]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beBytesToWords_wordsToBeBytes]

/-- UG470 packet opcodes: 0 = NOP, 1 = READ, 2 = WRITE, 3 = RESERVED. -/
inductive PacketOpcode where
  | nop   : PacketOpcode
  | read  : PacketOpcode
  | write : PacketOpcode
  deriving DecidableEq, Repr

def PacketOpcode.toNat : PacketOpcode → Nat
  | .nop   => 0
  | .read  => 1
  | .write => 2

def PacketOpcode.ofNat? : Nat → Option PacketOpcode
  | 0 => some .nop
  | 1 => some .read
  | 2 => some .write
  | _ => none

theorem PacketOpcode.ofNat_toNat (op : PacketOpcode) :
    PacketOpcode.ofNat? op.toNat = some op := by
  cases op <;> rfl

/-- Decoded UG470 Type-1 or Type-2 configuration packet header. -/
inductive PacketHeader where
  | type1 (op : PacketOpcode) (reg : Fin 32) (wordCount : Fin 2048)
  | type2 (op : PacketOpcode) (wordCount : BitVec 27)
  deriving DecidableEq, Repr

/-- Encode a UG470 Type-1 packet header word:
    `[31:29]=001 | [28:27]=op | [17:13]=reg | [10:0]=wordCount`. -/
def encodeType1 (op : PacketOpcode) (reg : Fin 32) (wc : Fin 2048) : BitVec 32 :=
  BitVec.ofNat 32 (1 * 536870912 + op.toNat * 134217728 + reg.val * 8192 + wc.val)

/-- Encode a UG470 Type-2 packet header word:
    `[31:29]=010 | [28:27]=op | [26:0]=wordCount`. -/
def encodeType2 (op : PacketOpcode) (wc : BitVec 27) : BitVec 32 :=
  BitVec.ofNat 32 (2 * 536870912 + op.toNat * 134217728 + wc.toNat)

/-- Strictly decode a UG470 Type-1 or Type-2 packet header from its 32-bit `Nat` value. -/
def decodePacketHeaderNat (v : Nat) : Option PacketHeader :=
  let htype := v / 536870912
  let opNat := (v / 134217728) % 4
  match PacketOpcode.ofNat? opNat with
  | none => none
  | some op =>
    if htype == 1 then
      let resHi := (v / 262144) % 512
      let reg := (v / 8192) % 32
      let resLo := (v / 2048) % 4
      let wc := v % 2048
      if resHi != 0 || resLo != 0 then none
      else some (.type1 op ⟨reg, Nat.mod_lt _ (Nat.zero_lt_succ 31)⟩
        ⟨wc, Nat.mod_lt _ (Nat.zero_lt_succ 2047)⟩)
    else if htype == 2 then
      let wc := v % 134217728
      some (.type2 op (BitVec.ofNat 27 wc))
    else none

/-- Strictly decode a UG470 Type-1 or Type-2 packet header, rejecting reserved bits. -/
def decodePacketHeader (w : BitVec 32) : Option PacketHeader :=
  decodePacketHeaderNat w.toNat

private theorem decodePacketHeaderNat_type1 (v : Nat) (op : PacketOpcode)
    (reg : Fin 32) (wc : Fin 2048)
    (h1 : v / 536870912 = 1)
    (h2 : v / 134217728 % 4 = op.toNat)
    (h3 : v / 262144 % 512 = 0)
    (h4 : v / 8192 % 32 = reg.val)
    (h5 : v / 2048 % 4 = 0)
    (h6 : v % 2048 = wc.val) :
    decodePacketHeaderNat v = some (.type1 op reg wc) := by
  unfold decodePacketHeaderNat
  simp only [h1, h2, PacketOpcode.ofNat_toNat, beq_self_eq_true, ↓reduceIte, h3, h4, h5, h6,
    bne_self_eq_false, Bool.or_self, Bool.false_eq_true]

theorem decodePacketHeader_encodeType1 (op : PacketOpcode) (reg : Fin 32) (wc : Fin 2048) :
    decodePacketHeader (encodeType1 op reg wc) = some (.type1 op reg wc) := by
  have hop : op.toNat < 3 := by cases op <;> decide
  have hreg : reg.val < 32 := reg.isLt
  have hwc : wc.val < 2048 := wc.isLt
  have hbound : 1 * 536870912 + op.toNat * 134217728 + reg.val * 8192 + wc.val < 2 ^ 32 := by
    omega
  have hv : (encodeType1 op reg wc).toNat =
      1 * 536870912 + op.toNat * 134217728 + reg.val * 8192 + wc.val := by
    unfold encodeType1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound]
  unfold decodePacketHeader
  rw [hv]
  exact decodePacketHeaderNat_type1 _ op reg wc
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem decodePacketHeaderNat_type2 (v : Nat) (op : PacketOpcode) (wc : BitVec 27)
    (h1 : v / 536870912 = 2)
    (h2 : v / 134217728 % 4 = op.toNat)
    (h3 : v % 134217728 = wc.toNat) :
    decodePacketHeaderNat v = some (.type2 op wc) := by
  unfold decodePacketHeaderNat
  simp only [h1, h2, PacketOpcode.ofNat_toNat, h3, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

theorem decodePacketHeader_encodeType2 (op : PacketOpcode) (wc : BitVec 27) :
    decodePacketHeader (encodeType2 op wc) = some (.type2 op wc) := by
  have hop : op.toNat < 3 := by cases op <;> decide
  have hwc : wc.toNat < 134217728 := wc.isLt
  have hbound : 2 * 536870912 + op.toNat * 134217728 + wc.toNat < 2 ^ 32 := by omega
  have hv : (encodeType2 op wc).toNat = 2 * 536870912 + op.toNat * 134217728 + wc.toNat := by
    unfold encodeType2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound]
  unfold decodePacketHeader
  rw [hv]
  exact decodePacketHeaderNat_type2 _ op wc (by omega) (by omega) (by omega)

/-- Exact Xilinx Series-7 32-bit Frame Address Register (`FAR`, UG470 Table 5-25):
    `[25:23]=blockType`, `[22]=topBottom`, `[21:17]=row`, `[16:7]=col`, `[6:0]=minor`. -/
structure FarAddr where
  blockType : Fin 8
  topBottom : Bool
  row       : Fin 32
  col       : Fin 1024
  minor     : Fin 128
  deriving DecidableEq, Repr

/-- Encode a `FarAddr` into a 32-bit `FAR` register value. -/
def encodeFar (f : FarAddr) : BitVec 32 :=
  let tb : Nat := if f.topBottom then 1 else 0
  BitVec.ofNat 32
    (f.blockType.val * 8388608 + tb * 4194304 + f.row.val * 131072 + f.col.val * 128 + f.minor.val)

def decodeFarNat (v : Nat) : Option FarAddr :=
  if v / 67108864 != 0 then none
  else
    some {
      blockType := ⟨(v / 8388608) % 8, Nat.mod_lt _ (Nat.zero_lt_succ 7)⟩
      topBottom := (v / 4194304) % 2 == 1
      row       := ⟨(v / 131072) % 32, Nat.mod_lt _ (Nat.zero_lt_succ 31)⟩
      col       := ⟨(v / 128) % 1024, Nat.mod_lt _ (Nat.zero_lt_succ 1023)⟩
      minor     := ⟨v % 128, Nat.mod_lt _ (Nat.zero_lt_succ 127)⟩
    }

/-- Decode a 32-bit `FAR` register value, rejecting nonzero reserved top bits `[31:26]`. -/
def decodeFar (w : BitVec 32) : Option FarAddr :=
  decodeFarNat w.toNat

private theorem decodeFarNat_eq (v : Nat) (bt : Fin 8) (tb : Bool)
    (r : Fin 32) (c : Fin 1024) (m : Fin 128)
    (h0 : v / 67108864 = 0)
    (hbt : v / 8388608 % 8 = bt.val)
    (htb : (v / 4194304 % 2 == 1) = tb)
    (hr : v / 131072 % 32 = r.val)
    (hc : v / 128 % 1024 = c.val)
    (hm : v % 128 = m.val) :
    decodeFarNat v = some ⟨bt, tb, r, c, m⟩ := by
  unfold decodeFarNat
  simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, htb]
  congr 1
  congr 1
  · exact Fin.ext hbt
  · exact Fin.ext hr
  · exact Fin.ext hc
  · exact Fin.ext hm

theorem decodeFar_encodeFar (f : FarAddr) :
    decodeFar (encodeFar f) = some f := by
  rcases f with ⟨bt, tb, r, c, m⟩
  have hbt := bt.isLt
  have hr := r.isLt
  have hc := c.isLt
  have hm := m.isLt
  cases tb
  · have hlt : bt.val * 8388608 + r.val * 131072 + c.val * 128 + m.val < 2 ^ 32 := by omega
    have hv : (encodeFar ⟨bt, false, r, c, m⟩).toNat =
        bt.val * 8388608 + r.val * 131072 + c.val * 128 + m.val := by
      unfold encodeFar
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt]
    unfold decodeFar
    rw [hv]
    apply decodeFarNat_eq _ bt false r c m
    · omega
    · omega
    · have : (bt.val * 8388608 + r.val * 131072 + c.val * 128 + m.val) / 4194304 % 2 = 0 := by omega
      rw [this]; rfl
    · omega
    · omega
    · omega
  · have hlt : bt.val * 8388608 + 4194304 + r.val * 131072 + c.val * 128 + m.val < 2 ^ 32 := by omega
    have hv : (encodeFar ⟨bt, true, r, c, m⟩).toNat =
        bt.val * 8388608 + 4194304 + r.val * 131072 + c.val * 128 + m.val := by
      unfold encodeFar
      simp only [↓reduceIte, Nat.one_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    unfold decodeFar
    rw [hv]
    apply decodeFarNat_eq _ bt true r c m
    · omega
    · omega
    · have : (bt.val * 8388608 + 4194304 + r.val * 131072 + c.val * 128 + m.val) / 4194304 % 2 = 1 := by omega
      rw [this]; rfl
    · omega
    · omega
    · omega

theorem encodeFar_injective {f1 f2 : FarAddr} (h : encodeFar f1 = encodeFar f2) : f1 = f2 := by
  have h1 := congrArg decodeFar h
  rw [decodeFar_encodeFar, decodeFar_encodeFar] at h1
  exact Option.some.inj h1

/-! =========================================================================
    SECTION 2: 101-WORD CRAM FRAMES, SEGBITS, WORD-50 ECC, CRC-32C & PACKETS
    ========================================================================= -/

/-- A 101-word (`3232`-bit) Xilinx Series-7 configuration frame. -/
abbrev Frame := Fin K7_FRAME_WORDS → BitVec 32

/-- All-zero 101-word configuration frame. -/
def zeroFrame : Frame := fun _ => 0#32

/-- Map a flat bit coordinate `0..3231` to `(wordIdx : Fin 101, bitIdx : Fin 32)`. -/
def bitCoordToWordBit (b : Fin K7_FRAME_BITS) : Fin K7_FRAME_WORDS × Fin 32 :=
  (⟨b.val / 32, by have := b.isLt; unfold K7_FRAME_BITS at this; unfold K7_FRAME_WORDS; omega⟩,
   ⟨b.val % 32, Nat.mod_lt _ (by decide)⟩)

/-- Inverse map `(wordIdx : Fin 101, bitIdx : Fin 32)` to flat bit coordinate `0..3231`. -/
def wordBitToBitCoord (w : Fin K7_FRAME_WORDS) (k : Fin 32) : Fin K7_FRAME_BITS :=
  ⟨w.val * 32 + k.val, by have hw := w.isLt; have hk := k.isLt; unfold K7_FRAME_WORDS at hw; unfold K7_FRAME_BITS; omega⟩

theorem wordBitToBitCoord_bitCoordToWordBit (b : Fin K7_FRAME_BITS) :
    let (w, k) := bitCoordToWordBit b
    wordBitToBitCoord w k = b := by
  apply Fin.ext
  dsimp [bitCoordToWordBit, wordBitToBitCoord]
  omega

theorem bitCoordToWordBit_wordBitToBitCoord (w : Fin K7_FRAME_WORDS) (k : Fin 32) :
    bitCoordToWordBit (wordBitToBitCoord w k) = (w, k) := by
  dsimp [bitCoordToWordBit, wordBitToBitCoord]
  have hw : (w.val * 32 + k.val) / 32 = w.val := by omega
  have hk : (w.val * 32 + k.val) % 32 = k.val := by omega
  congr 1 <;> apply Fin.ext <;> simp [hw, hk]

/-- Read bit `k` of a 32-bit word. -/
def wordGetBit (w : BitVec 32) (k : Fin 32) : Bool :=
  w.getLsbD k.val

/-- Set bit `k` of a 32-bit word to `v`. -/
def wordSetBit (w : BitVec 32) (k : Fin 32) (v : Bool) : BitVec 32 :=
  let mask : BitVec 32 := 1#32 <<< k.val
  if v then w ||| mask else w &&& ~~~mask

theorem wordGetBit_set_same (w : BitVec 32) (k : Fin 32) (v : Bool) :
    wordGetBit (wordSetBit w k v) k = v := by
  unfold wordGetBit wordSetBit
  cases v
  · simp [k.isLt]
  · simp [k.isLt]

theorem wordGetBit_set_other (w : BitVec 32) (k j : Fin 32) (v : Bool) (h : j ≠ k) :
    wordGetBit (wordSetBit w k v) j = wordGetBit w j := by
  have hne : j.val ≠ k.val := fun heq => h (Fin.ext heq)
  unfold wordGetBit wordSetBit
  cases v
  · simp [j.isLt]; intro _; omega
  · simp; omega

/-- Read bit `b` (`0..3231`) from a 101-word frame. -/
def frameGetBit (fr : Frame) (b : Fin K7_FRAME_BITS) : Bool :=
  let (w, k) := bitCoordToWordBit b
  wordGetBit (fr w) k

/-- Write bit `b` (`0..3231`) of a 101-word frame to `v`. -/
def frameSetBit (fr : Frame) (b : Fin K7_FRAME_BITS) (v : Bool) : Frame :=
  let (w, k) := bitCoordToWordBit b
  fun w' => if w' = w then wordSetBit (fr w) k v else fr w'

theorem frameGetBit_set_same (fr : Frame) (b : Fin K7_FRAME_BITS) (v : Bool) :
    frameGetBit (frameSetBit fr b v) b = v := by
  unfold frameGetBit frameSetBit
  dsimp only
  simp only [↓reduceIte]
  exact wordGetBit_set_same _ _ _

theorem frameGetBit_set_other (fr : Frame) (b1 b2 : Fin K7_FRAME_BITS) (v : Bool) (h : b2 ≠ b1) :
    frameGetBit (frameSetBit fr b1 v) b2 = frameGetBit fr b2 := by
  unfold frameGetBit frameSetBit
  dsimp only
  by_cases hw : (bitCoordToWordBit b2).1 = (bitCoordToWordBit b1).1
  · simp only [hw, ↓reduceIte]
    have hk : (bitCoordToWordBit b2).2 ≠ (bitCoordToWordBit b1).2 := by
      intro hkeq
      apply h
      have hpair : bitCoordToWordBit b2 = bitCoordToWordBit b1 := Prod.ext hw hkeq
      have hrec := congrArg (fun p => wordBitToBitCoord p.1 p.2) hpair
      have h1 := wordBitToBitCoord_bitCoordToWordBit b1
      have h2 := wordBitToBitCoord_bitCoordToWordBit b2
      dsimp only at h1 h2 hrec
      rw [h1, h2] at hrec
      exact hrec
    exact wordGetBit_set_other _ _ _ _ hk
  · simp only [hw, ↓reduceIte]

/-- Project X-Ray segbit coordinate: `(far, bitIndex, inverted)` where `inverted = true`
    encodes active-low configuration bits (such as Kintex-7 `ZINI`). -/
structure Segbit where
  far      : FarAddr
  bitIdx   : Fin K7_FRAME_BITS
  inverted : Bool
  deriving DecidableEq, Repr

/-- Predicate asserting a bit coordinate does not overlap word-50 ECC bits `[12:0]`. -/
def IsNonEccBit (b : Fin K7_FRAME_BITS) : Prop :=
  ¬ (b.val / 32 = K7_ECC_WORD_IDX ∧ b.val % 32 < 13)

/-- Configuration RAM mapping each `FarAddr` to a 101-word frame. -/
abbrev Cram := FarAddr → Frame

/-- All-zero CRAM. -/
def zeroCram : Cram := fun _ => zeroFrame

/-- Read logical value of a segbit from CRAM (accounting for active-low polarity). -/
def cramReadSegbit (cram : Cram) (sb : Segbit) : Bool :=
  let raw := frameGetBit (cram sb.far) sb.bitIdx
  if sb.inverted then !raw else raw

/-- Write logical value `v` to a segbit in CRAM (accounting for active-low polarity). -/
def cramWriteSegbit (cram : Cram) (sb : Segbit) (v : Bool) : Cram :=
  let raw := if sb.inverted then !v else v
  fun f => if f = sb.far then frameSetBit (cram f) sb.bitIdx raw else cram f

theorem cramReadSegbit_write_same (cram : Cram) (sb : Segbit) (v : Bool) :
    cramReadSegbit (cramWriteSegbit cram sb v) sb = v := by
  unfold cramReadSegbit cramWriteSegbit
  simp only [↓reduceIte, frameGetBit_set_same]
  cases sb.inverted <;> cases v <;> rfl

theorem cramReadSegbit_write_other (cram : Cram) (sb1 sb2 : Segbit) (v : Bool)
    (h : sb2.far ≠ sb1.far ∨ sb2.bitIdx ≠ sb1.bitIdx) :
    cramReadSegbit (cramWriteSegbit cram sb1 v) sb2 = cramReadSegbit cram sb2 := by
  unfold cramReadSegbit cramWriteSegbit
  by_cases hf : sb2.far = sb1.far
  · simp only [hf, ↓reduceIte]
    have hb : sb2.bitIdx ≠ sb1.bitIdx := by
      cases h with
      | inl hne => exact absurd hf hne
      | inr hne => exact hne
    rw [frameGetBit_set_other _ _ _ _ hb]
  · simp only [hf, ↓reduceIte]

/-- Word-50 13-bit Xilinx Series-7 Hamming SEC-DED `icap_ecc` word accumulator. -/
def icapEccWordAux (base : Nat) (masked : BitVec 32) : Nat → BitVec 32 → BitVec 32
  | 0, ecc => ecc
  | k + 1, ecc =>
    let ecc' := if masked.getLsbD k then ecc ^^^ BitVec.ofNat 32 (base + k) else ecc
    icapEccWordAux base masked k ecc'

def icapEccWord (idx : Fin K7_FRAME_WORDS) (word : BitVec 32) (ecc : BitVec 32) : BitVec 32 :=
  let base :=
    if idx.val > 37 then idx.val * 32 + 4960
    else if idx.val > 6 then idx.val * 32 + 4928
    else idx.val * 32 + 4896
  let masked := if idx.val == K7_ECC_WORD_IDX then word &&& 0xFFFFE000#32 else word
  icapEccWordAux base masked 32 ecc

def computeFrameEccAux (fr : Frame) : (n : Nat) → n ≤ K7_FRAME_WORDS → BitVec 32 → BitVec 32
  | 0, _, ecc => ecc
  | k + 1, hk, ecc =>
    let ecc' := icapEccWord ⟨k, by omega⟩ (fr ⟨k, by omega⟩) ecc
    computeFrameEccAux fr k (by omega) ecc'

def xorLow12Parity : Nat → BitVec 32 → Bool → Bool
  | 0, _, p => p
  | k + 1, raw, p => xorLow12Parity k raw (xor p (raw.getLsbD k))

/-- Compute the 13-bit word-50 Hamming SEC-DED `icap_ecc` (`bits[12:0]`) for a 101-word frame. -/
def computeFrameEcc (fr : Frame) : BitVec 32 :=
  let raw := computeFrameEccAux fr K7_FRAME_WORDS (Nat.le_refl _) 0#32
  let p12 : BitVec 32 := if xorLow12Parity 12 raw false then (1#32 <<< 12) else 0#32
  (raw &&& 0x00000FFF#32) ||| p12

/-- Stamp the computed 13-bit `icap_ecc` into bits `[12:0]` of word 50, preserving bits `[31:13]`. -/
def stampFrameEcc (fr : Frame) : Frame :=
  let ecc := computeFrameEcc fr
  fun idx =>
    if idx.val = K7_ECC_WORD_IDX then
      (fr idx &&& 0xFFFFE000#32) ||| (ecc &&& 0x00001FFF#32)
    else fr idx

/-- Verify that a 101-word frame's stored word-50 bits `[12:0]` match `computeFrameEcc`. -/
def verifyFrameEcc (fr : Frame) : Bool :=
  (fr ⟨K7_ECC_WORD_IDX, by decide⟩ &&& 0x00001FFF#32) == computeFrameEcc fr

private theorem mask_hi_lo_disj (a b : BitVec 32) :
    ((a &&& 0xFFFFE000#32) ||| (b &&& 0x00001FFF#32)) &&& 0xFFFFE000#32 = a &&& 0xFFFFE000#32 := by
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc, BitVec.and_assoc]
  have h1 : (0xFFFFE000#32 : BitVec 32) &&& 0xFFFFE000#32 = 0xFFFFE000#32 := by decide
  have h2 : (0x00001FFF#32 : BitVec 32) &&& 0xFFFFE000#32 = 0#32 := by decide
  rw [h1, h2, BitVec.and_zero, BitVec.or_zero]

private theorem mask_lo_hi_disj (a b : BitVec 32) :
    ((a &&& 0xFFFFE000#32) ||| (b &&& 0x00001FFF#32)) &&& 0x00001FFF#32 = b &&& 0x00001FFF#32 := by
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc, BitVec.and_assoc]
  have h1 : (0xFFFFE000#32 : BitVec 32) &&& 0x00001FFF#32 = 0#32 := by decide
  have h2 : (0x00001FFF#32 : BitVec 32) &&& 0x00001FFF#32 = 0x00001FFF#32 := by decide
  rw [h1, h2, BitVec.and_zero, BitVec.zero_or]

private theorem computeFrameEccAux_stamp_eq (fr : Frame) (n : Nat) (hn : n ≤ K7_FRAME_WORDS)
    (ecc : BitVec 32) :
    computeFrameEccAux (stampFrameEcc fr) n hn ecc = computeFrameEccAux fr n hn ecc := by
  induction n generalizing ecc with
  | zero => rfl
  | succ k ih =>
    unfold computeFrameEccAux
    have hword : icapEccWord ⟨k, by omega⟩ (stampFrameEcc fr ⟨k, by omega⟩) ecc =
        icapEccWord ⟨k, by omega⟩ (fr ⟨k, by omega⟩) ecc := by
      unfold icapEccWord stampFrameEcc
      by_cases hk : k = K7_ECC_WORD_IDX
      · simp only [hk, beq_self_eq_true, ↓reduceIte]
        rw [mask_hi_lo_disj]
      · simp [hk]
    rw [hword]
    exact ih (by omega) _

theorem computeFrameEcc_stampFrameEcc (fr : Frame) :
    computeFrameEcc (stampFrameEcc fr) = computeFrameEcc fr := by
  unfold computeFrameEcc
  rw [computeFrameEccAux_stamp_eq]

private theorem computeFrameEcc_mask13 (fr : Frame) :
    computeFrameEcc fr &&& 0x00001FFF#32 = computeFrameEcc fr := by
  unfold computeFrameEcc
  dsimp only
  have h12 : (0x00000FFF#32 : BitVec 32) &&& 0x00001FFF#32 = 0x00000FFF#32 := by decide
  have hp12 : ((1#32 : BitVec 32) <<< 12) &&& 0x00001FFF#32 = (1#32 : BitVec 32) <<< 12 := by decide
  split
  · simp only [BitVec.and_or_distrib_right, BitVec.and_assoc, h12, hp12]
  · simp only [BitVec.or_zero, BitVec.and_assoc, h12]

/-- Stamping word-50 `icap_ecc` onto any 101-word frame always passes `verifyFrameEcc`. -/
theorem verifyFrameEcc_stampFrameEcc (fr : Frame) :
    verifyFrameEcc (stampFrameEcc fr) = true := by
  unfold verifyFrameEcc
  rw [computeFrameEcc_stampFrameEcc]
  unfold stampFrameEcc
  simp only [↓reduceIte]
  rw [mask_lo_hi_disj, computeFrameEcc_mask13, beq_self_eq_true]

private theorem hiMask_bit_ge13 (m : Fin 32) (h : 13 ≤ m.val) :
    (0xFFFFE000#32 : BitVec 32).getLsbD m.val = true := by
  revert m h; decide

private theorem loMask_bit_ge13 (m : Fin 32) (h : 13 ≤ m.val) :
    (0x00001FFF#32 : BitVec 32).getLsbD m.val = false := by
  revert m h; decide

/-- Stamping word-50 `icap_ecc` never alters any non-ECC configuration bit. -/
theorem frameGetBit_stampFrameEcc_of_nonEcc (fr : Frame) (b : Fin K7_FRAME_BITS)
    (h : IsNonEccBit b) :
    frameGetBit (stampFrameEcc fr) b = frameGetBit fr b := by
  unfold frameGetBit stampFrameEcc bitCoordToWordBit wordGetBit
  dsimp only
  by_cases hw : b.val / 32 = K7_ECC_WORD_IDX
  · simp only [hw, ↓reduceIte]
    have hk : ¬ (b.val % 32 < 13) := fun hlt => h ⟨hw, hlt⟩
    have hge : 13 ≤ b.val % 32 := by omega
    have hbitHi := hiMask_bit_ge13 ⟨b.val % 32, Nat.mod_lt _ (by decide)⟩ hge
    have hbitLo := loMask_bit_ge13 ⟨b.val % 32, Nat.mod_lt _ (by decide)⟩ hge
    simp [BitVec.getLsbD_or, BitVec.getLsbD_and, hbitHi, hbitLo]
  · simp only [hw, ↓reduceIte]

/-- Reflected 37-bit Castagnoli `CRC-32C` register write step (`0x82F63B78`). -/
def crc32cStepBits (val37 : BitVec 37) : Nat → BitVec 32 → BitVec 32
  | 0, c => c
  | k + 1, c =>
    let idx := 36 - k
    let bitIn := val37.getLsbD idx
    let c0 := c.getLsbD 0
    let shifted := c >>> 1
    let c' := if xor c0 bitIn then shifted ^^^ K7_CRC32C_POLY else shifted
    crc32cStepBits val37 k c'

def crc32cStep37 (crc : BitVec 32) (reg : Fin 32) (data : BitVec 32) : BitVec 32 :=
  let val37 : BitVec 37 := BitVec.ofNat 37 (data.toNat + reg.val * 4294967296)
  crc32cStepBits val37 37 crc

/-- Convert a 101-word `Frame` into an explicit 101-element list of `BitVec 32`. -/
def frameToList (fr : Frame) : List (BitVec 32) :=
  List.ofFn fr

/-- Reconstruct a 101-word `Frame` from an explicit list of length 101. -/
def listToFrame? (ws : List (BitVec 32)) : Option Frame :=
  if h : ws.length = K7_FRAME_WORDS then
    some (fun i => ws[i.val]'(by omega))
  else none

theorem frameToList_length (fr : Frame) : (frameToList fr).length = K7_FRAME_WORDS := by
  unfold frameToList
  exact List.length_ofFn

theorem listToFrame_frameToList (fr : Frame) :
    listToFrame? (frameToList fr) = some fr := by
  unfold listToFrame?
  have hlen : (frameToList fr).length = K7_FRAME_WORDS := frameToList_length fr
  simp only [hlen, ↓reduceDIte]
  congr 1
  funext i
  simp only [frameToList, List.getElem_ofFn]

/-- A `(FarAddr, Frame)` entry to be serialized into the UG470 `.bit` packet stream. -/
structure FrameEntry where
  far   : FarAddr
  frame : Frame

/-- Encode one frame packet: Type-1 `FAR` write + Type-1 `CMD=WCFG` + Type-1 `FDRI` (101 words)
    with word-50 `icap_ecc` stamped. -/
def encodeFramePacket (e : FrameEntry) : List (BitVec 32) :=
  let stamped := stampFrameEcc e.frame
  [ encodeType1 .write ⟨K7_REG_FAR, by decide⟩ ⟨1, by decide⟩,
    encodeFar e.far,
    encodeType1 .write ⟨K7_REG_CMD, by decide⟩ ⟨1, by decide⟩,
    K7_CMD_WCFG,
    encodeType1 .write ⟨K7_REG_FDRI, by decide⟩ ⟨K7_FRAME_WORDS, by decide⟩ ]
  ++ frameToList stamped

/-- Update CRC-32C across a frame packet's register writes. -/
def crcUpdateList (crc : BitVec 32) (reg : Fin 32) : List (BitVec 32) → BitVec 32
  | [] => crc
  | w :: ws => crcUpdateList (crc32cStep37 crc reg w) reg ws

/-- Compute running CRC-32C across a list of `FrameEntry` packets after `IDCODE`. -/
def computeStreamCrc (idcode : BitVec 32) (entries : List FrameEntry) : BitVec 32 :=
  let c0 := crc32cStep37 0#32 ⟨K7_REG_IDCODE, by decide⟩ idcode
  entries.foldl (fun c e =>
    let c1 := crc32cStep37 c ⟨K7_REG_FAR, by decide⟩ (encodeFar e.far)
    let c2 := crc32cStep37 c1 ⟨K7_REG_CMD, by decide⟩ K7_CMD_WCFG
    crcUpdateList c2 ⟨K7_REG_FDRI, by decide⟩ (frameToList (stampFrameEcc e.frame))
  ) c0

/-- Encode a complete UG470 Kintex-7 configuration packet stream:
    Dummy + Sync + `CMD=RCRC` + `IDCODE` + frame packets + `CRC` check + `CMD=GRESTORE` + `CMD=DESYNC`. -/
def encodeFrameStream (idcode : BitVec 32) (entries : List FrameEntry) : List (BitVec 32) :=
  let body := (entries.map encodeFramePacket).flatten
  let finalCrc := computeStreamCrc idcode entries
  [ K7_DUMMY_WORD,
    K7_SYNC_WORD,
    encodeType1 .write ⟨K7_REG_CMD, by decide⟩ ⟨1, by decide⟩,
    K7_CMD_RCRC,
    encodeType1 .write ⟨K7_REG_IDCODE, by decide⟩ ⟨1, by decide⟩,
    idcode ]
  ++ body
  ++ [ encodeType1 .write ⟨K7_REG_CRC, by decide⟩ ⟨1, by decide⟩,
       finalCrc,
       encodeType1 .write ⟨K7_REG_CMD, by decide⟩ ⟨1, by decide⟩,
       K7_CMD_GRESTORE,
       encodeType1 .write ⟨K7_REG_CMD, by decide⟩ ⟨1, by decide⟩,
       K7_CMD_DESYNC,
       K7_NOOP_WORD ]

/-- Parser state for decoding UG470 packets into CRAM with fail-closed IDCODE, ECC, CRC, and DESYNC checks. -/
structure DecodeState where
  cram       : Cram
  crc        : BitVec 32
  idcodeOk   : Bool
  wcfgArmed  : Bool
  curFar     : Option FarAddr
  crcChecked : Bool
  desynced   : Bool

def initDecodeState : DecodeState :=
  { cram := zeroCram, crc := 0#32, idcodeOk := false, wcfgArmed := false,
    curFar := none, crcChecked := false, desynced := false }

/-- Skip leading dummy pad words until `K7_SYNC_WORD` is found. -/
def stripUntilSync : List (BitVec 32) → Option (List (BitVec 32))
  | [] => none
  | w :: ws =>
    if w == K7_SYNC_WORD then some ws
    else if w == K7_DUMMY_WORD then stripUntilSync ws
    else none

/-- Decode UG470 Type-1 packets with explicit step fuel (structural recursion for fast zero-trust proofs). -/
def decodePacketsFuel (expectedIdcode : BitVec 32) :
    Nat → List (BitVec 32) → DecodeState → Option DecodeState
  | _, [], st =>
    if st.idcodeOk && st.crcChecked && st.desynced then some st else none
  | 0, _ :: _, _ => none
  | fuel + 1, hdr :: rest, st =>
    match decodePacketHeader hdr with
    | none => none
    | some (.type2 _ _) => none
    | some (.type1 .nop _ wc) =>
      if wc.val == 0 then decodePacketsFuel expectedIdcode fuel rest st else none
    | some (.type1 .read _ _) => none
    | some (.type1 .write reg wc) =>
      if rest.length < wc.val then none
      else
        let payload := rest.take wc.val
        let tail := rest.drop wc.val
        if reg.val == K7_REG_CMD then
          match payload with
          | [cmd] =>
            if cmd == K7_CMD_RCRC then
              decodePacketsFuel expectedIdcode fuel tail { st with crc := 0#32 }
            else if cmd == K7_CMD_WCFG then
              let c' := crc32cStep37 st.crc reg cmd
              decodePacketsFuel expectedIdcode fuel tail { st with crc := c', wcfgArmed := true }
            else if cmd == K7_CMD_GRESTORE then
              decodePacketsFuel expectedIdcode fuel tail st
            else if cmd == K7_CMD_DESYNC then
              decodePacketsFuel expectedIdcode fuel tail { st with desynced := true }
            else none
          | _ => none
        else if reg.val == K7_REG_IDCODE then
          match payload with
          | [id] =>
            if id == expectedIdcode then
              let c' := crc32cStep37 st.crc reg id
              decodePacketsFuel expectedIdcode fuel tail { st with crc := c', idcodeOk := true }
            else none
          | _ => none
        else if reg.val == K7_REG_FAR then
          match payload with
          | [fw] =>
            match decodeFar fw with
            | none => none
            | some f =>
              let c' := crc32cStep37 st.crc reg fw
              decodePacketsFuel expectedIdcode fuel tail { st with crc := c', curFar := some f }
          | _ => none
        else if reg.val == K7_REG_FDRI then
          if !st.wcfgArmed then none
          else
            match st.curFar, listToFrame? payload with
            | some f, some fr =>
              if !verifyFrameEcc fr then none
              else
                let c' := crcUpdateList st.crc reg payload
                let cram' : Cram := fun x => if x = f then fr else st.cram x
                decodePacketsFuel expectedIdcode fuel tail { st with crc := c', cram := cram' }
            | _, _ => none
        else if reg.val == K7_REG_CRC then
          match payload with
          | [expectedCrc] =>
            if expectedCrc == st.crc then
              decodePacketsFuel expectedIdcode fuel tail { st with crcChecked := true }
            else none
          | _ => none
        else none

/-- Full fail-closed UG470 packet-stream decoder returning the reconstructed `Cram`. -/
def decodeFrameStream (expectedIdcode : BitVec 32) (words : List (BitVec 32)) : Option Cram := do
  let afterSync ← stripUntilSync words
  let st ← decodePacketsFuel expectedIdcode afterSync.length afterSync initDecodeState
  some st.cram

/-- Expected CRAM state produced by applying a sequence of stamped `FrameEntry` records. -/
def applyEntriesToCram (entries : List FrameEntry) (base : Cram) : Cram :=
  entries.foldl (fun c e => fun x => if x = e.far then stampFrameEcc e.frame else c x) base

private theorem decodePacketsFuel_step_cmd (expectedIdcode : BitVec 32) (fuel : Nat)
    (hdr cmd : BitVec 32) (tail : List (BitVec 32)) (st : DecodeState)
    (hhdr : decodePacketHeader hdr = some (.type1 .write ⟨K7_REG_CMD, by decide⟩ ⟨1, by decide⟩)) :
    decodePacketsFuel expectedIdcode (fuel + 1) (hdr :: cmd :: tail) st =
      if cmd == K7_CMD_RCRC then
        decodePacketsFuel expectedIdcode fuel tail { st with crc := 0#32 }
      else if cmd == K7_CMD_WCFG then
        let c' := crc32cStep37 st.crc ⟨K7_REG_CMD, by decide⟩ cmd
        decodePacketsFuel expectedIdcode fuel tail { st with crc := c', wcfgArmed := true }
      else if cmd == K7_CMD_GRESTORE then
        decodePacketsFuel expectedIdcode fuel tail st
      else if cmd == K7_CMD_DESYNC then
        decodePacketsFuel expectedIdcode fuel tail { st with desynced := true }
      else none := by
  conv => lhs; unfold decodePacketsFuel
  rw [hhdr]
  simp

private theorem decodePacketsFuel_step_idcode (expectedIdcode : BitVec 32) (fuel : Nat)
    (hdr : BitVec 32) (tail : List (BitVec 32)) (st : DecodeState)
    (hhdr : decodePacketHeader hdr = some (.type1 .write ⟨K7_REG_IDCODE, by decide⟩ ⟨1, by decide⟩)) :
    decodePacketsFuel expectedIdcode (fuel + 1) (hdr :: expectedIdcode :: tail) st =
      decodePacketsFuel expectedIdcode fuel tail
        { st with crc := crc32cStep37 st.crc ⟨K7_REG_IDCODE, by decide⟩ expectedIdcode, idcodeOk := true } := by
  conv => lhs; unfold decodePacketsFuel
  rw [hhdr]
  simp [K7_REG_IDCODE, K7_REG_CMD]

private theorem decodePacketsFuel_step_far (expectedIdcode : BitVec 32) (fuel : Nat)
    (hdr fw : BitVec 32) (tail : List (BitVec 32)) (st : DecodeState) (f : FarAddr)
    (hhdr : decodePacketHeader hdr = some (.type1 .write ⟨K7_REG_FAR, by decide⟩ ⟨1, by decide⟩))
    (hfar : decodeFar fw = some f) :
    decodePacketsFuel expectedIdcode (fuel + 1) (hdr :: fw :: tail) st =
      decodePacketsFuel expectedIdcode fuel tail
        { st with crc := crc32cStep37 st.crc ⟨K7_REG_FAR, by decide⟩ fw, curFar := some f } := by
  conv => lhs; unfold decodePacketsFuel
  rw [hhdr]
  simp [K7_REG_FAR, K7_REG_IDCODE, K7_REG_CMD, hfar]

private theorem decodePacketsFuel_step_fdri (expectedIdcode : BitVec 32) (fuel : Nat)
    (hdr : BitVec 32) (fr : Frame) (tail : List (BitVec 32)) (st : DecodeState) (f : FarAddr)
    (hhdr : decodePacketHeader hdr = some (.type1 .write ⟨K7_REG_FDRI, by decide⟩ ⟨K7_FRAME_WORDS, by decide⟩))
    (hwcfg : st.wcfgArmed = true)
    (hfar : st.curFar = some f)
    (hecc : verifyFrameEcc fr = true) :
    decodePacketsFuel expectedIdcode (fuel + 1) (hdr :: (frameToList fr ++ tail)) st =
      decodePacketsFuel expectedIdcode fuel tail
        { st with
          crc := crcUpdateList st.crc ⟨K7_REG_FDRI, by decide⟩ (frameToList fr)
          cram := fun x => if x = f then fr else st.cram x } := by
  conv => lhs; unfold decodePacketsFuel
  rw [hhdr]
  have hfl : (frameToList fr).length = K7_FRAME_WORDS := frameToList_length fr
  have htake : (frameToList fr ++ tail).take K7_FRAME_WORDS = frameToList fr := by
    rw [← hfl, List.take_left]
  have hdrop : (frameToList fr ++ tail).drop K7_FRAME_WORDS = tail := by
    rw [← hfl, List.drop_left]
  have hlt : ¬ (K7_FRAME_WORDS + tail.length < K7_FRAME_WORDS) := by omega
  simp [K7_REG_FDRI, K7_REG_FAR, K7_REG_IDCODE, K7_REG_CMD, hfl, htake, hdrop, hlt, hwcfg, hfar, listToFrame_frameToList, hecc]

private theorem decodePacketsFuel_step_crc (expectedIdcode : BitVec 32) (fuel : Nat)
    (hdr crcWord : BitVec 32) (tail : List (BitVec 32)) (st : DecodeState)
    (hhdr : decodePacketHeader hdr = some (.type1 .write ⟨K7_REG_CRC, by decide⟩ ⟨1, by decide⟩))
    (hcrc : crcWord = st.crc) :
    decodePacketsFuel expectedIdcode (fuel + 1) (hdr :: crcWord :: tail) st =
      decodePacketsFuel expectedIdcode fuel tail { st with crcChecked := true } := by
  subst hcrc
  conv => lhs; unfold decodePacketsFuel
  rw [hhdr]
  simp [K7_REG_CRC, K7_REG_FDRI, K7_REG_FAR, K7_REG_IDCODE, K7_REG_CMD]

private theorem decodePacketsFuel_step_nop (expectedIdcode : BitVec 32) (fuel : Nat)
    (hdr : BitVec 32) (tail : List (BitVec 32)) (st : DecodeState)
    (hhdr : decodePacketHeader hdr = some (.type1 .nop ⟨0, by decide⟩ ⟨0, by decide⟩)) :
    decodePacketsFuel expectedIdcode (fuel + 1) (hdr :: tail) st =
      decodePacketsFuel expectedIdcode fuel tail st := by
  conv => lhs; unfold decodePacketsFuel
  rw [hhdr]
  simp

private theorem decodePacketsFuel_entries_fold
    (expectedIdcode : BitVec 32)
    (entries : List FrameEntry)
    (tail : List (BitVec 32))
    (remFuel : Nat)
    (st : DecodeState) :
    decodePacketsFuel expectedIdcode (3 * entries.length + remFuel)
      ((entries.map encodeFramePacket).flatten ++ tail) st =
    decodePacketsFuel expectedIdcode remFuel tail
      { st with
        cram := applyEntriesToCram entries st.cram
        crc := entries.foldl (fun c e =>
          let c1 := crc32cStep37 c ⟨K7_REG_FAR, by decide⟩ (encodeFar e.far)
          let c2 := crc32cStep37 c1 ⟨K7_REG_CMD, by decide⟩ K7_CMD_WCFG
          crcUpdateList c2 ⟨K7_REG_FDRI, by decide⟩ (frameToList (stampFrameEcc e.frame))
        ) st.crc
        wcfgArmed := if entries.isEmpty then st.wcfgArmed else true
        curFar := match entries.getLast? with | some e => some e.far | none => st.curFar } := by
  induction entries generalizing st with
  | nil =>
    simp [applyEntriesToCram]
  | cons e es ih =>
    have hfuel : 3 * (e :: es).length + remFuel = (3 * es.length + remFuel) + 1 + 1 + 1 := by
      simp [List.length_cons]; omega
    rw [hfuel]
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, encodeFramePacket,
      List.cons_append, List.nil_append]
    rw [decodePacketsFuel_step_far _ _ _ _ _ _ e.far
          (decodePacketHeader_encodeType1 _ _ _) (decodeFar_encodeFar e.far)]
    rw [decodePacketsFuel_step_cmd _ _ _ _ _ _ (decodePacketHeader_encodeType1 _ _ _)]
    simp only [show (K7_CMD_WCFG == K7_CMD_RCRC) = false from by decide,
      show (K7_CMD_WCFG == K7_CMD_WCFG) = true from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [decodePacketsFuel_step_fdri _ _ _ (stampFrameEcc e.frame) _ _ e.far
          (decodePacketHeader_encodeType1 _ _ _) rfl rfl (verifyFrameEcc_stampFrameEcc e.frame)]
    dsimp only
    rw [ih]
    dsimp only
    apply congrArg (decodePacketsFuel expectedIdcode remFuel tail)
    cases es with
    | nil =>
      simp only [DecodeState.mk.injEq, and_true, true_and]
      refine ⟨?_, ?_, rfl, rfl⟩
      · unfold applyEntriesToCram; rfl
      · rfl
    | cons e2 es2 =>
      simp only [DecodeState.mk.injEq, and_true, true_and]
      refine ⟨?_, ?_, rfl, rfl⟩
      · unfold applyEntriesToCram; conv => rhs; rw [List.foldl_cons]
      · conv => rhs; rw [List.foldl_cons]

private theorem flatten_encodeFramePacket_length (entries : List FrameEntry) :
    (entries.map encodeFramePacket).flatten.length = 106 * entries.length := by
  induction entries with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, encodeFramePacket,
      List.length_cons, List.length_nil, frameToList_length, K7_FRAME_WORDS, ih]
    omega

/-- Master packet-stream round-trip theorem: encoding any list of `FrameEntry` records
    into a UG470 Kintex-7 packet stream and decoding it fail-closed recovers the exact
    stamped CRAM frames. -/
private theorem stripUntilSync_dummy_sync (rest : List (BitVec 32)) :
    stripUntilSync (K7_DUMMY_WORD :: K7_SYNC_WORD :: rest) = some rest := by
  unfold stripUntilSync
  simp only [show (K7_DUMMY_WORD == K7_SYNC_WORD) = false from by decide,
    show (K7_DUMMY_WORD == K7_DUMMY_WORD) = true from rfl, Bool.false_eq_true, ↓reduceIte]
  unfold stripUntilSync
  simp only [show (K7_SYNC_WORD == K7_SYNC_WORD) = true from rfl, ↓reduceIte]

theorem decodeFrameStream_encodeFrameStream
    (idcode : BitVec 32) (entries : List FrameEntry) :
    decodeFrameStream idcode (encodeFrameStream idcode entries) =
      some (applyEntriesToCram entries zeroCram) := by
  unfold decodeFrameStream encodeFrameStream
  simp only [bind, Option.bind, List.cons_append, List.nil_append]
  rw [stripUntilSync_dummy_sync]
  dsimp only
  have htotal : (encodeType1 .write ⟨K7_REG_CMD, by decide⟩ ⟨1, by decide⟩ ::
      K7_CMD_RCRC ::
      encodeType1 .write ⟨K7_REG_IDCODE, by decide⟩ ⟨1, by decide⟩ ::
      idcode ::
      ((entries.map encodeFramePacket).flatten ++
        encodeType1 .write ⟨K7_REG_CRC, by decide⟩ ⟨1, by decide⟩ ::
        computeStreamCrc idcode entries ::
        encodeType1 .write ⟨K7_REG_CMD, by decide⟩ ⟨1, by decide⟩ ::
        K7_CMD_GRESTORE ::
        encodeType1 .write ⟨K7_REG_CMD, by decide⟩ ⟨1, by decide⟩ ::
        K7_CMD_DESYNC :: [K7_NOOP_WORD])).length =
      (3 * entries.length + (103 * entries.length + 9)) + 1 + 1 := by
    simp only [List.length_cons, List.length_append, List.length_nil,
      flatten_encodeFramePacket_length]
    omega
  rw [htotal]
  rw [decodePacketsFuel_step_cmd _ _ _ _ _ _ (decodePacketHeader_encodeType1 _ _ _)]
  simp only [show (K7_CMD_RCRC == K7_CMD_RCRC) = true from rfl, ↓reduceIte, initDecodeState]
  rw [decodePacketsFuel_step_idcode _ _ _ _ _ (decodePacketHeader_encodeType1 _ _ _)]
  dsimp only
  rw [decodePacketsFuel_entries_fold]
  dsimp only
  have hrem : 103 * entries.length + 9 = (103 * entries.length + 5) + 1 + 1 + 1 + 1 := by omega
  rw [hrem]
  have hcrc : computeStreamCrc idcode entries =
      entries.foldl (fun c e =>
        let c1 := crc32cStep37 c ⟨K7_REG_FAR, by decide⟩ (encodeFar e.far)
        let c2 := crc32cStep37 c1 ⟨K7_REG_CMD, by decide⟩ K7_CMD_WCFG
        crcUpdateList c2 ⟨K7_REG_FDRI, by decide⟩ (frameToList (stampFrameEcc e.frame))
      ) (crc32cStep37 0#32 ⟨K7_REG_IDCODE, by decide⟩ idcode) := rfl
  rw [hcrc]
  dsimp only
  rw [decodePacketsFuel_step_crc _ _ _ _ _ _ (decodePacketHeader_encodeType1 _ _ _)]
  · dsimp only
    rw [decodePacketsFuel_step_cmd _ _ _ _ _ _ (decodePacketHeader_encodeType1 _ _ _)]
    simp only [show (K7_CMD_GRESTORE == K7_CMD_RCRC) = false from by decide,
      show (K7_CMD_GRESTORE == K7_CMD_WCFG) = false from by decide,
      show (K7_CMD_GRESTORE == K7_CMD_GRESTORE) = true from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [decodePacketsFuel_step_cmd _ _ _ _ _ _ (decodePacketHeader_encodeType1 _ _ _)]
    simp only [show (K7_CMD_DESYNC == K7_CMD_RCRC) = false from by decide,
      show (K7_CMD_DESYNC == K7_CMD_WCFG) = false from by decide,
      show (K7_CMD_DESYNC == K7_CMD_GRESTORE) = false from by decide,
      show (K7_CMD_DESYNC == K7_CMD_DESYNC) = true from rfl, Bool.false_eq_true, ↓reduceIte]
    have hnop_eq : K7_NOOP_WORD = encodeType1 .nop ⟨0, by decide⟩ ⟨0, by decide⟩ := rfl
    have hnop : decodePacketHeader K7_NOOP_WORD = some (.type1 .nop ⟨0, by decide⟩ ⟨0, by decide⟩) := by
      rw [hnop_eq]; exact decodePacketHeader_encodeType1 _ _ _
    rw [decodePacketsFuel_step_nop _ _ _ _ _ hnop]
    have hnil : ∀ (f : Nat) (st : DecodeState),
        st.idcodeOk = true → st.crcChecked = true → st.desynced = true →
        decodePacketsFuel idcode (f + 1) [] st = some st := by
      intro f st h1 h2 h3
      unfold decodePacketsFuel
      simp only [h1, h2, h3, Bool.and_self, ↓reduceIte]
    rw [hnil (103 * entries.length + 4) _ rfl rfl rfl]
  · rfl

/-- Helper: looking up a `FarAddr` in `applyEntriesToCram` when entries have distinct FARs. -/
theorem applyEntriesToCram_lookup_nodup
    (entries : List FrameEntry) (base : Cram) (e : FrameEntry)
    (hmem : e ∈ entries)
    (hnodup : (entries.map (·.far)).Nodup) :
    applyEntriesToCram entries base e.far = stampFrameEcc e.frame := by
  induction entries generalizing base with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnotmem, htl_nodup⟩
    unfold applyEntriesToCram at *
    simp only [List.foldl_cons]
    cases hmem with
    | head =>
      have hpres : ∀ (l : List FrameEntry) (c : Cram),
          e.far ∉ l.map (·.far) →
          l.foldl (fun acc x => fun f => if f = x.far then stampFrameEcc x.frame else acc f) c e.far =
          c e.far := by
        intro l
        induction l with
        | nil => intro c _; rfl
        | cons y ys ihy =>
          intro c hy
          simp only [List.map_cons, List.mem_cons, not_or] at hy
          simp only [List.foldl_cons]
          rw [ihy _ hy.2]
          simp [hy.1]
      rw [hpres tl _ hnotmem]
      simp
    | tail _ htl =>
      exact ih _ htl htl_nodup

/-! =========================================================================
    SECTION 3: KINTEX-7 PRIMITIVE SEMANTICS — LUT6, CARRY4, AND FDRE
    ========================================================================= -/

/-- Convert `Bool` to `{0, 1}`. -/
def boolToNat (b : Bool) : Nat := if b then 1 else 0

/-- 6-input LUT6 pin vector (`I0..I5`, LSB-first per Xilinx UG474). -/
structure Lut6In where
  i0 : Bool
  i1 : Bool
  i2 : Bool
  i3 : Bool
  i4 : Bool
  i5 : Bool
  deriving DecidableEq, Repr

/-- Exact LSB-first address index `0..63` for a `Lut6In`. -/
def Lut6In.toIndex (x : Lut6In) : Fin 64 :=
  ⟨boolToNat x.i0 + 2 * boolToNat x.i1 + 4 * boolToNat x.i2 +
   8 * boolToNat x.i3 + 16 * boolToNat x.i4 + 32 * boolToNat x.i5, by
    cases x.i0 <;> cases x.i1 <;> cases x.i2 <;>
    cases x.i3 <;> cases x.i4 <;> cases x.i5 <;> decide⟩

/-- Evaluate a Kintex-7 `LUT6` (`INIT[63:0]`) on 6-bit input `x`. -/
def evalLut6 (init : BitVec 64) (x : Lut6In) : Bool :=
  init.getLsbD x.toIndex.val

/-- Evaluate fracturable `LUT6_2` `O5` output (`INIT[31:0]` with `I5 = false`). -/
def evalLut5 (init : BitVec 64) (i0 i1 i2 i3 i4 : Bool) : Bool :=
  evalLut6 init { i0, i1, i2, i3, i4, i5 := false }

/-- Kintex-7 `CARRY4` `PRECYINIT` configuration mode (UG474 / Project X-Ray). -/
inductive PreCyInitMode where
  | cyinitPin  : PreCyInitMode  -- `00`: use `CYINIT` pin
  | const0     : PreCyInitMode  -- `01`: tie carry-in to `0` (`PRECYINIT.C0`)
  | const1     : PreCyInitMode  -- `10`: tie carry-in to `1` (`PRECYINIT.C1`)
  | cinCascade : PreCyInitMode  -- `11`: use vertical `CIN` cascade
  deriving DecidableEq, Repr

/-- Encode `PreCyInitMode` into 2 configuration bits `(bit0, bit1)`. -/
def PreCyInitMode.toBits : PreCyInitMode → Bool × Bool
  | .cyinitPin  => (false, false)
  | .const0     => (true, false)
  | .const1     => (false, true)
  | .cinCascade => (true, true)

/-- Decode `PreCyInitMode` from 2 configuration bits `(bit0, bit1)`. -/
def PreCyInitMode.ofBits : Bool × Bool → PreCyInitMode
  | (false, false) => .cyinitPin
  | (true, false)  => .const0
  | (false, true)  => .const1
  | (true, true)   => .cinCascade

theorem PreCyInitMode.ofBits_toBits (m : PreCyInitMode) :
    PreCyInitMode.ofBits m.toBits = m := by
  cases m <;> rfl

/-- Dynamic inputs to a Kintex-7 `CARRY4` primitive. -/
structure Carry4In where
  cyinit : Bool
  cin    : Bool
  s0     : Bool
  s1     : Bool
  s2     : Bool
  s3     : Bool
  di0    : Bool
  di1    : Bool
  di2    : Bool
  di3    : Bool
  deriving DecidableEq, Repr

/-- Outputs of a Kintex-7 `CARRY4` primitive (`O[3:0]` and `CO[3:0]`). -/
structure Carry4Out where
  o0  : Bool
  o1  : Bool
  o2  : Bool
  o3  : Bool
  co0 : Bool
  co1 : Bool
  co2 : Bool
  co3 : Bool
  deriving DecidableEq, Repr

/-- Evaluate a Kintex-7 `CARRY4` configured with `mode : PreCyInitMode` (exact UG474 MUXCY + XORCY). -/
def evalCarry4 (mode : PreCyInitMode) (inp : Carry4In) : Carry4Out :=
  let c0 := match mode with
    | .cyinitPin  => inp.cyinit
    | .const0     => false
    | .const1     => true
    | .cinCascade => inp.cin
  let o0  := xor inp.s0 c0
  let co0 := if inp.s0 then c0 else inp.di0
  let o1  := xor inp.s1 co0
  let co1 := if inp.s1 then co0 else inp.di1
  let o2  := xor inp.s2 co1
  let co2 := if inp.s2 then co1 else inp.di2
  let o3  := xor inp.s3 co2
  let co3 := if inp.s3 then co2 else inp.di3
  { o0, o1, o2, o3, co0, co1, co2, co3 }

/-- Exact 4-bit binary addition soundness of Kintex-7 `CARRY4` (`S = A ^^ B`, `DI = A`). -/
theorem evalCarry4_add4_sound (a b : BitVec 4) (cin : Bool) :
    let inp : Carry4In := {
      cyinit := cin, cin := cin,
      s0 := xor (a.getLsbD 0) (b.getLsbD 0),
      s1 := xor (a.getLsbD 1) (b.getLsbD 1),
      s2 := xor (a.getLsbD 2) (b.getLsbD 2),
      s3 := xor (a.getLsbD 3) (b.getLsbD 3),
      di0 := a.getLsbD 0, di1 := a.getLsbD 1,
      di2 := a.getLsbD 2, di3 := a.getLsbD 3
    }
    let out := evalCarry4 .cyinitPin inp
    boolToNat out.o0 + 2 * boolToNat out.o1 + 4 * boolToNat out.o2 +
    8 * boolToNat out.o3 + 16 * boolToNat out.co3 =
    a.toNat + b.toNat + boolToNat cin := by
  revert a b cin
  decide

/-- Configuration of a Kintex-7 `FDRE` synchronous flip-flop.
    In 7-series CRAM, `initVal` is stored via active-low `ZINI = !initVal`. -/
structure FdreConfig where
  initVal : Bool
  ceInv   : Bool
  rInv    : Bool
  deriving DecidableEq, Repr

/-- Power-on / `GRESTORE` initial Q state of an `FDRE`. -/
def initFdreState (cfg : FdreConfig) : Bool :=
  cfg.initVal

/-- Exact UG474 single-clock-edge transition of `FDRE`:
    synchronous `R` dominates `CE`; when `CE` is asserted, `Q' = D`; else `Q' = Q`. -/
def evalFdreStep (cfg : FdreConfig) (q d ce r : Bool) : Bool :=
  let rEff := xor r cfg.rInv
  let ceEff := xor ce cfg.ceInv
  if rEff then false
  else if ceEff then d
  else q

theorem evalFdreStep_reset_dominates_ce (cfg : FdreConfig) (q d ce : Bool) :
    evalFdreStep cfg q d ce (!cfg.rInv) = false := by
  unfold evalFdreStep
  cases cfg.rInv <;> simp

theorem evalFdreStep_capture (cfg : FdreConfig) (q d : Bool) :
    evalFdreStep cfg q d (!cfg.ceInv) cfg.rInv = d := by
  unfold evalFdreStep
  cases cfg.rInv <;> cases cfg.ceInv <;> simp

theorem evalFdreStep_hold (cfg : FdreConfig) (q d : Bool) :
    evalFdreStep cfg q d cfg.ceInv cfg.rInv = q := by
  unfold evalFdreStep
  cases cfg.rInv <;> cases cfg.ceInv <;> simp

/-- Active-low `ZINI` CRAM polarity round-trip (`initVal = !zini`). -/
theorem zini_roundtrip (initVal : Bool) : !(!initVal) = initVal := by
  cases initVal <;> rfl

/-! =========================================================================
    SECTION 4: SOURCE NETLIST VS. DECODED `.bit` HARDWARE EMULATOR EQUIVALENCE
    ========================================================================= -/

/-- Source selector for a slice's `FDRE` D-input: either the slot's `LUT6` (`O6`)
    or the corresponding `CARRY4` sum output (`O[k]`). -/
inductive FfInputMux where
  | fromLut6   : FfInputMux
  | fromCarryO : FfInputMux
  deriving DecidableEq, Repr

def FfInputMux.toBool : FfInputMux → Bool
  | .fromLut6   => false
  | .fromCarryO => true

def FfInputMux.ofBool : Bool → FfInputMux
  | false => .fromLut6
  | true  => .fromCarryO

theorem FfInputMux.ofBool_toBool (m : FfInputMux) :
    FfInputMux.ofBool m.toBool = m := by
  cases m <;> rfl

/-- Complete configuration of one Kintex-7 SLICEL tile (`4 LUT6 + 1 CARRY4 + 4 FDRE + 4 FF muxes`). -/
structure SliceConfig where
  lutInit   : Fin 4 → BitVec 64
  preCyInit : PreCyInitMode
  fdre      : Fin 4 → FdreConfig
  ffMux     : Fin 4 → FfInputMux

/-- Slice-level primary inputs for one clock cycle. -/
structure SlicePrimIn where
  lutIn  : Fin 4 → Lut6In
  cyinit : Bool
  cin    : Bool
  ce     : Bool
  rst    : Bool

/-- Per-slice registered state (4 `FDRE` bits `Q0..Q3`). -/
abbrev SliceRegState := Fin 4 → Bool

/-- Per-slice combinational & registered step result. -/
structure SliceStepOut where
  lutO6    : Fin 4 → Bool
  lutO5    : Fin 4 → Bool
  carryOut : Carry4Out
  nextQ    : SliceRegState

/-- Initial (`GRESTORE`) register state of a SLICEL. -/
def evalSliceInit (cfg : SliceConfig) : SliceRegState :=
  fun slot => initFdreState (cfg.fdre slot)

/-- Single-cycle operational semantics of one Kintex-7 SLICEL:
    1. Evaluates all 4 `LUT6`s (`O6` and `O5`).
    2. Drives `CARRY4` with `S[k] = O6[k]` and `DI[k] = O5[k]`.
    3. Selects each `FDRE` D-input via `ffMux[k]` (`O6[k]` vs `CARRY4.O[k]`) and clocks all 4 `FDRE`s. -/
def evalSliceStep (cfg : SliceConfig) (prevQ : SliceRegState) (inp : SlicePrimIn) : SliceStepOut :=
  let o6 : Fin 4 → Bool := fun k => evalLut6 (cfg.lutInit k) (inp.lutIn k)
  let o5 : Fin 4 → Bool := fun k =>
    let x := inp.lutIn k
    evalLut5 (cfg.lutInit k) x.i0 x.i1 x.i2 x.i3 x.i4
  let cin4 : Carry4In := {
    cyinit := inp.cyinit, cin := inp.cin,
    s0 := o6 ⟨0, by decide⟩, s1 := o6 ⟨1, by decide⟩,
    s2 := o6 ⟨2, by decide⟩, s3 := o6 ⟨3, by decide⟩,
    di0 := o5 ⟨0, by decide⟩, di1 := o5 ⟨1, by decide⟩,
    di2 := o5 ⟨2, by decide⟩, di3 := o5 ⟨3, by decide⟩
  }
  let cout := evalCarry4 cfg.preCyInit cin4
  let carryOBit : Fin 4 → Bool := fun k =>
    match k.val with
    | 0 => cout.o0
    | 1 => cout.o1
    | 2 => cout.o2
    | _ => cout.o3
  let nextQ : SliceRegState := fun k =>
    let d := match cfg.ffMux k with
      | .fromLut6   => o6 k
      | .fromCarryO => carryOBit k
    evalFdreStep (cfg.fdre k) (prevQ k) d inp.ce inp.rst
  { lutO6 := o6, lutO5 := o5, carryOut := cout, nextQ := nextQ }

/-- A placed Kintex-7 single-slice or multi-slice synchronous netlist, where each slice
    occupies a distinct `FarAddr` (column/row/minor) in the device CRAM. -/
structure PlacedSlice where
  far : FarAddr
  cfg : SliceConfig

/-- Source synchronous netlist consisting of `n` placed SLICEL sites. -/
structure SourceNetlist (n : Nat) where
  slices : Fin n → PlacedSlice
  distinctFar : ∀ i j : Fin n, i ≠ j → (slices i).far ≠ (slices j).far

/-- System-wide register state across `n` slices. -/
abbrev NetlistState (n : Nat) := Fin n → SliceRegState

/-- System-wide primary inputs across `n` slices for one clock cycle.
    Allows arbitrary combinational feedback from current `NetlistState` into `SlicePrimIn`
    (modeling routed inter-slice and intra-slice feedback nets). -/
abbrev CycleDriver (n : Nat) := NetlistState n → Fin n → SlicePrimIn

/-- Source netlist initial (`GRESTORE`) state. -/
def netlistInit {n : Nat} (nl : SourceNetlist n) : NetlistState n :=
  fun i => evalSliceInit (nl.slices i).cfg

/-- Source netlist single-cycle step returning `(nextState, perSliceOutputs)`. -/
def netlistStep {n : Nat} (nl : SourceNetlist n) (st : NetlistState n) (drv : CycleDriver n) :
    NetlistState n × (Fin n → SliceStepOut) :=
  let outs : Fin n → SliceStepOut := fun i => evalSliceStep (nl.slices i).cfg (st i) (drv st i)
  (fun i => (outs i).nextQ, outs)

/-- Source netlist multi-cycle execution trace over a list of cycle drivers. -/
def netlistRunAux {n : Nat} (nl : SourceNetlist n) (st : NetlistState n) :
    List (CycleDriver n) → List (NetlistState n)
  | [] => [st]
  | d :: ds =>
    let (st', _) := netlistStep nl st d
    st :: netlistRunAux nl st' ds

def netlistRun {n : Nat} (nl : SourceNetlist n) (drivers : List (CycleDriver n)) :
    List (NetlistState n) :=
  netlistRunAux nl (netlistInit nl) drivers

/-! ### Canonical Disjoint Non-ECC Bit-Coordinate Layout Within a 101-Word Frame

    Every `SliceConfig` uses exactly `274` configuration bits inside its frame, all placed
    in words `0..8` (`bitIdx ∈ 0..273`), strictly disjoint from word-50 ECC bits (`1600..1612`):
      - `LUT6` slot `s ∈ 0..3`, bit `b ∈ 0..63`: `bitIdx = s * 64 + b` (`0..255`), active-high
      - `CARRY4` `PRECYINIT` bit 0, 1: `bitIdx = 256, 257`, active-high
      - `FDRE` slot `s ∈ 0..3`:
          * `ZINI` (`!initVal`): `bitIdx = 258 + 4*s + 0`, **active-low** (`inverted = true`)
          * `ceInv`:             `bitIdx = 258 + 4*s + 1`, active-high
          * `rInv`:              `bitIdx = 258 + 4*s + 2`, active-high
          * `ffMux`:             `bitIdx = 258 + 4*s + 3`, active-high
-/

def lutBitCoord (slot : Fin 4) (bit : Fin 64) : Fin K7_FRAME_BITS :=
  ⟨slot.val * 64 + bit.val, by unfold K7_FRAME_BITS; omega⟩

def preCyBit0Coord : Fin K7_FRAME_BITS := ⟨256, by decide⟩
def preCyBit1Coord : Fin K7_FRAME_BITS := ⟨257, by decide⟩

def fdreZiniCoord (slot : Fin 4) : Fin K7_FRAME_BITS :=
  ⟨258 + 4 * slot.val, by unfold K7_FRAME_BITS; omega⟩
def fdreCeInvCoord (slot : Fin 4) : Fin K7_FRAME_BITS :=
  ⟨258 + 4 * slot.val + 1, by unfold K7_FRAME_BITS; omega⟩
def fdreRInvCoord (slot : Fin 4) : Fin K7_FRAME_BITS :=
  ⟨258 + 4 * slot.val + 2, by unfold K7_FRAME_BITS; omega⟩
def fdreMuxCoord (slot : Fin 4) : Fin K7_FRAME_BITS :=
  ⟨258 + 4 * slot.val + 3, by unfold K7_FRAME_BITS; omega⟩

/-- Every canonical slice configuration bit has `bitIdx < 274`, hence is strictly non-ECC. -/
theorem nonEcc_of_lt_274 (b : Fin K7_FRAME_BITS) (h : b.val < 274) : IsNonEccBit b := by
  unfold IsNonEccBit K7_ECC_WORD_IDX
  omega

/-- Construct a `BitVec w` from a bit-index predicate `Fin w → Bool`. -/
def bvOfFnAux (f : Nat → Bool) : (n : Nat) → BitVec n
  | 0 => 0#0
  | n + 1 => BitVec.cons (f n) (bvOfFnAux f n)

def bvOfFn {w : Nat} (f : Fin w → Bool) : BitVec w :=
  bvOfFnAux (fun i => if h : i < w then f ⟨i, h⟩ else false) w

private theorem getLsbD_bvOfFnAux (f : Nat → Bool) (n i : Nat) :
    (bvOfFnAux f n).getLsbD i = (decide (i < n) && f i) := by
  induction n with
  | zero => simp [bvOfFnAux]
  | succ k ih =>
    simp only [bvOfFnAux, BitVec.getLsbD_cons]
    by_cases h : i = k
    · subst h; simp
    · have hlt : (i < k + 1) ↔ (i < k) := by omega
      simp [h, ih, hlt]

theorem getLsbD_bvOfFn {w : Nat} (f : Fin w → Bool) (i : Nat) :
    (bvOfFn f).getLsbD i = if h : i < w then f ⟨i, h⟩ else false := by
  unfold bvOfFn
  rw [getLsbD_bvOfFnAux]
  by_cases h : i < w
  · simp [h]
  · simp [h]

/-- Encode all 274 configuration bits of a `SliceConfig` directly into a 101-word `Frame`. -/
def encodeSliceToFrame (cfg : SliceConfig) : Frame :=
  fun w =>
    bvOfFn fun k =>
      let b := wordBitToBitCoord w k
      if hb : b.val < 256 then
        let slot : Fin 4 := ⟨b.val / 64, by omega⟩
        let idx : Fin 64 := ⟨b.val % 64, Nat.mod_lt _ (by decide)⟩
        (cfg.lutInit slot).getLsbD idx.val
      else if b.val = 256 then
        cfg.preCyInit.toBits.1
      else if b.val = 257 then
        cfg.preCyInit.toBits.2
      else if hb2 : b.val < 274 then
        let off := b.val - 258
        let slot : Fin 4 := ⟨off / 4, by omega⟩
        match off % 4 with
        | 0 => !(cfg.fdre slot).initVal   -- active-low ZINI encoding!
        | 1 => (cfg.fdre slot).ceInv
        | 2 => (cfg.fdre slot).rInv
        | _ => (cfg.ffMux slot).toBool
      else false

/-- Decode a `SliceConfig` solely from a 101-word CRAM `Frame` (accounting for active-low `ZINI`). -/
def decodeFrameToSlice (fr : Frame) : SliceConfig :=
  { lutInit := fun slot =>
      bvOfFn fun idx => frameGetBit fr (lutBitCoord slot idx)
    preCyInit := PreCyInitMode.ofBits
      (frameGetBit fr preCyBit0Coord, frameGetBit fr preCyBit1Coord)
    fdre := fun slot =>
      { initVal := !(frameGetBit fr (fdreZiniCoord slot))  -- invert active-low ZINI
        ceInv   := frameGetBit fr (fdreCeInvCoord slot)
        rInv    := frameGetBit fr (fdreRInvCoord slot) }
    ffMux := fun slot =>
      FfInputMux.ofBool (frameGetBit fr (fdreMuxCoord slot)) }

private theorem frameGetBit_encodeSliceToFrame (cfg : SliceConfig) (b : Fin K7_FRAME_BITS) :
    frameGetBit (encodeSliceToFrame cfg) b =
      (if hb : b.val < 256 then
        let slot : Fin 4 := ⟨b.val / 64, by omega⟩
        let idx : Fin 64 := ⟨b.val % 64, Nat.mod_lt _ (by decide)⟩
        (cfg.lutInit slot).getLsbD idx.val
      else if b.val = 256 then
        cfg.preCyInit.toBits.1
      else if b.val = 257 then
        cfg.preCyInit.toBits.2
      else if hb2 : b.val < 274 then
        let off := b.val - 258
        let slot : Fin 4 := ⟨off / 4, by omega⟩
        match off % 4 with
        | 0 => !(cfg.fdre slot).initVal
        | 1 => (cfg.fdre slot).ceInv
        | 2 => (cfg.fdre slot).rInv
        | _ => (cfg.ffMux slot).toBool
      else false) := by
  unfold frameGetBit encodeSliceToFrame wordGetBit
  dsimp only
  rw [getLsbD_bvOfFn]
  simp only [Fin.isLt, ↓reduceDIte]
  have hrec : (wordBitToBitCoord (bitCoordToWordBit b).1 (bitCoordToWordBit b).2).val = b.val := by
    exact congrArg Fin.val (wordBitToBitCoord_bitCoordToWordBit b)
  simp only [hrec]

/-- Helper: `decodeFrameToSlice` on a stamped encoded frame recovers the exact `SliceConfig`. -/
theorem decodeFrameToSlice_stamp_encode (cfg : SliceConfig) :
    decodeFrameToSlice (stampFrameEcc (encodeSliceToFrame cfg)) = cfg := by
  cases cfg with
  | mk lutInit preCyInit fdre ffMux =>
    unfold decodeFrameToSlice
    congr 1
    · funext slot
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [getLsbD_bvOfFn]
      simp only [hi, ↓reduceDIte]
      have hlt : (lutBitCoord slot ⟨i, hi⟩).val < 274 := by
        dsimp [lutBitCoord]; omega
      rw [frameGetBit_stampFrameEcc_of_nonEcc _ _ (nonEcc_of_lt_274 _ hlt)]
      rw [frameGetBit_encodeSliceToFrame]
      have hlt256 : (lutBitCoord slot ⟨i, hi⟩).val < 256 := by
        dsimp [lutBitCoord]; omega
      simp only [hlt256, ↓reduceDIte]
      have hdiv : (slot.val * 64 + i) / 64 = slot.val := by omega
      have hmod : (slot.val * 64 + i) % 64 = i := by omega
      dsimp [lutBitCoord]
      simp only [hdiv, hmod]
    · rw [frameGetBit_stampFrameEcc_of_nonEcc _ _ (nonEcc_of_lt_274 _ (by decide)),
          frameGetBit_stampFrameEcc_of_nonEcc _ _ (nonEcc_of_lt_274 _ (by decide)),
          frameGetBit_encodeSliceToFrame, frameGetBit_encodeSliceToFrame]
      dsimp [preCyBit0Coord, preCyBit1Coord]
      exact PreCyInitMode.ofBits_toBits preCyInit
    · funext slot
      have hz : (fdreZiniCoord slot).val < 274 := by dsimp [fdreZiniCoord]; omega
      have hc : (fdreCeInvCoord slot).val < 274 := by dsimp [fdreCeInvCoord]; omega
      have hr : (fdreRInvCoord slot).val < 274 := by dsimp [fdreRInvCoord]; omega
      rw [frameGetBit_stampFrameEcc_of_nonEcc _ _ (nonEcc_of_lt_274 _ hz),
          frameGetBit_stampFrameEcc_of_nonEcc _ _ (nonEcc_of_lt_274 _ hc),
          frameGetBit_stampFrameEcc_of_nonEcc _ _ (nonEcc_of_lt_274 _ hr),
          frameGetBit_encodeSliceToFrame, frameGetBit_encodeSliceToFrame,
          frameGetBit_encodeSliceToFrame]
      cases hfd : fdre slot with
      | mk iv ci ri =>
        congr 1
        · dsimp [fdreZiniCoord]
          have h1 : ¬ (258 + 4 * slot.val < 256) := by omega
          have h2 : ¬ (258 + 4 * slot.val = 256) := by omega
          have h3 : ¬ (258 + 4 * slot.val = 257) := by omega
          have h4 : 258 + 4 * slot.val < 274 := by omega
          have hdiv : (258 + 4 * slot.val - 258) / 4 = slot.val := by omega
          have hmod : (258 + 4 * slot.val - 258) % 4 = 0 := by omega
          simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte, hdiv, hmod, hfd, Bool.not_not]
        · dsimp [fdreCeInvCoord]
          have h1 : ¬ (258 + 4 * slot.val + 1 < 256) := by omega
          have h2 : ¬ (258 + 4 * slot.val + 1 = 256) := by omega
          have h3 : ¬ (258 + 4 * slot.val + 1 = 257) := by omega
          have h4 : 258 + 4 * slot.val + 1 < 274 := by omega
          have hdiv : (258 + 4 * slot.val + 1 - 258) / 4 = slot.val := by omega
          have hmod : (258 + 4 * slot.val + 1 - 258) % 4 = 1 := by omega
          simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte, hdiv, hmod, hfd]
        · dsimp [fdreRInvCoord]
          have h1 : ¬ (258 + 4 * slot.val + 2 < 256) := by omega
          have h2 : ¬ (258 + 4 * slot.val + 2 = 256) := by omega
          have h3 : ¬ (258 + 4 * slot.val + 2 = 257) := by omega
          have h4 : 258 + 4 * slot.val + 2 < 274 := by omega
          have hdiv : (258 + 4 * slot.val + 2 - 258) / 4 = slot.val := by omega
          have hmod : (258 + 4 * slot.val + 2 - 258) % 4 = 2 := by omega
          simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte, hdiv, hmod, hfd]
    · funext slot
      have hm : (fdreMuxCoord slot).val < 274 := by dsimp [fdreMuxCoord]; omega
      rw [frameGetBit_stampFrameEcc_of_nonEcc _ _ (nonEcc_of_lt_274 _ hm),
          frameGetBit_encodeSliceToFrame]
      dsimp [fdreMuxCoord]
      have h1 : ¬ (258 + 4 * slot.val + 3 < 256) := by omega
      have h2 : ¬ (258 + 4 * slot.val + 3 = 256) := by omega
      have h3 : ¬ (258 + 4 * slot.val + 3 = 257) := by omega
      have h4 : 258 + 4 * slot.val + 3 < 274 := by omega
      have hdiv : (258 + 4 * slot.val + 3 - 258) / 4 = slot.val := by omega
      have hmod : (258 + 4 * slot.val + 3 - 258) % 4 = 3 := by omega
      simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte, hdiv, hmod]
      exact FfInputMux.ofBool_toBool (ffMux slot)

/-- Build the `List FrameEntry` for all `n` placed slices of a `SourceNetlist`. -/
def netlistFrameEntries {n : Nat} (nl : SourceNetlist n) : List FrameEntry :=
  List.ofFn fun i : Fin n =>
    { far := (nl.slices i).far, frame := encodeSliceToFrame (nl.slices i).cfg }

/-- Encode an entire `SourceNetlist` into a complete Kintex-7 `.bit` byte stream. -/
def encodeNetlistToBit {n : Nat} (metaInfo : BitHeaderMeta) (idcode : BitVec 32)
    (nl : SourceNetlist n) : List UInt8 :=
  encodeBitContainer metaInfo (encodeFrameStream idcode (netlistFrameEntries nl))

/-- Decoded hardware emulator configuration reconstructed purely from a `.bit` byte stream
    and the device site `FarAddr` map. -/
structure DecodedEmu (n : Nat) where
  slices : Fin n → SliceConfig

/-- Decode a `.bit` byte stream fail-closed (magic + TLV + sync + IDCODE + FAR + WCFG +
    FDRI + word-50 ECC + CRC-32C + DESYNC) into a `DecodedEmu`. -/
def decodeBitToEmu {n : Nat} (expectedIdcode : BitVec 32) (siteFars : Fin n → FarAddr)
    (rawBit : List UInt8) : Option (DecodedEmu n) := do
  let (_, words) ← decodeBitContainer rawBit
  let cram ← decodeFrameStream expectedIdcode words
  some { slices := fun i => decodeFrameToSlice (cram (siteFars i)) }

/-- Decoded hardware emulator initial (`GRESTORE`) state. -/
def emuInit {n : Nat} (emu : DecodedEmu n) : NetlistState n :=
  fun i => evalSliceInit (emu.slices i)

/-- Decoded hardware emulator single-cycle step. -/
def emuStep {n : Nat} (emu : DecodedEmu n) (st : NetlistState n) (drv : CycleDriver n) :
    NetlistState n × (Fin n → SliceStepOut) :=
  let outs : Fin n → SliceStepOut := fun i => evalSliceStep (emu.slices i) (st i) (drv st i)
  (fun i => (outs i).nextQ, outs)

/-- Decoded hardware emulator multi-cycle execution trace. -/
def emuRunAux {n : Nat} (emu : DecodedEmu n) (st : NetlistState n) :
    List (CycleDriver n) → List (NetlistState n)
  | [] => [st]
  | d :: ds =>
    let (st', _) := emuStep emu st d
    st :: emuRunAux emu st' ds

def emuRun {n : Nat} (emu : DecodedEmu n) (drivers : List (CycleDriver n)) :
    List (NetlistState n) :=
  emuRunAux emu (emuInit emu) drivers

private theorem nodup_ofFn_of_injective {α : Type} {n : Nat} (f : Fin n → α)
    (hinj : ∀ i j : Fin n, i ≠ j → f i ≠ f j) :
    (List.ofFn f).Nodup := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.nodup_cons]
    constructor
    · intro hmem
      rw [List.mem_ofFn] at hmem
      rcases hmem with ⟨j, hj⟩
      exact hinj 0 j.succ (Fin.succ_ne_zero j).symm hj.symm
    · exact ih (fun j => f j.succ) (fun i j hij =>
        hinj i.succ j.succ (fun heq => hij (Fin.succ_inj.mp heq)))

private theorem encodeFrameStream_length_bound {n : Nat} (idcode : BitVec 32)
    (nl : SourceNetlist n) :
    (encodeFrameStream idcode (netlistFrameEntries nl)).length = 13 + 106 * n := by
  unfold encodeFrameStream
  have hmap : ∀ (l : List FrameEntry),
      (l.map encodeFramePacket).flatten.length = 106 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons e es ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, encodeFramePacket,
        List.length_cons, List.length_nil, frameToList_length, K7_FRAME_WORDS, ih]
      omega
  simp only [List.length_append, List.length_cons, List.length_nil, hmap,
    netlistFrameEntries, List.length_ofFn]
  omega

/-- MASTER ROUND-TRIP THEOREM 1:
    Encoding any valid `SourceNetlist` into a Kintex-7 `.bit` byte stream and decoding it
    fail-closed recovers a `DecodedEmu` whose per-slice `LUT6`/`CARRY4`/`FDRE`/`ffMux`
    configurations are identically equal to the source netlist. -/
theorem decodeBitToEmu_encodeNetlistToBit
    {n : Nat} (metaInfo : BitHeaderMeta) (idcode : BitVec 32)
    (nl : SourceNetlist n)
    (hm : BitHeaderMetaValid metaInfo)
    (hsize : 4 * (13 + 106 * n) < 2 ^ 32) :
    decodeBitToEmu idcode (fun i => (nl.slices i).far)
      (encodeNetlistToBit metaInfo idcode nl) =
      some { slices := fun i => (nl.slices i).cfg } := by
  unfold decodeBitToEmu encodeNetlistToBit
  simp only [bind, Option.bind]
  have hlen : 4 * (encodeFrameStream idcode (netlistFrameEntries nl)).length < 2 ^ 32 := by
    rw [encodeFrameStream_length_bound]
    exact hsize
  rw [decodeBitContainer_encodeBitContainer metaInfo _ hm hlen]
  simp only
  rw [decodeFrameStream_encodeFrameStream]
  simp only
  congr 1
  congr 1
  funext i
  have hnodup : ((netlistFrameEntries nl).map (·.far)).Nodup := by
    unfold netlistFrameEntries
    rw [List.map_ofFn]
    exact nodup_ofFn_of_injective (fun j => (nl.slices j).far) nl.distinctFar
  have hmem : { far := (nl.slices i).far, frame := encodeSliceToFrame (nl.slices i).cfg } ∈
      netlistFrameEntries nl := by
    unfold netlistFrameEntries
    rw [List.mem_ofFn]
    exact ⟨i, rfl⟩
  rw [applyEntriesToCram_lookup_nodup (netlistFrameEntries nl) zeroCram
        { far := (nl.slices i).far, frame := encodeSliceToFrame (nl.slices i).cfg }
        hmem hnodup]
  exact decodeFrameToSlice_stamp_encode (nl.slices i).cfg

/-- MASTER EQUIVALENCE THEOREM 2 (Initial / GRESTORE State):
    The decoded emulator's power-on / `GRESTORE` state equals the source netlist initial state. -/
theorem emuInit_eq_netlistInit
    {n : Nat} (metaInfo : BitHeaderMeta) (idcode : BitVec 32)
    (nl : SourceNetlist n)
    (hm : BitHeaderMetaValid metaInfo)
    (hsize : 4 * (13 + 106 * n) < 2 ^ 32) :
    ∃ emu,
      decodeBitToEmu idcode (fun i => (nl.slices i).far)
        (encodeNetlistToBit metaInfo idcode nl) = some emu ∧
      emuInit emu = netlistInit nl := by
  refine ⟨{ slices := fun i => (nl.slices i).cfg },
    decodeBitToEmu_encodeNetlistToBit metaInfo idcode nl hm hsize, rfl⟩

/-- MASTER EQUIVALENCE THEOREM 3 (Single-Cycle Step Equivalence):
    For every register state `st` and combinational cycle driver `drv`, the decoded
    bitstream emulator produces the exact same next register state AND per-slice
    `LUT6`/`CARRY4`/`FDRE` outputs as the source netlist. -/
theorem emuStep_eq_netlistStep
    {n : Nat} (metaInfo : BitHeaderMeta) (idcode : BitVec 32)
    (nl : SourceNetlist n)
    (hm : BitHeaderMetaValid metaInfo)
    (hsize : 4 * (13 + 106 * n) < 2 ^ 32) :
    ∃ emu,
      decodeBitToEmu idcode (fun i => (nl.slices i).far)
        (encodeNetlistToBit metaInfo idcode nl) = some emu ∧
      ∀ (st : NetlistState n) (drv : CycleDriver n),
        emuStep emu st drv = netlistStep nl st drv := by
  refine ⟨{ slices := fun i => (nl.slices i).cfg },
    decodeBitToEmu_encodeNetlistToBit metaInfo idcode nl hm hsize, fun _ _ => rfl⟩

/-- MASTER EQUIVALENCE THEOREM 4 (Arbitrary Multi-Cycle Trace Equivalence):
    For any finite sequence of clock-cycle input drivers `drivers`, running the hardware
    emulator decoded from the `.bit` file yields a state trace bit-for-bit identical to
    the source netlist semantics. -/
theorem emuRun_eq_netlistRun
    {n : Nat} (metaInfo : BitHeaderMeta) (idcode : BitVec 32)
    (nl : SourceNetlist n)
    (hm : BitHeaderMetaValid metaInfo)
    (hsize : 4 * (13 + 106 * n) < 2 ^ 32) :
    ∃ emu,
      decodeBitToEmu idcode (fun i => (nl.slices i).far)
        (encodeNetlistToBit metaInfo idcode nl) = some emu ∧
      ∀ (drivers : List (CycleDriver n)),
        emuRun emu drivers = netlistRun nl drivers := by
  refine ⟨{ slices := fun i => (nl.slices i).cfg },
    decodeBitToEmu_encodeNetlistToBit metaInfo idcode nl hm hsize, ?_⟩
  intro drivers
  unfold emuRun netlistRun emuInit netlistInit
  have haux : ∀ (ds : List (CycleDriver n)) (st : NetlistState n),
      emuRunAux { slices := fun i => (nl.slices i).cfg } st ds = netlistRunAux nl st ds := by
    intro ds
    induction ds with
    | nil => intro _; rfl
    | cons d rest ih =>
      intro st
      unfold emuRunAux netlistRunAux
      change st :: emuRunAux { slices := fun i => (nl.slices i).cfg }
          (netlistStep nl st d).1 rest =
        st :: netlistRunAux nl (netlistStep nl st d).1 rest
      rw [ih]
  exact haux drivers _

/-! =========================================================================
    SECTION 5: CONCRETE KERNEL-VERIFIED WITNESS & 6 NEGATIVE-CONTROL PROOFS
    ========================================================================= -/

/-- Minimal valid `.bit` header metadata (`design="k7"`, `part="xc7k"`, `date="26"`, `time="00"`). -/
def sampleMeta : BitHeaderMeta :=
  { design := [0x6B, 0x37]
    part   := [0x78, 0x63, 0x37, 0x6B]
    date   := [0x32, 0x36]
    time   := [0x30, 0x30] }

theorem sampleMeta_valid : BitHeaderMetaValid sampleMeta := by
  unfold BitHeaderMetaValid TlvStrValid sampleMeta
  decide

/-- Sample Kintex-7 CLB frame address (`blockType=0, top=false, row=0, col=2, minor=26`). -/
def sampleFar0 : FarAddr :=
  { blockType := ⟨0, by decide⟩, topBottom := false,
    row := ⟨0, by decide⟩, col := ⟨2, by decide⟩, minor := ⟨26, by decide⟩ }

/-- Concrete 3-bit saturating counter (`0..7`) LUT6 truth tables:
    `next(q) = if q == 7 then 7 else q + 1`, with bit 0..2 in `I0..I2`. -/
def satCnt3Lut0 : BitVec 64 := 0xD5D5D5D5D5D5D5D5#64
def satCnt3Lut1 : BitVec 64 := 0xE6E6E6E6E6E6E6E6#64
def satCnt3Lut2 : BitVec 64 := 0xF8F8F8F8F8F8F8F8#64

def satCnt3SliceCfg : SliceConfig :=
  { lutInit := fun k =>
      match k.val with
      | 0 => satCnt3Lut0
      | 1 => satCnt3Lut1
      | 2 => satCnt3Lut2
      | _ => 0#64
    preCyInit := .const0
    fdre := fun k =>
      { initVal := k.val == 0  -- power-on value `1` (tests active-low ZINI on slot 0!)
        ceInv := false
        rInv := false }
    ffMux := fun _ => .fromLut6 }

def satCnt3Netlist : SourceNetlist 1 :=
  { slices := fun _ => { far := sampleFar0, cfg := satCnt3SliceCfg }
    distinctFar := fun i j hij => absurd (Subsingleton.elim i j) hij }

/-- Feedback cycle driver feeding `Q[2:0]` back into `I[2:0]` of the saturating counter. -/
def satCnt3Driver (ce rst : Bool) : CycleDriver 1 :=
  fun st _ =>
    let q := st ⟨0, by decide⟩
    let lin : Lut6In := {
      i0 := q ⟨0, by decide⟩, i1 := q ⟨1, by decide⟩, i2 := q ⟨2, by decide⟩,
      i3 := false, i4 := false, i5 := false
    }
    { lutIn := fun _ => lin, cyinit := false, cin := false, ce := ce, rst := rst }

/-- CONCRETE WITNESS: The 3-bit saturating counter encodes into a Kintex-7 `.bit` byte stream,
    decodes fail-closed, and its emulator trace equals the source netlist trace across
    initial power-on (`1`) -> increment (`2`, `3`) -> hold (`3`) -> reset (`0`). -/
theorem concrete_satCnt3_bit_roundtrip_trace :
    ∃ emu,
      decodeBitToEmu K7_IDCODE_XC7K70T (fun _ => sampleFar0)
        (encodeNetlistToBit sampleMeta K7_IDCODE_XC7K70T satCnt3Netlist) = some emu ∧
      emuRun emu
        [satCnt3Driver true false, satCnt3Driver true false,
         satCnt3Driver false false, satCnt3Driver true true] =
      netlistRun satCnt3Netlist
        [satCnt3Driver true false, satCnt3Driver true false,
         satCnt3Driver false false, satCnt3Driver true true] := by
  have h := emuRun_eq_netlistRun sampleMeta K7_IDCODE_XC7K70T satCnt3Netlist
    sampleMeta_valid (by decide)
  rcases h with ⟨emu, hdec, hrun⟩
  exact ⟨emu, hdec, hrun _⟩

/-- Concrete functional check: saturating counter starts at `1`, steps to `2`, `3`, holds `3`,
    and resets to `0`. -/
theorem concrete_satCnt3_values :
    let trace := netlistRun satCnt3Netlist
      [satCnt3Driver true false, satCnt3Driver true false,
       satCnt3Driver false false, satCnt3Driver true true]
    let vals := trace.map fun st =>
      let q := st ⟨0, by decide⟩
      boolToNat (q ⟨0, by decide⟩) + 2 * boolToNat (q ⟨1, by decide⟩) +
      4 * boolToNat (q ⟨2, by decide⟩)
    vals = [1, 2, 3, 3, 0] := by
  decide

/-! ### 6 Sharp Negative-Control Fault-Injection Refutations -/

/-- NEGATIVE CONTROL 1: Flipping bit 0 of a LUT6 `INIT` frame bit breaks emulator step equivalence. -/
theorem neg_bit_flip_corrupts_lut6_step :
    let fr := encodeSliceToFrame satCnt3SliceCfg
    let corrupted := frameSetBit fr (lutBitCoord ⟨0, by decide⟩ ⟨0, by decide⟩)
      (!(frameGetBit fr (lutBitCoord ⟨0, by decide⟩ ⟨0, by decide⟩)))
    let dec := decodeFrameToSlice corrupted
    evalLut6 (dec.lutInit ⟨0, by decide⟩) (Lut6In.mk false false false false false false) ≠
    evalLut6 (satCnt3SliceCfg.lutInit ⟨0, by decide⟩) (Lut6In.mk false false false false false false) := by
  dsimp only [decodeFrameToSlice, evalLut6]
  rw [getLsbD_bvOfFn]
  have h0 : (Lut6In.toIndex (Lut6In.mk false false false false false false)) = ⟨0, by decide⟩ := rfl
  simp only [h0, show (0 : Nat) < 64 from by decide, ↓reduceDIte]
  rw [frameGetBit_set_same, frameGetBit_encodeSliceToFrame]
  decide

/-- NEGATIVE CONTROL 2: Omitting active-low `ZINI` inversion breaks `FDRE` power-on state
    when `initVal = true`. -/
theorem neg_missing_zini_inversion_breaks_init :
    let fr := encodeSliceToFrame satCnt3SliceCfg
    let rawZiniBit := frameGetBit fr (fdreZiniCoord ⟨0, by decide⟩)
    rawZiniBit ≠ initFdreState (satCnt3SliceCfg.fdre ⟨0, by decide⟩) := by
  dsimp only
  rw [frameGetBit_encodeSliceToFrame]
  decide

/-- NEGATIVE CONTROL 3: Mutating `IDCODE` in the `.bit` stream causes fail-closed rejection. -/
theorem neg_wrong_idcode_rejected :
    decodeFrameStream K7_IDCODE_XC7K70T
      (encodeFrameStream (K7_IDCODE_XC7K70T ^^^ 1#32) []) = none := by
  decide

private theorem icapEccWordAux_zero (base : Nat) (k : Nat) (ecc : BitVec 32) :
    icapEccWordAux base 0#32 k ecc = ecc := by
  induction k generalizing ecc with
  | zero => rfl
  | succ m ih =>
    unfold icapEccWordAux
    simp only [BitVec.getLsbD_zero, Bool.false_eq_true, ↓reduceIte]
    exact ih ecc

private theorem icapEccWord_zero (idx : Fin K7_FRAME_WORDS) (ecc : BitVec 32) :
    icapEccWord idx 0#32 ecc = ecc := by
  unfold icapEccWord
  have hmask : (if idx.val == K7_ECC_WORD_IDX then (0#32 : BitVec 32) &&& 0xFFFFE000#32 else 0#32) = 0#32 := by
    split <;> simp
  rw [hmask]
  exact icapEccWordAux_zero _ _ _

private theorem computeFrameEccAux_zeroFrame (n : Nat) (hn : n ≤ K7_FRAME_WORDS) (ecc : BitVec 32) :
    computeFrameEccAux zeroFrame n hn ecc = ecc := by
  induction n generalizing ecc with
  | zero => rfl
  | succ k ih =>
    unfold computeFrameEccAux zeroFrame
    rw [icapEccWord_zero]
    exact ih (by omega) ecc

private theorem computeFrameEcc_zeroFrame : computeFrameEcc zeroFrame = 0#32 := by
  unfold computeFrameEcc
  rw [computeFrameEccAux_zeroFrame]
  decide

private theorem stampFrameEcc_zeroFrame : stampFrameEcc zeroFrame = zeroFrame := by
  funext idx
  unfold stampFrameEcc
  rw [computeFrameEcc_zeroFrame]
  unfold zeroFrame
  split <;> decide

private theorem computeFrameEccAux_flipped_tail (fr : Frame) (n : Nat) (hn : n ≤ K7_FRAME_WORDS)
    (hzero : ∀ k (hk : k < n), k ≠ 0 → fr ⟨k, by omega⟩ = 0#32) (ecc : BitVec 32) :
    computeFrameEccAux fr n hn ecc =
      if _ : n = 0 then ecc else icapEccWord ⟨0, by decide⟩ (fr ⟨0, by decide⟩) ecc := by
  induction n generalizing ecc with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero =>
      unfold computeFrameEccAux
      simp only [computeFrameEccAux, Nat.succ_ne_zero, ↓reduceDIte]
    | succ m =>
      unfold computeFrameEccAux
      have hfm : fr ⟨m + 1, by omega⟩ = 0#32 := hzero (m + 1) (by omega) (by omega)
      rw [hfm, icapEccWord_zero]
      rw [ih (by omega) (fun j hj hne => hzero j (by omega) hne)]
      simp

/-- NEGATIVE CONTROL 4: Flipping bit 0 of word 0 in a stamped frame without recomputing
    word-50 `icap_ecc` is caught by `verifyFrameEcc`. -/
theorem neg_corrupted_ecc_detected :
    let fr := stampFrameEcc zeroFrame
    let flipped := frameSetBit fr ⟨0, by decide⟩ true
    verifyFrameEcc flipped = false := by
  dsimp only
  rw [stampFrameEcc_zeroFrame]
  unfold verifyFrameEcc
  have hw50 : frameSetBit zeroFrame ⟨0, by decide⟩ true ⟨K7_ECC_WORD_IDX, by decide⟩ = 0#32 := by
    decide
  rw [hw50]
  unfold computeFrameEcc
  rw [computeFrameEccAux_flipped_tail]
  · have hne0 : ¬ (K7_FRAME_WORDS = 0) := by decide
    simp only [hne0, ↓reduceDIte]
    decide
  · intro k hk hne
    unfold frameSetBit bitCoordToWordBit zeroFrame
    have hneq : (⟨k, by omega⟩ : Fin K7_FRAME_WORDS) ≠ ⟨0, by decide⟩ := by
      intro h; exact hne (congrArg Fin.val h)
    simp only [hneq, ↓reduceIte]

/-- NEGATIVE CONTROL 5: Corrupting byte 0 of the 13-byte `.bit` magic header causes
    `decodeBitContainer` to fail closed (`none`). -/
theorem neg_corrupted_magic_rejected :
    let raw := encodeBitContainer sampleMeta []
    let bad := match raw with | _ :: xs => 0xFF :: xs | [] => []
    decodeBitContainer bad = none := by
  decide

/-- NEGATIVE CONTROL 6: Mis-decoding `CARRY4` `PRECYINIT` (`const0` vs `const1`) breaks
    4-bit addition output on `0 + 0`. -/
theorem neg_carry4_precyinit_mismatch_breaks_add :
    let inp : Carry4In := {
      cyinit := false, cin := false,
      s0 := false, s1 := false, s2 := false, s3 := false,
      di0 := false, di1 := false, di2 := false, di3 := false
    }
    (evalCarry4 .const0 inp).o0 ≠ (evalCarry4 .const1 inp).o0 := by
  decide

end ZedVerify.Kintex7BitstreamEmuRoundtripSound
