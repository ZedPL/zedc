/-
  Xilinx 7-Series Bitstream Framing, 32-Bit FAR Bitfield Injectivity,
  101-Word Frame Boundaries, and 37-Bit Castagnoli CRC-32C Integrity Soundness
  ============================================================================

  Standalone zero-import, zero-trust Lean 4 formalization aligned with:
    - Xilinx UG470 (7 Series FPGAs Configuration User Guide):
        Tables 5-21, 5-23, 5-24, 5-25, 5-26, and CRC-32C hardware register check
    - Zed reference implementation: `zed/lib/fpga/kintex7_bitstream_crc.zed`

  Zero-trust guarantees:
    - ZERO external imports (pure core Lean 4 only)
    - ZERO `sorry`, `admit`, `axiom`, `unsafe`, `partial`, or `native_decide`
    - Verified under `lean --trust=0 -DwarningAsError=true`
-/

namespace Xilinx7SeriesBitCrc32cPacketSound

/-! ## Section 1: UG470 Constants, Opcodes, Registers, Commands & Kintex-7 IDCODEs -/

def XC7_DUMMY_WORD        : BitVec 32 := 0xFFFFFFFF#32
def XC7_BUS_WIDTH_SYNC    : BitVec 32 := 0x000000BB#32
def XC7_BUS_WIDTH_DETECT  : BitVec 32 := 0x11220044#32
def XC7_SYNC_WORD         : BitVec 32 := 0xAA995566#32
def XC7_NOOP_WORD         : BitVec 32 := 0x20000000#32
def XC7_CRC32C_POLY_REF   : BitVec 32 := 0x82F63B78#32
def XC7_CRC32C_INIT       : BitVec 32 := 0x00000000#32

def XC7_FRAME_LOWER_WORDS : Nat := 50
def XC7_FRAME_HCLK_INDEX  : Nat := 50
def XC7_FRAME_UPPER_WORDS : Nat := 50
def XC7_FRAME_WORDS       : Nat := 101
def XC7_FRAME_BYTES       : Nat := 404
def XC7_FRAME_BITS        : Nat := 3232

def XC7_TYPE1_MAX_WORDS   : Nat := 2047
def XC7_TYPE2_MAX_WORDS   : Nat := 134217727

/-- 2-bit packet opcode (UG470 Table 5-21, bits `[28:27]`). -/
inductive PacketOpcode where
  | nop
  | read
  | write
  | reserved
  deriving DecidableEq, Repr

namespace PacketOpcode

def toNat : PacketOpcode → Nat
  | .nop      => 0
  | .read     => 1
  | .write    => 2
  | .reserved => 3

def ofNat? : Nat → Option PacketOpcode
  | 0 => some .nop
  | 1 => some .read
  | 2 => some .write
  | 3 => some .reserved
  | _ => none

theorem toNat_lt (op : PacketOpcode) : op.toNat < 4 := by
  cases op <;> decide

theorem ofNat?_toNat (op : PacketOpcode) : ofNat? op.toNat = some op := by
  cases op <;> rfl

theorem toNat_injective {a b : PacketOpcode} (h : a.toNat = b.toNat) : a = b := by
  have h' : ofNat? a.toNat = ofNat? b.toNat := congrArg ofNat? h
  rw [ofNat?_toNat, ofNat?_toNat] at h'
  injection h'

end PacketOpcode

/-- 5-bit configuration register addresses (UG470 Table 5-24, bits `[17:13]`). -/
inductive ConfigReg where
  | crc
  | far
  | fdri
  | fdro
  | cmd
  | ctl0
  | mask
  | stat
  | lout
  | cor0
  | mfwr
  | cbc
  | idcode
  | axss
  | cor1
  | wbstar
  | timer
  | bootsts
  | ctl1
  | bspi
  deriving DecidableEq, Repr

namespace ConfigReg

def toNat : ConfigReg → Nat
  | .crc     => 0
  | .far     => 1
  | .fdri    => 2
  | .fdro    => 3
  | .cmd     => 4
  | .ctl0    => 5
  | .mask    => 6
  | .stat    => 7
  | .lout    => 8
  | .cor0    => 9
  | .mfwr    => 10
  | .cbc     => 11
  | .idcode  => 12
  | .axss    => 13
  | .cor1    => 14
  | .wbstar  => 16
  | .timer   => 17
  | .bootsts => 22
  | .ctl1    => 24
  | .bspi    => 31

def toBV5 (r : ConfigReg) : BitVec 5 := BitVec.ofNat 5 r.toNat

def ofNat? : Nat → Option ConfigReg
  | 0  => some .crc
  | 1  => some .far
  | 2  => some .fdri
  | 3  => some .fdro
  | 4  => some .cmd
  | 5  => some .ctl0
  | 6  => some .mask
  | 7  => some .stat
  | 8  => some .lout
  | 9  => some .cor0
  | 10 => some .mfwr
  | 11 => some .cbc
  | 12 => some .idcode
  | 13 => some .axss
  | 14 => some .cor1
  | 16 => some .wbstar
  | 17 => some .timer
  | 22 => some .bootsts
  | 24 => some .ctl1
  | 31 => some .bspi
  | _  => none

theorem toNat_lt (r : ConfigReg) : r.toNat < 32 := by
  cases r <;> decide

theorem ofNat?_toNat (r : ConfigReg) : ofNat? r.toNat = some r := by
  cases r <;> rfl

theorem toNat_injective {a b : ConfigReg} (h : a.toNat = b.toNat) : a = b := by
  have h' : ofNat? a.toNat = ofNat? b.toNat := congrArg ofNat? h
  rw [ofNat?_toNat, ofNat?_toNat] at h'
  injection h'

end ConfigReg

/-- Configuration CMD register command codes (UG470 Table 5-25). -/
inductive ConfigCmd where
  | nullCmd
  | wcfg
  | mfw
  | dghigh
  | rcfg
  | start
  | rcrc
  | aghigh
  | switchCmd
  | grestore
  | shutdown
  | desync
  | iprog
  | crcc
  | ltimer
  deriving DecidableEq, Repr

namespace ConfigCmd

def toNat : ConfigCmd → Nat
  | .nullCmd   => 0
  | .wcfg      => 1
  | .mfw       => 2
  | .dghigh    => 3
  | .rcfg      => 4
  | .start     => 5
  | .rcrc      => 7
  | .aghigh    => 8
  | .switchCmd => 9
  | .grestore  => 10
  | .shutdown  => 11
  | .desync    => 13
  | .iprog     => 15
  | .crcc      => 16
  | .ltimer    => 17

def toBV32 (c : ConfigCmd) : BitVec 32 := BitVec.ofNat 32 c.toNat

def ofNat? : Nat → Option ConfigCmd
  | 0  => some .nullCmd
  | 1  => some .wcfg
  | 2  => some .mfw
  | 3  => some .dghigh
  | 4  => some .rcfg
  | 5  => some .start
  | 7  => some .rcrc
  | 8  => some .aghigh
  | 9  => some .switchCmd
  | 10 => some .grestore
  | 11 => some .shutdown
  | 13 => some .desync
  | 15 => some .iprog
  | 16 => some .crcc
  | 17 => some .ltimer
  | _  => none

theorem ofNat?_toNat (c : ConfigCmd) : ofNat? c.toNat = some c := by
  cases c <;> rfl

end ConfigCmd

/-- Supported Kintex-7 parts and their JTAG/IDCODE values (UG470 Table 1-1). -/
inductive Kintex7Part where
  | xc7k70t
  | xc7k160t
  | xc7k325t
  | xc7k410t
  deriving DecidableEq, Repr

namespace Kintex7Part

def idcode : Kintex7Part → BitVec 32
  | .xc7k70t  => 0x03647093#32
  | .xc7k160t => 0x0364C093#32
  | .xc7k325t => 0x03651093#32
  | .xc7k410t => 0x03656093#32

theorem idcode_injective {a b : Kintex7Part} (h : a.idcode = b.idcode) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [idcode] at h)

end Kintex7Part


/-! ## Section 2: Type-1 & Type-2 Packet Header Codec (UG470 Tables 5-21, 5-23) -/

/--
  Type-1 Packet Header (32 bits):
    `[31:29]` = `001` (header type = 1, weight `536870912 = 2^29`)
    `[28:27]` = opcode (2 bits, weight `134217728 = 2^27`)
    `[26:18]` = `0` (9 reserved bits)
    `[17:13]` = register address (5 bits, weight `8192 = 2^13`)
    `[12:11]` = `0` (2 reserved bits)
    `[10:0]`  = word count (11 bits, `< 2048`)
-/
structure Type1Header where
  op        : PacketOpcode
  regAddr   : Nat
  wordCount : Nat
  deriving DecidableEq, Repr

def Type1Header.WellFormed (h : Type1Header) : Prop :=
  h.regAddr < 32 ∧ h.wordCount < 2048

/--
  Type-2 Packet Header (32 bits):
    `[31:29]` = `010` (header type = 2, weight `536870912 = 2^29`)
    `[28:27]` = opcode (2 bits, weight `134217728 = 2^27`)
    `[26:0]`  = word count (27 bits, `< 134217728`)
-/
structure Type2Header where
  op        : PacketOpcode
  wordCount : Nat
  deriving DecidableEq, Repr

def Type2Header.WellFormed (h : Type2Header) : Prop :=
  h.wordCount < 134217728

inductive DecodedHeader where
  | type1 (h : Type1Header)
  | type2 (h : Type2Header)
  deriving DecidableEq, Repr

def encodeType1Nat : Type1Header → Nat
  | ⟨op, reg, wc⟩ => 536870912 + op.toNat * 134217728 + reg * 8192 + wc

def encodeType2Nat : Type2Header → Nat
  | ⟨op, wc⟩ => 1073741824 + op.toNat * 134217728 + wc

def encodeType1Word (h : Type1Header) : BitVec 32 :=
  BitVec.ofNat 32 (encodeType1Nat h)

def encodeType2Word (h : Type2Header) : BitVec 32 :=
  BitVec.ofNat 32 (encodeType2Nat h)

/-- Canonical decoder checking header type and all reserved bits without `let` bindings. -/
def decodeHeaderNat (n : Nat) : Option DecodedHeader :=
  if n / 536870912 = 1 then
    if (n / 262144) % 512 = 0 ∧ (n / 2048) % 4 = 0 then
      match PacketOpcode.ofNat? ((n / 134217728) % 4) with
      | some op => some (.type1 ⟨op, (n / 8192) % 32, n % 2048⟩)
      | none    => none
    else
      none
  else if n / 536870912 = 2 then
    match PacketOpcode.ofNat? ((n / 134217728) % 4) with
    | some op => some (.type2 ⟨op, n % 134217728⟩)
    | none    => none
  else
    none

def decodeHeader (w : BitVec 32) : Option DecodedHeader :=
  decodeHeaderNat w.toNat

theorem encodeType1Nat_lt_u32 (h : Type1Header) (hwf : h.WellFormed) :
    encodeType1Nat h < 4294967296 := by
  rcases h with ⟨op, reg, wc⟩
  have hop := op.toNat_lt
  rcases hwf with ⟨hreg, hwc⟩
  dsimp only at hreg hwc
  rw [encodeType1Nat]
  omega

theorem encodeType2Nat_lt_u32 (h : Type2Header) (hwf : h.WellFormed) :
    encodeType2Nat h < 4294967296 := by
  rcases h with ⟨op, wc⟩
  have hop := op.toNat_lt
  unfold Type2Header.WellFormed at hwf
  dsimp only at hwf
  rw [encodeType2Nat]
  omega

private theorem nat_div_eq {n q d : Nat} (hd : 0 < d) (h1 : q * d ≤ n) (h2 : n < (q + 1) * d) :
    n / d = q := by
  have hle : q ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr h1
  have hlt : n / d < q + 1 := (Nat.div_lt_iff_lt_mul hd).mpr h2
  omega

private theorem nat_mod_eq {n q d r : Nat} (heq : n = q * d + r) (hr : r < d) :
    n % d = r := by
  rw [heq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem decodeHeaderNat_encodeType1Nat (h : Type1Header) (hwf : h.WellFormed) :
    decodeHeaderNat (encodeType1Nat h) = some (.type1 h) := by
  rcases h with ⟨op, reg, wc⟩
  have hop := op.toNat_lt
  rcases hwf with ⟨hreg, hwc⟩
  dsimp only at hreg hwc
  rw [decodeHeaderNat, encodeType1Nat]
  rw [
    show (536870912 + op.toNat * 134217728 + reg * 8192 + wc) / 536870912 = 1 from
      nat_div_eq (by omega) (by omega) (by omega),
    show (536870912 + op.toNat * 134217728 + reg * 8192 + wc) / 262144 = 2048 + op.toNat * 512 from
      nat_div_eq (by omega) (by omega) (by omega),
    show (2048 + op.toNat * 512) % 512 = 0 from
      nat_mod_eq (q := 4 + op.toNat) (by omega) (by omega),
    show (536870912 + op.toNat * 134217728 + reg * 8192 + wc) / 2048 =
        262144 + op.toNat * 65536 + reg * 4 from
      nat_div_eq (by omega) (by omega) (by omega),
    show (262144 + op.toNat * 65536 + reg * 4) % 4 = 0 from
      nat_mod_eq (q := 65536 + op.toNat * 16384 + reg) (by omega) (by omega),
    show (536870912 + op.toNat * 134217728 + reg * 8192 + wc) / 134217728 = 4 + op.toNat from
      nat_div_eq (by omega) (by omega) (by omega),
    show (4 + op.toNat) % 4 = op.toNat from
      nat_mod_eq (q := 1) (by omega) (by omega),
    show (536870912 + op.toNat * 134217728 + reg * 8192 + wc) / 8192 =
        65536 + op.toNat * 16384 + reg from
      nat_div_eq (by omega) (by omega) (by omega),
    show (65536 + op.toNat * 16384 + reg) % 32 = reg from
      nat_mod_eq (q := 2048 + op.toNat * 512) (by omega) (by omega),
    show (536870912 + op.toNat * 134217728 + reg * 8192 + wc) % 2048 = wc from
      nat_mod_eq (q := 262144 + op.toNat * 65536 + reg * 4) (by omega) (by omega)
  ]
  simp [PacketOpcode.ofNat?_toNat]

theorem decodeHeaderNat_encodeType2Nat (h : Type2Header) (hwf : h.WellFormed) :
    decodeHeaderNat (encodeType2Nat h) = some (.type2 h) := by
  rcases h with ⟨op, wc⟩
  have hop := op.toNat_lt
  unfold Type2Header.WellFormed at hwf
  dsimp only at hwf
  rw [decodeHeaderNat, encodeType2Nat]
  rw [
    show (1073741824 + op.toNat * 134217728 + wc) / 536870912 = 2 from
      nat_div_eq (by omega) (by omega) (by omega),
    show (1073741824 + op.toNat * 134217728 + wc) / 134217728 = 8 + op.toNat from
      nat_div_eq (by omega) (by omega) (by omega),
    show (8 + op.toNat) % 4 = op.toNat from
      nat_mod_eq (q := 2) (by omega) (by omega),
    show (1073741824 + op.toNat * 134217728 + wc) % 134217728 = wc from
      nat_mod_eq (q := 8 + op.toNat) (by omega) (by omega)
  ]
  simp [PacketOpcode.ofNat?_toNat]

theorem decodeHeader_encodeType1Word (h : Type1Header) (hwf : h.WellFormed) :
    decodeHeader (encodeType1Word h) = some (.type1 h) := by
  unfold decodeHeader encodeType1Word
  have hlt : encodeType1Nat h < 2 ^ 32 := encodeType1Nat_lt_u32 h hwf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact decodeHeaderNat_encodeType1Nat h hwf

theorem decodeHeader_encodeType2Word (h : Type2Header) (hwf : h.WellFormed) :
    decodeHeader (encodeType2Word h) = some (.type2 h) := by
  unfold decodeHeader encodeType2Word
  have hlt : encodeType2Nat h < 2 ^ 32 := encodeType2Nat_lt_u32 h hwf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact decodeHeaderNat_encodeType2Nat h hwf

theorem encodeType1Word_injective {a b : Type1Header}
    (ha : a.WellFormed) (hb : b.WellFormed)
    (heq : encodeType1Word a = encodeType1Word b) : a = b := by
  have hd : decodeHeader (encodeType1Word a) = decodeHeader (encodeType1Word b) :=
    congrArg decodeHeader heq
  rw [decodeHeader_encodeType1Word a ha, decodeHeader_encodeType1Word b hb] at hd
  injection hd with h1
  injection h1

theorem encodeType2Word_injective {a b : Type2Header}
    (ha : a.WellFormed) (hb : b.WellFormed)
    (heq : encodeType2Word a = encodeType2Word b) : a = b := by
  have hd : decodeHeader (encodeType2Word a) = decodeHeader (encodeType2Word b) :=
    congrArg decodeHeader heq
  rw [decodeHeader_encodeType2Word a ha, decodeHeader_encodeType2Word b hb] at hd
  injection hd with h1
  injection h1

theorem type1_type2_header_disjoint (h1 : Type1Header) (h2 : Type2Header)
    (hwf1 : h1.WellFormed) (hwf2 : h2.WellFormed) :
    encodeType1Word h1 ≠ encodeType2Word h2 := by
  intro heq
  have hd : decodeHeader (encodeType1Word h1) = decodeHeader (encodeType2Word h2) :=
    congrArg decodeHeader heq
  rw [decodeHeader_encodeType1Word h1 hwf1, decodeHeader_encodeType2Word h2 hwf2] at hd
  cases hd

theorem encodeType1_noop_eq_XC7_NOOP_WORD :
    encodeType1Word ⟨.nop, 0, 0⟩ = XC7_NOOP_WORD := by
  decide

theorem syncWord_not_valid_header : decodeHeader XC7_SYNC_WORD = none := by
  decide


/-! ## Section 3: 32-Bit Frame Address Register (FAR) Bitfield Injectivity (UG470 Table 5-26) -/

/--
  32-bit Xilinx 7-Series Frame Address Register (FAR):
    `[31:26]` = `0` (6 reserved bits)
    `[25:23]` = `blockType` (3 bits, `< 8`, weight `8388608 = 2^23`)
    `[22]`    = `topBot`    (1 bit,  `< 2`, weight `4194304 = 2^22`)
    `[21:17]` = `row`       (5 bits, `< 32`, weight `131072 = 2^17`)
    `[16:7]`  = `col`       (10 bits, `< 1024`, weight `128 = 2^7`)
    `[6:0]`   = `minor`     (7 bits, `< 128`, weight `1`)
-/
structure FrameAddress where
  blockType : Nat
  topBot    : Nat
  row       : Nat
  col       : Nat
  minor     : Nat
  deriving DecidableEq, Repr

def FrameAddress.WellFormed (f : FrameAddress) : Prop :=
  f.blockType < 8 ∧ f.topBot < 2 ∧ f.row < 32 ∧ f.col < 1024 ∧ f.minor < 128

def encodeFarNat : FrameAddress → Nat
  | ⟨bt, tb, rw0, cl, mn⟩ => bt * 8388608 + tb * 4194304 + rw0 * 131072 + cl * 128 + mn

def encodeFarWord (f : FrameAddress) : BitVec 32 :=
  BitVec.ofNat 32 (encodeFarNat f)

def decodeFarNat (n : Nat) : Option FrameAddress :=
  if n / 67108864 = 0 then
    some ⟨(n / 8388608) % 8, (n / 4194304) % 2, (n / 131072) % 32, (n / 128) % 1024, n % 128⟩
  else
    none

def decodeFarWord (w : BitVec 32) : Option FrameAddress :=
  decodeFarNat w.toNat

theorem encodeFarNat_lt_reserved_bound (f : FrameAddress) (hwf : f.WellFormed) :
    encodeFarNat f < 67108864 := by
  rcases f with ⟨bt, tb, rw0, cl, mn⟩
  rcases hwf with ⟨hb, ht, hr, hc, hm⟩
  dsimp only at hb ht hr hc hm
  rw [encodeFarNat]
  omega

theorem decodeFarNat_encodeFarNat (f : FrameAddress) (hwf : f.WellFormed) :
    decodeFarNat (encodeFarNat f) = some f := by
  rcases f with ⟨bt, tb, rw0, cl, mn⟩
  rcases hwf with ⟨hb, ht, hr, hc, hm⟩
  dsimp only at hb ht hr hc hm
  rw [decodeFarNat, encodeFarNat]
  rw [
    show (bt * 8388608 + tb * 4194304 + rw0 * 131072 + cl * 128 + mn) / 67108864 = 0 from
      nat_div_eq (by omega) (by omega) (by omega),
    show (bt * 8388608 + tb * 4194304 + rw0 * 131072 + cl * 128 + mn) / 8388608 = bt from
      nat_div_eq (by omega) (by omega) (by omega),
    Nat.mod_eq_of_lt hb,
    show (bt * 8388608 + tb * 4194304 + rw0 * 131072 + cl * 128 + mn) / 4194304 =
        bt * 2 + tb from
      nat_div_eq (by omega) (by omega) (by omega),
    show (bt * 2 + tb) % 2 = tb from
      nat_mod_eq (q := bt) (by omega) (by omega),
    show (bt * 8388608 + tb * 4194304 + rw0 * 131072 + cl * 128 + mn) / 131072 =
        bt * 64 + tb * 32 + rw0 from
      nat_div_eq (by omega) (by omega) (by omega),
    show (bt * 64 + tb * 32 + rw0) % 32 = rw0 from
      nat_mod_eq (q := bt * 2 + tb) (by omega) (by omega),
    show (bt * 8388608 + tb * 4194304 + rw0 * 131072 + cl * 128 + mn) / 128 =
        bt * 65536 + tb * 32768 + rw0 * 1024 + cl from
      nat_div_eq (by omega) (by omega) (by omega),
    show (bt * 65536 + tb * 32768 + rw0 * 1024 + cl) % 1024 = cl from
      nat_mod_eq (q := bt * 64 + tb * 32 + rw0) (by omega) (by omega),
    show (bt * 8388608 + tb * 4194304 + rw0 * 131072 + cl * 128 + mn) % 128 = mn from
      nat_mod_eq (q := bt * 65536 + tb * 32768 + rw0 * 1024 + cl) (by omega) (by omega)
  ]
  simp

theorem decodeFarWord_encodeFarWord (f : FrameAddress) (hwf : f.WellFormed) :
    decodeFarWord (encodeFarWord f) = some f := by
  unfold decodeFarWord encodeFarWord
  have hlt : encodeFarNat f < 2 ^ 32 := by
    have h67 := encodeFarNat_lt_reserved_bound f hwf
    omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact decodeFarNat_encodeFarNat f hwf

theorem encodeFarWord_injective {a b : FrameAddress}
    (ha : a.WellFormed) (hb : b.WellFormed)
    (heq : encodeFarWord a = encodeFarWord b) : a = b := by
  have hd : decodeFarWord (encodeFarWord a) = decodeFarWord (encodeFarWord b) :=
    congrArg decodeFarWord heq
  rw [decodeFarWord_encodeFarWord a ha, decodeFarWord_encodeFarWord b hb] at hd
  injection hd

theorem decodeFarNat_rejects_reserved_bits (n : Nat) (h : n ≥ 67108864) :
    decodeFarNat n = none := by
  rw [decodeFarNat]
  have hne : n / 67108864 ≠ 0 := by omega
  simp [hne]

/-- Lexicographic strict order on well-formed FARs agrees with numeric `<` on `encodeFarNat`. -/
def FrameAddress.lexLt (a b : FrameAddress) : Prop :=
  a.blockType < b.blockType ∨
  (a.blockType = b.blockType ∧ a.topBot < b.topBot) ∨
  (a.blockType = b.blockType ∧ a.topBot = b.topBot ∧ a.row < b.row) ∨
  (a.blockType = b.blockType ∧ a.topBot = b.topBot ∧ a.row = b.row ∧ a.col < b.col) ∨
  (a.blockType = b.blockType ∧ a.topBot = b.topBot ∧ a.row = b.row ∧ a.col = b.col ∧ a.minor < b.minor)

theorem encodeFarNat_lt_iff_lexLt {a b : FrameAddress}
    (ha : a.WellFormed) (hb : b.WellFormed) :
    encodeFarNat a < encodeFarNat b ↔ a.lexLt b := by
  rcases a with ⟨ab, atb, ar, ac, am⟩
  rcases b with ⟨bb, btb, br, bc, bm⟩
  rcases ha with ⟨hab, hat, har, hac, ham⟩
  rcases hb with ⟨hbb, hbt, hbr, hbc, hbm⟩
  dsimp only at hab hat har hac ham hbb hbt hbr hbc hbm
  rw [encodeFarNat, encodeFarNat]
  unfold FrameAddress.lexLt
  dsimp only
  omega


/-! ## Section 4: 101-Word Frame Boundaries & Big-Endian `.bin` Serialization -/

theorem frame_partition_words :
    XC7_FRAME_LOWER_WORDS + 1 + XC7_FRAME_UPPER_WORDS = XC7_FRAME_WORDS := by
  rfl

theorem frame_byte_and_bit_sizes :
    XC7_FRAME_WORDS * 4 = XC7_FRAME_BYTES ∧ XC7_FRAME_WORDS * 32 = XC7_FRAME_BITS := by
  decide

/-- Type-1 packet word count (`[10:0]`, max 2047) fits at most 20 complete 101-word frames. -/
theorem type1_frame_capacity_iff (numFrames : Nat) :
    numFrames * XC7_FRAME_WORDS ≤ XC7_TYPE1_MAX_WORDS ↔ numFrames ≤ 20 := by
  unfold XC7_FRAME_WORDS XC7_TYPE1_MAX_WORDS
  omega

/-- Type-2 packet word count (`[26:0]`, max 134,217,727) accommodates up to 1,328,888 frames. -/
theorem type2_frame_capacity (numFrames : Nat) (h : numFrames ≤ 1328888) :
    numFrames * XC7_FRAME_WORDS ≤ XC7_TYPE2_MAX_WORDS := by
  unfold XC7_FRAME_WORDS XC7_TYPE2_MAX_WORDS
  omega

/-- Big-endian 4-byte encoding of a 32-bit configuration word (`.bin` byte order). -/
def wordToBytesBE (w : BitVec 32) : List UInt8 :=
  let n := w.toNat
  [ UInt8.ofNat ((n / 16777216) % 256),
    UInt8.ofNat ((n / 65536) % 256),
    UInt8.ofNat ((n / 256) % 256),
    UInt8.ofNat (n % 256) ]

def bytesToWordBE (b0 b1 b2 b3 : UInt8) : BitVec 32 :=
  BitVec.ofNat 32 (b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat)

private theorem uint8_toNat_ofNat_lt (n : Nat) (h : n < 256) :
    (UInt8.ofNat n).toNat = n := by
  simp [UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem bytesToWordBE_wordToBytesBE (w : BitVec 32) :
    bytesToWordBE
      (UInt8.ofNat ((w.toNat / 16777216) % 256))
      (UInt8.ofNat ((w.toNat / 65536) % 256))
      (UInt8.ofNat ((w.toNat / 256) % 256))
      (UInt8.ofNat (w.toNat % 256)) = w := by
  apply BitVec.eq_of_toNat_eq
  unfold bytesToWordBE
  rw [BitVec.toNat_ofNat,
      uint8_toNat_ofNat_lt _ (Nat.mod_lt _ (by omega)),
      uint8_toNat_ofNat_lt _ (Nat.mod_lt _ (by omega)),
      uint8_toNat_ofNat_lt _ (Nat.mod_lt _ (by omega)),
      uint8_toNat_ofNat_lt _ (Nat.mod_lt _ (by omega))]
  have hw : w.toNat < 4294967296 := w.isLt
  have hsum :
      ((w.toNat / 16777216) % 256) * 16777216 +
      ((w.toNat / 65536) % 256) * 65536 +
      ((w.toNat / 256) % 256) * 256 +
      (w.toNat % 256) = w.toNat := by omega
  rw [hsum]
  exact Nat.mod_eq_of_lt w.isLt

def serializeWordsBE : List (BitVec 32) → List UInt8
  | []      => []
  | w :: ws => wordToBytesBE w ++ serializeWordsBE ws

def deserializeWordsBE : List UInt8 → Option (List (BitVec 32))
  | []                      => some []
  | b0 :: b1 :: b2 :: b3 :: rest =>
      match deserializeWordsBE rest with
      | some ws => some (bytesToWordBE b0 b1 b2 b3 :: ws)
      | none    => none
  | _                       => none

theorem serializeWordsBE_length (ws : List (BitVec 32)) :
    (serializeWordsBE ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp only [serializeWordsBE, wordToBytesBE, List.length_append, List.length_cons,
        List.length_nil, ih]
      omega

theorem deserializeWordsBE_serializeWordsBE (ws : List (BitVec 32)) :
    deserializeWordsBE (serializeWordsBE ws) = some ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp only [serializeWordsBE, wordToBytesBE, List.cons_append, List.nil_append,
        deserializeWordsBE, ih, bytesToWordBE_wordToBytesBE]

theorem serializeFrame_length (frame : List (BitVec 32)) (h : frame.length = XC7_FRAME_WORDS) :
    (serializeWordsBE frame).length = XC7_FRAME_BYTES := by
  rw [serializeWordsBE_length, h]
  rfl


/-! ## Section 5: Hardware 37-Bit Castagnoli CRC-32C Algebraic Soundness & 1-Bit Flip Detection -/

/-- Single bit-serial LFSR step for reflected Castagnoli CRC-32C (`0x82F63B78`). -/
def crcStep (crc : BitVec 32) (bit : Bool) : BitVec 32 :=
  if (crc.getLsbD 0 != bit) then
    (crc >>> 1) ^^^ XC7_CRC32C_POLY_REF
  else
    crc >>> 1

/-- Shift `k` bits of `v` LSB-first starting at bit index `idx` into `crc`. -/
def crcShiftFrom {w : Nat} (crc : BitVec 32) (v : BitVec w) : Nat → Nat → BitVec 32
  | _, 0     => crc
  | i, k + 1 => crcShiftFrom (crcStep crc (v.getLsbD i)) v (i + 1) k

/-- Shift all `w` bits of `v` LSB-first into `crc`. -/
def crcShiftBV {w : Nat} (crc : BitVec 32) (v : BitVec w) : BitVec 32 :=
  crcShiftFrom crc v 0 w

/--
  Xilinx 7-series 37-bit hardware CRC-32C register-write update (UG470):
  shifts 32 bits of `data` LSB-first, then 5 bits of `reg` LSB-first.
-/
def crcUpdateReg (crc : BitVec 32) (reg : BitVec 5) (data : BitVec 32) : BitVec 32 :=
  crcShiftBV (crcShiftBV crc data) reg

/-- Fold `crcUpdateReg` over a sequence of `(reg, data)` configuration writes. -/
def crcUpdateStream (crc : BitVec 32) : List (BitVec 5 × BitVec 32) → BitVec 32
  | []              => crc
  | (r, d) :: rest  => crcUpdateStream (crcUpdateReg crc r d) rest

/-- Standard RFC 3720 byte-oriented CRC-32C (init `0xFFFFFFFF`, final XOR `0xFFFFFFFF`). -/
def crc32cBytesAux (crc : BitVec 32) : List UInt8 → BitVec 32
  | []      => crc
  | b :: bs => crc32cBytesAux (crcShiftBV crc (BitVec.ofNat 8 b.toNat)) bs

def crc32cBytes (bs : List UInt8) : BitVec 32 :=
  (crc32cBytesAux 0xFFFFFFFF#32 bs) ^^^ 0xFFFFFFFF#32

private theorem poly_msb : XC7_CRC32C_POLY_REF.getLsbD 31 = true := by
  decide

private theorem shr1_msb_false (x : BitVec 32) : (x >>> 1).getLsbD 31 = false := by
  simp

private theorem bv_xor_left_comm {n : Nat} (a b c : BitVec n) :
    a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc]

private theorem bv_xor_cancel_left {n : Nat} (a b : BitVec n) :
    a ^^^ (a ^^^ b) = b := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem xor_eq_zero_iff {n : Nat} (a b : BitVec n) : a ^^^ b = 0#n ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun z => z ^^^ b) h
    simp [BitVec.xor_assoc] at h1
    exact h1
  · intro h
    subst h
    simp

/-- GF(2)-linearity of a single CRC-32C LFSR step. -/
theorem crcStep_xor (c1 c2 : BitVec 32) (b1 b2 : Bool) :
    crcStep (c1 ^^^ c2) (b1 != b2) = crcStep c1 b1 ^^^ crcStep c2 b2 := by
  unfold crcStep
  rw [BitVec.getLsbD_xor, BitVec.ushiftRight_xor_distrib]
  cases hc1 : c1.getLsbD 0 <;> cases hc2 : c2.getLsbD 0 <;> cases b1 <;> cases b2 <;>
    simp [BitVec.xor_comm, bv_xor_left_comm, bv_xor_cancel_left]

theorem crcStep_zero : crcStep 0#32 false = 0#32 := by
  decide

/-- Kernel of `crcStep (·) false` is trivial: `crcStep x false = 0 → x = 0`. -/
theorem crcStep_false_eq_zero_imp (x : BitVec 32) (h : crcStep x false = 0#32) : x = 0#32 := by
  unfold crcStep at h
  cases hx0 : x.getLsbD 0
  · rw [hx0] at h
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero => simpa using hx0
    | succ j =>
        have hbit := congrArg (fun z => z.getLsbD j) h
        simp at hbit
        have hj : j < 32 := by omega
        have hnat : 1 + j = j + 1 := Nat.add_comm 1 j
        simpa [hj, hnat] using hbit
  · rw [hx0] at h
    simp only [Bool.bne_false, ↓reduceIte] at h
    have hmsb := congrArg (fun z => z.getLsbD 31) h
    rw [BitVec.getLsbD_xor, shr1_msb_false, poly_msb] at hmsb
    simp at hmsb

/-- State injectivity (bijectivity) of a single CRC-32C LFSR step. -/
theorem crcStep_state_injective (b : Bool) {c1 c2 : BitVec 32}
    (h : crcStep c1 b = crcStep c2 b) : c1 = c2 := by
  have hlin := crcStep_xor c1 c2 b b
  have hbb : (b != b) = false := by cases b <;> rfl
  rw [hbb, h, BitVec.xor_self] at hlin
  have hz : c1 ^^^ c2 = 0#32 := crcStep_false_eq_zero_imp (c1 ^^^ c2) hlin
  exact (xor_eq_zero_iff c1 c2).mp hz

/-- GF(2)-linearity of `crcShiftFrom`. -/
theorem crcShiftFrom_xor {w : Nat} (c1 c2 : BitVec 32) (v1 v2 : BitVec w) (i k : Nat) :
    crcShiftFrom (c1 ^^^ c2) (v1 ^^^ v2) i k =
      crcShiftFrom c1 v1 i k ^^^ crcShiftFrom c2 v2 i k := by
  induction k generalizing c1 c2 i with
  | zero => rfl
  | succ k ih =>
      simp only [crcShiftFrom, BitVec.getLsbD_xor]
      rw [crcStep_xor]
      exact ih _ _ (i + 1)

/-- GF(2)-linearity of `crcShiftBV`. -/
theorem crcShiftBV_xor {w : Nat} (c1 c2 : BitVec 32) (v1 v2 : BitVec w) :
    crcShiftBV (c1 ^^^ c2) (v1 ^^^ v2) = crcShiftBV c1 v1 ^^^ crcShiftBV c2 v2 :=
  crcShiftFrom_xor c1 c2 v1 v2 0 w

theorem crcShiftFrom_zero {w : Nat} (i k : Nat) :
    crcShiftFrom 0#32 (0#w) i k = 0#32 := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
      simp only [crcShiftFrom, BitVec.getLsbD_zero, crcStep_zero]
      exact ih (i + 1)

theorem crcShiftBV_zero {w : Nat} : crcShiftBV 0#32 (0#w) = 0#32 :=
  crcShiftFrom_zero 0 w

/-- State injectivity of `crcShiftFrom` for any bit width and step count. -/
theorem crcShiftFrom_state_injective {w : Nat} (v : BitVec w) (i k : Nat)
    {c1 c2 : BitVec 32}
    (h : crcShiftFrom c1 v i k = crcShiftFrom c2 v i k) : c1 = c2 := by
  induction k generalizing c1 c2 i with
  | zero => exact h
  | succ k ih =>
      simp only [crcShiftFrom] at h
      exact crcStep_state_injective (v.getLsbD i) (ih (i + 1) h)

theorem crcShiftBV_state_injective {w : Nat} (v : BitVec w) {c1 c2 : BitVec 32}
    (h : crcShiftBV c1 v = crcShiftBV c2 v) : c1 = c2 :=
  crcShiftFrom_state_injective v 0 w h

/-- GF(2)-linearity of the full 37-bit hardware register-write CRC update. -/
theorem crcUpdateReg_xor (c1 c2 : BitVec 32) (r1 r2 : BitVec 5) (d1 d2 : BitVec 32) :
    crcUpdateReg (c1 ^^^ c2) (r1 ^^^ r2) (d1 ^^^ d2) =
      crcUpdateReg c1 r1 d1 ^^^ crcUpdateReg c2 r2 d2 := by
  unfold crcUpdateReg
  rw [crcShiftBV_xor, crcShiftBV_xor]

theorem crcUpdateReg_zero : crcUpdateReg 0#32 0#5 0#32 = 0#32 := by
  unfold crcUpdateReg
  rw [crcShiftBV_zero, crcShiftBV_zero]

/-- State injectivity of the full 37-bit hardware register-write CRC update. -/
theorem crcUpdateReg_state_injective (r : BitVec 5) (d : BitVec 32) {c1 c2 : BitVec 32}
    (h : crcUpdateReg c1 r d = crcUpdateReg c2 r d) : c1 = c2 := by
  unfold crcUpdateReg at h
  exact crcShiftBV_state_injective d (crcShiftBV_state_injective r h)

/-- State injectivity of multi-word configuration register-write streams. -/
theorem crcUpdateStream_state_injective (ws : List (BitVec 5 × BitVec 32)) {c1 c2 : BitVec 32}
    (h : crcUpdateStream c1 ws = crcUpdateStream c2 ws) : c1 = c2 := by
  induction ws generalizing c1 c2 with
  | nil => exact h
  | cons p rest ih =>
      cases p with
      | mk r d =>
          simp only [crcUpdateStream] at h
          exact crcUpdateReg_state_injective r d (ih h)

/--
  Key cancellation lemma: shifting `c` into itself `k` times simply right-shifts `c` by `k`,
  because at every step the LFSR LSB matches the incoming bit of `c` (`xor = false`).
-/
private theorem crcShiftFrom_self (c : BitVec 32) (i k : Nat) :
    crcShiftFrom (c >>> i) c i k = c >>> (i + k) := by
  induction k generalizing i with
  | zero => simp [crcShiftFrom]
  | succ k ih =>
      simp only [crcShiftFrom, crcStep]
      have hlsb : (c >>> i).getLsbD 0 = c.getLsbD i := by
        simp
      rw [hlsb]
      have hne : (c.getLsbD i != c.getLsbD i) = false := by
        cases c.getLsbD i <;> rfl
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsh : (c >>> i) >>> 1 = c >>> (i + 1) := by
        apply BitVec.eq_of_getLsbD_eq
        intro j _
        simp only [BitVec.getLsbD_ushiftRight]
        congr 1
        omega
      rw [hsh, ih (i + 1)]
      congr 1
      omega

theorem crcShiftBV_self (c : BitVec 32) : crcShiftBV c c = 0#32 := by
  unfold crcShiftBV
  have h0 : c = c >>> 0 := by simp
  conv => lhs; arg 1; rw [h0]
  rw [crcShiftFrom_self]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp

/-- Reduction identity: `crcShiftBV c w = crcShiftBV (c ^^^ w) 0#32`. -/
theorem crcShiftBV_eq_xor_zero (c w : BitVec 32) :
    crcShiftBV c w = crcShiftBV (c ^^^ w) 0#32 := by
  have h := crcShiftBV_xor c w w w
  rw [BitVec.xor_self, crcShiftBV_self, BitVec.xor_zero] at h
  exact h.symm

/--
  UG470 Hardware CRC Self-Check Equivalence:
  Writing `w` to the CRC register (`reg = 0#5`) zeroes the 32-bit CRC accumulator
  IF AND ONLY IF `w` equals the current CRC accumulator `c`.
-/
theorem crcUpdateReg_self_check_iff (c w : BitVec 32) :
    crcUpdateReg c 0#5 w = 0#32 ↔ w = c := by
  constructor
  · intro h
    unfold crcUpdateReg at h
    have h' : crcShiftBV (crcShiftBV c w) 0#5 = crcShiftBV 0#32 0#5 := by
      rw [crcShiftBV_zero]
      exact h
    have h1 : crcShiftBV c w = 0#32 := crcShiftBV_state_injective 0#5 h'
    have h1' : crcShiftBV (c ^^^ w) 0#32 = crcShiftBV 0#32 0#32 := by
      rw [← crcShiftBV_eq_xor_zero, crcShiftBV_zero]
      exact h1
    have h2 : c ^^^ w = 0#32 := crcShiftBV_state_injective 0#32 h1'
    exact ((xor_eq_zero_iff c w).mp h2).symm
  · intro h
    subst h
    unfold crcUpdateReg
    rw [crcShiftBV_self, crcShiftBV_zero]

/--
  Universal single-word data injectivity:
  ANY distinct 32-bit data words written to the same register produce distinct CRCs.
-/
theorem crcUpdateReg_data_injective (c : BitVec 32) (r : BitVec 5) {w1 w2 : BitVec 32}
    (h : crcUpdateReg c r w1 = crcUpdateReg c r w2) : w1 = w2 := by
  have hlin := crcUpdateReg_xor c c r r w1 w2
  rw [BitVec.xor_self, BitVec.xor_self, h, BitVec.xor_self] at hlin
  have hzero := (crcUpdateReg_self_check_iff 0#32 (w1 ^^^ w2)).mp hlin
  exact (xor_eq_zero_iff w1 w2).mp hzero

private theorem crcShiftFrom_congr_bits {w1 w2 : Nat} (c : BitVec 32)
    (v1 : BitVec w1) (v2 : BitVec w2) (i k : Nat)
    (hbits : ∀ j, i ≤ j → j < i + k → v1.getLsbD j = v2.getLsbD j) :
    crcShiftFrom c v1 i k = crcShiftFrom c v2 i k := by
  induction k generalizing c i with
  | zero => rfl
  | succ k ih =>
      simp only [crcShiftFrom]
      have hi : v1.getLsbD i = v2.getLsbD i := hbits i (Nat.le_refl i) (by omega)
      rw [hi]
      exact ih _ (i + 1) (fun j hj1 hj2 => hbits j (by omega) (by omega))

private theorem crcShiftBV_reg5_kernel (d : BitVec 5) (h : crcShiftBV 0#32 d = 0#32) :
    d = 0#5 := by
  let e : BitVec 32 := BitVec.ofNat 32 d.toNat
  have he_bits : ∀ j, 0 ≤ j → j < 0 + 5 → d.getLsbD j = e.getLsbD j := by
    intro j _ _
    have hd : d.toNat < 4294967296 := by have := d.isLt; omega
    simp [e, BitVec.getLsbD, Nat.mod_eq_of_lt hd]
  have he_shr5 : e >>> 5 = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    have hd : d.toNat < 32 := d.isLt
    simp [e, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    omega
  have h1 : crcShiftFrom 0#32 e 0 5 = 0#32 := by
    rw [← crcShiftFrom_congr_bits 0#32 d e 0 5 he_bits]
    exact h
  have hself : crcShiftFrom e e 0 5 = 0#32 := by
    have h0 : e = e >>> 0 := by simp
    conv => lhs; arg 1; rw [h0]
    rw [crcShiftFrom_self]
    simpa using he_shr5
  have hlin := crcShiftFrom_xor e e (0#32) e 0 5
  rw [BitVec.xor_self, BitVec.zero_xor, h1, hself, BitVec.xor_zero] at hlin
  have hlin' : crcShiftFrom e 0#32 0 5 = crcShiftFrom 0#32 0#32 0 5 := by
    rw [crcShiftFrom_zero]
    exact hlin.symm
  have he0 : e = 0#32 := crcShiftFrom_state_injective 0#32 0 5 hlin'
  apply BitVec.eq_of_toNat_eq
  have htoNat := congrArg BitVec.toNat he0
  have hd : d.toNat < 32 := d.isLt
  simp [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show d.toNat < 2 ^ 32 by omega)] at htoNat
  exact htoNat

/--
  Universal register-address injectivity:
  ANY distinct 5-bit register addresses with the same data word produce distinct CRCs.
-/
theorem crcUpdateReg_reg_injective (c : BitVec 32) (w : BitVec 32) {r1 r2 : BitVec 5}
    (h : crcUpdateReg c r1 w = crcUpdateReg c r2 w) : r1 = r2 := by
  have hlin := crcUpdateReg_xor c c r1 r2 w w
  rw [BitVec.xor_self, BitVec.xor_self, h, BitVec.xor_self] at hlin
  unfold crcUpdateReg at hlin
  rw [crcShiftBV_zero] at hlin
  have hz : r1 ^^^ r2 = 0#5 := crcShiftBV_reg5_kernel (r1 ^^^ r2) hlin
  exact (xor_eq_zero_iff r1 r2).mp hz

/-- Flipping bit `i` (`i < 32`) of a 32-bit word always produces a distinct word. -/
theorem flipBit32_ne (w : BitVec 32) (i : Nat) (hi : i < 32) :
    w ^^^ (1#32 <<< i) ≠ w := by
  intro h
  have hbit := congrArg (fun z => z.getLsbD i) h
  rw [BitVec.getLsbD_xor] at hbit
  have h1 : (1#32 <<< i).getLsbD i = true := by
    simp [hi]
  rw [h1] at hbit
  cases hw : w.getLsbD i <;> simp [hw] at hbit

/-- Flipping bit `j` (`j < 5`) of a 5-bit register address always produces a distinct address. -/
theorem flipBit5_ne (r : BitVec 5) (j : Nat) (hj : j < 5) :
    r ^^^ (1#5 <<< j) ≠ r := by
  intro h
  have hbit := congrArg (fun z => z.getLsbD j) h
  rw [BitVec.getLsbD_xor] at hbit
  have h1 : (1#5 <<< j).getLsbD j = true := by
    simp [hj]
  rw [h1] at hbit
  cases hr : r.getLsbD j <;> simp [hr] at hbit

/-- Universal 1-bit data flip detection in any register write. -/
theorem crcUpdateReg_1bit_data_flip_ne (c : BitVec 32) (r : BitVec 5) (w : BitVec 32)
    (i : Nat) (hi : i < 32) :
    crcUpdateReg c r (w ^^^ (1#32 <<< i)) ≠ crcUpdateReg c r w := by
  intro h
  exact flipBit32_ne w i hi (crcUpdateReg_data_injective c r h)

/-- Universal 1-bit register-address flip detection in any register write. -/
theorem crcUpdateReg_1bit_reg_flip_ne (c : BitVec 32) (r : BitVec 5) (w : BitVec 32)
    (j : Nat) (hj : j < 5) :
    crcUpdateReg c (r ^^^ (1#5 <<< j)) w ≠ crcUpdateReg c r w := by
  intro h
  exact flipBit5_ne r j hj (crcUpdateReg_reg_injective c w h)

theorem crcUpdateStream_append (c : BitVec 32) (xs ys : List (BitVec 5 × BitVec 32)) :
    crcUpdateStream c (xs ++ ys) = crcUpdateStream (crcUpdateStream c xs) ys := by
  induction xs generalizing c with
  | nil => rfl
  | cons p xs ih =>
      cases p with
      | mk r d =>
          simp only [List.cons_append, crcUpdateStream]
          exact ih _

/--
  Universal Multi-Word Stream 1-Bit Flip Detection:
  Flipping ANY 1 bit in ANY data word at ANY position in an arbitrary-length
  register-write stream (`pre ++ [(r, w)] ++ suf`) ALWAYS changes the final CRC.
-/
theorem crcUpdateStream_1bit_data_flip_ne
    (c : BitVec 32)
    (pre suf : List (BitVec 5 × BitVec 32))
    (r : BitVec 5) (w : BitVec 32) (i : Nat) (hi : i < 32) :
    crcUpdateStream c (pre ++ [(r, w ^^^ (1#32 <<< i))] ++ suf) ≠
      crcUpdateStream c (pre ++ [(r, w)] ++ suf) := by
  rw [crcUpdateStream_append, crcUpdateStream_append,
      crcUpdateStream_append, crcUpdateStream_append]
  simp only [crcUpdateStream]
  intro h
  have hmid := crcUpdateStream_state_injective suf h
  exact crcUpdateReg_1bit_data_flip_ne (crcUpdateStream c pre) r w i hi hmid


/-! ## Section 6: Configuration Packet Stream Framing & End-to-End Verification Soundness -/

inductive PacketError where
  | invalidHeader
  | orphanType2
  | type2AfterNonZeroType1
  | truncatedPayload
  | crcMismatch
  | invalidFar
  deriving DecidableEq, Repr

structure ConfigState where
  crc             : BitVec 32
  pendingType2Reg : Option (BitVec 5)
  pendingType2Op  : Option PacketOpcode
  far             : Option FrameAddress
  fdriWords       : Nat
  deriving DecidableEq, Repr

def ConfigState.init : ConfigState :=
  ⟨XC7_CRC32C_INIT, none, none, none, 0⟩

/-- Apply a single register write `(reg, data)` to `ConfigState` per UG470 rules. -/
def applyRegWrite (s : ConfigState) (reg : BitVec 5) (w : BitVec 32) :
    Except PacketError ConfigState :=
  if reg = ConfigReg.crc.toBV5 then
    if crcUpdateReg s.crc reg w = 0#32 then
      .ok { s with crc := 0#32 }
    else
      .error .crcMismatch
  else if reg = ConfigReg.cmd.toBV5 then
    let s' := { s with crc := crcUpdateReg s.crc reg w }
    if w = ConfigCmd.rcrc.toBV32 then
      .ok { s' with crc := 0#32 }
    else
      .ok s'
  else if reg = ConfigReg.far.toBV5 then
    match decodeFarWord w with
    | some fa => .ok { s with crc := crcUpdateReg s.crc reg w, far := some fa }
    | none    => .error .invalidFar
  else if reg = ConfigReg.fdri.toBV5 then
    .ok { s with crc := crcUpdateReg s.crc reg w, fdriWords := s.fdriWords + 1 }
  else
    .ok { s with crc := crcUpdateReg s.crc reg w }

def applyRegWrites (s : ConfigState) (reg : BitVec 5) :
    List (BitVec 32) → Except PacketError ConfigState
  | []      => .ok s
  | w :: ws =>
      match applyRegWrite s reg w with
      | .ok s'   => applyRegWrites s' reg ws
      | .error e => .error e

/--
  Parse and execute a raw 32-bit word stream of Xilinx 7-series Type-1/Type-2 packets
  (post-sync word). Terminates structurally on `fuel` / `words.length`.
-/
def execWordStreamAux : Nat → ConfigState → List (BitVec 32) → Except PacketError ConfigState
  | 0, s, [] => .ok s
  | 0, _, _ :: _ => .error .truncatedPayload
  | _ + 1, s, [] => .ok s
  | fuel + 1, s, hdr :: rest =>
      match decodeHeader hdr with
      | none => .error .invalidHeader
      | some (.type1 t1) =>
          if rest.length < t1.wordCount then
            .error .truncatedPayload
          else
            let payload := rest.take t1.wordCount
            let tail    := rest.drop t1.wordCount
            let reg5    := BitVec.ofNat 5 t1.regAddr
            match t1.op with
            | .nop =>
                execWordStreamAux fuel { s with pendingType2Reg := none, pendingType2Op := none } tail
            | .read =>
                if t1.wordCount = 0 then
                  execWordStreamAux fuel
                    { s with pendingType2Reg := some reg5, pendingType2Op := some .read } tail
                else
                  execWordStreamAux fuel { s with pendingType2Reg := none, pendingType2Op := none } tail
            | .write =>
                if t1.wordCount = 0 then
                  execWordStreamAux fuel
                    { s with pendingType2Reg := some reg5, pendingType2Op := some .write } tail
                else
                  match applyRegWrites { s with pendingType2Reg := none, pendingType2Op := none } reg5 payload with
                  | .ok s'   => execWordStreamAux fuel s' tail
                  | .error e => .error e
            | .reserved =>
                execWordStreamAux fuel { s with pendingType2Reg := none, pendingType2Op := none } tail
      | some (.type2 t2) =>
          match s.pendingType2Reg, s.pendingType2Op with
          | some reg5, some op =>
              if rest.length < t2.wordCount then
                .error .truncatedPayload
              else
                let payload := rest.take t2.wordCount
                let tail    := rest.drop t2.wordCount
                let sClear  := { s with pendingType2Reg := none, pendingType2Op := none }
                match op with
                | .write =>
                    match applyRegWrites sClear reg5 payload with
                    | .ok s'   => execWordStreamAux fuel s' tail
                    | .error e => .error e
                | _ => execWordStreamAux fuel sClear tail
          | _, _ => .error .orphanType2

def execWordStream (words : List (BitVec 32)) : Except PacketError ConfigState :=
  execWordStreamAux words.length ConfigState.init words

/-- Helper: CRC write succeeds iff the word equals the accumulated CRC, and resets CRC to 0. -/
theorem applyRegWrite_crc_iff (s : ConfigState) (w : BitVec 32) :
    applyRegWrite s ConfigReg.crc.toBV5 w = .ok { s with crc := 0#32 } ↔ w = s.crc := by
  unfold applyRegWrite
  simp only [↓reduceIte]
  have hcheck : crcUpdateReg s.crc ConfigReg.crc.toBV5 w = 0#32 ↔ w = s.crc :=
    crcUpdateReg_self_check_iff s.crc w
  by_cases hw : w = s.crc
  · subst hw
    have hz : crcUpdateReg s.crc ConfigReg.crc.toBV5 s.crc = 0#32 := hcheck.mpr rfl
    simp [hz]
  · have hnz : crcUpdateReg s.crc ConfigReg.crc.toBV5 w ≠ 0#32 := fun h => hw (hcheck.mp h)
    simp [hnz, hw]

theorem applyRegWrite_crc_mismatch (s : ConfigState) (w : BitVec 32) (hne : w ≠ s.crc) :
    applyRegWrite s ConfigReg.crc.toBV5 w = .error .crcMismatch := by
  unfold applyRegWrite
  have hnz : crcUpdateReg s.crc ConfigReg.crc.toBV5 w ≠ 0#32 :=
    fun h => hne ((crcUpdateReg_self_check_iff s.crc w).mp h)
  simp [hnz]

theorem applyRegWrites_fdri_exact (s : ConfigState) (ws : List (BitVec 32)) :
    applyRegWrites s ConfigReg.fdri.toBV5 ws =
      .ok { s with
        crc := crcUpdateStream s.crc (ws.map fun w => (ConfigReg.fdri.toBV5, w)),
        fdriWords := s.fdriWords + ws.length } := by
  induction ws generalizing s with
  | nil =>
      simp [applyRegWrites, crcUpdateStream]
  | cons w ws ih =>
      simp only [applyRegWrites, applyRegWrite, List.map_cons, crcUpdateStream, List.length_cons]
      have h1 : ConfigReg.fdri.toBV5 ≠ ConfigReg.crc.toBV5 := by decide
      have h2 : ConfigReg.fdri.toBV5 ≠ ConfigReg.cmd.toBV5 := by decide
      have h3 : ConfigReg.fdri.toBV5 ≠ ConfigReg.far.toBV5 := by decide
      simp only [h1, h2, h3, ↓reduceIte]
      rw [ih]
      congr 1
      cases s
      simp [Nat.add_assoc, Nat.add_comm]

/--
  Build a canonical single-frame (or multi-frame Type-2) configuration packet stream:
    1. Type-1 `CMD = RCRC` (reset CRC)
    2. Type-1 `FAR = encodeFarWord fa`
    3. Type-1 `CMD = WCFG`
    4. Type-1 `FDRI wc=0` + Type-2 `FDRI wc=frame.length` + `frame`
    5. Type-1 `CRC = expectedCrc`
-/
def expectedFrameStreamCrc (fa : FrameAddress) (frame : List (BitVec 32)) : BitVec 32 :=
  let c1 := crcUpdateReg 0#32 ConfigReg.far.toBV5 (encodeFarWord fa)
  let c2 := crcUpdateReg c1 ConfigReg.cmd.toBV5 ConfigCmd.wcfg.toBV32
  crcUpdateStream c2 (frame.map fun w => (ConfigReg.fdri.toBV5, w))

def buildType2FrameBitstream (fa : FrameAddress) (frame : List (BitVec 32))
    (crcWord : BitVec 32) : List (BitVec 32) :=
  [ encodeType1Word ⟨.write, ConfigReg.cmd.toNat, 1⟩,
    ConfigCmd.rcrc.toBV32,
    encodeType1Word ⟨.write, ConfigReg.far.toNat, 1⟩,
    encodeFarWord fa,
    encodeType1Word ⟨.write, ConfigReg.cmd.toNat, 1⟩,
    ConfigCmd.wcfg.toBV32,
    encodeType1Word ⟨.write, ConfigReg.fdri.toNat, 0⟩,
    encodeType2Word ⟨.write, frame.length⟩ ]
  ++ frame ++
  [ encodeType1Word ⟨.write, ConfigReg.crc.toNat, 1⟩,
    crcWord ]

/-- Structural framing lemma: Type-1 write with `wc = 1` consumes header + 1 word. -/
theorem execWordStreamAux_type1_write1
    (fuel : Nat) (s : ConfigState) (r : ConfigReg) (w : BitVec 32) (tail : List (BitVec 32)) :
    execWordStreamAux (fuel + 1) s (encodeType1Word ⟨.write, r.toNat, 1⟩ :: w :: tail) =
      match applyRegWrite { s with pendingType2Reg := none, pendingType2Op := none } r.toBV5 w with
      | .ok s'   => execWordStreamAux fuel s' tail
      | .error e => .error e := by
  have hd : decodeHeader (encodeType1Word ⟨.write, r.toNat, 1⟩) =
      some (.type1 ⟨.write, r.toNat, 1⟩) :=
    decodeHeader_encodeType1Word _ ⟨r.toNat_lt, by dsimp; omega⟩
  rw [execWordStreamAux, hd]
  have hlen : ¬ ((w :: tail).length < 1) := by simp
  have h1ne0 : (1 : Nat) ≠ 0 := by decide
  simp only [hlen, h1ne0, ↓reduceIte, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, applyRegWrites, ConfigReg.toBV5]
  cases applyRegWrite { s with pendingType2Reg := none, pendingType2Op := none } (BitVec.ofNat 5 r.toNat) w <;> rfl

/-- Structural framing lemma: Type-1 write with `wc = 0` arms `pendingType2Reg` & `pendingType2Op`. -/
theorem execWordStreamAux_type1_arm_type2
    (fuel : Nat) (s : ConfigState) (r : ConfigReg) (tail : List (BitVec 32)) :
    execWordStreamAux (fuel + 1) s (encodeType1Word ⟨.write, r.toNat, 0⟩ :: tail) =
      execWordStreamAux fuel
        { s with pendingType2Reg := some r.toBV5, pendingType2Op := some .write } tail := by
  have hd : decodeHeader (encodeType1Word ⟨.write, r.toNat, 0⟩) =
      some (.type1 ⟨.write, r.toNat, 0⟩) :=
    decodeHeader_encodeType1Word _ ⟨r.toNat_lt, by dsimp; omega⟩
  rw [execWordStreamAux, hd]
  simp [ConfigReg.toBV5]

/-- Structural framing lemma: armed Type-2 write consumes `payload` and clears pending state. -/
theorem execWordStreamAux_type2_write
    (fuel : Nat) (s : ConfigState) (r : BitVec 5)
    (payload tail : List (BitVec 32)) (hpl : payload.length < 134217728) :
    execWordStreamAux (fuel + 1)
      { s with pendingType2Reg := some r, pendingType2Op := some .write }
      (encodeType2Word ⟨.write, payload.length⟩ :: (payload ++ tail)) =
      match applyRegWrites { s with pendingType2Reg := none, pendingType2Op := none } r payload with
      | .ok s'   => execWordStreamAux fuel s' tail
      | .error e => .error e := by
  have hd : decodeHeader (encodeType2Word ⟨.write, payload.length⟩) =
      some (.type2 ⟨.write, payload.length⟩) :=
    decodeHeader_encodeType2Word ⟨.write, payload.length⟩ hpl
  rw [execWordStreamAux, hd]
  have hlen : ¬ (payload.length + tail.length < payload.length) := by omega
  simp [hlen]

private theorem applyRegWrite_rcrc (s : ConfigState) :
    applyRegWrite s ConfigReg.cmd.toBV5 ConfigCmd.rcrc.toBV32 =
      .ok { s with crc := 0#32 } := by
  have hne : ConfigReg.cmd.toBV5 ≠ ConfigReg.crc.toBV5 := by decide
  rw [applyRegWrite, ite_eq_right hne, ite_eq_left rfl, ite_eq_left rfl]

private theorem applyRegWrite_far (s : ConfigState) (fa : FrameAddress) (hfa : fa.WellFormed) :
    applyRegWrite s ConfigReg.far.toBV5 (encodeFarWord fa) =
      .ok { s with crc := crcUpdateReg s.crc ConfigReg.far.toBV5 (encodeFarWord fa), far := some fa } := by
  have h1 : ConfigReg.far.toBV5 ≠ ConfigReg.crc.toBV5 := by decide
  have h2 : ConfigReg.far.toBV5 ≠ ConfigReg.cmd.toBV5 := by decide
  rw [applyRegWrite, ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl,
      decodeFarWord_encodeFarWord fa hfa]

private theorem applyRegWrite_wcfg (s : ConfigState) :
    applyRegWrite s ConfigReg.cmd.toBV5 ConfigCmd.wcfg.toBV32 =
      .ok { s with crc := crcUpdateReg s.crc ConfigReg.cmd.toBV5 ConfigCmd.wcfg.toBV32 } := by
  have h1 : ConfigReg.cmd.toBV5 ≠ ConfigReg.crc.toBV5 := by decide
  have h2 : ConfigCmd.wcfg.toBV32 ≠ ConfigCmd.rcrc.toBV32 := by decide
  rw [applyRegWrite, ite_eq_right h1, ite_eq_left rfl, ite_eq_right h2]

private theorem execWordStreamAux_buildType2_general
    (fa : FrameAddress) (hfa : fa.WellFormed)
    (frame : List (BitVec 32)) (hfl : frame.length < 134217728)
    (crcWord : BitVec 32) (fuel : Nat) (hfuel : fuel ≥ 6) :
    execWordStreamAux fuel ConfigState.init (buildType2FrameBitstream fa frame crcWord) =
      if crcWord = expectedFrameStreamCrc fa frame then
        .ok ⟨0#32, none, none, some fa, frame.length⟩
      else
        .error .crcMismatch := by
  obtain ⟨f5, rfl⟩ : ∃ k, fuel = k + 6 := ⟨fuel - 6, by omega⟩
  unfold buildType2FrameBitstream
  simp only [List.cons_append, List.nil_append]
  -- 1. Type-1 CMD = RCRC
  rw [execWordStreamAux_type1_write1 (f5 + 5), applyRegWrite_rcrc]; dsimp only
  -- 2. Type-1 FAR = encodeFarWord fa
  rw [execWordStreamAux_type1_write1 (f5 + 4), applyRegWrite_far _ fa hfa]; dsimp only
  -- 3. Type-1 CMD = WCFG
  rw [execWordStreamAux_type1_write1 (f5 + 3), applyRegWrite_wcfg]; dsimp only
  -- 4. Type-1 FDRI wc=0 (arm Type-2)
  rw [execWordStreamAux_type1_arm_type2 (f5 + 2)]
  -- 5. Type-2 FDRI wc=frame.length
  rw [execWordStreamAux_type2_write (f5 + 1) _ _ frame _ hfl, applyRegWrites_fdri_exact]; dsimp only
  -- 6. Type-1 CRC = crcWord
  rw [execWordStreamAux_type1_write1 f5]; dsimp only [ConfigState.init]; rw [Nat.zero_add]
  have hcrc_eq : crcUpdateStream
      (crcUpdateReg (crcUpdateReg 0#32 ConfigReg.far.toBV5 (encodeFarWord fa))
        ConfigReg.cmd.toBV5 ConfigCmd.wcfg.toBV32)
      (frame.map fun w => (ConfigReg.fdri.toBV5, w)) = expectedFrameStreamCrc fa frame := rfl
  rw [hcrc_eq]
  by_cases hmatch : crcWord = expectedFrameStreamCrc fa frame
  · have hok := (applyRegWrite_crc_iff
      ⟨expectedFrameStreamCrc fa frame, none, none, some fa, frame.length⟩ crcWord).mpr hmatch
    rw [hok]; dsimp only
    simp only [hmatch, ↓reduceIte]
    cases f5 <;> rfl
  · have herr := applyRegWrite_crc_mismatch
      ⟨expectedFrameStreamCrc fa frame, none, none, some fa, frame.length⟩ crcWord hmatch
    rw [herr]; dsimp only
    simp only [hmatch, ↓reduceIte]

/--
  End-to-End Bitstream Soundness:
  Any well-formed FAR and any frame payload (`< 2^27` words, including 101-word frames)
  equipped with `expectedFrameStreamCrc` passes `execWordStream` with `crc = 0#32`.
-/
theorem execWordStream_buildType2_sound
    (fa : FrameAddress) (hfa : fa.WellFormed)
    (frame : List (BitVec 32)) (hfl : frame.length < 134217728) :
    execWordStream (buildType2FrameBitstream fa frame (expectedFrameStreamCrc fa frame)) =
      .ok ⟨0#32, none, none, some fa, frame.length⟩ := by
  unfold execWordStream
  have hlen : (buildType2FrameBitstream fa frame (expectedFrameStreamCrc fa frame)).length ≥ 6 := by
    simp [buildType2FrameBitstream]
  rw [execWordStreamAux_buildType2_general fa hfa frame hfl _ _ hlen]
  simp

/--
  End-to-End 1-Bit Flip Detection Soundness:
  Flipping ANY single bit (`i < 32`) in ANY word inside the FDRI frame payload
  of a valid bitstream is GUARANTEED to be rejected with `PacketError.crcMismatch`!
-/
theorem execWordStream_buildType2_1bit_flip_rejected
    (fa : FrameAddress) (hfa : fa.WellFormed)
    (pre suf : List (BitVec 32)) (w : BitVec 32) (i : Nat) (hi : i < 32)
    (hfl : (pre ++ [w] ++ suf).length < 134217728) :
    let origFrame := pre ++ [w] ++ suf
    let badFrame  := pre ++ [w ^^^ (1#32 <<< i)] ++ suf
    let origCrc   := expectedFrameStreamCrc fa origFrame
    execWordStream (buildType2FrameBitstream fa badFrame origCrc) =
      .error .crcMismatch := by
  intro origFrame badFrame origCrc
  have hbad_len : badFrame.length < 134217728 := by
    simp only [badFrame, List.length_append, List.length_cons, List.length_nil] at hfl ⊢
    exact hfl
  unfold execWordStream
  have hlen : (buildType2FrameBitstream fa badFrame origCrc).length ≥ 6 := by
    simp [buildType2FrameBitstream]
  rw [execWordStreamAux_buildType2_general fa hfa badFrame hbad_len origCrc _ hlen]
  have hne : origCrc ≠ expectedFrameStreamCrc fa badFrame := by
    intro heq
    unfold origCrc expectedFrameStreamCrc origFrame badFrame at heq
    simp only [List.map_append, List.map_cons, List.map_nil] at heq
    exact crcUpdateStream_1bit_data_flip_ne
      (crcUpdateReg (crcUpdateReg 0#32 ConfigReg.far.toBV5 (encodeFarWord fa))
        ConfigReg.cmd.toBV5 ConfigCmd.wcfg.toBV32)
      (pre.map fun x => (ConfigReg.fdri.toBV5, x))
      (suf.map fun x => (ConfigReg.fdri.toBV5, x))
      ConfigReg.fdri.toBV5 w i hi heq.symm
  simp [hne]


/-! ## Section 7: Concrete Executable Witnesses -/

/-- Witness 1: Castagnoli CRC-32C LFSR polynomial feedback on single `true` bit equals `0x82F63B78`. -/
theorem witness_crc32c_poly_step :
    crcStep 0#32 true = XC7_CRC32C_POLY_REF ∧
    crcStep (crcStep 0#32 true) false = 0x417B1DBC#32 := by
  decide

/-- Witness 2: Type-1 IDCODE write header roundtrip (`0x30018001`). -/
theorem witness_type1_idcode_header :
    encodeType1Word ⟨.write, ConfigReg.idcode.toNat, 1⟩ = 0x30018001#32 ∧
    decodeHeader 0x30018001#32 = some (.type1 ⟨.write, ConfigReg.idcode.toNat, 1⟩) := by
  decide

/-- Witness 3: Type-2 FDRI 101-word header roundtrip (`0x50000065`). -/
theorem witness_type2_101word_header :
    encodeType2Word ⟨.write, XC7_FRAME_WORDS⟩ = 0x50000065#32 ∧
    decodeHeader 0x50000065#32 = some (.type2 ⟨.write, 101⟩) := by
  decide

/-- Witness 4: 32-bit FAR concrete roundtrip for `(bt=0, tb=1, row=3, col=42, minor=17)`. -/
theorem witness_far_roundtrip :
    let fa : FrameAddress := ⟨0, 1, 3, 42, 17⟩
    encodeFarWord fa = 0x00461511#32 ∧ decodeFarWord 0x00461511#32 = some fa := by
  decide

/-- Witness 5: Hardware 37-bit CRC-32C self-check on a single IDCODE write (`xc7k325t`). -/
theorem witness_hw_crc32c_self_check :
    let c := crcUpdateReg 0#32 ConfigReg.idcode.toBV5 Kintex7Part.xc7k325t.idcode
    crcUpdateReg c ConfigReg.crc.toBV5 c = 0#32 :=
  (crcUpdateReg_self_check_iff _ _).mpr rfl

/-- Witness 6: End-to-end 101-word configuration frame bitstream passes verification. -/
theorem witness_101word_frame_bitstream_valid :
    let fa : FrameAddress := ⟨0, 0, 1, 10, 5⟩
    let frame : List (BitVec 32) := List.replicate XC7_FRAME_WORDS 0xA5A55A5A#32
    execWordStream (buildType2FrameBitstream fa frame (expectedFrameStreamCrc fa frame)) =
      .ok ⟨0#32, none, none, some fa, 101⟩ := by
  have h := execWordStream_buildType2_sound ⟨0, 0, 1, 10, 5⟩
    ⟨by decide, by decide, by decide, by decide, by decide⟩
    (List.replicate XC7_FRAME_WORDS 0xA5A55A5A#32) (by decide)
  simpa [List.length_replicate, XC7_FRAME_WORDS] using h


/-! ## Section 8: Negative Counterexample Theorems -/

/-- Counterexample 1: 1-bit flip in LSB (bit 0) of a data word breaks CRC-32C self-check. -/
theorem counterexample_1bit_flip_data_lsb :
    let w := Kintex7Part.xc7k325t.idcode
    let expectedCrc := crcUpdateReg 0#32 ConfigReg.idcode.toBV5 w
    let corruptedCrc := crcUpdateReg 0#32 ConfigReg.idcode.toBV5 (w ^^^ (1#32 <<< 0))
    crcUpdateReg corruptedCrc ConfigReg.crc.toBV5 expectedCrc ≠ 0#32 := by
  intro w expectedCrc corruptedCrc h
  have heq := (crcUpdateReg_self_check_iff _ _).mp h
  exact crcUpdateReg_1bit_data_flip_ne 0#32 ConfigReg.idcode.toBV5
    Kintex7Part.xc7k325t.idcode 0 (by decide) heq.symm

/-- Counterexample 2: 1-bit flip in MSB (bit 31) of a data word breaks CRC-32C self-check. -/
theorem counterexample_1bit_flip_data_msb :
    let w := Kintex7Part.xc7k325t.idcode
    let expectedCrc := crcUpdateReg 0#32 ConfigReg.idcode.toBV5 w
    let corruptedCrc := crcUpdateReg 0#32 ConfigReg.idcode.toBV5 (w ^^^ (1#32 <<< 31))
    crcUpdateReg corruptedCrc ConfigReg.crc.toBV5 expectedCrc ≠ 0#32 := by
  intro w expectedCrc corruptedCrc h
  have heq := (crcUpdateReg_self_check_iff _ _).mp h
  exact crcUpdateReg_1bit_data_flip_ne 0#32 ConfigReg.idcode.toBV5
    Kintex7Part.xc7k325t.idcode 31 (by decide) heq.symm

/-- Counterexample 3: 1-bit flip in 5-bit register address breaks CRC-32C self-check. -/
theorem counterexample_1bit_flip_reg_addr :
    let w := 0x12345678#32
    let expectedCrc := crcUpdateReg 0#32 ConfigReg.far.toBV5 w
    let corruptedCrc := crcUpdateReg 0#32 (ConfigReg.far.toBV5 ^^^ (1#5 <<< 0)) w
    crcUpdateReg corruptedCrc ConfigReg.crc.toBV5 expectedCrc ≠ 0#32 := by
  intro w expectedCrc corruptedCrc h
  have heq := (crcUpdateReg_self_check_iff _ _).mp h
  exact crcUpdateReg_1bit_reg_flip_ne 0#32 ConfigReg.far.toBV5
    0x12345678#32 0 (by decide) heq.symm

/-- Counterexample 4: 1-bit flip in HCLK word (index 50) of a 101-word frame is rejected. -/
theorem counterexample_1bit_flip_101word_hclk_frame :
    let fa : FrameAddress := ⟨0, 0, 1, 10, 5⟩
    let pre := List.replicate 50 0x11223344#32
    let suf := List.replicate 50 0x55667788#32
    let hclkWord := 0xCAFEBABE#32
    let origFrame := pre ++ [hclkWord] ++ suf
    let badFrame  := pre ++ [hclkWord ^^^ (1#32 <<< 17)] ++ suf
    execWordStream (buildType2FrameBitstream fa badFrame (expectedFrameStreamCrc fa origFrame)) =
      .error .crcMismatch :=
  execWordStream_buildType2_1bit_flip_rejected
    ⟨0, 0, 1, 10, 5⟩ ⟨by decide, by decide, by decide, by decide, by decide⟩
    (List.replicate 50 0x11223344#32) (List.replicate 50 0x55667788#32)
    0xCAFEBABE#32 17 (by decide) (by decide)

/-- Counterexample 5: Orphan Type-2 packet (no preceding Type-1 wc=0) rejected. -/
theorem counterexample_orphan_type2 :
    execWordStream [encodeType2Word ⟨.write, 1⟩, 0xDEADBEEF#32] = .error .orphanType2 := by
  rfl

/-- Counterexample 6: Type-2 packet following a non-zero Type-1 packet (`wc=1`) rejected. -/
theorem counterexample_type2_after_nonzero_type1 :
    execWordStream
      [ encodeType1Word ⟨.write, ConfigReg.fdri.toNat, 1⟩, 0x00000001#32,
        encodeType2Word ⟨.write, 1⟩, 0x00000002#32 ] = .error .orphanType2 := by
  unfold execWordStream
  simp only [List.length_cons, List.length_nil]
  rw [execWordStreamAux_type1_write1 3]
  have h1 : ConfigReg.fdri.toBV5 ≠ ConfigReg.crc.toBV5 := by decide
  have h2 : ConfigReg.fdri.toBV5 ≠ ConfigReg.cmd.toBV5 := by decide
  have h3 : ConfigReg.fdri.toBV5 ≠ ConfigReg.far.toBV5 := by decide
  have hstep : applyRegWrite { ConfigState.init with pendingType2Reg := none, pendingType2Op := none }
      ConfigReg.fdri.toBV5 0x00000001#32 =
      .ok ⟨crcUpdateReg 0#32 ConfigReg.fdri.toBV5 0x00000001#32, none, none, none, 1⟩ := by
    simp only [applyRegWrite, h1, h2, h3, ConfigState.init, ↓reduceIte]
    rfl
  rw [hstep]; dsimp only
  have hd2 : decodeHeader (encodeType2Word ⟨.write, 1⟩) = some (.type2 ⟨.write, 1⟩) :=
    decodeHeader_encodeType2Word ⟨.write, 1⟩ (by unfold Type2Header.WellFormed; decide)
  rw [execWordStreamAux, hd2]

/-- Counterexample 7: Type-1 header with non-zero reserved bits `[26:18]` rejected. -/
theorem counterexample_type1_reserved_bits :
    decodeHeader 0x30040001#32 = none := by
  decide

/-- Counterexample 8: FAR with non-zero reserved bits `[31:26]` rejected. -/
theorem counterexample_far_reserved_bits :
    decodeFarWord 0x04000000#32 = none := by
  decide

/-- Counterexample 9: 21 frames (2121 words) exceeds Type-1 capacity (2047), requiring Type-2. -/
theorem counterexample_21_frames_exceeds_type1 :
    21 * XC7_FRAME_WORDS > XC7_TYPE1_MAX_WORDS := by
  decide

/-- Counterexample 10: Truncated packet payload (header claims 4 words, only 2 follow) rejected. -/
theorem counterexample_truncated_payload :
    execWordStream
      [ encodeType1Word ⟨.write, ConfigReg.fdri.toNat, 4⟩, 0x00000001#32, 0x00000002#32 ] =
      .error .truncatedPayload := by
  rfl

end Xilinx7SeriesBitCrc32cPacketSound
