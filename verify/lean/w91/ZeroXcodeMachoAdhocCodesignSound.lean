/-!
# Zero-Xcode Mach-O arm64/x86_64 `LC_CODE_SIGNATURE` CodeDirectory Soundness

Standalone zero-import Lean 4 mechanization of structural validity and page-hash
integrity for Zed's pure, zero-Xcode Mach-O 64-bit ad-hoc code-signature emitter
(`zed/backend/link/macho64_codesign.zed`, `zed/backend/link/macho_consts.zed`,
`zed/backend/link/macho64_link.zed`, and `zed/backend/link/cross_os_image_parity.zed`).

## Scope & Guarantees
1. **Architecture & Alignment Model (`arm64` & `x86_64`)**:
   - Models Apple Silicon (`CPU_TYPE_ARM64 = 0x0100000C`, 16 KiB VM pages) and
     Intel (`CPU_TYPE_X86_64 = 0x01000007`, 4 KiB VM pages), proving that both
     align cleanly to the 4 KiB (`2^12`) CodeDirectory hashing granularity.
   - Proves 16-byte alignment bounds, exact multiples, idempotence, and
     monotonicity of `alignUp`.
2. **Big-Endian & Little-Endian Wire Encoding**:
   - Proves exact `encodeU32BE`/`decodeU32BE`, `encodeU32LE`/`decodeU32LE`, and
     `encodeU64BE`/`decodeU64BE` roundtrips over arbitrary bounded `Nat` values.
3. **Page Partitioning & Zero-Page Fast-Path Equivalence**:
   - Proves `codesignSlots` covers `[0, codeLimit)` tightly with no uncovered
     trailing bytes and exact multiples for both arm64 (4 slots / VM page) and
     x86_64 (1 slot / VM page).
   - Proves `pageSlice` invariance under appending the signature blob after
     `codeLimit`.
   - Proves the precomputed `ZERO_PAGE_SHA256` fast path is bit-for-bit identical
     to full SHA-256 hashing on every page.
4. **Multi-Stage Emission State Machine & End-to-End Soundness**:
   - Models the 5-phase deterministic emission pipeline (initialization,
     `CS_SuperBlob`, `CodeDirectory` v`0x20400` + identifier, iterative page-hash
     emission, and 16-byte padding) and proves stepwise invariant preservation
     and exact termination in `4 + codesignSlots body.length` steps.
   - Proves that every emitted arm64 or x86_64 signed image passes full
     structural and page-hash verification (`verifySignedImage = true`) and is
     strictly deterministic.
5. **Tamper Detection & Negative Counterexamples**:
   - Proves general tamper detection theorems: any byte flip in `[0, codeLimit)`
     under a collision-free hash oracle, or any hash-table byte flip, is rejected.
   - Provides executable positive witnesses (`arm64` and `x86_64`) and 8
     negative counterexamples verified by kernel reduction (`decide` / `rfl`).

Zero-trust compliance: ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `unsafe`,
ZERO `partial`, ZERO `native_decide`, ZERO external imports.
-/

namespace ZeroXcodeMachoAdhocCodesignSound

/-! ## Section 1: Mach-O 64 & Code-Signature Constants -/

/-- Supported Mach-O 64-bit target architectures for zero-Xcode ad-hoc signing. -/
inductive MachOArch where
  | arm64
  | x86_64
  deriving DecidableEq, Repr

/-- Mach-O 64-bit header magic (`MH_MAGIC_64`, little-endian on disk). -/
def MH_MAGIC_64 : Nat := 0xFEEDFACF

/-- `LC_SEGMENT_64` load command tag. -/
def LC_SEGMENT_64 : Nat := 0x19

/-- `LC_CODE_SIGNATURE` load command tag (`linkedit_data_command`, 16 bytes). -/
def LC_CODE_SIGNATURE : Nat := 0x1D

/-- Size in bytes of `struct linkedit_data_command`. -/
def LINKEDIT_DATA_CMD_SIZE : Nat := 16

/-- Size in bytes of `struct mach_header_64`. -/
def MACHO_HDR_SIZE : Nat := 32

/-- `CSMAGIC_EMBEDDED_SIGNATURE` (big-endian). -/
def CSMAGIC_EMBEDDED_SIGNATURE : Nat := 0xFADE0CC0

/-- `CSMAGIC_CODEDIRECTORY` (big-endian). -/
def CSMAGIC_CODEDIRECTORY : Nat := 0xFADE0C02

/-- `CodeDirectory` format version `0x20400` (includes `execSeg*` fields). -/
def CS_CD_VERSION : Nat := 0x00020400

/-- `CS_ADHOC` (`0x2`) | `CS_LINKER_SIGNED` (`0x20000`). -/
def CS_ADHOC : Nat := 0x00000002
def CS_LINKER_SIGNED : Nat := 0x00020000
def CS_FLAGS_ADHOC_LINKER : Nat := 0x00020002

/-- `CSSLOT_CODEDIRECTORY` slot index inside `CS_SuperBlob`. -/
def CSSLOT_CODEDIRECTORY : Nat := 0

/-- `CS_HASHTYPE_SHA256` algorithm identifier and digest length (32 bytes). -/
def CS_HASHTYPE_SHA256 : Nat := 2
def CS_SHA256_LEN : Nat := 32

/-- CodeDirectory page shift (`log2(4096) = 12`) and page size (`4096` bytes). -/
def CS_PAGE_SHIFT : Nat := 12
def CS_PAGE_SIZE : Nat := 4096

/-- `CS_SuperBlob` header (12 bytes) + 1 `CS_BlobIndex` entry (8 bytes) = 20 bytes. -/
def CS_SUPERBLOB_HDR_SIZE : Nat := 20
def CS_SUPERBLOB_COUNT : Nat := 1

/-- Fixed `CodeDirectory` header size for version `0x20400` (88 bytes). -/
def CS_CD_HDR_SIZE : Nat := 88

/-- `CS_EXECSEG_MAIN_BINARY` flag. -/
def CS_EXECSEG_MAIN_BINARY : Nat := 1

/-- Required 16-byte alignment for `LC_CODE_SIGNATURE` offset and size. -/
def CS_ALIGN : Nat := 16

/-- 32-bit unsigned upper bound (`2^32`). -/
def U32_BOUND : Nat := 4294967296

/-- 64-bit unsigned upper bound (`2^64`). -/
def U64_BOUND : Nat := 18446744073709551616

/-- Mach-O `cpu_type_t` for each supported architecture. -/
def MachOArch.cpuType : MachOArch → Nat
  | .arm64  => 0x0100000C
  | .x86_64 => 0x01000007

/-- Mach-O `cpu_subtype_t` for each supported architecture. -/
def MachOArch.cpuSubtype : MachOArch → Nat
  | .arm64  => 0
  | .x86_64 => 3

/-- Hardware/OS VM page size for each architecture (16 KiB on arm64, 4 KiB on x86_64). -/
def MachOArch.vmPageSize : MachOArch → Nat
  | .arm64  => 16384
  | .x86_64 => 4096

theorem cs_flags_disjoint_union :
    CS_ADHOC + CS_LINKER_SIGNED = CS_FLAGS_ADHOC_LINKER := by
  decide

theorem cs_page_size_eq_pow2 :
    2 ^ CS_PAGE_SHIFT = CS_PAGE_SIZE := by
  decide

theorem arch_vm_page_multiple_of_cs_page (arch : MachOArch) :
    arch.vmPageSize % CS_PAGE_SIZE = 0 := by
  cases arch <;> decide

theorem arch_vm_page_div_cs_page_pos (arch : MachOArch) :
    0 < arch.vmPageSize / CS_PAGE_SIZE := by
  cases arch <;> decide

theorem arch_cpuType_injective (a b : MachOArch) (h : a.cpuType = b.cpuType) : a = b := by
  cases a <;> cases b <;> simp [MachOArch.cpuType] at h <;> rfl

/-- Round `n` up to the next multiple of `a` (for `a > 0`). -/
def alignUp (n a : Nat) : Nat :=
  ((n + a - 1) / a) * a

theorem alignUp_ge (n a : Nat) (ha : 0 < a) : n ≤ alignUp n a := by
  unfold alignUp
  have hdiv := Nat.div_add_mod (n + a - 1) a
  have hmod := Nat.mod_lt (n + a - 1) ha
  rw [Nat.mul_comm] at hdiv
  omega

theorem alignUp_mod (n a : Nat) : alignUp n a % a = 0 := by
  unfold alignUp
  exact Nat.mul_mod_left ((n + a - 1) / a) a

theorem alignUp_lt (n a : Nat) (ha : 0 < a) : alignUp n a < n + a := by
  unfold alignUp
  have hdiv := Nat.div_add_mod (n + a - 1) a
  rw [Nat.mul_comm] at hdiv
  omega

theorem alignUp_exact_multiple (k a : Nat) (ha : 0 < a) : alignUp (k * a) a = k * a := by
  unfold alignUp
  have hdiv := Nat.div_add_mod (k * a + a - 1) a
  have hmod := Nat.mod_lt (k * a + a - 1) ha
  rw [Nat.mul_comm a] at hdiv
  have h1 : k * a ≤ (k * a + a - 1) / a * a := by omega
  have h2 : (k * a + a - 1) / a * a < (k + 1) * a := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hle : k ≤ (k * a + a - 1) / a := by
    cases Nat.lt_or_ge ((k * a + a - 1) / a) k with
    | inr h => exact h
    | inl hlt =>
      have hmul : ((k * a + a - 1) / a + 1) * a ≤ k * a := Nat.mul_le_mul_right a hlt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
  have hge : (k * a + a - 1) / a ≤ k := by
    cases Nat.lt_or_ge k ((k * a + a - 1) / a) with
    | inr h => exact h
    | inl hlt =>
      have hmul : (k + 1) * a ≤ (k * a + a - 1) / a * a := Nat.mul_le_mul_right a hlt
      omega
  have hq : (k * a + a - 1) / a = k := by omega
  rw [hq]

theorem alignUp_idempotent (n a : Nat) (ha : 0 < a) :
    alignUp (alignUp n a) a = alignUp n a := by
  unfold alignUp
  simpa [alignUp] using alignUp_exact_multiple ((n + a - 1) / a) a ha

theorem alignUp_mono {m n a : Nat} (hmn : m ≤ n) : alignUp m a ≤ alignUp n a := by
  unfold alignUp
  exact Nat.mul_le_mul_right a (Nat.div_le_div_right (by omega))

/-! ## Section 2: Big-Endian & Little-Endian Byte Encoding and Slice Lemmas -/

/-- Encode a 32-bit unsigned integer as 4 big-endian bytes. -/
def encodeU32BE (v : Nat) : List Nat :=
  [ (v / 16777216) % 256,
    (v / 65536) % 256,
    (v / 256) % 256,
    v % 256 ]

/-- Decode 4 big-endian bytes into a `Nat`. -/
def decodeU32BE (b0 b1 b2 b3 : Nat) : Nat :=
  b0 * 16777216 + b1 * 65536 + b2 * 256 + b3

/-- Encode a 32-bit unsigned integer as 4 little-endian bytes. -/
def encodeU32LE (v : Nat) : List Nat :=
  [ v % 256,
    (v / 256) % 256,
    (v / 65536) % 256,
    (v / 16777216) % 256 ]

/-- Decode 4 little-endian bytes into a `Nat`. -/
def decodeU32LE (b0 b1 b2 b3 : Nat) : Nat :=
  b0 + b1 * 256 + b2 * 65536 + b3 * 16777216

/-- Encode a 64-bit unsigned integer as 8 big-endian bytes. -/
def encodeU64BE (v : Nat) : List Nat :=
  encodeU32BE (v / U32_BOUND) ++ encodeU32BE (v % U32_BOUND)

/-- Decode 8 big-endian bytes into a `Nat`. -/
def decodeU64BE (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : Nat :=
  decodeU32BE b0 b1 b2 b3 * U32_BOUND + decodeU32BE b4 b5 b6 b7

theorem encodeU32BE_length (v : Nat) : (encodeU32BE v).length = 4 := rfl
theorem encodeU32LE_length (v : Nat) : (encodeU32LE v).length = 4 := rfl
theorem encodeU64BE_length (v : Nat) : (encodeU64BE v).length = 8 := by
  simp [encodeU64BE, encodeU32BE_length]

theorem decode_encodeU32BE (v : Nat) (hv : v < U32_BOUND) :
    decodeU32BE ((v / 16777216) % 256) ((v / 65536) % 256) ((v / 256) % 256) (v % 256) = v := by
  unfold decodeU32BE U32_BOUND at *
  omega

theorem decode_encodeU32LE (v : Nat) (hv : v < U32_BOUND) :
    decodeU32LE (v % 256) ((v / 256) % 256) ((v / 65536) % 256) ((v / 16777216) % 256) = v := by
  unfold decodeU32LE U32_BOUND at *
  omega

theorem decode_encodeU64BE (v : Nat) (hv : v < U64_BOUND) :
    decodeU64BE
      (((v / U32_BOUND) / 16777216) % 256)
      (((v / U32_BOUND) / 65536) % 256)
      (((v / U32_BOUND) / 256) % 256)
      ((v / U32_BOUND) % 256)
      (((v % U32_BOUND) / 16777216) % 256)
      (((v % U32_BOUND) / 65536) % 256)
      (((v % U32_BOUND) / 256) % 256)
      ((v % U32_BOUND) % 256) = v := by
  unfold decodeU64BE
  have hhi : v / U32_BOUND < U32_BOUND := by
    unfold U32_BOUND U64_BOUND at *
    omega
  have hlo : v % U32_BOUND < U32_BOUND := by
    unfold U32_BOUND
    omega
  rw [decode_encodeU32BE (v / U32_BOUND) hhi, decode_encodeU32BE (v % U32_BOUND) hlo]
  unfold U32_BOUND
  omega

/-- Safe byte read with zero default, mirroring `gb(buf, idx)` in `link_bytes.zed`. -/
def getByte : List Nat → Nat → Nat
  | [], _ => 0
  | b :: _, 0 => b
  | _ :: rest, i + 1 => getByte rest i

theorem getByte_eq_getElemD : ∀ (bs : List Nat) (i : Nat), getByte bs i = (bs[i]?).getD 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, i + 1 => getByte_eq_getElemD rest i

/-- Read a big-endian `u32` at byte offset `off`. -/
def readU32BE (bs : List Nat) (off : Nat) : Nat :=
  decodeU32BE (getByte bs off) (getByte bs (off + 1)) (getByte bs (off + 2)) (getByte bs (off + 3))

/-- Read a little-endian `u32` at byte offset `off`. -/
def readU32LE (bs : List Nat) (off : Nat) : Nat :=
  decodeU32LE (getByte bs off) (getByte bs (off + 1)) (getByte bs (off + 2)) (getByte bs (off + 3))

/-- Extract a contiguous slice of `len` bytes starting at `off`. -/
def sliceRange (bs : List Nat) (off len : Nat) : List Nat :=
  (bs.drop off).take len

theorem getByte_append_left {xs ys : List Nat} {i : Nat} (hi : i < xs.length) :
    getByte (xs ++ ys) i = getByte xs i := by
  rw [getByte_eq_getElemD, getByte_eq_getElemD, List.getElem?_append_left hi]

theorem getByte_append_right {xs ys : List Nat} {i : Nat} (hi : xs.length ≤ i) :
    getByte (xs ++ ys) i = getByte ys (i - xs.length) := by
  rw [getByte_eq_getElemD, getByte_eq_getElemD, List.getElem?_append_right hi]

theorem readU32BE_append_left {xs ys : List Nat} {off : Nat} (h : off + 4 ≤ xs.length) :
    readU32BE (xs ++ ys) off = readU32BE xs off := by
  unfold readU32BE
  rw [getByte_append_left (by omega),
      getByte_append_left (by omega),
      getByte_append_left (by omega),
      getByte_append_left (by omega)]

theorem readU32BE_append_right {xs ys : List Nat} {off : Nat} (h : xs.length ≤ off) :
    readU32BE (xs ++ ys) off = readU32BE ys (off - xs.length) := by
  unfold readU32BE
  have h1 : off + 1 - xs.length = off - xs.length + 1 := by omega
  have h2 : off + 2 - xs.length = off - xs.length + 2 := by omega
  have h3 : off + 3 - xs.length = off - xs.length + 3 := by omega
  rw [getByte_append_right (by omega),
      getByte_append_right (by omega),
      getByte_append_right (by omega),
      getByte_append_right (by omega),
      h1, h2, h3]

theorem readU32LE_append_left {xs ys : List Nat} {off : Nat} (h : off + 4 ≤ xs.length) :
    readU32LE (xs ++ ys) off = readU32LE xs off := by
  unfold readU32LE
  rw [getByte_append_left (by omega),
      getByte_append_left (by omega),
      getByte_append_left (by omega),
      getByte_append_left (by omega)]

theorem readU32BE_at_encodeU32BE (pre post : List Nat) (v : Nat) (hv : v < U32_BOUND) :
    readU32BE (pre ++ encodeU32BE v ++ post) pre.length = v := by
  rw [List.append_assoc, readU32BE_append_right (Nat.le_refl _), Nat.sub_self]
  rw [readU32BE_append_left (by simp [encodeU32BE])]
  unfold readU32BE encodeU32BE
  simpa [getByte] using decode_encodeU32BE v hv

theorem readU32LE_at_encodeU32LE (pre post : List Nat) (v : Nat) (hv : v < U32_BOUND) :
    readU32LE (pre ++ encodeU32LE v ++ post) pre.length = v := by
  rw [List.append_assoc]
  unfold readU32LE
  have h0 : getByte (pre ++ (encodeU32LE v ++ post)) pre.length = getByte (encodeU32LE v ++ post) 0 := by
    rw [getByte_append_right (Nat.le_refl _), Nat.sub_self]
  have h1 : getByte (pre ++ (encodeU32LE v ++ post)) (pre.length + 1) = getByte (encodeU32LE v ++ post) 1 := by
    rw [getByte_append_right (by omega)]; congr 1; omega
  have h2 : getByte (pre ++ (encodeU32LE v ++ post)) (pre.length + 2) = getByte (encodeU32LE v ++ post) 2 := by
    rw [getByte_append_right (by omega)]; congr 1; omega
  have h3 : getByte (pre ++ (encodeU32LE v ++ post)) (pre.length + 3) = getByte (encodeU32LE v ++ post) 3 := by
    rw [getByte_append_right (by omega)]; congr 1; omega
  rw [h0, h1, h2, h3]
  rw [getByte_append_left (by simp [encodeU32LE]),
      getByte_append_left (by simp [encodeU32LE]),
      getByte_append_left (by simp [encodeU32LE]),
      getByte_append_left (by simp [encodeU32LE])]
  unfold encodeU32LE
  simpa [getByte] using decode_encodeU32LE v hv

theorem sliceRange_length {bs : List Nat} {off len : Nat} (h : off + len ≤ bs.length) :
    (sliceRange bs off len).length = len := by
  unfold sliceRange
  simp only [List.length_take, List.length_drop]
  omega

theorem sliceRange_append_left {xs ys : List Nat} {off len : Nat} (h : off + len ≤ xs.length) :
    sliceRange (xs ++ ys) off len = sliceRange xs off len := by
  unfold sliceRange
  rw [List.drop_append]
  have hsub : off - xs.length = 0 := by omega
  rw [hsub, List.drop_zero, List.take_append_of_le_length]
  simp only [List.length_drop]
  omega

theorem sliceRange_append_right {xs ys : List Nat} {off len : Nat} (h : xs.length ≤ off) :
    sliceRange (xs ++ ys) off len = sliceRange ys (off - xs.length) len := by
  unfold sliceRange
  rw [List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]

theorem sliceRange_exact (pre mid post : List Nat) :
    sliceRange (pre ++ mid ++ post) pre.length mid.length = mid := by
  rw [List.append_assoc, sliceRange_append_right (Nat.le_refl _), Nat.sub_self]
  unfold sliceRange
  simp

theorem getByte_sliceRange {bs : List Nat} {off len i : Nat} (hi : i < len) :
    getByte (sliceRange bs off len) i = getByte bs (off + i) := by
  rw [getByte_eq_getElemD, getByte_eq_getElemD]
  unfold sliceRange
  rw [List.getElem?_take_of_lt hi, List.getElem?_drop]

/-! ## Section 3: Page Partitioning, Slot Arithmetic & Zero-Page Fast-Path Soundness -/

/-- Number of 4 KiB CodeDirectory slots covering `[0, codeLimit)`. -/
def codesignSlots (codeLimit : Nat) : Nat :=
  (codeLimit + CS_PAGE_SIZE - 1) / CS_PAGE_SIZE

theorem codesignSlots_zero : codesignSlots 0 = 0 := by
  decide

theorem codesignSlots_pos {codeLimit : Nat} (h : 0 < codeLimit) :
    0 < codesignSlots codeLimit := by
  unfold codesignSlots CS_PAGE_SIZE
  omega

theorem codesignSlots_cover (codeLimit : Nat) :
    codeLimit ≤ codesignSlots codeLimit * CS_PAGE_SIZE := by
  unfold codesignSlots CS_PAGE_SIZE
  omega

theorem codesignSlots_tight {codeLimit : Nat} (h : 0 < codeLimit) :
    (codesignSlots codeLimit - 1) * CS_PAGE_SIZE < codeLimit := by
  unfold codesignSlots CS_PAGE_SIZE
  omega

theorem codesignSlots_exact_multiple (k : Nat) :
    codesignSlots (k * CS_PAGE_SIZE) = k := by
  unfold codesignSlots CS_PAGE_SIZE
  omega

theorem codesignSlots_arch_vm_pages (arch : MachOArch) (k : Nat) :
    codesignSlots (k * arch.vmPageSize) = k * (arch.vmPageSize / CS_PAGE_SIZE) := by
  cases arch with
  | arm64 =>
    simp only [codesignSlots, MachOArch.vmPageSize, CS_PAGE_SIZE]
    omega
  | x86_64 =>
    simp only [codesignSlots, MachOArch.vmPageSize, CS_PAGE_SIZE]
    omega

/-- Length of page `p` in `[0, codeLimit)`. -/
def pageLen (codeLimit p : Nat) : Nat :=
  if codeLimit - p * CS_PAGE_SIZE < CS_PAGE_SIZE then
    codeLimit - p * CS_PAGE_SIZE
  else
    CS_PAGE_SIZE

/-- Extract page `p` from `file` bounded by `codeLimit`. -/
def pageSlice (file : List Nat) (codeLimit p : Nat) : List Nat :=
  sliceRange file (p * CS_PAGE_SIZE) (pageLen codeLimit p)

theorem pageLen_pos {codeLimit p : Nat} (hp : p < codesignSlots codeLimit) :
    0 < pageLen codeLimit p := by
  unfold pageLen codesignSlots CS_PAGE_SIZE at *
  split <;> omega

theorem pageLen_le_page_size (codeLimit p : Nat) :
    pageLen codeLimit p ≤ CS_PAGE_SIZE := by
  unfold pageLen CS_PAGE_SIZE
  split <;> omega

theorem page_end_le_codeLimit {codeLimit p : Nat} (hp : p < codesignSlots codeLimit) :
    p * CS_PAGE_SIZE + pageLen codeLimit p ≤ codeLimit := by
  unfold pageLen codesignSlots CS_PAGE_SIZE at *
  split <;> omega

theorem pageSlice_length {file : List Nat} {codeLimit p : Nat}
    (hlen : codeLimit ≤ file.length) (hp : p < codesignSlots codeLimit) :
    (pageSlice file codeLimit p).length = pageLen codeLimit p := by
  unfold pageSlice
  have hend := page_end_le_codeLimit hp
  exact sliceRange_length (by omega)

/-- Appending signature bytes after `codeLimit` never alters any hashed page slice. -/
theorem pageSlice_append_sig {body sig : List Nat} {codeLimit p : Nat}
    (hlen : codeLimit ≤ body.length) (hp : p < codesignSlots codeLimit) :
    pageSlice (body ++ sig) codeLimit p = pageSlice body codeLimit p := by
  unfold pageSlice
  have hend := page_end_le_codeLimit hp
  exact sliceRange_append_left (by omega)

/-- Abstract 32-byte cryptographic hash oracle (parameterizing SHA-256). -/
abbrev HashFn := List Nat → List Nat

/-- Specification of a SHA-256-compatible 32-byte digest oracle. -/
structure HashSpec (H : HashFn) : Prop where
  len_eq : ∀ msg, (H msg).length = CS_SHA256_LEN
  byte_bound : ∀ msg b, b ∈ H msg → b < 256

/-- Checks whether every byte in `bs` is zero. -/
def allZero (bs : List Nat) : Bool :=
  bs.all (fun b => b == 0)

theorem allZero_eq_replicate : ∀ (bs : List Nat), allZero bs = true → bs = List.replicate bs.length 0
  | [], _ => rfl
  | b :: rest, h => by
    unfold allZero at h
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hb, hrest⟩
    have ih := allZero_eq_replicate rest (by simpa [allZero] using hrest)
    rw [hb, List.length_cons, List.replicate_succ]
    exact congrArg (List.cons 0) ih

/-- Fast page hashing reusing a precomputed `zeroDigest` for full 4 KiB all-zero pages,
    mirroring `macho64_codesign.zed` lines 103-107. -/
def hashPageFast (H : HashFn) (zeroDigest : List Nat) (page : List Nat) : List Nat :=
  if page.length == CS_PAGE_SIZE && allZero page then zeroDigest else H page

/-- **Zero-Page Fast-Path Soundness**: when `zeroDigest = H (List.replicate 4096 0)`,
    the fast path produces the exact same digest as full hashing for every page. -/
theorem hashPageFast_eq_direct (H : HashFn) (zeroDigest : List Nat)
    (hzero : zeroDigest = H (List.replicate CS_PAGE_SIZE 0)) (page : List Nat) :
    hashPageFast H zeroDigest page = H page := by
  unfold hashPageFast
  split
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨hlen, hz⟩
    have hrep := allZero_eq_replicate page hz
    rw [hlen] at hrep
    rw [hzero, ← hrep]
  · rfl

/-- Emit the flat concatenation of page hashes for slots `start, start + 1, ..., start + count - 1`. -/
def emitPageHashesAux (H : HashFn) (zeroDigest : List Nat) (file : List Nat) (codeLimit : Nat) :
    Nat → Nat → List Nat
  | _, 0 => []
  | p, n + 1 =>
    hashPageFast H zeroDigest (pageSlice file codeLimit p) ++
      emitPageHashesAux H zeroDigest file codeLimit (p + 1) n

/-- Full page-hash table for `file[0 ..< codeLimit)`. -/
def emitPageHashes (H : HashFn) (zeroDigest : List Nat) (file : List Nat) (codeLimit : Nat) : List Nat :=
  emitPageHashesAux H zeroDigest file codeLimit 0 (codesignSlots codeLimit)

theorem emitPageHashesAux_length (H : HashFn) (hspec : HashSpec H) (zeroDigest : List Nat)
    (hzero : zeroDigest = H (List.replicate CS_PAGE_SIZE 0))
    (file : List Nat) (codeLimit : Nat) :
    ∀ p n, (emitPageHashesAux H zeroDigest file codeLimit p n).length = n * CS_SHA256_LEN
  | _, 0 => rfl
  | p, n + 1 => by
    simp only [emitPageHashesAux, List.length_append]
    rw [hashPageFast_eq_direct H zeroDigest hzero, hspec.len_eq,
        emitPageHashesAux_length H hspec zeroDigest hzero file codeLimit (p + 1) n]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem emitPageHashes_length (H : HashFn) (hspec : HashSpec H) (zeroDigest : List Nat)
    (hzero : zeroDigest = H (List.replicate CS_PAGE_SIZE 0))
    (file : List Nat) (codeLimit : Nat) :
    (emitPageHashes H zeroDigest file codeLimit).length =
      codesignSlots codeLimit * CS_SHA256_LEN :=
  emitPageHashesAux_length H hspec zeroDigest hzero file codeLimit 0 (codesignSlots codeLimit)

/-- Exact slot lookup in `emitPageHashesAux`. -/
theorem emitPageHashesAux_slot (H : HashFn) (hspec : HashSpec H) (zeroDigest : List Nat)
    (hzero : zeroDigest = H (List.replicate CS_PAGE_SIZE 0))
    (file : List Nat) (codeLimit : Nat) :
    ∀ p n k, k < n →
      sliceRange (emitPageHashesAux H zeroDigest file codeLimit p n)
        (k * CS_SHA256_LEN) CS_SHA256_LEN = H (pageSlice file codeLimit (p + k))
  | _, 0, _, hk => by omega
  | p, n + 1, 0, _ => by
    simp only [emitPageHashesAux, Nat.zero_mul, Nat.add_zero]
    rw [hashPageFast_eq_direct H zeroDigest hzero]
    have hlen : (H (pageSlice file codeLimit p)).length = CS_SHA256_LEN := hspec.len_eq _
    have h := sliceRange_exact [] (H (pageSlice file codeLimit p))
      (emitPageHashesAux H zeroDigest file codeLimit (p + 1) n)
    simpa [hlen] using h
  | p, n + 1, k + 1, hk => by
    simp only [emitPageHashesAux]
    rw [hashPageFast_eq_direct H zeroDigest hzero]
    have hlen : (H (pageSlice file codeLimit p)).length = CS_SHA256_LEN := hspec.len_eq _
    have hge : (H (pageSlice file codeLimit p)).length ≤ (k + 1) * CS_SHA256_LEN := by
      rw [hlen, Nat.add_mul, Nat.one_mul]; omega
    rw [sliceRange_append_right hge]
    have hsub : (k + 1) * CS_SHA256_LEN - (H (pageSlice file codeLimit p)).length =
        k * CS_SHA256_LEN := by
      rw [hlen, Nat.add_mul, Nat.one_mul]; omega
    rw [hsub]
    have ih := emitPageHashesAux_slot H hspec zeroDigest hzero file codeLimit (p + 1) n k (by omega)
    have hidx : p + 1 + k = p + (k + 1) := by omega
    rw [hidx] at ih
    exact ih

theorem emitPageHashes_slot (H : HashFn) (hspec : HashSpec H) (zeroDigest : List Nat)
    (hzero : zeroDigest = H (List.replicate CS_PAGE_SIZE 0))
    (file : List Nat) (codeLimit slot : Nat) (hslot : slot < codesignSlots codeLimit) :
    sliceRange (emitPageHashes H zeroDigest file codeLimit)
      (slot * CS_SHA256_LEN) CS_SHA256_LEN = H (pageSlice file codeLimit slot) := by
  have h := emitPageHashesAux_slot H hspec zeroDigest hzero file codeLimit 0
    (codesignSlots codeLimit) slot hslot
  simpa [emitPageHashes] using h

/-! ## Section 4: SuperBlob, CodeDirectory, Size Arithmetic & Emission State Machine -/

/-- Exact `CodeDirectory` byte length (header + NUL-terminated identifier + page hashes). -/
def cdRawSize (codeLimit identLen : Nat) : Nat :=
  CS_CD_HDR_SIZE + (identLen + 1) + CS_SHA256_LEN * codesignSlots codeLimit

/-- Exact `CS_SuperBlob` byte length before 16-byte trailing padding. -/
def sbRawSize (codeLimit identLen : Nat) : Nat :=
  CS_SUPERBLOB_HDR_SIZE + cdRawSize codeLimit identLen

/-- Total padded `LC_CODE_SIGNATURE` `datasize`, matching `codesign_size` in `macho64_codesign.zed`. -/
def codesignSize (codeLimit identLen : Nat) : Nat :=
  alignUp (sbRawSize codeLimit identLen) CS_ALIGN

theorem cdRawSize_ge_hdr (codeLimit identLen : Nat) :
    CS_CD_HDR_SIZE ≤ cdRawSize codeLimit identLen := by
  unfold cdRawSize
  omega

theorem sbRawSize_le_codesignSize (codeLimit identLen : Nat) :
    sbRawSize codeLimit identLen ≤ codesignSize codeLimit identLen :=
  alignUp_ge _ CS_ALIGN (by decide)

theorem codesignSize_aligned (codeLimit identLen : Nat) :
    codesignSize codeLimit identLen % CS_ALIGN = 0 :=
  alignUp_mod _ CS_ALIGN

theorem codesignSize_ge_min (codeLimit identLen : Nat) :
    CS_SUPERBLOB_HDR_SIZE + CS_CD_HDR_SIZE ≤ codesignSize codeLimit identLen := by
  have h1 := sbRawSize_le_codesignSize codeLimit identLen
  unfold sbRawSize cdRawSize at h1
  omega

/-- Emit the 20-byte `CS_SuperBlob` header + single `CS_BlobIndex` for `CSSLOT_CODEDIRECTORY`. -/
def emitSuperBlobHeader (codeLimit identLen : Nat) : List Nat :=
  encodeU32BE CSMAGIC_EMBEDDED_SIGNATURE ++
  encodeU32BE (sbRawSize codeLimit identLen) ++
  encodeU32BE CS_SUPERBLOB_COUNT ++
  encodeU32BE CSSLOT_CODEDIRECTORY ++
  encodeU32BE CS_SUPERBLOB_HDR_SIZE

theorem emitSuperBlobHeader_length (codeLimit identLen : Nat) :
    (emitSuperBlobHeader codeLimit identLen).length = CS_SUPERBLOB_HDR_SIZE := by
  simp [emitSuperBlobHeader, encodeU32BE_length, CS_SUPERBLOB_HDR_SIZE]

/-- Emit the 88-byte `CodeDirectory` v`0x20400` header (big-endian). -/
def emitCodeDirHeader (codeLimit identLen execBase execLimit : Nat) : List Nat :=
  let slots := codesignSlots codeLimit
  let identBytesLen := identLen + 1
  let cdLen := cdRawSize codeLimit identLen
  encodeU32BE CSMAGIC_CODEDIRECTORY ++            -- +0:  magic (4)
  encodeU32BE cdLen ++                            -- +4:  length (4)
  encodeU32BE CS_CD_VERSION ++                    -- +8:  version = 0x20400 (4)
  encodeU32BE CS_FLAGS_ADHOC_LINKER ++            -- +12: flags = 0x20002 (4)
  encodeU32BE (CS_CD_HDR_SIZE + identBytesLen) ++ -- +16: hashOffset (4)
  encodeU32BE CS_CD_HDR_SIZE ++                   -- +20: identOffset (4)
  encodeU32BE 0 ++                                -- +24: nSpecialSlots = 0 (4)
  encodeU32BE slots ++                            -- +28: nCodeSlots (4)
  encodeU32BE codeLimit ++                        -- +32: codeLimit (4)
  [CS_SHA256_LEN, CS_HASHTYPE_SHA256, 0, CS_PAGE_SHIFT] ++ -- +36..39 (4)
  encodeU32BE 0 ++                                -- +40: spare2 (4)
  encodeU32BE 0 ++                                -- +44: scatterOffset (4)
  encodeU32BE 0 ++                                -- +48: teamOffset (4)
  encodeU32BE 0 ++                                -- +52: spare3 (4)
  encodeU64BE 0 ++                                -- +56: codeLimit64 (8)
  encodeU64BE execBase ++                         -- +64: execSegBase (8)
  encodeU64BE execLimit ++                        -- +72: execSegLimit (8)
  encodeU64BE CS_EXECSEG_MAIN_BINARY              -- +80: execSegFlags (8)

theorem emitCodeDirHeader_length (codeLimit identLen execBase execLimit : Nat) :
    (emitCodeDirHeader codeLimit identLen execBase execLimit).length = CS_CD_HDR_SIZE := by
  simp [emitCodeDirHeader, encodeU32BE_length, encodeU64BE_length, CS_CD_HDR_SIZE]

/-- Emit the complete 16-byte-padded `LC_CODE_SIGNATURE` SuperBlob. -/
def emitCodesignBlob (H : HashFn) (zeroDigest : List Nat)
    (file : List Nat) (codeLimit : Nat) (ident : List Nat) (execBase execLimit : Nat) : List Nat :=
  let raw :=
    emitSuperBlobHeader codeLimit ident.length ++
    emitCodeDirHeader codeLimit ident.length execBase execLimit ++
    ident ++ [0] ++
    emitPageHashes H zeroDigest file codeLimit
  let padLen := codesignSize codeLimit ident.length - raw.length
  raw ++ List.replicate padLen 0

theorem emitCodesignBlob_raw_length (H : HashFn) (hspec : HashSpec H) (zeroDigest : List Nat)
    (hzero : zeroDigest = H (List.replicate CS_PAGE_SIZE 0))
    (file : List Nat) (codeLimit : Nat) (ident : List Nat) (execBase execLimit : Nat) :
    (emitSuperBlobHeader codeLimit ident.length ++
      emitCodeDirHeader codeLimit ident.length execBase execLimit ++
      ident ++ [0] ++
      emitPageHashes H zeroDigest file codeLimit).length =
      sbRawSize codeLimit ident.length := by
  simp only [List.length_append, List.length_singleton,
    emitSuperBlobHeader_length, emitCodeDirHeader_length,
    emitPageHashes_length H hspec zeroDigest hzero]
  unfold sbRawSize cdRawSize
  rw [Nat.mul_comm]
  omega

theorem emitCodesignBlob_length (H : HashFn) (hspec : HashSpec H) (zeroDigest : List Nat)
    (hzero : zeroDigest = H (List.replicate CS_PAGE_SIZE 0))
    (file : List Nat) (codeLimit : Nat) (ident : List Nat) (execBase execLimit : Nat) :
    (emitCodesignBlob H zeroDigest file codeLimit ident execBase execLimit).length =
      codesignSize codeLimit ident.length := by
  unfold emitCodesignBlob
  dsimp only
  rw [List.length_append, List.length_replicate,
      emitCodesignBlob_raw_length H hspec zeroDigest hzero]
  have hle := sbRawSize_le_codesignSize codeLimit ident.length
  omega

/-- Minimal Mach-O 64 image plan for ad-hoc signing (`arm64` or `x86_64`). -/
structure MachOPlan where
  arch : MachOArch
  body : List Nat
  ident : List Nat
  execBase : Nat
  execLimit : Nat
  deriving Repr

/-- Well-formedness preconditions on a `MachOPlan` before `LC_CODE_SIGNATURE` emission. -/
structure ValidPlan (p : MachOPlan) : Prop where
  body_nonempty : 0 < p.body.length
  body_aligned : p.body.length % CS_ALIGN = 0
  ident_nonempty : 0 < p.ident.length
  ident_no_nul : ∀ b, b ∈ p.ident → b ≠ 0 ∧ b < 256
  exec_bounds : p.execBase + p.execLimit ≤ p.body.length
  sb_fits_u32 : sbRawSize p.body.length p.ident.length < U32_BOUND
  code_limit_fits_u32 : p.body.length < U32_BOUND
  exec_base_fits_u64 : p.execBase < U64_BOUND
  exec_limit_fits_u64 : p.execLimit < U64_BOUND

/-- Phases of the deterministic zero-Xcode Mach-O ad-hoc signing state machine. -/
inductive EmitPhase where
  | init
  | superBlobEmitted
  | codeDirHeaderEmitted
  | hashingPages (done : Nat)
  | paddedFinal
  deriving DecidableEq, Repr

/-- Execution state of the zero-Xcode ad-hoc signature emitter. -/
structure EmitState where
  plan : MachOPlan
  phase : EmitPhase
  sigBuf : List Nat
  deriving Repr

/-- Single deterministic transition step of the signature emitter. -/
def emitStep (H : HashFn) (zeroDigest : List Nat) (st : EmitState) : EmitState :=
  let codeLimit := st.plan.body.length
  let identLen := st.plan.ident.length
  let slots := codesignSlots codeLimit
  match st.phase with
  | .init =>
    { st with
      phase := .superBlobEmitted
      sigBuf := emitSuperBlobHeader codeLimit identLen }
  | .superBlobEmitted =>
    { st with
      phase := .codeDirHeaderEmitted
      sigBuf := st.sigBuf ++
        emitCodeDirHeader codeLimit identLen st.plan.execBase st.plan.execLimit ++
        st.plan.ident ++ [0] }
  | .codeDirHeaderEmitted =>
    { st with phase := .hashingPages 0 }
  | .hashingPages done =>
    if done < slots then
      let digest := hashPageFast H zeroDigest (pageSlice st.plan.body codeLimit done)
      { st with
        phase := .hashingPages (done + 1)
        sigBuf := st.sigBuf ++ digest }
    else
      let padLen := codesignSize codeLimit identLen - st.sigBuf.length
      { st with
        phase := .paddedFinal
        sigBuf := st.sigBuf ++ List.replicate padLen 0 }
  | .paddedFinal => st

/-- Run `n` steps of the emission state machine. -/
def emitRun (H : HashFn) (zeroDigest : List Nat) : Nat → EmitState → EmitState
  | 0, st => st
  | n + 1, st => emitRun H zeroDigest n (emitStep H zeroDigest st)

/-- Prefix of `emitPageHashes` containing the first `done` slot digests. -/
def pageHashPrefix (H : HashFn) (zeroDigest : List Nat) (file : List Nat)
    (codeLimit done : Nat) : List Nat :=
  emitPageHashesAux H zeroDigest file codeLimit 0 done

theorem emitPageHashesAux_append_one (H : HashFn) (zeroDigest : List Nat)
    (file : List Nat) (codeLimit : Nat) :
    ∀ n p,
      emitPageHashesAux H zeroDigest file codeLimit p (n + 1) =
        emitPageHashesAux H zeroDigest file codeLimit p n ++
          hashPageFast H zeroDigest (pageSlice file codeLimit (p + n))
  | 0, p => by
    simp [emitPageHashesAux]
  | n + 1, p => by
    have ih := emitPageHashesAux_append_one H zeroDigest file codeLimit n (p + 1)
    have hidx : p + 1 + n = p + (n + 1) := by omega
    rw [hidx] at ih
    calc
      emitPageHashesAux H zeroDigest file codeLimit p (n + 1 + 1)
          = hashPageFast H zeroDigest (pageSlice file codeLimit p) ++
              emitPageHashesAux H zeroDigest file codeLimit (p + 1) (n + 1) := rfl
      _ = hashPageFast H zeroDigest (pageSlice file codeLimit p) ++
            (emitPageHashesAux H zeroDigest file codeLimit (p + 1) n ++
              hashPageFast H zeroDigest (pageSlice file codeLimit (p + (n + 1)))) := by rw [ih]
      _ = (hashPageFast H zeroDigest (pageSlice file codeLimit p) ++
            emitPageHashesAux H zeroDigest file codeLimit (p + 1) n) ++
            hashPageFast H zeroDigest (pageSlice file codeLimit (p + (n + 1))) := by
              rw [List.append_assoc]
      _ = emitPageHashesAux H zeroDigest file codeLimit p (n + 1) ++
            hashPageFast H zeroDigest (pageSlice file codeLimit (p + (n + 1))) := rfl

/-- State-machine invariant connecting every `EmitPhase` to exact buffer contents. -/
def EmitInv (H : HashFn) (zeroDigest : List Nat) (st : EmitState) : Prop :=
  let codeLimit := st.plan.body.length
  let identLen := st.plan.ident.length
  let hdrPrefix :=
    emitSuperBlobHeader codeLimit identLen ++
    emitCodeDirHeader codeLimit identLen st.plan.execBase st.plan.execLimit ++
    st.plan.ident ++ [0]
  match st.phase with
  | .init => st.sigBuf = []
  | .superBlobEmitted => st.sigBuf = emitSuperBlobHeader codeLimit identLen
  | .codeDirHeaderEmitted => st.sigBuf = hdrPrefix
  | .hashingPages done =>
      done ≤ codesignSlots codeLimit ∧
      st.sigBuf = hdrPrefix ++ pageHashPrefix H zeroDigest st.plan.body codeLimit done
  | .paddedFinal =>
      st.sigBuf = emitCodesignBlob H zeroDigest st.plan.body codeLimit
        st.plan.ident st.plan.execBase st.plan.execLimit

/-- **Stepwise Invariant Preservation Theorem**: every transition of `emitStep`
    preserves `EmitInv`. -/
theorem emitStep_preserves_inv (H : HashFn) (zeroDigest : List Nat) (st : EmitState)
    (hinv : EmitInv H zeroDigest st) :
    EmitInv H zeroDigest (emitStep H zeroDigest st) := by
  cases hph : st.phase with
  | init =>
    simp [EmitInv, emitStep, hph]
  | superBlobEmitted =>
    simp only [EmitInv, hph] at hinv
    simp [EmitInv, emitStep, hph, hinv, List.append_assoc]
  | codeDirHeaderEmitted =>
    simp only [EmitInv, hph] at hinv
    simp [EmitInv, emitStep, hph, hinv, pageHashPrefix, emitPageHashesAux]
  | hashingPages done =>
    simp only [EmitInv, hph] at hinv
    rcases hinv with ⟨hle, hbuf⟩
    unfold emitStep
    rw [hph]
    dsimp only
    split
    · rename_i hlt
      simp only [EmitInv]
      refine ⟨by omega, ?_⟩
      rw [hbuf, List.append_assoc]
      congr 1
      unfold pageHashPrefix
      have h := emitPageHashesAux_append_one H zeroDigest st.plan.body st.plan.body.length done 0
      simpa using h.symm
    · rename_i hge
      have heq : done = codesignSlots st.plan.body.length := by omega
      subst heq
      simp only [EmitInv]
      rw [hbuf]
      rfl
  | paddedFinal =>
    simp only [EmitInv, hph] at hinv
    simp [EmitInv, emitStep, hph, hinv]

/-- Multi-step invariant preservation by induction on step count. -/
theorem emitRun_preserves_inv (H : HashFn) (zeroDigest : List Nat) (n : Nat) (st : EmitState)
    (hinv : EmitInv H zeroDigest st) :
    EmitInv H zeroDigest (emitRun H zeroDigest n st) := by
  induction n generalizing st with
  | zero => exact hinv
  | succ k ih => exact ih (emitStep H zeroDigest st) (emitStep_preserves_inv H zeroDigest st hinv)

/-- Progress lemma for the page-hashing phase. -/
theorem emitRun_hashing_progress (H : HashFn) (zeroDigest : List Nat) (p : MachOPlan) :
    ∀ k done buf,
      done + k ≤ codesignSlots p.body.length →
      (emitRun H zeroDigest k { plan := p, phase := .hashingPages done, sigBuf := buf }).phase =
        .hashingPages (done + k)
  | 0, done, buf, _ => by simp [emitRun]
  | k + 1, done, buf, hle => by
    have hlt : done < codesignSlots p.body.length := by omega
    simp only [emitRun, emitStep, hlt, ↓reduceIte]
    have ih := emitRun_hashing_progress H zeroDigest p k (done + 1)
      (buf ++ hashPageFast H zeroDigest (pageSlice p.body p.body.length done)) (by omega)
    have hidx : done + 1 + k = done + (k + 1) := by omega
    rw [hidx] at ih
    exact ih

theorem emitStep_plan_preserved (H : HashFn) (zeroDigest : List Nat) (st : EmitState) :
    (emitStep H zeroDigest st).plan = st.plan := by
  unfold emitStep
  cases st.phase with
  | init => rfl
  | superBlobEmitted => rfl
  | codeDirHeaderEmitted => rfl
  | hashingPages done =>
    dsimp only
    by_cases h : done < codesignSlots st.plan.body.length
    · simp [h]
    · simp [h]
  | paddedFinal => rfl

theorem emitRun_plan_preserved (H : HashFn) (zeroDigest : List Nat) :
    ∀ n st, (emitRun H zeroDigest n st).plan = st.plan
  | 0, _ => rfl
  | n + 1, st => by
    simp only [emitRun]
    rw [emitRun_plan_preserved H zeroDigest n (emitStep H zeroDigest st)]
    exact emitStep_plan_preserved H zeroDigest st

theorem emitRun_add (H : HashFn) (zeroDigest : List Nat) :
    ∀ a b st, emitRun H zeroDigest (a + b) st = emitRun H zeroDigest b (emitRun H zeroDigest a st)
  | 0, b, st => by simp [emitRun]
  | a + 1, b, st => by
    have h : a + 1 + b = (a + b) + 1 := by omega
    rw [h]
    simp only [emitRun]
    exact emitRun_add H zeroDigest a b (emitStep H zeroDigest st)

/-- Exact step count (`4 + codesignSlots body.length`) reaches `.paddedFinal` with
    the exact `emitCodesignBlob` payload. -/
theorem emitRun_reaches_paddedFinal (H : HashFn) (zeroDigest : List Nat) (p : MachOPlan) :
    let st0 : EmitState := { plan := p, phase := .init, sigBuf := [] }
    let steps := 4 + codesignSlots p.body.length
    let stF := emitRun H zeroDigest steps st0
    stF.phase = .paddedFinal ∧
    stF.sigBuf = emitCodesignBlob H zeroDigest p.body p.body.length p.ident p.execBase p.execLimit := by
  intro st0 steps stF
  have hinvF : EmitInv H zeroDigest stF :=
    emitRun_preserves_inv H zeroDigest steps st0 (by simp [st0, EmitInv])
  have hsteps : steps = 3 + codesignSlots p.body.length + 1 := by omega
  have hrun3 :
      emitRun H zeroDigest 3 st0 =
        { plan := p
          phase := .hashingPages 0
          sigBuf :=
            emitSuperBlobHeader p.body.length p.ident.length ++
            emitCodeDirHeader p.body.length p.ident.length p.execBase p.execLimit ++
            p.ident ++ [0] } := by
    simp [st0, emitRun, emitStep]
  have hstF_eq :
      stF = emitRun H zeroDigest 1
              (emitRun H zeroDigest (codesignSlots p.body.length)
                (emitRun H zeroDigest 3 st0)) := by
    dsimp only [stF]
    rw [hsteps, emitRun_add, emitRun_add]
  rw [hrun3] at hstF_eq
  let mid := emitRun H zeroDigest (codesignSlots p.body.length)
    { plan := p
      phase := .hashingPages 0
      sigBuf :=
        emitSuperBlobHeader p.body.length p.ident.length ++
        emitCodeDirHeader p.body.length p.ident.length p.execBase p.execLimit ++
        p.ident ++ [0] }
  have hmidPhase : mid.phase = .hashingPages (codesignSlots p.body.length) := by
    simpa [mid] using emitRun_hashing_progress H zeroDigest p (codesignSlots p.body.length) 0 _ (by omega)
  have hmidPlan : mid.plan = p := emitRun_plan_preserved H zeroDigest _ _
  have hphaseF : stF.phase = .paddedFinal := by
    rw [hstF_eq]
    show (emitRun H zeroDigest 1 mid).phase = .paddedFinal
    simp only [emitRun, emitStep, hmidPhase, hmidPlan, Nat.lt_irrefl, ↓reduceIte]
  refine ⟨hphaseF, ?_⟩
  simp only [EmitInv, hphaseF] at hinvF
  have hplanF : stF.plan = p := emitRun_plan_preserved H zeroDigest steps st0
  rw [hplanF] at hinvF
  exact hinvF

/-- Signed Mach-O 64 executable artifact pairing architecture, `LC_CODE_SIGNATURE`
    descriptor `(dataoff, datasize)`, and full serialized image bytes. -/
structure SignedMachO where
  arch : MachOArch
  dataoff : Nat
  datasize : Nat
  img : List Nat
  deriving Repr

/-- Emit a complete signed Mach-O 64 image from a `MachOPlan`. -/
def emitSignedMachO (H : HashFn) (zeroDigest : List Nat) (p : MachOPlan) : SignedMachO :=
  let doff := p.body.length
  let dsz := codesignSize doff p.ident.length
  let sig := emitCodesignBlob H zeroDigest p.body doff p.ident p.execBase p.execLimit
  { arch := p.arch
    dataoff := doff
    datasize := dsz
    img := p.body ++ sig }

/-! ## Section 5: Modular Structural & Page-Hash Verifier + End-to-End Soundness -/

/-- Stage 1 verifier check: `LC_CODE_SIGNATURE` range & 16-byte alignment bounds. -/
def outerOk (m : SignedMachO) : Bool :=
  decide (0 < m.dataoff) &&
  (m.dataoff % CS_ALIGN == 0) &&
  (m.datasize % CS_ALIGN == 0) &&
  decide (CS_SUPERBLOB_HDR_SIZE + CS_CD_HDR_SIZE ≤ m.datasize) &&
  decide (m.dataoff + m.datasize ≤ m.img.length)

/-- Stage 2 verifier check: `CS_SuperBlob` header and slot-0 index validity. -/
def superBlobOk (m : SignedMachO) : Bool :=
  let doff := m.dataoff
  let dsz := m.datasize
  let img := m.img
  let slot0Off := readU32BE img (doff + 16)
  (readU32BE img doff == CSMAGIC_EMBEDDED_SIGNATURE) &&
  decide (readU32BE img (doff + 4) ≤ dsz) &&
  decide (1 ≤ readU32BE img (doff + 8)) &&
  (readU32BE img (doff + 12) == CSSLOT_CODEDIRECTORY) &&
  decide (CS_SUPERBLOB_HDR_SIZE ≤ slot0Off) &&
  decide (doff + slot0Off + CS_CD_HDR_SIZE ≤ doff + dsz)

/-- Stage 3 verifier check: `CodeDirectory` v`0x20400` metadata, flags, slot count, and bounds. -/
def codeDirMetaOk (m : SignedMachO) : Bool :=
  let doff := m.dataoff
  let dsz := m.datasize
  let img := m.img
  let cdOff := doff + readU32BE img (doff + 16)
  let cdLen := readU32BE img (cdOff + 4)
  let hashOff := readU32BE img (cdOff + 16)
  let slots := readU32BE img (cdOff + 28)
  (readU32BE img cdOff == CSMAGIC_CODEDIRECTORY) &&
  decide (CS_CD_HDR_SIZE ≤ cdLen) &&
  decide (cdOff + cdLen ≤ doff + dsz) &&
  (readU32BE img (cdOff + 8) == CS_CD_VERSION) &&
  (readU32BE img (cdOff + 12) == CS_FLAGS_ADHOC_LINKER) &&
  (readU32BE img (cdOff + 20) == CS_CD_HDR_SIZE) &&
  (readU32BE img (cdOff + 24) == 0) &&
  (slots == codesignSlots doff) &&
  (readU32BE img (cdOff + 32) == doff) &&
  (getByte img (cdOff + 36) == CS_SHA256_LEN) &&
  (getByte img (cdOff + 37) == CS_HASHTYPE_SHA256) &&
  (getByte img (cdOff + 38) == 0) &&
  (getByte img (cdOff + 39) == CS_PAGE_SHIFT) &&
  decide (hashOff + slots * CS_SHA256_LEN ≤ cdLen)

/-- Stage 4 verifier check: every page hash slot `0 ..< n` matches `H (pageSlice img doff p)`. -/
def verifyPageHashesAux (H : HashFn) (img : List Nat) (doff hashBase : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | p, n + 1 =>
    (sliceRange img (hashBase + p * CS_SHA256_LEN) CS_SHA256_LEN == H (pageSlice img doff p)) &&
      verifyPageHashesAux H img doff hashBase (p + 1) n

/-- Complete structural + page-hash verifier mirroring `macho_verify_codesign` in
    `cross_os_image_parity.zed`. -/
def verifySignedImage (H : HashFn) (m : SignedMachO) : Bool :=
  if !outerOk m then
    false
  else if !superBlobOk m then
    false
  else if !codeDirMetaOk m then
    false
  else
    let cdOff := m.dataoff + readU32BE m.img (m.dataoff + 16)
    let hashOff := readU32BE m.img (cdOff + 16)
    let slots := readU32BE m.img (cdOff + 28)
    verifyPageHashesAux H m.img m.dataoff (cdOff + hashOff) 0 slots

/-- Equivalence between `verifyPageHashesAux` returning `true` and universal slot equality. -/
theorem verifyPageHashesAux_iff (H : HashFn) (img : List Nat) (doff hashBase : Nat) :
    ∀ p n,
      verifyPageHashesAux H img doff hashBase p n = true ↔
        ∀ k, k < n →
          sliceRange img (hashBase + (p + k) * CS_SHA256_LEN) CS_SHA256_LEN =
            H (pageSlice img doff (p + k))
  | _, 0 => by
    simp [verifyPageHashesAux]
  | p, n + 1 => by
    simp only [verifyPageHashesAux, Bool.and_eq_true, beq_iff_eq]
    rw [verifyPageHashesAux_iff H img doff hashBase (p + 1) n]
    constructor
    · rintro ⟨h0, hrest⟩ k hk
      cases k with
      | zero => simpa using h0
      | succ k' =>
        have h := hrest k' (by omega)
        have hidx : p + 1 + k' = p + (k' + 1) := by omega
        rw [hidx] at h
        exact h
    · intro hall
      refine ⟨by simpa using hall 0 (by omega), ?_⟩
      intro k' hk'
      have h := hall (k' + 1) (by omega)
      have hidx : p + (k' + 1) = p + 1 + k' := by omega
      rw [hidx] at h
      exact h

/-- Helper lemma: reading every big-endian `u32` inside `emitSuperBlobHeader` at exact offsets. -/
theorem superBlob_fields_valid (codeLimit identLen : Nat) (post : List Nat)
    (hsb : sbRawSize codeLimit identLen < U32_BOUND) :
    let blob := emitSuperBlobHeader codeLimit identLen ++ post
    readU32BE blob 0 = CSMAGIC_EMBEDDED_SIGNATURE ∧
    readU32BE blob 4 = sbRawSize codeLimit identLen ∧
    readU32BE blob 8 = CS_SUPERBLOB_COUNT ∧
    readU32BE blob 12 = CSSLOT_CODEDIRECTORY ∧
    readU32BE blob 16 = CS_SUPERBLOB_HDR_SIZE := by
  intro blob
  have h0 : readU32BE blob 0 = CSMAGIC_EMBEDDED_SIGNATURE := by
    have h := readU32BE_at_encodeU32BE []
      (encodeU32BE (sbRawSize codeLimit identLen) ++ encodeU32BE CS_SUPERBLOB_COUNT ++
       encodeU32BE CSSLOT_CODEDIRECTORY ++ encodeU32BE CS_SUPERBLOB_HDR_SIZE ++ post)
      CSMAGIC_EMBEDDED_SIGNATURE (by decide)
    simpa [blob, emitSuperBlobHeader, List.append_assoc] using h
  have h4 : readU32BE blob 4 = sbRawSize codeLimit identLen := by
    have h := readU32BE_at_encodeU32BE
      (encodeU32BE CSMAGIC_EMBEDDED_SIGNATURE)
      (encodeU32BE CS_SUPERBLOB_COUNT ++ encodeU32BE CSSLOT_CODEDIRECTORY ++
       encodeU32BE CS_SUPERBLOB_HDR_SIZE ++ post)
      (sbRawSize codeLimit identLen) hsb
    simpa [blob, emitSuperBlobHeader, List.append_assoc, encodeU32BE_length] using h
  have h8 : readU32BE blob 8 = CS_SUPERBLOB_COUNT := by
    have h := readU32BE_at_encodeU32BE
      (encodeU32BE CSMAGIC_EMBEDDED_SIGNATURE ++ encodeU32BE (sbRawSize codeLimit identLen))
      (encodeU32BE CSSLOT_CODEDIRECTORY ++ encodeU32BE CS_SUPERBLOB_HDR_SIZE ++ post)
      CS_SUPERBLOB_COUNT (by decide)
    simpa [blob, emitSuperBlobHeader, List.append_assoc, encodeU32BE_length] using h
  have h12 : readU32BE blob 12 = CSSLOT_CODEDIRECTORY := by
    have h := readU32BE_at_encodeU32BE
      (encodeU32BE CSMAGIC_EMBEDDED_SIGNATURE ++ encodeU32BE (sbRawSize codeLimit identLen) ++
       encodeU32BE CS_SUPERBLOB_COUNT)
      (encodeU32BE CS_SUPERBLOB_HDR_SIZE ++ post)
      CSSLOT_CODEDIRECTORY (by decide)
    simpa [blob, emitSuperBlobHeader, List.append_assoc, encodeU32BE_length] using h
  have h16 : readU32BE blob 16 = CS_SUPERBLOB_HDR_SIZE := by
    have h := readU32BE_at_encodeU32BE
      (encodeU32BE CSMAGIC_EMBEDDED_SIGNATURE ++ encodeU32BE (sbRawSize codeLimit identLen) ++
       encodeU32BE CS_SUPERBLOB_COUNT ++ encodeU32BE CSSLOT_CODEDIRECTORY)
      post
      CS_SUPERBLOB_HDR_SIZE (by decide)
    simpa [blob, emitSuperBlobHeader, List.append_assoc, encodeU32BE_length] using h
  exact ⟨h0, h4, h8, h12, h16⟩

/-- Helper lemma: reading every `CodeDirectory` metadata field at its exact offset. -/
theorem codeDir_fields_valid (codeLimit identLen execBase execLimit : Nat) (post : List Nat)
    (hsb : sbRawSize codeLimit identLen < U32_BOUND)
    (hlim : codeLimit < U32_BOUND) :
    let cd := emitCodeDirHeader codeLimit identLen execBase execLimit ++ post
    readU32BE cd 0 = CSMAGIC_CODEDIRECTORY ∧
    readU32BE cd 4 = cdRawSize codeLimit identLen ∧
    readU32BE cd 8 = CS_CD_VERSION ∧
    readU32BE cd 12 = CS_FLAGS_ADHOC_LINKER ∧
    readU32BE cd 16 = CS_CD_HDR_SIZE + (identLen + 1) ∧
    readU32BE cd 20 = CS_CD_HDR_SIZE ∧
    readU32BE cd 24 = 0 ∧
    readU32BE cd 28 = codesignSlots codeLimit ∧
    readU32BE cd 32 = codeLimit ∧
    getByte cd 36 = CS_SHA256_LEN ∧
    getByte cd 37 = CS_HASHTYPE_SHA256 ∧
    getByte cd 38 = 0 ∧
    getByte cd 39 = CS_PAGE_SHIFT := by
  intro cd
  have hcdLen : cdRawSize codeLimit identLen < U32_BOUND := by
    unfold sbRawSize at hsb; omega
  have hhashOff : CS_CD_HDR_SIZE + (identLen + 1) < U32_BOUND := by
    unfold sbRawSize cdRawSize at hsb; omega
  have hslots : codesignSlots codeLimit < U32_BOUND := by
    unfold sbRawSize cdRawSize CS_SHA256_LEN at hsb; omega
  let tail36 : List Nat :=
    [CS_SHA256_LEN, CS_HASHTYPE_SHA256, 0, CS_PAGE_SHIFT] ++
    encodeU32BE 0 ++ encodeU32BE 0 ++ encodeU32BE 0 ++ encodeU32BE 0 ++
    encodeU64BE 0 ++ encodeU64BE execBase ++ encodeU64BE execLimit ++
    encodeU64BE CS_EXECSEG_MAIN_BINARY ++ post
  have h0 : readU32BE cd 0 = CSMAGIC_CODEDIRECTORY := by
    have h := readU32BE_at_encodeU32BE []
      (encodeU32BE (cdRawSize codeLimit identLen) ++ encodeU32BE CS_CD_VERSION ++
       encodeU32BE CS_FLAGS_ADHOC_LINKER ++ encodeU32BE (CS_CD_HDR_SIZE + (identLen + 1)) ++
       encodeU32BE CS_CD_HDR_SIZE ++ encodeU32BE 0 ++ encodeU32BE (codesignSlots codeLimit) ++
       encodeU32BE codeLimit ++ tail36)
      CSMAGIC_CODEDIRECTORY (by decide)
    simpa [cd, tail36, emitCodeDirHeader, List.append_assoc] using h
  have h4 : readU32BE cd 4 = cdRawSize codeLimit identLen := by
    have h := readU32BE_at_encodeU32BE
      (encodeU32BE CSMAGIC_CODEDIRECTORY)
      (encodeU32BE CS_CD_VERSION ++ encodeU32BE CS_FLAGS_ADHOC_LINKER ++
       encodeU32BE (CS_CD_HDR_SIZE + (identLen + 1)) ++ encodeU32BE CS_CD_HDR_SIZE ++
       encodeU32BE 0 ++ encodeU32BE (codesignSlots codeLimit) ++
       encodeU32BE codeLimit ++ tail36)
      (cdRawSize codeLimit identLen) hcdLen
    simpa [cd, tail36, emitCodeDirHeader, List.append_assoc, encodeU32BE_length] using h
  have h8 : readU32BE cd 8 = CS_CD_VERSION := by
    have h := readU32BE_at_encodeU32BE
      (encodeU32BE CSMAGIC_CODEDIRECTORY ++ encodeU32BE (cdRawSize codeLimit identLen))
      (encodeU32BE CS_FLAGS_ADHOC_LINKER ++ encodeU32BE (CS_CD_HDR_SIZE + (identLen + 1)) ++
       encodeU32BE CS_CD_HDR_SIZE ++ encodeU32BE 0 ++ encodeU32BE (codesignSlots codeLimit) ++
       encodeU32BE codeLimit ++ tail36)
      CS_CD_VERSION (by decide)
    simpa [cd, tail36, emitCodeDirHeader, List.append_assoc, encodeU32BE_length] using h
  have h12 : readU32BE cd 12 = CS_FLAGS_ADHOC_LINKER := by
    have h := readU32BE_at_encodeU32BE
      (encodeU32BE CSMAGIC_CODEDIRECTORY ++ encodeU32BE (cdRawSize codeLimit identLen) ++
       encodeU32BE CS_CD_VERSION)
      (encodeU32BE (CS_CD_HDR_SIZE + (identLen + 1)) ++ encodeU32BE CS_CD_HDR_SIZE ++
       encodeU32BE 0 ++ encodeU32BE (codesignSlots codeLimit) ++
       encodeU32BE codeLimit ++ tail36)
      CS_FLAGS_ADHOC_LINKER (by decide)
    simpa [cd, tail36, emitCodeDirHeader, List.append_assoc, encodeU32BE_length] using h
  have h16 : readU32BE cd 16 = CS_CD_HDR_SIZE + (identLen + 1) := by
    have h := readU32BE_at_encodeU32BE
      (encodeU32BE CSMAGIC_CODEDIRECTORY ++ encodeU32BE (cdRawSize codeLimit identLen) ++
       encodeU32BE CS_CD_VERSION ++ encodeU32BE CS_FLAGS_ADHOC_LINKER)
      (encodeU32BE CS_CD_HDR_SIZE ++ encodeU32BE 0 ++ encodeU32BE (codesignSlots codeLimit) ++
       encodeU32BE codeLimit ++ tail36)
      (CS_CD_HDR_SIZE + (identLen + 1)) hhashOff
    simpa [cd, tail36, emitCodeDirHeader, List.append_assoc, encodeU32BE_length] using h
  have h20 : readU32BE cd 20 = CS_CD_HDR_SIZE := by
    have h := readU32BE_at_encodeU32BE
      (encodeU32BE CSMAGIC_CODEDIRECTORY ++ encodeU32BE (cdRawSize codeLimit identLen) ++
       encodeU32BE CS_CD_VERSION ++ encodeU32BE CS_FLAGS_ADHOC_LINKER ++
       encodeU32BE (CS_CD_HDR_SIZE + (identLen + 1)))
      (encodeU32BE 0 ++ encodeU32BE (codesignSlots codeLimit) ++
       encodeU32BE codeLimit ++ tail36)
      CS_CD_HDR_SIZE (by decide)
    simpa [cd, tail36, emitCodeDirHeader, List.append_assoc, encodeU32BE_length] using h
  have h24 : readU32BE cd 24 = 0 := by
    have h := readU32BE_at_encodeU32BE
      (encodeU32BE CSMAGIC_CODEDIRECTORY ++ encodeU32BE (cdRawSize codeLimit identLen) ++
       encodeU32BE CS_CD_VERSION ++ encodeU32BE CS_FLAGS_ADHOC_LINKER ++
       encodeU32BE (CS_CD_HDR_SIZE + (identLen + 1)) ++ encodeU32BE CS_CD_HDR_SIZE)
      (encodeU32BE (codesignSlots codeLimit) ++ encodeU32BE codeLimit ++ tail36)
      0 (by decide)
    simpa [cd, tail36, emitCodeDirHeader, List.append_assoc, encodeU32BE_length] using h
  have h28 : readU32BE cd 28 = codesignSlots codeLimit := by
    have h := readU32BE_at_encodeU32BE
      (encodeU32BE CSMAGIC_CODEDIRECTORY ++ encodeU32BE (cdRawSize codeLimit identLen) ++
       encodeU32BE CS_CD_VERSION ++ encodeU32BE CS_FLAGS_ADHOC_LINKER ++
       encodeU32BE (CS_CD_HDR_SIZE + (identLen + 1)) ++ encodeU32BE CS_CD_HDR_SIZE ++
       encodeU32BE 0)
      (encodeU32BE codeLimit ++ tail36)
      (codesignSlots codeLimit) hslots
    simpa [cd, tail36, emitCodeDirHeader, List.append_assoc, encodeU32BE_length] using h
  have h32 : readU32BE cd 32 = codeLimit := by
    have h := readU32BE_at_encodeU32BE
      (encodeU32BE CSMAGIC_CODEDIRECTORY ++ encodeU32BE (cdRawSize codeLimit identLen) ++
       encodeU32BE CS_CD_VERSION ++ encodeU32BE CS_FLAGS_ADHOC_LINKER ++
       encodeU32BE (CS_CD_HDR_SIZE + (identLen + 1)) ++ encodeU32BE CS_CD_HDR_SIZE ++
       encodeU32BE 0 ++ encodeU32BE (codesignSlots codeLimit))
      tail36
      codeLimit hlim
    simpa [cd, tail36, emitCodeDirHeader, List.append_assoc, encodeU32BE_length] using h
  let pre36 : List Nat :=
    encodeU32BE CSMAGIC_CODEDIRECTORY ++ encodeU32BE (cdRawSize codeLimit identLen) ++
    encodeU32BE CS_CD_VERSION ++ encodeU32BE CS_FLAGS_ADHOC_LINKER ++
    encodeU32BE (CS_CD_HDR_SIZE + (identLen + 1)) ++ encodeU32BE CS_CD_HDR_SIZE ++
    encodeU32BE 0 ++ encodeU32BE (codesignSlots codeLimit) ++
    encodeU32BE codeLimit
  have hpre36Len : pre36.length = 36 := by
    simp [pre36, encodeU32BE_length]
  have hcdSplit36 : cd = pre36 ++ tail36 := by
    simp [cd, pre36, tail36, emitCodeDirHeader, List.append_assoc]
  have h36 : getByte cd 36 = CS_SHA256_LEN := by
    rw [hcdSplit36, getByte_append_right (by omega), hpre36Len]
    rfl
  have h37 : getByte cd 37 = CS_HASHTYPE_SHA256 := by
    rw [hcdSplit36, getByte_append_right (by omega), hpre36Len]
    rfl
  have h38 : getByte cd 38 = 0 := by
    rw [hcdSplit36, getByte_append_right (by omega), hpre36Len]
    rfl
  have h39 : getByte cd 39 = CS_PAGE_SHIFT := by
    rw [hcdSplit36, getByte_append_right (by omega), hpre36Len]
    rfl
  exact ⟨h0, h4, h8, h12, h16, h20, h24, h28, h32, h36, h37, h38, h39⟩

/-- Structural lemma: Stage 1 (`outerOk`) holds for every emitted signed Mach-O. -/
theorem emitSignedMachO_outerOk (H : HashFn) (hspec : HashSpec H) (zeroDigest : List Nat)
    (hzero : zeroDigest = H (List.replicate CS_PAGE_SIZE 0))
    (p : MachOPlan) (hvalid : ValidPlan p) :
    outerOk (emitSignedMachO H zeroDigest p) = true := by
  unfold outerOk emitSignedMachO
  dsimp only
  rw [List.length_append, emitCodesignBlob_length H hspec zeroDigest hzero]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨hvalid.body_nonempty, hvalid.body_aligned⟩,
    codesignSize_aligned p.body.length p.ident.length⟩,
    codesignSize_ge_min p.body.length p.ident.length⟩,
    Nat.le_refl _⟩

/-- Structural lemma: Stage 2 (`superBlobOk`) holds for every emitted signed Mach-O. -/
theorem emitSignedMachO_superBlobOk (H : HashFn) (zeroDigest : List Nat)
    (p : MachOPlan) (hvalid : ValidPlan p) :
    superBlobOk (emitSignedMachO H zeroDigest p) = true := by
  unfold superBlobOk emitSignedMachO
  dsimp only
  let doff := p.body.length
  let dsz := codesignSize doff p.ident.length
  let sig := emitCodesignBlob H zeroDigest p.body doff p.ident p.execBase p.execLimit
  have hread : ∀ k, readU32BE (p.body ++ sig) (doff + k) = readU32BE sig k := by
    intro k
    rw [readU32BE_append_right (by omega)]
    congr 1; omega
  let rest := emitCodeDirHeader doff p.ident.length p.execBase p.execLimit ++
      p.ident ++ [0] ++ emitPageHashes H zeroDigest p.body doff ++
      List.replicate (dsz - (emitSuperBlobHeader doff p.ident.length ++
        emitCodeDirHeader doff p.ident.length p.execBase p.execLimit ++
        p.ident ++ [0] ++ emitPageHashes H zeroDigest p.body doff).length) 0
  have hsigSplit : sig = emitSuperBlobHeader doff p.ident.length ++ rest := by
    unfold sig emitCodesignBlob rest
    dsimp only
    simp only [dsz, List.append_assoc]
  have hsb := superBlob_fields_valid doff p.ident.length rest hvalid.sb_fits_u32
  rcases hsb with ⟨h0, h4, h8, h12, h16⟩
  have hr0 : readU32BE (p.body ++ sig) doff = CSMAGIC_EMBEDDED_SIGNATURE := by
    simpa [hsigSplit] using (hread 0).trans (by simpa [← hsigSplit] using h0)
  have hr4 : readU32BE (p.body ++ sig) (doff + 4) = sbRawSize doff p.ident.length :=
    (hread 4).trans (by simpa [← hsigSplit] using h4)
  have hr8 : readU32BE (p.body ++ sig) (doff + 8) = CS_SUPERBLOB_COUNT :=
    (hread 8).trans (by simpa [← hsigSplit] using h8)
  have hr12 : readU32BE (p.body ++ sig) (doff + 12) = CSSLOT_CODEDIRECTORY :=
    (hread 12).trans (by simpa [← hsigSplit] using h12)
  have hr16 : readU32BE (p.body ++ sig) (doff + 16) = CS_SUPERBLOB_HDR_SIZE :=
    (hread 16).trans (by simpa [← hsigSplit] using h16)
  change
    ((readU32BE (p.body ++ sig) doff == CSMAGIC_EMBEDDED_SIGNATURE) &&
     decide (readU32BE (p.body ++ sig) (doff + 4) ≤ dsz) &&
     decide (1 ≤ readU32BE (p.body ++ sig) (doff + 8)) &&
     (readU32BE (p.body ++ sig) (doff + 12) == CSSLOT_CODEDIRECTORY) &&
     decide (CS_SUPERBLOB_HDR_SIZE ≤ readU32BE (p.body ++ sig) (doff + 16)) &&
     decide (doff + readU32BE (p.body ++ sig) (doff + 16) + CS_CD_HDR_SIZE ≤ doff + dsz)) = true
  rw [hr0, hr4, hr8, hr12, hr16]
  have hsbLe := sbRawSize_le_codesignSize doff p.ident.length
  have hmin := codesignSize_ge_min doff p.ident.length
  simp only [Bool.and_eq_true, decide_eq_true_eq, CS_SUPERBLOB_COUNT,
    beq_self_eq_true, Nat.le_refl, decide_true, Bool.true_and, Bool.and_true]
  exact ⟨hsbLe, by omega⟩

/-- Structural lemma: Stage 3 (`codeDirMetaOk`) holds for every emitted signed Mach-O. -/
theorem emitSignedMachO_codeDirMetaOk (H : HashFn) (zeroDigest : List Nat)
    (p : MachOPlan) (hvalid : ValidPlan p) :
    codeDirMetaOk (emitSignedMachO H zeroDigest p) = true := by
  unfold codeDirMetaOk emitSignedMachO
  dsimp only
  let doff := p.body.length
  let dsz := codesignSize doff p.ident.length
  let sig := emitCodesignBlob H zeroDigest p.body doff p.ident p.execBase p.execLimit
  let cdTail : List Nat :=
    p.ident ++ [0] ++ emitPageHashes H zeroDigest p.body doff ++
    List.replicate (dsz - (emitSuperBlobHeader doff p.ident.length ++
      emitCodeDirHeader doff p.ident.length p.execBase p.execLimit ++
      p.ident ++ [0] ++ emitPageHashes H zeroDigest p.body doff).length) 0
  let cdBlob : List Nat := emitCodeDirHeader doff p.ident.length p.execBase p.execLimit ++ cdTail
  have hsigSplit : sig = emitSuperBlobHeader doff p.ident.length ++ cdBlob := by
    unfold sig emitCodesignBlob
    dsimp only
    simp only [cdBlob, cdTail, dsz, List.append_assoc]
  have hr16 : readU32BE (p.body ++ sig) (doff + 16) = CS_SUPERBLOB_HDR_SIZE := by
    rw [readU32BE_append_right (by omega)]
    have hsub : doff + 16 - doff = 16 := by omega
    rw [hsub, hsigSplit]
    exact (superBlob_fields_valid doff p.ident.length cdBlob hvalid.sb_fits_u32).2.2.2.2
  have himgSplit : p.body ++ sig = (p.body ++ emitSuperBlobHeader doff p.ident.length) ++ cdBlob := by
    rw [hsigSplit, List.append_assoc]
  have hpreLen : (p.body ++ emitSuperBlobHeader doff p.ident.length).length =
      doff + CS_SUPERBLOB_HDR_SIZE := by
    rw [List.length_append, emitSuperBlobHeader_length]
  have hcdRead : ∀ k, readU32BE (p.body ++ sig) (doff + CS_SUPERBLOB_HDR_SIZE + k) = readU32BE cdBlob k := by
    intro k
    rw [himgSplit, readU32BE_append_right (by omega)]
    congr 1; omega
  have hcdByte : ∀ k, getByte (p.body ++ sig) (doff + CS_SUPERBLOB_HDR_SIZE + k) = getByte cdBlob k := by
    intro k
    rw [himgSplit, getByte_append_right (by omega)]
    congr 1; omega
  have hcd := codeDir_fields_valid doff p.ident.length p.execBase p.execLimit cdTail
    hvalid.sb_fits_u32 hvalid.code_limit_fits_u32
  rcases hcd with ⟨hc0, hc4, hc8, hc12, hc16, hc20, hc24, hc28, hc32, hc36, hc37, hc38, hc39⟩
  change
    ((readU32BE (p.body ++ sig) (doff + readU32BE (p.body ++ sig) (doff + 16)) == CSMAGIC_CODEDIRECTORY) &&
     decide (CS_CD_HDR_SIZE ≤ readU32BE (p.body ++ sig) (doff + readU32BE (p.body ++ sig) (doff + 16) + 4)) &&
     decide (doff + readU32BE (p.body ++ sig) (doff + 16) +
       readU32BE (p.body ++ sig) (doff + readU32BE (p.body ++ sig) (doff + 16) + 4) ≤ doff + dsz) &&
     (readU32BE (p.body ++ sig) (doff + readU32BE (p.body ++ sig) (doff + 16) + 8) == CS_CD_VERSION) &&
     (readU32BE (p.body ++ sig) (doff + readU32BE (p.body ++ sig) (doff + 16) + 12) == CS_FLAGS_ADHOC_LINKER) &&
     (readU32BE (p.body ++ sig) (doff + readU32BE (p.body ++ sig) (doff + 16) + 20) == CS_CD_HDR_SIZE) &&
     (readU32BE (p.body ++ sig) (doff + readU32BE (p.body ++ sig) (doff + 16) + 24) == 0) &&
     (readU32BE (p.body ++ sig) (doff + readU32BE (p.body ++ sig) (doff + 16) + 28) == codesignSlots doff) &&
     (readU32BE (p.body ++ sig) (doff + readU32BE (p.body ++ sig) (doff + 16) + 32) == doff) &&
     (getByte (p.body ++ sig) (doff + readU32BE (p.body ++ sig) (doff + 16) + 36) == CS_SHA256_LEN) &&
     (getByte (p.body ++ sig) (doff + readU32BE (p.body ++ sig) (doff + 16) + 37) == CS_HASHTYPE_SHA256) &&
     (getByte (p.body ++ sig) (doff + readU32BE (p.body ++ sig) (doff + 16) + 38) == 0) &&
     (getByte (p.body ++ sig) (doff + readU32BE (p.body ++ sig) (doff + 16) + 39) == CS_PAGE_SHIFT) &&
     decide (readU32BE (p.body ++ sig) (doff + readU32BE (p.body ++ sig) (doff + 16) + 16) +
       readU32BE (p.body ++ sig) (doff + readU32BE (p.body ++ sig) (doff + 16) + 28) * CS_SHA256_LEN ≤
       readU32BE (p.body ++ sig) (doff + readU32BE (p.body ++ sig) (doff + 16) + 4))) = true
  rw [hr16]
  have hcd0 : readU32BE (p.body ++ sig) (doff + CS_SUPERBLOB_HDR_SIZE) = CSMAGIC_CODEDIRECTORY := by
    simpa using (hcdRead 0).trans hc0
  rw [hcd0, (hcdRead 4).trans hc4, (hcdRead 8).trans hc8, (hcdRead 12).trans hc12,
      (hcdRead 16).trans hc16, (hcdRead 20).trans hc20, (hcdRead 24).trans hc24,
      (hcdRead 28).trans hc28, (hcdRead 32).trans hc32,
      (hcdByte 36).trans hc36, (hcdByte 37).trans hc37,
      (hcdByte 38).trans hc38, (hcdByte 39).trans hc39]
  have hsbLe := sbRawSize_le_codesignSize doff p.ident.length
  have hcdB1 : CS_CD_HDR_SIZE ≤ cdRawSize doff p.ident.length := cdRawSize_ge_hdr doff p.ident.length
  have hcdB2 : doff + CS_SUPERBLOB_HDR_SIZE + cdRawSize doff p.ident.length ≤ doff + dsz := by
    unfold sbRawSize at hsbLe; omega
  have hcdB3 :
      CS_CD_HDR_SIZE + (p.ident.length + 1) + codesignSlots doff * CS_SHA256_LEN ≤
        cdRawSize doff p.ident.length := by
    unfold cdRawSize
    rw [Nat.mul_comm]
    omega
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_true, true_and]
  exact ⟨⟨hcdB1, hcdB2⟩, hcdB3⟩

/-- **Main End-to-End Soundness Theorem**:
    For ANY valid arm64 or x86_64 `MachOPlan`, ANY SHA-256-compatible `HashFn` `H`,
    and matching `zeroDigest = H (List.replicate 4096 0)`, the emitted signed Mach-O
    image passes every structural and per-page hash check in `verifySignedImage`. -/
theorem emitSignedMachO_sound (H : HashFn) (hspec : HashSpec H) (zeroDigest : List Nat)
    (hzero : zeroDigest = H (List.replicate CS_PAGE_SIZE 0))
    (p : MachOPlan) (hvalid : ValidPlan p) :
    verifySignedImage H (emitSignedMachO H zeroDigest p) = true := by
  unfold verifySignedImage
  rw [emitSignedMachO_outerOk H hspec zeroDigest hzero p hvalid,
      emitSignedMachO_superBlobOk H zeroDigest p hvalid,
      emitSignedMachO_codeDirMetaOk H zeroDigest p hvalid]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold emitSignedMachO
  dsimp only
  let doff := p.body.length
  let dsz := codesignSize doff p.ident.length
  let sig := emitCodesignBlob H zeroDigest p.body doff p.ident p.execBase p.execLimit
  let cdTail : List Nat :=
    p.ident ++ [0] ++ emitPageHashes H zeroDigest p.body doff ++
    List.replicate (dsz - (emitSuperBlobHeader doff p.ident.length ++
      emitCodeDirHeader doff p.ident.length p.execBase p.execLimit ++
      p.ident ++ [0] ++ emitPageHashes H zeroDigest p.body doff).length) 0
  let cdBlob : List Nat := emitCodeDirHeader doff p.ident.length p.execBase p.execLimit ++ cdTail
  have hsigSplit : sig = emitSuperBlobHeader doff p.ident.length ++ cdBlob := by
    unfold sig emitCodesignBlob
    dsimp only
    simp only [cdBlob, cdTail, dsz, List.append_assoc]
  have hr16 : readU32BE (p.body ++ sig) (doff + 16) = CS_SUPERBLOB_HDR_SIZE := by
    rw [readU32BE_append_right (by omega)]
    have hsub : doff + 16 - doff = 16 := by omega
    rw [hsub, hsigSplit]
    exact (superBlob_fields_valid doff p.ident.length cdBlob hvalid.sb_fits_u32).2.2.2.2
  have himgSplit : p.body ++ sig = (p.body ++ emitSuperBlobHeader doff p.ident.length) ++ cdBlob := by
    rw [hsigSplit, List.append_assoc]
  have hpreLen : (p.body ++ emitSuperBlobHeader doff p.ident.length).length =
      doff + CS_SUPERBLOB_HDR_SIZE := by
    rw [List.length_append, emitSuperBlobHeader_length]
  have hcd := codeDir_fields_valid doff p.ident.length p.execBase p.execLimit cdTail
    hvalid.sb_fits_u32 hvalid.code_limit_fits_u32
  have hcd16 : readU32BE (p.body ++ sig) (doff + CS_SUPERBLOB_HDR_SIZE + 16) =
      CS_CD_HDR_SIZE + (p.ident.length + 1) := by
    rw [himgSplit, readU32BE_append_right (by omega)]
    have hsub : doff + CS_SUPERBLOB_HDR_SIZE + 16 - (doff + CS_SUPERBLOB_HDR_SIZE) = 16 := by omega
    rw [hpreLen, hsub]
    exact hcd.2.2.2.2.1
  have hcd28 : readU32BE (p.body ++ sig) (doff + CS_SUPERBLOB_HDR_SIZE + 28) =
      codesignSlots doff := by
    rw [himgSplit, readU32BE_append_right (by omega)]
    have hsub : doff + CS_SUPERBLOB_HDR_SIZE + 28 - (doff + CS_SUPERBLOB_HDR_SIZE) = 28 := by omega
    rw [hpreLen, hsub]
    exact hcd.2.2.2.2.2.2.2.1
  change
    verifyPageHashesAux H (p.body ++ sig) doff
      (doff + readU32BE (p.body ++ sig) (doff + 16) +
        readU32BE (p.body ++ sig) (doff + readU32BE (p.body ++ sig) (doff + 16) + 16))
      0 (readU32BE (p.body ++ sig) (doff + readU32BE (p.body ++ sig) (doff + 16) + 28)) = true
  rw [hr16, hcd16, hcd28, verifyPageHashesAux_iff]
  intro k hk
  simp only [Nat.zero_add]
  have hpageEq := pageSlice_append_sig (body := p.body) (sig := sig) (Nat.le_refl doff) hk
  rw [hpageEq]
  let hashPrefix : List Nat :=
    p.body ++ emitSuperBlobHeader doff p.ident.length ++
    emitCodeDirHeader doff p.ident.length p.execBase p.execLimit ++
    p.ident ++ [0]
  let hashPad : List Nat :=
    List.replicate (dsz - (emitSuperBlobHeader doff p.ident.length ++
      emitCodeDirHeader doff p.ident.length p.execBase p.execLimit ++
      p.ident ++ [0] ++ emitPageHashes H zeroDigest p.body doff).length) 0
  have hfullSplit :
      p.body ++ sig = hashPrefix ++ emitPageHashes H zeroDigest p.body doff ++ hashPad := by
    unfold sig emitCodesignBlob
    dsimp only
    simp only [hashPrefix, hashPad, dsz, List.append_assoc]
  have hhpLen : hashPrefix.length =
      doff + CS_SUPERBLOB_HDR_SIZE + (CS_CD_HDR_SIZE + (p.ident.length + 1)) := by
    simp only [hashPrefix, List.length_append, List.length_singleton,
      emitSuperBlobHeader_length, emitCodeDirHeader_length]
    omega
  rw [hfullSplit, List.append_assoc, sliceRange_append_right (by omega)]
  have hsub :
      doff + CS_SUPERBLOB_HDR_SIZE + (CS_CD_HDR_SIZE + (p.ident.length + 1)) +
        k * CS_SHA256_LEN - hashPrefix.length = k * CS_SHA256_LEN := by
    omega
  rw [hsub]
  have hhashesLen : (emitPageHashes H zeroDigest p.body doff).length =
      codesignSlots doff * CS_SHA256_LEN :=
    emitPageHashes_length H hspec zeroDigest hzero p.body doff
  have hfit : k * CS_SHA256_LEN + CS_SHA256_LEN ≤ (emitPageHashes H zeroDigest p.body doff).length := by
    rw [hhashesLen]
    have hk1 : k + 1 ≤ codesignSlots doff := hk
    have hmul := Nat.mul_le_mul_right CS_SHA256_LEN hk1
    rw [Nat.add_mul, Nat.one_mul] at hmul
    exact hmul
  rw [sliceRange_append_left hfit]
  exact emitPageHashes_slot H hspec zeroDigest hzero p.body doff k hk

/-- **Determinism Theorem**: identical inputs produce bit-for-bit identical signed Mach-O images
    (zero timestamps, zero randomness, zero Xcode toolchain variance). -/
theorem emitSignedMachO_deterministic (H : HashFn) (zeroDigest : List Nat) (p1 p2 : MachOPlan)
    (heq : p1 = p2) :
    emitSignedMachO H zeroDigest p1 = emitSignedMachO H zeroDigest p2 := by
  rw [heq]

/-! ## Section 6: General Tamper Detection Theorems -/

/-- Set a single byte in a `List Nat` at index `idx` to `val`. -/
def setByte (bs : List Nat) (idx val : Nat) : List Nat :=
  bs.set idx val

theorem setByte_length (bs : List Nat) (idx val : Nat) :
    (setByte bs idx val).length = bs.length :=
  List.length_set

theorem getByte_setByte_same {bs : List Nat} {idx val : Nat} (hi : idx < bs.length) :
    getByte (setByte bs idx val) idx = val := by
  rw [getByte_eq_getElemD]
  unfold setByte
  simp [List.getElem?_set_self hi]

theorem getByte_setByte_ne {bs : List Nat} {idx j val : Nat} (hne : idx ≠ j) :
    getByte (setByte bs idx val) j = getByte bs j := by
  rw [getByte_eq_getElemD, getByte_eq_getElemD]
  unfold setByte
  rw [List.getElem?_set_ne hne]

/-- Modifying a byte at `idx < off` leaves any slice starting at `off` untouched. -/
theorem sliceRange_setByte_disjoint {bs : List Nat} {idx val off len : Nat} (hdisj : idx < off) :
    sliceRange (setByte bs idx val) off len = sliceRange bs off len := by
  unfold sliceRange setByte
  have hdrop : (bs.set idx val).drop off = bs.drop off := by
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_drop, List.getElem?_drop, List.getElem?_set_ne (by omega)]
  rw [hdrop]

/-- Extract `slots = codesignSlots m.dataoff` from `codeDirMetaOk m = true`. -/
theorem codeDirMetaOk_slots {m : SignedMachO} (h : codeDirMetaOk m = true) :
    readU32BE m.img (m.dataoff + readU32BE m.img (m.dataoff + 16) + 28) =
      codesignSlots m.dataoff := by
  unfold codeDirMetaOk at h
  dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.2

/-- **General Code-Tamper Detection Theorem**:
    If `m` is a verified signed Mach-O image, and an attacker modifies a byte at `idx < m.dataoff`
    (changing page `p = idx / CS_PAGE_SIZE`) such that `H` does not collide between the original
    page `p` and the tampered page `p`, then `verifySignedImage H` REJECTS the tampered image. -/
theorem tamper_code_byte_rejected (H : HashFn) (m : SignedMachO)
    (idx val : Nat) (hidx : idx < m.dataoff)
    (hvalid : verifySignedImage H m = true)
    (hnoColl :
      H (pageSlice (setByte m.img idx val) m.dataoff (idx / CS_PAGE_SIZE)) ≠
        H (pageSlice m.img m.dataoff (idx / CS_PAGE_SIZE))) :
    verifySignedImage H { m with img := setByte m.img idx val } = false := by
  cases hres : verifySignedImage H { m with img := setByte m.img idx val } with
  | false => rfl
  | true =>
    exfalso
    have hslotLt : idx / CS_PAGE_SIZE < codesignSlots m.dataoff := by
      unfold codesignSlots CS_PAGE_SIZE
      omega
    have hreadSig : ∀ off, m.dataoff ≤ off →
        readU32BE (setByte m.img idx val) off = readU32BE m.img off := by
      intro off hoff
      unfold readU32BE
      rw [getByte_setByte_ne (by omega), getByte_setByte_ne (by omega),
          getByte_setByte_ne (by omega), getByte_setByte_ne (by omega)]
    unfold verifySignedImage at hvalid hres
    cases ho1 : outerOk m <;>
      simp only [ho1, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hvalid
    cases hs1 : superBlobOk m <;>
      simp only [hs1, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hvalid
    cases hm1 : codeDirMetaOk m <;>
      simp only [hm1, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hvalid
    cases ho2 : outerOk { m with img := setByte m.img idx val } <;>
      simp only [ho2, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hres
    cases hs2 : superBlobOk { m with img := setByte m.img idx val } <;>
      simp only [hs2, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hres
    cases hm2 : codeDirMetaOk { m with img := setByte m.img idx val } <;>
      simp only [hm2, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hres
    rw [verifyPageHashesAux_iff] at hvalid hres
    have hslotsEq :
        readU32BE m.img (m.dataoff + readU32BE m.img (m.dataoff + 16) + 28) =
          codesignSlots m.dataoff :=
      codeDirMetaOk_slots hm1
    have hslot0Eq :
        readU32BE (setByte m.img idx val) (m.dataoff + 16) =
          readU32BE m.img (m.dataoff + 16) :=
      hreadSig (m.dataoff + 16) (by omega)
    have hslotsEq2 :
        readU32BE (setByte m.img idx val)
            (m.dataoff + readU32BE (setByte m.img idx val) (m.dataoff + 16) + 28) =
          codesignSlots m.dataoff := by
      rw [hslot0Eq, hreadSig _ (by omega)]
      exact hslotsEq
    have h1 := hvalid (idx / CS_PAGE_SIZE) (by rw [hslotsEq]; exact hslotLt)
    have h2 := hres (idx / CS_PAGE_SIZE) (by rw [hslotsEq2]; exact hslotLt)
    rw [hslot0Eq] at h2
    rw [hreadSig (m.dataoff + readU32BE m.img (m.dataoff + 16) + 16) (by omega)] at h2
    have hsameSlice :
        sliceRange (setByte m.img idx val)
            (m.dataoff + readU32BE m.img (m.dataoff + 16) +
              readU32BE m.img (m.dataoff + readU32BE m.img (m.dataoff + 16) + 16) +
              (0 + idx / CS_PAGE_SIZE) * CS_SHA256_LEN) CS_SHA256_LEN =
          sliceRange m.img
            (m.dataoff + readU32BE m.img (m.dataoff + 16) +
              readU32BE m.img (m.dataoff + readU32BE m.img (m.dataoff + 16) + 16) +
              (0 + idx / CS_PAGE_SIZE) * CS_SHA256_LEN) CS_SHA256_LEN :=
      sliceRange_setByte_disjoint (by omega)
    rw [hsameSlice] at h2
    have heqH :
        H (pageSlice (setByte m.img idx val) m.dataoff (idx / CS_PAGE_SIZE)) =
          H (pageSlice m.img m.dataoff (idx / CS_PAGE_SIZE)) := by
      simpa [Nat.zero_add] using h2.symm.trans h1
    exact hnoColl heqH

/-- **General Signature-Hash-Table Tamper Detection Theorem**:
    If a byte inside slot `slot`'s 32-byte digest in the embedded CodeDirectory hash table
    is flipped to a different byte value, `verifySignedImage H` REJECTS the tampered image. -/
theorem tamper_hash_slot_rejected (H : HashFn) (hspec : HashSpec H) (zeroDigest : List Nat)
    (hzero : zeroDigest = H (List.replicate CS_PAGE_SIZE 0))
    (p : MachOPlan) (hvalid : ValidPlan p)
    (slot byteOff newByte : Nat)
    (hslot : slot < codesignSlots p.body.length)
    (hbo : byteOff < CS_SHA256_LEN)
    (hne : newByte ≠ getByte (H (pageSlice p.body p.body.length slot)) byteOff) :
    let m := emitSignedMachO H zeroDigest p
    let hashTableOff :=
      m.dataoff + CS_SUPERBLOB_HDR_SIZE + CS_CD_HDR_SIZE + (p.ident.length + 1)
    let tamperIdx := hashTableOff + slot * CS_SHA256_LEN + byteOff
    verifySignedImage H { m with img := setByte m.img tamperIdx newByte } = false := by
  intro m hashTableOff tamperIdx
  cases hres : verifySignedImage H { m with img := setByte m.img tamperIdx newByte } with
  | false => rfl
  | true =>
    exfalso
    have htamperGe : m.dataoff + CS_SUPERBLOB_HDR_SIZE + CS_CD_HDR_SIZE ≤ tamperIdx := by
      dsimp only [tamperIdx, hashTableOff]; omega
    have hreadHdr : ∀ off, off + 4 ≤ m.dataoff + CS_SUPERBLOB_HDR_SIZE + CS_CD_HDR_SIZE →
        readU32BE (setByte m.img tamperIdx newByte) off = readU32BE m.img off := by
      intro off hoff
      unfold readU32BE
      rw [getByte_setByte_ne (by omega), getByte_setByte_ne (by omega),
          getByte_setByte_ne (by omega), getByte_setByte_ne (by omega)]
    have hpageSame :
        pageSlice (setByte m.img tamperIdx newByte) m.dataoff slot =
          pageSlice p.body p.body.length slot := by
      have h1 : pageSlice (setByte m.img tamperIdx newByte) m.dataoff slot =
          pageSlice m.img m.dataoff slot := by
        unfold pageSlice sliceRange
        have hend := page_end_le_codeLimit hslot
        apply List.ext_getElem?
        intro j
        by_cases hj : j < pageLen m.dataoff slot
        · rw [List.getElem?_take_of_lt hj, List.getElem?_take_of_lt hj,
              List.getElem?_drop, List.getElem?_drop]
          unfold setByte
          have hneIdx : tamperIdx ≠ slot * CS_PAGE_SIZE + j := by
            have hdoff : m.dataoff = p.body.length := rfl
            rw [hdoff] at hj
            omega
          rw [List.getElem?_set_ne hneIdx]
        · have hge1 : (((setByte m.img tamperIdx newByte).drop (slot * CS_PAGE_SIZE)).take
              (pageLen m.dataoff slot)).length ≤ j := by
            simp only [List.length_take]; omega
          have hge2 : ((m.img.drop (slot * CS_PAGE_SIZE)).take
              (pageLen m.dataoff slot)).length ≤ j := by
            simp only [List.length_take]; omega
          rw [List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
      rw [h1]
      dsimp only [m, emitSignedMachO]
      exact pageSlice_append_sig (Nat.le_refl _) hslot
    let padLen := codesignSize p.body.length p.ident.length -
      (emitSuperBlobHeader p.body.length p.ident.length ++
       emitCodeDirHeader p.body.length p.ident.length p.execBase p.execLimit ++
       p.ident ++ [0] ++ emitPageHashes H zeroDigest p.body p.body.length).length
    let cdTail := p.ident ++ [0] ++ emitPageHashes H zeroDigest p.body p.body.length ++
      List.replicate padLen 0
    let sbTail := emitCodeDirHeader p.body.length p.ident.length p.execBase p.execLimit ++ cdTail
    have hsb16 : readU32BE m.img (m.dataoff + 16) = CS_SUPERBLOB_HDR_SIZE := by
      have hsb := superBlob_fields_valid p.body.length p.ident.length sbTail hvalid.sb_fits_u32
      dsimp only [m, emitSignedMachO]
      rw [readU32BE_append_right (by omega)]
      have hsub : p.body.length + 16 - p.body.length = 16 := by omega
      rw [hsub]
      have hsigEq : emitCodesignBlob H zeroDigest p.body p.body.length p.ident p.execBase p.execLimit =
          emitSuperBlobHeader p.body.length p.ident.length ++ sbTail := by
        unfold emitCodesignBlob sbTail cdTail padLen; dsimp only; simp only [List.append_assoc]
      rw [hsigEq]
      exact hsb.2.2.2.2
    have hcdSplit :
        p.body ++ emitCodesignBlob H zeroDigest p.body p.body.length p.ident p.execBase p.execLimit =
        (p.body ++ emitSuperBlobHeader p.body.length p.ident.length) ++
        (emitCodeDirHeader p.body.length p.ident.length p.execBase p.execLimit ++ cdTail) := by
      unfold emitCodesignBlob cdTail padLen; dsimp only; simp only [List.append_assoc]
    have hcd16 : readU32BE m.img (m.dataoff + CS_SUPERBLOB_HDR_SIZE + 16) =
        CS_CD_HDR_SIZE + (p.ident.length + 1) := by
      have hcd := codeDir_fields_valid p.body.length p.ident.length p.execBase p.execLimit cdTail
        hvalid.sb_fits_u32 hvalid.code_limit_fits_u32
      dsimp only [m, emitSignedMachO]
      rw [hcdSplit, readU32BE_append_right (by simp [emitSuperBlobHeader_length])]
      have hsub : p.body.length + CS_SUPERBLOB_HDR_SIZE + 16 -
          (p.body ++ emitSuperBlobHeader p.body.length p.ident.length).length = 16 := by
        simp [emitSuperBlobHeader_length]
      rw [hsub]
      exact hcd.2.2.2.2.1
    have hcd28 : readU32BE m.img (m.dataoff + CS_SUPERBLOB_HDR_SIZE + 28) =
        codesignSlots p.body.length := by
      have hcd := codeDir_fields_valid p.body.length p.ident.length p.execBase p.execLimit cdTail
        hvalid.sb_fits_u32 hvalid.code_limit_fits_u32
      dsimp only [m, emitSignedMachO]
      rw [hcdSplit, readU32BE_append_right (by simp [emitSuperBlobHeader_length])]
      have hsub : p.body.length + CS_SUPERBLOB_HDR_SIZE + 28 -
          (p.body ++ emitSuperBlobHeader p.body.length p.ident.length).length = 28 := by
        simp [emitSuperBlobHeader_length]
      rw [hsub]
      exact hcd.2.2.2.2.2.2.2.1
    unfold verifySignedImage at hres
    cases ho : outerOk { m with img := setByte m.img tamperIdx newByte } <;>
      simp only [ho, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hres
    cases hs : superBlobOk { m with img := setByte m.img tamperIdx newByte } <;>
      simp only [hs, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hres
    cases hm : codeDirMetaOk { m with img := setByte m.img tamperIdx newByte } <;>
      simp only [hm, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hres
    rw [verifyPageHashesAux_iff] at hres
    have h16t : readU32BE (setByte m.img tamperIdx newByte) (m.dataoff + 16) =
        CS_SUPERBLOB_HDR_SIZE := by
      rw [hreadHdr _ (by unfold CS_SUPERBLOB_HDR_SIZE CS_CD_HDR_SIZE; omega), hsb16]
    have hcd16t : readU32BE (setByte m.img tamperIdx newByte)
        (m.dataoff + CS_SUPERBLOB_HDR_SIZE + 16) = CS_CD_HDR_SIZE + (p.ident.length + 1) := by
      rw [hreadHdr _ (by unfold CS_SUPERBLOB_HDR_SIZE CS_CD_HDR_SIZE; omega), hcd16]
    have hcd28t : readU32BE (setByte m.img tamperIdx newByte)
        (m.dataoff + CS_SUPERBLOB_HDR_SIZE + 28) = codesignSlots p.body.length := by
      rw [hreadHdr _ (by unfold CS_SUPERBLOB_HDR_SIZE CS_CD_HDR_SIZE; omega), hcd28]
    rw [h16t, hcd16t, hcd28t] at hres
    have hslotEq := hres slot hslot
    simp only [Nat.zero_add] at hslotEq
    rw [hpageSame] at hslotEq
    have hgb := congrArg (fun xs => getByte xs byteOff) hslotEq
    rw [getByte_sliceRange hbo] at hgb
    have htamperInBounds : tamperIdx < m.img.length := by
      dsimp only [m, emitSignedMachO, tamperIdx, hashTableOff]
      rw [List.length_append, emitCodesignBlob_length H hspec zeroDigest hzero]
      have hsbLe := sbRawSize_le_codesignSize p.body.length p.ident.length
      unfold sbRawSize cdRawSize at hsbLe
      have hmul : (slot + 1) * CS_SHA256_LEN ≤ codesignSlots p.body.length * CS_SHA256_LEN :=
        Nat.mul_le_mul_right CS_SHA256_LEN hslot
      rw [Nat.add_mul, Nat.one_mul] at hmul
      rw [Nat.mul_comm CS_SHA256_LEN] at hsbLe
      omega
    have hidxEq :
        m.dataoff + CS_SUPERBLOB_HDR_SIZE + (CS_CD_HDR_SIZE + (p.ident.length + 1)) +
          slot * CS_SHA256_LEN + byteOff = tamperIdx := by
      dsimp only [tamperIdx, hashTableOff]; omega
    rw [hidxEq, getByte_setByte_same htamperInBounds] at hgb
    exact hne hgb

/-! ## Section 7: Concrete Executable Witnesses (`arm64` & `x86_64`) & Negative Counterexamples -/

section ExecutableWitnesses
set_option maxRecDepth 4096

/-- Fast deterministic 32-byte digest function for executable kernel witnesses (`decide`/`rfl`). -/
def toyHash32 (msg : List Nat) : List Nat :=
  let s1 := msg.foldl (fun acc b => (acc * 31 + b + 7) % 256) 17
  let s2 := msg.foldl (fun acc b => (acc + b * 13 + 3) % 256) 42
  let lenMod := msg.length % 256
  (List.range CS_SHA256_LEN).map (fun i => (s1 + s2 * (i + 1) + lenMod + i * 19) % 256)

theorem toyHash32_spec : HashSpec toyHash32 where
  len_eq msg := by
    simp [toyHash32]
  byte_bound msg b hb := by
    simp only [toyHash32, List.mem_map, List.mem_range] at hb
    rcases hb with ⟨i, _, rfl⟩
    omega

/-- Concrete `arm64` Mach-O 64 witness plan (16-byte aligned executable body, `CPU_TYPE_ARM64`,
    `ident = "zed"`). -/
def witnessArm64Plan : MachOPlan :=
  { arch := .arm64
    body := [0xCF, 0xFA, 0xED, 0xFE, 0x0C, 0x00, 0x00, 0x01,
             0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00]
    ident := [122, 101, 100] -- "zed"
    execBase := 0
    execLimit := 16 }

/-- Concrete `x86_64` Mach-O 64 witness plan (16-byte aligned executable body, `CPU_TYPE_X86_64`,
    `ident = "x64"`). -/
def witnessX64Plan : MachOPlan :=
  { arch := .x86_64
    body := [0xCF, 0xFA, 0xED, 0xFE, 0x07, 0x00, 0x00, 0x01,
             0x03, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00]
    ident := [120, 54, 52] -- "x64"
    execBase := 0
    execLimit := 16 }

/-- Dummy zero-page digest for sub-4 KiB executable witnesses (never triggered when `page.length < 4096`). -/
def dummyZeroDigest : List Nat := List.replicate CS_SHA256_LEN 0

def witnessArm64Signed : SignedMachO :=
  emitSignedMachO toyHash32 dummyZeroDigest witnessArm64Plan

def witnessX64Signed : SignedMachO :=
  emitSignedMachO toyHash32 dummyZeroDigest witnessX64Plan

/-- Concrete witness 1: `arm64` 16 KiB VM page sizing (`4` CodeDirectory slots, `256`-byte aligned
    signature) and `x86_64` 4 KiB VM page sizing (`1` slot, `160`-byte aligned signature). -/
theorem witness_arch_vm_page_sizing :
    codesignSlots (1 * MachOArch.arm64.vmPageSize) = 4 ∧
    codesignSize (1 * MachOArch.arm64.vmPageSize) 7 = 256 ∧
    codesignSlots (1 * MachOArch.x86_64.vmPageSize) = 1 ∧
    codesignSize (1 * MachOArch.x86_64.vmPageSize) 7 = 160 := by
  decide

/-- Concrete witness 2: `arm64` emitted Mach-O passes full structural + page-hash verification
    by direct kernel reduction (`decide`). -/
theorem witness_arm64_verified :
    verifySignedImage toyHash32 witnessArm64Signed = true := by
  decide

/-- Concrete witness 3: `x86_64` emitted Mach-O passes full structural + page-hash verification
    by direct kernel reduction (`decide`). -/
theorem witness_x64_verified :
    verifySignedImage toyHash32 witnessX64Signed = true := by
  decide

/-- Concrete witness 4: State machine `emitRun` on `witnessArm64Plan` reaches `.paddedFinal`
    in `4 + 1 = 5` steps with the exact same bytes as `emitCodesignBlob`. -/
theorem witness_arm64_state_machine_exact :
    let stF := emitRun toyHash32 dummyZeroDigest 5
      { plan := witnessArm64Plan, phase := .init, sigBuf := [] }
    stF.phase = .paddedFinal ∧
    stF.sigBuf = emitCodesignBlob toyHash32 dummyZeroDigest witnessArm64Plan.body 16
      witnessArm64Plan.ident 0 16 := by
  decide

/-- Concrete witness 5: Exact wire fields (`CSMAGIC_EMBEDDED_SIGNATURE`, `CSMAGIC_CODEDIRECTORY`,
    `CS_CD_VERSION`, `CS_FLAGS_ADHOC_LINKER`, `CS_PAGE_SHIFT`) in `witnessArm64Signed`. -/
theorem witness_arm64_wire_fields :
    readU32BE witnessArm64Signed.img 16 = CSMAGIC_EMBEDDED_SIGNATURE ∧
    readU32BE witnessArm64Signed.img 36 = CSMAGIC_CODEDIRECTORY ∧
    readU32BE witnessArm64Signed.img 44 = CS_CD_VERSION ∧
    readU32BE witnessArm64Signed.img 48 = CS_FLAGS_ADHOC_LINKER ∧
    getByte witnessArm64Signed.img 75 = CS_PAGE_SHIFT := by
  decide

/-! ### Negative Counterexample Theorems -/

/-- Counterexample 1: Flipping a single byte in `__TEXT` (offset 10) is rejected. -/
theorem counterexample_tampered_text_byte_rejected :
    verifySignedImage toyHash32
      { witnessArm64Signed with img := setByte witnessArm64Signed.img 10 0xFF } = false := by
  decide

/-- Counterexample 2: Corrupting `CSMAGIC_EMBEDDED_SIGNATURE` (`0xFADE0CC0` → `0xFADE0CC1`)
    is rejected. -/
theorem counterexample_bad_superblob_magic_rejected :
    verifySignedImage toyHash32
      { witnessArm64Signed with
        img := setByte witnessArm64Signed.img (witnessArm64Signed.dataoff + 3) 0xC1 } = false := by
  decide

/-- Counterexample 3: Clearing `CS_ADHOC` in `CodeDirectory.flags` (`0x00020002` → `0x00020000`)
    is rejected (macOS arm64 refuses to run non-adhoc unsigned binaries). -/
theorem counterexample_missing_adhoc_flag_rejected :
    verifySignedImage toyHash32
      { witnessArm64Signed with
        img := setByte witnessArm64Signed.img
          (witnessArm64Signed.dataoff + CS_SUPERBLOB_HDR_SIZE + 15) 0x00 } = false := by
  decide

/-- Counterexample 4: Truncating `nCodeSlots` from `1` to `0` is rejected. -/
theorem counterexample_truncated_slots_rejected :
    verifySignedImage toyHash32
      { witnessArm64Signed with
        img := setByte witnessArm64Signed.img
          (witnessArm64Signed.dataoff + CS_SUPERBLOB_HDR_SIZE + 31) 0x00 } = false := by
  decide

/-- Counterexample 5: Unaligned `datasize` (not divisible by 16) is rejected. -/
theorem counterexample_unaligned_datasize_rejected :
    verifySignedImage toyHash32
      { witnessX64Signed with datasize := witnessX64Signed.datasize - 4 } = false := by
  decide

/-- Counterexample 6: Wrong `pageSize` shift (`14` = 16 KiB instead of `12` = 4 KiB) is rejected. -/
theorem counterexample_wrong_page_shift_rejected :
    verifySignedImage toyHash32
      { witnessArm64Signed with
        img := setByte witnessArm64Signed.img
          (witnessArm64Signed.dataoff + CS_SUPERBLOB_HDR_SIZE + 39) 14 } = false := by
  decide

/-- Counterexample 7: Truncated image (`doff + dsz > img.length`) is rejected. -/
theorem counterexample_truncated_image_rejected :
    verifySignedImage toyHash32
      { witnessX64Signed with
        img := witnessX64Signed.img.take (witnessX64Signed.dataoff + 64) } = false := by
  decide

/-- Counterexample 8: Corrupting a byte inside the embedded SHA-256 page-hash slot is rejected. -/
theorem counterexample_corrupted_hash_slot_rejected :
    verifySignedImage toyHash32
      { witnessArm64Signed with
        img := setByte witnessArm64Signed.img
          (witnessArm64Signed.dataoff + CS_SUPERBLOB_HDR_SIZE + CS_CD_HDR_SIZE + 4)
          ((getByte witnessArm64Signed.img
            (witnessArm64Signed.dataoff + CS_SUPERBLOB_HDR_SIZE + CS_CD_HDR_SIZE + 4) + 1) % 256) } = false := by
  decide

end ExecutableWitnesses

end ZeroXcodeMachoAdhocCodesignSound
