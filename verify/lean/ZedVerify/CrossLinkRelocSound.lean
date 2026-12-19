/-
  Zero-Trust Lean 4 Proofs (`--trust=0 -DwarningAsError=true`):
  Zero-External-SDK 7-Target Cross-Linker Relocation & Code-Signature Arithmetic
  (`zed/backend/link/reloc_apply.zed`, `pe_coff_tables.zed`, `macho64_codesign.zed`):

  (1) x86_64 `R_X86_64_PC32` / `R_X86_64_PLT32` signed 32-bit PC-relative range bounds,
      two's-complement round-trip reconstruction, and overflow fail-closed check.
  (2) AArch64 `ADRP` (`PAGE21`: `((S+A) & ~0xFFF) - (P & ~0xFFF)`) + `ADD` (`PAGEOFF12`:
      `(S+A) & 0xFFF`) pair bit-field encoding & exact target address `(S+A)` reconstruction,
      8-byte aligned `LDST64_LO12`, and `CALL26` 26-bit word-aligned signed displacement.
  (3) PE32+ `IMAGE_REL_BASED_DIR64` base-relocation delta invariance (exact, composable,
      difference-preserving, mod-2^64, 4-byte aligned `.reloc` blocks) + Mach-O 4 KiB
      page-aligned `LC_CODE_SIGNATURE` CodeDirectory slot indexing bijection and hash-slot
      disjointness.
-/
namespace ZedVerify.CrossLinkRelocSound

/-! ## 1. x86_64 `R_X86_64_PC32` / `R_X86_64_PLT32` Signed 32-Bit PC-Relative Arithmetic -/

def i32Min : Int := -2147483648
def i32Max : Int := 2147483647
def i32SignBit : Nat := 2147483648
def u32Modulus : Nat := 4294967296
def u32ModulusInt : Int := 4294967296

def inI32Range (v : Int) : Bool :=
  decide (i32Min ≤ v ∧ v ≤ i32Max)

def encodeU32 (v : Int) : Nat :=
  (v % u32ModulusInt).toNat

def decodeI32 (w : Nat) : Int :=
  if w < i32SignBit then (w : Int) else (w : Int) - u32ModulusInt

def relocX64Pc32 (s a p : Int) : Option Nat :=
  if inI32Range (s + a - p) then some (encodeU32 (s + a - p)) else none

def relocX64Plt32 (s a p : Int) : Option Nat :=
  relocX64Pc32 s a p

theorem encodeU32_lt_modulus (v : Int) : encodeU32 v < u32Modulus := by
  unfold encodeU32 u32Modulus u32ModulusInt
  have h1 : 0 ≤ v % (4294967296 : Int) := Int.emod_nonneg v (by decide)
  have h2 : v % (4294967296 : Int) < (4294967296 : Int) := Int.emod_lt_of_pos v (by decide)
  omega

theorem decodeI32_encodeU32_exact (v : Int) (hlo : i32Min ≤ v) (hhi : v ≤ i32Max) :
    decodeI32 (encodeU32 v) = v := by
  unfold decodeI32 encodeU32 i32SignBit u32ModulusInt i32Min i32Max at *
  by_cases hneg : v < 0
  · have hmod : v % (4294967296 : Int) = v + 4294967296 := by omega
    rw [hmod]
    split <;> omega
  · have hmod : v % (4294967296 : Int) = v := by omega
    rw [hmod]
    split <;> omega

theorem x64_pc32_roundtrip (s a p : Int) (w : Nat) (h : relocX64Pc32 s a p = some w) :
    p + decodeI32 w = s + a := by
  unfold relocX64Pc32 inI32Range at h
  split at h
  · rename_i hrange
    simp only [decide_eq_true_eq] at hrange
    cases h
    rw [decodeI32_encodeU32_exact (s + a - p) hrange.1 hrange.2]
    omega
  · cases h

theorem x64_pc32_fail_closed_low (s a p : Int) (h : s + a - p < i32Min) :
    relocX64Pc32 s a p = none := by
  unfold relocX64Pc32 inI32Range i32Min at *
  have hfalse : decide (-2147483648 ≤ s + a - p ∧ s + a - p ≤ i32Max) = false := by
    simp only [decide_eq_false_iff_not]; omega
  rw [hfalse]; rfl

theorem x64_pc32_fail_closed_high (s a p : Int) (h : s + a - p > i32Max) :
    relocX64Pc32 s a p = none := by
  unfold relocX64Pc32 inI32Range i32Max at *
  have hfalse : decide (i32Min ≤ s + a - p ∧ s + a - p ≤ 2147483647) = false := by
    simp only [decide_eq_false_iff_not]; omega
  rw [hfalse]; rfl

theorem x64_pc32_iff_in_range (s a p : Int) :
    (relocX64Pc32 s a p).isSome = true ↔ i32Min ≤ s + a - p ∧ s + a - p ≤ i32Max := by
  unfold relocX64Pc32 inI32Range
  split
  · rename_i h
    simp only [decide_eq_true_eq] at h
    simp [h]
  · rename_i h
    simp only [decide_eq_true_eq] at h
    simp [h]

theorem x64_pc32_plt32_equiv (s a p : Int) :
    relocX64Plt32 s a p = relocX64Pc32 s a p := rfl

theorem x64_pc32_boundary_extremes :
    (relocX64Pc32 0 i32Min 0).isSome = true ∧
    (relocX64Pc32 0 i32Max 0).isSome = true ∧
    relocX64Pc32 0 (i32Min - 1) 0 = none ∧
    relocX64Pc32 0 (i32Max + 1) 0 = none := by
  decide

/-! ## 2. AArch64 `ADRP` (`PAGE21`) + `ADD` (`PAGEOFF12`) & `CALL26` Relocation Arithmetic -/

def page4k : Nat := 4096
def page4kInt : Int := 4096
def a64AdrpImmLimit : Int := 1048576
def a64AdrpModInt : Int := 2097152
def a64Branch26Limit : Int := 134217728
def a64Branch26Mod : Nat := 67108864
def a64Branch26ModInt : Int := 67108864
def a64Branch26Half : Nat := 33554432

/-- 4 KiB page base (`x & ~0xFFF`) matching `reloc_apply.zed:page_of`. -/
def pageOf (x : Int) : Int :=
  x - (x % page4kInt)

/-- 12-bit page offset (`x & 0xFFF`). -/
def pageOff12 (x : Int) : Nat :=
  (x % page4kInt).toNat

/-- Signed page-aligned delta `((S+A) & ~0xFFF) - (P & ~0xFFF)`. -/
def pageDelta (s a p : Int) : Int :=
  pageOf (s + a) - pageOf p

/-- Signed 21-bit page count `(pageOf (S+A) - pageOf P) >> 12`. -/
def adrpImm21 (s a p : Int) : Int :=
  pageDelta s a p / page4kInt

def inAdrpRange (imm : Int) : Bool :=
  decide (-a64AdrpImmLimit ≤ imm ∧ imm < a64AdrpImmLimit)

/-- Clears `ADRP` immediate bit-fields `[30:29]` (`immlo`) and `[23:5]` (`immhi`),
    matching `baseInsn & 0x9F00001F`. -/
def maskAdrpKeep (insn : Nat) : Nat :=
  ((insn / 2147483648) % 2) * 2147483648 +
  ((insn / 16777216) % 32) * 16777216 +
  (insn % 32)

/-- Encodes signed 21-bit `imm` into `ADRP` `immlo[30:29]` + `immhi[23:5]`. -/
def encodeAdrpField (imm : Int) : Nat :=
  (((imm % a64AdrpModInt).toNat) % 4) * 536870912 +
  ((((imm % a64AdrpModInt).toNat) / 4) % 524288) * 32

/-- Extracts raw unsigned 21-bit `immhi:immlo` payload from an AArch64 `ADRP` word. -/
def decodeAdrpRaw (insn : Nat) : Nat :=
  ((insn / 32) % 524288) * 4 + ((insn / 536870912) % 4)

/-- Decodes signed 21-bit page immediate from an AArch64 `ADRP` instruction word. -/
def decodeAdrpImm21 (insn : Nat) : Int :=
  if decodeAdrpRaw insn < 1048576 then
    (decodeAdrpRaw insn : Int)
  else
    (decodeAdrpRaw insn : Int) - a64AdrpModInt

def patchAdrp (baseInsn : Nat) (s a p : Int) : Option Nat :=
  if inAdrpRange (adrpImm21 s a p) then
    some (maskAdrpKeep baseInsn + encodeAdrpField (adrpImm21 s a p))
  else
    none

/-- Clears `ADD`/`LDR`/`STR` 12-bit immediate field `[21:10]`, matching `baseInsn & 0xFFC003FF`. -/
def maskImm12Keep (insn : Nat) : Nat :=
  (insn / 4194304) * 4194304 + (insn % 1024)

def encodeAddImm12 (sa : Int) : Nat :=
  pageOff12 sa * 1024

def decodeAddImm12 (insn : Nat) : Nat :=
  (insn / 1024) % page4k

def patchPageOff12 (baseInsn : Nat) (s a : Int) : Nat :=
  maskImm12Keep baseInsn + encodeAddImm12 (s + a)

/-- Architectural execution of `ADRP Xd, #imm21` at PC `p`. -/
def execAdrp (p : Int) (adrpInsn : Nat) : Int :=
  pageOf p + decodeAdrpImm21 adrpInsn * page4kInt

/-- Architectural execution of the `ADRP` + `ADD` pair at PC `p`. -/
def execAdrpAdd (p : Int) (adrpInsn addInsn : Nat) : Int :=
  execAdrp p adrpInsn + (decodeAddImm12 addInsn : Int)

/-- 8-byte aligned `LDST64_LO12` / `GOTPAGEOFF12` scaled immediate patch. -/
def patchLdst64Lo12 (baseInsn : Nat) (s a : Int) : Option Nat :=
  if (s + a) % 8 = 0 then
    some (maskImm12Keep baseInsn + (pageOff12 (s + a) / 8) * 1024)
  else
    none

theorem pageOf_add_pageOff12 (x : Int) :
    pageOf x + (pageOff12 x : Int) = x := by
  unfold pageOf pageOff12 page4kInt
  have h1 : 0 ≤ x % (4096 : Int) := Int.emod_nonneg x (by decide)
  omega

theorem pageDelta_div_exact (s a p : Int) :
    pageDelta s a p = adrpImm21 s a p * page4kInt := by
  unfold adrpImm21 pageDelta pageOf page4kInt
  omega

theorem adrp_raw_roundtrip (baseInsn : Nat) (imm : Int) :
    decodeAdrpRaw (maskAdrpKeep baseInsn + encodeAdrpField imm) = (imm % a64AdrpModInt).toNat := by
  unfold decodeAdrpRaw maskAdrpKeep encodeAdrpField a64AdrpModInt
  have hmod_ge : 0 ≤ imm % (2097152 : Int) := Int.emod_nonneg imm (by decide)
  have hmod_lt : imm % (2097152 : Int) < 2097152 := Int.emod_lt_of_pos imm (by decide)
  generalize hu_def : (imm % (2097152 : Int)).toNat = u
  have hu : u < 2097152 := by omega
  have hb31 : baseInsn / 2147483648 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb24 : baseInsn / 16777216 % 32 < 32 := Nat.mod_lt _ (by decide)
  have hb0 : baseInsn % 32 < 32 := Nat.mod_lt _ (by decide)
  generalize baseInsn / 2147483648 % 2 = b31 at hb31 ⊢
  generalize baseInsn / 16777216 % 32 = b24 at hb24 ⊢
  generalize baseInsn % 32 = b0 at hb0 ⊢
  have hu_hi : u / 4 % 524288 = u / 4 := by omega
  rw [hu_hi]
  have hdiv_lo :
      (b31 * 2147483648 + b24 * 16777216 + b0 + (u % 4 * 536870912 + u / 4 * 32)) / 536870912 =
        4 * b31 + u % 4 := by
    omega
  have hdiv_hi :
      (b31 * 2147483648 + b24 * 16777216 + b0 + (u % 4 * 536870912 + u / 4 * 32)) / 32 =
        524288 * (b31 * 128 + u % 4 * 32 + b24) + u / 4 := by
    omega
  rw [hdiv_lo, hdiv_hi, Nat.mul_add_mod, Nat.mul_add_mod]
  clear hdiv_lo hdiv_hi
  omega

theorem adrp_bitfield_roundtrip (baseInsn : Nat) (imm : Int)
    (hlo : -a64AdrpImmLimit ≤ imm) (hhi : imm < a64AdrpImmLimit) :
    decodeAdrpImm21 (maskAdrpKeep baseInsn + encodeAdrpField imm) = imm := by
  unfold decodeAdrpImm21
  rw [adrp_raw_roundtrip]
  unfold a64AdrpImmLimit a64AdrpModInt at *
  by_cases hneg : imm < 0
  · have hmod : imm % (2097152 : Int) = imm + 2097152 := by omega
    rw [hmod]
    split <;> omega
  · have hmod : imm % (2097152 : Int) = imm := by omega
    rw [hmod]
    split <;> omega

theorem add_imm12_bitfield_roundtrip (baseInsn : Nat) (sa : Int) :
    decodeAddImm12 (maskImm12Keep baseInsn + encodeAddImm12 sa) = pageOff12 sa := by
  unfold decodeAddImm12 maskImm12Keep encodeAddImm12 pageOff12 page4k page4kInt
  have h1 : 0 ≤ sa % (4096 : Int) := Int.emod_nonneg sa (by decide)
  have h2 : sa % (4096 : Int) < 4096 := Int.emod_lt_of_pos sa (by decide)
  omega

theorem adrp_add_reconstructs_target (adrpBase addBase : Nat) (s a p : Int) (adrpInsn : Nat)
    (h : patchAdrp adrpBase s a p = some adrpInsn) :
    execAdrpAdd p adrpInsn (patchPageOff12 addBase s a) = s + a := by
  unfold patchAdrp inAdrpRange at h
  split at h
  · rename_i hrange
    simp only [decide_eq_true_eq] at hrange
    cases h
    unfold execAdrpAdd execAdrp patchPageOff12
    rw [adrp_bitfield_roundtrip adrpBase (adrpImm21 s a p) hrange.1 hrange.2]
    rw [add_imm12_bitfield_roundtrip addBase (s + a)]
    rw [← pageDelta_div_exact s a p]
    unfold pageDelta
    have hpo := pageOf_add_pageOff12 (s + a)
    omega
  · cases h

theorem adrp_fail_closed_out_of_range (baseInsn : Nat) (s a p : Int)
    (h : adrpImm21 s a p < -a64AdrpImmLimit ∨ adrpImm21 s a p ≥ a64AdrpImmLimit) :
    patchAdrp baseInsn s a p = none := by
  unfold patchAdrp inAdrpRange a64AdrpImmLimit at *
  have hfalse : decide (-1048576 ≤ adrpImm21 s a p ∧ adrpImm21 s a p < 1048576) = false := by
    simp only [decide_eq_false_iff_not]; omega
  rw [hfalse]; rfl

theorem a64_ldst64_lo12_align_and_roundtrip (baseInsn : Nat) (s a : Int) (insn : Nat)
    (h : patchLdst64Lo12 baseInsn s a = some insn) :
    (s + a) % 8 = 0 ∧ decodeAddImm12 insn * 8 = pageOff12 (s + a) := by
  unfold patchLdst64Lo12 at h
  split at h
  · rename_i halign
    cases h
    refine ⟨halign, ?_⟩
    unfold decodeAddImm12 maskImm12Keep pageOff12 page4k page4kInt at *
    have h1 : 0 ≤ (s + a) % (4096 : Int) := Int.emod_nonneg (s + a) (by decide)
    have h2 : (s + a) % (4096 : Int) < 4096 := Int.emod_lt_of_pos (s + a) (by decide)
    omega
  · cases h

theorem a64_ldst64_lo12_fail_closed_unaligned (baseInsn : Nat) (s a : Int)
    (h : (s + a) % 8 ≠ 0) :
    patchLdst64Lo12 baseInsn s a = none := by
  unfold patchLdst64Lo12
  simp [h]

/-! ### AArch64 `CALL26` / `JUMP26` 26-Bit Word-Aligned Signed Displacement -/

def inBranch26Range (v : Int) : Bool :=
  decide (v % 4 = 0 ∧ -a64Branch26Limit ≤ v ∧ v < a64Branch26Limit)

def maskBranch26Keep (insn : Nat) : Nat :=
  (insn / a64Branch26Mod) * a64Branch26Mod

def encodeCall26Field (v : Int) : Nat :=
  ((v / 4) % a64Branch26ModInt).toNat

def decodeCall26Disp (insn : Nat) : Int :=
  (if insn % a64Branch26Mod < a64Branch26Half then
    ((insn % a64Branch26Mod) : Int)
  else
    ((insn % a64Branch26Mod) : Int) - a64Branch26ModInt) * 4

def patchCall26 (baseInsn : Nat) (s a p : Int) : Option Nat :=
  if inBranch26Range (s + a - p) then
    some (maskBranch26Keep baseInsn + encodeCall26Field (s + a - p))
  else
    none

theorem call26_roundtrip (baseInsn : Nat) (s a p : Int) (insn : Nat)
    (h : patchCall26 baseInsn s a p = some insn) :
    p + decodeCall26Disp insn = s + a := by
  unfold patchCall26 inBranch26Range at h
  split at h
  · rename_i hrange
    simp only [decide_eq_true_eq] at hrange
    cases h
    unfold decodeCall26Disp maskBranch26Keep encodeCall26Field
      a64Branch26Mod a64Branch26ModInt a64Branch26Half a64Branch26Limit at *
    have hq_lo : -33554432 ≤ (s + a - p) / 4 := by omega
    have hq_hi : (s + a - p) / 4 < 33554432 := by omega
    have hmod_ge : 0 ≤ (s + a - p) / 4 % (67108864 : Int) := Int.emod_nonneg _ (by decide)
    have hmod_lt : (s + a - p) / 4 % (67108864 : Int) < 67108864 := Int.emod_lt_of_pos _ (by decide)
    generalize hu_def : ((s + a - p) / 4 % (67108864 : Int)).toNat = u
    have hu : u < 67108864 := by omega
    have hrem : (baseInsn / 67108864 * 67108864 + u) % 67108864 = u := by omega
    rw [hrem]
    by_cases hneg : (s + a - p) / 4 < 0
    · have hmod : (s + a - p) / 4 % (67108864 : Int) = (s + a - p) / 4 + 67108864 := by omega
      split <;> omega
    · have hmod : (s + a - p) / 4 % (67108864 : Int) = (s + a - p) / 4 := by omega
      split <;> omega
  · cases h

theorem call26_opcode_preserved (baseInsn : Nat) (s a p : Int) (insn : Nat)
    (h : patchCall26 baseInsn s a p = some insn) :
    insn / a64Branch26Mod = baseInsn / a64Branch26Mod := by
  unfold patchCall26 inBranch26Range at h
  split at h
  · cases h
    unfold maskBranch26Keep encodeCall26Field a64Branch26Mod a64Branch26ModInt
    have h1 : 0 ≤ (s + a - p) / 4 % (67108864 : Int) := Int.emod_nonneg _ (by decide)
    have h2 : (s + a - p) / 4 % (67108864 : Int) < 67108864 := Int.emod_lt_of_pos _ (by decide)
    omega
  · cases h

theorem call26_fail_closed_misaligned (baseInsn : Nat) (s a p : Int)
    (h : (s + a - p) % 4 ≠ 0) :
    patchCall26 baseInsn s a p = none := by
  unfold patchCall26 inBranch26Range
  have hfalse : decide ((s + a - p) % 4 = 0 ∧ -a64Branch26Limit ≤ s + a - p ∧
      s + a - p < a64Branch26Limit) = false := by
    simp only [decide_eq_false_iff_not]; omega
  rw [hfalse]; rfl

theorem call26_fail_closed_out_of_range (baseInsn : Nat) (s a p : Int)
    (h : s + a - p < -a64Branch26Limit ∨ s + a - p ≥ a64Branch26Limit) :
    patchCall26 baseInsn s a p = none := by
  unfold patchCall26 inBranch26Range a64Branch26Limit at *
  have hfalse : decide ((s + a - p) % 4 = 0 ∧ -134217728 ≤ s + a - p ∧
      s + a - p < 134217728) = false := by
    simp only [decide_eq_false_iff_not]; omega
  rw [hfalse]; rfl

theorem call26_iff_valid (baseInsn : Nat) (s a p : Int) :
    (patchCall26 baseInsn s a p).isSome = true ↔
      (s + a - p) % 4 = 0 ∧ -a64Branch26Limit ≤ s + a - p ∧ s + a - p < a64Branch26Limit := by
  unfold patchCall26 inBranch26Range
  split
  · rename_i h
    simp only [decide_eq_true_eq] at h
    simp [h]
  · rename_i h
    simp only [decide_eq_true_eq] at h
    simp [h]

/-! ## 3. PE32+ `IMAGE_REL_BASED_DIR64` Base-Relocation Delta Invariance -/

def peRelBasedDir64 : Nat := 10
def peRelBasedDir64Hi : Nat := 0xA000
def peRelocPageSize : Nat := 4096
def peRelocHdrBytes : Nat := 8
def peRelocEntryBytes : Nat := 2
def u64Modulus : Int := 18446744073709551616

def peRelocPage (rva : Nat) : Nat :=
  (rva / peRelocPageSize) * peRelocPageSize

def peRelocOff (rva : Nat) : Nat :=
  rva % peRelocPageSize

def peDir64Entry (rva : Nat) : Nat :=
  peRelBasedDir64Hi + peRelocOff rva

def peEntryType (w : Nat) : Nat :=
  w / peRelocPageSize

def peEntryOff (w : Nat) : Nat :=
  w % peRelocPageSize

def peRelocBlockSize (cnt : Nat) : Nat :=
  peRelocHdrBytes + peRelocEntryBytes * (cnt + cnt % peRelocEntryBytes)

def applyDir64 (stored prefBase loadBase : Int) : Int :=
  stored + (loadBase - prefBase)

def applyDir64Mod64 (stored prefBase loadBase : Int) : Int :=
  (stored + (loadBase - prefBase)) % u64Modulus

theorem pe_dir64_entry_roundtrip (rva : Nat) :
    peEntryType (peDir64Entry rva) = peRelBasedDir64 ∧
    peRelocPage rva + peEntryOff (peDir64Entry rva) = rva := by
  unfold peEntryType peEntryOff peDir64Entry peRelocPage peRelocOff
    peRelBasedDir64Hi peRelBasedDir64 peRelocPageSize
  omega

theorem pe_dir64_entry_fits_u16 (rva : Nat) :
    peDir64Entry rva < 65536 := by
  unfold peDir64Entry peRelocOff peRelBasedDir64Hi peRelocPageSize
  omega

theorem pe_dir64_delta_reconstructs_target (prefBase loadBase targetRva : Int) :
    applyDir64 (prefBase + targetRva) prefBase loadBase = loadBase + targetRva := by
  unfold applyDir64
  omega

theorem pe_dir64_delta_compose (ptr b0 b1 b2 : Int) :
    applyDir64 (applyDir64 ptr b0 b1) b1 b2 = applyDir64 ptr b0 b2 := by
  unfold applyDir64
  omega

theorem pe_dir64_delta_identity (ptr b : Int) :
    applyDir64 ptr b b = ptr := by
  unfold applyDir64
  omega

theorem pe_dir64_pointer_diff_invariant (p1 p2 b0 b1 : Int) :
    applyDir64 p1 b0 b1 - applyDir64 p2 b0 b1 = p1 - p2 := by
  unfold applyDir64
  omega

theorem pe_dir64_mod64_reconstructs (prefBase loadBase targetRva : Int) :
    applyDir64Mod64 (prefBase + targetRva) prefBase loadBase =
      (loadBase + targetRva) % u64Modulus := by
  unfold applyDir64Mod64
  have h : prefBase + targetRva + (loadBase - prefBase) = loadBase + targetRva := by omega
  rw [h]

theorem pe_reloc_block_size_aligned4 (cnt : Nat) :
    peRelocBlockSize cnt % 4 = 0 ∧ peRelocBlockSize cnt ≥ 8 + 2 * cnt := by
  unfold peRelocBlockSize peRelocHdrBytes peRelocEntryBytes
  omega

/-! ## 4. Mach-O 4 KiB Page-Aligned Code-Directory Slot Indexing Bijection -/

def csPageSize : Nat := 4096
def csSha256Len : Nat := 32
def csAlign : Nat := 16
def csSuperblobHdrSize : Nat := 20
def csCdHeaderSize : Nat := 88

/-- Number of 4 KiB code slots covering `[0, codeLimit)`, matching `macho64_codesign.zed:codesign_slots`. -/
def codesignSlots (codeLimit : Nat) : Nat :=
  (codeLimit + csPageSize - 1) / csPageSize

/-- Length of page slice `slot` inside `[0, codeLimit)`. -/
def pageSliceLen (codeLimit slot : Nat) : Nat :=
  min csPageSize (codeLimit - slot * csPageSize)

def offsetToSlotPair (off : Nat) : Nat × Nat :=
  (off / csPageSize, off % csPageSize)

def slotPairToOffset (slot pageOff : Nat) : Nat :=
  slot * csPageSize + pageOff

def validSlotPair (codeLimit slot pageOff : Nat) : Prop :=
  slot < codesignSlots codeLimit ∧ pageOff < pageSliceLen codeLimit slot

def codesignSize (codeLimit identLen : Nat) : Nat :=
  ((csSuperblobHdrSize + csCdHeaderSize + identLen + 1 + csSha256Len * codesignSlots codeLimit +
    csAlign - 1) / csAlign) * csAlign

theorem codesign_slots_zero : codesignSlots 0 = 0 := rfl

theorem codesign_slots_covers_exact (codeLimit : Nat) :
    codeLimit ≤ codesignSlots codeLimit * csPageSize ∧
    (0 < codeLimit → (codesignSlots codeLimit - 1) * csPageSize < codeLimit) := by
  unfold codesignSlots csPageSize
  omega

theorem codesign_offset_to_slot_valid (codeLimit off : Nat) (h : off < codeLimit) :
    validSlotPair codeLimit (offsetToSlotPair off).1 (offsetToSlotPair off).2 := by
  unfold validSlotPair offsetToSlotPair codesignSlots pageSliceLen csPageSize
  omega

theorem codesign_slot_to_offset_lt (codeLimit slot pageOff : Nat)
    (h : validSlotPair codeLimit slot pageOff) :
    slotPairToOffset slot pageOff < codeLimit := by
  unfold validSlotPair codesignSlots pageSliceLen slotPairToOffset csPageSize at *
  omega

theorem codesign_bijection_left (off : Nat) :
    slotPairToOffset (offsetToSlotPair off).1 (offsetToSlotPair off).2 = off := by
  unfold slotPairToOffset offsetToSlotPair csPageSize
  omega

theorem codesign_bijection_right (slot pageOff : Nat) (h : pageOff < csPageSize) :
    offsetToSlotPair (slotPairToOffset slot pageOff) = (slot, pageOff) := by
  unfold offsetToSlotPair slotPairToOffset csPageSize at *
  ext <;> simp <;> omega

theorem codesign_hash_slot_disjoint (p1 p2 k1 k2 : Nat)
    (hne : p1 ≠ p2) (hk1 : k1 < csSha256Len) (hk2 : k2 < csSha256Len) :
    p1 * csSha256Len + k1 ≠ p2 * csSha256Len + k2 := by
  unfold csSha256Len at *
  omega

theorem codesign_size_aligned16 (codeLimit identLen : Nat) :
    codesignSize codeLimit identLen % csAlign = 0 ∧
    codesignSize codeLimit identLen ≥
      csSuperblobHdrSize + csCdHeaderSize + identLen + 1 + csSha256Len * codesignSlots codeLimit := by
  unfold codesignSize csAlign csSuperblobHdrSize csCdHeaderSize csSha256Len
  omega

theorem neg_cross_link_fail_closed_controls :
    relocX64Pc32 0 2147483648 0 = none ∧
    relocX64Pc32 0 (-2147483649) 0 = none ∧
    patchCall26 0x94000000 0x1002 0 0x1000 = none ∧
    patchCall26 0x94000000 134217728 0 0 = none ∧
    patchCall26 0x94000000 (-134217732) 0 0 = none ∧
    patchAdrp 0x90000010 (1048576 * 4096) 0 0 = none ∧
    patchLdst64Lo12 0xF9400210 0x1004 0 = none := by
  decide


/-! ## 5. Zero-Trust Axiom Guards (`#print axioms` on every theorem) -/

/-- info: 'ZedVerify.CrossLinkRelocSound.encodeU32_lt_modulus' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.encodeU32_lt_modulus
/-- info: 'ZedVerify.CrossLinkRelocSound.decodeI32_encodeU32_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.decodeI32_encodeU32_exact
/-- info: 'ZedVerify.CrossLinkRelocSound.x64_pc32_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.x64_pc32_roundtrip
/-- info: 'ZedVerify.CrossLinkRelocSound.x64_pc32_fail_closed_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.x64_pc32_fail_closed_low
/-- info: 'ZedVerify.CrossLinkRelocSound.x64_pc32_fail_closed_high' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.x64_pc32_fail_closed_high
/-- info: 'ZedVerify.CrossLinkRelocSound.x64_pc32_iff_in_range' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.x64_pc32_iff_in_range
/-- info: 'ZedVerify.CrossLinkRelocSound.x64_pc32_plt32_equiv' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.x64_pc32_plt32_equiv
/-- info: 'ZedVerify.CrossLinkRelocSound.x64_pc32_boundary_extremes' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.x64_pc32_boundary_extremes
/-- info: 'ZedVerify.CrossLinkRelocSound.pageOf_add_pageOff12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.pageOf_add_pageOff12
/-- info: 'ZedVerify.CrossLinkRelocSound.pageDelta_div_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.pageDelta_div_exact
/-- info: 'ZedVerify.CrossLinkRelocSound.adrp_raw_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.adrp_raw_roundtrip
/-- info: 'ZedVerify.CrossLinkRelocSound.adrp_bitfield_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.adrp_bitfield_roundtrip
/-- info: 'ZedVerify.CrossLinkRelocSound.add_imm12_bitfield_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.add_imm12_bitfield_roundtrip
/-- info: 'ZedVerify.CrossLinkRelocSound.adrp_add_reconstructs_target' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.adrp_add_reconstructs_target
/-- info: 'ZedVerify.CrossLinkRelocSound.adrp_fail_closed_out_of_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.adrp_fail_closed_out_of_range
/-- info: 'ZedVerify.CrossLinkRelocSound.a64_ldst64_lo12_align_and_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.a64_ldst64_lo12_align_and_roundtrip
/-- info: 'ZedVerify.CrossLinkRelocSound.a64_ldst64_lo12_fail_closed_unaligned' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.a64_ldst64_lo12_fail_closed_unaligned
/-- info: 'ZedVerify.CrossLinkRelocSound.call26_roundtrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.call26_roundtrip
/-- info: 'ZedVerify.CrossLinkRelocSound.call26_opcode_preserved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.call26_opcode_preserved
/-- info: 'ZedVerify.CrossLinkRelocSound.call26_fail_closed_misaligned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.call26_fail_closed_misaligned
/-- info: 'ZedVerify.CrossLinkRelocSound.call26_fail_closed_out_of_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.call26_fail_closed_out_of_range
/-- info: 'ZedVerify.CrossLinkRelocSound.call26_iff_valid' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.call26_iff_valid
/-- info: 'ZedVerify.CrossLinkRelocSound.pe_dir64_entry_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.pe_dir64_entry_roundtrip
/-- info: 'ZedVerify.CrossLinkRelocSound.pe_dir64_entry_fits_u16' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.pe_dir64_entry_fits_u16
/-- info: 'ZedVerify.CrossLinkRelocSound.pe_dir64_delta_reconstructs_target' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.pe_dir64_delta_reconstructs_target
/-- info: 'ZedVerify.CrossLinkRelocSound.pe_dir64_delta_compose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.pe_dir64_delta_compose
/-- info: 'ZedVerify.CrossLinkRelocSound.pe_dir64_delta_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.pe_dir64_delta_identity
/-- info: 'ZedVerify.CrossLinkRelocSound.pe_dir64_pointer_diff_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.pe_dir64_pointer_diff_invariant
/-- info: 'ZedVerify.CrossLinkRelocSound.pe_dir64_mod64_reconstructs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.pe_dir64_mod64_reconstructs
/-- info: 'ZedVerify.CrossLinkRelocSound.pe_reloc_block_size_aligned4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.pe_reloc_block_size_aligned4
/-- info: 'ZedVerify.CrossLinkRelocSound.codesign_slots_zero' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.codesign_slots_zero
/-- info: 'ZedVerify.CrossLinkRelocSound.codesign_slots_covers_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.codesign_slots_covers_exact
/-- info: 'ZedVerify.CrossLinkRelocSound.codesign_offset_to_slot_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.codesign_offset_to_slot_valid
/-- info: 'ZedVerify.CrossLinkRelocSound.codesign_slot_to_offset_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.codesign_slot_to_offset_lt
/-- info: 'ZedVerify.CrossLinkRelocSound.codesign_bijection_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.codesign_bijection_left
/-- info: 'ZedVerify.CrossLinkRelocSound.codesign_bijection_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.codesign_bijection_right
/-- info: 'ZedVerify.CrossLinkRelocSound.codesign_hash_slot_disjoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.codesign_hash_slot_disjoint
/-- info: 'ZedVerify.CrossLinkRelocSound.codesign_size_aligned16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.codesign_size_aligned16
/-- info: 'ZedVerify.CrossLinkRelocSound.neg_cross_link_fail_closed_controls' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.CrossLinkRelocSound.neg_cross_link_fail_closed_controls

end ZedVerify.CrossLinkRelocSound
