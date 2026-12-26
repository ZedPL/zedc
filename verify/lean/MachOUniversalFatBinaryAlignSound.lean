/-
  Wave 86 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Task: w86_lean_25_macho_fat_univ
  Repository: ZedPL/zedc
  Module: verify/lean/MachOUniversalFatBinaryAlignSound.lean

  macOS Mach-O Universal Fat Binary Slice Alignment, CPU_TYPE Dispatch &
  Zero-Overlap Layout Soundness:
  Formally proves the structural, alignment, serialization, and host-dispatch
  soundness of macOS Mach-O universal ("fat") binaries combining multiple
  thin Mach-O 64 slices (e.g., `CPU_TYPE_ARM64 = 0x0100000C` at 16 KiB
  `2^14` alignment and `CPU_TYPE_X86_64 = 0x01000007` at 4 KiB `2^12` or
  16 KiB `2^14` alignment), matching Apple's `<mach-o/fat.h>` specification
  and ZedPL's Mach-O 64 constants (`zed/backend/link/macho_consts.zed`):

    1. Power-of-two alignment arithmetic (`alignUp`, `alignUpPow2`):
       - Monotonicity, idempotence, exact divisibility (`offset % 2^align = 0`),
       - Minimality (least aligned address `≥ cursor`, padding strictly `< 2^align`),
       - Alignment hierarchy: `s1 ≤ s2 → (alignUpPow2 x s2) % 2^s1 = 0`
         (so ARM64 16 KiB alignment automatically implies x86_64 4 KiB alignment).
    2. Deterministic packing (`packFatBinary`) & zero-overlap layout:
       - Header/table region `[0, fatHeaderBytes fmt n)` is strictly disjoint
         from every slice `[e.offset, e.offset + e.size)`,
       - Strictly ordered non-overlapping slice chain: for `i < j`,
         `e_i.offset + e_i.size ≤ e_j.offset`,
       - Pairwise disjointness and unique byte ownership across header, slices,
         and inter-slice zero padding,
       - Full containment within `[0, totalSize)` and bounded padding per slice.
    3. Big-endian wire-format encoding & bit-exact payload extraction:
       - Exact `u32` and `u64` big-endian encode/decode round-trips,
       - Exact header (`8B`), `fat_arch` (`20B`), and `fat_arch_64` (`32B`) sizes,
       - Emitting the packed universal image and extracting slice `i` recovers
         the original thin Mach-O payload bit-for-bit,
       - Cross-slice non-interference: mutating bytes in slice `j ≠ i` leaves
         extracted slice `i` completely unchanged.
    4. `CPU_TYPE` / `CPU_SUBTYPE` host dispatch soundness:
       - Capability-masked base subtype matching (`subtype % 2^24`),
       - Exact-match precedence with `CPU_SUBTYPE_*_ALL` fallback,
       - Order-independent deterministic selection under `NoDuplicateArch`,
       - Guaranteed ARM64 vs. x86_64 slice separation in dual-arch universal binaries,
       - Clean `none` (`EBADARCH`) rejection when the host architecture is absent.
    5. Five concrete negative-control refutation theorems proving necessity of
       alignment, header-slice separation, inter-slice disjointness, unique
       architecture keys, and matching host CPU_TYPE.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/MachOUniversalFatBinaryAlignSound.lean
-/

namespace ZedVerify.MachOUniversalFatBinaryAlignSound

/-! ## Section 1: Mach-O Universal Fat Binary Constants & Format Specifications -/

/-- `FAT_MAGIC = 0xCAFEBABE` (32-bit `fat_arch` big-endian universal binary magic). -/
def FAT_MAGIC : Nat := 0xCAFEBABE

/-- `FAT_CIGAM = 0xBEBAFECA` (byte-swapped 32-bit universal binary magic). -/
def FAT_CIGAM : Nat := 0xBEBAFECA

/-- `FAT_MAGIC_64 = 0xCAFEBABF` (64-bit `fat_arch_64` big-endian universal binary magic). -/
def FAT_MAGIC_64 : Nat := 0xCAFEBABF

/-- `FAT_CIGAM_64 = 0xBFBAFECA` (byte-swapped 64-bit universal binary magic). -/
def FAT_CIGAM_64 : Nat := 0xBFBAFECA

/-- Thin Mach-O 64-bit little-endian header magic (`MH_MAGIC_64 = 0xFEEDFACF`). -/
def MH_MAGIC_64 : Nat := 0xFEEDFACF

/-- `CPU_TYPE_X86_64 = 0x01000007` (`CPU_ARCH_ABI64 | CPU_TYPE_X86`). -/
def CPU_TYPE_X86_64 : Nat := 0x01000007

/-- `CPU_TYPE_ARM64 = 0x0100000C` (`CPU_ARCH_ABI64 | CPU_TYPE_ARM`). -/
def CPU_TYPE_ARM64 : Nat := 0x0100000C

/-- `CPU_SUBTYPE_X86_64_ALL = 3`. -/
def CPU_SUBTYPE_X86_64_ALL : Nat := 3

/-- `CPU_SUBTYPE_X86_64_H = 8` (Haswell). -/
def CPU_SUBTYPE_X86_64_H : Nat := 8

/-- `CPU_SUBTYPE_ARM64_ALL = 0`. -/
def CPU_SUBTYPE_ARM64_ALL : Nat := 0

/-- `CPU_SUBTYPE_ARM64E = 2` (pointer-authenticated ARM64e). -/
def CPU_SUBTYPE_ARM64E : Nat := 2

/-- Upper 8-bit capability mask modulus (`2^24 = 0x01000000`) for base `cpusubtype`. -/
def CPU_SUBTYPE_BASE_MOD : Nat := 0x01000000

/-- Size of `struct fat_header` in bytes (`magic` + `nfat_arch`). -/
def FAT_HEADER_SIZE : Nat := 8

/-- Size of `struct fat_arch` (32-bit offsets/sizes) in bytes. -/
def FAT_ARCH_SIZE : Nat := 20

/-- Size of `struct fat_arch_64` (64-bit offsets/sizes) in bytes. -/
def FAT_ARCH_64_SIZE : Nat := 32

/-- Standard x86_64 macOS page alignment shift (`log2 4096 = 12`). -/
def PAGE_SHIFT_X86_64 : Nat := 12

/-- Standard ARM64 macOS VM page alignment shift (`log2 16384 = 14`). -/
def PAGE_SHIFT_ARM64 : Nat := 14

/-- Maximum permitted `fat_arch.align` exponent (`2^15 = 32768` bytes). -/
def MAX_FAT_ALIGN : Nat := 15

/-- Universal fat binary descriptor width (`fat32` vs `fat64`). -/
inductive FatFormat where
  | fat32
  | fat64
  deriving DecidableEq, Repr

/-- Per-slice directory entry byte size for a given `FatFormat`. -/
def archEntrySize : FatFormat → Nat
  | .fat32 => FAT_ARCH_SIZE
  | .fat64 => FAT_ARCH_64_SIZE

/-- Big-endian magic number for a given `FatFormat`. -/
def fatMagic : FatFormat → Nat
  | .fat32 => FAT_MAGIC
  | .fat64 => FAT_MAGIC_64

/-- Total byte size of the fat header plus `n` `fat_arch` directory entries. -/
def fatHeaderBytes (fmt : FatFormat) (n : Nat) : Nat :=
  FAT_HEADER_SIZE + n * archEntrySize fmt

theorem fat_magic_distinct : FAT_MAGIC ≠ FAT_MAGIC_64 := by decide

theorem fat_magic_distinct_from_thin_macho :
    FAT_MAGIC ≠ MH_MAGIC_64 ∧ FAT_MAGIC_64 ≠ MH_MAGIC_64 := by decide

theorem cpu_types_distinct : CPU_TYPE_X86_64 ≠ CPU_TYPE_ARM64 := by decide

theorem fatHeaderBytes_ge_header (fmt : FatFormat) (n : Nat) :
    FAT_HEADER_SIZE ≤ fatHeaderBytes fmt n := by
  unfold fatHeaderBytes
  omega

theorem archEntrySize_pos (fmt : FatFormat) : 0 < archEntrySize fmt := by
  cases fmt <;> decide

/-! ## Section 2: Core State, IR & Binary Layout Structures -/

/-- Target CPU architecture identifier (`cputype` + `cpusubtype`). -/
structure CpuSpec where
  cputype : Nat
  cpusubtype : Nat
  deriving DecidableEq, Repr

/-- Mask off upper 8 capability bits (`CPU_SUBTYPE_MASK = 0x00FFFFFF`) to obtain base subtype. -/
def CpuSpec.baseSubtype (c : CpuSpec) : Nat :=
  c.cpusubtype % CPU_SUBTYPE_BASE_MOD

/-- Canonical `(cputype, baseSubtype)` key used for uniqueness and exact dispatch. -/
def CpuSpec.archKey (c : CpuSpec) : Nat × Nat :=
  (c.cputype, c.baseSubtype)

/-- Default generic (`*_ALL`) subtype for a given `cputype`. -/
def defaultSubtypeFor (cputype : Nat) : Nat :=
  if cputype = CPU_TYPE_X86_64 then CPU_SUBTYPE_X86_64_ALL
  else if cputype = CPU_TYPE_ARM64 then CPU_SUBTYPE_ARM64_ALL
  else 0

/-- Canonical `x86_64` CPU specification. -/
def cpuX86_64 : CpuSpec := ⟨CPU_TYPE_X86_64, CPU_SUBTYPE_X86_64_ALL⟩

/-- Canonical `arm64` CPU specification. -/
def cpuArm64 : CpuSpec := ⟨CPU_TYPE_ARM64, CPU_SUBTYPE_ARM64_ALL⟩

/-- Canonical `arm64e` CPU specification. -/
def cpuArm64e : CpuSpec := ⟨CPU_TYPE_ARM64, CPU_SUBTYPE_ARM64E⟩

/-- Input thin Mach-O slice to be packed into a universal fat binary. -/
structure SliceInput where
  cpu : CpuSpec
  alignShift : Nat
  payload : List UInt8
  deriving DecidableEq, Repr

/-- Placed slice entry inside a packed universal fat binary. -/
structure FatArchEntry where
  cpu : CpuSpec
  offset : Nat
  size : Nat
  alignShift : Nat
  payload : List UInt8
  deriving DecidableEq, Repr

/-- Complete universal fat binary layout descriptor. -/
structure FatBinary where
  fmt : FatFormat
  entries : List FatArchEntry
  totalSize : Nat
  deriving DecidableEq, Repr

/-- Alignment granularity in bytes (`2 ^ shift`). -/
def alignBytes (shift : Nat) : Nat := 2 ^ shift

/-- Predicate: byte offset `b` lies within the fat header or `fat_arch` table. -/
def inHeader (fb : FatBinary) (b : Nat) : Prop :=
  b < fatHeaderBytes fb.fmt fb.entries.length

/-- Predicate: byte offset `b` lies within slice `e`'s payload span `[offset, offset + size)`. -/
def inSlice (e : FatArchEntry) (b : Nat) : Prop :=
  e.offset ≤ b ∧ b < e.offset + e.size

/-- Predicate: two slices have non-overlapping byte intervals. -/
def slicesDisjoint (e1 e2 : FatArchEntry) : Prop :=
  e1.offset + e1.size ≤ e2.offset ∨ e2.offset + e2.size ≤ e1.offset

theorem slicesDisjoint_symm {e1 e2 : FatArchEntry} (h : slicesDisjoint e1 e2) :
    slicesDisjoint e2 e1 := by
  rcases h with h1 | h2
  · exact Or.inr h1
  · exact Or.inl h2

theorem slicesDisjoint_no_common_byte {e1 e2 : FatArchEntry} (h : slicesDisjoint e1 e2) :
    ∀ b, ¬ (inSlice e1 b ∧ inSlice e2 b) := by
  intro b ⟨⟨h1l, h1r⟩, ⟨h2l, h2r⟩⟩
  rcases h with h12 | h21 <;> omega

/-! ## Section 3: Power-of-Two Alignment Arithmetic Soundness -/

/-- Round `x` up to the smallest multiple of `a` (`≥ x`); returns `x` when `a = 0`. -/
def alignUp (x a : Nat) : Nat :=
  if a = 0 then x else ((x + a - 1) / a) * a

/-- Round `x` up to a `2 ^ shift`-byte boundary. -/
def alignUpPow2 (x shift : Nat) : Nat :=
  alignUp x (alignBytes shift)

theorem two_pow_pos (k : Nat) : 0 < 2 ^ k :=
  Nat.pow_pos (by decide : 0 < 2)

theorem alignBytes_pos (shift : Nat) : 0 < alignBytes shift :=
  two_pow_pos shift

theorem alignUp_ge (x a : Nat) (ha : 0 < a) : x ≤ alignUp x a := by
  unfold alignUp
  have hne : a ≠ 0 := Nat.ne_of_gt ha
  simp only [hne, ite_false]
  have hdiv := Nat.div_add_mod (x + a - 1) a
  have hmod : (x + a - 1) % a < a := Nat.mod_lt _ ha
  have hmul : a * ((x + a - 1) / a) = ((x + a - 1) / a) * a := Nat.mul_comm _ _
  omega

theorem alignUp_mod_zero (x a : Nat) (ha : 0 < a) : alignUp x a % a = 0 := by
  unfold alignUp
  have hne : a ≠ 0 := Nat.ne_of_gt ha
  simp only [hne, ite_false]
  exact Nat.mul_mod_left ((x + a - 1) / a) a

theorem alignUp_dvd (x a : Nat) (ha : 0 < a) : a ∣ alignUp x a :=
  Nat.dvd_of_mod_eq_zero (alignUp_mod_zero x a ha)

theorem alignUp_lt_add (x a : Nat) (ha : 0 < a) : alignUp x a < x + a := by
  unfold alignUp
  have hne : a ≠ 0 := Nat.ne_of_gt ha
  simp only [hne, ite_false]
  have hdiv := Nat.div_add_mod (x + a - 1) a
  have hmul : a * ((x + a - 1) / a) = ((x + a - 1) / a) * a := Nat.mul_comm _ _
  omega

theorem alignUp_padding_lt (x a : Nat) (ha : 0 < a) : alignUp x a - x < a := by
  have hlt := alignUp_lt_add x a ha
  omega

theorem alignUp_minimal (x a y : Nat) (ha : 0 < a) (hge : x ≤ y) (hmod : y % a = 0) :
    alignUp x a ≤ y := by
  unfold alignUp
  have hne : a ≠ 0 := Nat.ne_of_gt ha
  simp only [hne, ite_false]
  have hy : y = (y / a) * a := by
    have := Nat.div_add_mod y a
    have hmul : a * (y / a) = (y / a) * a := Nat.mul_comm _ _
    omega
  have hle : (x + a - 1) / a ≤ y / a := by
    have h1 : x + a - 1 < (y / a + 1) * a := by
      have : (y / a + 1) * a = (y / a) * a + a := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have h2 : (x + a - 1) / a < y / a + 1 := (Nat.div_lt_iff_lt_mul ha).2 h1
    omega
  have hmul_le : ((x + a - 1) / a) * a ≤ (y / a) * a := Nat.mul_le_mul_right a hle
  omega

theorem alignUp_eq_self_of_mod_zero (x a : Nat) (ha : 0 < a) (hmod : x % a = 0) :
    alignUp x a = x := by
  have hle : alignUp x a ≤ x := alignUp_minimal x a x ha (Nat.le_refl x) hmod
  have hge : x ≤ alignUp x a := alignUp_ge x a ha
  omega

theorem alignUp_idempotent (x a : Nat) (ha : 0 < a) :
    alignUp (alignUp x a) a = alignUp x a :=
  alignUp_eq_self_of_mod_zero (alignUp x a) a ha (alignUp_mod_zero x a ha)

theorem alignUp_monotone (x y a : Nat) (hxy : x ≤ y) : alignUp x a ≤ alignUp y a := by
  unfold alignUp
  split
  · exact hxy
  · rename_i hne
    have hle : x + a - 1 ≤ y + a - 1 := by omega
    exact Nat.mul_le_mul_right a (Nat.div_le_div_right hle)

theorem alignUpPow2_ge (x shift : Nat) : x ≤ alignUpPow2 x shift :=
  alignUp_ge x (alignBytes shift) (alignBytes_pos shift)

theorem alignUpPow2_mod_zero (x shift : Nat) : alignUpPow2 x shift % alignBytes shift = 0 :=
  alignUp_mod_zero x (alignBytes shift) (alignBytes_pos shift)

theorem alignUpPow2_padding_lt (x shift : Nat) : alignUpPow2 x shift - x < alignBytes shift :=
  alignUp_padding_lt x (alignBytes shift) (alignBytes_pos shift)

theorem two_pow_dvd_two_pow {s1 s2 : Nat} (h : s1 ≤ s2) : 2 ^ s1 ∣ 2 ^ s2 := by
  refine ⟨2 ^ (s2 - s1), ?_⟩
  rw [← Nat.pow_add, Nat.add_sub_cancel' h]

/-- Higher power-of-two alignment automatically implies all lower power-of-two alignments. -/
theorem alignUpPow2_divisible_by_smaller (x s1 s2 : Nat) (h : s1 ≤ s2) :
    alignUpPow2 x s2 % alignBytes s1 = 0 := by
  have hd1 : alignBytes s1 ∣ alignBytes s2 := two_pow_dvd_two_pow h
  have hd2 : alignBytes s2 ∣ alignUpPow2 x s2 :=
    alignUp_dvd x (alignBytes s2) (alignBytes_pos s2)
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd1 hd2)

/-- ARM64 16 KiB (`2^14`) slice alignment automatically satisfies x86_64 4 KiB (`2^12`) alignment. -/
theorem arm64_align_implies_x86_64_page_align (x : Nat) :
    alignUpPow2 x PAGE_SHIFT_ARM64 % alignBytes PAGE_SHIFT_X86_64 = 0 :=
  alignUpPow2_divisible_by_smaller x PAGE_SHIFT_X86_64 PAGE_SHIFT_ARM64 (by decide)

/-! ## Section 4: Deterministic Universal Fat Binary Packing & Zero-Overlap Layout -/

/-- Auxiliary sequential slice packer starting at byte offset `cursor`. -/
def packSlicesAux (cursor : Nat) : List SliceInput → List FatArchEntry × Nat
  | [] => ([], cursor)
  | s :: rest =>
      let off := alignUpPow2 cursor s.alignShift
      let sz := s.payload.length
      let entry : FatArchEntry := {
        cpu := s.cpu
        offset := off
        size := sz
        alignShift := s.alignShift
        payload := s.payload
      }
      let (tailEntries, finalCursor) := packSlicesAux (off + sz) rest
      (entry :: tailEntries, finalCursor)

/-- Pack a list of thin Mach-O slices into a universal fat binary layout. -/
def packFatBinary (fmt : FatFormat) (inputs : List SliceInput) : FatBinary :=
  let hdrSize := fatHeaderBytes fmt inputs.length
  let (entries, totalSize) := packSlicesAux hdrSize inputs
  { fmt := fmt, entries := entries, totalSize := totalSize }

theorem packSlicesAux_length (cursor : Nat) (inputs : List SliceInput) :
    (packSlicesAux cursor inputs).1.length = inputs.length := by
  induction inputs generalizing cursor with
  | nil => rfl
  | cons s rest ih =>
      simp only [packSlicesAux, List.length_cons]
      exact congrArg Nat.succ (ih _)

theorem packFatBinary_entries_length (fmt : FatFormat) (inputs : List SliceInput) :
    (packFatBinary fmt inputs).entries.length = inputs.length :=
  packSlicesAux_length (fatHeaderBytes fmt inputs.length) inputs

theorem packSlicesAux_cursor_le (cursor : Nat) (inputs : List SliceInput) :
    cursor ≤ (packSlicesAux cursor inputs).2 := by
  induction inputs generalizing cursor with
  | nil => exact Nat.le_refl cursor
  | cons s rest ih =>
      simp only [packSlicesAux]
      have h1 : cursor ≤ alignUpPow2 cursor s.alignShift := alignUpPow2_ge cursor s.alignShift
      have h2 : alignUpPow2 cursor s.alignShift + s.payload.length ≤
          (packSlicesAux (alignUpPow2 cursor s.alignShift + s.payload.length) rest).2 := ih _
      omega

theorem packFatBinary_header_le_total (fmt : FatFormat) (inputs : List SliceInput) :
    fatHeaderBytes fmt (packFatBinary fmt inputs).entries.length ≤
      (packFatBinary fmt inputs).totalSize := by
  rw [packFatBinary_entries_length]
  exact packSlicesAux_cursor_le (fatHeaderBytes fmt inputs.length) inputs

/-- Every entry emitted by `packSlicesAux` is aligned, bounded by `[cursor, finalCursor]`,
    and has `size = payload.length`. -/
theorem packSlicesAux_entry_props (cursor : Nat) (inputs : List SliceInput) :
    ∀ e ∈ (packSlicesAux cursor inputs).1,
      cursor ≤ e.offset ∧
      e.offset + e.size ≤ (packSlicesAux cursor inputs).2 ∧
      e.offset % alignBytes e.alignShift = 0 ∧
      e.size = e.payload.length := by
  induction inputs generalizing cursor with
  | nil =>
      intro e he
      cases he
  | cons s rest ih =>
      intro e he
      simp only [packSlicesAux, List.mem_cons] at he ⊢
      rcases he with rfl | hrest
      · refine ⟨alignUpPow2_ge cursor s.alignShift, ?_, alignUpPow2_mod_zero cursor s.alignShift, rfl⟩
        exact packSlicesAux_cursor_le (alignUpPow2 cursor s.alignShift + s.payload.length) rest
      · have hsub := ih (alignUpPow2 cursor s.alignShift + s.payload.length) e hrest
        have h1 : cursor ≤ alignUpPow2 cursor s.alignShift := alignUpPow2_ge cursor s.alignShift
        refine ⟨?_, hsub.2.1, hsub.2.2.1, hsub.2.2.2⟩
        omega

/-- Strictly ordered non-overlapping chain: for every `i < j`, slice `i` ends at or before
    slice `j` starts. -/
theorem packSlicesAux_ordered_disjoint (cursor : Nat) (inputs : List SliceInput) :
    ∀ (i j : Nat)
      (hi : i < (packSlicesAux cursor inputs).1.length)
      (hj : j < (packSlicesAux cursor inputs).1.length),
      i < j →
      (packSlicesAux cursor inputs).1[i].offset + (packSlicesAux cursor inputs).1[i].size ≤
        (packSlicesAux cursor inputs).1[j].offset := by
  induction inputs generalizing cursor with
  | nil =>
      intro i j hi
      simp [packSlicesAux] at hi
  | cons s rest ih =>
      intro i j hi hj hij
      cases i with
      | zero =>
          cases j with
          | zero => omega
          | succ j' =>
              simp only [packSlicesAux, List.getElem_cons_zero, List.getElem_cons_succ]
              have hmem :
                  (packSlicesAux (alignUpPow2 cursor s.alignShift + s.payload.length) rest).1[j']'(by
                    simp [packSlicesAux] at hj; omega) ∈
                  (packSlicesAux (alignUpPow2 cursor s.alignShift + s.payload.length) rest).1 :=
                List.getElem_mem _
              exact (packSlicesAux_entry_props _ rest _ hmem).1
      | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
              simp only [packSlicesAux, List.getElem_cons_succ]
              exact ih (alignUpPow2 cursor s.alignShift + s.payload.length) i' j'
                (by simp [packSlicesAux] at hi; omega)
                (by simp [packSlicesAux] at hj; omega)
                (by omega)

/-- Pairwise disjointness of all distinct slices produced by `packFatBinary`. -/
theorem packFatBinary_pairwise_disjoint (fmt : FatFormat) (inputs : List SliceInput) :
    ∀ (i j : Nat)
      (hi : i < (packFatBinary fmt inputs).entries.length)
      (hj : j < (packFatBinary fmt inputs).entries.length),
      i ≠ j →
      slicesDisjoint (packFatBinary fmt inputs).entries[i] (packFatBinary fmt inputs).entries[j] := by
  intro i j hi hj hne
  by_cases hlt : i < j
  · exact Or.inl (packSlicesAux_ordered_disjoint _ inputs i j hi hj hlt)
  · have hgt : j < i := by omega
    exact Or.inr (packSlicesAux_ordered_disjoint _ inputs j i hj hi hgt)

/-- Every slice in `packFatBinary` is completely disjoint from the fat header and `fat_arch` table. -/
theorem packFatBinary_header_slice_disjoint (fmt : FatFormat) (inputs : List SliceInput) :
    ∀ e ∈ (packFatBinary fmt inputs).entries, ∀ b, ¬ (inHeader (packFatBinary fmt inputs) b ∧ inSlice e b) := by
  intro e he b ⟨hhdr, ⟨hoff, _⟩⟩
  unfold inHeader at hhdr
  rw [packFatBinary_entries_length] at hhdr
  change b < fatHeaderBytes fmt inputs.length at hhdr
  have hge := (packSlicesAux_entry_props (fatHeaderBytes fmt inputs.length) inputs e he).1
  omega

/-- Index-wise preservation of `cpu`, `alignShift`, `payload`, and `size` under `packSlicesAux`. -/
theorem packSlicesAux_preserves_input (cursor : Nat) (inputs : List SliceInput) :
    ∀ (i : Nat) (hi : i < inputs.length),
      let e := (packSlicesAux cursor inputs).1[i]'(by rw [packSlicesAux_length]; exact hi)
      e.cpu = inputs[i].cpu ∧
      e.alignShift = inputs[i].alignShift ∧
      e.payload = inputs[i].payload ∧
      e.size = inputs[i].payload.length := by
  induction inputs generalizing cursor with
  | nil =>
      intro i hi
      cases hi
  | cons s rest ih =>
      intro i hi
      cases i with
      | zero =>
          simp [packSlicesAux]
      | succ i' =>
          simp only [packSlicesAux, List.getElem_cons_succ]
          exact ih (alignUpPow2 cursor s.alignShift + s.payload.length) i' (by simpa using hi)

/-- Bounded padding gap: each slice's alignment padding from the previous cursor is `< 2^align`. -/
theorem packSlicesAux_head_padding_lt (cursor : Nat) (s : SliceInput) :
    let off := alignUpPow2 cursor s.alignShift
    off - cursor < alignBytes s.alignShift :=
  alignUpPow2_padding_lt cursor s.alignShift

/-! ## Section 5: Big-Endian Wire-Format Serialization & Bit-Exact Slice Extraction -/

/-- Encode a 32-bit unsigned integer into 4 big-endian bytes (`<mach-o/fat.h>` wire order). -/
def encodeU32BE (v : Nat) : List UInt8 :=
  [ UInt8.ofNat ((v / 0x1000000) % 256),
    UInt8.ofNat ((v / 0x10000) % 256),
    UInt8.ofNat ((v / 0x100) % 256),
    UInt8.ofNat (v % 256) ]

/-- Decode 4 big-endian bytes into a natural number. -/
def decodeU32BE : List UInt8 → Nat
  | [b0, b1, b2, b3] =>
      b0.toNat * 0x1000000 + b1.toNat * 0x10000 + b2.toNat * 0x100 + b3.toNat
  | _ => 0

/-- Encode a 64-bit unsigned integer into 8 big-endian bytes (`fat_arch_64` wire order). -/
def encodeU64BE (v : Nat) : List UInt8 :=
  encodeU32BE (v / 0x100000000) ++ encodeU32BE (v % 0x100000000)

/-- Decode 8 big-endian bytes into a natural number. -/
def decodeU64BE : List UInt8 → Nat
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
      decodeU32BE [b0, b1, b2, b3] * 0x100000000 + decodeU32BE [b4, b5, b6, b7]
  | _ => 0

theorem encodeU32BE_length (v : Nat) : (encodeU32BE v).length = 4 := rfl

theorem encodeU64BE_length (v : Nat) : (encodeU64BE v).length = 8 := rfl

private theorem u8_toNat_ofNat_mod (n : Nat) : (UInt8.ofNat (n % 256)).toNat = n % 256 := by
  simp [UInt8.toNat, UInt8.ofNat]

theorem decodeU32BE_encodeU32BE (v : Nat) (hv : v < 0x100000000) :
    decodeU32BE (encodeU32BE v) = v := by
  simp only [encodeU32BE, decodeU32BE, u8_toNat_ofNat_mod]
  omega

theorem decodeU64BE_encodeU64BE (v : Nat) (hv : v < 0x10000000000000000) :
    decodeU64BE (encodeU64BE v) = v := by
  have hhi : v / 0x100000000 < 0x100000000 := by omega
  have hlo : v % 0x100000000 < 0x100000000 := Nat.mod_lt v (by decide)
  have h1 := decodeU32BE_encodeU32BE (v / 0x100000000) hhi
  have h2 := decodeU32BE_encodeU32BE (v % 0x100000000) hlo
  unfold encodeU64BE encodeU32BE decodeU64BE at *
  simp only [List.cons_append, List.nil_append]
  rw [h1, h2]
  omega

/-- Serialize `struct fat_header` (8 bytes, big-endian). -/
def encodeFatHeader (fmt : FatFormat) (nArch : Nat) : List UInt8 :=
  encodeU32BE (fatMagic fmt) ++ encodeU32BE nArch

/-- Serialize `struct fat_arch` (20 bytes, big-endian). -/
def encodeFatArch32 (e : FatArchEntry) : List UInt8 :=
  encodeU32BE e.cpu.cputype ++
  encodeU32BE e.cpu.cpusubtype ++
  encodeU32BE e.offset ++
  encodeU32BE e.size ++
  encodeU32BE e.alignShift

/-- Serialize `struct fat_arch_64` (32 bytes, big-endian, `reserved = 0`). -/
def encodeFatArch64 (e : FatArchEntry) : List UInt8 :=
  encodeU32BE e.cpu.cputype ++
  encodeU32BE e.cpu.cpusubtype ++
  encodeU64BE e.offset ++
  encodeU64BE e.size ++
  encodeU32BE e.alignShift ++
  encodeU32BE 0

/-- Format-dispatched `fat_arch` / `fat_arch_64` serializer. -/
def encodeFatArch (fmt : FatFormat) (e : FatArchEntry) : List UInt8 :=
  match fmt with
  | .fat32 => encodeFatArch32 e
  | .fat64 => encodeFatArch64 e

theorem encodeFatHeader_length (fmt : FatFormat) (n : Nat) :
    (encodeFatHeader fmt n).length = FAT_HEADER_SIZE := by
  unfold encodeFatHeader FAT_HEADER_SIZE
  simp [encodeU32BE_length]

theorem encodeFatArch_length (fmt : FatFormat) (e : FatArchEntry) :
    (encodeFatArch fmt e).length = archEntrySize fmt := by
  cases fmt <;>
    simp [encodeFatArch, encodeFatArch32, encodeFatArch64, archEntrySize,
          FAT_ARCH_SIZE, FAT_ARCH_64_SIZE, encodeU32BE_length, encodeU64BE_length]

/-- Serialize the entire `fat_arch` table for `entries`. -/
def encodeArchTable (fmt : FatFormat) : List FatArchEntry → List UInt8
  | [] => []
  | e :: rest => encodeFatArch fmt e ++ encodeArchTable fmt rest

theorem encodeArchTable_length (fmt : FatFormat) (entries : List FatArchEntry) :
    (encodeArchTable fmt entries).length = entries.length * archEntrySize fmt := by
  induction entries with
  | nil => simp [encodeArchTable]
  | cons e rest ih =>
      simp only [encodeArchTable, List.length_append, List.length_cons, encodeFatArch_length, ih, Nat.succ_mul]
      omega

/-- Serialize header + `fat_arch` table. -/
def encodeHeaderAndTable (fmt : FatFormat) (entries : List FatArchEntry) : List UInt8 :=
  encodeFatHeader fmt entries.length ++ encodeArchTable fmt entries

theorem encodeHeaderAndTable_length (fmt : FatFormat) (entries : List FatArchEntry) :
    (encodeHeaderAndTable fmt entries).length = fatHeaderBytes fmt entries.length := by
  unfold encodeHeaderAndTable fatHeaderBytes
  rw [List.length_append, encodeFatHeader_length, encodeArchTable_length]

/-- Emit zero-padded slice bodies sequentially starting at `cursor`. -/
def emitSliceBodies (cursor : Nat) : List FatArchEntry → List UInt8
  | [] => []
  | e :: rest =>
      let padLen := e.offset - cursor
      List.replicate padLen (0 : UInt8) ++ e.payload ++ emitSliceBodies (e.offset + e.size) rest

/-- Emit the complete universal fat binary byte image. -/
def emitFatBytes (fb : FatBinary) : List UInt8 :=
  let hdr := encodeHeaderAndTable fb.fmt fb.entries
  hdr ++ emitSliceBodies hdr.length fb.entries

/-- Extract the byte slice `[e.offset, e.offset + e.size)` from a universal binary image. -/
def extractSliceBytes (image : List UInt8) (e : FatArchEntry) : List UInt8 :=
  (image.drop e.offset).take e.size

/-- Ordered non-overlapping invariant for slice emission starting at `cursor`. -/
def OrderedFrom (cursor : Nat) : List FatArchEntry → Prop
  | [] => True
  | e :: rest =>
      cursor ≤ e.offset ∧ e.size = e.payload.length ∧ OrderedFrom (e.offset + e.size) rest

theorem packSlicesAux_orderedFrom (cursor : Nat) (inputs : List SliceInput) :
    OrderedFrom cursor (packSlicesAux cursor inputs).1 := by
  induction inputs generalizing cursor with
  | nil => trivial
  | cons s rest ih =>
      simp only [packSlicesAux, OrderedFrom]
      exact ⟨alignUpPow2_ge cursor s.alignShift, trivial,
             ih (alignUpPow2 cursor s.alignShift + s.payload.length)⟩

theorem emitSliceBodies_length_of_ordered (cursor : Nat) (entries : List FatArchEntry)
    (hord : OrderedFrom cursor entries) :
    ∀ finalCursor,
      (entries = [] → finalCursor = cursor) →
      (∀ e rest, entries = e :: rest →
        (emitSliceBodies cursor (e :: rest)).length =
          (e.offset - cursor) + e.size + (emitSliceBodies (e.offset + e.size) rest).length) := by
  intro finalCursor _ e rest heq
  subst heq
  rcases hord with ⟨_, hsz, _⟩
  simp only [emitSliceBodies, List.length_append, List.length_replicate, hsz]

/-- Exact byte length of `emitFatBytes` on a `packFatBinary` output equals `totalSize`. -/
theorem emitSliceBodies_pack_length (cursor : Nat) (inputs : List SliceInput) :
    cursor + (emitSliceBodies cursor (packSlicesAux cursor inputs).1).length =
      (packSlicesAux cursor inputs).2 := by
  induction inputs generalizing cursor with
  | nil =>
      simp [packSlicesAux, emitSliceBodies]
  | cons s rest ih =>
      simp only [packSlicesAux, emitSliceBodies, List.length_append, List.length_replicate]
      have hge : cursor ≤ alignUpPow2 cursor s.alignShift := alignUpPow2_ge cursor s.alignShift
      have hrec := ih (alignUpPow2 cursor s.alignShift + s.payload.length)
      omega

theorem emitFatBytes_pack_length (fmt : FatFormat) (inputs : List SliceInput) :
    (emitFatBytes (packFatBinary fmt inputs)).length = (packFatBinary fmt inputs).totalSize := by
  unfold emitFatBytes packFatBinary
  simp only [List.length_append, encodeHeaderAndTable_length, packSlicesAux_length]
  exact emitSliceBodies_pack_length (fatHeaderBytes fmt inputs.length) inputs

/-- Helper: `(a ++ b ++ c).drop a.length |>.take b.length = b`. -/
private theorem drop_take_middle {α : Type} (a b c : List α) :
    ((a ++ b ++ c).drop a.length).take b.length = b := by
  rw [List.append_assoc, List.drop_left, List.take_left]

/-- Extracting any slice `e` from `prefix ++ emitSliceBodies prefix.length entries`
    recovers `e.payload` bit-for-bit whenever `OrderedFrom prefix.length entries` holds. -/
theorem extractSliceBytes_emitSliceBodies (pfx : List UInt8) (entries : List FatArchEntry)
    (hord : OrderedFrom pfx.length entries) :
    ∀ e ∈ entries, extractSliceBytes (pfx ++ emitSliceBodies pfx.length entries) e = e.payload := by
  induction entries generalizing pfx with
  | nil =>
      intro e he
      cases he
  | cons hd tl ih =>
      rcases hord with ⟨hge, hsz, hordTl⟩
      intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | hmem
      · unfold extractSliceBytes emitSliceBodies
        have hlen : (pfx ++ List.replicate (e.offset - pfx.length) (0 : UInt8)).length = e.offset := by
          simp only [List.length_append, List.length_replicate]
          omega
        have hdrop := drop_take_middle
          (pfx ++ List.replicate (e.offset - pfx.length) (0 : UInt8))
          e.payload
          (emitSliceBodies (e.offset + e.size) tl)
        rw [hlen, ← hsz] at hdrop
        rw [← List.append_assoc, ← List.append_assoc]
        exact hdrop
      · have hnewLen :
            (pfx ++ List.replicate (hd.offset - pfx.length) (0 : UInt8) ++ hd.payload).length =
              hd.offset + hd.size := by
          simp only [List.length_append, List.length_replicate, hsz]
          omega
        have hord' : OrderedFrom
            (pfx ++ List.replicate (hd.offset - pfx.length) (0 : UInt8) ++ hd.payload).length tl := by
          rw [hnewLen]
          exact hordTl
        have hrec := ih (pfx ++ List.replicate (hd.offset - pfx.length) (0 : UInt8) ++ hd.payload) hord' e hmem
        unfold emitSliceBodies
        rw [← List.append_assoc, ← List.append_assoc]
        rw [hnewLen] at hrec
        exact hrec

/-- Master extraction round-trip: extracting any slice from `emitFatBytes (packFatBinary fmt inputs)`
    recovers its exact thin Mach-O payload bit-for-bit. -/
theorem packFatBinary_extract_roundtrip (fmt : FatFormat) (inputs : List SliceInput) :
    ∀ e ∈ (packFatBinary fmt inputs).entries,
      extractSliceBytes (emitFatBytes (packFatBinary fmt inputs)) e = e.payload := by
  unfold emitFatBytes
  have hlen : (encodeHeaderAndTable (packFatBinary fmt inputs).fmt (packFatBinary fmt inputs).entries).length =
      fatHeaderBytes fmt inputs.length := by
    rw [encodeHeaderAndTable_length, packFatBinary_entries_length]; rfl
  have hord : OrderedFrom
      (encodeHeaderAndTable (packFatBinary fmt inputs).fmt (packFatBinary fmt inputs).entries).length
      (packFatBinary fmt inputs).entries := by
    rw [hlen]
    exact packSlicesAux_orderedFrom (fatHeaderBytes fmt inputs.length) inputs
  exact extractSliceBytes_emitSliceBodies _ _ hord

/-- Cross-slice non-interference: if two images agree on `[e.offset, e.offset + e.size)`,
    they extract the exact same slice payload for `e`. -/
theorem extractSliceBytes_noninterference (img1 img2 : List UInt8) (e : FatArchEntry)
    (hlen1 : e.offset + e.size ≤ img1.length)
    (hlen2 : e.offset + e.size ≤ img2.length)
    (hagree : ∀ k (hk : k < e.size),
      img1[e.offset + k]'(by omega) = img2[e.offset + k]'(by omega)) :
    extractSliceBytes img1 e = extractSliceBytes img2 e := by
  unfold extractSliceBytes
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop]
    omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop]
    have hi : i < e.size := by
      simp only [List.length_take, List.length_drop] at h1
      omega
    exact hagree i hi

/-! ## Section 6: CPU_TYPE / CPU_SUBTYPE Host Dispatch Soundness & Uniqueness -/

/-- No two distinct slices in `entries` share the same canonical `(cputype, baseSubtype)` key. -/
def NoDuplicateArch (entries : List FatArchEntry) : Prop :=
  ∀ (i j : Nat) (hi : i < entries.length) (hj : j < entries.length),
    entries[i].cpu.archKey = entries[j].cpu.archKey → i = j

/-- Exact `(cputype, baseSubtype)` match lookup. -/
def findExactSlice (host : CpuSpec) : List FatArchEntry → Option FatArchEntry
  | [] => none
  | e :: rest =>
      if e.cpu.archKey = host.archKey then some e else findExactSlice host rest

/-- Fallback lookup matching `host.cputype` with the architecture's `*_ALL` base subtype. -/
def findFallbackSlice (host : CpuSpec) : List FatArchEntry → Option FatArchEntry
  | [] => none
  | e :: rest =>
      if e.cpu.cputype = host.cputype ∧ e.cpu.baseSubtype = defaultSubtypeFor host.cputype then
        some e
      else
        findFallbackSlice host rest

/-- Host Mach-O universal binary slice dispatcher: prefers exact `(cputype, baseSubtype)` match,
    falling back to `(host.cputype, defaultSubtypeFor host.cputype)`. -/
def dispatchSlice (host : CpuSpec) (entries : List FatArchEntry) : Option FatArchEntry :=
  match findExactSlice host entries with
  | some e => some e
  | none => findFallbackSlice host entries

theorem findExactSlice_sound (host : CpuSpec) (entries : List FatArchEntry) (e : FatArchEntry)
    (h : findExactSlice host entries = some e) :
    e ∈ entries ∧ e.cpu.archKey = host.archKey := by
  induction entries with
  | nil => cases h
  | cons hd tl ih =>
      unfold findExactSlice at h
      split at h
      · rename_i heq
        injection h with hEq
        subst hEq
        exact ⟨List.mem_cons_self, heq⟩
      · rcases ih h with ⟨hmem, hkey⟩
        exact ⟨List.mem_cons_of_mem hd hmem, hkey⟩

theorem findFallbackSlice_sound (host : CpuSpec) (entries : List FatArchEntry) (e : FatArchEntry)
    (h : findFallbackSlice host entries = some e) :
    e ∈ entries ∧ e.cpu.cputype = host.cputype ∧ e.cpu.baseSubtype = defaultSubtypeFor host.cputype := by
  induction entries with
  | nil => cases h
  | cons hd tl ih =>
      unfold findFallbackSlice at h
      split at h
      · rename_i hcond
        injection h with hEq
        subst hEq
        exact ⟨List.mem_cons_self, hcond.1, hcond.2⟩
      · rcases ih h with ⟨hmem, hcpu, hsub⟩
        exact ⟨List.mem_cons_of_mem hd hmem, hcpu, hsub⟩

/-- Soundness of `dispatchSlice`: any returned slice belongs to `entries` and matches `host.cputype`. -/
theorem dispatchSlice_sound (host : CpuSpec) (entries : List FatArchEntry) (e : FatArchEntry)
    (h : dispatchSlice host entries = some e) :
    e ∈ entries ∧ e.cpu.cputype = host.cputype := by
  unfold dispatchSlice at h
  cases hex : findExactSlice host entries with
  | some e' =>
      rw [hex] at h
      injection h with hEq
      subst hEq
      rcases findExactSlice_sound host entries e' hex with ⟨hmem, hkey⟩
      unfold CpuSpec.archKey at hkey
      exact ⟨hmem, (Prod.mk.inj hkey).1⟩
  | none =>
      rw [hex] at h
      rcases findFallbackSlice_sound host entries e h with ⟨hmem, hcpu, _⟩
      exact ⟨hmem, hcpu⟩

/-- Uniqueness helper: `NoDuplicateArch` is preserved when taking the tail of `entries`. -/
theorem noDuplicateArch_tail {hd : FatArchEntry} {tl : List FatArchEntry}
    (h : NoDuplicateArch (hd :: tl)) : NoDuplicateArch tl := by
  intro i j hi hj hkey
  have h1 := h (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by simpa using hkey)
  omega

/-- Under `NoDuplicateArch`, if `e ∈ entries` has `e.cpu.archKey = host.archKey`,
    then `findExactSlice host entries = some e` deterministically (independent of slice order). -/
theorem findExactSlice_unique (host : CpuSpec) (entries : List FatArchEntry)
    (hnd : NoDuplicateArch entries) (e : FatArchEntry)
    (hmem : e ∈ entries) (hkey : e.cpu.archKey = host.archKey) :
    findExactSlice host entries = some e := by
  induction entries with
  | nil => cases hmem
  | cons hd tl ih =>
      unfold findExactSlice
      rcases List.mem_cons.mp hmem with rfl | htl
      · simp [hkey]
      · by_cases hhd : hd.cpu.archKey = host.archKey
        · exfalso
          rcases List.mem_iff_getElem.mp htl with ⟨k, hk, heq⟩
          have hdup := hnd 0 (k + 1) (by simp) (by simp; omega) (by
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, heq, hhd, hkey])
          omega
        · simp only [hhd, ite_false]
          exact ih (noDuplicateArch_tail hnd) htl

/-- Order-independent deterministic exact dispatch under `NoDuplicateArch`. -/
theorem dispatchSlice_exact_unique (host : CpuSpec) (entries : List FatArchEntry)
    (hnd : NoDuplicateArch entries) (e : FatArchEntry)
    (hmem : e ∈ entries) (hkey : e.cpu.archKey = host.archKey) :
    dispatchSlice host entries = some e := by
  unfold dispatchSlice
  rw [findExactSlice_unique host entries hnd e hmem hkey]

/-- When no slice matches `host.cputype`, `dispatchSlice` returns `none` (`EBADARCH`). -/
theorem dispatchSlice_none_when_absent (host : CpuSpec) (entries : List FatArchEntry)
    (habs : ∀ e ∈ entries, e.cpu.cputype ≠ host.cputype) :
    dispatchSlice host entries = none := by
  cases h : dispatchSlice host entries with
  | none => rfl
  | some e =>
      exfalso
      rcases dispatchSlice_sound host entries e h with ⟨hmem, hcpu⟩
      exact habs e hmem hcpu

/-- In a dual-arch ARM64 + x86_64 universal binary with `NoDuplicateArch`, ARM64 hosts always
    dispatch to the ARM64 slice and x86_64 hosts always dispatch to the x86_64 slice,
    regardless of slice ordering. -/
theorem dispatchSlice_arm64_x86_64_separation (entries : List FatArchEntry)
    (hnd : NoDuplicateArch entries) (eArm eX64 : FatArchEntry)
    (hArmMem : eArm ∈ entries) (hArmCpu : eArm.cpu = cpuArm64)
    (hX64Mem : eX64 ∈ entries) (hX64Cpu : eX64.cpu = cpuX86_64) :
    dispatchSlice cpuArm64 entries = some eArm ∧
    dispatchSlice cpuX86_64 entries = some eX64 := by
  constructor
  · exact dispatchSlice_exact_unique cpuArm64 entries hnd eArm hArmMem (by rw [hArmCpu])
  · exact dispatchSlice_exact_unique cpuX86_64 entries hnd eX64 hX64Mem (by rw [hX64Cpu])

/-- Capability-bit masking invariance: adding capability bits in the upper byte of `cpusubtype`
    (e.g., `CPU_SUBTYPE_PTRAUTH_ABI` in bits 24..31) does not change `archKey`. -/
theorem archKey_capability_bits_invariant (cputype base cap : Nat) (hbase : base < CPU_SUBTYPE_BASE_MOD) :
    (CpuSpec.mk cputype (cap * CPU_SUBTYPE_BASE_MOD + base)).archKey =
      (CpuSpec.mk cputype base).archKey := by
  unfold CpuSpec.archKey CpuSpec.baseSubtype
  have h1 : (cap * CPU_SUBTYPE_BASE_MOD + base) % CPU_SUBTYPE_BASE_MOD = base := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hbase]
  have h2 : base % CPU_SUBTYPE_BASE_MOD = base := Nat.mod_eq_of_lt hbase
  rw [h1, h2]

/-! ## Section 7: Well-Formedness Specification & Byte-Ownership Uniqueness -/

/-- Input-level validity predicate for slice inputs to `packFatBinary`. -/
def ValidSliceInputs (inputs : List SliceInput) : Prop :=
  (∀ s ∈ inputs, s.alignShift ≤ MAX_FAT_ALIGN) ∧
  (∀ (i j : Nat) (hi : i < inputs.length) (hj : j < inputs.length),
    inputs[i].cpu.archKey = inputs[j].cpu.archKey → i = j)

/-- Structural well-formedness invariant for a complete macOS Mach-O universal fat binary. -/
structure WellFormedFatBinary (fb : FatBinary) : Prop where
  header_in_bounds : fatHeaderBytes fb.fmt fb.entries.length ≤ fb.totalSize
  slices_after_header : ∀ e ∈ fb.entries, fatHeaderBytes fb.fmt fb.entries.length ≤ e.offset
  slices_in_bounds : ∀ e ∈ fb.entries, e.offset + e.size ≤ fb.totalSize
  slices_aligned : ∀ e ∈ fb.entries, e.offset % alignBytes e.alignShift = 0
  slices_align_bounded : ∀ e ∈ fb.entries, e.alignShift ≤ MAX_FAT_ALIGN
  slices_size_exact : ∀ e ∈ fb.entries, e.size = e.payload.length
  slices_pairwise_disjoint :
    ∀ (i j : Nat) (hi : i < fb.entries.length) (hj : j < fb.entries.length),
      i ≠ j → slicesDisjoint fb.entries[i] fb.entries[j]
  unique_arch_keys : NoDuplicateArch fb.entries

/-- `packFatBinary` always produces a `WellFormedFatBinary` from valid slice inputs. -/
theorem packFatBinary_wellFormed (fmt : FatFormat) (inputs : List SliceInput)
    (hvalid : ValidSliceInputs inputs) :
    WellFormedFatBinary (packFatBinary fmt inputs) := by
  rcases hvalid with ⟨halign, huniq⟩
  refine {
    header_in_bounds := packFatBinary_header_le_total fmt inputs
    slices_after_header := ?_
    slices_in_bounds := ?_
    slices_aligned := ?_
    slices_align_bounded := ?_
    slices_size_exact := ?_
    slices_pairwise_disjoint := packFatBinary_pairwise_disjoint fmt inputs
    unique_arch_keys := ?_
  }
  · intro e he
    rw [packFatBinary_entries_length]
    exact (packSlicesAux_entry_props (fatHeaderBytes fmt inputs.length) inputs e he).1
  · intro e he
    exact (packSlicesAux_entry_props (fatHeaderBytes fmt inputs.length) inputs e he).2.1
  · intro e he
    exact (packSlicesAux_entry_props (fatHeaderBytes fmt inputs.length) inputs e he).2.2.1
  · intro e he
    rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
    have hi' : i < inputs.length := by rw [packFatBinary_entries_length] at hi; exact hi
    have hpres := packSlicesAux_preserves_input (fatHeaderBytes fmt inputs.length) inputs i hi'
    have hshift : (packFatBinary fmt inputs).entries[i].alignShift = inputs[i].alignShift := hpres.2.1
    rw [hshift]
    exact halign inputs[i] (List.getElem_mem hi')
  · intro e he
    exact (packSlicesAux_entry_props (fatHeaderBytes fmt inputs.length) inputs e he).2.2.2
  · intro i j hi hj hkey
    have hi' : i < inputs.length := by rw [packFatBinary_entries_length] at hi; exact hi
    have hj' : j < inputs.length := by rw [packFatBinary_entries_length] at hj; exact hj
    have hpi := (packSlicesAux_preserves_input (fatHeaderBytes fmt inputs.length) inputs i hi').1
    have hpj := (packSlicesAux_preserves_input (fatHeaderBytes fmt inputs.length) inputs j hj').1
    have hkey' : inputs[i].cpu.archKey = inputs[j].cpu.archKey := by
      simpa only [packFatBinary, hpi, hpj] using hkey
    exact huniq i j hi' hj' hkey'

/-- Unique byte ownership: in any `WellFormedFatBinary`, no byte belongs both to the header
    and a slice, and no byte belongs to two distinct slices. -/
theorem wellFormed_unique_byte_owner {fb : FatBinary} (hwf : WellFormedFatBinary fb) :
    (∀ e ∈ fb.entries, ∀ b, ¬ (inHeader fb b ∧ inSlice e b)) ∧
    (∀ (i j : Nat) (hi : i < fb.entries.length) (hj : j < fb.entries.length) (b : Nat),
      inSlice fb.entries[i] b → inSlice fb.entries[j] b → i = j) := by
  constructor
  · intro e he b ⟨hhdr, ⟨hoff, _⟩⟩
    have hge := hwf.slices_after_header e he
    unfold inHeader at hhdr
    omega
  · intro i j hi hj b hbi hbj
    by_cases hij : i = j
    · exact hij
    · exfalso
      exact slicesDisjoint_no_common_byte (hwf.slices_pairwise_disjoint i j hi hj hij) b ⟨hbi, hbj⟩

/-! ## Section 8: Concrete Negative-Control Counterexample & Refutation Theorems -/

/-- Negative Control 1: An ARM64 slice (`alignShift = 14`, 16 KiB) placed at offset `4096`
    (4 KiB) violates 16 KiB alignment and is rejected by `WellFormedFatBinary`. -/
def badUnalignedArm64Entry : FatArchEntry :=
  { cpu := cpuArm64
    offset := 4096
    size := 4
    alignShift := PAGE_SHIFT_ARM64
    payload := [0xCF, 0xFA, 0xED, 0xFE] }

def badUnalignedFatBinary : FatBinary :=
  { fmt := .fat32
    entries := [badUnalignedArm64Entry]
    totalSize := 4100 }

theorem neg_unaligned_arm64_slice_rejected : ¬ WellFormedFatBinary badUnalignedFatBinary := by
  intro hwf
  have hal := hwf.slices_aligned badUnalignedArm64Entry (by simp [badUnalignedFatBinary])
  have hneq : badUnalignedArm64Entry.offset % alignBytes badUnalignedArm64Entry.alignShift ≠ 0 := by
    decide
  exact hneq hal

/-- Negative Control 2: A slice placed at offset `16` when `fatHeaderBytes fat32 2 = 48`
    overlaps the `fat_arch` directory table and is rejected by `WellFormedFatBinary`. -/
def badHeaderOverlapEntries : List FatArchEntry :=
  [ { cpu := cpuArm64, offset := 16, size := 4, alignShift := 4, payload := [1, 2, 3, 4] },
    { cpu := cpuX86_64, offset := 4096, size := 4, alignShift := 12, payload := [5, 6, 7, 8] } ]

def badHeaderOverlapFatBinary : FatBinary :=
  { fmt := .fat32
    entries := badHeaderOverlapEntries
    totalSize := 4100 }

theorem neg_header_slice_overlap_rejected : ¬ WellFormedFatBinary badHeaderOverlapFatBinary := by
  intro hwf
  have hge := hwf.slices_after_header
    { cpu := cpuArm64, offset := 16, size := 4, alignShift := 4, payload := [1, 2, 3, 4] }
    (by simp [badHeaderOverlapFatBinary, badHeaderOverlapEntries])
  have hlt : ¬ (fatHeaderBytes .fat32 2 ≤ 16) := by decide
  exact hlt hge

/-- Negative Control 3: Two slices `[16384, 36864)` and `[32768, 49152)` overlap at byte `32768`
    and are rejected by `WellFormedFatBinary`. -/
def badOverlapSlice0 : FatArchEntry :=
  { cpu := cpuArm64, offset := 16384, size := 20480, alignShift := 14, payload := [] }

def badOverlapSlice1 : FatArchEntry :=
  { cpu := cpuX86_64, offset := 32768, size := 16384, alignShift := 12, payload := [] }

def badInterSliceOverlapFatBinary : FatBinary :=
  { fmt := .fat32
    entries := [badOverlapSlice0, badOverlapSlice1]
    totalSize := 49152 }

theorem neg_inter_slice_overlap_rejected : ¬ WellFormedFatBinary badInterSliceOverlapFatBinary := by
  intro hwf
  have hdisj := hwf.slices_pairwise_disjoint 0 1 (by decide) (by decide) (by decide)
  have hcommon : inSlice badOverlapSlice0 32768 ∧ inSlice badOverlapSlice1 32768 := by
    constructor <;> simp [inSlice, badOverlapSlice0, badOverlapSlice1]
  exact slicesDisjoint_no_common_byte hdisj 32768 hcommon

/-- Negative Control 4: Duplicate `(CPU_TYPE_ARM64, CPU_SUBTYPE_ARM64_ALL)` entries violate
    `NoDuplicateArch` and are rejected by `WellFormedFatBinary`. -/
def badDupArm64FatBinary : FatBinary :=
  { fmt := .fat32
    entries :=
      [ { cpu := cpuArm64, offset := 16384, size := 4, alignShift := 14, payload := [1, 2, 3, 4] },
        { cpu := cpuArm64, offset := 32768, size := 4, alignShift := 14, payload := [9, 9, 9, 9] } ]
    totalSize := 32772 }

theorem neg_duplicate_cputype_rejected : ¬ WellFormedFatBinary badDupArm64FatBinary := by
  intro hwf
  have heq := hwf.unique_arch_keys 0 1 (by decide) (by decide) (by decide)
  omega

/-- Negative Control 5: An x86_64-only fat binary cleanly refuses to dispatch on an ARM64 host
    (`dispatchSlice = none`), preventing cross-architecture execution corruption. -/
def x86OnlyFatBinary : FatBinary :=
  packFatBinary .fat32
    [ { cpu := cpuX86_64, alignShift := PAGE_SHIFT_X86_64, payload := [0xCF, 0xFA, 0xED, 0xFE] } ]

theorem neg_wrong_arch_dispatch_fails :
    dispatchSlice cpuArm64 x86OnlyFatBinary.entries = none := by
  apply dispatchSlice_none_when_absent
  intro e he
  simp [x86OnlyFatBinary, packFatBinary, packSlicesAux] at he
  rw [he]
  decide

/-! ## Section 9: Master Soundness Theorem & Zero-Trust Axiom Verification -/

/-- Master Soundness Theorem for macOS Mach-O Universal Fat Binary Packing, Alignment,
    Zero-Overlap Layout, Serialization Round-Trip, and `CPU_TYPE` Dispatch:
    For any format (`fat32` or `fat64`) and valid slice inputs `inputs`, `packFatBinary fmt inputs`
    satisfies:
      1. `WellFormedFatBinary` (alignment, bounds, exact sizes, pairwise disjointness, unique arch keys),
      2. Unique byte ownership (header/slice disjointness and slice/slice disjointness),
      3. Exact emitted byte image length (`(emitFatBytes fb).length = fb.totalSize`),
      4. Bit-exact slice extraction for every packed slice,
      5. Deterministic exact `CPU_TYPE` dispatch and bit-exact payload recovery for every input slice `i`. -/
theorem macho_universal_fat_binary_master_soundness
    (fmt : FatFormat) (inputs : List SliceInput) (hvalid : ValidSliceInputs inputs) :
    let fb := packFatBinary fmt inputs
    let img := emitFatBytes fb
    WellFormedFatBinary fb ∧
    (∀ e ∈ fb.entries, ∀ b, ¬ (inHeader fb b ∧ inSlice e b)) ∧
    (∀ (i j : Nat) (hi : i < fb.entries.length) (hj : j < fb.entries.length) (b : Nat),
      inSlice fb.entries[i] b → inSlice fb.entries[j] b → i = j) ∧
    img.length = fb.totalSize ∧
    (∀ e ∈ fb.entries, extractSliceBytes img e = e.payload) ∧
    (∀ (i : Nat) (hi : i < inputs.length),
      ∃ e, dispatchSlice inputs[i].cpu fb.entries = some e ∧
           e.offset % alignBytes inputs[i].alignShift = 0 ∧
           extractSliceBytes img e = inputs[i].payload) := by
  intro fb img
  have hwf : WellFormedFatBinary fb := packFatBinary_wellFormed fmt inputs hvalid
  have hown := wellFormed_unique_byte_owner hwf
  refine ⟨hwf, hown.1, hown.2, emitFatBytes_pack_length fmt inputs,
          packFatBinary_extract_roundtrip fmt inputs, ?_⟩
  intro i hi
  have hi' : i < fb.entries.length := by
    change i < (packFatBinary fmt inputs).entries.length
    rw [packFatBinary_entries_length]
    exact hi
  let e := fb.entries[i]'hi'
  have hmem : e ∈ fb.entries := List.getElem_mem hi'
  have hpres := packSlicesAux_preserves_input (fatHeaderBytes fmt inputs.length) inputs i hi
  have hcpu : e.cpu = inputs[i].cpu := hpres.1
  have hshift : e.alignShift = inputs[i].alignShift := hpres.2.1
  have hpay : e.payload = inputs[i].payload := hpres.2.2.1
  refine ⟨e, ?_, ?_, ?_⟩
  · exact dispatchSlice_exact_unique inputs[i].cpu fb.entries hwf.unique_arch_keys e hmem
      (by rw [hcpu])
  · rw [← hshift]
    exact hwf.slices_aligned e hmem
  · rw [packFatBinary_extract_roundtrip fmt inputs e hmem, hpay]

#print axioms ZedVerify.MachOUniversalFatBinaryAlignSound.macho_universal_fat_binary_master_soundness

end ZedVerify.MachOUniversalFatBinaryAlignSound
