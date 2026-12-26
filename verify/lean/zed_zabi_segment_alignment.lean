/-
  ZABI v1 Segment Page-Alignment and Non-Overlap Invariants
  Standalone Lean 4 formalization (`Init` only, zero Mathlib, zero axioms).
  Mechanizes page-alignment, file-alignment, non-overlap, and hardware MMU page-isolation
  for ZABI v1 shared-library layouts across all three native targets:
  1. ELF64 (Linux / BSD): 4 KiB (`4096` B) virtual & file alignment, `PT_LOAD` congruence.
  2. Mach-O Apple Silicon (macOS arm64): 16 KiB (`16384` B) virtual, file & `vmsize` alignment.
  3. PE32+ (Windows x64/arm64): 4 KiB (`4096` B) `SectionAlignment` / 512 B `FileAlignment`.
  4. Unified cross-target validity theorem and negative-control counterexamples.
-/
namespace ZedVerify.ZabiSegmentAlignment

/-! ## 1. Alignment Arithmetic -/

def aligned (x a : Nat) : Prop := x % a = 0
def alignUp (x a : Nat) : Nat := if a = 0 then x else a * ((x + a - 1) / a)
theorem alignUp_pos_eq (x a : Nat) (ha : 0 < a) : alignUp x a = a * ((x + a - 1) / a) := by
  unfold alignUp; have hne : a ≠ 0 := Nat.ne_of_gt ha; simp [hne]
theorem alignUp_aligned (x a : Nat) (ha : 0 < a) : aligned (alignUp x a) a := by
  rw [aligned, alignUp_pos_eq x a ha]; exact Nat.mul_mod_right a ((x + a - 1) / a)
theorem alignUp_ge (x a : Nat) (ha : 0 < a) : x ≤ alignUp x a := by
  rw [alignUp_pos_eq x a ha]
  have hdiv := Nat.div_add_mod (x + a - 1) a
  have hmod : (x + a - 1) % a < a := Nat.mod_lt _ ha
  omega
theorem alignUp_lt_add (x a : Nat) (ha : 0 < a) : alignUp x a < x + a := by
  rw [alignUp_pos_eq x a ha]; have hdiv := Nat.div_add_mod (x + a - 1) a; omega
theorem alignUp_idempotent_of_aligned (x a : Nat) (ha : 0 < a) (h : aligned x a) :
    alignUp x a = x := by
  rw [alignUp_pos_eq x a ha]
  have hx : x = a * (x / a) := by have hdiv := Nat.div_add_mod x a; rw [aligned] at h; omega
  have hq : (x + a - 1) / a = x / a := by
    have h1 : x + a - 1 = (a - 1) + a * (x / a) := by omega
    rw [h1, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (by omega)]; omega
  rw [hq]; exact hx.symm
theorem alignUp_idempotent (x a : Nat) (ha : 0 < a) : alignUp (alignUp x a) a = alignUp x a :=
  alignUp_idempotent_of_aligned (alignUp x a) a ha (alignUp_aligned x a ha)
theorem alignUp_mono {x y a : Nat} (ha : 0 < a) (hxy : x ≤ y) : alignUp x a ≤ alignUp y a := by
  rw [alignUp_pos_eq x a ha, alignUp_pos_eq y a ha]
  exact Nat.mul_le_mul_left a (Nat.div_le_div_right (by omega))
theorem alignUp_minimal {x y a : Nat} (ha : 0 < a) (hxy : x ≤ y) (hy : aligned y a) :
    alignUp x a ≤ y := by
  have h1 := alignUp_mono ha hxy; rw [alignUp_idempotent_of_aligned y a ha hy] at h1; exact h1
theorem aligned_of_dvd {x a b : Nat} (hdvd : b ∣ a) (hx : aligned x a) : aligned x b := by
  rcases hdvd with ⟨k, rfl⟩
  rw [aligned] at hx ⊢
  have hdiv := Nat.div_add_mod x (b * k)
  rw [hx, Nat.add_zero] at hdiv
  have hmul : x = b * (k * (x / (b * k))) := by rw [← Nat.mul_assoc]; exact hdiv.symm
  rw [hmul, Nat.mul_mod_right]
theorem alignUp_le_of_dvd {x a b : Nat} (ha : 0 < a) (hb : 0 < b) (hdvd : b ∣ a) :
    alignUp x b ≤ alignUp x a :=
  alignUp_minimal hb (alignUp_ge x a ha) (aligned_of_dvd hdvd (alignUp_aligned x a ha))
theorem aligned_add {x y a : Nat} (hx : aligned x a) (hy : aligned y a) : aligned (x + y) a := by
  rw [aligned] at hx hy ⊢; rw [Nat.add_mod, hx, hy]; simp
theorem aligned_zero (a : Nat) : aligned 0 a := Nat.zero_mod a

/-! ## 2. Half-Open Address Spans, Non-Overlap, and Page Isolation -/

/-- A half-open byte interval `[base, base + size)`. -/
structure Span where
  base : Nat
  size : Nat
  deriving DecidableEq, Repr
def Span.endAddr (s : Span) : Nat := s.base + s.size
def Span.contains (s : Span) (addr : Nat) : Prop := s.base ≤ addr ∧ addr < s.endAddr
def Span.disjoint (s₁ s₂ : Span) : Prop := s₁.endAddr ≤ s₂.base ∨ s₂.endAddr ≤ s₁.base
theorem Span.disjoint_no_common_addr {s₁ s₂ : Span} (h : s₁.disjoint s₂) :
    ∀ addr, ¬(s₁.contains addr ∧ s₂.contains addr) := by
  intro addr ⟨h1, h2⟩
  unfold Span.contains Span.endAddr at h1 h2; unfold Span.disjoint Span.endAddr at h; omega
inductive ChainOrdered : List Span → Prop where
  | nil : ChainOrdered []
  | single (s : Span) : ChainOrdered [s]
  | cons {s₁ s₂ : Span} {rest : List Span}
      (hsep : s₁.endAddr ≤ s₂.base) (htail : ChainOrdered (s₂ :: rest)) :
      ChainOrdered (s₁ :: s₂ :: rest)
private theorem chainOrdered_le_all {s : Span} {xs : List Span}
    (h : ChainOrdered (s :: xs)) : ∀ t ∈ xs, s.endAddr ≤ t.base := by
  induction xs generalizing s with
  | nil => intro t ht; cases ht
  | cons s₂ rest ih =>
    cases h with
    | cons hsep htail =>
      intro t ht; cases ht with
      | head => exact hsep
      | tail _ hmem => have h2 := ih htail t hmem; unfold Span.endAddr at hsep h2 ⊢; omega
/-- Sequential non-overlap implies full pairwise disjointness across the entire list. -/
theorem chainOrdered_pairwise_disjoint {xs : List Span} (h : ChainOrdered xs) :
    List.Pairwise Span.disjoint xs := by
  induction h with
  | nil => exact List.Pairwise.nil
  | single _ => exact List.Pairwise.cons (by intro t ht; cases ht) List.Pairwise.nil
  | @cons s₁ s₂ rest hsep htail ih =>
    refine List.Pairwise.cons ?_ ih
    intro t ht; exact Or.inl (chainOrdered_le_all (ChainOrdered.cons hsep htail) t ht)
/-- Hardware MMU page isolation: if `s₁` ends at or before a page-aligned `s₂.base`,
    every byte in `s₁` resides on a strictly lower hardware page than every byte in `s₂`. -/
theorem page_isolated_of_aligned_boundary {s₁ s₂ : Span} {pageSize : Nat}
    (hp : 0 < pageSize) (hsep : s₁.endAddr ≤ s₂.base) (halign : aligned s₂.base pageSize) :
    ∀ a₁ a₂, s₁.contains a₁ → s₂.contains a₂ → a₁ / pageSize < a₂ / pageSize := by
  intro a₁ a₂ h₁ h₂
  unfold Span.contains Span.endAddr at h₁ h₂; unfold Span.endAddr at hsep; rw [aligned] at halign
  have h1lt : a₁ < s₂.base := by omega
  have hdiv_s2 := Nat.div_add_mod s₂.base pageSize; rw [halign, Nat.add_zero] at hdiv_s2
  have hdiv_a1 := Nat.div_add_mod a₁ pageSize
  have hlt_q : a₁ / pageSize < s₂.base / pageSize := by
    match Nat.lt_or_ge (a₁ / pageSize) (s₂.base / pageSize) with
    | Or.inl hlt => exact hlt
    | Or.inr hge => have hmul := Nat.mul_le_mul_left pageSize hge; omega
  have _ := hp; exact Nat.lt_of_lt_of_le hlt_q (Nat.div_le_div_right h₂.1)

/-! ## 3. ZABI v1 Target Formats and Segment Representation -/

def elfPageSize : Nat := 4096
def machoArm64PageSize : Nat := 16384
def peSectionAlign : Nat := 4096
def peFileAlign : Nat := 512
theorem peFileAlign_dvd_peSectionAlign : peFileAlign ∣ peSectionAlign := ⟨8, rfl⟩
theorem elfPageSize_dvd_machoArm64PageSize : elfPageSize ∣ machoArm64PageSize := ⟨4, rfl⟩
inductive TargetFormat where
  | elf64 | machoArm64 | pe32Plus
  deriving DecidableEq, Repr
def TargetFormat.vaPageSize : TargetFormat → Nat
  | .elf64 => elfPageSize | .machoArm64 => machoArm64PageSize | .pe32Plus => peSectionAlign
def TargetFormat.fileAlign : TargetFormat → Nat
  | .elf64 => elfPageSize | .machoArm64 => machoArm64PageSize | .pe32Plus => peFileAlign
theorem TargetFormat.fileAlign_dvd_vaPageSize (fmt : TargetFormat) :
    fmt.fileAlign ∣ fmt.vaPageSize := by
  cases fmt
  · exact ⟨1, rfl⟩
  · exact ⟨1, rfl⟩
  · exact peFileAlign_dvd_peSectionAlign
structure Segment where
  fileOff  : Nat
  fileSize : Nat
  vaddr    : Nat
  memSize  : Nat
  deriving DecidableEq, Repr
def Segment.fileSpan (s : Segment) : Span := ⟨s.fileOff, s.fileSize⟩
def Segment.vaSpan (s : Segment) : Span := ⟨s.vaddr, s.memSize⟩
structure ZabiDylibSizes where
  hdrSize      : Nat
  textSize     : Nat
  rodataSize   : Nat
  gotRelroSize : Nat
  dataFileSize : Nat
  bssSize      : Nat
  linkeditSize : Nat
  deriving DecidableEq, Repr

/-! ## 4. ELF64 (4 KiB) ZABI v1 Shared-Library Layout -/

def buildElf64Layout (sz : ZabiDylibSizes) : List Segment :=
  let p := elfPageSize
  let textOff := alignUp sz.hdrSize p
  let roOff   := alignUp (textOff + sz.textSize) p
  let gotOff  := alignUp (roOff + sz.rodataSize) p
  let dataOff := alignUp (gotOff + sz.gotRelroSize) p
  [ ⟨textOff, sz.textSize, textOff, sz.textSize⟩,
    ⟨roOff, sz.rodataSize, roOff, sz.rodataSize⟩,
    ⟨gotOff, sz.gotRelroSize, gotOff, sz.gotRelroSize⟩,
    ⟨dataOff, sz.dataFileSize, dataOff, sz.dataFileSize + sz.bssSize⟩ ]
theorem elf64_all_vaddr_aligned (sz : ZabiDylibSizes) :
    ∀ s ∈ buildElf64Layout sz, aligned s.vaddr elfPageSize := by
  intro s hs; have hp : 0 < elfPageSize := by decide
  simp only [buildElf64Layout, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> exact alignUp_aligned _ _ hp
theorem elf64_all_fileOff_aligned (sz : ZabiDylibSizes) :
    ∀ s ∈ buildElf64Layout sz, aligned s.fileOff elfPageSize := by
  intro s hs; have hp : 0 < elfPageSize := by decide
  simp only [buildElf64Layout, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> exact alignUp_aligned _ _ hp
/-- System V ELF64 `PT_LOAD` congruence: `p_vaddr ≡ p_offset (mod 4096)`. -/
theorem elf64_pt_load_congruence (sz : ZabiDylibSizes) :
    ∀ s ∈ buildElf64Layout sz, s.vaddr % elfPageSize = s.fileOff % elfPageSize := by
  intro s hs; rw [elf64_all_vaddr_aligned sz s hs, elf64_all_fileOff_aligned sz s hs]
theorem elf64_fileSize_le_memSize (sz : ZabiDylibSizes) :
    ∀ s ∈ buildElf64Layout sz, s.fileSize ≤ s.memSize := by
  intro s hs; simp only [buildElf64Layout, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> simp
theorem elf64_va_chain_ordered (sz : ZabiDylibSizes) :
    ChainOrdered ((buildElf64Layout sz).map Segment.vaSpan) := by
  have hp : 0 < elfPageSize := by decide
  simp only [buildElf64Layout, List.map_cons, List.map_nil, Segment.vaSpan]
  exact ChainOrdered.cons (alignUp_ge _ _ hp) (ChainOrdered.cons (alignUp_ge _ _ hp)
    (ChainOrdered.cons (alignUp_ge _ _ hp) (ChainOrdered.single _)))
theorem elf64_file_chain_ordered_with_hdr (sz : ZabiDylibSizes) :
    ChainOrdered (⟨0, sz.hdrSize⟩ :: (buildElf64Layout sz).map Segment.fileSpan) := by
  have hp : 0 < elfPageSize := by decide
  simp only [buildElf64Layout, List.map_cons, List.map_nil, Segment.fileSpan]
  refine ChainOrdered.cons ?_ (ChainOrdered.cons (alignUp_ge _ _ hp)
    (ChainOrdered.cons (alignUp_ge _ _ hp) (ChainOrdered.cons (alignUp_ge _ _ hp) (ChainOrdered.single _))))
  simpa [Span.endAddr] using alignUp_ge sz.hdrSize elfPageSize hp

/-! ## 5. Mach-O Apple Silicon (16 KiB) ZABI v1 Shared-Library Layout -/

def buildMachoArm64Layout (sz : ZabiDylibSizes) : List Segment :=
  let p := machoArm64PageSize
  let textVm   := alignUp (sz.hdrSize + sz.textSize + sz.rodataSize) p
  let gotVm    := alignUp sz.gotRelroSize p
  let dataOff  := textVm + gotVm
  let dataFile := alignUp sz.dataFileSize p
  let dataVm   := alignUp (sz.dataFileSize + sz.bssSize) p
  let leVm     := alignUp sz.linkeditSize p
  [ ⟨0, textVm, 0, textVm⟩, ⟨textVm, gotVm, textVm, gotVm⟩,
    ⟨dataOff, dataFile, dataOff, dataVm⟩,
    ⟨dataOff + dataFile, sz.linkeditSize, dataOff + dataVm, leVm⟩ ]
theorem macho_all_vaddr_aligned_16k (sz : ZabiDylibSizes) :
    ∀ s ∈ buildMachoArm64Layout sz, aligned s.vaddr machoArm64PageSize := by
  intro s hs; have hp : 0 < machoArm64PageSize := by decide
  simp only [buildMachoArm64Layout, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact aligned_zero _
  · exact alignUp_aligned _ _ hp
  · exact aligned_add (alignUp_aligned _ _ hp) (alignUp_aligned _ _ hp)
  · exact aligned_add (aligned_add (alignUp_aligned _ _ hp) (alignUp_aligned _ _ hp)) (alignUp_aligned _ _ hp)
theorem macho_all_fileOff_aligned_16k (sz : ZabiDylibSizes) :
    ∀ s ∈ buildMachoArm64Layout sz, aligned s.fileOff machoArm64PageSize := by
  intro s hs; have hp : 0 < machoArm64PageSize := by decide
  simp only [buildMachoArm64Layout, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact aligned_zero _
  · exact alignUp_aligned _ _ hp
  · exact aligned_add (alignUp_aligned _ _ hp) (alignUp_aligned _ _ hp)
  · exact aligned_add (aligned_add (alignUp_aligned _ _ hp) (alignUp_aligned _ _ hp)) (alignUp_aligned _ _ hp)
/-- Apple Silicon Mach-O kernel invariant: every `LC_SEGMENT_64` `vmsize` is 16 KiB aligned. -/
theorem macho_all_vmsize_aligned_16k (sz : ZabiDylibSizes) :
    ∀ s ∈ buildMachoArm64Layout sz, aligned s.memSize machoArm64PageSize := by
  intro s hs; have hp : 0 < machoArm64PageSize := by decide
  simp only [buildMachoArm64Layout, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> exact alignUp_aligned _ _ hp
theorem macho_fileSize_le_memSize (sz : ZabiDylibSizes) :
    ∀ s ∈ buildMachoArm64Layout sz, s.fileSize ≤ s.memSize := by
  intro s hs; have hp : 0 < machoArm64PageSize := by decide
  simp only [buildMachoArm64Layout, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact Nat.le_refl _
  · exact Nat.le_refl _
  · exact alignUp_mono hp (Nat.le_add_right _ _)
  · exact alignUp_ge _ _ hp
theorem macho_va_4k_compatible (sz : ZabiDylibSizes) :
    ∀ s ∈ buildMachoArm64Layout sz, aligned s.vaddr elfPageSize :=
  fun s hs => aligned_of_dvd elfPageSize_dvd_machoArm64PageSize (macho_all_vaddr_aligned_16k sz s hs)
theorem macho_va_chain_ordered (sz : ZabiDylibSizes) :
    ChainOrdered ((buildMachoArm64Layout sz).map Segment.vaSpan) := by
  simp only [buildMachoArm64Layout, List.map_cons, List.map_nil, Segment.vaSpan]
  exact ChainOrdered.cons (by simp [Span.endAddr]) (ChainOrdered.cons (by simp [Span.endAddr])
    (ChainOrdered.cons (by simp [Span.endAddr]) (ChainOrdered.single _)))
theorem macho_file_chain_ordered (sz : ZabiDylibSizes) :
    ChainOrdered ((buildMachoArm64Layout sz).map Segment.fileSpan) := by
  simp only [buildMachoArm64Layout, List.map_cons, List.map_nil, Segment.fileSpan]
  exact ChainOrdered.cons (by simp [Span.endAddr]) (ChainOrdered.cons (by simp [Span.endAddr])
    (ChainOrdered.cons (by simp [Span.endAddr]) (ChainOrdered.single _)))

/-! ## 6. PE32+ (4 KiB SectionAlignment / 512 B FileAlignment) ZABI v1 Layout -/

def peSizeOfHeaders (sz : ZabiDylibSizes) : Nat := alignUp sz.hdrSize peFileAlign
def buildPe32PlusLayout (sz : ZabiDylibSizes) : List Segment :=
  let sa := peSectionAlign; let fa := peFileAlign
  let hdrRaw   := peSizeOfHeaders sz
  let rdataMem := sz.rodataSize + sz.gotRelroSize
  let dataMem  := sz.dataFileSize + sz.bssSize
  let textRaw  := alignUp sz.textSize fa
  let rdataRaw := alignUp rdataMem fa
  let dataRaw  := alignUp sz.dataFileSize fa
  let relocRaw := alignUp sz.linkeditSize fa
  let textRva  := alignUp hdrRaw sa
  let rdataRva := alignUp (textRva + sz.textSize) sa
  let dataRva  := alignUp (rdataRva + rdataMem) sa
  let relocRva := alignUp (dataRva + dataMem) sa
  [ ⟨hdrRaw, textRaw, textRva, sz.textSize⟩,
    ⟨hdrRaw + textRaw, rdataRaw, rdataRva, rdataMem⟩,
    ⟨hdrRaw + textRaw + rdataRaw, dataRaw, dataRva, dataMem⟩,
    ⟨hdrRaw + textRaw + rdataRaw + dataRaw, relocRaw, relocRva, sz.linkeditSize⟩ ]
def peSizeOfImage (sz : ZabiDylibSizes) : Nat :=
  let sa := peSectionAlign
  let rdataMem := sz.rodataSize + sz.gotRelroSize
  let dataMem  := sz.dataFileSize + sz.bssSize
  let textRva  := alignUp (peSizeOfHeaders sz) sa
  let rdataRva := alignUp (textRva + sz.textSize) sa
  let dataRva  := alignUp (rdataRva + rdataMem) sa
  let relocRva := alignUp (dataRva + dataMem) sa
  alignUp (relocRva + sz.linkeditSize) sa
theorem pe32_headers_aligned_512 (sz : ZabiDylibSizes) :
    aligned (peSizeOfHeaders sz) peFileAlign ∧ sz.hdrSize ≤ peSizeOfHeaders sz :=
  ⟨alignUp_aligned _ _ (by decide), alignUp_ge _ _ (by decide)⟩
theorem pe32_all_rva_aligned_4k (sz : ZabiDylibSizes) :
    ∀ s ∈ buildPe32PlusLayout sz, aligned s.vaddr peSectionAlign := by
  intro s hs; have hsa : 0 < peSectionAlign := by decide
  simp only [buildPe32PlusLayout, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> exact alignUp_aligned _ _ hsa
theorem pe32_all_raw_aligned_512 (sz : ZabiDylibSizes) :
    ∀ s ∈ buildPe32PlusLayout sz, aligned s.fileOff peFileAlign ∧ aligned s.fileSize peFileAlign := by
  intro s hs; have hfa : 0 < peFileAlign := by decide
  simp only [buildPe32PlusLayout, peSizeOfHeaders, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact ⟨alignUp_aligned _ _ hfa, alignUp_aligned _ _ hfa⟩
  · exact ⟨aligned_add (alignUp_aligned _ _ hfa) (alignUp_aligned _ _ hfa), alignUp_aligned _ _ hfa⟩
  · exact ⟨aligned_add (aligned_add (alignUp_aligned _ _ hfa) (alignUp_aligned _ _ hfa))
             (alignUp_aligned _ _ hfa), alignUp_aligned _ _ hfa⟩
  · exact ⟨aligned_add (aligned_add (aligned_add (alignUp_aligned _ _ hfa) (alignUp_aligned _ _ hfa))
             (alignUp_aligned _ _ hfa)) (alignUp_aligned _ _ hfa), alignUp_aligned _ _ hfa⟩
/-- PE32+ raw-size containment: `SizeOfRawData` (512 B aligned) never exceeds
    the 4 KiB-aligned `VirtualSize` footprint of its section. -/
theorem pe32_raw_fits_aligned_va (sz : ZabiDylibSizes) :
    ∀ s ∈ buildPe32PlusLayout sz, s.fileSize ≤ alignUp s.memSize peSectionAlign := by
  intro s hs
  have hsa : 0 < peSectionAlign := by decide
  have hfa : 0 < peFileAlign := by decide
  simp only [buildPe32PlusLayout, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact alignUp_le_of_dvd hsa hfa peFileAlign_dvd_peSectionAlign
  · exact alignUp_le_of_dvd hsa hfa peFileAlign_dvd_peSectionAlign
  · exact Nat.le_trans (alignUp_mono hfa (Nat.le_add_right _ _)) (alignUp_le_of_dvd hsa hfa peFileAlign_dvd_peSectionAlign)
  · exact alignUp_le_of_dvd hsa hfa peFileAlign_dvd_peSectionAlign
theorem pe32_va_chain_ordered_with_hdr (sz : ZabiDylibSizes) :
    ChainOrdered (⟨0, peSizeOfHeaders sz⟩ :: (buildPe32PlusLayout sz).map Segment.vaSpan) := by
  have hsa : 0 < peSectionAlign := by decide
  simp only [buildPe32PlusLayout, List.map_cons, List.map_nil, Segment.vaSpan]
  refine ChainOrdered.cons ?_ (ChainOrdered.cons (alignUp_ge _ _ hsa)
    (ChainOrdered.cons (alignUp_ge _ _ hsa) (ChainOrdered.cons (alignUp_ge _ _ hsa) (ChainOrdered.single _))))
  simpa [Span.endAddr] using alignUp_ge (peSizeOfHeaders sz) peSectionAlign hsa
theorem pe32_file_chain_ordered_with_hdr (sz : ZabiDylibSizes) :
    ChainOrdered (⟨0, peSizeOfHeaders sz⟩ :: (buildPe32PlusLayout sz).map Segment.fileSpan) := by
  simp only [buildPe32PlusLayout, List.map_cons, List.map_nil, Segment.fileSpan]
  exact ChainOrdered.cons (by simp [Span.endAddr]) (ChainOrdered.cons (by simp [Span.endAddr])
    (ChainOrdered.cons (by simp [Span.endAddr]) (ChainOrdered.cons (by simp [Span.endAddr]) (ChainOrdered.single _))))
theorem pe32_sizeOfImage_bounds_all (sz : ZabiDylibSizes) :
    aligned (peSizeOfImage sz) peSectionAlign ∧
    ∀ s ∈ buildPe32PlusLayout sz, s.vaSpan.endAddr ≤ peSizeOfImage sz := by
  have hsa : 0 < peSectionAlign := by decide
  refine ⟨alignUp_aligned _ _ hsa, ?_⟩
  intro s hs
  simp only [buildPe32PlusLayout, peSizeOfImage, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
  have h1 := alignUp_ge (alignUp (peSizeOfHeaders sz) peSectionAlign + sz.textSize) peSectionAlign hsa
  have h2 := alignUp_ge (alignUp (alignUp (peSizeOfHeaders sz) peSectionAlign + sz.textSize) peSectionAlign + (sz.rodataSize + sz.gotRelroSize)) peSectionAlign hsa
  have h3 := alignUp_ge (alignUp (alignUp (alignUp (peSizeOfHeaders sz) peSectionAlign + sz.textSize) peSectionAlign + (sz.rodataSize + sz.gotRelroSize)) peSectionAlign + (sz.dataFileSize + sz.bssSize)) peSectionAlign hsa
  have h4 := alignUp_ge (alignUp (alignUp (alignUp (alignUp (peSizeOfHeaders sz) peSectionAlign + sz.textSize) peSectionAlign + (sz.rodataSize + sz.gotRelroSize)) peSectionAlign + (sz.dataFileSize + sz.bssSize)) peSectionAlign + sz.linkeditSize) peSectionAlign hsa
  rcases hs with rfl | rfl | rfl | rfl <;> simp only [Segment.vaSpan, Span.endAddr] <;> omega

/-! ## 7. Unified ZABI v1 Master Validity & Hardware Page Isolation -/

def buildZabiLayout (fmt : TargetFormat) (sz : ZabiDylibSizes) : List Segment :=
  match fmt with
  | .elf64 => buildElf64Layout sz | .machoArm64 => buildMachoArm64Layout sz | .pe32Plus => buildPe32PlusLayout sz
structure ZabiLayoutValid (fmt : TargetFormat) (segs : List Segment) : Prop where
  vaAligned    : ∀ s ∈ segs, aligned s.vaddr fmt.vaPageSize
  fileAligned  : ∀ s ∈ segs, aligned s.fileOff fmt.fileAlign
  vaDisjoint   : List.Pairwise Span.disjoint (segs.map Segment.vaSpan)
  fileDisjoint : List.Pairwise Span.disjoint (segs.map Segment.fileSpan)
  pageIsolated : List.Pairwise (fun s₁ s₂ =>
    ∀ a₁ a₂, s₁.vaSpan.contains a₁ → s₂.vaSpan.contains a₂ →
      a₁ / fmt.vaPageSize < a₂ / fmt.vaPageSize) segs
private theorem chainOrdered_page_isolated {segs : List Segment} {pageSize : Nat}
    (hp : 0 < pageSize) (hord : ChainOrdered (segs.map Segment.vaSpan))
    (halign : ∀ s ∈ segs, aligned s.vaddr pageSize) :
    List.Pairwise (fun s₁ s₂ =>
      ∀ a₁ a₂, s₁.vaSpan.contains a₁ → s₂.vaSpan.contains a₂ →
        a₁ / pageSize < a₂ / pageSize) segs := by
  induction segs with
  | nil => exact List.Pairwise.nil
  | cons s rest ih =>
    refine List.Pairwise.cons ?_ ?_
    · intro t ht
      have hsep := chainOrdered_le_all hord t.vaSpan (List.mem_map.mpr ⟨t, ht, rfl⟩)
      exact page_isolated_of_aligned_boundary hp hsep (halign t (List.mem_cons_of_mem s ht))
    · cases rest with
      | nil => exact List.Pairwise.nil
      | cons _ _ =>
        cases hord with
        | cons _ htail => exact ih htail (fun u hu => halign u (List.mem_cons_of_mem s hu))
/-- Master Theorem: for every ZABI v1 native target (`ELF64`, `Mach-O arm64`, `PE32+`)
    and arbitrary payload sizes, `buildZabiLayout` guarantees full page alignment,
    file alignment, VA & file non-overlap, and strict hardware MMU page isolation. -/
theorem zabi_v1_all_targets_valid (fmt : TargetFormat) (sz : ZabiDylibSizes) :
    ZabiLayoutValid fmt (buildZabiLayout fmt sz) := by
  cases fmt with
  | elf64 =>
    have hva := elf64_va_chain_ordered sz
    have hfile : ChainOrdered ((buildElf64Layout sz).map Segment.fileSpan) := by
      cases elf64_file_chain_ordered_with_hdr sz with | cons _ ht => exact ht
    exact ⟨elf64_all_vaddr_aligned sz, elf64_all_fileOff_aligned sz,
           chainOrdered_pairwise_disjoint hva, chainOrdered_pairwise_disjoint hfile,
           chainOrdered_page_isolated (by decide) hva (elf64_all_vaddr_aligned sz)⟩
  | machoArm64 =>
    have hva := macho_va_chain_ordered sz
    exact ⟨macho_all_vaddr_aligned_16k sz, macho_all_fileOff_aligned_16k sz,
           chainOrdered_pairwise_disjoint hva, chainOrdered_pairwise_disjoint (macho_file_chain_ordered sz),
           chainOrdered_page_isolated (by decide) hva (macho_all_vaddr_aligned_16k sz)⟩
  | pe32Plus =>
    have hva : ChainOrdered ((buildPe32PlusLayout sz).map Segment.vaSpan) := by
      cases pe32_va_chain_ordered_with_hdr sz with | cons _ ht => exact ht
    have hfile : ChainOrdered ((buildPe32PlusLayout sz).map Segment.fileSpan) := by
      cases pe32_file_chain_ordered_with_hdr sz with | cons _ ht => exact ht
    exact ⟨pe32_all_rva_aligned_4k sz, fun s hs => (pe32_all_raw_aligned_512 sz s hs).1,
           chainOrdered_pairwise_disjoint hva, chainOrdered_pairwise_disjoint hfile,
           chainOrdered_page_isolated (by decide) hva (pe32_all_rva_aligned_4k sz)⟩

/-! ## 8. Negative-Control Counterexamples -/

theorem neg_elf_4k_violates_macho_16k : ¬ aligned elfPageSize machoArm64PageSize := by
  unfold aligned elfPageSize machoArm64PageSize; decide
theorem neg_4k_boundary_breaks_16k_page_isolation :
    ∃ (s₁ s₂ : Span) (a₁ a₂ : Nat),
      s₁.disjoint s₂ ∧ s₁.contains a₁ ∧ s₂.contains a₂ ∧
      a₁ / machoArm64PageSize = a₂ / machoArm64PageSize :=
  ⟨⟨0, 4096⟩, ⟨4096, 4096⟩, 0, 4096, Or.inl (by decide), ⟨by decide, by decide⟩,
   ⟨by decide, by decide⟩, rfl⟩
theorem neg_pe_unaligned_raw_offset : ¬ aligned 0x180 peFileAlign := by
  unfold aligned peFileAlign; decide

end ZedVerify.ZabiSegmentAlignment
