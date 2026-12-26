/-
  Wave w73 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/CodexB1B2CrossLinkerPayloadPreserveSound.lean

  CODEX B1/B2 Cross-Platform ELF64 / Mach-O 64 / PE32+ Linker Payload Preservation Soundness:
  Formalizes and machine-proves that the ZedPL cross-platform executable linker
  (`zed/selfhost/zedc_full/target_dispatch_link.zed`,
   `zed/selfhost/zedc_full/target_container_audit.zed`) strictly preserves compiled
  `.text`, `.rodata`, `.data`, and relocation sections in the output executable image
  with a verified entry point and zero silent payload discard across ELF64, Mach-O 64,
  and PE32+ targets:

    1. Cross-platform native target and container format taxonomy (`NativeTarget`,
       `ExecContainer`, `SectionKind`, `RelocKind`), container magic/machine constants,
       and verified alignment arithmetic (`alignUp`).
    2. Concrete decidable models of compilation-unit link inputs (`NativeLinkInput`)
       and emitted executable images (`LinkedExecImage`), including section layout
       (`MappedSection`), resolved relocations (`ResolvedReloc`), and fail-closed error
       taxonomy (`LinkError`, `LinkResult`).
    3. Deterministic, aligned, non-overlapping ELF64 / Mach-O 64 / PE32+ executable
       linker (`linkCrossPlatformExec`) with fail-closed validation of `.text`
       non-emptiness, entry symbol/offset bounds, and relocation target/offset safety.
    4. Decidable post-link container & payload preservation auditor (`auditLinkedExec`)
       checking container header identity, section bounds & pairwise non-overlap,
       verified entry point inside `.text`, exact `.text`/`.rodata`/`.data` byte
       preservation, 1-to-1 relocation preservation, and strip hygiene.
    5. Universal soundness theorems covering all 7 native targets (x86_64/aarch64/riscv64
       ELF64, x86_64/aarch64 Mach-O 64, x86_64/aarch64 PE32+): fail-closed rejection of
       empty `.text` and invalid entries/relocations, verbatim `.text`/`.rodata`/`.data`
       preservation, injectivity of linked `.text` payloads, verified entry point,
       pairwise section disjointness, and full post-link audit acceptance.
    6. Concrete positive witnesses across ELF64, Mach-O 64, and PE32+ plus 5 constructive
       negative-control counterexample theorems proving that omitting any preservation
       or container guard admits silent payload discard, dangling relocations, corrupted
       entry points, or overlapping/mismatched container layouts.
    7. Zero-trust kernel axiom audits via `#guard_msgs in #print axioms`.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/CodexB1B2CrossLinkerPayloadPreserveSound.lean
-/

namespace ZedVerify.CodexB1B2CrossLinkerPayloadPreserveSound

/-! ## Section 1: Cross-Platform Native Target, Container Taxonomy & Alignment -/

/-- Native executable targets supported by the ZedPL cross-platform linker. -/
inductive NativeTarget where
  | x64LinuxElf
  | arm64LinuxElf
  | riscv64LinuxElf
  | x64MacosMacho
  | arm64MacosMacho
  | x64WindowsPe
  | arm64WindowsPe
  deriving DecidableEq, Repr

/-- Executable binary container family. -/
inductive ExecContainer where
  | elf64Exec
  | macho64Exec
  | pe32PlusExec
  deriving DecidableEq, Repr

/-- Linker section kind (`UI_SEC` in `unit_image.zed`). -/
inductive SectionKind where
  | text
  | rodata
  | data
  | unknown
  deriving DecidableEq, Repr

/-- Target relocation encoding kind (`UI_RELOC` in `unit_image.zed`). -/
inductive RelocKind where
  | x64Plt32
  | x64Abs64
  | a64Call26
  | a64Abs64
  | rv64Call
  | rv64Abs64
  | pcRel32
  deriving DecidableEq, Repr

/-- Canonical executable container family for each native target. -/
def targetContainer : NativeTarget → ExecContainer
  | .x64LinuxElf     => .elf64Exec
  | .arm64LinuxElf   => .elf64Exec
  | .riscv64LinuxElf => .elf64Exec
  | .x64MacosMacho   => .macho64Exec
  | .arm64MacosMacho => .macho64Exec
  | .x64WindowsPe    => .pe32PlusExec
  | .arm64WindowsPe  => .pe32PlusExec

/-- Container magic header word:
    - ELF64: `\x7fELF` = `0x464C457F` (LE)
    - Mach-O 64: `MH_MAGIC_64` = `0xFEEDFACF`
    - PE32+: `"PE\0\0"` = `0x00004550` (LE) -/
def containerMagic : ExecContainer → UInt32
  | .elf64Exec    => 0x464C457F
  | .macho64Exec  => 0xFEEDFACF
  | .pe32PlusExec => 0x00004550

/-- Canonical machine / CPU architecture identifier matching `CA_K` in `target_container_audit.zed`. -/
def targetMachineId : NativeTarget → Nat
  | .x64LinuxElf     => 62          -- EM_X86_64
  | .arm64LinuxElf   => 183         -- EM_AARCH64
  | .riscv64LinuxElf => 243         -- EM_RISCV
  | .x64MacosMacho   => 16777223    -- CPU_TYPE_X86_64 (0x01000007)
  | .arm64MacosMacho => 16777228    -- CPU_TYPE_ARM64  (0x0100000C)
  | .x64WindowsPe    => 34404       -- IMAGE_FILE_MACHINE_AMD64 (0x8664)
  | .arm64WindowsPe  => 43620       -- IMAGE_FILE_MACHINE_ARM64 (0xAA64)

/-- Base virtual address for linked executables per container format. -/
def containerImageBase : ExecContainer → Nat
  | .elf64Exec    => 0x400000
  | .macho64Exec  => 0x100000000
  | .pe32PlusExec => 0x140000000

/-- Virtual section alignment per container format (4 KiB for ELF64/PE32+, 16 KiB for Mach-O 64). -/
def containerVaddrAlign : ExecContainer → Nat
  | .elf64Exec    => 4096
  | .macho64Exec  => 16384
  | .pe32PlusExec => 4096

/-- File-offset alignment per container format (16 bytes ELF64, 16 bytes Mach-O 64, 512 bytes PE32+). -/
def containerFileAlign : ExecContainer → Nat
  | .elf64Exec    => 16
  | .macho64Exec  => 16
  | .pe32PlusExec => 512

/-- Reserved container header size in bytes before the first mapped `.text` section. -/
def containerHeaderSize : ExecContainer → Nat
  | .elf64Exec    => 4096
  | .macho64Exec  => 16384
  | .pe32PlusExec => 512

/-- Entry wrapper stub byte size prepended before compiled `.text` (`_start` / hosted `main` stub). -/
def targetEntryStubSize : NativeTarget → Nat
  | .x64LinuxElf     => 16
  | .arm64LinuxElf   => 16
  | .riscv64LinuxElf => 16
  | .x64MacosMacho   => 32
  | .arm64MacosMacho => 32
  | .x64WindowsPe    => 32
  | .arm64WindowsPe  => 32

/-- Deterministic entry stub byte sequence of length `targetEntryStubSize target`. -/
def targetEntryStubBytes (t : NativeTarget) : List UInt8 :=
  List.replicate (targetEntryStubSize t) 0x90

theorem targetEntryStubBytes_length (t : NativeTarget) :
    (targetEntryStubBytes t).length = targetEntryStubSize t := by
  simp [targetEntryStubBytes]

/-- Exact suffix recovery after dropping a prefix of its own length. -/
theorem drop_append_exact {α : Type} (xs ys : List α) :
    (xs ++ ys).drop xs.length = ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, List.drop_succ_cons]
    exact ih

/-- Aligns `v` upward to the next multiple of `a` (identity when `a = 0`). -/
def alignUp (v a : Nat) : Nat :=
  if a = 0 then v else ((v + a - 1) / a) * a

theorem alignUp_ge (v a : Nat) (ha : a > 0) : v ≤ alignUp v a := by
  have hne : a ≠ 0 := Nat.ne_of_gt ha
  simp [alignUp, hne]
  have h1 : v + a - 1 < ((v + a - 1) / a + 1) * a := by
    have hmod := Nat.mod_lt (v + a - 1) ha
    have hdiv := Nat.div_add_mod (v + a - 1) a
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((v + a - 1) / a) a]
    omega
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem alignUp_dvd (v a : Nat) (ha : a > 0) : a ∣ alignUp v a := by
  have hne : a ≠ 0 := Nat.ne_of_gt ha
  simp [alignUp, hne]
  exact Nat.dvd_mul_left a ((v + a - 1) / a)

theorem containerFileAlign_pos (c : ExecContainer) : containerFileAlign c > 0 := by
  cases c <;> decide

theorem containerVaddrAlign_pos (c : ExecContainer) : containerVaddrAlign c > 0 := by
  cases c <;> decide

theorem targetEntryStubSize_pos (t : NativeTarget) : targetEntryStubSize t > 0 := by
  cases t <;> decide

/-! ## Section 2: Compilation Unit Input, Mapped Section & Linked Image Models -/

/-- Relocation entry attached to compiled `.text` (`NativeSectionReloc` in `target_dispatch_link.zed`). -/
structure SectionReloc where
  srcOffset : Nat
  width     : Nat
  kind      : RelocKind
  targetSec : SectionKind
  addend    : Int
  deriving DecidableEq, Repr

/-- Complete compilation-unit link payload (`NativeLinkImage` in `target_dispatch_link.zed`). -/
structure NativeLinkInput where
  textBytes   : List UInt8
  rodataBytes : List UInt8
  dataBytes   : List UInt8
  relocs      : List SectionReloc
  entryName   : String
  entryOffset : Nat
  deriving DecidableEq, Repr

/-- A concrete section mapped into the output executable image. -/
structure MappedSection where
  kind       : SectionKind
  fileOffset : Nat
  vaddr      : Nat
  bytes      : List UInt8
  alignment  : Nat
  executable : Bool
  writable   : Bool
  isRooted   : Bool
  deriving DecidableEq, Repr

/-- A resolved relocation recorded in the linked executable image. -/
structure ResolvedReloc where
  patchFileOffset : Nat
  patchVaddr      : Nat
  width           : Nat
  kind            : RelocKind
  targetSec       : SectionKind
  targetVaddr     : Nat
  addend          : Int
  resolvedValue   : Int
  deriving DecidableEq, Repr

/-- Output executable image produced by the cross-platform linker. -/
structure LinkedExecImage where
  target          : NativeTarget
  container       : ExecContainer
  magic           : UInt32
  machineId       : Nat
  entryVaddr      : Nat
  entryFileOffset : Nat
  entryName       : String
  entryStubSize   : Nat
  sections        : List MappedSection
  resolvedRelocs  : List ResolvedReloc
  strip           : Bool
  hasDwarfSection : Bool
  totalImageSize  : Nat
  deriving DecidableEq, Repr

/-- Fail-closed error taxonomy for cross-platform executable linking. -/
inductive LinkError where
  | emptyTextPayload
  | emptyEntryName
  | entryOffsetOutOfBounds
  | relocZeroWidth
  | invalidRelocOffset
  | relocTargetsMissingSection
  deriving DecidableEq, Repr

/-- Decidable result type for linker validation and executable emission. -/
inductive LinkResult (α : Type) where
  | ok (val : α)
  | error (err : LinkError)
  deriving DecidableEq, Repr

/-! ## Section 3: Fail-Closed Validation, Layout & Cross-Platform Linker -/

/-- Returns whether `sec` is present (non-empty) in `inp`. `.unknown` is never present. -/
def hasTargetSection (inp : NativeLinkInput) : SectionKind → Bool
  | .text    => !inp.textBytes.isEmpty
  | .rodata  => !inp.rodataBytes.isEmpty
  | .data    => !inp.dataBytes.isEmpty
  | .unknown => false

/-- Fail-closed validation of a single relocation against `inp`. -/
def validateReloc (inp : NativeLinkInput) (r : SectionReloc) : LinkResult Unit :=
  if r.width == 0 then
    .error .relocZeroWidth
  else if r.srcOffset + r.width > inp.textBytes.length then
    .error .invalidRelocOffset
  else if !hasTargetSection inp r.targetSec then
    .error .relocTargetsMissingSection
  else
    .ok ()

/-- Fail-closed validation of all relocations in `rs`. -/
def validateRelocs (inp : NativeLinkInput) : List SectionReloc → LinkResult Unit
  | []      => .ok ()
  | r :: rs =>
    match validateReloc inp r with
    | .error e => .error e
    | .ok ()   => validateRelocs inp rs

/-- Lookup the mapped section of kind `k` in `secs`. -/
def findSection (k : SectionKind) : List MappedSection → Option MappedSection
  | []      => none
  | s :: ss => if s.kind == k then some s else findSection k ss

/-- Computes the resolved relocation target virtual address from the mapped layout. -/
def lookupSectionVaddr (secs : List MappedSection) (k : SectionKind) : Nat :=
  match findSection k secs with
  | some s => s.vaddr
  | none   => 0

/-- Computes a resolved relocation value (PC-relative or absolute) from mapped addresses. -/
def computeRelocValue (kind : RelocKind) (patchVaddr targetVaddr : Nat) (addend : Int) : Int :=
  match kind with
  | .x64Abs64 | .a64Abs64 | .rv64Abs64 =>
    Int.ofNat targetVaddr + addend
  | .x64Plt32 | .a64Call26 | .rv64Call | .pcRel32 =>
    Int.ofNat targetVaddr - Int.ofNat patchVaddr + addend

/-- Resolves one validated relocation against the `.text` base and mapped section table. -/
def resolveReloc (textFileOff textVaddr stubSz : Nat) (secs : List MappedSection)
    (r : SectionReloc) : ResolvedReloc :=
  let patchF := textFileOff + stubSz + r.srcOffset
  let patchV := textVaddr + stubSz + r.srcOffset
  let tgtV   := lookupSectionVaddr secs r.targetSec
  { patchFileOffset := patchF
    patchVaddr      := patchV
    width           := r.width
    kind            := r.kind
    targetSec       := r.targetSec
    targetVaddr     := tgtV
    addend          := r.addend
    resolvedValue   := computeRelocValue r.kind patchV tgtV r.addend }

/-- Deterministic cross-platform executable linker (`CODEX B1/B2`).
    Fails closed on empty `.text`, empty entry name, out-of-bounds entry offset,
    or invalid/dangling relocations. Strictly preserves `.text`, non-empty `.rodata`,
    non-empty `.data`, and every relocation in aligned, non-overlapping sections. -/
def linkCrossPlatformExec (target : NativeTarget) (inp : NativeLinkInput) (strip : Bool) :
    LinkResult LinkedExecImage :=
  if inp.textBytes.isEmpty then
    .error .emptyTextPayload
  else if inp.entryName.isEmpty then
    .error .emptyEntryName
  else if inp.entryOffset ≥ inp.textBytes.length then
    .error .entryOffsetOutOfBounds
  else
    match validateRelocs inp inp.relocs with
    | .error e => .error e
    | .ok ()   =>
      let cont   := targetContainer target
      let fAlign := containerFileAlign cont
      let vAlign := containerVaddrAlign cont
      let hdrSz  := containerHeaderSize cont
      let baseV  := containerImageBase cont
      let stubSz := targetEntryStubSize target
      let stubBs := targetEntryStubBytes target
      -- Section 1: `.text` (entry stub + verbatim compiled `.text` payload)
      let textFileOff := alignUp hdrSz fAlign
      let textVaddr   := baseV + alignUp hdrSz vAlign
      let textAll     := stubBs ++ inp.textBytes
      let textSec : MappedSection :=
        { kind       := .text
          fileOffset := textFileOff
          vaddr      := textVaddr
          bytes      := textAll
          alignment  := fAlign
          executable := true
          writable   := false
          isRooted   := true }
      let nextF1 := alignUp (textFileOff + textAll.length) fAlign
      let nextV1 := alignUp (textVaddr + textAll.length) vAlign
      -- Section 2: `.rodata` (present and rooted iff `inp.rodataBytes` is non-empty)
      let (secs1, nextF2, nextV2) :=
        if inp.rodataBytes.isEmpty then
          ([textSec], nextF1, nextV1)
        else
          let roSec : MappedSection :=
            { kind       := .rodata
              fileOffset := nextF1
              vaddr      := nextV1
              bytes      := inp.rodataBytes
              alignment  := fAlign
              executable := false
              writable   := false
              isRooted   := true }
          ([textSec, roSec],
           alignUp (nextF1 + inp.rodataBytes.length) fAlign,
           alignUp (nextV1 + inp.rodataBytes.length) vAlign)
      -- Section 3: `.data` (present and rooted iff `inp.dataBytes` is non-empty)
      let (allSecs, finalSize) :=
        if inp.dataBytes.isEmpty then
          (secs1, nextF2)
        else
          let dataSec : MappedSection :=
            { kind       := .data
              fileOffset := nextF2
              vaddr      := nextV2
              bytes      := inp.dataBytes
              alignment  := fAlign
              executable := false
              writable   := true
              isRooted   := true }
          (secs1 ++ [dataSec],
           alignUp (nextF2 + inp.dataBytes.length) fAlign)
      let resolved := inp.relocs.map (resolveReloc textFileOff textVaddr stubSz allSecs)
      .ok
        { target          := target
          container       := cont
          magic           := containerMagic cont
          machineId       := targetMachineId target
          entryVaddr      := textVaddr + stubSz + inp.entryOffset
          entryFileOffset := textFileOff + stubSz + inp.entryOffset
          entryName       := inp.entryName
          entryStubSize   := stubSz
          sections        := allSecs
          resolvedRelocs  := resolved
          strip           := strip
          hasDwarfSection := false
          totalImageSize  := finalSize }

/-! ## Section 4: Decidable Post-Link Container & Payload Preservation Auditor -/

/-- Two half-open intervals `[aLo, aLo + aLen)` and `[bLo, bLo + bLen)` are disjoint. -/
def rangesDisjoint (aLo aLen bLo bLen : Nat) : Bool :=
  aLo + aLen ≤ bLo || bLo + bLen ≤ aLo

/-- Two mapped sections have disjoint file ranges and disjoint virtual address ranges. -/
def sectionsDisjoint (a b : MappedSection) : Bool :=
  rangesDisjoint a.fileOffset a.bytes.length b.fileOffset b.bytes.length &&
  rangesDisjoint a.vaddr a.bytes.length b.vaddr b.bytes.length

/-- Pairwise disjointness across all sections in a list. -/
def allSectionsPairwiseDisjoint : List MappedSection → Bool
  | []      => true
  | s :: ss => ss.all (sectionsDisjoint s) && allSectionsPairwiseDisjoint ss

/-- Every mapped section is non-empty, rooted, and lies within `[0, totalImageSize]`. -/
def allSectionsInBounds (totalSz : Nat) (secs : List MappedSection) : Bool :=
  secs.all fun s =>
    !s.bytes.isEmpty && s.isRooted && s.fileOffset + s.bytes.length ≤ totalSz

/-- Verified entry point invariant: entry vaddr and file offset point strictly inside
    the executable, non-writable `.text` section after the entry stub. -/
def entryPointsIntoText (img : LinkedExecImage) : Bool :=
  match findSection .text img.sections with
  | none => false
  | some t =>
    t.executable && !t.writable && !img.entryName.isEmpty &&
    t.fileOffset + img.entryStubSize ≤ img.entryFileOffset &&
    img.entryFileOffset < t.fileOffset + t.bytes.length &&
    t.vaddr + img.entryStubSize ≤ img.entryVaddr &&
    img.entryVaddr < t.vaddr + t.bytes.length

/-- Exact `.text` payload preservation: the compiled `.text` bytes appear verbatim
    immediately after the entry stub inside the mapped `.text` section. -/
def textPayloadPreserved (inp : NativeLinkInput) (img : LinkedExecImage) : Bool :=
  match findSection .text img.sections with
  | none => false
  | some t =>
    !inp.textBytes.isEmpty &&
    t.bytes.drop img.entryStubSize == inp.textBytes

/-- Exact `.rodata` payload preservation: whenever `inp.rodataBytes` is non-empty,
    a rooted, non-executable, non-writable `.rodata` section carries the exact bytes. -/
def rodataPayloadPreserved (inp : NativeLinkInput) (img : LinkedExecImage) : Bool :=
  if inp.rodataBytes.isEmpty then
    true
  else
    match findSection .rodata img.sections with
    | none => false
    | some r =>
      r.isRooted && !r.executable && !r.writable && r.bytes == inp.rodataBytes

/-- Exact `.data` payload preservation: whenever `inp.dataBytes` is non-empty,
    a rooted, non-executable, writable `.data` section carries the exact bytes. -/
def dataPayloadPreserved (inp : NativeLinkInput) (img : LinkedExecImage) : Bool :=
  if inp.dataBytes.isEmpty then
    true
  else
    match findSection .data img.sections with
    | none => false
    | some d =>
      d.isRooted && !d.executable && d.writable && d.bytes == inp.dataBytes

/-- Single resolved relocation validity: non-zero width, patch range strictly inside
    compiled `.text` payload, and target section present with matching base vaddr. -/
def resolvedRelocValid (img : LinkedExecImage) (rr : ResolvedReloc) : Bool :=
  match findSection .text img.sections, findSection rr.targetSec img.sections with
  | some t, some tgt =>
    rr.width > 0 &&
    t.fileOffset + img.entryStubSize ≤ rr.patchFileOffset &&
    rr.patchFileOffset + rr.width ≤ t.fileOffset + t.bytes.length &&
    t.vaddr + img.entryStubSize ≤ rr.patchVaddr &&
    rr.patchVaddr + rr.width ≤ t.vaddr + t.bytes.length &&
    rr.targetVaddr == tgt.vaddr
  | _, _ => false

/-- Relocation preservation: 1-to-1 count preservation (zero silent discard) and every
    resolved relocation is valid inside the linked image. -/
def relocsPreserved (inp : NativeLinkInput) (img : LinkedExecImage) : Bool :=
  img.resolvedRelocs.length == inp.relocs.length &&
  img.resolvedRelocs.all (resolvedRelocValid img)

/-- Container header and strip-hygiene verification. -/
def containerHeaderValid (target : NativeTarget) (img : LinkedExecImage) : Bool :=
  let cont := targetContainer target
  img.target == target &&
  img.container == cont &&
  img.magic == containerMagic cont &&
  img.machineId == targetMachineId target &&
  (!img.strip || !img.hasDwarfSection)

/-- Complete decidable post-link auditor (`CODEX B1/B2`). -/
def auditLinkedExec (target : NativeTarget) (inp : NativeLinkInput)
    (img : LinkedExecImage) : Bool :=
  containerHeaderValid target img &&
  allSectionsInBounds img.totalImageSize img.sections &&
  allSectionsPairwiseDisjoint img.sections &&
  entryPointsIntoText img &&
  textPayloadPreserved inp img &&
  rodataPayloadPreserved inp img &&
  dataPayloadPreserved inp img &&
  relocsPreserved inp img

/-! ## Section 5: Universal Soundness Theorems -/

/-- Helper: `validateRelocs = .ok ()` implies every relocation in `rs` passes `validateReloc`. -/
theorem validateRelocs_ok_forall (inp : NativeLinkInput) (rs : List SectionReloc)
    (h : validateRelocs inp rs = .ok ()) :
    ∀ r ∈ rs, r.width > 0 ∧ r.srcOffset + r.width ≤ inp.textBytes.length ∧
              hasTargetSection inp r.targetSec = true := by
  induction rs with
  | nil =>
    intro r hr
    cases hr
  | cons hd tl ih =>
    intro r hr
    simp only [validateRelocs] at h
    cases hhd : validateReloc inp hd with
    | error e =>
      rw [hhd] at h
      cases h
    | ok u =>
      rw [hhd] at h
      cases hr with
      | head =>
        simp only [validateReloc] at hhd
        by_cases hw : (hd.width == 0) = true
        · simp only [hw, ↓reduceIte] at hhd; cases hhd
        · simp only [hw] at hhd
          by_cases ho : hd.srcOffset + hd.width > inp.textBytes.length
          · simp only [ho, ↓reduceIte] at hhd; cases hhd
          · simp only [ho, ↓reduceIte] at hhd
            by_cases ht : (!hasTargetSection inp hd.targetSec) = true
            · simp only [ht, ↓reduceIte] at hhd; cases hhd
            · have hw0 : hd.width ≠ 0 := by
                intro hzero
                apply hw
                simp [hzero]
              have hts : hasTargetSection inp hd.targetSec = true := by
                cases hcur : hasTargetSection inp hd.targetSec
                · simp [hcur] at ht
                · rfl
              exact ⟨Nat.pos_of_ne_zero hw0, Nat.le_of_not_lt ho, hts⟩
      | tail _ hmem =>
        exact ih h r hmem

/-- **Theorem 1 (`link_rejects_empty_text`)**: Linking an empty `.text` payload ALWAYS
    fails closed with `.error .emptyTextPayload` (zero silent stub fabrication). -/
theorem link_rejects_empty_text (target : NativeTarget) (inp : NativeLinkInput)
    (strip : Bool) (hempty : inp.textBytes = []) :
    linkCrossPlatformExec target inp strip = .error .emptyTextPayload := by
  simp [linkCrossPlatformExec, hempty]

/-- **Theorem 2 (`link_rejects_empty_entry_name`)**: Linking with an empty entry symbol
    name fails closed with `.error .emptyEntryName`. -/
theorem link_rejects_empty_entry_name (target : NativeTarget) (inp : NativeLinkInput)
    (strip : Bool) (htext : inp.textBytes.isEmpty = false) (hname : inp.entryName = "") :
    linkCrossPlatformExec target inp strip = .error .emptyEntryName := by
  simp [linkCrossPlatformExec, htext, hname]

/-- **Theorem 3 (`link_rejects_oob_entry_offset`)**: Linking with an out-of-bounds entry
    offset fails closed with `.error .entryOffsetOutOfBounds`. -/
theorem link_rejects_oob_entry_offset (target : NativeTarget) (inp : NativeLinkInput)
    (strip : Bool) (htext : inp.textBytes.isEmpty = false)
    (hname : inp.entryName.isEmpty = false) (hoob : inp.entryOffset ≥ inp.textBytes.length) :
    linkCrossPlatformExec target inp strip = .error .entryOffsetOutOfBounds := by
  simp [linkCrossPlatformExec, htext, hname, hoob]

/-- Structural helper: unpacks the preconditions from a successful `linkCrossPlatformExec`. -/
private theorem link_ok_elim {target : NativeTarget} {inp : NativeLinkInput} {strip : Bool}
    {img : LinkedExecImage} (h : linkCrossPlatformExec target inp strip = .ok img) :
    inp.textBytes.isEmpty = false ∧
    inp.entryName.isEmpty = false ∧
    inp.entryOffset < inp.textBytes.length ∧
    validateRelocs inp inp.relocs = .ok () := by
  unfold linkCrossPlatformExec at h
  by_cases h1 : inp.textBytes.isEmpty = true
  · simp only [h1, ↓reduceIte] at h; cases h
  · simp only [h1] at h
    by_cases h2 : inp.entryName.isEmpty = true
    · simp only [h2, ↓reduceIte] at h; cases h
    · simp only [h2] at h
      by_cases h3 : inp.entryOffset ≥ inp.textBytes.length
      · simp only [h3, ↓reduceIte] at h; cases h
      · simp only [h3, ↓reduceIte] at h
        have h1f : inp.textBytes.isEmpty = false := by
          cases hb : inp.textBytes.isEmpty
          · rfl
          · exact absurd hb h1
        have h2f : inp.entryName.isEmpty = false := by
          cases hb : inp.entryName.isEmpty
          · rfl
          · exact absurd hb h2
        have h4 : validateRelocs inp inp.relocs = .ok () := by
          cases hv : validateRelocs inp inp.relocs with
          | error e => rw [hv] at h; cases h
          | ok u => cases u; rfl
        exact ⟨h1f, h2f, Nat.lt_of_not_le h3, h4⟩

/-- **Theorem 4 (`link_preserves_text_payload_exact`)**: Every successful link strictly
    preserves the compiled `.text` bytes verbatim after the entry stub (zero silent
    `.text` discard or truncation). -/
theorem link_preserves_text_payload_exact (target : NativeTarget) (inp : NativeLinkInput)
    (strip : Bool) (img : LinkedExecImage)
    (h : linkCrossPlatformExec target inp strip = .ok img) :
    textPayloadPreserved inp img = true := by
  have ⟨h1, h2, h3, h4⟩ := link_ok_elim h
  have h3' : ¬ (inp.entryOffset ≥ inp.textBytes.length) := Nat.not_le.mpr h3
  unfold linkCrossPlatformExec at h
  simp only [h1, h2, h3', h4, ↓reduceIte, Bool.false_eq_true] at h
  cases hro : inp.rodataBytes.isEmpty <;> cases hda : inp.dataBytes.isEmpty <;>
  · simp only [hro, hda, ↓reduceIte, Bool.false_eq_true, LinkResult.ok.injEq] at h
    subst h
    simp only [textPayloadPreserved, List.cons_append, List.nil_append, findSection,
               beq_self_eq_true, ↓reduceIte, h1, Bool.not_false, Bool.true_and]
    rw [← targetEntryStubBytes_length target, drop_append_exact]
    exact beq_self_eq_true inp.textBytes

/-- **Theorem 5 (`link_preserves_rodata_payload_exact`)**: Every successful link strictly
    preserves non-empty `.rodata` payloads verbatim in a rooted read-only section
    (zero silent `.rodata` discard). -/
theorem link_preserves_rodata_payload_exact (target : NativeTarget) (inp : NativeLinkInput)
    (strip : Bool) (img : LinkedExecImage)
    (h : linkCrossPlatformExec target inp strip = .ok img) :
    rodataPayloadPreserved inp img = true := by
  have ⟨h1, h2, h3, h4⟩ := link_ok_elim h
  have h3' : ¬ (inp.entryOffset ≥ inp.textBytes.length) := Nat.not_le.mpr h3
  unfold linkCrossPlatformExec at h
  simp only [h1, h2, h3', h4, ↓reduceIte, Bool.false_eq_true] at h
  cases hro : inp.rodataBytes.isEmpty <;> cases hda : inp.dataBytes.isEmpty <;>
  · simp only [hro, hda, ↓reduceIte, Bool.false_eq_true, LinkResult.ok.injEq] at h
    subst h
    simp [rodataPayloadPreserved, hro, findSection]

/-- **Theorem 6 (`link_preserves_data_payload_exact`)**: Every successful link strictly
    preserves non-empty `.data` payloads verbatim in a rooted writable section. -/
theorem link_preserves_data_payload_exact (target : NativeTarget) (inp : NativeLinkInput)
    (strip : Bool) (img : LinkedExecImage)
    (h : linkCrossPlatformExec target inp strip = .ok img) :
    dataPayloadPreserved inp img = true := by
  have ⟨h1, h2, h3, h4⟩ := link_ok_elim h
  have h3' : ¬ (inp.entryOffset ≥ inp.textBytes.length) := Nat.not_le.mpr h3
  unfold linkCrossPlatformExec at h
  simp only [h1, h2, h3', h4, ↓reduceIte, Bool.false_eq_true] at h
  cases hro : inp.rodataBytes.isEmpty <;> cases hda : inp.dataBytes.isEmpty <;>
  · simp only [hro, hda, ↓reduceIte, Bool.false_eq_true, LinkResult.ok.injEq] at h
    subst h
    simp [dataPayloadPreserved, hda, findSection]

/-- **Theorem 7 (`link_preserves_all_relocs`)**: Every successful link preserves all
    relocations 1-to-1 (zero silent relocation discard) with valid patch bounds inside
    `.text` and verified target section virtual addresses. -/
theorem link_preserves_all_relocs (target : NativeTarget) (inp : NativeLinkInput)
    (strip : Bool) (img : LinkedExecImage)
    (h : linkCrossPlatformExec target inp strip = .ok img) :
    relocsPreserved inp img = true := by
  have ⟨h1, h2, h3, h4⟩ := link_ok_elim h
  have hrel := validateRelocs_ok_forall inp inp.relocs h4
  have h3' : ¬ (inp.entryOffset ≥ inp.textBytes.length) := Nat.not_le.mpr h3
  unfold linkCrossPlatformExec at h
  simp only [h1, h2, h3', h4, ↓reduceIte, Bool.false_eq_true] at h
  cases hro : inp.rodataBytes.isEmpty <;> cases hda : inp.dataBytes.isEmpty <;>
  · simp only [hro, hda, ↓reduceIte, Bool.false_eq_true, LinkResult.ok.injEq] at h
    subst h
    simp only [relocsPreserved, List.length_map, beq_self_eq_true, Bool.true_and,
               List.all_eq_true, List.mem_map]
    intro rr hmem
    rcases hmem with ⟨r, hr, rfl⟩
    have ⟨hw, hoff, hsec⟩ := hrel r hr
    cases hkind : r.targetSec with
    | text =>
      simp [resolvedRelocValid, resolveReloc, lookupSectionVaddr, findSection,
            hkind, targetEntryStubBytes_length]
      exact ⟨⟨hw, by omega⟩, by omega⟩
    | rodata =>
      simp [hasTargetSection, hkind, hro] at hsec
      try (
        simp [resolvedRelocValid, resolveReloc, lookupSectionVaddr, findSection,
              hkind, targetEntryStubBytes_length]
        exact ⟨⟨hw, by omega⟩, by omega⟩)
    | data =>
      simp [hasTargetSection, hkind, hda] at hsec
      try (
        simp [resolvedRelocValid, resolveReloc, lookupSectionVaddr, findSection,
              hkind, targetEntryStubBytes_length]
        exact ⟨⟨hw, by omega⟩, by omega⟩)
    | unknown =>
      simp [hasTargetSection, hkind] at hsec

/-- **Theorem 8 (`link_entry_point_verified_in_text`)**: Every successful link produces
    an executable whose entry virtual address and entry file offset point strictly inside
    the compiled `.text` payload (never unmapped, never into `.rodata`/`.data`). -/
theorem link_entry_point_verified_in_text (target : NativeTarget) (inp : NativeLinkInput)
    (strip : Bool) (img : LinkedExecImage)
    (h : linkCrossPlatformExec target inp strip = .ok img) :
    entryPointsIntoText img = true := by
  have ⟨h1, h2, h3, h4⟩ := link_ok_elim h
  have h3' : ¬ (inp.entryOffset ≥ inp.textBytes.length) := Nat.not_le.mpr h3
  unfold linkCrossPlatformExec at h
  simp only [h1, h2, h3', h4, ↓reduceIte, Bool.false_eq_true] at h
  cases hro : inp.rodataBytes.isEmpty <;> cases hda : inp.dataBytes.isEmpty <;>
  · simp only [hro, hda, ↓reduceIte, Bool.false_eq_true, LinkResult.ok.injEq] at h
    subst h
    simp [entryPointsIntoText, findSection, h2, targetEntryStubBytes_length]
    constructor <;> omega

/-- **Theorem 9 (`link_sections_in_bounds_and_disjoint`)**: Every mapped section in a
    successfully linked executable is non-empty, rooted, within `totalImageSize`, and
    pairwise disjoint in both file offsets and virtual addresses. -/
theorem link_sections_in_bounds_and_disjoint (target : NativeTarget) (inp : NativeLinkInput)
    (strip : Bool) (img : LinkedExecImage)
    (h : linkCrossPlatformExec target inp strip = .ok img) :
    allSectionsInBounds img.totalImageSize img.sections = true ∧
    allSectionsPairwiseDisjoint img.sections = true := by
  have ⟨h1, h2, h3, h4⟩ := link_ok_elim h
  have h3' : ¬ (inp.entryOffset ≥ inp.textBytes.length) := Nat.not_le.mpr h3
  have hfPos : containerFileAlign (targetContainer target) > 0 :=
    containerFileAlign_pos (targetContainer target)
  have hvPos : containerVaddrAlign (targetContainer target) > 0 :=
    containerVaddrAlign_pos (targetContainer target)
  have hstubNonEmpty : (targetEntryStubBytes target ++ inp.textBytes).isEmpty = false := by
    have hlen : (targetEntryStubBytes target).length > 0 := by
      rw [targetEntryStubBytes_length]
      exact targetEntryStubSize_pos target
    cases hxs : targetEntryStubBytes target with
    | nil => simp [hxs] at hlen
    | cons _ _ => rfl
  unfold linkCrossPlatformExec at h
  simp only [h1, h2, h3', h4, ↓reduceIte, Bool.false_eq_true] at h
  cases hro : inp.rodataBytes.isEmpty <;> cases hda : inp.dataBytes.isEmpty
  · -- both rodata and data non-empty
    simp only [hro, hda, ↓reduceIte, Bool.false_eq_true, LinkResult.ok.injEq] at h
    subst h
    have hf1 := alignUp_ge (alignUp (containerHeaderSize (targetContainer target)) (containerFileAlign (targetContainer target)) + (targetEntryStubBytes target ++ inp.textBytes).length) (containerFileAlign (targetContainer target)) hfPos
    have hf2 := alignUp_ge (alignUp (alignUp (containerHeaderSize (targetContainer target)) (containerFileAlign (targetContainer target)) + (targetEntryStubBytes target ++ inp.textBytes).length) (containerFileAlign (targetContainer target)) + inp.rodataBytes.length) (containerFileAlign (targetContainer target)) hfPos
    have hf3 := alignUp_ge (alignUp (alignUp (alignUp (containerHeaderSize (targetContainer target)) (containerFileAlign (targetContainer target)) + (targetEntryStubBytes target ++ inp.textBytes).length) (containerFileAlign (targetContainer target)) + inp.rodataBytes.length) (containerFileAlign (targetContainer target)) + inp.dataBytes.length) (containerFileAlign (targetContainer target)) hfPos
    have hv1 := alignUp_ge (containerImageBase (targetContainer target) + alignUp (containerHeaderSize (targetContainer target)) (containerVaddrAlign (targetContainer target)) + (targetEntryStubBytes target ++ inp.textBytes).length) (containerVaddrAlign (targetContainer target)) hvPos
    have hv2 := alignUp_ge (alignUp (containerImageBase (targetContainer target) + alignUp (containerHeaderSize (targetContainer target)) (containerVaddrAlign (targetContainer target)) + (targetEntryStubBytes target ++ inp.textBytes).length) (containerVaddrAlign (targetContainer target)) + inp.rodataBytes.length) (containerVaddrAlign (targetContainer target)) hvPos
    constructor
    · simp only [allSectionsInBounds, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
                 hstubNonEmpty, hro, hda, Bool.not_false, Bool.true_and, Bool.and_true,
                 Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, ?_, ?_⟩ <;> omega
    · simp only [allSectionsPairwiseDisjoint, List.cons_append, List.nil_append,
                 List.all_cons, List.all_nil, sectionsDisjoint, rangesDisjoint,
                 Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨Or.inl ?_, Or.inl ?_⟩, ⟨Or.inl ?_, Or.inl ?_⟩⟩, ⟨Or.inl ?_, Or.inl ?_⟩⟩ <;> omega
  · -- rodata non-empty, data empty
    simp only [hro, hda, ↓reduceIte, Bool.false_eq_true, LinkResult.ok.injEq] at h
    subst h
    have hf1 := alignUp_ge (alignUp (containerHeaderSize (targetContainer target)) (containerFileAlign (targetContainer target)) + (targetEntryStubBytes target ++ inp.textBytes).length) (containerFileAlign (targetContainer target)) hfPos
    have hf2 := alignUp_ge (alignUp (alignUp (containerHeaderSize (targetContainer target)) (containerFileAlign (targetContainer target)) + (targetEntryStubBytes target ++ inp.textBytes).length) (containerFileAlign (targetContainer target)) + inp.rodataBytes.length) (containerFileAlign (targetContainer target)) hfPos
    have hv1 := alignUp_ge (containerImageBase (targetContainer target) + alignUp (containerHeaderSize (targetContainer target)) (containerVaddrAlign (targetContainer target)) + (targetEntryStubBytes target ++ inp.textBytes).length) (containerVaddrAlign (targetContainer target)) hvPos
    constructor
    · simp only [allSectionsInBounds, List.all_cons, List.all_nil,
                 hstubNonEmpty, hro, Bool.not_false, Bool.true_and, Bool.and_true,
                 Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, ?_⟩ <;> omega
    · simp only [allSectionsPairwiseDisjoint, List.all_cons, List.all_nil,
                 sectionsDisjoint, rangesDisjoint, Bool.and_true,
                 Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
  · -- rodata empty, data non-empty
    simp only [hro, hda, ↓reduceIte, Bool.false_eq_true, LinkResult.ok.injEq] at h
    subst h
    have hf1 := alignUp_ge (alignUp (containerHeaderSize (targetContainer target)) (containerFileAlign (targetContainer target)) + (targetEntryStubBytes target ++ inp.textBytes).length) (containerFileAlign (targetContainer target)) hfPos
    have hf2 := alignUp_ge (alignUp (alignUp (containerHeaderSize (targetContainer target)) (containerFileAlign (targetContainer target)) + (targetEntryStubBytes target ++ inp.textBytes).length) (containerFileAlign (targetContainer target)) + inp.dataBytes.length) (containerFileAlign (targetContainer target)) hfPos
    have hv1 := alignUp_ge (containerImageBase (targetContainer target) + alignUp (containerHeaderSize (targetContainer target)) (containerVaddrAlign (targetContainer target)) + (targetEntryStubBytes target ++ inp.textBytes).length) (containerVaddrAlign (targetContainer target)) hvPos
    constructor
    · simp only [allSectionsInBounds, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
                 hstubNonEmpty, hda, Bool.not_false, Bool.true_and, Bool.and_true,
                 Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, ?_⟩ <;> omega
    · simp only [allSectionsPairwiseDisjoint, List.cons_append, List.nil_append,
                 List.all_cons, List.all_nil, sectionsDisjoint, rangesDisjoint,
                 Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
  · -- both rodata and data empty
    simp only [hro, hda, ↓reduceIte, LinkResult.ok.injEq] at h
    subst h
    have hf1 := alignUp_ge (alignUp (containerHeaderSize (targetContainer target)) (containerFileAlign (targetContainer target)) + (targetEntryStubBytes target ++ inp.textBytes).length) (containerFileAlign (targetContainer target)) hfPos
    constructor
    · simp only [allSectionsInBounds, List.all_cons, List.all_nil,
                 hstubNonEmpty, Bool.not_false, Bool.true_and, Bool.and_true,
                 decide_eq_true_eq]
      omega
    · simp [allSectionsPairwiseDisjoint]

/-- **Theorem 10 (`link_container_header_matches_target`)**: Every successfully linked
    image carries the exact container format, magic word, machine ID, and strip-clean
    DWARF hygiene required by `target`. -/
theorem link_container_header_matches_target (target : NativeTarget) (inp : NativeLinkInput)
    (strip : Bool) (img : LinkedExecImage)
    (h : linkCrossPlatformExec target inp strip = .ok img) :
    containerHeaderValid target img = true := by
  have ⟨h1, h2, h3, h4⟩ := link_ok_elim h
  have h3' : ¬ (inp.entryOffset ≥ inp.textBytes.length) := Nat.not_le.mpr h3
  unfold linkCrossPlatformExec at h
  simp only [h1, h2, h3', h4, ↓reduceIte, Bool.false_eq_true] at h
  cases hro : inp.rodataBytes.isEmpty <;> cases hda : inp.dataBytes.isEmpty <;>
  · simp only [hro, hda, ↓reduceIte, Bool.false_eq_true, LinkResult.ok.injEq] at h
    subst h
    simp [containerHeaderValid]

/-- **Theorem 11 (`link_text_payload_injective`)**: Distinct compiled `.text` payloads
    always produce distinct linked executable images (proving the linker can never
    collapse distinct programs to a shared hardcoded stub). -/
theorem link_text_payload_injective (target : NativeTarget)
    (inp1 inp2 : NativeLinkInput) (strip : Bool)
    (img1 img2 : LinkedExecImage)
    (h1 : linkCrossPlatformExec target inp1 strip = .ok img1)
    (h2 : linkCrossPlatformExec target inp2 strip = .ok img2)
    (hneq : inp1.textBytes ≠ inp2.textBytes) :
    img1 ≠ img2 := by
  intro heq
  subst heq
  have hp1 := link_preserves_text_payload_exact target inp1 strip img1 h1
  have hp2 := link_preserves_text_payload_exact target inp2 strip img1 h2
  unfold textPayloadPreserved at hp1 hp2
  cases hfind : findSection .text img1.sections with
  | none =>
    simp [hfind] at hp1
  | some t =>
    simp only [hfind, Bool.and_eq_true, beq_iff_eq] at hp1 hp2
    exact hneq (hp1.2.symm.trans hp2.2)

/-- **Theorem 12 (`linkCrossPlatformExec_passes_full_audit_sound`)**: Master end-to-end
    soundness theorem across all 7 ELF64, Mach-O 64, and PE32+ targets: every image
    produced by `linkCrossPlatformExec` passes the complete `auditLinkedExec` gate. -/
theorem linkCrossPlatformExec_passes_full_audit_sound
    (target : NativeTarget) (inp : NativeLinkInput) (strip : Bool) (img : LinkedExecImage)
    (h : linkCrossPlatformExec target inp strip = .ok img) :
    auditLinkedExec target inp img = true := by
  have hHdr := link_container_header_matches_target target inp strip img h
  have ⟨hBnd, hDisj⟩ := link_sections_in_bounds_and_disjoint target inp strip img h
  have hEnt := link_entry_point_verified_in_text target inp strip img h
  have hTxt := link_preserves_text_payload_exact target inp strip img h
  have hRo  := link_preserves_rodata_payload_exact target inp strip img h
  have hDat := link_preserves_data_payload_exact target inp strip img h
  have hRel := link_preserves_all_relocs target inp strip img h
  simp [auditLinkedExec, hHdr, hBnd, hDisj, hEnt, hTxt, hRo, hDat, hRel]

/-! ## Section 6: Concrete Positive Witnesses & Negative-Control Counterexamples -/

/-- Sample x86_64/AArch64 link input with `.text`, `.rodata`, `.data`, and 2 relocations. -/
def sampleFullInput : NativeLinkInput :=
  { textBytes   := [0x48, 0x8D, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x05, 0x00, 0x00, 0x00, 0x00, 0xC3]
    rodataBytes := [0x48, 0x65, 0x6C, 0x6C, 0x6F, 0x00] -- "Hello\0"
    dataBytes   := [0x2A, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
    relocs      :=
      [ { srcOffset := 3,  width := 4, kind := .pcRel32, targetSec := .rodata, addend := -4 }
      , { srcOffset := 10, width := 4, kind := .pcRel32, targetSec := .data,   addend := -4 } ]
    entryName   := "main"
    entryOffset := 0 }

/-- Positive Witness 1: x86_64 Linux ELF64 executable preserves `.text`, `.rodata`, `.data`,
    and both relocations with verified entry point and passes full audit. -/
theorem witness_elf64_x64_full_audit :
    (match linkCrossPlatformExec .x64LinuxElf sampleFullInput true with
     | .ok img =>
       img.container == .elf64Exec &&
       img.magic == 0x464C457F &&
       img.machineId == 62 &&
       auditLinkedExec .x64LinuxElf sampleFullInput img
     | .error _ => false) = true := by
  decide

/-- Positive Witness 2: AArch64 macOS Mach-O 64 executable preserves all sections and relocations. -/
theorem witness_macho64_arm64_full_audit :
    (match linkCrossPlatformExec .arm64MacosMacho sampleFullInput true with
     | .ok img =>
       img.container == .macho64Exec &&
       img.magic == 0xFEEDFACF &&
       img.machineId == 16777228 &&
       auditLinkedExec .arm64MacosMacho sampleFullInput img
     | .error _ => false) = true := by
  decide

/-- Positive Witness 3: x86_64 Windows PE32+ executable preserves all sections and relocations. -/
theorem witness_pe32plus_x64_full_audit :
    (match linkCrossPlatformExec .x64WindowsPe sampleFullInput false with
     | .ok img =>
       img.container == .pe32PlusExec &&
       img.magic == 0x00004550 &&
       img.machineId == 34404 &&
       auditLinkedExec .x64WindowsPe sampleFullInput img
     | .error _ => false) = true := by
  decide

/-- Helper: extracts the successfully linked ELF64 image for `sampleFullInput` (used to build
    concrete mutation counterexamples). -/
def baseLinkedElf : LinkedExecImage :=
  match linkCrossPlatformExec .x64LinuxElf sampleFullInput true with
  | .ok img  => img
  | .error _ =>
    { target := .x64LinuxElf, container := .elf64Exec, magic := 0, machineId := 0,
      entryVaddr := 0, entryFileOffset := 0, entryName := "", entryStubSize := 0,
      sections := [], resolvedRelocs := [], strip := true, hasDwarfSection := false,
      totalImageSize := 0 }

/-- **Negative Control 1 (`control_neg1_silent_stub_discard_rejected`)**:
    (a) Passing an empty `.text` payload to `linkCrossPlatformExec` fails closed with
        `.error .emptyTextPayload` (never silently fabricating a stub executable).
    (b) A buggy linker that silently replaces the compiled `.text` payload with a hardcoded
        exit-code stub `[0xB8, 0x00, 0x00, 0x00, 0x00, 0xC3]` is caught and rejected by
        `textPayloadPreserved = false` and `auditLinkedExec = false`. -/
def emptyTextInput : NativeLinkInput :=
  { sampleFullInput with textBytes := [], relocs := [] }

def buggyStubReplacedImage : LinkedExecImage :=
  { baseLinkedElf with
    sections := baseLinkedElf.sections.map fun s =>
      if s.kind == .text then
        { s with bytes := targetEntryStubBytes .x64LinuxElf ++ [0xB8, 0x00, 0x00, 0x00, 0x00, 0xC3] }
      else s }

theorem control_neg1_silent_stub_discard_rejected :
    linkCrossPlatformExec .x64LinuxElf emptyTextInput true = .error .emptyTextPayload ∧
    textPayloadPreserved sampleFullInput buggyStubReplacedImage = false ∧
    auditLinkedExec .x64LinuxElf sampleFullInput buggyStubReplacedImage = false := by
  decide

/-- **Negative Control 2 (`control_neg2_silent_rodata_discard_rejected`)**:
    A buggy linker that silently drops `.rodata` from the emitted executable sections is
    caught and rejected by `rodataPayloadPreserved = false` and `auditLinkedExec = false`. -/
def buggyRodataDroppedImage : LinkedExecImage :=
  { baseLinkedElf with
    sections := baseLinkedElf.sections.filter fun s => s.kind != .rodata }

theorem control_neg2_silent_rodata_discard_rejected :
    rodataPayloadPreserved sampleFullInput buggyRodataDroppedImage = false ∧
    auditLinkedExec .x64LinuxElf sampleFullInput buggyRodataDroppedImage = false := by
  decide

/-- **Negative Control 3 (`control_neg3_silent_reloc_discard_and_dangling_rejected`)**:
    (a) A buggy linker that silently drops relocations from `resolvedRelocs` is caught by
        `relocsPreserved = false` and `auditLinkedExec = false`.
    (b) An input whose relocation targets an absent (empty) `.rodata` section is rejected
        fail-closed by `linkCrossPlatformExec` with `.error .relocTargetsMissingSection`. -/
def buggyRelocDroppedImage : LinkedExecImage :=
  { baseLinkedElf with resolvedRelocs := baseLinkedElf.resolvedRelocs.tail }

def danglingRodataRelocInput : NativeLinkInput :=
  { sampleFullInput with rodataBytes := [] }

theorem control_neg3_silent_reloc_discard_and_dangling_rejected :
    relocsPreserved sampleFullInput buggyRelocDroppedImage = false ∧
    auditLinkedExec .x64LinuxElf sampleFullInput buggyRelocDroppedImage = false ∧
    linkCrossPlatformExec .x64MacosMacho danglingRodataRelocInput true =
      .error .relocTargetsMissingSection := by
  decide

/-- **Negative Control 4 (`control_neg4_corrupted_entry_point_rejected`)**:
    A buggy linker that emits an entry virtual address outside the mapped `.text` section
    (pointing to unmapped address `0`) is rejected by `entryPointsIntoText = false` and
    `auditLinkedExec = false`. -/
def buggyEntryPointImage : LinkedExecImage :=
  { baseLinkedElf with entryVaddr := 0 }

theorem control_neg4_corrupted_entry_point_rejected :
    entryPointsIntoText buggyEntryPointImage = false ∧
    auditLinkedExec .x64LinuxElf sampleFullInput buggyEntryPointImage = false := by
  decide

/-- **Negative Control 5 (`control_neg5_overlapping_sections_and_magic_mismatch_rejected`)**:
    (a) A buggy linker that overlaps `.rodata` onto `.text`'s file offset is rejected by
        `allSectionsPairwiseDisjoint = false` and `auditLinkedExec = false`.
    (b) Emitting an ELF64 magic/image for a Windows PE32+ target is rejected by
        `containerHeaderValid = false` and `auditLinkedExec = false`. -/
def buggyOverlappingImage : LinkedExecImage :=
  { baseLinkedElf with
    sections := baseLinkedElf.sections.map fun s =>
      if s.kind == .rodata then { s with fileOffset := 4096 } else s }

theorem control_neg5_overlapping_sections_and_magic_mismatch_rejected :
    allSectionsPairwiseDisjoint buggyOverlappingImage.sections = false ∧
    auditLinkedExec .x64LinuxElf sampleFullInput buggyOverlappingImage = false ∧
    containerHeaderValid .x64WindowsPe baseLinkedElf = false ∧
    auditLinkedExec .x64WindowsPe sampleFullInput baseLinkedElf = false := by
  decide

end ZedVerify.CodexB1B2CrossLinkerPayloadPreserveSound

/-! ## Section 7: Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.CodexB1B2CrossLinkerPayloadPreserveSound.link_rejects_empty_text' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CodexB1B2CrossLinkerPayloadPreserveSound.link_rejects_empty_text

/-- info: 'ZedVerify.CodexB1B2CrossLinkerPayloadPreserveSound.link_preserves_text_payload_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexB1B2CrossLinkerPayloadPreserveSound.link_preserves_text_payload_exact

/-- info: 'ZedVerify.CodexB1B2CrossLinkerPayloadPreserveSound.link_preserves_rodata_payload_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexB1B2CrossLinkerPayloadPreserveSound.link_preserves_rodata_payload_exact

/-- info: 'ZedVerify.CodexB1B2CrossLinkerPayloadPreserveSound.link_preserves_all_relocs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexB1B2CrossLinkerPayloadPreserveSound.link_preserves_all_relocs

/-- info: 'ZedVerify.CodexB1B2CrossLinkerPayloadPreserveSound.link_entry_point_verified_in_text' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexB1B2CrossLinkerPayloadPreserveSound.link_entry_point_verified_in_text

/-- info: 'ZedVerify.CodexB1B2CrossLinkerPayloadPreserveSound.link_text_payload_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexB1B2CrossLinkerPayloadPreserveSound.link_text_payload_injective

/-- info: 'ZedVerify.CodexB1B2CrossLinkerPayloadPreserveSound.linkCrossPlatformExec_passes_full_audit_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexB1B2CrossLinkerPayloadPreserveSound.linkCrossPlatformExec_passes_full_audit_sound

/-- info: 'ZedVerify.CodexB1B2CrossLinkerPayloadPreserveSound.control_neg1_silent_stub_discard_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexB1B2CrossLinkerPayloadPreserveSound.control_neg1_silent_stub_discard_rejected

/-- info: 'ZedVerify.CodexB1B2CrossLinkerPayloadPreserveSound.control_neg3_silent_reloc_discard_and_dangling_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexB1B2CrossLinkerPayloadPreserveSound.control_neg3_silent_reloc_discard_and_dangling_rejected
