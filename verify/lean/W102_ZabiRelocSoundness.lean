/-
  ZedPL ZABI v1 — Multi-Format (ELF64 / Mach-O64 / PE64 / Wasm32) GOT Relocation
  Application: Injective Symbol Resolution, Slot Bounds Safety, and Non-GOT
  Code/Data Byte Preservation.
  Self-contained zero-trust Lean 4 proof module (`Init` only; `--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.W102ZabiRelocSoundness

/-! ## Section 1: Object Formats, Relocation Kinds, and Image Memory Layout -/
inductive ObjFormat where
  | elf64 | macho64 | pe64 | wasm32
  deriving DecidableEq, Repr

/-- Pointer / GOT slot width in bytes for each ZABI v1 binary format. -/
def ptrWidth : ObjFormat → Nat
  | .elf64 | .macho64 | .pe64 => 8
  | .wasm32 => 4
theorem ptrWidth_pos (fmt : ObjFormat) : 0 < ptrWidth fmt := by cases fmt <;> decide

/-- Canonical ZABI v1 GOT relocation kinds across ELF, Mach-O, PE, and Wasm. -/
inductive RelocKind where
  | elfGlobDat | machoGotLoad | peImportAddr64 | wasmTableIdx32
  deriving DecidableEq, Repr
def relocMatchesFormat : ObjFormat → RelocKind → Bool
  | .elf64,   .elfGlobDat     => true
  | .macho64, .machoGotLoad   => true
  | .pe64,    .peImportAddr64 => true
  | .wasm32,  .wasmTableIdx32 => true
  | _,        _               => false
theorem relocMatchesFormat_unique {fmt : ObjFormat} {k1 k2 : RelocKind}
    (h1 : relocMatchesFormat fmt k1 = true) (h2 : relocMatchesFormat fmt k2 = true) : k1 = k2 := by
  cases fmt <;> cases k1 <;> cases k2 <;> simp [relocMatchesFormat] at h1 h2 ⊢

/-- Byte-addressed loaded binary image with a contiguous `.zed_got` / IAT region. -/
structure Image where
  fmt      : ObjFormat
  size     : Nat
  gotBase  : Nat
  gotSlots : Nat
  mem      : Nat → UInt8
def gotByteLen (fmt : ObjFormat) (slots : Nat) : Nat := slots * ptrWidth fmt
def gotEnd (img : Image) : Nat := img.gotBase + gotByteLen img.fmt img.gotSlots
def inGotRegion (img : Image) (addr : Nat) : Prop := img.gotBase ≤ addr ∧ addr < gotEnd img
def slotStart (img : Image) (slot : Nat) : Nat := img.gotBase + slot * ptrWidth img.fmt
def slotEnd (img : Image) (slot : Nat) : Nat := slotStart img slot + ptrWidth img.fmt
def inSlot (img : Image) (slot addr : Nat) : Prop := slotStart img slot ≤ addr ∧ addr < slotEnd img slot
instance (img : Image) (addr : Nat) : Decidable (inGotRegion img addr) :=
  inferInstanceAs (Decidable (img.gotBase ≤ addr ∧ addr < gotEnd img))
instance (img : Image) (slot addr : Nat) : Decidable (inSlot img slot addr) :=
  inferInstanceAs (Decidable (slotStart img slot ≤ addr ∧ addr < slotEnd img slot))

/-- Image layout well-formedness: GOT fits in image bounds and is naturally aligned. -/
structure LayoutWF (img : Image) : Prop where
  gotInBounds : gotEnd img ≤ img.size
  gotAligned  : img.gotBase % ptrWidth img.fmt = 0

/-- A non-GOT code/data section `[lo, hi)` disjoint from the GOT region. -/
def DisjointFromGot (img : Image) (lo hi : Nat) : Prop := hi ≤ img.gotBase ∨ gotEnd img ≤ lo
theorem disjoint_section_not_in_got {img : Image} {lo hi addr : Nat}
    (hDisj : DisjointFromGot img lo hi) (hIn : lo ≤ addr ∧ addr < hi) : ¬ inGotRegion img addr := by
  intro hGot
  rcases hDisj with hLeft | hRight
  · exact Nat.not_lt_of_ge (Nat.le_trans hLeft hGot.1) hIn.2
  · exact Nat.not_lt_of_ge (Nat.le_trans hRight hIn.1) hGot.2

/-! ## Section 2: Symbol Table and Injective Symbol Resolution -/
abbrev SymId := Nat
abbrev Addr := Nat
abbrev TypeHash := Nat
structure SymEntry where
  symId      : SymId
  targetAddr : Addr
  typeHash   : TypeHash
  exported   : Bool
  deriving DecidableEq, Repr
abbrev SymTable := List SymEntry
def resolveSym : SymTable → SymId → Option SymEntry
  | [],      _   => none
  | e :: es, sid => if e.symId == sid && e.exported then some e else resolveSym es sid
def NoDupIds : SymTable → Prop
  | []      => True
  | e :: es => (∀ e' ∈ es, e'.symId ≠ e.symId) ∧ NoDupIds es

/-- Well-formed ZABI v1 symbol table: unique IDs, injective non-null exported
    target addresses, and every exported target fits in `ptrWidth fmt` bytes. -/
structure SymTableWF (fmt : ObjFormat) (st : SymTable) : Prop where
  noDupIds : NoDupIds st
  nonNull  : ∀ e ∈ st, e.exported = true → 0 < e.targetAddr
  fitsPtr  : ∀ e ∈ st, e.exported = true → e.targetAddr < 256 ^ (ptrWidth fmt)
  injAddr  : ∀ e1 ∈ st, ∀ e2 ∈ st, e1.exported = true → e2.exported = true →
    e1.targetAddr = e2.targetAddr → e1.symId = e2.symId
theorem resolveSym_spec {st : SymTable} {sid : SymId} {e : SymEntry}
    (h : resolveSym st sid = some e) : e ∈ st ∧ e.symId = sid ∧ e.exported = true := by
  induction st with
  | nil => simp [resolveSym] at h
  | cons hd tl ih =>
      simp only [resolveSym] at h
      split at h
      · rename_i hCond; injection h with hEq; subst hEq
        simp only [Bool.and_eq_true, beq_iff_eq] at hCond
        exact ⟨List.Mem.head tl, hCond.1, hCond.2⟩
      · obtain ⟨hMem, hId, hExp⟩ := ih h; exact ⟨List.Mem.tail hd hMem, hId, hExp⟩
theorem resolveSym_complete {st : SymTable} {e : SymEntry}
    (hNoDup : NoDupIds st) (hMem : e ∈ st) (hExp : e.exported = true) :
    resolveSym st e.symId = some e := by
  induction st with
  | nil => cases hMem
  | cons hd tl ih =>
      rcases hNoDup with ⟨hHeadNe, hTlNoDup⟩
      simp only [resolveSym]
      cases hMem with
      | head => simp [hExp]
      | tail _ hMemTl =>
          have hBeq : (hd.symId == e.symId) = false := beq_false_of_ne (fun hEq => hHeadNe e hMemTl hEq.symm)
          simp [hBeq]; exact ih hTlNoDup hMemTl
theorem resolveSym_unique_entry {st : SymTable} {e1 e2 : SymEntry}
    (hNoDup : NoDupIds st) (h1 : e1 ∈ st) (h2 : e2 ∈ st) (hId : e1.symId = e2.symId) : e1 = e2 := by
  induction st with
  | nil => cases h1
  | cons hd tl ih =>
      rcases hNoDup with ⟨hHeadNe, hTlNoDup⟩
      cases h1 with
      | head => cases h2 with | head => rfl | tail _ h2Tl => exact absurd hId.symm (hHeadNe e2 h2Tl)
      | tail _ h1Tl => cases h2 with | head => exact absurd hId (hHeadNe e1 h1Tl) | tail _ h2Tl => exact ih hTlNoDup h1Tl h2Tl

/-- Injective symbol resolution: equal resolved target addresses imply equal
    `SymId`s and identical symbol table entries. -/
theorem resolveSym_injective {fmt : ObjFormat} {st : SymTable}
    (hWf : SymTableWF fmt st) {s1 s2 : SymId} {e1 e2 : SymEntry}
    (h1 : resolveSym st s1 = some e1) (h2 : resolveSym st s2 = some e2)
    (hAddr : e1.targetAddr = e2.targetAddr) : s1 = s2 ∧ e1 = e2 := by
  obtain ⟨hMem1, hId1, hExp1⟩ := resolveSym_spec h1
  obtain ⟨hMem2, hId2, hExp2⟩ := resolveSym_spec h2
  have hSymEq := hWf.injAddr e1 hMem1 e2 hMem2 hExp1 hExp2 hAddr
  exact ⟨hId1.symm.trans (hSymEq.trans hId2), resolveSym_unique_entry hWf.noDupIds hMem1 hMem2 hSymEq⟩

/-! ## Section 3: Little-Endian Slot Encoding and Exact Roundtrip -/
def encodeByte (val k : Nat) : UInt8 := UInt8.ofNat ((val / 256 ^ k) % 256)
theorem encodeByte_toNat (val k : Nat) : (encodeByte val k).toNat = (val / 256 ^ k) % 256 := by simp [encodeByte]
def decodeLE (mem : Nat → UInt8) (base : Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => (mem base).toNat + 256 * decodeLE mem (base + 1) n
theorem decodeLE_congr {m1 m2 : Nat → UInt8} {base width : Nat}
    (hEq : ∀ addr, base ≤ addr → addr < base + width → m1 addr = m2 addr) :
    decodeLE m1 base width = decodeLE m2 base width := by
  induction width generalizing base with
  | zero => rfl
  | succ n ih =>
      simp only [decodeLE]
      rw [hEq base (Nat.le_refl _) (by omega), ih (fun addr hLo hHi => hEq addr (by omega) (by omega))]
def writeSlot (mem : Nat → UInt8) (base width val : Nat) : Nat → UInt8 :=
  fun addr => if base ≤ addr ∧ addr < base + width then encodeByte val (addr - base) else mem addr
theorem writeSlot_outside {mem : Nat → UInt8} {base width val addr : Nat}
    (hOut : ¬(base ≤ addr ∧ addr < base + width)) : writeSlot mem base width val addr = mem addr := by
  simp [writeSlot, hOut]
theorem writeSlot_inside {mem : Nat → UInt8} {base width val k : Nat} (hk : k < width) :
    writeSlot mem base width val (base + k) = encodeByte val k := by
  have hCond : base ≤ base + k ∧ base + k < base + width := by omega
  simp [writeSlot, hCond]
private theorem decodeLE_encodeBytes (mem : Nat → UInt8) (base width shift val : Nat)
    (hMem : ∀ k, k < width → mem (base + k) = encodeByte val (shift + k)) :
    decodeLE mem base width = (val / 256 ^ shift) % 256 ^ width := by
  induction width generalizing base shift with
  | zero => simp [decodeLE, Nat.pow_zero, Nat.mod_one]
  | succ n ih =>
      simp only [decodeLE]
      have h0 : mem base = encodeByte val shift := by simpa [Nat.add_zero] using hMem 0 (Nat.zero_lt_succ n)
      have hStep : decodeLE mem (base + 1) n = (val / 256 ^ (shift + 1)) % 256 ^ n := by
        apply ih (base + 1) (shift + 1); intro k hk
        have hEq := hMem (k + 1) (Nat.succ_lt_succ hk)
        have h1 : base + (k + 1) = base + 1 + k := by omega
        have h2 : shift + (k + 1) = shift + 1 + k := by omega
        rw [h1, h2] at hEq; exact hEq
      rw [h0, encodeByte_toNat, hStep]
      have hDiv : val / 256 ^ (shift + 1) = (val / 256 ^ shift) / 256 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
      have hPow : 256 ^ (n + 1) = 256 * 256 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hDiv, hPow]
      have h1 := Nat.div_add_mod ((val / 256 ^ shift) % (256 * 256 ^ n)) 256
      have h2 := Nat.mod_mul_right_div_self (val / 256 ^ shift) 256 (256 ^ n)
      have h3 := Nat.mod_mul_right_mod (val / 256 ^ shift) 256 (256 ^ n)
      omega

/-- Exact little-endian roundtrip for any `val < 256 ^ width`. -/
theorem decodeLE_writeSlot_exact (mem : Nat → UInt8) (base width val : Nat)
    (hFits : val < 256 ^ width) : decodeLE (writeSlot mem base width val) base width = val := by
  have h := decodeLE_encodeBytes (writeSlot mem base width val) base width 0 val (fun k hk => by
    simpa [Nat.zero_add] using writeSlot_inside (mem := mem) (base := base) (val := val) hk)
  simpa [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hFits] using h

/-! ## Section 4: GOT Slot Bounds, Disjointness, and Relocation Application -/
theorem slot_within_got {img : Image} {slot : Nat} (hSlot : slot < img.gotSlots) :
    img.gotBase ≤ slotStart img slot ∧ slotEnd img slot ≤ gotEnd img := by
  simp only [slotStart, slotEnd, gotEnd, gotByteLen]
  have hStep : (slot + 1) * ptrWidth img.fmt ≤ img.gotSlots * ptrWidth img.fmt := Nat.mul_le_mul_right _ hSlot
  rw [Nat.add_mul, Nat.one_mul] at hStep; omega
theorem inSlot_implies_inGot {img : Image} {slot addr : Nat}
    (hSlot : slot < img.gotSlots) (hIn : inSlot img slot addr) : inGotRegion img addr :=
  have ⟨hLo, hHi⟩ := slot_within_got hSlot
  ⟨Nat.le_trans hLo hIn.1, Nat.lt_of_lt_of_le hIn.2 hHi⟩
theorem inSlot_implies_inBounds {img : Image} {slot addr : Nat}
    (hWf : LayoutWF img) (hSlot : slot < img.gotSlots) (hIn : inSlot img slot addr) : addr < img.size :=
  Nat.lt_of_lt_of_le (inSlot_implies_inGot hSlot hIn).2 hWf.gotInBounds
theorem slotStart_aligned {img : Image} (hWf : LayoutWF img) (slot : Nat) :
    slotStart img slot % ptrWidth img.fmt = 0 := by
  unfold slotStart; rw [Nat.add_mod, hWf.gotAligned, Nat.mul_mod_left, Nat.zero_add, Nat.zero_mod]
theorem slots_disjoint {img : Image} {s1 s2 addr : Nat}
    (hNe : s1 ≠ s2) (h1 : inSlot img s1 addr) : ¬ inSlot img s2 addr := by
  intro h2; simp only [inSlot, slotStart, slotEnd] at h1 h2
  rcases Nat.lt_or_gt_of_ne hNe with hLt | hGt
  · have hLe : (s1 + 1) * ptrWidth img.fmt ≤ s2 * ptrWidth img.fmt := Nat.mul_le_mul_right _ hLt
    rw [Nat.add_mul, Nat.one_mul] at hLe; omega
  · have hLe : (s2 + 1) * ptrWidth img.fmt ≤ s1 * ptrWidth img.fmt := Nat.mul_le_mul_right _ hGt
    rw [Nat.add_mul, Nat.one_mul] at hLe; omega
structure Reloc where
  kind         : RelocKind
  slot         : Nat
  symId        : SymId
  expectedHash : TypeHash
  deriving DecidableEq, Repr
inductive RelocError where
  | formatMismatch | slotOutOfBounds | unresolvedSymbol | typeHashMismatch
  deriving DecidableEq, Repr
def applyReloc (st : SymTable) (img : Image) (r : Reloc) : Except RelocError Image :=
  if relocMatchesFormat img.fmt r.kind then
    if r.slot < img.gotSlots then
      match resolveSym st r.symId with
      | none => .error .unresolvedSymbol
      | some e =>
          if e.typeHash == r.expectedHash then
            .ok { img with mem := writeSlot img.mem (slotStart img r.slot) (ptrWidth img.fmt) e.targetAddr }
          else .error .typeHashMismatch
    else .error .slotOutOfBounds
  else .error .formatMismatch
def applyRelocs (st : SymTable) (img : Image) : List Reloc → Except RelocError Image
  | []      => .ok img
  | r :: rs => match applyReloc st img r with | .error err => .error err | .ok img' => applyRelocs st img' rs
def DistinctSlots : List Reloc → Prop
  | []      => True
  | r :: rs => (∀ r' ∈ rs, r'.slot ≠ r.slot) ∧ DistinctSlots rs

/-! ## Section 5: Core Soundness Theorems -/
theorem applyReloc_ok_elim {st : SymTable} {img img' : Image} {r : Reloc}
    (hOk : applyReloc st img r = .ok img') :
    relocMatchesFormat img.fmt r.kind = true ∧ r.slot < img.gotSlots ∧
    ∃ e : SymEntry, resolveSym st r.symId = some e ∧ e.typeHash = r.expectedHash ∧
      img' = { img with mem := writeSlot img.mem (slotStart img r.slot) (ptrWidth img.fmt) e.targetAddr } := by
  unfold applyReloc at hOk
  split at hOk
  · rename_i hFmt; split at hOk
    · rename_i hSlot
      match hRes : resolveSym st r.symId with
      | none => simp [hRes] at hOk
      | some e =>
          simp only [hRes] at hOk; split at hOk
          · rename_i hHash; simp only [beq_iff_eq] at hHash; injection hOk with hImg
            exact ⟨hFmt, hSlot, e, rfl, hHash, hImg.symm⟩
          · simp at hOk
    · simp at hOk
  · simp at hOk
theorem applyReloc_preserves_meta {st : SymTable} {img img' : Image} {r : Reloc}
    (hOk : applyReloc st img r = .ok img') :
    img'.fmt = img.fmt ∧ img'.size = img.size ∧ img'.gotBase = img.gotBase ∧ img'.gotSlots = img.gotSlots := by
  obtain ⟨_, _, _, _, _, hEq⟩ := applyReloc_ok_elim hOk; subst hEq; exact ⟨rfl, rfl, rfl, rfl⟩
theorem applyRelocs_preserves_meta {st : SymTable} {img img' : Image} {rs : List Reloc}
    (hOk : applyRelocs st img rs = .ok img') :
    img'.fmt = img.fmt ∧ img'.size = img.size ∧ img'.gotBase = img.gotBase ∧ img'.gotSlots = img.gotSlots := by
  induction rs generalizing img with
  | nil => simp only [applyRelocs] at hOk; injection hOk with hEq; subst hEq; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons r rest ih =>
      simp only [applyRelocs] at hOk
      cases hStep : applyReloc st img r with
      | error err => simp [hStep] at hOk
      | ok mid =>
          simp only [hStep] at hOk
          have ⟨h1, h2, h3, h4⟩ := applyReloc_preserves_meta hStep
          have ⟨k1, k2, k3, k4⟩ := ih hOk
          exact ⟨k1.trans h1, k2.trans h2, k3.trans h3, k4.trans h4⟩

/-- Bounds safety of a single patched slot. -/
theorem applyReloc_bounds_safe {st : SymTable} {img img' : Image} {r : Reloc}
    (hWf : LayoutWF img) (hOk : applyReloc st img r = .ok img') :
    r.slot < img.gotSlots ∧ LayoutWF img' ∧
    ∀ addr, img'.mem addr ≠ img.mem addr → inSlot img r.slot addr ∧ inGotRegion img addr ∧ addr < img.size := by
  obtain ⟨_, hSlot, e, _, _, hEq⟩ := applyReloc_ok_elim hOk; subst hEq
  refine ⟨hSlot, ⟨hWf.gotInBounds, hWf.gotAligned⟩, fun addr hNe => ?_⟩
  have hIn : inSlot img r.slot addr := if h : inSlot img r.slot addr then h else absurd (writeSlot_outside h) hNe
  exact ⟨hIn, inSlot_implies_inGot hSlot hIn, inSlot_implies_inBounds hWf hSlot hIn⟩
theorem applyReloc_preserves_other_bytes {st : SymTable} {img img' : Image} {r : Reloc}
    {addr : Nat} (hOk : applyReloc st img r = .ok img') (hNotIn : ¬ inSlot img r.slot addr) :
    img'.mem addr = img.mem addr := by
  obtain ⟨_, _, _, _, _, hEq⟩ := applyReloc_ok_elim hOk; subst hEq; exact writeSlot_outside hNotIn
theorem applyReloc_preserves_non_got {st : SymTable} {img img' : Image} {r : Reloc}
    {addr : Nat} (hOk : applyReloc st img r = .ok img') (hNonGot : ¬ inGotRegion img addr) :
    img'.mem addr = img.mem addr := by
  obtain ⟨_, hSlot, _, _, _, _⟩ := applyReloc_ok_elim hOk
  exact applyReloc_preserves_other_bytes hOk (fun hIn => hNonGot (inSlot_implies_inGot hSlot hIn))

/-- Batch relocation preserves all non-GOT code/data bytes bit-for-bit. -/
theorem applyRelocs_preserves_non_got {st : SymTable} {img img' : Image}
    {rs : List Reloc} {addr : Nat} (hOk : applyRelocs st img rs = .ok img') (hNonGot : ¬ inGotRegion img addr) :
    img'.mem addr = img.mem addr := by
  induction rs generalizing img with
  | nil => simp only [applyRelocs] at hOk; injection hOk with hEq; subst hEq; rfl
  | cons r rest ih =>
      simp only [applyRelocs] at hOk
      cases hStep : applyReloc st img r with
      | error err => simp [hStep] at hOk
      | ok mid =>
          simp only [hStep] at hOk
          have ⟨hFmt, _, hBase, hSlots⟩ := applyReloc_preserves_meta hStep
          have hNonGotMid : ¬ inGotRegion mid addr := by simpa [inGotRegion, gotEnd, gotByteLen, hFmt, hBase, hSlots] using hNonGot
          rw [ih hOk hNonGotMid, applyReloc_preserves_non_got hStep hNonGot]

/-- Batch relocation preserves every byte of any disjoint code/data section `[lo, hi)`. -/
theorem applyRelocs_preserves_section {st : SymTable} {img img' : Image}
    {rs : List Reloc} {lo hi addr : Nat} (hOk : applyRelocs st img rs = .ok img')
    (hDisj : DisjointFromGot img lo hi) (hIn : lo ≤ addr ∧ addr < hi) : img'.mem addr = img.mem addr :=
  applyRelocs_preserves_non_got hOk (disjoint_section_not_in_got hDisj hIn)

/-- Batch relocation bounds safety: every modified byte lies in `.zed_got` and `< img.size`. -/
theorem applyRelocs_bounds_safe {st : SymTable} {img img' : Image} {rs : List Reloc}
    (hWf : LayoutWF img) (hOk : applyRelocs st img rs = .ok img') :
    LayoutWF img' ∧ ∀ addr, img'.mem addr ≠ img.mem addr → inGotRegion img addr ∧ addr < img.size := by
  have ⟨hFmt, hSz, hBase, hSlots⟩ := applyRelocs_preserves_meta hOk
  refine ⟨⟨?_, ?_⟩, fun addr hNe => ?_⟩
  · simpa [gotEnd, gotByteLen, hFmt, hSz, hBase, hSlots] using hWf.gotInBounds
  · simpa [hFmt, hBase] using hWf.gotAligned
  · have hInGot : inGotRegion img addr := if h : inGotRegion img addr then h else absurd (applyRelocs_preserves_non_got hOk h) hNe
    exact ⟨hInGot, Nat.lt_of_lt_of_le hInGot.2 hWf.gotInBounds⟩
theorem applyRelocs_preserves_unpatched_slot {st : SymTable} {img img' : Image}
    {rs : List Reloc} {slot addr : Nat} (hOk : applyRelocs st img rs = .ok img')
    (hNone : ∀ r ∈ rs, r.slot ≠ slot) (hIn : inSlot img slot addr) : img'.mem addr = img.mem addr := by
  induction rs generalizing img with
  | nil => simp only [applyRelocs] at hOk; injection hOk with hEq; subst hEq; rfl
  | cons r rest ih =>
      simp only [applyRelocs] at hOk
      cases hStep : applyReloc st img r with
      | error err => simp [hStep] at hOk
      | ok mid =>
          simp only [hStep] at hOk
          have hNotInR : ¬ inSlot img r.slot addr := slots_disjoint (hNone r (List.Mem.head rest)).symm hIn
          have ⟨hFmt, _, hBase, _⟩ := applyReloc_preserves_meta hStep
          have hInMid : inSlot mid slot addr := by simpa [inSlot, slotStart, slotEnd, hFmt, hBase] using hIn
          rw [ih hOk (fun r' hr' => hNone r' (List.Mem.tail r hr')) hInMid]
          exact applyReloc_preserves_other_bytes hStep hNotInR
theorem applyReloc_decodes_target {st : SymTable} {img img' : Image} {r : Reloc}
    (hSymWf : SymTableWF img.fmt st) (hOk : applyReloc st img r = .ok img') :
    ∃ e : SymEntry, resolveSym st r.symId = some e ∧ e.typeHash = r.expectedHash ∧
      decodeLE img'.mem (slotStart img r.slot) (ptrWidth img.fmt) = e.targetAddr := by
  obtain ⟨_, _, e, hRes, hHash, hEq⟩ := applyReloc_ok_elim hOk
  obtain ⟨hMem, _, hExp⟩ := resolveSym_spec hRes; subst hEq
  exact ⟨e, hRes, hHash, decodeLE_writeSlot_exact img.mem (slotStart img r.slot)
    (ptrWidth img.fmt) e.targetAddr (hSymWf.fitsPtr e hMem hExp)⟩
theorem applyRelocs_decodes_all {st : SymTable} {img img' : Image} {rs : List Reloc}
    (hSymWf : SymTableWF img.fmt st) (hDist : DistinctSlots rs) (hOk : applyRelocs st img rs = .ok img') :
    ∀ r ∈ rs, ∃ e : SymEntry, resolveSym st r.symId = some e ∧ e.typeHash = r.expectedHash ∧
      decodeLE img'.mem (slotStart img r.slot) (ptrWidth img.fmt) = e.targetAddr := by
  induction rs generalizing img with
  | nil => intro _ hMem; cases hMem
  | cons r rest ih =>
      rcases hDist with ⟨hHeadNe, hRestDist⟩
      simp only [applyRelocs] at hOk
      cases hStep : applyReloc st img r with
      | error err => simp [hStep] at hOk
      | ok mid =>
          simp only [hStep] at hOk
          have ⟨hFmt, _, hBase, _⟩ := applyReloc_preserves_meta hStep
          have hSymWfMid : SymTableWF mid.fmt st := by simpa [hFmt] using hSymWf
          intro r' hr'
          cases hr' with
          | head =>
              obtain ⟨e, hRes, hHash, hDecMid⟩ := applyReloc_decodes_target hSymWf hStep
              refine ⟨e, hRes, hHash, ?_⟩
              have hCongr : decodeLE img'.mem (slotStart img r.slot) (ptrWidth img.fmt) =
                            decodeLE mid.mem (slotStart img r.slot) (ptrWidth img.fmt) := by
                apply decodeLE_congr; intro addr hLo hHi
                have hInMid : inSlot mid r.slot addr := by simpa [inSlot, slotStart, slotEnd, hFmt, hBase] using And.intro hLo hHi
                exact applyRelocs_preserves_unpatched_slot hOk hHeadNe hInMid
              rw [hCongr, hDecMid]
          | tail _ hrRest =>
              obtain ⟨e, hRes, hHash, hDec⟩ := ih hSymWfMid hRestDist hOk r' hrRest
              refine ⟨e, hRes, hHash, ?_⟩; simpa [slotStart, hFmt, hBase] using hDec

/-- Master Theorem: End-to-End ZABI v1 GOT Relocation Soundness across
    ELF64, Mach-O64, PE64, and Wasm32. -/
theorem zabi_reloc_soundness {st : SymTable} {img img' : Image} {rs : List Reloc}
    (hLayout : LayoutWF img) (hSymWf : SymTableWF img.fmt st)
    (hDist : DistinctSlots rs) (hOk : applyRelocs st img rs = .ok img') :
    LayoutWF img' ∧
    (∀ addr, img'.mem addr ≠ img.mem addr → inGotRegion img addr ∧ addr < img.size) ∧
    (∀ addr, ¬ inGotRegion img addr → img'.mem addr = img.mem addr) ∧
    (∀ r ∈ rs, ∃ e : SymEntry,
      resolveSym st r.symId = some e ∧ e.typeHash = r.expectedHash ∧ 0 < e.targetAddr ∧
      decodeLE img'.mem (slotStart img r.slot) (ptrWidth img.fmt) = e.targetAddr) ∧
    (∀ r1 ∈ rs, ∀ r2 ∈ rs,
      decodeLE img'.mem (slotStart img r1.slot) (ptrWidth img.fmt) =
      decodeLE img'.mem (slotStart img r2.slot) (ptrWidth img.fmt) → r1.symId = r2.symId) := by
  have ⟨hLayout', hBounds⟩ := applyRelocs_bounds_safe hLayout hOk
  have hDecAll := applyRelocs_decodes_all hSymWf hDist hOk
  refine ⟨hLayout', hBounds, fun addr hOut => applyRelocs_preserves_non_got hOk hOut, ?_, ?_⟩
  · intro r hr; obtain ⟨e, hRes, hHash, hDec⟩ := hDecAll r hr
    obtain ⟨hMem, _, hExp⟩ := resolveSym_spec hRes
    exact ⟨e, hRes, hHash, hSymWf.nonNull e hMem hExp, hDec⟩
  · intro r1 hr1 r2 hr2 hDecEq
    obtain ⟨e1, hRes1, _, hDec1⟩ := hDecAll r1 hr1
    obtain ⟨e2, hRes2, _, hDec2⟩ := hDecAll r2 hr2
    have hAddrEq : e1.targetAddr = e2.targetAddr := by rw [← hDec1, ← hDec2, hDecEq]
    exact (resolveSym_injective hSymWf hRes1 hRes2 hAddrEq).1

/-! ## Section 6: Negative-Control Counterexample Theorems -/

/-- Counterexample 1: Out-of-bounds slot is rejected by `applyReloc`, whereas
    an unguarded `writeSlot` corrupts non-GOT code right at `gotEnd`. -/
theorem neg_control_oob_slot_corrupts_non_got :
    ∃ (st : SymTable) (img : Image) (r : Reloc),
      LayoutWF img ∧ applyReloc st img r = .error .slotOutOfBounds ∧ ¬ inGotRegion img (gotEnd img) ∧
      writeSlot img.mem (slotStart img r.slot) (ptrWidth img.fmt) 0x12345678 (gotEnd img) ≠ img.mem (gotEnd img) := by
  let st : SymTable := [⟨1, 0x12345678, 7, true⟩]
  let img : Image := ⟨.elf64, 64, 16, 2, fun _ => 0⟩
  let r : Reloc := ⟨.elfGlobDat, 2, 1, 7⟩
  refine ⟨st, img, r, ⟨by decide, by decide⟩, rfl, ?_, by decide⟩
  simp [img, inGotRegion, gotEnd, gotByteLen, ptrWidth]

/-- Counterexample 2: Without injective targets, distinct exported symbols
    (`symId = 1` and `symId = 2`) decode to identical GOT slot addresses. -/
theorem neg_control_non_injective_symtab_breaks_uniqueness :
    ∃ (st : SymTable) (img img' : Image) (r1 r2 : Reloc),
      r1.symId ≠ r2.symId ∧ applyRelocs st img [r1, r2] = .ok img' ∧
      decodeLE img'.mem (slotStart img r1.slot) (ptrWidth img.fmt) =
      decodeLE img'.mem (slotStart img r2.slot) (ptrWidth img.fmt) := by
  let st : SymTable := [⟨1, 0x401000, 99, true⟩, ⟨2, 0x401000, 99, true⟩]
  let img : Image := ⟨.wasm32, 32, 8, 2, fun _ => 0⟩
  let r1 : Reloc := ⟨.wasmTableIdx32, 0, 1, 99⟩
  let r2 : Reloc := ⟨.wasmTableIdx32, 1, 2, 99⟩
  let m1 := writeSlot img.mem (slotStart img 0) 4 0x401000
  let m2 := writeSlot m1 (slotStart img 1) 4 0x401000
  exact ⟨st, img, { img with mem := m2 }, r1, r2, by decide, rfl, by decide⟩

/-- Counterexample 3: Cross-format relocation mismatch fails closed across
    Mach-O64, PE64, and Wasm32. -/
theorem neg_control_format_mismatch_rejected :
    let st : SymTable := [⟨1, 0x401000, 42, true⟩]
    let rElf : Reloc := ⟨.elfGlobDat, 0, 1, 42⟩
    applyReloc st ⟨.macho64, 64, 16, 2, fun _ => 0⟩ rElf = .error .formatMismatch ∧
    applyReloc st ⟨.pe64,    64, 16, 2, fun _ => 0⟩ rElf = .error .formatMismatch ∧
    applyReloc st ⟨.wasm32,  64, 16, 2, fun _ => 0⟩ rElf = .error .formatMismatch :=
  ⟨rfl, rfl, rfl⟩

end ZedVerify.W102ZabiRelocSoundness
