/-
  ZedVerify.Stage1SelfhostCodecSound — Zero-trust Lean 4 (`--trust=0`) soundness proofs for Stage-1 pure-Zed
  binary linker & standalone artifact invariants (`zed/backend/link/`, `zed/bootstrap/stage1/`).
-/
namespace ZedVerify.Stage1SelfhostCodecSound

/-! ## 1. Alignment Arithmetic (`zed/backend/link/link_bytes.zed`) -/
def alignUp (off a : Nat) : Nat := if a ≤ 1 then off else ((off + a - 1) / a) * a
def isPow2 (a : Nat) : Bool := decide (a > 0) && ((a &&& (a - 1)) == 0)
/-- Theorem 1: Positive alignment `a > 0` yields `alignUp off a ≥ off`, `a ∣ alignUp off a`, `< off + a`. -/
theorem alignUp_ge_and_dvd (off a : Nat) (ha : a > 0) :
    alignUp off a ≥ off ∧ a ∣ alignUp off a ∧ alignUp off a < off + a := by
  unfold alignUp; split
  · next hle => have h1 : a = 1 := (by omega); subst h1; exact ⟨Nat.le_refl _, Nat.one_dvd _, by omega⟩
  · have := Nat.div_add_mod (off + a - 1) a; have := Nat.mod_lt (off + a - 1) ha
    have : ((off + a - 1) / a) * a = a * ((off + a - 1) / a) := Nat.mul_comm _ _
    exact ⟨by omega, Nat.dvd_mul_left a _, by omega⟩
/-- info: 'ZedVerify.Stage1SelfhostCodecSound.alignUp_ge_and_dvd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Stage1SelfhostCodecSound.alignUp_ge_and_dvd

/-! ## 2. Canonical Section Layout `(offset, size, align)` & Padded Emission -/
inductive SectionKind where | text | rodata | data | bss | debug deriving DecidableEq, Repr
def SectionKind.isDebug : SectionKind → Bool | .debug => true | _ => false
def SectionKind.rank : SectionKind → Nat | .text => 0 | .rodata => 1 | .data => 2 | .bss => 3 | .debug => 4
structure SectionSpec where
  name : String
  kind : SectionKind
  align : Nat
  bytes : List UInt8
  deriving DecidableEq, Repr
structure PlacedSection where
  name : String
  kind : SectionKind
  offset : Nat
  size : Nat
  align : Nat
  deriving DecidableEq, Repr
def inInterval (off sz x : Nat) : Prop := off ≤ x ∧ x < off + sz
def zeroPad (n : Nat) : List UInt8 := List.replicate n (0 : UInt8)
def layoutSectionsWith (f : Nat → Nat → Nat) (baseOff : Nat) : List SectionSpec → List PlacedSection × Nat
  | [] => ([], baseOff)
  | s :: rest => let off := f baseOff s.align
      let (tl, tot) := layoutSectionsWith f (off + s.bytes.length) rest
      ({ name := s.name, kind := s.kind, offset := off, size := s.bytes.length, align := s.align } :: tl, tot)
abbrev layoutSections := layoutSectionsWith alignUp
def emitPaddedSections (buf : List UInt8) : List SectionSpec → List UInt8
  | [] => buf
  | s :: rest => emitPaddedSections (buf ++ zeroPad (alignUp buf.length s.align - buf.length) ++ s.bytes) rest
/-- Theorem 2: Aligned placement yields disjoint `[off_i, off_i+sz_i)` intervals ending at `totalSize`. -/
theorem layoutSections_disjoint_and_monotone (baseOff : Nat) (secs : List SectionSpec)
    (hAlign : ∀ s ∈ secs, s.align > 0) :
    let res := layoutSections baseOff secs
    res.1.length = secs.length ∧ baseOff ≤ res.2 ∧
    (∀ i (hi : i < res.1.length), baseOff ≤ res.1[i].offset ∧ res.1[i].align ∣ res.1[i].offset ∧
      res.1[i].offset + res.1[i].size ≤ res.2) ∧
    (∀ i j (hi : i < res.1.length) (hj : j < res.1.length), i < j →
      res.1[i].offset + res.1[i].size ≤ res.1[j].offset ∧
      ∀ x, inInterval res.1[i].offset res.1[i].size x → ¬ inInterval res.1[j].offset res.1[j].size x) ∧
    (secs = [] → res.2 = baseOff) ∧
    (∀ last, res.1.getLast? = some last → last.offset + last.size = res.2) ∧
    (∀ hdr : List UInt8, hdr.length = baseOff → (emitPaddedSections hdr secs).length = res.2) := by
  unfold layoutSections; induction secs generalizing baseOff with
  | nil => exact ⟨rfl, Nat.le_refl _, (fun _ h => nomatch h), (fun _ _ h => nomatch h),
                  (fun _ => rfl), (fun _ h => nomatch h), (fun _ h => h)⟩
  | cons s rest ih =>
      have ⟨hge, hdvd, _⟩ := alignUp_ge_and_dvd baseOff s.align (hAlign s (List.mem_cons_self ..))
      rcases ih (alignUp baseOff s.align + s.bytes.length) (fun x hx => hAlign x (List.mem_cons_of_mem _ hx))
        with ⟨hlen, hle, hcell, hmono, hnil, hlast, hemit⟩
      dsimp only [layoutSectionsWith]
      refine ⟨congrArg Nat.succ hlen, by omega, ?_, ?_, (fun h => nomatch h), ?_, ?_⟩
      · intro i hi; cases i; · exact ⟨hge, hdvd, hle⟩
        rename_i k; have hc := hcell k (Nat.lt_of_succ_lt_succ hi)
        exact ⟨Nat.le_trans (by omega) hc.1, hc.2.1, hc.2.2⟩
      · intro i j hi hj hij; cases i
        · cases j; · omega
          rename_i m; exact ⟨(hcell m (Nat.lt_of_succ_lt_succ hj)).1, fun x hx hy => by
            have := (hcell m (Nat.lt_of_succ_lt_succ hj)).1; unfold inInterval at hx hy
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hx hy; omega⟩
        · cases j; · omega
          rename_i k m; exact hmono k m (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
            (Nat.lt_of_succ_lt_succ hij)
      · intro last hl; cases htl : (layoutSectionsWith alignUp _ rest).1
        · rw [htl] at hl hlen; simp only [List.getLast?_singleton, Option.some.injEq] at hl
          subst hl; exact (hnil (List.eq_nil_of_length_eq_zero hlen.symm)).symm
        · rw [htl] at hl; simp only [List.getLast?_cons_cons] at hl; exact hlast last (htl ▸ hl)
      · intro hdr hH; exact hemit _ (by simp [List.length_append, zeroPad, hH]; omega)
/-- info: 'ZedVerify.Stage1SelfhostCodecSound.layoutSections_disjoint_and_monotone'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Stage1SelfhostCodecSound.layoutSections_disjoint_and_monotone

/-! ## 3. Relocation Application (`zed/backend/link/reloc_apply.zed`) -/
inductive RelocKind where | pc32 | plt32 | abs64 deriving DecidableEq, Repr
def RelocKind.width : RelocKind → Nat | .pc32 => 4 | .plt32 => 4 | .abs64 => 8
structure Reloc where
  offset : Nat
  kind : RelocKind
  symName : String
  addend : Int
  deriving DecidableEq, Repr
def encodeLe : Nat → Nat → List UInt8 | 0, _ => [] | n + 1, v => UInt8.ofNat v :: encodeLe n (v / 256)
def encodeRelocBytes (k : RelocKind) (b o s : Nat) (a : Int) : List UInt8 := match k with
  | .pc32 | .plt32 => encodeLe 4 ((((s : Int) + a - ((b + o : Nat) : Int)) % (4294967296 : Int)).toNat)
  | .abs64 => encodeLe 8 ((((s : Int) + a) % (18446744073709551616 : Int)).toNat)
def writeBytesAt (buf : List UInt8) (off : Nat) (p : List UInt8) : Option (List UInt8) :=
  if off + p.length ≤ buf.length then some (buf.take off ++ p ++ buf.drop (off + p.length)) else none
def applyReloc (res : String → Option Nat) (base : Nat) (buf : List UInt8) (r : Reloc) :=
  (res r.symName).bind (fun s => writeBytesAt buf r.offset (encodeRelocBytes r.kind base r.offset s r.addend))
def applyRelocs (res : String → Option Nat) (base : Nat) (buf : List UInt8) : List Reloc → Option (List UInt8)
  | [] => some buf | r :: rest => (applyReloc res base buf r).bind (fun b' => applyRelocs res base b' rest)
/-- Theorem 3: Relocation patching in `[0, len)` is deterministic, bounded, length & frame preserving. -/
theorem reloc_patch_deterministic_and_bounded (res₁ res₂ : String → Option Nat) (base : Nat)
    (buf : List UInt8) (relocs : List Reloc) :
    ((∀ n, res₁ n = res₂ n) → applyRelocs res₁ base buf relocs = applyRelocs res₂ base buf relocs) ∧
    (∀ out, applyRelocs res₁ base buf relocs = some out → out.length = buf.length ∧
      (∀ r ∈ relocs, r.offset + r.kind.width ≤ buf.length ∧ r.offset < buf.length) ∧
      (∀ i, (∀ r ∈ relocs, i < r.offset ∨ r.offset + r.kind.width ≤ i) → out[i]? = buf[i]?)) ∧
    ((∀ r ∈ relocs, (res₁ r.symName).isSome = true ∧ r.offset + r.kind.width ≤ buf.length) →
      ∃ out, applyRelocs res₁ base buf relocs = some out ∧ out.length = buf.length) := by
  have hEL : ∀ k b o s a, (encodeRelocBytes k b o s a).length = k.width := by rintro ⟨⟩ _ _ _ _ <;> rfl
  have hWP : ∀ (k : RelocKind), 0 < k.width := by rintro ⟨⟩ <;> decide
  have hWr : ∀ (b p o : List UInt8) (off : Nat), writeBytesAt b off p = some o →
      off + p.length ≤ b.length ∧ o.length = b.length ∧
      (∀ i, (i < off ∨ off + p.length ≤ i) → o[i]? = b[i]?) := by
    intro b p o off h; unfold writeBytesAt at h; split at h
    · next hle =>
        injection h with ho; subst ho
        refine ⟨hle, by simp [List.length_append, List.length_take, List.length_drop]; omega, fun i hi => ?_⟩
        have htl : (b.take off).length = off := by simp [List.length_take]; omega
        rcases hi with hlt | hge
        · rw [List.getElem?_append_left (by simp [htl]; omega), List.getElem?_append_left (by omega),
              List.getElem?_take_of_lt hlt]
        · rw [List.getElem?_append_right (by simp [htl]; omega), List.getElem?_drop]
          congr 1; simp [htl]; omega
    · cases h
  induction relocs generalizing buf with
  | nil => refine ⟨fun _ => rfl, ?_, fun _ => ⟨buf, rfl, rfl⟩⟩
           intro out h; injection h with ho; subst ho; exact ⟨rfl, (fun _ m => nomatch m), (fun _ _ => rfl)⟩
  | cons r rest ih =>
      refine ⟨?_, ?_, ?_⟩
      · intro hEq; dsimp only [applyRelocs]
        rw [show applyReloc res₁ base buf r = applyReloc res₂ base buf r by unfold applyReloc; rw [hEq]]
        cases applyReloc res₂ base buf r with | none => rfl | some b' => exact (ih b').1 hEq
      · intro out hA; dsimp only [applyRelocs, applyReloc] at hA
        cases hR : res₁ r.symName <;> rw [hR] at hA; · cases hA
        rename_i sym; dsimp only [Option.bind] at hA
        cases hW : writeBytesAt buf r.offset (encodeRelocBytes r.kind base r.offset sym r.addend) <;>
          rw [hW] at hA; · cases hA
        rename_i b'; dsimp only [Option.bind] at hA; have ⟨hle, hl', hf'⟩ := hWr _ _ _ _ hW
        rw [hEL] at hle hf'; have ⟨hlo, hbr, hfr⟩ := (ih b').2.1 out hA
        refine ⟨hlo.trans hl', (fun r' hr' => by cases hr' with
          | head => exact ⟨hle, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (hWP _)) hle⟩
          | tail _ hm => rw [← hl']; exact hbr r' hm), fun i hi =>
            (hfr i (fun r' hr' => hi r' (List.mem_cons_of_mem _ hr'))).trans
              (hf' i (hi r (List.mem_cons_self ..)))⟩
      · intro hAll; have ⟨hSome, hBnd⟩ := hAll r (List.mem_cons_self ..)
        cases hR : res₁ r.symName <;> rw [hR] at hSome; · cases hSome
        rename_i sym; let p := encodeRelocBytes r.kind base r.offset sym r.addend
        let b' := buf.take r.offset ++ p ++ buf.drop (r.offset + p.length)
        have hW : writeBytesAt buf r.offset p = some b' := by
          unfold writeBytesAt; rw [ite_eq_left (by rw [hEL]; exact hBnd)]
        have ⟨_, hl', _⟩ := hWr buf p b' r.offset hW
        have ⟨out, hRest, hLO⟩ := (ih b').2.2 (fun r' hr' => hl' ▸ hAll r' (List.mem_cons_of_mem _ hr'))
        exact ⟨out, by dsimp only [applyRelocs, applyReloc]; rw [hR]; dsimp only [Option.bind]
                       rw [hW]; exact hRest, hLO.trans hl'⟩
/-- info: 'ZedVerify.Stage1SelfhostCodecSound.reloc_patch_deterministic_and_bounded'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Stage1SelfhostCodecSound.reloc_patch_deterministic_and_bounded

/-! ## 4. Symbol-Table Deduplication & Index↔Name Bijection -/
structure SymEntry where
  name : String
  offset : Nat
  isExported : Bool
  deriving DecidableEq, Repr
def symNamesNoDup : List SymEntry → Bool
  | [] => true | s :: rest => !rest.any (fun t => decide (t.name = s.name)) && symNamesNoDup rest
def dedupSymsAcc (seen : List String) : List SymEntry → List SymEntry
  | [] => [] | s :: rest => if seen.any (fun x => decide (x = s.name)) then dedupSymsAcc seen rest
                            else s :: dedupSymsAcc (s.name :: seen) rest
def dedupSyms (syms : List SymEntry) : List SymEntry := dedupSymsAcc [] syms
def symIndexOf : List SymEntry → String → Option Nat
  | [], _ => none | s :: rest, n => if s.name = n then some 0 else (symIndexOf rest n).map (· + 1)
def lookupSymOffset : List SymEntry → String → Option Nat
  | [], _ => none | s :: rest, n => if s.name = n then some s.offset else lookupSymOffset rest n
/-- Theorem 4: `dedupSyms` removes duplicates, preserves offsets, and yields an index↔name bijection. -/
theorem dedupSyms_bijection (syms : List SymEntry) :
    let d := dedupSyms syms
    symNamesNoDup d = true ∧ (∀ name, lookupSymOffset d name = lookupSymOffset syms name) ∧
    (∀ i (hi : i < d.length), symIndexOf d d[i].name = some i) ∧
    (∀ name i, symIndexOf d name = some i → ∃ hi : i < d.length, d[i].name = name) ∧
    (∀ i j (hi : i < d.length) (hj : j < d.length), d[i].name = d[j].name → i = j) := by
  have hAcc : ∀ seen (xs : List SymEntry), symNamesNoDup (dedupSymsAcc seen xs) = true ∧
      (∀ s ∈ dedupSymsAcc seen xs, s ∈ xs ∧ s.name ∉ seen) ∧
      (∀ n, n ∉ seen → lookupSymOffset (dedupSymsAcc seen xs) n = lookupSymOffset xs n) := by
    intro seen xs; induction xs generalizing seen with
    | nil => exact ⟨rfl, (fun _ h => nomatch h), (fun _ _ => rfl)⟩
    | cons s rest ih =>
        dsimp only [dedupSymsAcc]; split
        · next hH =>
            have ⟨_, hsm, hse⟩ := List.any_eq_true.mp hH; have ⟨hnd, hm, hlk⟩ := ih seen
            refine ⟨hnd, (fun t ht => ⟨List.mem_cons_of_mem _ (hm t ht).1, (hm t ht).2⟩), fun n hN => ?_⟩
            dsimp only [lookupSymOffset]
            rw [ite_eq_right (fun (e : s.name = n) => hN (e ▸ of_decide_eq_true hse ▸ hsm))]; exact hlk n hN
        · next hH =>
            have ⟨hnd, hm, hlk⟩ := ih (s.name :: seen)
            have hNT : (dedupSymsAcc (s.name :: seen) rest).any (fun t => decide (t.name = s.name)) =
                false := Bool.eq_false_iff.mpr (fun hT => by
              obtain ⟨t, htM, htE⟩ := List.any_eq_true.mp hT
              exact (hm t htM).2 ((of_decide_eq_true htE).symm ▸ List.mem_cons_self ..))
            refine ⟨by dsimp only [symNamesNoDup]; rw [hNT, hnd]; rfl, fun t ht => ?_, fun n hN => ?_⟩
            · cases ht with
              | head => exact ⟨List.mem_cons_self .., fun hI => hH (List.any_eq_true.mpr ⟨s.name, hI, decide_eq_true rfl⟩)⟩
              | tail _ htl => exact ⟨List.mem_cons_of_mem _ (hm t htl).1, fun h => (hm t htl).2 (List.mem_cons_of_mem _ h)⟩
            · dsimp only [lookupSymOffset]; split; · rfl
              next hne => exact hlk n (fun h => (List.mem_cons.mp h).elim (fun e => hne e.symm) hN)
  have hBij : ∀ (tbl : List SymEntry), symNamesNoDup tbl = true →
      (∀ i (hi : i < tbl.length), symIndexOf tbl tbl[i].name = some i) ∧
      (∀ n i, symIndexOf tbl n = some i → ∃ hi : i < tbl.length, tbl[i].name = n) := by
    intro tbl; induction tbl with
    | nil => intro _; exact ⟨(fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩
    | cons s rest ih =>
        intro hnd; simp only [symNamesNoDup, Bool.and_eq_true, Bool.not_eq_true'] at hnd
        have ⟨hL, hR⟩ := ih hnd.2; refine ⟨fun i hi => ?_, fun n i hi => ?_⟩
        · cases i; · simp [symIndexOf]
          rename_i k; have hk := Nat.lt_of_succ_lt_succ hi
          have hne : s.name ≠ rest[k].name := fun heq => by
            have hT : rest.any (fun t => decide (t.name = s.name)) = true :=
              List.any_eq_true.mpr ⟨rest[k], List.getElem_mem hk, decide_eq_true heq.symm⟩
            rw [hT] at hnd; cases hnd.1
          simp only [List.getElem_cons_succ, symIndexOf, ite_eq_right hne, hL k hk, Option.map_some]
        · dsimp only [symIndexOf] at hi; split at hi
          · next heq => injection hi with h0; subst h0; exact ⟨Nat.zero_lt_succ _, heq⟩
          · cases hIdx : symIndexOf rest n <;> rw [hIdx] at hi; · cases hi
            rename_i k; injection hi with hk'; subst hk'; have ⟨hk, hn⟩ := hR n k hIdx
            exact ⟨Nat.succ_lt_succ hk, hn⟩
  have ⟨hnd, _, hlk⟩ := hAcc [] syms; have ⟨hL, hR⟩ := hBij (dedupSyms syms) hnd
  refine ⟨hnd, (fun n => hlk n (fun h => nomatch h)), hL, hR, fun i j hi hj heq => ?_⟩
  have h1 := hL i hi; rw [heq, hL j hj] at h1; exact (Option.some.inj h1).symm
/-- info: 'ZedVerify.Stage1SelfhostCodecSound.dedupSyms_bijection' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Stage1SelfhostCodecSound.dedupSyms_bijection

/-! ## 5. Denylist Filtering, Post-Link Stripping & Standalone Header Emission -/
def standaloneMaxBytes : Nat := 1048576
def standaloneHeaderSize : Nat := 64
def elfMagic : List UInt8 := [0x7f, 0x45, 0x4c, 0x46]
def compilerSymDenylist : List String :=
  [ "cranelift", "zed_kernel", "zed_check", "zed_zir", "zed_syntax", "zed_types", "zed_stage", "zed_opt",
    "zed_verify", "zed_domains", "zed_resolve", "zed_parser", "zed_codegen", "gimli5write", "gimli::write",
    "emit_dwarf5" ]
def asciiLower (c : Char) : Char := if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c
def isPrefixChars : List Char → List Char → Bool
  | [], _ => true | _ :: _, [] => false | p :: ps, h :: hs => decide (p = h) && isPrefixChars ps hs
def hasSubstrChars (pat : List Char) : List Char → Bool
  | [] => pat.isEmpty | h :: hs => isPrefixChars pat (h :: hs) || hasSubstrChars pat hs
def isDenylisted (symName : String) : Bool :=
  let hay := symName.toList.map asciiLower
  compilerSymDenylist.any (fun pat => hasSubstrChars (pat.toList.map asciiLower) hay)
inductive DynTag where | dtNeeded | dtRpath | dtRunpath | dtStrtab deriving DecidableEq, Repr
def DynTag.isRpath : DynTag → Bool | .dtRpath | .dtRunpath => true | _ => false
structure DynEntry where
  tag : DynTag
  value : String
  deriving DecidableEq, Repr
structure StandaloneHeader where
  entryOffset : Nat
  totalSize : Nat
  noRpath : Bool
  deriving DecidableEq, Repr
structure LinkedImage where
  header : StandaloneHeader
  sections : List PlacedSection
  symbols : List SymEntry
  dynEntries : List DynEntry
  deriving DecidableEq, Repr
def stripAndFilter (img : LinkedImage) : LinkedImage :=
  let keptSecs := img.sections.filter (fun s => !s.kind.isDebug)
  let sz := match keptSecs.getLast? with | none => standaloneHeaderSize | some l => l.offset + l.size
  { header := { img.header with totalSize := sz, noRpath := true }, sections := keptSecs,
    symbols := (dedupSyms img.symbols).filter (fun s => !isDenylisted s.name),
    dynEntries := img.dynEntries.filter (fun d => !d.tag.isRpath) }
def isStandaloneValid (img : LinkedImage) : Bool :=
  img.header.noRpath && decide (img.header.totalSize < standaloneMaxBytes) &&
  img.sections.all (fun s => !s.kind.isDebug) && img.dynEntries.all (fun d => !d.tag.isRpath) &&
  img.symbols.all (fun s => !isDenylisted s.name) && symNamesNoDup img.symbols
def emitStandaloneChecked (img : LinkedImage) : Option StandaloneHeader :=
  if isStandaloneValid img then some img.header else none
/-- Theorem 5: Stripping eliminates debug/RPATH/denylist while preserving exported entry-point offsets. -/
theorem strip_and_filter_zero_denylist_and_zero_rpath (img : LinkedImage) :
    let out := stripAndFilter img
    (∀ s ∈ out.sections, s.kind ≠ .debug) ∧ (∀ d ∈ out.dynEntries, d.tag.isRpath = false) ∧
    out.header.noRpath = true ∧ (∀ s ∈ out.symbols, isDenylisted s.name = false) ∧
    symNamesNoDup out.symbols = true ∧ out.header.entryOffset = img.header.entryOffset ∧
    (∀ s ∈ dedupSyms img.symbols, s.isExported = true → isDenylisted s.name = false →
      s ∈ out.symbols ∧ lookupSymOffset out.symbols s.name = lookupSymOffset img.symbols s.name) ∧
    (out.header.totalSize < standaloneMaxBytes →
      isStandaloneValid out = true ∧ emitStandaloneChecked out = some out.header) := by
  have hFND : ∀ (xs : List SymEntry) (p : SymEntry → Bool),
      symNamesNoDup xs = true → symNamesNoDup (xs.filter p) = true := by
    intro xs p; induction xs with
    | nil => intro _; rfl
    | cons s rest ih =>
        intro hnd; simp only [symNamesNoDup, Bool.and_eq_true, Bool.not_eq_true'] at hnd
        dsimp only [List.filter]; cases p s; · exact ih hnd.2
        have hNF : (rest.filter p).any (fun t => decide (t.name = s.name)) = false :=
          Bool.eq_false_iff.mpr (fun hT => by
            obtain ⟨t, htF, htE⟩ := List.any_eq_true.mp hT
            have hI : rest.any (fun t => decide (t.name = s.name)) = true :=
              List.any_eq_true.mpr ⟨t, (List.mem_filter.mp htF).1, htE⟩
            rw [hI] at hnd; cases hnd.1)
        dsimp only [symNamesNoDup]; rw [hNF, ih hnd.2]; rfl
  have hFLk : ∀ (xs : List SymEntry) (p : String → Bool) (n : String), p n = true →
      lookupSymOffset (xs.filter (fun s => p s.name)) n = lookupSymOffset xs n := by
    intro xs p n hp; induction xs with
    | nil => rfl
    | cons s rest ih =>
        dsimp only [List.filter, lookupSymOffset]
        refine Decidable.byCases (p := s.name = n) (fun hE => ?_) (fun hE => ?_)
        · subst hE; rw [hp, ite_eq_left rfl]; dsimp only [lookupSymOffset]; rw [ite_eq_left rfl]
        · rw [ite_eq_right hE]; cases p s.name; · exact ih
          dsimp only [lookupSymOffset]; rw [ite_eq_right hE]; exact ih
  have hnd : symNamesNoDup (stripAndFilter img).symbols = true := hFND _ _ (dedupSyms_bijection img.symbols).1
  refine ⟨?_, ?_, rfl, ?_, hnd, rfl, ?_, ?_⟩
  · intro s hs hE; have hf := (List.mem_filter.mp hs).2; rw [hE] at hf; cases hf
  · intro d hd; have hf := (List.mem_filter.mp hd).2; cases h : d.tag.isRpath <;> simp [h] at hf ⊢
  · intro s hs; have hf := (List.mem_filter.mp hs).2; cases h : isDenylisted s.name <;> simp [h] at hf ⊢
  · intro s hs _ hND; refine ⟨List.mem_filter.mpr ⟨hs, by rw [hND]; rfl⟩, ?_⟩; dsimp only [stripAndFilter]
    rw [hFLk _ (fun n => !isDenylisted n) s.name (by rw [hND]; rfl)]
    exact (dedupSyms_bijection img.symbols).2.1 s.name
  · intro hSz; have hV : isStandaloneValid (stripAndFilter img) = true := by
      simp only [isStandaloneValid, stripAndFilter, Bool.and_eq_true, List.all_eq_true]
      exact ⟨⟨⟨⟨⟨trivial, decide_eq_true hSz⟩, (fun s h => (List.mem_filter.mp h).2)⟩,
               (fun d h => (List.mem_filter.mp h).2)⟩, (fun s h => (List.mem_filter.mp h).2)⟩, hnd⟩
    exact ⟨hV, by unfold emitStandaloneChecked; rw [ite_eq_left hV]⟩
/-- info: 'ZedVerify.Stage1SelfhostCodecSound.strip_and_filter_zero_denylist_and_zero_rpath'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Stage1SelfhostCodecSound.strip_and_filter_zero_denylist_and_zero_rpath

/-! ## 6. Canonical IR Sorting & Deterministic Standalone Artifact Emission -/
structure LinkInput where
  sections : List SectionSpec
  relocs : List Reloc
  symbols : List SymEntry
  dynEntries : List DynEntry
  entrySym : String
  deriving DecidableEq, Repr
def secLe (a b : SectionSpec) : Bool :=
  decide (a.kind.rank < b.kind.rank) || (a.kind.rank == b.kind.rank && decide (a.name ≤ b.name))
def relocLe (a b : Reloc) : Bool :=
  decide (a.offset < b.offset) || (a.offset == b.offset && decide (a.symName ≤ b.symName))
def symLe (a b : SymEntry) : Bool := decide (a.name ≤ b.name)
def insertBy {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x] | y :: ys => if le x y then x :: y :: ys else y :: insertBy le x ys
def sortBy {α : Type} (le : α → α → Bool) : List α → List α
  | [] => [] | x :: xs => insertBy le x (sortBy le xs)
def canonicalizeInput (inp : LinkInput) : LinkInput :=
  { sections := sortBy secLe (inp.sections.filter (fun s => !s.kind.isDebug))
    relocs := sortBy relocLe inp.relocs, dynEntries := [], entrySym := inp.entrySym
    symbols := dedupSyms (sortBy symLe (inp.symbols.filter (fun s => !isDenylisted s.name))) }
def emitHeaderBytes (hdr : StandaloneHeader) : List UInt8 :=
  elfMagic ++ [if hdr.noRpath then 1 else 0, 0, 0, 0] ++
    encodeLe 8 hdr.entryOffset ++ encodeLe 8 hdr.totalSize ++ zeroPad 40
def patchOneSection (res : String → Option Nat) (base : Nat) (relocs : List Reloc) (s : SectionSpec) :=
  if s.kind == .text then (applyRelocs res base s.bytes relocs).map ({ s with bytes := · }) else some s
def patchTextSections (res : String → Option Nat) (base : Nat) (relocs : List Reloc) :
    List SectionSpec → Option (List SectionSpec)
  | [] => some []
  | s :: rest => match patchOneSection res base relocs s, patchTextSections res base relocs rest with
      | some s', some tl => some (s' :: tl) | _, _ => none
def emitFromCanonical (ir : LinkInput) : Option (List UInt8) :=
  match ir.sections.all (fun s => decide (s.align > 0)), lookupSymOffset ir.symbols ir.entrySym with
  | true, some eOff =>
      (patchTextSections (lookupSymOffset ir.symbols) standaloneHeaderSize ir.relocs ir.sections).bind
        fun ps => let tot := (layoutSections standaloneHeaderSize ps).2
          let hdr : StandaloneHeader := { entryOffset := eOff, totalSize := tot, noRpath := true }
          if tot < standaloneMaxBytes then some (emitPaddedSections (emitHeaderBytes hdr) ps) else none
  | _, _ => none
def emitArtifact (inp : LinkInput) : Option (List UInt8) := emitFromCanonical (canonicalizeInput inp)
/-- Theorem 6: Identical sorted IR inputs yield byte-for-byte identical `< 1 MB` `noRpath` binaries. -/
theorem emitArtifact_deterministic (inp₁ inp₂ : LinkInput)
    (hCanon : canonicalizeInput inp₁ = canonicalizeInput inp₂) :
    emitArtifact inp₁ = emitArtifact inp₂ ∧
    (∀ b₁ b₂, emitArtifact inp₁ = some b₁ → emitArtifact inp₂ = some b₂ →
      b₁ = b₂ ∧ b₁.length = b₂.length ∧ (∀ i : Nat, b₁[i]? = b₂[i]?)) ∧
    (∀ out, emitArtifact inp₁ = some out →
      out.length < standaloneMaxBytes ∧ out.length ≥ standaloneHeaderSize ∧
      out.take 5 = [0x7f, 0x45, 0x4c, 0x46, 1]) := by
  have hEq : emitArtifact inp₁ = emitArtifact inp₂ := by unfold emitArtifact; rw [hCanon]
  have hPref : ∀ (buf : List UInt8) (ss : List SectionSpec), ∃ t, emitPaddedSections buf ss = buf ++ t := by
    intro buf ss; induction ss generalizing buf with
    | nil => exact ⟨[], (List.append_nil buf).symm⟩
    | cons s rest ih =>
        obtain ⟨t, ht⟩ := ih (buf ++ zeroPad (alignUp buf.length s.align - buf.length) ++ s.bytes)
        exact ⟨_, by dsimp only [emitPaddedSections]; rw [ht, List.append_assoc, List.append_assoc]⟩
  have hAP : ∀ res base relocs (ss ps : List SectionSpec), (∀ s ∈ ss, s.align > 0) →
      patchTextSections res base relocs ss = some ps → ∀ s ∈ ps, s.align > 0 := by
    intro res base relocs ss; induction ss with
    | nil => intro ps _ hp; injection hp with h; subst h; intro _ hm; cases hm
    | cons s rest ih =>
        intro ps hA hp; dsimp only [patchTextSections] at hp
        cases h1 : patchOneSection res base relocs s <;> cases h2 : patchTextSections res base relocs rest <;>
          rw [h1, h2] at hp <;> cases hp
        intro x hx; cases hx with
        | head => unfold patchOneSection at h1; split at h1
                  · cases hR : applyRelocs res base s.bytes relocs <;> rw [hR] at h1 <;> cases h1
                    exact hA s (List.mem_cons_self ..)
                  · cases h1; exact hA s (List.mem_cons_self ..)
        | tail _ htl => exact ih _ (fun y hy => hA y (List.mem_cons_of_mem _ hy)) h2 x htl
  refine ⟨hEq, ?_, ?_⟩
  · intro b₁ b₂ h1 h2; rw [hEq] at h1; rw [h1] at h2; injection h2 with hb; subst hb
    exact ⟨rfl, rfl, fun _ => rfl⟩
  · intro out hOut; unfold emitArtifact emitFromCanonical at hOut; let c := canonicalizeInput inp₁
    cases hAll : c.sections.all (fun s => decide (s.align > 0)) <;>
      cases hE : lookupSymOffset c.symbols c.entrySym <;> rw [hAll, hE] at hOut; any_goals cases hOut
    rename_i eOff; cases hP : patchTextSections (lookupSymOffset c.symbols) standaloneHeaderSize
      c.relocs c.sections <;> rw [hP] at hOut; · cases hOut
    rename_i pSecs; dsimp only [Option.bind] at hOut; split at hOut
    · next hLt =>
        injection hOut with hOE; subst hOE
        have hLay := layoutSections_disjoint_and_monotone standaloneHeaderSize pSecs
          (hAP _ _ _ _ _ (fun s hs => of_decide_eq_true (List.all_eq_true.mp hAll s hs)) hP)
        let hdr : StandaloneHeader :=
          { entryOffset := eOff, totalSize := (layoutSections standaloneHeaderSize pSecs).2, noRpath := true }
        have hLE := hLay.2.2.2.2.2.2 (emitHeaderBytes hdr) (by
          simp [emitHeaderBytes, elfMagic, encodeLe, zeroPad, standaloneHeaderSize])
        obtain ⟨_, hPf⟩ := hPref (emitHeaderBytes hdr) pSecs
        exact ⟨by change (emitPaddedSections _ pSecs).length < _; rw [hLE]; exact hLt,
               by change (emitPaddedSections _ pSecs).length ≥ _; rw [hLE]; exact hLay.2.1,
               by change (emitPaddedSections _ pSecs).take 5 = _; rw [hPf]; rfl⟩
    · cases hOut
/-- info: 'ZedVerify.Stage1SelfhostCodecSound.emitArtifact_deterministic'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Stage1SelfhostCodecSound.emitArtifact_deterministic

/-! ## 7. Fail-Closed Negative Controls -/
/-- Negative Control 1: Rounding down overlaps `.rodata`/`[96,120)` with `.text`/`[64,101)` at byte `96`. -/
theorem neg_ctrl_unaligned_section_overlap :
    let secs : List SectionSpec :=
      [ { name := ".text", kind := .text, align := 16, bytes := List.replicate 37 0x90 },
        { name := ".rodata", kind := .rodata, align := 16, bytes := List.replicate 24 0x41 } ]
    (∃ t r, (layoutSectionsWith (fun x a => if a ≤ 1 then x else (x / a) * a) 64 secs).1 = [t, r] ∧
      inInterval t.offset t.size 96 ∧ inInterval r.offset r.size 96) ∧
    (∃ t r, (layoutSectionsWith (fun x _ => x) 64 secs).1 = [t, r] ∧ ¬ (r.align ∣ r.offset)) ∧
    (∃ t r, (layoutSections 64 secs).1 = [t, r] ∧ t.offset = 64 ∧ r.offset = 112 ∧
      t.offset + t.size ≤ r.offset ∧ r.align ∣ r.offset ∧ (layoutSections 64 secs).2 = 136) :=
  ⟨⟨_, _, rfl, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩, ⟨_, _, rfl, by decide⟩,
   ⟨_, _, rfl, rfl, rfl, by decide, by decide, rfl⟩⟩
/-- info: 'ZedVerify.Stage1SelfhostCodecSound.neg_ctrl_unaligned_section_overlap'
depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.Stage1SelfhostCodecSound.neg_ctrl_unaligned_section_overlap

def unsoundStripSkipRpath (img : LinkedImage) := { stripAndFilter img with dynEntries := img.dynEntries }
/-- Negative Control 2: Unfiltered `DT_RPATH`, denylist, OOB reloc & `1 MB` cap all fail closed. -/
theorem neg_ctrl_unfiltered_rpath_violates_standalone :
    let rawImg : LinkedImage :=
      { header := { entryOffset := 64, totalSize := 128, noRpath := false }
        sections := [ { name := ".text", kind := .text, offset := 64, size := 32, align := 16 },
                      { name := ".debug_info", kind := .debug, offset := 96, size := 32, align := 1 } ]
        symbols := [ { name := "_start", offset := 64, isExported := true },
                     { name := "cranelift_emit_func", offset := 72, isExported := false } ]
        dynEntries := [{ tag := .dtRpath, value := "/opt/host/lib" }] }
    let bigImg : LinkedImage := { header := { entryOffset := 64, totalSize := 1048576, noRpath := true },
                                  sections := [], symbols := [], dynEntries := [] }
    let oob : Reloc := { offset := 6, kind := .pc32, symName := "_start", addend := 0 }
    let leaked := unsoundStripSkipRpath rawImg; let clean := stripAndFilter rawImg
    isStandaloneValid rawImg = false ∧ emitStandaloneChecked rawImg = none ∧
    isStandaloneValid leaked = false ∧ emitStandaloneChecked leaked = none ∧
    isStandaloneValid bigImg = false ∧ emitStandaloneChecked bigImg = none ∧
    applyRelocs (fun s => if s = "_start" then some 64 else none) 64 (List.replicate 8 0x00) [oob] = none ∧
    isStandaloneValid clean = true ∧ emitStandaloneChecked clean = some clean.header ∧
    clean.header.noRpath = true ∧ clean.header.totalSize < standaloneMaxBytes ∧
    lookupSymOffset clean.symbols "_start" = some 64 ∧
    lookupSymOffset clean.symbols "cranelift_emit_func" = none := by decide
/-- info: 'ZedVerify.Stage1SelfhostCodecSound.neg_ctrl_unfiltered_rpath_violates_standalone'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Stage1SelfhostCodecSound.neg_ctrl_unfiltered_rpath_violates_standalone

end ZedVerify.Stage1SelfhostCodecSound
