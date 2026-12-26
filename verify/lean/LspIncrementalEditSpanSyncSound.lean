/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  LSP Incremental Text-Edit UTF-16/UTF-8 Offset Mapping & Diagnostic Span Stability Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/LspIncrementalEditSpanSyncSound.lean
  Mirrors:
    - `zed/selfhost/zedc/lsp_json.zed`
        (`cp_utf16_len`, `lsp_pos_to_byte_offset`)
    - `zed/selfhost/zedc/lsp_diagnostics.zed`
        (`LspPosition`, `LspDiagnosticEntry`, `byte_offset_to_lsp_pos`, `write_lsp_diagnostic`)
    - `zed/selfhost/zedc/lsp_commands.zed`
        (`apply_did_change` incremental `contentChanges` range replacement)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering:

    Part 1 — Unicode Scalar Validity, UTF-8 Byte Width & UTF-16 Code-Unit Algebra
    Part 2 — Document Model, Character Boundaries & UTF-8 <-> UTF-16 Position Bijection
    Part 3 — Incremental Text Edits, Boundary Safety & Sequential `didChange` Composition
    Part 4 — Diagnostic Span Relocation, Content Slice Stability & Fail-Closed Overlap Invalidation
    Part 5 — Small-Step Incremental LSP Document Session State Machine & Master Soundness Theorem
    Part 6 — Concrete Negative-Control Counterexample / Refutation Theorems (`¬ ...`)
    Part 7 — Kernel-Checked Executable Positive Witnesses (`rfl` / `decide`)
    Part 8 — Zero-Trust Kernel Axiom Audit (`#guard_msgs` + `#print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/LspIncrementalEditSpanSyncSound.lean
-/

namespace ZedVerify.LspIncrementalEditSpanSyncSound

/-! ============================================================================
    PART 1 — Unicode Scalar Validity, UTF-8 Byte Width & UTF-16 Code-Unit Algebra
    ============================================================================ -/

/-- ASCII line feed (`\n`, U+000A). -/
def CP_LF : Nat := 10

/-- ASCII carriage return (`\r`, U+000D). -/
def CP_CR : Nat := 13

/-- Maximum ASCII scalar value (U+007F). -/
def UTF8_1BYTE_MAX : Nat := 0x7F

/-- Maximum 2-byte UTF-8 scalar value (U+07FF). -/
def UTF8_2BYTE_MAX : Nat := 0x7FF

/-- Maximum Unicode Basic Multilingual Plane scalar value (U+FFFF). -/
def UTF16_BMP_MAX : Nat := 0xFFFF

/-- Maximum Unicode scalar value (U+10FFFF). -/
def UNICODE_MAX : Nat := 0x10FFFF

/-- Lower bound of UTF-16 surrogate code point range (U+D800). -/
def SURROGATE_MIN : Nat := 0xD800

/-- Upper bound of UTF-16 surrogate code point range (U+DFFF). -/
def SURROGATE_MAX : Nat := 0xDFFF

/-- A natural number is a valid Unicode scalar value (excludes UTF-16 surrogates). -/
def isValidScalar (cp : Nat) : Prop :=
  cp ≤ UNICODE_MAX ∧ ¬ (SURROGATE_MIN ≤ cp ∧ cp ≤ SURROGATE_MAX)

/-- Exact UTF-8 encoded byte length of a Unicode scalar value (`1..4`). -/
def utf8Width (cp : Nat) : Nat :=
  if cp ≤ UTF8_1BYTE_MAX then 1
  else if cp ≤ UTF8_2BYTE_MAX then 2
  else if cp ≤ UTF16_BMP_MAX then 3
  else 4

/-- Exact UTF-16 code-unit length of a Unicode scalar value (`1` for BMP, `2` for supplementary). -/
def utf16Width (cp : Nat) : Nat :=
  if cp ≤ UTF16_BMP_MAX then 1 else 2

theorem utf8Width_pos (cp : Nat) : 1 ≤ utf8Width cp := by
  unfold utf8Width
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem utf8Width_le_four (cp : Nat) : utf8Width cp ≤ 4 := by
  unfold utf8Width
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem utf16Width_pos (cp : Nat) : 1 ≤ utf16Width cp := by
  unfold utf16Width
  split <;> omega

theorem utf16Width_le_two (cp : Nat) : utf16Width cp ≤ 2 := by
  unfold utf16Width
  split <;> omega

/-- Fundamental encoding inequality: UTF-16 code units never exceed UTF-8 bytes for any scalar. -/
theorem utf16Width_le_utf8Width (cp : Nat) : utf16Width cp ≤ utf8Width cp := by
  unfold utf16Width utf8Width UTF8_1BYTE_MAX UTF8_2BYTE_MAX UTF16_BMP_MAX
  split
  · split
    · omega
    · split <;> omega
  · split
    · omega
    · split <;> omega

/-- Supplementary-plane scalars strictly require 2 UTF-16 code units and 4 UTF-8 bytes. -/
theorem supplementary_widths {cp : Nat} (h : UTF16_BMP_MAX < cp) :
    utf16Width cp = 2 ∧ utf8Width cp = 4 := by
  unfold utf16Width utf8Width UTF8_1BYTE_MAX UTF8_2BYTE_MAX UTF16_BMP_MAX at *
  constructor
  · split <;> omega
  · split
    · omega
    · split
      · omega
      · split <;> omega

theorem lf_widths : utf8Width CP_LF = 1 ∧ utf16Width CP_LF = 1 := by
  decide

/-! ============================================================================
    PART 2 — Document Model, Character Boundaries & UTF-8 <-> UTF-16 Bijection
    ============================================================================ -/

/-- A UTF-8 text document modeled as its exact sequence of Unicode scalar values. -/
abbrev Doc := List Nat

/-- A document is well-formed when every scalar is a valid Unicode scalar value. -/
def DocWf (d : Doc) : Prop :=
  ∀ c ∈ d, isValidScalar c

theorem docWf_nil : DocWf [] := by
  intro c hc
  cases hc

theorem docWf_append {d1 d2 : Doc} (h1 : DocWf d1) (h2 : DocWf d2) : DocWf (d1 ++ d2) := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact h1 c h
  · exact h2 c h

theorem docWf_take {d : Doc} (h : DocWf d) (k : Nat) : DocWf (d.take k) := by
  intro c hc
  exact h c (List.mem_of_mem_take hc)

theorem docWf_drop {d : Doc} (h : DocWf d) (k : Nat) : DocWf (d.drop k) := by
  intro c hc
  exact h c (List.mem_of_mem_drop hc)

/-- Total UTF-8 byte length of a document. -/
def docByteLen : Doc → Nat
  | []      => 0
  | c :: cs => utf8Width c + docByteLen cs

theorem docByteLen_nil : docByteLen [] = 0 := rfl

theorem docByteLen_cons (c : Nat) (cs : Doc) :
    docByteLen (c :: cs) = utf8Width c + docByteLen cs := rfl

theorem docByteLen_append (d1 d2 : Doc) :
    docByteLen (d1 ++ d2) = docByteLen d1 + docByteLen d2 := by
  induction d1 with
  | nil => simp [docByteLen]
  | cons c cs ih =>
    simp [docByteLen, ih, Nat.add_assoc]

/-- Prefix UTF-8 byte length is strictly increasing with character index. -/
theorem docByteLen_take_strict_mono {d : Doc} {k1 k2 : Nat}
    (hlt : k1 < k2) (hle : k2 ≤ d.length) :
    docByteLen (d.take k1) < docByteLen (d.take k2) := by
  induction d generalizing k1 k2 with
  | nil => simp at hle; omega
  | cons c cs ih =>
    cases k1 with
    | zero =>
      cases k2 with
      | zero => omega
      | succ k2' =>
        simp [docByteLen]
        have hw := utf8Width_pos c
        omega
    | succ k1' =>
      cases k2 with
      | zero => omega
      | succ k2' =>
        simp only [List.take_succ_cons, docByteLen_cons]
        have hlt' : k1' < k2' := by omega
        have hle' : k2' ≤ cs.length := by simp at hle; omega
        have hsub := ih hlt' hle'
        omega

theorem docByteLen_take_mono {d : Doc} {k1 k2 : Nat}
    (hle12 : k1 ≤ k2) (hle2 : k2 ≤ d.length) :
    docByteLen (d.take k1) ≤ docByteLen (d.take k2) := by
  rcases Nat.eq_or_lt_of_le hle12 with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (docByteLen_take_strict_mono hlt hle2)

theorem docByteLen_take_le (d : Doc) (k : Nat) :
    docByteLen (d.take k) ≤ docByteLen d := by
  have hlen : docByteLen d = docByteLen (d.take k) + docByteLen (d.drop k) := by
    rw [← docByteLen_append, List.take_append_drop]
  omega

/-- Byte offset `b` is a valid UTF-8 character boundary in `d`. -/
def isCharBoundary (d : Doc) (b : Nat) : Prop :=
  ∃ k : Nat, k ≤ d.length ∧ b = docByteLen (d.take k)

theorem isCharBoundary_zero (d : Doc) : isCharBoundary d 0 :=
  ⟨0, Nat.zero_le _, rfl⟩

theorem isCharBoundary_end (d : Doc) : isCharBoundary d (docByteLen d) :=
  ⟨d.length, Nat.le_refl _, by simp⟩

theorem isCharBoundary_le_len {d : Doc} {b : Nat} (hb : isCharBoundary d b) :
    b ≤ docByteLen d := by
  rcases hb with ⟨k, _, rfl⟩
  exact docByteLen_take_le d k

/-- Every character boundary uniquely determines its scalar index in `d`. -/
theorem charBoundary_index_unique {d : Doc} {k1 k2 : Nat}
    (h1 : k1 ≤ d.length) (h2 : k2 ≤ d.length)
    (heq : docByteLen (d.take k1) = docByteLen (d.take k2)) : k1 = k2 := by
  rcases Nat.lt_trichotomy k1 k2 with hlt | rfl | hgt
  · have := docByteLen_take_strict_mono hlt h2; omega
  · rfl
  · have := docByteLen_take_strict_mono hgt h1; omega

/-- Zero-based LSP `(line, character)` coordinate in UTF-16 code units. -/
structure LspPos where
  line      : Nat
  character : Nat
  deriving Repr, DecidableEq, BEq

/-- Lexicographic non-strict order on LSP positions. -/
def LspPos.le (p1 p2 : LspPos) : Prop :=
  p1.line < p2.line ∨ (p1.line = p2.line ∧ p1.character ≤ p2.character)

instance (p1 p2 : LspPos) : Decidable (LspPos.le p1 p2) := by
  unfold LspPos.le
  infer_instance

/-- Lexicographic strict order on LSP positions. -/
def LspPos.lt (p1 p2 : LspPos) : Prop :=
  p1.line < p2.line ∨ (p1.line = p2.line ∧ p1.character < p2.character)

theorem LspPos.le_refl (p : LspPos) : LspPos.le p p :=
  Or.inr ⟨rfl, Nat.le_refl _⟩

theorem LspPos.le_trans {p1 p2 p3 : LspPos} (h12 : LspPos.le p1 p2) (h23 : LspPos.le p2 p3) :
    LspPos.le p1 p3 := by
  rcases h12 with h12l | ⟨h12l, h12c⟩ <;> rcases h23 with h23l | ⟨h23l, h23c⟩
  · exact Or.inl (Nat.lt_trans h12l h23l)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, Nat.le_trans h12c h23c⟩

theorem LspPos.le_antisymm {p1 p2 : LspPos} (h12 : LspPos.le p1 p2) (h21 : LspPos.le p2 p1) :
    p1 = p2 := by
  cases p1 with
  | mk l1 c1 =>
    cases p2 with
    | mk l2 c2 =>
      simp only [LspPos.le] at h12 h21
      have hl : l1 = l2 := by omega
      have hc : c1 = c2 := by omega
      simp [hl, hc]

theorem LspPos.le_of_lt {p1 p2 : LspPos} (h : LspPos.lt p1 p2) : LspPos.le p1 p2 := by
  rcases h with hl | ⟨hl, hc⟩
  · exact Or.inl hl
  · exact Or.inr ⟨hl, Nat.le_of_lt hc⟩

theorem LspPos.lt_trans {p1 p2 p3 : LspPos} (h12 : LspPos.lt p1 p2) (h23 : LspPos.lt p2 p3) :
    LspPos.lt p1 p3 := by
  rcases h12 with h12l | ⟨h12l, h12c⟩ <;> rcases h23 with h23l | ⟨h23l, h23c⟩
  · exact Or.inl (Nat.lt_trans h12l h23l)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, Nat.lt_trans h12c h23c⟩

theorem LspPos.le_of_not_lt {p1 p2 : LspPos} (h : ¬ LspPos.lt p2 p1) : LspPos.le p1 p2 := by
  unfold LspPos.lt at h
  unfold LspPos.le
  by_cases hlt : p1.line < p2.line
  · exact Or.inl hlt
  · by_cases heq : p1.line = p2.line
    · right
      refine ⟨heq, ?_⟩
      by_cases hc : p1.character ≤ p2.character
      · exact hc
      · exfalso; apply h; right; exact ⟨heq.symm, by omega⟩
    · exfalso; apply h; left; omega

theorem LspPos.not_lt_of_le {p1 p2 : LspPos} (h : LspPos.le p1 p2) : ¬ LspPos.lt p2 p1 := by
  intro hlt
  rcases h with h1 | ⟨h1, h2⟩ <;> rcases hlt with h3 | ⟨h3, h4⟩ <;> omega

/-- Advance an LSP UTF-16 position across a single Unicode scalar `c`. -/
def advancePos (p : LspPos) (c : Nat) : LspPos :=
  if c == CP_LF then { line := p.line + 1, character := 0 }
  else { line := p.line, character := p.character + utf16Width c }

/-- Stepping across any scalar strictly advances the LSP position lexicographically. -/
theorem advancePos_strict_lt (p : LspPos) (c : Nat) : LspPos.lt p (advancePos p c) := by
  unfold advancePos LspPos.lt
  split
  · left; simp
  · right
    have hw := utf16Width_pos c
    simp; omega

/-- Prefix LSP position after scanning all scalars of `d` from `p`. -/
def scanPosFrom (p : LspPos) (d : Doc) : LspPos :=
  d.foldl advancePos p

/-- LSP position at the end of a prefix `d` starting from `(0, 0)`. -/
def prefixPos (d : Doc) : LspPos :=
  scanPosFrom { line := 0, character := 0 } d

theorem scanPosFrom_nil (p : LspPos) : scanPosFrom p [] = p := rfl

theorem scanPosFrom_cons (p : LspPos) (c : Nat) (cs : Doc) :
    scanPosFrom p (c :: cs) = scanPosFrom (advancePos p c) cs := rfl

theorem scanPosFrom_append (p : LspPos) (d1 d2 : Doc) :
    scanPosFrom p (d1 ++ d2) = scanPosFrom (scanPosFrom p d1) d2 := by
  unfold scanPosFrom
  exact List.foldl_append

theorem scanPosFrom_le_self (p : LspPos) (d : Doc) : LspPos.le p (scanPosFrom p d) := by
  induction d generalizing p with
  | nil => exact LspPos.le_refl p
  | cons c cs ih =>
    rw [scanPosFrom_cons]
    exact LspPos.le_trans (LspPos.le_of_lt (advancePos_strict_lt p c)) (ih (advancePos p c))

theorem scanPosFrom_strict_lt_cons (p : LspPos) (c : Nat) (cs : Doc) :
    LspPos.lt p (scanPosFrom p (c :: cs)) := by
  rw [scanPosFrom_cons]
  have h1 := advancePos_strict_lt p c
  have h2 := scanPosFrom_le_self (advancePos p c) cs
  rcases h1 with h1l | ⟨h1l, h1c⟩ <;> rcases h2 with h2l | ⟨h2l, h2c⟩
  · exact Or.inl (Nat.lt_trans h1l h2l)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega⟩

/-- Prefix LSP positions are strictly monotone in scalar index. -/
theorem prefixPos_take_strict_mono {d : Doc} {k1 k2 : Nat}
    (hlt : k1 < k2) (hle : k2 ≤ d.length) :
    LspPos.lt (prefixPos (d.take k1)) (prefixPos (d.take k2)) := by
  have hsplit : d.take k2 = d.take k1 ++ (d.drop k1).take (k2 - k1) := by
    induction d generalizing k1 k2 with
    | nil => simp at hle; omega
    | cons c cs ih =>
      cases k1 with
      | zero => simp
      | succ k1' =>
        cases k2 with
        | zero => omega
        | succ k2' =>
          simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
          have h1 : k1' < k2' := by omega
          have h2 : k2' ≤ cs.length := by simp at hle; omega
          have hsub : k2' + 1 - (k1' + 1) = k2' - k1' := by omega
          rw [hsub]
          exact congrArg (c :: ·) (ih h1 h2)
  have hne : (d.drop k1).take (k2 - k1) ≠ [] := by
    intro hemp
    have hlen : ((d.drop k1).take (k2 - k1)).length = 0 := by simp [hemp]
    rw [List.length_take, List.length_drop] at hlen
    omega
  cases htail : (d.drop k1).take (k2 - k1) with
  | nil => exact absurd htail hne
  | cons c cs =>
    unfold prefixPos
    rw [hsplit, htail, scanPosFrom_append]
    exact scanPosFrom_strict_lt_cons _ c cs

/-- Converts a UTF-8 byte offset into a 0-based UTF-16 `LspPos`, stopping before any
    scalar whose byte span would exceed `byteOff` (mirrors `byte_offset_to_lsp_pos`). -/
def byteToLspPosAux (p : LspPos) (rem : Nat) : Doc → LspPos
  | []      => p
  | c :: cs =>
    if utf8Width c ≤ rem then
      byteToLspPosAux (advancePos p c) (rem - utf8Width c) cs
    else
      p

def byteToLspPos (d : Doc) (byteOff : Nat) : LspPos :=
  byteToLspPosAux { line := 0, character := 0 } byteOff d

/-- Converts a 0-based UTF-16 `LspPos` into a scalar index in `d`, snapping safely
    to the largest character boundary whose position is `≤ target`
    (mirrors `lsp_pos_to_byte_offset` with mid-surrogate safety). -/
def lspPosToCharIdxAux (p : LspPos) (target : LspPos) : Doc → Nat
  | []      => 0
  | c :: cs =>
    if LspPos.le (advancePos p c) target then
      1 + lspPosToCharIdxAux (advancePos p c) target cs
    else
      0

def lspPosToCharIdx (d : Doc) (target : LspPos) : Nat :=
  lspPosToCharIdxAux { line := 0, character := 0 } target d

/-- Converts a 0-based UTF-16 `LspPos` into a UTF-8 byte offset in `d`. -/
def lspPosToByte (d : Doc) (target : LspPos) : Nat :=
  docByteLen (d.take (lspPosToCharIdx d target))

theorem lspPosToCharIdxAux_le_length (p target : LspPos) (d : Doc) :
    lspPosToCharIdxAux p target d ≤ d.length := by
  induction d generalizing p with
  | nil => simp [lspPosToCharIdxAux]
  | cons c cs ih =>
    unfold lspPosToCharIdxAux
    split
    · have := ih (advancePos p c); simp; omega
    · simp

theorem lspPosToCharIdx_le_length (d : Doc) (target : LspPos) :
    lspPosToCharIdx d target ≤ d.length :=
  lspPosToCharIdxAux_le_length { line := 0, character := 0 } target d

/-- **Boundary Safety Theorem**: `lspPosToByte` ALWAYS lands on a valid UTF-8 character
    boundary in `d`, even for mid-surrogate columns or past-EOF positions. -/
theorem lspPosToByte_always_charBoundary (d : Doc) (target : LspPos) :
    isCharBoundary d (lspPosToByte d target) :=
  ⟨lspPosToCharIdx d target, lspPosToCharIdx_le_length d target, rfl⟩

theorem lspPosToByte_le_docByteLen (d : Doc) (target : LspPos) :
    lspPosToByte d target ≤ docByteLen d :=
  isCharBoundary_le_len (lspPosToByte_always_charBoundary d target)

/-- Exact evaluation of `byteToLspPosAux` at a character boundary `docByteLen (d.take k)`. -/
theorem byteToLspPosAux_at_take (p : LspPos) (d : Doc) (k : Nat) (hk : k ≤ d.length) :
    byteToLspPosAux p (docByteLen (d.take k)) d = scanPosFrom p (d.take k) := by
  induction d generalizing p k with
  | nil =>
    cases k with
    | zero => rfl
    | succ _ => simp at hk
  | cons c cs ih =>
    cases k with
    | zero =>
      simp only [List.take_zero, docByteLen_nil, scanPosFrom_nil]
      unfold byteToLspPosAux
      have hw := utf8Width_pos c
      have hnot : ¬ (utf8Width c ≤ 0) := by omega
      simp [hnot]
    | succ k' =>
      simp only [List.take_succ_cons, docByteLen_cons, scanPosFrom_cons]
      unfold byteToLspPosAux
      have hle : utf8Width c ≤ utf8Width c + docByteLen (cs.take k') := by omega
      simp only [hle, ↓reduceIte, Nat.add_sub_cancel_left]
      have hk' : k' ≤ cs.length := by simp at hk; omega
      exact ih (advancePos p c) k' hk'

theorem byteToLspPos_at_take (d : Doc) (k : Nat) (hk : k ≤ d.length) :
    byteToLspPos d (docByteLen (d.take k)) = prefixPos (d.take k) :=
  byteToLspPosAux_at_take { line := 0, character := 0 } d k hk

/-- Exact evaluation of `lspPosToCharIdxAux` at a character boundary `scanPosFrom p (d.take k)`. -/
theorem lspPosToCharIdxAux_at_take (p : LspPos) (d : Doc) (k : Nat) (hk : k ≤ d.length) :
    lspPosToCharIdxAux p (scanPosFrom p (d.take k)) d = k := by
  induction d generalizing p k with
  | nil =>
    cases k with
    | zero => rfl
    | succ _ => simp at hk
  | cons c cs ih =>
    cases k with
    | zero =>
      simp only [List.take_zero, scanPosFrom_nil]
      unfold lspPosToCharIdxAux
      have hlt := advancePos_strict_lt p c
      have hnot : ¬ LspPos.le (advancePos p c) p := by
        intro hle
        exact LspPos.not_lt_of_le hle hlt
      simp [hnot]
    | succ k' =>
      simp only [List.take_succ_cons, scanPosFrom_cons]
      unfold lspPosToCharIdxAux
      have hle : LspPos.le (advancePos p c) (scanPosFrom (advancePos p c) (cs.take k')) :=
        scanPosFrom_le_self (advancePos p c) (cs.take k')
      simp only [hle, ↓reduceIte]
      have hk' : k' ≤ cs.length := by simp at hk; omega
      have hrec := ih (advancePos p c) k' hk'
      omega

theorem lspPosToCharIdx_at_take (d : Doc) (k : Nat) (hk : k ≤ d.length) :
    lspPosToCharIdx d (prefixPos (d.take k)) = k :=
  lspPosToCharIdxAux_at_take { line := 0, character := 0 } d k hk

/-- **Bijection Theorem (UTF-8 -> UTF-16 -> UTF-8)**:
    At every valid UTF-8 character boundary `b`, converting to LSP UTF-16 position and back
    recovers `b` identically. -/
theorem lspPosToByte_byteToLspPos_inv {d : Doc} {b : Nat} (hb : isCharBoundary d b) :
    lspPosToByte d (byteToLspPos d b) = b := by
  rcases hb with ⟨k, hk, rfl⟩
  unfold lspPosToByte
  rw [byteToLspPos_at_take d k hk, lspPosToCharIdx_at_take d k hk]

/-- **Bijection Theorem (UTF-16 -> UTF-8 -> UTF-16)**:
    At every valid character-boundary LSP position `p = prefixPos (d.take k)`, converting
    to UTF-8 byte offset and back recovers `p` identically. -/
theorem byteToLspPos_lspPosToByte_inv {d : Doc} {k : Nat} (hk : k ≤ d.length) :
    byteToLspPos d (lspPosToByte d (prefixPos (d.take k))) = prefixPos (d.take k) := by
  unfold lspPosToByte
  rw [lspPosToCharIdx_at_take d k hk, byteToLspPos_at_take d k hk]

/-- `byteToLspPosAux` always returns a position `≥ p`. -/
theorem byteToLspPosAux_ge_start (p : LspPos) (rem : Nat) (d : Doc) :
    LspPos.le p (byteToLspPosAux p rem d) := by
  induction d generalizing p rem with
  | nil => exact LspPos.le_refl p
  | cons c cs ih =>
    unfold byteToLspPosAux
    split
    · exact LspPos.le_trans (LspPos.le_of_lt (advancePos_strict_lt p c))
        (ih (advancePos p c) (rem - utf8Width c))
    · exact LspPos.le_refl p

/-- **Order Preservation (UTF-8 -> UTF-16)**: `byteToLspPos` is monotone in byte offset. -/
theorem byteToLspPosAux_mono (p : LspPos) (d : Doc) {r1 r2 : Nat} (hle : r1 ≤ r2) :
    LspPos.le (byteToLspPosAux p r1 d) (byteToLspPosAux p r2 d) := by
  induction d generalizing p r1 r2 with
  | nil => exact LspPos.le_refl p
  | cons c cs ih =>
    unfold byteToLspPosAux
    by_cases h1 : utf8Width c ≤ r1
    · have h2 : utf8Width c ≤ r2 := Nat.le_trans h1 hle
      simp only [h1, h2, ↓reduceIte]
      exact ih (advancePos p c) (by omega)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : utf8Width c ≤ r2
      · simp only [h2, ↓reduceIte]
        exact LspPos.le_trans (LspPos.le_of_lt (advancePos_strict_lt p c))
          (byteToLspPosAux_ge_start (advancePos p c) (r2 - utf8Width c) cs)
      · simp only [h2, ↓reduceIte]
        exact LspPos.le_refl p

theorem byteToLspPos_mono (d : Doc) {b1 b2 : Nat} (hle : b1 ≤ b2) :
    LspPos.le (byteToLspPos d b1) (byteToLspPos d b2) :=
  byteToLspPosAux_mono { line := 0, character := 0 } d hle

/-- **Order Preservation (UTF-16 -> UTF-8)**: `lspPosToCharIdx` and `lspPosToByte` are monotone. -/
theorem lspPosToCharIdxAux_mono (p : LspPos) (d : Doc) {t1 t2 : LspPos} (hle : LspPos.le t1 t2) :
    lspPosToCharIdxAux p t1 d ≤ lspPosToCharIdxAux p t2 d := by
  induction d generalizing p with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    unfold lspPosToCharIdxAux
    by_cases h1 : LspPos.le (advancePos p c) t1
    · have h2 : LspPos.le (advancePos p c) t2 := LspPos.le_trans h1 hle
      simp only [h1, h2, ↓reduceIte]
      have hrec := ih (advancePos p c)
      omega
    · simp only [h1, ↓reduceIte]
      exact Nat.zero_le _

theorem lspPosToCharIdx_mono (d : Doc) {t1 t2 : LspPos} (hle : LspPos.le t1 t2) :
    lspPosToCharIdx d t1 ≤ lspPosToCharIdx d t2 :=
  lspPosToCharIdxAux_mono { line := 0, character := 0 } d hle

theorem lspPosToByte_mono (d : Doc) {t1 t2 : LspPos} (hle : LspPos.le t1 t2) :
    lspPosToByte d t1 ≤ lspPosToByte d t2 :=
  docByteLen_take_mono (lspPosToCharIdx_mono d hle) (lspPosToCharIdx_le_length d t2)

/-! ============================================================================
    PART 3 — Incremental Text Edits, Boundary Safety & Sequential `didChange`
    ============================================================================ -/

/-- Half-open UTF-8 byte span `[start, stop)` within a document. -/
structure ByteSpan where
  start : Nat
  stop  : Nat
  deriving Repr, DecidableEq, BEq

def ByteSpan.wf (s : ByteSpan) : Prop :=
  s.start ≤ s.stop

def ByteSpan.inBounds (s : ByteSpan) (d : Doc) : Prop :=
  s.wf ∧ s.stop ≤ docByteLen d

def ByteSpan.aligned (s : ByteSpan) (d : Doc) : Prop :=
  s.inBounds d ∧ isCharBoundary d s.start ∧ isCharBoundary d s.stop

/-- Half-open UTF-16 LSP range `[start, stop)`. -/
structure LspRange where
  start : LspPos
  stop  : LspPos
  deriving Repr, DecidableEq, BEq

def LspRange.wf (r : LspRange) : Prop :=
  LspPos.le r.start r.stop

/-- An LSP `TextDocumentContentChangeEvent`: either full-document sync (`range = none`)
    or incremental range replacement (`range = some r`). -/
structure LspTextEdit where
  range   : Option LspRange
  newText : Doc
  deriving Repr, DecidableEq

/-- Resolved character-index splice bounds `(k1, k2)` for an incremental edit,
    clamping `k2 := max k2Raw k1` (mirrors `max(eb_raw, sb)` in `lsp_commands.zed:190`). -/
def resolveEditCharBounds (d : Doc) (r : LspRange) : Nat × Nat :=
  let k1 := lspPosToCharIdx d r.start
  let k2Raw := lspPosToCharIdx d r.stop
  (k1, max k2Raw k1)

/-- Resolved UTF-8 byte bounds `(sb, eb)` for an incremental edit. -/
def resolveEditByteBounds (d : Doc) (r : LspRange) : Nat × Nat :=
  let (k1, k2) := resolveEditCharBounds d r
  (docByteLen (d.take k1), docByteLen (d.take k2))

theorem resolveEditCharBounds_wf (d : Doc) (r : LspRange) :
    let (k1, k2) := resolveEditCharBounds d r
    k1 ≤ k2 ∧ k2 ≤ d.length := by
  unfold resolveEditCharBounds
  have h1 := lspPosToCharIdx_le_length d r.start
  have h2 := lspPosToCharIdx_le_length d r.stop
  omega

theorem resolveEditByteBounds_aligned (d : Doc) (r : LspRange) :
    let (sb, eb) := resolveEditByteBounds d r
    sb ≤ eb ∧ eb ≤ docByteLen d ∧ isCharBoundary d sb ∧ isCharBoundary d eb := by
  unfold resolveEditByteBounds
  have hwf := resolveEditCharBounds_wf d r
  dsimp only at hwf ⊢
  refine ⟨docByteLen_take_mono hwf.1 hwf.2, docByteLen_take_le d _,
    ⟨(resolveEditCharBounds d r).1, Nat.le_trans hwf.1 hwf.2, rfl⟩,
    ⟨(resolveEditCharBounds d r).2, hwf.2, rfl⟩⟩

/-- Apply a single LSP `didChange` edit to document `d`. -/
def applyEdit (d : Doc) (e : LspTextEdit) : Doc :=
  match e.range with
  | none => e.newText
  | some r =>
    let (k1, k2) := resolveEditCharBounds d r
    d.take k1 ++ e.newText ++ d.drop k2

/-- Apply a sequential batch of LSP `contentChanges` edits left-to-right. -/
def applyEdits (d : Doc) (edits : List LspTextEdit) : Doc :=
  edits.foldl applyEdit d

theorem applyEdit_preserves_docWf {d : Doc} {e : LspTextEdit}
    (hd : DocWf d) (he : DocWf e.newText) : DocWf (applyEdit d e) := by
  unfold applyEdit
  cases e.range with
  | none => exact he
  | some r =>
    exact docWf_append (docWf_append (docWf_take hd _) he) (docWf_drop hd _)

theorem applyEdits_preserves_docWf {d : Doc} {edits : List LspTextEdit}
    (hd : DocWf d) (hedits : ∀ e ∈ edits, DocWf e.newText) :
    DocWf (applyEdits d edits) := by
  induction edits generalizing d with
  | nil => exact hd
  | cons e es ih =>
    unfold applyEdits
    simp only [List.foldl_cons]
    have he : DocWf e.newText := hedits e (by simp)
    have hes : ∀ e' ∈ es, DocWf e'.newText := fun e' h => hedits e' (by simp [h])
    exact ih (applyEdit_preserves_docWf hd he) hes

theorem applyEdits_append (d : Doc) (es1 es2 : List LspTextEdit) :
    applyEdits d (es1 ++ es2) = applyEdits (applyEdits d es1) es2 := by
  unfold applyEdits
  exact List.foldl_append

/-- Exact byte-length conservation law for any incremental range edit. -/
theorem applyEdit_byteLen_conservation (d : Doc) (r : LspRange) (ins : Doc) :
    let e : LspTextEdit := { range := some r, newText := ins }
    let (sb, eb) := resolveEditByteBounds d r
    docByteLen (applyEdit d e) + (eb - sb) = docByteLen d + docByteLen ins := by
  dsimp only [applyEdit, resolveEditByteBounds]
  have hwf : (resolveEditCharBounds d r).1 ≤ (resolveEditCharBounds d r).2 ∧
             (resolveEditCharBounds d r).2 ≤ d.length := resolveEditCharBounds_wf d r
  have hlen_d : docByteLen d =
      docByteLen (d.take (resolveEditCharBounds d r).2) +
      docByteLen (d.drop (resolveEditCharBounds d r).2) := by
    rw [← docByteLen_append, List.take_append_drop]
  have hlen_k12 : docByteLen (d.take (resolveEditCharBounds d r).1) ≤
                  docByteLen (d.take (resolveEditCharBounds d r).2) :=
    docByteLen_take_mono hwf.1 hwf.2
  rw [docByteLen_append, docByteLen_append, hlen_d]
  omega

/-- Helper: taking `k ≤ a.length` elements from `a ++ b` equals `a.take k`. -/
theorem take_append_of_le {α : Type} (a b : List α) {k : Nat} (hk : k ≤ a.length) :
    (a ++ b).take k = a.take k := by
  rw [List.take_append]
  have h0 : k - a.length = 0 := by omega
  simp [h0]

/-- Helper: taking `a.length + m` elements from `a ++ b` equals `a ++ b.take m`. -/
theorem take_append_add {α : Type} (a b : List α) (m : Nat) :
    (a ++ b).take (a.length + m) = a ++ b.take m := by
  rw [List.take_append]
  have h1 : List.take (a.length + m) a = a := List.take_of_length_le (by omega)
  have h2 : a.length + m - a.length = m := by omega
  rw [h1, h2]

/-- Helper: dropping `a.length + m` elements from `a ++ b` equals `b.drop m`. -/
theorem drop_append_add {α : Type} (a b : List α) (m : Nat) :
    (a ++ b).drop (a.length + m) = b.drop m := by
  rw [List.drop_append]
  have h1 : List.drop (a.length + m) a = [] := List.drop_eq_nil_of_le (by omega)
  have h2 : a.length + m - a.length = m := by omega
  rw [h1, h2, List.nil_append]

/-- Character slice of `d` between scalar indices `k1` and `k2`. -/
def charSlice (d : Doc) (k1 k2 : Nat) : Doc :=
  (d.drop k1).take (k2 - k1)

/-- Prefix preservation: every prefix strictly before the edit is byte-for-byte identical. -/
theorem applyEdit_prefix_preserved (d : Doc) (r : LspRange) (ins : Doc)
    {k : Nat} (hk : k ≤ (resolveEditCharBounds d r).1) :
    (applyEdit d { range := some r, newText := ins }).take k = d.take k := by
  dsimp only [applyEdit]
  have hwf : (resolveEditCharBounds d r).1 ≤ (resolveEditCharBounds d r).2 ∧
             (resolveEditCharBounds d r).2 ≤ d.length := resolveEditCharBounds_wf d r
  have hlen : (d.take (resolveEditCharBounds d r).1).length = (resolveEditCharBounds d r).1 :=
    List.length_take_of_le (Nat.le_trans hwf.1 hwf.2)
  rw [List.append_assoc,
      take_append_of_le (d.take (resolveEditCharBounds d r).1)
        (ins ++ d.drop (resolveEditCharBounds d r).2) (by omega)]
  rw [List.take_take, Nat.min_eq_left hk]

/-- Suffix preservation: any character slice at or after `k2` appears verbatim shifted by `ins.length`
    relative to `k1` in the edited document. -/
theorem applyEdit_suffix_slice_preserved (d : Doc) (r : LspRange) (ins : Doc)
    {i j : Nat} (hi : (resolveEditCharBounds d r).2 ≤ i) :
    let k1 := (resolveEditCharBounds d r).1
    let k2 := (resolveEditCharBounds d r).2
    let d' := applyEdit d { range := some r, newText := ins }
    charSlice d' (i - k2 + k1 + ins.length) (j - k2 + k1 + ins.length) = charSlice d i j := by
  dsimp only [applyEdit, charSlice]
  have hwf : (resolveEditCharBounds d r).1 ≤ (resolveEditCharBounds d r).2 ∧
             (resolveEditCharBounds d r).2 ≤ d.length := resolveEditCharBounds_wf d r
  have hlen : (d.take (resolveEditCharBounds d r).1 ++ ins).length =
      (resolveEditCharBounds d r).1 + ins.length := by
    rw [List.length_append, List.length_take_of_le (Nat.le_trans hwf.1 hwf.2)]
  have hshift : i - (resolveEditCharBounds d r).2 + (resolveEditCharBounds d r).1 + ins.length =
      (d.take (resolveEditCharBounds d r).1 ++ ins).length + (i - (resolveEditCharBounds d r).2) := by
    omega
  have hdiff : (j - (resolveEditCharBounds d r).2 + (resolveEditCharBounds d r).1 + ins.length) -
      (i - (resolveEditCharBounds d r).2 + (resolveEditCharBounds d r).1 + ins.length) = j - i := by
    omega
  rw [hdiff, hshift,
      drop_append_add (d.take (resolveEditCharBounds d r).1 ++ ins)
        (d.drop (resolveEditCharBounds d r).2) (i - (resolveEditCharBounds d r).2),
      List.drop_drop]
  have hadd : (resolveEditCharBounds d r).2 + (i - (resolveEditCharBounds d r).2) = i := by omega
  rw [hadd]

/-! ============================================================================
    PART 4 — Diagnostic Span Relocation, Content Slice Stability & Fail-Closed
             Overlap Invalidation
    ============================================================================ -/

/-- Outcome of relocating a byte-offset diagnostic span across an edit `[sb, eb)`
    with replacement byte length `insLen`. -/
inductive RelocResult where
  | unchanged   (span : ByteSpan)
  | shifted     (span : ByteSpan)
  | invalidated
  deriving Repr, DecidableEq

/-- Relocates a diagnostic `ByteSpan` across a single byte-range edit `[sb, eb)` with
    replacement byte length `insLen`.
    - Strictly before (`s.stop ≤ sb`): unchanged.
    - Strictly after (`eb ≤ s.start`): shifted by `+ insLen - (eb - sb)`.
    - Otherwise (overlaps edit region): fail-closed `invalidated`. -/
def relocateSpan (sb eb insLen : Nat) (s : ByteSpan) : RelocResult :=
  if s.stop ≤ sb then
    .unchanged s
  else if eb ≤ s.start then
    .shifted { start := s.start - eb + sb + insLen, stop := s.stop - eb + sb + insLen }
  else
    .invalidated

/-- Encodes a UTF-8 `ByteSpan` into a UTF-16 `LspRange` for `textDocument/publishDiagnostics`. -/
def encodeDiagRange (d : Doc) (s : ByteSpan) : LspRange :=
  { start := byteToLspPos d s.start, stop := byteToLspPos d (max s.stop s.start) }

theorem encodeDiagRange_wf (d : Doc) (s : ByteSpan) : (encodeDiagRange d s).wf := by
  unfold encodeDiagRange LspRange.wf
  exact byteToLspPos_mono d (Nat.le_max_right s.stop s.start)

theorem encodeDiagRange_roundtrip {d : Doc} {s : ByteSpan} (ha : s.aligned d) :
    lspPosToByte d (encodeDiagRange d s).start = s.start ∧
    lspPosToByte d (encodeDiagRange d s).stop = s.stop := by
  unfold encodeDiagRange
  have hmax : max s.stop s.start = s.stop := Nat.max_eq_left ha.1.1
  rw [hmax]
  exact ⟨lspPosToByte_byteToLspPos_inv ha.2.1, lspPosToByte_byteToLspPos_inv ha.2.2⟩

/-- Helper: if `k ≤ k1`, then `docByteLen (d.take k) ≤ docByteLen (d.take k1)` and conversely. -/
theorem charIdx_le_iff_byteLen_le {d : Doc} {k1 k2 : Nat}
    (h1 : k1 ≤ d.length) (h2 : k2 ≤ d.length) :
    k1 ≤ k2 ↔ docByteLen (d.take k1) ≤ docByteLen (d.take k2) := by
  constructor
  · intro h; exact docByteLen_take_mono h h2
  · intro h
    by_cases hle : k1 ≤ k2
    · exact hle
    · have hgt : k2 < k1 := by omega
      have hlt := docByteLen_take_strict_mono hgt h1
      omega

/-- **Unchanged Span Stability Theorem**:
    If a char-aligned diagnostic `s` lies before the edit (`s.stop ≤ sb`), then in the
    edited document `d'`:
    1. `s` stays aligned and in-bounds in `d'`;
    2. its UTF-16 LSP range `encodeDiagRange d' s` is IDENTICAL to `encodeDiagRange d s`;
    3. its underlying Unicode character slice is IDENTICAL. -/
theorem relocateSpan_unchanged_sound (d : Doc) (r : LspRange) (ins : Doc)
    {s : ByteSpan} (ha : s.aligned d)
    (hpre : s.stop ≤ (resolveEditByteBounds d r).1) :
    let e : LspTextEdit := { range := some r, newText := ins }
    let d' := applyEdit d e
    s.aligned d' ∧
    encodeDiagRange d' s = encodeDiagRange d s ∧
    ∀ ki kj, ki ≤ d.length → kj ≤ d.length →
      s.start = docByteLen (d.take ki) → s.stop = docByteLen (d.take kj) →
      charSlice d' ki kj = charSlice d ki kj := by
  dsimp only
  let k1 := (resolveEditCharBounds d r).1
  let d' := applyEdit d { range := some r, newText := ins }
  have hwf : k1 ≤ (resolveEditCharBounds d r).2 ∧ (resolveEditCharBounds d r).2 ≤ d.length :=
    resolveEditCharBounds_wf d r
  have hk1_le : k1 ≤ d.length := Nat.le_trans hwf.1 hwf.2
  have hd'_len : k1 ≤ d'.length := by
    change k1 ≤ (d.take k1 ++ ins ++ d.drop (resolveEditCharBounds d r).2).length
    rw [List.length_append, List.length_append, List.length_take_of_le hk1_le]
    omega
  rcases ha.2.1 with ⟨ks, hks_len, hks_eq⟩
  rcases ha.2.2 with ⟨ke, hke_len, hke_eq⟩
  have hke_le_k1 : ke ≤ k1 := by
    rw [charIdx_le_iff_byteLen_le hke_len hk1_le]
    rw [← hke_eq]
    exact hpre
  have hks_le_ke : ks ≤ ke := by
    rw [charIdx_le_iff_byteLen_le hks_len hke_len]
    rw [← hks_eq, ← hke_eq]
    exact ha.1.1
  have hks_le_k1 : ks ≤ k1 := Nat.le_trans hks_le_ke hke_le_k1
  have htake_ks : d'.take ks = d.take ks := applyEdit_prefix_preserved d r ins hks_le_k1
  have htake_ke : d'.take ke = d.take ke := applyEdit_prefix_preserved d r ins hke_le_k1
  have hcb_s : isCharBoundary d' s.start :=
    ⟨ks, Nat.le_trans hks_le_k1 hd'_len, by rw [htake_ks]; exact hks_eq⟩
  have hcb_e : isCharBoundary d' s.stop :=
    ⟨ke, Nat.le_trans hke_le_k1 hd'_len, by rw [htake_ke]; exact hke_eq⟩
  have haligned' : s.aligned d' :=
    ⟨⟨ha.1.1, isCharBoundary_le_len hcb_e⟩, hcb_s, hcb_e⟩
  have hrng : encodeDiagRange d' s = encodeDiagRange d s := by
    unfold encodeDiagRange
    have hmax : max s.stop s.start = s.stop := Nat.max_eq_left ha.1.1
    rw [hmax]
    have hpos_s : byteToLspPos d' s.start = byteToLspPos d s.start := by
      rw [hks_eq, ← htake_ks, byteToLspPos_at_take d' ks (Nat.le_trans hks_le_k1 hd'_len),
          htake_ks, byteToLspPos_at_take d ks hks_len]
    have hpos_e : byteToLspPos d' s.stop = byteToLspPos d s.stop := by
      rw [hke_eq, ← htake_ke, byteToLspPos_at_take d' ke (Nat.le_trans hke_le_k1 hd'_len),
          htake_ke, byteToLspPos_at_take d ke hke_len]
    rw [hpos_s, hpos_e]
  refine ⟨haligned', hrng, ?_⟩
  intro ki kj hki hkj hki_eq hkj_eq
  have hki_is : ki = ks := charBoundary_index_unique hki hks_len (hki_eq.symm.trans hks_eq)
  have hkj_is : kj = ke := charBoundary_index_unique hkj hke_len (hkj_eq.symm.trans hke_eq)
  rw [hki_is, hkj_is]
  unfold charSlice
  have h1 : (d'.drop ks).take (ke - ks) = (d'.take ke).drop ks := by
    rw [List.drop_take]
  have h2 : (d.drop ks).take (ke - ks) = (d.take ke).drop ks := by
    rw [List.drop_take]
  rw [h1, h2, htake_ke]

/-- Helper: byte length of prefix up to shifted suffix index `i - k2 + k1 + ins.length`
    equals `docByteLen (d.take i) - eb + sb + docByteLen ins`. -/
theorem applyEdit_suffix_byteLen (d : Doc) (r : LspRange) (ins : Doc)
    {i : Nat} (hi : (resolveEditCharBounds d r).2 ≤ i) :
    let k1 := (resolveEditCharBounds d r).1
    let k2 := (resolveEditCharBounds d r).2
    let (sb, eb) := resolveEditByteBounds d r
    let d' := applyEdit d { range := some r, newText := ins }
    docByteLen (d'.take (i - k2 + k1 + ins.length)) =
      docByteLen (d.take i) - eb + sb + docByteLen ins := by
  dsimp only [applyEdit, resolveEditByteBounds]
  have hwf : (resolveEditCharBounds d r).1 ≤ (resolveEditCharBounds d r).2 ∧
             (resolveEditCharBounds d r).2 ≤ d.length := resolveEditCharBounds_wf d r
  have hlen : (d.take (resolveEditCharBounds d r).1 ++ ins).length =
      (resolveEditCharBounds d r).1 + ins.length := by
    rw [List.length_append, List.length_take_of_le (Nat.le_trans hwf.1 hwf.2)]
  have hidx : i - (resolveEditCharBounds d r).2 + (resolveEditCharBounds d r).1 + ins.length =
      (d.take (resolveEditCharBounds d r).1 ++ ins).length + (i - (resolveEditCharBounds d r).2) := by
    omega
  rw [hidx,
      take_append_add (d.take (resolveEditCharBounds d r).1 ++ ins)
        (d.drop (resolveEditCharBounds d r).2) (i - (resolveEditCharBounds d r).2)]
  rw [docByteLen_append, docByteLen_append]
  have hsplit : d.take i =
      d.take (resolveEditCharBounds d r).2 ++
      (d.drop (resolveEditCharBounds d r).2).take (i - (resolveEditCharBounds d r).2) := by
    have h1 := List.take_append_drop (resolveEditCharBounds d r).2 (d.take i)
    rw [List.take_take, Nat.min_eq_left hi, List.drop_take] at h1
    exact h1.symm
  have hbi : docByteLen (d.take i) =
      docByteLen (d.take (resolveEditCharBounds d r).2) +
      docByteLen ((d.drop (resolveEditCharBounds d r).2).take (i - (resolveEditCharBounds d r).2)) := by
    rw [← docByteLen_append, ← hsplit]
  rw [hbi]
  omega

/-- **Shifted Span Stability Theorem**:
    If a char-aligned diagnostic `s` lies after the edit (`eb ≤ s.start`), then its relocated
    span `s' = { start := s.start - eb + sb + insLen, stop := s.stop - eb + sb + insLen }`:
    1. is char-aligned and in-bounds in `d'`;
    2. preserves exact UTF-8 byte width (`s'.stop - s'.start = s.stop - s.start`);
    3. encodes to a well-formed UTF-16 `LspRange` in `d'`;
    4. points to the EXACT SAME underlying Unicode character slice in `d'` as `s` did in `d`. -/
theorem relocateSpan_shifted_sound (d : Doc) (r : LspRange) (ins : Doc)
    {s : ByteSpan} (ha : s.aligned d)
    (hpost : (resolveEditByteBounds d r).2 ≤ s.start) :
    let e : LspTextEdit := { range := some r, newText := ins }
    let d' := applyEdit d e
    let (sb, eb) := resolveEditByteBounds d r
    let s' : ByteSpan :=
      { start := s.start - eb + sb + docByteLen ins
        stop  := s.stop  - eb + sb + docByteLen ins }
    s'.aligned d' ∧
    s'.stop - s'.start = s.stop - s.start ∧
    (encodeDiagRange d' s').wf ∧
    ∀ ki kj, ki ≤ d.length → kj ≤ d.length →
      s.start = docByteLen (d.take ki) → s.stop = docByteLen (d.take kj) →
      charSlice d' (ki - (resolveEditCharBounds d r).2 + (resolveEditCharBounds d r).1 + ins.length)
                   (kj - (resolveEditCharBounds d r).2 + (resolveEditCharBounds d r).1 + ins.length) =
      charSlice d ki kj := by
  dsimp only
  let k1 := (resolveEditCharBounds d r).1
  let k2 := (resolveEditCharBounds d r).2
  let sb := (resolveEditByteBounds d r).1
  let eb := (resolveEditByteBounds d r).2
  let insLen := docByteLen ins
  let d' := applyEdit d { range := some r, newText := ins }
  let s' : ByteSpan := { start := s.start - eb + sb + insLen, stop := s.stop - eb + sb + insLen }
  have hwf : k1 ≤ k2 ∧ k2 ≤ d.length := resolveEditCharBounds_wf d r
  rcases ha.2.1 with ⟨ks, hks_len, hks_eq⟩
  rcases ha.2.2 with ⟨ke, hke_len, hke_eq⟩
  have hk2_le_ks : k2 ≤ ks := by
    rw [charIdx_le_iff_byteLen_le hwf.2 hks_len]
    rw [← hks_eq]
    exact hpost
  have hks_le_ke : ks ≤ ke := by
    rw [charIdx_le_iff_byteLen_le hks_len hke_len]
    rw [← hks_eq, ← hke_eq]
    exact ha.1.1
  have hk2_le_ke : k2 ≤ ke := Nat.le_trans hk2_le_ks hks_le_ke
  have hd'_len : d'.length = k1 + ins.length + (d.length - k2) := by
    change (d.take k1 ++ ins ++ d.drop k2).length = k1 + ins.length + (d.length - k2)
    rw [List.length_append, List.length_append, List.length_drop,
        List.length_take_of_le (Nat.le_trans hwf.1 hwf.2)]
  have hks'_len : ks - k2 + k1 + ins.length ≤ d'.length := by omega
  have hke'_len : ke - k2 + k1 + ins.length ≤ d'.length := by omega
  have hcb_s' : isCharBoundary d' s'.start := by
    refine ⟨ks - k2 + k1 + ins.length, hks'_len, ?_⟩
    have hbyte := applyEdit_suffix_byteLen d r ins hk2_le_ks
    dsimp only at hbyte
    change s.start - eb + sb + insLen = _
    rw [hbyte, ← hks_eq]
  have hcb_e' : isCharBoundary d' s'.stop := by
    refine ⟨ke - k2 + k1 + ins.length, hke'_len, ?_⟩
    have hbyte := applyEdit_suffix_byteLen d r ins hk2_le_ke
    dsimp only at hbyte
    change s.stop - eb + sb + insLen = _
    rw [hbyte, ← hke_eq]
  have hpost' : eb ≤ s.start := hpost
  have hss : s.start ≤ s.stop := ha.1.1
  have hs'_wf : s'.wf := by
    show s.start - eb + sb + insLen ≤ s.stop - eb + sb + insLen
    omega
  have haligned' : s'.aligned d' :=
    ⟨⟨hs'_wf, isCharBoundary_le_len hcb_e'⟩, hcb_s', hcb_e'⟩
  have hwidth : s'.stop - s'.start = s.stop - s.start := by
    show (s.stop - eb + sb + insLen) - (s.start - eb + sb + insLen) = s.stop - s.start
    omega
  refine ⟨haligned', hwidth, encodeDiagRange_wf d' s', ?_⟩
  intro ki kj hki hkj hki_eq hkj_eq
  have hki_is : ki = ks := charBoundary_index_unique hki hks_len (hki_eq.symm.trans hks_eq)
  have hkj_is : kj = ke := charBoundary_index_unique hkj hke_len (hkj_eq.symm.trans hke_eq)
  subst hki_is; subst hkj_is
  exact applyEdit_suffix_slice_preserved d r ins hk2_le_ks

/-- **Fail-Closed Overlap Invalidation Theorem**:
    Any diagnostic span overlapping the edit range `[sb, eb)` (i.e. `s.start < eb ∧ sb < s.stop`)
    is strictly invalidated rather than silently shifted. -/
theorem relocateSpan_overlap_fail_closed {sb eb insLen : Nat} {s : ByteSpan}
    (h1 : s.start < eb) (h2 : sb < s.stop) :
    relocateSpan sb eb insLen s = .invalidated := by
  unfold relocateSpan
  have hn1 : ¬ (s.stop ≤ sb) := by omega
  have hn2 : ¬ (eb ≤ s.start) := by omega
  simp [hn1, hn2]

/-- **Diagnostic Order & Disjointness Preservation Theorem**:
    If two diagnostics `s1, s2` are non-overlapping (`s1.stop ≤ s2.start`) and both survive
    relocation, their relocated spans remain non-overlapping in the same left-to-right order. -/
theorem relocateSpan_preserves_order {sb eb insLen : Nat}
    {s1 s2 s1' s2' : ByteSpan} (hs2 : s2.wf) (hord : s1.stop ≤ s2.start)
    (hr1 : relocateSpan sb eb insLen s1 = .unchanged s1' ∨ relocateSpan sb eb insLen s1 = .shifted s1')
    (hr2 : relocateSpan sb eb insLen s2 = .unchanged s2' ∨ relocateSpan sb eb insLen s2 = .shifted s2') :
    s1'.stop ≤ s2'.start := by
  unfold relocateSpan at hr1 hr2
  by_cases h1a : s1.stop ≤ sb
  · simp only [h1a, ↓reduceIte] at hr1
    have hs1 : s1 = s1' := by
      rcases hr1 with h | h
      · injection h
      · cases h
    subst hs1
    by_cases h2a : s2.stop ≤ sb
    · simp only [h2a, ↓reduceIte] at hr2
      have hs2 : s2 = s2' := by
        rcases hr2 with h | h
        · injection h
        · cases h
      subst hs2
      exact hord
    · simp only [h2a, ↓reduceIte] at hr2
      by_cases h2b : eb ≤ s2.start
      · simp only [h2b, ↓reduceIte] at hr2
        have hs2 : { start := s2.start - eb + sb + insLen, stop := s2.stop - eb + sb + insLen } = s2' := by
          rcases hr2 with h | h
          · cases h
          · injection h
        rw [← hs2]; simp; omega
      · simp only [h2b, ↓reduceIte] at hr2
        rcases hr2 with h | h <;> cases h
  · simp only [h1a, ↓reduceIte] at hr1
    by_cases h1b : eb ≤ s1.start
    · simp only [h1b, ↓reduceIte] at hr1
      have hs1 : { start := s1.start - eb + sb + insLen, stop := s1.stop - eb + sb + insLen } = s1' := by
        rcases hr1 with h | h
        · cases h
        · injection h
      rw [← hs1]
      by_cases h2a : s2.stop ≤ sb
      · simp only [h2a, ↓reduceIte] at hr2
        have hs2wf : s2.start ≤ s2.stop := hs2
        omega
      · simp only [h2a, ↓reduceIte] at hr2
        by_cases h2b : eb ≤ s2.start
        · simp only [h2b, ↓reduceIte] at hr2
          have hs2 : { start := s2.start - eb + sb + insLen, stop := s2.stop - eb + sb + insLen } = s2' := by
            rcases hr2 with h | h
            · cases h
            · injection h
          rw [← hs2]; simp; omega
        · simp only [h2b, ↓reduceIte] at hr2
          rcases hr2 with h | h <;> cases h
    · simp only [h1b, ↓reduceIte] at hr1
      rcases hr1 with h | h <;> cases h

/-- **Zero-Edit Identity**: A no-op edit (`sb = eb ∧ insLen = 0`) leaves every span
    with `s.wf` untouched (same exact `ByteSpan`), or invalidates strictly interior spans. -/
theorem relocateSpan_noop_identity (pos : Nat) {s : ByteSpan} (hwf : s.wf) :
    (relocateSpan pos pos 0 s = .unchanged s) ∨
    (relocateSpan pos pos 0 s = .shifted s) ∨
    (s.start < pos ∧ pos < s.stop ∧ relocateSpan pos pos 0 s = .invalidated) := by
  unfold relocateSpan
  by_cases h1 : s.stop ≤ pos
  · left; simp [h1]
  · by_cases h2 : pos ≤ s.start
    · right; left
      simp only [h1, h2, ↓reduceIte]
      have hss : s.start - pos + pos + 0 = s.start := by omega
      have hse : s.stop - pos + pos + 0 = s.stop := by omega
      cases s
      simp only at hss hse
      simp [hss, hse]
    · right; right
      refine ⟨by omega, by omega, ?_⟩
      simp [h1, h2]

/-! ============================================================================
    PART 5 — Small-Step Incremental LSP Document Session State Machine &
             Master Soundness Theorem
    ============================================================================ -/

/-- Incremental LSP document synchronization state. -/
structure LspDocState where
  version : Nat
  doc     : Doc
  diags   : List ByteSpan
  dirty   : Bool
  deriving Repr, DecidableEq

/-- Well-formedness invariant of an LSP document state:
    1. The document contains only valid Unicode scalars (`DocWf`);
    2. Every active diagnostic span is well-formed, in-bounds, and UTF-8 char-boundary aligned. -/
def LspDocState.wf (st : LspDocState) : Prop :=
  DocWf st.doc ∧ ∀ s ∈ st.diags, s.aligned st.doc

/-- Relocate a list of diagnostic spans across an edit, dropping invalidated spans
    for subsequent incremental re-parse. -/
def relocateDiags (sb eb insLen : Nat) : List ByteSpan → List ByteSpan
  | [] => []
  | s :: rest =>
    match relocateSpan sb eb insLen s with
    | .unchanged s' => s' :: relocateDiags sb eb insLen rest
    | .shifted s'   => s' :: relocateDiags sb eb insLen rest
    | .invalidated  => relocateDiags sb eb insLen rest

/-- Single small-step transition for `textDocument/didChange`. -/
def stepDidChange (st : LspDocState) (e : LspTextEdit) : LspDocState :=
  let d' := applyEdit st.doc e
  let diags' :=
    match e.range with
    | none => []
    | some r =>
      let (sb, eb) := resolveEditByteBounds st.doc r
      relocateDiags sb eb (docByteLen e.newText) st.diags
  { version := st.version + 1
    doc     := d'
    diags   := diags'
    dirty   := true }

/-- Multi-step transition for a batch of `contentChanges` edits. -/
def stepDidChangeBatch (st : LspDocState) (edits : List LspTextEdit) : LspDocState :=
  edits.foldl stepDidChange st

theorem relocateDiags_preserves_aligned (d : Doc) (r : LspRange) (ins : Doc) (ds : List ByteSpan)
    (hall : ∀ s ∈ ds, s.aligned d) :
    let (sb, eb) := resolveEditByteBounds d r
    let d' := applyEdit d { range := some r, newText := ins }
    ∀ s' ∈ relocateDiags sb eb (docByteLen ins) ds, s'.aligned d' := by
  induction ds with
  | nil =>
    intro s' hs'; cases hs'
  | cons s rest ih =>
    have hs : s.aligned d := hall s (by simp)
    have hrest : ∀ x ∈ rest, x.aligned d := fun x hx => hall x (by simp [hx])
    have ih' := ih hrest
    dsimp only at ih' ⊢
    unfold relocateDiags
    unfold relocateSpan
    by_cases h1 : s.stop ≤ (resolveEditByteBounds d r).1
    · simp only [h1, ↓reduceIte]
      intro s' hs'
      rcases List.mem_cons.mp hs' with rfl | hmem
      · exact (relocateSpan_unchanged_sound d r ins hs h1).1
      · exact ih' s' hmem
    · by_cases h2 : (resolveEditByteBounds d r).2 ≤ s.start
      · simp only [h1, h2, ↓reduceIte]
        intro s' hs'
        rcases List.mem_cons.mp hs' with rfl | hmem
        · exact (relocateSpan_shifted_sound d r ins hs h2).1
        · exact ih' s' hmem
      · simp only [h1, h2, ↓reduceIte]
        exact ih'

/-- **Small-Step Preservation Theorem**: `stepDidChange` preserves `LspDocState.wf`
    and monotonically increments document version. -/
theorem stepDidChange_preserves_wf {st : LspDocState} {e : LspTextEdit}
    (hst : st.wf) (he : DocWf e.newText) :
    (stepDidChange st e).wf ∧ (stepDidChange st e).version = st.version + 1 := by
  refine ⟨⟨applyEdit_preserves_docWf hst.1 he, ?_⟩, rfl⟩
  unfold stepDidChange
  dsimp only
  cases hr : e.range with
  | none =>
    intro s hs; cases hs
  | some r =>
    have hrel := relocateDiags_preserves_aligned st.doc r e.newText st.diags hst.2
    dsimp only at hrel
    intro s' hs'
    have heq : applyEdit st.doc e = applyEdit st.doc { range := some r, newText := e.newText } := by
      unfold applyEdit; rw [hr]
    rw [heq]
    exact hrel s' hs'

/-- **Multi-Step Batch Preservation Theorem**: An arbitrary sequence of `contentChanges`
    edits preserves `LspDocState.wf` and advances version by `edits.length`. -/
theorem stepDidChangeBatch_preserves_wf {st : LspDocState} {edits : List LspTextEdit}
    (hst : st.wf) (hedits : ∀ e ∈ edits, DocWf e.newText) :
    (stepDidChangeBatch st edits).wf ∧
    (stepDidChangeBatch st edits).version = st.version + edits.length := by
  induction edits generalizing st with
  | nil => exact ⟨hst, by simp [stepDidChangeBatch]⟩
  | cons e es ih =>
    have hfold : stepDidChangeBatch st (e :: es) = stepDidChangeBatch (stepDidChange st e) es := rfl
    rw [hfold, List.length_cons]
    have hstep := stepDidChange_preserves_wf hst (hedits e (by simp))
    have hes : ∀ e' ∈ es, DocWf e'.newText := fun e' h => hedits e' (by simp [h])
    have hrec := ih hstep.1 hes
    refine ⟨hrec.1, ?_⟩
    rw [hrec.2, hstep.2]
    omega

/-- **MASTER SOUNDNESS THEOREM (`lsp_incremental_edit_span_sync_sound`)**:
    Unified zero-trust guarantee for `zedc` LSP incremental text-edit UTF-16/UTF-8
    offset mapping and diagnostic span stability:
    1. Every UTF-16 `LspPos` maps via `lspPosToByte` to a valid UTF-8 character boundary;
    2. `byteToLspPos` and `lspPosToByte` form exact order-preserving bijections on character
       boundaries;
    3. Every incremental edit conserves UTF-8 byte length exactly;
    4. Diagnostic encoding produces well-formed UTF-16 ranges that round-trip identically;
    5. Arbitrary `didChange` edit batches preserve `LspDocState.wf` and advance document
       version by `edits.length`. -/
theorem lsp_incremental_edit_span_sync_sound
    (st : LspDocState) (edits : List LspTextEdit)
    (hst : st.wf) (hedits : ∀ e ∈ edits, DocWf e.newText) :
    -- (1) Boundary safety & bijection on the initial document
    (∀ p : LspPos, isCharBoundary st.doc (lspPosToByte st.doc p)) ∧
    (∀ b : Nat, isCharBoundary st.doc b → lspPosToByte st.doc (byteToLspPos st.doc b) = b) ∧
    (∀ b1 b2 : Nat, b1 ≤ b2 → LspPos.le (byteToLspPos st.doc b1) (byteToLspPos st.doc b2)) ∧
    -- (2) Exact byte-length conservation for any incremental range edit
    (∀ r : LspRange, ∀ ins : Doc,
      let (sb, eb) := resolveEditByteBounds st.doc r
      docByteLen (applyEdit st.doc { range := some r, newText := ins }) + (eb - sb) =
        docByteLen st.doc + docByteLen ins) ∧
    -- (3) Diagnostic encoding well-formedness & round-trip on all active diagnostics
    (∀ s ∈ st.diags, (encodeDiagRange st.doc s).wf ∧
      lspPosToByte st.doc (encodeDiagRange st.doc s).start = s.start ∧
      lspPosToByte st.doc (encodeDiagRange st.doc s).stop = s.stop) ∧
    -- (4) Multi-step session state preservation across the entire `didChange` batch
    (stepDidChangeBatch st edits).wf ∧
    (stepDidChangeBatch st edits).version = st.version + edits.length := by
  have hbatch := stepDidChangeBatch_preserves_wf hst hedits
  refine ⟨fun p => lspPosToByte_always_charBoundary st.doc p,
    fun b hb => lspPosToByte_byteToLspPos_inv hb,
    fun b1 b2 hle => byteToLspPos_mono st.doc hle,
    fun r ins => applyEdit_byteLen_conservation st.doc r ins,
    ?_, hbatch.1, hbatch.2⟩
  intro s hs
  have ha := hst.2 s hs
  have hrt := encodeDiagRange_roundtrip ha
  exact ⟨encodeDiagRange_wf st.doc s, hrt.1, hrt.2⟩

/-! ============================================================================
    PART 6 — Concrete Negative-Control Counterexample / Refutation Theorems
    ============================================================================ -/

/-- Supplementary-plane emoji scalar U+1F600 (😀): 4 UTF-8 bytes, 2 UTF-16 code units. -/
def CP_EMOJI : Nat := 0x1F600

/-- ASCII `'a'` (U+0061): 1 UTF-8 byte, 1 UTF-16 code unit. -/
def CP_A : Nat := 0x61

/-- **Negative Control 1**: Treating UTF-16 code-unit width as equal to UTF-8 byte width
    is FALSE on supplementary-plane Unicode scalars (e.g., emoji U+1F600). -/
theorem neg_ctrl_naive_utf16_eq_utf8_refuted :
    ¬ (∀ cp : Nat, isValidScalar cp → utf16Width cp = utf8Width cp) := by
  intro h
  have hvalid : isValidScalar CP_EMOJI := by
    unfold isValidScalar CP_EMOJI UNICODE_MAX SURROGATE_MIN SURROGATE_MAX
    omega
  have heq := h CP_EMOJI hvalid
  have hsup := supplementary_widths (cp := CP_EMOJI) (by unfold CP_EMOJI UTF16_BMP_MAX; omega)
  omega

/-- **Negative Control 2**: Treating a mid-surrogate UTF-16 column `(0, 1)` on `[U+1F600]`
    as raw UTF-8 byte offset `1` lands INSIDE a 4-byte UTF-8 sequence (NOT a char boundary),
    whereas `lspPosToByte` safely snaps to a valid character boundary (`0`). -/
theorem neg_ctrl_mid_surrogate_raw_byte_violates_charBoundary :
    ¬ isCharBoundary [CP_EMOJI] 1 ∧
    isCharBoundary [CP_EMOJI] (lspPosToByte [CP_EMOJI] { line := 0, character := 1 }) := by
  constructor
  · rintro ⟨k, hk, heq⟩
    simp only [List.length_singleton] at hk
    cases k with
    | zero =>
      simp [docByteLen] at heq
    | succ k' =>
      have hk0 : k' = 0 := by omega
      subst hk0
      simp [docByteLen, utf8Width, CP_EMOJI, UTF8_1BYTE_MAX, UTF8_2BYTE_MAX, UTF16_BMP_MAX] at heq
  · exact lspPosToByte_always_charBoundary [CP_EMOJI] { line := 0, character := 1 }

/-- **Negative Control 3**: Naive diagnostic relocation that shifts an overlapping diagnostic
    without fail-closed invalidation violates content-slice stability.
    Consider doc `['a', 'a', 'a']` with diagnostic `[0, 3)` (`"aaa"`) and an edit replacing
    `[1, 2)` with `[U+1F600]` (`"😀"`): the edited doc differs from the original doc,
    and `relocateSpan` strictly returns `.invalidated`. -/
theorem neg_ctrl_naive_shift_overlapping_corrupts_slice :
    let d : Doc := [CP_A, CP_A, CP_A]
    let r : LspRange := { start := { line := 0, character := 1 }, stop := { line := 0, character := 2 } }
    let d' : Doc := applyEdit d { range := some r, newText := [CP_EMOJI] }
    d' ≠ d ∧
    relocateSpan 1 2 4 { start := 0, stop := 3 } = .invalidated := by
  decide

/-- **Negative Control 4**: Without the `max(eb_raw, sb)` clamp on a reversed edit range
    (`r.stop < r.start`), `lspPosToByte d r.stop < lspPosToByte d r.start` violates `sb ≤ eb`,
    whereas `resolveEditByteBounds` enforces `sb ≤ eb` unconditionally. -/
theorem neg_ctrl_unclamped_reversed_range_breaks_order :
    let d : Doc := [CP_A, CP_A, CP_A]
    let rRev : LspRange := { start := { line := 0, character := 2 }, stop := { line := 0, character := 1 } }
    ¬ (lspPosToByte d rRev.start ≤ lspPosToByte d rRev.stop) ∧
    (resolveEditByteBounds d rRev).1 ≤ (resolveEditByteBounds d rRev).2 := by
  decide

/-! ============================================================================
    PART 7 — Kernel-Checked Executable Positive Witnesses (`rfl` / `decide`)
    ============================================================================ -/

/-- Multi-line mixed ASCII + BMP (U+00E9 `é`, U+4E2D `中`) + emoji (U+1F600 `😀`) document:
    Line 0: `😀` (4B, 2 u16) + `é` (2B, 1 u16) + `\n` (1B)  -> byte 7
    Line 1: `中` (3B, 1 u16) + `a` (1B, 1 u16)              -> byte 11 -/
def sampleDoc : Doc := [CP_EMOJI, 0x00E9, CP_LF, 0x4E2D, CP_A]

theorem witness_sampleDoc_byteLen : docByteLen sampleDoc = 11 := rfl

theorem witness_byteToLspPos_after_emoji :
    byteToLspPos sampleDoc 4 = { line := 0, character := 2 } := rfl

theorem witness_byteToLspPos_after_accent :
    byteToLspPos sampleDoc 6 = { line := 0, character := 3 } := rfl

theorem witness_byteToLspPos_line1_start :
    byteToLspPos sampleDoc 7 = { line := 1, character := 0 } := rfl

theorem witness_byteToLspPos_line1_after_cjk :
    byteToLspPos sampleDoc 10 = { line := 1, character := 1 } := rfl

theorem witness_lspPosToByte_roundtrip_line1_cjk :
    lspPosToByte sampleDoc { line := 1, character := 1 } = 10 := rfl

theorem witness_relocateSpan_shifted_after_emoji_insert :
    let editRange : LspRange :=
      { start := { line := 0, character := 2 }, stop := { line := 0, character := 3 } }
    let (sb, eb) := resolveEditByteBounds sampleDoc editRange
    -- Replacing 2-byte `é` at [4, 6) with 4-byte `😀` shifts diagnostic [10, 11) (`a`) to [12, 13).
    relocateSpan sb eb (docByteLen [CP_EMOJI]) { start := 10, stop := 11 } =
      .shifted { start := 12, stop := 13 } := rfl

end ZedVerify.LspIncrementalEditSpanSyncSound

/-! ============================================================================
    PART 8 — Zero-Trust Kernel Axiom Audit (`#guard_msgs` + `#print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.LspIncrementalEditSpanSyncSound.lsp_incremental_edit_span_sync_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LspIncrementalEditSpanSyncSound.lsp_incremental_edit_span_sync_sound

/-- info: 'ZedVerify.LspIncrementalEditSpanSyncSound.lspPosToByte_byteToLspPos_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LspIncrementalEditSpanSyncSound.lspPosToByte_byteToLspPos_inv

/-- info: 'ZedVerify.LspIncrementalEditSpanSyncSound.relocateSpan_unchanged_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LspIncrementalEditSpanSyncSound.relocateSpan_unchanged_sound

/-- info: 'ZedVerify.LspIncrementalEditSpanSyncSound.relocateSpan_shifted_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LspIncrementalEditSpanSyncSound.relocateSpan_shifted_sound

/-- info: 'ZedVerify.LspIncrementalEditSpanSyncSound.neg_ctrl_naive_utf16_eq_utf8_refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LspIncrementalEditSpanSyncSound.neg_ctrl_naive_utf16_eq_utf8_refuted

/-- info: 'ZedVerify.LspIncrementalEditSpanSyncSound.neg_ctrl_mid_surrogate_raw_byte_violates_charBoundary' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LspIncrementalEditSpanSyncSound.neg_ctrl_mid_surrogate_raw_byte_violates_charBoundary

/-- info: 'ZedVerify.LspIncrementalEditSpanSyncSound.neg_ctrl_naive_shift_overlapping_corrupts_slice' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.LspIncrementalEditSpanSyncSound.neg_ctrl_naive_shift_overlapping_corrupts_slice

/-- info: 'ZedVerify.LspIncrementalEditSpanSyncSound.neg_ctrl_unclamped_reversed_range_breaks_order' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.LspIncrementalEditSpanSyncSound.neg_ctrl_unclamped_reversed_range_breaks_order
