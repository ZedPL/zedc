/-!
# UTF-8 Byte-Stream DFA Validation & Bijection Soundness (RFC 3629)

Standalone zero-trust Lean 4.36 formalization proving that the 9-state RFC 3629
UTF-8 byte-stream DFA (`dfaStep` / `dfaRun` / `dfaAccepts`) establishes an exact
bijection between valid Unicode scalar value sequences (`U+0000..U+D7FF` and
`U+E000..U+10FFFF`) and DFA-accepted byte streams, strictly rejecting:
  - 2-byte overlong encodings (`0xC0..0xC1`),
  - 3-byte overlong encodings (`0xE0 0x80..0x9F`),
  - 4-byte overlong encodings (`0xF0 0x80..0x8F`),
  - UTF-16 surrogates (`U+D800..U+DFFF`, i.e., `0xED 0xA0..0xBF`),
  - Code points beyond `U+10FFFF` (`0xF4 0x90..0xBF` and `0xF5..0xFF`),
  - Orphan continuation bytes (`0x80..0xBF` at code-point boundary),
  - Truncated multi-byte sequences, and
  - Non-byte values (`≥ 256`).

Zero external imports (Lean 4 core `Init` only), zero `sorry`, zero `admit`,
zero `unsafe`, zero `implemented_by`, zero `native_decide`.
-/

namespace ZedVerify.Utf8DfaValidationBijectionSound

-- ============================================================================
-- Section 1: Unicode Scalar Values and Byte Classification (RFC 3629)
-- ============================================================================

/-- A natural number represents an 8-bit byte. -/
def IsByte (b : Nat) : Prop := b < 256

/-- A Unicode scalar value per Unicode Standard & RFC 3629:
    `0x0000 ≤ cp ≤ 0x10FFFF` and not a UTF-16 surrogate (`0xD800..0xDFFF`). -/
def IsUnicodeScalar (cp : Nat) : Prop :=
  cp ≤ 0x10FFFF ∧ ¬(0xD800 ≤ cp ∧ cp ≤ 0xDFFF)

/-- Boolean decision procedure for `IsUnicodeScalar`. -/
def isUnicodeScalarBool (cp : Nat) : Bool :=
  decide (cp ≤ 0x10FFFF) && !(decide (0xD800 ≤ cp) && decide (cp ≤ 0xDFFF))

theorem isUnicodeScalarBool_eq_true_iff (cp : Nat) :
    isUnicodeScalarBool cp = true ↔ IsUnicodeScalar cp := by
  unfold isUnicodeScalarBool IsUnicodeScalar
  by_cases h1 : cp ≤ 0x10FFFF <;> by_cases h2 : 0xD800 ≤ cp <;> by_cases h3 : cp ≤ 0xDFFF <;>
    simp [h1, h2, h3]

/-- Predicate holding when every element of a list is a valid Unicode scalar value. -/
def AllUnicodeScalars (cps : List Nat) : Prop :=
  ∀ cp ∈ cps, IsUnicodeScalar cp

theorem allUnicodeScalars_nil : AllUnicodeScalars [] := by
  intro _ h; cases h

theorem allUnicodeScalars_cons {cp : Nat} {cps : List Nat} :
    AllUnicodeScalars (cp :: cps) ↔ IsUnicodeScalar cp ∧ AllUnicodeScalars cps := by
  unfold AllUnicodeScalars
  constructor
  · intro h
    exact ⟨h cp (List.Mem.head _), fun x hx => h x (List.Mem.tail _ hx)⟩
  · rintro ⟨h1, h2⟩ x hx
    cases hx with
    | head => exact h1
    | tail _ hmem => exact h2 x hmem

theorem allUnicodeScalars_append {xs ys : List Nat} :
    AllUnicodeScalars (xs ++ ys) ↔ AllUnicodeScalars xs ∧ AllUnicodeScalars ys := by
  unfold AllUnicodeScalars
  constructor
  · intro h
    exact ⟨fun x hx => h x (List.mem_append_left ys hx),
           fun y hy => h y (List.mem_append_right xs hy)⟩
  · rintro ⟨hx, hy⟩ z hz
    rcases List.mem_append.mp hz with h1 | h2
    · exact hx z h1
    · exact hy z h2

-- ============================================================================
-- Section 2: Concrete 9-State RFC 3629 UTF-8 Byte-Stream DFA
-- ============================================================================

/-- 9-state deterministic finite automaton for RFC 3629 UTF-8 validation.
    Special lead-byte states (`expect2E0`, `expect2ED`, `expect3F0`, `expect3F4`)
    restrict the second byte's range to statically rule out overlong encodings,
    UTF-16 surrogates (`U+D800..U+DFFF`), and code points above `U+10FFFF`. -/
inductive DfaState where
  | accept     -- Ground/accepting state (at code-point boundary)
  | expect1    -- Expect 1 continuation byte in 0x80..0xBF
  | expect2    -- Expect 2 continuation bytes, next in 0x80..0xBF
  | expect2E0  -- After 0xE0: next must be 0xA0..0xBF (rejects 3-byte overlongs)
  | expect2ED  -- After 0xED: next must be 0x80..0x9F (rejects UTF-16 surrogates)
  | expect3    -- After 0xF1..0xF3: next must be 0x80..0xBF
  | expect3F0  -- After 0xF0: next must be 0x90..0xBF (rejects 4-byte overlongs)
  | expect3F4  -- After 0xF4: next must be 0x80..0x8F (rejects > U+10FFFF)
  | reject     -- Absorbing fail-closed error state
  deriving DecidableEq, Repr

/-- Single-byte DFA transition function. -/
def dfaStep (st : DfaState) (b : Nat) : DfaState :=
  match st with
  | .accept =>
      if b ≤ 0x7F then .accept
      else if 0xC2 ≤ b && b ≤ 0xDF then .expect1
      else if b == 0xE0 then .expect2E0
      else if (0xE1 ≤ b && b ≤ 0xEC) || (0xEE ≤ b && b ≤ 0xEF) then .expect2
      else if b == 0xED then .expect2ED
      else if b == 0xF0 then .expect3F0
      else if 0xF1 ≤ b && b ≤ 0xF3 then .expect3
      else if b == 0xF4 then .expect3F4
      else .reject
  | .expect1 =>
      if 0x80 ≤ b && b ≤ 0xBF then .accept else .reject
  | .expect2 =>
      if 0x80 ≤ b && b ≤ 0xBF then .expect1 else .reject
  | .expect2E0 =>
      if 0xA0 ≤ b && b ≤ 0xBF then .expect1 else .reject
  | .expect2ED =>
      if 0x80 ≤ b && b ≤ 0x9F then .expect1 else .reject
  | .expect3 =>
      if 0x80 ≤ b && b ≤ 0xBF then .expect2 else .reject
  | .expect3F0 =>
      if 0x90 ≤ b && b ≤ 0xBF then .expect2 else .reject
  | .expect3F4 =>
      if 0x80 ≤ b && b ≤ 0x8F then .expect2 else .reject
  | .reject => .reject

/-- Run the UTF-8 DFA over a list of bytes starting from state `st`. -/
def dfaRun (st : DfaState) (bs : List Nat) : DfaState :=
  bs.foldl dfaStep st

/-- A byte stream is accepted iff starting from `.accept` ends in `.accept`. -/
def dfaAccepts (bs : List Nat) : Bool :=
  dfaRun .accept bs == .accept

theorem dfaRun_nil (st : DfaState) : dfaRun st [] = st := rfl

theorem dfaRun_cons (st : DfaState) (b : Nat) (bs : List Nat) :
    dfaRun st (b :: bs) = dfaRun (dfaStep st b) bs := rfl

theorem dfaRun_append (st : DfaState) (xs ys : List Nat) :
    dfaRun st (xs ++ ys) = dfaRun (dfaRun st xs) ys := by
  unfold dfaRun
  exact List.foldl_append

/-- The `.reject` state is strictly absorbing (fail-closed). -/
theorem dfaRun_reject (bs : List Nat) : dfaRun .reject bs = .reject := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp [dfaRun_cons, dfaStep, ih]

theorem dfaAccepts_iff (bs : List Nat) :
    dfaAccepts bs = true ↔ dfaRun .accept bs = .accept := by
  unfold dfaAccepts
  simp

theorem dfaAccepts_nil : dfaAccepts [] = true := rfl

theorem dfaAccepts_append {xs ys : List Nat}
    (hx : dfaAccepts xs = true) (hy : dfaAccepts ys = true) :
    dfaAccepts (xs ++ ys) = true := by
  rw [dfaAccepts_iff] at hx hy ⊢
  rw [dfaRun_append, hx, hy]

/-- Running the DFA across arbitrary chunk boundaries is identical to contiguous execution. -/
theorem dfaRun_flatten (st : DfaState) (chunks : List (List Nat)) :
    dfaRun st chunks.flatten = chunks.foldl dfaRun st := by
  induction chunks generalizing st with
  | nil => rfl
  | cons c rest ih =>
    simp [List.flatten, dfaRun_append, ih]

theorem dfaAccepts_chunks_invariant (chunks : List (List Nat)) :
    (chunks.foldl dfaRun .accept == .accept) = dfaAccepts chunks.flatten := by
  unfold dfaAccepts
  rw [dfaRun_flatten]

/-- Every non-rejecting DFA transition consumes a valid 8-bit byte (`b < 256`). -/
theorem dfaStep_ne_reject_isByte {st : DfaState} {b : Nat}
    (h : dfaStep st b ≠ .reject) : IsByte b := by
  unfold IsByte
  cases st <;> dsimp only [dfaStep] at h
  · -- accept
    split at h; · omega
    split at h; · simp only [Bool.and_eq_true, decide_eq_true_eq] at *; omega
    split at h; · simp only [beq_iff_eq] at *; omega
    split at h; · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *; omega
    split at h; · simp only [beq_iff_eq] at *; omega
    split at h; · simp only [beq_iff_eq] at *; omega
    split at h; · simp only [Bool.and_eq_true, decide_eq_true_eq] at *; omega
    split at h; · simp only [beq_iff_eq] at *; omega
    exact absurd rfl h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at *; omega
    · exact absurd rfl h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at *; omega
    · exact absurd rfl h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at *; omega
    · exact absurd rfl h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at *; omega
    · exact absurd rfl h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at *; omega
    · exact absurd rfl h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at *; omega
    · exact absurd rfl h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at *; omega
    · exact absurd rfl h
  · exact absurd rfl h

/-- Every byte in a DFA-accepted stream is a valid 8-bit byte (`< 256`). -/
theorem dfaRun_ne_reject_all_bytes (st : DfaState) (bs : List Nat)
    (h : dfaRun st bs ≠ .reject) : ∀ b ∈ bs, IsByte b := by
  induction bs generalizing st with
  | nil => intro _ hm; cases hm
  | cons b rest ih =>
    rw [dfaRun_cons] at h
    have hstep : dfaStep st b ≠ .reject := by
      intro hrej
      rw [hrej, dfaRun_reject] at h
      exact h rfl
    intro x hx
    cases hx with
    | head => exact dfaStep_ne_reject_isByte hstep
    | tail _ hmem => exact ih (dfaStep st b) h x hmem

theorem dfaAccepts_all_bytes {bs : List Nat} (h : dfaAccepts bs = true) :
    ∀ b ∈ bs, IsByte b := by
  rw [dfaAccepts_iff] at h
  apply dfaRun_ne_reject_all_bytes .accept bs
  rw [h]
  intro hcontra; cases hcontra

-- ============================================================================
-- Section 3: Canonical UTF-8 Encoder
-- ============================================================================

/-- Canonical RFC 3629 UTF-8 encoding of a single code point. -/
def encodeScalar (cp : Nat) : List Nat :=
  if cp ≤ 0x7F then
    [cp]
  else if cp ≤ 0x7FF then
    [0xC0 + cp / 64, 0x80 + cp % 64]
  else if cp ≤ 0xFFFF then
    [0xE0 + cp / 4096, 0x80 + (cp / 64) % 64, 0x80 + cp % 64]
  else
    [0xF0 + cp / 262144, 0x80 + (cp / 4096) % 64, 0x80 + (cp / 64) % 64, 0x80 + cp % 64]

/-- Canonical RFC 3629 UTF-8 encoding of a list of Unicode scalar values. -/
def encodeUtf8 : List Nat → List Nat
  | [] => []
  | cp :: rest => encodeScalar cp ++ encodeUtf8 rest

theorem encodeUtf8_nil : encodeUtf8 [] = [] := rfl

theorem encodeUtf8_cons (cp : Nat) (rest : List Nat) :
    encodeUtf8 (cp :: rest) = encodeScalar cp ++ encodeUtf8 rest := rfl

theorem encodeUtf8_append (xs ys : List Nat) :
    encodeUtf8 (xs ++ ys) = encodeUtf8 xs ++ encodeUtf8 ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp [encodeUtf8_cons, ih, List.append_assoc]

/-- Exact byte length of `encodeScalar` across the 4 UTF-8 bands. -/
theorem encodeScalar_length_1 {cp : Nat} (h : cp ≤ 0x7F) :
    (encodeScalar cp).length = 1 := by
  unfold encodeScalar; simp [h]

theorem encodeScalar_length_2 {cp : Nat} (h1 : 0x80 ≤ cp) (h2 : cp ≤ 0x7FF) :
    (encodeScalar cp).length = 2 := by
  unfold encodeScalar
  have hn1 : ¬(cp ≤ 0x7F) := by omega
  simp [hn1, h2]

theorem encodeScalar_length_3 {cp : Nat} (h1 : 0x800 ≤ cp) (h2 : cp ≤ 0xFFFF) :
    (encodeScalar cp).length = 3 := by
  unfold encodeScalar
  have hn1 : ¬(cp ≤ 0x7F) := by omega
  have hn2 : ¬(cp ≤ 0x7FF) := by omega
  simp [hn1, hn2, h2]

theorem encodeScalar_length_4 {cp : Nat} (h1 : 0x10000 ≤ cp) :
    (encodeScalar cp).length = 4 := by
  unfold encodeScalar
  have hn1 : ¬(cp ≤ 0x7F) := by omega
  have hn2 : ¬(cp ≤ 0x7FF) := by omega
  have hn3 : ¬(cp ≤ 0xFFFF) := by omega
  simp [hn1, hn2, hn3]

/-- Helper transition lemmas for `dfaStep` on valid byte bands. -/
theorem dfaStep_accept_lead2 {b : Nat} (hlo : 0xC2 ≤ b) (hhi : b ≤ 0xDF) :
    dfaStep .accept b = .expect1 := by
  unfold dfaStep
  have hn1 : ¬(b ≤ 0x7F) := by omega
  simp [hn1, hlo, hhi]

theorem dfaStep_accept_lead3_normal {b : Nat}
    (h : (0xE1 ≤ b ∧ b ≤ 0xEC) ∨ (0xEE ≤ b ∧ b ≤ 0xEF)) :
    dfaStep .accept b = .expect2 := by
  unfold dfaStep
  rcases h with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · have hn1 : ¬(b ≤ 0x7F) := by omega
    have hn2 : ¬(b ≤ 0xDF) := by omega
    have hn3 : ¬(b = 0xE0) := by omega
    simp [hn1, hn2, hn3, hlo, hhi]
  · have hn1 : ¬(b ≤ 0x7F) := by omega
    have hn2 : ¬(b ≤ 0xDF) := by omega
    have hn3 : ¬(b = 0xE0) := by omega
    simp [hn1, hn2, hn3, hlo, hhi]

theorem dfaStep_accept_lead4_normal {b : Nat} (hlo : 0xF1 ≤ b) (hhi : b ≤ 0xF3) :
    dfaStep .accept b = .expect3 := by
  unfold dfaStep
  have hn1 : ¬(b ≤ 0x7F) := by omega
  have hn2 : ¬(b ≤ 0xDF) := by omega
  have hn3 : ¬(b = 0xE0) := by omega
  have hn4 : ¬(b ≤ 0xEC) := by omega
  have hn5 : ¬(b ≤ 0xEF) := by omega
  have hn6 : ¬(b = 0xED) := by omega
  have hn7 : ¬(b = 0xF0) := by omega
  simp [hn1, hn2, hn3, hn4, hn5, hn6, hn7, hlo, hhi]

theorem dfaStep_expect1_cont {b : Nat} (hlo : 0x80 ≤ b) (hhi : b ≤ 0xBF) :
    dfaStep .expect1 b = .accept := by
  unfold dfaStep; simp [hlo, hhi]

theorem dfaStep_expect2_cont {b : Nat} (hlo : 0x80 ≤ b) (hhi : b ≤ 0xBF) :
    dfaStep .expect2 b = .expect1 := by
  unfold dfaStep; simp [hlo, hhi]

theorem dfaStep_expect3_cont {b : Nat} (hlo : 0x80 ≤ b) (hhi : b ≤ 0xBF) :
    dfaStep .expect3 b = .expect2 := by
  unfold dfaStep; simp [hlo, hhi]

/-- Every valid Unicode scalar value encodes to a DFA-accepted byte sequence. -/
theorem encodeScalar_dfaAccepts {cp : Nat} (hValid : IsUnicodeScalar cp) :
    dfaAccepts (encodeScalar cp) = true := by
  rcases hValid with ⟨hMax, hNoSurr⟩
  rw [dfaAccepts_iff]
  unfold encodeScalar
  by_cases h1 : cp ≤ 0x7F
  · simp [h1, dfaRun, dfaStep]
  · by_cases h2 : cp ≤ 0x7FF
    · simp only [h1, ↓reduceIte, h2, dfaRun, List.foldl]
      rw [dfaStep_accept_lead2 (by omega) (by omega),
          dfaStep_expect1_cont (by omega) (by omega)]
    · by_cases h3 : cp ≤ 0xFFFF
      · simp only [h1, ↓reduceIte, h2, h3, dfaRun, List.foldl]
        by_cases hE0 : cp ≤ 0xFFF
        · have hb0 : 0xE0 + cp / 4096 = 0xE0 := by omega
          have hb1_a0 : 0xA0 ≤ 0x80 + cp / 64 % 64 := by omega
          have hb1_hi : 0x80 + cp / 64 % 64 ≤ 0xBF := by omega
          rw [hb0]
          change dfaStep (dfaStep .expect2E0 (0x80 + cp / 64 % 64)) (0x80 + cp % 64) = .accept
          have hs1 : dfaStep .expect2E0 (0x80 + cp / 64 % 64) = .expect1 := by
            unfold dfaStep; simp [hb1_a0, hb1_hi]
          rw [hs1, dfaStep_expect1_cont (by omega) (by omega)]
        · by_cases hEC : cp ≤ 0xCFFF
          · rw [dfaStep_accept_lead3_normal (Or.inl ⟨by omega, by omega⟩),
                dfaStep_expect2_cont (by omega) (by omega),
                dfaStep_expect1_cont (by omega) (by omega)]
          · by_cases hED : cp ≤ 0xD7FF
            · have hb0 : 0xE0 + cp / 4096 = 0xED := by omega
              have hb1_lo : 0x80 ≤ 0x80 + cp / 64 % 64 := by omega
              have hb1_9f : 0x80 + cp / 64 % 64 ≤ 0x9F := by omega
              rw [hb0]
              change dfaStep (dfaStep .expect2ED (0x80 + cp / 64 % 64)) (0x80 + cp % 64) = .accept
              have hs1 : dfaStep .expect2ED (0x80 + cp / 64 % 64) = .expect1 := by
                unfold dfaStep; simp [hb1_lo, hb1_9f]
              rw [hs1, dfaStep_expect1_cont (by omega) (by omega)]
            · rw [dfaStep_accept_lead3_normal (Or.inr ⟨by omega, by omega⟩),
                  dfaStep_expect2_cont (by omega) (by omega),
                  dfaStep_expect1_cont (by omega) (by omega)]
      · simp only [h1, ↓reduceIte, h2, h3, dfaRun, List.foldl]
        by_cases hF0 : cp ≤ 0x3FFFF
        · have hb0 : 0xF0 + cp / 262144 = 0xF0 := by omega
          have hb1_90 : 0x90 ≤ 0x80 + cp / 4096 % 64 := by omega
          have hb1_hi : 0x80 + cp / 4096 % 64 ≤ 0xBF := by omega
          rw [hb0]
          change dfaStep (dfaStep (dfaStep .expect3F0 (0x80 + cp / 4096 % 64))
            (0x80 + cp / 64 % 64)) (0x80 + cp % 64) = .accept
          have hs1 : dfaStep .expect3F0 (0x80 + cp / 4096 % 64) = .expect2 := by
            unfold dfaStep; simp [hb1_90, hb1_hi]
          rw [hs1, dfaStep_expect2_cont (by omega) (by omega),
              dfaStep_expect1_cont (by omega) (by omega)]
        · by_cases hF3 : cp ≤ 0xFFFFF
          · rw [dfaStep_accept_lead4_normal (by omega) (by omega),
                dfaStep_expect3_cont (by omega) (by omega),
                dfaStep_expect2_cont (by omega) (by omega),
                dfaStep_expect1_cont (by omega) (by omega)]
          · have hb0 : 0xF0 + cp / 262144 = 0xF4 := by omega
            have hb1_lo : 0x80 ≤ 0x80 + cp / 4096 % 64 := by omega
            have hb1_8f : 0x80 + cp / 4096 % 64 ≤ 0x8F := by omega
            rw [hb0]
            change dfaStep (dfaStep (dfaStep .expect3F4 (0x80 + cp / 4096 % 64))
              (0x80 + cp / 64 % 64)) (0x80 + cp % 64) = .accept
            have hs1 : dfaStep .expect3F4 (0x80 + cp / 4096 % 64) = .expect2 := by
              unfold dfaStep; simp [hb1_lo, hb1_8f]
            rw [hs1, dfaStep_expect2_cont (by omega) (by omega),
                dfaStep_expect1_cont (by omega) (by omega)]

/-- Every valid Unicode scalar value sequence encodes to a DFA-accepted byte stream. -/
theorem encodeUtf8_dfaAccepts {cps : List Nat} (hValid : AllUnicodeScalars cps) :
    dfaAccepts (encodeUtf8 cps) = true := by
  induction cps with
  | nil => exact dfaAccepts_nil
  | cons cp rest ih =>
    rw [allUnicodeScalars_cons] at hValid
    rw [encodeUtf8_cons]
    exact dfaAccepts_append (encodeScalar_dfaAccepts hValid.1) (ih hValid.2)

-- ============================================================================
-- Section 4: Lockstep Streaming DFA Decoder & Structural Decoder
-- ============================================================================

/-- Byte-by-byte streaming UTF-8 decoder state running in lockstep with `DfaState`. -/
structure StreamDecState where
  dfa    : DfaState
  acc    : Nat
  revOut : List Nat
  deriving DecidableEq, Repr

/-- Initial streaming decoder state. -/
def streamDecInit : StreamDecState :=
  { dfa := .accept, acc := 0, revOut := [] }

/-- Single-byte streaming UTF-8 decoder transition in lockstep with `dfaStep`. -/
def streamDecStep (s : StreamDecState) (b : Nat) : StreamDecState :=
  match s.dfa with
  | .accept =>
      if b ≤ 0x7F then
        { dfa := .accept, acc := 0, revOut := b :: s.revOut }
      else if 0xC2 ≤ b && b ≤ 0xDF then
        { dfa := .expect1, acc := b - 0xC0, revOut := s.revOut }
      else if b == 0xE0 then
        { dfa := .expect2E0, acc := 0, revOut := s.revOut }
      else if (0xE1 ≤ b && b ≤ 0xEC) || (0xEE ≤ b && b ≤ 0xEF) then
        { dfa := .expect2, acc := b - 0xE0, revOut := s.revOut }
      else if b == 0xED then
        { dfa := .expect2ED, acc := 0x0D, revOut := s.revOut }
      else if b == 0xF0 then
        { dfa := .expect3F0, acc := 0, revOut := s.revOut }
      else if 0xF1 ≤ b && b ≤ 0xF3 then
        { dfa := .expect3, acc := b - 0xF0, revOut := s.revOut }
      else if b == 0xF4 then
        { dfa := .expect3F4, acc := 4, revOut := s.revOut }
      else
        { dfa := .reject, acc := 0, revOut := [] }
  | .expect1 =>
      if 0x80 ≤ b && b ≤ 0xBF then
        { dfa := .accept, acc := 0, revOut := (s.acc * 64 + (b - 0x80)) :: s.revOut }
      else
        { dfa := .reject, acc := 0, revOut := [] }
  | .expect2 =>
      if 0x80 ≤ b && b ≤ 0xBF then
        { dfa := .expect1, acc := s.acc * 64 + (b - 0x80), revOut := s.revOut }
      else
        { dfa := .reject, acc := 0, revOut := [] }
  | .expect2E0 =>
      if 0xA0 ≤ b && b ≤ 0xBF then
        { dfa := .expect1, acc := s.acc * 64 + (b - 0x80), revOut := s.revOut }
      else
        { dfa := .reject, acc := 0, revOut := [] }
  | .expect2ED =>
      if 0x80 ≤ b && b ≤ 0x9F then
        { dfa := .expect1, acc := s.acc * 64 + (b - 0x80), revOut := s.revOut }
      else
        { dfa := .reject, acc := 0, revOut := [] }
  | .expect3 =>
      if 0x80 ≤ b && b ≤ 0xBF then
        { dfa := .expect2, acc := s.acc * 64 + (b - 0x80), revOut := s.revOut }
      else
        { dfa := .reject, acc := 0, revOut := [] }
  | .expect3F0 =>
      if 0x90 ≤ b && b ≤ 0xBF then
        { dfa := .expect2, acc := s.acc * 64 + (b - 0x80), revOut := s.revOut }
      else
        { dfa := .reject, acc := 0, revOut := [] }
  | .expect3F4 =>
      if 0x80 ≤ b && b ≤ 0x8F then
        { dfa := .expect2, acc := s.acc * 64 + (b - 0x80), revOut := s.revOut }
      else
        { dfa := .reject, acc := 0, revOut := [] }
  | .reject =>
      { dfa := .reject, acc := 0, revOut := [] }

/-- Run the streaming decoder over a byte list. -/
def streamDecRun (s : StreamDecState) (bs : List Nat) : StreamDecState :=
  bs.foldl streamDecStep s

/-- Complete streaming UTF-8 decode: returns `some cps` iff the DFA accepts. -/
def streamDecode (bs : List Nat) : Option (List Nat) :=
  let final := streamDecRun streamDecInit bs
  if final.dfa == .accept then some final.revOut.reverse else none

theorem streamDecStep_dfa_eq (s : StreamDecState) (b : Nat) :
    (streamDecStep s b).dfa = dfaStep s.dfa b := by
  cases h : s.dfa <;> unfold streamDecStep dfaStep <;> simp [h] <;>
    repeat (split <;> try rfl)

theorem streamDecRun_dfa_eq (s : StreamDecState) (bs : List Nat) :
    (streamDecRun s bs).dfa = dfaRun s.dfa bs := by
  induction bs generalizing s with
  | nil => rfl
  | cons b rest ih =>
    unfold streamDecRun dfaRun
    simp only [List.foldl]
    have := ih (streamDecStep s b)
    rw [streamDecStep_dfa_eq] at this
    exact this

theorem streamDecRun_append (s : StreamDecState) (xs ys : List Nat) :
    streamDecRun s (xs ++ ys) = streamDecRun (streamDecRun s xs) ys := by
  unfold streamDecRun
  exact List.foldl_append

theorem streamDecRun_flatten (s : StreamDecState) (chunks : List (List Nat)) :
    streamDecRun s chunks.flatten = chunks.foldl streamDecRun s := by
  induction chunks generalizing s with
  | nil => rfl
  | cons c rest ih =>
    simp [List.flatten, streamDecRun_append, ih]

/-- Chunk-boundary invariance of the streaming UTF-8 decoder. -/
theorem streamDecode_chunks_invariant (chunks : List (List Nat)) :
    let final := chunks.foldl streamDecRun streamDecInit
    (if final.dfa == .accept then some final.revOut.reverse else none) =
      streamDecode chunks.flatten := by
  simp only [streamDecode, streamDecRun_flatten]

/-- Exact equivalence between DFA acceptance and streaming decoder success. -/
theorem dfaAccepts_iff_streamDecode_isSome (bs : List Nat) :
    dfaAccepts bs = true ↔ (streamDecode bs).isSome = true := by
  unfold dfaAccepts streamDecode
  dsimp only
  rw [streamDecRun_dfa_eq]
  dsimp only [streamDecInit]
  by_cases h : (dfaRun .accept bs == .accept) = true <;> simp [h]

/-- Structural code-point-at-a-time RFC 3629 UTF-8 decoder. -/
def decodeUtf8 : List Nat → Option (List Nat)
  | [] => some []
  | b0 :: rest =>
      if b0 ≤ 0x7F then
        match decodeUtf8 rest with
        | some cps => some (b0 :: cps)
        | none => none
      else if 0xC2 ≤ b0 && b0 ≤ 0xDF then
        match rest with
        | b1 :: rest' =>
            if 0x80 ≤ b1 && b1 ≤ 0xBF then
              let cp := (b0 - 0xC0) * 64 + (b1 - 0x80)
              match decodeUtf8 rest' with
              | some cps => some (cp :: cps)
              | none => none
            else none
        | _ => none
      else if b0 == 0xE0 then
        match rest with
        | b1 :: b2 :: rest' =>
            if (0xA0 ≤ b1 && b1 ≤ 0xBF) && (0x80 ≤ b2 && b2 ≤ 0xBF) then
              let cp := (b1 - 0x80) * 64 + (b2 - 0x80)
              match decodeUtf8 rest' with
              | some cps => some (cp :: cps)
              | none => none
            else none
        | _ => none
      else if (0xE1 ≤ b0 && b0 ≤ 0xEC) || (0xEE ≤ b0 && b0 ≤ 0xEF) then
        match rest with
        | b1 :: b2 :: rest' =>
            if (0x80 ≤ b1 && b1 ≤ 0xBF) && (0x80 ≤ b2 && b2 ≤ 0xBF) then
              let cp := ((b0 - 0xE0) * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80)
              match decodeUtf8 rest' with
              | some cps => some (cp :: cps)
              | none => none
            else none
        | _ => none
      else if b0 == 0xED then
        match rest with
        | b1 :: b2 :: rest' =>
            if (0x80 ≤ b1 && b1 ≤ 0x9F) && (0x80 ≤ b2 && b2 ≤ 0xBF) then
              let cp := (0x0D * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80)
              match decodeUtf8 rest' with
              | some cps => some (cp :: cps)
              | none => none
            else none
        | _ => none
      else if b0 == 0xF0 then
        match rest with
        | b1 :: b2 :: b3 :: rest' =>
            if (0x90 ≤ b1 && b1 ≤ 0xBF) && (0x80 ≤ b2 && b2 ≤ 0xBF) && (0x80 ≤ b3 && b3 ≤ 0xBF) then
              let cp := ((b1 - 0x80) * 64 + (b2 - 0x80)) * 64 + (b3 - 0x80)
              match decodeUtf8 rest' with
              | some cps => some (cp :: cps)
              | none => none
            else none
        | _ => none
      else if 0xF1 ≤ b0 && b0 ≤ 0xF3 then
        match rest with
        | b1 :: b2 :: b3 :: rest' =>
            if (0x80 ≤ b1 && b1 ≤ 0xBF) && (0x80 ≤ b2 && b2 ≤ 0xBF) && (0x80 ≤ b3 && b3 ≤ 0xBF) then
              let cp := (((b0 - 0xF0) * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80)) * 64 + (b3 - 0x80)
              match decodeUtf8 rest' with
              | some cps => some (cp :: cps)
              | none => none
            else none
        | _ => none
      else if b0 == 0xF4 then
        match rest with
        | b1 :: b2 :: b3 :: rest' =>
            if (0x80 ≤ b1 && b1 ≤ 0x8F) && (0x80 ≤ b2 && b2 ≤ 0xBF) && (0x80 ≤ b3 && b3 ≤ 0xBF) then
              let cp := ((4 * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80)) * 64 + (b3 - 0x80)
              match decodeUtf8 rest' with
              | some cps => some (cp :: cps)
              | none => none
            else none
        | _ => none
      else none

-- ============================================================================
-- Section 5: Core Round-Trip & Bijection Proofs
-- ============================================================================

theorem streamDecRun_reject_state (bs : List Nat) (acc : Nat) (revOut : List Nat) :
    (streamDecRun { dfa := .reject, acc := acc, revOut := revOut } bs).dfa = .reject := by
  rw [streamDecRun_dfa_eq, dfaRun_reject]

/-- Truncation helpers: stepping once from any 2-or-3-byte-remaining state cannot reach `.accept`. -/
theorem dfaStep_expect2_ne_accept (st : DfaState) (b : Nat)
    (h : st = .expect2 ∨ st = .expect2E0 ∨ st = .expect2ED ∨
         st = .expect3 ∨ st = .expect3F0 ∨ st = .expect3F4) :
    dfaStep st b ≠ .accept := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [dfaStep]; split <;> intro hc <;> cases hc)

/-- Truncation helper: stepping twice from any 3-byte-remaining state cannot reach `.accept`. -/
theorem dfaStep_expect3_two_ne_accept (st : DfaState) (b1 b2 : Nat)
    (h : st = .expect3 ∨ st = .expect3F0 ∨ st = .expect3F4) :
    dfaStep (dfaStep st b1) b2 ≠ .accept := by
  have h1 : dfaStep st b1 = .expect2 ∨ dfaStep st b1 = .reject := by
    rcases h with rfl | rfl | rfl <;>
      (dsimp only [dfaStep]; split
       · exact Or.inl rfl
       · exact Or.inr rfl)
  rcases h1 with h2 | h2
  · rw [h2]; exact dfaStep_expect2_ne_accept .expect2 b2 (Or.inl rfl)
  · rw [h2]; intro hc; cases hc

theorem streamDec_finalize_none_of_ne_accept (s : StreamDecState) (h : s.dfa ≠ .accept) :
    (if s.dfa == .accept then some s.revOut.reverse else none) = none := by
  have hbeq : (s.dfa == .accept) = false := by
    cases hst : s.dfa <;> simp [hst] at h ⊢
  simp [hbeq]

/-- Exact equivalence between the byte-by-byte streaming DFA decoder and
    the structural RFC 3629 decoder, parameterized by accumulated output prefix. -/
theorem streamDecRun_eq_decodeUtf8_aux :
    ∀ (n : Nat) (bs : List Nat) (revOut : List Nat),
      bs.length ≤ n →
      let final := streamDecRun { dfa := .accept, acc := 0, revOut := revOut } bs
      (if final.dfa == .accept then some final.revOut.reverse else none) =
        match decodeUtf8 bs with
        | some cps => some (revOut.reverse ++ cps)
        | none => none := by
  intro n
  induction n with
  | zero =>
    intro bs revOut hlen
    cases bs with
    | nil => simp [streamDecRun, decodeUtf8]
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro bs revOut hlen
    cases bs with
    | nil => simp [streamDecRun, decodeUtf8]
    | cons b0 rest =>
      simp only [List.length_cons] at hlen
      dsimp only
      conv => rhs; unfold decodeUtf8
      by_cases h1 : b0 ≤ 0x7F
      · -- 1-byte ASCII
        simp only [h1, ↓reduceIte]
        have hstep : streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0 =
            { dfa := .accept, acc := 0, revOut := b0 :: revOut } := by
          unfold streamDecStep; simp [h1]
        change (let final := streamDecRun (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) rest
                if final.dfa == .accept then some final.revOut.reverse else none) = _
        rw [hstep]
        have hrec := ih rest (b0 :: revOut) (by omega)
        dsimp only at hrec ⊢
        rw [hrec]
        cases decodeUtf8 rest <;> simp [List.append_assoc]
      · by_cases h2 : (0xC2 ≤ b0 && b0 ≤ 0xDF) = true
        · -- 2-byte sequence
          simp only [h1, ↓reduceIte, h2]
          have hstep0 : streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0 =
              { dfa := .expect1, acc := b0 - 0xC0, revOut := revOut } := by
            unfold streamDecStep; simp [h1, h2]
          cases rest with
          | nil =>
            change (let final := streamDecRun (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) []
                    if final.dfa == .accept then some final.revOut.reverse else none) = none
            rw [hstep0]; rfl
          | cons b1 rest' =>
            by_cases hb1 : (0x80 ≤ b1 && b1 ≤ 0xBF) = true
            · simp only [hb1, ↓reduceIte]
              have hstep1 : streamDecStep { dfa := .expect1, acc := b0 - 0xC0, revOut := revOut } b1 =
                  { dfa := .accept, acc := 0, revOut := ((b0 - 0xC0) * 64 + (b1 - 0x80)) :: revOut } := by
                unfold streamDecStep; simp [hb1]
              change (let final := streamDecRun
                        (streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1) rest'
                      if final.dfa == .accept then some final.revOut.reverse else none) = _
              rw [hstep0, hstep1]
              have hrec := ih rest' (((b0 - 0xC0) * 64 + (b1 - 0x80)) :: revOut) (by simp at hlen; omega)
              dsimp only at hrec ⊢
              rw [hrec]
              cases decodeUtf8 rest' <;> simp [List.append_assoc]
            · simp only [hb1, Bool.false_eq_true, ↓reduceIte]
              have hstep1 : streamDecStep { dfa := .expect1, acc := b0 - 0xC0, revOut := revOut } b1 =
                  { dfa := .reject, acc := 0, revOut := [] } := by
                unfold streamDecStep; simp [hb1]
              change (let final := streamDecRun
                        (streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1) rest'
                      if final.dfa == .accept then some final.revOut.reverse else none) = none
              rw [hstep0, hstep1]
              have hrej := streamDecRun_reject_state rest' 0 []
              simp [hrej]
        · by_cases hE0 : (b0 == 0xE0) = true
          · -- 3-byte E0 sequence
            simp only [h1, ↓reduceIte, h2, Bool.false_eq_true, hE0]
            have hstep0 : streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0 =
                { dfa := .expect2E0, acc := 0, revOut := revOut } := by
              unfold streamDecStep; simp [h1, h2, hE0]
            cases rest with
            | nil =>
              change (let final := streamDecRun (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) []
                      if final.dfa == .accept then some final.revOut.reverse else none) = none
              rw [hstep0]; rfl
            | cons b1 rest1 =>
              cases rest1 with
              | nil =>
                change (let final := streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1
                        if final.dfa == .accept then some final.revOut.reverse else none) = none
                rw [hstep0]
                apply streamDec_finalize_none_of_ne_accept
                rw [streamDecStep_dfa_eq]
                exact dfaStep_expect2_ne_accept .expect2E0 b1 (Or.inr (Or.inl rfl))
              | cons b2 rest' =>
                by_cases hb1 : (0xA0 ≤ b1 && b1 ≤ 0xBF) = true
                · by_cases hb2 : (0x80 ≤ b2 && b2 ≤ 0xBF) = true
                  · simp only [hb1, hb2, Bool.and_self, ↓reduceIte]
                    have hstep1 : streamDecStep { dfa := .expect2E0, acc := 0, revOut := revOut } b1 =
                        { dfa := .expect1, acc := b1 - 0x80, revOut := revOut } := by
                      unfold streamDecStep; simp [hb1]
                    have hstep2 : streamDecStep { dfa := .expect1, acc := b1 - 0x80, revOut := revOut } b2 =
                        { dfa := .accept, acc := 0, revOut := ((b1 - 0x80) * 64 + (b2 - 0x80)) :: revOut } := by
                      unfold streamDecStep; simp [hb2]
                    change (let final := streamDecRun
                              (streamDecStep (streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1) b2) rest'
                            if final.dfa == .accept then some final.revOut.reverse else none) = _
                    rw [hstep0, hstep1, hstep2]
                    have hrec := ih rest' (((b1 - 0x80) * 64 + (b2 - 0x80)) :: revOut) (by simp at hlen; omega)
                    dsimp only at hrec ⊢
                    rw [hrec]
                    cases decodeUtf8 rest' <;> simp [List.append_assoc]
                  · simp only [hb1, hb2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                    have hstep1 : streamDecStep { dfa := .expect2E0, acc := 0, revOut := revOut } b1 =
                        { dfa := .expect1, acc := b1 - 0x80, revOut := revOut } := by
                      unfold streamDecStep; simp [hb1]
                    have hstep2 : streamDecStep { dfa := .expect1, acc := b1 - 0x80, revOut := revOut } b2 =
                        { dfa := .reject, acc := 0, revOut := [] } := by
                      unfold streamDecStep; simp [hb2]
                    change (let final := streamDecRun
                              (streamDecStep (streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1) b2) rest'
                            if final.dfa == .accept then some final.revOut.reverse else none) = none
                    rw [hstep0, hstep1, hstep2]
                    have hrej := streamDecRun_reject_state rest' 0 []
                    simp [hrej]
                · simp only [hb1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                  have hstep1 : streamDecStep { dfa := .expect2E0, acc := 0, revOut := revOut } b1 =
                      { dfa := .reject, acc := 0, revOut := [] } := by
                    unfold streamDecStep; simp [hb1]
                  change (let final := streamDecRun
                            (streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1) (b2 :: rest')
                          if final.dfa == .accept then some final.revOut.reverse else none) = none
                  rw [hstep0, hstep1]
                  have hrej := streamDecRun_reject_state (b2 :: rest') 0 []
                  simp [hrej]
          · by_cases h3n : (((0xE1 ≤ b0 && b0 ≤ 0xEC) || (0xEE ≤ b0 && b0 ≤ 0xEF)) = true)
            · -- 3-byte E1..EC or EE..EF sequence
              simp only [h1, ↓reduceIte, h2, Bool.false_eq_true, hE0, h3n]
              have hstep0 : streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0 =
                  { dfa := .expect2, acc := b0 - 0xE0, revOut := revOut } := by
                unfold streamDecStep; simp [h1, h2, hE0, h3n]
              cases rest with
              | nil =>
                change (let final := streamDecRun (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) []
                        if final.dfa == .accept then some final.revOut.reverse else none) = none
                rw [hstep0]; rfl
              | cons b1 rest1 =>
                cases rest1 with
                | nil =>
                  change (let final := streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1
                          if final.dfa == .accept then some final.revOut.reverse else none) = none
                  rw [hstep0]
                  apply streamDec_finalize_none_of_ne_accept
                  rw [streamDecStep_dfa_eq]
                  exact dfaStep_expect2_ne_accept .expect2 b1 (Or.inl rfl)
                | cons b2 rest' =>
                  by_cases hb1 : (0x80 ≤ b1 && b1 ≤ 0xBF) = true
                  · by_cases hb2 : (0x80 ≤ b2 && b2 ≤ 0xBF) = true
                    · simp only [hb1, hb2, Bool.and_self, ↓reduceIte]
                      have hstep1 : streamDecStep { dfa := .expect2, acc := b0 - 0xE0, revOut := revOut } b1 =
                          { dfa := .expect1, acc := (b0 - 0xE0) * 64 + (b1 - 0x80), revOut := revOut } := by
                        unfold streamDecStep; simp [hb1]
                      have hstep2 : streamDecStep { dfa := .expect1, acc := (b0 - 0xE0) * 64 + (b1 - 0x80), revOut := revOut } b2 =
                          { dfa := .accept, acc := 0, revOut := (((b0 - 0xE0) * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80)) :: revOut } := by
                        unfold streamDecStep; simp [hb2]
                      change (let final := streamDecRun
                                (streamDecStep (streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1) b2) rest'
                              if final.dfa == .accept then some final.revOut.reverse else none) = _
                      rw [hstep0, hstep1, hstep2]
                      have hrec := ih rest' ((((b0 - 0xE0) * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80)) :: revOut) (by simp at hlen; omega)
                      dsimp only at hrec ⊢
                      rw [hrec]
                      cases decodeUtf8 rest' <;> simp [List.append_assoc]
                    · simp only [hb1, hb2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                      have hstep1 : streamDecStep { dfa := .expect2, acc := b0 - 0xE0, revOut := revOut } b1 =
                          { dfa := .expect1, acc := (b0 - 0xE0) * 64 + (b1 - 0x80), revOut := revOut } := by
                        unfold streamDecStep; simp [hb1]
                      have hstep2 : streamDecStep { dfa := .expect1, acc := (b0 - 0xE0) * 64 + (b1 - 0x80), revOut := revOut } b2 =
                          { dfa := .reject, acc := 0, revOut := [] } := by
                        unfold streamDecStep; simp [hb2]
                      change (let final := streamDecRun
                                (streamDecStep (streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1) b2) rest'
                              if final.dfa == .accept then some final.revOut.reverse else none) = none
                      rw [hstep0, hstep1, hstep2]
                      have hrej := streamDecRun_reject_state rest' 0 []
                      simp [hrej]
                  · simp only [hb1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                    have hstep1 : streamDecStep { dfa := .expect2, acc := b0 - 0xE0, revOut := revOut } b1 =
                        { dfa := .reject, acc := 0, revOut := [] } := by
                      unfold streamDecStep; simp [hb1]
                    change (let final := streamDecRun
                              (streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1) (b2 :: rest')
                            if final.dfa == .accept then some final.revOut.reverse else none) = none
                    rw [hstep0, hstep1]
                    have hrej := streamDecRun_reject_state (b2 :: rest') 0 []
                    simp [hrej]
            · by_cases hED : (b0 == 0xED) = true
              · -- 3-byte ED sequence (surrogate guard)
                simp only [h1, ↓reduceIte, h2, Bool.false_eq_true, hE0, h3n, hED]
                have hstep0 : streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0 =
                    { dfa := .expect2ED, acc := 0x0D, revOut := revOut } := by
                  unfold streamDecStep; simp [h1, h2, hE0, h3n, hED]
                cases rest with
                | nil =>
                  change (let final := streamDecRun (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) []
                          if final.dfa == .accept then some final.revOut.reverse else none) = none
                  rw [hstep0]; rfl
                | cons b1 rest1 =>
                  cases rest1 with
                  | nil =>
                    change (let final := streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1
                            if final.dfa == .accept then some final.revOut.reverse else none) = none
                    rw [hstep0]
                    apply streamDec_finalize_none_of_ne_accept
                    rw [streamDecStep_dfa_eq]
                    exact dfaStep_expect2_ne_accept .expect2ED b1 (Or.inr (Or.inr (Or.inl rfl)))
                  | cons b2 rest' =>
                    by_cases hb1 : (0x80 ≤ b1 && b1 ≤ 0x9F) = true
                    · by_cases hb2 : (0x80 ≤ b2 && b2 ≤ 0xBF) = true
                      · simp only [hb1, hb2, Bool.and_self, ↓reduceIte]
                        have hstep1 : streamDecStep { dfa := .expect2ED, acc := 0x0D, revOut := revOut } b1 =
                            { dfa := .expect1, acc := 0x0D * 64 + (b1 - 0x80), revOut := revOut } := by
                          unfold streamDecStep; simp [hb1]
                        have hstep2 : streamDecStep { dfa := .expect1, acc := 0x0D * 64 + (b1 - 0x80), revOut := revOut } b2 =
                            { dfa := .accept, acc := 0, revOut := ((0x0D * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80)) :: revOut } := by
                          unfold streamDecStep; simp [hb2]
                        change (let final := streamDecRun
                                  (streamDecStep (streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1) b2) rest'
                                if final.dfa == .accept then some final.revOut.reverse else none) = _
                        rw [hstep0, hstep1, hstep2]
                        have hrec := ih rest' (((0x0D * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80)) :: revOut) (by simp at hlen; omega)
                        dsimp only at hrec ⊢
                        rw [hrec]
                        cases decodeUtf8 rest' <;> simp [List.append_assoc]
                      · simp only [hb1, hb2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                        have hstep1 : streamDecStep { dfa := .expect2ED, acc := 0x0D, revOut := revOut } b1 =
                            { dfa := .expect1, acc := 0x0D * 64 + (b1 - 0x80), revOut := revOut } := by
                          unfold streamDecStep; simp [hb1]
                        have hstep2 : streamDecStep { dfa := .expect1, acc := 0x0D * 64 + (b1 - 0x80), revOut := revOut } b2 =
                            { dfa := .reject, acc := 0, revOut := [] } := by
                          unfold streamDecStep; simp [hb2]
                        change (let final := streamDecRun
                                  (streamDecStep (streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1) b2) rest'
                                if final.dfa == .accept then some final.revOut.reverse else none) = none
                        rw [hstep0, hstep1, hstep2]
                        have hrej := streamDecRun_reject_state rest' 0 []
                        simp [hrej]
                    · simp only [hb1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                      have hstep1 : streamDecStep { dfa := .expect2ED, acc := 0x0D, revOut := revOut } b1 =
                          { dfa := .reject, acc := 0, revOut := [] } := by
                        unfold streamDecStep; simp [hb1]
                      change (let final := streamDecRun
                                (streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1) (b2 :: rest')
                              if final.dfa == .accept then some final.revOut.reverse else none) = none
                      rw [hstep0, hstep1]
                      have hrej := streamDecRun_reject_state (b2 :: rest') 0 []
                      simp [hrej]
              · by_cases hF0 : (b0 == 0xF0) = true
                · -- 4-byte F0 sequence (4-byte overlong guard)
                  simp only [h1, ↓reduceIte, h2, Bool.false_eq_true, hE0, h3n, hED, hF0]
                  have hstep0 : streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0 =
                      { dfa := .expect3F0, acc := 0, revOut := revOut } := by
                    unfold streamDecStep; simp [h1, h2, hE0, h3n, hED, hF0]
                  cases rest with
                  | nil =>
                    change (let final := streamDecRun (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) []
                            if final.dfa == .accept then some final.revOut.reverse else none) = none
                    rw [hstep0]; rfl
                  | cons b1 rest1 =>
                    cases rest1 with
                    | nil =>
                      change (let final := streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1
                              if final.dfa == .accept then some final.revOut.reverse else none) = none
                      rw [hstep0]
                      apply streamDec_finalize_none_of_ne_accept
                      rw [streamDecStep_dfa_eq]
                      exact dfaStep_expect2_ne_accept .expect3F0 b1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
                    | cons b2 rest2 =>
                      cases rest2 with
                      | nil =>
                        change (let final := streamDecStep (streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1) b2
                                if final.dfa == .accept then some final.revOut.reverse else none) = none
                        rw [hstep0]
                        apply streamDec_finalize_none_of_ne_accept
                        rw [streamDecStep_dfa_eq, streamDecStep_dfa_eq]
                        exact dfaStep_expect3_two_ne_accept .expect3F0 b1 b2 (Or.inr (Or.inl rfl))
                      | cons b3 rest' =>
                        by_cases hb1 : (0x90 ≤ b1 && b1 ≤ 0xBF) = true
                        · by_cases hb2 : (0x80 ≤ b2 && b2 ≤ 0xBF) = true
                          · by_cases hb3 : (0x80 ≤ b3 && b3 ≤ 0xBF) = true
                            · simp only [hb1, hb2, hb3, Bool.and_self, ↓reduceIte]
                              have hstep1 : streamDecStep { dfa := .expect3F0, acc := 0, revOut := revOut } b1 =
                                  { dfa := .expect2, acc := b1 - 0x80, revOut := revOut } := by
                                unfold streamDecStep; simp [hb1]
                              have hstep2 : streamDecStep { dfa := .expect2, acc := b1 - 0x80, revOut := revOut } b2 =
                                  { dfa := .expect1, acc := (b1 - 0x80) * 64 + (b2 - 0x80), revOut := revOut } := by
                                unfold streamDecStep; simp [hb2]
                              have hstep3 : streamDecStep { dfa := .expect1, acc := (b1 - 0x80) * 64 + (b2 - 0x80), revOut := revOut } b3 =
                                  { dfa := .accept, acc := 0, revOut := (((b1 - 0x80) * 64 + (b2 - 0x80)) * 64 + (b3 - 0x80)) :: revOut } := by
                                unfold streamDecStep; simp [hb3]
                              change (let final := streamDecRun
                                        (streamDecStep (streamDecStep (streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1) b2) b3) rest'
                                      if final.dfa == .accept then some final.revOut.reverse else none) = _
                              rw [hstep0, hstep1, hstep2, hstep3]
                              have hrec := ih rest' ((((b1 - 0x80) * 64 + (b2 - 0x80)) * 64 + (b3 - 0x80)) :: revOut) (by simp at hlen; omega)
                              dsimp only at hrec ⊢
                              rw [hrec]
                              cases decodeUtf8 rest' <;> simp [List.append_assoc]
                            · simp only [hb1, hb2, hb3, Bool.and_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                              have hstep1 : streamDecStep { dfa := .expect3F0, acc := 0, revOut := revOut } b1 =
                                  { dfa := .expect2, acc := b1 - 0x80, revOut := revOut } := by
                                unfold streamDecStep; simp [hb1]
                              have hstep2 : streamDecStep { dfa := .expect2, acc := b1 - 0x80, revOut := revOut } b2 =
                                  { dfa := .expect1, acc := (b1 - 0x80) * 64 + (b2 - 0x80), revOut := revOut } := by
                                unfold streamDecStep; simp [hb2]
                              have hstep3 : streamDecStep { dfa := .expect1, acc := (b1 - 0x80) * 64 + (b2 - 0x80), revOut := revOut } b3 =
                                  { dfa := .reject, acc := 0, revOut := [] } := by
                                unfold streamDecStep; simp [hb3]
                              change (let final := streamDecRun
                                        (streamDecStep (streamDecStep (streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1) b2) b3) rest'
                                      if final.dfa == .accept then some final.revOut.reverse else none) = none
                              rw [hstep0, hstep1, hstep2, hstep3]
                              have hrej := streamDecRun_reject_state rest' 0 []
                              simp [hrej]
                          · simp only [hb1, hb2, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                            have hstep1 : streamDecStep { dfa := .expect3F0, acc := 0, revOut := revOut } b1 =
                                { dfa := .expect2, acc := b1 - 0x80, revOut := revOut } := by
                              unfold streamDecStep; simp [hb1]
                            have hstep2 : streamDecStep { dfa := .expect2, acc := b1 - 0x80, revOut := revOut } b2 =
                                { dfa := .reject, acc := 0, revOut := [] } := by
                              unfold streamDecStep; simp [hb2]
                            change (let final := streamDecRun
                                      (streamDecStep (streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1) b2) (b3 :: rest')
                                    if final.dfa == .accept then some final.revOut.reverse else none) = none
                            rw [hstep0, hstep1, hstep2]
                            have hrej := streamDecRun_reject_state (b3 :: rest') 0 []
                            simp [hrej]
                        · simp only [hb1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                          have hstep1 : streamDecStep { dfa := .expect3F0, acc := 0, revOut := revOut } b1 =
                              { dfa := .reject, acc := 0, revOut := [] } := by
                            unfold streamDecStep; simp [hb1]
                          change (let final := streamDecRun
                                    (streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1) (b2 :: b3 :: rest')
                                  if final.dfa == .accept then some final.revOut.reverse else none) = none
                          rw [hstep0, hstep1]
                          have hrej := streamDecRun_reject_state (b2 :: b3 :: rest') 0 []
                          simp [hrej]
                · by_cases h4n : (0xF1 ≤ b0 && b0 ≤ 0xF3) = true
                  · -- 4-byte F1..F3 sequence
                    simp only [h1, ↓reduceIte, h2, Bool.false_eq_true, hE0, h3n, hED, hF0, h4n]
                    have hstep0 : streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0 =
                        { dfa := .expect3, acc := b0 - 0xF0, revOut := revOut } := by
                      unfold streamDecStep; simp [h1, h2, hE0, h3n, hED, hF0, h4n]
                    cases rest with
                    | nil =>
                      change (let final := streamDecRun (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) []
                              if final.dfa == .accept then some final.revOut.reverse else none) = none
                      rw [hstep0]; rfl
                    | cons b1 rest1 =>
                      cases rest1 with
                      | nil =>
                        change (let final := streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1
                                if final.dfa == .accept then some final.revOut.reverse else none) = none
                        rw [hstep0]
                        apply streamDec_finalize_none_of_ne_accept
                        rw [streamDecStep_dfa_eq]
                        exact dfaStep_expect2_ne_accept .expect3 b1 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                      | cons b2 rest2 =>
                        cases rest2 with
                        | nil =>
                          change (let final := streamDecStep (streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1) b2
                                  if final.dfa == .accept then some final.revOut.reverse else none) = none
                          rw [hstep0]
                          apply streamDec_finalize_none_of_ne_accept
                          rw [streamDecStep_dfa_eq, streamDecStep_dfa_eq]
                          exact dfaStep_expect3_two_ne_accept .expect3 b1 b2 (Or.inl rfl)
                        | cons b3 rest' =>
                          by_cases hb1 : (0x80 ≤ b1 && b1 ≤ 0xBF) = true
                          · by_cases hb2 : (0x80 ≤ b2 && b2 ≤ 0xBF) = true
                            · by_cases hb3 : (0x80 ≤ b3 && b3 ≤ 0xBF) = true
                              · simp only [hb1, hb2, hb3, Bool.and_self, ↓reduceIte]
                                have hstep1 : streamDecStep { dfa := .expect3, acc := b0 - 0xF0, revOut := revOut } b1 =
                                    { dfa := .expect2, acc := (b0 - 0xF0) * 64 + (b1 - 0x80), revOut := revOut } := by
                                  unfold streamDecStep; simp [hb1]
                                have hstep2 : streamDecStep { dfa := .expect2, acc := (b0 - 0xF0) * 64 + (b1 - 0x80), revOut := revOut } b2 =
                                    { dfa := .expect1, acc := ((b0 - 0xF0) * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80), revOut := revOut } := by
                                  unfold streamDecStep; simp [hb2]
                                have hstep3 : streamDecStep { dfa := .expect1, acc := ((b0 - 0xF0) * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80), revOut := revOut } b3 =
                                    { dfa := .accept, acc := 0, revOut := ((((b0 - 0xF0) * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80)) * 64 + (b3 - 0x80)) :: revOut } := by
                                  unfold streamDecStep; simp [hb3]
                                change (let final := streamDecRun
                                          (streamDecStep (streamDecStep (streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1) b2) b3) rest'
                                        if final.dfa == .accept then some final.revOut.reverse else none) = _
                                rw [hstep0, hstep1, hstep2, hstep3]
                                have hrec := ih rest' (((((b0 - 0xF0) * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80)) * 64 + (b3 - 0x80)) :: revOut) (by simp at hlen; omega)
                                dsimp only at hrec ⊢
                                rw [hrec]
                                cases decodeUtf8 rest' <;> simp [List.append_assoc]
                              · simp only [hb1, hb2, hb3, Bool.and_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                                have hstep1 : streamDecStep { dfa := .expect3, acc := b0 - 0xF0, revOut := revOut } b1 =
                                    { dfa := .expect2, acc := (b0 - 0xF0) * 64 + (b1 - 0x80), revOut := revOut } := by
                                  unfold streamDecStep; simp [hb1]
                                have hstep2 : streamDecStep { dfa := .expect2, acc := (b0 - 0xF0) * 64 + (b1 - 0x80), revOut := revOut } b2 =
                                    { dfa := .expect1, acc := ((b0 - 0xF0) * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80), revOut := revOut } := by
                                  unfold streamDecStep; simp [hb2]
                                have hstep3 : streamDecStep { dfa := .expect1, acc := ((b0 - 0xF0) * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80), revOut := revOut } b3 =
                                    { dfa := .reject, acc := 0, revOut := [] } := by
                                  unfold streamDecStep; simp [hb3]
                                change (let final := streamDecRun
                                          (streamDecStep (streamDecStep (streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1) b2) b3) rest'
                                        if final.dfa == .accept then some final.revOut.reverse else none) = none
                                rw [hstep0, hstep1, hstep2, hstep3]
                                have hrej := streamDecRun_reject_state rest' 0 []
                                simp [hrej]
                            · simp only [hb1, hb2, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                              have hstep1 : streamDecStep { dfa := .expect3, acc := b0 - 0xF0, revOut := revOut } b1 =
                                  { dfa := .expect2, acc := (b0 - 0xF0) * 64 + (b1 - 0x80), revOut := revOut } := by
                                unfold streamDecStep; simp [hb1]
                              have hstep2 : streamDecStep { dfa := .expect2, acc := (b0 - 0xF0) * 64 + (b1 - 0x80), revOut := revOut } b2 =
                                  { dfa := .reject, acc := 0, revOut := [] } := by
                                unfold streamDecStep; simp [hb2]
                              change (let final := streamDecRun
                                        (streamDecStep (streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1) b2) (b3 :: rest')
                                      if final.dfa == .accept then some final.revOut.reverse else none) = none
                              rw [hstep0, hstep1, hstep2]
                              have hrej := streamDecRun_reject_state (b3 :: rest') 0 []
                              simp [hrej]
                          · simp only [hb1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                            have hstep1 : streamDecStep { dfa := .expect3, acc := b0 - 0xF0, revOut := revOut } b1 =
                                { dfa := .reject, acc := 0, revOut := [] } := by
                              unfold streamDecStep; simp [hb1]
                            change (let final := streamDecRun
                                      (streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1) (b2 :: b3 :: rest')
                                    if final.dfa == .accept then some final.revOut.reverse else none) = none
                            rw [hstep0, hstep1]
                            have hrej := streamDecRun_reject_state (b2 :: b3 :: rest') 0 []
                            simp [hrej]
                  · by_cases hF4 : (b0 == 0xF4) = true
                    · -- 4-byte F4 sequence (> U+10FFFF guard)
                      simp only [h1, ↓reduceIte, h2, Bool.false_eq_true, hE0, h3n, hED, hF0, h4n, hF4]
                      have hstep0 : streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0 =
                          { dfa := .expect3F4, acc := 4, revOut := revOut } := by
                        unfold streamDecStep; simp [h1, h2, hE0, h3n, hED, hF0, h4n, hF4]
                      cases rest with
                      | nil =>
                        change (let final := streamDecRun (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) []
                                if final.dfa == .accept then some final.revOut.reverse else none) = none
                        rw [hstep0]; rfl
                      | cons b1 rest1 =>
                        cases rest1 with
                        | nil =>
                          change (let final := streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1
                                  if final.dfa == .accept then some final.revOut.reverse else none) = none
                          rw [hstep0]
                          apply streamDec_finalize_none_of_ne_accept
                          rw [streamDecStep_dfa_eq]
                          exact dfaStep_expect2_ne_accept .expect3F4 b1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
                        | cons b2 rest2 =>
                          cases rest2 with
                          | nil =>
                            change (let final := streamDecStep (streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1) b2
                                    if final.dfa == .accept then some final.revOut.reverse else none) = none
                            rw [hstep0]
                            apply streamDec_finalize_none_of_ne_accept
                            rw [streamDecStep_dfa_eq, streamDecStep_dfa_eq]
                            exact dfaStep_expect3_two_ne_accept .expect3F4 b1 b2 (Or.inr (Or.inr rfl))
                          | cons b3 rest' =>
                            by_cases hb1 : (0x80 ≤ b1 && b1 ≤ 0x8F) = true
                            · by_cases hb2 : (0x80 ≤ b2 && b2 ≤ 0xBF) = true
                              · by_cases hb3 : (0x80 ≤ b3 && b3 ≤ 0xBF) = true
                                · simp only [hb1, hb2, hb3, Bool.and_self, ↓reduceIte]
                                  have hstep1 : streamDecStep { dfa := .expect3F4, acc := 4, revOut := revOut } b1 =
                                      { dfa := .expect2, acc := 4 * 64 + (b1 - 0x80), revOut := revOut } := by
                                    unfold streamDecStep; simp [hb1]
                                  have hstep2 : streamDecStep { dfa := .expect2, acc := 4 * 64 + (b1 - 0x80), revOut := revOut } b2 =
                                      { dfa := .expect1, acc := (4 * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80), revOut := revOut } := by
                                    unfold streamDecStep; simp [hb2]
                                  have hstep3 : streamDecStep { dfa := .expect1, acc := (4 * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80), revOut := revOut } b3 =
                                      { dfa := .accept, acc := 0, revOut := (((4 * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80)) * 64 + (b3 - 0x80)) :: revOut } := by
                                    unfold streamDecStep; simp [hb3]
                                  change (let final := streamDecRun
                                            (streamDecStep (streamDecStep (streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1) b2) b3) rest'
                                          if final.dfa == .accept then some final.revOut.reverse else none) = _
                                  rw [hstep0, hstep1, hstep2, hstep3]
                                  have hrec := ih rest' ((((4 * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80)) * 64 + (b3 - 0x80)) :: revOut) (by simp at hlen; omega)
                                  dsimp only at hrec ⊢
                                  rw [hrec]
                                  cases decodeUtf8 rest' <;> simp [List.append_assoc]
                                · simp only [hb1, hb2, hb3, Bool.and_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                                  have hstep1 : streamDecStep { dfa := .expect3F4, acc := 4, revOut := revOut } b1 =
                                      { dfa := .expect2, acc := 4 * 64 + (b1 - 0x80), revOut := revOut } := by
                                    unfold streamDecStep; simp [hb1]
                                  have hstep2 : streamDecStep { dfa := .expect2, acc := 4 * 64 + (b1 - 0x80), revOut := revOut } b2 =
                                      { dfa := .expect1, acc := (4 * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80), revOut := revOut } := by
                                    unfold streamDecStep; simp [hb2]
                                  have hstep3 : streamDecStep { dfa := .expect1, acc := (4 * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80), revOut := revOut } b3 =
                                      { dfa := .reject, acc := 0, revOut := [] } := by
                                    unfold streamDecStep; simp [hb3]
                                  change (let final := streamDecRun
                                            (streamDecStep (streamDecStep (streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1) b2) b3) rest'
                                          if final.dfa == .accept then some final.revOut.reverse else none) = none
                                  rw [hstep0, hstep1, hstep2, hstep3]
                                  have hrej := streamDecRun_reject_state rest' 0 []
                                  simp [hrej]
                              · simp only [hb1, hb2, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                                have hstep1 : streamDecStep { dfa := .expect3F4, acc := 4, revOut := revOut } b1 =
                                    { dfa := .expect2, acc := 4 * 64 + (b1 - 0x80), revOut := revOut } := by
                                  unfold streamDecStep; simp [hb1]
                                have hstep2 : streamDecStep { dfa := .expect2, acc := 4 * 64 + (b1 - 0x80), revOut := revOut } b2 =
                                    { dfa := .reject, acc := 0, revOut := [] } := by
                                  unfold streamDecStep; simp [hb2]
                                change (let final := streamDecRun
                                          (streamDecStep (streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1) b2) (b3 :: rest')
                                        if final.dfa == .accept then some final.revOut.reverse else none) = none
                                rw [hstep0, hstep1, hstep2]
                                have hrej := streamDecRun_reject_state (b3 :: rest') 0 []
                                simp [hrej]
                            · simp only [hb1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                              have hstep1 : streamDecStep { dfa := .expect3F4, acc := 4, revOut := revOut } b1 =
                                  { dfa := .reject, acc := 0, revOut := [] } := by
                                unfold streamDecStep; simp [hb1]
                              change (let final := streamDecRun
                                        (streamDecStep (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) b1) (b2 :: b3 :: rest')
                                      if final.dfa == .accept then some final.revOut.reverse else none) = none
                              rw [hstep0, hstep1]
                              have hrej := streamDecRun_reject_state (b2 :: b3 :: rest') 0 []
                              simp [hrej]
                    · -- Invalid lead byte
                      simp only [h1, ↓reduceIte, h2, Bool.false_eq_true, hE0, h3n, hED, hF0, h4n, hF4]
                      have hstep0 : streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0 =
                          { dfa := .reject, acc := 0, revOut := [] } := by
                        unfold streamDecStep; simp [h1, h2, hE0, h3n, hED, hF0, h4n, hF4]
                      change (let final := streamDecRun (streamDecStep { dfa := .accept, acc := 0, revOut := revOut } b0) rest
                              if final.dfa == .accept then some final.revOut.reverse else none) = none
                      rw [hstep0]
                      have hrej := streamDecRun_reject_state rest 0 []
                      simp [hrej]

/-- Master streaming-to-structural decoder equivalence. -/
theorem streamDecode_eq_decodeUtf8 (bs : List Nat) :
    streamDecode bs = decodeUtf8 bs := by
  have h := streamDecRun_eq_decodeUtf8_aux bs.length bs [] (Nat.le_refl _)
  unfold streamDecode streamDecInit
  dsimp only at h
  rw [h]
  cases decodeUtf8 bs <;> simp

/-- DFA acceptance is equivalent to structural decoder success. -/
theorem dfaAccepts_iff_decodeUtf8_isSome (bs : List Nat) :
    dfaAccepts bs = true ↔ (decodeUtf8 bs).isSome = true := by
  rw [dfaAccepts_iff_streamDecode_isSome, streamDecode_eq_decodeUtf8]

/-- Round-trip 1 (left inverse): decoding `encodeScalar cp ++ rest` recovers `cp`
    and continues on `rest` for every valid Unicode scalar value `cp`. -/
theorem decodeUtf8_encodeScalar_append {cp : Nat} (hValid : IsUnicodeScalar cp) (rest : List Nat) :
    decodeUtf8 (encodeScalar cp ++ rest) =
      match decodeUtf8 rest with
      | some cps => some (cp :: cps)
      | none => none := by
  rcases hValid with ⟨hMax, hNoSurr⟩
  unfold encodeScalar
  by_cases h1 : cp ≤ 0x7F
  · simp only [h1, ↓reduceIte, List.cons_append, List.nil_append]
    conv => lhs; unfold decodeUtf8
    simp [h1]
  · by_cases h2 : cp ≤ 0x7FF
    · simp only [h1, ↓reduceIte, h2, List.cons_append, List.nil_append]
      conv => lhs; unfold decodeUtf8
      have hb0_n1 : ¬(0xC0 + cp / 64 ≤ 0x7F) := by omega
      have hb0_lo : 0xC2 ≤ 0xC0 + cp / 64 := by omega
      have hb0_hi : 0xC0 + cp / 64 ≤ 0xDF := by omega
      have hb1_lo : 0x80 ≤ 0x80 + cp % 64 := by omega
      have hb1_hi : 0x80 + cp % 64 ≤ 0xBF := by omega
      have hcp : cp / 64 * 64 + cp % 64 = cp := by omega
      simp [hb0_n1, hb0_lo, hb0_hi, hb1_lo, hb1_hi, hcp]
    · by_cases h3 : cp ≤ 0xFFFF
      · simp only [h1, ↓reduceIte, h2, h3, List.cons_append, List.nil_append]
        conv => lhs; unfold decodeUtf8
        have hb1_lo : 0x80 ≤ 0x80 + cp / 64 % 64 := by omega
        have hb1_hi : 0x80 + cp / 64 % 64 ≤ 0xBF := by omega
        have hb2_lo : 0x80 ≤ 0x80 + cp % 64 := by omega
        have hb2_hi : 0x80 + cp % 64 ≤ 0xBF := by omega
        by_cases hE0 : cp ≤ 0xFFF
        · have hb0 : 0xE0 + cp / 4096 = 0xE0 := by omega
          have hb1_a0 : 0xA0 ≤ 0x80 + cp / 64 % 64 := by omega
          have hcp : cp / 64 % 64 * 64 + cp % 64 = cp := by omega
          rw [hb0]
          simp [hb1_a0, hb1_hi, hb2_lo, hb2_hi, hcp]
        · by_cases hEC : cp ≤ 0xCFFF
          · have hb0_lo : 0xE1 ≤ 0xE0 + cp / 4096 := by omega
            have hb0_hi : 0xE0 + cp / 4096 ≤ 0xEC := by omega
            have hn1 : ¬(0xE0 + cp / 4096 ≤ 0x7F) := by omega
            have hn2 : ¬(0xE0 + cp / 4096 ≤ 0xDF) := by omega
            have hlt : ¬(cp < 4096) := by omega
            have hcp : (cp / 4096 * 64 + cp / 64 % 64) * 64 + cp % 64 = cp := by omega
            simp [hn1, hn2, hlt, hb0_lo, hb0_hi, hb1_lo, hb1_hi, hb2_lo, hb2_hi, hcp]
          · by_cases hED : cp ≤ 0xD7FF
            · have hb0 : 0xE0 + cp / 4096 = 0xED := by omega
              have hb1_9f : 0x80 + cp / 64 % 64 ≤ 0x9F := by omega
              have hcp : (832 + cp / 64 % 64) * 64 + cp % 64 = cp := by omega
              rw [hb0]
              simp [hb1_lo, hb1_9f, hb2_lo, hb2_hi, hcp]
            · have hE000 : 0xE000 ≤ cp := by omega
              have hb0_lo : 0xEE ≤ 0xE0 + cp / 4096 := by omega
              have hb0_hi : 0xE0 + cp / 4096 ≤ 0xEF := by omega
              have hn1 : ¬(0xE0 + cp / 4096 ≤ 0x7F) := by omega
              have hn2 : ¬(0xE0 + cp / 4096 ≤ 0xDF) := by omega
              have hlt : ¬(cp < 4096) := by omega
              have hn4 : ¬(0xE0 + cp / 4096 ≤ 0xEC) := by omega
              have hcp : (cp / 4096 * 64 + cp / 64 % 64) * 64 + cp % 64 = cp := by omega
              simp [hn1, hn2, hlt, hn4, hb0_lo, hb0_hi, hb1_lo, hb1_hi, hb2_lo, hb2_hi, hcp]
      · simp only [h1, ↓reduceIte, h2, h3, List.cons_append, List.nil_append]
        conv => lhs; unfold decodeUtf8
        have hb1_lo : 0x80 ≤ 0x80 + cp / 4096 % 64 := by omega
        have hb1_hi : 0x80 + cp / 4096 % 64 ≤ 0xBF := by omega
        have hb2_lo : 0x80 ≤ 0x80 + cp / 64 % 64 := by omega
        have hb2_hi : 0x80 + cp / 64 % 64 ≤ 0xBF := by omega
        have hb3_lo : 0x80 ≤ 0x80 + cp % 64 := by omega
        have hb3_hi : 0x80 + cp % 64 ≤ 0xBF := by omega
        by_cases hF0 : cp ≤ 0x3FFFF
        · have hb0 : 0xF0 + cp / 262144 = 0xF0 := by omega
          have hb1_90 : 0x90 ≤ 0x80 + cp / 4096 % 64 := by omega
          have hcp : (cp / 4096 % 64 * 64 + cp / 64 % 64) * 64 + cp % 64 = cp := by omega
          rw [hb0]
          simp [hb1_90, hb1_hi, hb2_lo, hb2_hi, hb3_lo, hb3_hi, hcp]
        · by_cases hF3 : cp ≤ 0xFFFFF
          · have hb0_lo : 0xF1 ≤ 0xF0 + cp / 262144 := by omega
            have hb0_hi : 0xF0 + cp / 262144 ≤ 0xF3 := by omega
            have hn1 : ¬(0xF0 + cp / 262144 ≤ 0x7F) := by omega
            have hn2 : ¬(0xF0 + cp / 262144 ≤ 0xDF) := by omega
            have hn3 : ¬(0xF0 + cp / 262144 = 0xE0) := by omega
            have hn4 : ¬(0xF0 + cp / 262144 ≤ 0xEC) := by omega
            have hn5 : ¬(0xF0 + cp / 262144 ≤ 0xEF) := by omega
            have hn6 : ¬(0xF0 + cp / 262144 = 0xED) := by omega
            have hlt : ¬(cp < 262144) := by omega
            have hcp : ((cp / 262144 * 64 + cp / 4096 % 64) * 64 + cp / 64 % 64) * 64 +
                cp % 64 = cp := by omega
            simp [hn1, hn2, hn3, hn4, hn5, hn6, hlt,
                  hb0_lo, hb0_hi, hb1_lo, hb1_hi, hb2_lo, hb2_hi, hb3_lo, hb3_hi, hcp]
          · have hb0 : 0xF0 + cp / 262144 = 0xF4 := by omega
            have hb1_8f : 0x80 + cp / 4096 % 64 ≤ 0x8F := by omega
            have hcp : ((256 + cp / 4096 % 64) * 64 + cp / 64 % 64) * 64 + cp % 64 = cp := by omega
            rw [hb0]
            simp [hb1_lo, hb1_8f, hb2_lo, hb2_hi, hb3_lo, hb3_hi, hcp]

/-- Left inverse: `decodeUtf8 (encodeUtf8 cps) = some cps` for all valid scalar lists. -/
theorem decodeUtf8_encodeUtf8 {cps : List Nat} (hValid : AllUnicodeScalars cps) :
    decodeUtf8 (encodeUtf8 cps) = some cps := by
  induction cps with
  | nil => rfl
  | cons cp rest ih =>
    rw [allUnicodeScalars_cons] at hValid
    rw [encodeUtf8_cons, decodeUtf8_encodeScalar_append hValid.1, ih hValid.2]

/-- Left inverse for the byte-by-byte streaming decoder. -/
theorem streamDecode_encodeUtf8 {cps : List Nat} (hValid : AllUnicodeScalars cps) :
    streamDecode (encodeUtf8 cps) = some cps := by
  rw [streamDecode_eq_decodeUtf8]
  exact decodeUtf8_encodeUtf8 hValid

/-- Right inverse + scalar validity: every successfully decoded byte stream yields
    valid Unicode scalar values (no surrogates, all `≤ 0x10FFFF`) whose canonical
    re-encoding equals the exact original byte stream. -/
theorem decodeUtf8_sound_aux :
    ∀ (n : Nat) (bs cps : List Nat),
      bs.length ≤ n →
      decodeUtf8 bs = some cps →
      AllUnicodeScalars cps ∧ encodeUtf8 cps = bs := by
  intro n
  induction n with
  | zero =>
    intro bs cps hlen hdec
    cases bs with
    | nil =>
      simp [decodeUtf8] at hdec
      subst hdec
      exact ⟨allUnicodeScalars_nil, rfl⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro bs cps hlen hdec
    cases bs with
    | nil =>
      simp [decodeUtf8] at hdec
      subst hdec
      exact ⟨allUnicodeScalars_nil, rfl⟩
    | cons b0 rest =>
      simp only [List.length_cons] at hlen
      unfold decodeUtf8 at hdec
      by_cases h1 : b0 ≤ 0x7F
      · -- 1-byte
        simp only [h1, ↓reduceIte] at hdec
        cases hrest : decodeUtf8 rest with
        | none => rw [hrest] at hdec; cases hdec
        | some restCps =>
          rw [hrest] at hdec
          injection hdec with hcpEq
          subst hcpEq
          rcases ih rest restCps (by omega) hrest with ⟨hRestValid, hRestEnc⟩
          refine ⟨allUnicodeScalars_cons.mpr ⟨⟨by omega, by omega⟩, hRestValid⟩, ?_⟩
          simp [encodeUtf8_cons, encodeScalar, h1, hRestEnc]
      · by_cases h2 : (0xC2 ≤ b0 && b0 ≤ 0xDF) = true
        · -- 2-byte
          simp only [h1, ↓reduceIte, h2] at hdec
          cases rest with
          | nil => cases hdec
          | cons b1 rest' =>
            by_cases hb1 : (0x80 ≤ b1 && b1 ≤ 0xBF) = true
            · simp only [hb1, ↓reduceIte] at hdec
              cases hrest : decodeUtf8 rest' with
              | none => rw [hrest] at hdec; cases hdec
              | some restCps =>
                rw [hrest] at hdec
                injection hdec with hcpEq
                subst hcpEq
                rcases ih rest' restCps (by simp at hlen; omega) hrest with ⟨hRestValid, hRestEnc⟩
                simp only [Bool.and_eq_true, decide_eq_true_eq] at h2 hb1
                let cp := (b0 - 0xC0) * 64 + (b1 - 0x80)
                have hcpValid : IsUnicodeScalar cp := ⟨by omega, by omega⟩
                have henc : encodeScalar cp = [b0, b1] := by
                  unfold encodeScalar
                  have hn1 : ¬(cp ≤ 0x7F) := by omega
                  have hle2 : cp ≤ 0x7FF := by omega
                  simp only [hn1, ↓reduceIte, hle2]
                  have heq0 : 0xC0 + cp / 64 = b0 := by omega
                  have heq1 : 0x80 + cp % 64 = b1 := by omega
                  rw [heq0, heq1]
                refine ⟨allUnicodeScalars_cons.mpr ⟨hcpValid, hRestValid⟩, ?_⟩
                rw [encodeUtf8_cons, henc, hRestEnc]; rfl
            · simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hdec; cases hdec
        · by_cases hE0 : (b0 == 0xE0) = true
          · -- 3-byte E0
            simp only [h1, ↓reduceIte, h2, Bool.false_eq_true, hE0] at hdec
            cases rest with
            | nil => cases hdec
            | cons b1 rest1 =>
              cases rest1 with
              | nil => cases hdec
              | cons b2 rest' =>
                by_cases hcond : ((0xA0 ≤ b1 && b1 ≤ 0xBF) && (0x80 ≤ b2 && b2 ≤ 0xBF)) = true
                · simp only [hcond, ↓reduceIte] at hdec
                  cases hrest : decodeUtf8 rest' with
                  | none => rw [hrest] at hdec; cases hdec
                  | some restCps =>
                    rw [hrest] at hdec
                    injection hdec with hcpEq
                    subst hcpEq
                    rcases ih rest' restCps (by simp at hlen; omega) hrest with ⟨hRestValid, hRestEnc⟩
                    simp only [beq_iff_eq] at hE0
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                    let cp := (b1 - 0x80) * 64 + (b2 - 0x80)
                    have hcpValid : IsUnicodeScalar cp := ⟨by omega, by omega⟩
                    have henc : encodeScalar cp = [b0, b1, b2] := by
                      unfold encodeScalar
                      have hn1 : ¬(cp ≤ 0x7F) := by omega
                      have hn2 : ¬(cp ≤ 0x7FF) := by omega
                      have hle3 : cp ≤ 0xFFFF := by omega
                      simp only [hn1, ↓reduceIte, hn2, hle3]
                      have heq0 : 0xE0 + cp / 4096 = b0 := by omega
                      have heq1 : 0x80 + cp / 64 % 64 = b1 := by omega
                      have heq2 : 0x80 + cp % 64 = b2 := by omega
                      rw [heq0, heq1, heq2]
                    refine ⟨allUnicodeScalars_cons.mpr ⟨hcpValid, hRestValid⟩, ?_⟩
                    rw [encodeUtf8_cons, henc, hRestEnc]; rfl
                · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hdec; cases hdec
          · by_cases h3n : (((0xE1 ≤ b0 && b0 ≤ 0xEC) || (0xEE ≤ b0 && b0 ≤ 0xEF)) = true)
            · -- 3-byte E1..EC or EE..EF
              simp only [h1, ↓reduceIte, h2, Bool.false_eq_true, hE0, h3n] at hdec
              cases rest with
              | nil => cases hdec
              | cons b1 rest1 =>
                cases rest1 with
                | nil => cases hdec
                | cons b2 rest' =>
                  by_cases hcond : ((0x80 ≤ b1 && b1 ≤ 0xBF) && (0x80 ≤ b2 && b2 ≤ 0xBF)) = true
                  · simp only [hcond, ↓reduceIte] at hdec
                    cases hrest : decodeUtf8 rest' with
                    | none => rw [hrest] at hdec; cases hdec
                    | some restCps =>
                      rw [hrest] at hdec
                      injection hdec with hcpEq
                      subst hcpEq
                      rcases ih rest' restCps (by simp at hlen; omega) hrest with ⟨hRestValid, hRestEnc⟩
                      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3n hcond
                      let cp := ((b0 - 0xE0) * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80)
                      have hcpValid : IsUnicodeScalar cp := by
                        rcases h3n with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by omega, by omega⟩
                      have henc : encodeScalar cp = [b0, b1, b2] := by
                        unfold encodeScalar
                        have hn1 : ¬(cp ≤ 0x7F) := by rcases h3n with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
                        have hn2 : ¬(cp ≤ 0x7FF) := by rcases h3n with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
                        have hle3 : cp ≤ 0xFFFF := by rcases h3n with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
                        simp only [hn1, ↓reduceIte, hn2, hle3]
                        have heq0 : 0xE0 + cp / 4096 = b0 := by rcases h3n with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
                        have heq1 : 0x80 + cp / 64 % 64 = b1 := by rcases h3n with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
                        have heq2 : 0x80 + cp % 64 = b2 := by rcases h3n with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
                        rw [heq0, heq1, heq2]
                      refine ⟨allUnicodeScalars_cons.mpr ⟨hcpValid, hRestValid⟩, ?_⟩
                      rw [encodeUtf8_cons, henc, hRestEnc]; rfl
                  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hdec; cases hdec
            · by_cases hED : (b0 == 0xED) = true
              · -- 3-byte ED (surrogate-free: 0xD000..0xD7FF)
                simp only [h1, ↓reduceIte, h2, Bool.false_eq_true, hE0, h3n, hED] at hdec
                cases rest with
                | nil => cases hdec
                | cons b1 rest1 =>
                  cases rest1 with
                  | nil => cases hdec
                  | cons b2 rest' =>
                    by_cases hcond : ((0x80 ≤ b1 && b1 ≤ 0x9F) && (0x80 ≤ b2 && b2 ≤ 0xBF)) = true
                    · simp only [hcond, ↓reduceIte] at hdec
                      cases hrest : decodeUtf8 rest' with
                      | none => rw [hrest] at hdec; cases hdec
                      | some restCps =>
                        rw [hrest] at hdec
                        injection hdec with hcpEq
                        subst hcpEq
                        rcases ih rest' restCps (by simp at hlen; omega) hrest with ⟨hRestValid, hRestEnc⟩
                        simp only [beq_iff_eq] at hED
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                        let cp := (0x0D * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80)
                        have hcpValid : IsUnicodeScalar cp := ⟨by omega, by omega⟩
                        have henc : encodeScalar cp = [b0, b1, b2] := by
                          unfold encodeScalar
                          have hn1 : ¬(cp ≤ 0x7F) := by omega
                          have hn2 : ¬(cp ≤ 0x7FF) := by omega
                          have hle3 : cp ≤ 0xFFFF := by omega
                          simp only [hn1, ↓reduceIte, hn2, hle3]
                          have heq0 : 0xE0 + cp / 4096 = b0 := by omega
                          have heq1 : 0x80 + cp / 64 % 64 = b1 := by omega
                          have heq2 : 0x80 + cp % 64 = b2 := by omega
                          rw [heq0, heq1, heq2]
                        refine ⟨allUnicodeScalars_cons.mpr ⟨hcpValid, hRestValid⟩, ?_⟩
                        rw [encodeUtf8_cons, henc, hRestEnc]; rfl
                    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hdec; cases hdec
              · by_cases hF0 : (b0 == 0xF0) = true
                · -- 4-byte F0 (overlong-free: 0x10000..0x3FFFF)
                  simp only [h1, ↓reduceIte, h2, Bool.false_eq_true, hE0, h3n, hED, hF0] at hdec
                  cases rest with
                  | nil => cases hdec
                  | cons b1 rest1 =>
                    cases rest1 with
                    | nil => cases hdec
                    | cons b2 rest2 =>
                      cases rest2 with
                      | nil => cases hdec
                      | cons b3 rest' =>
                        by_cases hcond : (((0x90 ≤ b1 && b1 ≤ 0xBF) && (0x80 ≤ b2 && b2 ≤ 0xBF)) &&
                            (0x80 ≤ b3 && b3 ≤ 0xBF)) = true
                        · simp only [hcond, ↓reduceIte] at hdec
                          cases hrest : decodeUtf8 rest' with
                          | none => rw [hrest] at hdec; cases hdec
                          | some restCps =>
                            rw [hrest] at hdec
                            injection hdec with hcpEq
                            subst hcpEq
                            rcases ih rest' restCps (by simp at hlen; omega) hrest with ⟨hRestValid, hRestEnc⟩
                            simp only [beq_iff_eq] at hF0
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                            let cp := ((b1 - 0x80) * 64 + (b2 - 0x80)) * 64 + (b3 - 0x80)
                            have hcpValid : IsUnicodeScalar cp := ⟨by omega, by omega⟩
                            have henc : encodeScalar cp = [b0, b1, b2, b3] := by
                              unfold encodeScalar
                              have hn1 : ¬(cp ≤ 0x7F) := by omega
                              have hn2 : ¬(cp ≤ 0x7FF) := by omega
                              have hn3 : ¬(cp ≤ 0xFFFF) := by omega
                              simp only [hn1, ↓reduceIte, hn2, hn3]
                              have heq0 : 0xF0 + cp / 262144 = b0 := by omega
                              have heq1 : 0x80 + cp / 4096 % 64 = b1 := by omega
                              have heq2 : 0x80 + cp / 64 % 64 = b2 := by omega
                              have heq3 : 0x80 + cp % 64 = b3 := by omega
                              rw [heq0, heq1, heq2, heq3]
                            refine ⟨allUnicodeScalars_cons.mpr ⟨hcpValid, hRestValid⟩, ?_⟩
                            rw [encodeUtf8_cons, henc, hRestEnc]; rfl
                        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hdec; cases hdec
                · by_cases h4n : (0xF1 ≤ b0 && b0 ≤ 0xF3) = true
                  · -- 4-byte F1..F3 (0x40000..0xFFFFF)
                    simp only [h1, ↓reduceIte, h2, Bool.false_eq_true, hE0, h3n, hED, hF0, h4n] at hdec
                    cases rest with
                    | nil => cases hdec
                    | cons b1 rest1 =>
                      cases rest1 with
                      | nil => cases hdec
                      | cons b2 rest2 =>
                        cases rest2 with
                        | nil => cases hdec
                        | cons b3 rest' =>
                          by_cases hcond : (((0x80 ≤ b1 && b1 ≤ 0xBF) && (0x80 ≤ b2 && b2 ≤ 0xBF)) &&
                              (0x80 ≤ b3 && b3 ≤ 0xBF)) = true
                          · simp only [hcond, ↓reduceIte] at hdec
                            cases hrest : decodeUtf8 rest' with
                            | none => rw [hrest] at hdec; cases hdec
                            | some restCps =>
                              rw [hrest] at hdec
                              injection hdec with hcpEq
                              subst hcpEq
                              rcases ih rest' restCps (by simp at hlen; omega) hrest with ⟨hRestValid, hRestEnc⟩
                              simp only [Bool.and_eq_true, decide_eq_true_eq] at h4n hcond
                              let cp := (((b0 - 0xF0) * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80)) * 64 + (b3 - 0x80)
                              have hcpValid : IsUnicodeScalar cp := ⟨by omega, by omega⟩
                              have henc : encodeScalar cp = [b0, b1, b2, b3] := by
                                unfold encodeScalar
                                have hn1 : ¬(cp ≤ 0x7F) := by omega
                                have hn2 : ¬(cp ≤ 0x7FF) := by omega
                                have hn3 : ¬(cp ≤ 0xFFFF) := by omega
                                simp only [hn1, ↓reduceIte, hn2, hn3]
                                have heq0 : 0xF0 + cp / 262144 = b0 := by omega
                                have heq1 : 0x80 + cp / 4096 % 64 = b1 := by omega
                                have heq2 : 0x80 + cp / 64 % 64 = b2 := by omega
                                have heq3 : 0x80 + cp % 64 = b3 := by omega
                                rw [heq0, heq1, heq2, heq3]
                              refine ⟨allUnicodeScalars_cons.mpr ⟨hcpValid, hRestValid⟩, ?_⟩
                              rw [encodeUtf8_cons, henc, hRestEnc]; rfl
                          · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hdec; cases hdec
                  · by_cases hF4 : (b0 == 0xF4) = true
                    · -- 4-byte F4 (0x100000..0x10FFFF)
                      simp only [h1, ↓reduceIte, h2, Bool.false_eq_true, hE0, h3n, hED, hF0, h4n, hF4] at hdec
                      cases rest with
                      | nil => cases hdec
                      | cons b1 rest1 =>
                        cases rest1 with
                        | nil => cases hdec
                        | cons b2 rest2 =>
                          cases rest2 with
                          | nil => cases hdec
                          | cons b3 rest' =>
                            by_cases hcond : (((0x80 ≤ b1 && b1 ≤ 0x8F) && (0x80 ≤ b2 && b2 ≤ 0xBF)) &&
                                (0x80 ≤ b3 && b3 ≤ 0xBF)) = true
                            · simp only [hcond, ↓reduceIte] at hdec
                              cases hrest : decodeUtf8 rest' with
                              | none => rw [hrest] at hdec; cases hdec
                              | some restCps =>
                                rw [hrest] at hdec
                                injection hdec with hcpEq
                                subst hcpEq
                                rcases ih rest' restCps (by simp at hlen; omega) hrest with ⟨hRestValid, hRestEnc⟩
                                simp only [beq_iff_eq] at hF4
                                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                                let cp := ((4 * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80)) * 64 + (b3 - 0x80)
                                have hcpValid : IsUnicodeScalar cp := ⟨by omega, by omega⟩
                                have henc : encodeScalar cp = [b0, b1, b2, b3] := by
                                  unfold encodeScalar
                                  have hn1 : ¬(cp ≤ 0x7F) := by omega
                                  have hn2 : ¬(cp ≤ 0x7FF) := by omega
                                  have hn3 : ¬(cp ≤ 0xFFFF) := by omega
                                  simp only [hn1, ↓reduceIte, hn2, hn3]
                                  have heq0 : 0xF0 + cp / 262144 = b0 := by omega
                                  have heq1 : 0x80 + cp / 4096 % 64 = b1 := by omega
                                  have heq2 : 0x80 + cp / 64 % 64 = b2 := by omega
                                  have heq3 : 0x80 + cp % 64 = b3 := by omega
                                  rw [heq0, heq1, heq2, heq3]
                                refine ⟨allUnicodeScalars_cons.mpr ⟨hcpValid, hRestValid⟩, ?_⟩
                                rw [encodeUtf8_cons, henc, hRestEnc]; rfl
                            · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hdec; cases hdec
                    · simp only [h1, ↓reduceIte, h2, Bool.false_eq_true, hE0, h3n, hED, hF0, h4n, hF4] at hdec
                      cases hdec

theorem decodeUtf8_all_valid {bs cps : List Nat} (h : decodeUtf8 bs = some cps) :
    AllUnicodeScalars cps :=
  (decodeUtf8_sound_aux bs.length bs cps (Nat.le_refl _) h).1

theorem encodeUtf8_decodeUtf8 {bs cps : List Nat} (h : decodeUtf8 bs = some cps) :
    encodeUtf8 cps = bs :=
  (decodeUtf8_sound_aux bs.length bs cps (Nat.le_refl _) h).2

theorem streamDecode_all_valid {bs cps : List Nat} (h : streamDecode bs = some cps) :
    AllUnicodeScalars cps := by
  rw [streamDecode_eq_decodeUtf8] at h
  exact decodeUtf8_all_valid h

theorem encodeUtf8_streamDecode {bs cps : List Nat} (h : streamDecode bs = some cps) :
    encodeUtf8 cps = bs := by
  rw [streamDecode_eq_decodeUtf8] at h
  exact encodeUtf8_decodeUtf8 h

/-- Canonical UTF-8 encoding is strictly injective on valid Unicode scalar sequences. -/
theorem encodeUtf8_injective {s1 s2 : List Nat}
    (h1 : AllUnicodeScalars s1) (h2 : AllUnicodeScalars s2)
    (heq : encodeUtf8 s1 = encodeUtf8 s2) : s1 = s2 := by
  have hd1 := decodeUtf8_encodeUtf8 h1
  have hd2 := decodeUtf8_encodeUtf8 h2
  rw [heq] at hd1
  rw [hd1] at hd2
  injection hd2

/-- UTF-8 decoding is strictly injective on accepted byte streams. -/
theorem decodeUtf8_injective {b1 b2 cps : List Nat}
    (h1 : decodeUtf8 b1 = some cps) (h2 : decodeUtf8 b2 = some cps) : b1 = b2 := by
  rw [← encodeUtf8_decodeUtf8 h1, encodeUtf8_decodeUtf8 h2]

/-- Exact characterization: a byte stream is accepted by the RFC 3629 DFA iff it is
    the canonical UTF-8 encoding of a unique valid Unicode scalar value sequence. -/
theorem dfaAccepts_iff_exists_unique_scalars (bs : List Nat) :
    dfaAccepts bs = true ↔
      ∃ cps, AllUnicodeScalars cps ∧ encodeUtf8 cps = bs ∧
        ∀ cps', AllUnicodeScalars cps' → encodeUtf8 cps' = bs → cps' = cps := by
  constructor
  · intro hacc
    rw [dfaAccepts_iff_decodeUtf8_isSome] at hacc
    cases hdec : decodeUtf8 bs with
    | none => rw [hdec] at hacc; cases hacc
    | some cps =>
      refine ⟨cps, decodeUtf8_all_valid hdec, encodeUtf8_decodeUtf8 hdec, ?_⟩
      intro cps' hValid' hEnc'
      exact encodeUtf8_injective hValid' (decodeUtf8_all_valid hdec)
        (hEnc'.trans (encodeUtf8_decodeUtf8 hdec).symm)
  · rintro ⟨cps, hValid, hEnc, _⟩
    rw [← hEnc]
    exact encodeUtf8_dfaAccepts hValid

/-- Subtype of valid Unicode scalar value sequences. -/
abbrev ValidScalarSeq := { cps : List Nat // AllUnicodeScalars cps }

/-- Subtype of DFA-accepted UTF-8 byte streams. -/
abbrev ValidUtf8Bytes := { bs : List Nat // dfaAccepts bs = true }

/-- Forward map of the UTF-8 bijection: `ValidScalarSeq → ValidUtf8Bytes`. -/
def utf8EncodeBiject (s : ValidScalarSeq) : ValidUtf8Bytes :=
  ⟨encodeUtf8 s.1, encodeUtf8_dfaAccepts s.2⟩

/-- Inverse map of the UTF-8 bijection: `ValidUtf8Bytes → ValidScalarSeq`. -/
def utf8DecodeBiject (b : ValidUtf8Bytes) : ValidScalarSeq :=
  match h : streamDecode b.1 with
  | some cps => ⟨cps, streamDecode_all_valid h⟩
  | none =>
      False.elim (by
        have hsome := (dfaAccepts_iff_streamDecode_isSome b.1).mp b.2
        rw [h] at hsome
        cases hsome)

theorem utf8_bijection_left_inv (s : ValidScalarSeq) :
    utf8DecodeBiject (utf8EncodeBiject s) = s := by
  apply Subtype.ext
  unfold utf8DecodeBiject utf8EncodeBiject
  have h := streamDecode_encodeUtf8 s.2
  split
  · rename_i cps h'
    rw [h] at h'
    injection h' with eq'
    exact eq'.symm
  · rename_i h'
    rw [h] at h'
    cases h'

theorem utf8_bijection_right_inv (b : ValidUtf8Bytes) :
    utf8EncodeBiject (utf8DecodeBiject b) = b := by
  apply Subtype.ext
  unfold utf8EncodeBiject utf8DecodeBiject
  split
  · rename_i cps h
    exact encodeUtf8_streamDecode h
  · rename_i h
    have hsome := (dfaAccepts_iff_streamDecode_isSome b.1).mp b.2
    rw [h] at hsome
    cases hsome

-- ============================================================================
-- Section 6: Universal Overlong, Surrogate, & Out-of-Range Rejection Theorems
-- ============================================================================

/-- Any 2-byte overlong lead byte (`0xC0..0xC1`) at a code-point boundary is rejected. -/
theorem dfa_rejects_overlong_2byte {b0 : Nat} (hlo : 0xC0 ≤ b0) (hhi : b0 ≤ 0xC1)
    (rest : List Nat) : dfaAccepts (b0 :: rest) = false := by
  have hstep : dfaStep .accept b0 = .reject := by
    unfold dfaStep
    have hn1 : ¬(b0 ≤ 0x7F) := by omega
    have hn2 : ¬(0xC2 ≤ b0) := by omega
    have hn3 : ¬(b0 = 0xE0) := by omega
    have hn4 : ¬(0xE1 ≤ b0) := by omega
    have hn5 : ¬(0xEE ≤ b0) := by omega
    have hn6 : ¬(b0 = 0xED) := by omega
    have hn7 : ¬(b0 = 0xF0) := by omega
    have hn8 : ¬(0xF1 ≤ b0) := by omega
    have hn9 : ¬(b0 = 0xF4) := by omega
    simp [hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9]
  unfold dfaAccepts
  rw [dfaRun_cons, hstep, dfaRun_reject]
  rfl

/-- Any 3-byte overlong sequence (`0xE0` followed by `b1 < 0xA0`) is rejected. -/
theorem dfa_rejects_overlong_3byte {b1 : Nat} (h : b1 < 0xA0) (rest : List Nat) :
    dfaAccepts (0xE0 :: b1 :: rest) = false := by
  have hstep0 : dfaStep .accept 0xE0 = .expect2E0 := rfl
  have hstep1 : dfaStep .expect2E0 b1 = .reject := by
    unfold dfaStep
    have hn : ¬(0xA0 ≤ b1) := by omega
    simp [hn]
  unfold dfaAccepts
  rw [dfaRun_cons, hstep0, dfaRun_cons, hstep1, dfaRun_reject]
  rfl

/-- Any UTF-16 surrogate sequence (`0xED` followed by `b1 ≥ 0xA0`, covering U+D800..U+DFFF)
    is strictly rejected by the DFA. -/
theorem dfa_rejects_utf16_surrogate_bytes {b1 : Nat} (h : 0xA0 ≤ b1) (rest : List Nat) :
    dfaAccepts (0xED :: b1 :: rest) = false := by
  have hstep0 : dfaStep .accept 0xED = .expect2ED := rfl
  have hstep1 : dfaStep .expect2ED b1 = .reject := by
    unfold dfaStep
    have hn : ¬(b1 ≤ 0x9F) := by omega
    simp [hn]
  unfold dfaAccepts
  rw [dfaRun_cons, hstep0, dfaRun_cons, hstep1, dfaRun_reject]
  rfl

/-- Semantic surrogate rejection: encoding ANY UTF-16 surrogate `cp ∈ [0xD800, 0xDFFF]`
    produces a 3-byte sequence rejected by the DFA. -/
theorem dfa_rejects_all_utf16_surrogates {cp : Nat} (hlo : 0xD800 ≤ cp) (hhi : cp ≤ 0xDFFF) :
    dfaAccepts (encodeScalar cp) = false := by
  unfold encodeScalar
  have hn1 : ¬(cp ≤ 0x7F) := by omega
  have hn2 : ¬(cp ≤ 0x7FF) := by omega
  have hle3 : cp ≤ 0xFFFF := by omega
  simp only [hn1, ↓reduceIte, hn2, hle3]
  have hb0 : 0xE0 + cp / 4096 = 0xED := by omega
  have hb1 : 0xA0 ≤ 0x80 + cp / 64 % 64 := by omega
  rw [hb0]
  exact dfa_rejects_utf16_surrogate_bytes hb1 [0x80 + cp % 64]

/-- Any 4-byte overlong sequence (`0xF0` followed by `b1 < 0x90`) is rejected. -/
theorem dfa_rejects_overlong_4byte {b1 : Nat} (h : b1 < 0x90) (rest : List Nat) :
    dfaAccepts (0xF0 :: b1 :: rest) = false := by
  have hstep0 : dfaStep .accept 0xF0 = .expect3F0 := rfl
  have hstep1 : dfaStep .expect3F0 b1 = .reject := by
    unfold dfaStep
    have hn : ¬(0x90 ≤ b1) := by omega
    simp [hn]
  unfold dfaAccepts
  rw [dfaRun_cons, hstep0, dfaRun_cons, hstep1, dfaRun_reject]
  rfl

/-- Any sequence above `U+10FFFF` starting with `0xF4` and `b1 ≥ 0x90` is rejected. -/
theorem dfa_rejects_above_10ffff_f4 {b1 : Nat} (h : 0x90 ≤ b1) (rest : List Nat) :
    dfaAccepts (0xF4 :: b1 :: rest) = false := by
  have hstep0 : dfaStep .accept 0xF4 = .expect3F4 := rfl
  have hstep1 : dfaStep .expect3F4 b1 = .reject := by
    unfold dfaStep
    have hn : ¬(b1 ≤ 0x8F) := by omega
    simp [hn]
  unfold dfaAccepts
  rw [dfaRun_cons, hstep0, dfaRun_cons, hstep1, dfaRun_reject]
  rfl

/-- Any lead byte `≥ 0xF5` (including `0xF5..0xFF` and non-bytes `≥ 256`) is rejected. -/
theorem dfa_rejects_lead_ge_f5 {b0 : Nat} (h : 0xF5 ≤ b0) (rest : List Nat) :
    dfaAccepts (b0 :: rest) = false := by
  have hstep : dfaStep .accept b0 = .reject := by
    unfold dfaStep
    have hn1 : ¬(b0 ≤ 0x7F) := by omega
    have hn2 : ¬(b0 ≤ 0xDF) := by omega
    have hn3 : ¬(b0 = 0xE0) := by omega
    have hn4 : ¬(b0 ≤ 0xEC) := by omega
    have hn5 : ¬(b0 ≤ 0xEF) := by omega
    have hn6 : ¬(b0 = 0xED) := by omega
    have hn7 : ¬(b0 = 0xF0) := by omega
    have hn8 : ¬(b0 ≤ 0xF3) := by omega
    have hn9 : ¬(b0 = 0xF4) := by omega
    simp [hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9]
  unfold dfaAccepts
  rw [dfaRun_cons, hstep, dfaRun_reject]
  rfl

/-- Any orphan continuation byte (`0x80..0xBF`) at a code-point boundary is rejected. -/
theorem dfa_rejects_orphan_continuation {b0 : Nat} (hlo : 0x80 ≤ b0) (hhi : b0 ≤ 0xBF)
    (rest : List Nat) : dfaAccepts (b0 :: rest) = false := by
  have hstep : dfaStep .accept b0 = .reject := by
    unfold dfaStep
    have hn1 : ¬(b0 ≤ 0x7F) := by omega
    have hn2 : ¬(0xC2 ≤ b0) := by omega
    have hn3 : ¬(b0 = 0xE0) := by omega
    have hn4 : ¬(0xE1 ≤ b0) := by omega
    have hn5 : ¬(0xEE ≤ b0) := by omega
    have hn6 : ¬(b0 = 0xED) := by omega
    have hn7 : ¬(b0 = 0xF0) := by omega
    have hn8 : ¬(0xF1 ≤ b0) := by omega
    have hn9 : ¬(b0 = 0xF4) := by omega
    simp [hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9]
  unfold dfaAccepts
  rw [dfaRun_cons, hstep, dfaRun_reject]
  rfl

/-- Semantic over-max rejection: encoding ANY code point `cp > 0x10FFFF` is rejected. -/
theorem dfa_rejects_all_above_10ffff {cp : Nat} (h : 0x10FFFF < cp) :
    dfaAccepts (encodeScalar cp) = false := by
  unfold encodeScalar
  have hn1 : ¬(cp ≤ 0x7F) := by omega
  have hn2 : ¬(cp ≤ 0x7FF) := by omega
  have hn3 : ¬(cp ≤ 0xFFFF) := by omega
  simp only [hn1, ↓reduceIte, hn2, hn3]
  by_cases hF4 : cp ≤ 0x13FFFF
  · have hb0 : 0xF0 + cp / 262144 = 0xF4 := by omega
    have hb1 : 0x90 ≤ 0x80 + cp / 4096 % 64 := by omega
    rw [hb0]
    exact dfa_rejects_above_10ffff_f4 hb1 [0x80 + cp / 64 % 64, 0x80 + cp % 64]
  · have hb0 : 0xF5 ≤ 0xF0 + cp / 262144 := by omega
    exact dfa_rejects_lead_ge_f5 hb0 [0x80 + cp / 4096 % 64, 0x80 + cp / 64 % 64, 0x80 + cp % 64]

/-- Raw bit-level UTF-8 decoder WITHOUT overlong, surrogate, or max-scalar checks.
    Used to prove that the RFC 3629 DFA rejects every non-canonical encoding. -/
def rawBitDecodeOne : List Nat → Option Nat
  | [b0] =>
      if b0 ≤ 0x7F then some b0 else none
  | [b0, b1] =>
      if (0xC0 ≤ b0 && b0 ≤ 0xDF) && (0x80 ≤ b1 && b1 ≤ 0xBF) then
        some ((b0 - 0xC0) * 64 + (b1 - 0x80))
      else none
  | [b0, b1, b2] =>
      if (0xE0 ≤ b0 && b0 ≤ 0xEF) && (0x80 ≤ b1 && b1 ≤ 0xBF) && (0x80 ≤ b2 && b2 ≤ 0xBF) then
        some (((b0 - 0xE0) * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80))
      else none
  | [b0, b1, b2, b3] =>
      if (0xF0 ≤ b0 && b0 ≤ 0xF7) && (0x80 ≤ b1 && b1 ≤ 0xBF) &&
         (0x80 ≤ b2 && b2 ≤ 0xBF) && (0x80 ≤ b3 && b3 ≤ 0xBF) then
        some ((((b0 - 0xF0) * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80)) * 64 + (b3 - 0x80))
      else none
  | _ => none

/-- Non-canonical / overlong rejection: if a single raw UTF-8 sequence decodes to `cp`
    under raw bit extraction, then the RFC 3629 DFA accepts it if and only if `cp` is
    a valid Unicode scalar value AND `bs` is its unique canonical encoding `encodeScalar cp`. -/
theorem dfa_accepts_rawBitDecodeOne_iff {bs : List Nat} {cp : Nat}
    (hraw : rawBitDecodeOne bs = some cp) :
    dfaAccepts bs = true ↔ IsUnicodeScalar cp ∧ bs = encodeScalar cp := by
  constructor
  · intro hacc
    cases bs with
    | nil => cases hraw
    | cons b0 r1 =>
      cases r1 with
      | nil =>
        simp only [rawBitDecodeOne] at hraw
        split at hraw
        · rename_i hle
          injection hraw with hcp; subst hcp
          exact ⟨⟨by omega, by omega⟩, by unfold encodeScalar; simp [hle]⟩
        · cases hraw
      | cons b1 r2 =>
        cases r2 with
        | nil =>
          simp only [rawBitDecodeOne] at hraw
          split at hraw
          · rename_i hcond
            injection hraw with hcp; subst hcp
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            by_cases hov : b0 ≤ 0xC1
            · have hrej := dfa_rejects_overlong_2byte hcond.1.1 hov [b1]
              rw [hrej] at hacc; cases hacc
            · have hValid : IsUnicodeScalar ((b0 - 0xC0) * 64 + (b1 - 0x80)) :=
                ⟨by omega, by omega⟩
              refine ⟨hValid, ?_⟩
              unfold encodeScalar
              have hn1 : ¬((b0 - 0xC0) * 64 + (b1 - 0x80) ≤ 0x7F) := by omega
              have hle2 : (b0 - 0xC0) * 64 + (b1 - 0x80) ≤ 0x7FF := by omega
              simp only [hn1, ↓reduceIte, hle2]
              have e0 : 0xC0 + ((b0 - 0xC0) * 64 + (b1 - 0x80)) / 64 = b0 := by omega
              have e1 : 0x80 + ((b0 - 0xC0) * 64 + (b1 - 0x80)) % 64 = b1 := by omega
              rw [e0, e1]
          · cases hraw
        | cons b2 r3 =>
          cases r3 with
          | nil =>
            simp only [rawBitDecodeOne] at hraw
            split at hraw
            · rename_i hcond
              injection hraw with hcp; subst hcp
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              by_cases hE0 : b0 = 0xE0 ∧ b1 < 0xA0
              · rw [hE0.1] at hacc
                have hrej := dfa_rejects_overlong_3byte hE0.2 [b2]
                rw [hrej] at hacc; cases hacc
              · by_cases hED : b0 = 0xED ∧ 0xA0 ≤ b1
                · rw [hED.1] at hacc
                  have hrej := dfa_rejects_utf16_surrogate_bytes hED.2 [b2]
                  rw [hrej] at hacc; cases hacc
                · let cpv := ((b0 - 0xE0) * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80)
                  have hValid : IsUnicodeScalar cpv := ⟨by omega, by omega⟩
                  refine ⟨hValid, ?_⟩
                  change [b0, b1, b2] = encodeScalar cpv
                  unfold encodeScalar
                  have hn1 : ¬(cpv ≤ 0x7F) := by omega
                  have hn2 : ¬(cpv ≤ 0x7FF) := by omega
                  have hle3 : cpv ≤ 0xFFFF := by omega
                  simp only [hn1, ↓reduceIte, hn2, hle3]
                  have e0 : 0xE0 + cpv / 4096 = b0 := by omega
                  have e1 : 0x80 + cpv / 64 % 64 = b1 := by omega
                  have e2 : 0x80 + cpv % 64 = b2 := by omega
                  rw [e0, e1, e2]
            · cases hraw
          | cons b3 r4 =>
            cases r4 with
            | nil =>
              simp only [rawBitDecodeOne] at hraw
              split at hraw
              · rename_i hcond
                injection hraw with hcp; subst hcp
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                by_cases hF0 : b0 = 0xF0 ∧ b1 < 0x90
                · rw [hF0.1] at hacc
                  have hrej := dfa_rejects_overlong_4byte hF0.2 [b2, b3]
                  rw [hrej] at hacc; cases hacc
                · by_cases hF4 : b0 = 0xF4 ∧ 0x90 ≤ b1
                  · rw [hF4.1] at hacc
                    have hrej := dfa_rejects_above_10ffff_f4 hF4.2 [b2, b3]
                    rw [hrej] at hacc; cases hacc
                  · by_cases hF5 : 0xF5 ≤ b0
                    · have hrej := dfa_rejects_lead_ge_f5 hF5 [b1, b2, b3]
                      rw [hrej] at hacc; cases hacc
                    · let cpv := (((b0 - 0xF0) * 64 + (b1 - 0x80)) * 64 + (b2 - 0x80)) * 64 + (b3 - 0x80)
                      have hValid : IsUnicodeScalar cpv := ⟨by omega, by omega⟩
                      refine ⟨hValid, ?_⟩
                      change [b0, b1, b2, b3] = encodeScalar cpv
                      unfold encodeScalar
                      have hn1 : ¬(cpv ≤ 0x7F) := by omega
                      have hn2 : ¬(cpv ≤ 0x7FF) := by omega
                      have hn3 : ¬(cpv ≤ 0xFFFF) := by omega
                      simp only [hn1, ↓reduceIte, hn2, hn3]
                      have e0 : 0xF0 + cpv / 262144 = b0 := by omega
                      have e1 : 0x80 + cpv / 4096 % 64 = b1 := by omega
                      have e2 : 0x80 + cpv / 64 % 64 = b2 := by omega
                      have e3 : 0x80 + cpv % 64 = b3 := by omega
                      rw [e0, e1, e2, e3]
              · cases hraw
            | cons _ _ => cases hraw
  · rintro ⟨hValid, hEq⟩
    rw [hEq]
    exact encodeScalar_dfaAccepts hValid

-- ============================================================================
-- Section 7: Negative-Control Refutations & Boundary Witnesses
-- ============================================================================

/-- Naive buggy UTF-8 DFA that omits overlong, surrogate, and `U+10FFFF` guards
    (only checks lead-byte prefix bits and `0x80..0xBF` continuation counts). -/
def naiveDfaStep (st : DfaState) (b : Nat) : DfaState :=
  match st with
  | .accept =>
      if b ≤ 0x7F then .accept
      else if 0xC0 ≤ b && b ≤ 0xDF then .expect1
      else if 0xE0 ≤ b && b ≤ 0xEF then .expect2
      else if 0xF0 ≤ b && b ≤ 0xF7 then .expect3
      else .reject
  | .expect1 => if 0x80 ≤ b && b ≤ 0xBF then .accept else .reject
  | .expect2 => if 0x80 ≤ b && b ≤ 0xBF then .expect1 else .reject
  | .expect3 => if 0x80 ≤ b && b ≤ 0xBF then .expect2 else .reject
  | _ => .reject

def naiveDfaAccepts (bs : List Nat) : Bool :=
  bs.foldl naiveDfaStep .accept == .accept

/-- Negative-Control Refutation 1: Overlong 2-byte NUL (`0xC0 0x80`) is rejected by
    our RFC 3629 DFA (and decoder), whereas the naive DFA falsely accepts it and
    breaks injectivity with canonical NUL (`[0x00]`). -/
theorem refute_overlong_2byte_nul :
    dfaAccepts [0xC0, 0x80] = false ∧
    streamDecode [0xC0, 0x80] = none ∧
    naiveDfaAccepts [0xC0, 0x80] = true ∧
    rawBitDecodeOne [0xC0, 0x80] = rawBitDecodeOne [0x00] := by
  decide

/-- Negative-Control Refutation 2: Overlong 3-byte ASCII slash (`0xE0 0x80 0xAF`,
    classic path-traversal smuggling vector for `'/'` U+002F) is rejected by our
    RFC 3629 DFA, whereas the naive DFA falsely accepts it. -/
theorem refute_overlong_3byte_slash :
    dfaAccepts [0xE0, 0x80, 0xAF] = false ∧
    streamDecode [0xE0, 0x80, 0xAF] = none ∧
    naiveDfaAccepts [0xE0, 0x80, 0xAF] = true ∧
    rawBitDecodeOne [0xE0, 0x80, 0xAF] = some 0x2F := by
  decide

/-- Negative-Control Refutation 3: Overlong 4-byte encodings (`0xF0 0x80 0x80 0x80`
    for NUL and `0xF0 0x8F 0xBF 0xBF` for U+FFFF) are rejected by our RFC 3629 DFA,
    whereas the naive DFA falsely accepts both. -/
theorem refute_overlong_4byte_encodings :
    dfaAccepts [0xF0, 0x80, 0x80, 0x80] = false ∧
    dfaAccepts [0xF0, 0x8F, 0xBF, 0xBF] = false ∧
    naiveDfaAccepts [0xF0, 0x80, 0x80, 0x80] = true ∧
    naiveDfaAccepts [0xF0, 0x8F, 0xBF, 0xBF] = true := by
  decide

/-- Negative-Control Refutation 4: UTF-16 surrogates (`U+D800` = `0xED 0xA0 0x80`
    and `U+DFFF` = `0xED 0xBF 0xBF`) are strictly rejected by our RFC 3629 DFA,
    whereas the naive DFA falsely accepts both. -/
theorem refute_utf16_surrogates :
    dfaAccepts [0xED, 0xA0, 0x80] = false ∧
    dfaAccepts [0xED, 0xBF, 0xBF] = false ∧
    streamDecode [0xED, 0xA0, 0x80] = none ∧
    streamDecode [0xED, 0xBF, 0xBF] = none ∧
    naiveDfaAccepts [0xED, 0xA0, 0x80] = true ∧
    naiveDfaAccepts [0xED, 0xBF, 0xBF] = true := by
  decide

/-- Negative-Control Refutation 5: Code points beyond `U+10FFFF` (`0xF4 0x90 0x80 0x80`
    = U+110000 and `0xF5 0x80 0x80 0x80`) are rejected by our RFC 3629 DFA, whereas
    the naive DFA falsely accepts both. -/
theorem refute_beyond_unicode_max :
    dfaAccepts [0xF4, 0x90, 0x80, 0x80] = false ∧
    dfaAccepts [0xF5, 0x80, 0x80, 0x80] = false ∧
    naiveDfaAccepts [0xF4, 0x90, 0x80, 0x80] = true ∧
    naiveDfaAccepts [0xF5, 0x80, 0x80, 0x80] = true := by
  decide

/-- Negative-Control Refutation 6: Truncated multi-byte sequence (`[0xE2, 0x82]`,
    missing final byte of `'€'` U+20AC) and orphan continuation byte (`[0x80]`) are
    rejected, while the complete sequence `[0xE2, 0x82, 0xAC]` decodes to `[0x20AC]`. -/
theorem refute_truncated_and_orphan_continuation :
    dfaAccepts [0xE2, 0x82] = false ∧
    dfaAccepts [0x80] = false ∧
    streamDecode [0xE2, 0x82] = none ∧
    streamDecode [0x80] = none ∧
    dfaAccepts [0xE2, 0x82, 0xAC] = true ∧
    streamDecode [0xE2, 0x82, 0xAC] = some [0x20AC] := by
  decide

/-- Positive boundary witnesses covering all 10 RFC 3629 band endpoints:
    U+0000, U+007F, U+0080, U+07FF, U+0800, U+D7FF, U+E000, U+FFFF, U+10000, U+10FFFF. -/
theorem rfc3629_boundary_endpoints_valid :
    streamDecode [0x00] = some [0x0000] ∧
    streamDecode [0x7F] = some [0x007F] ∧
    streamDecode [0xC2, 0x80] = some [0x0080] ∧
    streamDecode [0xDF, 0xBF] = some [0x07FF] ∧
    streamDecode [0xE0, 0xA0, 0x80] = some [0x0800] ∧
    streamDecode [0xED, 0x9F, 0xBF] = some [0xD7FF] ∧
    streamDecode [0xEE, 0x80, 0x80] = some [0xE000] ∧
    streamDecode [0xEF, 0xBF, 0xBF] = some [0xFFFF] ∧
    streamDecode [0xF0, 0x90, 0x80, 0x80] = some [0x10000] ∧
    streamDecode [0xF4, 0x8F, 0xBF, 0xBF] = some [0x10FFFF] := by
  decide

-- ============================================================================
-- Section 8: Master Soundness Theorem
-- ============================================================================

/-- Master zero-trust soundness theorem for RFC 3629 UTF-8 byte-stream DFA validation
    and bijection with valid Unicode scalar value sequences. -/
theorem master_utf8_dfa_validation_bijection_soundness :
    -- 1. Exact bijection between valid Unicode scalar sequences and DFA-accepted byte streams
    (∀ s : ValidScalarSeq, utf8DecodeBiject (utf8EncodeBiject s) = s) ∧
    (∀ b : ValidUtf8Bytes, utf8EncodeBiject (utf8DecodeBiject b) = b) ∧
    -- 2. DFA acceptance iff unique canonical encoding of valid scalars
    (∀ bs : List Nat,
      dfaAccepts bs = true ↔
        ∃ cps, AllUnicodeScalars cps ∧ encodeUtf8 cps = bs ∧
          ∀ cps', AllUnicodeScalars cps' → encodeUtf8 cps' = bs → cps' = cps) ∧
    -- 3. Lockstep streaming decoder = structural decoder & chunk-boundary invariance
    (∀ bs : List Nat, streamDecode bs = decodeUtf8 bs) ∧
    (∀ chunks : List (List Nat),
      (chunks.foldl dfaRun .accept == .accept) = dfaAccepts chunks.flatten) ∧
    -- 4. Universal rejection of overlong encodings, UTF-16 surrogates, and > U+10FFFF
    (∀ b0 rest, 0xC0 ≤ b0 → b0 ≤ 0xC1 → dfaAccepts (b0 :: rest) = false) ∧
    (∀ b1 rest, b1 < 0xA0 → dfaAccepts (0xE0 :: b1 :: rest) = false) ∧
    (∀ b1 rest, b1 < 0x90 → dfaAccepts (0xF0 :: b1 :: rest) = false) ∧
    (∀ cp, 0xD800 ≤ cp → cp ≤ 0xDFFF → dfaAccepts (encodeScalar cp) = false) ∧
    (∀ cp, 0x10FFFF < cp → dfaAccepts (encodeScalar cp) = false) ∧
    -- 5. Single-sequence non-canonical rejection characterization
    (∀ bs cp, rawBitDecodeOne bs = some cp →
      (dfaAccepts bs = true ↔ IsUnicodeScalar cp ∧ bs = encodeScalar cp)) ∧
    -- 6. Concrete negative-control refutations against naive DFA
    (dfaAccepts [0xC0, 0x80] = false ∧ naiveDfaAccepts [0xC0, 0x80] = true) ∧
    (dfaAccepts [0xE0, 0x80, 0xAF] = false ∧ naiveDfaAccepts [0xE0, 0x80, 0xAF] = true) ∧
    (dfaAccepts [0xED, 0xA0, 0x80] = false ∧ naiveDfaAccepts [0xED, 0xA0, 0x80] = true) ∧
    (dfaAccepts [0xF4, 0x90, 0x80, 0x80] = false ∧ naiveDfaAccepts [0xF4, 0x90, 0x80, 0x80] = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact utf8_bijection_left_inv
  · exact utf8_bijection_right_inv
  · exact dfaAccepts_iff_exists_unique_scalars
  · exact streamDecode_eq_decodeUtf8
  · exact dfaAccepts_chunks_invariant
  · intro b0 rest hlo hhi; exact dfa_rejects_overlong_2byte hlo hhi rest
  · intro b1 rest h; exact dfa_rejects_overlong_3byte h rest
  · intro b1 rest h; exact dfa_rejects_overlong_4byte h rest
  · intro cp hlo hhi; exact dfa_rejects_all_utf16_surrogates hlo hhi
  · intro cp h; exact dfa_rejects_all_above_10ffff h
  · intro bs cp hraw; exact dfa_accepts_rawBitDecodeOne_iff hraw
  · exact ⟨refute_overlong_2byte_nul.1, refute_overlong_2byte_nul.2.2.1⟩
  · exact ⟨refute_overlong_3byte_slash.1, refute_overlong_3byte_slash.2.2.1⟩
  · exact ⟨refute_utf16_surrogates.1, refute_utf16_surrogates.2.2.2.2.1⟩
  · exact ⟨refute_beyond_unicode_max.1, refute_beyond_unicode_max.2.2.1⟩

end ZedVerify.Utf8DfaValidationBijectionSound

#print axioms ZedVerify.Utf8DfaValidationBijectionSound.master_utf8_dfa_validation_bijection_soundness
