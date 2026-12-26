/-
  Wave 92 — Formal Zero-Trust Lean 4 Mechanized Proof (`w92_lean_07_dwarf5_uleb128`)
  Repository: ZedPL/zedc
  Module: verify/lean/w92/Dwarf5Uleb128Sleb128RoundtripSound.lean

  Bijective Roundtrip Soundness of DWARF5 ULEB128 and SLEB128 Variable-Length
  Integer Encoding and Decoding:

    1. Byte Model, Framing & Prefix-Freeness:
         - Byte bounds (`b < 256`), continuation bit (`128 ≤ b`), low 7-bit payload,
           and SLEB128 sign bit (`64 ≤ b % 128`).
         - `IsWellFormedLeb` framing predicate (non-empty, all non-final bytes have
           MSB = 1, final byte has MSB = 0) and self-delimiting prefix-freeness:
           `IsWellFormedLeb xs → IsWellFormedLeb (xs ++ ys) → ys = []`.
    2. DWARF5 ULEB128 Codec, Canonicality & Bijection:
         - `encodeUleb : Nat → List Nat`, streaming `decodeUlebStream`, and exact
           `decodeUleb : List Nat → Option Nat`.
         - `IsCanonicalUleb` (well-formed with no redundant trailing `0x00` byte).
         - Stream framing roundtrip `decodeUlebStream (encodeUleb n ++ tail) = some (n, tail)`.
         - Exact left-inverse `decodeUleb (encodeUleb n) = some n`, injectivity,
           and right-inverse `encodeUleb n = bs` for every canonical `bs`.
         - Full bijection theorem between `Nat` and `{ bs // IsCanonicalUleb bs }`.
         - Exact byte-length capacity theorem `(encodeUleb n).length ≤ k ↔ n < 128 ^ k`,
           with DWARF5 32-bit (`≤ 5` bytes) and 64-bit (`≤ 10` bytes) corollaries.
         - Padded (non-canonical) ULEB128 value-preservation theorem.
    3. DWARF5 SLEB128 Codec, Canonicality & Bijection:
         - `encodeSleb : Int → List Nat` using two's-complement Euclidean division
           by 128 (`z / 128`, `z % 128`), streaming `decodeSlebStream` with sign
           extension, and exact `decodeSleb : List Nat → Option Int`.
         - `IsCanonicalSleb` (well-formed with no redundant `0x00` / `0x7f` sign-extension
           byte).
         - Stream framing roundtrip `decodeSlebStream (encodeSleb z ++ tail) = some (z, tail)`.
         - Exact left-inverse `decodeSleb (encodeSleb z) = some z`, injectivity,
           and right-inverse `encodeSleb z = bs` for every canonical `bs`.
         - Full bijection theorem between `Int` and `{ bs // IsCanonicalSleb bs }`.
         - Exact byte-length capacity theorem
           `(encodeSleb z).length ≤ k ↔ -(64 * 128^(k-1)) ≤ z ∧ z < 64 * 128^(k-1)`,
           with DWARF5 32-bit (`≤ 5` bytes) and 64-bit (`≤ 10` bytes) corollaries.
         - Non-negative ULEB128 / SLEB128 agreement on `[0, 63]`.
    4. DWARF5 Multi-Field Concatenated Record & Stream Roundtrip:
         - Heterogeneous mixed ULEB128/SLEB128 DWARF5 record framing (`.debug_line`,
           `.debug_abbrev`, `.eh_frame` / `.debug_frame`) with exact tail preservation.
    5. Bounded 64-Bit DWARF5 Codecs (Iterative Fuel-Bounded Encoders & Max-Byte Decoders):
         - Structurally recursive `encodeUlebFuel` / `encodeSlebFuel` (matching Zed's
           bounded iterative LEB128 encoder) proved equal to `encodeUleb` / `encodeSleb`
           for all values within capacity (`encodeUleb64` for `u64`, `encodeSleb64` for `i64`).
         - `decodeUlebBounded` and `decodeSlebBounded` enforcing 10-byte 64-bit limits,
           proving completeness for all 64-bit integers and safe rejection of overlong inputs.
    6. Concrete Executable Witnesses (verified via `decide` / `rfl`):
         - Complete DWARF5 Section 7.6 Table 7.22 (ULEB128) and Table 7.23 (SLEB128)
           test vectors, 32-bit / 64-bit boundaries, and mixed multi-field records.
    7. Eight Negative Counterexample Theorems:
         - Truncated LEB128 streams, out-of-range bytes (`≥ 256`), non-canonical
           overlong ULEB128, non-canonical positive and negative SLEB128, ULEB/SLEB
           sign-bit confusion on `64`, missing sign extension on negative SLEB128,
           and overlong 11-byte stream rejection under the 10-byte 64-bit guard.

  Zero external imports (pure core Lean 4 only), zero `sorry`, zero `admit`,
  zero `axiom`, zero `unsafe`, zero `partial`, zero `native_decide`.
-/

namespace ZedVerify.W92.Dwarf5Uleb128Sleb128RoundtripSound

/-! ## Part 1: Byte Model, Framing Predicates & Prefix-Freeness -/

/-- A valid octet in `[0, 255]`. -/
def IsByte (b : Nat) : Prop := b < 256

/-- Every element in a byte list is a valid octet. -/
def IsByteList (bs : List Nat) : Prop := ∀ b, b ∈ bs → IsByte b

/-- A byte sequence is a well-formed DWARF5 LEB128 frame iff it is non-empty,
    every non-final byte has the continuation bit set (`128 ≤ b < 256`), and
    the final byte has the continuation bit clear (`b < 128`). -/
def IsWellFormedLeb : List Nat → Prop
  | [] => False
  | [b] => b < 128
  | b :: b' :: rest => 128 ≤ b ∧ b < 256 ∧ IsWellFormedLeb (b' :: rest)

theorem isWellFormedLeb_nonempty {bs : List Nat} (h : IsWellFormedLeb bs) : bs ≠ [] := by
  cases bs with
  | nil => cases h
  | cons _ _ => intro hc; cases hc

theorem isWellFormedLeb_all_bytes {bs : List Nat} (h : IsWellFormedLeb bs) : IsByteList bs := by
  induction bs with
  | nil => cases h
  | cons b rest ih =>
    cases rest with
    | nil =>
      intro x hx
      simp at hx
      subst hx
      unfold IsWellFormedLeb at h
      unfold IsByte
      omega
    | cons b' rest' =>
      obtain ⟨_, hlt, hrest⟩ := h
      intro x hx
      cases List.mem_cons.mp hx with
      | inl hxeq =>
        subst hxeq
        exact hlt
      | inr hxmem =>
        exact ih hrest x hxmem

/-- DWARF5 LEB128 is a self-delimiting prefix-free code: no well-formed LEB128
    frame is a proper prefix of another well-formed LEB128 frame. -/
theorem isWellFormedLeb_prefix_free :
    ∀ (xs ys : List Nat), IsWellFormedLeb xs → IsWellFormedLeb (xs ++ ys) → ys = [] := by
  intro xs
  induction xs with
  | nil =>
    intro ys hxs _
    cases hxs
  | cons b rest ih =>
    intro ys hxs hxy
    cases rest with
    | nil =>
      cases ys with
      | nil => rfl
      | cons y ys' =>
        simp [IsWellFormedLeb] at hxs hxy
        omega
    | cons b' rest' =>
      obtain ⟨_, _, hrest⟩ := hxs
      have hxy' : IsWellFormedLeb ((b' :: rest') ++ ys) := by
        simp [IsWellFormedLeb] at hxy
        exact hxy.2.2
      exact ih ys hrest hxy'

/-! ## Part 2: DWARF5 ULEB128 Encoding, Decoding, Canonicality & Bijection -/

/-- Canonical DWARF5 ULEB128 encoder for arbitrary natural numbers. -/
def encodeUleb (n : Nat) : List Nat :=
  if _ : n < 128 then
    [n]
  else
    (n % 128 + 128) :: encodeUleb (n / 128)
termination_by n
decreasing_by omega

/-- Streaming DWARF5 ULEB128 decoder returning `(value, remaining_bytes)`. -/
def decodeUlebStream : List Nat → Option (Nat × List Nat)
  | [] => none
  | b :: rest =>
    if b < 128 then
      some (b, rest)
    else if b < 256 then
      match decodeUlebStream rest with
      | none => none
      | some (v, rem) => some ((b - 128) + 128 * v, rem)
    else
      none

/-- Exact whole-buffer DWARF5 ULEB128 decoder (requires zero trailing bytes). -/
def decodeUleb (bs : List Nat) : Option Nat :=
  match decodeUlebStream bs with
  | some (v, []) => some v
  | _ => none

/-- Tail predicate for multi-byte canonical ULEB128: the final byte must be in
    `[1, 127]` so there is no redundant trailing `0x00` byte. -/
def IsCanonicalUlebTail : List Nat → Prop
  | [] => False
  | [b] => 1 ≤ b ∧ b < 128
  | b :: b' :: rest => 128 ≤ b ∧ b < 256 ∧ IsCanonicalUlebTail (b' :: rest)

/-- Canonical DWARF5 ULEB128 byte sequence: either a single byte `< 128`, or
    a multi-byte sequence whose final byte is nonzero (`1 ≤ last < 128`). -/
def IsCanonicalUleb : List Nat → Prop
  | [] => False
  | [b] => b < 128
  | b :: b' :: rest => 128 ≤ b ∧ b < 256 ∧ IsCanonicalUlebTail (b' :: rest)

theorem isCanonicalUlebTail_wellFormed {bs : List Nat} (h : IsCanonicalUlebTail bs) :
    IsWellFormedLeb bs := by
  induction bs with
  | nil => cases h
  | cons b rest ih =>
    cases rest with
    | nil => exact h.2
    | cons b' rest' =>
      obtain ⟨hge, hlt, hrest⟩ := h
      exact ⟨hge, hlt, ih hrest⟩

theorem isCanonicalUleb_wellFormed {bs : List Nat} (h : IsCanonicalUleb bs) :
    IsWellFormedLeb bs := by
  cases bs with
  | nil => cases h
  | cons b rest =>
    cases rest with
    | nil => exact h
    | cons b' rest' =>
      obtain ⟨hge, hlt, hrest⟩ := h
      exact ⟨hge, hlt, isCanonicalUlebTail_wellFormed hrest⟩

theorem encodeUleb_eq_lt {n : Nat} (h : n < 128) : encodeUleb n = [n] := by
  rw [encodeUleb]
  simp [h]

theorem encodeUleb_eq_ge {n : Nat} (h : ¬ n < 128) :
    encodeUleb n = (n % 128 + 128) :: encodeUleb (n / 128) := by
  rw [encodeUleb]
  simp [h]

theorem encodeUleb_nonempty (n : Nat) : encodeUleb n ≠ [] := by
  by_cases h : n < 128
  · rw [encodeUleb_eq_lt h]; intro hc; cases hc
  · rw [encodeUleb_eq_ge h]; intro hc; cases hc

theorem encodeUleb_canonicalTail (n : Nat) (hpos : 0 < n) :
    IsCanonicalUlebTail (encodeUleb n) := by
  by_cases h : n < 128
  · rw [encodeUleb_eq_lt h]
    exact ⟨hpos, h⟩
  · rw [encodeUleb_eq_ge h]
    have hqpos : 0 < n / 128 := by omega
    have ih := encodeUleb_canonicalTail (n / 128) hqpos
    have hne := encodeUleb_nonempty (n / 128)
    cases htail : encodeUleb (n / 128) with
    | nil => exact False.elim (hne htail)
    | cons b' rest' =>
      rw [htail] at ih
      refine ⟨by omega, by omega, ih⟩
termination_by n
decreasing_by omega

theorem encodeUleb_canonical (n : Nat) : IsCanonicalUleb (encodeUleb n) := by
  by_cases h : n < 128
  · rw [encodeUleb_eq_lt h]
    exact h
  · rw [encodeUleb_eq_ge h]
    have hqpos : 0 < n / 128 := by omega
    have htail := encodeUleb_canonicalTail (n / 128) hqpos
    have hne := encodeUleb_nonempty (n / 128)
    cases heq : encodeUleb (n / 128) with
    | nil => exact False.elim (hne heq)
    | cons b' rest' =>
      rw [heq] at htail
      refine ⟨by omega, by omega, htail⟩

theorem encodeUleb_wellFormed (n : Nat) : IsWellFormedLeb (encodeUleb n) :=
  isCanonicalUleb_wellFormed (encodeUleb_canonical n)

/-- Streaming ULEB128 roundtrip with arbitrary unconsumed trailing bytes. -/
theorem decodeUlebStream_encodeUleb_append (n : Nat) (tail : List Nat) :
    decodeUlebStream (encodeUleb n ++ tail) = some (n, tail) := by
  by_cases h : n < 128
  · rw [encodeUleb_eq_lt h]
    simp [decodeUlebStream, h]
  · rw [encodeUleb_eq_ge h]
    have ih := decodeUlebStream_encodeUleb_append (n / 128) tail
    have h1 : ¬ (n % 128 + 128 < 128) := by omega
    have h2 : n % 128 + 128 < 256 := by omega
    rw [List.cons_append, decodeUlebStream]
    simp only [h1, h2, ↓reduceIte, ih]
    congr 2
    omega
termination_by n
decreasing_by omega

/-- Exact whole-buffer ULEB128 left-inverse roundtrip theorem. -/
theorem decodeUleb_encodeUleb (n : Nat) : decodeUleb (encodeUleb n) = some n := by
  unfold decodeUleb
  have h := decodeUlebStream_encodeUleb_append n []
  simp at h
  simp [h]

/-- `encodeUleb` is injective on all natural numbers. -/
theorem encodeUleb_injective {m n : Nat} (h : encodeUleb m = encodeUleb n) : m = n := by
  have hm := decodeUleb_encodeUleb m
  have hn := decodeUleb_encodeUleb n
  rw [h] at hm
  rw [hm] at hn
  injection hn

/-- Every well-formed ULEB128 frame decodes cleanly with arbitrary trailing bytes. -/
theorem decodeUlebStream_wellFormed_append :
    ∀ (bs tail : List Nat), IsWellFormedLeb bs →
      ∃ n, decodeUlebStream (bs ++ tail) = some (n, tail) := by
  intro bs
  induction bs with
  | nil =>
    intro tail h
    cases h
  | cons b rest ih =>
    intro tail h
    cases rest with
    | nil =>
      simp [IsWellFormedLeb] at h
      exact ⟨b, by simp [decodeUlebStream, h]⟩
    | cons b' rest' =>
      obtain ⟨hge, hlt, hrest⟩ := h
      obtain ⟨v, hv⟩ := ih tail hrest
      have hnotlt : ¬ (b < 128) := by omega
      refine ⟨(b - 128) + 128 * v, ?_⟩
      rw [List.cons_append, decodeUlebStream]
      simp only [hnotlt, hlt, ↓reduceIte, hv]

theorem decodeUleb_wellFormed_some {bs : List Nat} (h : IsWellFormedLeb bs) :
    ∃ n, decodeUleb bs = some n := by
  obtain ⟨n, hn⟩ := decodeUlebStream_wellFormed_append bs [] h
  simp at hn
  exact ⟨n, by simp [decodeUleb, hn]⟩

/-- Canonical ULEB128 tail always decodes to a strictly positive natural number. -/
theorem decodeUlebStream_canonicalTail_pos :
    ∀ (bs tail : List Nat) (n : Nat) (rem : List Nat),
      IsCanonicalUlebTail bs →
      decodeUlebStream (bs ++ tail) = some (n, rem) →
      0 < n ∧ rem = tail := by
  intro bs
  induction bs with
  | nil =>
    intro _ _ _ h _
    cases h
  | cons b rest ih =>
    intro tail n rem h hdec
    cases rest with
    | nil =>
      obtain ⟨hge, hlt⟩ := h
      simp [decodeUlebStream, hlt] at hdec
      obtain ⟨rfl, rfl⟩ := hdec
      exact ⟨hge, rfl⟩
    | cons b' rest' =>
      obtain ⟨hge, hlt, hrest⟩ := h
      have hnotlt : ¬ (b < 128) := by omega
      rw [List.cons_append, decodeUlebStream] at hdec
      simp only [hnotlt, hlt, ↓reduceIte] at hdec
      cases hsub : decodeUlebStream ((b' :: rest') ++ tail) with
      | none => rw [hsub] at hdec; cases hdec
      | some vr =>
        rcases vr with ⟨v, r⟩
        rw [hsub] at hdec
        injection hdec with hpair
        injection hpair with hne hre
        subst hne; subst hre
        have ⟨hvpos, hreq⟩ := ih tail v r hrest hsub
        exact ⟨by omega, hreq⟩

/-- Right-inverse on canonical ULEB128 tails. -/
theorem encodeUleb_decodeUleb_canonicalTail :
    ∀ (bs : List Nat) (n : Nat),
      IsCanonicalUlebTail bs → decodeUleb bs = some n → encodeUleb n = bs := by
  intro bs
  induction bs with
  | nil =>
    intro _ h _
    cases h
  | cons b rest ih =>
    intro n h hdec
    cases rest with
    | nil =>
      obtain ⟨_, hlt⟩ := h
      simp [decodeUleb, decodeUlebStream, hlt] at hdec
      subst hdec
      exact encodeUleb_eq_lt hlt
    | cons b' rest' =>
      obtain ⟨hge, hlt, hrest⟩ := h
      have hnotlt : ¬ (b < 128) := by omega
      rw [decodeUleb, decodeUlebStream] at hdec
      simp only [hnotlt, hlt, ↓reduceIte] at hdec
      cases hsub : decodeUlebStream (b' :: rest') with
      | none => rw [hsub] at hdec; cases hdec
      | some vr =>
        rcases vr with ⟨v, r⟩
        rw [hsub] at hdec
        cases r with
        | cons _ _ => cases hdec
        | nil =>
          injection hdec with hneq
          have hsub' : decodeUlebStream ((b' :: rest') ++ []) = some (v, []) := by
            simpa using hsub
          have ⟨hvpos, _⟩ := decodeUlebStream_canonicalTail_pos (b' :: rest') [] v [] hrest hsub'
          have hvdec : decodeUleb (b' :: rest') = some v := by simp [decodeUleb, hsub]
          have ihv := ih v hrest hvdec
          have hnnotlt : ¬ (n < 128) := by omega
          have hmod : n % 128 + 128 = b := by omega
          have hdiv : n / 128 = v := by omega
          rw [encodeUleb_eq_ge hnnotlt, hmod, hdiv, ihv]

/-- Exact right-inverse for all canonical DWARF5 ULEB128 byte sequences. -/
theorem encodeUleb_decodeUleb_canonical {bs : List Nat} {n : Nat}
    (hcan : IsCanonicalUleb bs) (hdec : decodeUleb bs = some n) :
    encodeUleb n = bs := by
  cases bs with
  | nil => cases hcan
  | cons b rest =>
    cases rest with
    | nil =>
      simp [IsCanonicalUleb] at hcan
      simp [decodeUleb, decodeUlebStream, hcan] at hdec
      subst hdec
      exact encodeUleb_eq_lt hcan
    | cons b' rest' =>
      obtain ⟨hge, hlt, hrest⟩ := hcan
      have hnotlt : ¬ (b < 128) := by omega
      rw [decodeUleb, decodeUlebStream] at hdec
      simp only [hnotlt, hlt, ↓reduceIte] at hdec
      cases hsub : decodeUlebStream (b' :: rest') with
      | none => rw [hsub] at hdec; cases hdec
      | some vr =>
        rcases vr with ⟨v, r⟩
        rw [hsub] at hdec
        cases r with
        | cons _ _ => cases hdec
        | nil =>
          injection hdec with hneq
          have hsub' : decodeUlebStream ((b' :: rest') ++ []) = some (v, []) := by
            simpa using hsub
          have ⟨hvpos, _⟩ := decodeUlebStream_canonicalTail_pos (b' :: rest') [] v [] hrest hsub'
          have hvdec : decodeUleb (b' :: rest') = some v := by simp [decodeUleb, hsub]
          have ihv := encodeUleb_decodeUleb_canonicalTail (b' :: rest') v hrest hvdec
          have hnnotlt : ¬ (n < 128) := by omega
          have hmod : n % 128 + 128 = b := by omega
          have hdiv : n / 128 = v := by omega
          rw [encodeUleb_eq_ge hnnotlt, hmod, hdiv, ihv]

/-- Canonical ULEB128 subtype. -/
abbrev CanonicalUleb := { bs : List Nat // IsCanonicalUleb bs }

/-- Total canonical ULEB128 encoder into `CanonicalUleb`. -/
def encodeUlebCanon (n : Nat) : CanonicalUleb :=
  ⟨encodeUleb n, encodeUleb_canonical n⟩

/-- Total canonical ULEB128 decoder from `CanonicalUleb`. -/
def decodeUlebCanon (c : CanonicalUleb) : Nat :=
  match decodeUleb c.1 with
  | some n => n
  | none => 0

/-- Master ULEB128 Bijection Theorem: `encodeUlebCanon` and `decodeUlebCanon`
    are exact two-sided inverses between `Nat` and canonical DWARF5 ULEB128 frames. -/
theorem uleb128_bijection :
    (∀ n : Nat, decodeUlebCanon (encodeUlebCanon n) = n) ∧
    (∀ c : CanonicalUleb, encodeUlebCanon (decodeUlebCanon c) = c) := by
  constructor
  · intro n
    simp [decodeUlebCanon, encodeUlebCanon, decodeUleb_encodeUleb]
  · intro c
    rcases c with ⟨bs, hcan⟩
    obtain ⟨n, hdec⟩ := decodeUleb_wellFormed_some (isCanonicalUleb_wellFormed hcan)
    apply Subtype.ext
    simp [encodeUlebCanon, decodeUlebCanon, hdec]
    exact encodeUleb_decodeUleb_canonical hcan hdec

/-! ### ULEB128 Byte-Length Capacity & DWARF5 32/64-Bit Bounds -/

theorem encodeUleb_length_pos (n : Nat) : 1 ≤ (encodeUleb n).length := by
  by_cases h : n < 128
  · rw [encodeUleb_eq_lt h]; simp
  · rw [encodeUleb_eq_ge h]; simp

/-- Exact ULEB128 byte-length capacity theorem: `encodeUleb n` fits in at most `k`
    bytes (`k ≥ 1`) iff `n < 128 ^ k`. -/
theorem encodeUleb_length_le_iff (n k : Nat) (hk : 1 ≤ k) :
    (encodeUleb n).length ≤ k ↔ n < 128 ^ k := by
  induction k generalizing n with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero =>
      have hpow1 : 128 ^ (0 + 1) = 128 := rfl
      rw [hpow1]
      by_cases h : n < 128
      · rw [encodeUleb_eq_lt h]; simp [h]
      · rw [encodeUleb_eq_ge h]
        have hpos := encodeUleb_length_pos (n / 128)
        simp only [List.length_cons]
        omega
    | succ k'' =>
      by_cases h : n < 128
      · rw [encodeUleb_eq_lt h]
        have hpow : 128 ≤ 128 ^ (k'' + 1 + 1) := by
          have h1 : 1 ≤ 128 ^ (k'' + 1) := Nat.one_le_pow _ _ (by omega)
          rw [Nat.pow_succ]
          omega
        simp only [List.length_singleton]
        constructor
        · intro _; omega
        · intro _; omega
      · rw [encodeUleb_eq_ge h]
        simp only [List.length_cons]
        have ih' := ih (n / 128) (by omega)
        have hpow : 128 ^ (k'' + 2) = 128 ^ (k'' + 1) * 128 := by rw [Nat.pow_succ]
        rw [hpow]
        constructor
        · intro hle
          have hdiv : n / 128 < 128 ^ (k'' + 1) := ih'.mp (by omega)
          omega
        · intro hlt
          have hdiv : n / 128 < 128 ^ (k'' + 1) := by omega
          have hle' := ih'.mpr hdiv
          omega

theorem encodeUleb_u32_max_len {n : Nat} (h : n < 2 ^ 32) :
    (encodeUleb n).length ≤ 5 := by
  rw [encodeUleb_length_le_iff n 5 (by omega)]
  omega

theorem encodeUleb_u64_max_len {n : Nat} (h : n < 2 ^ 64) :
    (encodeUleb n).length ≤ 10 := by
  rw [encodeUleb_length_le_iff n 10 (by omega)]
  omega

/-- Append one redundant trailing `0x00` byte to a well-formed ULEB128 sequence. -/
def padUlebZero : List Nat → List Nat
  | [] => []
  | [b] => [b + 128, 0]
  | b :: rest => b :: padUlebZero rest

theorem padUlebZero_wellFormed {bs : List Nat} (h : IsWellFormedLeb bs) :
    IsWellFormedLeb (padUlebZero bs) := by
  induction bs with
  | nil => cases h
  | cons b rest ih =>
    cases rest with
    | nil =>
      simp [IsWellFormedLeb] at h
      simp [padUlebZero, IsWellFormedLeb]
      omega
    | cons b' rest' =>
      obtain ⟨hge, hlt, hrest⟩ := h
      have ih' := ih hrest
      cases hpad : padUlebZero (b' :: rest') with
      | nil =>
        rw [hpad] at ih'
        cases ih'
      | cons p ps =>
        rw [hpad] at ih'
        simp [padUlebZero, hpad, IsWellFormedLeb]
        exact ⟨hge, hlt, ih'⟩

/-- DWARF5 padded ULEB128 preserves the decoded unsigned value. -/
theorem decodeUlebStream_padUlebZero :
    ∀ (bs tail : List Nat), IsWellFormedLeb bs →
      decodeUlebStream (padUlebZero bs ++ tail) = decodeUlebStream (bs ++ tail) := by
  intro bs
  induction bs with
  | nil => intro _ h; cases h
  | cons b rest ih =>
    intro tail h
    cases rest with
    | nil =>
      simp [IsWellFormedLeb] at h
      have h1 : ¬ (b + 128 < 128) := by omega
      have h2 : b + 128 < 256 := by omega
      simp [padUlebZero, decodeUlebStream, h, h1, h2]
    | cons b' rest' =>
      obtain ⟨hge, hlt, hrest⟩ := h
      have hnotlt : ¬ (b < 128) := by omega
      have ih' := ih tail hrest
      change decodeUlebStream ((b :: padUlebZero (b' :: rest')) ++ tail) = _
      rw [List.cons_append, decodeUlebStream]
      conv => rhs; rw [List.cons_append, decodeUlebStream]
      simp only [hnotlt, hlt, ↓reduceIte, ih']

theorem decodeUleb_padUlebZero {bs : List Nat} (h : IsWellFormedLeb bs) :
    decodeUleb (padUlebZero bs) = decodeUleb bs := by
  unfold decodeUleb
  have h1 := decodeUlebStream_padUlebZero bs [] h
  simp only [List.append_nil] at h1
  rw [h1]

/-! ## Part 3: DWARF5 SLEB128 Encoding, Decoding, Canonicality & Bijection -/

/-- Helper lemma: Euclidean division by 128 (`z / 128`) strictly shrinks `natAbs`
    whenever `z` lies outside the single-byte signed range `[-64, 63]`. -/
private theorem int_div128_natAbs_lt {z : Int} (h : ¬ (-64 ≤ z ∧ z < 64)) :
    (z / 128).natAbs < z.natAbs := by
  omega

/-- Canonical DWARF5 SLEB128 encoder for arbitrary signed integers.
    In Lean 4 core, `z / 128` and `z % 128` are Euclidean (`Int.ediv` / `Int.emod`),
    so `0 ≤ z % 128 < 128` and `128 * (z / 128) + z % 128 = z`, matching
    two's-complement arithmetic right shift by 7 bits. -/
def encodeSleb (z : Int) : List Nat :=
  if _ : -64 ≤ z ∧ z < 64 then
    [(z % 128).toNat]
  else
    ((z % 128).toNat + 128) :: encodeSleb (z / 128)
termination_by z.natAbs
decreasing_by exact int_div128_natAbs_lt ‹¬ (-64 ≤ z ∧ z < 64)›

/-- Streaming DWARF5 SLEB128 decoder with exact two's-complement sign extension. -/
def decodeSlebStream : List Nat → Option (Int × List Nat)
  | [] => none
  | b :: rest =>
    if b < 128 then
      let v : Int := if b < 64 then (b : Int) else (b : Int) - 128
      some (v, rest)
    else if b < 256 then
      match decodeSlebStream rest with
      | none => none
      | some (v, rem) => some (((b - 128 : Nat) : Int) + 128 * v, rem)
    else
      none

/-- Exact whole-buffer DWARF5 SLEB128 decoder (requires zero trailing bytes). -/
def decodeSleb (bs : List Nat) : Option Int :=
  match decodeSlebStream bs with
  | some (v, []) => some v
  | _ => none

/-- Canonical DWARF5 SLEB128 predicate: well-formed LEB128 with no redundant
    final sign-extension byte (`0x00` after a non-negative bit-6 byte, or
    `0x7f` after a negative bit-6 byte). -/
def IsCanonicalSleb : List Nat → Prop
  | [] => False
  | [b] => b < 128
  | [b0, b1] =>
    128 ≤ b0 ∧ b0 < 256 ∧ b1 < 128 ∧
    ¬ (b1 = 0 ∧ b0 < 192) ∧
    ¬ (b1 = 127 ∧ 192 ≤ b0)
  | b0 :: b1 :: b2 :: rest =>
    128 ≤ b0 ∧ b0 < 256 ∧ IsCanonicalSleb (b1 :: b2 :: rest)

theorem isCanonicalSleb_wellFormed {bs : List Nat} (h : IsCanonicalSleb bs) :
    IsWellFormedLeb bs := by
  induction bs with
  | nil => cases h
  | cons b0 rest ih =>
    cases rest with
    | nil => exact h
    | cons b1 rest' =>
      cases rest' with
      | nil =>
        obtain ⟨hge, hlt, h1lt, _, _⟩ := h
        exact ⟨hge, hlt, h1lt⟩
      | cons b2 rest'' =>
        obtain ⟨hge, hlt, hrest⟩ := h
        exact ⟨hge, hlt, ih hrest⟩

theorem encodeSleb_eq_inRange {z : Int} (h : -64 ≤ z ∧ z < 64) :
    encodeSleb z = [(z % 128).toNat] := by
  rw [encodeSleb]
  simp [h]

theorem encodeSleb_eq_outRange {z : Int} (h : ¬ (-64 ≤ z ∧ z < 64)) :
    encodeSleb z = ((z % 128).toNat + 128) :: encodeSleb (z / 128) := by
  rw [encodeSleb]
  simp [h]

theorem encodeSleb_nonempty (z : Int) : encodeSleb z ≠ [] := by
  by_cases h : -64 ≤ z ∧ z < 64
  · rw [encodeSleb_eq_inRange h]; intro hc; cases hc
  · rw [encodeSleb_eq_outRange h]; intro hc; cases hc

theorem encodeSleb_canonical (z : Int) : IsCanonicalSleb (encodeSleb z) := by
  by_cases h : -64 ≤ z ∧ z < 64
  · rw [encodeSleb_eq_inRange h]
    simp [IsCanonicalSleb]
    omega
  · rw [encodeSleb_eq_outRange h]
    have ih := encodeSleb_canonical (z / 128)
    have hne := encodeSleb_nonempty (z / 128)
    cases htail : encodeSleb (z / 128) with
    | nil => exact False.elim (hne htail)
    | cons b1 rest =>
      cases rest with
      | nil =>
        have hqrange : -64 ≤ z / 128 ∧ z / 128 < 64 := by
          by_cases hq : -64 ≤ z / 128 ∧ z / 128 < 64
          · exact hq
          · rw [encodeSleb_eq_outRange hq] at htail
            have hne2 := encodeSleb_nonempty ((z / 128) / 128)
            cases htail2 : encodeSleb ((z / 128) / 128) with
            | nil => exact False.elim (hne2 htail2)
            | cons _ _ => rw [htail2] at htail; cases htail
        rw [encodeSleb_eq_inRange hqrange] at htail
        injection htail with hb1
        subst hb1
        refine ⟨by omega, by omega, by omega, ?_, ?_⟩
        · intro ⟨hb0, hlt192⟩
          omega
        · intro ⟨hb127, hge192⟩
          omega
      | cons b2 rest' =>
        rw [htail] at ih
        exact ⟨by omega, by omega, ih⟩
termination_by z.natAbs
decreasing_by exact int_div128_natAbs_lt h

theorem encodeSleb_wellFormed (z : Int) : IsWellFormedLeb (encodeSleb z) :=
  isCanonicalSleb_wellFormed (encodeSleb_canonical z)

/-- Streaming SLEB128 roundtrip with arbitrary unconsumed trailing bytes. -/
theorem decodeSlebStream_encodeSleb_append (z : Int) (tail : List Nat) :
    decodeSlebStream (encodeSleb z ++ tail) = some (z, tail) := by
  by_cases h : -64 ≤ z ∧ z < 64
  · rw [encodeSleb_eq_inRange h]
    have hlt128 : (z % 128).toNat < 128 := by omega
    simp only [List.singleton_append, decodeSlebStream, hlt128, ↓reduceIte]
    split <;> (congr 2; omega)
  · rw [encodeSleb_eq_outRange h]
    have ih := decodeSlebStream_encodeSleb_append (z / 128) tail
    have h1 : ¬ ((z % 128).toNat + 128 < 128) := by omega
    have h2 : (z % 128).toNat + 128 < 256 := by omega
    rw [List.cons_append, decodeSlebStream]
    simp only [h1, h2, ↓reduceIte, ih]
    congr 2
    omega
termination_by z.natAbs
decreasing_by exact int_div128_natAbs_lt h

/-- Exact whole-buffer SLEB128 left-inverse roundtrip theorem. -/
theorem decodeSleb_encodeSleb (z : Int) : decodeSleb (encodeSleb z) = some z := by
  unfold decodeSleb
  have h := decodeSlebStream_encodeSleb_append z []
  simp at h
  simp [h]

/-- `encodeSleb` is injective on all signed integers. -/
theorem encodeSleb_injective {x y : Int} (h : encodeSleb x = encodeSleb y) : x = y := by
  have hx := decodeSleb_encodeSleb x
  have hy := decodeSleb_encodeSleb y
  rw [h] at hx
  rw [hx] at hy
  injection hy

/-- Every well-formed LEB128 frame decodes cleanly as SLEB128 with arbitrary tail. -/
theorem decodeSlebStream_wellFormed_append :
    ∀ (bs tail : List Nat), IsWellFormedLeb bs →
      ∃ z, decodeSlebStream (bs ++ tail) = some (z, tail) := by
  intro bs
  induction bs with
  | nil => intro _ h; cases h
  | cons b rest ih =>
    intro tail h
    cases rest with
    | nil =>
      simp [IsWellFormedLeb] at h
      exact ⟨if b < 64 then (b : Int) else (b : Int) - 128, by simp [decodeSlebStream, h]⟩
    | cons b' rest' =>
      obtain ⟨hge, hlt, hrest⟩ := h
      obtain ⟨v, hv⟩ := ih tail hrest
      have hnotlt : ¬ (b < 128) := by omega
      refine ⟨((b - 128 : Nat) : Int) + 128 * v, ?_⟩
      rw [List.cons_append, decodeSlebStream]
      simp only [hnotlt, hlt, ↓reduceIte, hv]

theorem decodeSleb_wellFormed_some {bs : List Nat} (h : IsWellFormedLeb bs) :
    ∃ z, decodeSleb bs = some z := by
  obtain ⟨z, hz⟩ := decodeSlebStream_wellFormed_append bs [] h
  simp at hz
  exact ⟨z, by simp [decodeSleb, hz]⟩

/-- Any canonical SLEB128 of length ≥ 2 decodes to an integer outside `[-64, 63]`. -/
theorem decodeSleb_canonical_multi_outOfRange :
    ∀ (b0 b1 : Nat) (rest : List Nat) (z : Int),
      IsCanonicalSleb (b0 :: b1 :: rest) →
      decodeSleb (b0 :: b1 :: rest) = some z →
      ¬ (-64 ≤ z ∧ z < 64) := by
  intro b0 b1 rest
  induction rest generalizing b0 b1 with
  | nil =>
    intro z hcan hdec
    obtain ⟨hge, hlt, h1lt, hno0, hno127⟩ := hcan
    have hnotlt : ¬ (b0 < 128) := by omega
    simp [decodeSleb, decodeSlebStream, hnotlt, hlt, h1lt] at hdec
    split at hdec <;> omega
  | cons b2 rest' ih =>
    intro z hcan hdec
    obtain ⟨hge, hlt, hrest⟩ := hcan
    have hnotlt : ¬ (b0 < 128) := by omega
    rw [decodeSleb, decodeSlebStream] at hdec
    simp only [hnotlt, hlt, ↓reduceIte] at hdec
    cases hsub : decodeSlebStream (b1 :: b2 :: rest') with
    | none => rw [hsub] at hdec; cases hdec
    | some vr =>
      rcases vr with ⟨v, r⟩
      rw [hsub] at hdec
      cases r with
      | cons _ _ => cases hdec
      | nil =>
        injection hdec with hzeq
        have hvdec : decodeSleb (b1 :: b2 :: rest') = some v := by simp [decodeSleb, hsub]
        have hvout := ih b1 b2 v hrest hvdec
        omega

/-- Exact right-inverse for all canonical DWARF5 SLEB128 byte sequences. -/
theorem encodeSleb_decodeSleb_canonical :
    ∀ (bs : List Nat) (z : Int),
      IsCanonicalSleb bs → decodeSleb bs = some z → encodeSleb z = bs := by
  intro bs
  induction bs with
  | nil => intro _ h _; cases h
  | cons b0 rest ih =>
    intro z hcan hdec
    cases rest with
    | nil =>
      simp [IsCanonicalSleb] at hcan
      simp [decodeSleb, decodeSlebStream, hcan] at hdec
      split at hdec
      · subst hdec
        rw [encodeSleb_eq_inRange (by omega)]
        congr 1
        omega
      · subst hdec
        rw [encodeSleb_eq_inRange (by omega)]
        congr 1
        omega
    | cons b1 rest' =>
      have hge : 128 ≤ b0 := by
        cases rest' with
        | nil => exact hcan.1
        | cons _ _ => exact hcan.1
      have hlt : b0 < 256 := by
        cases rest' with
        | nil => exact hcan.2.1
        | cons _ _ => exact hcan.2.1
      have hrest : IsCanonicalSleb (b1 :: rest') := by
        cases rest' with
        | nil => exact hcan.2.2.1
        | cons _ _ => exact hcan.2.2
      have hzout := decodeSleb_canonical_multi_outOfRange b0 b1 rest' z hcan hdec
      have hnotlt : ¬ (b0 < 128) := by omega
      rw [decodeSleb, decodeSlebStream] at hdec
      simp only [hnotlt, hlt, ↓reduceIte] at hdec
      cases hsub : decodeSlebStream (b1 :: rest') with
      | none => rw [hsub] at hdec; cases hdec
      | some vr =>
        rcases vr with ⟨v, r⟩
        rw [hsub] at hdec
        cases r with
        | cons _ _ => cases hdec
        | nil =>
          injection hdec with hzeq
          have hvdec : decodeSleb (b1 :: rest') = some v := by simp [decodeSleb, hsub]
          have ihv := ih v hrest hvdec
          have hmod : (z % 128).toNat + 128 = b0 := by omega
          have hdiv : z / 128 = v := by omega
          rw [encodeSleb_eq_outRange hzout, hmod, hdiv, ihv]

/-- Canonical SLEB128 subtype. -/
abbrev CanonicalSleb := { bs : List Nat // IsCanonicalSleb bs }

/-- Total canonical SLEB128 encoder into `CanonicalSleb`. -/
def encodeSlebCanon (z : Int) : CanonicalSleb :=
  ⟨encodeSleb z, encodeSleb_canonical z⟩

/-- Total canonical SLEB128 decoder from `CanonicalSleb`. -/
def decodeSlebCanon (c : CanonicalSleb) : Int :=
  match decodeSleb c.1 with
  | some z => z
  | none => 0

/-- Master SLEB128 Bijection Theorem: `encodeSlebCanon` and `decodeSlebCanon`
    are exact two-sided inverses between `Int` and canonical DWARF5 SLEB128 frames. -/
theorem sleb128_bijection :
    (∀ z : Int, decodeSlebCanon (encodeSlebCanon z) = z) ∧
    (∀ c : CanonicalSleb, encodeSlebCanon (decodeSlebCanon c) = c) := by
  constructor
  · intro z
    simp [decodeSlebCanon, encodeSlebCanon, decodeSleb_encodeSleb]
  · intro c
    rcases c with ⟨bs, hcan⟩
    obtain ⟨z, hdec⟩ := decodeSleb_wellFormed_some (isCanonicalSleb_wellFormed hcan)
    apply Subtype.ext
    simp [encodeSlebCanon, decodeSlebCanon, hdec]
    exact encodeSleb_decodeSleb_canonical bs z hcan hdec

/-! ### SLEB128 Byte-Length Capacity & DWARF5 32/64-Bit Bounds -/

theorem encodeSleb_length_pos (z : Int) : 1 ≤ (encodeSleb z).length := by
  by_cases h : -64 ≤ z ∧ z < 64
  · rw [encodeSleb_eq_inRange h]; simp
  · rw [encodeSleb_eq_outRange h]; simp

/-- Exact SLEB128 byte-length capacity theorem: `encodeSleb z` fits in at most `k`
    bytes (`k ≥ 1`) iff `-(64 * 128^(k-1)) ≤ z < 64 * 128^(k-1)` (i.e. `[-2^(7k-1), 2^(7k-1) - 1]`). -/
theorem encodeSleb_length_le_iff (z : Int) (k : Nat) (hk : 1 ≤ k) :
    (encodeSleb z).length ≤ k ↔
      -(64 * ((128 : Int) ^ (k - 1))) ≤ z ∧ z < 64 * ((128 : Int) ^ (k - 1)) := by
  induction k generalizing z with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero =>
      simp only [Nat.sub_self, Int.pow_zero, Int.mul_one]
      by_cases h : -64 ≤ z ∧ z < 64
      · rw [encodeSleb_eq_inRange h]; simp [h]
      · rw [encodeSleb_eq_outRange h]
        have hpos := encodeSleb_length_pos (z / 128)
        simp only [List.length_cons]
        omega
    | succ k'' =>
      have hsub1 : k'' + 1 + 1 - 1 = k'' + 1 := by omega
      have hsub2 : k'' + 1 - 1 = k'' := by omega
      rw [hsub1]
      have hpow : (128 : Int) ^ (k'' + 1) = ((128 : Int) ^ k'') * 128 := by rw [Int.pow_succ]
      have hpow_pos : (1 : Int) ≤ (128 : Int) ^ k'' := by
        have hnat : 1 ≤ 128 ^ k'' := Nat.one_le_pow _ _ (by omega)
        exact_mod_cast hnat
      by_cases h : -64 ≤ z ∧ z < 64
      · rw [encodeSleb_eq_inRange h]
        simp only [List.length_singleton]
        rw [hpow]
        omega
      · rw [encodeSleb_eq_outRange h]
        simp only [List.length_cons]
        have ih' := ih (z / 128) (by omega)
        rw [hsub2] at ih'
        rw [hpow]
        constructor
        · intro hle
          have ⟨hlo, hhi⟩ := ih'.mp (by omega)
          omega
        · intro ⟨hlo, hhi⟩
          have hdiv_lo : -(64 * (128 : Int) ^ k'') ≤ z / 128 := by omega
          have hdiv_hi : z / 128 < 64 * (128 : Int) ^ k'' := by omega
          have hle' := ih'.mpr ⟨hdiv_lo, hdiv_hi⟩
          omega

theorem encodeSleb_i32_max_len {z : Int} (hlo : -(2 ^ 31 : Int) ≤ z) (hhi : z < (2 ^ 31 : Int)) :
    (encodeSleb z).length ≤ 5 := by
  rw [encodeSleb_length_le_iff z 5 (by omega)]
  omega

theorem encodeSleb_i64_max_len {z : Int} (hlo : -(2 ^ 63 : Int) ≤ z) (hhi : z < (2 ^ 63 : Int)) :
    (encodeSleb z).length ≤ 10 := by
  rw [encodeSleb_length_le_iff z 10 (by omega)]
  omega

/-- Single-byte non-negative values `[0, 63]` have identical ULEB128 and SLEB128 encodings. -/
theorem encodeSleb_eq_encodeUleb_small {n : Nat} (h : n < 64) :
    encodeSleb (n : Int) = encodeUleb n := by
  rw [encodeSleb_eq_inRange (by omega), encodeUleb_eq_lt (by omega)]
  congr 1
  omega

/-! ## Part 4: DWARF5 Multi-Field Concatenated Stream & Record Framing -/

/-- A tagged DWARF5 LEB128 field in a `.debug_line`, `.debug_abbrev`, or `.eh_frame` record. -/
inductive DwarfLebField where
  | uleb (n : Nat)
  | sleb (z : Int)
  deriving DecidableEq, Repr

/-- Schema tag specifying whether the next LEB128 field in a stream is unsigned or signed. -/
inductive DwarfLebSchema where
  | tagUleb
  | tagSleb
  deriving DecidableEq, Repr

def DwarfLebField.schema : DwarfLebField → DwarfLebSchema
  | .uleb _ => .tagUleb
  | .sleb _ => .tagSleb

def encodeField : DwarfLebField → List Nat
  | .uleb n => encodeUleb n
  | .sleb z => encodeSleb z

def encodeRecord : List DwarfLebField → List Nat
  | [] => []
  | f :: fs => encodeField f ++ encodeRecord fs

def decodeFieldStream (tag : DwarfLebSchema) (bs : List Nat) :
    Option (DwarfLebField × List Nat) :=
  match tag with
  | .tagUleb =>
    match decodeUlebStream bs with
    | some (n, rem) => some (.uleb n, rem)
    | none => none
  | .tagSleb =>
    match decodeSlebStream bs with
    | some (z, rem) => some (.sleb z, rem)
    | none => none

def decodeRecordStream : List DwarfLebSchema → List Nat → Option (List DwarfLebField × List Nat)
  | [], bs => some ([], bs)
  | tag :: tags, bs =>
    match decodeFieldStream tag bs with
    | none => none
    | some (f, rem1) =>
      match decodeRecordStream tags rem1 with
      | none => none
      | some (fs, rem2) => some (f :: fs, rem2)

/-- Mixed ULEB128/SLEB128 DWARF5 records roundtrip bijectively with exact tail preservation. -/
theorem decodeRecordStream_encodeRecord_append (fields : List DwarfLebField) (tail : List Nat) :
    decodeRecordStream (fields.map DwarfLebField.schema) (encodeRecord fields ++ tail) =
      some (fields, tail) := by
  induction fields with
  | nil =>
    simp [encodeRecord, decodeRecordStream]
  | cons f fs ih =>
    cases f with
    | uleb n =>
      simp only [List.map_cons, DwarfLebField.schema, encodeRecord, encodeField,
        List.append_assoc, decodeRecordStream, decodeFieldStream,
        decodeUlebStream_encodeUleb_append, ih]
    | sleb z =>
      simp only [List.map_cons, DwarfLebField.schema, encodeRecord, encodeField,
        List.append_assoc, decodeRecordStream, decodeFieldStream,
        decodeSlebStream_encodeSleb_append, ih]

theorem decodeRecordStream_encodeRecord (fields : List DwarfLebField) :
    decodeRecordStream (fields.map DwarfLebField.schema) (encodeRecord fields) =
      some (fields, []) := by
  have h := decodeRecordStream_encodeRecord_append fields []
  simpa using h

/-! ## Part 5: Bounded 64-Bit DWARF5 Codecs (Iterative Fuel & Overflow Guard) -/

/-- Structurally recursive fuel-bounded ULEB128 encoder (kernel-reducible in `O(fuel)` steps,
    matching Zed's bounded iterative LEB128 encoder). -/
def encodeUlebFuel : Nat → Nat → List Nat
  | 0, n => [n % 128]
  | fuel + 1, n =>
    if n < 128 then
      [n]
    else
      (n % 128 + 128) :: encodeUlebFuel fuel (n / 128)

/-- Structurally recursive fuel-bounded SLEB128 encoder (kernel-reducible in `O(fuel)` steps). -/
def encodeSlebFuel : Nat → Int → List Nat
  | 0, z => [(z % 128).toNat]
  | fuel + 1, z =>
    if -64 ≤ z ∧ z < 64 then
      [(z % 128).toNat]
    else
      ((z % 128).toNat + 128) :: encodeSlebFuel fuel (z / 128)

/-- 10-byte 64-bit ULEB128 executable encoder. -/
def encodeUleb64 (n : Nat) : List Nat := encodeUlebFuel 10 n

/-- 10-byte 64-bit SLEB128 executable encoder. -/
def encodeSleb64 (z : Int) : List Nat := encodeSlebFuel 10 z

/-- Exact equivalence between `encodeUlebFuel` and `encodeUleb` whenever `fuel ≥ (encodeUleb n).length`. -/
theorem encodeUlebFuel_eq_encodeUleb :
    ∀ (fuel n : Nat), (encodeUleb n).length ≤ fuel → encodeUlebFuel fuel n = encodeUleb n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hlen
    have hpos := encodeUleb_length_pos n
    omega
  | succ k ih =>
    intro n hlen
    by_cases h : n < 128
    · rw [encodeUleb_eq_lt h, encodeUlebFuel]
      simp [h]
    · rw [encodeUleb_eq_ge h] at hlen ⊢
      simp only [List.length_cons] at hlen
      rw [encodeUlebFuel]
      simp only [h, ↓reduceIte]
      rw [ih (n / 128) (by omega)]

/-- Exact equivalence between `encodeSlebFuel` and `encodeSleb` whenever `fuel ≥ (encodeSleb z).length`. -/
theorem encodeSlebFuel_eq_encodeSleb :
    ∀ (fuel : Nat) (z : Int), (encodeSleb z).length ≤ fuel → encodeSlebFuel fuel z = encodeSleb z := by
  intro fuel
  induction fuel with
  | zero =>
    intro z hlen
    have hpos := encodeSleb_length_pos z
    omega
  | succ k ih =>
    intro z hlen
    by_cases h : -64 ≤ z ∧ z < 64
    · rw [encodeSleb_eq_inRange h, encodeSlebFuel]
      simp [h]
    · rw [encodeSleb_eq_outRange h] at hlen ⊢
      simp only [List.length_cons] at hlen
      rw [encodeSlebFuel]
      simp only [h, ↓reduceIte]
      rw [ih (z / 128) (by omega)]

theorem encodeUleb64_eq_encodeUleb {n : Nat} (h : n < 2 ^ 64) :
    encodeUleb64 n = encodeUleb n :=
  encodeUlebFuel_eq_encodeUleb 10 n (encodeUleb_u64_max_len h)

theorem encodeSleb64_eq_encodeSleb {z : Int} (hlo : -(2 ^ 63 : Int) ≤ z) (hhi : z < (2 ^ 63 : Int)) :
    encodeSleb64 z = encodeSleb z :=
  encodeSlebFuel_eq_encodeSleb 10 z (encodeSleb_i64_max_len hlo hhi)

/-- Fuel-bounded streaming ULEB128 decoder rejecting frames longer than `maxBytes`. -/
def decodeUlebBounded : Nat → List Nat → Option (Nat × List Nat)
  | 0, _ => none
  | _ + 1, [] => none
  | k + 1, b :: rest =>
    if b < 128 then
      some (b, rest)
    else if b < 256 then
      match decodeUlebBounded k rest with
      | none => none
      | some (v, rem) => some ((b - 128) + 128 * v, rem)
    else
      none

/-- Fuel-bounded streaming SLEB128 decoder rejecting frames longer than `maxBytes`. -/
def decodeSlebBounded : Nat → List Nat → Option (Int × List Nat)
  | 0, _ => none
  | _ + 1, [] => none
  | k + 1, b :: rest =>
    if b < 128 then
      let v : Int := if b < 64 then (b : Int) else (b : Int) - 128
      some (v, rest)
    else if b < 256 then
      match decodeSlebBounded k rest with
      | none => none
      | some (v, rem) => some (((b - 128 : Nat) : Int) + 128 * v, rem)
    else
      none

theorem decodeUlebBounded_encodeUleb_append (n maxBytes : Nat) (tail : List Nat)
    (hlen : (encodeUleb n).length ≤ maxBytes) :
    decodeUlebBounded maxBytes (encodeUleb n ++ tail) = some (n, tail) := by
  cases maxBytes with
  | zero =>
    have hpos := encodeUleb_length_pos n
    omega
  | succ k =>
    by_cases h : n < 128
    · rw [encodeUleb_eq_lt h]
      simp [decodeUlebBounded, h]
    · rw [encodeUleb_eq_ge h] at hlen ⊢
      simp only [List.length_cons] at hlen
      have ih := decodeUlebBounded_encodeUleb_append (n / 128) k tail (by omega)
      have h1 : ¬ (n % 128 + 128 < 128) := by omega
      have h2 : n % 128 + 128 < 256 := by omega
      rw [List.cons_append, decodeUlebBounded]
      simp only [h1, h2, ↓reduceIte, ih]
      congr 2
      omega
termination_by n
decreasing_by omega

theorem decodeSlebBounded_encodeSleb_append (z : Int) (maxBytes : Nat) (tail : List Nat)
    (hlen : (encodeSleb z).length ≤ maxBytes) :
    decodeSlebBounded maxBytes (encodeSleb z ++ tail) = some (z, tail) := by
  cases maxBytes with
  | zero =>
    have hpos := encodeSleb_length_pos z
    omega
  | succ k =>
    by_cases h : -64 ≤ z ∧ z < 64
    · rw [encodeSleb_eq_inRange h]
      have hlt128 : (z % 128).toNat < 128 := by omega
      simp only [List.singleton_append, decodeSlebBounded, hlt128, ↓reduceIte]
      split <;> (congr 2; omega)
    · rw [encodeSleb_eq_outRange h] at hlen ⊢
      simp only [List.length_cons] at hlen
      have ih := decodeSlebBounded_encodeSleb_append (z / 128) k tail (by omega)
      have h1 : ¬ ((z % 128).toNat + 128 < 128) := by omega
      have h2 : (z % 128).toNat + 128 < 256 := by omega
      rw [List.cons_append, decodeSlebBounded]
      simp only [h1, h2, ↓reduceIte, ih]
      congr 2
      omega
termination_by z.natAbs
decreasing_by exact int_div128_natAbs_lt h

/-- Completeness of the 10-byte DWARF5 64-bit ULEB128 decoder. -/
theorem decodeUlebBounded10_u64 {n : Nat} (h : n < 2 ^ 64) (tail : List Nat) :
    decodeUlebBounded 10 (encodeUleb n ++ tail) = some (n, tail) :=
  decodeUlebBounded_encodeUleb_append n 10 tail (encodeUleb_u64_max_len h)

/-- Completeness of the 10-byte DWARF5 64-bit SLEB128 decoder. -/
theorem decodeSlebBounded10_i64 {z : Int} (hlo : -(2 ^ 63 : Int) ≤ z) (hhi : z < (2 ^ 63 : Int))
    (tail : List Nat) :
    decodeSlebBounded 10 (encodeSleb z ++ tail) = some (z, tail) :=
  decodeSlebBounded_encodeSleb_append z 10 tail (encodeSleb_i64_max_len hlo hhi)

/-- Any stream beginning with `maxBytes` continuation bytes is safely rejected. -/
theorem decodeUlebBounded_rejects_overlong :
    ∀ (k : Nat) (bs : List Nat),
      k ≤ bs.length → (∀ b ∈ bs.take k, 128 ≤ b ∧ b < 256) →
      decodeUlebBounded k bs = none := by
  intro k
  induction k with
  | zero =>
    intro bs _ _
    rfl
  | succ k' ih =>
    intro bs hlen hcont
    cases bs with
    | nil => simp at hlen
    | cons b rest =>
      have hb := hcont b (by simp)
      have hnotlt : ¬ (b < 128) := by omega
      have hlt256 : b < 256 := hb.2
      have hrest : decodeUlebBounded k' rest = none := by
        apply ih rest (by simp at hlen; omega)
        intro x hx
        exact hcont x (by simp [hx])
      simp [decodeUlebBounded, hnotlt, hlt256, hrest]

/-! ## Part 6: Concrete Executable Witnesses (Verified via `decide` / `rfl`) -/

-- DWARF5 Section 7.6 Table 7.22 — Official ULEB128 Encoding Witnesses (via `encodeUleb64` + bridge)
theorem witness_uleb64_0 : encodeUleb64 0 = [0x00] := by decide
theorem witness_uleb64_2 : encodeUleb64 2 = [0x02] := by decide
theorem witness_uleb64_127 : encodeUleb64 127 = [0x7f] := by decide
theorem witness_uleb64_128 : encodeUleb64 128 = [0x80, 0x01] := by decide
theorem witness_uleb64_129 : encodeUleb64 129 = [0x81, 0x01] := by decide
theorem witness_uleb64_130 : encodeUleb64 130 = [0x82, 0x01] := by decide
theorem witness_uleb64_12857 : encodeUleb64 12857 = [0xb9, 0x64] := by decide
theorem witness_uleb64_624485 : encodeUleb64 624485 = [0xe5, 0x8e, 0x26] := by decide

theorem witness_uleb_624485 : encodeUleb 624485 = [0xe5, 0x8e, 0x26] := by
  rw [← encodeUleb64_eq_encodeUleb (by omega)]
  exact witness_uleb64_624485

theorem witness_uleb_decode_624485 : decodeUleb [0xe5, 0x8e, 0x26] = some 624485 := by decide

theorem witness_uleb64_u32_max :
    encodeUleb64 4294967295 = [0xff, 0xff, 0xff, 0xff, 0x0f] := by decide
theorem witness_uleb64_u64_max :
    encodeUleb64 18446744073709551615 =
      [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01] := by decide
theorem witness_uleb64_u64_max_roundtrip :
    decodeUleb (encodeUleb64 18446744073709551615) = some 18446744073709551615 := by decide
theorem witness_uleb_u64_max :
    encodeUleb 18446744073709551615 =
      [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01] := by
  rw [← encodeUleb64_eq_encodeUleb (by omega)]
  exact witness_uleb64_u64_max

-- DWARF5 Section 7.6 Table 7.23 — Official SLEB128 Encoding Witnesses (via `encodeSleb64` + bridge)
theorem witness_sleb64_0 : encodeSleb64 0 = [0x00] := by decide
theorem witness_sleb64_2 : encodeSleb64 2 = [0x02] := by decide
theorem witness_sleb64_neg2 : encodeSleb64 (-2) = [0x7e] := by decide
theorem witness_sleb64_63 : encodeSleb64 63 = [0x3f] := by decide
theorem witness_sleb64_64 : encodeSleb64 64 = [0xc0, 0x00] := by decide
theorem witness_sleb64_neg64 : encodeSleb64 (-64) = [0x40] := by decide
theorem witness_sleb64_neg65 : encodeSleb64 (-65) = [0xbf, 0x7f] := by decide
theorem witness_sleb64_127 : encodeSleb64 127 = [0xff, 0x00] := by decide
theorem witness_sleb64_neg127 : encodeSleb64 (-127) = [0x81, 0x7f] := by decide
theorem witness_sleb64_128 : encodeSleb64 128 = [0x80, 0x01] := by decide
theorem witness_sleb64_neg128 : encodeSleb64 (-128) = [0x80, 0x7f] := by decide
theorem witness_sleb64_129 : encodeSleb64 129 = [0x81, 0x01] := by decide
theorem witness_sleb64_neg129 : encodeSleb64 (-129) = [0xff, 0x7e] := by decide
theorem witness_sleb64_neg123456 : encodeSleb64 (-123456) = [0xc0, 0xbb, 0x78] := by decide

theorem witness_sleb_neg123456 : encodeSleb (-123456) = [0xc0, 0xbb, 0x78] := by
  rw [← encodeSleb64_eq_encodeSleb (by omega) (by omega)]
  exact witness_sleb64_neg123456

theorem witness_sleb_decode_neg123456 :
    decodeSleb [0xc0, 0xbb, 0x78] = some (-123456) := by decide

theorem witness_sleb64_i32_min :
    encodeSleb64 (-2147483648) = [0x80, 0x80, 0x80, 0x80, 0x78] := by decide
theorem witness_sleb64_i32_max :
    encodeSleb64 2147483647 = [0xff, 0xff, 0xff, 0xff, 0x07] := by decide
theorem witness_sleb64_i64_min :
    encodeSleb64 (-9223372036854775808) =
      [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x7f] := by decide
theorem witness_sleb64_i64_max :
    encodeSleb64 9223372036854775807 =
      [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x00] := by decide
theorem witness_sleb64_i64_min_roundtrip :
    decodeSleb (encodeSleb64 (-9223372036854775808)) = some (-9223372036854775808) := by decide
theorem witness_sleb_i64_min :
    encodeSleb (-9223372036854775808) =
      [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x7f] := by
  rw [← encodeSleb64_eq_encodeSleb (by omega) (by omega)]
  exact witness_sleb64_i64_min

-- Mixed DWARF5 Record Stream Witness (using 64-bit executable encoder + full record roundtrip)
def encodeField64 : DwarfLebField → List Nat
  | .uleb n => encodeUleb64 n
  | .sleb z => encodeSleb64 z

def encodeRecord64 : List DwarfLebField → List Nat
  | [] => []
  | f :: fs => encodeField64 f ++ encodeRecord64 fs

def sampleDwarfRecord : List DwarfLebField :=
  [.uleb 624485, .sleb (-123456), .uleb 0, .sleb 64, .sleb (-65)]

theorem witness_mixed_record64_bytes :
    encodeRecord64 sampleDwarfRecord =
      [0xe5, 0x8e, 0x26, 0xc0, 0xbb, 0x78, 0x00, 0xc0, 0x00, 0xbf, 0x7f] := by decide

theorem witness_mixed_record64_roundtrip :
    decodeRecordStream (sampleDwarfRecord.map DwarfLebField.schema)
      (encodeRecord64 sampleDwarfRecord ++ [0xaa, 0xbb]) =
      some (sampleDwarfRecord, [0xaa, 0xbb]) := by decide

/-! ## Part 7: Negative Counterexample Theorems -/

/-- Counterexample 1: Truncated LEB128 streams (missing terminating byte with MSB = 0)
    are rejected by both ULEB128 and SLEB128 decoders. -/
theorem counterexample_truncated_stream :
    decodeUleb [] = none ∧
    decodeUleb [0x80] = none ∧
    decodeUleb [0xe5, 0x8e] = none ∧
    decodeSleb [0xc0, 0xbb] = none := by decide

/-- Counterexample 2: Out-of-range byte values (`≥ 256`) are rejected. -/
theorem counterexample_invalid_byte :
    decodeUleb [256] = none ∧
    decodeUleb [300, 0] = none ∧
    decodeSleb [256] = none ∧
    decodeSleb [256, 0] = none := by decide

/-- Counterexample 3: Non-canonical overlong ULEB128 (`[0x80, 0x00]`) is well-formed
    and decodes to `0`, violating `IsCanonicalUleb` and proving that `decodeUleb` is
    NOT injective on general well-formed LEB128 frames. -/
theorem counterexample_noncanonical_uleb_breaks_bijection :
    IsWellFormedLeb [0x80, 0x00] ∧
    ¬ IsCanonicalUleb [0x80, 0x00] ∧
    decodeUleb [0x80, 0x00] = decodeUleb [0x00] ∧
    [0x80, 0x00] ≠ [0x00] ∧
    encodeUleb 0 ≠ [0x80, 0x00] := by
  refine ⟨?_, ?_, by decide, by decide, ?_⟩
  · simp [IsWellFormedLeb]
  · simp [IsCanonicalUleb, IsCanonicalUlebTail]
  · rw [encodeUleb_eq_lt (by omega)]
    decide

/-- Counterexample 4: Non-canonical overlong positive SLEB128 (`[0xbf, 0x00]` for `63`)
    breaks `IsCanonicalSleb` and right-inverse roundtrip. -/
theorem counterexample_noncanonical_sleb_pos_breaks_bijection :
    IsWellFormedLeb [0xbf, 0x00] ∧
    ¬ IsCanonicalSleb [0xbf, 0x00] ∧
    decodeSleb [0xbf, 0x00] = some 63 ∧
    encodeSleb 63 ≠ [0xbf, 0x00] := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · simp [IsWellFormedLeb]
  · simp [IsCanonicalSleb]
  · rw [encodeSleb_eq_inRange (by omega)]
    decide

/-- Counterexample 5: Non-canonical overlong negative SLEB128 (`[0xff, 0x7f]` for `-1`)
    breaks `IsCanonicalSleb` and right-inverse roundtrip. -/
theorem counterexample_noncanonical_sleb_neg_breaks_bijection :
    IsWellFormedLeb [0xff, 0x7f] ∧
    ¬ IsCanonicalSleb [0xff, 0x7f] ∧
    decodeSleb [0xff, 0x7f] = some (-1) ∧
    encodeSleb (-1) ≠ [0xff, 0x7f] := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · simp [IsWellFormedLeb]
  · simp [IsCanonicalSleb]
  · rw [encodeSleb_eq_inRange (by omega)]
    decide

/-- Counterexample 6: ULEB128 / SLEB128 sign-bit confusion — `encodeUleb 64 = [0x40]`
    is valid under `decodeSleb` but decodes to `-64 ≠ 64`. -/
theorem counterexample_uleb_sleb_confusion_64 :
    encodeUleb 64 = [0x40] ∧
    decodeSleb (encodeUleb 64) = some (-64) ∧
    decodeSleb (encodeUleb 64) ≠ some (64 : Int) := by
  have h64 : encodeUleb 64 = [0x40] := encodeUleb_eq_lt (by omega)
  rw [h64]
  decide

/-- Counterexample 7: A buggy SLEB128 decoder that omits sign extension on the final
    byte fails roundtrip on negative integers (witnessed at `-1` and `-123456`). -/
def buggyDecodeSlebNoSignExt : List Nat → Option Int
  | [] => none
  | b :: rest =>
    if b < 128 then
      some (b : Int)
    else if b < 256 then
      match buggyDecodeSlebNoSignExt rest with
      | none => none
      | some v => some (((b - 128 : Nat) : Int) + 128 * v)
    else
      none

theorem counterexample_buggy_sleb_no_sign_ext :
    buggyDecodeSlebNoSignExt (encodeSleb (-1)) = some 127 ∧
    buggyDecodeSlebNoSignExt (encodeSleb (-1)) ≠ some (-1) ∧
    buggyDecodeSlebNoSignExt (encodeSleb (-123456)) ≠ some (-123456) := by
  have hm1 : encodeSleb (-1) = [0x7f] := by
    rw [encodeSleb_eq_inRange (by omega)]
    rfl
  rw [hm1, witness_sleb_neg123456]
  decide

/-- Counterexample 8: An 11-byte LEB128 sequence is rejected by the 10-byte 64-bit
    DWARF5 bounded decoders even though it is a well-formed arbitrary-precision LEB128. -/
def overlong11Bytes : List Nat :=
  [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01]

theorem counterexample_overlong_11bytes_rejected :
    IsWellFormedLeb overlong11Bytes ∧
    decodeUlebBounded 10 overlong11Bytes = none ∧
    decodeSlebBounded 10 overlong11Bytes = none := by
  refine ⟨?_, by decide, by decide⟩
  simp [overlong11Bytes, IsWellFormedLeb]

end ZedVerify.W92.Dwarf5Uleb128Sleb128RoundtripSound
