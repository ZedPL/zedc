/-!
# W102_Base64Roundtrip

Self-contained, stdlib-only Lean 4 formalization of RFC 4648 Section 4 Base64
3-byte ↔ 4-sextet encoding and decoding over `UInt8` / `Nat`.

Core kernel-checked theorems:
1. Alphabet bijection: `decodeChar (encodeSextet s) = some s` (`s < 64`) and
   `encodeSextet s = c` whenever `decodeChar c = some s`.
2. Full roundtrip for all byte-stream lengths (`0, 1, 2 mod 3`):
   `decode (encode bytes) = some bytes`, plus `encode_injective`.
3. Strict canonical bijection: `decode cs = some bs ↔ encode bs = cs`.
4. Rejection of invalid lengths (`len % 4 ≠ 0`), misplaced padding (`=` in
   pos 0, pos 1, pos 2 without pos 3, or any non-final quantum), and
   non-canonical non-zero pad bits (RFC 4648 §3.5).
5. RFC 4648 §10 test vectors and a negative-control theorem showing that
   omitting canonical pad-bit checking breaks bijection (malleability).
-/

namespace W102.Base64Roundtrip

/-! ## 1. RFC 4648 Alphabet and Padding Byte -/

/-- ASCII `'='` (0x3D = 61), the RFC 4648 Base64 padding character. -/
def padByte : UInt8 := 61

/-- Encode a 6-bit sextet (`0 ≤ s < 64`) to its RFC 4648 Base64 ASCII byte. -/
def encodeSextet (s : Nat) : UInt8 :=
  if s < 26 then UInt8.ofNat (s + 65)
  else if s < 52 then UInt8.ofNat (s - 26 + 97)
  else if s < 62 then UInt8.ofNat (s - 52 + 48)
  else if s == 62 then 43
  else 47

/-- Decode an RFC 4648 Base64 ASCII byte to its 6-bit sextet (`0 ≤ s < 64`).
    Padding `'='` (61) and all non-alphabet bytes return `none`. -/
def decodeChar (c : UInt8) : Option Nat :=
  let n := c.toNat
  if 65 ≤ n && n ≤ 90 then some (n - 65)
  else if 97 ≤ n && n ≤ 122 then some (n - 97 + 26)
  else if 48 ≤ n && n ≤ 57 then some (n - 48 + 52)
  else if n == 43 then some 62
  else if n == 47 then some 63
  else none

private theorem uint8_ofNat_toNat_of_lt {n : Nat} (h : n < 256) :
    (UInt8.ofNat n).toNat = n := by simp [Nat.mod_eq_of_lt h]

private theorem decodeChar_encodeSextet_fin :
    ∀ s : Fin 64, decodeChar (encodeSextet s.val) = some s.val := by decide

theorem decodeChar_encodeSextet (s : Nat) (hs : s < 64) :
    decodeChar (encodeSextet s) = some s := decodeChar_encodeSextet_fin ⟨s, hs⟩

theorem decodeChar_lt_64 (c : UInt8) (s : Nat) (h : decodeChar c = some s) : s < 64 := by
  unfold decodeChar at h; dsimp only at h
  split at h
  · rename_i h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; injection h with hs; omega
  · split at h
    · rename_i _ h2; simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; injection h with hs; omega
    · split at h
      · rename_i _ _ h3; simp only [Bool.and_eq_true, decide_eq_true_eq] at h3; injection h with hs; omega
      · split at h
        · injection h with hs; omega
        · split at h
          · injection h with hs; omega
          · contradiction

theorem encodeSextet_decodeChar (c : UInt8) (s : Nat) (h : decodeChar c = some s) :
    encodeSextet s = c := by
  have hc : UInt8.ofNat c.toNat = c := UInt8.ofNat_toNat
  unfold decodeChar at h; dsimp only at h
  split at h
  · rename_i h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    injection h with hs; subst hs; unfold encodeSextet
    rw [ite_eq_left (by omega), show c.toNat - 65 + 65 = c.toNat by omega]; exact hc
  · split at h
    · rename_i _ h2; simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      injection h with hs; subst hs; unfold encodeSextet
      rw [ite_eq_right (by omega), ite_eq_left (by omega),
          show c.toNat - 97 + 26 - 26 + 97 = c.toNat by omega]; exact hc
    · split at h
      · rename_i _ _ h3; simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
        injection h with hs; subst hs; unfold encodeSextet
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
            show c.toNat - 48 + 52 - 52 + 48 = c.toNat by omega]; exact hc
      · split at h
        · rename_i _ _ _ h4; have hcn : c.toNat = 43 := by simpa using h4
          injection h with hs; subst hs; rw [← hc, hcn]; rfl
        · split at h
          · rename_i _ _ _ _ h5; have hcn : c.toNat = 47 := by simpa using h5
            injection h with hs; subst hs; rw [← hc, hcn]; rfl
          · contradiction

theorem decodeChar_pad : decodeChar padByte = none := rfl

theorem encodeSextet_ne_pad (s : Nat) (hs : s < 64) : encodeSextet s ≠ padByte := by
  intro heq; have h1 := decodeChar_encodeSextet s hs; rw [heq, decodeChar_pad] at h1; contradiction

/-! ## 2. 3-Byte ↔ 4-Sextet Quantum and Stream Codec -/

def encode3 (b0 b1 b2 : UInt8) : List UInt8 :=
  [ encodeSextet (b0.toNat / 4),
    encodeSextet ((b0.toNat % 4) * 16 + b1.toNat / 16),
    encodeSextet ((b1.toNat % 16) * 4 + b2.toNat / 64),
    encodeSextet (b2.toNat % 64) ]

def encode2 (b0 b1 : UInt8) : List UInt8 :=
  [ encodeSextet (b0.toNat / 4),
    encodeSextet ((b0.toNat % 4) * 16 + b1.toNat / 16),
    encodeSextet ((b1.toNat % 16) * 4),
    padByte ]

def encode1 (b0 : UInt8) : List UInt8 :=
  [ encodeSextet (b0.toNat / 4), encodeSextet ((b0.toNat % 4) * 16), padByte, padByte ]

def decode3 (c0 c1 c2 c3 : UInt8) : Option (List UInt8) :=
  match decodeChar c0, decodeChar c1, decodeChar c2, decodeChar c3 with
  | some s0, some s1, some s2, some s3 =>
      some [ UInt8.ofNat (s0 * 4 + s1 / 16),
             UInt8.ofNat ((s1 % 16) * 16 + s2 / 4),
             UInt8.ofNat ((s2 % 4) * 64 + s3) ]
  | _, _, _, _ => none

/-- Decode `c0 c1 c2 '='` into 2 bytes, enforcing RFC 4648 §3.5 (`s2 % 4 == 0`). -/
def decode2 (c0 c1 c2 : UInt8) : Option (List UInt8) :=
  match decodeChar c0, decodeChar c1, decodeChar c2 with
  | some s0, some s1, some s2 =>
      if s2 % 4 == 0 then
        some [ UInt8.ofNat (s0 * 4 + s1 / 16), UInt8.ofNat ((s1 % 16) * 16 + s2 / 4) ]
      else none
  | _, _, _ => none

/-- Decode `c0 c1 '=' '='` into 1 byte, enforcing RFC 4648 §3.5 (`s1 % 16 == 0`). -/
def decode1 (c0 c1 : UInt8) : Option (List UInt8) :=
  match decodeChar c0, decodeChar c1 with
  | some s0, some s1 =>
      if s1 % 16 == 0 then some [ UInt8.ofNat (s0 * 4 + s1 / 16) ] else none
  | _, _ => none

def encode : List UInt8 → List UInt8
  | [] => []
  | [b0] => encode1 b0
  | [b0, b1] => encode2 b0 b1
  | b0 :: b1 :: b2 :: rest => encode3 b0 b1 b2 ++ encode rest

def decode : List UInt8 → Option (List UInt8)
  | [] => some []
  | [c0, c1, c2, c3] =>
      if c2 == padByte && c3 == padByte then decode1 c0 c1
      else if c3 == padByte then decode2 c0 c1 c2
      else decode3 c0 c1 c2 c3
  | c0 :: c1 :: c2 :: c3 :: r :: rs =>
      match decode3 c0 c1 c2 c3, decode (r :: rs) with
      | some bs, some tail => some (bs ++ tail)
      | _, _ => none
  | _ => none

/-! ## 3. Quantum-Level Roundtrip and Canonical Bijection Lemmas -/

theorem decode1_encode1 (b0 : UInt8) :
    decode1 (encodeSextet (b0.toNat / 4)) (encodeSextet ((b0.toNat % 4) * 16)) = some [b0] := by
  have hb0 := b0.toNat_lt; unfold decode1
  rw [decodeChar_encodeSextet _ (by omega), decodeChar_encodeSextet _ (by omega)]
  have hmod : ((b0.toNat % 4) * 16) % 16 = 0 := by omega
  have hr0 : (b0.toNat / 4) * 4 + ((b0.toNat % 4) * 16) / 16 = b0.toNat := by omega
  simp only [hmod, beq_self_eq_true, ↓reduceIte, hr0, UInt8.ofNat_toNat]

theorem decode2_encode2 (b0 b1 : UInt8) :
    decode2 (encodeSextet (b0.toNat / 4))
            (encodeSextet ((b0.toNat % 4) * 16 + b1.toNat / 16))
            (encodeSextet ((b1.toNat % 16) * 4)) = some [b0, b1] := by
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; unfold decode2
  rw [decodeChar_encodeSextet _ (by omega), decodeChar_encodeSextet _ (by omega),
      decodeChar_encodeSextet _ (by omega)]
  have hmod : ((b1.toNat % 16) * 4) % 4 = 0 := by omega
  have hr0 : (b0.toNat / 4) * 4 + ((b0.toNat % 4) * 16 + b1.toNat / 16) / 16 = b0.toNat := by omega
  have hr1 : (((b0.toNat % 4) * 16 + b1.toNat / 16) % 16) * 16 +
             ((b1.toNat % 16) * 4) / 4 = b1.toNat := by omega
  simp only [hmod, beq_self_eq_true, ↓reduceIte, hr0, hr1, UInt8.ofNat_toNat]

theorem decode3_encode3 (b0 b1 b2 : UInt8) :
    decode3 (encodeSextet (b0.toNat / 4))
            (encodeSextet ((b0.toNat % 4) * 16 + b1.toNat / 16))
            (encodeSextet ((b1.toNat % 16) * 4 + b2.toNat / 64))
            (encodeSextet (b2.toNat % 64)) = some [b0, b1, b2] := by
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt; unfold decode3
  rw [decodeChar_encodeSextet _ (by omega), decodeChar_encodeSextet _ (by omega),
      decodeChar_encodeSextet _ (by omega), decodeChar_encodeSextet _ (by omega)]
  have hr0 : (b0.toNat / 4) * 4 + ((b0.toNat % 4) * 16 + b1.toNat / 16) / 16 = b0.toNat := by omega
  have hr1 : (((b0.toNat % 4) * 16 + b1.toNat / 16) % 16) * 16 +
             ((b1.toNat % 16) * 4 + b2.toNat / 64) / 4 = b1.toNat := by omega
  have hr2 : (((b1.toNat % 16) * 4 + b2.toNat / 64) % 4) * 64 + b2.toNat % 64 = b2.toNat := by omega
  simp only [hr0, hr1, hr2, UInt8.ofNat_toNat]

theorem encode1_of_decode1 {c0 c1 : UInt8} {bs : List UInt8} (h : decode1 c0 c1 = some bs) :
    ∃ b0, bs = [b0] ∧ encode1 b0 = [c0, c1, padByte, padByte] := by
  unfold decode1 at h
  cases h0 : decodeChar c0 with
  | none => simp [h0] at h
  | some s0 =>
    cases h1 : decodeChar c1 with
    | none => simp [h0, h1] at h
    | some s1 =>
      simp only [h0, h1] at h; split at h
      · rename_i hmod
        have hs0 := decodeChar_lt_64 c0 s0 h0; have hs1 := decodeChar_lt_64 c1 s1 h1
        have hm : s1 % 16 = 0 := by simpa using hmod
        injection h with hbs; refine ⟨UInt8.ofNat (s0 * 4 + s1 / 16), hbs.symm, ?_⟩
        unfold encode1
        rw [uint8_ofNat_toNat_of_lt (by omega), show (s0 * 4 + s1 / 16) / 4 = s0 by omega,
            show ((s0 * 4 + s1 / 16) % 4) * 16 = s1 by omega,
            encodeSextet_decodeChar c0 s0 h0, encodeSextet_decodeChar c1 s1 h1]
      · contradiction

theorem encode2_of_decode2 {c0 c1 c2 : UInt8} {bs : List UInt8} (h : decode2 c0 c1 c2 = some bs) :
    ∃ b0 b1, bs = [b0, b1] ∧ encode2 b0 b1 = [c0, c1, c2, padByte] := by
  unfold decode2 at h
  cases h0 : decodeChar c0 with
  | none => simp [h0] at h
  | some s0 =>
    cases h1 : decodeChar c1 with
    | none => simp [h0, h1] at h
    | some s1 =>
      cases h2 : decodeChar c2 with
      | none => simp [h0, h1, h2] at h
      | some s2 =>
        simp only [h0, h1, h2] at h; split at h
        · rename_i hmod
          have hs0 := decodeChar_lt_64 c0 s0 h0; have hs1 := decodeChar_lt_64 c1 s1 h1
          have hs2 := decodeChar_lt_64 c2 s2 h2; have hm : s2 % 4 = 0 := by simpa using hmod
          injection h with hbs
          refine ⟨UInt8.ofNat (s0 * 4 + s1 / 16), UInt8.ofNat ((s1 % 16) * 16 + s2 / 4),
                  hbs.symm, ?_⟩
          unfold encode2
          rw [uint8_ofNat_toNat_of_lt (by omega), uint8_ofNat_toNat_of_lt (by omega),
              show (s0 * 4 + s1 / 16) / 4 = s0 by omega,
              show ((s0 * 4 + s1 / 16) % 4) * 16 + ((s1 % 16) * 16 + s2 / 4) / 16 = s1 by omega,
              show (((s1 % 16) * 16 + s2 / 4) % 16) * 4 = s2 by omega,
              encodeSextet_decodeChar c0 s0 h0, encodeSextet_decodeChar c1 s1 h1,
              encodeSextet_decodeChar c2 s2 h2]
        · contradiction

theorem encode3_of_decode3 {c0 c1 c2 c3 : UInt8} {bs : List UInt8}
    (h : decode3 c0 c1 c2 c3 = some bs) :
    ∃ b0 b1 b2, bs = [b0, b1, b2] ∧ encode3 b0 b1 b2 = [c0, c1, c2, c3] := by
  unfold decode3 at h
  cases h0 : decodeChar c0 with
  | none => simp [h0] at h
  | some s0 =>
    cases h1 : decodeChar c1 with
    | none => simp [h0, h1] at h
    | some s1 =>
      cases h2 : decodeChar c2 with
      | none => simp [h0, h1, h2] at h
      | some s2 =>
        cases h3 : decodeChar c3 with
        | none => simp [h0, h1, h2, h3] at h
        | some s3 =>
          simp only [h0, h1, h2, h3] at h
          have hs0 := decodeChar_lt_64 c0 s0 h0; have hs1 := decodeChar_lt_64 c1 s1 h1
          have hs2 := decodeChar_lt_64 c2 s2 h2; have hs3 := decodeChar_lt_64 c3 s3 h3
          injection h with hbs
          refine ⟨UInt8.ofNat (s0 * 4 + s1 / 16), UInt8.ofNat ((s1 % 16) * 16 + s2 / 4),
                  UInt8.ofNat ((s2 % 4) * 64 + s3), hbs.symm, ?_⟩
          unfold encode3
          rw [uint8_ofNat_toNat_of_lt (by omega), uint8_ofNat_toNat_of_lt (by omega),
              uint8_ofNat_toNat_of_lt (by omega),
              show (s0 * 4 + s1 / 16) / 4 = s0 by omega,
              show ((s0 * 4 + s1 / 16) % 4) * 16 + ((s1 % 16) * 16 + s2 / 4) / 16 = s1 by omega,
              show (((s1 % 16) * 16 + s2 / 4) % 16) * 4 + ((s2 % 4) * 64 + s3) / 64 = s2 by omega,
              show ((s2 % 4) * 64 + s3) % 64 = s3 by omega,
              encodeSextet_decodeChar c0 s0 h0, encodeSextet_decodeChar c1 s1 h1,
              encodeSextet_decodeChar c2 s2 h2, encodeSextet_decodeChar c3 s3 h3]

/-! ## 4. Main Roundtrip, Length, and Bijection Theorems -/

theorem encode_length (bytes : List UInt8) :
    (encode bytes).length = ((bytes.length + 2) / 3) * 4 := by
  match bytes with
  | [] => rfl
  | [_] => simp [encode, encode1]
  | [_, _] => simp [encode, encode2]
  | _ :: _ :: _ :: rest =>
      simp only [encode, encode3, List.length_append, List.length_cons, List.length_nil]
      rw [encode_length rest]; omega

theorem encode_nonempty {bytes : List UInt8} (h : bytes ≠ []) : encode bytes ≠ [] := by
  match bytes with
  | [] => contradiction
  | [_] => simp [encode, encode1]
  | [_, _] => simp [encode, encode2]
  | _ :: _ :: _ :: _ => simp [encode, encode3]

/-- Main Roundtrip Theorem: `decode (encode bytes) = some bytes` for all lengths `0, 1, 2 (mod 3)`. -/
theorem decode_encode (bytes : List UInt8) : decode (encode bytes) = some bytes := by
  match bytes with
  | [] => rfl
  | [b0] =>
      simp only [encode, encode1, decode, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      exact decode1_encode1 b0
  | [b0, b1] =>
      have hb1 := b1.toNat_lt
      have hbeq : (encodeSextet ((b1.toNat % 16) * 4) == padByte) = false :=
        beq_false_of_ne (encodeSextet_ne_pad _ (by omega))
      simp only [encode, encode2, decode, hbeq, beq_self_eq_true, Bool.false_and,
                 Bool.false_eq_true, ↓reduceIte]
      exact decode2_encode2 b0 b1
  | b0 :: b1 :: b2 :: rest =>
      have hb2 := b2.toNat_lt
      have hbeq3 : (encodeSextet (b2.toNat % 64) == padByte) = false :=
        beq_false_of_ne (encodeSextet_ne_pad _ (by omega))
      cases hrest : rest with
      | nil =>
          simp only [encode, encode3, List.append_nil, decode, hbeq3, Bool.and_false,
                     Bool.false_eq_true, ↓reduceIte]
          exact decode3_encode3 b0 b1 b2
      | cons r0 rs =>
          have hne : encode (r0 :: rs) ≠ [] := encode_nonempty (by simp)
          cases henc : encode (r0 :: rs) with
          | nil => exact absurd henc hne
          | cons c4 cs =>
              have ih := decode_encode (r0 :: rs); rw [henc] at ih
              simp only [encode, encode3, List.cons_append, List.nil_append, henc, decode]
              rw [decode3_encode3 b0 b1 b2, ih]; rfl

theorem decode_encode_mod3_eq0 (bytes : List UInt8) (_h : bytes.length % 3 = 0) :
    decode (encode bytes) = some bytes := decode_encode bytes
theorem decode_encode_mod3_eq1 (bytes : List UInt8) (_h : bytes.length % 3 = 1) :
    decode (encode bytes) = some bytes := decode_encode bytes
theorem decode_encode_mod3_eq2 (bytes : List UInt8) (_h : bytes.length % 3 = 2) :
    decode (encode bytes) = some bytes := decode_encode bytes

theorem encode_injective {a b : List UInt8} (h : encode a = encode b) : a = b := by
  have ha := decode_encode a; have hb := decode_encode b
  rw [h] at ha; rw [ha] at hb; exact Option.some.inj hb

theorem encode_decode : ∀ (cs bs : List UInt8), decode cs = some bs → encode bs = cs
  | [], bs, h => by simp only [decode] at h; injection h with hbs; subst hbs; rfl
  | [c0, c1, c2, c3], bs, h => by
      simp only [decode] at h; split at h
      · rename_i hpad; simp only [Bool.and_eq_true, beq_iff_eq] at hpad
        rcases encode1_of_decode1 h with ⟨b0, rfl, henc⟩; rw [encode, henc, hpad.1, hpad.2]
      · split at h
        · rename_i _ hpad3; have hc3 : c3 = padByte := by simpa using hpad3
          rcases encode2_of_decode2 h with ⟨b0, b1, rfl, henc⟩; rw [encode, henc, hc3]
        · rcases encode3_of_decode3 h with ⟨b0, b1, b2, rfl, henc⟩; simp [encode, henc]
  | c0 :: c1 :: c2 :: c3 :: r :: rs, bs, h => by
      simp only [decode] at h
      cases hd3 : decode3 c0 c1 c2 c3 with
      | none => simp [hd3] at h
      | some head =>
        cases hdt : decode (r :: rs) with
        | none => simp [hd3, hdt] at h
        | some tail =>
          simp only [hd3, hdt] at h; injection h with hbs; subst hbs
          rcases encode3_of_decode3 hd3 with ⟨b0, b1, b2, rfl, henc⟩
          have ih := encode_decode (r :: rs) tail hdt
          simp only [List.cons_append, List.nil_append, encode, henc, ih]
  | [_], _, h => by simp [decode] at h
  | [_, _], _, h => by simp [decode] at h
  | [_, _, _], _, h => by simp [decode] at h

/-- Complete RFC 4648 Bijection Theorem: `decode cs = some bs ↔ encode bs = cs`. -/
theorem decode_eq_some_iff_encode_eq (cs bs : List UInt8) :
    decode cs = some bs ↔ encode bs = cs :=
  ⟨encode_decode cs bs, fun h => h ▸ decode_encode bs⟩

/-! ## 5. Rejection of Invalid Lengths and Invalid Padding -/

theorem decode_rejects_bad_length (cs : List UInt8) (h : cs.length % 4 ≠ 0) :
    decode cs = none := by
  cases hd : decode cs with
  | none => rfl
  | some bs => have henc := encode_decode cs bs hd; have hlen := encode_length bs; rw [henc] at hlen; omega

theorem decode_rejects_pad_in_pos0 (c1 c2 c3 : UInt8) (rest : List UInt8) :
    decode (padByte :: c1 :: c2 :: c3 :: rest) = none := by
  cases rest with
  | nil =>
      simp only [decode]; split
      · simp [decode1, decodeChar_pad]
      · split <;> simp [decode2, decode3, decodeChar_pad]
  | cons _ _ => simp [decode, decode3, decodeChar_pad]

theorem decode_rejects_pad_in_pos1 (c0 c2 c3 : UInt8) (rest : List UInt8) :
    decode (c0 :: padByte :: c2 :: c3 :: rest) = none := by
  cases rest with
  | nil =>
      simp only [decode]; split
      · simp [decode1, decodeChar_pad]
      · split <;> simp [decode2, decode3, decodeChar_pad]
  | cons _ _ => simp [decode, decode3, decodeChar_pad]

theorem decode_rejects_pad_in_pos2_without_pos3 (c0 c1 c3 : UInt8) (h : c3 ≠ padByte) :
    decode [c0, c1, padByte, c3] = none := by
  have hbeq : (c3 == padByte) = false := beq_false_of_ne h
  simp [decode, hbeq, decode3, decodeChar_pad]

theorem decode_rejects_interior_pad (c0 c1 c2 c3 : UInt8) (rest : List UInt8)
    (hrest : rest ≠ []) (hpad : c0 = padByte ∨ c1 = padByte ∨ c2 = padByte ∨ c3 = padByte) :
    decode (c0 :: c1 :: c2 :: c3 :: rest) = none := by
  cases rest with
  | nil => exact absurd rfl hrest
  | cons _ _ => rcases hpad with rfl | rfl | rfl | rfl <;> simp [decode, decode3, decodeChar_pad]

theorem decode_rejects_noncanonical_pad2 (s0 s1 : Nat)
    (hs0 : s0 < 64) (hs1 : s1 < 64) (hbad : s1 % 16 ≠ 0) :
    decode [encodeSextet s0, encodeSextet s1, padByte, padByte] = none := by
  have hbeq : (s1 % 16 == 0) = false := beq_false_of_ne hbad
  simp [decode, decode1, decodeChar_encodeSextet s0 hs0, decodeChar_encodeSextet s1 hs1, hbeq]

theorem decode_rejects_noncanonical_pad1 (s0 s1 s2 : Nat)
    (hs0 : s0 < 64) (hs1 : s1 < 64) (hs2 : s2 < 64) (hbad : s2 % 4 ≠ 0) :
    decode [encodeSextet s0, encodeSextet s1, encodeSextet s2, padByte] = none := by
  have hbp : (encodeSextet s2 == padByte) = false := beq_false_of_ne (encodeSextet_ne_pad s2 hs2)
  have hbeq : (s2 % 4 == 0) = false := beq_false_of_ne hbad
  simp [decode, hbp, decode2, decodeChar_encodeSextet s0 hs0,
        decodeChar_encodeSextet s1 hs1, decodeChar_encodeSextet s2 hs2, hbeq]

/-! ## 6. RFC 4648 Section 10 Test Vectors and Negative Control -/

/-- RFC 4648 §10 test vectors (`""`, `"f"`, `"fo"`, `"foo"`, `"foob"`, `"fooba"`, `"foobar"`). -/
theorem rfc4648_test_vectors :
    encode [] = [] ∧ encode [102] = [90, 103, 61, 61] ∧
    encode [102, 111] = [90, 109, 56, 61] ∧ encode [102, 111, 111] = [90, 109, 57, 118] ∧
    encode [102, 111, 111, 98] = [90, 109, 57, 118, 89, 103, 61, 61] ∧
    encode [102, 111, 111, 98, 97] = [90, 109, 57, 118, 89, 109, 69, 61] ∧
    encode [102, 111, 111, 98, 97, 114] = [90, 109, 57, 118, 89, 109, 70, 121] := by decide

/-- Negative control: omitting canonical zero-pad checking (`s1 % 16 == 0`) allows
    `"Zg=="` and `"Zh=="` to both decode to `[102]` (`"f"`), breaking bijection. -/
def buggyDecode1NoCanon (c0 c1 : UInt8) : Option (List UInt8) :=
  match decodeChar c0, decodeChar c1 with
  | some s0, some s1 => some [UInt8.ofNat (s0 * 4 + s1 / 16)]
  | _, _ => none

theorem neg_ctrl_noncanonical_pad_breaks_bijection :
    ∃ (c0 c1 c1' : UInt8) (bs : List UInt8),
      c1 ≠ c1' ∧ buggyDecode1NoCanon c0 c1 = some bs ∧
      buggyDecode1NoCanon c0 c1' = some bs ∧ decode [c0, c1', padByte, padByte] = none := by
  refine ⟨90, 103, 104, [102], ?_⟩; decide

/-! ## 7. Zero-Trust Axiom Audit -/

/-- info: 'W102.Base64Roundtrip.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decode_encode
/-- info: 'W102.Base64Roundtrip.decode_eq_some_iff_encode_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decode_eq_some_iff_encode_eq
/-- info: 'W102.Base64Roundtrip.decode_rejects_bad_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decode_rejects_bad_length
/-- info: 'W102.Base64Roundtrip.decode_rejects_interior_pad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decode_rejects_interior_pad
/-- info: 'W102.Base64Roundtrip.decode_rejects_noncanonical_pad2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decode_rejects_noncanonical_pad2
/--
info: 'W102.Base64Roundtrip.neg_ctrl_noncanonical_pad_breaks_bijection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms neg_ctrl_noncanonical_pad_breaks_bijection

end W102.Base64Roundtrip
