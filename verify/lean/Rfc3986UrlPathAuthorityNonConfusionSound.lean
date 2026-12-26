/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  RFC 3986 URL Percent-Encoding and Path/Authority Boundary Preservation Soundness (CLAUDE_AUDIT Z16)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler & standard library)
  Module: verify/lean/Rfc3986UrlPathAuthorityNonConfusionSound.lean
  Grounded in:
    - zed/lib/codec/url_percent.zed (`guard_authorityless_path`, `format_safe_path`,
      `parse_uri`, `format_uri`, `resolve_reference`, `normalize_uri`, `percent_encode`,
      `percent_decode`, `form_encode_component`, `form_decode_component`)
    - zed/lib/codec/url_percent_helpers.zed (`is_alpha`, `is_digit`, `is_unreserved`,
      `is_sub_delim`, `is_pchar_raw`, `keep_unencoded`, `percent_encode_raw`,
      `check_percent_escapes`, `decode_percent_unchecked`, `hex_val`, `hex_upper_byte`)
    - zed/lib/codec/url_percent_path_helpers.zed (`remove_dot_segments_raw`, `merge_paths_raw`)
    - zed/lib/codec/tests/audit_claude_z16_url_percent_rtg_tests.zed
      (`test_authorityless_double_slash_guard`, exact Z16 reproducers #1 and #2)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering:

    Part 1 — RFC 3986 Byte Alphabet, Reserved vs. Unreserved Disjointness, Hex Nibbles,
             and EncodeSet Predicates
    Part 2 — Percent-Encoding, Strict Fail-Closed Percent-Decoding, Exact Roundtrip
             Invertibility, Reserved/Unreserved Delimiter Preservation, and Non-Injection
             of `//`, `?`, and `#`
    Part 3 — RFC 3986 URI Core Parser/Formatter, Authority-Less `//` Guard (`/.`),
             Relative-Path Colon Guard (`./`), Reference Resolution, and URI Normalization
             Authority-Boundary Preservation (CLAUDE_AUDIT Z16)
    Part 4 — Constructive Negative-Control Refutation Theorems (`CE1`–`CE6`) Proving
             Soundness Breaks When Guards or Encoding Rules Are Omitted
    Part 5 — Executable `rfl` / `decide` Witnesses (Including Exact CLAUDE_AUDIT Z16 Reproducers)
    Part 6 — Master RFC 3986 Z16 Soundness Theorem & Zero-Trust `#print axioms` Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/Rfc3986UrlPathAuthorityNonConfusionSound.lean
-/

namespace ZedVerify.Rfc3986UrlPathAuthorityNonConfusionSound

/-! ============================================================================
    Part 1: RFC 3986 Byte Alphabet, Character Classes, and Disjointness
    ============================================================================ -/

/-- ASCII byte constants matching `zed/lib/codec/url_percent_helpers.zed`. -/
def bSpace    : Nat := 32  -- ' '
def bHash     : Nat := 35  -- '#'
def bPercent  : Nat := 37  -- '%'
def bPlus     : Nat := 43  -- '+'
def bHyphen   : Nat := 45  -- '-'
def bDot      : Nat := 46  -- '.'
def bSlash    : Nat := 47  -- '/'
def bColon    : Nat := 58  -- ':'
def bQMark    : Nat := 63  -- '?'
def bAt       : Nat := 64  -- '@'
def bLBracket : Nat := 91  -- '['
def bRBracket : Nat := 93  -- ']'
def bUnder    : Nat := 95  -- '_'
def bTilde    : Nat := 126 -- '~'

/-- Byte range predicate (`int[0..=255]` in Zed). -/
def IsByte (b : Nat) : Prop := b < 256

/-- All elements of a byte list are valid 8-bit unsigned bytes. -/
def AllBytes (bs : List Nat) : Prop := ∀ b ∈ bs, IsByte b

/-- Decidable helper to discharge `AllBytes` on concrete byte lists. -/
theorem allBytes_of_all_lt256 {bs : List Nat}
    (h : bs.all (fun b => decide (b < 256)) = true) : AllBytes bs := by
  intro b hb
  unfold IsByte
  exact of_decide_eq_true (List.all_eq_true.mp h b hb)

/-- RFC 3986 `ALPHA` (`A-Z` or `a-z`). -/
def isAlpha (b : Nat) : Bool :=
  (65 <= b && b <= 90) || (97 <= b && b <= 122)

/-- RFC 3986 `DIGIT` (`0-9`). -/
def isDigit (b : Nat) : Bool :=
  48 <= b && b <= 57

/-- RFC 3986 §3.1 scheme continuation character (`ALPHA / DIGIT / "+" / "-" / "."`). -/
def isSchemeChar (b : Nat) : Bool :=
  isAlpha b || isDigit b || b == bPlus || b == bHyphen || b == bDot

/-- Converts an ASCII hex digit byte to `some n` (`n < 16`), or `none` if invalid. -/
def hexVal (b : Nat) : Option Nat :=
  if 48 <= b && b <= 57 then some (b - 48)
  else if 65 <= b && b <= 70 then some (b - 65 + 10)
  else if 97 <= b && b <= 102 then some (b - 97 + 10)
  else none

/-- RFC 3986 `HEXDIG` (`0-9`, `A-F`, `a-f`). -/
def isHexdig (b : Nat) : Bool :=
  (hexVal b).isSome

/-- Converts a nibble `0..15` to its uppercase ASCII hexadecimal byte (`0-9`, `A-F`). -/
def hexUpperByte (n : Nat) : Nat :=
  if n <= 9 then 48 + n else 65 + (n - 10)

/-- RFC 3986 §2.3 `unreserved` (`ALPHA / DIGIT / "-" / "." / "_" / "~"`). -/
def isUnreserved (b : Nat) : Bool :=
  isAlpha b || isDigit b || b == bHyphen || b == bDot || b == bUnder || b == bTilde

/-- RFC 3986 §2.2 `gen-delims` (`":" / "/" / "?" / "#" / "[" / "]" / "@"`). -/
def isGenDelim (b : Nat) : Bool :=
  b == bColon || b == bSlash || b == bQMark || b == bHash ||
  b == bLBracket || b == bRBracket || b == bAt

/-- RFC 3986 §2.2 `sub-delims` (`! $ & ' ( ) * + , ; =`). -/
def isSubDelim (b : Nat) : Bool :=
  b == 33 || b == 36 || b == 38 || b == 39 || b == 40 || b == 41 ||
  b == 42 || b == 43 || b == 44 || b == 59 || b == 61

/-- RFC 3986 §2.2 `reserved` (`gen-delims / sub-delims`). -/
def isReserved (b : Nat) : Bool :=
  isGenDelim b || isSubDelim b

/-- Unencoded RFC 3986 §3.3 `pchar` (`unreserved / sub-delims / ":" / "@"`). -/
def isPcharRaw (b : Nat) : Bool :=
  isUnreserved b || isSubDelim b || b == bColon || b == bAt

/-- Unencoded RFC 3986 §3.2.1 `userinfo` (`unreserved / sub-delims / ":"`). -/
def isUserinfoRaw (b : Nat) : Bool :=
  isUnreserved b || isSubDelim b || b == bColon

/-- Unencoded RFC 3986 §3.4/§3.5 `query`/`fragment` (`pchar / "/" / "?"`). -/
def isQueryFragRaw (b : Nat) : Bool :=
  isPcharRaw b || b == bSlash || b == bQMark

/-- RFC 3986 / WHATWG percent-encoding character set selector (`EncodeSet` in `url_percent.zed`). -/
inductive EncodeSet where
  | component
  | pathSegment
  | path
  | queryForm
  | userinfo
  | query
  deriving DecidableEq, Repr

/-- Exact mirror of `keep_unencoded` in `zed/lib/codec/url_percent_helpers.zed`. -/
def keepUnencoded (b : Nat) (mode : EncodeSet) : Bool :=
  match mode with
  | .component   => isUnreserved b
  | .queryForm   => isUnreserved b
  | .pathSegment => isPcharRaw b
  | .path        => isPcharRaw b || b == bSlash
  | .userinfo    => isUserinfoRaw b
  | .query       => isQueryFragRaw b

/-- Theorem 1: RFC 3986 `unreserved` and `reserved` sets are strictly disjoint. -/
theorem unreserved_disjoint_reserved (b : Nat) :
    isUnreserved b = true → isReserved b = false := by
  unfold isUnreserved isReserved isGenDelim isSubDelim isAlpha isDigit
  unfold bHyphen bDot bUnder bTilde bColon bSlash bQMark bHash bLBracket bRBracket bAt
  intro h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
             Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h ⊢
  omega

/-- Theorem 2: RFC 3986 `gen-delims` and `sub-delims` are strictly disjoint. -/
theorem genDelim_disjoint_subDelim (b : Nat) :
    isGenDelim b = true → isSubDelim b = false := by
  unfold isGenDelim isSubDelim
  unfold bColon bSlash bQMark bHash bLBracket bRBracket bAt
  intro h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h ⊢
  omega

/-- Theorem 3: `%` (byte 37) is never kept unencoded in any `EncodeSet` mode. -/
theorem percent_not_keepUnencoded (mode : EncodeSet) :
    keepUnencoded bPercent mode = false := by
  cases mode <;> decide

/-- Theorem 4: `/` (byte 47) is kept unencoded iff `mode` is `.path` or `.query`. -/
theorem slash_keepUnencoded_iff (mode : EncodeSet) :
    keepUnencoded bSlash mode = true ↔ mode = .path ∨ mode = .query := by
  cases mode <;> decide

/-- Theorem 5: Every `unreserved` byte is kept unencoded in every `EncodeSet` mode. -/
theorem unreserved_always_kept (b : Nat) (mode : EncodeSet) :
    isUnreserved b = true → keepUnencoded b mode = true := by
  intro h
  cases mode <;> simp [keepUnencoded, isPcharRaw, isUserinfoRaw, isQueryFragRaw, h]

/-- Theorem 6: Every `hexUpperByte` output for a valid nibble `n < 16` is an `unreserved` byte. -/
theorem hexUpperByte_isUnreserved (n : Nat) (hn : n < 16) :
    isUnreserved (hexUpperByte n) = true := by
  unfold hexUpperByte isUnreserved isAlpha isDigit
  by_cases h9 : n <= 9
  · simp [h9]; omega
  · simp [h9]; omega

/-- Theorem 7: Every `hexUpperByte` output for a valid nibble `n < 16` is neither `/`, `%`, `?`, `#`, nor `+`. -/
theorem hexUpperByte_ne_delims (n : Nat) (hn : n < 16) :
    hexUpperByte n ≠ bSlash ∧
    hexUpperByte n ≠ bPercent ∧
    hexUpperByte n ≠ bQMark ∧
    hexUpperByte n ≠ bHash ∧
    hexUpperByte n ≠ bPlus := by
  unfold hexUpperByte bSlash bPercent bQMark bHash bPlus
  by_cases h9 : n <= 9 <;> simp [h9] <;> omega

/-- Theorem 8: `hexVal` is an exact left inverse of `hexUpperByte` on nibbles `0..15`. -/
theorem hexVal_hexUpperByte (n : Nat) (hn : n < 16) :
    hexVal (hexUpperByte n) = some n := by
  unfold hexVal hexUpperByte
  by_cases h9 : n <= 9
  · simp only [h9, ↓reduceIte]
    have h1 : 48 <= 48 + n ∧ 48 + n <= 57 := by omega
    simp [h1]
  · simp only [h9, ↓reduceIte]
    have h1 : ¬ (48 <= 65 + (n - 10) ∧ 65 + (n - 10) <= 57) := by omega
    have h2 : 65 <= 65 + (n - 10) ∧ 65 + (n - 10) <= 70 := by omega
    simp [h1, h2]
    omega

/-- Theorem 9: Splitting any byte into high/low base-16 nibbles reconstructs `b`. -/
theorem byte_hex_reconstruct (b : Nat) :
    (b / 16) * 16 + (b % 16) = b := by
  omega

/-- Theorem 10: `bSpace` and `bPlus` are never `unreserved` (so form encoding never aliases `+` with space). -/
theorem space_and_plus_not_unreserved :
    isUnreserved bSpace = false ∧ isUnreserved bPlus = false := by
  decide

/-! ============================================================================
    Part 2: Percent-Encoding, Strict Decoding, Roundtrip, and Delimiter Non-Injection
    ============================================================================ -/

/-- Single-byte percent encoder mirroring `percent_encode_raw` in `url_percent_helpers.zed`. -/
def encodeByte (mode : EncodeSet) (b : Nat) : List Nat :=
  if mode == .queryForm && b == bSpace then
    [bPlus]
  else if keepUnencoded b mode then
    [b]
  else
    [bPercent, hexUpperByte (b / 16), hexUpperByte (b % 16)]

/-- Percent-encodes a list of bytes under `mode` (`percent_encode_raw`). -/
def percentEncode (mode : EncodeSet) (bs : List Nat) : List Nat :=
  bs.flatMap (encodeByte mode)

/-- Strict fail-closed percent decoder mirroring `check_percent_escapes` + `decode_percent_unchecked`.
    Returns `none` on incomplete `%`, `%X`, or non-hex `%XY`. -/
def percentDecodeStrict (plusSpace : Bool) : List Nat → Option (List Nat)
  | [] => some []
  | b :: rest =>
      if b == bPercent then
        match rest with
        | h1 :: h2 :: tl =>
            match hexVal h1, hexVal h2 with
            | some hi, some lo =>
                match percentDecodeStrict plusSpace tl with
                | some out => some ((hi * 16 + lo) :: out)
                | none     => none
            | _, _ => none
        | _ => none
      else if plusSpace && b == bPlus then
        match percentDecodeStrict plusSpace rest with
        | some out => some (bSpace :: out)
        | none     => none
      else
        match percentDecodeStrict plusSpace rest with
        | some out => some (b :: out)
        | none     => none

/-- Adjacent `//` predicate anywhere in a byte list. -/
def hasDoubleSlash : List Nat → Bool
  | []          => false
  | [_]         => false
  | a :: b :: t => (a == bSlash && b == bSlash) || hasDoubleSlash (b :: t)

/-- Leading `//` predicate (`pbs.len >= 2 && byte_at(pbs, 0) == 47 && byte_at(pbs, 1) == 47`). -/
def startsWithDoubleSlash : List Nat → Bool
  | a :: b :: _ => a == bSlash && b == bSlash
  | _           => false

/-- Theorem 11: `encodeByte` never produces the empty list. -/
theorem encodeByte_ne_nil (mode : EncodeSet) (b : Nat) :
    encodeByte mode b ≠ [] := by
  unfold encodeByte
  split
  · simp
  · split <;> simp

/-- Theorem 12: For `b < 256` and `mode ∉ {.path, .query}`, `encodeByte mode b` NEVER contains `/`. -/
theorem encodeByte_no_slash_nonpath (mode : EncodeSet) (b : Nat) (hb : IsByte b)
    (hm1 : mode ≠ .path) (hm2 : mode ≠ .query) :
    bSlash ∉ encodeByte mode b := by
  unfold encodeByte
  have hhi : b / 16 < 16 := by unfold IsByte at hb; omega
  have hlo : b % 16 < 16 := by omega
  have h1 := (hexUpperByte_ne_delims (b / 16) hhi).1
  have h2 := (hexUpperByte_ne_delims (b % 16) hlo).1
  split
  · simp [bSlash, bPlus]
  · split
    · rename_i hkeep
      simp only [List.mem_singleton]
      intro heq
      subst heq
      have hiff := (slash_keepUnencoded_iff mode).mp hkeep
      rcases hiff with rfl | rfl
      · exact hm1 rfl
      · exact hm2 rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h)
      · exact absurd h (by decide)
      · exact h1 h.symm
      · exact h2 h.symm

/-- Theorem 13: Path-segment encoding NEVER emits `/` anywhere, hence never injects `//`. -/
theorem percentEncode_pathSegment_no_slash (bs : List Nat) (hbs : AllBytes bs) :
    bSlash ∉ percentEncode .pathSegment bs := by
  unfold percentEncode
  rw [List.mem_flatMap]
  rintro ⟨b, hmem, hslash⟩
  exact encodeByte_no_slash_nonpath .pathSegment b (hbs b hmem) (by decide) (by decide) hslash

/-- Theorem 14: Component encoding NEVER emits any RFC 3986 reserved delimiter (`gen-delims` or `sub-delims`). -/
theorem percentEncode_component_no_reserved (bs : List Nat) (hbs : AllBytes bs) :
    ∀ c ∈ percentEncode .component bs, isReserved c = false := by
  intro c hc
  unfold percentEncode at hc
  rw [List.mem_flatMap] at hc
  rcases hc with ⟨b, hmem, hcb⟩
  have hb : IsByte b := hbs b hmem
  have hhi : b / 16 < 16 := by unfold IsByte at hb; omega
  have hlo : b % 16 < 16 := by omega
  have hnf : (EncodeSet.component == .queryForm && b == bSpace) = false := by
    have : (EncodeSet.component == .queryForm) = false := rfl
    simp [this]
  unfold encodeByte at hcb
  rw [hnf] at hcb
  simp only [Bool.false_eq_true, ↓reduceIte] at hcb
  by_cases hunres : keepUnencoded b .component = true
  · simp only [hunres, ↓reduceIte, List.mem_singleton] at hcb
    subst hcb
    exact unreserved_disjoint_reserved c hunres
  · simp [hunres] at hcb
    rcases hcb with rfl | rfl | rfl
    · decide
    · exact unreserved_disjoint_reserved _ (hexUpperByte_isUnreserved _ hhi)
    · exact unreserved_disjoint_reserved _ (hexUpperByte_isUnreserved _ hlo)

/-- Theorem 15: Path encoding NEVER injects `?` (query delimiter) or `#` (fragment delimiter). -/
theorem percentEncode_path_no_qmark_or_hash (bs : List Nat) (hbs : AllBytes bs) :
    bQMark ∉ percentEncode .path bs ∧ bHash ∉ percentEncode .path bs := by
  constructor <;> (
    unfold percentEncode
    rw [List.mem_flatMap]
    rintro ⟨b, hmem, hcb⟩
    have hb : IsByte b := hbs b hmem
    have hhi : b / 16 < 16 := by unfold IsByte at hb; omega
    have hlo : b % 16 < 16 := by omega
    have hnf : (EncodeSet.path == .queryForm && b == bSpace) = false := by
      have : (EncodeSet.path == .queryForm) = false := rfl
      simp [this]
    unfold encodeByte at hcb
    rw [hnf] at hcb
    simp only [Bool.false_eq_true, ↓reduceIte] at hcb
    by_cases hkeep : keepUnencoded b .path = true
    · simp only [hkeep, ↓reduceIte, List.mem_singleton] at hcb
      subst hcb
      revert hkeep; decide
    · simp [hkeep] at hcb
      rcases hcb with h | h | h
      · exact absurd h (by decide)
      · have hd := hexUpperByte_ne_delims (b / 16) hhi
        omega
      · have hd := hexUpperByte_ne_delims (b % 16) hlo
        omega
  )

/-- Theorem 16: Unreserved byte strings are preserved verbatim by every non-form `EncodeSet` mode. -/
theorem percentEncode_preserves_unreserved (mode : EncodeSet) (bs : List Nat)
    (hmode : mode ≠ .queryForm)
    (hunres : ∀ b ∈ bs, isUnreserved b = true) :
    percentEncode mode bs = bs := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
      unfold percentEncode
      rw [List.flatMap_cons]
      have hb : isUnreserved b = true := hunres b (List.Mem.head tl)
      have htl : ∀ x ∈ tl, isUnreserved x = true := fun x hx => hunres x (List.Mem.tail b hx)
      have hkeep : keepUnencoded b mode = true := unreserved_always_kept b mode hb
      have hnotform : (mode == .queryForm && b == bSpace) = false := by
        cases mode <;> simp_all
      have hstep : encodeByte mode b = [b] := by
        unfold encodeByte
        simp [hnotform, hkeep]
      rw [hstep, List.singleton_append]
      exact congrArg (b :: ·) (ih htl)

/-- Helper lemma: In `.path` mode, `encodeByte .path b` equals `[bSlash]` iff `b = bSlash`;
    otherwise it contains NO `bSlash` at all. -/
theorem encodeByte_path_slash_char (b : Nat) (hb : IsByte b) :
    (b = bSlash → encodeByte .path b = [bSlash]) ∧
    (b ≠ bSlash → bSlash ∉ encodeByte .path b) := by
  constructor
  · intro heq; subst heq; decide
  · intro hne
    have hhi : b / 16 < 16 := by unfold IsByte at hb; omega
    have hlo : b % 16 < 16 := by omega
    have h1 := (hexUpperByte_ne_delims (b / 16) hhi).1
    have h2 := (hexUpperByte_ne_delims (b % 16) hlo).1
    have hnf : (EncodeSet.path == .queryForm && b == bSpace) = false := by
      have : (EncodeSet.path == .queryForm) = false := rfl
      simp [this]
    unfold encodeByte
    rw [hnf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · simp only [List.mem_singleton]
      exact Ne.symm hne
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h)
      · exact absurd h (by decide)
      · exact h1 h.symm
      · exact h2 h.symm

/-- Helper lemma: If `bSlash ∉ xs`, prepending `xs` to `ys` has a double slash iff `ys` does. -/
theorem hasDoubleSlash_append_no_slash (xs ys : List Nat) (hxs : bSlash ∉ xs) :
    hasDoubleSlash (xs ++ ys) = hasDoubleSlash ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      have hxne : x ≠ bSlash := fun h => hxs (h ▸ List.Mem.head rest)
      have hrest : bSlash ∉ rest := fun h => hxs (List.Mem.tail x h)
      cases hrem : rest ++ ys with
      | nil =>
          rcases List.append_eq_nil_iff.mp hrem with ⟨rfl, rfl⟩
          rfl
      | cons y zs =>
          have hcons : (x :: rest) ++ ys = x :: y :: zs := by
            simp [List.cons_append, hrem]
          rw [hcons]
          have hxeq : (x == bSlash) = false := beq_false_of_ne hxne
          have hstep : hasDoubleSlash (x :: y :: zs) = hasDoubleSlash (y :: zs) := by
            simp [hasDoubleSlash, hxeq]
          rw [hstep, ← hrem]
          exact ih hrest

/-- Helper lemma: `hasDoubleSlash` on `bSlash :: (xs ++ ys)` when `bSlash ∉ xs` and `xs ≠ []`. -/
theorem hasDoubleSlash_slash_then_nonempty_no_slash (xs ys : List Nat)
    (hne : xs ≠ []) (hxs : bSlash ∉ xs) :
    hasDoubleSlash (bSlash :: (xs ++ ys)) = hasDoubleSlash ys := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons x rest =>
      have hxne : x ≠ bSlash := fun h => hxs (h ▸ List.Mem.head rest)
      have hxeq : (x == bSlash) = false := beq_false_of_ne hxne
      simp only [List.cons_append]
      have hstep : hasDoubleSlash (bSlash :: x :: (rest ++ ys)) =
          hasDoubleSlash (x :: (rest ++ ys)) := by
        simp [hasDoubleSlash, hxeq]
      rw [hstep]
      exact hasDoubleSlash_append_no_slash (x :: rest) ys hxs

/-- Theorem 17: Path encoding NEVER injects `//` anywhere if the input has no `//`! -/
theorem percentEncode_path_no_double_slash (bs : List Nat) (hbs : AllBytes bs)
    (hno : hasDoubleSlash bs = false) :
    hasDoubleSlash (percentEncode .path bs) = false := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
      have hb : IsByte b := hbs b (List.Mem.head tl)
      have htl : AllBytes tl := fun x hx => hbs x (List.Mem.tail b hx)
      by_cases hbSlash : b = bSlash
      · subst hbSlash
        cases tl with
        | nil => decide
        | cons b2 tl2 =>
            have hb2ne : b2 ≠ bSlash := by
              intro h2; subst h2
              simp [hasDoubleSlash] at hno
            have hb2 : IsByte b2 := htl b2 (List.Mem.head tl2)
            have hno2 : hasDoubleSlash (b2 :: tl2) = false := by
              unfold hasDoubleSlash at hno
              simp only [Bool.or_eq_false_iff] at hno
              exact hno.2
            have hencSlash : encodeByte .path bSlash = [bSlash] :=
              (encodeByte_path_slash_char bSlash hb).1 rfl
            have hnoslash2 : bSlash ∉ encodeByte .path b2 :=
              (encodeByte_path_slash_char b2 hb2).2 hb2ne
            have hne2 : encodeByte .path b2 ≠ [] := encodeByte_ne_nil .path b2
            unfold percentEncode
            rw [List.flatMap_cons, List.flatMap_cons, hencSlash, List.singleton_append]
            rw [hasDoubleSlash_slash_then_nonempty_no_slash (encodeByte .path b2)
                  (tl2.flatMap (encodeByte .path)) hne2 hnoslash2]
            have hih := ih htl hno2
            unfold percentEncode at hih
            rw [List.flatMap_cons, hasDoubleSlash_append_no_slash (encodeByte .path b2) _ hnoslash2] at hih
            exact hih
      · have hnoslash : bSlash ∉ encodeByte .path b :=
          (encodeByte_path_slash_char b hb).2 hbSlash
        have hno_tl : hasDoubleSlash tl = false := by
          cases tl with
          | nil => rfl
          | cons b2 tl2 =>
              unfold hasDoubleSlash at hno
              simp only [Bool.or_eq_false_iff] at hno
              exact hno.2
        unfold percentEncode
        rw [List.flatMap_cons, hasDoubleSlash_append_no_slash (encodeByte .path b) _ hnoslash]
        exact ih htl hno_tl

/-- Theorem 18: Path encoding preserves leading non-`//` (never creates a leading `//` authority prefix). -/
theorem percentEncode_path_no_leading_double_slash (bs : List Nat) (hbs : AllBytes bs)
    (hno : startsWithDoubleSlash bs = false) :
    startsWithDoubleSlash (percentEncode .path bs) = false := by
  cases bs with
  | nil => rfl
  | cons b tl =>
      have hb : IsByte b := hbs b (List.Mem.head tl)
      by_cases hbSlash : b = bSlash
      · subst hbSlash
        cases tl with
        | nil => decide
        | cons b2 tl2 =>
            have hb2ne : b2 ≠ bSlash := by
              intro h2; subst h2; simp [startsWithDoubleSlash] at hno
            have hb2 : IsByte b2 := hbs b2 (List.Mem.tail bSlash (List.Mem.head tl2))
            have hencSlash : encodeByte .path bSlash = [bSlash] :=
              (encodeByte_path_slash_char bSlash hb).1 rfl
            have hnoslash2 : bSlash ∉ encodeByte .path b2 :=
              (encodeByte_path_slash_char b2 hb2).2 hb2ne
            have hne2 : encodeByte .path b2 ≠ [] := encodeByte_ne_nil .path b2
            unfold percentEncode
            rw [List.flatMap_cons, List.flatMap_cons, hencSlash, List.singleton_append]
            cases hcb : encodeByte .path b2 with
            | nil => exact absurd hcb hne2
            | cons c rest =>
                have hcne : c ≠ bSlash := fun hc => hnoslash2 (hcb ▸ hc ▸ List.Mem.head rest)
                simp only [List.cons_append, startsWithDoubleSlash, beq_self_eq_true,
                           beq_false_of_ne hcne, Bool.and_false]
      · have hnoslash : bSlash ∉ encodeByte .path b :=
          (encodeByte_path_slash_char b hb).2 hbSlash
        have hne : encodeByte .path b ≠ [] := encodeByte_ne_nil .path b
        unfold percentEncode
        rw [List.flatMap_cons]
        cases hcb : encodeByte .path b with
        | nil => exact absurd hcb hne
        | cons c rest =>
            have hcne : c ≠ bSlash := fun hc => hnoslash (hcb ▸ hc ▸ List.Mem.head rest)
            cases htail : rest ++ tl.flatMap (encodeByte .path) with
            | nil => simp [List.cons_append, htail, startsWithDoubleSlash]
            | cons d ds =>
                have hcons : (c :: rest) ++ tl.flatMap (encodeByte .path) = c :: d :: ds := by
                  simp [List.cons_append, htail]
                rw [hcons]
                simp [startsWithDoubleSlash, beq_false_of_ne hcne]

/-- Helper lemma: Strict decoding of a single encoded byte prepended to `rest` in non-form modes. -/
theorem percentDecodeStrict_encodeByte_nonform (mode : EncodeSet) (hm : mode ≠ .queryForm)
    (b : Nat) (hb : IsByte b) (rest : List Nat) :
    percentDecodeStrict false (encodeByte mode b ++ rest) =
      (percentDecodeStrict false rest).map (b :: ·) := by
  have hnotform : (mode == .queryForm && b == bSpace) = false := by
    cases mode <;> simp_all
  by_cases hkeep : keepUnencoded b mode = true
  · have henc : encodeByte mode b = [b] := by
      unfold encodeByte; rw [hnotform]; simp [hkeep]
    rw [henc, List.singleton_append]
    have hnePct : b ≠ bPercent := by
      intro heq; subst heq
      rw [percent_not_keepUnencoded] at hkeep
      exact Bool.false_ne_true hkeep
    conv => lhs; unfold percentDecodeStrict
    simp only [beq_false_of_ne hnePct, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    cases percentDecodeStrict false rest <;> rfl
  · have henc : encodeByte mode b = [bPercent, hexUpperByte (b / 16), hexUpperByte (b % 16)] := by
      unfold encodeByte; rw [hnotform]; simp [hkeep]
    rw [henc, List.cons_append, List.cons_append, List.singleton_append]
    have hhi : b / 16 < 16 := by unfold IsByte at hb; omega
    have hlo : b % 16 < 16 := by omega
    conv => lhs; unfold percentDecodeStrict
    simp only [beq_self_eq_true, ↓reduceIte, hexVal_hexUpperByte _ hhi, hexVal_hexUpperByte _ hlo,
               byte_hex_reconstruct b]
    cases percentDecodeStrict false rest <;> rfl

/-- Theorem 19: Exact roundtrip invertibility of `percentDecodeStrict false ∘ percentEncode mode`
    for every non-form RFC 3986 mode (`.component`, `.pathSegment`, `.path`, `.userinfo`, `.query`). -/
theorem percentDecodeStrict_percentEncode_roundtrip (mode : EncodeSet) (hm : mode ≠ .queryForm)
    (bs : List Nat) (hbs : AllBytes bs) :
    percentDecodeStrict false (percentEncode mode bs) = some bs := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
      have hb : IsByte b := hbs b (List.Mem.head tl)
      have htl : AllBytes tl := fun x hx => hbs x (List.Mem.tail b hx)
      unfold percentEncode
      rw [List.flatMap_cons]
      rw [percentDecodeStrict_encodeByte_nonform mode hm b hb (tl.flatMap (encodeByte mode))]
      have hih : percentDecodeStrict false (tl.flatMap (encodeByte mode)) = some tl := ih htl
      rw [hih]
      rfl

/-- Theorem 20: Exact roundtrip invertibility of `percentDecodeStrict true ∘ percentEncode .queryForm`
    for `application/x-www-form-urlencoded` (proving space `<-> +` never aliases literal `+`). -/
theorem percentDecodeStrict_formEncode_roundtrip (bs : List Nat) (hbs : AllBytes bs) :
    percentDecodeStrict true (percentEncode .queryForm bs) = some bs := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
      have hb : IsByte b := hbs b (List.Mem.head tl)
      have htl : AllBytes tl := fun x hx => hbs x (List.Mem.tail b hx)
      have hih : percentDecodeStrict true (tl.flatMap (encodeByte .queryForm)) = some tl := ih htl
      unfold percentEncode
      rw [List.flatMap_cons]
      by_cases hsp : b = bSpace
      · subst hsp
        have henc : encodeByte .queryForm bSpace = [bPlus] := by decide
        rw [henc, List.singleton_append]
        conv => lhs; unfold percentDecodeStrict
        have hne : (bPlus == bPercent) = false := by decide
        have hpl : (true && (bPlus == bPlus)) = true := by decide
        rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, hpl, hih]
      · have hnotsp : (EncodeSet.queryForm == .queryForm && b == bSpace) = false := by
          simp [hsp]
        by_cases hkeep : keepUnencoded b .queryForm = true
        · have henc : encodeByte .queryForm b = [b] := by
            unfold encodeByte; rw [hnotsp]; simp [hkeep]
          rw [henc, List.singleton_append]
          have hnePct : b ≠ bPercent := by
            intro heq; subst heq; revert hkeep; decide
          have hnePlus : b ≠ bPlus := by
            intro heq; subst heq; revert hkeep; decide
          conv => lhs; unfold percentDecodeStrict
          simp only [beq_false_of_ne hnePct, beq_false_of_ne hnePlus,
                     Bool.false_eq_true, ↓reduceIte, Bool.and_false, hih]
        · have henc : encodeByte .queryForm b =
              [bPercent, hexUpperByte (b / 16), hexUpperByte (b % 16)] := by
            unfold encodeByte; rw [hnotsp]; simp [hkeep]
          rw [henc, List.cons_append, List.cons_append, List.singleton_append]
          have hhi : b / 16 < 16 := by unfold IsByte at hb; omega
          have hlo : b % 16 < 16 := by omega
          conv => lhs; unfold percentDecodeStrict
          simp only [beq_self_eq_true, ↓reduceIte, hexVal_hexUpperByte _ hhi, hexVal_hexUpperByte _ hlo,
                     byte_hex_reconstruct b, hih]

/-! ============================================================================
    Part 3: RFC 3986 URI Core, Authority-Less `//` Guard, and Z16 Soundness
    ============================================================================ -/

/-- Core RFC 3986 URI structure capturing the scheme / authority / path boundary
    (corresponding to `ParsedUri` in `zed/lib/codec/url_percent.zed`). -/
structure UriCore where
  hasScheme    : Bool
  scheme       : List Nat
  hasAuthority : Bool
  authority    : List Nat
  path         : List Nat
  deriving DecidableEq, Repr

/-- Exact mirror of `guard_authorityless_path` in `zed/lib/codec/url_percent.zed` (lines 291–296):
    if `!hasAuthority` and `path` starts with `//`, prepend `/.` per RFC 3986 §3.3 / WHATWG. -/
def guardAuthoritylessPath (hasAuthority : Bool) (path : List Nat) : List Nat :=
  if !hasAuthority && startsWithDoubleSlash path then
    bSlash :: bDot :: path
  else
    path

/-- Returns `true` iff the first path segment (before the first `/`, or the entire path if no `/`)
    contains `:` (byte 58). Mirrors `format_safe_path` lines 303–305 in `url_percent.zed`. -/
def firstSegHasColon : List Nat → Bool
  | []        => false
  | b :: rest =>
      if b == bSlash then false
      else if b == bColon then true
      else firstSegHasColon rest

/-- Exact mirror of `format_safe_path` in `zed/lib/codec/url_percent.zed` (lines 298–307). -/
def formatSafePath (u : UriCore) : List Nat :=
  let p0 := guardAuthoritylessPath u.hasAuthority u.path
  if !u.hasScheme && !u.hasAuthority && firstSegHasColon p0 then
    bDot :: bSlash :: p0
  else
    p0

/-- Exact mirror of `format_uri` (scheme + authority + safe path) in `url_percent.zed` (lines 311–321). -/
def formatUriCore (u : UriCore) : List Nat :=
  let s0 := if u.hasScheme then u.scheme ++ [bColon] else []
  let s1 := if u.hasAuthority then s0 ++ [bSlash, bSlash] ++ u.authority else s0
  s1 ++ formatSafePath u

/-- Splits a list at the first occurrence of `target` (`find_byte` in `url_percent.zed`).
    Returns `(prefix_before_target, target_and_rest)` where the second component starts with `target`
    if found, or `[]` if not found. -/
def splitAtByte (target : Nat) : List Nat → List Nat × List Nat
  | []        => ([], [])
  | b :: rest =>
      if b == target then
        ([], b :: rest)
      else
        let (pre, suf) := splitAtByte target rest
        (b :: pre, suf)

/-- Scans for a leading `scheme:` before any `/` (`find_any3` + `find_byte(58)` in `parse_uri`).
    Returns `some (scheme, rest_after_colon)` if a `:` appears before any `/`, else `none`. -/
def splitScheme : List Nat → Option (List Nat × List Nat)
  | []        => none
  | b :: rest =>
      if b == bSlash then none
      else if b == bColon then some ([], rest)
      else
        match splitScheme rest with
        | some (sc, suf) => some (b :: sc, suf)
        | none           => none

/-- Exact mirror of `parse_after_scheme` (authority vs. authority-less path branch,
    `url_percent.zed` lines 216–259). -/
def parseAfterScheme (hasScheme : Bool) (scheme : List Nat) (rest : List Nat) : UriCore :=
  match rest with
  | a :: b :: afterSlashes =>
      if a == bSlash && b == bSlash then
        let (auth, path) := splitAtByte bSlash afterSlashes
        { hasScheme := hasScheme
          scheme := scheme
          hasAuthority := true
          authority := auth
          path := path }
      else
        { hasScheme := hasScheme
          scheme := scheme
          hasAuthority := false
          authority := []
          path := rest }
  | _ =>
      { hasScheme := hasScheme
        scheme := scheme
        hasAuthority := false
        authority := []
        path := rest }

/-- Exact mirror of `parse_uri` scheme + authority/path decomposition (`url_percent.zed` lines 266–287). -/
def parseUriCore (input : List Nat) : UriCore :=
  match splitScheme input with
  | some (sc, rest) => parseAfterScheme true sc rest
  | none            => parseAfterScheme false [] input

/-- Well-formedness predicate for a scheme byte sequence (`bSlash ∉ sc`, `bColon ∉ sc`). -/
def ValidScheme (sc : List Nat) : Prop :=
  bSlash ∉ sc ∧ bColon ∉ sc

/-- Well-formedness predicate for an authority byte sequence (`bSlash ∉ auth`). -/
def ValidAuthority (auth : List Nat) : Prop :=
  bSlash ∉ auth

/-- Theorem 21: `guardAuthoritylessPath false path` NEVER starts with `//`. -/
theorem guardAuthoritylessPath_never_double_slash (path : List Nat) :
    startsWithDoubleSlash (guardAuthoritylessPath false path) = false := by
  unfold guardAuthoritylessPath
  cases h : startsWithDoubleSlash path with
  | false => simp [h]
  | true  => simp [startsWithDoubleSlash, bSlash, bDot]

/-- Theorem 22: `guardAuthoritylessPath` is strictly idempotent. -/
theorem guardAuthoritylessPath_idempotent (hasAuth : Bool) (path : List Nat) :
    guardAuthoritylessPath hasAuth (guardAuthoritylessPath hasAuth path) =
    guardAuthoritylessPath hasAuth path := by
  cases hasAuth with
  | true  => simp [guardAuthoritylessPath]
  | false =>
      cases h : startsWithDoubleSlash path with
      | false => simp [guardAuthoritylessPath, h]
      | true  =>
          have h1 : guardAuthoritylessPath false path = bSlash :: bDot :: path := by
            unfold guardAuthoritylessPath; simp [h]
          rw [h1]
          unfold guardAuthoritylessPath
          simp [startsWithDoubleSlash, bSlash, bDot]

/-- Theorem 23: `guardAuthoritylessPath` leaves paths untouched when `hasAuthority = true`. -/
theorem guardAuthoritylessPath_preserves_authority (path : List Nat) :
    guardAuthoritylessPath true path = path := rfl

/-- Theorem 24: `guardAuthoritylessPath` leaves safe paths (not starting with `//`) untouched. -/
theorem guardAuthoritylessPath_preserves_safe (hasAuth : Bool) (path : List Nat)
    (hsafe : startsWithDoubleSlash path = false) :
    guardAuthoritylessPath hasAuth path = path := by
  unfold guardAuthoritylessPath
  simp [hsafe]

/-- Theorem 25: `formatSafePath u` NEVER starts with `//` when `u.hasAuthority = false`. -/
theorem formatSafePath_never_double_slash (u : UriCore) (hno : u.hasAuthority = false) :
    startsWithDoubleSlash (formatSafePath u) = false := by
  unfold formatSafePath
  rw [hno]
  dsimp only
  split
  · simp [startsWithDoubleSlash, bDot, bSlash]
  · exact guardAuthoritylessPath_never_double_slash u.path

/-- Theorem 26: `formatSafePath u` NEVER has `:` in its first segment when `!u.hasScheme && !u.hasAuthority`. -/
theorem formatSafePath_no_colon_first_seg (u : UriCore)
    (hns : u.hasScheme = false) (hna : u.hasAuthority = false) :
    firstSegHasColon (formatSafePath u) = false := by
  unfold formatSafePath
  rw [hns, hna]
  dsimp only
  cases hcol : firstSegHasColon (guardAuthoritylessPath false u.path) with
  | false => simp [hcol]
  | true  =>
      simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
      simp [firstSegHasColon, bDot, bSlash, bColon]

/-- Theorem 27: `parseAfterScheme` sets `hasAuthority = true` iff `rest` starts with `//`. -/
theorem parseAfterScheme_hasAuthority_iff (hasScheme : Bool) (scheme rest : List Nat) :
    (parseAfterScheme hasScheme scheme rest).hasAuthority = startsWithDoubleSlash rest := by
  cases rest with
  | nil => rfl
  | cons a tl =>
      cases tl with
      | nil => rfl
      | cons b tl2 =>
          unfold parseAfterScheme startsWithDoubleSlash
          cases h : (a == bSlash && b == bSlash) <;> simp [h]

/-- Helper lemma: When `startsWithDoubleSlash rest = false`, `parseAfterScheme` returns
    `hasAuthority = false`, `authority = []`, and `path = rest`. -/
theorem parseAfterScheme_of_no_double_slash (hasScheme : Bool) (scheme rest : List Nat)
    (hno2 : startsWithDoubleSlash rest = false) :
    parseAfterScheme hasScheme scheme rest =
      { hasScheme := hasScheme, scheme := scheme, hasAuthority := false, authority := [], path := rest } := by
  cases rest with
  | nil => rfl
  | cons a tl =>
      cases tl with
      | nil => rfl
      | cons b tl2 =>
          simp only [startsWithDoubleSlash] at hno2
          unfold parseAfterScheme
          simp [hno2]

/-- Helper lemma: `splitScheme (sc ++ bColon :: rest) = some (sc, rest)` for any valid scheme `sc`. -/
theorem splitScheme_append_colon (sc rest : List Nat) (hsc : ValidScheme sc) :
    splitScheme (sc ++ bColon :: rest) = some (sc, rest) := by
  induction sc with
  | nil =>
      simp [splitScheme, bColon, bSlash]
  | cons c tl ih =>
      have hneSlash : c ≠ bSlash := fun h => hsc.1 (h ▸ List.Mem.head tl)
      have hneColon : c ≠ bColon := fun h => hsc.2 (h ▸ List.Mem.head tl)
      have htl : ValidScheme tl :=
        ⟨fun h => hsc.1 (List.Mem.tail c h), fun h => hsc.2 (List.Mem.tail c h)⟩
      simp only [List.cons_append]
      unfold splitScheme
      simp [hneSlash, hneColon, ih htl]

/-- Helper lemma: `splitScheme p = none` whenever `firstSegHasColon p = false`. -/
theorem splitScheme_none_of_no_colon (p : List Nat) (h : firstSegHasColon p = false) :
    splitScheme p = none := by
  induction p with
  | nil => rfl
  | cons b rest ih =>
      unfold firstSegHasColon at h
      unfold splitScheme
      by_cases hs : b = bSlash
      · simp [hs]
      · by_cases hc : b = bColon
        · subst hc
          have hns : (bColon == bSlash) = false := by decide
          simp [hns] at h
        · simp [hs, hc] at h ⊢
          rw [ih h]

/-- Helper lemma: `splitAtByte bSlash (auth ++ path) = (auth, path)` when `bSlash ∉ auth`
    and `path` is either empty or starts with `bSlash`. -/
theorem splitAtByte_slash_append (auth path : List Nat) (hauth : ValidAuthority auth)
    (hpath : path = [] ∨ path.head? = some bSlash) :
    splitAtByte bSlash (auth ++ path) = (auth, path) := by
  induction auth with
  | nil =>
      simp only [List.nil_append]
      rcases hpath with rfl | hhd
      · rfl
      · cases path with
        | nil => simp at hhd
        | cons c tl =>
            simp only [List.head?_cons, Option.some.injEq] at hhd
            subst hhd
            simp [splitAtByte]
  | cons c tl ih =>
      have hne : c ≠ bSlash := fun h => hauth (h ▸ List.Mem.head tl)
      have htl : ValidAuthority tl := fun h => hauth (List.Mem.tail c h)
      simp only [List.cons_append]
      unfold splitAtByte
      simp [hne, ih htl]

/-- Theorem 28 (Core Z16 Authority Non-Confusion):
    For ANY authority-less `u : UriCore` (`u.hasAuthority = false`, with valid scheme if present),
    re-parsing `formatUriCore u` ALWAYS yields `hasAuthority = false` and `authority = []`!
    Path serialization can NEVER trigger `//` authority/host confusion. -/
theorem format_parse_authorityless_no_confusion (u : UriCore)
    (hna : u.hasAuthority = false)
    (hsc : u.hasScheme = true → ValidScheme u.scheme) :
    let reparsed := parseUriCore (formatUriCore u)
    reparsed.hasAuthority = false ∧ reparsed.authority = [] := by
  have hno2 : startsWithDoubleSlash (formatSafePath u) = false :=
    formatSafePath_never_double_slash u hna
  cases hs : u.hasScheme with
  | true =>
      have hvsc : ValidScheme u.scheme := hsc hs
      have hfmt : formatUriCore u = u.scheme ++ bColon :: formatSafePath u := by
        simp [formatUriCore, hs, hna, List.append_assoc]
      dsimp only
      rw [hfmt]
      unfold parseUriCore
      rw [splitScheme_append_colon u.scheme (formatSafePath u) hvsc]
      dsimp only
      rw [parseAfterScheme_of_no_double_slash true u.scheme (formatSafePath u) hno2]
      exact ⟨rfl, rfl⟩
  | false =>
      have hcol : firstSegHasColon (formatSafePath u) = false :=
        formatSafePath_no_colon_first_seg u hs hna
      have hfmt : formatUriCore u = formatSafePath u := by
        simp [formatUriCore, hs, hna]
      dsimp only
      rw [hfmt]
      unfold parseUriCore
      rw [splitScheme_none_of_no_colon (formatSafePath u) hcol]
      dsimp only
      rw [parseAfterScheme_of_no_double_slash false [] (formatSafePath u) hno2]
      exact ⟨rfl, rfl⟩

/-- Theorem 29 (Exact Authority-Less Roundtrip):
    For any authority-less `u : UriCore` whose path is already guarded (`startsWithDoubleSlash u.path = false`,
    `u.authority = []`, valid scheme when present, and no colon in first segment when scheme-less),
    `parseUriCore (formatUriCore u) = u`. -/
theorem format_parse_authorityless_exact_roundtrip (u : UriCore)
    (hna : u.hasAuthority = false)
    (hauth : u.authority = [])
    (hno2 : startsWithDoubleSlash u.path = false)
    (hsc : u.hasScheme = true → ValidScheme u.scheme)
    (hns_sc : u.hasScheme = false → u.scheme = [])
    (hns_col : u.hasScheme = false → firstSegHasColon u.path = false) :
    parseUriCore (formatUriCore u) = u := by
  have hguard : guardAuthoritylessPath false u.path = u.path :=
    guardAuthoritylessPath_preserves_safe false u.path hno2
  cases hs : u.hasScheme with
  | true =>
      have hvsc : ValidScheme u.scheme := hsc hs
      have hsafe : formatSafePath u = u.path := by
        simp [formatSafePath, hs, hna, hguard]
      have hfmt : formatUriCore u = u.scheme ++ bColon :: u.path := by
        simp [formatUriCore, hs, hna, hsafe, List.append_assoc]
      rw [hfmt]
      unfold parseUriCore
      rw [splitScheme_append_colon u.scheme u.path hvsc]
      dsimp only
      rw [parseAfterScheme_of_no_double_slash true u.scheme u.path hno2]
      cases u; simp_all
  | false =>
      have hcol : firstSegHasColon u.path = false := hns_col hs
      have hsc_nil : u.scheme = [] := hns_sc hs
      have hsafe : formatSafePath u = u.path := by
        simp [formatSafePath, hs, hna, hguard, hcol]
      have hfmt : formatUriCore u = u.path := by
        simp [formatUriCore, hs, hna, hsafe]
      rw [hfmt]
      unfold parseUriCore
      rw [splitScheme_none_of_no_colon u.path hcol]
      dsimp only
      rw [parseAfterScheme_of_no_double_slash false [] u.path hno2]
      cases u; simp_all

/-- Theorem 30 (Exact Authority-Bearing Roundtrip):
    For any authority-bearing `u : UriCore` (`u.hasAuthority = true`, valid scheme if present,
    `ValidAuthority u.authority`, and RFC 3986 §3.3 `path-abempty` i.e. `path = [] ∨ path.head? = some '/'`),
    `parseUriCore (formatUriCore u) = u`. -/
theorem format_parse_authority_exact_roundtrip (u : UriCore)
    (ha : u.hasAuthority = true)
    (hva : ValidAuthority u.authority)
    (hpath : u.path = [] ∨ u.path.head? = some bSlash)
    (hsc : u.hasScheme = true → ValidScheme u.scheme)
    (hns_sc : u.hasScheme = false → u.scheme = []) :
    parseUriCore (formatUriCore u) = u := by
  have hsafe : formatSafePath u = u.path := by
    simp [formatSafePath, ha, guardAuthoritylessPath]
  have hsplit : splitAtByte bSlash (u.authority ++ u.path) = (u.authority, u.path) :=
    splitAtByte_slash_append u.authority u.path hva hpath
  cases hs : u.hasScheme with
  | true =>
      have hvsc : ValidScheme u.scheme := hsc hs
      have hfmt : formatUriCore u = u.scheme ++ bColon :: bSlash :: bSlash :: (u.authority ++ u.path) := by
        simp [formatUriCore, hs, ha, hsafe, List.append_assoc]
      rw [hfmt]
      unfold parseUriCore
      rw [splitScheme_append_colon u.scheme _ hvsc]
      dsimp only
      unfold parseAfterScheme
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hsplit]
      cases u; simp_all
  | false =>
      have hsc_nil : u.scheme = [] := hns_sc hs
      have hfmt : formatUriCore u = bSlash :: bSlash :: (u.authority ++ u.path) := by
        simp [formatUriCore, hs, ha, hsafe]
      rw [hfmt]
      unfold parseUriCore
      simp only [splitScheme, beq_self_eq_true, ↓reduceIte]
      unfold parseAfterScheme
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hsplit]
      cases u; simp_all

/-- Concrete executable RFC 3986 §5.2.4 `remove_dot_segments` (fuel-bounded for total kernel execution,
    sufficient for all paths of length `<= fuel`, with `fuel := path.length + 2`). -/
def removeDotSegsStep (inp : List Nat) (out : List (List Nat)) : List Nat × List (List Nat) :=
  match inp with
  | [] => ([], out)
  | a :: rest1 =>
      if a == bDot then
        match rest1 with
        | [] => ([], out) -- 2D: "."
        | b :: rest2 =>
            if b == bSlash then (rest2, out) -- 2A: "./"
            else if b == bDot then
              match rest2 with
              | [] => ([], out) -- 2D: ".."
              | c :: rest3 =>
                  if c == bSlash then (rest3, out) -- 2A: "../"
                  else
                    let (seg, rem) := splitAtByte bSlash inp
                    (rem, out ++ [seg])
            else
              let (seg, rem) := splitAtByte bSlash inp
              (rem, out ++ [seg])
      else if a == bSlash then
        match rest1 with
        | [] => ([], out ++ [[bSlash]])
        | b :: rest2 =>
            if b == bDot then
              match rest2 with
              | [] => ([bSlash], out) -- 2B: "/."
              | c :: rest3 =>
                  if c == bSlash then (bSlash :: rest3, out) -- 2B: "/./"
                  else if c == bDot then
                    match rest3 with
                    | [] => ([bSlash], out.dropLast) -- 2C: "/.."
                    | d :: rest4 =>
                        if d == bSlash then (bSlash :: rest4, out.dropLast) -- 2C: "/../"
                        else
                          let (seg, rem) := splitAtByte bSlash rest1
                          (rem, out ++ [bSlash :: seg])
                  else
                    let (seg, rem) := splitAtByte bSlash rest1
                    (rem, out ++ [bSlash :: seg])
            else
              let (seg, rem) := splitAtByte bSlash rest1
              (rem, out ++ [bSlash :: seg])
      else
        let (seg, rem) := splitAtByte bSlash inp
        (rem, out ++ [seg])

def removeDotSegsLoop : Nat → List Nat → List (List Nat) → List Nat
  | 0, _, out        => out.flatten
  | _ + 1, [], out   => out.flatten
  | n + 1, inp, out  =>
      let (inp', out') := removeDotSegsStep inp out
      removeDotSegsLoop n inp' out'

/-- Total executable RFC 3986 §5.2.4 `remove_dot_segments`. -/
def removeDotSegments (path : List Nat) : List Nat :=
  removeDotSegsLoop (path.length + 2) path []

/-- RFC 3986 §5.2.3 `merge_paths` (`merge_paths_raw` in `url_percent_path_helpers.zed`). -/
def dropAfterLastSlash (path : List Nat) : List Nat :=
  let rev := path.reverse
  let rec go : List Nat → List Nat
    | []        => []
    | b :: rest => if b == bSlash then (b :: rest).reverse else go rest
  go rev

def mergePaths (baseHasAuth : Bool) (basePath relPath : List Nat) : List Nat :=
  if baseHasAuth && basePath.isEmpty then
    bSlash :: relPath
  else
    dropAfterLastSlash basePath ++ relPath

/-- Exact mirror of `resolve_reference` in `zed/lib/codec/url_percent.zed` (lines 331–358),
    parameterized by a dot-segment removal function `rmDot` (instantiated with `removeDotSegments`). -/
def resolveReferenceCore (rmDot : List Nat → List Nat) (base rel : UriCore) : Option UriCore :=
  if !base.hasScheme then none
  else if rel.hasScheme then
    some { rel with path := guardAuthoritylessPath rel.hasAuthority (rmDot rel.path) }
  else if rel.hasAuthority then
    some { rel with hasScheme := true, scheme := base.scheme, path := rmDot rel.path }
  else if rel.path.isEmpty then
    some { base with path := guardAuthoritylessPath base.hasAuthority base.path }
  else
    let rawPath :=
      match rel.path with
      | b :: _ => if b == bSlash then rmDot rel.path else rmDot (mergePaths base.hasAuthority base.path rel.path)
      | []     => rmDot (mergePaths base.hasAuthority base.path rel.path)
    some { base with path := guardAuthoritylessPath base.hasAuthority rawPath }

/-- Exact mirror of `normalize_uri` path-guarding logic in `zed/lib/codec/url_percent.zed` (lines 374–392),
    parameterized by percent-normalization `normPct` and dot-segment removal `rmDot`. -/
def normalizeUriCore (normPct : List Nat → List Nat) (rmDot : List Nat → List Nat)
    (u : UriCore) : UriCore :=
  let pPct := normPct u.path
  let canRemoveDots := u.hasScheme || u.hasAuthority || (pPct.head? == some bSlash)
  let pNorm :=
    if canRemoveDots then
      guardAuthoritylessPath u.hasAuthority (rmDot pPct)
    else
      guardAuthoritylessPath u.hasAuthority pPct
  { u with path := pNorm }

/-- Theorem 31 (CLAUDE_AUDIT Z16 Reference-Resolution Authority Non-Confusion):
    For ANY dot-segment-removal function `rmDot`, ANY valid base URI, and ANY relative reference `rel`,
    whenever `resolveReferenceCore rmDot base rel = some res` and `res.hasAuthority = false`,
    `startsWithDoubleSlash res.path = false` and re-parsing `formatUriCore res` NEVER produces an authority! -/
theorem resolveReferenceCore_authorityless_sound
    (rmDot : List Nat → List Nat) (base rel res : UriCore)
    (hres : resolveReferenceCore rmDot base rel = some res)
    (hna : res.hasAuthority = false)
    (hbsc : ValidScheme base.scheme)
    (hrsc : rel.hasScheme = true → ValidScheme rel.scheme) :
    startsWithDoubleSlash res.path = false ∧
    (parseUriCore (formatUriCore res)).hasAuthority = false ∧
    (parseUriCore (formatUriCore res)).authority = [] := by
  have hpath_and_sc : startsWithDoubleSlash res.path = false ∧
      (res.hasScheme = true → ValidScheme res.scheme) := by
    unfold resolveReferenceCore at hres
    split at hres
    · simp at hres
    · split at hres
      · rename_i hrel_sc
        simp only [Option.some.injEq] at hres
        subst hres
        simp only at hna
        exact ⟨by simp [hna, guardAuthoritylessPath_never_double_slash], fun _ => hrsc hrel_sc⟩
      · split at hres
        · rename_i hrel_auth
          simp only [Option.some.injEq] at hres
          subst hres
          simp [hrel_auth] at hna
        · split at hres
          · simp only [Option.some.injEq] at hres
            subst hres
            simp only at hna
            exact ⟨by simp [hna, guardAuthoritylessPath_never_double_slash], fun _ => hbsc⟩
          · simp only [Option.some.injEq] at hres
            subst hres
            simp only at hna
            exact ⟨by simp [hna, guardAuthoritylessPath_never_double_slash], fun _ => hbsc⟩
  have hnc := format_parse_authorityless_no_confusion res hna hpath_and_sc.2
  exact ⟨hpath_and_sc.1, hnc.1, hnc.2⟩

/-- Theorem 32 (CLAUDE_AUDIT Z16 URI-Normalization Authority Non-Confusion):
    For ANY `normPct`, `rmDot`, and ANY authority-less `u : UriCore` (with valid scheme if present),
    `n := normalizeUriCore normPct rmDot u` satisfies `n.hasAuthority = false`,
    `startsWithDoubleSlash n.path = false`, and re-parsing `formatUriCore n` NEVER produces an authority! -/
theorem normalizeUriCore_authorityless_sound
    (normPct rmDot : List Nat → List Nat) (u : UriCore)
    (hna : u.hasAuthority = false)
    (hsc : u.hasScheme = true → ValidScheme u.scheme) :
    let n := normalizeUriCore normPct rmDot u
    n.hasAuthority = false ∧
    startsWithDoubleSlash n.path = false ∧
    (parseUriCore (formatUriCore n)).hasAuthority = false ∧
    (parseUriCore (formatUriCore n)).authority = [] := by
  intro n
  have hn_na : n.hasAuthority = false := hna
  have hn_no2 : startsWithDoubleSlash n.path = false := by
    dsimp only [n, normalizeUriCore]
    rw [hna]
    split <;> exact guardAuthoritylessPath_never_double_slash _
  have hn_sc : n.hasScheme = true → ValidScheme n.scheme := hsc
  have hnc := format_parse_authorityless_no_confusion n hn_na hn_sc
  exact ⟨hn_na, hn_no2, hnc.1, hnc.2⟩

/-! ============================================================================
    Part 4: Constructive Negative-Control Refutation Theorems (`CE1`–`CE6`)
    ============================================================================ -/

/-- Buggy formatter omitting `guardAuthoritylessPath` (pre-Z16 behavior). -/
def formatUriUnguarded (u : UriCore) : List Nat :=
  let s0 := if u.hasScheme then u.scheme ++ [bColon] else []
  let s1 := if u.hasAuthority then s0 ++ [bSlash, bSlash] ++ u.authority else s0
  s1 ++ u.path

/-- Buggy `resolveReference` omitting `guardAuthoritylessPath` (exact pre-Z16 bug in `url_percent.zed`). -/
def resolveReferenceUnguarded (rmDot : List Nat → List Nat) (base rel : UriCore) : Option UriCore :=
  if !base.hasScheme then none
  else if rel.hasScheme then
    some { rel with path := rmDot rel.path }
  else if rel.hasAuthority then
    some { rel with hasScheme := true, scheme := base.scheme, path := rmDot rel.path }
  else if rel.path.isEmpty then
    some base
  else
    let rawPath :=
      match rel.path with
      | b :: _ => if b == bSlash then rmDot rel.path else rmDot (mergePaths base.hasAuthority base.path rel.path)
      | []     => rmDot (mergePaths base.hasAuthority base.path rel.path)
    some { base with path := rawPath }

/-- Buggy `formatSafePath` omitting the relative-path `./` colon guard. -/
def formatUriNoColonGuard (u : UriCore) : List Nat :=
  let s0 := if u.hasScheme then u.scheme ++ [bColon] else []
  let s1 := if u.hasAuthority then s0 ++ [bSlash, bSlash] ++ u.authority else s0
  s1 ++ guardAuthoritylessPath u.hasAuthority u.path

/-- Buggy path-segment encoder that mistakenly keeps `/` unencoded. -/
def encodeByteBuggyKeepSlash (b : Nat) : List Nat :=
  if isPcharRaw b || b == bSlash then [b]
  else [bPercent, hexUpperByte (b / 16), hexUpperByte (b % 16)]

/-- Buggy path encoder that mistakenly keeps `?` and `#` unencoded. -/
def encodeByteBuggyKeepQMarkHash (b : Nat) : List Nat :=
  if isPcharRaw b || b == bSlash || b == bQMark || b == bHash then [b]
  else [bPercent, hexUpperByte (b / 16), hexUpperByte (b % 16)]

/-- Buggy form encoder that mistakenly leaves literal `+` unencoded. -/
def encodeByteBuggyFormKeepPlus (b : Nat) : List Nat :=
  if b == bSpace then [bPlus]
  else if isUnreserved b || b == bPlus then [b]
  else [bPercent, hexUpperByte (b / 16), hexUpperByte (b % 16)]

/-- CE1: Without `guardAuthoritylessPath`, formatting an authority-less URI with path `//evil.example/x`
    causes `parseUriCore` to re-parse `evil.example` as a network authority! -/
theorem ce1_unguarded_format_causes_authority_confusion :
    ¬ (∀ u : UriCore, u.hasAuthority = false →
        (parseUriCore (formatUriUnguarded u)).hasAuthority = false) := by
  intro h
  let u : UriCore :=
    { hasScheme := true
      scheme := ([97, 112, 112] : List Nat) /- "app" -/
      hasAuthority := false
      authority := []
      path := ([47, 47, 101, 118, 105, 108, 46, 101, 120, 97, 109, 112, 108, 101, 47, 120] : List Nat) /- "//evil.example/x" -/ }
  have hbad := h u rfl
  revert hbad
  decide

/-- CE2: Without `guardAuthoritylessPath` in `resolveReference` (the exact pre-Z16 bug),
    resolving `/.//evil.example/x` against `app:/b/c` produces a `//`-prefixed authority-less path! -/
theorem ce2_unguarded_resolve_breaks_z16_invariant :
    ¬ (∀ base rel res : UriCore,
        resolveReferenceUnguarded removeDotSegments base rel = some res →
        res.hasAuthority = false →
        startsWithDoubleSlash res.path = false) := by
  intro h
  let base : UriCore :=
    { hasScheme := true
      scheme := ([97, 112, 112] : List Nat) /- "app" -/
      hasAuthority := false
      authority := []
      path := ([47, 98, 47, 99] : List Nat) /- "/b/c" -/ }
  let rel : UriCore :=
    { hasScheme := false
      scheme := []
      hasAuthority := false
      authority := []
      path := ([47, 46, 47, 47, 101, 118, 105, 108, 46, 101, 120, 97, 109, 112, 108, 101, 47, 120] : List Nat) /- "/.//evil.example/x" -/ }
  let res : UriCore :=
    { hasScheme := true
      scheme := ([97, 112, 112] : List Nat) /- "app" -/
      hasAuthority := false
      authority := []
      path := ([47, 47, 101, 118, 105, 108, 46, 101, 120, 97, 109, 112, 108, 101, 47, 120] : List Nat) /- "//evil.example/x" -/ }
  have hres : resolveReferenceUnguarded removeDotSegments base rel = some res := by decide
  have hbad := h base rel res hres rfl
  revert hbad
  decide

/-- CE3: Without the `./` colon guard in `formatSafePath`, a scheme-less relative path `foo:bar`
    is re-parsed as scheme `foo` with path `bar` (scheme confusion!). -/
theorem ce3_no_colon_guard_causes_scheme_confusion :
    ¬ (∀ u : UriCore, u.hasScheme = false → u.hasAuthority = false →
        (parseUriCore (formatUriNoColonGuard u)).hasScheme = false) := by
  intro h
  let u : UriCore :=
    { hasScheme := false
      scheme := []
      hasAuthority := false
      authority := []
      path := ([102, 111, 111, 58, 98, 97, 114] : List Nat) /- "foo:bar" -/ }
  have hbad := h u rfl rfl
  revert hbad
  decide

/-- CE4: A buggy path-segment encoder that leaves `/` unencoded fails slash non-injection
    and injects leading `//` authority confusion. -/
theorem ce4_buggy_pathSegment_keeps_slash_injects_double_slash :
    ¬ (∀ bs : List Nat, AllBytes bs →
        startsWithDoubleSlash (bs.flatMap encodeByteBuggyKeepSlash) = false) := by
  intro h
  have hbad := h (([47, 47, 101, 118, 105, 108] : List Nat) /- "//evil" -/) (allBytes_of_all_lt256 (by decide))
  revert hbad
  decide

/-- CE5: A buggy path encoder that leaves `?` and `#` unencoded leaks query/fragment delimiters
    into the encoded path. -/
theorem ce5_buggy_path_keeps_qmark_hash_leaks_delimiters :
    ¬ (∀ bs : List Nat, AllBytes bs →
        bQMark ∉ bs.flatMap encodeByteBuggyKeepQMarkHash ∧
        bHash ∉ bs.flatMap encodeByteBuggyKeepQMarkHash) := by
  intro h
  have hbad := (h (([47, 97, 63, 98, 35, 99] : List Nat) /- "/a?b#c" -/) (allBytes_of_all_lt256 (by decide))).1
  exact hbad (by decide)

/-- CE6: A buggy form encoder that leaves literal `+` unencoded breaks `application/x-www-form-urlencoded`
    decode roundtrip (`+` collides with space). -/
theorem ce6_buggy_form_keeps_plus_breaks_roundtrip :
    ¬ (∀ bs : List Nat, AllBytes bs →
        percentDecodeStrict true (bs.flatMap encodeByteBuggyFormKeepPlus) = some bs) := by
  intro h
  have hbad := h [bPlus] (allBytes_of_all_lt256 (by decide))
  revert hbad
  decide

/-! ============================================================================
    Part 5: Executable `rfl` / `decide` Witnesses (Including Exact Z16 Reproducers)
    ============================================================================ -/

/-- Witness 1 (Exact CLAUDE_AUDIT Z16 Reproducer #1):
    `resolve_reference("app:/b/c", "/.//evil.example/x")` stays authority-less,
    preserves path `"/.//evil.example/x"`, formats to `"app:/.//evil.example/x"`,
    and satisfies exact `parseUriCore (formatUriCore res) = res`. -/
theorem witness_z16_reproducer_1_resolve_app :
    (let base := parseUriCore (([97, 112, 112, 58, 47, 98, 47, 99] : List Nat) /- "app:/b/c" -/)
     let rel  := parseUriCore (([47, 46, 47, 47, 101, 118, 105, 108, 46, 101, 120, 97, 109, 112, 108, 101, 47, 120] : List Nat) /- "/.//evil.example/x" -/)
     match resolveReferenceCore removeDotSegments base rel with
     | some res =>
         res.hasAuthority == false &&
         res.authority.isEmpty &&
         res.path == ([47, 46, 47, 47, 101, 118, 105, 108, 46, 101, 120, 97, 109, 112, 108, 101, 47, 120] : List Nat) /- "/.//evil.example/x" -/ &&
         formatUriCore res == ([97, 112, 112, 58, 47, 46, 47, 47, 101, 118, 105, 108, 46, 101, 120, 97, 109, 112, 108, 101, 47, 120] : List Nat) /- "app:/.//evil.example/x" -/ &&
         parseUriCore (formatUriCore res) == res
     | none => false) = true := by
  decide

/-- Witness 2 (Exact CLAUDE_AUDIT Z16 Reproducer #2):
    `normalize_uri("a:/.//evil.example/x")` stays authority-less, preserves `"/.//evil.example/x"`,
    and satisfies exact `parseUriCore (formatUriCore n) = n`. -/
theorem witness_z16_reproducer_2_normalize_a :
    (let u := parseUriCore (([97, 58, 47, 46, 47, 47, 101, 118, 105, 108, 46, 101, 120, 97, 109, 112, 108, 101, 47, 120] : List Nat) /- "a:/.//evil.example/x" -/)
     let n := normalizeUriCore id removeDotSegments u
     n.hasAuthority == false &&
     n.authority.isEmpty &&
     n.path == ([47, 46, 47, 47, 101, 118, 105, 108, 46, 101, 120, 97, 109, 112, 108, 101, 47, 120] : List Nat) /- "/.//evil.example/x" -/ &&
     formatUriCore n == ([97, 58, 47, 46, 47, 47, 101, 118, 105, 108, 46, 101, 120, 97, 109, 112, 108, 101, 47, 120] : List Nat) /- "a:/.//evil.example/x" -/ &&
     parseUriCore (formatUriCore n) == n) = true := by
  decide

/-- Witness 3 (Z16 `..//` Dot-Dot Attack on Authority-Less Base URI):
    `resolve_reference("http:/a/b", "..//evil.com/p")` formats as `"http:/.//evil.com/p"`
    and round-trips with `hasAuthority = false`. -/
theorem witness_z16_reproducer_3_dotdot_attack :
    (let base := parseUriCore (([104, 116, 116, 112, 58, 47, 97, 47, 98] : List Nat) /- "http:/a/b" -/)
     let rel  := parseUriCore (([46, 46, 47, 47, 101, 118, 105, 108, 46, 99, 111, 109, 47, 112] : List Nat) /- "..//evil.com/p" -/)
     match resolveReferenceCore removeDotSegments base rel with
     | some res =>
         res.hasAuthority == false &&
         res.path == ([47, 46, 47, 47, 101, 118, 105, 108, 46, 99, 111, 109, 47, 112] : List Nat) /- "/.//evil.com/p" -/ &&
         formatUriCore res == ([104, 116, 116, 112, 58, 47, 46, 47, 47, 101, 118, 105, 108, 46, 99, 111, 109, 47, 112] : List Nat) /- "http:/.//evil.com/p" -/ &&
         parseUriCore (formatUriCore res) == res
     | none => false) = true := by
  decide

/-- Witness 4: Path-segment encoding escapes `//evil` to `%2F%2Fevil` (zero raw slashes). -/
theorem witness_percentEncode_pathSegment_slashes :
    percentEncode .pathSegment (([47, 47, 101, 118, 105, 108] : List Nat) /- "//evil" -/) = ([37, 50, 70, 37, 50, 70, 101, 118, 105, 108] : List Nat) /- "%2F%2Fevil" -/ := by
  rfl

/-- Witness 5: Path encoding keeps `/` and unreserved chars while escaping `?` and `#`. -/
theorem witness_percentEncode_path_qmark_hash :
    percentEncode .path (([47, 97, 47, 98, 63, 99, 35, 100] : List Nat) /- "/a/b?c#d" -/) = ([47, 97, 47, 98, 37, 51, 70, 99, 37, 50, 51, 100] : List Nat) /- "/a/b%3Fc%23d" -/ := by
  rfl

/-- Witness 6: Component encode/decode roundtrip preserves all reserved delimiters verbatim. -/
theorem witness_component_roundtrip_delimiters :
    percentDecodeStrict false (percentEncode .component (([97, 47, 98, 63, 99, 35, 100, 37, 101, 43, 102, 58, 103, 64, 104] : List Nat) /- "a/b?c#d%e+f:g@h" -/)) =
      some (([97, 47, 98, 63, 99, 35, 100, 37, 101, 43, 102, 58, 103, 64, 104] : List Nat) /- "a/b?c#d%e+f:g@h" -/) := by
  rfl

/-- Witness 7: Form encode/decode roundtrip distinguishes space (`+`) from literal `+` (`%2B`). -/
theorem witness_form_roundtrip_space_and_plus :
    percentEncode .queryForm (([97, 32, 98, 43, 99] : List Nat) /- "a b+c" -/) = ([97, 43, 98, 37, 50, 66, 99] : List Nat) /- "a+b%2Bc" -/ ∧
    percentDecodeStrict true (percentEncode .queryForm (([97, 32, 98, 43, 99] : List Nat) /- "a b+c" -/)) =
      some (([97, 32, 98, 43, 99] : List Nat) /- "a b+c" -/) := by
  exact ⟨rfl, rfl⟩

/-- Witness 8: Scheme-less relative path with colon in first segment is guarded with `./`
    and re-parses without scheme confusion. -/
theorem witness_relative_colon_guard :
    let u : UriCore :=
      { hasScheme := false, scheme := [], hasAuthority := false, authority := [],
        path := ([102, 111, 111, 58, 98, 97, 114] : List Nat) /- "foo:bar" -/ }
    formatUriCore u = ([46, 47, 102, 111, 111, 58, 98, 97, 114] : List Nat) /- "./foo:bar" -/ ∧
    (parseUriCore (formatUriCore u)).hasScheme = false := by
  exact ⟨rfl, rfl⟩

/-! ============================================================================
    Part 6: Master RFC 3986 Z16 Soundness Theorem & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- Master RFC 3986 URL Percent-Encoding & Path/Authority Boundary Preservation Soundness Theorem
    (CLAUDE_AUDIT Z16). -/
theorem master_rfc3986_z16_url_path_authority_soundness :
    -- (1) Reserved and unreserved character sets are strictly disjoint
    (∀ b, isUnreserved b = true → isReserved b = false) ∧
    -- (2) Path-segment encoding never emits '/'
    (∀ bs, AllBytes bs → bSlash ∉ percentEncode .pathSegment bs) ∧
    -- (3) Component encoding never emits raw reserved delimiters
    (∀ bs, AllBytes bs → ∀ c ∈ percentEncode .component bs, isReserved c = false) ∧
    -- (4) Path encoding never injects '?', '#', or '//'
    (∀ bs, AllBytes bs →
      bQMark ∉ percentEncode .path bs ∧
      bHash ∉ percentEncode .path bs ∧
      (hasDoubleSlash bs = false → hasDoubleSlash (percentEncode .path bs) = false)) ∧
    -- (5) Exact percent-encode/decode roundtrip invertibility (non-form & form modes)
    (∀ mode, mode ≠ .queryForm → ∀ bs, AllBytes bs →
      percentDecodeStrict false (percentEncode mode bs) = some bs) ∧
    (∀ bs, AllBytes bs →
      percentDecodeStrict true (percentEncode .queryForm bs) = some bs) ∧
    -- (6) Authority-less URI formatting never triggers '//' authority confusion on re-parse
    (∀ u : UriCore, u.hasAuthority = false →
      (u.hasScheme = true → ValidScheme u.scheme) →
      (parseUriCore (formatUriCore u)).hasAuthority = false ∧
      (parseUriCore (formatUriCore u)).authority = []) ∧
    -- (7) Reference resolution and URI normalization preserve the Z16 authority-less boundary
    (∀ rmDot base rel res,
      resolveReferenceCore rmDot base rel = some res →
      res.hasAuthority = false →
      ValidScheme base.scheme →
      (rel.hasScheme = true → ValidScheme rel.scheme) →
      startsWithDoubleSlash res.path = false ∧
      (parseUriCore (formatUriCore res)).hasAuthority = false) ∧
    (∀ normPct rmDot u,
      u.hasAuthority = false →
      (u.hasScheme = true → ValidScheme u.scheme) →
      startsWithDoubleSlash (normalizeUriCore normPct rmDot u).path = false ∧
      (parseUriCore (formatUriCore (normalizeUriCore normPct rmDot u))).hasAuthority = false) := by
  refine ⟨unreserved_disjoint_reserved,
          percentEncode_pathSegment_no_slash,
          percentEncode_component_no_reserved,
          ?_,
          percentDecodeStrict_percentEncode_roundtrip,
          percentDecodeStrict_formEncode_roundtrip,
          ?_,
          ?_,
          ?_⟩
  · intro bs hbs
    have hqh := percentEncode_path_no_qmark_or_hash bs hbs
    exact ⟨hqh.1, hqh.2, percentEncode_path_no_double_slash bs hbs⟩
  · intro u hna hsc
    exact format_parse_authorityless_no_confusion u hna hsc
  · intro rmDot base rel res hres hna hbsc hrsc
    have h := resolveReferenceCore_authorityless_sound rmDot base rel res hres hna hbsc hrsc
    exact ⟨h.1, h.2.1⟩
  · intro normPct rmDot u hna hsc
    have h := normalizeUriCore_authorityless_sound normPct rmDot u hna hsc
    exact ⟨h.2.1, h.2.2.1⟩

end ZedVerify.Rfc3986UrlPathAuthorityNonConfusionSound

/-- info: 'ZedVerify.Rfc3986UrlPathAuthorityNonConfusionSound.master_rfc3986_z16_url_path_authority_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Rfc3986UrlPathAuthorityNonConfusionSound.master_rfc3986_z16_url_path_authority_soundness

/-- info: 'ZedVerify.Rfc3986UrlPathAuthorityNonConfusionSound.percentEncode_path_no_double_slash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Rfc3986UrlPathAuthorityNonConfusionSound.percentEncode_path_no_double_slash

/-- info: 'ZedVerify.Rfc3986UrlPathAuthorityNonConfusionSound.percentDecodeStrict_percentEncode_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Rfc3986UrlPathAuthorityNonConfusionSound.percentDecodeStrict_percentEncode_roundtrip

/-- info: 'ZedVerify.Rfc3986UrlPathAuthorityNonConfusionSound.format_parse_authorityless_no_confusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Rfc3986UrlPathAuthorityNonConfusionSound.format_parse_authorityless_no_confusion

/-- info: 'ZedVerify.Rfc3986UrlPathAuthorityNonConfusionSound.resolveReferenceCore_authorityless_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Rfc3986UrlPathAuthorityNonConfusionSound.resolveReferenceCore_authorityless_sound

/-- info: 'ZedVerify.Rfc3986UrlPathAuthorityNonConfusionSound.normalizeUriCore_authorityless_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Rfc3986UrlPathAuthorityNonConfusionSound.normalizeUriCore_authorityless_sound

/-- info: 'ZedVerify.Rfc3986UrlPathAuthorityNonConfusionSound.ce1_unguarded_format_causes_authority_confusion' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.Rfc3986UrlPathAuthorityNonConfusionSound.ce1_unguarded_format_causes_authority_confusion

/-- info: 'ZedVerify.Rfc3986UrlPathAuthorityNonConfusionSound.ce2_unguarded_resolve_breaks_z16_invariant' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.Rfc3986UrlPathAuthorityNonConfusionSound.ce2_unguarded_resolve_breaks_z16_invariant

/-- info: 'ZedVerify.Rfc3986UrlPathAuthorityNonConfusionSound.witness_z16_reproducer_1_resolve_app' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.Rfc3986UrlPathAuthorityNonConfusionSound.witness_z16_reproducer_1_resolve_app
