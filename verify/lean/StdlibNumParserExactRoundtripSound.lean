/-
  Wave 83 — Zero-Trust Lean 4.36 Formal Proof (`w83_lean_14_num_parser_roundtrip`):
  Stdlib Exact Integer / Hex / Bin Parser Overflow-Safety & Format Roundtrip Soundness.

  Models & Formally Verifies (`zed/lib/parse/num_radix_parsers.zed`,
  `zed/lib/text/parse_num.zed`, `zed/lib/text/parse_num_u64.zed`):
  1. Typed fail-closed error atoms (`NumParseErr`: `#emptyInput`, `#invalidNumber`,
     `#overflow`, `#invalidRadix`) and `ParseResult α`.
  2. Radix-10, radix-16 (case-insensitive `0-9`, `A-F`, `a-f`), and radix-2 (`0-1`)
     ASCII digit encoding and decoding with exact range invariants and roundtrip lemmas.
  3. Unbounded exact integer formatter `fmt_int : Int → List Nat` and parser
     `parse_int : List Nat → ParseResult Int`, proving:
       - `∀ n : Int, parse_int (fmt_int n) = .ok n`
       - `fmt_int` injectivity
       - Unbounded radix-16 and radix-2 `Nat` roundtrips (bare and `0x`/`0b`-prefixed).
  4. Checked 64-bit signed (`i64`, `[-2^63, 2^63 - 1]`) and unsigned (`u64`, `[0, 2^64 - 1]`)
     radix-10, radix-16, and radix-2 decoders with pre-multiplication quotient/remainder
     overflow guards (`q_max`, `r_max`, `q_min`, `r_min`), proving:
       - Exact equivalence between the pre-multiply guard and mathematical overflow.
       - No silent overflow: every `.ok v` satisfies exact bounds and equals the exact
         mathematical value of the input digits.
       - Complete overflow detection: syntactically valid out-of-range inputs return
         `.err .overflow` (never silently wrapping or truncating).
       - Syntax-before-overflow precedence: malformed trailing bytes or invalid `_`
         separators return `.err .invalidNumber` even after an intermediate overflow.
       - Full 64-bit roundtrip soundness for `i64` (decimal, including `I64_MIN` and
         `I64_MAX`) and `u64` (decimal, hex, binary).
  5. Malformed and empty string fail-closed theorems:
       - Empty strings always return `.err .emptyInput`.
       - Sign-only (`"+"`, `"-"`), prefix-only (`"0x"`, `"0b"`), leading/trailing/double
         underscores, and any non-digit/non-underscore byte return `.err .invalidNumber`.
       - Out-of-domain radices return `.err .invalidRadix`.

  Standalone zero-trust Lean 4.36 proof: zero imports, zero `sorry`, zero `admit`,
  zero `axiom`, zero `unsafe`, zero `implemented_by`, zero `partial`, zero `native_decide`.
-/

namespace ZedVerify.StdlibNumParserExactRoundtripSound

/-! ============================================================================
    PART 1: TYPED FAILURE ATOMS, CONSTANTS, AND BOUNDS
    ============================================================================ -/

/-- Typed fail-closed error atoms matching `zed/lib/parse/num_radix_parsers.zed`
    and `zed/lib/text/parse_num.zed`. -/
inductive NumParseErr where
  | emptyInput
  | invalidNumber
  | overflow
  | invalidRadix
  deriving DecidableEq, Repr

/-- Typed parser result separating values from fail-closed error atoms. -/
inductive ParseResult (α : Type) where
  | ok (val : α)
  | err (e : NumParseErr)
  deriving DecidableEq, Repr

/-- ASCII byte constants used by the stdlib numeric parsers and formatters. -/
def BYTE_PLUS  : Nat := 43  -- '+'
def BYTE_MINUS : Nat := 45  -- '-'
def BYTE_D0    : Nat := 48  -- '0'
def BYTE_D1    : Nat := 49  -- '1'
def BYTE_D9    : Nat := 57  -- '9'
def BYTE_UA    : Nat := 65  -- 'A'
def BYTE_UB    : Nat := 66  -- 'B'
def BYTE_UF    : Nat := 70  -- 'F'
def BYTE_UX    : Nat := 88  -- 'X'
def BYTE_UNDER : Nat := 95  -- '_'
def BYTE_LA    : Nat := 97  -- 'a'
def BYTE_LB    : Nat := 98  -- 'b'
def BYTE_LF    : Nat := 102 -- 'f'
def BYTE_LX    : Nat := 120 -- 'x'

/-- Signed 64-bit integer bounds `[-2^63, 2^63 - 1]`. -/
def I64_MAX : Int := 9223372036854775807
def I64_MIN : Int := -9223372036854775808

/-- Unsigned 64-bit integer bound `2^64 - 1`. -/
def U64_MAX : Nat := 18446744073709551615

/-- Supported exact stdlib radices for this formalization: binary (2), decimal (10), hex (16). -/
def isSupportedRadix (rad : Nat) : Bool :=
  rad == 2 || rad == 10 || rad == 16

theorem supportedRadix_ge_two {rad : Nat} (h : isSupportedRadix rad = true) : rad ≥ 2 := by
  simp [isSupportedRadix] at h
  omega

theorem i64_bounds_exact : I64_MAX = (2 ^ 63 : Int) - 1 ∧ I64_MIN = -(2 ^ 63 : Int) := by
  decide

theorem u64_bound_exact : U64_MAX = 2 ^ 64 - 1 := by
  decide

/-! ============================================================================
    PART 2: RADIX-10, RADIX-16, RADIX-2 DIGIT CODECS
    ============================================================================ -/

/-- Decode a single ASCII decimal digit `'0'..'9'`. -/
def decodeDecDigit (b : Nat) : Option Nat :=
  if BYTE_D0 ≤ b ∧ b ≤ BYTE_D9 then some (b - BYTE_D0) else none

/-- Decode a single ASCII hexadecimal digit `'0'..'9'`, `'A'..'F'`, `'a'..'f'`. -/
def decodeHexDigit (b : Nat) : Option Nat :=
  if BYTE_D0 ≤ b ∧ b ≤ BYTE_D9 then some (b - BYTE_D0)
  else if BYTE_UA ≤ b ∧ b ≤ BYTE_UF then some (b - BYTE_UA + 10)
  else if BYTE_LA ≤ b ∧ b ≤ BYTE_LF then some (b - BYTE_LA + 10)
  else none

/-- Decode a single ASCII binary digit `'0'..'1'`. -/
def decodeBinDigit (b : Nat) : Option Nat :=
  if b = BYTE_D0 then some 0
  else if b = BYTE_D1 then some 1
  else none

/-- Unified radix digit decoder for radices 2, 10, and 16. -/
def decodeRadixDigit (rad : Nat) (b : Nat) : Option Nat :=
  if rad = 10 then decodeDecDigit b
  else if rad = 16 then decodeHexDigit b
  else if rad = 2 then decodeBinDigit b
  else none

/-- Encode a digit `0..9` to ASCII `'0'..'9'`. -/
def encodeDecDigit (d : Nat) : Nat := BYTE_D0 + d

/-- Encode a hex digit `0..15` to lowercase ASCII `'0'..'9'`, `'a'..'f'`. -/
def encodeHexLowerDigit (d : Nat) : Nat :=
  if d < 10 then BYTE_D0 + d else BYTE_LA + (d - 10)

/-- Encode a hex digit `0..15` to uppercase ASCII `'0'..'9'`, `'A'..'F'`. -/
def encodeHexUpperDigit (d : Nat) : Nat :=
  if d < 10 then BYTE_D0 + d else BYTE_UA + (d - 10)

/-- Encode a binary digit `0..1` to ASCII `'0'..'1'`. -/
def encodeBinDigit (d : Nat) : Nat := BYTE_D0 + d

/-- Unified canonical (lowercase) radix digit encoder for radices 2, 10, and 16. -/
def encodeRadixDigit (rad : Nat) (d : Nat) : Nat :=
  if rad = 10 then encodeDecDigit d
  else if rad = 16 then encodeHexLowerDigit d
  else encodeBinDigit d

theorem decodeDecDigit_lt {b d : Nat} (h : decodeDecDigit b = some d) : d < 10 := by
  unfold decodeDecDigit BYTE_D0 BYTE_D9 at h
  split at h <;> simp_all <;> omega

theorem decodeHexDigit_lt {b d : Nat} (h : decodeHexDigit b = some d) : d < 16 := by
  unfold decodeHexDigit BYTE_D0 BYTE_D9 BYTE_UA BYTE_UF BYTE_LA BYTE_LF at h
  split at h
  · simp_all; omega
  · split at h
    · simp_all; omega
    · split at h <;> simp_all <;> omega

theorem decodeBinDigit_lt {b d : Nat} (h : decodeBinDigit b = some d) : d < 2 := by
  unfold decodeBinDigit BYTE_D0 BYTE_D1 at h
  split at h
  · simp_all; omega
  · split at h <;> simp_all <;> omega

theorem decodeRadixDigit_lt {rad b d : Nat} (h : decodeRadixDigit rad b = some d) :
    d < rad := by
  unfold decodeRadixDigit at h
  split at h
  · subst ‹rad = 10›; exact decodeDecDigit_lt h
  · split at h
    · subst ‹rad = 16›; exact decodeHexDigit_lt h
    · split at h
      · subst ‹rad = 2›; exact decodeBinDigit_lt h
      · simp at h

theorem decodeRadixDigit_not_under {rad b d : Nat} (h : decodeRadixDigit rad b = some d) :
    b ≠ BYTE_UNDER := by
  intro hb
  subst hb
  unfold decodeRadixDigit decodeDecDigit decodeHexDigit decodeBinDigit at h
  unfold BYTE_UNDER BYTE_D0 BYTE_D1 BYTE_D9 BYTE_UA BYTE_UF BYTE_LA BYTE_LF at h
  split at h <;> simp_all

theorem decodeDecDigit_encode {d : Nat} (hd : d < 10) :
    decodeDecDigit (encodeDecDigit d) = some d := by
  unfold decodeDecDigit encodeDecDigit BYTE_D0 BYTE_D9
  have h1 : 48 ≤ 48 + d ∧ 48 + d ≤ 57 := by omega
  simp [h1]

theorem decodeHexDigit_encodeLower {d : Nat} (hd : d < 16) :
    decodeHexDigit (encodeHexLowerDigit d) = some d := by
  unfold decodeHexDigit encodeHexLowerDigit BYTE_D0 BYTE_D9 BYTE_UA BYTE_UF BYTE_LA BYTE_LF
  by_cases h10 : d < 10
  · simp only [h10, ↓reduceIte]
    have h1 : 48 ≤ 48 + d ∧ 48 + d ≤ 57 := by omega
    simp [h1]
  · simp only [h10, ↓reduceIte]
    have h1 : ¬(48 ≤ 97 + (d - 10) ∧ 97 + (d - 10) ≤ 57) := by omega
    have h2 : ¬(65 ≤ 97 + (d - 10) ∧ 97 + (d - 10) ≤ 70) := by omega
    have h3 : 97 ≤ 97 + (d - 10) ∧ 97 + (d - 10) ≤ 102 := by omega
    simp [h1, h2, h3]
    omega

theorem decodeHexDigit_encodeUpper {d : Nat} (hd : d < 16) :
    decodeHexDigit (encodeHexUpperDigit d) = some d := by
  unfold decodeHexDigit encodeHexUpperDigit BYTE_D0 BYTE_D9 BYTE_UA BYTE_UF BYTE_LA BYTE_LF
  by_cases h10 : d < 10
  · simp only [h10, ↓reduceIte]
    have h1 : 48 ≤ 48 + d ∧ 48 + d ≤ 57 := by omega
    simp [h1]
  · simp only [h10, ↓reduceIte]
    have h1 : ¬(48 ≤ 65 + (d - 10) ∧ 65 + (d - 10) ≤ 57) := by omega
    have h2 : 65 ≤ 65 + (d - 10) ∧ 65 + (d - 10) ≤ 70 := by omega
    simp [h1, h2]
    omega

theorem decodeBinDigit_encode {d : Nat} (hd : d < 2) :
    decodeBinDigit (encodeBinDigit d) = some d := by
  unfold decodeBinDigit encodeBinDigit BYTE_D0 BYTE_D1
  by_cases h0 : d = 0
  · subst h0; simp
  · have h1 : d = 1 := by omega
    subst h1; simp

theorem decodeRadixDigit_encode {rad d : Nat}
    (hrad : isSupportedRadix rad = true) (hd : d < rad) :
    decodeRadixDigit rad (encodeRadixDigit rad d) = some d := by
  simp [isSupportedRadix] at hrad
  unfold decodeRadixDigit encodeRadixDigit
  by_cases h10 : rad = 10
  · subst h10; simp [decodeDecDigit_encode hd]
  · by_cases h16 : rad = 16
    · subst h16; simp [decodeHexDigit_encodeLower hd]
    · have h2 : rad = 2 := by omega
      subst h2; simp [decodeBinDigit_encode hd]

theorem encodeRadixDigit_ne_under {rad d : Nat}
    (hrad : isSupportedRadix rad = true) (hd : d < rad) :
    encodeRadixDigit rad d ≠ BYTE_UNDER := by
  exact decodeRadixDigit_not_under (decodeRadixDigit_encode hrad hd)

/-! ============================================================================
    PART 3: DIGIT-STREAM SYNTAX & EXACT MATHEMATICAL EVALUATION
    ============================================================================ -/

/-- State of scanning a digit payload with optional `_` digit separators.
    Matches the exact state machine in `zed/lib/parse/num_radix_parsers.zed`:
    - `digs`: number of digits seen so far
    - `prevU`: whether the immediately preceding byte was `'_'`
    - `bad`: syntax error flag (sticky) -/
structure ScanState where
  acc   : Nat
  digs  : Nat
  prevU : Bool
  bad   : Bool
  deriving DecidableEq, Repr

/-- Exact (unbounded `Nat`) step of the digit scanner for radix `rad`. -/
def scanUnboundedStep (rad : Nat) (st : ScanState) (b : Nat) : ScanState :=
  if st.bad then st
  else if b = BYTE_UNDER then
    if st.digs > 0 ∧ st.prevU = false then
      { st with prevU := true }
    else
      { st with bad := true, prevU := true }
  else
    match decodeRadixDigit rad b with
    | some d =>
      { acc := st.acc * rad + d, digs := st.digs + 1, prevU := false, bad := false }
    | none =>
      { st with bad := true, prevU := false }

/-- Fold `scanUnboundedStep` across a byte list. -/
def scanUnbounded (rad : Nat) (st : ScanState) (bs : List Nat) : ScanState :=
  bs.foldl (scanUnboundedStep rad) st

/-- Initial scanner state. -/
def initScanState : ScanState := { acc := 0, digs := 0, prevU := false, bad := false }

/-- Extract the exact unbounded `Nat` parse result from a final `ScanState`. -/
def finalizeUnbounded (st : ScanState) : ParseResult Nat :=
  if st.bad ∨ st.digs = 0 ∨ st.prevU then .err .invalidNumber else .ok st.acc

/-- Exact unbounded `Nat` parser for a radix digit payload (no sign/prefix). -/
def parseNatPayload (rad : Nat) (bs : List Nat) : ParseResult Nat :=
  if bs.isEmpty then .err .invalidNumber
  else finalizeUnbounded (scanUnbounded rad initScanState bs)

theorem scanUnbounded_bad_sticky (rad : Nat) (st : ScanState) (bs : List Nat)
    (hbad : st.bad = true) :
    (scanUnbounded rad st bs).bad = true := by
  induction bs generalizing st with
  | nil => exact hbad
  | cons b rest ih =>
    simp only [scanUnbounded, List.foldl_cons]
    have hstep : scanUnboundedStep rad st b = st := by
      unfold scanUnboundedStep; simp [hbad]
    rw [hstep]
    exact ih st hbad

theorem scanUnbounded_append (rad : Nat) (st : ScanState) (xs ys : List Nat) :
    scanUnbounded rad st (xs ++ ys) = scanUnbounded rad (scanUnbounded rad st xs) ys := by
  simp [scanUnbounded, List.foldl_append]

/-- Pure digit-only list predicate (no underscores, every byte decodes in `rad`). -/
def AllRadixDigits (rad : Nat) : List Nat → Prop
  | [] => True
  | b :: rest => (∃ d, decodeRadixDigit rad b = some d) ∧ AllRadixDigits rad rest

/-- Exact mathematical value of a pure digit list, given an initial accumulator. -/
def evalPureDigits (rad : Nat) (acc : Nat) : List Nat → Nat
  | [] => acc
  | b :: rest =>
    match decodeRadixDigit rad b with
    | some d => evalPureDigits rad (acc * rad + d) rest
    | none => acc

theorem scanUnbounded_pure_digits (rad : Nat) (bs : List Nat) (st : ScanState)
    (hbad : st.bad = false) (hall : AllRadixDigits rad bs) :
    scanUnbounded rad st bs =
      { acc := evalPureDigits rad st.acc bs
        digs := st.digs + bs.length
        prevU := if bs.isEmpty then st.prevU else false
        bad := false } := by
  induction bs generalizing st with
  | nil =>
    cases st with
    | mk acc digs prevU bad =>
      simp only [scanUnbounded, List.foldl_nil, evalPureDigits, List.length_nil, Nat.add_zero,
                 List.isEmpty_nil, ↓reduceIte]
      simp only at hbad
      subst hbad
      rfl
  | cons b rest ih =>
    rcases hall with ⟨⟨d, hd⟩, hrest⟩
    have hne : b ≠ BYTE_UNDER := decodeRadixDigit_not_under hd
    have hcons : scanUnbounded rad st (b :: rest) =
        scanUnbounded rad (scanUnboundedStep rad st b) rest := rfl
    rw [hcons]
    have hstep : scanUnboundedStep rad st b =
        { acc := st.acc * rad + d, digs := st.digs + 1, prevU := false, bad := false } := by
      unfold scanUnboundedStep
      simp [hbad, hne, hd]
    rw [hstep]
    have hih := ih { acc := st.acc * rad + d, digs := st.digs + 1, prevU := false, bad := false }
      rfl hrest
    rw [hih]
    simp only [evalPureDigits, hd, List.length_cons, List.isEmpty_cons, Bool.false_eq_true,
               ↓reduceIte]
    cases rest with
    | nil => simp
    | cons b2 rest2 =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      congr 1
      omega

/-! ============================================================================
    PART 4: CANONICAL RADIX FORMATTER & UNBOUNDED EXACT ROUNDTRIP (`∀ n : Int`)
    ============================================================================ -/

/-- Recursive helper formatting a `Nat` in base `rad ≥ 2` (big-endian bytes). -/
def fmtPosRadixAux (rad : Nat) (hrad : rad ≥ 2) (n : Nat) : List Nat :=
  if h : n < rad then
    [encodeRadixDigit rad n]
  else
    have _hlt : n / rad < n := Nat.div_lt_self (by omega) (by omega)
    fmtPosRadixAux rad hrad (n / rad) ++ [encodeRadixDigit rad (n % rad)]
termination_by n

/-- Canonical base-`rad` formatter for `Nat` (`rad ∈ {2, 10, 16}`). -/
def fmtNatRadix (rad : Nat) (hrad : rad ≥ 2) (n : Nat) : List Nat :=
  fmtPosRadixAux rad hrad n

/-- Canonical base-10 formatter for `Nat`. -/
def fmt_nat (n : Nat) : List Nat := fmtNatRadix 10 (by omega) n

/-- Canonical base-10 formatter for ALL integers `n : Int` (`"0"`, `"42"`, `"-42"`, ...). -/
def fmt_int (n : Int) : List Nat :=
  match n with
  | Int.ofNat k => fmt_nat k
  | Int.negSucc k => BYTE_MINUS :: fmt_nat (k + 1)

/-- Canonical bare lowercase hexadecimal formatter for `Nat`. -/
def fmt_hex_bare (n : Nat) : List Nat := fmtNatRadix 16 (by omega) n

/-- Canonical `0x`-prefixed lowercase hexadecimal formatter for `Nat`. -/
def fmt_hex (n : Nat) : List Nat := BYTE_D0 :: BYTE_LX :: fmt_hex_bare n

/-- Canonical bare binary formatter for `Nat`. -/
def fmt_bin_bare (n : Nat) : List Nat := fmtNatRadix 2 (by omega) n

/-- Canonical `0b`-prefixed binary formatter for `Nat`. -/
def fmt_bin (n : Nat) : List Nat := BYTE_D0 :: BYTE_LB :: fmt_bin_bare n

theorem fmtPosRadixAux_nonempty (rad : Nat) (hrad : rad ≥ 2) (n : Nat) :
    fmtPosRadixAux rad hrad n ≠ [] := by
  unfold fmtPosRadixAux
  split
  · simp
  · simp

theorem allRadixDigits_append {rad : Nat} {xs ys : List Nat}
    (hx : AllRadixDigits rad xs) (hy : AllRadixDigits rad ys) :
    AllRadixDigits rad (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons b rest ih => exact ⟨hx.1, ih hx.2⟩

theorem fmtPosRadixAux_allDigits (rad : Nat) (hrad : isSupportedRadix rad = true) (n : Nat) :
    AllRadixDigits rad (fmtPosRadixAux rad (supportedRadix_ge_two hrad) n) := by
  unfold fmtPosRadixAux
  split
  · rename_i hlt
    exact ⟨⟨n, decodeRadixDigit_encode hrad hlt⟩, trivial⟩
  · rename_i hge
    have hrad2 : rad ≥ 2 := supportedRadix_ge_two hrad
    have _hdiv_lt : n / rad < n := Nat.div_lt_self (by omega) (by omega)
    have hmod_lt : n % rad < rad := Nat.mod_lt n (by omega)
    have h1 := fmtPosRadixAux_allDigits rad hrad (n / rad)
    have h2 : AllRadixDigits rad [encodeRadixDigit rad (n % rad)] :=
      ⟨⟨n % rad, decodeRadixDigit_encode hrad hmod_lt⟩, trivial⟩
    exact allRadixDigits_append h1 h2
termination_by n

theorem evalPureDigits_append (rad acc : Nat) (xs ys : List Nat)
    (hxs : AllRadixDigits rad xs) :
    evalPureDigits rad acc (xs ++ ys) =
      evalPureDigits rad (evalPureDigits rad acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b rest ih =>
    rcases hxs with ⟨⟨d, hd⟩, hrest⟩
    simp only [List.cons_append, evalPureDigits, hd]
    exact ih (acc * rad + d) hrest

theorem evalPureDigits_fmtPosRadixAux (rad : Nat) (hrad : isSupportedRadix rad = true) (n : Nat) :
    evalPureDigits rad 0 (fmtPosRadixAux rad (supportedRadix_ge_two hrad) n) = n := by
  unfold fmtPosRadixAux
  split
  · rename_i hlt
    simp [evalPureDigits, decodeRadixDigit_encode hrad hlt]
  · rename_i hge
    have hrad2 : rad ≥ 2 := supportedRadix_ge_two hrad
    have _hdiv_lt : n / rad < n := Nat.div_lt_self (by omega) (by omega)
    have hmod_lt : n % rad < rad := Nat.mod_lt n (by omega)
    have hall := fmtPosRadixAux_allDigits rad hrad (n / rad)
    rw [evalPureDigits_append rad 0 _ _ hall]
    rw [evalPureDigits_fmtPosRadixAux rad hrad (n / rad)]
    simp only [evalPureDigits, decodeRadixDigit_encode hrad hmod_lt]
    have hdm := Nat.div_add_mod n rad
    rw [Nat.mul_comm] at hdm
    omega
termination_by n

theorem fmtPosRadixAux_head_ne_sign (n : Nat) :
    match fmt_nat n with
    | [] => False
    | b :: _ => b ≠ BYTE_MINUS ∧ b ≠ BYTE_PLUS := by
  have hall := fmtPosRadixAux_allDigits 10 (by decide) n
  have hne := fmtPosRadixAux_nonempty 10 (by omega) n
  cases h : fmt_nat n with
  | nil =>
    unfold fmt_nat fmtNatRadix at h
    exact absurd h hne
  | cons b rest =>
    unfold fmt_nat fmtNatRadix at h
    rw [h] at hall
    rcases hall with ⟨⟨d, hd⟩, _⟩
    unfold decodeRadixDigit decodeDecDigit BYTE_D0 BYTE_D9 at hd
    simp only [↓reduceIte] at hd
    unfold BYTE_MINUS BYTE_PLUS
    split at hd
    · omega
    · simp at hd

/-- Exact unbounded signed base-10 integer parser `parse_int`.
    Matches `zed/lib/parse/num_radix_parsers.zed`:
    - `""` → `.err .emptyInput`
    - optional leading `'+'` or `'-'`
    - decimal digits with optional valid `'_'` separators
    - malformed / sign-only / invalid `_` → `.err .invalidNumber` -/
def parse_int (bs : List Nat) : ParseResult Int :=
  match bs with
  | [] => .err .emptyInput
  | b0 :: rest =>
    if b0 = BYTE_MINUS then
      match parseNatPayload 10 rest with
      | .ok v => .ok (-(v : Int))
      | .err e => .err e
    else if b0 = BYTE_PLUS then
      match parseNatPayload 10 rest with
      | .ok v => .ok (v : Int)
      | .err e => .err e
    else
      match parseNatPayload 10 (b0 :: rest) with
      | .ok v => .ok (v : Int)
      | .err e => .err e

/-- Exact unbounded radix-`rad` `Nat` parser with optional prefix (`0x`/`0X` for 16, `0b`/`0B` for 2). -/
def parseNatRadixUnbounded (rad : Nat) (bs : List Nat) : ParseResult Nat :=
  if !isSupportedRadix rad then .err .invalidRadix
  else match bs with
  | [] => .err .emptyInput
  | b0 :: b1 :: rest =>
    let hasHexPfx := rad = 16 ∧ b0 = BYTE_D0 ∧ (b1 = BYTE_LX ∨ b1 = BYTE_UX)
    let hasBinPfx := rad = 2 ∧ b0 = BYTE_D0 ∧ (b1 = BYTE_LB ∨ b1 = BYTE_UB)
    if hasHexPfx ∨ hasBinPfx then parseNatPayload rad rest
    else parseNatPayload rad (b0 :: b1 :: rest)
  | [b0] => parseNatPayload rad [b0]

theorem parseNatPayload_fmtNatRadix (rad : Nat) (hrad : isSupportedRadix rad = true) (n : Nat) :
    parseNatPayload rad (fmtNatRadix rad (supportedRadix_ge_two hrad) n) = .ok n := by
  unfold parseNatPayload fmtNatRadix
  have hne := fmtPosRadixAux_nonempty rad (supportedRadix_ge_two hrad) n
  have hall := fmtPosRadixAux_allDigits rad hrad n
  have heval := evalPureDigits_fmtPosRadixAux rad hrad n
  cases h : fmtPosRadixAux rad (supportedRadix_ge_two hrad) n with
  | nil => exact absurd h hne
  | cons b rest =>
    rw [h] at hall heval
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have hscan := scanUnbounded_pure_digits rad (b :: rest) initScanState rfl hall
    rw [hscan]
    unfold finalizeUnbounded initScanState
    simp [heval]

theorem parseNatPayload_fmt_nat (n : Nat) : parseNatPayload 10 (fmt_nat n) = .ok n :=
  parseNatPayload_fmtNatRadix 10 (by decide) n

/-- CORE ROUNDTRIP THEOREM: `parse_int (fmt_int n) = .ok n` for EVERY integer `n : Int`. -/
theorem parse_int_fmt_int_roundtrip (n : Int) :
    parse_int (fmt_int n) = .ok n := by
  cases n with
  | ofNat k =>
    unfold fmt_int
    dsimp only
    have hhead := fmtPosRadixAux_head_ne_sign k
    have hpay := parseNatPayload_fmt_nat k
    cases h : fmt_nat k with
    | nil =>
      rw [h] at hhead
      exact False.elim hhead
    | cons b rest =>
      rw [h] at hhead hpay
      rcases hhead with ⟨hnm, hnp⟩
      unfold parse_int
      simp only [hnm, ↓reduceIte, hnp, hpay]
      rfl
  | negSucc k =>
    unfold fmt_int parse_int
    simp only [↓reduceIte]
    rw [parseNatPayload_fmt_nat (k + 1)]
    rfl

/-- Corollary: `fmt_int` is injective on all integers. -/
theorem fmt_int_injective {n m : Int} (h : fmt_int n = fmt_int m) : n = m := by
  have h1 := parse_int_fmt_int_roundtrip n
  have h2 := parse_int_fmt_int_roundtrip m
  rw [h] at h1
  rw [h1] at h2
  injection h2

/-- Unbounded hex roundtrip (both `0x`-prefixed and bare). -/
theorem parseHexUnbounded_fmt_hex_roundtrip (n : Nat) :
    parseNatRadixUnbounded 16 (fmt_hex n) = .ok n ∧
    parseNatRadixUnbounded 16 (fmt_hex_bare n) = .ok n := by
  constructor
  · unfold parseNatRadixUnbounded fmt_hex
    simp only [isSupportedRadix, beq_self_eq_true, Bool.or_true, Bool.not_true,
               Bool.false_eq_true, ↓reduceIte, true_and, true_or]
    exact parseNatPayload_fmtNatRadix 16 (by decide) n
  · unfold parseNatRadixUnbounded fmt_hex_bare
    have hpay := parseNatPayload_fmtNatRadix 16 (by decide) n
    have hall := fmtPosRadixAux_allDigits 16 (by decide) n
    unfold fmtNatRadix at hpay ⊢
    simp only [isSupportedRadix, beq_self_eq_true, Bool.or_true, Bool.not_true,
               Bool.false_eq_true, ↓reduceIte]
    cases h : fmtPosRadixAux 16 (by omega) n with
    | nil => exact absurd h (fmtPosRadixAux_nonempty 16 (by omega) n)
    | cons b0 rest =>
      cases rest with
      | nil => rw [h] at hpay; exact hpay
      | cons b1 rest2 =>
        rw [h] at hall hpay
        have hnotx : b1 ≠ BYTE_LX ∧ b1 ≠ BYTE_UX := by
          rcases hall.2 with ⟨⟨d, hd⟩, _⟩
          unfold decodeRadixDigit decodeHexDigit at hd
          unfold BYTE_D0 BYTE_D9 BYTE_UA BYTE_UF BYTE_LA BYTE_LF at hd
          unfold BYTE_LX BYTE_UX
          simp only [show (16 : Nat) ≠ 10 by omega, ↓reduceIte] at hd
          split at hd
          · omega
          · split at hd
            · omega
            · split at hd <;> simp_all <;> omega
        simp only [hnotx.1, hnotx.2, or_self, and_false, ↓reduceIte,
                   show (16 : Nat) ≠ 2 by omega, false_and]
        exact hpay

/-- Unbounded binary roundtrip (both `0b`-prefixed and bare). -/
theorem parseBinUnbounded_fmt_bin_roundtrip (n : Nat) :
    parseNatRadixUnbounded 2 (fmt_bin n) = .ok n ∧
    parseNatRadixUnbounded 2 (fmt_bin_bare n) = .ok n := by
  constructor
  · unfold parseNatRadixUnbounded fmt_bin
    simp only [isSupportedRadix, beq_self_eq_true, Bool.true_or, Bool.not_true,
               Bool.false_eq_true, ↓reduceIte, true_and, true_or, or_true]
    exact parseNatPayload_fmtNatRadix 2 (by decide) n
  · unfold parseNatRadixUnbounded fmt_bin_bare
    have hpay := parseNatPayload_fmtNatRadix 2 (by decide) n
    have hall := fmtPosRadixAux_allDigits 2 (by decide) n
    unfold fmtNatRadix at hpay ⊢
    simp only [isSupportedRadix, beq_self_eq_true, Bool.true_or, Bool.not_true,
               Bool.false_eq_true, ↓reduceIte]
    cases h : fmtPosRadixAux 2 (by omega) n with
    | nil => exact absurd h (fmtPosRadixAux_nonempty 2 (by omega) n)
    | cons b0 rest =>
      cases rest with
      | nil => rw [h] at hpay; exact hpay
      | cons b1 rest2 =>
        rw [h] at hall hpay
        have hnotb : b1 ≠ BYTE_LB ∧ b1 ≠ BYTE_UB := by
          rcases hall.2 with ⟨⟨d, hd⟩, _⟩
          unfold decodeRadixDigit decodeBinDigit at hd
          unfold BYTE_D0 BYTE_D1 at hd
          unfold BYTE_LB BYTE_UB
          simp only [show (2 : Nat) ≠ 10 by omega, show (2 : Nat) ≠ 16 by omega, ↓reduceIte] at hd
          split at hd
          · omega
          · split at hd <;> simp_all <;> omega
        simp only [hnotb.1, hnotb.2, or_self, and_false, ↓reduceIte,
                   show (2 : Nat) ≠ 16 by omega, false_and]
        exact hpay

/-! ============================================================================
    PART 5: CHECKED 64-BIT SIGNED (`i64`) PARSER — OVERFLOW-SAFETY & ROUNDTRIP
    ============================================================================ -/

/-- Pre-multiplication quotient/remainder limits for signed `i64` in radix `rad`,
    matching `zed/lib/parse/num_radix_parsers.zed` (`parse_dec_range`) and
    `zed/lib/text/parse_num.zed` (`parse_rad`). -/
def i64QMax (rad : Nat) : Int := I64_MAX / (rad : Int)
def i64RMax (rad : Nat) : Int := I64_MAX % (rad : Int)

def i64QMin (rad : Nat) : Int :=
  if i64RMax rad + 1 = (rad : Int) then -(i64QMax rad) - 1 else -(i64QMax rad)

def i64RMin (rad : Nat) : Int :=
  if i64RMax rad + 1 = (rad : Int) then 0 else i64RMax rad + 1

/-- Exact division identity for `I64_MAX` in any radix `rad ≥ 2`. -/
theorem i64_max_div_mod (rad : Nat) (hrad : rad ≥ 2) :
    i64QMax rad * (rad : Int) + i64RMax rad = I64_MAX ∧
    0 ≤ i64RMax rad ∧ i64RMax rad < (rad : Int) := by
  unfold i64QMax i64RMax
  have hpos : (0 : Int) < (rad : Int) := by omega
  have hdm := Int.mul_ediv_add_emod I64_MAX (rad : Int)
  rw [Int.mul_comm] at hdm
  have hge := Int.emod_nonneg I64_MAX (by omega : (rad : Int) ≠ 0)
  have hlt := Int.emod_lt_of_pos I64_MAX hpos
  exact ⟨hdm, hge, hlt⟩

/-- Exact division identity for `I64_MIN` in any radix `rad ≥ 2`:
    `i64QMin rad * rad - i64RMin rad = I64_MIN` and `0 ≤ i64RMin rad < rad`. -/
theorem i64_min_div_mod (rad : Nat) (hrad : rad ≥ 2) :
    i64QMin rad * (rad : Int) - i64RMin rad = I64_MIN ∧
    0 ≤ i64RMin rad ∧ i64RMin rad < (rad : Int) := by
  have ⟨hdm, hge, hlt⟩ := i64_max_div_mod rad hrad
  unfold i64QMin i64RMin
  have hmin : I64_MIN = -I64_MAX - 1 := by decide
  split
  · rename_i heq
    have hmul : (-(i64QMax rad) - 1) * (rad : Int) =
        -(i64QMax rad * (rad : Int)) - (rad : Int) := by
      rw [Int.sub_mul, Int.neg_mul, Int.one_mul]
    omega
  · rename_i hne
    have hmul : (-(i64QMax rad)) * (rad : Int) = -(i64QMax rad * (rad : Int)) :=
      Int.neg_mul _ _
    omega

/-- Pre-multiplication positive `i64` overflow guard predicate. -/
def hitPosI64Ovf (rad : Nat) (acc : Int) (d : Nat) : Bool :=
  decide (acc > i64QMax rad ∨ (acc = i64QMax rad ∧ (d : Int) > i64RMax rad))

/-- Pre-multiplication negative `i64` overflow guard predicate. -/
def hitNegI64Ovf (rad : Nat) (acc : Int) (d : Nat) : Bool :=
  decide (acc < i64QMin rad ∨ (acc = i64QMin rad ∧ (d : Int) > i64RMin rad))

/-- Exact equivalence: positive `i64` pre-multiply guard fires iff `acc * rad + d > I64_MAX`. -/
theorem hitPosI64Ovf_iff (rad : Nat) (hrad : rad ≥ 2) (acc : Int) (d : Nat) (hd : d < rad) :
    hitPosI64Ovf rad acc d = true ↔ acc * (rad : Int) + (d : Int) > I64_MAX := by
  unfold hitPosI64Ovf
  simp only [decide_eq_true_eq]
  have ⟨hdm, hge, hlt⟩ := i64_max_div_mod rad hrad
  constructor
  · intro h
    rcases h with hgt | ⟨heq, hdgt⟩
    · have hstep : acc ≥ i64QMax rad + 1 := by omega
      have hmul : acc * (rad : Int) ≥ (i64QMax rad + 1) * (rad : Int) :=
        Int.mul_le_mul_of_nonneg_right hstep (by omega)
      rw [Int.add_mul, Int.one_mul] at hmul
      omega
    · subst heq
      omega
  · intro hovf
    by_cases hgt : acc > i64QMax rad
    · exact Or.inl hgt
    · by_cases heq : acc = i64QMax rad
      · right
        refine ⟨heq, ?_⟩
        subst heq
        omega
      · exfalso
        have hltq : acc ≤ i64QMax rad - 1 := by omega
        have hmul : acc * (rad : Int) ≤ (i64QMax rad - 1) * (rad : Int) :=
          Int.mul_le_mul_of_nonneg_right hltq (by omega)
        rw [Int.sub_mul, Int.one_mul] at hmul
        omega

/-- Exact equivalence: negative `i64` pre-multiply guard fires iff `acc * rad - d < I64_MIN`. -/
theorem hitNegI64Ovf_iff (rad : Nat) (hrad : rad ≥ 2) (acc : Int) (d : Nat) (hd : d < rad) :
    hitNegI64Ovf rad acc d = true ↔ acc * (rad : Int) - (d : Int) < I64_MIN := by
  unfold hitNegI64Ovf
  simp only [decide_eq_true_eq]
  have ⟨hdm, hge, hlt⟩ := i64_min_div_mod rad hrad
  constructor
  · intro h
    rcases h with hltq | ⟨heq, hdgt⟩
    · have hstep : acc ≤ i64QMin rad - 1 := by omega
      have hmul : acc * (rad : Int) ≤ (i64QMin rad - 1) * (rad : Int) :=
        Int.mul_le_mul_of_nonneg_right hstep (by omega)
      rw [Int.sub_mul, Int.one_mul] at hmul
      omega
    · subst heq
      omega
  · intro hovf
    by_cases hltq : acc < i64QMin rad
    · exact Or.inl hltq
    · by_cases heq : acc = i64QMin rad
      · right
        refine ⟨heq, ?_⟩
        subst heq
        omega
      · exfalso
        have hgtq : acc ≥ i64QMin rad + 1 := by omega
        have hmul : acc * (rad : Int) ≥ (i64QMin rad + 1) * (rad : Int) :=
          Int.mul_le_mul_of_nonneg_right hgtq (by omega)
        rw [Int.add_mul, Int.one_mul] at hmul
        omega

/-- State of the checked `i64` parser loop, mirroring `zed/lib/parse/num_radix_parsers.zed`. -/
structure I64ScanState where
  acc   : Int
  digs  : Nat
  prevU : Bool
  bad   : Bool
  ovf   : Bool
  deriving DecidableEq, Repr

def initI64State : I64ScanState :=
  { acc := 0, digs := 0, prevU := false, bad := false, ovf := false }

/-- Single step of the checked `i64` radix scanner. -/
def scanI64Step (rad : Nat) (neg : Bool) (st : I64ScanState) (b : Nat) : I64ScanState :=
  if st.bad then st
  else if b = BYTE_UNDER then
    if st.digs > 0 ∧ st.prevU = false then
      { st with prevU := true }
    else
      { st with bad := true, prevU := true }
  else
    match decodeRadixDigit rad b with
    | some d =>
      if st.ovf then
        { st with digs := st.digs + 1, prevU := false }
      else
        let hit := if neg then hitNegI64Ovf rad st.acc d else hitPosI64Ovf rad st.acc d
        if hit then
          { st with digs := st.digs + 1, prevU := false, ovf := true }
        else
          let nextAcc := if neg then st.acc * (rad : Int) - (d : Int) else st.acc * (rad : Int) + (d : Int)
          { st with acc := nextAcc, digs := st.digs + 1, prevU := false }
    | none =>
      { st with bad := true, prevU := false }

def scanI64 (rad : Nat) (neg : Bool) (st : I64ScanState) (bs : List Nat) : I64ScanState :=
  bs.foldl (scanI64Step rad neg) st

def finalizeI64 (st : I64ScanState) : ParseResult Int :=
  if st.bad ∨ st.digs = 0 ∨ st.prevU then .err .invalidNumber
  else if st.ovf then .err .overflow
  else .ok st.acc

/-- Checked `i64` radix payload parser (syntax-before-overflow precedence). -/
def parseI64Payload (rad : Nat) (neg : Bool) (bs : List Nat) : ParseResult Int :=
  if bs.isEmpty then .err .invalidNumber
  else finalizeI64 (scanI64 rad neg initI64State bs)

/-- Checked `i64` signed integer parser for radices 2, 10, 16. -/
def parse_i64_radix (rad : Nat) (bs : List Nat) : ParseResult Int :=
  if !isSupportedRadix rad then .err .invalidRadix
  else match bs with
  | [] => .err .emptyInput
  | b0 :: rest =>
    if b0 = BYTE_MINUS then parseI64Payload rad true rest
    else if b0 = BYTE_PLUS then parseI64Payload rad false rest
    else parseI64Payload rad false (b0 :: rest)

/-- Checked `i64` base-10 integer parser matching `zed/lib/parse/num_radix_parsers.zed::parse_int`. -/
def parse_i64 (bs : List Nat) : ParseResult Int := parse_i64_radix 10 bs

/-- Signed mathematical value of an unsigned magnitude `u` with sign flag `neg`. -/
def signedVal (neg : Bool) (u : Nat) : Int :=
  if neg then -(u : Int) else (u : Int)

/-- Coupling invariant relating the checked `i64` scanner to the exact unbounded `Nat` scanner. -/
def I64Coupled (neg : Bool) (st : I64ScanState) (ust : ScanState) : Prop :=
  st.digs = ust.digs ∧
  st.prevU = ust.prevU ∧
  st.bad = ust.bad ∧
  (if neg then I64_MIN ≤ st.acc ∧ st.acc ≤ 0 else 0 ≤ st.acc ∧ st.acc ≤ I64_MAX) ∧
  (st.ovf = true ↔ (signedVal neg ust.acc < I64_MIN ∨ signedVal neg ust.acc > I64_MAX)) ∧
  (st.ovf = false → st.acc = signedVal neg ust.acc)

theorem initI64_coupled (neg : Bool) : I64Coupled neg initI64State initScanState := by
  unfold I64Coupled initI64State initScanState signedVal I64_MIN I64_MAX
  cases neg <;> simp

theorem scanI64Step_coupled (rad : Nat) (hrad : rad ≥ 2) (neg : Bool)
    (st : I64ScanState) (ust : ScanState) (b : Nat)
    (hc : I64Coupled neg st ust) :
    I64Coupled neg (scanI64Step rad neg st b) (scanUnboundedStep rad ust b) := by
  rcases hc with ⟨hdigs, hprev, hbad, hrange, hovf_iff, heq_ok⟩
  unfold scanI64Step scanUnboundedStep
  rw [hbad]
  by_cases hbf : ust.bad = true
  · simp only [hbf, ↓reduceIte]
    exact ⟨hdigs, hprev, hbad, hrange, hovf_iff, heq_ok⟩
  · have hbf0 : ust.bad = false := Bool.eq_false_iff.mpr hbf
    have hstbad0 : st.bad = false := by rw [hbad, hbf0]
    simp only [hbf0, Bool.false_eq_true, ↓reduceIte]
    by_cases hu : b = BYTE_UNDER
    · simp only [hu, ↓reduceIte, hdigs, hprev]
      by_cases hok : ust.digs > 0 ∧ ust.prevU = false
      · simp only [hok, and_self, ↓reduceIte]
        exact ⟨rfl, rfl, rfl, hrange, hovf_iff, heq_ok⟩
      · simp only [hok, ↓reduceIte]
        exact ⟨rfl, rfl, rfl, hrange, hovf_iff, heq_ok⟩
    · simp only [hu, ↓reduceIte]
      cases hd : decodeRadixDigit rad b with
      | none =>
        exact ⟨hdigs, rfl, rfl, hrange, hovf_iff, heq_ok⟩
      | some d =>
        have hdlt : d < rad := decodeRadixDigit_lt hd
        by_cases hovf : st.ovf = true
        · simp only [hovf, ↓reduceIte]
          have hout := hovf_iff.mp hovf
          unfold I64Coupled
          dsimp only
          refine ⟨by omega, rfl, rfl, hrange, ?_, by intro h; simp at h⟩
          constructor
          · intro _
            have hmul : ust.acc * rad ≥ ust.acc := Nat.le_mul_of_pos_right _ (by omega)
            cases neg with
            | true =>
              unfold signedVal I64_MIN I64_MAX at hout ⊢
              simp only [↓reduceIte] at hout ⊢
              omega
            | false =>
              unfold signedVal I64_MIN I64_MAX at hout ⊢
              simp only [Bool.false_eq_true, ↓reduceIte] at hout ⊢
              omega
          · intro _; rfl
        · have hovf0 : st.ovf = false := Bool.eq_false_iff.mpr hovf
          simp only [hovf0, Bool.false_eq_true, ↓reduceIte]
          have hacc_eq : st.acc = signedVal neg ust.acc := heq_ok hovf0
          cases neg with
          | true =>
            simp only [↓reduceIte]
            unfold signedVal at hacc_eq
            simp only [↓reduceIte] at hacc_eq
            have hstep_val : st.acc * (rad : Int) - (d : Int) = -((ust.acc * rad + d : Nat) : Int) := by
              rw [hacc_eq]; push_cast; rw [Int.neg_mul]; omega
            by_cases hhit : hitNegI64Ovf rad st.acc d = true
            · simp only [hhit, ↓reduceIte]
              have hltmin := (hitNegI64Ovf_iff rad hrad st.acc d hdlt).mp hhit
              unfold I64Coupled
              dsimp only
              refine ⟨by omega, rfl, rfl, hrange, ?_, by intro h; simp at h⟩
              constructor
              · intro _
                left
                unfold signedVal; simp only [↓reduceIte]
                omega
              · intro _; rfl
            · have hhit0 : hitNegI64Ovf rad st.acc d = false := Bool.eq_false_iff.mpr hhit
              simp only [hhit0, Bool.false_eq_true, ↓reduceIte]
              have hgemin : ¬(st.acc * (rad : Int) - (d : Int) < I64_MIN) := by
                intro hlt
                exact hhit ((hitNegI64Ovf_iff rad hrad st.acc d hdlt).mpr hlt)
              have hle0 : st.acc * (rad : Int) - (d : Int) ≤ 0 := by omega
              unfold I64Coupled
              dsimp only
              refine ⟨by omega, rfl, rfl, ⟨by omega, hle0⟩, ?_, ?_⟩
              · unfold signedVal I64_MAX; simp only [↓reduceIte, Bool.false_eq_true, false_iff, not_or]; omega
              · intro _; unfold signedVal; simp only [↓reduceIte]; exact hstep_val
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            unfold signedVal at hacc_eq
            simp only [Bool.false_eq_true, ↓reduceIte] at hacc_eq
            have hstep_val : st.acc * (rad : Int) + (d : Int) = ((ust.acc * rad + d : Nat) : Int) := by
              rw [hacc_eq]; push_cast; omega
            by_cases hhit : hitPosI64Ovf rad st.acc d = true
            · simp only [hhit, ↓reduceIte]
              have hgtmax := (hitPosI64Ovf_iff rad hrad st.acc d hdlt).mp hhit
              unfold I64Coupled
              dsimp only
              refine ⟨by omega, rfl, rfl, hrange, ?_, by intro h; simp at h⟩
              constructor
              · intro _
                right
                unfold signedVal; simp only [Bool.false_eq_true, ↓reduceIte]
                omega
              · intro _; rfl
            · have hhit0 : hitPosI64Ovf rad st.acc d = false := Bool.eq_false_iff.mpr hhit
              simp only [hhit0, Bool.false_eq_true, ↓reduceIte]
              have hlemax : ¬(st.acc * (rad : Int) + (d : Int) > I64_MAX) := by
                intro hgt
                exact hhit ((hitPosI64Ovf_iff rad hrad st.acc d hdlt).mpr hgt)
              have hge0 : 0 ≤ st.acc * (rad : Int) + (d : Int) := by omega
              unfold I64Coupled
              dsimp only
              refine ⟨by omega, rfl, rfl, ⟨hge0, by omega⟩, ?_, ?_⟩
              · unfold signedVal I64_MIN; simp only [Bool.false_eq_true, ↓reduceIte, false_iff, not_or]; omega
              · intro _; unfold signedVal; simp only [Bool.false_eq_true, ↓reduceIte]; exact hstep_val

theorem scanI64_coupled (rad : Nat) (hrad : rad ≥ 2) (neg : Bool) (bs : List Nat) :
    I64Coupled neg (scanI64 rad neg initI64State bs) (scanUnbounded rad initScanState bs) := by
  suffices h : ∀ (st : I64ScanState) (ust : ScanState),
      I64Coupled neg st ust →
      I64Coupled neg (scanI64 rad neg st bs) (scanUnbounded rad ust bs) by
    exact h initI64State initScanState (initI64_coupled neg)
  induction bs with
  | nil => intro st ust hc; exact hc
  | cons b rest ih =>
    intro st ust hc
    simp only [scanI64, scanUnbounded, List.foldl_cons]
    exact ih _ _ (scanI64Step_coupled rad hrad neg st ust b hc)

/-- Exact characterization of `parseI64Payload` relative to unbounded `parseNatPayload`. -/
theorem parseI64Payload_spec (rad : Nat) (hrad : rad ≥ 2) (neg : Bool) (bs : List Nat) :
    match parseNatPayload rad bs with
    | .err e => parseI64Payload rad neg bs = .err e
    | .ok u =>
      let m := signedVal neg u
      if I64_MIN ≤ m ∧ m ≤ I64_MAX then
        parseI64Payload rad neg bs = .ok m
      else
        parseI64Payload rad neg bs = .err .overflow := by
  unfold parseNatPayload parseI64Payload
  by_cases hemp : bs.isEmpty = true
  · simp [hemp]
  · have hemp0 : bs.isEmpty = false := Bool.eq_false_iff.mpr hemp
    simp only [hemp0, Bool.false_eq_true, ↓reduceIte]
    have hc := scanI64_coupled rad hrad neg bs
    rcases hc with ⟨hdigs, hprev, hbad, _, hovf_iff, heq_ok⟩
    unfold finalizeUnbounded finalizeI64
    rw [hbad, hdigs, hprev]
    by_cases hsyn : (scanUnbounded rad initScanState bs).bad = true ∨
                    (scanUnbounded rad initScanState bs).digs = 0 ∨
                    (scanUnbounded rad initScanState bs).prevU = true
    · simp only [eq_true hsyn, ↓reduceIte]
    · simp only [eq_false hsyn, ↓reduceIte]
      by_cases hrange : I64_MIN ≤ signedVal neg (scanUnbounded rad initScanState bs).acc ∧
                        signedVal neg (scanUnbounded rad initScanState bs).acc ≤ I64_MAX
      · simp only [eq_true hrange, ↓reduceIte]
        have hovf0 : (scanI64 rad neg initI64State bs).ovf = false := by
          cases ho : (scanI64 rad neg initI64State bs).ovf with
          | false => rfl
          | true =>
            have hout := hovf_iff.mp ho
            omega
        simp only [hovf0, Bool.false_eq_true, ↓reduceIte]
        rw [heq_ok hovf0]
      · simp only [eq_false hrange, ↓reduceIte]
        have hovf1 : (scanI64 rad neg initI64State bs).ovf = true := by
          apply hovf_iff.mpr
          omega
        simp [hovf1]

/-- NO SILENT OVERFLOW (`i64`, radices 2/10/16):
    Whenever `parse_i64_radix rad bs = .ok v`, `v` is strictly within `[I64_MIN, I64_MAX]`. -/
theorem parse_i64_radix_no_silent_overflow (rad : Nat) (bs : List Nat) (v : Int)
    (hok : parse_i64_radix rad bs = .ok v) :
    I64_MIN ≤ v ∧ v ≤ I64_MAX := by
  unfold parse_i64_radix at hok
  by_cases hrad : isSupportedRadix rad = true
  · simp only [hrad, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hrad2 : rad ≥ 2 := supportedRadix_ge_two hrad
    cases bs with
    | nil => simp at hok
    | cons b0 rest =>
      by_cases hm : b0 = BYTE_MINUS
      · simp only [hm, ↓reduceIte] at hok
        have hspec := parseI64Payload_spec rad hrad2 true rest
        cases hnp : parseNatPayload rad rest with
        | err e => rw [hnp] at hspec; rw [hspec] at hok; simp at hok
        | ok u =>
          rw [hnp] at hspec
          by_cases hr : I64_MIN ≤ signedVal true u ∧ signedVal true u ≤ I64_MAX
          · simp only [hr, and_self, ↓reduceIte] at hspec
            rw [hspec] at hok; injection hok with hv; subst hv; exact hr
          · simp only [hr, ↓reduceIte] at hspec
            rw [hspec] at hok; simp at hok
      · simp only [hm, ↓reduceIte] at hok
        by_cases hp : b0 = BYTE_PLUS
        · simp only [hp, ↓reduceIte] at hok
          have hspec := parseI64Payload_spec rad hrad2 false rest
          cases hnp : parseNatPayload rad rest with
          | err e => rw [hnp] at hspec; rw [hspec] at hok; simp at hok
          | ok u =>
            rw [hnp] at hspec
            by_cases hr : I64_MIN ≤ signedVal false u ∧ signedVal false u ≤ I64_MAX
            · simp only [hr, and_self, ↓reduceIte] at hspec
              rw [hspec] at hok; injection hok with hv; subst hv; exact hr
            · simp only [hr, ↓reduceIte] at hspec
              rw [hspec] at hok; simp at hok
        · simp only [hp, ↓reduceIte] at hok
          have hspec := parseI64Payload_spec rad hrad2 false (b0 :: rest)
          cases hnp : parseNatPayload rad (b0 :: rest) with
          | err e => rw [hnp] at hspec; rw [hspec] at hok; simp at hok
          | ok u =>
            rw [hnp] at hspec
            by_cases hr : I64_MIN ≤ signedVal false u ∧ signedVal false u ≤ I64_MAX
            · simp only [hr, and_self, ↓reduceIte] at hspec
              rw [hspec] at hok; injection hok with hv; subst hv; exact hr
            · simp only [hr, ↓reduceIte] at hspec
              rw [hspec] at hok; simp at hok
  · have hradf : isSupportedRadix rad = false := Bool.eq_false_iff.mpr hrad
    simp [hradf] at hok

/-- EXACT 64-BIT SIGNED ROUNDTRIP:
    For every `n : Int` in `[I64_MIN, I64_MAX]`, `parse_i64 (fmt_int n) = .ok n`. -/
theorem parse_i64_fmt_int_roundtrip (n : Int) (hmin : I64_MIN ≤ n) (hmax : n ≤ I64_MAX) :
    parse_i64 (fmt_int n) = .ok n := by
  unfold parse_i64 parse_i64_radix
  simp only [isSupportedRadix, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.not_true,
             Bool.false_eq_true, ↓reduceIte]
  cases n with
  | ofNat k =>
    unfold fmt_int
    dsimp only
    have hhead := fmtPosRadixAux_head_ne_sign k
    have hpay := parseNatPayload_fmt_nat k
    cases h : fmt_nat k with
    | nil => rw [h] at hhead; exact False.elim hhead
    | cons b rest =>
      rw [h] at hhead hpay
      rcases hhead with ⟨hnm, hnp⟩
      simp only [hnm, ↓reduceIte, hnp]
      have hspec := parseI64Payload_spec 10 (by omega) false (b :: rest)
      rw [hpay] at hspec
      dsimp only at hspec
      have hr : I64_MIN ≤ signedVal false k ∧ signedVal false k ≤ I64_MAX := by
        unfold signedVal; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hmin, hmax⟩
      simp only [hr, and_self, ↓reduceIte] at hspec
      exact hspec
  | negSucc k =>
    unfold fmt_int
    simp only [↓reduceIte]
    have hpay := parseNatPayload_fmt_nat (k + 1)
    have hspec := parseI64Payload_spec 10 (by omega) true (fmt_nat (k + 1))
    rw [hpay] at hspec
    dsimp only at hspec
    have hval : signedVal true (k + 1) = Int.negSucc k := by
      unfold signedVal; simp only [↓reduceIte]; rfl
    rw [hval] at hspec
    simp only [hmin, hmax, and_self, ↓reduceIte] at hspec
    exact hspec

/-- EXACT 64-BIT SIGNED OVERFLOW REJECTION:
    For every `n : Int` outside `[I64_MIN, I64_MAX]`, `parse_i64 (fmt_int n) = .err .overflow`. -/
theorem parse_i64_fmt_int_overflow (n : Int) (hout : n < I64_MIN ∨ n > I64_MAX) :
    parse_i64 (fmt_int n) = .err .overflow := by
  unfold parse_i64 parse_i64_radix
  simp only [isSupportedRadix, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.not_true,
             Bool.false_eq_true, ↓reduceIte]
  cases n with
  | ofNat k =>
    unfold fmt_int
    dsimp only
    have hhead := fmtPosRadixAux_head_ne_sign k
    have hpay := parseNatPayload_fmt_nat k
    cases h : fmt_nat k with
    | nil => rw [h] at hhead; exact False.elim hhead
    | cons b rest =>
      rw [h] at hhead hpay
      rcases hhead with ⟨hnm, hnp⟩
      simp only [hnm, ↓reduceIte, hnp]
      have hspec := parseI64Payload_spec 10 (by omega) false (b :: rest)
      rw [hpay] at hspec
      dsimp only at hspec
      have hr : ¬(I64_MIN ≤ signedVal false k ∧ signedVal false k ≤ I64_MAX) := by
        unfold signedVal; simp only [Bool.false_eq_true, ↓reduceIte]
        change (k : Int) < I64_MIN ∨ (k : Int) > I64_MAX at hout
        unfold I64_MIN I64_MAX at hout ⊢
        omega
      simp only [hr, ↓reduceIte] at hspec
      exact hspec
  | negSucc k =>
    unfold fmt_int
    simp only [↓reduceIte]
    have hpay := parseNatPayload_fmt_nat (k + 1)
    have hspec := parseI64Payload_spec 10 (by omega) true (fmt_nat (k + 1))
    rw [hpay] at hspec
    dsimp only at hspec
    have hval : signedVal true (k + 1) = Int.negSucc k := by
      unfold signedVal; simp only [↓reduceIte]; rfl
    rw [hval] at hspec
    have hr : ¬(I64_MIN ≤ Int.negSucc k ∧ Int.negSucc k ≤ I64_MAX) := by omega
    simp only [hr, ↓reduceIte] at hspec
    exact hspec

/-! ============================================================================
    PART 6: CHECKED 64-BIT UNSIGNED (`u64`) RADIX-10/16/2 PARSERS
    ============================================================================ -/

/-- Pre-multiplication quotient/remainder limits for `u64` in radix `rad`,
    matching `zed/lib/text/parse_num_u64.zed` (`#decQ`, `#decRem`, `#hexQ`, `#hexRem`). -/
def u64QMax (rad : Nat) : Nat := U64_MAX / rad
def u64RMax (rad : Nat) : Nat := U64_MAX % rad

theorem u64_limits_exact :
    u64QMax 10 = 1844674407370955161 ∧ u64RMax 10 = 5 ∧
    u64QMax 16 = 1152921504606846975 ∧ u64RMax 16 = 15 ∧
    u64QMax 2  = 9223372036854775807 ∧ u64RMax 2  = 1 := by
  decide

/-- Pre-multiplication unsigned `u64` overflow guard predicate. -/
def hitU64Ovf (rad : Nat) (acc : Nat) (d : Nat) : Bool :=
  decide (acc > u64QMax rad ∨ (acc = u64QMax rad ∧ d > u64RMax rad))

/-- Exact equivalence: `u64` pre-multiply guard fires iff `acc * rad + d > U64_MAX`. -/
theorem hitU64Ovf_iff (rad : Nat) (hrad : rad ≥ 2) (acc d : Nat) (hd : d < rad) :
    hitU64Ovf rad acc d = true ↔ acc * rad + d > U64_MAX := by
  unfold hitU64Ovf u64QMax u64RMax
  simp only [decide_eq_true_eq]
  have hdm := Nat.div_add_mod U64_MAX rad
  rw [Nat.mul_comm] at hdm
  have hmod : U64_MAX % rad < rad := Nat.mod_lt U64_MAX (by omega)
  constructor
  · intro h
    rcases h with hgt | ⟨heq, hdgt⟩
    · have hstep : acc ≥ U64_MAX / rad + 1 := by omega
      have hmul : acc * rad ≥ (U64_MAX / rad + 1) * rad := Nat.mul_le_mul_right rad hstep
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · subst heq
      omega
  · intro hovf
    by_cases hgt : acc > U64_MAX / rad
    · exact Or.inl hgt
    · by_cases heq : acc = U64_MAX / rad
      · right
        refine ⟨heq, ?_⟩
        subst heq
        omega
      · exfalso
        have hltq : acc + 1 ≤ U64_MAX / rad := by omega
        have hmul : (acc + 1) * rad ≤ (U64_MAX / rad) * rad := Nat.mul_le_mul_right rad hltq
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega

/-- State of the checked `u64` radix parser loop. -/
structure U64ScanState where
  acc   : Nat
  digs  : Nat
  prevU : Bool
  bad   : Bool
  ovf   : Bool
  deriving DecidableEq, Repr

def initU64State : U64ScanState :=
  { acc := 0, digs := 0, prevU := false, bad := false, ovf := false }

def scanU64Step (rad : Nat) (st : U64ScanState) (b : Nat) : U64ScanState :=
  if st.bad then st
  else if b = BYTE_UNDER then
    if st.digs > 0 ∧ st.prevU = false then
      { st with prevU := true }
    else
      { st with bad := true, prevU := true }
  else
    match decodeRadixDigit rad b with
    | some d =>
      if st.ovf then
        { st with digs := st.digs + 1, prevU := false }
      else if hitU64Ovf rad st.acc d then
        { st with digs := st.digs + 1, prevU := false, ovf := true }
      else
        { st with acc := st.acc * rad + d, digs := st.digs + 1, prevU := false }
    | none =>
      { st with bad := true, prevU := false }

def scanU64 (rad : Nat) (st : U64ScanState) (bs : List Nat) : U64ScanState :=
  bs.foldl (scanU64Step rad) st

def finalizeU64 (st : U64ScanState) : ParseResult Nat :=
  if st.bad ∨ st.digs = 0 ∨ st.prevU then .err .invalidNumber
  else if st.ovf then .err .overflow
  else .ok st.acc

def parseU64Payload (rad : Nat) (bs : List Nat) : ParseResult Nat :=
  if bs.isEmpty then .err .invalidNumber
  else finalizeU64 (scanU64 rad initU64State bs)

/-- Checked `u64` parser for radices 10, 16 (optional `0x`/`0X`), and 2 (optional `0b`/`0B`). -/
def parse_u64_radix (rad : Nat) (bs : List Nat) : ParseResult Nat :=
  if !isSupportedRadix rad then .err .invalidRadix
  else match bs with
  | [] => .err .emptyInput
  | b0 :: b1 :: rest =>
    let hasHexPfx := rad = 16 ∧ b0 = BYTE_D0 ∧ (b1 = BYTE_LX ∨ b1 = BYTE_UX)
    let hasBinPfx := rad = 2 ∧ b0 = BYTE_D0 ∧ (b1 = BYTE_LB ∨ b1 = BYTE_UB)
    if hasHexPfx ∨ hasBinPfx then parseU64Payload rad rest
    else parseU64Payload rad (b0 :: b1 :: rest)
  | [b0] => parseU64Payload rad [b0]

def parse_dec_u64 (bs : List Nat) : ParseResult Nat := parse_u64_radix 10 bs
def parse_hex_u64 (bs : List Nat) : ParseResult Nat := parse_u64_radix 16 bs
def parse_bin_u64 (bs : List Nat) : ParseResult Nat := parse_u64_radix 2 bs

/-- Coupling invariant relating the checked `u64` scanner to the exact unbounded `Nat` scanner. -/
def U64Coupled (st : U64ScanState) (ust : ScanState) : Prop :=
  st.digs = ust.digs ∧
  st.prevU = ust.prevU ∧
  st.bad = ust.bad ∧
  st.acc ≤ U64_MAX ∧
  (st.ovf = true ↔ ust.acc > U64_MAX) ∧
  (st.ovf = false → st.acc = ust.acc)

theorem initU64_coupled : U64Coupled initU64State initScanState := by
  unfold U64Coupled initU64State initScanState U64_MAX
  simp

theorem scanU64Step_coupled (rad : Nat) (hrad : rad ≥ 2)
    (st : U64ScanState) (ust : ScanState) (b : Nat)
    (hc : U64Coupled st ust) :
    U64Coupled (scanU64Step rad st b) (scanUnboundedStep rad ust b) := by
  rcases hc with ⟨hdigs, hprev, hbad, hrange, hovf_iff, heq_ok⟩
  unfold scanU64Step scanUnboundedStep
  rw [hbad]
  by_cases hbf : ust.bad = true
  · simp only [hbf, ↓reduceIte]
    exact ⟨hdigs, hprev, hbad, hrange, hovf_iff, heq_ok⟩
  · have hbf0 : ust.bad = false := Bool.eq_false_iff.mpr hbf
    have hstbad0 : st.bad = false := by rw [hbad, hbf0]
    simp only [hbf0, Bool.false_eq_true, ↓reduceIte]
    by_cases hu : b = BYTE_UNDER
    · simp only [hu, ↓reduceIte, hdigs, hprev]
      by_cases hok : ust.digs > 0 ∧ ust.prevU = false
      · simp only [hok, and_self, ↓reduceIte]
        exact ⟨rfl, rfl, rfl, hrange, hovf_iff, heq_ok⟩
      · simp only [hok, ↓reduceIte]
        exact ⟨rfl, rfl, rfl, hrange, hovf_iff, heq_ok⟩
    · simp only [hu, ↓reduceIte]
      cases hd : decodeRadixDigit rad b with
      | none =>
        exact ⟨hdigs, rfl, rfl, hrange, hovf_iff, heq_ok⟩
      | some d =>
        have hdlt : d < rad := decodeRadixDigit_lt hd
        by_cases hovf : st.ovf = true
        · simp only [hovf, ↓reduceIte]
          have hout := hovf_iff.mp hovf
          unfold U64Coupled
          dsimp only
          refine ⟨by omega, rfl, rfl, hrange, ?_, by intro h; simp at h⟩
          constructor
          · intro _
            have hmul : ust.acc * rad ≥ ust.acc := Nat.le_mul_of_pos_right _ (by omega)
            omega
          · intro _; rfl
        · have hovf0 : st.ovf = false := Bool.eq_false_iff.mpr hovf
          simp only [hovf0, Bool.false_eq_true, ↓reduceIte]
          have hacc_eq : st.acc = ust.acc := heq_ok hovf0
          by_cases hhit : hitU64Ovf rad st.acc d = true
          · simp only [hhit, ↓reduceIte]
            have hgt := (hitU64Ovf_iff rad hrad st.acc d hdlt).mp hhit
            rw [hacc_eq] at hgt
            unfold U64Coupled
            dsimp only
            refine ⟨by omega, rfl, rfl, hrange, ?_, by intro h; simp at h⟩
            constructor
            · intro _; exact hgt
            · intro _; rfl
          · have hhit0 : hitU64Ovf rad st.acc d = false := Bool.eq_false_iff.mpr hhit
            simp only [hhit0, Bool.false_eq_true, ↓reduceIte]
            have hle : ¬(st.acc * rad + d > U64_MAX) := by
              intro hgt
              exact hhit ((hitU64Ovf_iff rad hrad st.acc d hdlt).mpr hgt)
            unfold U64Coupled
            dsimp only
            refine ⟨by omega, rfl, rfl, by omega, ?_, ?_⟩
            · rw [hacc_eq] at hle; simp only [Bool.false_eq_true, false_iff]; omega
            · intro _; rw [hacc_eq]

theorem scanU64_coupled (rad : Nat) (hrad : rad ≥ 2) (bs : List Nat) :
    U64Coupled (scanU64 rad initU64State bs) (scanUnbounded rad initScanState bs) := by
  suffices h : ∀ (st : U64ScanState) (ust : ScanState),
      U64Coupled st ust →
      U64Coupled (scanU64 rad st bs) (scanUnbounded rad ust bs) by
    exact h initU64State initScanState initU64_coupled
  induction bs with
  | nil => intro st ust hc; exact hc
  | cons b rest ih =>
    intro st ust hc
    simp only [scanU64, scanUnbounded, List.foldl_cons]
    exact ih _ _ (scanU64Step_coupled rad hrad st ust b hc)

/-- Exact specification of `parseU64Payload` relative to unbounded `parseNatPayload`. -/
theorem parseU64Payload_spec (rad : Nat) (hrad : rad ≥ 2) (bs : List Nat) :
    match parseNatPayload rad bs with
    | .err e => parseU64Payload rad bs = .err e
    | .ok u =>
      if u ≤ U64_MAX then parseU64Payload rad bs = .ok u
      else parseU64Payload rad bs = .err .overflow := by
  unfold parseNatPayload parseU64Payload
  by_cases hemp : bs.isEmpty = true
  · simp [hemp]
  · have hemp0 : bs.isEmpty = false := Bool.eq_false_iff.mpr hemp
    simp only [hemp0, Bool.false_eq_true, ↓reduceIte]
    have hc := scanU64_coupled rad hrad bs
    rcases hc with ⟨hdigs, hprev, hbad, _, hovf_iff, heq_ok⟩
    unfold finalizeUnbounded finalizeU64
    rw [hbad, hdigs, hprev]
    by_cases hsyn : (scanUnbounded rad initScanState bs).bad = true ∨
                    (scanUnbounded rad initScanState bs).digs = 0 ∨
                    (scanUnbounded rad initScanState bs).prevU = true
    · simp only [eq_true hsyn, ↓reduceIte]
    · simp only [eq_false hsyn, ↓reduceIte]
      by_cases hle : (scanUnbounded rad initScanState bs).acc ≤ U64_MAX
      · simp only [eq_true hle, ↓reduceIte]
        have hovf0 : (scanU64 rad initU64State bs).ovf = false := by
          cases ho : (scanU64 rad initU64State bs).ovf with
          | false => rfl
          | true =>
            have hout := hovf_iff.mp ho
            omega
        simp only [hovf0, Bool.false_eq_true, ↓reduceIte]
        rw [heq_ok hovf0]
      · simp only [eq_false hle, ↓reduceIte]
        have hovf1 : (scanU64 rad initU64State bs).ovf = true := by
          apply hovf_iff.mpr
          omega
        simp [hovf1]

/-- Exact specification of `parse_u64_radix` relative to `parseNatRadixUnbounded`
    for all radices 2, 10, 16 and all input byte strings. -/
theorem parse_u64_radix_spec (rad : Nat) (bs : List Nat) :
    match parseNatRadixUnbounded rad bs with
    | .err e => parse_u64_radix rad bs = .err e
    | .ok u =>
      if u ≤ U64_MAX then parse_u64_radix rad bs = .ok u
      else parse_u64_radix rad bs = .err .overflow := by
  unfold parseNatRadixUnbounded parse_u64_radix
  by_cases hrad : isSupportedRadix rad = true
  · simp only [hrad, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hrad2 : rad ≥ 2 := supportedRadix_ge_two hrad
    cases bs with
    | nil => rfl
    | cons b0 rest =>
      cases rest with
      | nil => exact parseU64Payload_spec rad hrad2 [b0]
      | cons b1 rest2 =>
        dsimp only
        by_cases hpfx : (rad = 16 ∧ b0 = BYTE_D0 ∧ (b1 = BYTE_LX ∨ b1 = BYTE_UX)) ∨
                        (rad = 2 ∧ b0 = BYTE_D0 ∧ (b1 = BYTE_LB ∨ b1 = BYTE_UB))
        · simp only [hpfx, ↓reduceIte]
          exact parseU64Payload_spec rad hrad2 rest2
        · simp only [hpfx, ↓reduceIte]
          exact parseU64Payload_spec rad hrad2 (b0 :: b1 :: rest2)
  · have hradf : isSupportedRadix rad = false := Bool.eq_false_iff.mpr hrad
    simp [hradf]

/-- NO SILENT OVERFLOW (`u64`, radices 2/10/16):
    Every `.ok v` returned by `parse_u64_radix` satisfies `v ≤ U64_MAX` and equals
    the exact unbounded mathematical value. -/
theorem parse_u64_radix_no_silent_overflow (rad : Nat) (bs : List Nat) (v : Nat)
    (hok : parse_u64_radix rad bs = .ok v) :
    v ≤ U64_MAX ∧ parseNatRadixUnbounded rad bs = .ok v := by
  have hspec := parse_u64_radix_spec rad bs
  cases hu : parseNatRadixUnbounded rad bs with
  | err e => rw [hu] at hspec; rw [hspec] at hok; simp at hok
  | ok u =>
    rw [hu] at hspec
    by_cases hle : u ≤ U64_MAX
    · simp only [hle, ↓reduceIte] at hspec
      rw [hspec] at hok
      injection hok with hv
      subst hv
      exact ⟨hle, rfl⟩
    · simp only [hle, ↓reduceIte] at hspec
      rw [hspec] at hok
      simp at hok

/-- 64-BIT `u64` ROUNDTRIP SOUNDNESS across decimal (10), hex (16), and binary (2). -/
theorem parse_u64_roundtrips (n : Nat) (hle : n ≤ U64_MAX) :
    parse_dec_u64 (fmt_nat n) = .ok n ∧
    parse_hex_u64 (fmt_hex n) = .ok n ∧
    parse_hex_u64 (fmt_hex_bare n) = .ok n ∧
    parse_bin_u64 (fmt_bin n) = .ok n ∧
    parse_bin_u64 (fmt_bin_bare n) = .ok n := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hspec := parse_u64_radix_spec 10 (fmt_nat n)
    have hunb : parseNatRadixUnbounded 10 (fmt_nat n) = .ok n := by
      unfold parseNatRadixUnbounded
      have hpay := parseNatPayload_fmt_nat n
      simp only [isSupportedRadix, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.not_true,
                 Bool.false_eq_true, ↓reduceIte]
      cases h : fmt_nat n with
      | nil =>
        unfold fmt_nat fmtNatRadix at h
        exact absurd h (fmtPosRadixAux_nonempty 10 (by omega) n)
      | cons b0 rest =>
        cases rest with
        | nil => rw [h] at hpay; exact hpay
        | cons b1 rest2 =>
          rw [h] at hpay
          simp only [show (10 : Nat) ≠ 16 by omega, show (10 : Nat) ≠ 2 by omega,
                     false_and, or_self, ↓reduceIte]
          exact hpay
    rw [hunb] at hspec
    simpa [parse_dec_u64, hle] using hspec
  · have hspec := parse_u64_radix_spec 16 (fmt_hex n)
    rw [(parseHexUnbounded_fmt_hex_roundtrip n).1] at hspec
    simpa [parse_hex_u64, hle] using hspec
  · have hspec := parse_u64_radix_spec 16 (fmt_hex_bare n)
    rw [(parseHexUnbounded_fmt_hex_roundtrip n).2] at hspec
    simpa [parse_hex_u64, hle] using hspec
  · have hspec := parse_u64_radix_spec 2 (fmt_bin n)
    rw [(parseBinUnbounded_fmt_bin_roundtrip n).1] at hspec
    simpa [parse_bin_u64, hle] using hspec
  · have hspec := parse_u64_radix_spec 2 (fmt_bin_bare n)
    rw [(parseBinUnbounded_fmt_bin_roundtrip n).2] at hspec
    simpa [parse_bin_u64, hle] using hspec

/-- 64-BIT `u64` OVERFLOW REJECTION across decimal (10), hex (16), and binary (2). -/
theorem parse_u64_overflows (n : Nat) (hgt : n > U64_MAX) :
    parse_dec_u64 (fmt_nat n) = .err .overflow ∧
    parse_hex_u64 (fmt_hex n) = .err .overflow ∧
    parse_bin_u64 (fmt_bin n) = .err .overflow := by
  have hnotle : ¬(n ≤ U64_MAX) := by omega
  refine ⟨?_, ?_, ?_⟩
  · have hspec := parse_u64_radix_spec 10 (fmt_nat n)
    have hunb : parseNatRadixUnbounded 10 (fmt_nat n) = .ok n := by
      unfold parseNatRadixUnbounded
      have hpay := parseNatPayload_fmt_nat n
      simp only [isSupportedRadix, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.not_true,
                 Bool.false_eq_true, ↓reduceIte]
      cases h : fmt_nat n with
      | nil =>
        unfold fmt_nat fmtNatRadix at h
        exact absurd h (fmtPosRadixAux_nonempty 10 (by omega) n)
      | cons b0 rest =>
        cases rest with
        | nil => rw [h] at hpay; exact hpay
        | cons b1 rest2 =>
          rw [h] at hpay
          simp only [show (10 : Nat) ≠ 16 by omega, show (10 : Nat) ≠ 2 by omega,
                     false_and, or_self, ↓reduceIte]
          exact hpay
    rw [hunb] at hspec
    simpa [parse_dec_u64, hnotle] using hspec
  · have hspec := parse_u64_radix_spec 16 (fmt_hex n)
    rw [(parseHexUnbounded_fmt_hex_roundtrip n).1] at hspec
    simpa [parse_hex_u64, hnotle] using hspec
  · have hspec := parse_u64_radix_spec 2 (fmt_bin n)
    rw [(parseBinUnbounded_fmt_bin_roundtrip n).1] at hspec
    simpa [parse_bin_u64, hnotle] using hspec

/-! ============================================================================
    PART 7: FAIL-CLOSED EMPTY & MALFORMED STRING THEOREMS
    ============================================================================ -/

/-- Empty inputs ALWAYS return `.err .emptyInput` across all parsers. -/
theorem empty_input_fail_closed :
    parse_int [] = .err .emptyInput ∧
    parse_i64 [] = .err .emptyInput ∧
    parse_dec_u64 [] = .err .emptyInput ∧
    parse_hex_u64 [] = .err .emptyInput ∧
    parse_bin_u64 [] = .err .emptyInput := by
  decide

/-- Unsupported radices ALWAYS return `.err .invalidRadix`. -/
theorem invalid_radix_fail_closed (rad : Nat) (hbad : isSupportedRadix rad = false) (bs : List Nat) :
    parse_i64_radix rad bs = .err .invalidRadix ∧
    parse_u64_radix rad bs = .err .invalidRadix := by
  simp [parse_i64_radix, parse_u64_radix, hbad]

/-- Sign-only and prefix-only inputs ALWAYS return `.err .invalidNumber`. -/
theorem sign_and_prefix_only_fail_closed :
    parse_int [BYTE_MINUS] = .err .invalidNumber ∧
    parse_int [BYTE_PLUS] = .err .invalidNumber ∧
    parse_i64 [BYTE_MINUS] = .err .invalidNumber ∧
    parse_i64 [BYTE_PLUS] = .err .invalidNumber ∧
    parse_hex_u64 [BYTE_D0, BYTE_LX] = .err .invalidNumber ∧
    parse_hex_u64 [BYTE_D0, BYTE_UX] = .err .invalidNumber ∧
    parse_bin_u64 [BYTE_D0, BYTE_LB] = .err .invalidNumber ∧
    parse_bin_u64 [BYTE_D0, BYTE_UB] = .err .invalidNumber := by
  decide

/-- Universal malformed-byte rejection: if a payload contains ANY byte `b` that is neither
    `'_'` nor a valid digit in `rad`, then `parseNatPayload`, `parseI64Payload`, and
    `parseU64Payload` ALL return `.err .invalidNumber` (even if an earlier prefix overflowed!). -/
theorem scanUnbounded_contains_invalid_byte (rad : Nat) (xs ys : List Nat) (b : Nat)
    (hnotu : b ≠ BYTE_UNDER) (hnotd : decodeRadixDigit rad b = none) :
    (scanUnbounded rad initScanState (xs ++ b :: ys)).bad = true := by
  rw [scanUnbounded_append]
  simp only [scanUnbounded, List.foldl_cons]
  have hbad_b : (scanUnboundedStep rad (scanUnbounded rad initScanState xs) b).bad = true := by
    unfold scanUnboundedStep
    by_cases hb : (scanUnbounded rad initScanState xs).bad = true
    · simp [hb]
    · simp [hb, hnotu, hnotd]
  exact scanUnbounded_bad_sticky rad _ ys hbad_b

theorem payload_invalid_byte_fail_closed (rad : Nat) (hrad : rad ≥ 2) (neg : Bool)
    (xs ys : List Nat) (b : Nat)
    (hnotu : b ≠ BYTE_UNDER) (hnotd : decodeRadixDigit rad b = none) :
    parseNatPayload rad (xs ++ b :: ys) = .err .invalidNumber ∧
    parseI64Payload rad neg (xs ++ b :: ys) = .err .invalidNumber ∧
    parseU64Payload rad (xs ++ b :: ys) = .err .invalidNumber := by
  have hbad := scanUnbounded_contains_invalid_byte rad xs ys b hnotu hnotd
  have hne : (xs ++ b :: ys).isEmpty = false := by
    cases xs <;> simp
  have hnat : parseNatPayload rad (xs ++ b :: ys) = .err .invalidNumber := by
    unfold parseNatPayload finalizeUnbounded
    simp [hne, hbad]
  have hi64 := parseI64Payload_spec rad hrad neg (xs ++ b :: ys)
  rw [hnat] at hi64
  have hu64 := parseU64Payload_spec rad hrad (xs ++ b :: ys)
  rw [hnat] at hu64
  exact ⟨hnat, hi64, hu64⟩

/-- Leading underscore in any payload ALWAYS returns `.err .invalidNumber`. -/
theorem leading_underscore_fail_closed (rad : Nat) (hrad : rad ≥ 2) (neg : Bool) (rest : List Nat) :
    parseNatPayload rad (BYTE_UNDER :: rest) = .err .invalidNumber ∧
    parseI64Payload rad neg (BYTE_UNDER :: rest) = .err .invalidNumber ∧
    parseU64Payload rad (BYTE_UNDER :: rest) = .err .invalidNumber := by
  have hbad : (scanUnbounded rad initScanState (BYTE_UNDER :: rest)).bad = true := by
    simp only [scanUnbounded, List.foldl_cons]
    have hstep : (scanUnboundedStep rad initScanState BYTE_UNDER).bad = true := by
      unfold scanUnboundedStep initScanState; simp
    exact scanUnbounded_bad_sticky rad _ rest hstep
  have hnat : parseNatPayload rad (BYTE_UNDER :: rest) = .err .invalidNumber := by
    unfold parseNatPayload finalizeUnbounded
    simp [hbad]
  have hi64 := parseI64Payload_spec rad hrad neg (BYTE_UNDER :: rest)
  rw [hnat] at hi64
  have hu64 := parseU64Payload_spec rad hrad (BYTE_UNDER :: rest)
  rw [hnat] at hu64
  exact ⟨hnat, hi64, hu64⟩

/-- Trailing underscore in any payload ALWAYS returns `.err .invalidNumber`. -/
theorem trailing_underscore_fail_closed (rad : Nat) (hrad : rad ≥ 2) (neg : Bool) (xs : List Nat) :
    parseNatPayload rad (xs ++ [BYTE_UNDER]) = .err .invalidNumber ∧
    parseI64Payload rad neg (xs ++ [BYTE_UNDER]) = .err .invalidNumber ∧
    parseU64Payload rad (xs ++ [BYTE_UNDER]) = .err .invalidNumber := by
  have hne : (xs ++ [BYTE_UNDER]).isEmpty = false := by
    cases xs <;> simp
  have hbadOrPrev :
      (scanUnbounded rad initScanState (xs ++ [BYTE_UNDER])).bad = true ∨
      (scanUnbounded rad initScanState (xs ++ [BYTE_UNDER])).prevU = true := by
    rw [scanUnbounded_append]
    generalize scanUnbounded rad initScanState xs = st
    change (scanUnboundedStep rad st BYTE_UNDER).bad = true ∨
           (scanUnboundedStep rad st BYTE_UNDER).prevU = true
    unfold scanUnboundedStep
    by_cases hb : st.bad = true
    · left; simp [hb]
    · right
      simp only [hb, ↓reduceIte]
      by_cases hok : st.digs > 0 ∧ st.prevU = false
      · simp [hok]
      · simp [hok]
  have hnat : parseNatPayload rad (xs ++ [BYTE_UNDER]) = .err .invalidNumber := by
    unfold parseNatPayload finalizeUnbounded
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rcases hbadOrPrev with hb | hp
    · simp [hb]
    · simp [hp]
  have hi64 := parseI64Payload_spec rad hrad neg (xs ++ [BYTE_UNDER])
  rw [hnat] at hi64
  have hu64 := parseU64Payload_spec rad hrad (xs ++ [BYTE_UNDER])
  rw [hnat] at hu64
  exact ⟨hnat, hi64, hu64⟩

/-- Consecutive double underscores `"__"` in any payload ALWAYS return `.err .invalidNumber`. -/
theorem double_underscore_fail_closed (rad : Nat) (hrad : rad ≥ 2) (neg : Bool)
    (xs ys : List Nat) :
    parseNatPayload rad (xs ++ BYTE_UNDER :: BYTE_UNDER :: ys) = .err .invalidNumber ∧
    parseI64Payload rad neg (xs ++ BYTE_UNDER :: BYTE_UNDER :: ys) = .err .invalidNumber ∧
    parseU64Payload rad (xs ++ BYTE_UNDER :: BYTE_UNDER :: ys) = .err .invalidNumber := by
  have hne : (xs ++ BYTE_UNDER :: BYTE_UNDER :: ys).isEmpty = false := by
    cases xs <;> simp
  have hbad : (scanUnbounded rad initScanState (xs ++ BYTE_UNDER :: BYTE_UNDER :: ys)).bad = true := by
    rw [scanUnbounded_append]
    generalize scanUnbounded rad initScanState xs = st
    have hstep2 :
        (scanUnboundedStep rad (scanUnboundedStep rad st BYTE_UNDER) BYTE_UNDER).bad = true := by
      unfold scanUnboundedStep
      by_cases hb : st.bad = true
      · simp [hb]
      · simp only [hb, ↓reduceIte]
        by_cases hok : st.digs > 0 ∧ st.prevU = false
        · simp [hok]
        · simp [hok]
    change (scanUnbounded rad (scanUnboundedStep rad (scanUnboundedStep rad st BYTE_UNDER) BYTE_UNDER) ys).bad = true
    exact scanUnbounded_bad_sticky rad _ ys hstep2
  have hnat : parseNatPayload rad (xs ++ BYTE_UNDER :: BYTE_UNDER :: ys) = .err .invalidNumber := by
    unfold parseNatPayload finalizeUnbounded
    simp [hne, hbad]
  have hi64 := parseI64Payload_spec rad hrad neg (xs ++ BYTE_UNDER :: BYTE_UNDER :: ys)
  rw [hnat] at hi64
  have hu64 := parseU64Payload_spec rad hrad (xs ++ BYTE_UNDER :: BYTE_UNDER :: ys)
  rw [hnat] at hu64
  exact ⟨hnat, hi64, hu64⟩

/-! ============================================================================
    PART 8: CONCRETE BOUNDARY & SYNTAX-PRECEDENCE WITNESSES
    ============================================================================ -/

/-- Exact `i64` boundary witnesses (`I64_MAX`, `I64_MAX+1`, `I64_MIN`, `I64_MIN-1`)
    and `u64` hex/bin boundary witnesses (`U64_MAX`, `U64_MAX+1`). -/
theorem exact_64bit_boundary_witnesses :
    parse_i64 (fmt_int I64_MAX) = .ok I64_MAX ∧
    parse_i64 (fmt_int (I64_MAX + 1)) = .err .overflow ∧
    parse_i64 (fmt_int I64_MIN) = .ok I64_MIN ∧
    parse_i64 (fmt_int (I64_MIN - 1)) = .err .overflow ∧
    parse_dec_u64 (fmt_nat U64_MAX) = .ok U64_MAX ∧
    parse_dec_u64 (fmt_nat (U64_MAX + 1)) = .err .overflow ∧
    parse_hex_u64 (fmt_hex U64_MAX) = .ok U64_MAX ∧
    parse_hex_u64 (fmt_hex (U64_MAX + 1)) = .err .overflow ∧
    parse_bin_u64 (fmt_bin U64_MAX) = .ok U64_MAX ∧
    parse_bin_u64 (fmt_bin (U64_MAX + 1)) = .err .overflow := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact parse_i64_fmt_int_roundtrip I64_MAX (by decide) (by decide)
  · exact parse_i64_fmt_int_overflow (I64_MAX + 1) (Or.inr (by decide))
  · exact parse_i64_fmt_int_roundtrip I64_MIN (by decide) (by decide)
  · exact parse_i64_fmt_int_overflow (I64_MIN - 1) (Or.inl (by decide))
  · exact (parse_u64_roundtrips U64_MAX (Nat.le_refl _)).1
  · exact (parse_u64_overflows (U64_MAX + 1) (by omega)).1
  · exact (parse_u64_roundtrips U64_MAX (Nat.le_refl _)).2.1
  · exact (parse_u64_overflows (U64_MAX + 1) (by omega)).2.1
  · exact (parse_u64_roundtrips U64_MAX (Nat.le_refl _)).2.2.2.1
  · exact (parse_u64_overflows (U64_MAX + 1) (by omega)).2.2

/-- Syntax-before-overflow precedence witness: an overflowing prefix followed by `'z'` (122)
    returns `.err .invalidNumber`, never `.err .overflow`. -/
theorem syntax_before_overflow_witness :
    parse_i64 (fmt_nat (U64_MAX + 1) ++ [122]) = .err .invalidNumber ∧
    parse_dec_u64 (fmt_nat (U64_MAX + 1) ++ [122]) = .err .invalidNumber := by
  have h122_u : (122 : Nat) ≠ BYTE_UNDER := by decide
  have h122_d : decodeRadixDigit 10 122 = none := by decide
  have hpay := payload_invalid_byte_fail_closed 10 (by omega) false (fmt_nat (U64_MAX + 1)) [] 122
    h122_u h122_d
  have hhead := fmtPosRadixAux_head_ne_sign (U64_MAX + 1)
  constructor
  · unfold parse_i64 parse_i64_radix
    simp only [isSupportedRadix, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.not_true,
               Bool.false_eq_true, ↓reduceIte]
    cases h : fmt_nat (U64_MAX + 1) with
    | nil => rw [h] at hhead; exact False.elim hhead
    | cons b rest =>
      rw [h] at hhead hpay
      simp only [List.cons_append, hhead.1, ↓reduceIte, hhead.2]
      exact hpay.2.1
  · unfold parse_dec_u64 parse_u64_radix
    simp only [isSupportedRadix, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.not_true,
               Bool.false_eq_true, ↓reduceIte]
    cases h : fmt_nat (U64_MAX + 1) with
    | nil => rw [h] at hhead; exact False.elim hhead
    | cons b rest =>
      rw [h] at hpay
      cases rest with
      | nil =>
        simp only [List.cons_append, List.nil_append,
                   show (10 : Nat) ≠ 16 by omega, show (10 : Nat) ≠ 2 by omega,
                   false_and, or_self, ↓reduceIte]
        exact hpay.2.2
      | cons b1 rest2 =>
        simp only [List.cons_append,
                   show (10 : Nat) ≠ 16 by omega, show (10 : Nat) ≠ 2 by omega,
                   false_and, or_self, ↓reduceIte]
        exact hpay.2.2

/-! ============================================================================
    PART 9: MASTER ZERO-TRUST SOUNDNESS THEOREM
    ============================================================================ -/

/-- Master Soundness Theorem for Zed Stdlib Exact Integer / Hex / Bin Parser
    Overflow-Safety and Format Roundtrip Soundness (`w83_lean_14_num_parser_roundtrip`). -/
theorem stdlib_num_parser_exact_roundtrip_master_sound :
    -- (1) Exact unbounded integer roundtrip for ALL `n : Int`
    (∀ n : Int, parse_int (fmt_int n) = .ok n) ∧
    -- (2) Exact unbounded hex & bin roundtrips for ALL `n : Nat`
    (∀ n : Nat,
      parseNatRadixUnbounded 16 (fmt_hex n) = .ok n ∧
      parseNatRadixUnbounded 2 (fmt_bin n) = .ok n) ∧
    -- (3) Checked 64-bit `i64` roundtrip & overflow-safety (no silent overflow)
    (∀ n : Int, I64_MIN ≤ n → n ≤ I64_MAX → parse_i64 (fmt_int n) = .ok n) ∧
    (∀ rad bs v, parse_i64_radix rad bs = .ok v → I64_MIN ≤ v ∧ v ≤ I64_MAX) ∧
    -- (4) Checked 64-bit `u64` radix-10/16/2 roundtrips & no silent overflow
    (∀ n : Nat, n ≤ U64_MAX →
      parse_dec_u64 (fmt_nat n) = .ok n ∧
      parse_hex_u64 (fmt_hex n) = .ok n ∧
      parse_bin_u64 (fmt_bin n) = .ok n) ∧
    (∀ rad bs v, parse_u64_radix rad bs = .ok v →
      v ≤ U64_MAX ∧ parseNatRadixUnbounded rad bs = .ok v) ∧
    -- (5) Empty, sign/prefix-only, invalid-radix, and malformed strings fail closed
    (parse_int [] = .err .emptyInput ∧
     parse_i64 [] = .err .emptyInput ∧
     parse_dec_u64 [] = .err .emptyInput ∧
     parse_hex_u64 [] = .err .emptyInput ∧
     parse_bin_u64 [] = .err .emptyInput) ∧
    (∀ rad, isSupportedRadix rad = false → ∀ bs,
      parse_i64_radix rad bs = .err .invalidRadix ∧
      parse_u64_radix rad bs = .err .invalidRadix) ∧
    (∀ rad, rad ≥ 2 → ∀ neg xs ys b,
      b ≠ BYTE_UNDER → decodeRadixDigit rad b = none →
      parseNatPayload rad (xs ++ b :: ys) = .err .invalidNumber ∧
      parseI64Payload rad neg (xs ++ b :: ys) = .err .invalidNumber ∧
      parseU64Payload rad (xs ++ b :: ys) = .err .invalidNumber) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact parse_int_fmt_int_roundtrip
  · intro n
    exact ⟨(parseHexUnbounded_fmt_hex_roundtrip n).1, (parseBinUnbounded_fmt_bin_roundtrip n).1⟩
  · exact parse_i64_fmt_int_roundtrip
  · exact parse_i64_radix_no_silent_overflow
  · intro n hle
    have h := parse_u64_roundtrips n hle
    exact ⟨h.1, h.2.1, h.2.2.2.1⟩
  · exact parse_u64_radix_no_silent_overflow
  · exact empty_input_fail_closed
  · exact invalid_radix_fail_closed
  · exact payload_invalid_byte_fail_closed

end ZedVerify.StdlibNumParserExactRoundtripSound

#print axioms ZedVerify.StdlibNumParserExactRoundtripSound.stdlib_num_parser_exact_roundtrip_master_sound
