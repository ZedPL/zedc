/-
  Wave 95 — Zero-Trust Lean 4.36 Formal Proof (`w95_lean_12_parse_pos_int`):
  Stdlib `parse_pos_int` ASCII Decimal Bijection & Fail-Closed Rejection Soundness.

  Models & Formally Verifies (`zed/lib/text/parse_num.zed`,
  `zed/lib/text/tests/parse_num_tests.zed`):
  1. Typed fail-closed error atoms (`PosIntErr`: `#invalidNumber`, `#overflow`,
     `#nonPositive`) and `PosIntResult α` matching `zed/lib/text/parse_num.zed`.
  2. ASCII decimal digit codec (`decodeDecDigit`, `encodeDecDigit`, `isDecDigit`)
     with exact range invariants, injectivity, and two-sided roundtrip lemmas.
  3. Canonical positive ASCII decimal predicate (`IsCanonicalPosDec`,
     `IsCanonicalPosI64Dec`) and canonical MSB-first formatter (`fmtPosDec`),
     proving:
       - `∀ n ≥ 1, IsCanonicalPosDec (fmtPosDec n)`
       - `∀ n ≥ 1, evalDecDigits (fmtPosDec n) = n`
       - `∀ bs, IsCanonicalPosDec bs → fmtPosDec (evalDecDigits bs) = bs`
       - Exact two-sided bijection between unbounded `{ n : Nat // 1 ≤ n }` and
         canonical positive ASCII decimal digit strings.
  4. Exact state-machine model of Zed's `parse_rad` (base 10), `parse_int`,
     `parse_pos_int`, and `parse_pos_int_or` with pre-multiplication quotient/remainder
     overflow guards (`Q_MAX`, `R_MAX`, `Q_MIN`, `R_MIN`) and `_` separator rules,
     proving the Fundamental Equivalence Theorem between the iterative byte scanner
     and exact mathematical base-10 evaluation.
  5. Exact Bijection Theorems for `parse_pos_int`:
       - Forward roundtrip: `∀ n, 1 ≤ n → n ≤ I64_MAX → parse_pos_int (fmtPosDec n) = .ok n`
       - Backward roundtrip: `∀ bs, IsCanonicalPosDec bs → parse_pos_int bs = .ok n → fmtPosDec n = bs`
       - Full two-sided bijection (`PosI64 ↔ CanonPosI64Str`) via `fmtPosDec` and `parse_pos_int`.
       - Canonical normalization idempotence for arbitrary valid inputs (including `+`,
         leading zeros, and `_` digit separators).
  6. Universal Fail-Closed Rejection Theorems:
       - Zero rejection (`"0"`, `"+0"`, `"-0"`, and all-zero digit sequences → `.err .nonPositive`).
       - Negative rejection (every leading `'-'` string is rejected; never `.ok`).
       - Overflow rejection (exact `I64_MAX` vs `I64_MAX + 1` boundary; zero silent wraparound).
       - Non-digit & malformed syntax rejection (empty, sign-only, double-sign, whitespace,
         letters, punctuation, non-ASCII bytes, leading/trailing/consecutive underscores),
         including syntax-before-overflow precedence.
       - `parse_pos_int_or` exact fallback soundness.

  Standalone zero-trust Lean 4.36 proof: zero imports, zero `sorry`, zero `admit`,
  zero `axiom`, zero `unsafe`, zero `implemented_by`, zero `partial`, zero `native_decide`.
-/

namespace ZedVerify.StdParsePosIntBijectionSound

/-! ============================================================================
    PART 1: TYPED FAILURE ATOMS, ASCII CONSTANTS, AND 64-BIT BOUNDS
    ============================================================================ -/

/-- Typed fail-closed error atoms matching `zed/lib/text/parse_num.zed`:
    `int | #invalidNumber | #overflow | #nonPositive`. -/
inductive PosIntErr where
  | invalidNumber
  | overflow
  | nonPositive
  deriving DecidableEq, Repr

/-- Typed parser result separating accepted values from fail-closed error atoms. -/
inductive PosIntResult (α : Type) where
  | ok (val : α)
  | err (e : PosIntErr)
  deriving DecidableEq, Repr

/-- ASCII byte constants matching `C1`/`C2` in `zed/lib/text/parse_num.zed`. -/
def BYTE_PLUS  : Nat := 43  -- '+'
def BYTE_MINUS : Nat := 45  -- '-'
def BYTE_D0    : Nat := 48  -- '0'
def BYTE_D1    : Nat := 49  -- '1'
def BYTE_D9    : Nat := 57  -- '9'
def BYTE_UNDER : Nat := 95  -- '_'

/-- Signed 64-bit integer upper bound `2^63 - 1` (`L1[#i64Max]`). -/
def I64_MAX : Nat := 9223372036854775807

/-- Signed 64-bit integer bounds as `Int`. -/
def I64_MAX_INT : Int := 9223372036854775807
def I64_MIN_INT : Int := -9223372036854775808

/-- Pre-multiplication base-10 overflow guard thresholds from `parse_rad` in
    `zed/lib/text/parse_num.zed`:
      `q_max = 9223372036854775807 div 10 = 922337203685477580`
      `r_max = 9223372036854775807 mod 10 = 7`
      `q_min = -922337203685477580`
      `r_min = 8` -/
def Q_MAX : Int := 922337203685477580
def R_MAX : Nat := 7
def Q_MIN : Int := -922337203685477580
def R_MIN : Nat := 8

theorem i64_bounds_exact :
    I64_MAX = 2 ^ 63 - 1 ∧
    I64_MAX_INT = (I64_MAX : Int) ∧
    I64_MIN_INT = -((I64_MAX + 1 : Nat) : Int) ∧
    Q_MAX * 10 + (R_MAX : Int) = I64_MAX_INT ∧
    Q_MIN * 10 - (R_MIN : Int) = I64_MIN_INT := by
  decide

/-! ============================================================================
    PART 2: ASCII DECIMAL DIGIT CODEC & BASE-10 EVALUATION
    ============================================================================ -/

/-- Decidable check for ASCII decimal digits `'0'..'9'` (`48..=57`). -/
def isDecDigit (b : Nat) : Bool :=
  decide (BYTE_D0 ≤ b ∧ b ≤ BYTE_D9)

/-- Decode a single ASCII decimal digit `'0'..'9'` to `0..9`. -/
def decodeDecDigit (b : Nat) : Option Nat :=
  if BYTE_D0 ≤ b ∧ b ≤ BYTE_D9 then some (b - BYTE_D0) else none

/-- Encode a single base-10 digit `0..9` to its ASCII byte `'0'..'9'`. -/
def encodeDecDigit (d : Nat) : Nat :=
  BYTE_D0 + d

theorem isDecDigit_true_iff {b : Nat} :
    isDecDigit b = true ↔ BYTE_D0 ≤ b ∧ b ≤ BYTE_D9 := by
  simp [isDecDigit]

theorem isDecDigit_false_iff {b : Nat} :
    isDecDigit b = false ↔ ¬ (BYTE_D0 ≤ b ∧ b ≤ BYTE_D9) := by
  simp [isDecDigit]

theorem decodeDecDigit_encodeDecDigit {d : Nat} (hd : d < 10) :
    decodeDecDigit (encodeDecDigit d) = some d := by
  unfold decodeDecDigit encodeDecDigit
  have hcond : BYTE_D0 ≤ BYTE_D0 + d ∧ BYTE_D0 + d ≤ BYTE_D9 := by
    simp only [BYTE_D0, BYTE_D9]; omega
  simp only [hcond, and_self, ↓reduceIte]
  congr 1
  omega

theorem encodeDecDigit_decodeDecDigit {b d : Nat} (h : decodeDecDigit b = some d) :
    encodeDecDigit d = b ∧ d < 10 ∧ BYTE_D0 ≤ b ∧ b ≤ BYTE_D9 := by
  unfold decodeDecDigit at h
  by_cases hc : BYTE_D0 ≤ b ∧ b ≤ BYTE_D9
  · simp only [hc, and_self, ↓reduceIte] at h
    injection h with hd
    simp only [encodeDecDigit, BYTE_D0, BYTE_D9] at hc hd ⊢
    omega
  · simp only [hc, ↓reduceIte] at h
    cases h

theorem encodeDecDigit_inj {d1 d2 : Nat} (h : encodeDecDigit d1 = encodeDecDigit d2) :
    d1 = d2 := by
  simp only [encodeDecDigit, BYTE_D0] at h
  omega

theorem encodeDecDigit_bounds {d : Nat} (hd : d < 10) :
    BYTE_D0 ≤ encodeDecDigit d ∧ encodeDecDigit d ≤ BYTE_D9 := by
  simp only [encodeDecDigit, BYTE_D0, BYTE_D9]
  omega

theorem encodeDecDigit_pos_bounds {d : Nat} (hd1 : 1 ≤ d) (hd2 : d < 10) :
    BYTE_D1 ≤ encodeDecDigit d ∧ encodeDecDigit d ≤ BYTE_D9 := by
  simp only [encodeDecDigit, BYTE_D0, BYTE_D1, BYTE_D9]
  omega

theorem decodeDecDigit_none_iff {b : Nat} :
    decodeDecDigit b = none ↔ ¬ (BYTE_D0 ≤ b ∧ b ≤ BYTE_D9) := by
  unfold decodeDecDigit
  by_cases hc : BYTE_D0 ≤ b ∧ b ≤ BYTE_D9
  · simp [hc]
  · simp [hc]

theorem decodeDecDigit_special_bytes :
    decodeDecDigit BYTE_PLUS = none ∧
    decodeDecDigit BYTE_MINUS = none ∧
    decodeDecDigit BYTE_UNDER = none := by
  decide

/-- Left-to-right base-10 evaluation of ASCII decimal digits with an initial accumulator
    (list parameter first for clean structural recursion). -/
def evalDecDigitsAux : List Nat → Nat → Nat
  | [], acc => acc
  | b :: bs, acc => evalDecDigitsAux bs (acc * 10 + (b - BYTE_D0))

/-- Exact base-10 value of a list of ASCII decimal digit bytes. -/
def evalDecDigits (bs : List Nat) : Nat :=
  evalDecDigitsAux bs 0

theorem evalDecDigitsAux_append (xs ys : List Nat) (acc : Nat) :
    evalDecDigitsAux (xs ++ ys) acc = evalDecDigitsAux ys (evalDecDigitsAux xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, evalDecDigitsAux]
    exact ih (acc * 10 + (b - BYTE_D0))

theorem evalDecDigits_snoc (xs : List Nat) (b : Nat) :
    evalDecDigits (xs ++ [b]) = evalDecDigits xs * 10 + (b - BYTE_D0) := by
  simp only [evalDecDigits, evalDecDigitsAux_append, evalDecDigitsAux]

theorem evalDecDigitsAux_ge_mul (xs : List Nat) (acc : Nat) :
    evalDecDigitsAux xs acc ≥ acc * 10 ^ xs.length := by
  induction xs generalizing acc with
  | nil => simp [evalDecDigitsAux]
  | cons b bs ih =>
    simp only [evalDecDigitsAux, List.length_cons, Nat.pow_succ]
    have h1 := ih (acc * 10 + (b - BYTE_D0))
    have h2 : (acc * 10 + (b - BYTE_D0)) * 10 ^ bs.length ≥ acc * 10 * 10 ^ bs.length :=
      Nat.mul_le_mul_right (10 ^ bs.length) (Nat.le_add_right _ _)
    have h3 : acc * (10 ^ bs.length * 10) = acc * 10 * 10 ^ bs.length := by
      rw [Nat.mul_comm (10 ^ bs.length) 10, Nat.mul_assoc]
    omega

theorem evalDecDigitsAux_pos {acc : Nat} (h : 1 ≤ acc) (xs : List Nat) :
    1 ≤ evalDecDigitsAux xs acc := by
  have hge := evalDecDigitsAux_ge_mul xs acc
  have hpow : 1 ≤ 10 ^ xs.length := Nat.one_le_pow xs.length 10 (by omega)
  have hmul : 1 ≤ acc * 10 ^ xs.length := Nat.mul_pos h hpow
  omega

theorem evalDecDigitsAux_zero_of_all_d0 (xs : List Nat)
    (h : ∀ b ∈ xs, b = BYTE_D0) :
    evalDecDigitsAux xs 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [evalDecDigitsAux]
    have hb : b = BYTE_D0 := h b (List.mem_cons_self ..)
    subst hb
    have hsub : BYTE_D0 - BYTE_D0 = 0 := Nat.sub_self BYTE_D0
    rw [hsub]
    simp only [Nat.zero_mul, Nat.add_zero]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem evalDecDigits_zero_iff (xs : List Nat)
    (hdig : ∀ b ∈ xs, BYTE_D0 ≤ b ∧ b ≤ BYTE_D9) :
    evalDecDigits xs = 0 ↔ ∀ b ∈ xs, b = BYTE_D0 := by
  constructor
  · intro hz
    induction xs with
    | nil => intro b hb; cases hb
    | cons b bs ih =>
      simp only [evalDecDigits, evalDecDigitsAux, Nat.zero_mul, Nat.zero_add] at hz
      have hb := hdig b (List.mem_cons_self ..)
      have hb0 : b = BYTE_D0 := by
        cases Nat.eq_or_lt_of_le hb.1 with
        | inl heq => exact heq.symm
        | inr hlt =>
          have hpos : 1 ≤ b - BYTE_D0 := by omega
          have hgt := evalDecDigitsAux_pos hpos bs
          omega
      subst hb0
      have hsub : BYTE_D0 - BYTE_D0 = 0 := Nat.sub_self BYTE_D0
      rw [hsub] at hz
      intro x hx
      cases hx with
      | head => rfl
      | tail _ hmem =>
        exact ih (fun y hy => hdig y (List.mem_cons_of_mem _ hy)) hz x hmem
  · exact evalDecDigitsAux_zero_of_all_d0 xs

/-! ============================================================================
    PART 3: CANONICAL POSITIVE ASCII DECIMAL STRINGS & FORMATTER (`fmtPosDec`)
    ============================================================================ -/

/-- Canonical positive ASCII decimal representation:
    - non-empty (`b0 :: rest`),
    - leading digit `'1'..'9'` (no leading `'0'`, no sign, no underscore),
    - all remaining bytes `'0'..'9'`. -/
def IsCanonicalPosDec : List Nat → Prop
  | [] => False
  | b0 :: rest =>
      (BYTE_D1 ≤ b0 ∧ b0 ≤ BYTE_D9) ∧
      (∀ b ∈ rest, BYTE_D0 ≤ b ∧ b ≤ BYTE_D9)

/-- Computable Boolean checker for `IsCanonicalPosDec`. -/
def isCanonicalPosDec : List Nat → Bool
  | [] => false
  | b0 :: rest =>
      decide (BYTE_D1 ≤ b0 ∧ b0 ≤ BYTE_D9) && rest.all isDecDigit

theorem isCanonicalPosDec_iff (bs : List Nat) :
    isCanonicalPosDec bs = true ↔ IsCanonicalPosDec bs := by
  cases bs with
  | nil => simp [isCanonicalPosDec, IsCanonicalPosDec]
  | cons b0 rest =>
    simp only [isCanonicalPosDec, IsCanonicalPosDec, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, isDecDigit_true_iff]

/-- Bounded canonical positive 64-bit ASCII decimal representation (`1 ..= I64_MAX`). -/
def IsCanonicalPosI64Dec (bs : List Nat) : Prop :=
  IsCanonicalPosDec bs ∧ evalDecDigits bs ≤ I64_MAX

theorem isCanonicalPosDec_all_digits {bs : List Nat} (hc : IsCanonicalPosDec bs) :
    ∀ b ∈ bs, BYTE_D0 ≤ b ∧ b ≤ BYTE_D9 := by
  cases bs with
  | nil => cases hc
  | cons b0 rest =>
    rcases hc with ⟨hb0, hrest⟩
    intro b hb
    cases hb with
    | head =>
      simp only [BYTE_D0, BYTE_D1, BYTE_D9] at hb0 ⊢
      omega
    | tail _ hmem => exact hrest b hmem

theorem isCanonicalPosDec_eval_pos {bs : List Nat} (hc : IsCanonicalPosDec bs) :
    1 ≤ evalDecDigits bs := by
  cases bs with
  | nil => cases hc
  | cons b0 rest =>
    rcases hc with ⟨hb0, _⟩
    simp only [evalDecDigits, evalDecDigitsAux, Nat.zero_mul, Nat.zero_add]
    have hpos : 1 ≤ b0 - BYTE_D0 := by
      simp only [BYTE_D0, BYTE_D1] at hb0 ⊢
      omega
    exact evalDecDigitsAux_pos hpos rest

theorem isCanonicalPosDec_snoc_prefix {xs : List Nat} {last : Nat}
    (hne : xs ≠ []) (hc : IsCanonicalPosDec (xs ++ [last])) :
    IsCanonicalPosDec xs ∧ (BYTE_D0 ≤ last ∧ last ≤ BYTE_D9) := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons b0 rest =>
    simp only [List.cons_append, IsCanonicalPosDec] at hc ⊢
    rcases hc with ⟨hb0, hrest⟩
    refine ⟨⟨hb0, fun b hb => hrest b (List.mem_append_left [last] hb)⟩, ?_⟩
    exact hrest last (List.mem_append_right rest (List.mem_singleton_self last))

/-- Decomposition of any non-empty list into `prefix ++ [last]`. -/
theorem list_ne_nil_snoc {α : Type} : ∀ (xs : List α), xs ≠ [] → ∃ pre last, xs = pre ++ [last]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: rest, _ =>
    let ⟨pre, last, heq⟩ := list_ne_nil_snoc (y :: rest) (List.cons_ne_nil y rest)
    ⟨x :: pre, last, by rw [heq]; rfl⟩

/-- Canonical MSB-first ASCII decimal formatter for positive integers `n ≥ 1`
    (returns `[]` at `0` as the recursion base case). -/
def fmtPosDec (n : Nat) : List Nat :=
  if _h : n = 0 then []
  else fmtPosDec (n / 10) ++ [encodeDecDigit (n % 10)]
termination_by n

theorem fmtPosDec_zero : fmtPosDec 0 = [] := by
  rw [fmtPosDec]
  simp

theorem fmtPosDec_pos_unfold {n : Nat} (hn : 1 ≤ n) :
    fmtPosDec n = fmtPosDec (n / 10) ++ [encodeDecDigit (n % 10)] := by
  rw [fmtPosDec]
  have hne : n ≠ 0 := by omega
  simp [hne]

theorem fmtPosDec_single_digit {d : Nat} (hd1 : 1 ≤ d) (hd2 : d < 10) :
    fmtPosDec d = [encodeDecDigit d] := by
  rw [fmtPosDec_pos_unfold hd1]
  have hdiv : d / 10 = 0 := Nat.div_eq_of_lt hd2
  have hmod : d % 10 = d := Nat.mod_eq_of_lt hd2
  rw [hdiv, hmod, fmtPosDec_zero, List.nil_append]

theorem fmtPosDec_isCanonical (n : Nat) (hn : 1 ≤ n) :
    IsCanonicalPosDec (fmtPosDec n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : n < 10
    · rw [fmtPosDec_single_digit hn hlt]
      refine ⟨encodeDecDigit_pos_bounds hn hlt, ?_⟩
      intro b hb
      cases hb
    · rw [fmtPosDec_pos_unfold hn]
      have hdiv_pos : 1 ≤ n / 10 := by omega
      have hdiv_lt : n / 10 < n := Nat.div_lt_self (by omega) (by omega)
      have hrec : IsCanonicalPosDec (fmtPosDec (n / 10)) := ih (n / 10) hdiv_lt hdiv_pos
      have hlast : BYTE_D0 ≤ encodeDecDigit (n % 10) ∧ encodeDecDigit (n % 10) ≤ BYTE_D9 :=
        encodeDecDigit_bounds (Nat.mod_lt n (by omega))
      cases hfmt : fmtPosDec (n / 10) with
      | nil =>
        rw [hfmt] at hrec
        cases hrec
      | cons b0 rest =>
        rw [hfmt] at hrec
        rcases hrec with ⟨hb0, hrest⟩
        simp only [List.cons_append, IsCanonicalPosDec]
        refine ⟨hb0, ?_⟩
        intro b hb
        rcases List.mem_append.mp hb with h1 | h2
        · exact hrest b h1
        · rw [List.mem_singleton.mp h2]
          exact hlast

theorem fmtPosDec_nonempty {n : Nat} (hn : 1 ≤ n) : fmtPosDec n ≠ [] := by
  have hc := fmtPosDec_isCanonical n hn
  intro hemp
  rw [hemp] at hc
  cases hc

theorem evalDecDigits_fmtPosDec (n : Nat) :
    evalDecDigits (fmtPosDec n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hz : n = 0
    · subst hz
      simp [fmtPosDec_zero, evalDecDigits, evalDecDigitsAux]
    · have hn : 1 ≤ n := by omega
      rw [fmtPosDec_pos_unfold hn, evalDecDigits_snoc]
      have hdiv_lt : n / 10 < n := Nat.div_lt_self (by omega) (by omega)
      rw [ih (n / 10) hdiv_lt]
      have hsub : encodeDecDigit (n % 10) - BYTE_D0 = n % 10 := by
        simp only [encodeDecDigit, BYTE_D0]
        omega
      rw [hsub]
      omega

theorem fmtPosDec_evalDecDigits (bs : List Nat) (hc : IsCanonicalPosDec bs) :
    fmtPosDec (evalDecDigits bs) = bs := by
  induction hlen : bs.length using Nat.strongRecOn generalizing bs with
  | ind k ih =>
    have hne_bs : bs ≠ [] := by
      intro hemp; rw [hemp] at hc; cases hc
    rcases list_ne_nil_snoc bs hne_bs with ⟨prefixBytes, lastByte, hbs⟩
    subst hbs
    cases prefixBytes with
    | nil =>
      simp only [List.nil_append] at hc ⊢
      rcases hc with ⟨hb0, _⟩
      simp only [evalDecDigits, evalDecDigitsAux, Nat.zero_mul, Nat.zero_add]
      have hd1 : 1 ≤ lastByte - BYTE_D0 := by
        simp only [BYTE_D0, BYTE_D1] at hb0 ⊢; omega
      have hd2 : lastByte - BYTE_D0 < 10 := by
        simp only [BYTE_D0, BYTE_D9] at hb0 ⊢; omega
      rw [fmtPosDec_single_digit hd1 hd2]
      have henc : encodeDecDigit (lastByte - BYTE_D0) = lastByte := by
        simp only [encodeDecDigit, BYTE_D0, BYTE_D1] at hb0 ⊢; omega
      rw [henc]
    | cons p0 ps =>
      have hne : (p0 :: ps) ≠ [] := List.cons_ne_nil p0 ps
      rcases isCanonicalPosDec_snoc_prefix hne hc with ⟨hpre_c, hlast_d⟩
      have hpre_pos : 1 ≤ evalDecDigits (p0 :: ps) := isCanonicalPosDec_eval_pos hpre_c
      have hd_lt : lastByte - BYTE_D0 < 10 := by
        simp only [BYTE_D0, BYTE_D9] at hlast_d ⊢; omega
      rw [evalDecDigits_snoc]
      have hval_pos : 1 ≤ evalDecDigits (p0 :: ps) * 10 + (lastByte - BYTE_D0) := by omega
      rw [fmtPosDec_pos_unfold hval_pos]
      have hdiv : (evalDecDigits (p0 :: ps) * 10 + (lastByte - BYTE_D0)) / 10 =
          evalDecDigits (p0 :: ps) := by omega
      have hmod : (evalDecDigits (p0 :: ps) * 10 + (lastByte - BYTE_D0)) % 10 =
          lastByte - BYTE_D0 := by omega
      rw [hdiv, hmod]
      have hlen_pre : (p0 :: ps).length < k := by
        rw [← hlen]
        simp
      rw [ih (p0 :: ps).length hlen_pre (p0 :: ps) hpre_c rfl]
      have henc : encodeDecDigit (lastByte - BYTE_D0) = lastByte := by
        simp only [encodeDecDigit, BYTE_D0] at hlast_d ⊢; omega
      rw [henc]

theorem fmtPosDec_injective {n1 n2 : Nat} (h : fmtPosDec n1 = fmtPosDec n2) : n1 = n2 := by
  have h1 := evalDecDigits_fmtPosDec n1
  have h2 := evalDecDigits_fmtPosDec n2
  rw [h] at h1
  omega

/-! ============================================================================
    PART 4: EXACT FORMALIZATION OF ZED'S `parse_rad`, `parse_int`, `parse_pos_int`
    ============================================================================ -/

/-- Loop state of `parse_rad` in `zed/lib/text/parse_num.zed` (lines 61-84). -/
structure RadState where
  acc    : Int
  digs   : Nat
  prev_u : Bool
  bad    : Bool
  ovf    : Bool
  deriving DecidableEq, Repr

/-- Single-byte transition matching lines 69-83 of `zed/lib/text/parse_num.zed`
    for `rad = 10` (`C4[#decR]`). -/
def parseRad10Step (neg : Bool) (st : RadState) (b : Nat) : RadState :=
  if st.bad then
    st
  else if b = BYTE_UNDER then
    let ok_step := decide (st.digs > 0) && !st.prev_u
    { acc    := st.acc
      digs   := st.digs
      prev_u := true
      bad    := !ok_step
      ovf    := st.ovf }
  else
    match decodeDecDigit b with
    | none =>
      { acc    := st.acc
        digs   := st.digs
        prev_u := false
        bad    := true
        ovf    := st.ovf }
    | some d =>
      if st.ovf then
        { acc    := st.acc
          digs   := st.digs + 1
          prev_u := false
          bad    := false
          ovf    := true }
      else
        let hit_ovf :=
          if neg then
            decide (st.acc < Q_MIN ∨ (st.acc = Q_MIN ∧ d > R_MIN))
          else
            decide (st.acc > Q_MAX ∨ (st.acc = Q_MAX ∧ d > R_MAX))
        let acc' :=
          if hit_ovf then st.acc
          else if neg then st.acc * 10 - (d : Int)
          else st.acc * 10 + (d : Int)
        { acc    := acc'
          digs   := st.digs + 1
          prev_u := false
          bad    := false
          ovf    := hit_ovf }

/-- Iterative byte loop matching `parse_rad` in `zed/lib/text/parse_num.zed`
    (list parameter before state for clean structural recursion). -/
def parseRad10Loop (neg : Bool) : List Nat → RadState → RadState
  | [], st => st
  | b :: bs, st => parseRad10Loop neg bs (parseRad10Step neg st b)

/-- Initial state of `parse_rad`. -/
def initRadState : RadState :=
  { acc := 0, digs := 0, prev_u := false, bad := false, ovf := false }

/-- Base-10 `parse_rad(s, lo, hi, 10, neg)` from `zed/lib/text/parse_num.zed`. -/
def parseRad10 (bs : List Nat) (neg : Bool) : PosIntResult Int :=
  match bs with
  | [] => .err .invalidNumber
  | _ =>
    let st := parseRad10Loop neg bs initRadState
    if st.bad || st.digs == 0 || st.prev_u then
      .err .invalidNumber
    else if st.ovf then
      .err .overflow
    else
      .ok st.acc

/-- Signed base-10 `parse_int(s)` from `zed/lib/text/parse_num.zed` (lines 89-129). -/
def parse_int (bs : List Nat) : PosIntResult Int :=
  match bs with
  | [] => .err .invalidNumber
  | b0 :: rest =>
    if b0 = BYTE_MINUS then parseRad10 rest true
    else if b0 = BYTE_PLUS then parseRad10 rest false
    else parseRad10 (b0 :: rest) false

/-- Strictly positive base-10 `parse_pos_int(s)` from `zed/lib/text/parse_num.zed` (lines 167-171):
    returns `.ok n` (`n : Nat`, `1 ≤ n ≤ I64_MAX`), or fail-closed `.err .invalidNumber`,
    `.err .overflow`, or `.err .nonPositive`. -/
def parse_pos_int (bs : List Nat) : PosIntResult Nat :=
  match parse_int bs with
  | .err e => .err e
  | .ok v => if v > 0 then .ok v.toNat else .err .nonPositive

/-- Fallback wrapper `parse_pos_int_or(s, default_val)` from `zed/lib/text/parse_num.zed` (lines 181-186). -/
def parse_pos_int_or (bs : List Nat) (defaultVal : Int) : Int :=
  match parse_pos_int bs with
  | .ok v => (v : Int)
  | .err _ => defaultVal

/-! ============================================================================
    PART 5: FUNDAMENTAL LOOP INVARIANT & MATHEMATICAL EQUIVALENCE
    ============================================================================ -/

/-- Pure syntax validator and digit extractor for base-10 bodies with optional `_` separators.
    Returns `some ds` (the exact non-empty list of ASCII decimal digit bytes) iff
    every byte is `'0'..'9'` or `'_'`, and `'_'` is never leading, trailing, or consecutive. -/
def extractDecDigitsAux : List Nat → Nat → Bool → Option (List Nat)
  | [], digs, prev_u =>
    if digs == 0 || prev_u then none else some []
  | b :: bs, digs, prev_u =>
    if b = BYTE_UNDER then
      if digs > 0 && !prev_u then extractDecDigitsAux bs digs true else none
    else
      match decodeDecDigit b with
      | none => none
      | some _ =>
        match extractDecDigitsAux bs (digs + 1) false with
        | none => none
        | some rest => some (b :: rest)

def extractDecDigits (bs : List Nat) : Option (List Nat) :=
  extractDecDigitsAux bs 0 false

theorem extractDecDigitsAux_all_digits {bs ds : List Nat} {digs : Nat} {prev_u : Bool}
    (h : extractDecDigitsAux bs digs prev_u = some ds) :
    ∀ b ∈ ds, BYTE_D0 ≤ b ∧ b ≤ BYTE_D9 := by
  induction bs generalizing digs prev_u ds with
  | nil =>
    simp only [extractDecDigitsAux] at h
    split at h
    · cases h
    · injection h with hds
      subst hds
      intro b hb; cases hb
  | cons b bs ih =>
    simp only [extractDecDigitsAux] at h
    split at h
    · split at h
      · exact ih h
      · cases h
    · cases hdec : decodeDecDigit b with
      | none => rw [hdec] at h; cases h
      | some d =>
        rw [hdec] at h
        cases hrec : extractDecDigitsAux bs (digs + 1) false with
        | none => rw [hrec] at h; cases h
        | some rest =>
          rw [hrec] at h
          injection h with hds
          subst hds
          intro x hx
          cases hx with
          | head => exact (encodeDecDigit_decodeDecDigit hdec).2.2
          | tail _ hmem => exact ih hrec x hmem

theorem extractDecDigits_nonempty {bs ds : List Nat} (h : extractDecDigits bs = some ds) :
    ds ≠ [] := by
  cases bs with
  | nil =>
    simp [extractDecDigits, extractDecDigitsAux] at h
  | cons b bs =>
    simp only [extractDecDigits, extractDecDigitsAux] at h
    split at h
    · simp at h
    · cases hdec : decodeDecDigit b with
      | none => rw [hdec] at h; cases h
      | some d =>
        rw [hdec] at h
        cases hrec : extractDecDigitsAux bs 1 false with
        | none => rw [hrec] at h; cases h
        | some rest =>
          rw [hrec] at h
          injection h with hds
          rw [← hds]
          exact List.cons_ne_nil b rest

theorem extractDecDigitsAux_of_pure_digits (bs : List Nat) (digs : Nat) (prev_u : Bool)
    (hne : bs ≠ [] ∨ (digs > 0 ∧ prev_u = false))
    (hdig : ∀ b ∈ bs, BYTE_D0 ≤ b ∧ b ≤ BYTE_D9) :
    extractDecDigitsAux bs digs prev_u = some bs := by
  induction bs generalizing digs prev_u with
  | nil =>
    rcases hne with h1 | ⟨hpos, hp⟩
    · exact absurd rfl h1
    · simp only [extractDecDigitsAux]
      have h0 : (digs == 0) = false := by
        simp [beq_eq_false_iff_ne]; omega
      simp [h0, hp]
  | cons b bs ih =>
    have hb := hdig b (List.mem_cons_self ..)
    have hne_u : b ≠ BYTE_UNDER := by
      simp only [BYTE_D0, BYTE_D9, BYTE_UNDER] at hb ⊢; omega
    have hdec : decodeDecDigit b = some (b - BYTE_D0) := by
      simp only [decodeDecDigit, hb, and_self, ↓reduceIte]
    simp only [extractDecDigitsAux, hne_u, ↓reduceIte, hdec]
    have hrec := ih (digs + 1) false (Or.inr ⟨by omega, rfl⟩)
      (fun x hx => hdig x (List.mem_cons_of_mem _ hx))
    rw [hrec]

theorem extractDecDigits_of_pure_digits {bs : List Nat} (hne : bs ≠ [])
    (hdig : ∀ b ∈ bs, BYTE_D0 ≤ b ∧ b ≤ BYTE_D9) :
    extractDecDigits bs = some bs :=
  extractDecDigitsAux_of_pure_digits bs 0 false (Or.inl hne) hdig

theorem parseRad10Loop_bad_sticky (neg : Bool) (bs : List Nat) (st : RadState)
    (hbad : st.bad = true) :
    (parseRad10Loop neg bs st).bad = true := by
  induction bs generalizing st with
  | nil => exact hbad
  | cons b bs ih =>
    simp only [parseRad10Loop, parseRad10Step, hbad, ↓reduceIte]
    exact ih st hbad

/-- Exact equivalence between the pre-multiply unsigned overflow guard and
    mathematical overflow `acc * 10 + d > I64_MAX`. -/
theorem pos_ovf_guard_iff {acc : Nat} {d : Nat} (hacc : acc ≤ I64_MAX) (hd : d < 10) :
    ((acc : Int) > Q_MAX ∨ ((acc : Int) = Q_MAX ∧ d > R_MAX)) ↔
    acc * 10 + d > I64_MAX := by
  simp only [Q_MAX, R_MAX, I64_MAX] at hacc ⊢
  omega

/-- Exact equivalence between the pre-multiply negative overflow guard and
    mathematical overflow `mag * 10 + d > I64_MAX + 1` (i.e. `< I64_MIN_INT`). -/
theorem neg_ovf_guard_iff {mag : Nat} {d : Nat} (hmag : mag ≤ I64_MAX + 1) (hd : d < 10) :
    ((-(mag : Int)) < Q_MIN ∨ ((-(mag : Int)) = Q_MIN ∧ d > R_MIN)) ↔
    mag * 10 + d > I64_MAX + 1 := by
  simp only [Q_MIN, R_MIN, I64_MAX] at hmag ⊢
  omega

/-- Invariant relating the scanner state `st` to the exact unsigned magnitude `mag`
    accumulated so far (for `neg = false`). -/
def PosLoopInv (st : RadState) (mag : Nat) : Prop :=
  st.bad = false ∧
  (if st.ovf then mag > I64_MAX else mag ≤ I64_MAX ∧ st.acc = (mag : Int))

/-- Invariant relating the scanner state `st` to the exact unsigned magnitude `mag`
    accumulated so far (for `neg = true`). -/
def NegLoopInv (st : RadState) (mag : Nat) : Prop :=
  st.bad = false ∧
  (if st.ovf then mag > I64_MAX + 1 else mag ≤ I64_MAX + 1 ∧ st.acc = -(mag : Int))

theorem parseRad10Step_pos_digit_inv {st : RadState} {mag b d : Nat}
    (hinv : PosLoopInv st mag) (hneu : b ≠ BYTE_UNDER) (hdec : decodeDecDigit b = some d) :
    let st' := parseRad10Step false st b
    st'.digs = st.digs + 1 ∧ st'.prev_u = false ∧
    PosLoopInv st' (mag * 10 + (b - BYTE_D0)) := by
  rcases hinv with ⟨hbad, hval⟩
  have hdig_props := encodeDecDigit_decodeDecDigit hdec
  have hd_eq : d = b - BYTE_D0 := by
    have he := hdig_props.1
    unfold encodeDecDigit at he
    omega
  have hd_lt : d < 10 := hdig_props.2.1
  dsimp only
  simp only [parseRad10Step, hbad, hneu, Bool.false_eq_true, ↓reduceIte, hdec]
  cases hovf : st.ovf with
  | true =>
    rw [hovf] at hval
    simp only [↓reduceIte] at hval ⊢
    refine ⟨trivial, trivial, rfl, ?_⟩
    simp only [↓reduceIte]
    omega
  | false =>
    rw [hovf] at hval
    simp only [Bool.false_eq_true, ↓reduceIte] at hval ⊢
    rcases hval with ⟨hmag_le, hacc_eq⟩
    refine ⟨trivial, trivial, rfl, ?_⟩
    have hguard := pos_ovf_guard_iff hmag_le hd_lt
    by_cases hhit : mag * 10 + d > I64_MAX
    · have hhit_i : (st.acc > Q_MAX ∨ (st.acc = Q_MAX ∧ d > R_MAX)) := by
        rw [hacc_eq]; exact hguard.mpr hhit
      simp only [hhit_i, decide_true, ↓reduceIte]
      omega
    · have hnot_i : ¬ (st.acc > Q_MAX ∨ (st.acc = Q_MAX ∧ d > R_MAX)) := by
        rw [hacc_eq]; intro h; exact hhit (hguard.mp h)
      simp only [hnot_i, decide_false, Bool.false_eq_true, ↓reduceIte]
      constructor
      · omega
      · rw [hacc_eq, ← hd_eq]
        omega

theorem parseRad10Step_neg_digit_inv {st : RadState} {mag b d : Nat}
    (hinv : NegLoopInv st mag) (hneu : b ≠ BYTE_UNDER) (hdec : decodeDecDigit b = some d) :
    let st' := parseRad10Step true st b
    st'.digs = st.digs + 1 ∧ st'.prev_u = false ∧
    NegLoopInv st' (mag * 10 + (b - BYTE_D0)) := by
  rcases hinv with ⟨hbad, hval⟩
  have hdig_props := encodeDecDigit_decodeDecDigit hdec
  have hd_eq : d = b - BYTE_D0 := by
    have he := hdig_props.1
    unfold encodeDecDigit at he
    omega
  have hd_lt : d < 10 := hdig_props.2.1
  dsimp only
  simp only [parseRad10Step, hbad, hneu, Bool.false_eq_true, ↓reduceIte, hdec]
  cases hovf : st.ovf with
  | true =>
    rw [hovf] at hval
    simp only [↓reduceIte] at hval ⊢
    refine ⟨trivial, trivial, rfl, ?_⟩
    simp only [↓reduceIte]
    omega
  | false =>
    rw [hovf] at hval
    simp only [Bool.false_eq_true, ↓reduceIte] at hval ⊢
    rcases hval with ⟨hmag_le, hacc_eq⟩
    refine ⟨trivial, trivial, rfl, ?_⟩
    have hguard := neg_ovf_guard_iff hmag_le hd_lt
    by_cases hhit : mag * 10 + d > I64_MAX + 1
    · have hhit_i : (st.acc < Q_MIN ∨ (st.acc = Q_MIN ∧ d > R_MIN)) := by
        rw [hacc_eq]; exact hguard.mpr hhit
      simp only [hhit_i, decide_true, ↓reduceIte]
      omega
    · have hnot_i : ¬ (st.acc < Q_MIN ∨ (st.acc = Q_MIN ∧ d > R_MIN)) := by
        rw [hacc_eq]; intro h; exact hhit (hguard.mp h)
      simp only [hnot_i, decide_false, Bool.false_eq_true, ↓reduceIte]
      constructor
      · omega
      · rw [hacc_eq, ← hd_eq]
        omega

theorem parseRad10Loop_pos_none (bs : List Nat) (st : RadState) (mag : Nat)
    (hinv : PosLoopInv st mag) (hnone : extractDecDigitsAux bs st.digs st.prev_u = none) :
    let fin := parseRad10Loop false bs st
    (fin.bad || fin.digs == 0 || fin.prev_u) = true := by
  induction bs generalizing st mag with
  | nil =>
    simp only [extractDecDigitsAux] at hnone
    by_cases hc : (st.digs == 0 || st.prev_u) = true
    · simp [parseRad10Loop, hinv.1, hc]
    · simp only [hc] at hnone
      cases hnone
  | cons b bs ih =>
    simp only [extractDecDigitsAux] at hnone
    simp only [parseRad10Loop]
    by_cases hu : b = BYTE_UNDER
    · simp only [hu, ↓reduceIte] at hnone
      by_cases hok : (decide (st.digs > 0) && !st.prev_u) = true
      · simp only [hok, ↓reduceIte] at hnone
        have hstep : parseRad10Step false st b =
            { acc := st.acc, digs := st.digs, prev_u := true, bad := false, ovf := st.ovf } := by
          simp [parseRad10Step, hinv.1, hu, hok]
        rw [hstep]
        exact ih _ mag ⟨rfl, hinv.2⟩ hnone
      · have hbad_step : (parseRad10Step false st b).bad = true := by
          simp [parseRad10Step, hinv.1, hu, hok]
        have hsticky := parseRad10Loop_bad_sticky false bs (parseRad10Step false st b) hbad_step
        simp [hsticky]
    · simp only [hu, ↓reduceIte] at hnone
      cases hdec : decodeDecDigit b with
      | none =>
        have hbad_step : (parseRad10Step false st b).bad = true := by
          simp [parseRad10Step, hinv.1, hu, hdec]
        have hsticky := parseRad10Loop_bad_sticky false bs (parseRad10Step false st b) hbad_step
        simp [hsticky]
      | some d =>
        rw [hdec] at hnone
        cases hrec : extractDecDigitsAux bs (st.digs + 1) false with
        | none =>
          have hstep := parseRad10Step_pos_digit_inv hinv hu hdec
          rcases hstep with ⟨hdigs', hpu', hinv'⟩
          apply ih (parseRad10Step false st b) (mag * 10 + (b - BYTE_D0)) hinv'
          rw [hdigs', hpu']
          exact hrec
        | some rest =>
          rw [hrec] at hnone
          cases hnone

theorem parseRad10Loop_pos_some (bs : List Nat) (st : RadState) (mag : Nat) (ds : List Nat)
    (hinv : PosLoopInv st mag) (hsome : extractDecDigitsAux bs st.digs st.prev_u = some ds) :
    let fin := parseRad10Loop false bs st
    fin.bad = false ∧ fin.digs > 0 ∧ fin.prev_u = false ∧
    PosLoopInv fin (evalDecDigitsAux ds mag) := by
  induction bs generalizing st mag ds with
  | nil =>
    simp only [extractDecDigitsAux] at hsome
    by_cases hc : (st.digs == 0 || st.prev_u) = true
    · simp only [hc] at hsome; cases hsome
    · simp only [hc] at hsome
      injection hsome with hds
      subst hds
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hc
      have hpu_f : st.prev_u = false := Bool.eq_false_iff.mpr hc.2
      exact ⟨hinv.1, Nat.pos_of_ne_zero hc.1, hpu_f, hinv⟩
  | cons b bs ih =>
    simp only [extractDecDigitsAux] at hsome
    simp only [parseRad10Loop]
    by_cases hu : b = BYTE_UNDER
    · simp only [hu, ↓reduceIte] at hsome
      by_cases hok : (decide (st.digs > 0) && !st.prev_u) = true
      · simp only [hok, ↓reduceIte] at hsome
        have hstep : parseRad10Step false st b =
            { acc := st.acc, digs := st.digs, prev_u := true, bad := false, ovf := st.ovf } := by
          simp [parseRad10Step, hinv.1, hu, hok]
        rw [hstep]
        exact ih _ mag ds ⟨rfl, hinv.2⟩ hsome
      · simp only [hok] at hsome; cases hsome
    · simp only [hu, ↓reduceIte] at hsome
      cases hdec : decodeDecDigit b with
      | none => rw [hdec] at hsome; cases hsome
      | some d =>
        rw [hdec] at hsome
        cases hrec : extractDecDigitsAux bs (st.digs + 1) false with
        | none => rw [hrec] at hsome; cases hsome
        | some rest =>
          rw [hrec] at hsome
          injection hsome with hds
          subst hds
          have hstep := parseRad10Step_pos_digit_inv hinv hu hdec
          rcases hstep with ⟨hdigs', hpu', hinv'⟩
          have hrec' : extractDecDigitsAux bs (parseRad10Step false st b).digs
              (parseRad10Step false st b).prev_u = some rest := by
            rw [hdigs', hpu']; exact hrec
          simpa [evalDecDigitsAux] using
            ih (parseRad10Step false st b) (mag * 10 + (b - BYTE_D0)) rest hinv' hrec'

theorem parseRad10Loop_neg_none (bs : List Nat) (st : RadState) (mag : Nat)
    (hinv : NegLoopInv st mag) (hnone : extractDecDigitsAux bs st.digs st.prev_u = none) :
    let fin := parseRad10Loop true bs st
    (fin.bad || fin.digs == 0 || fin.prev_u) = true := by
  induction bs generalizing st mag with
  | nil =>
    simp only [extractDecDigitsAux] at hnone
    by_cases hc : (st.digs == 0 || st.prev_u) = true
    · simp [parseRad10Loop, hinv.1, hc]
    · simp only [hc] at hnone
      cases hnone
  | cons b bs ih =>
    simp only [extractDecDigitsAux] at hnone
    simp only [parseRad10Loop]
    by_cases hu : b = BYTE_UNDER
    · simp only [hu, ↓reduceIte] at hnone
      by_cases hok : (decide (st.digs > 0) && !st.prev_u) = true
      · simp only [hok, ↓reduceIte] at hnone
        have hstep : parseRad10Step true st b =
            { acc := st.acc, digs := st.digs, prev_u := true, bad := false, ovf := st.ovf } := by
          simp [parseRad10Step, hinv.1, hu, hok]
        rw [hstep]
        exact ih _ mag ⟨rfl, hinv.2⟩ hnone
      · have hbad_step : (parseRad10Step true st b).bad = true := by
          simp [parseRad10Step, hinv.1, hu, hok]
        have hsticky := parseRad10Loop_bad_sticky true bs (parseRad10Step true st b) hbad_step
        simp [hsticky]
    · simp only [hu, ↓reduceIte] at hnone
      cases hdec : decodeDecDigit b with
      | none =>
        have hbad_step : (parseRad10Step true st b).bad = true := by
          simp [parseRad10Step, hinv.1, hu, hdec]
        have hsticky := parseRad10Loop_bad_sticky true bs (parseRad10Step true st b) hbad_step
        simp [hsticky]
      | some d =>
        rw [hdec] at hnone
        cases hrec : extractDecDigitsAux bs (st.digs + 1) false with
        | none =>
          have hstep := parseRad10Step_neg_digit_inv hinv hu hdec
          rcases hstep with ⟨hdigs', hpu', hinv'⟩
          apply ih (parseRad10Step true st b) (mag * 10 + (b - BYTE_D0)) hinv'
          rw [hdigs', hpu']
          exact hrec
        | some rest =>
          rw [hrec] at hnone
          cases hnone

theorem parseRad10Loop_neg_some (bs : List Nat) (st : RadState) (mag : Nat) (ds : List Nat)
    (hinv : NegLoopInv st mag) (hsome : extractDecDigitsAux bs st.digs st.prev_u = some ds) :
    let fin := parseRad10Loop true bs st
    fin.bad = false ∧ fin.digs > 0 ∧ fin.prev_u = false ∧
    NegLoopInv fin (evalDecDigitsAux ds mag) := by
  induction bs generalizing st mag ds with
  | nil =>
    simp only [extractDecDigitsAux] at hsome
    by_cases hc : (st.digs == 0 || st.prev_u) = true
    · simp only [hc] at hsome; cases hsome
    · simp only [hc] at hsome
      injection hsome with hds
      subst hds
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hc
      have hpu_f : st.prev_u = false := Bool.eq_false_iff.mpr hc.2
      exact ⟨hinv.1, Nat.pos_of_ne_zero hc.1, hpu_f, hinv⟩
  | cons b bs ih =>
    simp only [extractDecDigitsAux] at hsome
    simp only [parseRad10Loop]
    by_cases hu : b = BYTE_UNDER
    · simp only [hu, ↓reduceIte] at hsome
      by_cases hok : (decide (st.digs > 0) && !st.prev_u) = true
      · simp only [hok, ↓reduceIte] at hsome
        have hstep : parseRad10Step true st b =
            { acc := st.acc, digs := st.digs, prev_u := true, bad := false, ovf := st.ovf } := by
          simp [parseRad10Step, hinv.1, hu, hok]
        rw [hstep]
        exact ih _ mag ds ⟨rfl, hinv.2⟩ hsome
      · simp only [hok] at hsome; cases hsome
    · simp only [hu, ↓reduceIte] at hsome
      cases hdec : decodeDecDigit b with
      | none => rw [hdec] at hsome; cases hsome
      | some d =>
        rw [hdec] at hsome
        cases hrec : extractDecDigitsAux bs (st.digs + 1) false with
        | none => rw [hrec] at hsome; cases hsome
        | some rest =>
          rw [hrec] at hsome
          injection hsome with hds
          subst hds
          have hstep := parseRad10Step_neg_digit_inv hinv hu hdec
          rcases hstep with ⟨hdigs', hpu', hinv'⟩
          have hrec' : extractDecDigitsAux bs (parseRad10Step true st b).digs
              (parseRad10Step true st b).prev_u = some rest := by
            rw [hdigs', hpu']; exact hrec
          simpa [evalDecDigitsAux] using
            ih (parseRad10Step true st b) (mag * 10 + (b - BYTE_D0)) rest hinv' hrec'

/-- Fundamental Equivalence (unsigned, invalid syntax). -/
theorem parseRad10_pos_none {bs : List Nat} (hnone : extractDecDigits bs = none) :
    parseRad10 bs false = .err .invalidNumber := by
  cases bs with
  | nil => rfl
  | cons b rest =>
    have hinit : PosLoopInv initRadState 0 := ⟨rfl, by simp [initRadState, I64_MAX]⟩
    have hbad := parseRad10Loop_pos_none (b :: rest) initRadState 0 hinit hnone
    simp only [parseRad10, hbad, ↓reduceIte]

/-- Fundamental Equivalence (unsigned, valid syntax). -/
theorem parseRad10_pos_some {bs ds : List Nat} (hsome : extractDecDigits bs = some ds) :
    if evalDecDigits ds ≤ I64_MAX then
      parseRad10 bs false = .ok (evalDecDigits ds : Int)
    else
      parseRad10 bs false = .err .overflow := by
  cases bs with
  | nil => simp [extractDecDigits, extractDecDigitsAux] at hsome
  | cons b rest =>
    have hinit : PosLoopInv initRadState 0 := ⟨rfl, by simp [initRadState, I64_MAX]⟩
    have hspec := parseRad10Loop_pos_some (b :: rest) initRadState 0 ds hinit hsome
    rcases hspec with ⟨hbad, hdigs, hpu, ⟨_, hval⟩⟩
    have hd0 : ((parseRad10Loop false (b :: rest) initRadState).digs == 0) = false := by
      simp [beq_eq_false_iff_ne]; omega
    simp only [parseRad10, hbad, hd0, hpu, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    cases hovf : (parseRad10Loop false (b :: rest) initRadState).ovf with
    | true =>
      rw [hovf] at hval
      simp only [↓reduceIte] at hval ⊢
      have hnotle : ¬ (evalDecDigits ds ≤ I64_MAX) := by
        simp only [evalDecDigits]; omega
      simp [hnotle]
    | false =>
      rw [hovf] at hval
      simp only [Bool.false_eq_true, ↓reduceIte] at hval ⊢
      rcases hval with ⟨hle, hacc⟩
      have hle' : evalDecDigits ds ≤ I64_MAX := hle
      simp only [hle', ↓reduceIte]; rw [hacc]
      rfl

/-- Fundamental Equivalence (negative, invalid syntax). -/
theorem parseRad10_neg_none {bs : List Nat} (hnone : extractDecDigits bs = none) :
    parseRad10 bs true = .err .invalidNumber := by
  cases bs with
  | nil => rfl
  | cons b rest =>
    have hinit : NegLoopInv initRadState 0 := ⟨rfl, by simp [initRadState, I64_MAX]⟩
    have hbad := parseRad10Loop_neg_none (b :: rest) initRadState 0 hinit hnone
    simp only [parseRad10, hbad, ↓reduceIte]

/-- Fundamental Equivalence (negative, valid syntax). -/
theorem parseRad10_neg_some {bs ds : List Nat} (hsome : extractDecDigits bs = some ds) :
    if evalDecDigits ds ≤ I64_MAX + 1 then
      parseRad10 bs true = .ok (-(evalDecDigits ds : Int))
    else
      parseRad10 bs true = .err .overflow := by
  cases bs with
  | nil => simp [extractDecDigits, extractDecDigitsAux] at hsome
  | cons b rest =>
    have hinit : NegLoopInv initRadState 0 := ⟨rfl, by simp [initRadState, I64_MAX]⟩
    have hspec := parseRad10Loop_neg_some (b :: rest) initRadState 0 ds hinit hsome
    rcases hspec with ⟨hbad, hdigs, hpu, ⟨_, hval⟩⟩
    have hd0 : ((parseRad10Loop true (b :: rest) initRadState).digs == 0) = false := by
      simp [beq_eq_false_iff_ne]; omega
    simp only [parseRad10, hbad, hd0, hpu, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    cases hovf : (parseRad10Loop true (b :: rest) initRadState).ovf with
    | true =>
      rw [hovf] at hval
      simp only [↓reduceIte] at hval ⊢
      have hnotle : ¬ (evalDecDigits ds ≤ I64_MAX + 1) := by
        simp only [evalDecDigits]; omega
      simp [hnotle]
    | false =>
      rw [hovf] at hval
      simp only [Bool.false_eq_true, ↓reduceIte] at hval ⊢
      rcases hval with ⟨hle, hacc⟩
      have hle' : evalDecDigits ds ≤ I64_MAX + 1 := hle
      simp only [hle', ↓reduceIte]; rw [hacc]
      rfl

/-! ============================================================================
    PART 6: BIJECTION THEOREMS (`parse_pos_int` ↔ `fmtPosDec`)
    ============================================================================ -/

/-- Exact behavior of `parse_pos_int` on any canonical positive decimal string. -/
theorem parse_pos_int_of_canonical {bs : List Nat} (hc : IsCanonicalPosDec bs) :
    if evalDecDigits bs ≤ I64_MAX then
      parse_pos_int bs = .ok (evalDecDigits bs)
    else
      parse_pos_int bs = .err .overflow := by
  cases bs with
  | nil => cases hc
  | cons b0 rest =>
    have hne_minus : b0 ≠ BYTE_MINUS := by
      rcases hc with ⟨hb0, _⟩
      simp only [BYTE_D1, BYTE_D9, BYTE_MINUS] at hb0 ⊢; omega
    have hne_plus : b0 ≠ BYTE_PLUS := by
      rcases hc with ⟨hb0, _⟩
      simp only [BYTE_D1, BYTE_D9, BYTE_PLUS] at hb0 ⊢; omega
    have hdigs : ∀ b ∈ (b0 :: rest), BYTE_D0 ≤ b ∧ b ≤ BYTE_D9 :=
      isCanonicalPosDec_all_digits hc
    have hext : extractDecDigits (b0 :: rest) = some (b0 :: rest) :=
      extractDecDigits_of_pure_digits (List.cons_ne_nil b0 rest) hdigs
    have hrad := parseRad10_pos_some hext
    have hpos : 1 ≤ evalDecDigits (b0 :: rest) := isCanonicalPosDec_eval_pos hc
    simp only [parse_pos_int, parse_int, hne_minus, hne_plus, ↓reduceIte]
    by_cases hle : evalDecDigits (b0 :: rest) ≤ I64_MAX
    · simp only [hle, ↓reduceIte] at hrad ⊢
      rw [hrad]
      simp only [Int.natCast_pos, Nat.pos_iff_ne_zero]
      have hne0 : evalDecDigits (b0 :: rest) ≠ 0 := by omega
      simp [hne0]
    · simp only [hle, ↓reduceIte] at hrad ⊢
      rw [hrad]

/-- Forward roundtrip: every valid positive 64-bit integer `1 ≤ n ≤ I64_MAX`
    formats canonically and parses back to `n`. -/
theorem parse_pos_int_fmtPosDec {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ I64_MAX) :
    parse_pos_int (fmtPosDec n) = .ok n := by
  have hc := fmtPosDec_isCanonical n h1
  have h := parse_pos_int_of_canonical hc
  rw [evalDecDigits_fmtPosDec n] at h
  simp only [h2, ↓reduceIte] at h
  exact h

/-- Backward roundtrip: if a canonical positive decimal string parses to `.ok n`,
    then formatting `n` recovers the exact byte string `bs`. -/
theorem fmtPosDec_of_parse_pos_int_canonical {bs : List Nat} {n : Nat}
    (hc : IsCanonicalPosDec bs) (hp : parse_pos_int bs = .ok n) :
    fmtPosDec n = bs := by
  have h := parse_pos_int_of_canonical hc
  by_cases hle : evalDecDigits bs ≤ I64_MAX
  · simp only [hle, ↓reduceIte] at h
    rw [h] at hp
    injection hp with heq
    rw [← heq]
    exact fmtPosDec_evalDecDigits bs hc
  · simp only [hle, ↓reduceIte] at h
    rw [h] at hp
    cases hp

/-- Soundness & bounds of any `.ok n` returned by `parse_pos_int` (even for
    non-canonical inputs with `+`, leading zeros, or `_` separators). -/
theorem parse_pos_int_ok_bounds {bs : List Nat} {n : Nat}
    (hp : parse_pos_int bs = .ok n) :
    1 ≤ n ∧ n ≤ I64_MAX := by
  cases bs with
  | nil => simp [parse_pos_int, parse_int] at hp
  | cons b0 rest =>
    simp only [parse_pos_int, parse_int] at hp
    by_cases hm : b0 = BYTE_MINUS
    · simp only [hm, ↓reduceIte] at hp
      cases hext : extractDecDigits rest with
      | none =>
        rw [parseRad10_neg_none hext] at hp; cases hp
      | some ds =>
        have hrad := parseRad10_neg_some hext
        by_cases hle : evalDecDigits ds ≤ I64_MAX + 1
        · simp only [hle, ↓reduceIte] at hrad
          rw [hrad] at hp
          simp only at hp
          have hnotgt : ¬ (-(evalDecDigits ds : Int) > 0) := by omega
          simp only [hnotgt, ↓reduceIte] at hp
          cases hp
        · simp only [hle, ↓reduceIte] at hrad
          rw [hrad] at hp; cases hp
    · simp only [hm, ↓reduceIte] at hp
      by_cases hpl : b0 = BYTE_PLUS
      · simp only [hpl, ↓reduceIte] at hp
        cases hext : extractDecDigits rest with
        | none =>
          rw [parseRad10_pos_none hext] at hp; cases hp
        | some ds =>
          have hrad := parseRad10_pos_some hext
          by_cases hle : evalDecDigits ds ≤ I64_MAX
          · simp only [hle, ↓reduceIte] at hrad
            rw [hrad] at hp
            simp only at hp
            by_cases hgt : (evalDecDigits ds : Int) > 0
            · simp only [hgt, ↓reduceIte] at hp
              injection hp with hn
              omega
            · simp only [hgt, ↓reduceIte] at hp; cases hp
          · simp only [hle, ↓reduceIte] at hrad
            rw [hrad] at hp; cases hp
      · simp only [hpl, ↓reduceIte] at hp
        cases hext : extractDecDigits (b0 :: rest) with
        | none =>
          rw [parseRad10_pos_none hext] at hp; cases hp
        | some ds =>
          have hrad := parseRad10_pos_some hext
          by_cases hle : evalDecDigits ds ≤ I64_MAX
          · simp only [hle, ↓reduceIte] at hrad
            rw [hrad] at hp
            simp only at hp
            by_cases hgt : (evalDecDigits ds : Int) > 0
            · simp only [hgt, ↓reduceIte] at hp
              injection hp with hn
              omega
            · simp only [hgt, ↓reduceIte] at hp; cases hp
          · simp only [hle, ↓reduceIte] at hrad
            rw [hrad] at hp; cases hp

/-- Canonical normalization idempotence: any string accepted by `parse_pos_int`
    normalizes via `fmtPosDec` to a canonical string that parses to the exact same value. -/
theorem parse_pos_int_normalize_idempotent {bs : List Nat} {n : Nat}
    (hp : parse_pos_int bs = .ok n) :
    IsCanonicalPosI64Dec (fmtPosDec n) ∧ parse_pos_int (fmtPosDec n) = .ok n := by
  rcases parse_pos_int_ok_bounds hp with ⟨h1, h2⟩
  refine ⟨⟨fmtPosDec_isCanonical n h1, ?_⟩, parse_pos_int_fmtPosDec h1 h2⟩
  rw [evalDecDigits_fmtPosDec n]
  exact h2

/-- Domain of strictly positive 64-bit integers `1 ..= I64_MAX`. -/
abbrev PosI64 := { n : Nat // 1 ≤ n ∧ n ≤ I64_MAX }

/-- Domain of canonical positive 64-bit ASCII decimal strings. -/
abbrev CanonPosI64Str := { bs : List Nat // IsCanonicalPosI64Dec bs }

/-- Forward map of the bijection: `PosI64 → CanonPosI64Str`. -/
def posI64ToCanon (x : PosI64) : CanonPosI64Str :=
  ⟨fmtPosDec x.val, ⟨fmtPosDec_isCanonical x.val x.property.1,
    by rw [evalDecDigits_fmtPosDec x.val]; exact x.property.2⟩⟩

/-- Inverse map of the bijection: `CanonPosI64Str → PosI64`, defined directly via `parse_pos_int`. -/
def canonToPosI64 (s : CanonPosI64Str) : PosI64 :=
  match hp : parse_pos_int s.val with
  | .ok n => ⟨n, parse_pos_int_ok_bounds hp⟩
  | .err _ =>
    absurd hp (by
      have h := parse_pos_int_of_canonical s.property.1
      simp only [s.property.2, ↓reduceIte] at h
      rw [h]
      intro hcontra
      cases hcontra)

/-- Left inverse: `canonToPosI64 (posI64ToCanon x) = x`. -/
theorem canonToPosI64_posI64ToCanon (x : PosI64) :
    canonToPosI64 (posI64ToCanon x) = x := by
  apply Subtype.ext
  simp only [canonToPosI64, posI64ToCanon]
  split
  · rename_i n hp
    have hok := parse_pos_int_fmtPosDec x.property.1 x.property.2
    rw [hok] at hp
    injection hp with heq
    exact heq.symm
  · rename_i e hp
    have hok := parse_pos_int_fmtPosDec x.property.1 x.property.2
    rw [hok] at hp
    cases hp

/-- Right inverse: `posI64ToCanon (canonToPosI64 s) = s`. -/
theorem posI64ToCanon_canonToPosI64 (s : CanonPosI64Str) :
    posI64ToCanon (canonToPosI64 s) = s := by
  apply Subtype.ext
  simp only [posI64ToCanon, canonToPosI64]
  split
  · rename_i n hp
    exact fmtPosDec_of_parse_pos_int_canonical s.property.1 hp
  · rename_i e hp
    have h := parse_pos_int_of_canonical s.property.1
    simp only [s.property.2, ↓reduceIte] at h
    rw [h] at hp
    cases hp

/-- Injectivity of `parse_pos_int` on canonical positive decimal strings. -/
theorem parse_pos_int_canonical_injective {bs1 bs2 : List Nat} {n : Nat}
    (hc1 : IsCanonicalPosDec bs1) (hc2 : IsCanonicalPosDec bs2)
    (h1 : parse_pos_int bs1 = .ok n) (h2 : parse_pos_int bs2 = .ok n) :
    bs1 = bs2 := by
  have e1 := fmtPosDec_of_parse_pos_int_canonical hc1 h1
  have e2 := fmtPosDec_of_parse_pos_int_canonical hc2 h2
  rw [← e1, e2]

/-- Unbounded canonical bijection: `{ n : Nat // 1 ≤ n } ↔ { bs : List Nat // IsCanonicalPosDec bs }`. -/
theorem unbounded_pos_dec_bijection :
    (∀ n : Nat, 1 ≤ n → IsCanonicalPosDec (fmtPosDec n) ∧ evalDecDigits (fmtPosDec n) = n) ∧
    (∀ bs : List Nat, IsCanonicalPosDec bs →
      1 ≤ evalDecDigits bs ∧ fmtPosDec (evalDecDigits bs) = bs) := by
  refine ⟨fun n hn => ⟨fmtPosDec_isCanonical n hn, evalDecDigits_fmtPosDec n⟩,
          fun bs hc => ⟨isCanonicalPosDec_eval_pos hc, fmtPosDec_evalDecDigits bs hc⟩⟩

/-! ============================================================================
    PART 7: UNIVERSAL FAIL-CLOSED REJECTION THEOREMS
    ============================================================================ -/

/-! ### 7.1 Rejection of Zero (`0`, `+0`, `-0`, and all-zero digit sequences) -/

/-- Any syntactically valid unsigned body whose extracted digits are all `'0'`
    parses as `.ok 0` in `parseRad10`. -/
theorem parse_pos_int_all_zeros_unsigned {bs ds : List Nat}
    (hext : extractDecDigits bs = some ds)
    (hzeros : ∀ b ∈ ds, b = BYTE_D0) :
    parseRad10 bs false = .ok 0 := by
  have hrad := parseRad10_pos_some hext
  have hz : evalDecDigits ds = 0 := evalDecDigitsAux_zero_of_all_d0 ds hzeros
  rw [hz] at hrad
  have hle : 0 ≤ I64_MAX := Nat.zero_le I64_MAX
  simp only [hle, ↓reduceIte] at hrad
  exact hrad

theorem parse_pos_int_rejects_all_zeros {bs ds : List Nat}
    (hne_sign : ∀ b0 rest, bs = b0 :: rest → b0 ≠ BYTE_MINUS ∧ b0 ≠ BYTE_PLUS)
    (hext : extractDecDigits bs = some ds)
    (hzeros : ∀ b ∈ ds, b = BYTE_D0) :
    parse_pos_int bs = .err .nonPositive := by
  cases bs with
  | nil => simp [extractDecDigits, extractDecDigitsAux] at hext
  | cons b0 rest =>
    rcases hne_sign b0 rest rfl with ⟨hm, hp⟩
    simp only [parse_pos_int, parse_int, hm, hp, ↓reduceIte]
    rw [parse_pos_int_all_zeros_unsigned hext hzeros]
    decide

theorem parse_pos_int_rejects_plus_all_zeros {rest ds : List Nat}
    (hext : extractDecDigits rest = some ds)
    (hzeros : ∀ b ∈ ds, b = BYTE_D0) :
    parse_pos_int (BYTE_PLUS :: rest) = .err .nonPositive := by
  have hne : BYTE_PLUS ≠ BYTE_MINUS := by decide
  simp only [parse_pos_int, parse_int, hne, ↓reduceIte]
  rw [parse_pos_int_all_zeros_unsigned hext hzeros]
  decide

theorem parse_pos_int_rejects_zero_forms :
    parse_pos_int [BYTE_D0] = .err .nonPositive ∧
    parse_pos_int [BYTE_PLUS, BYTE_D0] = .err .nonPositive ∧
    parse_pos_int [BYTE_MINUS, BYTE_D0] = .err .nonPositive ∧
    parse_pos_int [BYTE_D0, BYTE_D0, BYTE_D0] = .err .nonPositive ∧
    parse_pos_int [BYTE_D0, BYTE_UNDER, BYTE_D0] = .err .nonPositive := by
  decide

/-! ### 7.2 Universal Rejection of Negatives -/

/-- Exact classification of every leading-`'-'` input to `parse_pos_int`:
    never `.ok`, always fail-closed with `.invalidNumber`, `.nonPositive`, or `.overflow`. -/
theorem parse_pos_int_rejects_all_negatives_classified (rest : List Nat) :
    match extractDecDigits rest with
    | none => parse_pos_int (BYTE_MINUS :: rest) = .err .invalidNumber
    | some ds =>
      if evalDecDigits ds ≤ I64_MAX + 1 then
        parse_pos_int (BYTE_MINUS :: rest) = .err .nonPositive
      else
        parse_pos_int (BYTE_MINUS :: rest) = .err .overflow := by
  cases hext : extractDecDigits rest with
  | none =>
    simp only [parse_pos_int, parse_int, ↓reduceIte, parseRad10_neg_none hext]
  | some ds =>
    have hrad := parseRad10_neg_some hext
    simp only [parse_pos_int, parse_int, ↓reduceIte]
    by_cases hle : evalDecDigits ds ≤ I64_MAX + 1
    · simp only [hle, ↓reduceIte] at hrad ⊢
      rw [hrad]
      simp
    · simp only [hle, ↓reduceIte] at hrad ⊢
      rw [hrad]

/-- Universal fail-closed theorem: NO string starting with `'-'` is ever accepted by `parse_pos_int`. -/
theorem parse_pos_int_never_ok_on_negative (rest : List Nat) (n : Nat) :
    parse_pos_int (BYTE_MINUS :: rest) ≠ .ok n := by
  have h := parse_pos_int_rejects_all_negatives_classified rest
  cases hext : extractDecDigits rest with
  | none =>
    rw [hext] at h
    dsimp only at h
    rw [h]; intro hc; cases hc
  | some ds =>
    rw [hext] at h
    dsimp only at h
    by_cases hle : evalDecDigits ds ≤ I64_MAX + 1
    · simp only [hle, ↓reduceIte] at h; rw [h]; intro hc; cases hc
    · simp only [hle, ↓reduceIte] at h; rw [h]; intro hc; cases hc

/-! ### 7.3 Universal Rejection of Overflow -/

/-- Any canonical positive decimal string with mathematical value `> I64_MAX`
    is rejected with `.err .overflow`. -/
theorem parse_pos_int_rejects_canonical_overflow {bs : List Nat}
    (hc : IsCanonicalPosDec bs) (hovf : evalDecDigits bs > I64_MAX) :
    parse_pos_int bs = .err .overflow := by
  have h := parse_pos_int_of_canonical hc
  have hnotle : ¬ (evalDecDigits bs ≤ I64_MAX) := by omega
  simp only [hnotle, ↓reduceIte] at h
  exact h

/-- For EVERY `n > I64_MAX`, `parse_pos_int (fmtPosDec n) = .err .overflow`. -/
theorem parse_pos_int_fmtPosDec_overflow {n : Nat} (hovf : n > I64_MAX) :
    parse_pos_int (fmtPosDec n) = .err .overflow := by
  have h1 : 1 ≤ n := by simp only [I64_MAX] at hovf; omega
  have hc := fmtPosDec_isCanonical n h1
  apply parse_pos_int_rejects_canonical_overflow hc
  rw [evalDecDigits_fmtPosDec n]
  exact hovf

/-- Any syntactically valid `+`-prefixed decimal string with value `> I64_MAX`
    is rejected with `.err .overflow`. -/
theorem parse_pos_int_rejects_plus_overflow {rest ds : List Nat}
    (hext : extractDecDigits rest = some ds) (hovf : evalDecDigits ds > I64_MAX) :
    parse_pos_int (BYTE_PLUS :: rest) = .err .overflow := by
  have hne : BYTE_PLUS ≠ BYTE_MINUS := by decide
  simp only [parse_pos_int, parse_int, hne, ↓reduceIte]
  have hrad := parseRad10_pos_some hext
  have hnotle : ¬ (evalDecDigits ds ≤ I64_MAX) := by omega
  simp only [hnotle, ↓reduceIte] at hrad
  rw [hrad]

/-- Exact 64-bit boundary theorem: `I64_MAX` succeeds and `I64_MAX + 1` overflows. -/
theorem parse_pos_int_exact_i64_boundary :
    parse_pos_int (fmtPosDec I64_MAX) = .ok I64_MAX ∧
    parse_pos_int (fmtPosDec (I64_MAX + 1)) = .err .overflow := by
  constructor
  · exact parse_pos_int_fmtPosDec (by decide) (Nat.le_refl I64_MAX)
  · exact parse_pos_int_fmtPosDec_overflow (by omega)

/-! ### 7.4 Universal Rejection of Non-Digits & Malformed Syntax -/

/-- Empty input is rejected with `.err .invalidNumber`. -/
theorem parse_pos_int_rejects_empty :
    parse_pos_int [] = .err .invalidNumber := rfl

/-- Sign-only inputs `"+"` and `"-"` are rejected with `.err .invalidNumber`. -/
theorem parse_pos_int_rejects_sign_only :
    parse_pos_int [BYTE_PLUS] = .err .invalidNumber ∧
    parse_pos_int [BYTE_MINUS] = .err .invalidNumber := by
  decide

/-- Double-sign inputs `"++"..."`, `"--"..."`, `"+-"..."`, `"-+"...` are always rejected
    with `.err .invalidNumber`. -/
theorem parse_pos_int_rejects_double_sign (rest : List Nat) :
    parse_pos_int (BYTE_PLUS :: BYTE_PLUS :: rest) = .err .invalidNumber ∧
    parse_pos_int (BYTE_MINUS :: BYTE_MINUS :: rest) = .err .invalidNumber ∧
    parse_pos_int (BYTE_PLUS :: BYTE_MINUS :: rest) = .err .invalidNumber ∧
    parse_pos_int (BYTE_MINUS :: BYTE_PLUS :: rest) = .err .invalidNumber := by
  have hplus_none : extractDecDigits (BYTE_PLUS :: rest) = none := by
    simp [extractDecDigits, extractDecDigitsAux, BYTE_PLUS, BYTE_UNDER, decodeDecDigit, BYTE_D0, BYTE_D9]
  have hminus_none : extractDecDigits (BYTE_MINUS :: rest) = none := by
    simp [extractDecDigits, extractDecDigitsAux, BYTE_MINUS, BYTE_UNDER, decodeDecDigit, BYTE_D0, BYTE_D9]
  have hne : BYTE_PLUS ≠ BYTE_MINUS := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [parse_pos_int, parse_int, hne, ↓reduceIte, parseRad10_pos_none hplus_none]
  · simp only [parse_pos_int, parse_int, ↓reduceIte, parseRad10_neg_none hminus_none]
  · simp only [parse_pos_int, parse_int, hne, ↓reduceIte, parseRad10_pos_none hminus_none]
  · simp only [parse_pos_int, parse_int, ↓reduceIte, parseRad10_neg_none hplus_none]

/-- Any byte that is neither an ASCII decimal digit nor `'_'` causes `extractDecDigitsAux`
    to return `none`. -/
theorem extractDecDigitsAux_none_of_mem_bad {bs : List Nat} {digs : Nat} {prev_u : Bool}
    {x : Nat} (hx : x ∈ bs) (hnotdig : ¬ (BYTE_D0 ≤ x ∧ x ≤ BYTE_D9)) (hnotu : x ≠ BYTE_UNDER) :
    extractDecDigitsAux bs digs prev_u = none := by
  induction bs generalizing digs prev_u with
  | nil => cases hx
  | cons b rest ih =>
    simp only [extractDecDigitsAux]
    cases hx with
    | head =>
      have hdec : decodeDecDigit x = none := decodeDecDigit_none_iff.mpr hnotdig
      simp [hnotu, hdec]
    | tail _ hmem =>
      split
      · split
        · exact ih hmem
        · rfl
      · cases hdec : decodeDecDigit b with
        | none => rfl
        | some d =>
          rw [ih hmem]

/-- Universal non-digit rejection theorem (with syntax-before-overflow precedence):
    if ANY byte `x` in an unsigned body `bs` is neither `'0'..'9'` nor `'_'`
    (e.g. whitespace, letters, `.`, non-ASCII UTF-8 bytes, or embedded signs),
    then `parseRad10 bs neg = .err .invalidNumber` — even if preceding digits overflowed. -/
theorem parseRad10_rejects_any_nondigit {bs : List Nat} {neg : Bool} {x : Nat}
    (hx : x ∈ bs) (hnotdig : ¬ (BYTE_D0 ≤ x ∧ x ≤ BYTE_D9)) (hnotu : x ≠ BYTE_UNDER) :
    parseRad10 bs neg = .err .invalidNumber := by
  have hext : extractDecDigits bs = none :=
    extractDecDigitsAux_none_of_mem_bad hx hnotdig hnotu
  cases neg with
  | false => exact parseRad10_pos_none hext
  | true => exact parseRad10_neg_none hext

/-- Universal non-digit rejection for `parse_pos_int`:
    if any byte `x` in `bs` is not a digit, not `'_'`, and not a leading `'+'`/`'-'`,
    then `parse_pos_int bs = .err .invalidNumber`. -/
theorem parse_pos_int_rejects_any_nondigit {bs : List Nat} {x : Nat}
    (hx : x ∈ bs)
    (hnotdig : ¬ (BYTE_D0 ≤ x ∧ x ≤ BYTE_D9))
    (hnotu : x ≠ BYTE_UNDER)
    (hnotplus : x ≠ BYTE_PLUS)
    (hnotminus : x ≠ BYTE_MINUS) :
    parse_pos_int bs = .err .invalidNumber := by
  cases bs with
  | nil => cases hx
  | cons b0 rest =>
    simp only [parse_pos_int, parse_int]
    by_cases hm : b0 = BYTE_MINUS
    · simp only [hm, ↓reduceIte]
      cases hx with
      | head => exact absurd hm hnotminus
      | tail _ hmem =>
        rw [parseRad10_rejects_any_nondigit hmem hnotdig hnotu]
    · simp only [hm, ↓reduceIte]
      by_cases hp : b0 = BYTE_PLUS
      · simp only [hp, ↓reduceIte]
        cases hx with
        | head => exact absurd hp hnotplus
        | tail _ hmem =>
          rw [parseRad10_rejects_any_nondigit hmem hnotdig hnotu]
      · simp only [hp, ↓reduceIte]
        rw [parseRad10_rejects_any_nondigit hx hnotdig hnotu]

/-- Leading underscore (`"_..."`, `"+_..."`, `"-_..."`) is always rejected with `.err .invalidNumber`. -/
theorem parse_pos_int_rejects_leading_underscore (rest : List Nat) :
    parse_pos_int (BYTE_UNDER :: rest) = .err .invalidNumber ∧
    parse_pos_int (BYTE_PLUS :: BYTE_UNDER :: rest) = .err .invalidNumber ∧
    parse_pos_int (BYTE_MINUS :: BYTE_UNDER :: rest) = .err .invalidNumber := by
  have hext : extractDecDigits (BYTE_UNDER :: rest) = none := by
    simp [extractDecDigits, extractDecDigitsAux]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : BYTE_UNDER ≠ BYTE_MINUS := by decide
    have h2 : BYTE_UNDER ≠ BYTE_PLUS := by decide
    simp only [parse_pos_int, parse_int, h1, h2, ↓reduceIte, parseRad10_pos_none hext]
  · have h1 : BYTE_PLUS ≠ BYTE_MINUS := by decide
    simp only [parse_pos_int, parse_int, h1, ↓reduceIte, parseRad10_pos_none hext]
  · simp only [parse_pos_int, parse_int, ↓reduceIte, parseRad10_neg_none hext]

/-- Trailing underscore (`"..._"`) always causes `extractDecDigitsAux` to fail. -/
theorem extractDecDigitsAux_none_of_trailing_underscore (xs : List Nat) (digs : Nat) (prev_u : Bool) :
    extractDecDigitsAux (xs ++ [BYTE_UNDER]) digs prev_u = none := by
  induction xs generalizing digs prev_u with
  | nil =>
    simp only [List.nil_append, extractDecDigitsAux, ↓reduceIte]
    split
    · simp
    · rfl
  | cons b rest ih =>
    simp only [List.cons_append, extractDecDigitsAux]
    split
    · split
      · exact ih digs true
      · rfl
    · cases hdec : decodeDecDigit b with
      | none => rfl
      | some d =>
        rw [ih (digs + 1) false]

theorem parse_pos_int_rejects_trailing_underscore (xs : List Nat) :
    parse_pos_int (xs ++ [BYTE_UNDER]) = .err .invalidNumber := by
  cases xs with
  | nil => exact (parse_pos_int_rejects_leading_underscore []).1
  | cons b0 rest =>
    simp only [List.cons_append, parse_pos_int, parse_int]
    by_cases hm : b0 = BYTE_MINUS
    · simp only [hm, ↓reduceIte]
      have hext : extractDecDigits (rest ++ [BYTE_UNDER]) = none :=
        extractDecDigitsAux_none_of_trailing_underscore rest 0 false
      rw [parseRad10_neg_none hext]
    · simp only [hm, ↓reduceIte]
      by_cases hp : b0 = BYTE_PLUS
      · simp only [hp, ↓reduceIte]
        have hext : extractDecDigits (rest ++ [BYTE_UNDER]) = none :=
          extractDecDigitsAux_none_of_trailing_underscore rest 0 false
        rw [parseRad10_pos_none hext]
      · simp only [hp, ↓reduceIte]
        have hext : extractDecDigits ((b0 :: rest) ++ [BYTE_UNDER]) = none :=
          extractDecDigitsAux_none_of_trailing_underscore (b0 :: rest) 0 false
        simp only [List.cons_append] at hext
        rw [parseRad10_pos_none hext]

/-- Consecutive underscores (`"...__..."`) always fail with `.err .invalidNumber`. -/
theorem extractDecDigitsAux_none_of_double_underscore (xs ys : List Nat) (digs : Nat) (prev_u : Bool) :
    extractDecDigitsAux (xs ++ BYTE_UNDER :: BYTE_UNDER :: ys) digs prev_u = none := by
  induction xs generalizing digs prev_u with
  | nil =>
    simp only [List.nil_append, extractDecDigitsAux, ↓reduceIte]
    split
    · simp
    · rfl
  | cons b rest ih =>
    simp only [List.cons_append, extractDecDigitsAux]
    split
    · split
      · exact ih digs true
      · rfl
    · cases hdec : decodeDecDigit b with
      | none => rfl
      | some d =>
        rw [ih (digs + 1) false]

theorem parse_pos_int_rejects_double_underscore (xs ys : List Nat) :
    parse_pos_int (xs ++ BYTE_UNDER :: BYTE_UNDER :: ys) = .err .invalidNumber := by
  cases xs with
  | nil => exact (parse_pos_int_rejects_leading_underscore (BYTE_UNDER :: ys)).1
  | cons b0 rest =>
    simp only [List.cons_append, parse_pos_int, parse_int]
    by_cases hm : b0 = BYTE_MINUS
    · simp only [hm, ↓reduceIte]
      have hext : extractDecDigits (rest ++ BYTE_UNDER :: BYTE_UNDER :: ys) = none :=
        extractDecDigitsAux_none_of_double_underscore rest ys 0 false
      rw [parseRad10_neg_none hext]
    · simp only [hm, ↓reduceIte]
      by_cases hp : b0 = BYTE_PLUS
      · simp only [hp, ↓reduceIte]
        have hext : extractDecDigits (rest ++ BYTE_UNDER :: BYTE_UNDER :: ys) = none :=
          extractDecDigitsAux_none_of_double_underscore rest ys 0 false
        rw [parseRad10_pos_none hext]
      · simp only [hp, ↓reduceIte]
        have hext : extractDecDigits ((b0 :: rest) ++ BYTE_UNDER :: BYTE_UNDER :: ys) = none :=
          extractDecDigitsAux_none_of_double_underscore (b0 :: rest) ys 0 false
        simp only [List.cons_append] at hext
        rw [parseRad10_pos_none hext]

/-! ### 7.5 `parse_pos_int_or` Fallback Soundness -/

theorem parse_pos_int_or_sound (bs : List Nat) (defVal : Int) :
    (∀ n, parse_pos_int bs = .ok n → parse_pos_int_or bs defVal = (n : Int)) ∧
    (∀ e, parse_pos_int bs = .err e → parse_pos_int_or bs defVal = defVal) := by
  constructor
  · intro n h; simp [parse_pos_int_or, h]
  · intro e h; simp [parse_pos_int_or, h]

/-! ============================================================================
    PART 8: CONCRETE REGRESSION WITNESSES & MASTER SOUNDNESS THEOREM
    ============================================================================ -/

/-- Helper converting an ASCII `String` literal to `List Nat` of byte values. -/
def asciiBytes (s : String) : List Nat :=
  s.toList.map Char.toNat

theorem witnesses_positive_accepted :
    parse_pos_int (asciiBytes "1") = .ok 1 ∧
    parse_pos_int (asciiBytes "+7") = .ok 7 ∧
    parse_pos_int (asciiBytes "1_024") = .ok 1024 ∧
    parse_pos_int (asciiBytes "00042") = .ok 42 ∧
    parse_pos_int (asciiBytes "9223372036854775807") = .ok I64_MAX ∧
    parse_pos_int (asciiBytes "+9_223_372_036_854_775_807") = .ok I64_MAX := by
  decide

theorem witnesses_zero_and_negative_rejected :
    parse_pos_int (asciiBytes "0") = .err .nonPositive ∧
    parse_pos_int (asciiBytes "+0") = .err .nonPositive ∧
    parse_pos_int (asciiBytes "-0") = .err .nonPositive ∧
    parse_pos_int (asciiBytes "-1") = .err .nonPositive ∧
    parse_pos_int (asciiBytes "-9223372036854775808") = .err .nonPositive := by
  decide

theorem witnesses_overflow_rejected :
    parse_pos_int (asciiBytes "9223372036854775808") = .err .overflow ∧
    parse_pos_int (asciiBytes "+9223372036854775808") = .err .overflow ∧
    parse_pos_int (asciiBytes "-9223372036854775809") = .err .overflow ∧
    parse_pos_int (asciiBytes "999999999999999999999999") = .err .overflow := by
  decide

theorem witnesses_nondigit_and_syntax_precedence_rejected :
    parse_pos_int (asciiBytes "") = .err .invalidNumber ∧
    parse_pos_int (asciiBytes "+") = .err .invalidNumber ∧
    parse_pos_int (asciiBytes "-") = .err .invalidNumber ∧
    parse_pos_int (asciiBytes " 42") = .err .invalidNumber ∧
    parse_pos_int (asciiBytes "42 ") = .err .invalidNumber ∧
    parse_pos_int (asciiBytes "abc") = .err .invalidNumber ∧
    parse_pos_int (asciiBytes "12a") = .err .invalidNumber ∧
    parse_pos_int (asciiBytes "3.14") = .err .invalidNumber ∧
    parse_pos_int (asciiBytes "_1") = .err .invalidNumber ∧
    parse_pos_int (asciiBytes "1_") = .err .invalidNumber ∧
    parse_pos_int (asciiBytes "1__0") = .err .invalidNumber ∧
    parse_pos_int (asciiBytes "99999999999999999999999x") = .err .invalidNumber ∧
    parse_pos_int (asciiBytes "99999999999999999999999_") = .err .invalidNumber := by
  decide

theorem witnesses_parse_pos_int_or :
    parse_pos_int_or (asciiBytes "8") 1 = 8 ∧
    parse_pos_int_or (asciiBytes "+16") 1 = 16 ∧
    parse_pos_int_or (asciiBytes "0") 5 = 5 ∧
    parse_pos_int_or (asciiBytes "-4") 5 = 5 ∧
    parse_pos_int_or (asciiBytes "abc") 9 = 9 ∧
    parse_pos_int_or (asciiBytes "9223372036854775808") 3 = 3 := by
  decide

/-- Master Soundness Theorem (`w95_lean_12_parse_pos_int`):
    Bundles the exact two-sided bijection between `PosI64` and canonical positive
    ASCII decimal strings together with fail-closed rejection of zero, negatives,
    overflow, and non-digit / malformed inputs. -/
theorem std_parse_pos_int_bijection_sound :
    -- 1. Two-sided bijection between PosI64 and CanonPosI64Str
    (∀ x : PosI64, canonToPosI64 (posI64ToCanon x) = x) ∧
    (∀ s : CanonPosI64Str, posI64ToCanon (canonToPosI64 s) = s) ∧
    -- 2. Forward & backward roundtrip equations
    (∀ n : Nat, 1 ≤ n → n ≤ I64_MAX → parse_pos_int (fmtPosDec n) = .ok n) ∧
    (∀ bs : List Nat, ∀ n : Nat, IsCanonicalPosDec bs → parse_pos_int bs = .ok n →
      fmtPosDec n = bs) ∧
    -- 3. Every accepted result is strictly positive and within i64 bounds
    (∀ bs : List Nat, ∀ n : Nat, parse_pos_int bs = .ok n → 1 ≤ n ∧ n ≤ I64_MAX) ∧
    -- 4. Fail-closed rejection of zero
    (parse_pos_int [BYTE_D0] = .err .nonPositive ∧
     parse_pos_int [BYTE_PLUS, BYTE_D0] = .err .nonPositive ∧
     parse_pos_int [BYTE_MINUS, BYTE_D0] = .err .nonPositive) ∧
    -- 5. Universal fail-closed rejection of negatives
    (∀ rest : List Nat, ∀ n : Nat, parse_pos_int (BYTE_MINUS :: rest) ≠ .ok n) ∧
    -- 6. Universal fail-closed rejection of overflow above I64_MAX
    (∀ n : Nat, n > I64_MAX → parse_pos_int (fmtPosDec n) = .err .overflow) ∧
    -- 7. Universal fail-closed rejection of empty and non-digit inputs
    (parse_pos_int [] = .err .invalidNumber ∧
     ∀ bs : List Nat, ∀ x : Nat,
       x ∈ bs →
       ¬ (BYTE_D0 ≤ x ∧ x ≤ BYTE_D9) →
       x ≠ BYTE_UNDER →
       x ≠ BYTE_PLUS →
       x ≠ BYTE_MINUS →
       parse_pos_int bs = .err .invalidNumber) := by
  refine ⟨canonToPosI64_posI64ToCanon,
          posI64ToCanon_canonToPosI64,
          fun _ h1 h2 => parse_pos_int_fmtPosDec h1 h2,
          fun _ _ hc hp => fmtPosDec_of_parse_pos_int_canonical hc hp,
          fun _ _ hp => parse_pos_int_ok_bounds hp,
          ⟨witnesses_zero_and_negative_rejected.1,
           witnesses_zero_and_negative_rejected.2.1,
           witnesses_zero_and_negative_rejected.2.2.1⟩,
          parse_pos_int_never_ok_on_negative,
          fun _ hovf => parse_pos_int_fmtPosDec_overflow hovf,
          ⟨parse_pos_int_rejects_empty,
           fun _ _ hx hnd hnu hnp hnm =>
             parse_pos_int_rejects_any_nondigit hx hnd hnu hnp hnm⟩⟩

end ZedVerify.StdParsePosIntBijectionSound
