/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Standard-Library Numeric Parsing & Formatting Domain Soundness
  (`parse_pos_int`, `parse_uint`, `format_uint`, `parse_int`, `parse_port`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler & stdlib)
  Module: verify/lean/ParseNumDomainSound.lean

  Complete zero-trust formal proofs covering four numeric-parsing pillars
  plus explicit fail-closed negative-control counterexample theorems:

    Part 1 — ASCII Decimal Digit Model & `parse_uint` Soundness
      - `decValLoop_eq`, `decVal_append`, `decVal_snoc`
      - `parse_uint_iff`
      - `parse_uint_none_of_empty`, `parse_uint_none_of_non_digit`

    Part 2 — `parse_pos_int` Domain Soundness (`int[1..]`, fail-closed `#badInt`)
      - `parse_pos_int_iff`
      - `parse_pos_int_domain_ge_one`
      - `parse_pos_int_empty_badInt`, `parse_pos_int_zero_badInt`,
        `parse_pos_int_neg5_badInt`, `parse_pos_int_nondigit_badInt`,
        `parse_pos_int_zero_val_badInt`

    Part 3 — Exact Round-Trip Bijection `parse_uint (format_uint n) = some n`
      - `format_uint_nonempty`, `format_uint_allDigits`, `format_uint_isCanonical`
      - `parse_uint_format_uint_roundtrip`
      - `format_uint_injective`
      - `format_uint_parse_uint_canonical_left_inv`
      - `parse_uint_format_uint_bijection`

    Part 4 — Signed `parse_int` & Bounded `parse_port` (`1 ≤ n ≤ 65535`)
      - `parse_int_iff`, `parse_int_format_int_roundtrip`
      - `parse_int_empty_badInt`, `parse_int_lone_minus_badInt`,
        `parse_int_double_minus_badInt`
      - `parse_uint_bounded_iff` (pre-multiply overflow guard soundness & completeness)
      - `parse_port_iff`, `parse_port_domain`
      - `parse_port_zero_badInt`, `parse_port_overflow_65536_badInt`,
        `parse_port_min_ok`, `parse_port_max_ok`

    Part 5 — Fail-Closed Negative Controls
      - `neg_overflow_wrap_without_cap_check_unsound`
      - `neg_trailing_garbage_unsound`
      - `neg_leading_garbage_unsound`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/ParseNumDomainSound.lean
-/

namespace ZedVerify.ParseNumDomainSound

/-! ============================================================================
    Part 1: ASCII Decimal Digit Model & `parse_uint` Soundness
    ============================================================================ -/

/-- ASCII code point for `'0'` (48). -/
def asciiZero : Nat := 48

/-- ASCII code point for `'9'` (57). -/
def asciiNine : Nat := 57

/-- ASCII code point for `'-'` (45). -/
def asciiMinus : Nat := 45

/-- Maximum valid TCP/UDP port number (`65535`). -/
def maxPort : Nat := 65535

/-- Tagged parse result mirroring Zed's `T | #badInt` union. -/
inductive ParseRes (α : Type) where
  | ok (v : α)
  | badInt
  deriving DecidableEq, Repr

/-- Decidable check for an ASCII decimal digit byte (`'0'..'9'`, i.e., `48..=57`). -/
def isAsciiDigit (b : Nat) : Bool :=
  decide (asciiZero ≤ b ∧ b ≤ asciiNine)

/-- Numeric value (`0..=9`) of an ASCII decimal digit byte. -/
def digitVal (b : Nat) : Nat :=
  b - asciiZero

/-- Predicate asserting that every byte in `bs` is an ASCII decimal digit. -/
def allAsciiDigits (bs : List Nat) : Prop :=
  ∀ b ∈ bs, isAsciiDigit b = true

/-- Convert an ASCII `String` into its list of byte code points. -/
def strBytes (s : String) : List Nat :=
  s.toList.map Char.toNat

theorem isAsciiDigit_iff (b : Nat) :
    isAsciiDigit b = true ↔ asciiZero ≤ b ∧ b ≤ asciiNine := by
  simp [isAsciiDigit]

theorem isAsciiDigit_false_iff (b : Nat) :
    isAsciiDigit b = false ↔ ¬ (asciiZero ≤ b ∧ b ≤ asciiNine) := by
  simp [isAsciiDigit]

theorem digitVal_lt_ten {b : Nat} (hb : isAsciiDigit b = true) :
    digitVal b < 10 := by
  rw [isAsciiDigit_iff] at hb
  unfold digitVal asciiZero asciiNine at *
  omega

theorem asciiZero_add_digit_isDigit {d : Nat} (hd : d < 10) :
    isAsciiDigit (asciiZero + d) = true := by
  rw [isAsciiDigit_iff]
  unfold asciiZero asciiNine
  omega

theorem digitVal_asciiZero_add {d : Nat} :
    digitVal (asciiZero + d) = d := by
  unfold digitVal asciiZero
  omega

theorem asciiZero_add_digitVal {b : Nat} (hb : isAsciiDigit b = true) :
    asciiZero + digitVal b = b := by
  rw [isAsciiDigit_iff] at hb
  unfold digitVal asciiZero asciiNine at *
  omega

/-- Tail-recursive base-10 positional evaluation of a byte list with accumulator. -/
def decValLoop (acc : Nat) (bs : List Nat) : Nat :=
  bs.foldl (fun a b => a * 10 + digitVal b) acc

theorem decValLoop_nil (acc : Nat) : decValLoop acc [] = acc := rfl

theorem decValLoop_cons (acc b : Nat) (rest : List Nat) :
    decValLoop acc (b :: rest) = decValLoop (acc * 10 + digitVal b) rest := by
  unfold decValLoop
  rw [List.foldl_cons]

/-- Mathematical base-10 decimal value of a byte list. -/
def decVal (bs : List Nat) : Nat :=
  decValLoop 0 bs

theorem decVal_nil : decVal [] = 0 := rfl

theorem decVal_cons (b : Nat) (rest : List Nat) :
    decVal (b :: rest) = decValLoop (digitVal b) rest := by
  unfold decVal
  rw [decValLoop_cons, Nat.zero_mul, Nat.zero_add]

theorem decVal_singleton (b : Nat) : decVal [b] = digitVal b := by
  rw [decVal_cons, decValLoop_nil]

theorem decValLoop_eq (acc : Nat) (bs : List Nat) :
    decValLoop acc bs = acc * 10 ^ bs.length + decValLoop 0 bs := by
  induction bs generalizing acc with
  | nil =>
    rw [decValLoop_nil, decValLoop_nil]
    simp
  | cons b rest ih =>
    rw [decValLoop_cons, decValLoop_cons, Nat.zero_mul, Nat.zero_add, List.length_cons]
    rw [ih (acc * 10 + digitVal b), ih (digitVal b)]
    rw [Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 10 (10 ^ rest.length), Nat.add_assoc]

theorem decValLoop_append (acc : Nat) (xs ys : List Nat) :
    decValLoop acc (xs ++ ys) = decValLoop (decValLoop acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x rest ih =>
    rw [List.cons_append, decValLoop_cons, decValLoop_cons]
    exact ih (acc * 10 + digitVal x)

theorem decVal_append (xs ys : List Nat) :
    decVal (xs ++ ys) = decVal xs * 10 ^ ys.length + decVal ys := by
  unfold decVal
  rw [decValLoop_append, decValLoop_eq]

theorem decVal_snoc (xs : List Nat) (b : Nat) :
    decVal (xs ++ [b]) = decVal xs * 10 + digitVal b := by
  rw [decVal_append, List.length_singleton, Nat.pow_one, decVal_singleton]

/-- Tail-recursive digit loop for `parse_uint`. -/
def parseUintLoop (acc : Nat) : List Nat → Option Nat
  | [] => some acc
  | b :: rest =>
    if isAsciiDigit b then
      parseUintLoop (acc * 10 + digitVal b) rest
    else
      none

theorem parseUintLoop_nil (acc : Nat) : parseUintLoop acc [] = some acc := rfl

theorem parseUintLoop_cons (acc b : Nat) (rest : List Nat) :
    parseUintLoop acc (b :: rest) =
      if isAsciiDigit b then parseUintLoop (acc * 10 + digitVal b) rest else none := rfl

/-- Strict unsigned ASCII decimal parser: returns `some n` iff `bs` is a non-empty
    sequence of ASCII decimal digits with base-10 value `n`. -/
def parse_uint : List Nat → Option Nat
  | [] => none
  | b :: rest =>
    if isAsciiDigit b then
      parseUintLoop (digitVal b) rest
    else
      none

theorem parse_uint_nil : parse_uint [] = none := rfl

theorem parse_uint_cons (b : Nat) (rest : List Nat) :
    parse_uint (b :: rest) =
      if isAsciiDigit b then parseUintLoop (digitVal b) rest else none := rfl

theorem parseUintLoop_iff (acc : Nat) (bs : List Nat) (n : Nat) :
    parseUintLoop acc bs = some n ↔ allAsciiDigits bs ∧ decValLoop acc bs = n := by
  induction bs generalizing acc with
  | nil =>
    rw [parseUintLoop_nil, decValLoop_nil]
    constructor
    · intro h
      cases h
      exact ⟨fun _ hb => absurd hb List.not_mem_nil, rfl⟩
    · rintro ⟨_, hval⟩
      rw [hval]
  | cons b rest ih =>
    rw [parseUintLoop_cons, decValLoop_cons]
    by_cases hdig : isAsciiDigit b = true
    · simp only [hdig, ↓reduceIte]
      rw [ih]
      constructor
      · rintro ⟨hrest, hval⟩
        refine ⟨?_, hval⟩
        intro x hx
        cases List.mem_cons.mp hx with
        | inl hxb => subst hxb; exact hdig
        | inr hxr => exact hrest x hxr
      · rintro ⟨hall, hval⟩
        exact ⟨fun x hx => hall x (List.mem_cons_of_mem b hx), hval⟩
    · simp only [hdig]
      constructor
      · intro h; contradiction
      · rintro ⟨hall, _⟩
        exact absurd (hall b List.mem_cons_self) hdig

/-- **Theorem 1 (`parse_uint_iff`)**: `parse_uint bs = some n` if and only if
    `bs` is non-empty, consists solely of ASCII decimal digits, and evaluates to `n`. -/
theorem parse_uint_iff (bs : List Nat) (n : Nat) :
    parse_uint bs = some n ↔ bs ≠ [] ∧ allAsciiDigits bs ∧ decVal bs = n := by
  cases bs with
  | nil =>
    rw [parse_uint_nil]
    simp
  | cons b rest =>
    rw [parse_uint_cons, decVal_cons]
    by_cases hdig : isAsciiDigit b = true
    · simp only [hdig, ↓reduceIte]
      rw [parseUintLoop_iff]
      constructor
      · rintro ⟨hrest, hval⟩
        refine ⟨List.cons_ne_nil b rest, ?_, hval⟩
        intro x hx
        cases List.mem_cons.mp hx with
        | inl hxb => subst hxb; exact hdig
        | inr hxr => exact hrest x hxr
      · rintro ⟨_, hall, hval⟩
        exact ⟨fun x hx => hall x (List.mem_cons_of_mem b hx), hval⟩
    · simp only [hdig]
      constructor
      · intro h; contradiction
      · rintro ⟨_, hall, _⟩
        exact absurd (hall b List.mem_cons_self) hdig

theorem parse_uint_none_of_empty : parse_uint [] = none := rfl

theorem parse_uint_none_of_non_digit (bs : List Nat)
    (hbad : ∃ b ∈ bs, isAsciiDigit b = false) :
    parse_uint bs = none := by
  cases h : parse_uint bs with
  | none => rfl
  | some n =>
    have ⟨_, hall, _⟩ := (parse_uint_iff bs n).mp h
    rcases hbad with ⟨b, hmem, hbf⟩
    have hbt := hall b hmem
    rw [hbt] at hbf
    contradiction

/-! ============================================================================
    Part 2: `parse_pos_int` Domain Soundness (`int[1..]`, fail-closed `#badInt`)
    ============================================================================ -/

/-- Strict positive decimal integer parser returning `int[1..]` or failing closed
    with `#badInt`. -/
def parse_pos_int (bs : List Nat) : ParseRes Nat :=
  match parse_uint bs with
  | some n => if n ≥ 1 then .ok n else .badInt
  | none => .badInt

/-- **Theorem 2 (`parse_pos_int_iff`)**: `parse_pos_int bs = .ok n` iff `bs` is
    non-empty ASCII decimal digits with base-10 value `n ≥ 1`. -/
theorem parse_pos_int_iff (bs : List Nat) (n : Nat) :
    parse_pos_int bs = .ok n ↔ bs ≠ [] ∧ allAsciiDigits bs ∧ decVal bs = n ∧ n ≥ 1 := by
  unfold parse_pos_int
  cases h : parse_uint bs with
  | none =>
    simp only []
    constructor
    · intro hk; contradiction
    · rintro ⟨hne, hall, hval, _⟩
      have hsome : parse_uint bs = some n := (parse_uint_iff bs n).mpr ⟨hne, hall, hval⟩
      rw [h] at hsome
      contradiction
  | some m =>
    simp only []
    by_cases hm : m ≥ 1
    · simp only [hm, ↓reduceIte]
      constructor
      · intro hk
        cases hk
        have ⟨hne, hall, hval⟩ := (parse_uint_iff bs n).mp h
        exact ⟨hne, hall, hval, hm⟩
      · rintro ⟨hne, hall, hval, _⟩
        have hsome : parse_uint bs = some n := (parse_uint_iff bs n).mpr ⟨hne, hall, hval⟩
        rw [h] at hsome
        cases hsome
        rfl
    · simp only [hm, ↓reduceIte]
      constructor
      · intro hk; contradiction
      · rintro ⟨hne, hall, hval, hn1⟩
        have hsome : parse_uint bs = some n := (parse_uint_iff bs n).mpr ⟨hne, hall, hval⟩
        rw [h] at hsome
        cases hsome
        exact absurd hn1 hm

/-- **Theorem 2a (`parse_pos_int_domain_ge_one`)**: Every successful `parse_pos_int`
    result inhabits the refined domain `int[1..]`. -/
theorem parse_pos_int_domain_ge_one (bs : List Nat) (n : Nat)
    (h : parse_pos_int bs = .ok n) : n ≥ 1 :=
  ((parse_pos_int_iff bs n).mp h).2.2.2

/-- **Theorem 2b (`parse_pos_int_empty_badInt`)**: `parse_pos_int ""` fails closed with `#badInt`. -/
theorem parse_pos_int_empty_badInt :
    parse_pos_int (strBytes "") = .badInt := by
  decide

/-- **Theorem 2c (`parse_pos_int_zero_badInt`)**: `parse_pos_int "0"` fails closed with `#badInt`. -/
theorem parse_pos_int_zero_badInt :
    parse_pos_int (strBytes "0") = .badInt := by
  decide

/-- **Theorem 2d (`parse_pos_int_neg5_badInt`)**: `parse_pos_int "-5"` fails closed with `#badInt`. -/
theorem parse_pos_int_neg5_badInt :
    parse_pos_int (strBytes "-5") = .badInt := by
  decide

/-- **Theorem 2e (`parse_pos_int_nondigit_badInt`)**: Any input containing a non-ASCII-digit
    byte fails closed with `#badInt`. -/
theorem parse_pos_int_nondigit_badInt (bs : List Nat)
    (hbad : ∃ b ∈ bs, isAsciiDigit b = false) :
    parse_pos_int bs = .badInt := by
  unfold parse_pos_int
  rw [parse_uint_none_of_non_digit bs hbad]

/-- **Theorem 2f (`parse_pos_int_zero_val_badInt`)**: Any digit string evaluating to `0`
    (such as `"0"`, `"00"`, `"000"`) fails closed with `#badInt`. -/
theorem parse_pos_int_zero_val_badInt (bs : List Nat) (hz : decVal bs = 0) :
    parse_pos_int bs = .badInt := by
  cases h : parse_pos_int bs with
  | badInt => rfl
  | ok n =>
    have ⟨_, _, hval, hn1⟩ := (parse_pos_int_iff bs n).mp h
    omega

/-! ============================================================================
    Part 3: Exact Round-Trip Bijection `parse_uint (format_uint n) = some n`
    ============================================================================ -/

/-- Tail-recursive base-10 formatter mirroring `zed/bootstrap/ddc.zed` (`ddc_int_to_dec`). -/
def formatUintStep (n : Nat) (acc : List Nat) : List Nat :=
  if h : n < 10 then
    (asciiZero + n) :: acc
  else
    formatUintStep (n / 10) ((asciiZero + n % 10) :: acc)
termination_by n
decreasing_by omega

/-- Canonical unsigned decimal formatter (`format_uint`). -/
def format_uint (n : Nat) : List Nat :=
  formatUintStep n []

/-- Canonical decimal representation: non-empty ASCII digits with no redundant leading `'0'`. -/
def isCanonicalUint (bs : List Nat) : Prop :=
  bs ≠ [] ∧ allAsciiDigits bs ∧ (bs.length = 1 ∨ bs.head? ≠ some asciiZero)

theorem formatUintStep_eq_append (n : Nat) (acc : List Nat) :
    formatUintStep n acc = formatUintStep n [] ++ acc := by
  induction n using Nat.strongRecOn generalizing acc with
  | ind n ih =>
    unfold formatUintStep
    by_cases h : n < 10
    · simp [h]
    · simp only [h, ↓reduceDIte]
      have hdiv : n / 10 < n := by omega
      rw [ih (n / 10) hdiv ((asciiZero + n % 10) :: acc)]
      rw [ih (n / 10) hdiv [asciiZero + n % 10]]
      simp [List.append_assoc]

theorem formatUintStep_nonempty (n : Nat) (acc : List Nat) :
    formatUintStep n acc ≠ [] := by
  induction n using Nat.strongRecOn generalizing acc with
  | ind n ih =>
    unfold formatUintStep
    by_cases h : n < 10
    · simp [h]
    · simp only [h, ↓reduceDIte]
      exact ih (n / 10) (by omega) _

theorem format_uint_nonempty (n : Nat) : format_uint n ≠ [] :=
  formatUintStep_nonempty n []

theorem formatUintStep_allDigits (n : Nat) (acc : List Nat) (hacc : allAsciiDigits acc) :
    allAsciiDigits (formatUintStep n acc) := by
  induction n using Nat.strongRecOn generalizing acc with
  | ind n ih =>
    unfold formatUintStep
    by_cases h : n < 10
    · simp only [h, ↓reduceDIte]
      intro b hb
      cases List.mem_cons.mp hb with
      | inl hbe => subst hbe; exact asciiZero_add_digit_isDigit h
      | inr hbr => exact hacc b hbr
    · simp only [h, ↓reduceDIte]
      apply ih (n / 10) (by omega)
      intro b hb
      cases List.mem_cons.mp hb with
      | inl hbe =>
        subst hbe
        exact asciiZero_add_digit_isDigit (Nat.mod_lt n (by omega))
      | inr hbr => exact hacc b hbr

theorem format_uint_allDigits (n : Nat) : allAsciiDigits (format_uint n) :=
  formatUintStep_allDigits n [] (fun _ h => absurd h List.not_mem_nil)

theorem format_uint_decVal (n : Nat) : decVal (format_uint n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold format_uint formatUintStep
    by_cases h : n < 10
    · simp only [h, ↓reduceDIte]
      rw [decVal_singleton, digitVal_asciiZero_add]
    · simp only [h, ↓reduceDIte]
      rw [formatUintStep_eq_append (n / 10) [asciiZero + n % 10]]
      rw [decVal_snoc]
      have hih : decVal (format_uint (n / 10)) = n / 10 := ih (n / 10) (by omega)
      unfold format_uint at hih
      rw [hih, digitVal_asciiZero_add]
      omega

/-- **Theorem 3 (`parse_uint_format_uint_roundtrip`)**: Exact right-inverse round-trip
    `parse_uint (format_uint n) = some n` for every `n : Nat`. -/
theorem parse_uint_format_uint_roundtrip (n : Nat) :
    parse_uint (format_uint n) = some n := by
  rw [parse_uint_iff]
  exact ⟨format_uint_nonempty n, format_uint_allDigits n, format_uint_decVal n⟩

/-- **Theorem 3a (`format_uint_injective`)**: `format_uint` is injective on `Nat`. -/
theorem format_uint_injective (m n : Nat) (h : format_uint m = format_uint n) : m = n := by
  have hm := parse_uint_format_uint_roundtrip m
  have hn := parse_uint_format_uint_roundtrip n
  rw [h, hn] at hm
  exact Option.some.inj hm.symm

theorem format_uint_head_ne_zero_of_pos (n : Nat) (hpos : n > 0) :
    (format_uint n).head? ≠ some asciiZero := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold format_uint formatUintStep
    by_cases h : n < 10
    · simp only [h, ↓reduceDIte, List.head?_cons]
      intro heq
      have hval : asciiZero + n = asciiZero := Option.some.inj heq
      omega
    · simp only [h, ↓reduceDIte]
      rw [formatUintStep_eq_append (n / 10) [asciiZero + n % 10]]
      have hne : formatUintStep (n / 10) [] ≠ [] := formatUintStep_nonempty (n / 10) []
      have hhead : (formatUintStep (n / 10) [] ++ [asciiZero + n % 10]).head? =
          (formatUintStep (n / 10) []).head? := by
        cases hxs : formatUintStep (n / 10) [] with
        | nil => exact absurd hxs hne
        | cons x xs => rfl
      rw [hhead]
      exact ih (n / 10) (by omega) (by omega)

/-- **Theorem 3b (`format_uint_isCanonical`)**: `format_uint n` always produces a
    canonical ASCII decimal representation (no redundant leading `'0'`). -/
theorem format_uint_isCanonical (n : Nat) : isCanonicalUint (format_uint n) := by
  refine ⟨format_uint_nonempty n, format_uint_allDigits n, ?_⟩
  cases n with
  | zero =>
    left
    unfold format_uint formatUintStep
    simp
  | succ k =>
    right
    exact format_uint_head_ne_zero_of_pos (k + 1) (Nat.succ_pos k)

theorem decVal_pos_of_head_ne_zero (bs : List Nat) (hne : bs ≠ [])
    (hall : allAsciiDigits bs) (hhead : bs.head? ≠ some asciiZero) :
    decVal bs ≥ 1 := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b rest =>
    have hb : isAsciiDigit b = true := hall b List.mem_cons_self
    have hbne : b ≠ asciiZero := by
      intro heq
      apply hhead
      simp [heq]
    have hdv : digitVal b ≥ 1 := by
      rw [isAsciiDigit_iff] at hb
      unfold digitVal asciiZero asciiNine at *
      omega
    have hpow : 10 ^ rest.length ≥ 1 := Nat.one_le_pow _ _ (by omega)
    rw [decVal_cons, decValLoop_eq]
    have hmul : digitVal b * 10 ^ rest.length ≥ 1 := Nat.mul_pos hdv hpow
    omega

theorem format_uint_decVal_canonical (bs : List Nat) (hcan : isCanonicalUint bs) :
    format_uint (decVal bs) = bs := by
  induction hn : bs.length using Nat.strongRecOn generalizing bs with
  | ind len ih =>
    rcases hcan with ⟨hne, hall, hlead⟩
    cases hrev : bs.reverse with
    | nil =>
      have : bs = [] := List.reverse_eq_nil_iff.mp hrev
      exact absurd this hne
    | cons last rxs =>
      have hbs : bs = rxs.reverse ++ [last] := by
        have := congrArg List.reverse hrev
        simpa using this
      cases hrxs : rxs.reverse with
      | nil =>
        rw [hrxs, List.nil_append] at hbs
        subst hbs
        have hlast : isAsciiDigit last = true := hall last List.mem_cons_self
        have hdlt : digitVal last < 10 := digitVal_lt_ten hlast
        rw [decVal_singleton]
        unfold format_uint formatUintStep
        simp only [hdlt, ↓reduceDIte]
        rw [asciiZero_add_digitVal hlast]
      | cons x xs =>
        rw [hrxs] at hbs
        let pfx := x :: xs
        have hpfx_eq : bs = pfx ++ [last] := hbs
        have hpfx_ne : pfx ≠ [] := List.cons_ne_nil x xs
        have hpfx_all : allAsciiDigits pfx := by
          intro b hb
          apply hall b
          rw [hpfx_eq]
          exact List.mem_append_left [last] hb
        have hlast_dig : isAsciiDigit last = true := by
          apply hall last
          rw [hpfx_eq]
          exact List.mem_append_right pfx List.mem_cons_self
        have hbs_len_gt_1 : bs.length ≠ 1 := by
          rw [hpfx_eq, List.length_append]
          simp [pfx]
        have hhead_ne : bs.head? ≠ some asciiZero := by
          cases hlead with
          | inl h1 => exact absurd h1 hbs_len_gt_1
          | inr hne0 => exact hne0
        have hpfx_head_ne : pfx.head? ≠ some asciiZero := by
          rw [hpfx_eq] at hhead_ne
          simpa [pfx] using hhead_ne
        have hpfx_pos : decVal pfx ≥ 1 :=
          decVal_pos_of_head_ne_zero pfx hpfx_ne hpfx_all hpfx_head_ne
        have hlast_lt : digitVal last < 10 := digitVal_lt_ten hlast_dig
        have hval : decVal bs = decVal pfx * 10 + digitVal last := by
          rw [hpfx_eq]
          exact decVal_snoc pfx last
        have hge10 : ¬ (decVal bs < 10) := by omega
        have hdiv : decVal bs / 10 = decVal pfx := by omega
        have hmod : decVal bs % 10 = digitVal last := by omega
        have hpfx_len : pfx.length < len := by
          rw [← hn, hpfx_eq, List.length_append]
          simp
        have hpfx_can : isCanonicalUint pfx :=
          ⟨hpfx_ne, hpfx_all, Or.inr hpfx_head_ne⟩
        have hih : format_uint (decVal pfx) = pfx :=
          ih pfx.length hpfx_len pfx hpfx_can rfl
        unfold format_uint formatUintStep
        simp only [hge10, ↓reduceDIte, hdiv, hmod]
        rw [formatUintStep_eq_append (decVal pfx) [asciiZero + digitVal last]]
        unfold format_uint at hih
        rw [hih, asciiZero_add_digitVal hlast_dig, hpfx_eq]

/-- **Theorem 3c (`format_uint_parse_uint_canonical_left_inv`)**: Left-inverse property
    on canonical ASCII decimal strings: if `bs` is canonical and `parse_uint bs = some n`,
    then `format_uint n = bs`. -/
theorem format_uint_parse_uint_canonical_left_inv (bs : List Nat) (n : Nat)
    (hcan : isCanonicalUint bs) (hp : parse_uint bs = some n) :
    format_uint n = bs := by
  have ⟨_, _, hval⟩ := (parse_uint_iff bs n).mp hp
  rw [← hval]
  exact format_uint_decVal_canonical bs hcan

/-- **Theorem 3d (`parse_uint_format_uint_bijection`)**: Exact bijection between `Nat`
    and canonical ASCII decimal byte strings (`isCanonicalUint`). -/
theorem parse_uint_format_uint_bijection :
    (∀ n : Nat, parse_uint (format_uint n) = some n ∧ isCanonicalUint (format_uint n)) ∧
    (∀ bs : List Nat, ∀ n : Nat, isCanonicalUint bs → parse_uint bs = some n → format_uint n = bs) :=
  ⟨fun n => ⟨parse_uint_format_uint_roundtrip n, format_uint_isCanonical n⟩,
   fun bs n hcan hp => format_uint_parse_uint_canonical_left_inv bs n hcan hp⟩

/-! ============================================================================
    Part 4: Signed `parse_int` & Bounded `parse_port` (`1 ≤ n ≤ 65535`)
    ============================================================================ -/

/-- Strict signed ASCII decimal parser (`parse_int`): accepts either non-empty ASCII
    digits or `'-'` followed by non-empty ASCII digits; fails closed with `#badInt`. -/
def parse_int : List Nat → ParseRes Int
  | [] => .badInt
  | b :: rest =>
    if b = asciiMinus then
      match parse_uint rest with
      | some n => .ok (-(Int.ofNat n))
      | none => .badInt
    else
      match parse_uint (b :: rest) with
      | some n => .ok (Int.ofNat n)
      | none => .badInt

theorem parse_int_nil : parse_int [] = .badInt := rfl

theorem parse_int_cons (b : Nat) (rest : List Nat) :
    parse_int (b :: rest) =
      if b = asciiMinus then
        match parse_uint rest with
        | some n => .ok (-(Int.ofNat n))
        | none => .badInt
      else
        match parse_uint (b :: rest) with
        | some n => .ok (Int.ofNat n)
        | none => .badInt := rfl

/-- Canonical signed decimal formatter (`format_int`). -/
def format_int (z : Int) : List Nat :=
  match z with
  | Int.ofNat n => format_uint n
  | Int.negSucc k => asciiMinus :: format_uint (k + 1)

/-- **Theorem 4 (`parse_int_iff`)**: Exact characterization of `parse_int`. -/
theorem parse_int_iff (bs : List Nat) (z : Int) :
    parse_int bs = .ok z ↔
      (∃ n : Nat, parse_uint bs = some n ∧ z = Int.ofNat n) ∨
      (∃ rest : List Nat, ∃ n : Nat,
        bs = asciiMinus :: rest ∧ parse_uint rest = some n ∧ z = -(Int.ofNat n)) := by
  cases bs with
  | nil =>
    rw [parse_int_nil, parse_uint_nil]
    simp
  | cons b rest =>
    rw [parse_int_cons]
    by_cases hmin : b = asciiMinus
    · simp only [hmin, ↓reduceIte]
      have hpu_none : parse_uint (asciiMinus :: rest) = none := by
        rw [parse_uint_cons]
        have hf : isAsciiDigit asciiMinus = false := by decide
        simp [hf]
      cases h : parse_uint rest with
      | none =>
        simp [hpu_none, h]
      | some m =>
        simp only []
        constructor
        · intro hk
          cases hk
          right
          exact ⟨rest, m, rfl, h, rfl⟩
        · intro hor
          cases hor with
          | inl hpos =>
            rcases hpos with ⟨_, hp, _⟩
            rw [hpu_none] at hp
            contradiction
          | inr hneg =>
            rcases hneg with ⟨rest', n, heq, hp, hz⟩
            have hreq : rest = rest' := (List.cons.inj heq).2
            subst hreq
            rw [h] at hp
            cases hp
            rw [hz]
    · simp only [hmin, ↓reduceIte]
      cases h : parse_uint (b :: rest) with
      | none =>
        simp only []
        constructor
        · intro hk; contradiction
        · intro hor
          cases hor with
          | inl hpos =>
            rcases hpos with ⟨_, hp, _⟩
            contradiction
          | inr hneg =>
            rcases hneg with ⟨_, _, heq, _, _⟩
            exact absurd (List.cons.inj heq).1 hmin
      | some m =>
        simp only []
        constructor
        · intro hk
          cases hk
          left
          exact ⟨m, rfl, rfl⟩
        · intro hor
          cases hor with
          | inl hpos =>
            rcases hpos with ⟨n, hp, hz⟩
            cases hp
            rw [hz]
          | inr hneg =>
            rcases hneg with ⟨_, _, heq, _, _⟩
            exact absurd (List.cons.inj heq).1 hmin

/-- **Theorem 4a (`parse_int_format_int_roundtrip`)**: Exact round-trip
    `parse_int (format_int z) = .ok z` for all `z : Int`. -/
theorem parse_int_format_int_roundtrip (z : Int) :
    parse_int (format_int z) = .ok z := by
  cases z with
  | ofNat n =>
    simp only [format_int]
    have hne := format_uint_nonempty n
    have hall := format_uint_allDigits n
    have hrt := parse_uint_format_uint_roundtrip n
    cases hfmt : format_uint n with
    | nil => exact absurd hfmt hne
    | cons b rest =>
      have hbd : isAsciiDigit b = true := hall b (by rw [hfmt]; exact List.mem_cons_self)
      have hbne : b ≠ asciiMinus := by
        rw [isAsciiDigit_iff] at hbd
        unfold asciiMinus asciiZero asciiNine at *
        omega
      rw [parse_int_cons]
      simp only [hbne, ↓reduceIte]
      rw [← hfmt, hrt]
  | negSucc k =>
    simp only [format_int]
    rw [parse_int_cons]
    simp only [↓reduceIte, parse_uint_format_uint_roundtrip (k + 1)]
    rfl

theorem parse_int_empty_badInt : parse_int (strBytes "") = .badInt := by decide
theorem parse_int_lone_minus_badInt : parse_int (strBytes "-") = .badInt := by decide
theorem parse_int_double_minus_badInt : parse_int (strBytes "--5") = .badInt := by decide

/-- Bounded unsigned decimal accumulation loop mirroring `zed/lib/net/url_http_parse.zed`
    `parse_uint_range`, enforcing the pre-multiply cap guard `acc ≤ (maxVal - d) / 10`. -/
def parseUintBoundedLoop (acc maxVal : Nat) : List Nat → Option Nat
  | [] => some acc
  | b :: rest =>
    if isAsciiDigit b then
      let d := digitVal b
      if d ≤ maxVal ∧ acc ≤ (maxVal - d) / 10 then
        parseUintBoundedLoop (acc * 10 + d) maxVal rest
      else
        none
    else
      none

theorem parseUintBoundedLoop_nil (acc maxVal : Nat) :
    parseUintBoundedLoop acc maxVal [] = some acc := rfl

theorem parseUintBoundedLoop_cons (acc maxVal b : Nat) (rest : List Nat) :
    parseUintBoundedLoop acc maxVal (b :: rest) =
      if isAsciiDigit b then
        let d := digitVal b
        if d ≤ maxVal ∧ acc ≤ (maxVal - d) / 10 then
          parseUintBoundedLoop (acc * 10 + d) maxVal rest
        else
          none
      else
        none := rfl

/-- Bounded unsigned ASCII decimal parser (`0..=maxVal`) with pre-multiply overflow guard. -/
def parse_uint_bounded (bs : List Nat) (maxVal : Nat) : Option Nat :=
  match bs with
  | [] => none
  | b :: rest =>
    if isAsciiDigit b then
      let d := digitVal b
      if d ≤ maxVal then
        parseUintBoundedLoop d maxVal rest
      else
        none
    else
      none

/-- Standard-library TCP/UDP port parser (`1..=65535`), failing closed with `#badInt`. -/
def parse_port (bs : List Nat) : ParseRes Nat :=
  match parse_uint_bounded bs maxPort with
  | some n => if n ≥ 1 then .ok n else .badInt
  | none => .badInt

theorem decValLoop_ge_acc (acc : Nat) (bs : List Nat) :
    acc ≤ decValLoop acc bs := by
  rw [decValLoop_eq]
  have hpow : 10 ^ bs.length ≥ 1 := Nat.one_le_pow _ _ (by omega)
  have hmul : acc ≤ acc * 10 ^ bs.length := Nat.le_mul_of_pos_right acc hpow
  omega

theorem parseUintBoundedLoop_iff (acc maxVal : Nat) (hacc : acc ≤ maxVal)
    (bs : List Nat) (n : Nat) :
    parseUintBoundedLoop acc maxVal bs = some n ↔
      parseUintLoop acc bs = some n ∧ n ≤ maxVal := by
  induction bs generalizing acc with
  | nil =>
    rw [parseUintBoundedLoop_nil, parseUintLoop_nil]
    constructor
    · intro h
      cases h
      exact ⟨rfl, hacc⟩
    · rintro ⟨hp, _⟩
      exact hp
  | cons b rest ih =>
    rw [parseUintBoundedLoop_cons, parseUintLoop_cons]
    by_cases hdig : isAsciiDigit b = true
    · simp only [hdig, ↓reduceIte]
      have hguard_iff : (digitVal b ≤ maxVal ∧ acc ≤ (maxVal - digitVal b) / 10) ↔
          acc * 10 + digitVal b ≤ maxVal := by
        omega
      by_cases hstep : digitVal b ≤ maxVal ∧ acc ≤ (maxVal - digitVal b) / 10
      · simp only [hstep]
        exact ih (acc * 10 + digitVal b) (hguard_iff.mp hstep)
      · simp only [hstep]
        have hgt : acc * 10 + digitVal b > maxVal := by omega
        constructor
        · intro hk; contradiction
        · rintro ⟨hp, hle⟩
          have ⟨_, hval⟩ := (parseUintLoop_iff (acc * 10 + digitVal b) rest n).mp hp
          have hge := decValLoop_ge_acc (acc * 10 + digitVal b) rest
          omega
    · simp only [hdig]
      simp

/-- **Theorem 5 (`parse_uint_bounded_iff`)**: The pre-multiply cap guard
    `acc ≤ (maxVal - d) / 10` is both sound and complete with respect to
    `parse_uint bs = some n ∧ n ≤ maxVal`. -/
theorem parse_uint_bounded_iff (bs : List Nat) (maxVal n : Nat) :
    parse_uint_bounded bs maxVal = some n ↔ parse_uint bs = some n ∧ n ≤ maxVal := by
  cases bs with
  | nil =>
    simp [parse_uint_bounded, parse_uint_nil]
  | cons b rest =>
    unfold parse_uint_bounded
    rw [parse_uint_cons]
    by_cases hdig : isAsciiDigit b = true
    · simp only [hdig, ↓reduceIte]
      by_cases hdle : digitVal b ≤ maxVal
      · simp only [hdle, ↓reduceIte]
        exact parseUintBoundedLoop_iff (digitVal b) maxVal hdle rest n
      · simp only [hdle, ↓reduceIte]
        constructor
        · intro hk; contradiction
        · rintro ⟨hp, hle⟩
          have ⟨_, hval⟩ := (parseUintLoop_iff (digitVal b) rest n).mp hp
          have hge := decValLoop_ge_acc (digitVal b) rest
          omega
    · simp only [hdig]
      simp

/-- **Theorem 5a (`parse_port_iff`)**: `parse_port bs = .ok n` iff `bs` is a non-empty
    ASCII decimal digit string whose value `n` satisfies `1 ≤ n ≤ 65535`. -/
theorem parse_port_iff (bs : List Nat) (n : Nat) :
    parse_port bs = .ok n ↔
      bs ≠ [] ∧ allAsciiDigits bs ∧ decVal bs = n ∧ 1 ≤ n ∧ n ≤ 65535 := by
  unfold parse_port
  cases h : parse_uint_bounded bs maxPort with
  | none =>
    simp only []
    constructor
    · intro hk; contradiction
    · rintro ⟨hne, hall, hval, _, hle⟩
      have hpu : parse_uint bs = some n := (parse_uint_iff bs n).mpr ⟨hne, hall, hval⟩
      have hpb : parse_uint_bounded bs maxPort = some n :=
        (parse_uint_bounded_iff bs maxPort n).mpr ⟨hpu, hle⟩
      rw [h] at hpb
      contradiction
  | some m =>
    simp only []
    by_cases hm : m ≥ 1
    · simp only [hm, ↓reduceIte]
      constructor
      · intro hk
        cases hk
        have ⟨hpu, hle⟩ := (parse_uint_bounded_iff bs maxPort n).mp h
        have ⟨hne, hall, hval⟩ := (parse_uint_iff bs n).mp hpu
        exact ⟨hne, hall, hval, hm, hle⟩
      · rintro ⟨hne, hall, hval, _, hle⟩
        have hpu : parse_uint bs = some n := (parse_uint_iff bs n).mpr ⟨hne, hall, hval⟩
        have hpb : parse_uint_bounded bs maxPort = some n :=
          (parse_uint_bounded_iff bs maxPort n).mpr ⟨hpu, hle⟩
        rw [h] at hpb
        cases hpb
        rfl
    · simp only [hm, ↓reduceIte]
      constructor
      · intro hk; contradiction
      · rintro ⟨hne, hall, hval, hn1, hle⟩
        have hpu : parse_uint bs = some n := (parse_uint_iff bs n).mpr ⟨hne, hall, hval⟩
        have hpb : parse_uint_bounded bs maxPort = some n :=
          (parse_uint_bounded_iff bs maxPort n).mpr ⟨hpu, hle⟩
        rw [h] at hpb
        cases hpb
        exact absurd hn1 hm

/-- **Theorem 5b (`parse_port_domain`)**: Every successful `parse_port` result satisfies
    `1 ≤ n ≤ 65535`. -/
theorem parse_port_domain (bs : List Nat) (n : Nat)
    (h : parse_port bs = .ok n) : 1 ≤ n ∧ n ≤ 65535 :=
  ((parse_port_iff bs n).mp h).2.2.2

theorem parse_port_zero_badInt : parse_port (strBytes "0") = .badInt := by decide
theorem parse_port_overflow_65536_badInt : parse_port (strBytes "65536") = .badInt := by decide
theorem parse_port_min_ok : parse_port (strBytes "1") = .ok 1 := by decide
theorem parse_port_max_ok : parse_port (strBytes "65535") = .ok 65535 := by decide

/-! ============================================================================
    Part 5: Fail-Closed Negative Controls
    ============================================================================ -/

/-- Buggy port accumulator loop that wraps modulo `65536` without a cap check. -/
def buggyParsePortWrapLoop (acc : Nat) : List Nat → Option Nat
  | [] => some acc
  | b :: rest =>
    if isAsciiDigit b then
      buggyParsePortWrapLoop ((acc * 10 + digitVal b) % 65536) rest
    else
      none

/-- Buggy port parser that omits the pre-multiply cap check and wraps modulo `65536`. -/
def buggyParsePortWrap : List Nat → ParseRes Nat
  | [] => .badInt
  | b :: rest =>
    if isAsciiDigit b then
      match buggyParsePortWrapLoop (digitVal b) rest with
      | some n => if n ≥ 1 then .ok n else .badInt
      | none => .badInt
    else
      .badInt

/-- **Negative Control 1 (`neg_overflow_wrap_without_cap_check_unsound`)**:
    Omitting the cap check and wrapping modulo `2^16` causes `"65616"` (`65536 + 80`)
    to silently alias valid HTTP port `80` instead of failing closed with `#badInt`,
    violating port-parsing soundness. -/
theorem neg_overflow_wrap_without_cap_check_unsound :
    decVal (strBytes "65616") = 65616 ∧
    parse_port (strBytes "65616") = .badInt ∧
    buggyParsePortWrap (strBytes "65616") = .ok 80 ∧
    ¬ (∀ bs n, buggyParsePortWrap bs = .ok n → decVal bs = n ∧ 1 ≤ n ∧ n ≤ 65535) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro hspec
  have h80 : buggyParsePortWrap (strBytes "65616") = .ok 80 := by decide
  have ⟨hval, _, _⟩ := hspec (strBytes "65616") 80 h80
  have hreal : decVal (strBytes "65616") = 65616 := by decide
  omega

/-- Buggy prefix-only accumulator that stops at the first non-digit (accepting trailing garbage). -/
def buggyParsePrefixLoop (acc : Nat) : List Nat → Nat
  | [] => acc
  | b :: rest =>
    if isAsciiDigit b then
      buggyParsePrefixLoop (acc * 10 + digitVal b) rest
    else
      acc

/-- Buggy `parse_pos_int` that accepts trailing garbage after an initial digit prefix. -/
def buggyParsePosIntTrailing : List Nat → ParseRes Nat
  | [] => .badInt
  | b :: rest =>
    if isAsciiDigit b then
      let n := buggyParsePrefixLoop (digitVal b) rest
      if n ≥ 1 then .ok n else .badInt
    else
      .badInt

/-- **Negative Control 2a (`neg_trailing_garbage_unsound`)**:
    Stopping at the first non-digit (like unchecked `atoi`) accepts `"42abc"` as `.ok 42`,
    whereas `parse_pos_int` fails closed with `#badInt` because `'a'` is not a decimal digit. -/
theorem neg_trailing_garbage_unsound :
    parse_pos_int (strBytes "42abc") = .badInt ∧
    buggyParsePosIntTrailing (strBytes "42abc") = .ok 42 ∧
    ¬ allAsciiDigits (strBytes "42abc") ∧
    ¬ (∀ bs n, buggyParsePosIntTrailing bs = .ok n →
        bs ≠ [] ∧ allAsciiDigits bs ∧ decVal bs = n ∧ n ≥ 1) := by
  have hnotall : ¬ allAsciiDigits (strBytes "42abc") := by
    intro hall
    have hmem : 97 ∈ strBytes "42abc" := by decide
    have hd : isAsciiDigit 97 = true := hall 97 hmem
    have hf : isAsciiDigit 97 = false := by decide
    rw [hd] at hf
    contradiction
  refine ⟨by decide, by decide, hnotall, ?_⟩
  intro hspec
  have h42 : buggyParsePosIntTrailing (strBytes "42abc") = .ok 42 := by decide
  exact hnotall (hspec (strBytes "42abc") 42 h42).2.1

/-- Buggy parser that skips leading non-digit garbage before parsing digits. -/
def buggyParsePosIntLeading : List Nat → ParseRes Nat
  | [] => .badInt
  | b :: rest =>
    if isAsciiDigit b then
      parse_pos_int (b :: rest)
    else
      buggyParsePosIntLeading rest

/-- **Negative Control 2b (`neg_leading_garbage_unsound`)**:
    Skipping leading non-digit bytes accepts `" 42"` as `.ok 42`, whereas `parse_pos_int`
    fails closed with `#badInt` because `' '` (32) is not a decimal digit. -/
theorem neg_leading_garbage_unsound :
    parse_pos_int (strBytes " 42") = .badInt ∧
    buggyParsePosIntLeading (strBytes " 42") = .ok 42 ∧
    ¬ allAsciiDigits (strBytes " 42") ∧
    ¬ (∀ bs n, buggyParsePosIntLeading bs = .ok n →
        bs ≠ [] ∧ allAsciiDigits bs ∧ decVal bs = n ∧ n ≥ 1) := by
  have hnotall : ¬ allAsciiDigits (strBytes " 42") := by
    intro hall
    have hmem : 32 ∈ strBytes " 42" := by decide
    have hd : isAsciiDigit 32 = true := hall 32 hmem
    have hf : isAsciiDigit 32 = false := by decide
    rw [hd] at hf
    contradiction
  refine ⟨by decide, by decide, hnotall, ?_⟩
  intro hspec
  have h42 : buggyParsePosIntLeading (strBytes " 42") = .ok 42 := by decide
  exact hnotall (hspec (strBytes " 42") 42 h42).2.1

/-! ============================================================================
    Axiom Verification (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.ParseNumDomainSound.parse_uint_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.parse_uint_iff

/--
info: 'ZedVerify.ParseNumDomainSound.parse_uint_none_of_empty' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.parse_uint_none_of_empty

/--
info: 'ZedVerify.ParseNumDomainSound.parse_uint_none_of_non_digit' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.parse_uint_none_of_non_digit

/--
info: 'ZedVerify.ParseNumDomainSound.parse_pos_int_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.parse_pos_int_iff

/--
info: 'ZedVerify.ParseNumDomainSound.parse_pos_int_domain_ge_one' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.parse_pos_int_domain_ge_one

/--
info: 'ZedVerify.ParseNumDomainSound.parse_pos_int_empty_badInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.parse_pos_int_empty_badInt

/--
info: 'ZedVerify.ParseNumDomainSound.parse_pos_int_zero_badInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.parse_pos_int_zero_badInt

/--
info: 'ZedVerify.ParseNumDomainSound.parse_pos_int_neg5_badInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.parse_pos_int_neg5_badInt

/--
info: 'ZedVerify.ParseNumDomainSound.parse_pos_int_nondigit_badInt' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.parse_pos_int_nondigit_badInt

/--
info: 'ZedVerify.ParseNumDomainSound.parse_pos_int_zero_val_badInt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.parse_pos_int_zero_val_badInt

/--
info: 'ZedVerify.ParseNumDomainSound.parse_uint_format_uint_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.parse_uint_format_uint_roundtrip

/--
info: 'ZedVerify.ParseNumDomainSound.format_uint_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.format_uint_injective

/--
info: 'ZedVerify.ParseNumDomainSound.format_uint_isCanonical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.format_uint_isCanonical

/--
info: 'ZedVerify.ParseNumDomainSound.format_uint_parse_uint_canonical_left_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.format_uint_parse_uint_canonical_left_inv

/--
info: 'ZedVerify.ParseNumDomainSound.parse_uint_format_uint_bijection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.parse_uint_format_uint_bijection

/--
info: 'ZedVerify.ParseNumDomainSound.parse_int_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.parse_int_iff

/--
info: 'ZedVerify.ParseNumDomainSound.parse_int_format_int_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.parse_int_format_int_roundtrip

/--
info: 'ZedVerify.ParseNumDomainSound.parse_int_empty_badInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.parse_int_empty_badInt

/--
info: 'ZedVerify.ParseNumDomainSound.parse_int_lone_minus_badInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.parse_int_lone_minus_badInt

/--
info: 'ZedVerify.ParseNumDomainSound.parse_int_double_minus_badInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.parse_int_double_minus_badInt

/--
info: 'ZedVerify.ParseNumDomainSound.parse_uint_bounded_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.parse_uint_bounded_iff

/--
info: 'ZedVerify.ParseNumDomainSound.parse_port_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.parse_port_iff

/--
info: 'ZedVerify.ParseNumDomainSound.parse_port_domain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.parse_port_domain

/--
info: 'ZedVerify.ParseNumDomainSound.parse_port_zero_badInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.parse_port_zero_badInt

/--
info: 'ZedVerify.ParseNumDomainSound.parse_port_overflow_65536_badInt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.parse_port_overflow_65536_badInt

/--
info: 'ZedVerify.ParseNumDomainSound.parse_port_min_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.parse_port_min_ok

/--
info: 'ZedVerify.ParseNumDomainSound.parse_port_max_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.parse_port_max_ok

/--
info: 'ZedVerify.ParseNumDomainSound.neg_overflow_wrap_without_cap_check_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.neg_overflow_wrap_without_cap_check_unsound

/--
info: 'ZedVerify.ParseNumDomainSound.neg_trailing_garbage_unsound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.neg_trailing_garbage_unsound

/--
info: 'ZedVerify.ParseNumDomainSound.neg_leading_garbage_unsound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ParseNumDomainSound.neg_leading_garbage_unsound

end ZedVerify.ParseNumDomainSound
