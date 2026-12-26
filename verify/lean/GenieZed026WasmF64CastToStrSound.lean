/-
  Wave 66 — Zero-Trust Soundness of Wasm32 `$cast_to_str` Formatting Across
  `Str` / `Bool` / `Unit` / `Int` / `F64` / `F32` Runtime Tags Without Unreachable Traps (ZED-026)
  (`verify/lean/GenieZed026WasmF64CastToStrSound.lean`).

  Standalone, zero-trust Lean 4.36.0 proof (pure `Init` only; zero Mathlib; zero
  `sorry`/`admit`/`axiom`/`unsafe`/`implemented_by`/`partial`/`native_decide`):
  - Models Wasm32 `br_table` tag dispatch (`0..5`), IEEE-754 `F64`/`F32` canonical values
    (`NaN`, `+Inf`, `-Inf`, `+0.0`, `-0.0`, finite decimals), linear-memory UTF-8/ASCII buffer
    emission, and both ZED-026 sound and pre-ZED-026 legacy `$cast_to_str`.
  - Proves bijective tag encoding, totality & trap-freedom (`≠ .trapUnreachable`, `≠ .trapOob`),
    string idempotence, scalar non-emptiness & ASCII/UTF-8 validity, exact round-trip parsing across
    all 6 runtime tags (`Str`, `Bool`, `Unit`, `Int`, `F64`, `F32`), linear-memory bounds safety,
    executable counterexample refutations (`CE1`–`CE7`), and `#guard_msgs` axiom audits.
-/
namespace ZedWasm026

/-! ## 1. Wasm32 Runtime Tags, Execution Outcomes & IEEE-754 Float Value Model -/
inductive RuntimeTag where | str | bool | unit | int | f64 | f32 deriving DecidableEq, Repr
def RuntimeTag.toCode : RuntimeTag → Nat
  | .str => 0 | .bool => 1 | .unit => 2 | .int => 3 | .f64 => 4 | .f32 => 5
def RuntimeTag.ofCode? : Nat → Option RuntimeTag
  | 0 => some .str | 1 => some .bool | 2 => some .unit
  | 3 => some .int | 4 => some .f64  | 5 => some .f32 | _ => none
inductive WasmResult (α : Type) where | ok (val : α) | trapUnreachable | trapOob
  deriving DecidableEq, Repr
abbrev DecDigit := Fin 10
inductive FloatVal where
  | nan | posInf | negInf | zero (neg : Bool)
  | finite (neg : Bool) (whole : Nat) (frac : List DecDigit)
  deriving DecidableEq, Repr
/-- Canonical invariant: finite decimals have non-empty fractional digits and do not alias `±0.0`. -/
def FloatVal.Canonical : FloatVal → Prop
  | .nan | .posInf | .negInf | .zero _ => True
  | .finite _ whole frac => frac ≠ [] ∧ ¬ (whole = 0 ∧ frac = [⟨0, by decide⟩])
inductive TaggedVal where
  | str (cs : List Char) | bool (b : Bool) | unit
  | int (n : Int) | f64 (v : FloatVal) | f32 (v : FloatVal)
  deriving DecidableEq, Repr
def TaggedVal.tag : TaggedVal → RuntimeTag
  | .str _ => .str | .bool _ => .bool | .unit => .unit
  | .int _ => .int | .f64 _  => .f64  | .f32 _ => .f32
def TaggedVal.Canonical : TaggedVal → Prop
  | .f64 v | .f32 v => v.Canonical | _ => True

/-! ## 2. Structurally Recursive Decimal Formatting & Parsing (`Nat`, `Int`, `FloatVal`) -/
def digitToChar (d : DecDigit) : Char :=
  match d.val with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'
def charToDigit? : Char → Option DecDigit
  | '0' => some ⟨0, by decide⟩ | '1' => some ⟨1, by decide⟩ | '2' => some ⟨2, by decide⟩
  | '3' => some ⟨3, by decide⟩ | '4' => some ⟨4, by decide⟩ | '5' => some ⟨5, by decide⟩
  | '6' => some ⟨6, by decide⟩ | '7' => some ⟨7, by decide⟩ | '8' => some ⟨8, by decide⟩
  | '9' => some ⟨9, by decide⟩ | _   => none
def natToDigitsAux : Nat → Nat → List DecDigit → List DecDigit
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let d : DecDigit := ⟨n % 10, Nat.mod_lt n (by decide)⟩
    if n < 10 then d :: acc else natToDigitsAux fuel (n / 10) (d :: acc)
def natToDigits (n : Nat) : List DecDigit := natToDigitsAux (n + 1) n []
def digitsToNatAux (acc : Nat) : List DecDigit → Nat
  | [] => acc | d :: ds => digitsToNatAux (acc * 10 + d.val) ds
def digitsToNat (ds : List DecDigit) : Nat := digitsToNatAux 0 ds
def parseDigits : List Char → Option (List DecDigit)
  | [] => some []
  | c :: cs => match charToDigit? c, parseDigits cs with
    | some d, some ds => some (d :: ds) | _, _ => none
def formatNat (n : Nat) : List Char := (natToDigits n).map digitToChar
def formatInt : Int → List Char
  | Int.ofNat k => formatNat k | Int.negSucc k => '-' :: formatNat (k + 1)
def parseInt : List Char → Option Int
  | '-' :: rest => match parseDigits rest with
    | some (d :: ds) => let m := digitsToNat (d :: ds); if m > 0 then some (-(m : Int)) else none
    | _ => none
  | cs => match parseDigits cs with
    | some (d :: ds) => some (digitsToNat (d :: ds) : Int) | _ => none
def formatBool (b : Bool) : List Char := if b then ['t', 'r', 'u', 'e'] else ['f', 'a', 'l', 's', 'e']
def parseBool : List Char → Option Bool
  | ['t', 'r', 'u', 'e'] => some true | ['f', 'a', 'l', 's', 'e'] => some false | _ => none
def formatUnit : List Char := ['(', ')']
def parseUnit : List Char → Option Unit | ['(', ')'] => some () | _ => none
def formatFloat : FloatVal → List Char
  | .nan => ['N', 'a', 'N'] | .posInf => ['i', 'n', 'f'] | .negInf => ['-', 'i', 'n', 'f']
  | .zero false => ['0', '.', '0'] | .zero true => ['-', '0', '.', '0']
  | .finite neg w frac => (if neg then ['-'] else []) ++ formatNat w ++ ('.' :: frac.map digitToChar)
def splitOnDot : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs => if c == '.' then some ([], cs)
    else match splitOnDot cs with | some (l, r) => some (c :: l, r) | none => none
def parseFiniteBody (neg : Bool) (body : List Char) : Option FloatVal :=
  match splitOnDot body with
  | some (wCs, fCs) => match parseDigits wCs, parseDigits fCs with
    | some (wd :: wds), some (fd :: fds) => some (.finite neg (digitsToNat (wd :: wds)) (fd :: fds))
    | _, _ => none
  | none => none
def parseFloat (cs : List Char) : Option FloatVal :=
  if cs == ['N', 'a', 'N'] then some .nan
  else if cs == ['i', 'n', 'f'] then some .posInf
  else if cs == ['-', 'i', 'n', 'f'] then some .negInf
  else if cs == ['0', '.', '0'] then some (.zero false)
  else if cs == ['-', '0', '.', '0'] then some (.zero true)
  else match cs with | '-' :: rest => parseFiniteBody true rest | _ => parseFiniteBody false cs
def parseByTag : RuntimeTag → List Char → Option TaggedVal
  | .str, cs => some (.str cs) | .bool, cs => (parseBool cs).map .bool
  | .unit, cs => (parseUnit cs).map (fun _ => .unit) | .int, cs => (parseInt cs).map .int
  | .f64, cs => (parseFloat cs).map .f64 | .f32, cs => (parseFloat cs).map .f32

/-! ## 3. Wasm32 `$cast_to_str` Dispatch & Linear-Memory Emission (Sound vs Legacy) -/
/-- ZED-026 sound Wasm32 `$cast_to_str`: exhaustive over all 6 runtime tags, zero traps. -/
def castToStrWasm : TaggedVal → WasmResult (List Char)
  | .str cs => .ok cs | .bool b => .ok (formatBool b) | .unit => .ok formatUnit
  | .int n  => .ok (formatInt n) | .f64 v => .ok (formatFloat v) | .f32 v => .ok (formatFloat v)
def dispatchByCode (code : Nat) (v : TaggedVal) : WasmResult (List Char) :=
  match RuntimeTag.ofCode? code with | some _ => castToStrWasm v | none => .trapUnreachable
structure MemSlice where
  ptr : Nat
  len : Nat
  bytes : List Nat
  deriving DecidableEq, Repr
def writeStrToLinearMem (ptr memLimit : Nat) (cs : List Char) : WasmResult MemSlice :=
  if ptr + cs.length ≤ memLimit then .ok ⟨ptr, cs.length, cs.map Char.toNat⟩ else .trapOob
def castToStrLinearMem (ptr memLimit : Nat) (v : TaggedVal) : WasmResult MemSlice :=
  match castToStrWasm v with
  | .ok cs => writeStrToLinearMem ptr memLimit cs
  | .trapUnreachable => .trapUnreachable | .trapOob => .trapOob
/-- Pre-ZED-026 buggy Wasm32 `$cast_to_str`: omits `F64`/`F32` arms and hits `unreachable`. -/
def legacyCastToStrWasm : TaggedVal → WasmResult (List Char)
  | .str cs => .ok cs | .bool b => .ok (formatBool b) | .unit => .ok formatUnit
  | .int n  => .ok (formatInt n) | .f64 _ => .trapUnreachable | .f32 _ => .trapUnreachable
def buggyFormatFloatNoSpecials : FloatVal → WasmResult (List Char)
  | .nan | .posInf | .negInf => .trapUnreachable | v => .ok (formatFloat v)
def buggyFormatFloatDropNegZero : FloatVal → List Char
  | .zero true => ['0', '.', '0'] | v => formatFloat v

/-! ## 4. Base-10 Round-Trip & Character-Class Helper Lemmas -/
private theorem digitToChar_roundtrip (d : DecDigit) : charToDigit? (digitToChar d) = some d := by
  rcases d with ⟨v, hv⟩
  match v, hv with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => rfl
private theorem digitToChar_range (d : DecDigit) :
    48 ≤ (digitToChar d).toNat ∧ (digitToChar d).toNat ≤ 57 := by
  rcases d with ⟨v, hv⟩; unfold digitToChar; dsimp only
  match v with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide | _ + 10 => omega
private theorem digitToChar_ne_of_out (d : DecDigit) (c : Char)
    (h : c.toNat < 48 ∨ 57 < c.toNat) : digitToChar d ≠ c := by
  intro heq; have hr := digitToChar_range d; rw [heq] at hr; omega
private theorem parseDigits_map (ds : List DecDigit) :
    parseDigits (ds.map digitToChar) = some ds := by
  induction ds with | nil => rfl | cons d tl ih => simp [parseDigits, digitToChar_roundtrip, ih]
private theorem digitsToNatAux_shift (ds : List DecDigit) :
    ∀ acc, digitsToNatAux acc ds = acc * 10 ^ ds.length + digitsToNatAux 0 ds := by
  induction ds with
  | nil => intro acc; simp [digitsToNatAux]
  | cons d tl ih =>
    intro acc; simp only [digitsToNatAux, List.length_cons, Nat.zero_mul, Nat.zero_add]
    rw [ih (acc * 10 + d.val), ih d.val, Nat.pow_succ]
    have hmul : (acc * 10 + d.val) * 10 ^ tl.length =
        acc * (10 ^ tl.length * 10) + d.val * 10 ^ tl.length := by
      rw [Nat.add_mul, Nat.mul_comm (10 ^ tl.length) 10, Nat.mul_assoc]
    omega
private theorem natToDigitsAux_nonempty : ∀ fuel n acc, 0 < fuel →
    natToDigitsAux fuel n acc ≠ [] := by
  intro fuel; induction fuel with
  | zero => intro _ _ h; omega
  | succ f ih =>
    intro n acc _; unfold natToDigitsAux; split
    · exact List.cons_ne_nil _ _
    · by_cases hf : f = 0
      · subst hf; simp [natToDigitsAux]
      · exact ih (n / 10) _ (Nat.pos_of_ne_zero hf)
private theorem natToDigits_nonempty (n : Nat) : natToDigits n ≠ [] :=
  natToDigitsAux_nonempty (n + 1) n [] (Nat.succ_pos n)
private theorem natToDigitsAux_val : ∀ fuel n acc, n < fuel →
    digitsToNat (natToDigitsAux fuel n acc) = n * 10 ^ acc.length + digitsToNat acc := by
  intro fuel; induction fuel with
  | zero => intro n _ h; omega
  | succ f ih =>
    intro n acc hlt; unfold natToDigitsAux; split
    · next hsmall =>
      unfold digitsToNat; simp only [digitsToNatAux, Nat.zero_mul, Nat.zero_add]
      rw [digitsToNatAux_shift acc (n % 10), Nat.mod_eq_of_lt hsmall]
    · next hbig =>
      have hdiv_lt : n / 10 < f := by omega
      rw [ih (n / 10) (⟨n % 10, Nat.mod_lt n (by decide)⟩ :: acc) hdiv_lt]
      have hcons : digitsToNat (⟨n % 10, Nat.mod_lt n (by decide)⟩ :: acc) =
          (n % 10) * 10 ^ acc.length + digitsToNat acc := by
        unfold digitsToNat; simp only [digitsToNatAux, Nat.zero_mul, Nat.zero_add]
        exact digitsToNatAux_shift acc (n % 10)
      rw [hcons, List.length_cons, Nat.pow_succ]
      have hdm : n / 10 * 10 + n % 10 = n := by omega
      have hmul : n / 10 * (10 ^ acc.length * 10) + n % 10 * 10 ^ acc.length =
          (n / 10 * 10 + n % 10) * 10 ^ acc.length := by
        rw [Nat.add_mul, Nat.mul_comm (10 ^ acc.length) 10, Nat.mul_assoc]
      rw [← Nat.add_assoc, hmul, hdm]
private theorem digitsToNat_natToDigits (n : Nat) : digitsToNat (natToDigits n) = n := by
  have h := natToDigitsAux_val (n + 1) n [] (Nat.lt_succ_self n)
  simpa [natToDigits, digitsToNat, digitsToNatAux] using h
private theorem splitOnDot_digits_append (ds : List DecDigit) (rhs : List Char) :
    splitOnDot (ds.map digitToChar ++ '.' :: rhs) = some (ds.map digitToChar, rhs) := by
  induction ds with
  | nil => simp [splitOnDot]
  | cons d tl ih =>
    simp only [List.map_cons, List.cons_append, splitOnDot]
    have hne : (digitToChar d == '.') = false :=
      beq_false_of_ne (digitToChar_ne_of_out d '.' (by decide))
    simp [hne, ih]
private theorem formatNat_first_ne_minus (n : Nat) : ∀ cs, formatNat n = '-' :: cs → False := by
  intro cs heq; unfold formatNat at heq
  cases hds : natToDigits n with
  | nil => exact natToDigits_nonempty n hds
  | cons d tl => rw [hds] at heq; simp at heq; exact digitToChar_ne_of_out d '-' (by decide) heq.1
private theorem parseFiniteBody_roundtrip (neg : Bool) (w : Nat) (frac : List DecDigit)
    (hfrac : frac ≠ []) :
    parseFiniteBody neg (formatNat w ++ '.' :: frac.map digitToChar) = some (.finite neg w frac) := by
  unfold parseFiniteBody formatNat; rw [splitOnDot_digits_append]; dsimp only
  rw [parseDigits_map, parseDigits_map]
  cases hw : natToDigits w with
  | nil => exact absurd hw (natToDigits_nonempty w)
  | cons wd wds =>
    cases frac with
    | nil => exact absurd rfl hfrac
    | cons fd fds => have hval := digitsToNat_natToDigits w; rw [hw] at hval; simp [hval]

/-! ## 5. Core ZED-026 Totality, Trap-Freedom, ASCII & Round-Trip Soundness Theorems -/
/-- Theorem 1 (Bijective Wasm32 `br_table` Tag Encoding): every `RuntimeTag` round-trips. -/
theorem tag_code_roundtrip (t : RuntimeTag) : RuntimeTag.ofCode? t.toCode = some t := by
  cases t <;> rfl
/-- Theorem 2 (ZED-026 Exhaustive Totality & Trap-Freedom): `$cast_to_str` succeeds for every
    `TaggedVal` across `Str`/`Bool`/`Unit`/`Int`/`F64`/`F32` and never hits `unreachable`. -/
theorem castToStrWasm_total_no_trap (v : TaggedVal) :
    ∃ cs, castToStrWasm v = .ok cs ∧
      castToStrWasm v ≠ .trapUnreachable ∧ castToStrWasm v ≠ .trapOob := by
  cases v <;> exact ⟨_, rfl, (fun h => by cases h), (fun h => by cases h)⟩
/-- Theorem 3 (`br_table` Code Dispatch Completeness): every tag code `< 6` never traps. -/
theorem dispatchByCode_no_trap (code : Nat) (hcode : code < 6) (v : TaggedVal) :
    dispatchByCode code v = castToStrWasm v := by
  match code, hcode with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
/-- Theorem 4 (`Str` Idempotence): re-casting any `$cast_to_str` output preserves it verbatim. -/
theorem castToStrWasm_str_idempotent (v : TaggedVal) (cs : List Char)
    (_h : castToStrWasm v = .ok cs) : castToStrWasm (.str cs) = .ok cs := rfl
/-- Theorem 5 (Scalar Non-Emptiness): every non-`Str` tag formats to a non-empty string. -/
theorem castToStrWasm_scalar_nonempty (v : TaggedVal) (hne : v.tag ≠ .str) :
    ∃ cs, castToStrWasm v = .ok cs ∧ cs ≠ [] := by
  cases v with
  | str _ => exact absurd rfl hne
  | bool b => cases b <;> exact ⟨_, rfl, List.cons_ne_nil _ _⟩
  | unit => exact ⟨formatUnit, rfl, List.cons_ne_nil _ _⟩
  | int n =>
    cases n with
    | ofNat k =>
      refine ⟨formatNat k, rfl, ?_⟩
      cases h : natToDigits k with
      | nil => exact absurd h (natToDigits_nonempty k)
      | cons _ _ => simp [formatNat, h]
    | negSucc k => exact ⟨'-' :: formatNat (k + 1), rfl, List.cons_ne_nil _ _⟩
  | f64 x | f32 x =>
    cases x with
    | nan | posInf | negInf => exact ⟨_, rfl, List.cons_ne_nil _ _⟩
    | zero b => cases b <;> exact ⟨_, rfl, List.cons_ne_nil _ _⟩
    | finite neg w frac =>
      refine ⟨_, rfl, ?_⟩
      cases neg with
      | true => exact List.cons_ne_nil _ _
      | false =>
        cases h : natToDigits w with
        | nil => exact absurd h (natToDigits_nonempty w)
        | cons _ _ => simp [formatFloat, formatNat, h]
/-- Theorem 6 (Scalar ASCII / Single-Byte UTF-8 Validity): all formatted scalar chars `< 128`. -/
theorem castToStrWasm_scalar_ascii (v : TaggedVal) (hne : v.tag ≠ .str) :
    ∃ cs, castToStrWasm v = .ok cs ∧ ∀ c ∈ cs, c.toNat < 128 := by
  have hnat : ∀ k c, c ∈ formatNat k → c.toNat < 128 := by
    intro k c hc; simp only [formatNat, List.mem_map] at hc
    rcases hc with ⟨d, _, rfl⟩; have := digitToChar_range d; omega
  have hflt : ∀ x c, c ∈ formatFloat x → c.toNat < 128 := by
    intro x c hc
    cases x with
    | nan | posInf => simp [formatFloat] at hc; rcases hc with rfl | rfl | rfl <;> decide
    | negInf => simp [formatFloat] at hc; rcases hc with rfl | rfl | rfl | rfl <;> decide
    | zero b =>
      cases b <;> simp [formatFloat] at hc
      · rcases hc with rfl | rfl | rfl <;> decide
      · rcases hc with rfl | rfl | rfl | rfl <;> decide
    | finite neg w frac =>
      simp only [formatFloat, List.mem_append, List.mem_cons, List.mem_map] at hc
      rcases hc with ((hsign | hw) | rfl | ⟨d, _, rfl⟩)
      · cases neg <;> simp at hsign; subst hsign; decide
      · exact hnat w c hw
      · decide
      · have := digitToChar_range d; omega
  cases v with
  | str _ => exact absurd rfl hne
  | bool b =>
    refine ⟨formatBool b, rfl, fun c hc => ?_⟩
    cases b <;> simp [formatBool] at hc
    · rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
    · rcases hc with rfl | rfl | rfl | rfl <;> decide
  | unit =>
    refine ⟨formatUnit, rfl, fun c hc => ?_⟩
    simp [formatUnit] at hc; rcases hc with rfl | rfl <;> decide
  | int n =>
    refine ⟨formatInt n, rfl, fun c hc => ?_⟩
    cases n with
    | ofNat k => exact hnat k c hc
    | negSucc k =>
      simp only [formatInt, List.mem_cons] at hc
      rcases hc with rfl | hrest; · decide
      · exact hnat (k + 1) c hrest
  | f64 x => exact ⟨formatFloat x, rfl, hflt x⟩
  | f32 x => exact ⟨formatFloat x, rfl, hflt x⟩
/-- Theorem 7 (`Int` Exact Decimal Round-Trip): `parseInt (formatInt n) = some n` for all `Int`. -/
theorem parseInt_formatInt (n : Int) : parseInt (formatInt n) = some n := by
  cases n with
  | ofNat k =>
    cases hfmt : formatNat k with
    | nil =>
      cases hds : natToDigits k with
      | nil => exact absurd hds (natToDigits_nonempty k)
      | cons _ _ => simp [formatNat, hds] at hfmt
    | cons c cs =>
      have hnotm : c ≠ '-' := fun h => formatNat_first_ne_minus k cs (by rw [← h, hfmt])
      have hparse : parseDigits (c :: cs) = some (natToDigits k) := by
        rw [← hfmt]; exact parseDigits_map (natToDigits k)
      cases hds : natToDigits k with
      | nil => exact absurd hds (natToDigits_nonempty k)
      | cons d ds =>
        rw [hds] at hparse; have hval := digitsToNat_natToDigits k; rw [hds] at hval
        dsimp only [formatInt]; rw [hfmt]; unfold parseInt; split
        · next rest heq => exact absurd (List.cons.inj heq).1 hnotm
        · simp [hparse, hval]
  | negSucc k =>
    simp only [formatInt, parseInt, formatNat, parseDigits_map]
    cases hds : natToDigits (k + 1) with
    | nil => exact absurd hds (natToDigits_nonempty (k + 1))
    | cons d ds =>
      have hval := digitsToNat_natToDigits (k + 1); rw [hds] at hval; simp [hval, Int.negSucc_eq]
/-- Theorem 8 (`FloatVal` Exact Canonical Round-Trip): `parseFloat (formatFloat v) = some v`
    for every canonical `F64`/`F32` value (specials, signed zeros, and arbitrary finite decimals). -/
theorem parseFloat_formatFloat (v : FloatVal) (hc : v.Canonical) :
    parseFloat (formatFloat v) = some v := by
  cases v with
  | nan | posInf | negInf => rfl
  | zero b => cases b <;> rfl
  | finite neg w frac =>
    rcases hc with ⟨hfrac, hnot0⟩; have hbody := parseFiniteBody_roundtrip neg w frac hfrac
    cases hdw : natToDigits w with
    | nil => exact absurd hdw (natToDigits_nonempty w)
    | cons d0 tl0 =>
      have hne_z : formatNat w ++ '.' :: frac.map digitToChar ≠ ['0', '.', '0'] := by
        intro heq; have hs := congrArg splitOnDot heq
        unfold formatNat at hs; rw [splitOnDot_digits_append] at hs; simp [splitOnDot] at hs
        rcases hs with ⟨⟨dw, hdw1, hdw0⟩, ⟨df, hdf1, hdf0⟩⟩
        have hdw_eq : dw = ⟨0, by decide⟩ :=
          Option.some.inj (by rw [← digitToChar_roundtrip dw, hdw0]; rfl)
        have hdf_eq : df = ⟨0, by decide⟩ :=
          Option.some.inj (by rw [← digitToChar_roundtrip df, hdf0]; rfl)
        have hwz : w = 0 := by
          have hv := digitsToNat_natToDigits w
          rw [hdw1, hdw_eq] at hv; simp [digitsToNat, digitsToNatAux] at hv; exact hv.symm
        exact hnot0 ⟨hwz, by rw [hdf1, hdf_eq]⟩
      have hd_ne : ∀ c, c.toNat < 48 ∨ 57 < c.toNat → digitToChar d0 ≠ c :=
        digitToChar_ne_of_out d0
      cases neg with
      | true =>
        have h1 : '-' :: (formatNat w ++ '.' :: frac.map digitToChar) ≠ ['-', 'i', 'n', 'f'] := by
          intro h; have h2 := (List.cons.inj h).2
          simp [formatNat, hdw] at h2; exact hd_ne 'i' (by decide) h2.1
        have h2 : '-' :: (formatNat w ++ '.' :: frac.map digitToChar) ≠ ['-', '0', '.', '0'] :=
          fun h => hne_z (List.cons.inj h).2
        unfold formatFloat; simp only [↓reduceIte, List.singleton_append]; unfold parseFloat
        simp [beq_false_of_ne h1, beq_false_of_ne h2, hbody]
      | false =>
        have h1 : formatNat w ++ '.' :: frac.map digitToChar ≠ ['N', 'a', 'N'] := by
          intro h; simp [formatNat, hdw] at h; exact hd_ne 'N' (by decide) h.1
        have h2 : formatNat w ++ '.' :: frac.map digitToChar ≠ ['i', 'n', 'f'] := by
          intro h; simp [formatNat, hdw] at h; exact hd_ne 'i' (by decide) h.1
        have h3 : ∀ r, formatNat w ++ '.' :: frac.map digitToChar ≠ '-' :: r := by
          intro r h; simp [formatNat, hdw] at h; exact hd_ne '-' (by decide) h.1
        unfold formatFloat; simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
        unfold parseFloat
        simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne (h3 _),
          beq_false_of_ne hne_z, Bool.false_eq_true, ↓reduceIte]
        exact hbody
/-- Theorem 9 (Unified Round-Trip Validity Across All 6 Runtime Tags):
    for every canonical `TaggedVal`, `$cast_to_str` succeeds and `parseByTag v.tag` recovers `v`. -/
theorem castToStrWasm_roundtrip_all_tags (v : TaggedVal) (hc : v.Canonical) :
    ∃ cs, castToStrWasm v = .ok cs ∧ parseByTag v.tag cs = some v := by
  cases v with
  | str cs => exact ⟨cs, rfl, rfl⟩
  | bool b => cases b <;> exact ⟨_, rfl, rfl⟩
  | unit   => exact ⟨formatUnit, rfl, rfl⟩
  | int n  => exact ⟨formatInt n, rfl, by simp [TaggedVal.tag, parseByTag, parseInt_formatInt]⟩
  | f64 x  =>
    exact ⟨formatFloat x, rfl, by simp [TaggedVal.tag, parseByTag, parseFloat_formatFloat x hc]⟩
  | f32 x  =>
    exact ⟨formatFloat x, rfl, by simp [TaggedVal.tag, parseByTag, parseFloat_formatFloat x hc]⟩
/-- Theorem 10 (Wasm32 Linear-Memory Buffer Emission Safety): whenever `ptr + cs.length ≤ memLimit`,
    `castToStrLinearMem` succeeds without `trapUnreachable` or `trapOob` and preserves exact bytes. -/
theorem castToStrLinearMem_safe (ptr memLimit : Nat) (v : TaggedVal) (cs : List Char)
    (hfmt : castToStrWasm v = .ok cs) (hcap : ptr + cs.length ≤ memLimit) :
    castToStrLinearMem ptr memLimit v = .ok ⟨ptr, cs.length, cs.map Char.toNat⟩ := by
  simp [castToStrLinearMem, hfmt, writeStrToLinearMem, hcap]
/-! ## 6. Executable Counterexample & Refutation Theorems (`CE1`–`CE7`) -/
theorem ce1_legacy_wasm_f64_traps_unreachable :
    let v := TaggedVal.f64 (.finite false 3 [⟨1, by decide⟩, ⟨4, by decide⟩])
    legacyCastToStrWasm v = .trapUnreachable ∧ castToStrWasm v = .ok ['3', '.', '1', '4'] ∧
    parseByTag .f64 ['3', '.', '1', '4'] = some v := by decide
theorem ce2_legacy_wasm_f32_traps_unreachable :
    let v := TaggedVal.f32 (.finite true 1 [⟨5, by decide⟩])
    legacyCastToStrWasm v = .trapUnreachable ∧ castToStrWasm v = .ok ['-', '1', '.', '5'] ∧
    parseByTag .f32 ['-', '1', '.', '5'] = some v := by decide
theorem ce3_buggy_float_no_specials_traps_on_nan_inf :
    buggyFormatFloatNoSpecials .nan = .trapUnreachable ∧
    buggyFormatFloatNoSpecials .posInf = .trapUnreachable ∧
    buggyFormatFloatNoSpecials .negInf = .trapUnreachable ∧
    castToStrWasm (.f64 .nan) = .ok ['N', 'a', 'N'] ∧
    castToStrWasm (.f64 .posInf) = .ok ['i', 'n', 'f'] ∧
    castToStrWasm (.f32 .negInf) = .ok ['-', 'i', 'n', 'f'] := by decide
theorem ce4_buggy_drop_neg_zero_breaks_roundtrip :
    parseFloat (buggyFormatFloatDropNegZero (.zero true)) = some (.zero false) ∧
    parseFloat (buggyFormatFloatDropNegZero (.zero true)) ≠ some (.zero true) ∧
    parseFloat (formatFloat (.zero true)) = some (.zero true) := by decide
theorem ce5_noncanonical_finite_zero_breaks_roundtrip :
    let bad := FloatVal.finite false 0 [⟨0, by decide⟩]
    formatFloat bad = ['0', '.', '0'] ∧ parseFloat (formatFloat bad) = some (.zero false) ∧
    parseFloat (formatFloat bad) ≠ some bad := by decide
theorem ce6_oob_tag_code_traps_unreachable :
    RuntimeTag.ofCode? 6 = none ∧ dispatchByCode 6 .unit = .trapUnreachable ∧
    dispatchByCode 2 .unit = .ok ['(', ')'] := by decide
theorem ce7_insufficient_linear_mem_traps_oob :
    let v := TaggedVal.f64 (.finite false 3 [⟨1, by decide⟩, ⟨4, by decide⟩])
    castToStrLinearMem 0 3 v = .trapOob ∧
    castToStrLinearMem 0 4 v = .ok ⟨0, 4, [51, 46, 49, 52]⟩ := by decide
/-! ## 7. Zero-Trust Kernel Axiom Audit (`#guard_msgs in #print axioms`) -/
/-- info: 'ZedWasm026.castToStrWasm_total_no_trap' does not depend on any axioms -/
#guard_msgs in #print axioms castToStrWasm_total_no_trap
/-- info: 'ZedWasm026.castToStrWasm_scalar_ascii' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms castToStrWasm_scalar_ascii
/-- info: 'ZedWasm026.parseInt_formatInt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms parseInt_formatInt
/-- info: 'ZedWasm026.parseFloat_formatFloat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms parseFloat_formatFloat
/--
info: 'ZedWasm026.castToStrWasm_roundtrip_all_tags' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms castToStrWasm_roundtrip_all_tags
/-- info: 'ZedWasm026.castToStrLinearMem_safe' depends on axioms: [propext] -/
#guard_msgs in #print axioms castToStrLinearMem_safe
end ZedWasm026
