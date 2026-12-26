/-
  Wave 62 — Stage 1 C52 Ancestor-Path Lexical Scoping & SI Unit Algebra
  Soundness in `${...}` String Interpolation
  (`verify/lean/Stage1C52LexicalUnitInterpSound.lean`).

  NOTE ON SCOPE (per `CLAUDE_AUDIT L1`):
  This file is a mechanized Lean 4.36 formal soundness model proof of the Zed
  Stage 1 compiler pass and invariants corresponding to `CLAUDE_AUDIT C52`:
    1. Exact 7-dimensional SI unit exponent algebra (`UnitVec` over `ℤ⁷`:
       length `L`, mass `M`, time `T`, electric current `I`, temperature `Θ`,
       amount `N`, luminous intensity `J`) with full abelian group laws
       (`mul`, `div`, `inv`, `pow`), exact even-exponent square root (`sqrt?`)
       with fail-closed rejection on odd exponents, and canonical SI display
       suffix formatting (`formatUnitSuffix`, including SI Brochure §5.4.3
       tight angular spacing for `°`/`′`/`″` and empty suffix for plain scalars).
    2. Rich compound unit types (`UnitTy`: scalars, strings, booleans,
       homogeneous arrays, heterogeneous tuples, named-field records/structs,
       tagged unions, and higher-order function/lambda types) with fail-closed
       branch/element unit joins (`joinUnitTy`, `joinUnitTyList`).
    3. Ancestor-path lexical scoping (`ScopeStack`, `AncestorFrame`,
       `buildAncestorScope`):
       - **No forward-statement bleed**: bindings appearing at or after the
         current statement index `curIdx` in any enclosing block are invisible
         to `${...}` interpolation and expression inference at `curIdx`.
       - **Exact shadowing** across sequential `bind`, `for` loop variables,
         `match` arm pattern binders, `lambda` parameters, `local fn`
         parameters, and `loop` index/accumulator binders — including replacing
         an outer unit-bearing binding with a dimensionless binding.
       - **Lexical capture & scope isolation**: non-shadowed outer variables
         remain visible inside nested scopes, and inner bindings never leak
         out of child blocks, `for` loops, `match` arms, lambdas, or local
         functions to outer or sibling statements.
    4. Derived unit propagation across `struct` literals/projections/`with`
       updates, `array` literals/indexing/`.len`, `tuple` literals/projections,
       `loop` accumulators (inductive unit-invariant preservation across
       arbitrary iteration counts), nested `block` tail values, and `sqrt`.
    5. Static-to-dynamic soundness (`inferExpr_sound`, `evalExpr_sound`,
       `interp_lowering_sound`): proving that for every statically accepted
       program, runtime evaluation under any matching dynamic environment
       produces values whose physical SI units match the statically inferred
       `UnitTy` at every subexpression and every `${...}` interpolation hole,
       and that statically lowered interpolation strings match dynamically
       formatted unit-tagged strings bit-for-bit.
    6. Fail-closed rejection theorems & 12 concrete executable counterexample
       refutations demonstrating why buggy/unsound variants (forward-statement
       bleed, first-wins `if`-branch join, missing `for`/`match`/lambda/local-fn
       shadowing, sibling-block leakage, odd-exponent `sqrt`, drifting `loop`
       accumulators, compound-container unit erasure, and non-printable
       interpolation holes) violate soundness while the C52 model rejects or
       resolves them accurately.

  Aligned with the real Stage 1 implementation in:
    - `zed/selfhost/stage1_driver/lower_interp.zed`
      (`hole_unit_suffix`, `build_fn_unit_env`, `scan_unit_stmts`,
       `infer_expr_unit`, `infer_call_unit`, `lower_interp_hole`)
    - `zed/selfhost/stage1_driver/static_units.zed`
      (`unit_parse_exp_map`, `unit_format_exp_map`, `unit_derived_alias`)
    - `zed/selfhost/stage1_driver/static_units_algebra.zed`
      (`alg_unit_canon`, `alg_unit_combine_mul_div`, `alg_unit_commensurable`)

  Zero external dependencies (pure Lean 4 `Init` only; zero Mathlib imports).
  Zero trust assumptions: zero `sorry`, zero `admit`, zero `axiom`, zero
  `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`, zero
  `native_decide`, zero `Lean.ofReduceBool`. Verified under
  `lean --trust=0 -DwarningAsError=true` and `leanchecker`.
-/

namespace ZedVerify.Stage1C52LexicalUnitInterpSound

/-! ## 1. SI Base-Dimension Algebra (`UnitVec`) & Abelian Group Laws -/

/-- 7-dimensional SI base-unit exponent vector `(L, M, T, I, Θ, N, J) ∈ ℤ⁷`.
    - `len`  : length (`m`)
    - `mass` : mass (`kg`)
    - `time` : time (`s`)
    - `curr` : electric current (`A`)
    - `temp` : thermodynamic temperature (`K`)
    - `amt`  : amount of substance (`mol`)
    - `lum`  : luminous intensity (`cd`) -/
structure UnitVec where
  len  : Int := 0
  mass : Int := 0
  time : Int := 0
  curr : Int := 0
  temp : Int := 0
  amt  : Int := 0
  lum  : Int := 0
  deriving DecidableEq, Repr

namespace UnitVec

/-- Dimensionless identity unit (`1`, all exponents zero). -/
def one : UnitVec := {}

/-- SI base unit: meter (`m`). -/
def meter : UnitVec := { len := 1 }

/-- SI base unit: kilogram (`kg`). -/
def kilogram : UnitVec := { mass := 1 }

/-- SI base unit: second (`s`). -/
def second : UnitVec := { time := 1 }

/-- SI base unit: ampere (`A`). -/
def ampere : UnitVec := { curr := 1 }

/-- SI base unit: kelvin (`K`). -/
def kelvin : UnitVec := { temp := 1 }

/-- SI base unit: mole (`mol`). -/
def mole : UnitVec := { amt := 1 }

/-- SI base unit: candela (`cd`). -/
def candela : UnitVec := { lum := 1 }

/-- Derived SI units used across physics and interpolation verification. -/
def sqMeter  : UnitVec := { len := 2 }
def cuMeter  : UnitVec := { len := 3 }
def mps      : UnitVec := { len := 1, time := -1 }
def mps2     : UnitVec := { len := 1, time := -2 }
def m2ps2    : UnitVec := { len := 2, time := -2 }
def hertz    : UnitVec := { time := -1 }
def newton   : UnitVec := { len := 1, mass := 1, time := -2 }
def joule    : UnitVec := { len := 2, mass := 1, time := -2 }
def watt     : UnitVec := { len := 2, mass := 1, time := -3 }
def pascal   : UnitVec := { len := -1, mass := 1, time := -2 }
def volt     : UnitVec := { len := 2, mass := 1, time := -3, curr := -1 }
def ohm      : UnitVec := { len := 2, mass := 1, time := -3, curr := -2 }

/-- Componentwise multiplication of SI units (exponent addition). -/
def mul (a b : UnitVec) : UnitVec :=
  { len  := a.len  + b.len
    mass := a.mass + b.mass
    time := a.time + b.time
    curr := a.curr + b.curr
    temp := a.temp + b.temp
    amt  := a.amt  + b.amt
    lum  := a.lum  + b.lum }

/-- Componentwise division of SI units (exponent subtraction). -/
def div (a b : UnitVec) : UnitVec :=
  { len  := a.len  - b.len
    mass := a.mass - b.mass
    time := a.time - b.time
    curr := a.curr - b.curr
    temp := a.temp - b.temp
    amt  := a.amt  - b.amt
    lum  := a.lum  - b.lum }

/-- Reciprocal of an SI unit (exponent negation). -/
def inv (a : UnitVec) : UnitVec :=
  { len  := -a.len
    mass := -a.mass
    time := -a.time
    curr := -a.curr
    temp := -a.temp
    amt  := -a.amt
    lum  := -a.lum }

/-- Integer power of an SI unit (scalar multiplication of exponents). -/
def pow (a : UnitVec) (n : Int) : UnitVec :=
  { len  := a.len  * n
    mass := a.mass * n
    time := a.time * n
    curr := a.curr * n
    temp := a.temp * n
    amt  := a.amt  * n
    lum  := a.lum  * n }

/-- `true` iff every SI base exponent is even, which is necessary and
    sufficient for an exact integer-exponent square root. -/
def isEven (a : UnitVec) : Bool :=
  (a.len  % 2 == 0) &&
  (a.mass % 2 == 0) &&
  (a.time % 2 == 0) &&
  (a.curr % 2 == 0) &&
  (a.temp % 2 == 0) &&
  (a.amt  % 2 == 0) &&
  (a.lum  % 2 == 0)

/-- Exact fail-closed square root on SI unit exponent vectors:
    returns `some (a / 2)` iff every base exponent is even, and `none`
    whenever any exponent is odd (e.g. `sqrt(m)` or `sqrt(m^3/s^2)`). -/
def sqrt? (a : UnitVec) : Option UnitVec :=
  if a.isEven then
    some
      { len  := a.len  / 2
        mass := a.mass / 2
        time := a.time / 2
        curr := a.curr / 2
        temp := a.temp / 2
        amt  := a.amt  / 2
        lum  := a.lum  / 2 }
  else
    none

/-- `true` iff `a` is dimensionless (`UnitVec.one`). -/
def isDimensionless (a : UnitVec) : Bool :=
  decide (a = one)

@[ext]
theorem ext {a b : UnitVec}
    (h1 : a.len = b.len) (h2 : a.mass = b.mass) (h3 : a.time = b.time)
    (h4 : a.curr = b.curr) (h5 : a.temp = b.temp) (h6 : a.amt = b.amt)
    (h7 : a.lum = b.lum) : a = b := by
  cases a; cases b; simp_all

theorem mul_assoc (a b c : UnitVec) : mul (mul a b) c = mul a (mul b c) := by
  ext <;> simp [mul, Int.add_assoc]

theorem mul_comm (a b : UnitVec) : mul a b = mul b a := by
  ext <;> simp [mul, Int.add_comm]

theorem one_mul (a : UnitVec) : mul one a = a := by
  ext <;> simp [mul, one]

theorem mul_one (a : UnitVec) : mul a one = a := by
  ext <;> simp [mul, one]

theorem mul_inv_cancel (a : UnitVec) : mul a (inv a) = one := by
  ext <;> simp [mul, inv, one] <;> omega

theorem inv_mul_cancel (a : UnitVec) : mul (inv a) a = one := by
  ext <;> simp [mul, inv, one] <;> omega

theorem div_eq_mul_inv (a b : UnitVec) : div a b = mul a (inv b) := by
  ext <;> simp [div, mul, inv, Int.sub_eq_add_neg]

theorem div_self_one (a : UnitVec) : div a a = one := by
  ext <;> simp [div, one]

theorem mul_div_cancel (a b : UnitVec) : div (mul a b) b = a := by
  ext <;> simp [div, mul]

theorem div_mul_cancel (a b : UnitVec) : mul (div a b) b = a := by
  ext <;> simp [div, mul]

theorem div_one (a : UnitVec) : div a one = a := by
  ext <;> simp [div, one]

theorem one_div (a : UnitVec) : div one a = inv a := by
  ext <;> simp [div, one, inv]

theorem inv_inv (a : UnitVec) : inv (inv a) = a := by
  ext <;> simp [inv]

theorem inv_one : inv one = one := by
  ext <;> simp [inv, one]

theorem inv_mul (a b : UnitVec) : inv (mul a b) = mul (inv a) (inv b) := by
  ext <;> simp [inv, mul, Int.neg_add]

theorem pow_zero (a : UnitVec) : pow a 0 = one := by
  ext <;> simp [pow, one]

theorem pow_one (a : UnitVec) : pow a 1 = a := by
  ext <;> simp [pow]

theorem pow_neg_one (a : UnitVec) : pow a (-1) = inv a := by
  ext <;> simp [pow, inv]

theorem pow_two (a : UnitVec) : pow a 2 = mul a a := by
  ext <;> simp [pow, mul] <;> omega

theorem pow_add (a : UnitVec) (m n : Int) : pow a (m + n) = mul (pow a m) (pow a n) := by
  ext <;> simp [pow, mul, Int.mul_add]

theorem pow_mul (a : UnitVec) (m n : Int) : pow (pow a m) n = pow a (m * n) := by
  ext <;> simp [pow, Int.mul_assoc]

theorem one_pow (n : Int) : pow one n = one := by
  ext <;> simp [pow, one]

private theorem int_double_mod_two (x : Int) : (x + x) % 2 = 0 := by omega

private theorem int_double_div_two (x : Int) : (x + x) / 2 = x := by omega

private theorem int_even_half_add (x : Int) (h : x % 2 = 0) : x / 2 + x / 2 = x := by omega

private theorem int_even_add (x y : Int) (hx : x % 2 = 0) (hy : y % 2 = 0) :
    (x + y) % 2 = 0 := by omega

private theorem int_even_add_div (x y : Int) (hx : x % 2 = 0) (hy : y % 2 = 0) :
    (x + y) / 2 = x / 2 + y / 2 := by omega

private theorem int_even_sub (x y : Int) (hx : x % 2 = 0) (hy : y % 2 = 0) :
    (x - y) % 2 = 0 := by omega

private theorem int_even_sub_div (x y : Int) (hx : x % 2 = 0) (hy : y % 2 = 0) :
    (x - y) / 2 = x / 2 - y / 2 := by omega

private theorem int_even_neg (x : Int) (hx : x % 2 = 0) : (-x) % 2 = 0 := by omega

private theorem int_even_neg_div (x : Int) (hx : x % 2 = 0) : (-x) / 2 = -(x / 2) := by omega

theorem isEven_one : isEven one = true := by
  decide

theorem isEven_mul_self (a : UnitVec) : isEven (mul a a) = true := by
  simp [isEven, mul, int_double_mod_two]

theorem sqrt_one : sqrt? one = some one := by
  decide

/-- Soundness of `sqrt?` on any squared SI unit: `sqrt(u * u) = some u`. -/
theorem sqrt_mul_self (a : UnitVec) : sqrt? (mul a a) = some a := by
  simp only [sqrt?, isEven_mul_self, ↓reduceIte, Option.some.injEq]
  ext <;> simp [mul, int_double_div_two]

/-- Exact inverse law: whenever `sqrt? u = some r`, squaring `r` recovers `u`. -/
theorem sq_of_sqrt {u r : UnitVec} (h : sqrt? u = some r) : mul r r = u := by
  unfold sqrt? at h
  split at h
  · rename_i hev
    simp only [Option.some.injEq] at h
    subst h
    simp only [isEven, Bool.and_eq_true, beq_iff_eq] at hev
    rcases hev with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    ext <;> simp [mul, int_even_half_add, h1, h2, h3, h4, h5, h6, h7]
  · contradiction

/-- Uniqueness of SI square roots: `mul r₁ r₁ = mul r₂ r₂ → r₁ = r₂`. -/
theorem sq_injective {r₁ r₂ : UnitVec} (h : mul r₁ r₁ = mul r₂ r₂) : r₁ = r₂ := by
  have h1 := congrArg UnitVec.len h
  have h2 := congrArg UnitVec.mass h
  have h3 := congrArg UnitVec.time h
  have h4 := congrArg UnitVec.curr h
  have h5 := congrArg UnitVec.temp h
  have h6 := congrArg UnitVec.amt h
  have h7 := congrArg UnitVec.lum h
  simp only [mul] at h1 h2 h3 h4 h5 h6 h7
  ext <;> omega

/-- Fail-closed characterization: `sqrt? u = none` iff `u` has at least one odd exponent. -/
theorem sqrt_none_iff_not_even (u : UnitVec) : sqrt? u = none ↔ u.isEven = false := by
  unfold sqrt?
  cases h : u.isEven <;> simp

/-- Homomorphism law: `sqrt(u * v) = sqrt(u) * sqrt(v)` when both have even exponents. -/
theorem sqrt_mul_even {u v r₁ r₂ : UnitVec}
    (h1 : sqrt? u = some r₁) (h2 : sqrt? v = some r₂) :
    sqrt? (mul u v) = some (mul r₁ r₂) := by
  have hsq1 := sq_of_sqrt h1
  have hsq2 := sq_of_sqrt h2
  have heq : mul u v = mul (mul r₁ r₂) (mul r₁ r₂) := by
    rw [← hsq1, ← hsq2]
    ext <;> simp [mul] <;> omega
  rw [heq, sqrt_mul_self]

/-- Homomorphism law: `sqrt(u / v) = sqrt(u) / sqrt(v)` when both have even exponents. -/
theorem sqrt_div_even {u v r₁ r₂ : UnitVec}
    (h1 : sqrt? u = some r₁) (h2 : sqrt? v = some r₂) :
    sqrt? (div u v) = some (div r₁ r₂) := by
  have hsq1 := sq_of_sqrt h1
  have hsq2 := sq_of_sqrt h2
  have heq : div u v = mul (div r₁ r₂) (div r₁ r₂) := by
    rw [← hsq1, ← hsq2]
    ext <;> simp [mul, div] <;> omega
  rw [heq, sqrt_mul_self]

/-- Derived SI dimensional identities verified constructively. -/
theorem si_newton_eq : mul kilogram mps2 = newton := by decide
theorem si_joule_eq : mul newton meter = joule := by decide
theorem si_watt_eq : div joule second = watt := by decide
theorem si_pascal_eq : div newton sqMeter = pascal := by decide
theorem si_volt_eq : div watt ampere = volt := by decide
theorem si_ohm_eq : div volt ampere = ohm := by decide
theorem si_sqrt_area_eq_meter : sqrt? sqMeter = some meter := by decide
theorem si_sqrt_v2_eq_mps : sqrt? m2ps2 = some mps := by decide
theorem si_sqrt_meter_fails : sqrt? meter = none := by decide
theorem si_sqrt_volume_fails : sqrt? cuMeter = none := by decide

end UnitVec

/-! ## 2. Canonical SI Display Formatting & Tight Angular Spacing (SI Brochure §5.4.3) -/

/-- Joins non-empty dimension factor strings with `"*"`. -/
def joinWithStar : List String → String
  | [] => ""
  | [s] => s
  | s :: rest => s ++ "*" ++ joinWithStar rest

/-- Formats a single base-unit factor `sym^e` for positive or negative exponent `e`. -/
def formatDimFactor (sym : String) (e : Int) : String :=
  if e == 0 then ""
  else if e == 1 then sym
  else s!"{sym}^{e}"

/-- Table of canonical SI base and derived display aliases. -/
def siUnitAliases : List (UnitVec × String) :=
  [ (UnitVec.meter, "m"),
    (UnitVec.kilogram, "kg"),
    (UnitVec.second, "s"),
    (UnitVec.ampere, "A"),
    (UnitVec.kelvin, "K"),
    (UnitVec.mole, "mol"),
    (UnitVec.candela, "cd"),
    (UnitVec.sqMeter, "m^2"),
    (UnitVec.cuMeter, "m^3"),
    (UnitVec.mps, "m/s"),
    (UnitVec.mps2, "m/s^2"),
    (UnitVec.m2ps2, "m^2/s^2"),
    (UnitVec.hertz, "Hz"),
    (UnitVec.newton, "N"),
    (UnitVec.joule, "J"),
    (UnitVec.watt, "W"),
    (UnitVec.pascal, "Pa"),
    (UnitVec.volt, "V"),
    (UnitVec.ohm, "Ω") ]

/-- Looks up an SI display alias for `u`. -/
def lookupUnitAlias (u : UnitVec) : List (UnitVec × String) → Option String
  | [] => none
  | (k, s) :: rest => if u == k then some s else lookupUnitAlias u rest

private theorem lookupUnitAlias_ne_empty {u : UnitVec} {s : String} :
    ∀ {xs : List (UnitVec × String)},
      (∀ p ∈ xs, p.2 ≠ "") → lookupUnitAlias u xs = some s → s ≠ ""
  | [], _, h => by simp [lookupUnitAlias] at h
  | (k, v) :: rest, hall, h => by
      simp only [lookupUnitAlias] at h
      split at h
      · cases h; exact hall (k, s) List.mem_cons_self
      · exact lookupUnitAlias_ne_empty (fun p hp => hall p (List.mem_cons_of_mem _ hp)) h

/-- Deterministic canonical display string for a `UnitVec` (derived SI aliases
    for common physical quantities, falling back to canonical base-exponent form).
    Matches `unit_derived_alias` / `unit_format_exp_map` in `static_units.zed`. -/
def canonicalUnitStr (u : UnitVec) : String :=
  if u == UnitVec.one then ""
  else match lookupUnitAlias u siUnitAliases with
  | some s => s
  | none =>
      let parts : List String :=
        [formatDimFactor "m" u.len,
         formatDimFactor "kg" u.mass,
         formatDimFactor "s" u.time,
         formatDimFactor "A" u.curr,
         formatDimFactor "K" u.temp,
         formatDimFactor "mol" u.amt,
         formatDimFactor "cd" u.lum].filter (fun s => s != "")
      joinWithStar parts

/-- Angular display mode for SI Brochure §5.4.3 (`°`, `′`, `″` have no space;
    all other SI units carry a single leading space `" "`). -/
def isTightAngular (sym : String) : Bool :=
  sym == "°" || sym == "′" || sym == "″"

/-- Exact C52 compile-time unit display suffix matching `hole_unit_suffix` in
    `zed/selfhost/stage1_driver/lower_interp.zed`:
    - `""` for dimensionless `UnitVec.one`
    - tight `sym` for `°`/`′`/`″`
    - `" " ++ canonicalUnitStr u` for all non-dimensionless SI units. -/
def formatUnitSuffix (u : UnitVec) : String :=
  let s := canonicalUnitStr u
  if s == "" then ""
  else if isTightAngular s then s
  else " " ++ s

/-- Formats a raw symbol override (e.g. `"°"`, `"%"`, `"m/s"`) following C52 rules. -/
def formatRawUnitSuffix (sym : String) : String :=
  if sym == "" || sym == "1" then ""
  else if isTightAngular sym then sym
  else " " ++ sym

/-- Plain-scalar preservation: dimensionless `UnitVec.one` always formats with
    an empty suffix `""`. -/
theorem formatUnitSuffix_one : formatUnitSuffix UnitVec.one = "" := by
  decide

theorem formatRawUnitSuffix_angular_deg : formatRawUnitSuffix "°" = "°" := by decide
theorem formatRawUnitSuffix_angular_min : formatRawUnitSuffix "′" = "′" := by decide
theorem formatRawUnitSuffix_angular_sec : formatRawUnitSuffix "″" = "″" := by decide
theorem formatRawUnitSuffix_percent : formatRawUnitSuffix "%" = " %" := by decide
theorem formatRawUnitSuffix_one : formatRawUnitSuffix "1" = "" := by decide
theorem formatRawUnitSuffix_empty : formatRawUnitSuffix "" = "" := by decide

theorem formatUnitSuffix_meter : formatUnitSuffix UnitVec.meter = " m" := by decide
theorem formatUnitSuffix_mps : formatUnitSuffix UnitVec.mps = " m/s" := by decide
theorem formatUnitSuffix_newton : formatUnitSuffix UnitVec.newton = " N" := by decide
theorem formatUnitSuffix_joule : formatUnitSuffix UnitVec.joule = " J" := by decide
theorem formatUnitSuffix_sqMeter : formatUnitSuffix UnitVec.sqMeter = " m^2" := by decide

/-- Helper: if at least one exponent in `u` is non-zero, `canonicalUnitStr u` is non-empty. -/
private theorem formatDimFactor_ne_empty {sym : String} {e : Int}
    (hsym : sym ≠ "") (he : e ≠ 0) : formatDimFactor sym e ≠ "" := by
  unfold formatDimFactor
  have h0 : (e == 0) = false := by simp [he]
  rw [h0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · exact hsym
  · intro h
    have hlen := congrArg String.length h
    simp [toString] at hlen

private theorem filter_nonempty_of_mem {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (hmem : x ∈ xs) (hp : p x = true) : xs.filter p ≠ [] := by
  intro hnil
  have : x ∈ xs.filter p := List.mem_filter.mpr ⟨hmem, hp⟩
  rw [hnil] at this
  cases this

private theorem joinWithStar_ne_empty {xs : List String}
    (hne : xs ≠ []) (hall : ∀ s ∈ xs, s ≠ "") :
    joinWithStar xs ≠ "" := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons s rest =>
    have hs : s ≠ "" := hall s (by simp)
    cases rest with
    | nil =>
      simpa [joinWithStar] using hs
    | cons t ts =>
      intro h
      have hlen := congrArg String.length h
      simp [joinWithStar] at hlen

/-- Non-dimensionless unit preservation: for EVERY non-dimensionless `UnitVec`
    (not just the 20 named aliases, but any arbitrary `u ≠ UnitVec.one` in `ℤ⁷`),
    `canonicalUnitStr u` is strictly non-empty. -/
theorem canonicalUnitStr_ne_empty_of_ne_one {u : UnitVec} (hne : u ≠ UnitVec.one) :
    canonicalUnitStr u ≠ "" := by
  unfold canonicalUnitStr
  have h1 : (u == UnitVec.one) = false := by simp [hne]
  rw [h1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases ha : lookupUnitAlias u siUnitAliases with
  | some s =>
    exact lookupUnitAlias_ne_empty (by decide) ha
  | none =>
  dsimp only
  have hex : u.len ≠ 0 ∨ u.mass ≠ 0 ∨ u.time ≠ 0 ∨ u.curr ≠ 0 ∨
             u.temp ≠ 0 ∨ u.amt ≠ 0 ∨ u.lum ≠ 0 := by
    by_cases hlen : u.len ≠ 0; · exact Or.inl hlen
    by_cases hmass : u.mass ≠ 0; · exact Or.inr (Or.inl hmass)
    by_cases htime : u.time ≠ 0; · exact Or.inr (Or.inr (Or.inl htime))
    by_cases hcurr : u.curr ≠ 0; · exact Or.inr (Or.inr (Or.inr (Or.inl hcurr)))
    by_cases htemp : u.temp ≠ 0; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl htemp))))
    by_cases hamt : u.amt ≠ 0; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hamt)))))
    by_cases hlum : u.lum ≠ 0; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hlum)))))
    exfalso
    apply hne
    ext <;> simp_all [UnitVec.one]
  let raw : List String :=
    [formatDimFactor "m" u.len, formatDimFactor "kg" u.mass, formatDimFactor "s" u.time,
     formatDimFactor "A" u.curr, formatDimFactor "K" u.temp, formatDimFactor "mol" u.amt,
     formatDimFactor "cd" u.lum]
  have hfilt_ne : raw.filter (fun s => s != "") ≠ [] := by
    rcases hex with h | h | h | h | h | h | h
    · exact filter_nonempty_of_mem (x := formatDimFactor "m" u.len) (by simp [raw])
        (by simp [formatDimFactor_ne_empty (sym := "m") (by decide) h])
    · exact filter_nonempty_of_mem (x := formatDimFactor "kg" u.mass) (by simp [raw])
        (by simp [formatDimFactor_ne_empty (sym := "kg") (by decide) h])
    · exact filter_nonempty_of_mem (x := formatDimFactor "s" u.time) (by simp [raw])
        (by simp [formatDimFactor_ne_empty (sym := "s") (by decide) h])
    · exact filter_nonempty_of_mem (x := formatDimFactor "A" u.curr) (by simp [raw])
        (by simp [formatDimFactor_ne_empty (sym := "A") (by decide) h])
    · exact filter_nonempty_of_mem (x := formatDimFactor "K" u.temp) (by simp [raw])
        (by simp [formatDimFactor_ne_empty (sym := "K") (by decide) h])
    · exact filter_nonempty_of_mem (x := formatDimFactor "mol" u.amt) (by simp [raw])
        (by simp [formatDimFactor_ne_empty (sym := "mol") (by decide) h])
    · exact filter_nonempty_of_mem (x := formatDimFactor "cd" u.lum) (by simp [raw])
        (by simp [formatDimFactor_ne_empty (sym := "cd") (by decide) h])
  apply joinWithStar_ne_empty hfilt_ne
  intro s hs
  have := (List.mem_filter.mp hs).2
  simpa using this

/-- Every non-dimensionless SI unit produces a strictly non-empty interpolation suffix. -/
theorem formatUnitSuffix_ne_empty_of_ne_one {u : UnitVec} (hne : u ≠ UnitVec.one) :
    formatUnitSuffix u ≠ "" := by
  unfold formatUnitSuffix
  dsimp only
  have hc := canonicalUnitStr_ne_empty_of_ne_one hne
  have hbeq : (canonicalUnitStr u == "") = false := by simp [hc]
  rw [hbeq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · exact hc
  · intro h
    have hlen := congrArg String.length h
    simp at hlen

/-- Formats a runtime scalar `(n, u)` into its C52 interpolated string representation. -/
def formatScalarWithUnit (n : Int) (u : UnitVec) : String :=
  toString n ++ formatUnitSuffix u

theorem formatScalarWithUnit_plain (n : Int) :
    formatScalarWithUnit n UnitVec.one = toString n := by
  simp [formatScalarWithUnit, formatUnitSuffix_one]

/-! ## 3. Compound Unit Types (`UnitTy`), Errors (`UnitErr`), and Fail-Closed Joins -/

abbrev VarId   := Nat
abbrev FieldId := Nat
abbrev TagId   := Nat

/-- Static unit type for Zed expressions in C52 interpolation & unit analysis:
    propagates exact SI units through scalars, homogeneous arrays, tuples,
    named-field structs/records, tagged unions, and higher-order functions. -/
inductive UnitTy where
  | scalar (u : UnitVec)
  | str
  | bool
  | array  (elem : UnitTy)
  | tuple  (slots : List UnitTy)
  | record (fields : List (Nat × UnitTy))
  | tagged (arms : List (Nat × UnitTy))
  | fn     (params : List UnitTy) (ret : UnitTy)
  deriving BEq, Repr

-- Exact structural equality decision on `UnitTy`, proved sound and complete
-- with respect to propositional equality `(=)`.
mutual
def UnitTy.eqb : UnitTy → UnitTy → Bool
  | .scalar u1, .scalar u2 => decide (u1 = u2)
  | .str, .str => true
  | .bool, .bool => true
  | .array e1, .array e2 => e1.eqb e2
  | .tuple s1, .tuple s2 => UnitTy.eqbList s1 s2
  | .record f1, .record f2 => UnitTy.eqbPairs f1 f2
  | .tagged a1, .tagged a2 => UnitTy.eqbPairs a1 a2
  | .fn p1 r1, .fn p2 r2 => UnitTy.eqbList p1 p2 && r1.eqb r2
  | _, _ => false

def UnitTy.eqbList : List UnitTy → List UnitTy → Bool
  | [], [] => true
  | x :: xs, y :: ys => x.eqb y && UnitTy.eqbList xs ys
  | _, _ => false

def UnitTy.eqbPairs : List (Nat × UnitTy) → List (Nat × UnitTy) → Bool
  | [], [] => true
  | (k1, v1) :: xs, (k2, v2) :: ys =>
      decide (k1 = k2) && v1.eqb v2 && UnitTy.eqbPairs xs ys
  | _, _ => false
end

mutual
theorem UnitTy.eqb_refl : ∀ (t : UnitTy), t.eqb t = true
  | .scalar _ => by simp [UnitTy.eqb]
  | .str => rfl
  | .bool => rfl
  | .array e => by simp [UnitTy.eqb, UnitTy.eqb_refl e]
  | .tuple s => by simp [UnitTy.eqb, UnitTy.eqbList_refl s]
  | .record f => by simp [UnitTy.eqb, UnitTy.eqbPairs_refl f]
  | .tagged a => by simp [UnitTy.eqb, UnitTy.eqbPairs_refl a]
  | .fn p r => by simp [UnitTy.eqb, UnitTy.eqbList_refl p, UnitTy.eqb_refl r]

theorem UnitTy.eqbList_refl : ∀ (ts : List UnitTy), UnitTy.eqbList ts ts = true
  | [] => rfl
  | t :: ts => by simp [UnitTy.eqbList, UnitTy.eqb_refl t, UnitTy.eqbList_refl ts]

theorem UnitTy.eqbPairs_refl : ∀ (ps : List (Nat × UnitTy)), UnitTy.eqbPairs ps ps = true
  | [] => rfl
  | (_, v) :: ps => by simp [UnitTy.eqbPairs, UnitTy.eqb_refl v, UnitTy.eqbPairs_refl ps]
end

mutual
theorem UnitTy.eq_of_eqb : ∀ {t1 t2 : UnitTy}, t1.eqb t2 = true → t1 = t2
  | .scalar u1, .scalar u2, h => by simp [UnitTy.eqb] at h; rw [h]
  | .str, .str, _ => rfl
  | .bool, .bool, _ => rfl
  | .array e1, .array e2, h => by
      simp [UnitTy.eqb] at h; rw [UnitTy.eq_of_eqb h]
  | .tuple s1, .tuple s2, h => by
      simp [UnitTy.eqb] at h; rw [UnitTy.eq_of_eqbList h]
  | .record f1, .record f2, h => by
      simp [UnitTy.eqb] at h; rw [UnitTy.eq_of_eqbPairs h]
  | .tagged a1, .tagged a2, h => by
      simp [UnitTy.eqb] at h; rw [UnitTy.eq_of_eqbPairs h]
  | .fn p1 r1, .fn p2 r2, h => by
      simp [UnitTy.eqb, Bool.and_eq_true] at h
      rw [UnitTy.eq_of_eqbList h.1, UnitTy.eq_of_eqb h.2]
  | .scalar _, .str, h | .scalar _, .bool, h | .scalar _, .array _, h
  | .scalar _, .tuple _, h | .scalar _, .record _, h | .scalar _, .tagged _, h
  | .scalar _, .fn _ _, h
  | .str, .scalar _, h | .str, .bool, h | .str, .array _, h
  | .str, .tuple _, h | .str, .record _, h | .str, .tagged _, h | .str, .fn _ _, h
  | .bool, .scalar _, h | .bool, .str, h | .bool, .array _, h
  | .bool, .tuple _, h | .bool, .record _, h | .bool, .tagged _, h | .bool, .fn _ _, h
  | .array _, .scalar _, h | .array _, .str, h | .array _, .bool, h
  | .array _, .tuple _, h | .array _, .record _, h | .array _, .tagged _, h | .array _, .fn _ _, h
  | .tuple _, .scalar _, h | .tuple _, .str, h | .tuple _, .bool, h
  | .tuple _, .array _, h | .tuple _, .record _, h | .tuple _, .tagged _, h | .tuple _, .fn _ _, h
  | .record _, .scalar _, h | .record _, .str, h | .record _, .bool, h
  | .record _, .array _, h | .record _, .tuple _, h | .record _, .tagged _, h | .record _, .fn _ _, h
  | .tagged _, .scalar _, h | .tagged _, .str, h | .tagged _, .bool, h
  | .tagged _, .array _, h | .tagged _, .tuple _, h | .tagged _, .record _, h | .tagged _, .fn _ _, h
  | .fn _ _, .scalar _, h | .fn _ _, .str, h | .fn _ _, .bool, h
  | .fn _ _, .array _, h | .fn _ _, .tuple _, h | .fn _ _, .record _, h | .fn _ _, .tagged _, h =>
      by simp [UnitTy.eqb] at h

theorem UnitTy.eq_of_eqbList : ∀ {s1 s2 : List UnitTy}, UnitTy.eqbList s1 s2 = true → s1 = s2
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp [UnitTy.eqbList, Bool.and_eq_true] at h
      rw [UnitTy.eq_of_eqb h.1, UnitTy.eq_of_eqbList h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [UnitTy.eqbList] at h

theorem UnitTy.eq_of_eqbPairs :
    ∀ {p1 p2 : List (Nat × UnitTy)}, UnitTy.eqbPairs p1 p2 = true → p1 = p2
  | [], [], _ => rfl
  | (k1, v1) :: xs, (k2, v2) :: ys, h => by
      simp [UnitTy.eqbPairs, Bool.and_eq_true] at h
      rw [h.1.1, UnitTy.eq_of_eqb h.1.2, UnitTy.eq_of_eqbPairs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [UnitTy.eqbPairs] at h
end

theorem UnitTy.eqb_iff_eq (t1 t2 : UnitTy) : t1.eqb t2 = true ↔ t1 = t2 :=
  ⟨UnitTy.eq_of_eqb, fun h => h ▸ UnitTy.eqb_refl t1⟩

/-- Fail-closed static unit-checking diagnostics. -/
inductive UnitErr where
  | unboundVar (x : VarId)
  | condNotBool (got : UnitTy)
  | branchMismatch (t1 t2 : UnitTy)
  | addSubMismatch (u1 u2 : UnitVec)
  | oddSqrtExponent (u : UnitVec)
  | nonScalarOp (got : UnitTy)
  | nonArrayIndex (got : UnitTy)
  | indexNotDimensionless (got : UnitTy)
  | nonTupleProj (got : UnitTy)
  | tupleOutOfBounds (idx len : Nat)
  | nonRecordField (got : UnitTy)
  | missingField (fid : FieldId)
  | arrayElemMismatch (t1 t2 : UnitTy)
  | emptyArrayUnknown
  | loopUnitDrift (initT stepT : UnitTy)
  | notCallable (got : UnitTy)
  | argArityMismatch (expected got : Nat)
  | argUnitMismatch (expected got : UnitTy)
  | localFnRetMismatch (declared inferred : UnitTy)
  | emptyMatch
  | nonTaggedMatch (got : UnitTy)
  | missingTagArm (tag : TagId)
  | interpNonPrintable (got : UnitTy)
  | fuelExhausted
  deriving Repr

/-- Total result monad for static unit inference. -/
inductive URes (α : Type) where
  | ok (v : α)
  | err (e : UnitErr)
  deriving Repr

/-- Sound branch unit join: succeeds iff `t1 = t2`, failing closed with
    `branchMismatch` on any unit or structural disagreement. -/
def joinUnitTy (t1 t2 : UnitTy) : URes UnitTy :=
  if t1.eqb t2 then .ok t1 else .err (.branchMismatch t1 t2)

/-- Sound multi-way join over a non-empty list of branch/arm/element unit types. -/
def joinUnitTyListAux (acc : UnitTy) : List UnitTy → URes UnitTy
  | [] => .ok acc
  | t :: ts =>
      match joinUnitTy acc t with
      | .ok acc' => joinUnitTyListAux acc' ts
      | .err e => .err e

def joinUnitTyList : List UnitTy → URes UnitTy
  | [] => .err .emptyMatch
  | t :: ts => joinUnitTyListAux t ts

theorem joinUnitTy_refl (t : UnitTy) : joinUnitTy t t = .ok t := by
  simp [joinUnitTy, UnitTy.eqb_refl]

theorem joinUnitTy_ok_iff {t1 t2 r : UnitTy} :
    joinUnitTy t1 t2 = .ok r ↔ t1 = t2 ∧ r = t1 := by
  unfold joinUnitTy
  cases h : t1.eqb t2
  · constructor
    · intro hok; cases hok
    · rintro ⟨heq, _⟩; subst heq; rw [UnitTy.eqb_refl] at h; cases h
  · have heq := UnitTy.eq_of_eqb h
    simp [heq, eq_comm]

theorem joinUnitTy_mismatch_err {t1 t2 : UnitTy} (hne : t1 ≠ t2) :
    joinUnitTy t1 t2 = .err (.branchMismatch t1 t2) := by
  unfold joinUnitTy
  have hf : t1.eqb t2 = false := by
    cases h : t1.eqb t2
    · rfl
    · exact False.elim (hne (UnitTy.eq_of_eqb h))
  simp [hf]

theorem joinUnitTyListAux_ok {acc res : UnitTy} :
    ∀ {ts : List UnitTy}, joinUnitTyListAux acc ts = .ok res →
      res = acc ∧ ∀ t ∈ ts, t = acc
  | [], h => by
      simp [joinUnitTyListAux] at h
      exact ⟨h.symm, by simp⟩
  | t :: ts, h => by
      simp only [joinUnitTyListAux] at h
      cases hj : joinUnitTy acc t with
      | err e => rw [hj] at h; cases h
      | ok acc' =>
        rw [hj] at h
        obtain ⟨heq, hacc'⟩ := joinUnitTy_ok_iff.mp hj
        subst hacc'
        obtain ⟨hres, hmem⟩ := joinUnitTyListAux_ok h
        refine ⟨hres, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact heq.symm
        · exact hmem x hxt

/-- Every element in a successfully joined list of branch/array unit types
    agrees identically with the joined result. -/
theorem joinUnitTyList_mem_eq {ts : List UnitTy} {res : UnitTy}
    (h : joinUnitTyList ts = .ok res) :
    ∀ t ∈ ts, t = res := by
  cases ts with
  | nil => simp [joinUnitTyList] at h
  | cons t0 rest =>
    simp only [joinUnitTyList] at h
    obtain ⟨hres, hmem⟩ := joinUnitTyListAux_ok h
    subst hres
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxr
    · rfl
    · exact hmem x hxr

/-- Look up a field's `UnitTy` in a record field list (head-first). -/
def lookupFieldTy (fid : FieldId) : List (FieldId × UnitTy) → Option UnitTy
  | [] => none
  | (k, v) :: rest => if k == fid then some v else lookupFieldTy fid rest

/-- Functional update of field `fid` in a record field list (for `s with { f = e }`). -/
def updateFieldTy (fid : FieldId) (newTy : UnitTy) :
    List (FieldId × UnitTy) → Option (List (FieldId × UnitTy))
  | [] => none
  | (k, v) :: rest =>
      if k == fid then some ((k, newTy) :: rest)
      else match updateFieldTy fid newTy rest with
           | some rest' => some ((k, v) :: rest')
           | none => none

theorem lookupFieldTy_update_eq {fid : FieldId} {newTy : UnitTy}
    {fs fs' : List (FieldId × UnitTy)}
    (h : updateFieldTy fid newTy fs = some fs') :
    lookupFieldTy fid fs' = some newTy := by
  induction fs generalizing fs' with
  | nil => simp [updateFieldTy] at h
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [updateFieldTy] at h
    cases hk : (k == fid)
    · rw [hk] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hu : updateFieldTy fid newTy rest with
      | none => rw [hu] at h; cases h
      | some rest' =>
        rw [hu] at h
        simp only [Option.some.injEq] at h
        subst h
        simp [lookupFieldTy, hk, ih hu]
    · rw [hk] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      simp [lookupFieldTy, hk]

theorem lookupFieldTy_update_ne {fid fid' : FieldId} {newTy : UnitTy}
    {fs fs' : List (FieldId × UnitTy)}
    (hne : fid' ≠ fid)
    (h : updateFieldTy fid newTy fs = some fs') :
    lookupFieldTy fid' fs' = lookupFieldTy fid' fs := by
  induction fs generalizing fs' with
  | nil => simp [updateFieldTy] at h
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [updateFieldTy] at h
    cases hk : (k == fid)
    · rw [hk] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hu : updateFieldTy fid newTy rest with
      | none => rw [hu] at h; cases h
      | some rest' =>
        rw [hu] at h
        simp only [Option.some.injEq] at h
        subst h
        simp only [lookupFieldTy]
        cases hk' : (k == fid')
        · exact ih hu
        · rfl
    · rw [hk] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      have hkf : k = fid := beq_iff_eq.mp hk
      subst hkf
      have hk' : (k == fid') = false := by
        simp [Ne.symm hne]
      simp [lookupFieldTy, hk']

/-- Printable types allowed directly in `${...}` interpolation holes
    (matching `is_interp_scalar_ty` in `lower_interp.zed`). -/
def isPrintableUnitTy : UnitTy → Bool
  | .scalar _ => true
  | .str      => true
  | .bool     => true
  | _         => false

/-! ## 4. Ancestor-Path Lexical Scope Stack (`ScopeStack`) & Exact Shadowing -/

/-- A single lexical frame mapping `VarId` to `UnitTy` (most recent binding at head). -/
abbrev FrameEnv := List (VarId × UnitTy)

/-- A stack of lexical frames, innermost scope at the head, outermost at the tail. -/
abbrev ScopeStack := List FrameEnv

/-- Looks up `x` within a single lexical frame (head shadows tail). -/
def lookupFrame (x : VarId) : FrameEnv → Option UnitTy
  | [] => none
  | (y, ty) :: rest => if y == x then some ty else lookupFrame x rest

/-- Looks up `x` along the lexical scope stack from innermost to outermost frame. -/
def lookupScope (x : VarId) : ScopeStack → Option UnitTy
  | [] => none
  | f :: fs =>
      match lookupFrame x f with
      | some ty => some ty
      | none    => lookupScope x fs

/-- Pushes a new lexical child frame onto the scope stack. -/
def pushFrame (f : FrameEnv) (st : ScopeStack) : ScopeStack :=
  f :: st

/-- Pops the innermost lexical frame, restoring the exact enclosing scope. -/
def popFrame : ScopeStack → ScopeStack
  | [] => []
  | _ :: fs => fs

/-- Binds `(x, ty)` in the innermost frame (creating one if empty),
    shadowing any prior binding of `x` without mutating enclosing frames. -/
def bindLocal (x : VarId) (ty : UnitTy) : ScopeStack → ScopeStack
  | [] => [[(x, ty)]]
  | f :: fs => ((x, ty) :: f) :: fs

/-- Constructs a fresh frame from a parameter/pattern binding list (last entry wins
    if duplicated, or head-first lookup via reverse). Here we bind left-to-right
    so later bindings in a parameter list shadow earlier ones if any. -/
def frameFromBindings (bs : List (VarId × UnitTy)) : FrameEnv :=
  bs.reverse

theorem lookupFrame_cons_eq (x : VarId) (ty : UnitTy) (f : FrameEnv) :
    lookupFrame x ((x, ty) :: f) = some ty := by
  simp [lookupFrame]

theorem lookupFrame_cons_ne {x y : VarId} (hne : y ≠ x) (ty : UnitTy) (f : FrameEnv) :
    lookupFrame x ((y, ty) :: f) = lookupFrame x f := by
  have h : (y == x) = false := by simp [hne]
  simp [lookupFrame, h]

/-- Exact shadowing on sequential `bindLocal` for the same variable name,
    regardless of any prior unit (or dimensionless binding) in any outer frame. -/
theorem lookupScope_bindLocal_eq (x : VarId) (ty : UnitTy) (st : ScopeStack) :
    lookupScope x (bindLocal x ty st) = some ty := by
  cases st <;> simp [bindLocal, lookupScope, lookupFrame]

/-- Frame preservation: `bindLocal x ty` never disturbs any distinct variable `y ≠ x`. -/
theorem lookupScope_bindLocal_ne {x y : VarId} (hne : x ≠ y) (ty : UnitTy) (st : ScopeStack) :
    lookupScope y (bindLocal x ty st) = lookupScope y st := by
  have hb : (x == y) = false := by simp [hne]
  cases st with
  | nil => simp [bindLocal, lookupScope, lookupFrame, hb]
  | cons f fs => simp [bindLocal, lookupScope, lookupFrame, hb]

/-- Exact shadowing when entering a child scope (`for`, `match` arm, `lambda`,
    `local fn`, or `loop`): any variable bound in the child frame shadows all
    outer bindings of the same name. -/
theorem lookupScope_pushFrame_shadow (x : VarId) (ty : UnitTy) (f : FrameEnv) (st : ScopeStack)
    (hf : lookupFrame x f = some ty) :
    lookupScope x (pushFrame f st) = some ty := by
  simp [pushFrame, lookupScope, hf]

/-- Exact lexical capture: any variable NOT bound in the child frame resolves
    to the exact binding in the enclosing `ScopeStack`. -/
theorem lookupScope_pushFrame_capture (x : VarId) (f : FrameEnv) (st : ScopeStack)
    (hf : lookupFrame x f = none) :
    lookupScope x (pushFrame f st) = lookupScope x st := by
  simp [pushFrame, lookupScope, hf]

/-- Exact scope isolation: exiting a child scope (`popFrame`) restores the
    exact enclosing `ScopeStack`, guaranteeing zero inner-scope leakage. -/
theorem popFrame_pushFrame (f : FrameEnv) (st : ScopeStack) :
    popFrame (pushFrame f st) = st := rfl

/-- Single-binder child scope shadowing (models `for x in iter` and `match #tag(x)`):
    replaces outer `x` with `newTy` inside the body, including stripping an outer
    SI unit to dimensionless `UnitVec.one`. -/
theorem single_binder_shadow_and_restore (x : VarId) (outerTy newTy : UnitTy) (st : ScopeStack)
    (houter : lookupScope x st = some outerTy) :
    let inner := pushFrame [(x, newTy)] st
    lookupScope x inner = some newTy ∧
    lookupScope x (popFrame inner) = some outerTy := by
  simp [pushFrame, popFrame, lookupScope, lookupFrame, houter]

/-! ## 5. Core Language AST (`Expr`, `Stmt`, `InterpPart`) -/

/-- Binary arithmetic operators with SI unit semantics. -/
inductive BinOp where
  | add
  | sub
  | mul
  | div
  deriving DecidableEq, Repr

mutual
/-- Parts of a `${...}` interpolated string literal. -/
inductive InterpPart where
  | lit  (s : String)
  | hole (e : Expr)
  deriving Repr

/-- Expressions covering SI unit algebra, lexical scoping, compound containers,
    control flow, closures, loops, and `${...}` string interpolation. -/
inductive Expr where
  | litScalar  (n : Int) (u : UnitVec)
  | litStr     (s : String)
  | litBool    (b : Bool)
  | var        (x : VarId)
  | withUnit   (e : Expr) (u : UnitVec)
  | withoutUnit (e : Expr)
  | neg        (e : Expr)
  | sqrt       (e : Expr)
  | bin        (op : BinOp) (lhs rhs : Expr)
  | ifExpr     (cond thn els : Expr)
  | block      (stmts : List Stmt) (tail : Expr)
  | structLit  (fields : List (FieldId × Expr))
  | fieldProj  (base : Expr) (fid : FieldId)
  | structWith (base : Expr) (fid : FieldId) (val : Expr)
  | arrayLit   (elems : List Expr)
  | arrayIdx   (arr idx : Expr)
  | arrayLen   (arr : Expr)
  | tupleLit   (slots : List Expr)
  | tupleProj  (tup : Expr) (idx : Nat)
  | tagLit     (tag : TagId) (payload : Expr) (unionArms : List (TagId × UnitTy))
  | forExpr    (var : VarId) (iter : Expr) (body : Expr)
  | matchExpr  (scrut : Expr) (arms : List (TagId × VarId × Expr))
  | lambda     (params : List (VarId × UnitTy)) (body : Expr)
  | call       (callee : Expr) (args : List Expr)
  | loopAcc    (idxVar accVar : VarId) (init step : Expr) (iters : Nat)
  | interp     (parts : List InterpPart)
  deriving Repr

/-- Sequential statements inside a block (evaluated strictly in source order
    with no forward-statement bleed). -/
inductive Stmt where
  | bind     (x : VarId) (rhs : Expr)
  | localFn  (fnVar : VarId) (params : List (VarId × UnitTy)) (retTy : UnitTy) (body : Expr)
  | exprStmt (e : Expr)
  deriving Repr
end

/-! ## 6. Executable Static Unit Inference (`inferExpr`, `checkStmts`) -/

/-- Combines two scalar SI units under binary operator `op` (fail-closed on
    incommensurable `+`/`-`). -/
def combineBinUnit (op : BinOp) (u1 u2 : UnitVec) : URes UnitVec :=
  match op with
  | .add | .sub =>
      if u1 == u2 then .ok u1 else .err (.addSubMismatch u1 u2)
  | .mul => .ok (UnitVec.mul u1 u2)
  | .div => .ok (UnitVec.div u1 u2)

/-- Checks that every argument type matches the corresponding parameter type. -/
def checkArgTypes : List UnitTy → List UnitTy → URes Unit
  | [], [] => .ok ()
  | p :: ps, a :: as =>
      if p.eqb a then checkArgTypes ps as
      else .err (.argUnitMismatch p a)
  | ps, as => .err (.argArityMismatch ps.length as.length)

theorem checkArgTypes_ok_eq :
    ∀ {ps as : List UnitTy}, checkArgTypes ps as = .ok () → ps = as
  | [], [], _ => rfl
  | p :: ps, a :: as, h => by
      simp only [checkArgTypes] at h
      cases heq : p.eqb a
      · rw [heq] at h; simp at h
      · rw [heq] at h; simp at h
        rw [UnitTy.eq_of_eqb heq, checkArgTypes_ok_eq h]
  | [], _ :: _, h | _ :: _, [], h => by simp [checkArgTypes] at h

-- Total, zero-trust static unit inference over the full C52 language.
-- Uses an explicit fuel parameter so Lean proves termination structurally
-- without `partial`.
mutual
def inferExpr : Nat → ScopeStack → Expr → URes UnitTy
  | 0, _, _ => .err .fuelExhausted
  | fuel + 1, st, e =>
    match e with
    | .litScalar _ u => .ok (.scalar u)
    | .litStr _ => .ok .str
    | .litBool _ => .ok .bool
    | .var x =>
        match lookupScope x st with
        | some ty => .ok ty
        | none    => .err (.unboundVar x)
    | .withUnit inner u =>
        match inferExpr fuel st inner with
        | .ok (.scalar _) => .ok (.scalar u)
        | .ok other       => .err (.nonScalarOp other)
        | .err err        => .err err
    | .withoutUnit inner =>
        match inferExpr fuel st inner with
        | .ok (.scalar _) => .ok (.scalar UnitVec.one)
        | .ok other       => .err (.nonScalarOp other)
        | .err err        => .err err
    | .neg inner =>
        match inferExpr fuel st inner with
        | .ok (.scalar u) => .ok (.scalar u)
        | .ok other       => .err (.nonScalarOp other)
        | .err err        => .err err
    | .sqrt inner =>
        match inferExpr fuel st inner with
        | .ok (.scalar u) =>
            match u.sqrt? with
            | some r => .ok (.scalar r)
            | none   => .err (.oddSqrtExponent u)
        | .ok other => .err (.nonScalarOp other)
        | .err err  => .err err
    | .bin op lhs rhs =>
        match inferExpr fuel st lhs with
        | .err err => .err err
        | .ok (.scalar u1) =>
            match inferExpr fuel st rhs with
            | .err err => .err err
            | .ok (.scalar u2) =>
                match combineBinUnit op u1 u2 with
                | .ok u3   => .ok (.scalar u3)
                | .err err => .err err
            | .ok other => .err (.nonScalarOp other)
        | .ok other => .err (.nonScalarOp other)
    | .ifExpr cond thn els =>
        match inferExpr fuel st cond with
        | .err err => .err err
        | .ok .bool =>
            match inferExpr fuel st thn, inferExpr fuel st els with
            | .ok t1, .ok t2 => joinUnitTy t1 t2
            | .err err, _    => .err err
            | _, .err err    => .err err
        | .ok other => .err (.condNotBool other)
    | .block stmts tail =>
        match checkStmts fuel (pushFrame [] st) stmts with
        | .err err => .err err
        | .ok st1  => inferExpr fuel st1 tail
    | .structLit fields =>
        match inferFields fuel st fields with
        | .ok fts  => .ok (.record fts)
        | .err err => .err err
    | .fieldProj base fid =>
        match inferExpr fuel st base with
        | .err err => .err err
        | .ok (.record fts) =>
            match lookupFieldTy fid fts with
            | some fty => .ok fty
            | none     => .err (.missingField fid)
        | .ok other => .err (.nonRecordField other)
    | .structWith base fid val =>
        match inferExpr fuel st base with
        | .err err => .err err
        | .ok (.record fts) =>
            match inferExpr fuel st val with
            | .err err => .err err
            | .ok vty =>
                match updateFieldTy fid vty fts with
                | some fts' => .ok (.record fts')
                | none      => .err (.missingField fid)
        | .ok other => .err (.nonRecordField other)
    | .arrayLit elems =>
        match inferExprList fuel st elems with
        | .err err => .err err
        | .ok []   => .err .emptyArrayUnknown
        | .ok (t0 :: ts) =>
            match joinUnitTyList (t0 :: ts) with
            | .ok ety  => .ok (.array ety)
            | .err (.branchMismatch a b) => .err (.arrayElemMismatch a b)
            | .err err => .err err
    | .arrayIdx arr idx =>
        match inferExpr fuel st arr with
        | .err err => .err err
        | .ok (.array ety) =>
            match inferExpr fuel st idx with
            | .err err => .err err
            | .ok (.scalar u) =>
                if u == UnitVec.one then .ok ety
                else .err (.indexNotDimensionless (.scalar u))
            | .ok other => .err (.indexNotDimensionless other)
        | .ok other => .err (.nonArrayIndex other)
    | .arrayLen arr =>
        match inferExpr fuel st arr with
        | .err err => .err err
        | .ok (.array _) => .ok (.scalar UnitVec.one)
        | .ok other      => .err (.nonArrayIndex other)
    | .tupleLit slots =>
        match inferExprList fuel st slots with
        | .ok sts  => .ok (.tuple sts)
        | .err err => .err err
    | .tupleProj tup idx =>
        match inferExpr fuel st tup with
        | .err err => .err err
        | .ok (.tuple sts) =>
            match sts[idx]? with
            | some sty => .ok sty
            | none     => .err (.tupleOutOfBounds idx sts.length)
        | .ok other => .err (.nonTupleProj other)
    | .tagLit tag payload arms =>
        match inferExpr fuel st payload with
        | .err err => .err err
        | .ok pty =>
            match lookupFieldTy tag arms with
            | some expected =>
                if expected.eqb pty then .ok (.tagged arms)
                else .err (.argUnitMismatch expected pty)
            | none => .err (.missingTagArm tag)
    | .forExpr var iter body =>
        match inferExpr fuel st iter with
        | .err err => .err err
        | .ok (.array ety) =>
            -- Exact shadowing: `var` is bound to `ety` in a fresh child frame
            let innerSt := pushFrame [(var, ety)] st
            match inferExpr fuel innerSt body with
            | .ok bty  => .ok (.array bty)
            | .err err => .err err
        | .ok other => .err (.nonArrayIndex other)
    | .matchExpr scrut arms =>
        match inferExpr fuel st scrut with
        | .err err => .err err
        | .ok (.tagged tagArms) =>
            match inferMatchArms fuel st tagArms arms with
            | .err err => .err err
            | .ok armTys => joinUnitTyList armTys
        | .ok other => .err (.nonTaggedMatch other)
    | .lambda params body =>
        -- Exact shadowing: parameters shadow outer names in a fresh child frame
        let innerSt := pushFrame (frameFromBindings params) st
        match inferExpr fuel innerSt body with
        | .ok retTy => .ok (.fn (params.map Prod.snd) retTy)
        | .err err  => .err err
    | .call callee args =>
        match inferExpr fuel st callee with
        | .err err => .err err
        | .ok (.fn paramTys retTy) =>
            match inferExprList fuel st args with
            | .err err => .err err
            | .ok argTys =>
                match checkArgTypes paramTys argTys with
                | .ok ()   => .ok retTy
                | .err err => .err err
        | .ok other => .err (.notCallable other)
    | .loopAcc idxVar accVar init step _iters =>
        match inferExpr fuel st init with
        | .err err => .err err
        | .ok initTy =>
            -- Inductive loop invariant: inside `step`, `idxVar` is dimensionless
            -- and `accVar` has `initTy` (shadowing any outer bindings); `step`
            -- MUST preserve `initTy` exactly!
            let loopSt := pushFrame (frameFromBindings [(idxVar, .scalar UnitVec.one), (accVar, initTy)]) st
            match inferExpr fuel loopSt step with
            | .err err => .err err
            | .ok stepTy =>
                if initTy.eqb stepTy then .ok initTy
                else .err (.loopUnitDrift initTy stepTy)
    | .interp parts =>
        match checkInterpParts fuel st parts with
        | .ok ()   => .ok .str
        | .err err => .err err

def inferExprList : Nat → ScopeStack → List Expr → URes (List UnitTy)
  | 0, _, _ => .err .fuelExhausted
  | _, _, [] => .ok []
  | fuel + 1, st, e :: es =>
      match inferExpr fuel st e with
      | .err err => .err err
      | .ok ty =>
          match inferExprList fuel st es with
          | .err err => .err err
          | .ok tys  => .ok (ty :: tys)

def inferFields : Nat → ScopeStack → List (FieldId × Expr) → URes (List (FieldId × UnitTy))
  | 0, _, _ => .err .fuelExhausted
  | _, _, [] => .ok []
  | fuel + 1, st, (fid, e) :: rest =>
      match inferExpr fuel st e with
      | .err err => .err err
      | .ok ty =>
          match inferFields fuel st rest with
          | .err err => .err err
          | .ok fts  => .ok ((fid, ty) :: fts)

def inferMatchArms : Nat → ScopeStack → List (TagId × UnitTy) →
    List (TagId × VarId × Expr) → URes (List UnitTy)
  | 0, _, _, _ => .err .fuelExhausted
  | _, _, _, [] => .ok []
  | fuel + 1, st, tagArms, (tag, patVar, body) :: rest =>
      match lookupFieldTy tag tagArms with
      | none => .err (.missingTagArm tag)
      | some payTy =>
          -- Exact pattern shadowing in a fresh child frame per arm
          let armSt := pushFrame [(patVar, payTy)] st
          match inferExpr fuel armSt body with
          | .err err => .err err
          | .ok bty =>
              match inferMatchArms fuel st tagArms rest with
              | .err err  => .err err
              | .ok btys  => .ok (bty :: btys)

def checkInterpParts : Nat → ScopeStack → List InterpPart → URes Unit
  | 0, _, _ => .err .fuelExhausted
  | _, _, [] => .ok ()
  | fuel + 1, st, .lit _ :: rest => checkInterpParts fuel st rest
  | fuel + 1, st, .hole e :: rest =>
      match inferExpr fuel st e with
      | .err err => .err err
      | .ok ty =>
          if isPrintableUnitTy ty then checkInterpParts fuel st rest
          else .err (.interpNonPrintable ty)

def checkStmts : Nat → ScopeStack → List Stmt → URes ScopeStack
  | 0, _, _ => .err .fuelExhausted
  | _, st, [] => .ok st
  | fuel + 1, st, s :: ss =>
      match s with
      | .bind x rhs =>
          match inferExpr fuel st rhs with
          | .err err => .err err
          | .ok ty   => checkStmts fuel (bindLocal x ty st) ss
      | .localFn fnVar params retTy body =>
          -- Local function body is checked in a fresh frame shadowing `params`;
          -- its own internal bindings do NOT leak to `st`, and `fnVar` is bound
          -- in `st` to `.fn (params.map Prod.snd) retTy`.
          let fnSt := pushFrame (frameFromBindings params) st
          match inferExpr fuel fnSt body with
          | .err err => .err err
          | .ok bodyTy =>
              if retTy.eqb bodyTy then
                checkStmts fuel (bindLocal fnVar (.fn (params.map Prod.snd) retTy) st) ss
              else
                .err (.localFnRetMismatch retTy bodyTy)
      | .exprStmt e =>
          match inferExpr fuel st e with
          | .err err => .err err
          | .ok _    => checkStmts fuel st ss
end

/-! ## 7. Ancestor-Path Scope Construction & No-Forward-Bleed Theorems -/

/-- Enclosing AST ancestor frame along the path from function entry to the
    current `${...}` interpolation site (modeling `m.frames` in `lower_interp.zed`). -/
inductive AncestorFrame where
  | blockPrefix   (stmts : List Stmt) (curIdx : Nat)
  | forScope      (var : VarId) (elemTy : UnitTy)
  | matchArmScope (patVar : VarId) (payloadTy : UnitTy)
  | lambdaScope   (params : List (VarId × UnitTy))
  | localFnScope  (params : List (VarId × UnitTy))
  | loopScope     (idxVar accVar : VarId) (accTy : UnitTy)
  deriving Repr

/-- Applies one ancestor frame to the lexical scope stack.
    CRITICAL C52 INVARIANT: `blockPrefix stmts curIdx` scans ONLY `stmts.take curIdx`
    — statements at indices `≥ curIdx` are NEVER visible (zero forward bleed). -/
def applyAncestorFrame (fuel : Nat) (st : ScopeStack) : AncestorFrame → URes ScopeStack
  | .blockPrefix stmts curIdx =>
      checkStmts fuel (pushFrame [] st) (stmts.take curIdx)
  | .forScope var elemTy =>
      .ok (pushFrame [(var, elemTy)] st)
  | .matchArmScope patVar payloadTy =>
      .ok (pushFrame [(patVar, payloadTy)] st)
  | .lambdaScope params =>
      .ok (pushFrame (frameFromBindings params) st)
  | .localFnScope params =>
      .ok (pushFrame (frameFromBindings params) st)
  | .loopScope idxVar accVar accTy =>
      .ok (pushFrame (frameFromBindings [(idxVar, .scalar UnitVec.one), (accVar, accTy)]) st)

/-- Builds the exact ancestor-path lexical unit environment from outermost to
    innermost frame. -/
def buildAncestorScope (fuel : Nat) (st : ScopeStack) : List AncestorFrame → URes ScopeStack
  | [] => .ok st
  | fr :: frs =>
      match applyAncestorFrame fuel st fr with
      | .ok st'  => buildAncestorScope fuel st' frs
      | .err err => .err err

/-- **Theorem (No Forward-Statement Bleed on Block Prefix)**:
    For ANY prefix `pfx` and ANY two trailing suffixes `sfx₁`, `sfx₂` placed at
    or after `curIdx = pfx.length`, `applyAncestorFrame` produces the EXACT SAME
    lexical scope stack. Statements declared after an interpolation site can
    NEVER bleed backwards into its unit environment. -/
theorem ancestor_no_forward_bleed (fuel : Nat) (st : ScopeStack)
    (pfx sfx₁ sfx₂ : List Stmt) :
    applyAncestorFrame fuel st (.blockPrefix (pfx ++ sfx₁) pfx.length) =
    applyAncestorFrame fuel st (.blockPrefix (pfx ++ sfx₂) pfx.length) := by
  simp [applyAncestorFrame]

/-- **Theorem (No Forward-Statement Bleed Along Arbitrary Ancestor Paths)**:
    Appending or mutating trailing statements after `pfx.length` in any ancestor
    block leaves the entire downstream `buildAncestorScope` invariant. -/
theorem ancestor_path_no_forward_bleed (fuel : Nat) (st : ScopeStack)
    (pfx sfx₁ sfx₂ : List Stmt) (rest : List AncestorFrame) :
    buildAncestorScope fuel st (.blockPrefix (pfx ++ sfx₁) pfx.length :: rest) =
    buildAncestorScope fuel st (.blockPrefix (pfx ++ sfx₂) pfx.length :: rest) := by
  unfold buildAncestorScope
  rw [ancestor_no_forward_bleed]

/-- **Theorem (Exact `for`-Loop Shadowing on Ancestor Path)**:
    Entering a `forScope x elemTy` shadows any outer binding of `x` with `elemTy`
    while preserving all distinct outer variables `y ≠ x`. -/
theorem ancestor_for_exact_shadow (fuel : Nat) (st : ScopeStack)
    (x y : VarId) (elemTy : UnitTy) (hne : x ≠ y) :
    ∃ st', applyAncestorFrame fuel st (.forScope x elemTy) = .ok st' ∧
      lookupScope x st' = some elemTy ∧
      lookupScope y st' = lookupScope y st := by
  refine ⟨pushFrame [(x, elemTy)] st, rfl, ?_, ?_⟩
  · simp [pushFrame, lookupScope, lookupFrame]
  · have hb : (x == y) = false := by simp [hne]
    simp [pushFrame, lookupScope, lookupFrame, hb]

/-- **Theorem (Exact `match`-Arm Pattern Shadowing on Ancestor Path)**:
    Entering a `matchArmScope x payTy` shadows any outer binding of `x` with `payTy`
    while preserving all distinct outer variables `y ≠ x`. -/
theorem ancestor_match_exact_shadow (fuel : Nat) (st : ScopeStack)
    (x y : VarId) (payTy : UnitTy) (hne : x ≠ y) :
    ∃ st', applyAncestorFrame fuel st (.matchArmScope x payTy) = .ok st' ∧
      lookupScope x st' = some payTy ∧
      lookupScope y st' = lookupScope y st := by
  refine ⟨pushFrame [(x, payTy)] st, rfl, ?_, ?_⟩
  · simp [pushFrame, lookupScope, lookupFrame]
  · have hb : (x == y) = false := by simp [hne]
    simp [pushFrame, lookupScope, lookupFrame, hb]

/-- **Theorem (Exact `lambda` Parameter Shadowing on Ancestor Path)**:
    Entering a single-parameter `lambdaScope [(x, pTy)]` shadows outer `x` with
    `pTy` while lexically capturing all distinct outer variables `y ≠ x`. -/
theorem ancestor_lambda_exact_shadow (fuel : Nat) (st : ScopeStack)
    (x y : VarId) (pTy : UnitTy) (hne : x ≠ y) :
    ∃ st', applyAncestorFrame fuel st (.lambdaScope [(x, pTy)]) = .ok st' ∧
      lookupScope x st' = some pTy ∧
      lookupScope y st' = lookupScope y st := by
  refine ⟨pushFrame [(x, pTy)] st, rfl, ?_, ?_⟩
  · simp [pushFrame, lookupScope, lookupFrame]
  · have hb : (x == y) = false := by simp [hne]
    simp [pushFrame, lookupScope, lookupFrame, hb]

/-- **Theorem (Exact `local fn` Parameter Shadowing on Ancestor Path)**:
    Entering a single-parameter `localFnScope [(x, pTy)]` shadows outer `x` with
    `pTy` while preserving non-shadowed outer bindings `y ≠ x`. -/
theorem ancestor_localFn_exact_shadow (fuel : Nat) (st : ScopeStack)
    (x y : VarId) (pTy : UnitTy) (hne : x ≠ y) :
    ∃ st', applyAncestorFrame fuel st (.localFnScope [(x, pTy)]) = .ok st' ∧
      lookupScope x st' = some pTy ∧
      lookupScope y st' = lookupScope y st := by
  refine ⟨pushFrame [(x, pTy)] st, rfl, ?_, ?_⟩
  · simp [pushFrame, lookupScope, lookupFrame]
  · have hb : (x == y) = false := by simp [hne]
    simp [pushFrame, lookupScope, lookupFrame, hb]

/-- **Theorem (Exact `loop` Index & Accumulator Shadowing on Ancestor Path)**:
    Entering `loopScope k acc accTy` (with `k ≠ acc`) binds `k` to dimensionless
    `scalar UnitVec.one` and `acc` to `accTy`, shadowing any outer `k` or `acc`. -/
theorem ancestor_loop_exact_shadow (fuel : Nat) (st : ScopeStack)
    (k acc y : VarId) (accTy : UnitTy) (hka : k ≠ acc) (hky : k ≠ y) (hay : acc ≠ y) :
    ∃ st', applyAncestorFrame fuel st (.loopScope k acc accTy) = .ok st' ∧
      lookupScope k st' = some (.scalar UnitVec.one) ∧
      lookupScope acc st' = some accTy ∧
      lookupScope y st' = lookupScope y st := by
  refine ⟨pushFrame [(acc, accTy), (k, .scalar UnitVec.one)] st, rfl, ?_, ?_, ?_⟩
  · have hb : (acc == k) = false := by simp [Ne.symm hka]
    simp [pushFrame, lookupScope, lookupFrame, hb]
  · simp [pushFrame, lookupScope, lookupFrame]
  · have hb1 : (acc == y) = false := by simp [hay]
    have hb2 : (k == y) = false := by simp [hky]
    simp [pushFrame, lookupScope, lookupFrame, hb1, hb2]

/-! ## 8. Declarative Static Typing Judgment (`HasUnitTy`, `StmtsCheck`) -/

mutual
/-- Fuel-independent declarative static typing judgment corresponding to `inferExpr`. -/
inductive HasUnitTy : ScopeStack → Expr → UnitTy → Prop where
  | litScalar (st : ScopeStack) (n : Int) (u : UnitVec) :
      HasUnitTy st (.litScalar n u) (.scalar u)
  | litStr (st : ScopeStack) (s : String) :
      HasUnitTy st (.litStr s) .str
  | litBool (st : ScopeStack) (b : Bool) :
      HasUnitTy st (.litBool b) .bool
  | var {st : ScopeStack} {x : VarId} {ty : UnitTy}
      (h : lookupScope x st = some ty) :
      HasUnitTy st (.var x) ty
  | withUnit {st : ScopeStack} {e : Expr} {u0 u : UnitVec}
      (he : HasUnitTy st e (.scalar u0)) :
      HasUnitTy st (.withUnit e u) (.scalar u)
  | withoutUnit {st : ScopeStack} {e : Expr} {u0 : UnitVec}
      (he : HasUnitTy st e (.scalar u0)) :
      HasUnitTy st (.withoutUnit e) (.scalar UnitVec.one)
  | neg {st : ScopeStack} {e : Expr} {u : UnitVec}
      (he : HasUnitTy st e (.scalar u)) :
      HasUnitTy st (.neg e) (.scalar u)
  | sqrt {st : ScopeStack} {e : Expr} {u r : UnitVec}
      (he : HasUnitTy st e (.scalar u))
      (hsq : u.sqrt? = some r) :
      HasUnitTy st (.sqrt e) (.scalar r)
  | bin {st : ScopeStack} {op : BinOp} {lhs rhs : Expr} {u1 u2 u3 : UnitVec}
      (hl : HasUnitTy st lhs (.scalar u1))
      (hr : HasUnitTy st rhs (.scalar u2))
      (hc : combineBinUnit op u1 u2 = .ok u3) :
      HasUnitTy st (.bin op lhs rhs) (.scalar u3)
  | ifExpr {st : ScopeStack} {cond thn els : Expr} {ty : UnitTy}
      (hc : HasUnitTy st cond .bool)
      (ht : HasUnitTy st thn ty)
      (he : HasUnitTy st els ty) :
      HasUnitTy st (.ifExpr cond thn els) ty
  | block {st st1 : ScopeStack} {stmts : List Stmt} {tail : Expr} {ty : UnitTy}
      (hs : StmtsCheck (pushFrame [] st) stmts st1)
      (ht : HasUnitTy st1 tail ty) :
      HasUnitTy st (.block stmts tail) ty
  | structLit {st : ScopeStack} {fields : List (FieldId × Expr)} {fts : List (FieldId × UnitTy)}
      (hf : FieldsHasTy st fields fts) :
      HasUnitTy st (.structLit fields) (.record fts)
  | fieldProj {st : ScopeStack} {base : Expr} {fts : List (FieldId × UnitTy)}
      {fid : FieldId} {fty : UnitTy}
      (hb : HasUnitTy st base (.record fts))
      (hl : lookupFieldTy fid fts = some fty) :
      HasUnitTy st (.fieldProj base fid) fty
  | structWith {st : ScopeStack} {base val : Expr} {fts fts' : List (FieldId × UnitTy)}
      {fid : FieldId} {vty : UnitTy}
      (hb : HasUnitTy st base (.record fts))
      (hv : HasUnitTy st val vty)
      (hu : updateFieldTy fid vty fts = some fts') :
      HasUnitTy st (.structWith base fid val) (.record fts')
  | arrayLit {st : ScopeStack} {elems : List Expr} {etys : List UnitTy} {ety : UnitTy}
      (he : ExprsHasTy st elems etys)
      (hne : etys ≠ [])
      (hall : ∀ t ∈ etys, t = ety) :
      HasUnitTy st (.arrayLit elems) (.array ety)
  | arrayIdx {st : ScopeStack} {arr idx : Expr} {ety : UnitTy}
      (ha : HasUnitTy st arr (.array ety))
      (hi : HasUnitTy st idx (.scalar UnitVec.one)) :
      HasUnitTy st (.arrayIdx arr idx) ety
  | arrayLen {st : ScopeStack} {arr : Expr} {ety : UnitTy}
      (ha : HasUnitTy st arr (.array ety)) :
      HasUnitTy st (.arrayLen arr) (.scalar UnitVec.one)
  | tupleLit {st : ScopeStack} {slots : List Expr} {sts : List UnitTy}
      (hs : ExprsHasTy st slots sts) :
      HasUnitTy st (.tupleLit slots) (.tuple sts)
  | tupleProj {st : ScopeStack} {tup : Expr} {sts : List UnitTy} {idx : Nat} {sty : UnitTy}
      (ht : HasUnitTy st tup (.tuple sts))
      (hi : sts[idx]? = some sty) :
      HasUnitTy st (.tupleProj tup idx) sty
  | tagLit {st : ScopeStack} {tag : TagId} {payload : Expr} {arms : List (TagId × UnitTy)}
      {pty : UnitTy}
      (hp : HasUnitTy st payload pty)
      (hl : lookupFieldTy tag arms = some pty) :
      HasUnitTy st (.tagLit tag payload arms) (.tagged arms)
  | forExpr {st : ScopeStack} {var : VarId} {iter body : Expr} {ety bty : UnitTy}
      (hi : HasUnitTy st iter (.array ety))
      (hb : HasUnitTy (pushFrame [(var, ety)] st) body bty) :
      HasUnitTy st (.forExpr var iter body) (.array bty)
  | matchExpr {st : ScopeStack} {scrut : Expr} {tagArms : List (TagId × UnitTy)}
      {arms : List (TagId × VarId × Expr)} {armTys : List UnitTy} {resTy : UnitTy}
      (hs : HasUnitTy st scrut (.tagged tagArms))
      (ha : MatchArmsHasTy st tagArms arms armTys)
      (hne : armTys ≠ [])
      (hall : ∀ t ∈ armTys, t = resTy) :
      HasUnitTy st (.matchExpr scrut arms) resTy
  | lambda {st : ScopeStack} {params : List (VarId × UnitTy)} {body : Expr} {retTy : UnitTy}
      (hb : HasUnitTy (pushFrame (frameFromBindings params) st) body retTy) :
      HasUnitTy st (.lambda params body) (.fn (params.map Prod.snd) retTy)
  | call {st : ScopeStack} {callee : Expr} {args : List Expr}
      {paramTys : List UnitTy} {retTy : UnitTy}
      (hc : HasUnitTy st callee (.fn paramTys retTy))
      (ha : ExprsHasTy st args paramTys) :
      HasUnitTy st (.call callee args) retTy
  | loopAcc {st : ScopeStack} {idxVar accVar : VarId} {init step : Expr}
      {iters : Nat} {accTy : UnitTy}
      (hi : HasUnitTy st init accTy)
      (hs : HasUnitTy
              (pushFrame (frameFromBindings [(idxVar, .scalar UnitVec.one), (accVar, accTy)]) st)
              step accTy) :
      HasUnitTy st (.loopAcc idxVar accVar init step iters) accTy
  | interp {st : ScopeStack} {parts : List InterpPart}
      (hp : InterpPartsOk st parts) :
      HasUnitTy st (.interp parts) .str

inductive ExprsHasTy : ScopeStack → List Expr → List UnitTy → Prop where
  | nil (st : ScopeStack) : ExprsHasTy st [] []
  | cons {st : ScopeStack} {e : Expr} {es : List Expr} {ty : UnitTy} {tys : List UnitTy}
      (he : HasUnitTy st e ty)
      (hes : ExprsHasTy st es tys) :
      ExprsHasTy st (e :: es) (ty :: tys)

inductive FieldsHasTy : ScopeStack → List (FieldId × Expr) → List (FieldId × UnitTy) → Prop where
  | nil (st : ScopeStack) : FieldsHasTy st [] []
  | cons {st : ScopeStack} {fid : FieldId} {e : Expr} {rest : List (FieldId × Expr)}
      {ty : UnitTy} {fts : List (FieldId × UnitTy)}
      (he : HasUnitTy st e ty)
      (hr : FieldsHasTy st rest fts) :
      FieldsHasTy st ((fid, e) :: rest) ((fid, ty) :: fts)

inductive MatchArmsHasTy : ScopeStack → List (TagId × UnitTy) →
    List (TagId × VarId × Expr) → List UnitTy → Prop where
  | nil (st : ScopeStack) (tagArms : List (TagId × UnitTy)) :
      MatchArmsHasTy st tagArms [] []
  | cons {st : ScopeStack} {tagArms : List (TagId × UnitTy)}
      {tag : TagId} {patVar : VarId} {body : Expr} {rest : List (TagId × VarId × Expr)}
      {payTy bty : UnitTy} {btys : List UnitTy}
      (hl : lookupFieldTy tag tagArms = some payTy)
      (hb : HasUnitTy (pushFrame [(patVar, payTy)] st) body bty)
      (hr : MatchArmsHasTy st tagArms rest btys) :
      MatchArmsHasTy st tagArms ((tag, patVar, body) :: rest) (bty :: btys)

inductive InterpPartsOk : ScopeStack → List InterpPart → Prop where
  | nil (st : ScopeStack) : InterpPartsOk st []
  | lit {st : ScopeStack} {s : String} {rest : List InterpPart}
      (hr : InterpPartsOk st rest) :
      InterpPartsOk st (.lit s :: rest)
  | hole {st : ScopeStack} {e : Expr} {ty : UnitTy} {rest : List InterpPart}
      (he : HasUnitTy st e ty)
      (hp : isPrintableUnitTy ty = true)
      (hr : InterpPartsOk st rest) :
      InterpPartsOk st (.hole e :: rest)

inductive StmtsCheck : ScopeStack → List Stmt → ScopeStack → Prop where
  | nil (st : ScopeStack) : StmtsCheck st [] st
  | bind {st st2 : ScopeStack} {x : VarId} {rhs : Expr} {ty : UnitTy} {ss : List Stmt}
      (hr : HasUnitTy st rhs ty)
      (hss : StmtsCheck (bindLocal x ty st) ss st2) :
      StmtsCheck st (.bind x rhs :: ss) st2
  | localFn {st st2 : ScopeStack} {fnVar : VarId} {params : List (VarId × UnitTy)}
      {retTy : UnitTy} {body : Expr} {ss : List Stmt}
      (hb : HasUnitTy (pushFrame (frameFromBindings params) st) body retTy)
      (hss : StmtsCheck (bindLocal fnVar (.fn (params.map Prod.snd) retTy) st) ss st2) :
      StmtsCheck st (.localFn fnVar params retTy body :: ss) st2
  | exprStmt {st st2 : ScopeStack} {e : Expr} {ty : UnitTy} {ss : List Stmt}
      (he : HasUnitTy st e ty)
      (hss : StmtsCheck st ss st2) :
      StmtsCheck st (.exprStmt e :: ss) st2
end

/-- **Theorem (Executable Static Checker Soundness)**:
    Whenever `inferExpr fuel st e = .ok ty`, the declarative judgment
    `HasUnitTy st e ty` holds (and similarly for expression lists, fields,
    match arms, interpolation parts, and statement lists). -/
theorem infer_sound_all :
    ∀ fuel : Nat,
      (∀ st e ty, inferExpr fuel st e = .ok ty → HasUnitTy st e ty) ∧
      (∀ st es tys, inferExprList fuel st es = .ok tys → ExprsHasTy st es tys) ∧
      (∀ st fs fts, inferFields fuel st fs = .ok fts → FieldsHasTy st fs fts) ∧
      (∀ st tagArms arms btys,
        inferMatchArms fuel st tagArms arms = .ok btys → MatchArmsHasTy st tagArms arms btys) ∧
      (∀ st parts, checkInterpParts fuel st parts = .ok () → InterpPartsOk st parts) ∧
      (∀ st ss st', checkStmts fuel st ss = .ok st' → StmtsCheck st ss st') := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro st e ty h; simp [inferExpr] at h
    · intro st es tys h; simp [inferExprList] at h
    · intro st fs fts h; simp [inferFields] at h
    · intro st tagArms arms btys h; simp [inferMatchArms] at h
    · intro st parts h; simp [checkInterpParts] at h
    · intro st ss st' h; simp [checkStmts] at h
  | succ f ih =>
    rcases ih with ⟨ihE, ihL, ihF, ihM, ihI, ihS⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- inferExpr
      intro st e ty h
      cases e with
      | litScalar n u =>
        simp [inferExpr] at h; subst h; exact .litScalar st n u
      | litStr s =>
        simp [inferExpr] at h; subst h; exact .litStr st s
      | litBool b =>
        simp [inferExpr] at h; subst h; exact .litBool st b
      | var x =>
        simp only [inferExpr] at h
        cases hl : lookupScope x st with
        | none => simp only [hl] at h; cases h
        | some t => simp only [hl] at h; cases h; exact .var hl
      | withUnit inner u =>
        simp only [inferExpr] at h
        cases hi : inferExpr f st inner with
        | err _ => simp only [hi] at h; cases h
        | ok t =>
          simp only [hi] at h
          cases t <;> simp at h
          subst h; exact .withUnit (ihE _ _ _ hi)
      | withoutUnit inner =>
        simp only [inferExpr] at h
        cases hi : inferExpr f st inner with
        | err _ => simp only [hi] at h; cases h
        | ok t =>
          simp only [hi] at h
          cases t <;> simp at h
          subst h; exact .withoutUnit (ihE _ _ _ hi)
      | neg inner =>
        simp only [inferExpr] at h
        cases hi : inferExpr f st inner with
        | err _ => simp only [hi] at h; cases h
        | ok t =>
          simp only [hi] at h
          cases t <;> simp at h
          subst h; exact .neg (ihE _ _ _ hi)
      | sqrt inner =>
        simp only [inferExpr] at h
        cases hi : inferExpr f st inner with
        | err _ => simp only [hi] at h; cases h
        | ok t =>
          simp only [hi] at h
          cases t with
          | scalar u =>
            cases hsq : u.sqrt? with
            | none => simp only [hsq] at h; cases h
            | some r => simp only [hsq] at h; cases h; exact .sqrt (ihE _ _ _ hi) hsq
          | _ => simp at h
      | bin op lhs rhs =>
        simp only [inferExpr] at h
        cases hl : inferExpr f st lhs with
        | err _ => simp only [hl] at h; cases h
        | ok tl =>
          simp only [hl] at h
          cases tl with
          | scalar u1 =>
            cases hr : inferExpr f st rhs with
            | err _ => simp only [hr] at h; cases h
            | ok tr =>
              simp only [hr] at h
              cases tr with
              | scalar u2 =>
                cases hc : combineBinUnit op u1 u2 with
                | err _ => simp only [hc] at h; cases h
                | ok u3 => simp only [hc] at h; cases h; exact .bin (ihE _ _ _ hl) (ihE _ _ _ hr) hc
              | _ => simp at h
          | _ => simp at h
      | ifExpr cond thn els =>
        simp only [inferExpr] at h
        cases hc : inferExpr f st cond with
        | err _ => simp only [hc] at h; cases h
        | ok tc =>
          simp only [hc] at h
          cases tc with
          | bool =>
            cases ht : inferExpr f st thn with
            | err _ => simp only [ht] at h; cases h
            | ok t1 =>
              simp only [ht] at h
              cases he : inferExpr f st els with
              | err _ => simp only [he] at h; cases h
              | ok t2 =>
                simp only [he] at h
                obtain ⟨heq, hty⟩ := joinUnitTy_ok_iff.mp h
                subst heq; subst hty
                exact .ifExpr (ihE _ _ _ hc) (ihE _ _ _ ht) (ihE _ _ _ he)
          | _ => simp at h
      | block stmts tail =>
        simp only [inferExpr] at h
        cases hs : checkStmts f (pushFrame [] st) stmts with
        | err _ => simp only [hs] at h; cases h
        | ok st1 =>
          simp only [hs] at h
          exact .block (ihS _ _ _ hs) (ihE _ _ _ h)
      | structLit fields =>
        simp only [inferExpr] at h
        cases hf : inferFields f st fields with
        | err _ => simp only [hf] at h; cases h
        | ok fts => simp only [hf] at h; cases h; exact .structLit (ihF _ _ _ hf)
      | fieldProj base fid =>
        simp only [inferExpr] at h
        cases hb : inferExpr f st base with
        | err _ => simp only [hb] at h; cases h
        | ok tb =>
          simp only [hb] at h
          cases tb with
          | record fts =>
            cases hl : lookupFieldTy fid fts with
            | none => simp only [hl] at h; cases h
            | some fty => simp only [hl] at h; cases h; exact .fieldProj (ihE _ _ _ hb) hl
          | _ => simp at h
      | structWith base fid val =>
        simp only [inferExpr] at h
        cases hb : inferExpr f st base with
        | err _ => simp only [hb] at h; cases h
        | ok tb =>
          simp only [hb] at h
          cases tb with
          | record fts =>
            cases hv : inferExpr f st val with
            | err _ => simp only [hv] at h; cases h
            | ok vty =>
              simp only [hv] at h
              cases hu : updateFieldTy fid vty fts with
              | none => simp only [hu] at h; cases h
              | some fts' =>
                simp only [hu] at h; cases h
                exact .structWith (ihE _ _ _ hb) (ihE _ _ _ hv) hu
          | _ => simp at h
      | arrayLit elems =>
        simp only [inferExpr] at h
        cases he : inferExprList f st elems with
        | err _ => simp only [he] at h; cases h
        | ok etys =>
          simp only [he] at h
          cases etys with
          | nil => simp at h
          | cons t0 ts =>
            cases hj : joinUnitTyList (t0 :: ts) with
            | err err =>
              simp only [hj] at h
              cases err <;> simp at h
            | ok ety =>
              simp only [hj] at h; cases h
              exact .arrayLit (ihL _ _ _ he) (by simp) (joinUnitTyList_mem_eq hj)
      | arrayIdx arr idx =>
        simp only [inferExpr] at h
        cases ha : inferExpr f st arr with
        | err _ => simp only [ha] at h; cases h
        | ok ta =>
          simp only [ha] at h
          cases ta with
          | array ety =>
            cases hi : inferExpr f st idx with
            | err _ => simp only [hi] at h; cases h
            | ok ti =>
              simp only [hi] at h
              cases ti with
              | scalar u =>
                cases hu : (u == UnitVec.one)
                · simp only [hu] at h; simp at h
                · simp only [hu] at h; simp at h
                  have hu1 : u = UnitVec.one := beq_iff_eq.mp hu
                  subst hu1; subst h
                  exact .arrayIdx (ihE _ _ _ ha) (ihE _ _ _ hi)
              | _ => simp at h
          | _ => simp at h
      | arrayLen arr =>
        simp only [inferExpr] at h
        cases ha : inferExpr f st arr with
        | err _ => simp only [ha] at h; cases h
        | ok ta =>
          simp only [ha] at h
          cases ta <;> simp at h
          subst h; exact .arrayLen (ihE _ _ _ ha)
      | tupleLit slots =>
        simp only [inferExpr] at h
        cases hs : inferExprList f st slots with
        | err _ => simp only [hs] at h; cases h
        | ok sts => simp only [hs] at h; cases h; exact .tupleLit (ihL _ _ _ hs)
      | tupleProj tup idx =>
        simp only [inferExpr] at h
        cases ht : inferExpr f st tup with
        | err _ => simp only [ht] at h; cases h
        | ok tt =>
          simp only [ht] at h
          cases tt with
          | tuple sts =>
            cases hi : sts[idx]? with
            | none => simp only [hi] at h; cases h
            | some sty => simp only [hi] at h; cases h; exact .tupleProj (ihE _ _ _ ht) hi
          | _ => simp at h
      | tagLit tag payload arms =>
        simp only [inferExpr] at h
        cases hp : inferExpr f st payload with
        | err _ => simp only [hp] at h; cases h
        | ok pty =>
          simp only [hp] at h
          cases hl : lookupFieldTy tag arms with
          | none => simp only [hl] at h; cases h
          | some expected =>
            simp only [hl] at h
            cases heq : expected.eqb pty
            · simp only [heq] at h; simp at h
            · simp only [heq] at h; simp at h
              have hpe : expected = pty := UnitTy.eq_of_eqb heq
              subst hpe; subst h
              exact .tagLit (ihE _ _ _ hp) hl
      | forExpr var iter body =>
        simp only [inferExpr] at h
        cases hi : inferExpr f st iter with
        | err _ => simp only [hi] at h; cases h
        | ok ti =>
          simp only [hi] at h
          cases ti with
          | array ety =>
            cases hb : inferExpr f (pushFrame [(var, ety)] st) body with
            | err _ => simp only [hb] at h; cases h
            | ok bty => simp only [hb] at h; cases h; exact .forExpr (ihE _ _ _ hi) (ihE _ _ _ hb)
          | _ => simp at h
      | matchExpr scrut arms =>
        simp only [inferExpr] at h
        cases hs : inferExpr f st scrut with
        | err _ => simp only [hs] at h; cases h
        | ok ts =>
          simp only [hs] at h
          cases ts with
          | tagged tagArms =>
            cases hm : inferMatchArms f st tagArms arms with
            | err _ => simp only [hm] at h; cases h
            | ok armTys =>
              simp only [hm] at h
              have hne : armTys ≠ [] := by
                intro hnil; subst hnil; simp [joinUnitTyList] at h
              exact .matchExpr (ihE _ _ _ hs) (ihM _ _ _ _ hm) hne (joinUnitTyList_mem_eq h)
          | _ => simp at h
      | lambda params body =>
        simp only [inferExpr] at h
        cases hb : inferExpr f (pushFrame (frameFromBindings params) st) body with
        | err _ => simp only [hb] at h; cases h
        | ok retTy => simp only [hb] at h; cases h; exact .lambda (ihE _ _ _ hb)
      | call callee args =>
        simp only [inferExpr] at h
        cases hc : inferExpr f st callee with
        | err _ => simp only [hc] at h; cases h
        | ok tc =>
          simp only [hc] at h
          cases tc with
          | fn paramTys retTy =>
            cases ha : inferExprList f st args with
            | err _ => simp only [ha] at h; cases h
            | ok argTys =>
              simp only [ha] at h
              cases hchk : checkArgTypes paramTys argTys with
              | err _ => simp only [hchk] at h; cases h
              | ok u =>
                simp only [hchk] at h; cases h
                have hpe := checkArgTypes_ok_eq hchk
                subst hpe
                exact .call (ihE _ _ _ hc) (ihL _ _ _ ha)
          | _ => simp at h
      | loopAcc idxVar accVar init step iters =>
        simp only [inferExpr] at h
        cases hi : inferExpr f st init with
        | err _ => simp only [hi] at h; cases h
        | ok initTy =>
          simp only [hi] at h
          cases hs : inferExpr f
              (pushFrame (frameFromBindings [(idxVar, .scalar UnitVec.one), (accVar, initTy)]) st)
              step with
          | err _ => simp only [hs] at h; cases h
          | ok stepTy =>
            simp only [hs] at h
            cases heq : initTy.eqb stepTy
            · simp only [heq] at h; simp at h
            · simp only [heq] at h; simp at h
              have hse : initTy = stepTy := UnitTy.eq_of_eqb heq
              subst hse; subst h
              exact .loopAcc (ihE _ _ _ hi) (ihE _ _ _ hs)
      | interp parts =>
        simp only [inferExpr] at h
        cases hp : checkInterpParts f st parts with
        | err _ => simp only [hp] at h; cases h
        | ok u => simp only [hp] at h; cases h; exact .interp (ihI _ _ hp)
    · -- inferExprList
      intro st es tys h
      cases es with
      | nil => simp [inferExprList] at h; subst h; exact .nil st
      | cons e rest =>
        simp only [inferExprList] at h
        cases he : inferExpr f st e with
        | err _ => simp only [he] at h; cases h
        | ok ty =>
          simp only [he] at h
          cases hr : inferExprList f st rest with
          | err _ => simp only [hr] at h; cases h
          | ok rtys => simp only [hr] at h; cases h; exact .cons (ihE _ _ _ he) (ihL _ _ _ hr)
    · -- inferFields
      intro st fs fts h
      cases fs with
      | nil => simp [inferFields] at h; subst h; exact .nil st
      | cons kv rest =>
        rcases kv with ⟨fid, e⟩
        simp only [inferFields] at h
        cases he : inferExpr f st e with
        | err _ => simp only [he] at h; cases h
        | ok ty =>
          simp only [he] at h
          cases hr : inferFields f st rest with
          | err _ => simp only [hr] at h; cases h
          | ok rfts => simp only [hr] at h; cases h; exact .cons (ihE _ _ _ he) (ihF _ _ _ hr)
    · -- inferMatchArms
      intro st tagArms arms btys h
      cases arms with
      | nil => simp [inferMatchArms] at h; subst h; exact .nil st tagArms
      | cons arm rest =>
        rcases arm with ⟨tag, patVar, body⟩
        simp only [inferMatchArms] at h
        cases hl : lookupFieldTy tag tagArms with
        | none => simp only [hl] at h; cases h
        | some payTy =>
          simp only [hl] at h
          cases hb : inferExpr f (pushFrame [(patVar, payTy)] st) body with
          | err _ => simp only [hb] at h; cases h
          | ok bty =>
            simp only [hb] at h
            cases hr : inferMatchArms f st tagArms rest with
            | err _ => simp only [hr] at h; cases h
            | ok rbtys =>
              simp only [hr] at h; cases h
              exact .cons hl (ihE _ _ _ hb) (ihM _ _ _ _ hr)
    · -- checkInterpParts
      intro st parts h
      cases parts with
      | nil => exact .nil st
      | cons p rest =>
        cases p with
        | lit s =>
          simp only [checkInterpParts] at h
          exact .lit (ihI _ _ h)
        | hole e =>
          simp only [checkInterpParts] at h
          cases he : inferExpr f st e with
          | err _ => simp only [he] at h; cases h
          | ok ty =>
            simp only [he] at h
            cases hp : isPrintableUnitTy ty
            · simp only [hp] at h; simp at h
            · simp only [hp] at h; simp at h
              exact .hole (ihE _ _ _ he) hp (ihI _ _ h)
    · -- checkStmts
      intro st ss st' h
      cases ss with
      | nil => simp [checkStmts] at h; subst h; exact .nil st
      | cons s rest =>
        cases s with
        | bind x rhs =>
          simp only [checkStmts] at h
          cases hr : inferExpr f st rhs with
          | err _ => simp only [hr] at h; cases h
          | ok ty =>
            simp only [hr] at h
            exact .bind (ihE _ _ _ hr) (ihS _ _ _ h)
        | localFn fnVar params retTy body =>
          simp only [checkStmts] at h
          cases hb : inferExpr f (pushFrame (frameFromBindings params) st) body with
          | err _ => simp only [hb] at h; cases h
          | ok bty =>
            simp only [hb] at h
            cases heq : retTy.eqb bty
            · simp only [heq] at h; simp at h
            · simp only [heq] at h; simp at h
              have hbe : retTy = bty := UnitTy.eq_of_eqb heq
              subst hbe
              exact .localFn (ihE _ _ _ hb) (ihS _ _ _ h)
        | exprStmt e =>
          simp only [checkStmts] at h
          cases he : inferExpr f st e with
          | err _ => simp only [he] at h; cases h
          | ok ty =>
            simp only [he] at h
            exact .exprStmt (ihE _ _ _ he) (ihS _ _ _ h)

theorem inferExpr_sound {fuel : Nat} {st : ScopeStack} {e : Expr} {ty : UnitTy}
    (h : inferExpr fuel st e = .ok ty) : HasUnitTy st e ty :=
  (infer_sound_all fuel).1 st e ty h

/-! ## 9. Dynamic Operational Semantics (`Val`, `DynScope`, `evalExpr`) & Soundness -/

/-- Runtime values carrying their exact dynamic SI physical units on scalars
    and capturing lexical environments in closures. -/
inductive Val where
  | vScalar  (n : Int) (u : UnitVec)
  | vStr     (s : String)
  | vBool    (b : Bool)
  | vArray   (elems : List Val)
  | vTuple   (slots : List Val)
  | vRecord  (fields : List (Nat × Val))
  | vTagged  (tag : Nat) (payload : Val)
  | vClosure (captured : List (List (Nat × Val))) (params : List Nat) (body : Expr)
  deriving Repr

abbrev DynFrame := List (VarId × Val)
abbrev DynScope := List DynFrame

def lookupDynFrame (x : VarId) : DynFrame → Option Val
  | [] => none
  | (y, v) :: rest => if y == x then some v else lookupDynFrame x rest

def lookupDyn (x : VarId) : DynScope → Option Val
  | [] => none
  | f :: fs =>
      match lookupDynFrame x f with
      | some v => some v
      | none   => lookupDyn x fs

def pushDynFrame (f : DynFrame) (ds : DynScope) : DynScope := f :: ds

def bindDynLocal (x : VarId) (v : Val) : DynScope → DynScope
  | [] => [[(x, v)]]
  | f :: fs => ((x, v) :: f) :: fs

def dynFrameFromBindings (bs : List (VarId × Val)) : DynFrame := bs.reverse

def lookupFieldVal (fid : FieldId) : List (FieldId × Val) → Option Val
  | [] => none
  | (k, v) :: rest => if k == fid then some v else lookupFieldVal fid rest

def updateFieldVal (fid : FieldId) (nv : Val) :
    List (FieldId × Val) → Option (List (FieldId × Val))
  | [] => none
  | (k, v) :: rest =>
      if k == fid then some ((k, nv) :: rest)
      else match updateFieldVal fid nv rest with
           | some rest' => some ((k, v) :: rest')
           | none => none

/-- Structurally recursive integer square root (reduces cleanly in kernel). -/
def natSqrtAux : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | k + 1, n, best =>
      if (best + 1) * (best + 1) ≤ n then natSqrtAux k n (best + 1) else best

def natSqrt (n : Nat) : Nat := natSqrtAux n n 0

/-- Integer square root helper (exact non-negative integer root for dynamic evaluation). -/
def intSqrtApprox (n : Int) : Int :=
  if n ≤ 0 then 0 else Int.ofNat (natSqrt n.toNat)

/-- Dynamic evaluation errors (distinguishing benign runtime traps like
    out-of-bounds array index or division by zero from unit-soundness bugs!). -/
inductive DynErr where
  | runtimeTrap
  | unitViolation
  | fuelExhausted
  deriving DecidableEq, Repr

inductive DRes (α : Type) where
  | ok (v : α)
  | err (e : DynErr)
  deriving Repr

/-- Formats a runtime `Val` into its dynamically unit-tagged interpolated string. -/
def formatValDyn : Val → Option String
  | .vScalar n u => some (formatScalarWithUnit n u)
  | .vStr s      => some s
  | .vBool true  => some "true"
  | .vBool false => some "false"
  | _            => none

/-- Look up a matching arm in a `match` expression by `TagId`. -/
def findMatchArm (tag : TagId) : List (TagId × VarId × Expr) → Option (VarId × Expr)
  | [] => none
  | (t, v, body) :: rest => if t == tag then some (v, body) else findMatchArm tag rest

-- Total dynamic evaluator tracking exact physical SI units at runtime.
mutual
def evalExpr : Nat → DynScope → Expr → DRes Val
  | 0, _, _ => .err .fuelExhausted
  | fuel + 1, ds, e =>
    match e with
    | .litScalar n u => .ok (.vScalar n u)
    | .litStr s => .ok (.vStr s)
    | .litBool b => .ok (.vBool b)
    | .var x =>
        match lookupDyn x ds with
        | some v => .ok v
        | none   => .err .unitViolation
    | .withUnit inner u =>
        match evalExpr fuel ds inner with
        | .ok (.vScalar n _) => .ok (.vScalar n u)
        | .ok _              => .err .unitViolation
        | .err err           => .err err
    | .withoutUnit inner =>
        match evalExpr fuel ds inner with
        | .ok (.vScalar n _) => .ok (.vScalar n UnitVec.one)
        | .ok _              => .err .unitViolation
        | .err err           => .err err
    | .neg inner =>
        match evalExpr fuel ds inner with
        | .ok (.vScalar n u) => .ok (.vScalar (-n) u)
        | .ok _              => .err .unitViolation
        | .err err           => .err err
    | .sqrt inner =>
        match evalExpr fuel ds inner with
        | .ok (.vScalar n u) =>
            match u.sqrt? with
            | some r => .ok (.vScalar (intSqrtApprox n) r)
            | none   => .err .unitViolation
        | .ok _    => .err .unitViolation
        | .err err => .err err
    | .bin op lhs rhs =>
        match evalExpr fuel ds lhs with
        | .err err => .err err
        | .ok (.vScalar n1 u1) =>
            match evalExpr fuel ds rhs with
            | .err err => .err err
            | .ok (.vScalar n2 u2) =>
                match op with
                | .add =>
                    if u1 == u2 then .ok (.vScalar (n1 + n2) u1)
                    else .err .unitViolation
                | .sub =>
                    if u1 == u2 then .ok (.vScalar (n1 - n2) u1)
                    else .err .unitViolation
                | .mul => .ok (.vScalar (n1 * n2) (UnitVec.mul u1 u2))
                | .div =>
                    if n2 == 0 then .err .runtimeTrap
                    else .ok (.vScalar (n1 / n2) (UnitVec.div u1 u2))
            | .ok _ => .err .unitViolation
        | .ok _ => .err .unitViolation
    | .ifExpr cond thn els =>
        match evalExpr fuel ds cond with
        | .err err => .err err
        | .ok (.vBool true)  => evalExpr fuel ds thn
        | .ok (.vBool false) => evalExpr fuel ds els
        | .ok _ => .err .unitViolation
    | .block stmts tail =>
        match evalStmts fuel (pushDynFrame [] ds) stmts with
        | .err err => .err err
        | .ok ds1  => evalExpr fuel ds1 tail
    | .structLit fields =>
        match evalFields fuel ds fields with
        | .ok fvs  => .ok (.vRecord fvs)
        | .err err => .err err
    | .fieldProj base fid =>
        match evalExpr fuel ds base with
        | .err err => .err err
        | .ok (.vRecord fvs) =>
            match lookupFieldVal fid fvs with
            | some v => .ok v
            | none   => .err .unitViolation
        | .ok _ => .err .unitViolation
    | .structWith base fid val =>
        match evalExpr fuel ds base with
        | .err err => .err err
        | .ok (.vRecord fvs) =>
            match evalExpr fuel ds val with
            | .err err => .err err
            | .ok nv =>
                match updateFieldVal fid nv fvs with
                | some fvs' => .ok (.vRecord fvs')
                | none      => .err .unitViolation
        | .ok _ => .err .unitViolation
    | .arrayLit elems =>
        match evalExprList fuel ds elems with
        | .ok vs   => .ok (.vArray vs)
        | .err err => .err err
    | .arrayIdx arr idx =>
        match evalExpr fuel ds arr with
        | .err err => .err err
        | .ok (.vArray vs) =>
            match evalExpr fuel ds idx with
            | .err err => .err err
            | .ok (.vScalar i u) =>
                if u != UnitVec.one then .err .unitViolation
                else if i < 0 then .err .runtimeTrap
                else match vs[i.toNat]? with
                     | some v => .ok v
                     | none   => .err .runtimeTrap
            | .ok _ => .err .unitViolation
        | .ok _ => .err .unitViolation
    | .arrayLen arr =>
        match evalExpr fuel ds arr with
        | .err err => .err err
        | .ok (.vArray vs) => .ok (.vScalar (Int.ofNat vs.length) UnitVec.one)
        | .ok _ => .err .unitViolation
    | .tupleLit slots =>
        match evalExprList fuel ds slots with
        | .ok vs   => .ok (.vTuple vs)
        | .err err => .err err
    | .tupleProj tup idx =>
        match evalExpr fuel ds tup with
        | .err err => .err err
        | .ok (.vTuple vs) =>
            match vs[idx]? with
            | some v => .ok v
            | none   => .err .unitViolation
        | .ok _ => .err .unitViolation
    | .tagLit tag payload _ =>
        match evalExpr fuel ds payload with
        | .ok pv   => .ok (.vTagged tag pv)
        | .err err => .err err
    | .forExpr var iter body =>
        match evalExpr fuel ds iter with
        | .err err => .err err
        | .ok (.vArray vs) =>
            match evalForElems fuel ds var body vs with
            | .ok out  => .ok (.vArray out)
            | .err err => .err err
        | .ok _ => .err .unitViolation
    | .matchExpr scrut arms =>
        match evalExpr fuel ds scrut with
        | .err err => .err err
        | .ok (.vTagged tag pv) =>
            match findMatchArm tag arms with
            | some (patVar, body) => evalExpr fuel (pushDynFrame [(patVar, pv)] ds) body
            | none => .err .runtimeTrap
        | .ok _ => .err .unitViolation
    | .lambda params body =>
        .ok (.vClosure ds (params.map Prod.fst) body)
    | .call callee args =>
        match evalExpr fuel ds callee with
        | .err err => .err err
        | .ok (.vClosure cap paramNames body) =>
            match evalExprList fuel ds args with
            | .err err => .err err
            | .ok argVals =>
                if paramNames.length == argVals.length then
                  evalExpr fuel (pushDynFrame (dynFrameFromBindings (paramNames.zip argVals)) cap) body
                else
                  .err .unitViolation
        | .ok _ => .err .unitViolation
    | .loopAcc idxVar accVar init step iters =>
        match evalExpr fuel ds init with
        | .err err => .err err
        | .ok acc0 => evalLoopSteps fuel ds idxVar accVar step 0 iters acc0
    | .interp parts =>
        match evalInterpParts fuel ds parts with
        | .ok s    => .ok (.vStr s)
        | .err err => .err err

def evalExprList : Nat → DynScope → List Expr → DRes (List Val)
  | 0, _, _ => .err .fuelExhausted
  | _, _, [] => .ok []
  | fuel + 1, ds, e :: es =>
      match evalExpr fuel ds e with
      | .err err => .err err
      | .ok v =>
          match evalExprList fuel ds es with
          | .err err => .err err
          | .ok vs   => .ok (v :: vs)

def evalFields : Nat → DynScope → List (FieldId × Expr) → DRes (List (FieldId × Val))
  | 0, _, _ => .err .fuelExhausted
  | _, _, [] => .ok []
  | fuel + 1, ds, (fid, e) :: rest =>
      match evalExpr fuel ds e with
      | .err err => .err err
      | .ok v =>
          match evalFields fuel ds rest with
          | .err err => .err err
          | .ok fvs  => .ok ((fid, v) :: fvs)

def evalForElems : Nat → DynScope → VarId → Expr → List Val → DRes (List Val)
  | 0, _, _, _, _ => .err .fuelExhausted
  | _, _, _, _, [] => .ok []
  | fuel + 1, ds, var, body, v :: vs =>
      match evalExpr fuel (pushDynFrame [(var, v)] ds) body with
      | .err err => .err err
      | .ok bv =>
          match evalForElems fuel ds var body vs with
          | .err err => .err err
          | .ok bvs  => .ok (bv :: bvs)

def evalLoopSteps : Nat → DynScope → VarId → VarId → Expr → Nat → Nat → Val → DRes Val
  | 0, _, _, _, _, _, _, _ => .err .fuelExhausted
  | _, _, _, _, _, _, 0, acc => .ok acc
  | fuel + 1, ds, idxVar, accVar, step, k, rem + 1, acc =>
      let lds := pushDynFrame
        (dynFrameFromBindings [(idxVar, .vScalar (Int.ofNat k) UnitVec.one), (accVar, acc)]) ds
      match evalExpr fuel lds step with
      | .err err  => .err err
      | .ok acc'  => evalLoopSteps fuel ds idxVar accVar step (k + 1) rem acc'

def evalInterpParts : Nat → DynScope → List InterpPart → DRes String
  | 0, _, _ => .err .fuelExhausted
  | _, _, [] => .ok ""
  | fuel + 1, ds, .lit s :: rest =>
      match evalInterpParts fuel ds rest with
      | .ok tail => .ok (s ++ tail)
      | .err err => .err err
  | fuel + 1, ds, .hole e :: rest =>
      match evalExpr fuel ds e with
      | .err err => .err err
      | .ok v =>
          match formatValDyn v with
          | none => .err .unitViolation
          | some vs =>
              match evalInterpParts fuel ds rest with
              | .ok tail => .ok (vs ++ tail)
              | .err err => .err err

def evalStmts : Nat → DynScope → List Stmt → DRes DynScope
  | 0, _, _ => .err .fuelExhausted
  | _, ds, [] => .ok ds
  | fuel + 1, ds, s :: ss =>
      match s with
      | .bind x rhs =>
          match evalExpr fuel ds rhs with
          | .err err => .err err
          | .ok v    => evalStmts fuel (bindDynLocal x v ds) ss
      | .localFn fnVar params _retTy body =>
          let clo : Val := .vClosure ds (params.map Prod.fst) body
          evalStmts fuel (bindDynLocal fnVar clo ds) ss
      | .exprStmt e =>
          match evalExpr fuel ds e with
          | .err err => .err err
          | .ok _    => evalStmts fuel ds ss
end

/-! ## 10. Semantic Value-Type Correspondence (`ValHasTy`) & Preservation Theorems -/

/-- Semantic typing relation between dynamic values `Val` and static unit types
    `UnitTy`. Strictly positive in `ValHasTy`, supporting higher-order closures
    whose captured environments match a static `ScopeStack`. -/
inductive ValHasTy : Val → UnitTy → Prop where
  | vScalar (n : Int) (u : UnitVec) :
      ValHasTy (.vScalar n u) (.scalar u)
  | vStr (s : String) :
      ValHasTy (.vStr s) .str
  | vBool (b : Bool) :
      ValHasTy (.vBool b) .bool
  | vArray {elems : List Val} {ety : UnitTy}
      (hall : ∀ v ∈ elems, ValHasTy v ety) :
      ValHasTy (.vArray elems) (.array ety)
  | vTuple {slots : List Val} {sts : List UnitTy}
      (hlen : slots.length = sts.length)
      (hall : ∀ (i : Nat) v ty, slots[i]? = some v → sts[i]? = some ty → ValHasTy v ty) :
      ValHasTy (.vTuple slots) (.tuple sts)
  | vRecord {fvs : List (Nat × Val)} {fts : List (Nat × UnitTy)}
      (hkeys : fvs.map Prod.fst = fts.map Prod.fst)
      (hfieldsDom : ∀ fid ty, lookupFieldTy fid fts = some ty → lookupFieldVal fid fvs ≠ none)
      (hfieldsVal : ∀ fid ty v, lookupFieldTy fid fts = some ty → lookupFieldVal fid fvs = some v → ValHasTy v ty) :
      ValHasTy (.vRecord fvs) (.record fts)
  | vTagged {tag : Nat} {pv : Val} {arms : List (Nat × UnitTy)} {pty : UnitTy}
      (hl : lookupFieldTy tag arms = some pty)
      (hp : ValHasTy pv pty) :
      ValHasTy (.vTagged tag pv) (.tagged arms)
  | vClosure {cap : DynScope} {capSt : ScopeStack}
      {params : List (VarId × UnitTy)} {body : Expr} {retTy : UnitTy}
      (hcapDom : ∀ x ty, lookupScope x capSt = some ty → lookupDyn x cap ≠ none)
      (hcapVal : ∀ x ty v, lookupScope x capSt = some ty → lookupDyn x cap = some v → ValHasTy v ty)
      (hbody : HasUnitTy (pushFrame (frameFromBindings params) capSt) body retTy) :
      ValHasTy (.vClosure cap (params.map Prod.fst) body) (.fn (params.map Prod.snd) retTy)


/-- Dynamic-to-static lexical scope correspondence invariant. -/
def ScopeMatches (ds : DynScope) (st : ScopeStack) : Prop :=
  ∀ x ty, lookupScope x st = some ty → ∃ v, lookupDyn x ds = some v ∧ ValHasTy v ty

private theorem scopeMatches_of_dom_val {ds : DynScope} {st : ScopeStack}
    (hdom : ∀ x ty, lookupScope x st = some ty → lookupDyn x ds ≠ none)
    (hval : ∀ x ty v, lookupScope x st = some ty → lookupDyn x ds = some v → ValHasTy v ty) :
    ScopeMatches ds st := by
  intro x ty hl
  have hne := hdom x ty hl
  cases hd : lookupDyn x ds with
  | none => exact False.elim (hne hd)
  | some v => exact ⟨v, rfl, hval x ty v hl hd⟩

private theorem mk_vRecord {fvs : List (Nat × Val)} {fts : List (Nat × UnitTy)}
    (hkeys : fvs.map Prod.fst = fts.map Prod.fst)
    (hfields : ∀ fid ty, lookupFieldTy fid fts = some ty →
      ∃ v, lookupFieldVal fid fvs = some v ∧ ValHasTy v ty) :
    ValHasTy (.vRecord fvs) (.record fts) := by
  refine .vRecord hkeys ?_ ?_
  · intro fid ty hl hnone
    obtain ⟨v, hlv, _⟩ := hfields fid ty hl
    rw [hnone] at hlv; cases hlv
  · intro fid ty v hl hlv
    obtain ⟨v', hlv', hv'⟩ := hfields fid ty hl
    rw [hlv] at hlv'; cases hlv'; exact hv'

private theorem vRecord_lookup {fvs : List (Nat × Val)} {fts : List (Nat × UnitTy)}
    (hdom : ∀ fid ty, lookupFieldTy fid fts = some ty → lookupFieldVal fid fvs ≠ none)
    (hval : ∀ fid ty v, lookupFieldTy fid fts = some ty → lookupFieldVal fid fvs = some v → ValHasTy v ty)
    {fid : FieldId} {ty : UnitTy} (hl : lookupFieldTy fid fts = some ty) :
    ∃ v, lookupFieldVal fid fvs = some v ∧ ValHasTy v ty := by
  have hne := hdom fid ty hl
  cases hlv : lookupFieldVal fid fvs with
  | none => exact False.elim (hne hlv)
  | some v => exact ⟨v, rfl, hval fid ty v hl hlv⟩

private theorem mk_vClosure {cap : DynScope} {capSt : ScopeStack}
    {params : List (VarId × UnitTy)} {body : Expr} {retTy : UnitTy}
    (hsm : ScopeMatches cap capSt)
    (hbody : HasUnitTy (pushFrame (frameFromBindings params) capSt) body retTy) :
    ValHasTy (.vClosure cap (params.map Prod.fst) body) (.fn (params.map Prod.snd) retTy) := by
  refine .vClosure ?_ ?_ hbody
  · intro x ty hl hnone
    obtain ⟨v, hd, _⟩ := hsm x ty hl
    rw [hnone] at hd; cases hd
  · intro x ty v hl hd
    obtain ⟨v', hd', hv'⟩ := hsm x ty hl
    rw [hd] at hd'; cases hd'; exact hv'


theorem scopeMatches_pushFrame_empty {ds : DynScope} {st : ScopeStack}
    (h : ScopeMatches ds st) : ScopeMatches (pushDynFrame [] ds) (pushFrame [] st) := by
  intro x ty hl
  simp only [pushFrame, lookupScope, lookupFrame] at hl
  obtain ⟨v, hd, hv⟩ := h x ty hl
  exact ⟨v, by simp [pushDynFrame, lookupDyn, lookupDynFrame, hd], hv⟩

theorem scopeMatches_bindLocal {ds : DynScope} {st : ScopeStack}
    {x : VarId} {v : Val} {ty : UnitTy}
    (hm : ScopeMatches ds st) (hv : ValHasTy v ty) :
    ScopeMatches (bindDynLocal x v ds) (bindLocal x ty st) := by
  intro y ty' hl
  by_cases hxy : x = y
  · subst hxy
    rw [lookupScope_bindLocal_eq] at hl
    cases hl
    refine ⟨v, ?_, hv⟩
    cases ds <;> simp [bindDynLocal, lookupDyn, lookupDynFrame]
  · rw [lookupScope_bindLocal_ne hxy] at hl
    obtain ⟨v', hd, hv'⟩ := hm y ty' hl
    refine ⟨v', ?_, hv'⟩
    have hb : (x == y) = false := by simp [hxy]
    cases ds with
    | nil => simp [lookupDyn] at hd
    | cons f fs => simpa [bindDynLocal, lookupDyn, lookupDynFrame, hb] using hd

theorem scopeMatches_pushSingle {ds : DynScope} {st : ScopeStack}
    {x : VarId} {v : Val} {ty : UnitTy}
    (hm : ScopeMatches ds st) (hv : ValHasTy v ty) :
    ScopeMatches (pushDynFrame [(x, v)] ds) (pushFrame [(x, ty)] st) := by
  intro y ty' hl
  by_cases hxy : x = y
  · subst hxy
    simp [pushFrame, lookupScope, lookupFrame] at hl
    subst hl
    exact ⟨v, by simp [pushDynFrame, lookupDyn, lookupDynFrame], hv⟩
  · have hb : (x == y) = false := by simp [hxy]
    simp [pushFrame, lookupScope, lookupFrame, hb] at hl
    obtain ⟨v', hd, hv'⟩ := hm y ty' hl
    exact ⟨v', by simp [pushDynFrame, lookupDyn, lookupDynFrame, hb, hd], hv'⟩

/-- Helper lemma: looking up in zipped reverse bindings preserves `ValHasTy`
    when dynamic arguments match parameter types pointwise. -/
private theorem lookup_zip_bindings_aux :
    ∀ (params : List (VarId × UnitTy)) (args : List Val),
      params.length = args.length →
      (∀ (i : Nat) p v, params[i]? = some p → args[i]? = some v → ValHasTy v p.2) →
      ∀ x,
        (∀ ty, lookupFrame x params = some ty →
          ∃ v, lookupDynFrame x ((params.map Prod.fst).zip args) = some v ∧ ValHasTy v ty) ∧
        (lookupFrame x params = none →
          lookupDynFrame x ((params.map Prod.fst).zip args) = none)
  | [], [], _, _, x => by simp [lookupFrame, lookupDynFrame]
  | (px, pty) :: ps, a :: as, hlen, hall, x => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have ha0 : ValHasTy a pty := hall 0 (px, pty) a (by simp) (by simp)
      have hall' : ∀ (i : Nat) (p : VarId × UnitTy) (v : Val), ps[i]? = some p → as[i]? = some v → ValHasTy v p.2 := by
        intro i p v hp hv
        exact hall (i + 1) p v (by simpa using hp) (by simpa using hv)
      have ih := lookup_zip_bindings_aux ps as hlen hall' x
      constructor
      · intro ty hl
        simp only [lookupFrame] at hl
        cases hpx : (px == x)
        · rw [hpx] at hl
          simp only [Bool.false_eq_true, ↓reduceIte] at hl
          obtain ⟨v, hd, hv⟩ := ih.1 ty hl
          exact ⟨v, by simp [lookupDynFrame, hpx, hd], hv⟩
        · rw [hpx] at hl
          simp only [↓reduceIte, Option.some.injEq] at hl
          subst hl
          exact ⟨a, by simp [lookupDynFrame, hpx], ha0⟩
      · intro hl
        simp only [lookupFrame] at hl
        cases hpx : (px == x)
        · rw [hpx] at hl
          simp only [Bool.false_eq_true, ↓reduceIte] at hl
          simp [lookupDynFrame, hpx, ih.2 hl]
        · rw [hpx] at hl; simp at hl
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen

private theorem zip_map_reverse {α β : Type} :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length →
      (xs.zip ys).reverse = xs.reverse.zip ys.reverse
  | [], [], _ => rfl
  | x :: xs, y :: ys, hlen => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp [List.zip_cons_cons, List.reverse_cons, zip_map_reverse xs ys hlen,
            List.zip_append, hlen]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem scopeMatches_pushParams {ds : DynScope} {st : ScopeStack}
    {params : List (VarId × UnitTy)} {args : List Val}
    (hm : ScopeMatches ds st)
    (hlen : params.length = args.length)
    (hall : ∀ (i : Nat) p v, params[i]? = some p → args[i]? = some v → ValHasTy v p.2) :
    ScopeMatches
      (pushDynFrame (dynFrameFromBindings ((params.map Prod.fst).zip args)) ds)
      (pushFrame (frameFromBindings params) st) := by
  have hrev_len : params.reverse.length = args.reverse.length := by
    simp [hlen]
  have hrev_all : ∀ (i : Nat) p v, params.reverse[i]? = some p → args.reverse[i]? = some v →
      ValHasTy v p.2 := by
    intro i p v hp hv
    have hi : i < params.length := by
      have hlt : i < params.reverse.length := by
        by_cases h : i < params.reverse.length
        · exact h
        · rw [List.getElem?_eq_none (by omega)] at hp; cases hp
      simpa using hlt
    have hi' : i < args.length := hlen ▸ hi
    have hp' : params[params.length - 1 - i]? = some p := by
      rw [List.getElem?_reverse (by omega)] at hp
      exact hp
    have hv' : args[params.length - 1 - i]? = some v := by
      rw [List.getElem?_reverse (by omega), ← hlen] at hv
      exact hv
    exact hall (params.length - 1 - i) p v hp' hv'
  have hzip : dynFrameFromBindings ((params.map Prod.fst).zip args) =
      (params.reverse.map Prod.fst).zip args.reverse := by
    unfold dynFrameFromBindings
    rw [zip_map_reverse (params.map Prod.fst) args (by simp [hlen]), List.map_reverse]
  intro x ty hl
  simp only [pushFrame, frameFromBindings, lookupScope] at hl
  have haux := lookup_zip_bindings_aux params.reverse args.reverse hrev_len hrev_all x
  cases hlf : lookupFrame x params.reverse with
  | some fty =>
    rw [hlf] at hl; cases hl
    obtain ⟨v, hd, hv⟩ := haux.1 ty hlf
    refine ⟨v, ?_, hv⟩
    simp only [pushDynFrame, lookupDyn, hzip, hd]
  | none =>
    rw [hlf] at hl
    obtain ⟨v, hd, hv⟩ := hm x ty hl
    refine ⟨v, ?_, hv⟩
    simp only [pushDynFrame, lookupDyn, hzip, haux.2 hlf, hd]

/-- Helper for `structWith` record update preservation. -/
private theorem updateField_preserves_ValHasTy
    {fid : FieldId} {nv : Val} {vty : UnitTy}
    {fvs fvs' : List (FieldId × Val)} {fts fts' : List (FieldId × UnitTy)}
    (hkeys : fvs.map Prod.fst = fts.map Prod.fst)
    (hfields : ∀ f ty, lookupFieldTy f fts = some ty →
      ∃ v, lookupFieldVal f fvs = some v ∧ ValHasTy v ty)
    (hnv : ValHasTy nv vty)
    (huT : updateFieldTy fid vty fts = some fts')
    (huV : updateFieldVal fid nv fvs = some fvs') :
    ValHasTy (.vRecord fvs') (.record fts') := by
  have hkeys' : fvs'.map Prod.fst = fts'.map Prod.fst := by
    clear hfields hnv
    induction fvs generalizing fts fvs' fts' with
    | nil =>
      cases fts <;> simp [updateFieldVal] at huV
    | cons kv rest ih =>
      cases fts with
      | nil => simp at hkeys
      | cons kt trest =>
        rcases kv with ⟨k1, v1⟩
        rcases kt with ⟨k2, t2⟩
        simp only [List.map_cons, List.cons.injEq] at hkeys
        obtain ⟨hk12, hrest_keys⟩ := hkeys
        subst hk12
        simp only [updateFieldVal] at huV
        simp only [updateFieldTy] at huT
        cases hkf : (k1 == fid)
        · rw [hkf] at huV huT
          simp only [Bool.false_eq_true, ↓reduceIte] at huV huT
          cases huv : updateFieldVal fid nv rest with
          | none => rw [huv] at huV; cases huV
          | some rvs' =>
            cases hut : updateFieldTy fid vty trest with
            | none => rw [hut] at huT; cases huT
            | some rts' =>
              rw [huv] at huV; rw [hut] at huT
              cases huV; cases huT
              simp [ih hrest_keys hut huv]
        · rw [hkf] at huV huT
          simp only [↓reduceIte, Option.some.injEq] at huV huT
          subst huV; subst huT
          simp [hrest_keys]
  refine mk_vRecord hkeys' ?_
  intro f ty hl
  by_cases hfeq : f = fid
  · subst hfeq
    rw [lookupFieldTy_update_eq huT] at hl
    cases hl
    refine ⟨nv, ?_, hnv⟩
    clear hkeys hfields hkeys' huT
    induction fvs generalizing fvs' with
    | nil => simp [updateFieldVal] at huV
    | cons kv rest ih =>
      rcases kv with ⟨k, v⟩
      simp only [updateFieldVal] at huV
      cases hk : (k == f)
      · rw [hk] at huV
        simp only [Bool.false_eq_true, ↓reduceIte] at huV
        cases huv : updateFieldVal f nv rest with
        | none => rw [huv] at huV; cases huV
        | some rvs' =>
          rw [huv] at huV; cases huV
          simp [lookupFieldVal, hk, ih huv]
      · rw [hk] at huV; cases huV
        simp [lookupFieldVal, hk]
  · rw [lookupFieldTy_update_ne hfeq huT] at hl
    obtain ⟨v, hlv, hv⟩ := hfields f ty hl
    refine ⟨v, ?_, hv⟩
    clear hkeys hfields hkeys' huT hl
    induction fvs generalizing fvs' with
    | nil => simp [updateFieldVal] at huV
    | cons kv rest ih =>
      rcases kv with ⟨k, v0⟩
      simp only [updateFieldVal] at huV
      cases hk : (k == fid)
      · rw [hk] at huV
        simp only [Bool.false_eq_true, ↓reduceIte] at huV
        cases huv : updateFieldVal fid nv rest with
        | none => rw [huv] at huV; cases huV
        | some rvs' =>
          rw [huv] at huV; cases huV
          simp only [lookupFieldVal] at hlv ⊢
          cases hkf : (k == f)
          · simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hlv; exact ih huv hlv
          · rw [hkf] at hlv; exact hlv
      · rw [hk] at huV; cases huV
        have hkeq : k = fid := beq_iff_eq.mp hk
        subst hkeq
        have hkf : (k == f) = false := by simp [Ne.symm hfeq]
        simp only [lookupFieldVal, hkf, Bool.false_eq_true, ↓reduceIte] at hlv ⊢
        exact hlv

/-- Helper: `findMatchArm` returns a well-typed arm from `MatchArmsHasTy`. -/
private theorem findMatchArm_typed
    {st : ScopeStack} {tagArms : List (TagId × UnitTy)}
    {arms : List (TagId × VarId × Expr)} {armTys : List UnitTy}
    {tag : TagId} {patVar : VarId} {body : Expr}
    (hm : MatchArmsHasTy st tagArms arms armTys)
    (hf : findMatchArm tag arms = some (patVar, body)) :
    ∃ payTy bty,
      lookupFieldTy tag tagArms = some payTy ∧
      HasUnitTy (pushFrame [(patVar, payTy)] st) body bty ∧
      bty ∈ armTys := by
  induction arms generalizing armTys with
  | nil => simp [findMatchArm] at hf
  | cons arm rest ih =>
    cases hm with
    | cons hl hb hrest =>
      simp only [findMatchArm] at hf
      cases ht : (_ == tag)
      · rw [ht] at hf
        simp only [Bool.false_eq_true, ↓reduceIte] at hf
        obtain ⟨payTy, bty, hl', hb', hmem⟩ := ih hrest hf
        exact ⟨payTy, bty, hl', hb', List.mem_cons_of_mem _ hmem⟩
      · rw [ht] at hf
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        have hteq := beq_iff_eq.mp ht
        subst hteq
        exact ⟨_, _, hl, hb, List.mem_cons_self⟩

/-- **Main Theorem (Dynamic Unit Preservation & Soundness)**:
    For ANY evaluation fuel `efuel`, ANY well-typed expression `HasUnitTy st e ty`,
    and ANY dynamic scope `ds` matching `st` (`ScopeMatches ds st`):
    1. If `evalExpr efuel ds e = .ok v`, then `ValHasTy v ty` (the runtime value
       carries the EXACT statically inferred SI unit type — across scalars,
       arrays, tuples, structs, tagged unions, closures, loops, blocks, `for`,
       `match`, `if`, `sqrt`, and `${...}` interpolation!).
    2. Furthermore, `evalExpr efuel ds e` NEVER fails with `.err .unitViolation`!
       (Only benign runtime traps like division by zero / OOB array index or
       fuel exhaustion are possible.) -/
theorem eval_sound_all :
    ∀ efuel : Nat,
      (∀ ds st e ty, ScopeMatches ds st → HasUnitTy st e ty →
        (∀ v, evalExpr efuel ds e = .ok v → ValHasTy v ty) ∧
        evalExpr efuel ds e ≠ .err .unitViolation) ∧
      (∀ ds st es tys, ScopeMatches ds st → ExprsHasTy st es tys →
        (∀ vs, evalExprList efuel ds es = .ok vs →
          vs.length = tys.length ∧
          ∀ (i : Nat) v ty, vs[i]? = some v → tys[i]? = some ty → ValHasTy v ty) ∧
        evalExprList efuel ds es ≠ .err .unitViolation) ∧
      (∀ ds st fs fts, ScopeMatches ds st → FieldsHasTy st fs fts →
        (∀ fvs, evalFields efuel ds fs = .ok fvs →
          fvs.map Prod.fst = fts.map Prod.fst ∧
          ∀ fid ty, lookupFieldTy fid fts = some ty →
            ∃ v, lookupFieldVal fid fvs = some v ∧ ValHasTy v ty) ∧
        evalFields efuel ds fs ≠ .err .unitViolation) ∧
      (∀ ds st var body ety bty vs,
        ScopeMatches ds st →
        HasUnitTy (pushFrame [(var, ety)] st) body bty →
        (∀ v ∈ vs, ValHasTy v ety) →
        (∀ out, evalForElems efuel ds var body vs = .ok out →
          ∀ ov ∈ out, ValHasTy ov bty) ∧
        evalForElems efuel ds var body vs ≠ .err .unitViolation) ∧
      (∀ ds st idxVar accVar step accTy k rem acc,
        ScopeMatches ds st →
        HasUnitTy (pushFrame (frameFromBindings [(idxVar, .scalar UnitVec.one), (accVar, accTy)]) st) step accTy →
        ValHasTy acc accTy →
        (∀ res, evalLoopSteps efuel ds idxVar accVar step k rem acc = .ok res → ValHasTy res accTy) ∧
        evalLoopSteps efuel ds idxVar accVar step k rem acc ≠ .err .unitViolation) ∧
      (∀ ds st parts, ScopeMatches ds st → InterpPartsOk st parts →
        evalInterpParts efuel ds parts ≠ .err .unitViolation) ∧
      (∀ ds st ss st', ScopeMatches ds st → StmtsCheck st ss st' →
        (∀ ds', evalStmts efuel ds ss = .ok ds' → ScopeMatches ds' st') ∧
        evalStmts efuel ds ss ≠ .err .unitViolation) := by
  intro efuel
  induction efuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ _; exact ⟨fun _ h => by simp [evalExpr] at h, by simp [evalExpr]⟩
    · intro _ _ _ _ _ _; exact ⟨fun _ h => by simp [evalExprList] at h, by simp [evalExprList]⟩
    · intro _ _ _ _ _ _; exact ⟨fun _ h => by simp [evalFields] at h, by simp [evalFields]⟩
    · intro _ _ _ _ _ _ _ _ _ _; exact ⟨fun _ h => by simp [evalForElems] at h, by simp [evalForElems]⟩
    · intro _ _ _ _ _ _ _ _ _ _ _ _; exact ⟨fun _ h => by simp [evalLoopSteps] at h, by simp [evalLoopSteps]⟩
    · intro _ _ _ _ _; simp [evalInterpParts]
    · intro _ _ _ _ _ _; exact ⟨fun _ h => by simp [evalStmts] at h, by simp [evalStmts]⟩
  | succ f ih =>
    rcases ih with ⟨ihE, ihL, ihF, ihFor, ihLoop, ihI, ihS⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- evalExpr
      intro ds st e ty hsm hty
      cases hty with
      | litScalar _ n u =>
        exact ⟨fun v h => by simp [evalExpr] at h; subst h; exact .vScalar n u, by simp [evalExpr]⟩
      | litStr _ s =>
        exact ⟨fun v h => by simp [evalExpr] at h; subst h; exact .vStr s, by simp [evalExpr]⟩
      | litBool _ b =>
        exact ⟨fun v h => by simp [evalExpr] at h; subst h; exact .vBool b, by simp [evalExpr]⟩
      | var hl =>
        obtain ⟨v, hd, hv⟩ := hsm _ _ hl
        exact ⟨fun v' h => by simp [evalExpr, hd] at h; subst h; exact hv,
               by simp [evalExpr, hd]⟩
      | withUnit he =>
        have ⟨hEv, hNe⟩ := ihE ds st _ _ hsm he
        constructor
        · intro v h
          simp only [evalExpr] at h
          cases hr : evalExpr f ds _ with
          | err _ => rw [hr] at h; cases h
          | ok v0 =>
            rw [hr] at h
            cases hEv v0 hr
            simp at h; subst h; exact .vScalar _ _
        · simp only [evalExpr]
          cases hr : evalExpr f ds _ with
          | err err => intro h; cases h; exact hNe hr
          | ok v0 => cases hEv v0 hr; simp
      | withoutUnit he =>
        have ⟨hEv, hNe⟩ := ihE ds st _ _ hsm he
        constructor
        · intro v h
          simp only [evalExpr] at h
          cases hr : evalExpr f ds _ with
          | err _ => rw [hr] at h; cases h
          | ok v0 =>
            rw [hr] at h
            cases hEv v0 hr
            simp at h; subst h; exact .vScalar _ _
        · simp only [evalExpr]
          cases hr : evalExpr f ds _ with
          | err err => intro h; cases h; exact hNe hr
          | ok v0 => cases hEv v0 hr; simp
      | neg he =>
        have ⟨hEv, hNe⟩ := ihE ds st _ _ hsm he
        constructor
        · intro v h
          simp only [evalExpr] at h
          cases hr : evalExpr f ds _ with
          | err _ => rw [hr] at h; cases h
          | ok v0 =>
            rw [hr] at h
            cases hEv v0 hr
            simp at h; subst h; exact .vScalar _ _
        · simp only [evalExpr]
          cases hr : evalExpr f ds _ with
          | err err => intro h; cases h; exact hNe hr
          | ok v0 => cases hEv v0 hr; simp
      | sqrt he hsq =>
        have ⟨hEv, hNe⟩ := ihE ds st _ _ hsm he
        constructor
        · intro v h
          simp only [evalExpr] at h
          cases hr : evalExpr f ds _ with
          | err _ => rw [hr] at h; cases h
          | ok v0 =>
            rw [hr] at h
            cases hEv v0 hr
            simp [hsq] at h; subst h; exact .vScalar _ _
        · simp only [evalExpr]
          cases hr : evalExpr f ds _ with
          | err err => intro h; cases h; exact hNe hr
          | ok v0 => cases hEv v0 hr; simp [hsq]
      | bin hl hr hc =>
        rename_i op lhs rhs u1 u2 u3
        have ⟨hL, hLne⟩ := ihE ds st lhs _ hsm hl
        have ⟨hR, hRne⟩ := ihE ds st rhs _ hsm hr
        constructor
        · intro v h
          simp only [evalExpr] at h
          cases hel : evalExpr f ds lhs with
          | err _ => rw [hel] at h; cases h
          | ok vl =>
            rw [hel] at h
            cases hL vl hel
            cases her : evalExpr f ds rhs with
            | err _ => rw [her] at h; cases h
            | ok vr =>
              rw [her] at h
              cases hR vr her
              cases op with
              | add =>
                simp only [combineBinUnit] at hc
                cases hu : (u1 == u2)
                · rw [hu] at hc; simp at hc
                · rw [hu] at hc; simp at hc; subst hc
                  simp [hu] at h; subst h; exact .vScalar _ _
              | sub =>
                simp only [combineBinUnit] at hc
                cases hu : (u1 == u2)
                · rw [hu] at hc; simp at hc
                · rw [hu] at hc; simp at hc; subst hc
                  simp [hu] at h; subst h; exact .vScalar _ _
              | mul =>
                simp [combineBinUnit] at hc; subst hc
                simp at h; subst h; exact .vScalar _ _
              | div =>
                simp [combineBinUnit] at hc; subst hc
                simp only at h
                split at h
                · cases h
                · simp at h; subst h; exact .vScalar _ _
        · simp only [evalExpr]
          cases hel : evalExpr f ds lhs with
          | err err => intro h; cases h; exact hLne hel
          | ok vl =>
            cases hL vl hel
            cases her : evalExpr f ds rhs with
            | err err => intro h; cases h; exact hRne her
            | ok vr =>
              cases hR vr her
              cases op with
              | add =>
                simp only [combineBinUnit] at hc
                cases hu : (u1 == u2)
                · rw [hu] at hc; simp at hc
                · simp [hu]
              | sub =>
                simp only [combineBinUnit] at hc
                cases hu : (u1 == u2)
                · rw [hu] at hc; simp at hc
                · simp [hu]
              | mul => simp
              | div => dsimp only; split <;> simp
      | ifExpr hc ht he =>
        have ⟨hC, hCne⟩ := ihE ds st _ _ hsm hc
        have ⟨hT, hTne⟩ := ihE ds st _ _ hsm ht
        have ⟨hE, hEne⟩ := ihE ds st _ _ hsm he
        constructor
        · intro v h
          simp only [evalExpr] at h
          cases hec : evalExpr f ds _ with
          | err _ => rw [hec] at h; cases h
          | ok vc =>
            rw [hec] at h
            cases hC vc hec with
            | vBool b =>
              cases b
              · exact hE v h
              · exact hT v h
        · simp only [evalExpr]
          cases hec : evalExpr f ds _ with
          | err err => intro h; cases h; exact hCne hec
          | ok vc =>
            cases hC vc hec with
            | vBool b =>
              cases b
              · exact hEne
              · exact hTne
      | block hs ht =>
        have ⟨hS, hSne⟩ := ihS (pushDynFrame [] ds) (pushFrame [] st) _ _ (scopeMatches_pushFrame_empty hsm) hs
        constructor
        · intro v h
          simp only [evalExpr] at h
          cases hes : evalStmts f (pushDynFrame [] ds) _ with
          | err _ => rw [hes] at h; cases h
          | ok ds1 =>
            rw [hes] at h
            exact (ihE ds1 _ _ _ (hS ds1 hes) ht).1 v h
        · simp only [evalExpr]
          cases hes : evalStmts f (pushDynFrame [] ds) _ with
          | err err => intro h; cases h; exact hSne hes
          | ok ds1 => exact (ihE ds1 _ _ _ (hS ds1 hes) ht).2
      | structLit hf =>
        have ⟨hF, hFne⟩ := ihF ds st _ _ hsm hf
        constructor
        · intro v h
          simp only [evalExpr] at h
          cases hef : evalFields f ds _ with
          | err _ => rw [hef] at h; cases h
          | ok fvs =>
            rw [hef] at h; cases h
            obtain ⟨hkeys, hfields⟩ := hF fvs hef
            exact mk_vRecord hkeys hfields
        · simp only [evalExpr]
          cases hef : evalFields f ds _ with
          | err err => intro h; cases h; exact hFne hef
          | ok _ => simp
      | fieldProj hb hl =>
        have ⟨hB, hBne⟩ := ihE ds st _ _ hsm hb
        constructor
        · intro v h
          simp only [evalExpr] at h
          cases heb : evalExpr f ds _ with
          | err _ => rw [heb] at h; cases h
          | ok vb =>
            rw [heb] at h
            cases hB vb heb with
            | vRecord _ hdom hval =>
              obtain ⟨vf, hlf, hvf⟩ := vRecord_lookup hdom hval hl
              simp only [hlf] at h; cases h; exact hvf
        · simp only [evalExpr]
          cases heb : evalExpr f ds _ with
          | err err => intro h; cases h; exact hBne heb
          | ok vb =>
            cases hB vb heb with
            | vRecord _ hdom hval =>
              obtain ⟨vf, hlf, _⟩ := vRecord_lookup hdom hval hl
              simp [hlf]
      | structWith hb hv hu =>
        rename_i base val fts fts' fid vty
        have ⟨hB, hBne⟩ := ihE ds st base (.record fts) hsm hb
        have ⟨hV, hVne⟩ := ihE ds st val vty hsm hv
        -- Helper: if `fvs.map Prod.fst = fts.map Prod.fst` and `updateFieldTy` succeeds,
        -- then `updateFieldVal` also succeeds.
        have hUpdSome : ∀ {fid : FieldId} {nv : Val} {vty : UnitTy}
            {fvs : List (FieldId × Val)} {fts fts' : List (FieldId × UnitTy)},
            fvs.map Prod.fst = fts.map Prod.fst →
            updateFieldTy fid vty fts = some fts' →
            ∃ fvs', updateFieldVal fid nv fvs = some fvs' := by
          intro fid nv vty fvs
          induction fvs with
          | nil =>
            intro fts fts' hk ht
            cases fts <;> simp [updateFieldTy] at hk ht
          | cons kv rest ihu =>
            intro fts fts' hk ht
            cases fts with
            | nil => simp at hk
            | cons kt trest =>
              rcases kv with ⟨k1, v1⟩
              rcases kt with ⟨k2, t2⟩
              simp only [List.map_cons, List.cons.injEq] at hk
              obtain ⟨hk12, hkr⟩ := hk
              subst hk12
              simp only [updateFieldTy] at ht
              simp only [updateFieldVal]
              cases hkf : (k1 == fid)
              · rw [hkf] at ht
                simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢
                cases hut : updateFieldTy fid vty trest with
                | none => rw [hut] at ht; cases ht
                | some rts' =>
                  obtain ⟨rvs', huv⟩ := ihu hkr hut
                  exact ⟨(k1, v1) :: rvs', by simp [huv]⟩
              · exact ⟨(k1, nv) :: rest, by simp⟩
        constructor
        · intro v h
          simp only [evalExpr] at h
          cases heb : evalExpr f ds _ with
          | err _ => rw [heb] at h; cases h
          | ok vb =>
            rw [heb] at h
            cases hB vb heb with
            | @vRecord fvs _ hkeys hdom hval =>
              have hfields := fun (f : FieldId) (ty : UnitTy) hl => vRecord_lookup hdom hval (fid := f) (ty := ty) hl
              cases hev : evalExpr f ds val with
              | err _ => simp only [hev] at h; cases h
              | ok nv =>
                simp only [hev] at h
                cases huv : updateFieldVal fid nv fvs with
                | none => simp only [huv] at h; cases h
                | some fvs' =>
                  simp only [huv] at h; cases h
                  exact updateField_preserves_ValHasTy hkeys hfields (hV nv hev) hu huv
        · simp only [evalExpr]
          cases heb : evalExpr f ds _ with
          | err err => intro h; cases h; exact hBne heb
          | ok vb =>
            cases hB vb heb with
            | vRecord hkeys _ _ =>
              cases hev : evalExpr f ds _ with
              | err err => intro h; cases h; exact hVne hev
              | ok nv =>
                obtain ⟨fvs', huv⟩ := hUpdSome (nv := nv) hkeys hu
                simp [huv]
      | arrayLit he _ hall =>
        rename_i elems etys ety hne
        have ⟨hL, hLne⟩ := ihL ds st elems etys hsm he
        constructor
        · intro v h
          simp only [evalExpr] at h
          cases hel : evalExprList f ds elems with
          | err _ => rw [hel] at h; cases h
          | ok vs =>
            rw [hel] at h; cases h
            obtain ⟨hlen, hidx⟩ := hL vs hel
            refine .vArray ?_
            intro elem hmem
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
            have hi' : i < etys.length := hlen ▸ hi
            have htmem : etys[i] ∈ etys := List.getElem_mem hi'
            have hteq := hall etys[i] htmem
            have hv := hidx i vs[i] etys[i] (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi')
            rwa [hteq] at hv
        · simp only [evalExpr]
          cases hel : evalExprList f ds _ with
          | err err => intro h; cases h; exact hLne hel
          | ok _ => simp
      | arrayIdx ha hi =>
        rename_i arr idx
        have ⟨hA, hAne⟩ := ihE ds st arr (.array ty) hsm ha
        have ⟨hI, hIne⟩ := ihE ds st idx (.scalar UnitVec.one) hsm hi
        constructor
        · intro v h
          simp only [evalExpr] at h
          cases hea : evalExpr f ds arr with
          | err _ => rw [hea] at h; cases h
          | ok va =>
            simp only [hea] at h
            cases hA va hea with
            | vArray hall =>
              rename_i elems
              cases hei : evalExpr f ds idx with
              | err _ => rw [hei] at h; cases h
              | ok vi =>
                simp only [hei] at h
                cases hI vi hei with
                | vScalar n _ =>
                  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
                  split at h
                  · cases h
                  · cases hget : elems[n.toNat]? with
                    | none => simp only [hget] at h; cases h
                    | some elem =>
                      simp only [hget] at h; cases h
                      exact hall v (List.mem_of_getElem? hget)
        · simp only [evalExpr]
          cases hea : evalExpr f ds _ with
          | err err => intro h; cases h; exact hAne hea
          | ok va =>
            cases hA va hea with
            | @vArray elems _ _ =>
              cases hei : evalExpr f ds idx with
              | err err => intro h; cases h; exact hIne hei
              | ok vi =>
                cases hI vi hei with
                | vScalar n _ =>
                  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                  split
                  · simp
                  · cases elems[n.toNat]? <;> simp
      | arrayLen ha =>
        have ⟨hA, hAne⟩ := ihE ds st _ _ hsm ha
        constructor
        · intro v h
          simp only [evalExpr] at h
          cases hea : evalExpr f ds _ with
          | err _ => rw [hea] at h; cases h
          | ok va =>
            rw [hea] at h
            cases hA va hea
            simp at h; subst h; exact .vScalar _ _
        · simp only [evalExpr]
          cases hea : evalExpr f ds _ with
          | err err => intro h; cases h; exact hAne hea
          | ok va => cases hA va hea; simp
      | tupleLit hs =>
        have ⟨hL, hLne⟩ := ihL ds st _ _ hsm hs
        constructor
        · intro v h
          simp only [evalExpr] at h
          cases hel : evalExprList f ds _ with
          | err _ => rw [hel] at h; cases h
          | ok vs =>
            rw [hel] at h; cases h
            obtain ⟨hlen, hall⟩ := hL vs hel
            exact .vTuple hlen hall
        · simp only [evalExpr]
          cases hel : evalExprList f ds _ with
          | err err => intro h; cases h; exact hLne hel
          | ok _ => simp
      | tupleProj ht hi =>
        rename_i tup sts idx
        have ⟨hT, hTne⟩ := ihE ds st tup (.tuple sts) hsm ht
        constructor
        · intro v h
          simp only [evalExpr] at h
          cases het : evalExpr f ds tup with
          | err _ => rw [het] at h; cases h
          | ok vt =>
            simp only [het] at h
            cases hT vt het with
            | @vTuple slots _ _ hall =>
              cases hget : slots[idx]? with
              | none => simp only [hget] at h; cases h
              | some elem =>
                simp only [hget] at h; cases h
                exact hall idx v _ hget hi
        · simp only [evalExpr]
          cases het : evalExpr f ds tup with
          | err err => intro h; cases h; exact hTne het
          | ok vt =>
            cases hT vt het with
            | @vTuple slots _ hlen _ =>
              have hlt : idx < sts.length := by
                by_cases h : idx < sts.length
                · exact h
                · rw [List.getElem?_eq_none (by omega)] at hi; cases hi
              have hlt' : idx < slots.length := hlen.symm ▸ hlt
              simp [List.getElem?_eq_getElem hlt']
      | tagLit hp hl =>
        have ⟨hP, hPne⟩ := ihE ds st _ _ hsm hp
        constructor
        · intro v h
          simp only [evalExpr] at h
          cases hep : evalExpr f ds _ with
          | err _ => rw [hep] at h; cases h
          | ok pv => rw [hep] at h; cases h; exact .vTagged hl (hP pv hep)
        · simp only [evalExpr]
          cases hep : evalExpr f ds _ with
          | err err => intro h; cases h; exact hPne hep
          | ok _ => simp
      | forExpr hi hb =>
        rename_i var iter body ety bty
        have ⟨hI, hIne⟩ := ihE ds st iter (.array ety) hsm hi
        constructor
        · intro v h
          simp only [evalExpr] at h
          cases hei : evalExpr f ds iter with
          | err _ => rw [hei] at h; cases h
          | ok vi =>
            simp only [hei] at h
            cases hI vi hei with
            | vArray hall =>
              rename_i elems
              cases hfe : evalForElems f ds var body elems with
              | err _ => simp only [hfe] at h; cases h
              | ok out =>
                simp only [hfe] at h; cases h
                exact .vArray ((ihFor ds st var body ety bty elems hsm hb hall).1 out hfe)
        · simp only [evalExpr]
          cases hei : evalExpr f ds iter with
          | err err => intro h; cases h; exact hIne hei
          | ok vi =>
            cases hI vi hei with
            | vArray hall =>
              rename_i elems
              cases hfe : evalForElems f ds var body elems with
              | err err => simp only [hfe]; intro h; cases h; exact (ihFor ds st var body ety bty elems hsm hb hall).2 hfe
              | ok _ => simp [hfe]
      | matchExpr hs ha _ hall =>
        rename_i scrut tagArms arms armTys hne
        have ⟨hS, hSne⟩ := ihE ds st scrut (.tagged tagArms) hsm hs
        constructor
        · intro v h
          simp only [evalExpr] at h
          cases hes : evalExpr f ds scrut with
          | err _ => rw [hes] at h; cases h
          | ok vs =>
            simp only [hes] at h
            cases hS vs hes with
            | vTagged htag hpv =>
              rename_i tag pv pty
              cases hfa : findMatchArm tag arms with
              | none => simp only [hfa] at h; cases h
              | some pair =>
                rcases pair with ⟨patVar, body⟩
                simp only [hfa] at h
                obtain ⟨payTy', bty, htag', hbody, hmem⟩ := findMatchArm_typed ha hfa
                rw [htag] at htag'; cases htag'
                have hbeq := hall bty hmem
                subst hbeq
                exact (ihE _ _ _ _ (scopeMatches_pushSingle hsm hpv) hbody).1 v h
        · simp only [evalExpr]
          cases hes : evalExpr f ds scrut with
          | err err => intro h; cases h; exact hSne hes
          | ok vs =>
            cases hS vs hes with
            | vTagged htag hpv =>
              rename_i tag pv pty
              cases hfa : findMatchArm tag arms with
              | none => simp [hfa]
              | some pair =>
                rcases pair with ⟨patVar, body⟩
                simp only [hfa]
                obtain ⟨payTy', bty, htag', hbody, _⟩ := findMatchArm_typed ha hfa
                rw [htag] at htag'; cases htag'
                exact (ihE _ _ _ _ (scopeMatches_pushSingle hsm hpv) hbody).2
      | lambda hb =>
        exact ⟨fun v h => by simp [evalExpr] at h; subst h; exact mk_vClosure hsm hb,
               by simp [evalExpr]⟩
      | call hc ha =>
        rename_i callee args paramTys
        have ⟨hC, hCne⟩ := ihE ds st callee (.fn paramTys ty) hsm hc
        have ⟨hA, hAne⟩ := ihL ds st args paramTys hsm ha
        constructor
        · intro v h
          simp only [evalExpr] at h
          cases hec : evalExpr f ds callee with
          | err _ => rw [hec] at h; cases h
          | ok vc =>
            simp only [hec] at h
            cases hC vc hec with
            | vClosure hcapDom hcapVal hbody =>
              rename_i cap capSt params body
              have hcap := scopeMatches_of_dom_val hcapDom hcapVal
              cases hea : evalExprList f ds args with
              | err _ => simp only [hea] at h; cases h
              | ok argVals =>
                simp only [hea] at h
                obtain ⟨hlen, hall⟩ := hA argVals hea
                simp only [List.length_map] at hlen
                have hlen' : params.length = argVals.length := hlen.symm
                simp only [List.length_map, hlen', beq_self_eq_true, ↓reduceIte] at h
                have hallp : ∀ (i : Nat) (p : VarId × UnitTy) (v : Val),
                    params[i]? = some p → argVals[i]? = some v → ValHasTy v p.2 := by
                  intro i p v hp hv
                  have hm : (params.map Prod.snd)[i]? = some p.2 := by simp [hp]
                  exact hall i v p.2 hv hm
                exact (ihE _ _ _ _ (scopeMatches_pushParams hcap hlen' hallp) hbody).1 v h
        · simp only [evalExpr]
          cases hec : evalExpr f ds callee with
          | err err => intro h; cases h; exact hCne hec
          | ok vc =>
            cases hC vc hec with
            | vClosure hcapDom hcapVal hbody =>
              rename_i cap capSt params body
              have hcap := scopeMatches_of_dom_val hcapDom hcapVal
              cases hea : evalExprList f ds args with
              | err err => intro h; cases h; exact hAne hea
              | ok argVals =>
                obtain ⟨hlen, hall⟩ := hA argVals hea
                simp only [List.length_map] at hlen
                have hlen' : params.length = argVals.length := hlen.symm
                simp only [List.length_map, hlen', beq_self_eq_true, ↓reduceIte]
                have hallp : ∀ (i : Nat) (p : VarId × UnitTy) (v : Val),
                    params[i]? = some p → argVals[i]? = some v → ValHasTy v p.2 := by
                  intro i p v hp hv
                  have hm : (params.map Prod.snd)[i]? = some p.2 := by simp [hp]
                  exact hall i v p.2 hv hm
                exact (ihE _ _ _ _ (scopeMatches_pushParams hcap hlen' hallp) hbody).2
      | loopAcc hi hs =>
        have ⟨hI, hIne⟩ := ihE ds st _ _ hsm hi
        constructor
        · intro v h
          simp only [evalExpr] at h
          cases hei : evalExpr f ds _ with
          | err _ => rw [hei] at h; cases h
          | ok acc0 =>
            rw [hei] at h
            exact (ihLoop ds st _ _ _ _ 0 _ acc0 hsm hs (hI acc0 hei)).1 v h
        · simp only [evalExpr]
          cases hei : evalExpr f ds _ with
          | err err => intro h; cases h; exact hIne hei
          | ok acc0 =>
            exact (ihLoop ds st _ _ _ _ 0 _ acc0 hsm hs (hI acc0 hei)).2
      | interp hp =>
        have hIne := ihI ds st _ hsm hp
        constructor
        · intro v h
          simp only [evalExpr] at h
          cases hei : evalInterpParts f ds _ with
          | err _ => rw [hei] at h; cases h
          | ok s => rw [hei] at h; cases h; exact .vStr s
        · simp only [evalExpr]
          cases hei : evalInterpParts f ds _ with
          | err err => intro h; cases h; exact hIne hei
          | ok _ => simp
    · -- evalExprList
      intro ds st es tys hsm hes
      cases hes with
      | nil _ =>
        exact ⟨fun vs h => by simp [evalExprList] at h; subst h; simp, by simp [evalExprList]⟩
      | cons he hrest =>
        have ⟨hE, hEne⟩ := ihE ds st _ _ hsm he
        have ⟨hR, hRne⟩ := ihL ds st _ _ hsm hrest
        constructor
        · intro vs h
          simp only [evalExprList] at h
          cases hee : evalExpr f ds _ with
          | err _ => rw [hee] at h; cases h
          | ok v0 =>
            rw [hee] at h
            cases her : evalExprList f ds _ with
            | err _ => rw [her] at h; cases h
            | ok vrest =>
              rw [her] at h; cases h
              obtain ⟨hlen, hall⟩ := hR vrest her
              refine ⟨by simp [hlen], ?_⟩
              intro i v ty hv ht
              cases i with
              | zero =>
                simp at hv ht; subst hv; subst ht; exact hE v0 hee
              | succ j =>
                exact hall j v ty (by simpa using hv) (by simpa using ht)
        · simp only [evalExprList]
          cases hee : evalExpr f ds _ with
          | err err => intro h; cases h; exact hEne hee
          | ok _ =>
            cases her : evalExprList f ds _ with
            | err err => intro h; cases h; exact hRne her
            | ok _ => simp
    · -- evalFields
      intro ds st fs fts hsm hfs
      cases hfs with
      | nil _ =>
        exact ⟨fun fvs h => by simp [evalFields] at h; subst h; simp [lookupFieldTy],
               by simp [evalFields]⟩
      | cons he hrest =>
        have ⟨hE, hEne⟩ := ihE ds st _ _ hsm he
        have ⟨hR, hRne⟩ := ihF ds st _ _ hsm hrest
        constructor
        · intro fvs h
          simp only [evalFields] at h
          cases hee : evalExpr f ds _ with
          | err _ => rw [hee] at h; cases h
          | ok v0 =>
            rw [hee] at h
            cases her : evalFields f ds _ with
            | err _ => rw [her] at h; cases h
            | ok rvs =>
              rw [her] at h; cases h
              obtain ⟨hkeys, hfields⟩ := hR rvs her
              refine ⟨by simp [hkeys], ?_⟩
              intro fid ty hl
              simp only [lookupFieldTy] at hl
              cases hkf : (_ == fid)
              · rw [hkf] at hl
                simp only [Bool.false_eq_true, ↓reduceIte] at hl
                obtain ⟨v, hlv, hv⟩ := hfields fid ty hl
                exact ⟨v, by simp [lookupFieldVal, hkf, hlv], hv⟩
              · rw [hkf] at hl
                simp only [↓reduceIte, Option.some.injEq] at hl
                subst hl
                exact ⟨v0, by simp [lookupFieldVal, hkf], hE v0 hee⟩
        · simp only [evalFields]
          cases hee : evalExpr f ds _ with
          | err err => intro h; cases h; exact hEne hee
          | ok _ =>
            cases her : evalFields f ds _ with
            | err err => intro h; cases h; exact hRne her
            | ok _ => simp
    · -- evalForElems
      intro ds st var body ety bty vs hsm hb hall
      cases vs with
      | nil =>
        exact ⟨fun out h => by simp [evalForElems] at h; subst h; simp, by simp [evalForElems]⟩
      | cons v0 rest =>
        have hv0 : ValHasTy v0 ety := hall v0 List.mem_cons_self
        have hrest : ∀ v ∈ rest, ValHasTy v ety := fun v hv => hall v (List.mem_cons_of_mem _ hv)
        have ⟨hE, hEne⟩ := ihE _ _ _ _ (scopeMatches_pushSingle hsm hv0) hb
        have ⟨hR, hRne⟩ := ihFor ds st var body ety bty rest hsm hb hrest
        constructor
        · intro out h
          simp only [evalForElems] at h
          cases heb : evalExpr f (pushDynFrame [(var, v0)] ds) body with
          | err _ => rw [heb] at h; cases h
          | ok bv =>
            rw [heb] at h
            cases her : evalForElems f ds var body rest with
            | err _ => rw [her] at h; cases h
            | ok bvs =>
              rw [her] at h; cases h
              intro ov hov
              rcases List.mem_cons.mp hov with rfl | hmem
              · exact hE ov heb
              · exact hR bvs her ov hmem
        · simp only [evalForElems]
          cases heb : evalExpr f (pushDynFrame [(var, v0)] ds) body with
          | err err => intro h; cases h; exact hEne heb
          | ok _ =>
            cases her : evalForElems f ds var body rest with
            | err err => intro h; cases h; exact hRne her
            | ok _ => simp
    · -- evalLoopSteps (inductive preservation across arbitrary iteration counts!)
      intro ds st idxVar accVar step accTy k rem acc hsm hs hacc
      cases rem with
      | zero =>
        exact ⟨fun res h => by simp [evalLoopSteps] at h; subst h; exact hacc,
               by simp [evalLoopSteps]⟩
      | succ rem' =>
        have hparams : ScopeMatches
            (pushDynFrame
              (dynFrameFromBindings [(idxVar, .vScalar (Int.ofNat k) UnitVec.one), (accVar, acc)]) ds)
            (pushFrame (frameFromBindings [(idxVar, .scalar UnitVec.one), (accVar, accTy)]) st) := by
          have hall : ∀ (i : Nat) p v,
              ([(idxVar, .scalar UnitVec.one), (accVar, accTy)])[i]? = some p →
              ([Val.vScalar (Int.ofNat k) UnitVec.one, acc])[i]? = some v →
              ValHasTy v p.2 := by
            intro i p v hp hv
            cases i with
            | zero => simp at hp hv; subst hp; subst hv; exact .vScalar _ _
            | succ j =>
              cases j with
              | zero => simp at hp hv; subst hp; subst hv; exact hacc
              | succ _ => simp at hp
          simpa using scopeMatches_pushParams hsm (by simp) hall
        have ⟨hStep, hStepNe⟩ := ihE _ _ _ _ hparams hs
        constructor
        · intro res h
          simp only [evalLoopSteps] at h
          cases hest : evalExpr f _ step with
          | err _ => rw [hest] at h; cases h
          | ok acc' =>
            rw [hest] at h
            exact (ihLoop ds st idxVar accVar step accTy (k + 1) rem' acc'
              hsm hs (hStep acc' hest)).1 res h
        · simp only [evalLoopSteps]
          cases hest : evalExpr f _ step with
          | err err => intro h; cases h; exact hStepNe hest
          | ok acc' =>
            exact (ihLoop ds st idxVar accVar step accTy (k + 1) rem' acc'
              hsm hs (hStep acc' hest)).2
    · -- evalInterpParts
      intro ds st parts hsm hp
      cases hp with
      | nil _ => simp [evalInterpParts]
      | lit hrest =>
        have hRne := ihI ds st _ hsm hrest
        simp only [evalInterpParts]
        cases her : evalInterpParts f ds _ with
        | err err => intro h; cases h; exact hRne her
        | ok _ => simp
      | hole he hprint hrest =>
        have ⟨hE, hEne⟩ := ihE ds st _ _ hsm he
        have hRne := ihI ds st _ hsm hrest
        simp only [evalInterpParts]
        cases hee : evalExpr f ds _ with
        | err err => intro h; cases h; exact hEne hee
        | ok v =>
          have hv := hE v hee
          cases hv with
          | vScalar n u =>
            simp only [formatValDyn]
            cases her : evalInterpParts f ds _ with
            | err err => intro h; cases h; exact hRne her
            | ok _ => simp
          | vStr s =>
            simp only [formatValDyn]
            cases her : evalInterpParts f ds _ with
            | err err => intro h; cases h; exact hRne her
            | ok _ => simp
          | vBool b =>
            cases b <;> simp only [formatValDyn] <;>
            · cases her : evalInterpParts f ds _ with
              | err err => intro h; cases h; exact hRne her
              | ok _ => simp
          | vArray _ | vTuple _ | vRecord _ _ _ | vTagged _ _ | vClosure _ _ _ =>
            simp [isPrintableUnitTy] at hprint
    · -- evalStmts
      intro ds st ss st' hsm hss
      cases hss with
      | nil _ =>
        exact ⟨fun ds' h => by simp [evalStmts] at h; subst h; exact hsm, by simp [evalStmts]⟩
      | bind hr hrest =>
        have ⟨hR, hRne⟩ := ihE ds st _ _ hsm hr
        constructor
        · intro ds' h
          simp only [evalStmts] at h
          cases her : evalExpr f ds _ with
          | err _ => rw [her] at h; cases h
          | ok v =>
            rw [her] at h
            exact (ihS _ _ _ _ (scopeMatches_bindLocal hsm (hR v her)) hrest).1 ds' h
        · simp only [evalStmts]
          cases her : evalExpr f ds _ with
          | err err => intro h; cases h; exact hRne her
          | ok v =>
            exact (ihS _ _ _ _ (scopeMatches_bindLocal hsm (hR v her)) hrest).2
      | localFn hb hrest =>
        have hclo : ValHasTy (.vClosure ds _ _) (.fn _ _) := mk_vClosure hsm hb
        exact ihS _ _ _ _ (scopeMatches_bindLocal hsm hclo) hrest
      | exprStmt he hrest =>
        have ⟨_, hEne⟩ := ihE ds st _ _ hsm he
        have ⟨hR, hRne⟩ := ihS ds st _ _ hsm hrest
        constructor
        · intro ds' h
          simp only [evalStmts] at h
          cases hee : evalExpr f ds _ with
          | err _ => rw [hee] at h; cases h
          | ok _ => rw [hee] at h; exact hR ds' h
        · simp only [evalStmts]
          cases hee : evalExpr f ds _ with
          | err err => intro h; cases h; exact hEne hee
          | ok _ => exact hRne

/-- **Top-Level Soundness Corollary (Static Inference → Exact Runtime SI Unit)**:
    If `inferExpr sfuel st e = .ok (.scalar u)` and `evalExpr efuel ds e = .ok v`
    under `ScopeMatches ds st`, then `v` is guaranteed to be `.vScalar n u` with
    the EXACT physical unit `u` (zero unit drift, zero shadowing corruption, zero
    forward-bleed corruption). -/
theorem scalar_unit_inference_sound
    {sfuel efuel : Nat} {st : ScopeStack} {ds : DynScope} {e : Expr} {u : UnitVec} {v : Val}
    (hsm : ScopeMatches ds st)
    (hinf : inferExpr sfuel st e = .ok (.scalar u))
    (heval : evalExpr efuel ds e = .ok v) :
    ∃ n : Int, v = .vScalar n u := by
  have hty := inferExpr_sound hinf
  have hv := (eval_sound_all efuel).1 ds st e (.scalar u) hsm hty |>.1 v heval
  cases hv with
  | vScalar n _ => exact ⟨n, rfl⟩

/-- **Top-Level C52 `${...}` Interpolation Lowering Soundness**:
    Compile-time suffix emission (`formatUnitSuffix u` computed from `inferExpr`)
    applied to the raw runtime scalar payload `n` is **bit-for-bit identical** to
    the dynamically unit-tagged string `formatValDyn v`! -/
theorem interp_hole_static_eq_dynamic
    {sfuel efuel : Nat} {st : ScopeStack} {ds : DynScope} {e : Expr} {u : UnitVec} {v : Val}
    (hsm : ScopeMatches ds st)
    (hinf : inferExpr sfuel st e = .ok (.scalar u))
    (heval : evalExpr efuel ds e = .ok v) :
    ∃ n : Int, v = .vScalar n u ∧
      formatValDyn v = some (toString n ++ formatUnitSuffix u) := by
  obtain ⟨n, rfl⟩ := scalar_unit_inference_sound hsm hinf heval
  exact ⟨n, rfl, rfl⟩

/-- **Top-Level Unit-Violation Freedom**:
    No statically accepted C52 expression ever produces `.err .unitViolation` at
    runtime under any matching dynamic scope. -/
theorem inferExpr_no_unit_violation
    {sfuel efuel : Nat} {st : ScopeStack} {ds : DynScope} {e : Expr} {ty : UnitTy}
    (hsm : ScopeMatches ds st)
    (hinf : inferExpr sfuel st e = .ok ty) :
    evalExpr efuel ds e ≠ .err .unitViolation :=
  (eval_sound_all efuel).1 ds st e ty hsm (inferExpr_sound hinf) |>.2

/-! ## 11. Fail-Closed Rejection Theorems -/

/-- Fail-closed rejection of incommensurable `+`/`-` (e.g. `m + s`). -/
theorem failClosed_addSub_mismatch {fuel : Nat} {st : ScopeStack} {op : BinOp}
    {lhs rhs : Expr} {u1 u2 : UnitVec}
    (hop : op = .add ∨ op = .sub)
    (hl : inferExpr fuel st lhs = .ok (.scalar u1))
    (hr : inferExpr fuel st rhs = .ok (.scalar u2))
    (hne : u1 ≠ u2) :
    inferExpr (fuel + 1) st (.bin op lhs rhs) = .err (.addSubMismatch u1 u2) := by
  have hb : (u1 == u2) = false := by simp [hne]
  rcases hop with rfl | rfl <;> simp [inferExpr, hl, hr, combineBinUnit, hb]

/-- Fail-closed rejection of `sqrt` on any SI unit with an odd base exponent. -/
theorem failClosed_sqrt_odd {fuel : Nat} {st : ScopeStack} {e : Expr} {u : UnitVec}
    (he : inferExpr fuel st e = .ok (.scalar u))
    (hodd : u.isEven = false) :
    inferExpr (fuel + 1) st (.sqrt e) = .err (.oddSqrtExponent u) := by
  have hsq : u.sqrt? = none := (UnitVec.sqrt_none_iff_not_even u).mpr hodd
  simp [inferExpr, he, hsq]

/-- Fail-closed rejection of `if` expressions whose branches disagree on units. -/
theorem failClosed_if_branch_mismatch {fuel : Nat} {st : ScopeStack}
    {cond thn els : Expr} {t1 t2 : UnitTy}
    (hc : inferExpr fuel st cond = .ok .bool)
    (ht : inferExpr fuel st thn = .ok t1)
    (he : inferExpr fuel st els = .ok t2)
    (hne : t1 ≠ t2) :
    inferExpr (fuel + 1) st (.ifExpr cond thn els) = .err (.branchMismatch t1 t2) := by
  simp [inferExpr, hc, ht, he, joinUnitTy_mismatch_err hne]

/-- Fail-closed rejection of `loopAcc` when the loop step drifts to a different unit. -/
theorem failClosed_loop_unit_drift {fuel : Nat} {st : ScopeStack}
    {idxVar accVar : VarId} {init step : Expr} {iters : Nat} {t1 t2 : UnitTy}
    (hi : inferExpr fuel st init = .ok t1)
    (hs : inferExpr fuel
            (pushFrame (frameFromBindings [(idxVar, .scalar UnitVec.one), (accVar, t1)]) st)
            step = .ok t2)
    (hne : t1 ≠ t2) :
    inferExpr (fuel + 1) st (.loopAcc idxVar accVar init step iters) =
      .err (.loopUnitDrift t1 t2) := by
  have hf : t1.eqb t2 = false := by
    cases h : t1.eqb t2
    · rfl
    · exact False.elim (hne (UnitTy.eq_of_eqb h))
  simp [inferExpr, hi, hs, hf]

/-- Fail-closed rejection of non-printable compound types inside `${...}` holes. -/
theorem failClosed_interp_nonPrintable {fuel : Nat} {st : ScopeStack} {e : Expr} {ty : UnitTy}
    (he : inferExpr fuel st e = .ok ty)
    (hnp : isPrintableUnitTy ty = false) :
    inferExpr (fuel + 2) st (.interp [.hole e]) = .err (.interpNonPrintable ty) := by
  simp [inferExpr, checkInterpParts, he, hnp]

/-- Fail-closed rejection of out-of-bounds tuple projection. -/
theorem failClosed_tuple_oob {fuel : Nat} {st : ScopeStack} {tup : Expr}
    {sts : List UnitTy} {idx : Nat}
    (ht : inferExpr fuel st tup = .ok (.tuple sts))
    (hoob : sts.length ≤ idx) :
    inferExpr (fuel + 1) st (.tupleProj tup idx) = .err (.tupleOutOfBounds idx sts.length) := by
  simp [inferExpr, ht, List.getElem?_eq_none hoob]

/-- Fail-closed rejection of missing struct field projection. -/
theorem failClosed_missing_field {fuel : Nat} {st : ScopeStack} {base : Expr}
    {fts : List (FieldId × UnitTy)} {fid : FieldId}
    (hb : inferExpr fuel st base = .ok (.record fts))
    (hmiss : lookupFieldTy fid fts = none) :
    inferExpr (fuel + 1) st (.fieldProj base fid) = .err (.missingField fid) := by
  simp [inferExpr, hb, hmiss]

/-! ## 12. Executable Buggy-Variant Models & Concrete Counterexample Refutations -/

/-- Buggy Variant 1 (Forward-Statement Bleed, mirroring pre-fix `lower_interp.zed:225`):
    Scans ALL statements in `stmts` (ignoring `curIdx`) instead of `stmts.take curIdx`. -/
def buggyFullBlockScope (fuel : Nat) (st : ScopeStack) (stmts : List Stmt) : URes ScopeStack :=
  checkStmts fuel (pushFrame [] st) stmts

/-- Buggy Variant 2 (First-Wins `if`-Branch Join, mirroring pre-fix `lower_interp.zed:161-167`):
    Picks the `then`-branch unit unconditionally whenever it is non-dimensionless,
    ignoring the `else`-branch unit! -/
def buggyJoinIfFirstWins (t1 t2 : UnitTy) : UnitTy :=
  match t1 with
  | .scalar u => if u != UnitVec.one then .scalar u else t2
  | _ => t1

/-- Buggy Variant 3 (Non-Shadowing `for`/`match`/`lambda` Binder):
    Forgets to push a shadowed frame for the loop/pattern/parameter variable,
    leaving any outer unit-bearing binding of the same name exposed! -/
def buggyNoShadowScope (st : ScopeStack) : ScopeStack := st

/-- Buggy Variant 4 (Unsound `sqrt` Blindly Preserving or Truncating Exponents):
    Divides exponents by 2 with integer truncation without checking `isEven`,
    silently turning `sqrt(m)` into dimensionless `1`! -/
def buggyTruncSqrt (u : UnitVec) : UnitVec :=
  { len  := u.len  / 2
    mass := u.mass / 2
    time := u.time / 2
    curr := u.curr / 2
    temp := u.temp / 2
    amt  := u.amt  / 2
    lum  := u.lum  / 2 }

/-- Buggy Variant 5 (Unsound Loop Checker Trusting Only `init`):
    Returns `init`'s unit type without checking whether `step` preserves it. -/
def buggyInferLoopInitOnly (fuel : Nat) (st : ScopeStack) (init : Expr) : URes UnitTy :=
  inferExpr fuel st init

/-- Buggy Variant 6 (Sibling-Block Scope Leakage):
    Executes a child block's statements directly in the parent frame instead of
    pushing/popping a child frame, leaking inner bindings into sibling statements. -/
def buggyBlockLeakStmts (fuel : Nat) (st : ScopeStack) (stmts : List Stmt) : URes ScopeStack :=
  checkStmts fuel st stmts

-- Concrete VarId / FieldId / TagId constants for counterexample proofs
private def vX : VarId := 0
private def vY : VarId := 1
private def vK : VarId := 2
private def vAcc : VarId := 3
private def vFn : VarId := 4
private def fDist : FieldId := 10
private def fTime : FieldId := 11
private def tagOk : TagId := 20
private def tagErr : TagId := 21

/-- **Counterexample 1 (Refutation of Forward-Statement Bleed)**:
    In `{ x = 5; "${x}"; x = 10 m }`, at statement index 1 (`"${x}"`):
    - Buggy full-block scanner scans past `curIdx = 1` and falsely assigns
      `x : meter` (emitting `"5 m"` for plain dimensionless `5`!).
    - Sound ancestor-path `applyAncestorFrame` stops at `curIdx = 1`, inferring
      `x : one` and matching runtime `"5"`. -/
theorem counterexample_01_forward_statement_bleed :
    let stmts : List Stmt :=
      [ .bind vX (.litScalar 5 UnitVec.one),
        .exprStmt (.interp [.hole (.var vX)]),
        .bind vX (.litScalar 10 UnitVec.meter) ]
    (∃ stBug, buggyFullBlockScope 20 [] stmts = .ok stBug ∧
      lookupScope vX stBug = some (.scalar UnitVec.meter)) ∧
    (∃ stOk, applyAncestorFrame 20 [] (.blockPrefix stmts 1) = .ok stOk ∧
      lookupScope vX stOk = some (.scalar UnitVec.one)) ∧
    evalExpr 20 [] (.block (stmts.take 1) (.interp [.hole (.var vX)])) = .ok (.vStr "5") := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨[[(vX, .scalar UnitVec.meter), (vX, .scalar UnitVec.one)]], by rfl, by rfl⟩
  · refine ⟨[[(vX, .scalar UnitVec.one)]], by rfl, by rfl⟩
  · rfl

/-- **Counterexample 2 (Refutation of First-Wins `if`-Branch Join on `m` vs `s`)**:
    For `if false { 5 m } else { 3 s }`:
    - Buggy first-wins join claims the result has unit `meter`, while runtime
      produces `3 s` (`"3 s" ≠ "3 m"`!).
    - Sound `inferExpr` fails closed with `.err (.branchMismatch (.scalar meter) (.scalar second))`. -/
theorem counterexample_02_if_branch_first_wins_units :
    let e : Expr := .ifExpr (.litBool false)
      (.litScalar 5 UnitVec.meter) (.litScalar 3 UnitVec.second)
    buggyJoinIfFirstWins (.scalar UnitVec.meter) (.scalar UnitVec.second) =
      .scalar UnitVec.meter ∧
    evalExpr 10 [] e = .ok (.vScalar 3 UnitVec.second) ∧
    formatScalarWithUnit 3 UnitVec.meter ≠ formatScalarWithUnit 3 UnitVec.second ∧
    inferExpr 10 [] e = .err (.branchMismatch (.scalar UnitVec.meter) (.scalar UnitVec.second)) := by
  refine ⟨rfl, rfl, by decide, rfl⟩

/-- **Counterexample 3 (Refutation of First-Wins `if`-Branch Join on `m` vs Plain `1`)**:
    For `if false { 5 m } else { 3 }`:
    - Buggy first-wins join attaches `" m"` to plain scalar `3`!
    - Sound `inferExpr` fails closed with `.err (.branchMismatch (.scalar meter) (.scalar one))`. -/
theorem counterexample_03_if_branch_unit_vs_plain :
    let e : Expr := .ifExpr (.litBool false)
      (.litScalar 5 UnitVec.meter) (.litScalar 3 UnitVec.one)
    buggyJoinIfFirstWins (.scalar UnitVec.meter) (.scalar UnitVec.one) =
      .scalar UnitVec.meter ∧
    evalExpr 10 [] e = .ok (.vScalar 3 UnitVec.one) ∧
    inferExpr 10 [] e = .err (.branchMismatch (.scalar UnitVec.meter) (.scalar UnitVec.one)) := by
  refine ⟨rfl, rfl, rfl⟩

/-- **Counterexample 4 (Refutation of Missing `for`-Loop Shadowing)**:
    With outer `x = 10 m`, inside `for x in [1, 2] { "${x}" }`:
    - Buggy non-shadowing scope leaks outer `x : meter` into the loop body.
    - Sound `forExpr` shadows `x` to `one`, infers `array str`, evaluates to
      `["1", "2"]`, and preserves outer `x : meter` after exiting the loop! -/
theorem counterexample_04_for_loop_shadowing :
    let outerSt : ScopeStack := [[(vX, .scalar UnitVec.meter)]]
    let outerDs : DynScope := [[(vX, .vScalar 10 UnitVec.meter)]]
    let forE : Expr := .forExpr vX
      (.arrayLit [.litScalar 1 UnitVec.one, .litScalar 2 UnitVec.one])
      (.interp [.hole (.var vX)])
    lookupScope vX (buggyNoShadowScope outerSt) = some (.scalar UnitVec.meter) ∧
    inferExpr 20 outerSt forE = .ok (.array .str) ∧
    evalExpr 20 outerDs forE = .ok (.vArray [.vStr "1", .vStr "2"]) ∧
    lookupScope vX outerSt = some (.scalar UnitVec.meter) := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- **Counterexample 5 (Refutation of Missing `match`-Arm Pattern Shadowing)**:
    With outer `x = 10 m`, `match #ok(7 s) { #ok(x) -> "${x}" }`:
    - Buggy non-shadowing scope leaks outer `x : meter` (printing `"7 m"`).
    - Sound `matchExpr` shadows `x` to `second` and evaluates to `"7 s"`. -/
theorem counterexample_05_match_arm_shadowing :
    let outerSt : ScopeStack := [[(vX, .scalar UnitVec.meter)]]
    let outerDs : DynScope := [[(vX, .vScalar 10 UnitVec.meter)]]
    let armsTy : List (TagId × UnitTy) := [(tagOk, .scalar UnitVec.second)]
    let matchE : Expr := .matchExpr
      (.tagLit tagOk (.litScalar 7 UnitVec.second) armsTy)
      [(tagOk, vX, .interp [.hole (.var vX)])]
    lookupScope vX (buggyNoShadowScope outerSt) = some (.scalar UnitVec.meter) ∧
    inferExpr 20 outerSt matchE = .ok .str ∧
    evalExpr 20 outerDs matchE = .ok (.vStr "7 s") := by
  refine ⟨rfl, rfl, rfl⟩

/-- **Counterexample 6 (Refutation of Missing Lambda Parameter Shadowing + Lexical Capture)**:
    With outer `x = 10 m, y = 4 s`, `(|x: 1| "${x} / ${y}")(42)`:
    - Buggy non-shadowing scope leaks outer `x : meter` into the lambda body.
    - Sound `lambda` shadows `x` to dimensionless `1` while capturing `y : s`,
      evaluating to `"42 / 4 s"`. -/
theorem counterexample_06_lambda_shadow_and_capture :
    let outerSt : ScopeStack := [[(vX, .scalar UnitVec.meter), (vY, .scalar UnitVec.second)]]
    let outerDs : DynScope := [[(vX, .vScalar 10 UnitVec.meter), (vY, .vScalar 4 UnitVec.second)]]
    let callE : Expr := .call
      (.lambda [(vX, .scalar UnitVec.one)]
        (.interp [.hole (.var vX), .lit " / ", .hole (.var vY)]))
      [.litScalar 42 UnitVec.one]
    lookupScope vX (buggyNoShadowScope outerSt) = some (.scalar UnitVec.meter) ∧
    inferExpr 20 outerSt callE = .ok .str ∧
    evalExpr 20 outerDs callE = .ok (.vStr "42 / 4 s") := by
  refine ⟨rfl, rfl, rfl⟩

/-- **Counterexample 7 (Refutation of Missing `local fn` Parameter Shadowing & Leakage)**:
    In `{ x = 10 m; local fn f(x: s) -> str = "${x}"; "${f(3 s)} | ${x}" }`:
    - Inside `f`, parameter `x` shadows outer `x : m` with `s` (`"3 s"`).
    - After `local fn`, outer `x` remains `10 m` (`"10 m"`), yielding `"3 s | 10 m"`. -/
theorem counterexample_07_local_fn_shadow_and_isolation :
    let prog : Expr := .block
      [ .bind vX (.litScalar 10 UnitVec.meter),
        .localFn vFn [(vX, .scalar UnitVec.second)] .str
          (.interp [.hole (.var vX)]) ]
      (.interp
        [ .hole (.call (.var vFn) [.litScalar 3 UnitVec.second]),
          .lit " | ",
          .hole (.var vX) ])
    inferExpr 30 [] prog = .ok .str ∧
    evalExpr 30 [] prog = .ok (.vStr "3 s | 10 m") := by
  refine ⟨rfl, rfl⟩

/-- **Counterexample 8 (Refutation of Unsound Truncating `sqrt` on Odd Exponents)**:
    For `sqrt(9 m)`:
    - Buggy truncating `sqrt` yields `UnitVec.one`, violating `mul r r = meter`!
    - Sound `inferExpr` rejects `sqrt(9 m)` fail-closed with `.err (.oddSqrtExponent meter)`.
    - Meanwhile, `sqrt(9 m^2)` succeeds and yields `3 m` (`"3 m"`). -/
theorem counterexample_08_sqrt_odd_vs_even :
    let badE : Expr := .sqrt (.litScalar 9 UnitVec.meter)
    let goodE : Expr := .interp [.hole (.sqrt (.litScalar 9 UnitVec.sqMeter))]
    UnitVec.mul (buggyTruncSqrt UnitVec.meter) (buggyTruncSqrt UnitVec.meter) ≠ UnitVec.meter ∧
    inferExpr 10 [] badE = .err (.oddSqrtExponent UnitVec.meter) ∧
    inferExpr 10 [] goodE = .ok .str ∧
    evalExpr 10 [] goodE = .ok (.vStr "3 m") := by
  refine ⟨by decide, rfl, rfl, rfl⟩

/-- **Counterexample 9 (Refutation of Unsound `loop` Accumulator Unit Drift)**:
    In `loop k { initial .acc = 2 m; acc' = acc * 3 m }` (2 iterations):
    - Buggy init-only checker claims the loop returns `meter`.
    - Runtime iteration 2 produces `18 m^3` (`cuMeter ≠ meter`)!
    - Sound `inferExpr` rejects the loop fail-closed with `.err (.loopUnitDrift meter sqMeter)`. -/
theorem counterexample_09_loop_accumulator_drift :
    let driftLoop : Expr := .loopAcc vK vAcc
      (.litScalar 2 UnitVec.meter)
      (.bin .mul (.var vAcc) (.litScalar 3 UnitVec.meter))
      2
    buggyInferLoopInitOnly 10 [] (.litScalar 2 UnitVec.meter) = .ok (.scalar UnitVec.meter) ∧
    evalExpr 30 [] driftLoop = .ok (.vScalar 18 UnitVec.cuMeter) ∧
    UnitVec.cuMeter ≠ UnitVec.meter ∧
    inferExpr 20 [] driftLoop = .err (.loopUnitDrift (.scalar UnitVec.meter) (.scalar UnitVec.sqMeter)) := by
  refine ⟨rfl, rfl, by decide, rfl⟩

/-- **Counterexample 10 (Refutation of Sibling-Block Scope Leakage)**:
    In `{ x = 1 s; { x = 5 m; x }; "${x}" }`:
    - Buggy flat-frame block leaks `x : meter` into the outer scope.
    - Sound `block` isolates the inner frame so sibling `"${x}"` still sees `1 s`. -/
theorem counterexample_10_sibling_block_no_leak :
    let outerSt : ScopeStack := [[(vX, .scalar UnitVec.second)]]
    let innerStmts : List Stmt := [.bind vX (.litScalar 5 UnitVec.meter)]
    let prog : Expr := .block
      [ .bind vX (.litScalar 1 UnitVec.second),
        .exprStmt (.block innerStmts (.var vX)) ]
      (.interp [.hole (.var vX)])
    (∃ stLeak, buggyBlockLeakStmts 10 outerSt innerStmts = .ok stLeak ∧
      lookupScope vX stLeak = some (.scalar UnitVec.meter)) ∧
    inferExpr 30 [] prog = .ok .str ∧
    evalExpr 30 [] prog = .ok (.vStr "1 s") := by
  refine ⟨⟨[[(vX, .scalar UnitVec.meter), (vX, .scalar UnitVec.second)]], rfl, rfl⟩, rfl, rfl⟩

/-- **Counterexample 11 (End-to-End Derived Unit Propagation Across Struct/Array/Tuple/Loop/Block/`sqrt`)**:
    Verifies constructive unit propagation through all 6 derived constructs:
    1. Struct literal + `with` update + field projection (`dist / time -> m/s`)
    2. Array literal + indexing (`[10 m, 20 m][1] -> 20 m`) and `.len` (`2`, dimensionless)
    3. Tuple literal + projection (`(10 m, 2 s).0 / (10 m, 2 s).1 -> 5 m/s`)
    4. Unit-preserving loop accumulator (`0 m + 3 * 5 m -> 15 m`)
    5. Nested block tail unit propagation (`{ a = 4 m/s; a * a } -> 16 m^2/s^2`)
    6. `sqrt` on derived `m^2/s^2` (`sqrt(16 m^2/s^2) -> 4 m/s`). -/
theorem derived_propagation_end_to_end :
    let structE : Expr :=
      .bin .div
        (.fieldProj
          (.structWith
            (.structLit [(fDist, .litScalar 10 UnitVec.meter), (fTime, .litScalar 2 UnitVec.second)])
            fDist (.litScalar 20 UnitVec.meter))
          fDist)
        (.fieldProj
          (.structLit [(fDist, .litScalar 10 UnitVec.meter), (fTime, .litScalar 2 UnitVec.second)])
          fTime)
    let arrElemE : Expr :=
      .arrayIdx (.arrayLit [.litScalar 10 UnitVec.meter, .litScalar 20 UnitVec.meter])
        (.litScalar 1 UnitVec.one)
    let arrLenE : Expr :=
      .arrayLen (.arrayLit [.litScalar 10 UnitVec.meter, .litScalar 20 UnitVec.meter])
    let tupE : Expr :=
      .bin .div
        (.tupleProj (.tupleLit [.litScalar 10 UnitVec.meter, .litScalar 2 UnitVec.second]) 0)
        (.tupleProj (.tupleLit [.litScalar 10 UnitVec.meter, .litScalar 2 UnitVec.second]) 1)
    let loopE : Expr :=
      .loopAcc vK vAcc
        (.litScalar 0 UnitVec.meter)
        (.bin .add (.var vAcc) (.litScalar 5 UnitVec.meter))
        3
    let blkSqrtE : Expr :=
      .sqrt (.block [.bind vX (.litScalar 4 UnitVec.mps)] (.bin .mul (.var vX) (.var vX)))
    let fullInterp : Expr := .interp
      [ .lit "s=", .hole structE,
        .lit "; a=", .hole arrElemE,
        .lit "; n=", .hole arrLenE,
        .lit "; t=", .hole tupE,
        .lit "; l=", .hole loopE,
        .lit "; r=", .hole blkSqrtE ]
    inferExpr 40 [] fullInterp = .ok .str ∧
    evalExpr 40 [] fullInterp = .ok (.vStr "s=10 m/s; a=20 m; n=2; t=5 m/s; l=15 m; r=4 m/s") := by
  refine ⟨rfl, rfl⟩

/-- **Counterexample 12 (Fail-Closed Rejection of Non-Printable Compound Types in `${...}`)**:
    Interpolating a struct, array, or tuple directly in `${...}` is rejected
    fail-closed with `.err (.interpNonPrintable _)`. -/
theorem counterexample_12_non_printable_interp_rejected :
    let arrHole : Expr := .interp [.hole (.arrayLit [.litScalar 1 UnitVec.meter])]
    let tupHole : Expr := .interp [.hole (.tupleLit [.litScalar 1 UnitVec.meter])]
    let recHole : Expr := .interp [.hole (.structLit [(fDist, .litScalar 1 UnitVec.meter)])]
    inferExpr 15 [] arrHole = .err (.interpNonPrintable (.array (.scalar UnitVec.meter))) ∧
    inferExpr 15 [] tupHole = .err (.interpNonPrintable (.tuple [.scalar UnitVec.meter])) ∧
    inferExpr 15 [] recHole = .err (.interpNonPrintable (.record [(fDist, .scalar UnitVec.meter)])) := by
  refine ⟨rfl, rfl, rfl⟩

end ZedVerify.Stage1C52LexicalUnitInterpSound
