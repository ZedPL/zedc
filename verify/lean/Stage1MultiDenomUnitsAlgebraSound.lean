/-!
# CLAUDE S55 Multi-Denominator Dimensional Units Group & Conversion Soundness

Formalizes Stage 1 multi-denominator dimensional unit algebra, left-associative
parsing, parenthesized normalization, and exact linear/affine unit conversions:

1. Free Abelian group and Z-module structure on SI dimensional exponents `DimVec`
   (m, kg, s, A, K, mol, cd), plus non-associativity counterexample for subtraction.
2. Total recursive-descent parser for unit token streams supporting left-associative
   `*` and `/`, parenthesized subexpressions, and integer exponents `^n`.
3. Proof that left-associative multi-denominator parsing `J/K/kg` yields the exact
   same dimensional vector as parenthesized `J/(K*kg)`, while legacy `J/K*kg`
   flips the sign of `kg` (`kg^2` vs `kg^0`), plus syntax rejection counterexamples.
4. Parenthesized unit normalization (`flattenExpr` + `evalFlat`) proved semantically
   equivalent to `evalDim`, together with quotient and power distribution laws.
5. Exact rational arithmetic (`ExactRat`) and linear/affine unit conversions
   (`AffineUnit`), proving exact `toSI`/`fromSI` roundtrip, `u -> v -> u`
   conversion roundtrip, transitivity, linear additivity, concrete °C/K/°F
   witnesses, dimensional mismatch rejection, affine non-linearity, and rejection
   of offset-bearing units inside multiplicative/divisive compound expressions.

Pure Lean 4 core + `Init` only; standalone zero-trust kernel proof.
-/

namespace ZedVerify.Stage1MultiDenomUnitsAlgebraSound

-- ============================================================================
-- Section 1: SI Dimensional Exponent Abelian Group Z^7
-- ============================================================================

/-- 7-dimensional SI exponent vector `(m, kg, s, A, K, mol, cd) ∈ Z^7`. -/
structure DimVec where
  m   : Int
  kg  : Int
  s   : Int
  A   : Int
  K   : Int
  mol : Int
  cd  : Int
  deriving Repr, DecidableEq

namespace DimVec

def zero : DimVec := ⟨0, 0, 0, 0, 0, 0, 0⟩
def add (x y : DimVec) : DimVec :=
  ⟨x.m + y.m, x.kg + y.kg, x.s + y.s, x.A + y.A, x.K + y.K, x.mol + y.mol, x.cd + y.cd⟩
def neg (x : DimVec) : DimVec :=
  ⟨-x.m, -x.kg, -x.s, -x.A, -x.K, -x.mol, -x.cd⟩
def sub (x y : DimVec) : DimVec :=
  ⟨x.m - y.m, x.kg - y.kg, x.s - y.s, x.A - y.A, x.K - y.K, x.mol - y.mol, x.cd - y.cd⟩
def scale (k : Int) (x : DimVec) : DimVec :=
  ⟨k * x.m, k * x.kg, k * x.s, k * x.A, k * x.K, k * x.mol, k * x.cd⟩
def sumList (xs : List DimVec) : DimVec := xs.foldl add zero

/-- Theorem 1: `DimVec.add` is associative. -/
theorem add_assoc (x y z : DimVec) : add (add x y) z = add x (add y z) := by
  cases x; cases y; cases z; simp only [add, Int.add_assoc]

/-- Theorem 2: `DimVec.add` is commutative. -/
theorem add_comm (x y : DimVec) : add x y = add y x := by
  cases x; cases y; simp only [add, Int.add_comm]

/-- Theorem 3: `DimVec.zero` is a two-sided identity for `DimVec.add`. -/
theorem add_zero_identities (x : DimVec) : add x zero = x ∧ add zero x = x := by
  cases x; constructor <;> simp [add, zero]

/-- Theorem 4: `DimVec.neg` is a two-sided additive inverse for `DimVec.add`. -/
theorem add_neg_inverses (x : DimVec) : add x (neg x) = zero ∧ add (neg x) x = zero := by
  cases x; constructor <;> (simp only [add, neg, zero]; congr <;> omega)

/-- Theorem 5: `DimVec.neg` is involutive and distributes over `DimVec.add`. -/
theorem neg_involutive_and_distrib (x y : DimVec) :
    neg (neg x) = x ∧ neg (add x y) = add (neg x) (neg y) := by
  cases x; cases y
  exact ⟨by simp only [neg]; congr <;> omega, by simp only [neg, add]; congr <;> omega⟩

/-- Theorem 6: `DimVec.sub` laws (definition via `neg`, self-cancellation, add-sub cancel). -/
theorem sub_laws (x y : DimVec) :
    sub x y = add x (neg y) ∧ sub x x = zero ∧ sub (add x y) y = x := by
  cases x; cases y
  refine ⟨by simp only [sub, add, neg]; congr <;> omega,
          by simp only [sub, zero]; congr <;> omega,
          by simp only [sub, add]; congr <;> omega⟩

/-- Theorem 7: Z-module scaling laws (`0`, `1`, `-1`, left/right distributivity, associativity). -/
theorem scale_laws (a b : Int) (x y : DimVec) :
    scale 0 x = zero ∧
    scale 1 x = x ∧
    scale (-1) x = neg x ∧
    scale (a + b) x = add (scale a x) (scale b x) ∧
    scale a (add x y) = add (scale a x) (scale a y) ∧
    scale a (scale b x) = scale (a * b) x := by
  cases x; cases y
  refine ⟨by simp [scale, zero], by simp [scale],
          by simp only [scale, neg]; congr <;> omega,
          by simp only [scale, add, Int.add_mul],
          by simp only [scale, add, Int.mul_add],
          by simp only [scale, Int.mul_assoc]⟩

/-- Helper: `scale` distributes over `sub`. -/
theorem scale_sub (k : Int) (x y : DimVec) :
    scale k (sub x y) = sub (scale k x) (scale k y) := by
  cases x; cases y; simp only [scale, sub, Int.mul_sub]

/-- Theorem 8: Multi-denominator quotient law in `Z^7`: `(a - b) - c = a - (b + c)`. -/
theorem sub_sub_eq_sub_add (a b c : DimVec) : sub (sub a b) c = sub a (add b c) := by
  cases a; cases b; cases c; simp only [sub, add]; congr 1 <;> omega

/-- Helper: `foldl add` shifts by its accumulator. -/
theorem foldl_add_shift (init : DimVec) (ds : List DimVec) :
    ds.foldl add init = add init (sumList ds) := by
  induction ds generalizing init with
  | nil => simp only [List.foldl, sumList]; exact (add_zero_identities init).1.symm
  | cons d rest ih =>
    simp only [List.foldl, sumList]
    rw [ih (add init d), ih (add zero d), (add_zero_identities d).2]
    exact add_assoc init d (sumList rest)

/-- Theorem 9: Iterated left-associative division equals subtracting the sum of denominators. -/
theorem foldl_sub_eq_sub_sumList (a : DimVec) (ds : List DimVec) :
    ds.foldl sub a = sub a (sumList ds) := by
  induction ds generalizing a with
  | nil => cases a; simp [List.foldl, sumList, sub, zero]
  | cons d rest ih =>
    simp only [List.foldl, sumList]
    rw [ih (sub a d), foldl_add_shift (add zero d) rest, (add_zero_identities d).2]
    exact sub_sub_eq_sub_add a d (sumList rest)

end DimVec

-- Canonical SI base and derived dimensions
def dimM   : DimVec := ⟨1, 0, 0, 0, 0, 0, 0⟩
def dimKg  : DimVec := ⟨0, 1, 0, 0, 0, 0, 0⟩
def dimS   : DimVec := ⟨0, 0, 1, 0, 0, 0, 0⟩
def dimA   : DimVec := ⟨0, 0, 0, 1, 0, 0, 0⟩
def dimK   : DimVec := ⟨0, 0, 0, 0, 1, 0, 0⟩
def dimMol : DimVec := ⟨0, 0, 0, 0, 0, 1, 0⟩
def dimCd  : DimVec := ⟨0, 0, 0, 0, 0, 0, 1⟩
def dimHz  : DimVec := ⟨0, 0, -1, 0, 0, 0, 0⟩
def dimN   : DimVec := ⟨1, 1, -2, 0, 0, 0, 0⟩
def dimJ   : DimVec := ⟨2, 1, -2, 0, 0, 0, 0⟩
def dimW   : DimVec := ⟨2, 1, -3, 0, 0, 0, 0⟩
def dimPa  : DimVec := ⟨-1, 1, -2, 0, 0, 0, 0⟩
def dimV   : DimVec := ⟨2, 1, -3, -1, 0, 0, 0⟩
def dimSpecificHeat : DimVec := ⟨2, 0, -2, 0, -1, 0, 0⟩

/-- Theorem 10 (Negative Counterexample): `DimVec.sub` is NOT associative —
    right-associating `J / (K / kg)` flips `kg` to `+2` instead of `0`. -/
theorem sub_not_assoc_counterexample :
    DimVec.sub (DimVec.sub dimJ dimK) dimKg ≠ DimVec.sub dimJ (DimVec.sub dimK dimKg) := by
  decide

-- ============================================================================
-- Section 2: Unit Symbols, AST, and Total Left-Associative Parser
-- ============================================================================

/-- Unit symbols covering SI base units, derived units, and scaled/affine units. -/
inductive UnitSym where
  | m | kg | s | A | K | mol | cd
  | Hz | N | J | W | Pa | V
  | km | g | ms | kJ | h | degC | degF
  deriving Repr, DecidableEq

/-- Dimensional vector of each unit symbol. -/
def UnitSym.dim : UnitSym → DimVec
  | .m => dimM | .kg => dimKg | .s => dimS | .A => dimA | .K => dimK
  | .mol => dimMol | .cd => dimCd | .Hz => dimHz | .N => dimN | .J => dimJ
  | .W => dimW | .Pa => dimPa | .V => dimV | .km => dimM | .g => dimKg
  | .ms => dimS | .kJ => dimJ | .h => dimS | .degC => dimK | .degF => dimK

/-- Token vocabulary for Stage 1 unit expressions. -/
inductive UnitTok where
  | sym (u : UnitSym) | one | mul | div | caret (n : Int) | lparen | rparen
  deriving Repr, DecidableEq

/-- Parsed unit expression AST. -/
inductive UnitExpr where
  | one | atom (u : UnitSym) | mul (a b : UnitExpr) | div (a b : UnitExpr) | pow (a : UnitExpr) (n : Int)
  deriving Repr, DecidableEq

/-- Semantic evaluation of a `UnitExpr` into `DimVec`. -/
def evalDim : UnitExpr → DimVec
  | .one     => DimVec.zero
  | .atom u  => u.dim
  | .mul a b => DimVec.add (evalDim a) (evalDim b)
  | .div a b => DimVec.sub (evalDim a) (evalDim b)
  | .pow a n => DimVec.scale n (evalDim a)

-- Total recursive-descent parser with explicit fuel (guaranteed structural termination).
mutual
  def parseTermAux : Nat → List UnitTok → Option (UnitExpr × List UnitTok)
    | 0, _ => none
    | fuel + 1, toks =>
      match parseFactorAux fuel toks with
      | none => none
      | some (lhs, rest) => parseTermTail fuel lhs rest

  def parseTermTail : Nat → UnitExpr → List UnitTok → Option (UnitExpr × List UnitTok)
    | 0, _, _ => none
    | fuel + 1, lhs, .mul :: rest =>
      match parseFactorAux fuel rest with
      | none => none
      | some (rhs, rest') => parseTermTail fuel (.mul lhs rhs) rest'
    | fuel + 1, lhs, .div :: rest =>
      match parseFactorAux fuel rest with
      | none => none
      | some (rhs, rest') => parseTermTail fuel (.div lhs rhs) rest'
    | _ + 1, lhs, rest => some (lhs, rest)

  def parseFactorAux : Nat → List UnitTok → Option (UnitExpr × List UnitTok)
    | 0, _ => none
    | fuel + 1, toks =>
      match parsePrimaryAux fuel toks with
      | none => none
      | some (base, .caret n :: rest) => some (.pow base n, rest)
      | some (base, rest) => some (base, rest)

  def parsePrimaryAux : Nat → List UnitTok → Option (UnitExpr × List UnitTok)
    | 0, _ => none
    | _ + 1, .sym u :: rest => some (.atom u, rest)
    | _ + 1, .one :: rest => some (.one, rest)
    | fuel + 1, .lparen :: rest =>
      match parseTermAux fuel rest with
      | some (inner, .rparen :: rest') => some (inner, rest')
      | _ => none
    | _ + 1, _ => none
end

/-- Top-level total unit expression parser requiring full token consumption. -/
def parseTokens (toks : List UnitTok) : Option UnitExpr :=
  match parseTermAux (4 * toks.length + 4) toks with
  | some (expr, []) => some expr
  | _ => none

-- ============================================================================
-- Section 3: Left-Associative Multi-Denominator Parsing & Rejection Properties
-- ============================================================================

def toksSpecificHeatSlash  : List UnitTok := [.sym .J, .div, .sym .K, .div, .sym .kg]
def toksSpecificHeatParen  : List UnitTok := [.sym .J, .div, .lparen, .sym .K, .mul, .sym .kg, .rparen]
def toksSpecificHeatLegacy : List UnitTok := [.sym .J, .div, .sym .K, .mul, .sym .kg]
def toksPureMultiDenomSlash  : List UnitTok := [.one, .div, .sym .K, .div, .sym .kg]
def toksPureMultiDenomParen  : List UnitTok := [.one, .div, .lparen, .sym .K, .mul, .sym .kg, .rparen]
def toksPureMultiDenomLegacy : List UnitTok := [.one, .div, .sym .K, .mul, .sym .kg]

/-- Theorem 11: Left-associative parse of `J/K/kg` produces `(J / K) / kg`. -/
theorem parse_J_div_K_div_kg :
    parseTokens toksSpecificHeatSlash =
      some (.div (.div (.atom .J) (.atom .K)) (.atom .kg)) := by
  decide

/-- Theorem 12: Parenthesized parse of `J/(K*kg)` produces `J / (K * kg)`. -/
theorem parse_J_div_paren_K_mul_kg :
    parseTokens toksSpecificHeatParen =
      some (.div (.atom .J) (.mul (.atom .K) (.atom .kg))) := by
  decide

/-- Theorem 13 (S55 Core Soundness): `J/K/kg` and `J/(K*kg)` evaluate to the exact
    same SI dimension `dimSpecificHeat = m^2 * s^-2 * K^-1` (`kg` cancels to `0`). -/
theorem multi_denom_specific_heat_equiv :
    (parseTokens toksSpecificHeatSlash).map evalDim = some dimSpecificHeat ∧
    (parseTokens toksSpecificHeatParen).map evalDim = some dimSpecificHeat ∧
    (parseTokens toksSpecificHeatSlash).map evalDim =
      (parseTokens toksSpecificHeatParen).map evalDim := by
  decide

/-- Theorem 14 (Negative Counterexample — Legacy Sign-Flip Defect):
    Legacy `J/K*kg` parses left-associatively as `(J / K) * kg`, giving `kg^2`
    instead of `kg^0`, so its dimension differs from `J/K/kg`. -/
theorem legacy_J_div_K_mul_kg_sign_flip :
    parseTokens toksSpecificHeatLegacy =
      some (.mul (.div (.atom .J) (.atom .K)) (.atom .kg)) ∧
    (parseTokens toksSpecificHeatLegacy).map evalDim =
      some ⟨2, 2, -2, 0, -1, 0, 0⟩ ∧
    (parseTokens toksSpecificHeatLegacy).map evalDim ≠
      (parseTokens toksSpecificHeatSlash).map evalDim := by
  decide

/-- Theorem 15: Pure multi-denominator `1/K/kg` matches `1/(K*kg)` and rejects
    legacy `1/K*kg` (`K^-1 * kg^1 ≠ K^-1 * kg^-1`). -/
theorem pure_multi_denom_equiv_and_legacy_counterexample :
    (parseTokens toksPureMultiDenomSlash).map evalDim =
      (parseTokens toksPureMultiDenomParen).map evalDim ∧
    (parseTokens toksPureMultiDenomSlash).map evalDim =
      some ⟨0, -1, 0, 0, -1, 0, 0⟩ ∧
    (parseTokens toksPureMultiDenomLegacy).map evalDim ≠
      (parseTokens toksPureMultiDenomSlash).map evalDim := by
  decide

/-- Theorem 16 (Negative Counterexamples — Malformed Syntax Rejection):
    The parser rejects empty streams, unclosed/empty/extra parentheses,
    trailing binary operators, and consecutive binary operators. -/
theorem parse_rejects_malformed_inputs :
    parseTokens [] = none ∧
    parseTokens [.lparen, .sym .K, .mul, .sym .kg] = none ∧
    parseTokens [.sym .J, .div] = none ∧
    parseTokens [.sym .J, .rparen] = none ∧
    parseTokens [.lparen, .rparen] = none ∧
    parseTokens [.sym .J, .div, .div, .sym .K] = none := by
  decide

-- ============================================================================
-- Section 4: Parenthesized Unit Normalization & Algebraic Distribution Laws
-- ============================================================================

/-- Flattens a `UnitExpr` into signed `(UnitSym, Int)` factors, eliminating parens/div/pow. -/
def flattenExpr (s : Int) : UnitExpr → List (UnitSym × Int)
  | .one     => []
  | .atom u  => [(u, s)]
  | .mul a b => flattenExpr s a ++ flattenExpr s b
  | .div a b => flattenExpr s a ++ flattenExpr (-s) b
  | .pow a n => flattenExpr (s * n) a

/-- Evaluates a flattened factor list into `DimVec`. -/
def evalFlat : List (UnitSym × Int) → DimVec
  | []           => DimVec.zero
  | (u, e) :: xs => DimVec.add (DimVec.scale e u.dim) (evalFlat xs)

/-- Helper: `evalFlat` is homomorphic over list append. -/
theorem evalFlat_append (xs ys : List (UnitSym × Int)) :
    evalFlat (xs ++ ys) = DimVec.add (evalFlat xs) (evalFlat ys) := by
  induction xs with
  | nil => simp only [List.nil_append, evalFlat]; exact (DimVec.add_zero_identities _).2.symm
  | cons p rest ih =>
    cases p with
    | mk u e =>
      simp only [List.cons_append, evalFlat, ih]
      exact (DimVec.add_assoc (DimVec.scale e u.dim) (evalFlat rest) (evalFlat ys)).symm

/-- Theorem 17 (Parenthesized Normalization Soundness):
    Flattening any `UnitExpr` at sign/scale `s` preserves dimensional semantics exactly. -/
theorem evalFlat_flattenExpr (e : UnitExpr) (s : Int) :
    evalFlat (flattenExpr s e) = DimVec.scale s (evalDim e) := by
  induction e generalizing s with
  | one => simp [flattenExpr, evalFlat, evalDim, DimVec.scale, DimVec.zero]
  | atom u =>
    simp only [flattenExpr, evalFlat, evalDim]
    exact (DimVec.add_zero_identities (DimVec.scale s u.dim)).1
  | mul a b iha ihb =>
    simp only [flattenExpr, evalDim, evalFlat_append, iha, ihb]
    exact (DimVec.scale_laws s 1 (evalDim a) (evalDim b)).2.2.2.2.1.symm
  | div a b iha ihb =>
    simp only [flattenExpr, evalDim, evalFlat_append, iha, ihb]
    rw [DimVec.scale_sub]
    have hneg : DimVec.scale (-s) (evalDim b) = DimVec.neg (DimVec.scale s (evalDim b)) := by
      have h1 : (-s : Int) = (-1) * s := by omega
      rw [h1, ← (DimVec.scale_laws (-1) s (evalDim b) (evalDim b)).2.2.2.2.2]
      exact (DimVec.scale_laws (-1) 1 (DimVec.scale s (evalDim b)) (evalDim b)).2.2.1
    rw [hneg]
    exact (DimVec.sub_laws (DimVec.scale s (evalDim a)) (DimVec.scale s (evalDim b))).1.symm
  | pow a n iha =>
    simp only [flattenExpr, evalDim, iha]
    exact (DimVec.scale_laws s n (evalDim a) (evalDim a)).2.2.2.2.2.symm

/-- Theorem 18: Top-level unit normalization `flattenExpr 1` is semantically exact. -/
theorem normalize_unit_sound (e : UnitExpr) : evalFlat (flattenExpr 1 e) = evalDim e := by
  rw [evalFlat_flattenExpr]
  exact (DimVec.scale_laws 1 1 (evalDim e) (evalDim e)).2.1

/-- Theorem 19: General parenthesized & quotient algebraic distribution laws on `UnitExpr`. -/
theorem unitExpr_distribution_laws (a b c : UnitExpr) (n : Int) :
    evalDim (.div (.div a b) c) = evalDim (.div a (.mul b c)) ∧
    evalDim (.div a (.div b c)) = evalDim (.div (.mul a c) b) ∧
    evalDim (.pow (.mul a b) n) = evalDim (.mul (.pow a n) (.pow b n)) ∧
    evalDim (.pow (.div a b) n) = evalDim (.div (.pow a n) (.pow b n)) := by
  refine ⟨DimVec.sub_sub_eq_sub_add _ _ _, ?_,
          (DimVec.scale_laws n 1 _ _).2.2.2.2.1, DimVec.scale_sub n _ _⟩
  simp only [evalDim]
  cases evalDim a; cases evalDim b; cases evalDim c
  simp only [DimVec.sub, DimVec.add]; congr 1 <;> omega

/-- Theorem 20: Multi-denominator AST fold evaluates to subtracting the sum of denominator dimensions. -/
theorem evalDim_foldl_div (a : UnitExpr) (ds : List UnitExpr) :
    evalDim (ds.foldl .div a) = DimVec.sub (evalDim a) (DimVec.sumList (ds.map evalDim)) := by
  induction ds generalizing a with
  | nil =>
    simp only [List.foldl, List.map, DimVec.sumList]
    cases evalDim a; simp [DimVec.sub, DimVec.zero]
  | cons d rest ih =>
    simp only [List.foldl, List.map, DimVec.sumList]
    rw [ih (.div a d), DimVec.foldl_add_shift (DimVec.add DimVec.zero (evalDim d)) (rest.map evalDim),
        (DimVec.add_zero_identities (evalDim d)).2]
    exact DimVec.sub_sub_eq_sub_add (evalDim a) (evalDim d) (DimVec.sumList (rest.map evalDim))

/-- Theorem 21: Deeply parenthesized power-of-quotient witness: `(m / (s * K))^2`
    normalizes identically to `m^2 / s^2 / K^2`, while chained `^2^2` is rejected. -/
theorem paren_power_quotient_witness :
    let eBad := parseTokens [.lparen, .sym .m, .div, .lparen, .sym .s, .mul, .sym .K, .rparen, .rparen, .caret 2, .caret 2]
    let e2 := parseTokens [.lparen, .sym .m, .div, .lparen, .sym .s, .mul, .sym .K, .rparen, .rparen, .caret 2]
    let e3 := parseTokens [.sym .m, .caret 2, .div, .sym .s, .caret 2, .div, .sym .K, .caret 2]
    eBad = none ∧
    e2.map evalDim = some ⟨2, 0, -2, 0, -2, 0, 0⟩ ∧
    e2.map evalDim = e3.map evalDim := by
  decide

-- ============================================================================
-- Section 5: Exact Rational Arithmetic Q (Zero-Axiom Kernel Model)
-- ============================================================================

/-- Exact rational number `num / den` with strictly positive denominator `den > 0`. -/
structure ExactRat where
  num     : Int
  den     : Int
  den_pos : 0 < den
  deriving Repr

namespace ExactRat

/-- Semantic equality of exact rationals via cross-multiplication. -/
def Equiv (x y : ExactRat) : Prop := x.num * y.den = y.num * x.den

instance (x y : ExactRat) : Decidable (Equiv x y) :=
  inferInstanceAs (Decidable (x.num * y.den = y.num * x.den))

def ofInt (n : Int) : ExactRat := ⟨n, 1, by omega⟩
def zero : ExactRat := ofInt 0
def one  : ExactRat := ofInt 1
def add (x y : ExactRat) : ExactRat :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Int.mul_pos x.den_pos y.den_pos⟩
def neg (x : ExactRat) : ExactRat := ⟨-x.num, x.den, x.den_pos⟩
def sub (x y : ExactRat) : ExactRat := add x (neg y)
def mul (x y : ExactRat) : ExactRat :=
  ⟨x.num * y.num, x.den * y.den, Int.mul_pos x.den_pos y.den_pos⟩

/-- Exact reciprocal for any nonzero rational (`x.num ≠ 0`), preserving `den > 0`. -/
def inv (x : ExactRat) (hx : x.num ≠ 0) : ExactRat :=
  if h : 0 < x.num then ⟨x.den, x.num, h⟩ else ⟨-x.den, -x.num, by omega⟩

private theorem int_mul_right_cancel {a b c : Int} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have hsub : (a - b) * c = 0 := by rw [Int.sub_mul, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp hsub with hab | hc0
  · omega
  · exact absurd hc0 hc

/-- Theorem 22: `ExactRat.Equiv` is an equivalence relation (`refl`, `symm`, `trans`). -/
theorem equiv_is_equivalence :
    (∀ x : ExactRat, Equiv x x) ∧
    (∀ x y : ExactRat, Equiv x y → Equiv y x) ∧
    (∀ x y z : ExactRat, Equiv x y → Equiv y z → Equiv x z) := by
  refine ⟨fun _ => rfl, fun _ _ h => h.symm, fun x y z hxy hyz => ?_⟩
  unfold Equiv at hxy hyz ⊢
  apply int_mul_right_cancel (c := y.den) (by have := y.den_pos; omega)
  calc x.num * z.den * y.den = (x.num * y.den) * z.den := by
        rw [Int.mul_assoc, Int.mul_comm z.den y.den, ← Int.mul_assoc]
    _ = (y.num * x.den) * z.den := by rw [hxy]
    _ = (y.num * z.den) * x.den := by
        rw [Int.mul_assoc, Int.mul_comm x.den z.den, ← Int.mul_assoc]
    _ = (z.num * y.den) * x.den := by rw [hyz]
    _ = z.num * x.den * y.den := by
        rw [Int.mul_assoc, Int.mul_comm y.den x.den, ← Int.mul_assoc]

/-- Helper: `Equiv` is congruent under `add`. -/
theorem add_congr {x₁ x₂ y₁ y₂ : ExactRat} (hx : Equiv x₁ x₂) (hy : Equiv y₁ y₂) :
    Equiv (add x₁ y₁) (add x₂ y₂) := by
  unfold Equiv at hx hy ⊢
  simp only [add]
  have h1 : x₁.num * y₁.den * (x₂.den * y₂.den) = (x₁.num * x₂.den) * (y₁.den * y₂.den) := by
    rw [Int.mul_assoc, ← Int.mul_assoc y₁.den x₂.den y₂.den, Int.mul_comm y₁.den x₂.den,
        Int.mul_assoc x₂.den y₁.den y₂.den, ← Int.mul_assoc]
  have h2 : y₁.num * x₁.den * (x₂.den * y₂.den) = (y₁.num * y₂.den) * (x₁.den * x₂.den) := by
    rw [Int.mul_assoc, ← Int.mul_assoc x₁.den x₂.den y₂.den,
        Int.mul_comm (x₁.den * x₂.den) y₂.den, ← Int.mul_assoc]
  have h3 : x₂.num * y₂.den * (x₁.den * y₁.den) = (x₂.num * x₁.den) * (y₁.den * y₂.den) := by
    rw [Int.mul_assoc, Int.mul_comm y₂.den (x₁.den * y₁.den), Int.mul_assoc x₁.den y₁.den y₂.den,
        ← Int.mul_assoc]
  have h4 : y₂.num * x₂.den * (x₁.den * y₁.den) = (y₂.num * y₁.den) * (x₁.den * x₂.den) := by
    rw [Int.mul_assoc, Int.mul_comm x₂.den (x₁.den * y₁.den), Int.mul_comm x₁.den y₁.den,
        Int.mul_assoc y₁.den x₁.den x₂.den, ← Int.mul_assoc]
  rw [Int.add_mul, Int.add_mul, h1, h2, h3, h4, hx, hy]

/-- Helper: `Equiv` is congruent under `mul`. -/
theorem mul_congr {x₁ x₂ y₁ y₂ : ExactRat} (hx : Equiv x₁ x₂) (hy : Equiv y₁ y₂) :
    Equiv (mul x₁ y₁) (mul x₂ y₂) := by
  unfold Equiv at hx hy ⊢
  simp only [mul]
  calc x₁.num * y₁.num * (x₂.den * y₂.den)
      = (x₁.num * x₂.den) * (y₁.num * y₂.den) := by
          rw [Int.mul_assoc, ← Int.mul_assoc y₁.num x₂.den y₂.den, Int.mul_comm y₁.num x₂.den,
              Int.mul_assoc x₂.den y₁.num y₂.den, ← Int.mul_assoc]
    _ = (x₂.num * x₁.den) * (y₂.num * y₁.den) := by rw [hx, hy]
    _ = x₂.num * y₂.num * (x₁.den * y₁.den) := by
          rw [Int.mul_assoc, ← Int.mul_assoc x₁.den y₂.num y₁.den, Int.mul_comm x₁.den y₂.num,
              Int.mul_assoc y₂.num x₁.den y₁.den, ← Int.mul_assoc]

/-- Helper: `inv` preserves `num ≠ 0`. -/
theorem inv_num_ne_zero (x : ExactRat) (hx : x.num ≠ 0) : (inv x hx).num ≠ 0 := by
  have hd := x.den_pos
  unfold inv; split <;> (simp only; omega)

/-- Helper: `mul (mul s x) (inv s hs) ≈ x`. -/
theorem mul_inv_cancel_right (s x : ExactRat) (hs : s.num ≠ 0) :
    Equiv (mul (mul s x) (inv s hs)) x := by
  have hcore : s.num * x.num * s.den * x.den = x.num * (s.den * x.den * s.num) := by
    rw [Int.mul_comm s.num x.num, Int.mul_assoc, Int.mul_assoc,
        Int.mul_comm s.num (s.den * x.den), ← Int.mul_assoc]
  unfold Equiv mul inv
  split
  · exact hcore
  · simp only; rw [Int.mul_neg, Int.neg_mul, hcore, ← Int.mul_neg, ← Int.mul_neg]

/-- Helper: `mul s (mul x (inv s hs)) ≈ x`. -/
theorem mul_inv_cancel_left (s x : ExactRat) (hs : s.num ≠ 0) :
    Equiv (mul s (mul x (inv s hs))) x := by
  have hcore : s.num * (x.num * s.den) * x.den = x.num * (s.den * (x.den * s.num)) := by
    rw [Int.mul_comm x.num s.den, ← Int.mul_assoc, Int.mul_comm s.num s.den,
        Int.mul_assoc s.den s.num x.num, Int.mul_comm s.num x.num,
        ← Int.mul_assoc, Int.mul_comm s.den x.num, Int.mul_assoc,
        Int.mul_assoc, Int.mul_comm s.num x.den]
  unfold Equiv mul inv
  split
  · exact hcore
  · simp only; rw [Int.mul_neg, Int.mul_neg, Int.neg_mul, hcore, ← Int.mul_neg, ← Int.mul_neg, ← Int.mul_neg]

/-- Helper: `sub (add a b) b ≈ a`. -/
theorem add_sub_cancel (a b : ExactRat) : Equiv (sub (add a b) b) a := by
  unfold Equiv sub add neg
  simp only
  rw [Int.add_mul (a.num * b.den) (b.num * a.den) b.den, Int.add_assoc,
      Int.neg_mul, Int.mul_assoc b.num a.den b.den, Int.add_right_neg, Int.add_zero,
      Int.mul_assoc a.num b.den b.den, Int.mul_assoc a.num (b.den * b.den) a.den,
      Int.mul_comm (b.den * b.den) a.den, ← Int.mul_assoc a.den b.den b.den]

/-- Helper: `add (sub a b) b ≈ a`. -/
theorem sub_add_cancel (a b : ExactRat) : Equiv (add (sub a b) b) a := by
  unfold Equiv sub add neg
  simp only
  rw [Int.add_mul (a.num * b.den) (-b.num * a.den) b.den, Int.add_assoc,
      Int.neg_mul, Int.neg_mul, Int.mul_assoc b.num a.den b.den, Int.add_left_neg, Int.add_zero,
      Int.mul_assoc a.num b.den b.den, Int.mul_assoc a.num (b.den * b.den) a.den,
      Int.mul_comm (b.den * b.den) a.den, ← Int.mul_assoc a.den b.den b.den]

/-- Helper: `add x z ≈ x` and `sub x z ≈ x` when `z.num = 0`. -/
theorem add_zero_num (x z : ExactRat) (hz : z.num = 0) : Equiv (add x z) x := by
  unfold Equiv add; simp only [hz, Int.zero_mul, Int.add_zero]
  rw [Int.mul_assoc, Int.mul_comm z.den x.den, ← Int.mul_assoc]

theorem sub_zero_num (x z : ExactRat) (hz : z.num = 0) : Equiv (sub x z) x := by
  unfold Equiv sub add neg; simp only [hz, Int.neg_zero, Int.zero_mul, Int.add_zero]
  rw [Int.mul_assoc, Int.mul_comm z.den x.den, ← Int.mul_assoc]

/-- Helper: `mul` distributes over `add` (`s * (x + y) ≈ s * x + s * y`). -/
theorem mul_add_distrib (s x y : ExactRat) :
    Equiv (mul s (add x y)) (add (mul s x) (mul s y)) := by
  unfold Equiv mul add
  simp only
  have hD : s.den * x.den * (s.den * y.den) = s.den * s.den * (x.den * y.den) := by
    rw [Int.mul_assoc s.den x.den (s.den * y.den), ← Int.mul_assoc x.den s.den y.den,
        Int.mul_comm x.den s.den, Int.mul_assoc s.den x.den y.den, ← Int.mul_assoc]
  rw [hD, Int.mul_add, ← Int.mul_assoc s.num x.num y.den, ← Int.mul_assoc s.num y.num x.den,
      Int.add_mul, Int.add_mul]
  congr 1
  · rw [Int.mul_assoc (s.num * x.num) y.den, ← Int.mul_assoc y.den (s.den * s.den),
        Int.mul_comm y.den (s.den * s.den), Int.mul_assoc s.den s.den y.den,
        Int.mul_comm s.den (s.den * y.den), Int.mul_assoc (s.den * y.den) s.den,
        ← Int.mul_assoc (s.num * x.num)]
  · rw [Int.mul_assoc (s.num * y.num) x.den, ← Int.mul_assoc x.den (s.den * s.den),
        Int.mul_comm x.den (s.den * s.den), Int.mul_assoc s.den s.den x.den,
        Int.mul_comm s.den (s.den * x.den), Int.mul_assoc (s.den * x.den) s.den,
        ← Int.mul_assoc (s.num * y.num)]

/-- Helper: `mul (x + y) s ≈ x * s + y * s`. -/
theorem add_mul_distrib (x y s : ExactRat) :
    Equiv (mul (add x y) s) (add (mul x s) (mul y s)) := by
  have h1 : Equiv (mul (add x y) s) (mul s (add x y)) := by
    unfold Equiv mul; simp only [Int.mul_comm]
  have h2 : Equiv (add (mul s x) (mul s y)) (add (mul x s) (mul y s)) :=
    add_congr (by unfold Equiv mul; simp only [Int.mul_comm])
              (by unfold Equiv mul; simp only [Int.mul_comm])
  exact equiv_is_equivalence.2.2 _ _ _ h1
    (equiv_is_equivalence.2.2 _ _ _ (mul_add_distrib s x y) h2)

end ExactRat

-- ============================================================================
-- Section 6: Linear & Affine Unit Conversion Soundness
-- ============================================================================

/-- A physical unit with exact SI dimension, nonzero linear scale, and affine offset:
    `toSI u x = u.scale * x + u.offset`. -/
structure AffineUnit where
  dim      : DimVec
  scale    : ExactRat
  offset   : ExactRat
  scale_nz : scale.num ≠ 0

def AffineUnit.isLinear (u : AffineUnit) : Bool := u.offset.num == 0

def toSI (u : AffineUnit) (x : ExactRat) : ExactRat :=
  ExactRat.add (ExactRat.mul u.scale x) u.offset

def fromSI (u : AffineUnit) (y : ExactRat) : ExactRat :=
  ExactRat.mul (ExactRat.sub y u.offset) (ExactRat.inv u.scale u.scale_nz)

def convertValue (u v : AffineUnit) (x : ExactRat) : ExactRat := fromSI v (toSI u x)

def convertValue? (u v : AffineUnit) (x : ExactRat) : Option ExactRat :=
  if u.dim = v.dim then some (convertValue u v x) else none

/-- Theorem 23 (Exact `toSI`/`fromSI` Left Inverse): `fromSI u (toSI u x) ≈ x`. -/
theorem fromSI_toSI_roundtrip (u : AffineUnit) (x : ExactRat) :
    ExactRat.Equiv (fromSI u (toSI u x)) x :=
  ExactRat.equiv_is_equivalence.2.2 _ _ _
    (ExactRat.mul_congr (ExactRat.add_sub_cancel (ExactRat.mul u.scale x) u.offset)
      (ExactRat.equiv_is_equivalence.1 _))
    (ExactRat.mul_inv_cancel_right u.scale x u.scale_nz)

/-- Theorem 24 (Exact `toSI`/`fromSI` Right Inverse): `toSI u (fromSI u y) ≈ y`. -/
theorem toSI_fromSI_roundtrip (u : AffineUnit) (y : ExactRat) :
    ExactRat.Equiv (toSI u (fromSI u y)) y :=
  ExactRat.equiv_is_equivalence.2.2 _ _ _
    (ExactRat.add_congr (ExactRat.mul_inv_cancel_left u.scale (ExactRat.sub y u.offset) u.scale_nz)
      (ExactRat.equiv_is_equivalence.1 _))
    (ExactRat.sub_add_cancel y u.offset)

/-- Helper: `fromSI` respects `ExactRat.Equiv`. -/
theorem fromSI_congr (u : AffineUnit) {y₁ y₂ : ExactRat} (hy : ExactRat.Equiv y₁ y₂) :
    ExactRat.Equiv (fromSI u y₁) (fromSI u y₂) :=
  ExactRat.mul_congr (ExactRat.add_congr hy (ExactRat.equiv_is_equivalence.1 _))
    (ExactRat.equiv_is_equivalence.1 _)

/-- Theorem 25 (Exact Affine Conversion Roundtrip): Converting `u -> v -> u`
    recovers the exact original value `x` for any affine units `u, v`. -/
theorem convertValue_roundtrip (u v : AffineUnit) (x : ExactRat) :
    ExactRat.Equiv (convertValue v u (convertValue u v x)) x :=
  ExactRat.equiv_is_equivalence.2.2 _ _ _
    (fromSI_congr u (toSI_fromSI_roundtrip v (toSI u x)))
    (fromSI_toSI_roundtrip u x)

/-- Theorem 26 (Exact Affine Conversion Transitivity): `u -> v -> w` equals `u -> w`. -/
theorem convertValue_trans (u v w : AffineUnit) (x : ExactRat) :
    ExactRat.Equiv (convertValue v w (convertValue u v x)) (convertValue u w x) :=
  fromSI_congr w (toSI_fromSI_roundtrip v (toSI u x))

/-- Theorem 27 (Identity Conversion): Converting a unit to itself is the identity. -/
theorem convertValue_self (u : AffineUnit) (x : ExactRat) :
    ExactRat.Equiv (convertValue u u x) x :=
  fromSI_toSI_roundtrip u x

/-- Theorem 28 (Linear Conversion Additivity): When both `u` and `v` are linear
    (`offset.num = 0`), conversion is strictly additive (`f(x + y) ≈ f(x) + f(y)`). -/
theorem linear_convert_additive (u v : AffineUnit)
    (hu : u.offset.num = 0) (hv : v.offset.num = 0) (x y : ExactRat) :
    ExactRat.Equiv (convertValue u v (ExactRat.add x y))
      (ExactRat.add (convertValue u v x) (convertValue u v y)) := by
  have hlin : ∀ z, ExactRat.Equiv (convertValue u v z)
      (ExactRat.mul (ExactRat.mul u.scale z) (ExactRat.inv v.scale v.scale_nz)) := fun z =>
    ExactRat.mul_congr
      (ExactRat.equiv_is_equivalence.2.2 _ _ _
        (ExactRat.sub_zero_num _ v.offset hv)
        (ExactRat.add_zero_num _ u.offset hu))
      (ExactRat.equiv_is_equivalence.1 _)
  exact ExactRat.equiv_is_equivalence.2.2 _ _ _ (hlin (ExactRat.add x y))
    (ExactRat.equiv_is_equivalence.2.2 _ _ _
      (ExactRat.mul_congr (ExactRat.mul_add_distrib u.scale x y) (ExactRat.equiv_is_equivalence.1 _))
      (ExactRat.equiv_is_equivalence.2.2 _ _ _
        (ExactRat.add_mul_distrib (ExactRat.mul u.scale x) (ExactRat.mul u.scale y)
          (ExactRat.inv v.scale v.scale_nz))
        (ExactRat.add_congr (ExactRat.equiv_is_equivalence.2.1 _ _ (hlin x))
          (ExactRat.equiv_is_equivalence.2.1 _ _ (hlin y)))))

-- ============================================================================
-- Section 7: Compound Linear Composition, Concrete Witnesses & Rejections
-- ============================================================================

/-- Multiply two units only if both are purely linear (rejects affine offsets like °C). -/
def composeMul? (u v : AffineUnit) : Option AffineUnit :=
  if u.isLinear && v.isLinear then
    some ⟨DimVec.add u.dim v.dim, ExactRat.mul u.scale v.scale, ExactRat.zero,
          Int.mul_ne_zero u.scale_nz v.scale_nz⟩
  else none

/-- Divide two units only if both are purely linear (rejects affine offsets like °C). -/
def composeDiv? (u v : AffineUnit) : Option AffineUnit :=
  if u.isLinear && v.isLinear then
    some ⟨DimVec.sub u.dim v.dim, ExactRat.mul u.scale (ExactRat.inv v.scale v.scale_nz),
          ExactRat.zero, Int.mul_ne_zero u.scale_nz (ExactRat.inv_num_ne_zero v.scale v.scale_nz)⟩
  else none

def unitM    : AffineUnit := ⟨dimM,  ExactRat.one, ExactRat.zero, by decide⟩
def unitKm   : AffineUnit := ⟨dimM,  ExactRat.ofInt 1000, ExactRat.zero, by decide⟩
def unitS    : AffineUnit := ⟨dimS,  ExactRat.one, ExactRat.zero, by decide⟩
def unitH    : AffineUnit := ⟨dimS,  ExactRat.ofInt 3600, ExactRat.zero, by decide⟩
def unitKg   : AffineUnit := ⟨dimKg, ExactRat.one, ExactRat.zero, by decide⟩
def unitJ    : AffineUnit := ⟨dimJ,  ExactRat.one, ExactRat.zero, by decide⟩
def unitKJ   : AffineUnit := ⟨dimJ,  ExactRat.ofInt 1000, ExactRat.zero, by decide⟩
def unitK    : AffineUnit := ⟨dimK,  ExactRat.one, ExactRat.zero, by decide⟩
def unitDegC : AffineUnit := ⟨dimK,  ExactRat.one, ⟨27315, 100, by decide⟩, by decide⟩
def unitDegF : AffineUnit :=
  ⟨dimK, ⟨5, 9, by decide⟩, ⟨45967 * 5, 100 * 9, by decide⟩, by decide⟩

/-- Theorem 29 (Concrete Affine Temperature Witnesses):
    `0 °C = 273.15 K = 32 °F`, `100 °C = 373.15 K = 212 °F`, and `-40 °C = -40 °F`. -/
theorem temperature_affine_witnesses :
    ExactRat.Equiv (convertValue unitDegC unitK (ExactRat.ofInt 0)) ⟨27315, 100, by decide⟩ ∧
    ExactRat.Equiv (convertValue unitDegC unitDegF (ExactRat.ofInt 0)) (ExactRat.ofInt 32) ∧
    ExactRat.Equiv (convertValue unitDegC unitK (ExactRat.ofInt 100)) ⟨37315, 100, by decide⟩ ∧
    ExactRat.Equiv (convertValue unitDegC unitDegF (ExactRat.ofInt 100)) (ExactRat.ofInt 212) ∧
    ExactRat.Equiv (convertValue unitDegC unitDegF (ExactRat.ofInt (-40))) (ExactRat.ofInt (-40)) := by
  decide

/-- Theorem 30 (Negative Counterexample — Affine Non-Linearity):
    Converting `0 °C + 0 °C` to Kelvin gives `273.15 K`, NOT `273.15 K + 273.15 K = 546.30 K`. -/
theorem affine_temp_not_additive_counterexample :
    ¬ ExactRat.Equiv
        (convertValue unitDegC unitK (ExactRat.add (ExactRat.ofInt 0) (ExactRat.ofInt 0)))
        (ExactRat.add (convertValue unitDegC unitK (ExactRat.ofInt 0))
                      (convertValue unitDegC unitK (ExactRat.ofInt 0))) := by
  decide

/-- Theorem 31 (Negative Counterexample — Dimensional Mismatch Rejection):
    `convertValue?` rejects incompatible dimensions (`m -> s`, `J -> K`) and accepts
    compatible ones (`km -> m`, `°C -> °F`). -/
theorem convertValue_dim_mismatch_rejection :
    convertValue? unitM unitS (ExactRat.ofInt 5) = none ∧
    convertValue? unitJ unitK (ExactRat.ofInt 1) = none ∧
    (convertValue? unitKm unitM (ExactRat.ofInt 3)).isSome = true ∧
    (convertValue? unitDegC unitDegF (ExactRat.ofInt 20)).isSome = true := by
  decide

/-- Theorem 32 (Negative Counterexample — Compound Affine Rejection):
    Offset-bearing affine units (`°C`, `°F`) are rejected in multiplicative and
    divisive compound units, while linear Kelvin `K` succeeds. -/
theorem compound_affine_rejection :
    composeMul? unitDegC unitM = none ∧
    composeDiv? unitJ unitDegC = none ∧
    composeDiv? unitJ unitDegF = none ∧
    (composeDiv? unitJ unitK).isSome = true := by
  decide

/-- Theorem 33 (Compound Linear Scale Multiplicativity):
    For any two linear units `u, v`, `composeMul? u v` succeeds and its `toSI`
    scale equals the product of the individual `toSI` scales. -/
theorem composeMul_linear_sound (u v : AffineUnit)
    (hu : u.offset.num = 0) (hv : v.offset.num = 0) (x y : ExactRat) :
    ∃ uv, composeMul? u v = some uv ∧
      uv.dim = DimVec.add u.dim v.dim ∧
      ExactRat.Equiv (toSI uv (ExactRat.mul x y)) (ExactRat.mul (toSI u x) (toSI v y)) := by
  have hlinU : u.isLinear = true := by simp [AffineUnit.isLinear, hu]
  have hlinV : v.isLinear = true := by simp [AffineUnit.isLinear, hv]
  refine ⟨⟨DimVec.add u.dim v.dim, ExactRat.mul u.scale v.scale, ExactRat.zero,
            Int.mul_ne_zero u.scale_nz v.scale_nz⟩,
          by simp [composeMul?, hlinU, hlinV], rfl, ?_⟩
  unfold toSI
  have hL := ExactRat.add_zero_num
    (ExactRat.mul (ExactRat.mul u.scale v.scale) (ExactRat.mul x y)) ExactRat.zero rfl
  have hR := ExactRat.mul_congr
    (ExactRat.equiv_is_equivalence.2.1 _ _ (ExactRat.add_zero_num (ExactRat.mul u.scale x) u.offset hu))
    (ExactRat.equiv_is_equivalence.2.1 _ _ (ExactRat.add_zero_num (ExactRat.mul v.scale y) v.offset hv))
  have hMid : ExactRat.Equiv
      (ExactRat.mul (ExactRat.mul u.scale v.scale) (ExactRat.mul x y))
      (ExactRat.mul (ExactRat.mul u.scale x) (ExactRat.mul v.scale y)) := by
    unfold ExactRat.Equiv ExactRat.mul; simp only
    have hnum : u.scale.num * v.scale.num * (x.num * y.num) =
        u.scale.num * x.num * (v.scale.num * y.num) := by
      rw [Int.mul_assoc, ← Int.mul_assoc v.scale.num x.num y.num, Int.mul_comm v.scale.num x.num,
          Int.mul_assoc x.num v.scale.num y.num, ← Int.mul_assoc]
    have hden : u.scale.den * v.scale.den * (x.den * y.den) =
        u.scale.den * x.den * (v.scale.den * y.den) := by
      rw [Int.mul_assoc, ← Int.mul_assoc v.scale.den x.den y.den, Int.mul_comm v.scale.den x.den,
          Int.mul_assoc x.den v.scale.den y.den, ← Int.mul_assoc]
    rw [hnum, hden]
  exact ExactRat.equiv_is_equivalence.2.2 _ _ _ hL
    (ExactRat.equiv_is_equivalence.2.2 _ _ _ hMid hR)

/-- Maps each `UnitSym` to its `AffineUnit` representation. -/
def symToAffine : UnitSym → AffineUnit
  | .m => unitM | .kg => unitKg | .s => unitS
  | .A => ⟨dimA, ExactRat.one, ExactRat.zero, by decide⟩ | .K => unitK
  | .mol => ⟨dimMol, ExactRat.one, ExactRat.zero, by decide⟩
  | .cd => ⟨dimCd, ExactRat.one, ExactRat.zero, by decide⟩
  | .Hz => ⟨dimHz, ExactRat.one, ExactRat.zero, by decide⟩
  | .N => ⟨dimN, ExactRat.one, ExactRat.zero, by decide⟩ | .J => unitJ
  | .W => ⟨dimW, ExactRat.one, ExactRat.zero, by decide⟩
  | .Pa => ⟨dimPa, ExactRat.one, ExactRat.zero, by decide⟩
  | .V => ⟨dimV, ExactRat.one, ExactRat.zero, by decide⟩ | .km => unitKm
  | .g => ⟨dimKg, ⟨1, 1000, by decide⟩, ExactRat.zero, by decide⟩
  | .ms => ⟨dimS, ⟨1, 1000, by decide⟩, ExactRat.zero, by decide⟩
  | .kJ => unitKJ | .h => unitH | .degC => unitDegC | .degF => unitDegF

/-- Evaluates a parsed `UnitExpr` into an `AffineUnit`, rejecting affine offsets
    in compound `*`/`/` expressions. -/
def evalAffine? : UnitExpr → Option AffineUnit
  | .one     => some ⟨DimVec.zero, ExactRat.one, ExactRat.zero, by decide⟩
  | .atom u  => some (symToAffine u)
  | .mul a b =>
    match evalAffine? a, evalAffine? b with
    | some ua, some ub => composeMul? ua ub
    | _, _ => none
  | .div a b =>
    match evalAffine? a, evalAffine? b with
    | some ua, some ub => composeDiv? ua ub
    | _, _ => none
  | .pow a n =>
    match evalAffine? a with
    | some ua => if ua.isLinear && n == 1 then some ua else none
    | none => none

/-- End-to-end Stage 1 parsed-unit conversion `srcToks -> dstToks`. -/
def convertParsed? (srcToks dstToks : List UnitTok) (x : ExactRat) : Option ExactRat :=
  match parseTokens srcToks, parseTokens dstToks with
  | some es, some ed =>
    match evalAffine? es, evalAffine? ed with
    | some us, some ud => convertValue? us ud x
    | _, _ => none
  | _, _ => none

/-- Decidable check that an optional rational result exists and equals `target`. -/
def optRatEq (o : Option ExactRat) (target : ExactRat) : Bool :=
  match o with
  | some r => decide (ExactRat.Equiv r target)
  | none   => false

/-- Theorem 34 (End-to-End Stage 1 Multi-Denominator Conversion & Rejection):
    1. `kJ/K/kg -> J/(K*kg)` converts `4` to `4000`.
    2. `J/K/kg -> J/(K*kg)` converts `4184` to `4184` (exact identity).
    3. `km/h -> m/s` converts `36` to `10`.
    4. `J/K/kg -> J/K*kg` (legacy sign-flip) is rejected (`none`).
    5. `J/degC/kg -> J/(K*kg)` (compound affine offset) is rejected (`none`). -/
theorem end_to_end_multi_denom_conversion_and_rejection :
    optRatEq (convertParsed? [.sym .kJ, .div, .sym .K, .div, .sym .kg]
                             toksSpecificHeatParen (ExactRat.ofInt 4)) (ExactRat.ofInt 4000) = true ∧
    optRatEq (convertParsed? toksSpecificHeatSlash
                             toksSpecificHeatParen (ExactRat.ofInt 4184)) (ExactRat.ofInt 4184) = true ∧
    optRatEq (convertParsed? [.sym .km, .div, .sym .h]
                             [.sym .m, .div, .sym .s] (ExactRat.ofInt 36)) (ExactRat.ofInt 10) = true ∧
    convertParsed? toksSpecificHeatSlash toksSpecificHeatLegacy (ExactRat.ofInt 4184) = none ∧
    convertParsed? [.sym .J, .div, .sym .degC, .div, .sym .kg]
                   toksSpecificHeatParen (ExactRat.ofInt 1) = none := by
  decide

end ZedVerify.Stage1MultiDenomUnitsAlgebraSound
