/-
  Stage1S44CryptosafeBigIntLitSound.lean — Zero-trust Lean 4.36.0 soundness proof
  for S44: Signed 64-Bit Literal/Constant Rejection & IR BigInt Handle Defense in `@cryptosafe`.

  Standalone zero-trust Lean 4.36.0 proof using pure Lean 4 core + `Init` with zero external
  imports, kernel-checked under `--trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.Stage1S44CryptosafeBigIntLitSound

/-! === PART 1: SIGNED 64-BIT INTEGER BOUNDS `[-2^63, 2^63 - 1]` === -/

def I64_MIN : Int := -(2 ^ 63)
def I64_MAX : Int := 2 ^ 63 - 1
def POW2_63 : Nat := 2 ^ 63

/-- Signed 64-bit range predicate: `x ∈ [-2^63, 2^63 - 1]`. -/
def inSigned64 (x : Int) : Prop :=
  I64_MIN ≤ x ∧ x ≤ I64_MAX

/-- Executable Boolean classifier for signed 64-bit range membership. -/
def inSigned64b (x : Int) : Bool :=
  decide (I64_MIN ≤ x) && decide (x ≤ I64_MAX)

/-- Theorem 1: Soundness and completeness of `inSigned64b` with respect to `inSigned64`. -/
theorem inSigned64b_iff (x : Int) : inSigned64b x = true ↔ inSigned64 x := by
  unfold inSigned64b inSigned64
  simp [Bool.and_eq_true, decide_eq_true_eq]

/-- Theorem 2: Half-open interval characterization `[-2^63, 2^63)` of signed 64-bit integers. -/
theorem inSigned64_iff_half_open (x : Int) :
    inSigned64 x ↔ -(2 ^ 63 : Int) ≤ x ∧ x < (2 ^ 63 : Int) := by
  unfold inSigned64 I64_MIN I64_MAX
  omega

/-- Theorem 3: Exact signed 64-bit boundary classification (`-2^63` and `2^63 - 1` accepted;
    `-2^63 - 1`, `2^63`, and `2^64 - 1` rejected). -/
theorem inSigned64_boundaries :
    inSigned64 (-(2 ^ 63)) ∧
    inSigned64 (2 ^ 63 - 1) ∧
    ¬ inSigned64 (-(2 ^ 63) - 1) ∧
    ¬ inSigned64 (2 ^ 63) ∧
    ¬ inSigned64 (2 ^ 64 - 1) := by
  unfold inSigned64 I64_MIN I64_MAX
  decide

/-- Theorem 4: Exact unary negation asymmetry on signed 64-bit integers: `-x` is in signed 64-bit
    range if and only if either `x` is in range and `x ≠ I64_MIN`, or `x = 2^63`. -/
theorem inSigned64_neg_iff (x : Int) :
    inSigned64 (-x) ↔ (inSigned64 x ∧ x ≠ I64_MIN) ∨ x = (2 ^ 63 : Int) := by
  unfold inSigned64 I64_MIN I64_MAX
  constructor
  · intro ⟨h1, h2⟩
    by_cases hEq : x = (2 ^ 63 : Int)
    · exact Or.inr hEq
    · exact Or.inl ⟨⟨by omega, by omega⟩, fun hMin => by omega⟩
  · intro h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | hEq
    · exact ⟨by omega, by omega⟩
    · subst hEq; exact ⟨by omega, by omega⟩

/-! === PART 2: DECIMAL / HEX / BIN / OCT LITERAL PARSING WITH UNARY NEGATION === -/

inductive Radix where
  | dec | hex | bin | oct
  deriving DecidableEq, Repr

def radixBase : Radix → Nat
  | .dec => 10
  | .hex => 16
  | .bin => 2
  | .oct => 8

def validDigit (r : Radix) (d : Nat) : Bool :=
  decide (d < radixBase r)

def validDigits (r : Radix) (ds : List Nat) : Bool :=
  ds.all (validDigit r)

def parseDigitsAux (r : Radix) (acc : Nat) : List Nat → Nat
  | [] => acc
  | d :: ds => parseDigitsAux r (acc * radixBase r + d) ds

def parseDigits (r : Radix) (ds : List Nat) : Nat :=
  parseDigitsAux r 0 ds

structure SignedLit where
  neg : Bool
  radix : Radix
  digits : List Nat
  deriving DecidableEq, Repr

def evalSignedLit (lit : SignedLit) : Int :=
  let mag : Int := (parseDigits lit.radix lit.digits : Int)
  if lit.neg then -mag else mag

/-- S44 static literal bound classifier:
    negative literals accept magnitudes up to `2^63` (`-2^63` accepted, `-2^63 - 1` rejected),
    while non-negative literals accept magnitudes up to `2^63 - 1` (`2^63` rejected). -/
def litFitsSigned64 (lit : SignedLit) : Bool :=
  let mag := parseDigits lit.radix lit.digits
  if lit.neg then decide (mag ≤ POW2_63) else decide (mag < POW2_63)

/-- Theorem 5: Every supported radix has base at least `2`. -/
theorem radixBase_ge_two (r : Radix) : 2 ≤ radixBase r := by
  cases r <;> decide

/-- Theorem 6: Positional shift invariant of `parseDigitsAux` by structural induction on digits. -/
theorem parseDigitsAux_shift (r : Radix) (acc : Nat) (ds : List Nat) :
    parseDigitsAux r acc ds = acc * (radixBase r) ^ ds.length + parseDigitsAux r 0 ds := by
  induction ds generalizing acc with
  | nil => simp [parseDigitsAux]
  | cons d rest ih =>
    simp only [parseDigitsAux, List.length_cons, Nat.zero_mul, Nat.zero_add]
    rw [ih (acc * radixBase r + d), ih d, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc]
    rw [Nat.mul_comm (radixBase r) ((radixBase r) ^ rest.length)]
    omega

/-- Theorem 7: Concatenation law for positional digit parsing across all radices. -/
theorem parseDigits_append (r : Radix) (ds1 ds2 : List Nat) :
    parseDigits r (ds1 ++ ds2) =
      parseDigits r ds1 * (radixBase r) ^ ds2.length + parseDigits r ds2 := by
  unfold parseDigits
  have hAux : ∀ acc, parseDigitsAux r acc (ds1 ++ ds2) =
      parseDigitsAux r (parseDigitsAux r acc ds1) ds2 := by
    induction ds1 with
    | nil => intro acc; rfl
    | cons d rest ih =>
      intro acc
      simp only [List.cons_append, parseDigitsAux]
      exact ih (acc * radixBase r + d)
  rw [hAux 0, parseDigitsAux_shift]

/-- Theorem 8: Strict positional upper bound: any `n`-digit valid literal has value `< base^n`. -/
theorem parseDigits_lt_pow (r : Radix) (ds : List Nat)
    (hValid : validDigits r ds = true) :
    parseDigits r ds < (radixBase r) ^ ds.length := by
  unfold parseDigits
  induction ds with
  | nil => simp [parseDigitsAux]
  | cons d rest ih =>
    unfold validDigits at hValid
    simp only [List.all_cons, Bool.and_eq_true, validDigit, decide_eq_true_eq] at hValid
    rcases hValid with ⟨hd, hrest⟩
    have hIh := ih hrest
    simp only [parseDigitsAux, Nat.zero_mul, Nat.zero_add, List.length_cons]
    rw [parseDigitsAux_shift]
    have hMul : (d + 1) * (radixBase r) ^ rest.length ≤
        (radixBase r) * (radixBase r) ^ rest.length := Nat.mul_le_mul_right _ hd
    rw [Nat.pow_succ, Nat.mul_comm ((radixBase r) ^ rest.length) (radixBase r)]
    have hExpand : (d + 1) * (radixBase r) ^ rest.length =
        d * (radixBase r) ^ rest.length + (radixBase r) ^ rest.length := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Theorem 9: Soundness and completeness of `litFitsSigned64` with respect to `inSigned64`. -/
theorem litFitsSigned64_iff (lit : SignedLit) :
    litFitsSigned64 lit = true ↔ inSigned64 (evalSignedLit lit) := by
  unfold litFitsSigned64 evalSignedLit inSigned64 I64_MIN I64_MAX POW2_63
  cases hNeg : lit.neg <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] <;> omega

/-- Theorem 10: General unary-negation boundary theorem: `-2^63` is accepted and `-2^63 - 1`
    is rejected regardless of radix representation. -/
theorem litFitsSigned64_neg_boundary (r : Radix) (dsMin dsUnder : List Nat)
    (hMin : parseDigits r dsMin = POW2_63)
    (hUnder : parseDigits r dsUnder = POW2_63 + 1) :
    litFitsSigned64 ⟨true, r, dsMin⟩ = true ∧
    litFitsSigned64 ⟨true, r, dsUnder⟩ = false := by
  unfold litFitsSigned64
  simp only [↓reduceIte, hMin, hUnder, POW2_63]
  constructor <;> decide

/-- Theorem 11: General positive boundary theorem: `2^63 - 1` is accepted and `2^63` is rejected
    regardless of radix representation. -/
theorem litFitsSigned64_pos_boundary (r : Radix) (dsMax dsOver : List Nat)
    (hMax : parseDigits r dsMax = POW2_63 - 1)
    (hOver : parseDigits r dsOver = POW2_63) :
    litFitsSigned64 ⟨false, r, dsMax⟩ = true ∧
    litFitsSigned64 ⟨false, r, dsOver⟩ = false := by
  unfold litFitsSigned64
  simp only [Bool.false_eq_true, ↓reduceIte, hMax, hOver, POW2_63]
  constructor <;> decide

/-- Theorem 12: Uniqueness of the signed-64 asymmetry point: `2^63` is the unique magnitude
    accepted when negated and rejected when positive. -/
theorem litFitsSigned64_unique_neg_only (r : Radix) (ds : List Nat) :
    (litFitsSigned64 ⟨true, r, ds⟩ = true ∧ litFitsSigned64 ⟨false, r, ds⟩ = false) ↔
      parseDigits r ds = POW2_63 := by
  unfold litFitsSigned64 POW2_63
  simp only [↓reduceIte, Bool.false_eq_true, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

def hex2Pow63 : List Nat := [8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def hex2Pow63Plus1 : List Nat := [8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
def hexI64Max : List Nat := [7, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15]
def dec2Pow63 : List Nat := [9, 2, 2, 3, 3, 7, 2, 0, 3, 6, 8, 5, 4, 7, 7, 5, 8, 0, 8]
def oct2Pow63 : List Nat := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def bin2Pow63 : List Nat := 1 :: List.replicate 63 0

/-- Theorem 13: Concrete decimal, hex, octal, and binary boundary verification:
    `-2^63` accepted and `+2^63` rejected in all four radices; `-2^63 - 1` rejected and
    `0x7FFF_FFFF_FFFF_FFFF` accepted. -/
theorem litFitsSigned64_concrete_radices :
    litFitsSigned64 ⟨true, .dec, dec2Pow63⟩ = true ∧
    litFitsSigned64 ⟨false, .dec, dec2Pow63⟩ = false ∧
    litFitsSigned64 ⟨true, .hex, hex2Pow63⟩ = true ∧
    litFitsSigned64 ⟨false, .hex, hex2Pow63⟩ = false ∧
    litFitsSigned64 ⟨true, .hex, hex2Pow63Plus1⟩ = false ∧
    litFitsSigned64 ⟨false, .hex, hexI64Max⟩ = true ∧
    litFitsSigned64 ⟨true, .oct, oct2Pow63⟩ = true ∧
    litFitsSigned64 ⟨false, .oct, oct2Pow63⟩ = false ∧
    litFitsSigned64 ⟨true, .bin, bin2Pow63⟩ = true ∧
    litFitsSigned64 ⟨false, .bin, bin2Pow63⟩ = false := by
  decide

/-! === PART 3: 2-PASS MODULE CONSTANT ALIAS PROPAGATION & LEXICAL SHADOWING === -/

inductive ConstRhs where
  | lit (l : SignedLit)
  | alias (target : Nat)
  | other
  deriving DecidableEq, Repr

structure ModuleConst where
  name : Nat
  rhs : ConstRhs
  deriving DecidableEq, Repr

def pass1Step (acc : List Nat) (c : ModuleConst) : List Nat :=
  match c.rhs with
  | .lit l => if !litFitsSigned64 l then c.name :: acc else acc
  | _ => acc

def aliasStep (acc : List Nat) (c : ModuleConst) : List Nat :=
  match c.rhs with
  | .alias target => if acc.contains target then c.name :: acc else acc
  | _ => acc

def collectBigIntPass1 (consts : List ModuleConst) : List Nat :=
  consts.foldl pass1Step []

def propagateAliasStep (consts : List ModuleConst) (bi : List Nat) : List Nat :=
  consts.foldl aliasStep bi

def collectBigInt2Pass (consts : List ModuleConst) : List Nat :=
  propagateAliasStep consts (collectBigIntPass1 consts)

def propagateN (consts : List ModuleConst) : Nat → List Nat
  | 0 => collectBigIntPass1 consts
  | n + 1 => propagateAliasStep consts (propagateN consts n)

private theorem foldl_preserves_mem {α β : Type} (f : List α → β → List α)
    (hStep : ∀ acc b x, x ∈ acc → x ∈ f acc b) :
    ∀ (bs : List β) (acc : List α) (x : α), x ∈ acc → x ∈ bs.foldl f acc := by
  intro bs
  induction bs with
  | nil => intro acc x hx; exact hx
  | cons b rest ih => intro acc x hx; exact ih (f acc b) x (hStep acc b x hx)

private theorem pass1Step_preserves (acc : List Nat) (c : ModuleConst) (x : Nat) (hx : x ∈ acc) :
    x ∈ pass1Step acc c := by
  unfold pass1Step
  cases c.rhs with
  | lit l => by_cases h : (!litFitsSigned64 l) = true <;> simp [h, hx]
  | alias _ => exact hx
  | other => exact hx

private theorem aliasStep_preserves (acc : List Nat) (c : ModuleConst) (x : Nat) (hx : x ∈ acc) :
    x ∈ aliasStep acc c := by
  unfold aliasStep
  cases c.rhs with
  | alias t => by_cases h : t ∈ acc <;> simp [h, hx]
  | lit _ => exact hx
  | other => exact hx

/-- Theorem 14: Pass 1 soundness: every direct out-of-range literal constant is recorded. -/
theorem pass1_sound (consts : List ModuleConst) (c : ModuleConst) (l : SignedLit)
    (hMem : c ∈ consts) (hRhs : c.rhs = .lit l) (hBad : litFitsSigned64 l = false) :
    c.name ∈ collectBigIntPass1 consts := by
  unfold collectBigIntPass1
  suffices hGen : ∀ (cs : List ModuleConst) (acc : List Nat),
      c ∈ cs → c.name ∈ cs.foldl pass1Step acc from hGen consts [] hMem
  intro cs
  induction cs with
  | nil => intro acc h; cases h
  | cons d rest ih =>
    intro acc h
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | hRest
    · apply foldl_preserves_mem pass1Step pass1Step_preserves
      simp [pass1Step, hRhs, hBad]
    · exact ih _ hRest

/-- Theorem 15: Pass 2 preserves every BigInt constant discovered in Pass 1. -/
theorem pass2_extends_pass1 (consts : List ModuleConst) (x : Nat)
    (hx : x ∈ collectBigIntPass1 consts) :
    x ∈ collectBigInt2Pass consts :=
  foldl_preserves_mem aliasStep aliasStep_preserves consts (collectBigIntPass1 consts) x hx

private theorem propagateAliasStep_marks (consts : List ModuleConst) (bi : List Nat)
    (c : ModuleConst) (target : Nat)
    (hMem : c ∈ consts) (hRhs : c.rhs = .alias target) (hTarget : target ∈ bi) :
    c.name ∈ propagateAliasStep consts bi := by
  unfold propagateAliasStep
  induction consts generalizing bi with
  | nil => cases hMem
  | cons d rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hMem with rfl | hRest
    · apply foldl_preserves_mem aliasStep aliasStep_preserves
      simp [aliasStep, hRhs, hTarget]
    · exact ih _ hRest (aliasStep_preserves bi d target hTarget)

/-- Theorem 16: 2-pass alias propagation catches direct module-level aliases of BigInt literals. -/
theorem pass2_propagates_alias (consts : List ModuleConst) (cSrc cAlias : ModuleConst)
    (l : SignedLit)
    (hSrcMem : cSrc ∈ consts) (hSrcRhs : cSrc.rhs = .lit l) (hBad : litFitsSigned64 l = false)
    (hAlMem : cAlias ∈ consts) (hAlRhs : cAlias.rhs = .alias cSrc.name) :
    cAlias.name ∈ collectBigInt2Pass consts :=
  propagateAliasStep_marks consts (collectBigIntPass1 consts) cAlias cSrc.name hAlMem hAlRhs
    (pass1_sound consts cSrc l hSrcMem hSrcRhs hBad)

/-- Theorem 17: Bounded `n`-pass alias propagation is monotone in the pass count `n`. -/
theorem propagateN_mono (consts : List ModuleConst) (n : Nat) (x : Nat)
    (hx : x ∈ propagateN consts n) :
    x ∈ propagateN consts (n + 1) :=
  foldl_preserves_mem aliasStep aliasStep_preserves consts (propagateN consts n) x hx

/-- Inductive predicate capturing an alias chain of length `k` from `src` to `dst`. -/
inductive AliasChain (consts : List ModuleConst) : Nat → Nat → Nat → Prop where
  | refl (x : Nat) : AliasChain consts 0 x x
  | step {k src mid dst : Nat} (c : ModuleConst)
      (hChain : AliasChain consts k src mid)
      (hMem : c ∈ consts) (hName : c.name = dst) (hRhs : c.rhs = .alias mid) :
      AliasChain consts (k + 1) src dst

/-- Theorem 18: Alias transitivity: any constant reachable via a `k`-hop alias chain from a
    Pass 1 BigInt constant is marked by `propagateN consts k`. -/
theorem propagateN_transitive (consts : List ModuleConst) (k src dst : Nat)
    (hSeed : src ∈ collectBigIntPass1 consts)
    (hChain : AliasChain consts k src dst) :
    dst ∈ propagateN consts k := by
  induction hChain with
  | refl x => simpa [propagateN] using hSeed
  | step c _hPrev hMem hName hRhs ih =>
    simp only [propagateN]
    subst hName
    exact propagateAliasStep_marks consts (propagateN consts _) c _ hMem hRhs (ih hSeed)

/-- All five lexical binder forms that shadow module-level constants in `@cryptosafe`. -/
inductive BinderKind where
  | param | localVar | loopVar | forVar | lambdaParam
  deriving DecidableEq, Repr

inductive Expr where
  | intLit (l : SignedLit)
  | var (name : Nat)
  | binOp (lhs rhs : Expr)
  | bind (kind : BinderKind) (name : Nat) (init body : Expr)
  deriving DecidableEq, Repr

/-- Static S44 `@cryptosafe` AST checker with module BigInt constant set and shadowed bindings. -/
def checkCryptoSafeExpr (biConsts shadowed : List Nat) : Expr → Bool
  | .intLit l => litFitsSigned64 l
  | .var x => if shadowed.contains x then true else !(biConsts.contains x)
  | .binOp lhs rhs =>
      checkCryptoSafeExpr biConsts shadowed lhs &&
      checkCryptoSafeExpr biConsts shadowed rhs
  | .bind _kind x init body =>
      checkCryptoSafeExpr biConsts shadowed init &&
      checkCryptoSafeExpr biConsts (x :: shadowed) body

def exprSafe (biConsts shadowed : List Nat) : Expr → Prop
  | .intLit l => inSigned64 (evalSignedLit l)
  | .var x => x ∈ shadowed ∨ x ∉ biConsts
  | .binOp lhs rhs => exprSafe biConsts shadowed lhs ∧ exprSafe biConsts shadowed rhs
  | .bind _kind x init body =>
      exprSafe biConsts shadowed init ∧ exprSafe biConsts (x :: shadowed) body

/-- Theorem 19: Shadowing preservation across all 5 binder kinds (`param`, `local`, `loop`,
    `for`, `lambda`): a variable bound by any binder is accepted inside its body even when
    its name collides with a module-level BigInt constant. -/
theorem checkExpr_shadowing_preserves (biConsts shadowed : List Nat)
    (kind : BinderKind) (x : Nat) (init : Expr)
    (hInit : checkCryptoSafeExpr biConsts shadowed init = true) :
    checkCryptoSafeExpr biConsts shadowed (.bind kind x init (.var x)) = true := by
  simp [checkCryptoSafeExpr, hInit]

/-- Theorem 20: Unshadowed rejection & init-before-shadow enforcement: referencing a BigInt
    constant `x` in `bind kind x (var x) body` is still rejected when `x` is not yet shadowed. -/
theorem checkExpr_init_before_shadow_rejected (biConsts shadowed : List Nat)
    (kind : BinderKind) (x : Nat) (body : Expr)
    (hBi : x ∈ biConsts) (hNotShad : x ∉ shadowed) :
    checkCryptoSafeExpr biConsts shadowed (.bind kind x (.var x) body) = false := by
  simp [checkCryptoSafeExpr, hNotShad, hBi]

/-- Theorem 21: Shadowing monotonicity: enlarging the shadowed scope preserves acceptance. -/
theorem checkExpr_shadowed_mono (biConsts : List Nat) (e : Expr) :
    ∀ s1 s2 : List Nat, (∀ v, v ∈ s1 → v ∈ s2) →
      checkCryptoSafeExpr biConsts s1 e = true →
      checkCryptoSafeExpr biConsts s2 e = true := by
  induction e with
  | intLit l => intro _ _ _ h; exact h
  | var x =>
    intro s1 s2 hSub h
    unfold checkCryptoSafeExpr at h ⊢
    by_cases hs1 : x ∈ s1
    · simp [hSub x hs1]
    · simp [hs1] at h
      by_cases hs2 : x ∈ s2 <;> simp [hs2, h]
  | binOp lhs rhs ihL ihR =>
    intro s1 s2 hSub h
    simp only [checkCryptoSafeExpr, Bool.and_eq_true] at h ⊢
    exact ⟨ihL s1 s2 hSub h.1, ihR s1 s2 hSub h.2⟩
  | bind kind x init body ihInit ihBody =>
    intro s1 s2 hSub h
    simp only [checkCryptoSafeExpr, Bool.and_eq_true] at h ⊢
    refine ⟨ihInit s1 s2 hSub h.1, ihBody (x :: s1) (x :: s2) ?_ h.2⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv1
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (hSub v hv1)

/-- Theorem 22: BigInt constant set antimonotonicity: if an expression is accepted under a
    larger BigInt constant set `b2`, it is also accepted under any subset `b1 ⊆ b2`. -/
theorem checkExpr_biConsts_antimono (b1 b2 : List Nat) (hSub : ∀ v, v ∈ b1 → v ∈ b2) (e : Expr) :
    ∀ shadowed : List Nat,
      checkCryptoSafeExpr b2 shadowed e = true →
      checkCryptoSafeExpr b1 shadowed e = true := by
  induction e with
  | intLit l => intro _ h; exact h
  | var x =>
    intro shadowed h
    unfold checkCryptoSafeExpr at h ⊢
    by_cases hs : x ∈ shadowed
    · simp [hs]
    · simp [hs] at h ⊢
      exact fun hb1 => h (hSub x hb1)
  | binOp lhs rhs ihL ihR =>
    intro shadowed h
    simp only [checkCryptoSafeExpr, Bool.and_eq_true] at h ⊢
    exact ⟨ihL shadowed h.1, ihR shadowed h.2⟩
  | bind kind x init body ihInit ihBody =>
    intro shadowed h
    simp only [checkCryptoSafeExpr, Bool.and_eq_true] at h ⊢
    exact ⟨ihInit shadowed h.1, ihBody (x :: shadowed) h.2⟩

/-- Theorem 23: Soundness and completeness of `checkCryptoSafeExpr` with respect to `exprSafe`. -/
theorem checkExpr_iff_exprSafe (biConsts : List Nat) (e : Expr) :
    ∀ shadowed : List Nat,
      checkCryptoSafeExpr biConsts shadowed e = true ↔ exprSafe biConsts shadowed e := by
  induction e with
  | intLit l => intro _; exact litFitsSigned64_iff l
  | var x =>
    intro shadowed
    unfold checkCryptoSafeExpr exprSafe
    by_cases hs : x ∈ shadowed <;> simp [hs]
  | binOp lhs rhs ihL ihR =>
    intro shadowed
    simp only [checkCryptoSafeExpr, exprSafe, Bool.and_eq_true, ihL shadowed, ihR shadowed]
  | bind kind x init body ihInit ihBody =>
    intro shadowed
    simp only [checkCryptoSafeExpr, exprSafe, Bool.and_eq_true, ihInit shadowed,
      ihBody (x :: shadowed)]

/-! === PART 4: LOW-ZIR `ir_validate` BIGINT HANDLE & CALL DEFENSE IN `@cryptosafe` === -/

def BI_TAG_PREFIX : Nat := 0x5A45444249
def BI_SLOT_LIMIT : Nat := 2 ^ 24
def BI_TAG_BASE : Nat := BI_TAG_PREFIX * BI_SLOT_LIMIT
def BI_TAG_MAX : Nat := BI_TAG_BASE + (BI_SLOT_LIMIT - 1)

def mkBigIntHandle (slot : Nat) : Nat := BI_TAG_BASE + (slot % BI_SLOT_LIMIT)
def bigIntHandleSlot (w : Nat) : Nat := w - BI_TAG_BASE
def isBigIntHandleWord (w : Nat) : Prop := BI_TAG_BASE ≤ w ∧ w ≤ BI_TAG_MAX

def isTaggedBigIntIntb (v : Int) : Bool :=
  decide ((BI_TAG_BASE : Int) ≤ v) && decide (v ≤ (BI_TAG_MAX : Int))

/-- Theorem 24: Bijection between valid 24-bit slots `[0, 2^24 - 1]` and tagged BigInt handle
    words `[BI_TAG_BASE, BI_TAG_MAX]`. -/
theorem mkBigIntHandle_bijection :
    (∀ s, s < BI_SLOT_LIMIT →
      isBigIntHandleWord (mkBigIntHandle s) ∧ bigIntHandleSlot (mkBigIntHandle s) = s) ∧
    (∀ w, isBigIntHandleWord w →
      bigIntHandleSlot w < BI_SLOT_LIMIT ∧ mkBigIntHandle (bigIntHandleSlot w) = w) := by
  have hPos : 0 < BI_SLOT_LIMIT := by decide
  constructor
  · intro s hs
    unfold isBigIntHandleWord mkBigIntHandle bigIntHandleSlot BI_TAG_MAX
    rw [Nat.mod_eq_of_lt hs]
    omega
  · intro w hw
    unfold isBigIntHandleWord at hw
    unfold bigIntHandleSlot mkBigIntHandle BI_TAG_MAX at *
    have hLt : w - BI_TAG_BASE < BI_SLOT_LIMIT := by omega
    refine ⟨hLt, ?_⟩
    rw [Nat.mod_eq_of_lt hLt]
    omega

/-- Theorem 25: Soundness and completeness of `isTaggedBigIntIntb` for non-negative handle words. -/
theorem isTaggedBigIntIntb_iff (w : Nat) :
    isTaggedBigIntIntb (w : Int) = true ↔ isBigIntHandleWord w := by
  unfold isTaggedBigIntIntb isBigIntHandleWord
  simp [Bool.and_eq_true, decide_eq_true_eq, Int.ofNat_le]

inductive UncheckedOp64 where
  | add | sub | mul | bitAnd | bitOr | bitXor | shl | shr
  | cmpLt | cmpLe | cmpEq | cmpNe | cmpGt | cmpGe
  deriving DecidableEq, Repr

inductive IrInst where
  | constI64 (dst : Nat) (val : Int)
  | callBigInt (dst : Nat) (slot : Nat)
  | copy (dst src : Nat)
  | unchecked64 (op : UncheckedOp64) (dst lhs rhs : Nat)
  | safeConst (dst : Nat) (val : Int)
  deriving DecidableEq, Repr

/-- Abstract taint validator (`ir_validate` BigInt gate in `@cryptosafe`). -/
def irValidateInst (biRegs : List Nat) : IrInst → Option (List Nat)
  | .constI64 dst val =>
      if !inSigned64b val then none
      else if isTaggedBigIntIntb val then some (dst :: biRegs)
      else some (biRegs.filter (· != dst))
  | .callBigInt dst _slot => some (dst :: biRegs)
  | .copy dst src =>
      if biRegs.contains src then some (dst :: biRegs)
      else some (biRegs.filter (· != dst))
  | .unchecked64 _op dst lhs rhs =>
      if biRegs.contains lhs || biRegs.contains rhs then none
      else some (biRegs.filter (· != dst))
  | .safeConst dst val =>
      if inSigned64b val && !isTaggedBigIntIntb val then some (biRegs.filter (· != dst))
      else none

def irValidateCryptoSafe : List Nat → List IrInst → Bool
  | _, [] => true
  | biRegs, inst :: rest =>
      match irValidateInst biRegs inst with
      | none => false
      | some biRegs' => irValidateCryptoSafe biRegs' rest

inductive RtVal where
  | i64 (v : Int)
  | bigInt (handle : Nat)
  deriving DecidableEq, Repr

def RtVal.isBigInt : RtVal → Bool
  | .i64 _ => false
  | .bigInt _ => true

abbrev RegEnv := Nat → RtVal

def regSet (env : RegEnv) (r : Nat) (v : RtVal) : RegEnv :=
  fun x => if x == r then v else env x

def TaintSound (biRegs : List Nat) (env : RegEnv) : Prop :=
  ∀ r, (env r).isBigInt = true → r ∈ biRegs

def execInst (env : RegEnv) : IrInst → Option RegEnv
  | .constI64 dst val =>
      if isTaggedBigIntIntb val then some (regSet env dst (.bigInt val.toNat))
      else some (regSet env dst (.i64 val))
  | .callBigInt dst slot => some (regSet env dst (.bigInt (mkBigIntHandle slot)))
  | .copy dst src => some (regSet env dst (env src))
  | .unchecked64 _op dst lhs rhs =>
      if (env lhs).isBigInt || (env rhs).isBigInt then none
      else some (regSet env dst (.i64 0))
  | .safeConst dst val => some (regSet env dst (.i64 val))

def execNoEscape : RegEnv → List IrInst → Bool
  | _, [] => true
  | env, inst :: rest =>
      match execInst env inst with
      | none => false
      | some env' => execNoEscape env' rest

private theorem taintSound_set_clean (biRegs : List Nat) (env : RegEnv) (dst : Nat) (v : RtVal)
    (hv : v.isBigInt = false) (hSound : TaintSound biRegs env) :
    TaintSound (biRegs.filter (· != dst)) (regSet env dst v) := by
  intro r hr
  unfold regSet at hr
  by_cases heq : (r == dst) = true
  · simp [heq, hv] at hr
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hr
    have hNe : (r != dst) = true := by cases h : (r == dst) <;> simp_all [bne]
    exact List.mem_filter.mpr ⟨hSound r hr, hNe⟩

private theorem taintSound_set_tainted (biRegs : List Nat) (env : RegEnv) (dst : Nat) (v : RtVal)
    (hSound : TaintSound biRegs env) :
    TaintSound (dst :: biRegs) (regSet env dst v) := by
  intro r hr
  unfold regSet at hr
  by_cases heq : (r == dst) = true
  · rw [beq_iff_eq.mp heq]; exact List.mem_cons_self
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hr
    exact List.mem_cons_of_mem dst (hSound r hr)

/-- Theorem 26: Single-instruction abstract-taint simulation: whenever `irValidateInst` accepts
    an instruction under a sound taint set, `execInst` cannot escape and preserves `TaintSound`. -/
theorem irValidate_step_preserves_soundness (biRegs biRegs' : List Nat) (env : RegEnv)
    (inst : IrInst)
    (hSound : TaintSound biRegs env)
    (hVal : irValidateInst biRegs inst = some biRegs') :
    ∃ env', execInst env inst = some env' ∧ TaintSound biRegs' env' := by
  cases inst with
  | constI64 dst val =>
    unfold irValidateInst at hVal
    by_cases hIn : (!inSigned64b val) = true
    · simp [hIn] at hVal
    · simp only [hIn, Bool.false_eq_true, ↓reduceIte] at hVal
      by_cases hTag : isTaggedBigIntIntb val = true
      · simp only [hTag, ↓reduceIte, Option.some.injEq] at hVal
        subst hVal
        exact ⟨regSet env dst (.bigInt val.toNat), by simp [execInst, hTag],
          taintSound_set_tainted biRegs env dst (.bigInt val.toNat) hSound⟩
      · simp only [hTag, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hVal
        subst hVal
        exact ⟨regSet env dst (.i64 val), by simp [execInst, hTag],
          taintSound_set_clean biRegs env dst (.i64 val) rfl hSound⟩
  | callBigInt dst slot =>
    simp only [irValidateInst, Option.some.injEq] at hVal
    subst hVal
    exact ⟨_, rfl, taintSound_set_tainted biRegs env dst _ hSound⟩
  | copy dst src =>
    unfold irValidateInst at hVal
    by_cases hMem : src ∈ biRegs
    · simp [hMem] at hVal
      subst hVal
      exact ⟨_, rfl, taintSound_set_tainted biRegs env dst _ hSound⟩
    · simp [hMem] at hVal
      subst hVal
      have hSrcNotBi : (env src).isBigInt = false := by
        cases hBi : (env src).isBigInt with
        | false => rfl
        | true => exact False.elim (hMem (hSound src hBi))
      exact ⟨_, rfl, taintSound_set_clean biRegs env dst (env src) hSrcNotBi hSound⟩
  | unchecked64 op dst lhs rhs =>
    unfold irValidateInst at hVal
    by_cases hL : lhs ∈ biRegs
    · simp [hL] at hVal
    · by_cases hR : rhs ∈ biRegs
      · simp [hL, hR] at hVal
      · simp [hL, hR] at hVal
        subst hVal
        have hLhsNot : (env lhs).isBigInt = false := by
          cases hBi : (env lhs).isBigInt with
          | false => rfl
          | true => exact False.elim (hL (hSound lhs hBi))
        have hRhsNot : (env rhs).isBigInt = false := by
          cases hBi : (env rhs).isBigInt with
          | false => rfl
          | true => exact False.elim (hR (hSound rhs hBi))
        exact ⟨regSet env dst (.i64 0), by simp [execInst, hLhsNot, hRhsNot],
          taintSound_set_clean biRegs env dst (.i64 0) rfl hSound⟩
  | safeConst dst val =>
    unfold irValidateInst at hVal
    by_cases hOk : (inSigned64b val && !isTaggedBigIntIntb val) = true
    · simp only [hOk, ↓reduceIte, Option.some.injEq] at hVal
      subst hVal
      exact ⟨_, rfl, taintSound_set_clean biRegs env dst (.i64 val) rfl hSound⟩
    · simp [hOk] at hVal

/-- Theorem 27: Zero BigInt Escape Theorem: every `@cryptosafe` Low-ZIR function accepted by
    `irValidateCryptoSafe` executes with ZERO BigInt escapes into any unchecked 64-bit
    arithmetic, bitwise, or compare instruction. -/
theorem irValidate_zero_bigint_escape (insts : List IrInst) :
    ∀ (biRegs : List Nat) (env : RegEnv),
      TaintSound biRegs env →
      irValidateCryptoSafe biRegs insts = true →
      execNoEscape env insts = true := by
  induction insts with
  | nil => intro _ _ _ _; rfl
  | cons inst rest ih =>
    intro biRegs env hSound hVal
    unfold irValidateCryptoSafe at hVal
    cases hStep : irValidateInst biRegs inst with
    | none => rw [hStep] at hVal; cases hVal
    | some biRegs' =>
      rw [hStep] at hVal
      rcases irValidate_step_preserves_soundness biRegs biRegs' env inst hSound hStep with
        ⟨env', hExec, hSound'⟩
      unfold execNoEscape
      rw [hExec]
      exact ih biRegs' env' hSound' hVal

/-- Theorem 28: Negative-control completeness: `irValidateCryptoSafe` rejects BOTH a tagged
    BigInt handle constant and a BigInt-producing runtime call feeding any `UncheckedOp64`
    (directly or through a `copy`). -/
theorem irValidate_rejects_handle_and_call_escape (op : UncheckedOp64) (slot : Nat)
    (hSlot : slot < BI_SLOT_LIMIT) :
    irValidateCryptoSafe []
      [ .constI64 1 (mkBigIntHandle slot : Int),
        .unchecked64 op 2 1 0 ] = false ∧
    irValidateCryptoSafe []
      [ .callBigInt 1 slot,
        .copy 2 1,
        .unchecked64 op 3 0 2 ] = false := by
  constructor
  · have hWord : isBigIntHandleWord (mkBigIntHandle slot) :=
      (mkBigIntHandle_bijection.1 slot hSlot).1
    have hTag : isTaggedBigIntIntb (mkBigIntHandle slot : Int) = true :=
      (isTaggedBigIntIntb_iff (mkBigIntHandle slot)).mpr hWord
    have hMaxLt : (BI_TAG_MAX : Int) ≤ I64_MAX := by decide
    have hMinLe : I64_MIN ≤ (BI_TAG_BASE : Int) := by decide
    have hIn : inSigned64b (mkBigIntHandle slot : Int) = true := by
      rw [inSigned64b_iff]
      unfold isBigIntHandleWord at hWord
      unfold inSigned64
      omega
    simp [irValidateCryptoSafe, irValidateInst, hIn, hTag]
  · simp [irValidateCryptoSafe, irValidateInst]

/-- Theorem 29: End-to-end S44 `@cryptosafe` soundness theorem combining all three defense layers. -/
theorem end_to_end_s44_cryptosafe_soundness
    (consts : List ModuleConst) (params : List Nat) (body : Expr) (irInsts : List IrInst)
    (initEnv : RegEnv)
    (hCleanInit : ∀ r, (initEnv r).isBigInt = false)
    (hAstOk : checkCryptoSafeExpr (collectBigInt2Pass consts) params body = true)
    (hIrOk : irValidateCryptoSafe [] irInsts = true) :
    exprSafe (collectBigInt2Pass consts) params body ∧
    execNoEscape initEnv irInsts = true := by
  refine ⟨(checkExpr_iff_exprSafe (collectBigInt2Pass consts) body params).mp hAstOk, ?_⟩
  apply irValidate_zero_bigint_escape irInsts [] initEnv _ hIrOk
  intro r hr
  rw [hCleanInit r] at hr
  cases hr

end ZedVerify.Stage1S44CryptosafeBigIntLitSound
