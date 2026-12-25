/-
  Wave 27b — Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Algebraic Semiring Distributivity Factoring (`@approx`-Gated on `f64`)
  & Parallel Prefix Scan Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/SemiringDistribFactorSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering:

    Part 1 — Algebraic Semiring & Monoid Hierarchy + Concrete Exact Carriers
      - `AlgMonoid`, `AlgSemiring`
      - Verified instances: `Nat`, `Int`, `BitVec n` (wrapping `u64`/`i64` rings),
        `Bool` (Boolean semiring `(∨, ∧)`), `MinPlus` (tropical `(min, +)` semiring)
      - `AffineOp α`: first-order linear/affine recurrence monoid `x ↦ a * x + b`
        whose associativity is derived directly from `AlgSemiring.left_distrib`

    Part 2 — Compiler Expression IR, `@approx` Policy Gate, Purity & Distributivity Factoring
      - `NumDomain` (`exactInt`, `exactBitVec64`, `exactBool`, `exactMinPlus`, `ieeeF64 (approx : Bool)`)
      - `NumDomain.allowsDistribFactor` (refuses `ieeeF64 false`; permits exact rings & `@approx`)
      - `ArithExpr`, `ArithExpr.isPure`, `factorStep`, `factorExpr`, `mulCount`
      - Trace-preserving operational semantics `evalTrace` (value + ordered side-effect log)
      - Abstract strict IEEE-754 `IeeeF64Alu` semantics `evalF64` (zero algebraic laws)
      - Main Theorems:
        * `factorStep_exact_sound`, `factorExpr_exact_sound`
        * `factorExpr_strict_f64_id`, `factorExpr_strict_f64_bit_exact`
        * `factorExpr_mulCount_le`, `factorStep_left_mulCount_lt`

    Part 3 — Parallel Prefix Scan Soundness (Blelloch Tree Scan & Chunked Parallel Scan)
      - Sequential specification: `seqExclusiveScan`, `seqInclusiveScan`
      - Blelloch binary-tree up-sweep / down-sweep scan on arbitrary `BinTree α`
      - Chunked / block-parallel tiled scan on arbitrary `List (List α)`
      - Compiler lowering gate `lowerPrefixScan` (refuses parallel scan on strict `f64`)
      - Main Theorems:
        * `blellochExclusiveScan_eq_seq`, `blellochInclusiveScan_eq_seq`
        * `chunkedExclusiveScan_eq_seq`, `chunkedInclusiveScan_eq_seq`
        * `lowerPrefixScan_strict_f64_bit_exact`, `lowerPrefixScan_exact_sound`

    Part 4 — Semiring-to-Parallel-Scan Bridge: Linear Recurrence Parallelization
      - `seqAffineRecurrence` vs `blellochAffineRecurrence` & `chunkedAffineRecurrence`
      - Main Theorems:
        * `blellochAffineRecurrence_eq_seq`
        * `chunkedAffineRecurrence_eq_seq`
        * Concrete instantiations for `BitVec 64` and `Int`

    Part 5 — Exact IEEE-754 binary64 RNE Evaluator & Fail-Closed Negative Controls
      - Concrete kernel-checked exact IEEE-754 binary64 RNE evaluator
      - Negative Control 1: `f64` distributivity fails (`3.0 * (2^52 + 0.5) ≠ 3.0*2^52 + 3.0*0.5`)
      - Negative Control 2: Dropping `isPure` drops an observable side-effect event
      - Negative Control 3: `f64` non-associativity & `Int.sub` break parallel prefix scan
      - Negative Control 4: Non-distributive `(Nat, +, max)` breaks `AffineOp` parallel scan

    Part 6 — Unified Master Theorem & Zero-Trust Verification Audit
      - `w27b_semiring_distrib_factor_and_scan_master_sound`
-/

namespace ZedVerify.SemiringDistribFactorSound

/-! ============================================================================
    Part 1: Algebraic Semiring & Monoid Hierarchy + Concrete Exact Carriers
    ============================================================================ -/

/-- A monoid `(α, e, op)` with associative binary operation and two-sided identity. -/
structure AlgMonoid (α : Type) where
  e : α
  op : α → α → α
  op_assoc : ∀ a b c : α, op (op a b) c = op a (op b c)
  e_op : ∀ a : α, op e a = a
  op_e : ∀ a : α, op a e = a

/-- A semiring `(α, zero, one, add, mul)` (possibly non-commutative in `mul`)
    satisfying additive commutative monoid laws, multiplicative monoid laws,
    zero absorption, and both left and right distributivity. -/
structure AlgSemiring (α : Type) where
  zero : α
  one : α
  add : α → α → α
  mul : α → α → α
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : α, add a b = add b a
  zero_add : ∀ a : α, add zero a = a
  add_zero : ∀ a : α, add a zero = a
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : α, mul one a = a
  mul_one : ∀ a : α, mul a one = a
  zero_mul : ∀ a : α, mul zero a = zero
  mul_zero : ∀ a : α, mul a zero = zero
  left_distrib : ∀ a b c : α, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : α, mul (add a b) c = add (mul a c) (mul b c)

/-- Additive monoid induced by any semiring. -/
def AlgSemiring.addMonoid {α : Type} (S : AlgSemiring α) : AlgMonoid α where
  e := S.zero
  op := S.add
  op_assoc := S.add_assoc
  e_op := S.zero_add
  op_e := S.add_zero

/-- Multiplicative monoid induced by any semiring. -/
def AlgSemiring.mulMonoid {α : Type} (S : AlgSemiring α) : AlgMonoid α where
  e := S.one
  op := S.mul
  op_assoc := S.mul_assoc
  e_op := S.one_mul
  op_e := S.mul_one

/-- Exact natural number semiring (`Nat`). -/
def natSemiring : AlgSemiring Nat where
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  mul_assoc := Nat.mul_assoc
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  zero_mul := Nat.zero_mul
  mul_zero := Nat.mul_zero
  left_distrib := Nat.mul_add
  right_distrib := Nat.add_mul

/-- Exact arbitrary-precision signed integer ring (`Int`). -/
def intSemiring : AlgSemiring Int where
  zero := 0
  one := 1
  add := Int.add
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

/-- Fixed-width modular hardware integer ring (`BitVec n`, e.g., `u64`/`i64` for `n = 64`). -/
def bitVecSemiring (n : Nat) : AlgSemiring (BitVec n) where
  zero := BitVec.ofNat n 0
  one := BitVec.ofNat n 1
  add := fun a b => a + b
  mul := fun a b => a * b
  add_assoc := fun a b c => by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.add_assoc]
  add_comm := fun a b => by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.add_comm]
  zero_add := fun a => by
    apply BitVec.eq_of_toNat_eq
    simp
  add_zero := fun a => by
    apply BitVec.eq_of_toNat_eq
    simp
  mul_assoc := fun a b c => by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul, Nat.mul_assoc]
  one_mul := fun a => by
    apply BitVec.eq_of_toNat_eq
    simp
  mul_one := fun a => by
    apply BitVec.eq_of_toNat_eq
    simp
  zero_mul := fun a => by
    apply BitVec.eq_of_toNat_eq
    simp
  mul_zero := fun a => by
    apply BitVec.eq_of_toNat_eq
    simp
  left_distrib := fun a b c => by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul, BitVec.toNat_add, Nat.mul_add]
  right_distrib := fun a b c => by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul, BitVec.toNat_add, Nat.add_mul]

/-- Boolean semiring `(Bool, false, true, ||, &&)`. -/
def boolSemiring : AlgSemiring Bool where
  zero := false
  one := true
  add := fun a b => a || b
  mul := fun a b => a && b
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_zero := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  zero_mul := by intro a; cases a <;> rfl
  mul_zero := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  right_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl

/-- Tropical (Min-Plus) semiring over `Option Nat` where `none` denotes `+∞`,
    addition is `min`, and multiplication is `+`. -/
def minPlusAdd (a b : Option Nat) : Option Nat :=
  match a, b with
  | none, y => y
  | x, none => x
  | some x, some y => some (Nat.min x y)

def minPlusMul (a b : Option Nat) : Option Nat :=
  match a, b with
  | none, _ => none
  | _, none => none
  | some x, some y => some (x + y)

def minPlusSemiring : AlgSemiring (Option Nat) where
  zero := none
  one := some 0
  add := minPlusAdd
  mul := minPlusMul
  add_assoc := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [minPlusAdd, Nat.min_assoc]
  add_comm := by
    intro a b
    cases a <;> cases b <;> simp [minPlusAdd, Nat.min_comm]
  zero_add := by intro a; cases a <;> rfl
  add_zero := by intro a; cases a <;> rfl
  mul_assoc := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [minPlusMul, Nat.add_assoc]
  one_mul := by intro a; cases a <;> simp [minPlusMul]
  mul_one := by intro a; cases a <;> simp [minPlusMul]
  zero_mul := by intro a; cases a <;> rfl
  mul_zero := by intro a; cases a <;> rfl
  left_distrib := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [minPlusAdd, minPlusMul]
  right_distrib := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [minPlusAdd, minPlusMul]

/-- Affine operator `x ↦ scale * x + bias` over a carrier `α`. -/
structure AffineOp (α : Type) where
  scale : α
  bias : α
deriving DecidableEq, Repr

/-- Apply an affine operator `f(x) = scale * x + bias`. -/
def AffineOp.apply {α : Type} (S : AlgSemiring α) (f : AffineOp α) (x : α) : α :=
  S.add (S.mul f.scale x) f.bias

/-- Forward composition `f ▷ g` meaning apply `f` first, then `g`:
    `(f ▷ g)(x) = g(f(x)) = g.scale * (f.scale * x + f.bias) + g.bias
                = (g.scale * f.scale) * x + (g.scale * f.bias + g.bias)`. -/
def AffineOp.thenOp {α : Type} (S : AlgSemiring α) (f g : AffineOp α) : AffineOp α where
  scale := S.mul g.scale f.scale
  bias := S.add (S.mul g.scale f.bias) g.bias

/-- Identity affine operator `x ↦ 1 * x + 0 = x`. -/
def AffineOp.idOp {α : Type} (S : AlgSemiring α) : AffineOp α where
  scale := S.one
  bias := S.zero

/-- `AffineOp.thenOp` faithfully represents functional composition, using `left_distrib`. -/
theorem AffineOp.apply_thenOp {α : Type} (S : AlgSemiring α)
    (f g : AffineOp α) (x : α) :
    (AffineOp.thenOp S f g).apply S x = g.apply S (f.apply S x) := by
  simp only [AffineOp.apply, AffineOp.thenOp]
  rw [S.left_distrib, S.mul_assoc, S.add_assoc]

/-- `AffineOp.idOp` acts as the identity function. -/
theorem AffineOp.apply_idOp {α : Type} (S : AlgSemiring α) (x : α) :
    (AffineOp.idOp S).apply S x = x := by
  simp only [AffineOp.apply, AffineOp.idOp]
  rw [S.one_mul, S.add_zero]

/-- `AffineOp α` forms a monoid under forward composition `thenOp` for any `AlgSemiring α`.
    Crucially, `op_assoc` depends directly on `S.left_distrib`! -/
def affineOpMonoid {α : Type} (S : AlgSemiring α) : AlgMonoid (AffineOp α) where
  e := AffineOp.idOp S
  op := AffineOp.thenOp S
  op_assoc := by
    intro f g h
    cases f with | mk sf bf =>
    cases g with | mk sg bg =>
    cases h with | mk sh bh =>
    simp only [AffineOp.thenOp]
    congr 1
    · rw [S.mul_assoc]
    · rw [S.left_distrib, S.mul_assoc, S.add_assoc]
  e_op := by
    intro f
    cases f with | mk sf bf =>
    simp only [AffineOp.thenOp, AffineOp.idOp]
    congr 1
    · exact S.mul_one sf
    · rw [S.mul_zero, S.zero_add]
  op_e := by
    intro f
    cases f with | mk sf bf =>
    simp only [AffineOp.thenOp, AffineOp.idOp]
    congr 1
    · exact S.one_mul sf
    · rw [S.one_mul, S.add_zero]

/-! ============================================================================
    Part 2: Compiler Expression IR, `@approx` Gate, Purity & Distributivity Factoring
    ============================================================================ -/

/-- Compiler numeric domain classification for algebraic optimization gating. -/
inductive NumDomain where
  | exactInt
  | exactBitVec64
  | exactBool
  | exactMinPlus
  | ieeeF64 (approx : Bool)
deriving DecidableEq, Repr

/-- Policy gate: distributivity factoring (`a*b + a*c -> a*(b+c)`) is permitted on exact
    semirings/rings and on `f64` ONLY when `@approx` is explicitly enabled (`approx = true`).
    Strict IEEE-754 `f64` (`approx = false`) ALWAYS refuses factoring. -/
def NumDomain.allowsDistribFactor : NumDomain → Bool
  | .exactInt => true
  | .exactBitVec64 => true
  | .exactBool => true
  | .exactMinPlus => true
  | .ieeeF64 approx => approx

/-- Typed arithmetic expression AST with pure operations and observable effectful nodes. -/
inductive ArithExpr where
  | var (id : Nat)
  | zero
  | one
  | add (lhs rhs : ArithExpr)
  | mul (lhs rhs : ArithExpr)
  | effectful (tag : Nat) (arg : ArithExpr)
deriving DecidableEq, Repr

/-- Purity check: true iff the expression contains no `effectful` subexpressions. -/
def ArithExpr.isPure : ArithExpr → Bool
  | .var _ => true
  | .zero => true
  | .one => true
  | .add l r => l.isPure && r.isPure
  | .mul l r => l.isPure && r.isPure
  | .effectful _ _ => false

/-- Number of multiplication nodes in an expression (cost metric). -/
def ArithExpr.mulCount : ArithExpr → Nat
  | .var _ => 0
  | .zero => 0
  | .one => 0
  | .add l r => l.mulCount + r.mulCount
  | .mul l r => 1 + l.mulCount + r.mulCount
  | .effectful _ a => a.mulCount

/-- Single-node distributivity factoring step, gated by `dom.allowsDistribFactor` and
    common-factor purity (`a.isPure`):
      - Left factoring:  `a * b + a * c  ==>  a * (b + c)`
      - Right factoring: `b * a + c * a  ==>  (b + c) * a`
    Valid on ANY semiring (does NOT require commutativity of multiplication). -/
def factorStep (dom : NumDomain) (e : ArithExpr) : ArithExpr :=
  if dom.allowsDistribFactor then
    match e with
    | .add (.mul a b) (.mul a' c) =>
      if a == a' && a.isPure then
        .mul a (.add b c)
      else if b == c && b.isPure then
        .mul (.add a a') b
      else
        e
    | _ => e
  else
    e

/-- Bottom-up recursive distributivity factoring pass across an expression tree. -/
def factorExpr (dom : NumDomain) : ArithExpr → ArithExpr
  | .var id => .var id
  | .zero => .zero
  | .one => .one
  | .add l r => factorStep dom (.add (factorExpr dom l) (factorExpr dom r))
  | .mul l r => .mul (factorExpr dom l) (factorExpr dom r)
  | .effectful tag arg => .effectful tag (factorExpr dom arg)

/-- Trace-recording operational semantics over any `AlgSemiring α`:
    returns `(value, trace)` where `trace : List (Nat × α)` records every `effectful`
    evaluation `(tag, argVal)` in strict left-to-right order. -/
def evalTrace {α : Type} (S : AlgSemiring α)
    (env : Nat → α) (eff : Nat → α → α) : ArithExpr → α × List (Nat × α)
  | .var id => (env id, [])
  | .zero => (S.zero, [])
  | .one => (S.one, [])
  | .add l r =>
    let (vl, tl) := evalTrace S env eff l
    let (vr, tr) := evalTrace S env eff r
    (S.add vl vr, tl ++ tr)
  | .mul l r =>
    let (vl, tl) := evalTrace S env eff l
    let (vr, tr) := evalTrace S env eff r
    (S.mul vl vr, tl ++ tr)
  | .effectful tag arg =>
    let (va, ta) := evalTrace S env eff arg
    (eff tag va, ta ++ [(tag, va)])

/-- Pure expressions emit an empty observable side-effect trace. -/
theorem isPure_trace_empty {α : Type} (S : AlgSemiring α)
    (env : Nat → α) (eff : Nat → α → α) (e : ArithExpr)
    (hp : e.isPure = true) :
    (evalTrace S env eff e).2 = [] := by
  induction e with
  | var _ => rfl
  | zero => rfl
  | one => rfl
  | add l r ihl ihr =>
    simp only [ArithExpr.isPure, Bool.and_eq_true] at hp
    simp only [evalTrace]
    rw [ihl hp.1, ihr hp.2]
    rfl
  | mul l r ihl ihr =>
    simp only [ArithExpr.isPure, Bool.and_eq_true] at hp
    simp only [evalTrace]
    rw [ihl hp.1, ihr hp.2]
    rfl
  | effectful _ _ _ =>
    simp [ArithExpr.isPure] at hp

/-- Single-step distributivity factoring is sound (preserves both value and exact side-effect
    trace) over ANY `AlgSemiring α`. -/
theorem factorStep_exact_sound {α : Type} (S : AlgSemiring α)
    (dom : NumDomain) (env : Nat → α) (eff : Nat → α → α) (e : ArithExpr) :
    evalTrace S env eff (factorStep dom e) = evalTrace S env eff e := by
  unfold factorStep
  split
  · cases e with
    | add lhs rhs =>
      cases lhs with
      | mul a b =>
        cases rhs with
        | mul a' c =>
          by_cases hLeft : (a == a' && a.isPure) = true
          · simp only [hLeft, ↓reduceIte]
            have hEq : a = a' := by
              simp only [Bool.and_eq_true, beq_iff_eq] at hLeft
              exact hLeft.1
            have hPure : a.isPure = true := by
              simp only [Bool.and_eq_true] at hLeft
              exact hLeft.2
            subst hEq
            have hTrA : (evalTrace S env eff a).2 = [] := isPure_trace_empty S env eff a hPure
            simp only [evalTrace]
            rw [hTrA, List.nil_append, List.nil_append, List.nil_append, S.left_distrib]
          · simp only [hLeft, Bool.false_eq_true, ↓reduceIte]
            by_cases hRight : (b == c && b.isPure) = true
            · simp only [hRight, ↓reduceIte]
              have hEq : b = c := by
                simp only [Bool.and_eq_true, beq_iff_eq] at hRight
                exact hRight.1
              have hPure : b.isPure = true := by
                simp only [Bool.and_eq_true] at hRight
                exact hRight.2
              subst hEq
              have hTrB : (evalTrace S env eff b).2 = [] := isPure_trace_empty S env eff b hPure
              simp only [evalTrace]
              rw [hTrB, List.append_nil, List.append_nil, List.append_nil, S.right_distrib]
            · simp only [hRight, Bool.false_eq_true, ↓reduceIte]
        | var _ | zero | one | add _ _ | effectful _ _ => rfl
      | var _ | zero | one | add _ _ | effectful _ _ => rfl
    | var _ | zero | one | mul _ _ | effectful _ _ => rfl
  · rfl

/-- MAIN THEOREM 1 (Exact Semiring Factoring Soundness):
    Recursive bottom-up distributivity factoring preserves both value and exact ordered
    side-effect trace for EVERY `AlgSemiring α` (`Nat`, `Int`, `BitVec n`, `Bool`, `MinPlus`). -/
theorem factorExpr_exact_sound {α : Type} (S : AlgSemiring α)
    (dom : NumDomain) (env : Nat → α) (eff : Nat → α → α) (e : ArithExpr) :
    evalTrace S env eff (factorExpr dom e) = evalTrace S env eff e := by
  induction e with
  | var _ => rfl
  | zero => rfl
  | one => rfl
  | add l r ihl ihr =>
    simp only [factorExpr]
    rw [factorStep_exact_sound]
    simp only [evalTrace, ihl, ihr]
  | mul l r ihl ihr =>
    simp only [factorExpr, evalTrace, ihl, ihr]
  | effectful tag arg ih =>
    simp only [factorExpr, evalTrace, ih]

/-- Concrete soundness corollaries for `BitVec 64` (wrapping machine integers), `Int`, `Bool`,
    and `MinPlus`. -/
theorem factorExpr_bitvec64_sound (env : Nat → BitVec 64) (eff : Nat → BitVec 64 → BitVec 64)
    (e : ArithExpr) :
    evalTrace (bitVecSemiring 64) env eff (factorExpr .exactBitVec64 e) =
      evalTrace (bitVecSemiring 64) env eff e :=
  factorExpr_exact_sound (bitVecSemiring 64) .exactBitVec64 env eff e

theorem factorExpr_int_sound (env : Nat → Int) (eff : Nat → Int → Int) (e : ArithExpr) :
    evalTrace intSemiring env eff (factorExpr .exactInt e) =
      evalTrace intSemiring env eff e :=
  factorExpr_exact_sound intSemiring .exactInt env eff e

theorem factorExpr_bool_sound (env : Nat → Bool) (eff : Nat → Bool → Bool) (e : ArithExpr) :
    evalTrace boolSemiring env eff (factorExpr .exactBool e) =
      evalTrace boolSemiring env eff e :=
  factorExpr_exact_sound boolSemiring .exactBool env eff e

theorem factorExpr_minPlus_sound (env : Nat → Option Nat)
    (eff : Nat → Option Nat → Option Nat) (e : ArithExpr) :
    evalTrace minPlusSemiring env eff (factorExpr .exactMinPlus e) =
      evalTrace minPlusSemiring env eff e :=
  factorExpr_exact_sound minPlusSemiring .exactMinPlus env eff e

/-- Cost-model soundness: single-step factoring never increases multiplication count. -/
theorem factorStep_mulCount_le (dom : NumDomain) (e : ArithExpr) :
    (factorStep dom e).mulCount ≤ e.mulCount := by
  unfold factorStep
  split
  · cases e with
    | add lhs rhs =>
      cases lhs with
      | mul a b =>
        cases rhs with
        | mul a' c =>
          by_cases hLeft : (a == a' && a.isPure) = true
          · simp only [hLeft, ↓reduceIte, ArithExpr.mulCount]
            have hEq : a = a' := by
              simp only [Bool.and_eq_true, beq_iff_eq] at hLeft
              exact hLeft.1
            subst hEq
            omega
          · simp only [hLeft, Bool.false_eq_true, ↓reduceIte]
            by_cases hRight : (b == c && b.isPure) = true
            · simp only [hRight, ↓reduceIte, ArithExpr.mulCount]
              have hEq : b = c := by
                simp only [Bool.and_eq_true, beq_iff_eq] at hRight
                exact hRight.1
              subst hEq
              omega
            · simp only [hRight, Bool.false_eq_true, ↓reduceIte]
              exact Nat.le_refl _
        | var _ | zero | one | add _ _ | effectful _ _ => exact Nat.le_refl _
      | var _ | zero | one | add _ _ | effectful _ _ => exact Nat.le_refl _
    | var _ | zero | one | mul _ _ | effectful _ _ => exact Nat.le_refl _
  · exact Nat.le_refl _

/-- Strict multiplication-count reduction when left factoring fires. -/
theorem factorStep_left_mulCount_lt (dom : NumDomain) (a b c : ArithExpr)
    (hAllow : dom.allowsDistribFactor = true) (hPure : a.isPure = true) :
    (factorStep dom (.add (.mul a b) (.mul a c))).mulCount <
      (ArithExpr.add (.mul a b) (.mul a c)).mulCount := by
  simp only [factorStep, hAllow, ↓reduceIte, beq_self_eq_true, hPure, Bool.and_self,
    ArithExpr.mulCount]
  omega

/-- Full bottom-up factoring pass never increases multiplication count. -/
theorem factorExpr_mulCount_le (dom : NumDomain) (e : ArithExpr) :
    (factorExpr dom e).mulCount ≤ e.mulCount := by
  induction e with
  | var _ => exact Nat.le_refl _
  | zero => exact Nat.le_refl _
  | one => exact Nat.le_refl _
  | add l r ihl ihr =>
    simp only [factorExpr]
    have hStep := factorStep_mulCount_le dom (.add (factorExpr dom l) (factorExpr dom r))
    simp only [ArithExpr.mulCount] at hStep ⊢
    omega
  | mul l r ihl ihr =>
    simp only [factorExpr, ArithExpr.mulCount]
    omega
  | effectful _ _ ih =>
    simp only [factorExpr, ArithExpr.mulCount]
    exact ih

/-- Raw IEEE-754 binary64 bit pattern (`BitVec 64`). -/
abbrev F64Bits := BitVec 64

/-- Abstract strict IEEE-754 `f64` ALU carrying ZERO algebraic laws
    (no associativity, no commutativity, no distributivity). -/
structure IeeeF64Alu where
  fzero : F64Bits
  fone : F64Bits
  fadd : F64Bits → F64Bits → F64Bits
  fmul : F64Bits → F64Bits → F64Bits

/-- Strict IEEE-754 `f64` expression evaluator. -/
def evalF64 (alu : IeeeF64Alu) (env : Nat → F64Bits) (eff : Nat → F64Bits → F64Bits) :
    ArithExpr → F64Bits × List (Nat × F64Bits)
  | .var id => (env id, [])
  | .zero => (alu.fzero, [])
  | .one => (alu.fone, [])
  | .add l r =>
    let (vl, tl) := evalF64 alu env eff l
    let (vr, tr) := evalF64 alu env eff r
    (alu.fadd vl vr, tl ++ tr)
  | .mul l r =>
    let (vl, tl) := evalF64 alu env eff l
    let (vr, tr) := evalF64 alu env eff r
    (alu.fmul vl vr, tl ++ tr)
  | .effectful tag arg =>
    let (va, ta) := evalF64 alu env eff arg
    (eff tag va, ta ++ [(tag, va)])

/-- Strict IEEE-754 `f64` (`@approx = false`) refuses factoring syntactically. -/
theorem factorExpr_strict_f64_id (e : ArithExpr) :
    factorExpr (.ieeeF64 false) e = e := by
  induction e with
  | var _ => rfl
  | zero => rfl
  | one => rfl
  | add l r ihl ihr =>
    simp only [factorExpr, ihl, ihr, factorStep, NumDomain.allowsDistribFactor,
      Bool.false_eq_true, ↓reduceIte]
  | mul l r ihl ihr =>
    simp only [factorExpr, ihl, ihr]
  | effectful _ _ ih =>
    simp only [factorExpr, ih]

/-- MAIN THEOREM 2 (Strict IEEE-754 `f64` Bit-Exact Refusal Soundness):
    Without `@approx`, `factorExpr (.ieeeF64 false)` is bit-for-bit identical under EVERY
    `IeeeF64Alu` (including NaNs, signed zeros, subnormals, and arbitrary rounding). -/
theorem factorExpr_strict_f64_bit_exact (alu : IeeeF64Alu)
    (env : Nat → F64Bits) (eff : Nat → F64Bits → F64Bits) (e : ArithExpr) :
    evalF64 alu env eff (factorExpr (.ieeeF64 false) e) = evalF64 alu env eff e := by
  rw [factorExpr_strict_f64_id]

/-! ============================================================================
    Part 3: Parallel Prefix Scan Soundness (Blelloch Tree Scan & Chunked Scan)
    ============================================================================ -/

/-- Sequential exclusive scan with running prefix accumulator `acc`, returning
    `(exclusivePrefixes, totalReduction)`. -/
def seqExclusiveScanAux {α : Type} (op : α → α → α) (acc : α) : List α → List α × α
  | [] => ([], acc)
  | x :: xs =>
    let (rest, tot) := seqExclusiveScanAux op (op acc x) xs
    (acc :: rest, tot)

/-- Sequential exclusive prefix scan starting from identity `M.e`. -/
def seqExclusiveScan {α : Type} (M : AlgMonoid α) (xs : List α) : List α × α :=
  seqExclusiveScanAux M.op M.e xs

/-- Sequential inclusive scan with running prefix accumulator `acc`. -/
def seqInclusiveScanAux {α : Type} (op : α → α → α) (acc : α) : List α → List α
  | [] => []
  | x :: xs =>
    let acc' := op acc x
    acc' :: seqInclusiveScanAux op acc' xs

/-- Sequential inclusive prefix scan starting from identity `M.e`. -/
def seqInclusiveScan {α : Type} (M : AlgMonoid α) (xs : List α) : List α :=
  seqInclusiveScanAux M.op M.e xs

/-- Helper: `seqExclusiveScanAux` distributes over list append `xs ++ ys`. -/
theorem seqExclusiveScanAux_append {α : Type} (op : α → α → α) (acc : α) (xs ys : List α) :
    seqExclusiveScanAux op acc (xs ++ ys) =
      let (px, tx) := seqExclusiveScanAux op acc xs
      let (py, ty) := seqExclusiveScanAux op tx ys
      (px ++ py, ty) := by
  induction xs generalizing acc with
  | nil =>
    simp [seqExclusiveScanAux]
  | cons x xs ih =>
    simp only [List.cons_append, seqExclusiveScanAux, ih]

/-- Helper: `seqExclusiveScanAux` second component equals `List.foldl op acc xs`. -/
theorem seqExclusiveScanAux_snd_eq_foldl {α : Type} (op : α → α → α) (acc : α) (xs : List α) :
    (seqExclusiveScanAux op acc xs).2 = xs.foldl op acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [seqExclusiveScanAux, List.foldl, ih]

/-- Helper: shifting the accumulator by `acc` on the left in `List.foldl` for an `AlgMonoid`. -/
theorem foldl_monoid_shift {α : Type} (M : AlgMonoid α) (acc : α) (xs : List α) :
    xs.foldl M.op acc = M.op acc (xs.foldl M.op M.e) := by
  induction xs generalizing acc with
  | nil =>
    simp [List.foldl, M.op_e]
  | cons x xs ih =>
    simp only [List.foldl]
    rw [ih (M.op acc x), ih (M.op M.e x), M.e_op, M.op_assoc]

/-- Helper: shifting the accumulator in `seqExclusiveScanAux` maps `M.op acc` over prefixes. -/
theorem seqExclusiveScanAux_shift {α : Type} (M : AlgMonoid α) (acc : α) (xs : List α) :
    seqExclusiveScanAux M.op acc xs =
      let (ps, tot) := seqExclusiveScan M xs
      (ps.map (M.op acc), M.op acc tot) := by
  induction xs generalizing acc with
  | nil =>
    simp [seqExclusiveScan, seqExclusiveScanAux, M.op_e]
  | cons x xs ih =>
    simp only [seqExclusiveScan, seqExclusiveScanAux]
    rw [ih (M.op acc x), ih (M.op M.e x), M.e_op]
    simp only [seqExclusiveScan, List.map_cons, List.map_map, M.op_e, M.op_assoc]
    congr 1
    congr 1
    apply List.map_congr_left
    intro y _
    exact M.op_assoc acc x y

/-- Helper: `seqInclusiveScanAux` distributes over list append `xs ++ ys`. -/
theorem seqInclusiveScanAux_append {α : Type} (op : α → α → α) (acc : α) (xs ys : List α) :
    seqInclusiveScanAux op acc (xs ++ ys) =
      seqInclusiveScanAux op acc xs ++ seqInclusiveScanAux op (xs.foldl op acc) ys := by
  induction xs generalizing acc with
  | nil =>
    simp [seqInclusiveScanAux, List.foldl]
  | cons x xs ih =>
    simp only [List.cons_append, seqInclusiveScanAux, List.foldl, ih]

/-- Helper: shifting the accumulator in `seqInclusiveScanAux` maps `M.op acc` over outputs. -/
theorem seqInclusiveScanAux_shift {α : Type} (M : AlgMonoid α) (acc : α) (xs : List α) :
    seqInclusiveScanAux M.op acc xs = (seqInclusiveScan M xs).map (M.op acc) := by
  induction xs generalizing acc with
  | nil =>
    simp [seqInclusiveScan, seqInclusiveScanAux]
  | cons x xs ih =>
    simp only [seqInclusiveScan, seqInclusiveScanAux]
    rw [ih (M.op acc x), ih (M.op M.e x), M.e_op]
    simp only [seqInclusiveScan, List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro y _
    exact M.op_assoc acc x y

/-- Arbitrary binary partition tree modeling parallel work decomposition (Blelloch tree). -/
inductive BinTree (α : Type) where
  | leaf (val : α)
  | node (left right : BinTree α)
deriving DecidableEq, Repr

/-- Flatten a binary partition tree left-to-right into a list. -/
def BinTree.toList {α : Type} : BinTree α → List α
  | .leaf x => [x]
  | .node l r => l.toList ++ r.toList

/-- Intermediate tree produced by Blelloch up-sweep, storing each subtree's reduction. -/
inductive SumTree (α : Type) where
  | leaf (val : α)
  | node (total : α) (left right : SumTree α)
deriving DecidableEq, Repr

/-- Total reduction stored at the root of a `SumTree`. -/
def SumTree.total {α : Type} : SumTree α → α
  | .leaf x => x
  | .node t _ _ => t

/-- Blelloch up-sweep pass (parallel bottom-up reduction on `BinTree α`). -/
def upSweep {α : Type} (op : α → α → α) : BinTree α → SumTree α
  | .leaf x => .leaf x
  | .node l r =>
    let sl := upSweep op l
    let sr := upSweep op r
    .node (op sl.total sr.total) sl sr

/-- Blelloch down-sweep pass for exclusive prefix scan (parallel top-down propagation). -/
def downSweepExcl {α : Type} (op : α → α → α) (prefixAcc : α) : SumTree α → List α
  | .leaf _ => [prefixAcc]
  | .node _ l r =>
    downSweepExcl op prefixAcc l ++ downSweepExcl op (op prefixAcc l.total) r

/-- Blelloch down-sweep pass for inclusive prefix scan (parallel top-down propagation). -/
def downSweepIncl {α : Type} (op : α → α → α) (prefixAcc : α) : SumTree α → List α
  | .leaf x => [op prefixAcc x]
  | .node _ l r =>
    downSweepIncl op prefixAcc l ++ downSweepIncl op (op prefixAcc l.total) r

/-- Full Blelloch parallel exclusive prefix scan on an arbitrary binary tree. -/
def blellochExclusiveScan {α : Type} (M : AlgMonoid α) (t : BinTree α) : List α × α :=
  let st := upSweep M.op t
  (downSweepExcl M.op M.e st, st.total)

/-- Full Blelloch parallel inclusive prefix scan on an arbitrary binary tree. -/
def blellochInclusiveScan {α : Type} (M : AlgMonoid α) (t : BinTree α) : List α :=
  let st := upSweep M.op t
  downSweepIncl M.op M.e st

/-- Up-sweep total equals the exact sequential left-to-right reduction `foldl`. -/
theorem upSweep_total_eq_foldl {α : Type} (M : AlgMonoid α) (t : BinTree α) :
    (upSweep M.op t).total = t.toList.foldl M.op M.e := by
  induction t with
  | leaf x =>
    simp [upSweep, SumTree.total, BinTree.toList, List.foldl, M.e_op]
  | node l r ihl ihr =>
    change M.op (upSweep M.op l).total (upSweep M.op r).total =
      (l.toList ++ r.toList).foldl M.op M.e
    rw [List.foldl_append, ihl, ihr]
    rw [foldl_monoid_shift M (l.toList.foldl M.op M.e) r.toList]

/-- Down-sweep exclusive scan matches `seqExclusiveScanAux` for any accumulator `acc`. -/
theorem downSweepExcl_eq_seq {α : Type} (M : AlgMonoid α) (t : BinTree α) (acc : α) :
    downSweepExcl M.op acc (upSweep M.op t) = (seqExclusiveScanAux M.op acc t.toList).1 := by
  induction t generalizing acc with
  | leaf x =>
    simp [upSweep, downSweepExcl, BinTree.toList, seqExclusiveScanAux]
  | node l r ihl ihr =>
    simp only [upSweep, downSweepExcl, BinTree.toList, seqExclusiveScanAux_append]
    rw [ihl acc, ihr (M.op acc (upSweep M.op l).total)]
    rw [seqExclusiveScanAux_snd_eq_foldl, upSweep_total_eq_foldl]
    rw [foldl_monoid_shift M acc l.toList]

/-- MAIN THEOREM 3a (Blelloch Parallel Exclusive Prefix Scan Soundness):
    For any `AlgMonoid α` and ANY binary partition tree `t : BinTree α`, Blelloch parallel
    exclusive scan is identical to sequential left-to-right exclusive scan. -/
theorem blellochExclusiveScan_eq_seq {α : Type} (M : AlgMonoid α) (t : BinTree α) :
    blellochExclusiveScan M t = seqExclusiveScan M t.toList := by
  unfold blellochExclusiveScan seqExclusiveScan
  apply Prod.ext
  · exact downSweepExcl_eq_seq M t M.e
  · dsimp only
    rw [seqExclusiveScanAux_snd_eq_foldl, upSweep_total_eq_foldl]

/-- Down-sweep inclusive scan matches `seqInclusiveScanAux` for any accumulator `acc`. -/
theorem downSweepIncl_eq_seq {α : Type} (M : AlgMonoid α) (t : BinTree α) (acc : α) :
    downSweepIncl M.op acc (upSweep M.op t) = seqInclusiveScanAux M.op acc t.toList := by
  induction t generalizing acc with
  | leaf x =>
    simp [upSweep, downSweepIncl, BinTree.toList, seqInclusiveScanAux]
  | node l r ihl ihr =>
    simp only [upSweep, downSweepIncl, BinTree.toList, seqInclusiveScanAux_append]
    rw [ihl acc, ihr (M.op acc (upSweep M.op l).total)]
    rw [upSweep_total_eq_foldl, foldl_monoid_shift M acc l.toList]

/-- MAIN THEOREM 3b (Blelloch Parallel Inclusive Prefix Scan Soundness):
    For any `AlgMonoid α` and ANY binary partition tree `t : BinTree α`, Blelloch parallel
    inclusive scan is identical to sequential left-to-right inclusive scan. -/
theorem blellochInclusiveScan_eq_seq {α : Type} (M : AlgMonoid α) (t : BinTree α) :
    blellochInclusiveScan M t = seqInclusiveScan M t.toList := by
  unfold blellochInclusiveScan seqInclusiveScan
  exact downSweepIncl_eq_seq M t M.e

/-- Chunked / block-parallel exclusive scan (tiled multi-core / SIMD decomposition):
    1. Locally scan each chunk in parallel to get `(localPrefixes, chunkTotal)`.
    2. Scan the list of chunk totals to get per-chunk base offsets `chunkBases` and `grandTotal`.
    3. Broadcast each chunk's base offset across its local prefixes in parallel. -/
def chunkedExclusiveScan {α : Type} (M : AlgMonoid α) (chunks : List (List α)) : List α × α :=
  let localScans := chunks.map (seqExclusiveScan M)
  let totals := localScans.map Prod.snd
  let (bases, grandTotal) := seqExclusiveScan M totals
  let adjusted := (bases.zip localScans).map (fun (base, (ps, _)) => ps.map (M.op base))
  (adjusted.flatten, grandTotal)

/-- Chunked / block-parallel inclusive scan. -/
def chunkedInclusiveScan {α : Type} (M : AlgMonoid α) (chunks : List (List α)) : List α :=
  let localScans := chunks.map (fun c => (seqInclusiveScan M c, c.foldl M.op M.e))
  let totals := localScans.map Prod.snd
  let (bases, _) := seqExclusiveScan M totals
  let adjusted := (bases.zip localScans).map (fun (base, (ps, _)) => ps.map (M.op base))
  adjusted.flatten

/-- Helper for chunked exclusive scan with an arbitrary starting prefix `acc`. -/
theorem chunkedExclusiveScan_aux {α : Type} (M : AlgMonoid α)
    (chunks : List (List α)) (acc : α) :
    let localScans := chunks.map (seqExclusiveScan M)
    let totals := localScans.map Prod.snd
    let (bases, grandTotal) := seqExclusiveScanAux M.op acc totals
    let adjusted := (bases.zip localScans).map (fun (base, (ps, _)) => ps.map (M.op base))
    (adjusted.flatten, grandTotal) = seqExclusiveScanAux M.op acc chunks.flatten := by
  induction chunks generalizing acc with
  | nil =>
    simp [seqExclusiveScanAux]
  | cons c cs ih =>
    simp only [List.map_cons, seqExclusiveScanAux, List.zip_cons_cons, List.flatten_cons]
    rw [seqExclusiveScanAux_append, seqExclusiveScanAux_shift M acc c]
    have hIh := ih (M.op acc (seqExclusiveScan M c).2)
    have hFst := congrArg Prod.fst hIh
    have hSnd := congrArg Prod.snd hIh
    simp only [Prod.mk.injEq] at ⊢
    exact ⟨by simpa [List.flatten_cons] using hFst, by simpa using hSnd⟩

/-- MAIN THEOREM 3c (Chunked / Tiled Block-Parallel Exclusive Scan Soundness):
    For any `AlgMonoid α` and any chunk partition `chunks : List (List α)`, block-parallel
    exclusive scan equals sequential exclusive scan of `chunks.flatten`. -/
theorem chunkedExclusiveScan_eq_seq {α : Type} (M : AlgMonoid α) (chunks : List (List α)) :
    chunkedExclusiveScan M chunks = seqExclusiveScan M chunks.flatten := by
  unfold chunkedExclusiveScan seqExclusiveScan
  exact chunkedExclusiveScan_aux M chunks M.e

/-- Helper for chunked inclusive scan with an arbitrary starting prefix `acc`. -/
theorem chunkedInclusiveScan_aux {α : Type} (M : AlgMonoid α)
    (chunks : List (List α)) (acc : α) :
    let localScans := chunks.map (fun c => (seqInclusiveScan M c, c.foldl M.op M.e))
    let totals := localScans.map Prod.snd
    let (bases, _) := seqExclusiveScanAux M.op acc totals
    let adjusted := (bases.zip localScans).map (fun (base, (ps, _)) => ps.map (M.op base))
    adjusted.flatten = seqInclusiveScanAux M.op acc chunks.flatten := by
  induction chunks generalizing acc with
  | nil =>
    simp [seqExclusiveScanAux, seqInclusiveScanAux]
  | cons c cs ih =>
    simp only [List.map_cons, seqExclusiveScanAux, List.zip_cons_cons, List.flatten_cons]
    rw [seqInclusiveScanAux_append, seqInclusiveScanAux_shift M acc c]
    rw [foldl_monoid_shift M acc c]
    have hIh := ih (M.op acc (c.foldl M.op M.e))
    simpa [List.flatten_cons] using hIh

/-- MAIN THEOREM 3d (Chunked / Tiled Block-Parallel Inclusive Scan Soundness):
    For any `AlgMonoid α` and any chunk partition `chunks : List (List α)`, block-parallel
    inclusive scan equals sequential inclusive scan of `chunks.flatten`. -/
theorem chunkedInclusiveScan_eq_seq {α : Type} (M : AlgMonoid α) (chunks : List (List α)) :
    chunkedInclusiveScan M chunks = seqInclusiveScan M chunks.flatten := by
  unfold chunkedInclusiveScan seqInclusiveScan
  exact chunkedInclusiveScan_aux M chunks M.e

/-- Compiler lowering gate for prefix scans:
    - When `dom.allowsDistribFactor = true` (exact rings/semirings or `@approx f64`),
      the compiler may lower to parallel Blelloch tree scan.
    - When `dom = .ieeeF64 false` (strict IEEE-754 `f64`), the compiler MUST refuse
      parallel reassociation and emit exact left-to-right sequential scan. -/
def lowerPrefixScan {α : Type} (dom : NumDomain) (e : α) (op : α → α → α)
    (t : BinTree α) : List α :=
  if dom.allowsDistribFactor then
    downSweepIncl op e (upSweep op t)
  else
    seqInclusiveScanAux op e t.toList

/-- Strict IEEE-754 `f64` prefix scan lowering preserves exact left-to-right order bit-for-bit. -/
theorem lowerPrefixScan_strict_f64_bit_exact (alu : IeeeF64Alu) (t : BinTree F64Bits) :
    lowerPrefixScan (.ieeeF64 false) alu.fzero alu.fadd t =
      seqInclusiveScanAux alu.fadd alu.fzero t.toList := by
  rfl

/-- Exact monoid prefix scan lowering is sound for every binary partition tree `t`. -/
theorem lowerPrefixScan_exact_sound {α : Type} (dom : NumDomain) (M : AlgMonoid α)
    (t : BinTree α) :
    lowerPrefixScan dom M.e M.op t = seqInclusiveScan M t.toList := by
  unfold lowerPrefixScan
  split
  · exact blellochInclusiveScan_eq_seq M t
  · rfl

/-! ============================================================================
    Part 4: Semiring-to-Parallel-Scan Bridge — Linear Recurrence Parallelization
    ============================================================================ -/

/-- Sequential evaluation of a first-order linear/affine recurrence `x_{i+1} = a_i * x_i + b_i`
    starting from `x0`, producing `[x_1, x_2, ..., x_n]`. -/
def seqAffineRecurrence {α : Type} (S : AlgSemiring α) (x0 : α) :
    List (AffineOp α) → List α
  | [] => []
  | f :: fs =>
    let x1 := f.apply S x0
    x1 :: seqAffineRecurrence S x1 fs

/-- Parallel Blelloch evaluation of a first-order affine recurrence over any `AlgSemiring α`:
    runs Blelloch parallel inclusive scan on `AffineOp α` and applies each composed operator to `x0`. -/
def blellochAffineRecurrence {α : Type} (S : AlgSemiring α) (x0 : α)
    (t : BinTree (AffineOp α)) : List α :=
  (blellochInclusiveScan (affineOpMonoid S) t).map (fun f => f.apply S x0)

/-- Parallel chunked evaluation of a first-order affine recurrence over any `AlgSemiring α`. -/
def chunkedAffineRecurrence {α : Type} (S : AlgSemiring α) (x0 : α)
    (chunks : List (List (AffineOp α))) : List α :=
  (chunkedInclusiveScan (affineOpMonoid S) chunks).map (fun f => f.apply S x0)

/-- Helper: mapping `fun f => f.apply S x0` over `seqInclusiveScanAux (thenOp S) acc fs`
    yields `seqAffineRecurrence S (acc.apply S x0) fs`. -/
theorem seqInclusiveScanAux_affine_apply {α : Type} (S : AlgSemiring α)
    (x0 : α) (acc : AffineOp α) (fs : List (AffineOp α)) :
    (seqInclusiveScanAux (AffineOp.thenOp S) acc fs).map (fun f => f.apply S x0) =
      seqAffineRecurrence S (acc.apply S x0) fs := by
  induction fs generalizing acc with
  | nil =>
    simp [seqInclusiveScanAux, seqAffineRecurrence]
  | cons f fs ih =>
    simp only [seqInclusiveScanAux, List.map_cons, seqAffineRecurrence]
    rw [ih (AffineOp.thenOp S acc f), AffineOp.apply_thenOp S acc f x0]

/-- MAIN THEOREM 4a (Semiring Linear Recurrence Parallel Blelloch Scan Soundness):
    For any `AlgSemiring α`, any initial state `x0`, and any tree partition `t`,
    Blelloch parallel affine scan produces the EXACT same state trace as sequential
    `x_{i+1} = a_i * x_i + b_i` evaluation. -/
theorem blellochAffineRecurrence_eq_seq {α : Type} (S : AlgSemiring α)
    (x0 : α) (t : BinTree (AffineOp α)) :
    blellochAffineRecurrence S x0 t = seqAffineRecurrence S x0 t.toList := by
  unfold blellochAffineRecurrence
  rw [blellochInclusiveScan_eq_seq (affineOpMonoid S) t]
  unfold seqInclusiveScan affineOpMonoid
  dsimp only
  rw [seqInclusiveScanAux_affine_apply S x0 (AffineOp.idOp S) t.toList]
  rw [AffineOp.apply_idOp S x0]

/-- MAIN THEOREM 4b (Semiring Linear Recurrence Chunked Parallel Scan Soundness):
    Block-parallel tiled affine scan matches sequential recurrence evaluation exactly. -/
theorem chunkedAffineRecurrence_eq_seq {α : Type} (S : AlgSemiring α)
    (x0 : α) (chunks : List (List (AffineOp α))) :
    chunkedAffineRecurrence S x0 chunks = seqAffineRecurrence S x0 chunks.flatten := by
  unfold chunkedAffineRecurrence
  rw [chunkedInclusiveScan_eq_seq (affineOpMonoid S) chunks]
  unfold seqInclusiveScan affineOpMonoid
  dsimp only
  rw [seqInclusiveScanAux_affine_apply S x0 (AffineOp.idOp S) chunks.flatten]
  rw [AffineOp.apply_idOp S x0]

/-- Concrete instantiation for wrapping `BitVec 64` hardware linear recurrences. -/
theorem blellochAffineRecurrence_bitvec64_eq_seq (x0 : BitVec 64)
    (t : BinTree (AffineOp (BitVec 64))) :
    blellochAffineRecurrence (bitVecSemiring 64) x0 t =
      seqAffineRecurrence (bitVecSemiring 64) x0 t.toList :=
  blellochAffineRecurrence_eq_seq (bitVecSemiring 64) x0 t

/-! ============================================================================
    Part 5: Exact IEEE-754 binary64 RNE Evaluator & Fail-Closed Negative Controls
    ============================================================================ -/

/-- Exact IEEE-754 binary64 round-to-nearest-even (RNE) rounding of `num * 2^(-scale)`
    for non-negative `num : Nat` into a canonical normal binary64 bit pattern. -/
def roundPosDyadicRNE (num : Nat) (scale : Nat) : F64Bits :=
  if num = 0 then
    0x0000000000000000#64
  else
    let e := Nat.log2 num
    if e ≤ 52 then
      let sig := num * 2 ^ (52 - e)
      let biasedExp := 1023 + e - scale
      let mant := sig - 2 ^ 52
      BitVec.ofNat 64 (biasedExp * 2 ^ 52 + mant)
    else
      let sh := e - 52
      let half := 2 ^ (sh - 1)
      let q := num / 2 ^ sh
      let r := num % 2 ^ sh
      let qRounded :=
        if r > half then q + 1
        else if r < half then q
        else if q % 2 == 1 then q + 1 else q
      if qRounded == 2 ^ 53 then
        let biasedExp := 1023 + e + 1 - scale
        BitVec.ofNat 64 (biasedExp * 2 ^ 52)
      else
        let biasedExp := 1023 + e - scale
        let mant := qRounded - 2 ^ 52
        BitVec.ofNat 64 (biasedExp * 2 ^ 52 + mant)

/-- Exact signed IEEE-754 binary64 RNE rounding of `num * 2^(-scale)`. -/
def roundIntDyadicRNE (num : Int) (scale : Nat) : F64Bits :=
  if num = 0 then
    0x0000000000000000#64
  else if num > 0 then
    roundPosDyadicRNE num.toNat scale
  else
    BitVec.ofNat 64 (2 ^ 63) ||| roundPosDyadicRNE (-num).toNat scale

/-- Decode a normal finite `F64Bits` into `(signedSig, biasedExp)` representing
    `signedSig * 2^(biasedExp - 1075)`. Returns `(0, 0)` for `±0.0`. -/
def decodeNormalF64 (w : F64Bits) : Int × Nat :=
  let raw := w.toNat
  let sign := raw / 2 ^ 63
  let exp := (raw / 2 ^ 52) % 2048
  let mant := raw % 2 ^ 52
  if exp = 0 then
    (0, 0)
  else
    let sig : Int := Int.ofNat (2 ^ 52 + mant)
    (if sign == 1 then -sig else sig, exp)

/-- Exact IEEE-754 binary64 RNE addition on normal finite numbers and `±0.0`. -/
def ieeeFaddNormal (a b : F64Bits) : F64Bits :=
  let (sa, ea) := decodeNormalF64 a
  let (sb, eb) := decodeNormalF64 b
  if sa = 0 then b
  else if sb = 0 then a
  else
    let minE := min ea eb
    let num := sa * Int.ofNat (2 ^ (ea - minE)) + sb * Int.ofNat (2 ^ (eb - minE))
    if minE ≤ 1075 then
      roundIntDyadicRNE num (1075 - minE)
    else
      roundIntDyadicRNE (num * Int.ofNat (2 ^ (minE - 1075))) 0

/-- Exact IEEE-754 binary64 RNE multiplication on normal finite numbers and `±0.0`. -/
def ieeeFmulNormal (a b : F64Bits) : F64Bits :=
  let (sa, ea) := decodeNormalF64 a
  let (sb, eb) := decodeNormalF64 b
  if sa = 0 ∨ sb = 0 then 0x0000000000000000#64
  else
    let prod := sa * sb
    let eSum := ea + eb
    if eSum ≤ 2150 then
      roundIntDyadicRNE prod (2150 - eSum)
    else
      roundIntDyadicRNE (prod * Int.ofNat (2 ^ (eSum - 2150))) 0

/-- Concrete exact IEEE-754 binary64 RNE ALU instance. -/
def ieeeNormalAlu : IeeeF64Alu where
  fzero := 0x0000000000000000#64
  fone := 0x3FF0000000000000#64
  fadd := ieeeFaddNormal
  fmul := ieeeFmulNormal

/-! --- Negative Control 1: IEEE-754 `f64` Distributivity Failure (`@approx` Gate Necessary) --- -/

/-- Exact binary64 bit patterns for `3.0`, `2^52`, and `0.5`:
    - `f64_3_0   = 0x4008000000000000` (`3.0`)
    - `f64_2p52  = 0x4330000000000000` (`2^52`)
    - `f64_0_5   = 0x3FE0000000000000` (`0.5`)
    Under IEEE-754 RNE:
    - `2^52 + 0.5` rounds to `2^52` (exact tie to even), so `3.0 * (2^52 + 0.5) = 3 * 2^52`.
    - `3.0 * 2^52 = 3 * 2^52` and `3.0 * 0.5 = 1.5`; since ULP at `3 * 2^52` is `2.0`,
      `3 * 2^52 + 1.5` rounds to `3 * 2^52 + 2` (`0x4348000000000001`). -/
def f64_3_0  : F64Bits := 0x4008000000000000#64
def f64_2p52 : F64Bits := 0x4330000000000000#64
def f64_0_5  : F64Bits := 0x3FE0000000000000#64

theorem neg_ctrl_ieee754_distrib_values :
    ieeeFaddNormal (ieeeFmulNormal f64_3_0 f64_2p52) (ieeeFmulNormal f64_3_0 f64_0_5) =
      0x4348000000000001#64 ∧
    ieeeFmulNormal f64_3_0 (ieeeFaddNormal f64_2p52 f64_0_5) =
      0x4348000000000000#64 := by
  decide

theorem neg_ctrl_ieee754_distrib_fails :
    ieeeFaddNormal (ieeeFmulNormal f64_3_0 f64_2p52) (ieeeFmulNormal f64_3_0 f64_0_5) ≠
      ieeeFmulNormal f64_3_0 (ieeeFaddNormal f64_2p52 f64_0_5) := by
  decide

/-- NEGATIVE CONTROL 1 (Necessity of `@approx` Gate on `f64`):
    Applying distributivity factoring on `f64` does NOT preserve IEEE-754 bit-exact semantics. -/
theorem neg_ctrl_unconditional_factor_unsound_on_f64 :
    ¬ (∀ (alu : IeeeF64Alu) (env : Nat → F64Bits) (eff : Nat → F64Bits → F64Bits)
         (e : ArithExpr),
         evalF64 alu env eff (factorExpr (.ieeeF64 true) e) = evalF64 alu env eff e) := by
  intro hAll
  let env : Nat → F64Bits
    | 0 => f64_3_0
    | 1 => f64_2p52
    | _ => f64_0_5
  let e : ArithExpr := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))
  have hEq := congrArg Prod.fst (hAll ieeeNormalAlu env (fun _ x => x) e)
  have hFact : factorExpr (.ieeeF64 true) e = .mul (.var 0) (.add (.var 1) (.var 2)) := by decide
  rw [hFact] at hEq
  simp only [evalF64, ieeeNormalAlu, env, e] at hEq
  exact (Ne.symm neg_ctrl_ieee754_distrib_fails) hEq

/-! --- Negative Control 2: Dropping Purity Side-Condition Breaks Effect Traces --- -/

/-- Unchecked factoring that ignores `a.isPure` (demonstrating why `isPure` is mandatory). -/
def uncheckedFactorStep : ArithExpr → ArithExpr
  | .add (.mul a b) (.mul a' c) =>
    if a == a' then .mul a (.add b c) else .add (.mul a b) (.mul a' c)
  | e => e

/-- NEGATIVE CONTROL 2 (Necessity of Common-Factor Purity `a.isPure`):
    Factoring an impure common factor `effectful 0 (var 0)` collapses two observable
    side-effect events into one, violating trace equivalence even over exact `Int`. -/
theorem neg_ctrl_impure_factor_changes_trace :
    let e : ArithExpr :=
      .add (.mul (.effectful 0 (.var 0)) (.var 1))
           (.mul (.effectful 0 (.var 0)) (.var 2))
    let env : Nat → Int := fun | 0 => 7 | 1 => 3 | _ => 5
    let eff : Nat → Int → Int := fun _ x => x
    evalTrace intSemiring env eff (uncheckedFactorStep e) ≠
      evalTrace intSemiring env eff e := by
  dsimp only
  intro h
  have hTr := congrArg Prod.snd h
  simp [uncheckedFactorStep, evalTrace] at hTr

/-! --- Negative Control 3: IEEE-754 Non-Associativity Breaks Parallel Prefix Scan --- -/

/-- Exact binary64 bit patterns for `2^53`, `-2^53`, and `1.0`:
    - `f64_2p53     = 0x4340000000000000` (`+2^53`)
    - `f64_neg_2p53 = 0xC340000000000000` (`-2^53`)
    - `f64_1_0      = 0x3FF0000000000000` (`1.0`)
    On 4-element tree `node (leaf (-2^53)) (node (node (leaf 2^53) (leaf 1.0)) (leaf 0.0))`:
    - Sequential left-to-right inclusive scan on `[-2^53, 2^53, 1.0, 0.0]` yields
      `[-2^53, 0.0, 1.0, 1.0]` (final element `1.0`).
    - Blelloch parallel tree scan reduces inner left subtree `2^53 + 1.0 = 2^53` (tie to even),
      then propagates `-2^53 + 2^53 = 0.0` to `leaf 0.0`, yielding final element `0.0 ≠ 1.0`! -/
def f64_2p53     : F64Bits := 0x4340000000000000#64
def f64_neg_2p53 : F64Bits := 0xC340000000000000#64
def f64_1_0      : F64Bits := 0x3FF0000000000000#64
def f64_0_0      : F64Bits := 0x0000000000000000#64

/-- NEGATIVE CONTROL 3a (Necessity of Strict-`f64` Refusal for Parallel Prefix Scan):
    Lowering a `f64` prefix scan with `@approx = true` (Blelloch tree) diverges bit-for-bit
    from exact IEEE-754 sequential left-to-right scan. -/
theorem neg_ctrl_ieee754_parallel_scan_diverges :
    let t : BinTree F64Bits :=
      .node (.leaf f64_neg_2p53) (.node (.node (.leaf f64_2p53) (.leaf f64_1_0)) (.leaf f64_0_0))
    lowerPrefixScan (.ieeeF64 true) ieeeNormalAlu.fzero ieeeNormalAlu.fadd t ≠
      lowerPrefixScan (.ieeeF64 false) ieeeNormalAlu.fzero ieeeNormalAlu.fadd t := by
  decide

/-- NEGATIVE CONTROL 3b (Necessity of Associativity for Blelloch Prefix Scan):
    Even on exact `Int`, a non-associative operator (`Int.sub`) breaks Blelloch tree scan
    on `node (node (leaf 10) (leaf 4)) (leaf 1)` (`-7 ≠ -15`). -/
theorem neg_ctrl_nonassoc_op_breaks_blelloch :
    let t : BinTree Int := .node (.node (.leaf 10) (.leaf 4)) (.leaf 1)
    downSweepIncl Int.sub 0 (upSweep Int.sub t) ≠
      seqInclusiveScanAux Int.sub 0 t.toList := by
  decide

/-! --- Negative Control 4: Non-Distributive Structure Breaks Affine Recurrence Scan --- -/

/-- Counterexample algebraic structure `(Nat, add := Nat.add, mul := Nat.max)` where both
    `add` and `mul` are associative with identities, yet `left_distrib` fails. -/
def nonDistribApply (f : AffineOp Nat) (x : Nat) : Nat :=
  Nat.max f.scale x + f.bias

def nonDistribThenOp (f g : AffineOp Nat) : AffineOp Nat where
  scale := Nat.max g.scale f.scale
  bias := Nat.max g.scale f.bias + g.bias

def nonDistribSeqRecurrence (x0 : Nat) : List (AffineOp Nat) → List Nat
  | [] => []
  | f :: fs =>
    let x1 := nonDistribApply f x0
    x1 :: nonDistribSeqRecurrence x1 fs

/-- Witness that `left_distrib` fails for `(Nat, +, max)`: `max 2 (1 + 1) = 2 ≠ 4`. -/
theorem neg_ctrl_max_add_not_left_distrib :
    Nat.max 2 (1 + 1) ≠ Nat.max 2 1 + Nat.max 2 1 := by
  decide

/-- NEGATIVE CONTROL 4 (Necessity of Semiring Distributivity for Parallel Recurrence Scan):
    Without `left_distrib`, `AffineOp` composition is NOT associative and Blelloch tree scan
    disagrees with sequential recurrence evaluation! -/
theorem neg_ctrl_nondistrib_breaks_affine_parallel_scan :
    let f1 : AffineOp Nat := ⟨1, 1⟩
    let f2 : AffineOp Nat := ⟨1, 1⟩
    let f3 : AffineOp Nat := ⟨2, 0⟩
    let t : BinTree (AffineOp Nat) := .node (.leaf f1) (.node (.leaf f2) (.leaf f3))
    (downSweepIncl nonDistribThenOp ⟨0, 0⟩ (upSweep nonDistribThenOp t)).map
      (fun f => nonDistribApply f 0) ≠
      nonDistribSeqRecurrence 0 t.toList := by
  decide

/-! ============================================================================
    Part 6: Unified Master Theorem & Zero-Trust Verification Audit
    ============================================================================ -/

/-- Master Capstone Theorem (`w27b_semiring_distrib_factor_and_scan_master_sound`):
    Unifies all positive soundness theorems and fail-closed boundary counterexamples:
    1. Exact semiring distributivity factoring preserves value, exact side-effect trace,
       and never increases multiplication count over any `AlgSemiring α`.
    2. Strict IEEE-754 `f64` (`@approx = false`) refuses factoring and preserves bit-exact
       semantics under every `IeeeF64Alu`.
    3. Blelloch tree scan and chunked block-parallel scan match sequential prefix scan
       over any `AlgMonoid α`, while strict `f64` refuses parallel reassociation.
    4. Parallel Blelloch and chunked affine-recurrence scans match sequential
       `x_{i+1} = a_i * x_i + b_i` over any `AlgSemiring α`.
    5. All four side conditions (`@approx`/exactness, purity, associativity, distributivity)
       are proved strictly necessary via concrete kernel-checked counterexamples. -/
theorem w27b_semiring_distrib_factor_and_scan_master_sound :
    -- (1) Exact semiring distributivity factoring soundness + mul-count non-increase
    (∀ (α : Type) (S : AlgSemiring α) (dom : NumDomain)
       (env : Nat → α) (eff : Nat → α → α) (e : ArithExpr),
       evalTrace S env eff (factorExpr dom e) = evalTrace S env eff e ∧
       (factorExpr dom e).mulCount ≤ e.mulCount) ∧
    -- (2) Strict IEEE-754 f64 refusal gate (syntactic + bit-exact)
    (∀ (alu : IeeeF64Alu) (env : Nat → F64Bits) (eff : Nat → F64Bits → F64Bits) (e : ArithExpr),
       factorExpr (.ieeeF64 false) e = e ∧
       evalF64 alu env eff (factorExpr (.ieeeF64 false) e) = evalF64 alu env eff e) ∧
    -- (3) Parallel prefix scan soundness (Blelloch tree + chunked + strict f64 gate)
    ((∀ (α : Type) (M : AlgMonoid α) (t : BinTree α),
        blellochExclusiveScan M t = seqExclusiveScan M t.toList ∧
        blellochInclusiveScan M t = seqInclusiveScan M t.toList) ∧
     (∀ (α : Type) (M : AlgMonoid α) (chunks : List (List α)),
        chunkedExclusiveScan M chunks = seqExclusiveScan M chunks.flatten ∧
        chunkedInclusiveScan M chunks = seqInclusiveScan M chunks.flatten) ∧
     (∀ (alu : IeeeF64Alu) (t : BinTree F64Bits),
        lowerPrefixScan (.ieeeF64 false) alu.fzero alu.fadd t =
          seqInclusiveScanAux alu.fadd alu.fzero t.toList)) ∧
    -- (4) Semiring linear-recurrence parallelization bridge
    (∀ (α : Type) (S : AlgSemiring α) (x0 : α)
       (t : BinTree (AffineOp α)) (chunks : List (List (AffineOp α))),
       blellochAffineRecurrence S x0 t = seqAffineRecurrence S x0 t.toList ∧
       chunkedAffineRecurrence S x0 chunks = seqAffineRecurrence S x0 chunks.flatten) ∧
    -- (5) Concrete fail-closed negative controls proving every side condition is necessary
    ((ieeeFaddNormal (ieeeFmulNormal f64_3_0 f64_2p52) (ieeeFmulNormal f64_3_0 f64_0_5) ≠
        ieeeFmulNormal f64_3_0 (ieeeFaddNormal f64_2p52 f64_0_5)) ∧
     (¬ (∀ (alu : IeeeF64Alu) (env : Nat → F64Bits) (eff : Nat → F64Bits → F64Bits)
           (e : ArithExpr),
           evalF64 alu env eff (factorExpr (.ieeeF64 true) e) = evalF64 alu env eff e)) ∧
     (let e : ArithExpr :=
        .add (.mul (.effectful 0 (.var 0)) (.var 1))
             (.mul (.effectful 0 (.var 0)) (.var 2))
      let env : Nat → Int := fun | 0 => 7 | 1 => 3 | _ => 5
      evalTrace intSemiring env (fun _ x => x) (uncheckedFactorStep e) ≠
        evalTrace intSemiring env (fun _ x => x) e) ∧
     (let t : BinTree F64Bits :=
        .node (.leaf f64_neg_2p53) (.node (.node (.leaf f64_2p53) (.leaf f64_1_0)) (.leaf f64_0_0))
      lowerPrefixScan (.ieeeF64 true) ieeeNormalAlu.fzero ieeeNormalAlu.fadd t ≠
        lowerPrefixScan (.ieeeF64 false) ieeeNormalAlu.fzero ieeeNormalAlu.fadd t) ∧
     (let t : BinTree (AffineOp Nat) := .node (.leaf ⟨1, 1⟩) (.node (.leaf ⟨1, 1⟩) (.leaf ⟨2, 0⟩))
      (downSweepIncl nonDistribThenOp ⟨0, 0⟩ (upSweep nonDistribThenOp t)).map
        (fun f => nonDistribApply f 0) ≠
        nonDistribSeqRecurrence 0 t.toList)) := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro α S dom env eff e
    exact ⟨factorExpr_exact_sound S dom env eff e, factorExpr_mulCount_le dom e⟩
  · intro alu env eff e
    exact ⟨factorExpr_strict_f64_id e, factorExpr_strict_f64_bit_exact alu env eff e⟩
  · intro α M t
    exact ⟨blellochExclusiveScan_eq_seq M t, blellochInclusiveScan_eq_seq M t⟩
  · intro α M chunks
    exact ⟨chunkedExclusiveScan_eq_seq M chunks, chunkedInclusiveScan_eq_seq M chunks⟩
  · intro alu t
    exact lowerPrefixScan_strict_f64_bit_exact alu t
  · intro α S x0 t chunks
    exact ⟨blellochAffineRecurrence_eq_seq S x0 t, chunkedAffineRecurrence_eq_seq S x0 chunks⟩
  · exact neg_ctrl_ieee754_distrib_fails
  · exact neg_ctrl_unconditional_factor_unsound_on_f64
  · exact neg_ctrl_impure_factor_changes_trace
  · exact neg_ctrl_ieee754_parallel_scan_diverges
  · exact neg_ctrl_nondistrib_breaks_affine_parallel_scan

end ZedVerify.SemiringDistribFactorSound
