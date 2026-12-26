/-
  Wave w86 — Zero-Trust Lean 4.36.0 Formal Soundness Proof (`w86_lean_18_distributive_scan`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/DistributiveSemiringPrefixScanSound.lean

  Distributive Semiring Recurrence Parallel Prefix Scan (Blelloch Upsweep/Downsweep):
    1. Algebraic Core: Monoid and Distributive Semiring structures, with concrete
       verified instances (`NatSemiring`, `IntSemiring`, `BoolSemiring`,
       `TropicalNatSemiring`).
    2. First-Order Linear Semiring Recurrence & Affine Transform Monoid:
       `x_{i+1} = (a_i ⊗ x_i) ⊕ b_i`, sequential composition `Affine.seqComp`,
       homomorphism theorem (`eval_seqComp`), associativity & identity laws derived
       directly from semiring distributivity, and exact equivalence between
       sequential recurrence evaluation and monoid prefix products.
    3. Sequential Reference Prefix Scan Semantics:
       monoid list reduction `monoidProd`, exclusive/inclusive sequential prefix scans
       (`seqExclScan`, `seqInclScan`), generalized carry scan (`seqExclScanFrom`),
       and exact pointwise prefix-take specifications.
    4. Balanced Binary Tree IR & Blelloch (1990) Upsweep/Downsweep Algorithm:
       depth-indexed complete binary tree `BTree α d` (`2^d` leaves), upsweep
       reduction tree `UpTree α d`, `upsweep` invariant (`UpTreeValid`), `downsweep`
       carry-propagation invariant, exact Blelloch-to-sequential equivalence for both
       exclusive and inclusive scans, indexed `Fin (2^d)` equivalence, and formal
       work (`2 * (2^d - 1)`) and parallel span (`2 * d`) complexity bounds.
    5. Arbitrary-Length Padded Blelloch Prefix Scan Lowering:
       identity-padding lowering (`blellochExclScanPadded`, `blellochInclScanPadded`)
       with exact equivalence to sequential scans for any `xs.length ≤ 2^d`.
    6. Distributive Semiring Recurrence Parallel Prefix Scan Soundness:
       exact equivalence between Blelloch parallel recurrence evaluation and
       sequential recurrence evaluation (both power-of-two and arbitrary-length
       padded), step-relation preservation, and concrete corollaries for `Nat`,
       `Int`, `Bool` (carry-lookahead), and `TropicalNat` (min-plus DP).
    7. Master Soundness Theorem (`distributive_semiring_blelloch_prefix_scan_sound`).
    8. Five Concrete Negative-Control Counterexample / Refutation Theorems:
       (1) non-distributive algebra breaks affine composition homomorphism,
       (2) non-associative operator causes Blelloch scan to diverge from sequential,
       (3) omitted root-identity reset in downsweep corrupts exclusive scan,
       (4) non-identity padding corrupts upsweep total reduction,
       (5) reversed affine composition order breaks non-commutative recurrence.
    9. Zero-Trust Kernel Axiom Audit (`#print axioms`).

  Zero external dependencies (pure Lean 4 `Init` only).
  Zero trust assumptions: zero `sorry`, `admit`, `axiom`, `unsafe`,
  `implemented_by`, `extern`, `partial`, `native_decide`.
  Verified under `lean --trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.DistributiveSemiringPrefixScanSound

/-! ============================================================================
    SECTION 1: ALGEBRAIC CORE — MONOIDS & DISTRIBUTIVE SEMIRINGS
    ============================================================================ -/

/-- A monoid `(α, op, e)` with associative binary operation and two-sided identity. -/
structure Monoid (α : Type u) where
  op : α → α → α
  e : α
  op_assoc : ∀ x y z : α, op (op x y) z = op x (op y z)
  e_op : ∀ x : α, op e x = x
  op_e : ∀ x : α, op x e = x

/-- A distributive semiring `(R, add, mul, zero, one)` with additive commutative monoid,
    multiplicative monoid, absorbing zero, and left/right distributivity. -/
structure Semiring (R : Type u) where
  add : R → R → R
  mul : R → R → R
  zero : R
  one : R
  add_assoc : ∀ x y z : R, add (add x y) z = add x (add y z)
  zero_add : ∀ x : R, add zero x = x
  add_zero : ∀ x : R, add x zero = x
  add_comm : ∀ x y : R, add x y = add y x
  mul_assoc : ∀ x y z : R, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x : R, mul one x = x
  mul_one : ∀ x : R, mul x one = x
  zero_mul : ∀ x : R, mul zero x = zero
  mul_zero : ∀ x : R, mul x zero = zero
  left_distrib : ∀ x y z : R, mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ x y z : R, mul (add x y) z = add (mul x z) (mul y z)

/-- The additive monoid underlying any semiring. -/
def Semiring.addMonoid (S : Semiring R) : Monoid R where
  op := S.add
  e := S.zero
  op_assoc := S.add_assoc
  e_op := S.zero_add
  op_e := S.add_zero

/-- The multiplicative monoid underlying any semiring. -/
def Semiring.mulMonoid (S : Semiring R) : Monoid R where
  op := S.mul
  e := S.one
  op_assoc := S.mul_assoc
  e_op := S.one_mul
  op_e := S.mul_one

/-- Concrete semiring instance: standard natural-number arithmetic `(Nat, +, *, 0, 1)`. -/
def NatSemiring : Semiring Nat where
  add := Nat.add
  mul := Nat.mul
  zero := 0
  one := 1
  add_assoc := Nat.add_assoc
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  add_comm := Nat.add_comm
  mul_assoc := Nat.mul_assoc
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  zero_mul := Nat.zero_mul
  mul_zero := Nat.mul_zero
  left_distrib := Nat.left_distrib
  right_distrib := Nat.right_distrib

/-- Concrete semiring instance: signed integer arithmetic `(Int, +, *, 0, 1)`. -/
def IntSemiring : Semiring Int where
  add := Int.add
  mul := Int.mul
  zero := 0
  one := 1
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

/-- Concrete semiring instance: Boolean semiring `(Bool, ||, &&, false, true)`
    (models carry-lookahead propagate/generate recurrences and reachability). -/
def BoolSemiring : Semiring Bool where
  add := or
  mul := and
  zero := false
  one := true
  add_assoc := fun x y z => by cases x <;> cases y <;> cases z <;> rfl
  zero_add := fun x => by cases x <;> rfl
  add_zero := fun x => by cases x <;> rfl
  add_comm := fun x y => by cases x <;> cases y <;> rfl
  mul_assoc := fun x y z => by cases x <;> cases y <;> cases z <;> rfl
  one_mul := fun x => by cases x <;> rfl
  mul_one := fun x => by cases x <;> rfl
  zero_mul := fun x => by cases x <;> rfl
  mul_zero := fun x => by cases x <;> rfl
  left_distrib := fun x y z => by cases x <;> cases y <;> cases z <;> rfl
  right_distrib := fun x y z => by cases x <;> cases y <;> cases z <;> rfl

/-- Tropical min-plus addition on `Option Nat`, where `none` represents `+∞`. -/
def tropAdd : Option Nat → Option Nat → Option Nat
  | none, y => y
  | x, none => x
  | some a, some b => some (Nat.min a b)

/-- Tropical min-plus multiplication on `Option Nat`, where `none` represents `+∞`. -/
def tropMul : Option Nat → Option Nat → Option Nat
  | none, _ => none
  | _, none => none
  | some a, some b => some (a + b)

/-- Concrete semiring instance: min-plus tropical semiring `(Option Nat, min, +, +∞, 0)`
    (models shortest-path and dynamic-programming recurrences). -/
def TropicalNatSemiring : Semiring (Option Nat) where
  add := tropAdd
  mul := tropMul
  zero := none
  one := some 0
  add_assoc := fun x y z => by
    cases x <;> cases y <;> cases z <;> simp [tropAdd, Nat.min_assoc]
  zero_add := fun x => by cases x <;> rfl
  add_zero := fun x => by cases x <;> rfl
  add_comm := fun x y => by
    cases x <;> cases y <;> simp [tropAdd, Nat.min_comm]
  mul_assoc := fun x y z => by
    cases x <;> cases y <;> cases z <;> simp [tropMul, Nat.add_assoc]
  one_mul := fun x => by cases x <;> simp [tropMul]
  mul_one := fun x => by cases x <;> simp [tropMul]
  zero_mul := fun x => by cases x <;> rfl
  mul_zero := fun x => by cases x <;> rfl
  left_distrib := fun x y z => by
    cases x <;> cases y <;> cases z <;> simp [tropAdd, tropMul, Nat.min_def]
    split <;> rfl
  right_distrib := fun x y z => by
    cases x <;> cases y <;> cases z <;> simp [tropAdd, tropMul, Nat.min_def]
    split <;> rfl

/-! ============================================================================
    SECTION 2: LINEAR SEMIRING RECURRENCE & AFFINE TRANSFORM MONOID
    ============================================================================ -/

/-- A first-order affine recurrence step `x ↦ (a ⊗ x) ⊕ b` over a semiring `R`. -/
structure Affine (R : Type u) where
  a : R
  b : R
  deriving DecidableEq, Repr

/-- Evaluate an affine step `t` at state `x`: `t.eval S x = (t.a ⊗ x) ⊕ t.b`. -/
def Affine.eval (S : Semiring R) (t : Affine R) (x : R) : R :=
  S.add (S.mul t.a x) t.b

/-- Identity affine transformation `x ↦ (1 ⊗ x) ⊕ 0 = x`. -/
def Affine.id (S : Semiring R) : Affine R :=
  ⟨S.one, S.zero⟩

/-- Sequential composition of affine steps in execution order:
    `seqComp first second` applies `first` then `second`. -/
def Affine.seqComp (S : Semiring R) (first second : Affine R) : Affine R :=
  ⟨S.mul second.a first.a, S.add (S.mul second.a first.b) second.b⟩

/-- Evaluating the identity affine map returns `x` unchanged. -/
theorem Affine.eval_id (S : Semiring R) (x : R) :
    (Affine.id S).eval S x = x := by
  simp [Affine.eval, Affine.id, S.one_mul, S.add_zero]

/-- Fundamental homomorphism lemma: evaluating `seqComp first second` at `x`
    equals evaluating `second` at `first.eval S x`.
    This proof critically relies on `S.left_distrib`, `S.mul_assoc`, and `S.add_assoc`. -/
theorem Affine.eval_seqComp (S : Semiring R) (first second : Affine R) (x : R) :
    (Affine.seqComp S first second).eval S x = second.eval S (first.eval S x) := by
  unfold Affine.eval Affine.seqComp
  dsimp only
  rw [S.left_distrib, S.mul_assoc, S.add_assoc]

/-- Left identity law for `Affine.seqComp`. -/
theorem Affine.id_seqComp (S : Semiring R) (t : Affine R) :
    Affine.seqComp S (Affine.id S) t = t := by
  cases t with
  | mk a b =>
    unfold Affine.seqComp Affine.id
    dsimp only
    rw [S.mul_one, S.mul_zero, S.zero_add]

/-- Right identity law for `Affine.seqComp`. -/
theorem Affine.seqComp_id (S : Semiring R) (t : Affine R) :
    Affine.seqComp S t (Affine.id S) = t := by
  cases t with
  | mk a b =>
    unfold Affine.seqComp Affine.id
    dsimp only
    rw [S.one_mul, S.one_mul, S.add_zero]

/-- Associativity of `Affine.seqComp`, proved directly from semiring distributivity
    and associativity of `add` and `mul`. -/
theorem Affine.seqComp_assoc (S : Semiring R) (f g h : Affine R) :
    Affine.seqComp S (Affine.seqComp S f g) h =
      Affine.seqComp S f (Affine.seqComp S g h) := by
  cases f with | mk fa fb =>
  cases g with | mk ga gb =>
  cases h with | mk ha hb =>
    unfold Affine.seqComp
    dsimp only
    congr 1
    · rw [S.mul_assoc]
    · rw [S.left_distrib, S.mul_assoc, S.add_assoc]

/-- Every distributive semiring induces an associative monoid of affine recurrence
    transformers `(Affine R, seqComp, id)`. -/
def affineMonoid (S : Semiring R) : Monoid (Affine R) where
  op := Affine.seqComp S
  e := Affine.id S
  op_assoc := Affine.seqComp_assoc S
  e_op := Affine.id_seqComp S
  op_e := Affine.seqComp_id S

/-- Sequential evaluation of a list of affine recurrence steps starting from `x0`,
    returning the final state `x_n`. -/
def evalRecurrenceFinal (S : Semiring R) (x0 : R) (steps : List (Affine R)) : R :=
  steps.foldl (fun acc t => t.eval S acc) x0

/-- Sequential exclusive recurrence trace: given `steps = [t_0, ..., t_{n-1}]` and
    initial state `x0`, returns `[x_0, x_1, ..., x_{n-1}]` where `x_{i+1} = t_i(x_i)`. -/
def evalRecurrenceExcl (S : Semiring R) (x0 : R) : List (Affine R) → List R
  | [] => []
  | t :: ts => x0 :: evalRecurrenceExcl S (t.eval S x0) ts

/-- Sequential inclusive recurrence trace: given `steps = [t_0, ..., t_{n-1}]` and
    initial state `x0`, returns `[x_1, x_2, ..., x_n]` where `x_{i+1} = t_i(x_i)`. -/
def evalRecurrenceIncl (S : Semiring R) (x0 : R) : List (Affine R) → List R
  | [] => []
  | t :: ts =>
    let x1 := t.eval S x0
    x1 :: evalRecurrenceIncl S x1 ts

theorem evalRecurrenceExcl_length (S : Semiring R) (x0 : R) (steps : List (Affine R)) :
    (evalRecurrenceExcl S x0 steps).length = steps.length := by
  induction steps generalizing x0 with
  | nil => rfl
  | cons t ts ih => simp [evalRecurrenceExcl, ih]

theorem evalRecurrenceIncl_length (S : Semiring R) (x0 : R) (steps : List (Affine R)) :
    (evalRecurrenceIncl S x0 steps).length = steps.length := by
  induction steps generalizing x0 with
  | nil => rfl
  | cons t ts ih => simp [evalRecurrenceIncl, ih]

/-! ============================================================================
    SECTION 3: SEQUENTIAL REFERENCE MONOID REDUCTION & PREFIX SCAN SEMANTICS
    ============================================================================ -/

/-- Left-to-right monoid product of a list starting from an arbitrary accumulator. -/
def monoidProdFrom (M : Monoid α) (acc : α) (xs : List α) : α :=
  xs.foldl M.op acc

/-- Left-to-right monoid product of a list starting from identity `M.e`. -/
def monoidProd (M : Monoid α) (xs : List α) : α :=
  monoidProdFrom M M.e xs

theorem monoidProdFrom_nil (M : Monoid α) (acc : α) :
    monoidProdFrom M acc [] = acc := rfl

theorem monoidProdFrom_cons (M : Monoid α) (acc x : α) (xs : List α) :
    monoidProdFrom M acc (x :: xs) = monoidProdFrom M (M.op acc x) xs := rfl

/-- Accumulator-shifting lemma for associative monoids:
    `monoidProdFrom M acc xs = M.op acc (monoidProd M xs)`. -/
theorem monoidProdFrom_eq_op (M : Monoid α) (acc : α) (xs : List α) :
    monoidProdFrom M acc xs = M.op acc (monoidProd M xs) := by
  induction xs generalizing acc with
  | nil =>
    simp [monoidProd, monoidProdFrom, M.op_e]
  | cons x xs ih =>
    unfold monoidProd
    rw [monoidProdFrom_cons, monoidProdFrom_cons, M.e_op]
    rw [ih (M.op acc x), ih x, M.op_assoc]

/-- Homomorphism of `monoidProd` over list concatenation. -/
theorem monoidProd_append (M : Monoid α) (xs ys : List α) :
    monoidProd M (xs ++ ys) = M.op (monoidProd M xs) (monoidProd M ys) := by
  unfold monoidProd monoidProdFrom
  rw [List.foldl_append]
  exact monoidProdFrom_eq_op M (xs.foldl M.op M.e) ys

theorem monoidProd_nil (M : Monoid α) : monoidProd M [] = M.e := rfl

theorem monoidProd_singleton (M : Monoid α) (x : α) :
    monoidProd M [x] = x := by
  simp [monoidProd, monoidProdFrom, M.e_op]

theorem monoidProd_replicate_e (M : Monoid α) (n : Nat) :
    monoidProd M (List.replicate n M.e) = M.e := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change monoidProd M (M.e :: List.replicate k M.e) = M.e
    unfold monoidProd
    rw [monoidProdFrom_cons, M.e_op]
    exact ih

/-- Sequential exclusive prefix scan starting from carry `acc`. -/
def seqExclScanFrom (M : Monoid α) (acc : α) : List α → List α
  | [] => []
  | x :: xs => acc :: seqExclScanFrom M (M.op acc x) xs

/-- Sequential exclusive prefix scan starting from `M.e`. -/
def seqExclScan (M : Monoid α) (xs : List α) : List α :=
  seqExclScanFrom M M.e xs

/-- Sequential inclusive prefix scan starting from carry `acc`. -/
def seqInclScanFrom (M : Monoid α) (acc : α) : List α → List α
  | [] => []
  | x :: xs =>
    let acc' := M.op acc x
    acc' :: seqInclScanFrom M acc' xs

/-- Sequential inclusive prefix scan starting from `M.e`. -/
def seqInclScan (M : Monoid α) (xs : List α) : List α :=
  seqInclScanFrom M M.e xs

theorem seqExclScanFrom_length (M : Monoid α) (acc : α) (xs : List α) :
    (seqExclScanFrom M acc xs).length = xs.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [seqExclScanFrom, ih]

theorem seqExclScan_length (M : Monoid α) (xs : List α) :
    (seqExclScan M xs).length = xs.length :=
  seqExclScanFrom_length M M.e xs

theorem seqInclScanFrom_length (M : Monoid α) (acc : α) (xs : List α) :
    (seqInclScanFrom M acc xs).length = xs.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [seqInclScanFrom, ih]

theorem seqInclScan_length (M : Monoid α) (xs : List α) :
    (seqInclScan M xs).length = xs.length :=
  seqInclScanFrom_length M M.e xs

/-- Decomposition of `seqExclScanFrom` over list concatenation `xs ++ ys`:
    the right half starts from carry `M.op acc (monoidProd M xs)`. -/
theorem seqExclScanFrom_append (M : Monoid α) (acc : α) (xs ys : List α) :
    seqExclScanFrom M acc (xs ++ ys) =
      seqExclScanFrom M acc xs ++ seqExclScanFrom M (M.op acc (monoidProd M xs)) ys := by
  induction xs generalizing acc with
  | nil =>
    simp [seqExclScanFrom, monoidProd, monoidProdFrom, M.op_e]
  | cons x xs ih =>
    simp only [List.cons_append, seqExclScanFrom, List.cons.injEq, true_and]
    rw [ih (M.op acc x)]
    congr 2
    rw [← monoidProdFrom_eq_op M (M.op acc x) xs]
    rw [← monoidProdFrom_cons M acc x xs]
    rw [monoidProdFrom_eq_op M acc (x :: xs)]

/-- Pointwise specification of `seqExclScanFrom`:
    element `i` equals `M.op acc (monoidProd M (xs.take i))`. -/
theorem seqExclScanFrom_getElem (M : Monoid α) (acc : α) (xs : List α) (i : Nat)
    (hi : i < (seqExclScanFrom M acc xs).length) :
    (seqExclScanFrom M acc xs)[i] = M.op acc (monoidProd M (xs.take i)) := by
  induction xs generalizing acc i with
  | nil =>
    simp [seqExclScanFrom] at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp [seqExclScanFrom, monoidProd, monoidProdFrom, M.op_e]
    | succ k =>
      simp only [seqExclScanFrom, List.getElem_cons_succ, List.take_succ_cons]
      have hk : k < (seqExclScanFrom M (M.op acc x) xs).length := by
        simpa [seqExclScanFrom] using hi
      rw [ih (M.op acc x) k hk]
      rw [← monoidProdFrom_eq_op M (M.op acc x) (xs.take k)]
      rw [← monoidProdFrom_cons M acc x (xs.take k)]
      rw [monoidProdFrom_eq_op M acc (x :: xs.take k)]

/-- Pointwise specification of `seqExclScan`:
    element `i` equals `monoidProd M (xs.take i)`. -/
theorem seqExclScan_getElem (M : Monoid α) (xs : List α) (i : Nat)
    (hi : i < (seqExclScan M xs).length) :
    (seqExclScan M xs)[i] = monoidProd M (xs.take i) := by
  unfold seqExclScan
  rw [seqExclScanFrom_getElem M M.e xs i hi, M.e_op]

/-- Relationship between inclusive and exclusive scan via `List.zipWith M.op`. -/
theorem seqInclScanFrom_eq_zipWith (M : Monoid α) (acc : α) (xs : List α) :
    seqInclScanFrom M acc xs = List.zipWith M.op (seqExclScanFrom M acc xs) xs := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp [seqInclScanFrom, seqExclScanFrom, ih]

theorem seqInclScan_eq_zipWith (M : Monoid α) (xs : List α) :
    seqInclScan M xs = List.zipWith M.op (seqExclScan M xs) xs :=
  seqInclScanFrom_eq_zipWith M M.e xs

/-- Pointwise specification of `seqInclScan`:
    element `i` equals `monoidProd M (xs.take (i + 1))`. -/
theorem seqInclScan_getElem (M : Monoid α) (xs : List α) (i : Nat)
    (hi : i < (seqInclScan M xs).length) :
    (seqInclScan M xs)[i] = monoidProd M (xs.take (i + 1)) := by
  have hlen : i < xs.length := by simpa [seqInclScan_length] using hi
  have hexclLen : i < (seqExclScan M xs).length := by simpa [seqExclScan_length] using hlen
  have hzip : seqInclScan M xs = List.zipWith M.op (seqExclScan M xs) xs :=
    seqInclScan_eq_zipWith M xs
  have hget : (seqInclScan M xs)[i] = M.op (seqExclScan M xs)[i] xs[i] := by
    simp [hzip]
  rw [hget, seqExclScan_getElem M xs i hexclLen]
  have htake : xs.take (i + 1) = xs.take i ++ [xs[i]] := List.take_succ_eq_append_getElem hlen
  rw [htake, monoidProd_append, monoidProd_singleton]

/-- Taking the first `n` elements of an exclusive scan on `xs ++ pad` equals
    the exclusive scan of `xs` (regardless of padding contents!). -/
theorem seqExclScan_take_append (M : Monoid α) (xs pad : List α) :
    (seqExclScan M (xs ++ pad)).take xs.length = seqExclScan M xs := by
  unfold seqExclScan
  rw [seqExclScanFrom_append]
  have hlen : (seqExclScanFrom M M.e xs).length = xs.length :=
    seqExclScanFrom_length M M.e xs
  rw [← hlen, List.take_left]

/-- Taking the first `n` elements of an inclusive scan on `xs ++ pad` equals
    the inclusive scan of `xs`. -/
theorem take_zipWith (f : α → β → γ) (n : Nat) (xs : List α) (ys : List β) :
    (List.zipWith f xs ys).take n = List.zipWith f (xs.take n) (ys.take n) := by
  induction n generalizing xs ys with
  | zero => simp
  | succ k ih =>
    cases xs <;> cases ys <;> simp [ih]

theorem seqInclScan_take_append (M : Monoid α) (xs pad : List α) :
    (seqInclScan M (xs ++ pad)).take xs.length = seqInclScan M xs := by
  rw [seqInclScan_eq_zipWith, seqInclScan_eq_zipWith]
  rw [take_zipWith, seqExclScan_take_append, List.take_left]

/-- Exact bridge between sequential recurrence evaluation and monoid prefix scan
    over `affineMonoid S`: evaluating each prefix affine map at `x0` reproduces
    `evalRecurrenceExcl S x0 steps`! -/
theorem evalRecurrenceExcl_eq_map_seqExclScanFrom (S : Semiring R) (acc : Affine R)
    (x0 : R) (steps : List (Affine R)) :
    (seqExclScanFrom (affineMonoid S) acc steps).map (fun t => t.eval S x0) =
      evalRecurrenceExcl S (acc.eval S x0) steps := by
  induction steps generalizing acc with
  | nil => rfl
  | cons t ts ih =>
    simp only [seqExclScanFrom, List.map_cons, evalRecurrenceExcl, List.cons.injEq, true_and]
    rw [ih ((affineMonoid S).op acc t)]
    change evalRecurrenceExcl S ((Affine.seqComp S acc t).eval S x0) ts =
      evalRecurrenceExcl S (t.eval S (acc.eval S x0)) ts
    rw [Affine.eval_seqComp]

theorem evalRecurrenceExcl_eq_map_seqExclScan (S : Semiring R) (x0 : R)
    (steps : List (Affine R)) :
    (seqExclScan (affineMonoid S) steps).map (fun t => t.eval S x0) =
      evalRecurrenceExcl S x0 steps := by
  have h := evalRecurrenceExcl_eq_map_seqExclScanFrom S (Affine.id S) x0 steps
  rw [Affine.eval_id] at h
  exact h

theorem evalRecurrenceIncl_eq_map_seqInclScanFrom (S : Semiring R) (acc : Affine R)
    (x0 : R) (steps : List (Affine R)) :
    (seqInclScanFrom (affineMonoid S) acc steps).map (fun t => t.eval S x0) =
      evalRecurrenceIncl S (acc.eval S x0) steps := by
  induction steps generalizing acc with
  | nil => rfl
  | cons t ts ih =>
    simp only [seqInclScanFrom, List.map_cons, evalRecurrenceIncl]
    have hstep : ((affineMonoid S).op acc t).eval S x0 = t.eval S (acc.eval S x0) :=
      Affine.eval_seqComp S acc t x0
    rw [hstep, ih ((affineMonoid S).op acc t), hstep]

theorem evalRecurrenceIncl_eq_map_seqInclScan (S : Semiring R) (x0 : R)
    (steps : List (Affine R)) :
    (seqInclScan (affineMonoid S) steps).map (fun t => t.eval S x0) =
      evalRecurrenceIncl S x0 steps := by
  have h := evalRecurrenceIncl_eq_map_seqInclScanFrom S (Affine.id S) x0 steps
  rw [Affine.eval_id] at h
  exact h

theorem evalRecurrenceFinal_eq_monoidProdFrom (S : Semiring R) (acc : Affine R)
    (x0 : R) (steps : List (Affine R)) :
    (monoidProdFrom (affineMonoid S) acc steps).eval S x0 =
      evalRecurrenceFinal S (acc.eval S x0) steps := by
  induction steps generalizing acc with
  | nil => rfl
  | cons t ts ih =>
    unfold evalRecurrenceFinal
    rw [monoidProdFrom_cons, List.foldl_cons]
    rw [ih ((affineMonoid S).op acc t)]
    change evalRecurrenceFinal S ((Affine.seqComp S acc t).eval S x0) ts =
      evalRecurrenceFinal S (t.eval S (acc.eval S x0)) ts
    rw [Affine.eval_seqComp]

theorem evalRecurrenceFinal_eq_monoidProd (S : Semiring R) (x0 : R)
    (steps : List (Affine R)) :
    (monoidProd (affineMonoid S) steps).eval S x0 =
      evalRecurrenceFinal S x0 steps := by
  have h := evalRecurrenceFinal_eq_monoidProdFrom S (Affine.id S) x0 steps
  rw [Affine.eval_id] at h
  exact h

/-! ============================================================================
    SECTION 4: BALANCED BINARY TREE IR & BLELLOCH UPSWEEP / DOWNSWEEP
    ============================================================================ -/

/-- A complete binary tree of depth `d` storing exactly `2 ^ d` leaves.
    This is the canonical parallel IR for Blelloch's work-efficient prefix scan. -/
inductive BTree (α : Type u) : Nat → Type u where
  | leaf : α → BTree α 0
  | node : BTree α d → BTree α d → BTree α (d + 1)

/-- Upsweep-annotated complete binary tree of depth `d`:
    each internal node caches the monoid reduction of its subtree. -/
inductive UpTree (α : Type u) : Nat → Type u where
  | leaf : α → UpTree α 0
  | node : α → UpTree α d → UpTree α d → UpTree α (d + 1)

/-- Flatten a `BTree α d` left-to-right into a `List α`. -/
def BTree.toList : BTree α d → List α
  | .leaf x => [x]
  | .node l r => l.toList ++ r.toList

/-- Flatten an `UpTree α d` left-to-right into its underlying leaf list. -/
def UpTree.toList : UpTree α d → List α
  | .leaf x => [x]
  | .node _ l r => l.toList ++ r.toList

/-- Cached subtree total at the root of an `UpTree`. -/
def UpTree.total : UpTree α d → α
  | .leaf x => x
  | .node s _ _ => s

/-- Leaf-wise `map` on a `BTree`. -/
def BTree.map (f : α → β) : BTree α d → BTree β d
  | .leaf x => .leaf (f x)
  | .node l r => .node (l.map f) (r.map f)

/-- Leaf-wise `zipWith` on two `BTree`s of equal depth `d`. -/
def BTree.zipWith (f : α → β → γ) : BTree α d → BTree β d → BTree γ d
  | .leaf x, .leaf y => .leaf (f x y)
  | .node l1 r1, .node l2 r2 => .node (BTree.zipWith f l1 l2) (BTree.zipWith f r1 r2)

theorem BTree.length_toList (t : BTree α d) : t.toList.length = 2 ^ d := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp [BTree.toList, ihl, ihr, Nat.pow_succ, Nat.mul_two]

theorem UpTree.length_toList (u : UpTree α d) : u.toList.length = 2 ^ d := by
  induction u with
  | leaf _ => rfl
  | node _ l r ihl ihr =>
    simp [UpTree.toList, ihl, ihr, Nat.pow_succ, Nat.mul_two]

theorem BTree.toList_map (f : α → β) (t : BTree α d) :
    (t.map f).toList = t.toList.map f := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp [BTree.map, BTree.toList, ihl, ihr, List.map_append]

theorem BTree.toList_zipWith (f : α → β → γ) (t1 : BTree α d) (t2 : BTree β d) :
    (BTree.zipWith f t1 t2).toList = List.zipWith f t1.toList t2.toList := by
  induction t1 with
  | leaf x =>
    cases t2 with
    | leaf y => rfl
  | node l1 r1 ihl ihr =>
    cases t2 with
    | node l2 r2 =>
      simp only [BTree.zipWith, BTree.toList, ihl, ihr]
      have hlen : l1.toList.length = l2.toList.length := by
        rw [BTree.length_toList, BTree.length_toList]
      exact (List.zipWith_append hlen).symm

/-- Construct a `BTree α d` from a total indexed function `f : Fin (2 ^ d) → α`. -/
def BTree.ofFn : ∀ {d : Nat}, (Fin (2 ^ d) → α) → BTree α d
  | 0, f => .leaf (f ⟨0, by decide⟩)
  | d + 1, f =>
    .node
      (BTree.ofFn (fun i => f ⟨i.val, by
        have h := i.isLt
        rw [Nat.pow_succ, Nat.mul_two]
        omega⟩))
      (BTree.ofFn (fun i => f ⟨2 ^ d + i.val, by
        have h := i.isLt
        rw [Nat.pow_succ, Nat.mul_two]
        omega⟩))

/-- O(d) indexed lookup in a `BTree α d` by bit-split index `Fin (2 ^ d)`. -/
def BTree.get : ∀ {d : Nat}, BTree α d → Fin (2 ^ d) → α
  | 0, .leaf x, _ => x
  | d + 1, .node l r, i =>
    if h : i.val < 2 ^ d then
      l.get ⟨i.val, h⟩
    else
      r.get ⟨i.val - 2 ^ d, by
        have hi : i.val < 2 ^ d + 2 ^ d := by
          have h' := i.isLt
          simpa [Nat.pow_succ, Nat.mul_two] using h'
        omega⟩

/-- Exact equivalence between `BTree.get` and list indexing `(t.toList)[i]`. -/
theorem BTree.get_eq_toList_getElem :
    ∀ {d : Nat} (t : BTree α d) (i : Fin (2 ^ d)),
      t.get i = t.toList[i.val]'(by rw [BTree.length_toList]; exact i.isLt)
  | 0, .leaf x, i => by
    simp [BTree.get, BTree.toList]
  | d + 1, .node l r, i => by
    by_cases hlt : i.val < 2 ^ d
    · simp only [BTree.get, hlt, dite_true]
      rw [BTree.get_eq_toList_getElem l ⟨i.val, hlt⟩]
      have hlen : i.val < l.toList.length := by rw [BTree.length_toList]; exact hlt
      simp [BTree.toList, List.getElem_append_left hlen]
    · simp only [BTree.get, hlt, dite_false]
      have hge' : 2 ^ d ≤ i.val := Nat.le_of_not_lt hlt
      have hsub : i.val - 2 ^ d < 2 ^ d := by
        have hi : i.val < 2 ^ d + 2 ^ d := by
          have h' := i.isLt
          simpa [Nat.pow_succ, Nat.mul_two] using h'
        omega
      rw [BTree.get_eq_toList_getElem r ⟨i.val - 2 ^ d, hsub⟩]
      have hlen : l.toList.length ≤ i.val := by rw [BTree.length_toList]; exact hge'
      simp [BTree.toList, List.getElem_append_right hlen, BTree.length_toList]

/-- `BTree.ofFn` followed by `BTree.get` recovers `f` identically. -/
theorem BTree.get_ofFn :
    ∀ {d : Nat} (f : Fin (2 ^ d) → α) (i : Fin (2 ^ d)),
      (BTree.ofFn f).get i = f i
  | 0, f, i => by
    have hi : i = ⟨0, by decide⟩ := by
      cases i with | mk v hv =>
      have : v = 0 := by omega
      subst this; rfl
    subst hi; rfl
  | d + 1, f, i => by
    by_cases hlt : i.val < 2 ^ d
    · simp only [BTree.ofFn, BTree.get, hlt, dite_true]
      rw [BTree.get_ofFn]
    · simp only [BTree.ofFn, BTree.get, hlt, dite_false]
      rw [BTree.get_ofFn]
      congr 1
      cases i with | mk v hv =>
      dsimp only at hlt ⊢
      congr 1
      omega

/-- Blelloch Phase 1 (Upsweep / Parallel Reduction):
    recursively reduces left and right subtrees in parallel and caches `ul.total • ur.total`. -/
def blellochUpsweep (M : Monoid α) : BTree α d → UpTree α d
  | .leaf x => .leaf x
  | .node l r =>
    let ul := blellochUpsweep M l
    let ur := blellochUpsweep M r
    .node (M.op ul.total ur.total) ul ur

/-- Structural invariant of an upsweep tree: every internal node stores the exact
    monoid product of its leaf list, and both children satisfy the invariant. -/
def UpTreeValid (M : Monoid α) : UpTree α d → Prop
  | .leaf _ => True
  | .node s l r => s = monoidProd M (l.toList ++ r.toList) ∧ UpTreeValid M l ∧ UpTreeValid M r

/-- Upsweep preserves the exact underlying leaf list. -/
theorem blellochUpsweep_toList (M : Monoid α) (t : BTree α d) :
    (blellochUpsweep M t).toList = t.toList := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp [blellochUpsweep, UpTree.toList, BTree.toList, ihl, ihr]

/-- Upsweep root total equals the exact monoid reduction of the leaf list. -/
theorem blellochUpsweep_total (M : Monoid α) (t : BTree α d) :
    (blellochUpsweep M t).total = monoidProd M t.toList := by
  induction t with
  | leaf x =>
    simp [blellochUpsweep, UpTree.total, BTree.toList, monoidProd_singleton]
  | node l r ihl ihr =>
    change M.op (blellochUpsweep M l).total (blellochUpsweep M r).total =
      monoidProd M (l.toList ++ r.toList)
    rw [ihl, ihr, ← monoidProd_append]

/-- Upsweep establishes the `UpTreeValid` invariant at every node. -/
theorem blellochUpsweep_valid (M : Monoid α) (t : BTree α d) :
    UpTreeValid M (blellochUpsweep M t) := by
  induction t with
  | leaf _ => trivial
  | node l r ihl ihr =>
    refine ⟨?_, ihl, ihr⟩
    rw [blellochUpsweep_total, blellochUpsweep_total,
        blellochUpsweep_toList, blellochUpsweep_toList, ← monoidProd_append]

/-- From `UpTreeValid`, the root `total` of any `UpTree` equals `monoidProd M u.toList`. -/
theorem UpTreeValid.total_eq (M : Monoid α) {u : UpTree α d} (hv : UpTreeValid M u) :
    u.total = monoidProd M u.toList := by
  cases u with
  | leaf x =>
    simp [UpTree.total, UpTree.toList, monoidProd_singleton]
  | node s l r =>
    exact hv.1

/-- Blelloch Phase 2 (Downsweep / Parallel Prefix Propagation):
    passes `carry` unchanged to the left child, and `M.op carry ul.total` to the right child. -/
def blellochDownsweep (M : Monoid α) (carry : α) : UpTree α d → BTree α d
  | .leaf _ => .leaf carry
  | .node _ ul ur =>
    .node (blellochDownsweep M carry ul) (blellochDownsweep M (M.op carry ul.total) ur)

/-- Complete Blelloch (1990) parallel exclusive prefix scan:
    upsweep followed by downsweep seeded with root identity `M.e`. -/
def blellochExclScan (M : Monoid α) (t : BTree α d) : BTree α d :=
  blellochDownsweep M M.e (blellochUpsweep M t)

/-- Complete Blelloch parallel inclusive prefix scan:
    element-wise combination of exclusive scan output with original leaves. -/
def blellochInclScan (M : Monoid α) (t : BTree α d) : BTree α d :=
  BTree.zipWith M.op (blellochExclScan M t) t

/-- Key inductive downsweep preservation lemma:
    for ANY valid upsweep tree `u` and ANY incoming prefix `carry`,
    `(blellochDownsweep M carry u).toList = seqExclScanFrom M carry u.toList`. -/
theorem blellochDownsweep_toList_eq (M : Monoid α) (carry : α)
    {u : UpTree α d} (hv : UpTreeValid M u) :
    (blellochDownsweep M carry u).toList = seqExclScanFrom M carry u.toList := by
  induction u generalizing carry with
  | leaf x =>
    simp [blellochDownsweep, BTree.toList, UpTree.toList, seqExclScanFrom]
  | node s l r ihl ihr =>
    rcases hv with ⟨_, hvl, hvr⟩
    simp only [blellochDownsweep, BTree.toList, UpTree.toList]
    rw [ihl carry hvl, ihr (M.op carry l.total) hvr]
    rw [hvl.total_eq M]
    rw [seqExclScanFrom_append]

/-- Core Theorem: Blelloch exclusive prefix scan on any depth-`d` tree produces
    the exact same list as sequential exclusive prefix scan `seqExclScan`. -/
theorem blellochExclScan_eq_seqExclScan (M : Monoid α) (t : BTree α d) :
    (blellochExclScan M t).toList = seqExclScan M t.toList := by
  unfold blellochExclScan seqExclScan
  rw [blellochDownsweep_toList_eq M M.e (blellochUpsweep_valid M t)]
  rw [blellochUpsweep_toList]

/-- Core Theorem: Blelloch inclusive prefix scan on any depth-`d` tree produces
    the exact same list as sequential inclusive prefix scan `seqInclScan`. -/
theorem blellochInclScan_eq_seqInclScan (M : Monoid α) (t : BTree α d) :
    (blellochInclScan M t).toList = seqInclScan M t.toList := by
  unfold blellochInclScan
  rw [BTree.toList_zipWith, blellochExclScan_eq_seqExclScan, ← seqInclScan_eq_zipWith]

theorem list_getElem_congr {xs ys : List α} (h : xs = ys) (k : Nat)
    (hx : k < xs.length) (hy : k < ys.length) :
    xs[k]'hx = ys[k]'hy := by
  subst h; rfl

/-- Pointwise `Fin (2^d)` equivalence for Blelloch exclusive prefix scan. -/
theorem blellochExclScan_get (M : Monoid α) (t : BTree α d) (i : Fin (2 ^ d)) :
    (blellochExclScan M t).get i = monoidProd M (t.toList.take i.val) := by
  rw [BTree.get_eq_toList_getElem]
  have h1 : (blellochExclScan M t).toList = seqExclScan M t.toList :=
    blellochExclScan_eq_seqExclScan M t
  have hi : i.val < (seqExclScan M t.toList).length := by
    rw [seqExclScan_length, BTree.length_toList]; exact i.isLt
  rw [list_getElem_congr h1 i.val (by rw [BTree.length_toList]; exact i.isLt) hi]
  exact seqExclScan_getElem M t.toList i.val hi

/-- Pointwise `Fin (2^d)` equivalence for Blelloch inclusive prefix scan. -/
theorem blellochInclScan_get (M : Monoid α) (t : BTree α d) (i : Fin (2 ^ d)) :
    (blellochInclScan M t).get i = monoidProd M (t.toList.take (i.val + 1)) := by
  rw [BTree.get_eq_toList_getElem]
  have h1 : (blellochInclScan M t).toList = seqInclScan M t.toList :=
    blellochInclScan_eq_seqInclScan M t
  have hi : i.val < (seqInclScan M t.toList).length := by
    rw [seqInclScan_length, BTree.length_toList]; exact i.isLt
  rw [list_getElem_congr h1 i.val (by rw [BTree.length_toList]; exact i.isLt) hi]
  exact seqInclScan_getElem M t.toList i.val hi

/-! ### Formal Work & Parallel Span (Depth) Complexity Bounds -/

/-- Exact number of monoid operations performed during `blellochUpsweep` on a tree of depth `d`. -/
def upsweepWork : BTree α d → Nat
  | .leaf _ => 0
  | .node l r => upsweepWork l + upsweepWork r + 1

/-- Exact number of monoid operations performed during `blellochDownsweep` on a tree of depth `d`. -/
def downsweepWork : UpTree α d → Nat
  | .leaf _ => 0
  | .node _ l r => downsweepWork l + downsweepWork r + 1

/-- Parallel span (critical-path depth) of `blellochUpsweep`. -/
def upsweepSpan : BTree α d → Nat
  | .leaf _ => 0
  | .node l r => Nat.max (upsweepSpan l) (upsweepSpan r) + 1

/-- Parallel span (critical-path depth) of `blellochDownsweep`. -/
def downsweepSpan : UpTree α d → Nat
  | .leaf _ => 0
  | .node _ l r => Nat.max (downsweepSpan l) (downsweepSpan r) + 1

theorem upsweepWork_eq (t : BTree α d) : upsweepWork t = 2 ^ d - 1 := by
  induction t with
  | leaf _ => rfl
  | @node d' l r ihl ihr =>
    simp only [upsweepWork, ihl, ihr, Nat.pow_succ, Nat.mul_two]
    have hpos : 1 ≤ 2 ^ d' := Nat.one_le_two_pow
    omega

theorem downsweepWork_eq (u : UpTree α d) : downsweepWork u = 2 ^ d - 1 := by
  induction u with
  | leaf _ => rfl
  | @node d' _ l r ihl ihr =>
    simp only [downsweepWork, ihl, ihr, Nat.pow_succ, Nat.mul_two]
    have hpos : 1 ≤ 2 ^ d' := Nat.one_le_two_pow
    omega

theorem blellochTotalWork_eq (M : Monoid α) (t : BTree α d) :
    upsweepWork t + downsweepWork (blellochUpsweep M t) = 2 * (2 ^ d - 1) := by
  rw [upsweepWork_eq, downsweepWork_eq]
  omega

theorem upsweepSpan_eq (t : BTree α d) : upsweepSpan t = d := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp [upsweepSpan, ihl, ihr]

theorem downsweepSpan_eq (u : UpTree α d) : downsweepSpan u = d := by
  induction u with
  | leaf _ => rfl
  | node _ l r ihl ihr =>
    simp [downsweepSpan, ihl, ihr]

theorem blellochTotalSpan_eq (M : Monoid α) (t : BTree α d) :
    upsweepSpan t + downsweepSpan (blellochUpsweep M t) = 2 * d := by
  rw [upsweepSpan_eq, downsweepSpan_eq]
  omega

/-! ============================================================================
    SECTION 5: ARBITRARY-LENGTH PADDED BLELLOCH PREFIX SCAN LOWERING
    ============================================================================ -/

/-- Pad a list `xs` of length `≤ 2 ^ d` on the right with monoid identity `M.e`
    to build a depth-`d` `BTree`. -/
def BTree.ofListPadded (M : Monoid α) (d : Nat) (xs : List α) : BTree α d :=
  BTree.ofFn (fun i : Fin (2 ^ d) =>
    if h : i.val < xs.length then xs[i.val]'h else M.e)

/-- Exact list flattening of `BTree.ofListPadded`:
    when `xs.length ≤ 2 ^ d`, flattening recovers `xs ++ List.replicate (2 ^ d - xs.length) M.e`. -/
theorem BTree.ofListPadded_toList (M : Monoid α) (d : Nat) (xs : List α)
    (hle : xs.length ≤ 2 ^ d) :
    (BTree.ofListPadded M d xs).toList = xs ++ List.replicate (2 ^ d - xs.length) M.e := by
  apply List.ext_getElem
  · rw [BTree.length_toList, List.length_append, List.length_replicate]
    omega
  · intro i h1 h2
    have hi : i < 2 ^ d := by rw [BTree.length_toList] at h1; exact h1
    have hget := BTree.get_eq_toList_getElem (BTree.ofListPadded M d xs) ⟨i, hi⟩
    rw [← hget]
    unfold BTree.ofListPadded
    rw [BTree.get_ofFn]
    dsimp only
    by_cases hlt : i < xs.length
    · simp [hlt, List.getElem_append_left hlt]
    · have hge : xs.length ≤ i := Nat.le_of_not_lt hlt
      simp [hlt, List.getElem_append_right hge, List.getElem_replicate]

/-- Arbitrary-length Blelloch exclusive prefix scan via identity padding to `2 ^ d`. -/
def blellochExclScanPadded (M : Monoid α) (d : Nat) (xs : List α) : List α :=
  ((blellochExclScan M (BTree.ofListPadded M d xs)).toList).take xs.length

/-- Arbitrary-length Blelloch inclusive prefix scan via identity padding to `2 ^ d`. -/
def blellochInclScanPadded (M : Monoid α) (d : Nat) (xs : List α) : List α :=
  ((blellochInclScan M (BTree.ofListPadded M d xs)).toList).take xs.length

/-- Exact equivalence of padded Blelloch exclusive scan to `seqExclScan` for any `xs.length ≤ 2 ^ d`. -/
theorem blellochExclScanPadded_eq_seqExclScan (M : Monoid α) (d : Nat) (xs : List α)
    (hle : xs.length ≤ 2 ^ d) :
    blellochExclScanPadded M d xs = seqExclScan M xs := by
  unfold blellochExclScanPadded
  rw [blellochExclScan_eq_seqExclScan, BTree.ofListPadded_toList M d xs hle]
  exact seqExclScan_take_append M xs (List.replicate (2 ^ d - xs.length) M.e)

/-- Exact equivalence of padded Blelloch inclusive scan to `seqInclScan` for any `xs.length ≤ 2 ^ d`. -/
theorem blellochInclScanPadded_eq_seqInclScan (M : Monoid α) (d : Nat) (xs : List α)
    (hle : xs.length ≤ 2 ^ d) :
    blellochInclScanPadded M d xs = seqInclScan M xs := by
  unfold blellochInclScanPadded
  rw [blellochInclScan_eq_seqInclScan, BTree.ofListPadded_toList M d xs hle]
  exact seqInclScan_take_append M xs (List.replicate (2 ^ d - xs.length) M.e)

/-- Exact preservation of total reduction under identity padding. -/
theorem blellochUpsweep_ofListPadded_total (M : Monoid α) (d : Nat) (xs : List α)
    (hle : xs.length ≤ 2 ^ d) :
    (blellochUpsweep M (BTree.ofListPadded M d xs)).total = monoidProd M xs := by
  rw [blellochUpsweep_total, BTree.ofListPadded_toList M d xs hle]
  rw [monoidProd_append, monoidProd_replicate_e, M.op_e]

/-! ============================================================================
    SECTION 6: DISTRIBUTIVE SEMIRING RECURRENCE BLELLOCH SCAN SOUNDNESS
    ============================================================================ -/

/-- Parallel Blelloch exclusive recurrence solver on a power-of-two `BTree (Affine R) d`:
    runs Blelloch exclusive scan over `affineMonoid S`, then evaluates each prefix
    affine transform at `x0` in parallel. -/
def blellochRecurrenceExclTree (S : Semiring R) (x0 : R) (t : BTree (Affine R) d) : BTree R d :=
  (blellochExclScan (affineMonoid S) t).map (fun f => f.eval S x0)

/-- Parallel Blelloch inclusive recurrence solver on a power-of-two `BTree (Affine R) d`. -/
def blellochRecurrenceInclTree (S : Semiring R) (x0 : R) (t : BTree (Affine R) d) : BTree R d :=
  (blellochInclScan (affineMonoid S) t).map (fun f => f.eval S x0)

/-- Arbitrary-length parallel Blelloch exclusive recurrence solver via identity padding. -/
def blellochRecurrenceExclPadded (S : Semiring R) (d : Nat) (x0 : R)
    (steps : List (Affine R)) : List R :=
  (blellochExclScanPadded (affineMonoid S) d steps).map (fun f => f.eval S x0)

/-- Arbitrary-length parallel Blelloch inclusive recurrence solver via identity padding. -/
def blellochRecurrenceInclPadded (S : Semiring R) (d : Nat) (x0 : R)
    (steps : List (Affine R)) : List R :=
  (blellochInclScanPadded (affineMonoid S) d steps).map (fun f => f.eval S x0)

/-- Exact equivalence of tree-level Blelloch exclusive recurrence solver to sequential recurrence. -/
theorem blellochRecurrenceExclTree_eq_seq (S : Semiring R) (x0 : R) (t : BTree (Affine R) d) :
    (blellochRecurrenceExclTree S x0 t).toList = evalRecurrenceExcl S x0 t.toList := by
  unfold blellochRecurrenceExclTree
  rw [BTree.toList_map, blellochExclScan_eq_seqExclScan, evalRecurrenceExcl_eq_map_seqExclScan]

/-- Exact equivalence of tree-level Blelloch inclusive recurrence solver to sequential recurrence. -/
theorem blellochRecurrenceInclTree_eq_seq (S : Semiring R) (x0 : R) (t : BTree (Affine R) d) :
    (blellochRecurrenceInclTree S x0 t).toList = evalRecurrenceIncl S x0 t.toList := by
  unfold blellochRecurrenceInclTree
  rw [BTree.toList_map, blellochInclScan_eq_seqInclScan, evalRecurrenceIncl_eq_map_seqInclScan]

/-- Exact equivalence of arbitrary-length padded Blelloch exclusive recurrence solver. -/
theorem blellochRecurrenceExclPadded_eq_seq (S : Semiring R) (d : Nat) (x0 : R)
    (steps : List (Affine R)) (hle : steps.length ≤ 2 ^ d) :
    blellochRecurrenceExclPadded S d x0 steps = evalRecurrenceExcl S x0 steps := by
  unfold blellochRecurrenceExclPadded
  rw [blellochExclScanPadded_eq_seqExclScan (affineMonoid S) d steps hle]
  exact evalRecurrenceExcl_eq_map_seqExclScan S x0 steps

/-- Exact equivalence of arbitrary-length padded Blelloch inclusive recurrence solver. -/
theorem blellochRecurrenceInclPadded_eq_seq (S : Semiring R) (d : Nat) (x0 : R)
    (steps : List (Affine R)) (hle : steps.length ≤ 2 ^ d) :
    blellochRecurrenceInclPadded S d x0 steps = evalRecurrenceIncl S x0 steps := by
  unfold blellochRecurrenceInclPadded
  rw [blellochInclScanPadded_eq_seqInclScan (affineMonoid S) d steps hle]
  exact evalRecurrenceIncl_eq_map_seqInclScan S x0 steps

/-- Exact step-relation invariant: for every index `i < steps.length`,
    the inclusive output at `i` satisfies `x_{i+1} = (a_i ⊗ x_i) ⊕ b_i`
    where `x_i` is the exclusive output at `i`. -/
theorem blellochRecurrence_step_relation (S : Semiring R) (d : Nat) (x0 : R)
    (steps : List (Affine R)) (hle : steps.length ≤ 2 ^ d) (i : Nat) (hi : i < steps.length) :
    (blellochRecurrenceInclPadded S d x0 steps)[i]'(by
      rw [blellochRecurrenceInclPadded_eq_seq S d x0 steps hle, evalRecurrenceIncl_length]; exact hi)
      =
    S.add
      (S.mul (steps[i]'hi).a
        ((blellochRecurrenceExclPadded S d x0 steps)[i]'(by
          rw [blellochRecurrenceExclPadded_eq_seq S d x0 steps hle, evalRecurrenceExcl_length]
          exact hi)))
      (steps[i]'hi).b := by
  have hincl : blellochRecurrenceInclPadded S d x0 steps =
      (seqInclScan (affineMonoid S) steps).map (fun f => f.eval S x0) := by
    unfold blellochRecurrenceInclPadded
    rw [blellochInclScanPadded_eq_seqInclScan (affineMonoid S) d steps hle]
  have hexcl : blellochRecurrenceExclPadded S d x0 steps =
      (seqExclScan (affineMonoid S) steps).map (fun f => f.eval S x0) := by
    unfold blellochRecurrenceExclPadded
    rw [blellochExclScanPadded_eq_seqExclScan (affineMonoid S) d steps hle]
  simp only [hincl, hexcl, List.getElem_map]
  have h1 : i < (seqInclScan (affineMonoid S) steps).length := by
    rw [seqInclScan_length]; exact hi
  have h2 : i < (seqExclScan (affineMonoid S) steps).length := by
    rw [seqExclScan_length]; exact hi
  rw [seqInclScan_getElem (affineMonoid S) steps i h1]
  rw [seqExclScan_getElem (affineMonoid S) steps i h2]
  have htake : steps.take (i + 1) = steps.take i ++ [steps[i]'hi] :=
    List.take_succ_eq_append_getElem hi
  rw [htake, monoidProd_append, monoidProd_singleton]
  exact Affine.eval_seqComp S (monoidProd (affineMonoid S) (steps.take i)) (steps[i]'hi) x0

/-- Concrete Corollary 1: `Nat` linear recurrence `x_{i+1} = a_i * x_i + b_i`. -/
theorem nat_linear_recurrence_blelloch_sound (d : Nat) (x0 : Nat)
    (steps : List (Affine Nat)) (hle : steps.length ≤ 2 ^ d) :
    blellochRecurrenceInclPadded NatSemiring d x0 steps =
      evalRecurrenceIncl NatSemiring x0 steps :=
  blellochRecurrenceInclPadded_eq_seq NatSemiring d x0 steps hle

/-- Concrete Corollary 2: `Int` signed linear recurrence `x_{i+1} = a_i * x_i + b_i`. -/
theorem int_linear_recurrence_blelloch_sound (d : Nat) (x0 : Int)
    (steps : List (Affine Int)) (hle : steps.length ≤ 2 ^ d) :
    blellochRecurrenceInclPadded IntSemiring d x0 steps =
      evalRecurrenceIncl IntSemiring x0 steps :=
  blellochRecurrenceInclPadded_eq_seq IntSemiring d x0 steps hle

/-- Concrete Corollary 3: `Bool` carry-lookahead recurrence `c_{i+1} = (p_i && c_i) || g_i`. -/
theorem bool_carry_lookahead_blelloch_sound (d : Nat) (c0 : Bool)
    (pg : List (Affine Bool)) (hle : pg.length ≤ 2 ^ d) :
    blellochRecurrenceInclPadded BoolSemiring d c0 pg =
      evalRecurrenceIncl BoolSemiring c0 pg :=
  blellochRecurrenceInclPadded_eq_seq BoolSemiring d c0 pg hle

/-- Concrete Corollary 4: Tropical min-plus DP recurrence `x_{i+1} = min(a_i + x_i, b_i)`. -/
theorem tropical_minplus_dp_blelloch_sound (d : Nat) (x0 : Option Nat)
    (steps : List (Affine (Option Nat))) (hle : steps.length ≤ 2 ^ d) :
    blellochRecurrenceInclPadded TropicalNatSemiring d x0 steps =
      evalRecurrenceIncl TropicalNatSemiring x0 steps :=
  blellochRecurrenceInclPadded_eq_seq TropicalNatSemiring d x0 steps hle

/-! ============================================================================
    SECTION 7: MASTER SOUNDNESS THEOREM
    ============================================================================ -/

/-- Master Soundness Theorem for Distributive Semiring Parallel Prefix Scan
    (Blelloch Upsweep/Downsweep):
    For any distributive semiring `S : Semiring R`, initial state `x0 : R`,
    power-of-two depth `d : Nat`, tree `t : BTree (Affine R) d`, and arbitrary-length
    recurrence list `steps : List (Affine R)` with `steps.length ≤ 2 ^ d`:
      (1) Tree-level Blelloch exclusive recurrence equals sequential exclusive recurrence;
      (2) Tree-level Blelloch inclusive recurrence equals sequential inclusive recurrence;
      (3) Padded arbitrary-length Blelloch exclusive recurrence equals sequential;
      (4) Padded arbitrary-length Blelloch inclusive recurrence equals sequential;
      (5) Upsweep root total evaluates at `x0` to exact sequential final state `evalRecurrenceFinal`;
      (6) Total parallel work is `2 * (2 ^ d - 1)` and total parallel span is `2 * d`. -/
theorem distributive_semiring_blelloch_prefix_scan_sound
    {R : Type u} (S : Semiring R) (d : Nat) (x0 : R)
    (t : BTree (Affine R) d)
    (steps : List (Affine R)) (hle : steps.length ≤ 2 ^ d) :
    (blellochRecurrenceExclTree S x0 t).toList = evalRecurrenceExcl S x0 t.toList ∧
    (blellochRecurrenceInclTree S x0 t).toList = evalRecurrenceIncl S x0 t.toList ∧
    blellochRecurrenceExclPadded S d x0 steps = evalRecurrenceExcl S x0 steps ∧
    blellochRecurrenceInclPadded S d x0 steps = evalRecurrenceIncl S x0 steps ∧
    ((blellochUpsweep (affineMonoid S) t).total).eval S x0 =
      evalRecurrenceFinal S x0 t.toList ∧
    upsweepWork t + downsweepWork (blellochUpsweep (affineMonoid S) t) = 2 * (2 ^ d - 1) ∧
    upsweepSpan t + downsweepSpan (blellochUpsweep (affineMonoid S) t) = 2 * d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact blellochRecurrenceExclTree_eq_seq S x0 t
  · exact blellochRecurrenceInclTree_eq_seq S x0 t
  · exact blellochRecurrenceExclPadded_eq_seq S d x0 steps hle
  · exact blellochRecurrenceInclPadded_eq_seq S d x0 steps hle
  · rw [blellochUpsweep_total (affineMonoid S) t]
    exact evalRecurrenceFinal_eq_monoidProd S x0 t.toList
  · exact blellochTotalWork_eq (affineMonoid S) t
  · exact blellochTotalSpan_eq (affineMonoid S) t

/-! ============================================================================
    SECTION 8: FIVE NEGATIVE-CONTROL COUNTEREXAMPLE / REFUTATION THEOREMS
    ============================================================================ -/

/-- Negative Control 1: Distributivity is strictly necessary.
    Consider the shifted addition `add' x y = x + y + 1` paired with standard `Nat.mul`:
    `add'` is associative and commutative, and `mul` is associative, but `mul` does NOT
    left-distribute over `add'`. Consequently, the affine composition rule
    `⟨a2 * a1, add' (a2 * b1) b2⟩` FAILS the recurrence homomorphism law! -/
def nonDistribAdd (x y : Nat) : Nat := x + y + 1

def nonDistribEval (t : Affine Nat) (x : Nat) : Nat :=
  nonDistribAdd (t.a * x) t.b

def nonDistribComp (first second : Affine Nat) : Affine Nat :=
  ⟨second.a * first.a, nonDistribAdd (second.a * first.b) second.b⟩

theorem neg_ctrl_1_non_distributive_breaks_affine_homomorphism :
    ∃ (f g : Affine Nat) (x : Nat),
      nonDistribEval (nonDistribComp f g) x ≠ nonDistribEval g (nonDistribEval f x) := by
  refine ⟨⟨1, 1⟩, ⟨2, 0⟩, 0, ?_⟩
  -- LHS: comp = ⟨2, (2*1 + 0 + 1)⟩ = ⟨2, 3⟩, eval at 0 = (2*0) + 3 + 1 = 4
  -- RHS: eval f 0 = (1*0) + 1 + 1 = 2, eval g 2 = (2*2) + 0 + 1 = 5
  decide

/-- Negative Control 2: Associativity is strictly necessary for Blelloch scan.
    Using raw (non-associative) integer subtraction `Int.sub` with seed `0` in the
    exact Blelloch upsweep/downsweep recursion on `[10, 3, 2, 1]` yields a different
    exclusive scan result than the sequential left-to-right scan. -/
def rawUpsweep (op : α → α → α) : BTree α d → UpTree α d
  | .leaf x => .leaf x
  | .node l r =>
    let ul := rawUpsweep op l
    let ur := rawUpsweep op r
    .node (op ul.total ur.total) ul ur

def rawDownsweep (op : α → α → α) (carry : α) : UpTree α d → BTree α d
  | .leaf _ => .leaf carry
  | .node _ ul ur =>
    .node (rawDownsweep op carry ul) (rawDownsweep op (op carry ul.total) ur)

def rawSeqExclScan (op : α → α → α) (acc : α) : List α → List α
  | [] => []
  | x :: xs => acc :: rawSeqExclScan op (op acc x) xs

def subCounterexampleTree : BTree Int 2 :=
  .node (.node (.leaf 10) (.leaf 3)) (.node (.leaf 2) (.leaf 1))

theorem neg_ctrl_2_non_associative_op_blelloch_diverges :
    (rawDownsweep Int.sub 0 (rawUpsweep Int.sub subCounterexampleTree)).toList ≠
      rawSeqExclScan Int.sub 0 subCounterexampleTree.toList := by
  -- Blelloch downsweep right-subtree carry uses `0 - (10 - 3) = -7`,
  -- whereas sequential left-to-right uses `(0 - 10) - 3 = -13`.
  decide

/-- Negative Control 3: Omitting the Blelloch root-zeroing step corrupts the scan.
    A classic Blelloch implementation bug is seeding `blellochDownsweep` with the
    upsweep root total `u.total` instead of the monoid identity `M.e`.
    On `[1, 2, 3, 4]` under `NatSemiring.addMonoid`, this disagrees with `seqExclScan`. -/
def natAddTree4 : BTree Nat 2 :=
  .node (.node (.leaf 1) (.leaf 2)) (.node (.leaf 3) (.leaf 4))

theorem neg_ctrl_3_omitted_root_identity_reset_corrupts_scan :
    let M := NatSemiring.addMonoid
    let u := blellochUpsweep M natAddTree4
    (blellochDownsweep M u.total u).toList ≠ seqExclScan M natAddTree4.toList := by
  -- Buggy output: [10, 11, 13, 16]; true exclusive scan: [0, 1, 3, 6].
  decide

/-- Negative Control 4: Padding with a non-identity element corrupts upsweep total reduction.
    Padding `[10, 20, 30]` to length `4` with `1` instead of `0` under `Nat` addition
    changes the upsweep total from `60` to `61`. -/
def badPadTree : BTree Nat 2 :=
  .node (.node (.leaf 10) (.leaf 20)) (.node (.leaf 30) (.leaf 1))

theorem neg_ctrl_4_non_identity_padding_corrupts_total :
    let M := NatSemiring.addMonoid
    (blellochUpsweep M badPadTree).total ≠ monoidProd M [10, 20, 30] := by
  -- Upsweep total is 61, whereas true total of [10, 20, 30] is 60.
  decide

/-- Negative Control 5: Reversed affine composition order breaks non-commutative recurrences.
    Even in a commutative semiring (`NatSemiring`), the affine monoid `affineMonoid` is
    NON-COMMUTATIVE! Swapping the operand order in `seqComp` produces the wrong recurrence
    state on `[(2, 1), (3, 4)]` with `x0 = 5`. -/
theorem neg_ctrl_5_reversed_affine_comp_order_breaks_recurrence :
    let f : Affine Nat := ⟨2, 1⟩
    let g : Affine Nat := ⟨3, 4⟩
    (Affine.seqComp NatSemiring g f).eval NatSemiring 5 ≠
      evalRecurrenceFinal NatSemiring 5 [f, g] := by
  -- Reversed: f(g(5)) = 2*(3*5 + 4) + 1 = 39; True: g(f(5)) = 3*(2*5 + 1) + 4 = 37.
  decide

/-! ============================================================================
    SECTION 9: ZERO-TRUST KERNEL AXIOM AUDIT
    ============================================================================ -/

#print axioms ZedVerify.DistributiveSemiringPrefixScanSound.distributive_semiring_blelloch_prefix_scan_sound

end ZedVerify.DistributiveSemiringPrefixScanSound
