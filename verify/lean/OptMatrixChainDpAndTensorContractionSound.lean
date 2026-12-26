/-
  Wave 64 — Optimality of O(n^3) Matrix-Chain Parenthesization DP and Exact
  Ring-Associative Equivalence of 50-Matrix Chunked Linear-Time Reassociation
  for Tensor/Matrix Contractions
  (`verify/lean/OptMatrixChainDpAndTensorContractionSound.lean`).

  NOTE ON SCOPE:
  This file is a mechanized, zero-trust Lean 4.36 formal soundness proof covering
  both the pure-Zed matrix-chain DP stdlib (`zed/lib/linalg/matrix_chain_dp*.zed`,
  `zed/lib/math/matrix_chain.zed`) and compiler tensor/matrix contraction
  reassociation passes:

    1. Algebraic Semiring / Ring Matrix & Tensor Contraction Foundation:
       - Exact unital semirings (`ExactSemiring`) and rings (`ExactRing`), with
         verified instances for `Nat`, `Int`, modular rings `ZMod (m + 1)`, and
         `BoolSemiring`.
       - Finite indexed sums (`finSum`) with congruence, zero-collapse,
         additivity, left/right distributivity, Fubini double-sum interchange
         (`finSum_swap`), Kronecker delta collapse, and block-partition split.
       - Dependently-typed dense matrices (`DMat R r c`), row-major flat array
         bridge (`FlatMat R`), batched rank-3 tensors (`Tensor3 R b m n`), and
         Tucker rank-3 mode-1/mode-2 contractions with full associativity,
         identity, zero, distributivity, and mode-commutation theorems.

    2. Universal Ring-Associative Equivalence of Matrix & Tensor Parenthesizations:
       - Dependently-typed full binary parenthesization trees (`ParenTree lo hi`),
         scalar multiplication cost (`mulCost`), GEMM FLOP cost (`flopCost = 2 * mulCost`),
         leaf/internal-node counting, and left-to-right / right-to-left baselines.
       - Universal Parenthesization Equivalence (`evalTree_equiv`): ANY two valid
         parenthesizations `t1 t2 : ParenTree lo hi` over ANY `ExactSemiring R`
         (hence every `ExactRing R`, `Int`, `ZMod`, etc.) evaluate to the exact
         same matrix (`evalTree d mats t1 = evalTree d mats t2`) and the exact
         same batched rank-3 tensor (`evalTensorTree_equiv`).

    3. Global Optimality & Leftmost Tie-Breaking of Exact O(n^3) Matrix-Chain DP:
       - Total well-founded functional interval DP (`dpCost`, `dpBestSplit`, `dpTree`)
         matching the exact recurrence:
           `m[i, i] = 0`
           `m[i, j] = min_{i <= k < j} (m[i, k] + m[k + 1, j] + d[i] * d[k + 1] * d[j + 1])`.
       - Exact cost realization (`mulCost_dpTree_eq_dpCost`), Bellman lower bound
         (`dpCost_le_split`), Global Optimality (`dpTree_global_optimal`), FLOP
         optimality (`dpTree_flop_optimal`), LTR/RTL dominance, dimension
         monotonicity, positive-dimension strict lower bound, and leftmost
         tie-breaking uniqueness (`dpBestSplit_leftmost`).

    4. Bottom-Up Tabular O(n^3) DP Equivalence & Exact Complexity Identity:
       - Concrete bottom-up interval DP table builder (`buildDpTable`) matching
         `mc_dp_exact_core` in `zed/lib/linalg/matrix_chain_dp_helpers.zed`.
       - Full soundness & completeness (`buildDpTable_cost_eq`, `buildDpTable_split_eq`).
       - Exact tetrahedral inner-loop iteration count identity:
           `6 * dpInnerIterations n = n * (n - 1) * (n + 1)`
         yielding `dpInnerIterations 50 = 20825` and `dpInnerIterations n <= n^3`.

    5. 50-Matrix Chunked Linear-Time Reassociation (`MC_EXACT_LIMIT = 50`):
       - Single-pass windowed chunked DP (`chunkedWindowTree`), multi-level
         hierarchical chunked DP (`hierChunkTree`, matching `mc_build_tree_chunked_core`),
         and LTR/RTL-guarded chunked planning (`guardedChunkedTree`, matching
         `zed/lib/math/matrix_chain.zed`).
       - Exact ring-associative equivalence for all three strategies on arbitrary
         chain lengths `n >= 1`.
       - Exact-mode agreement (`n <= 50` yields globally optimal `dpTree`).
       - Linear `O(n)` work bounds:
           - Single-pass chunked DP: `chunkedDpOps n W <= n * W * W`
             (and `chunkedDpOps n 50 <= 417 * n`).
           - Multi-level hierarchical chunked DP: `hierDpOps n W <= 2 * n * W * W`.
       - Guaranteed cost dominance over both LTR and RTL baselines for
         `guardedChunkedTree`.

    6. Post-Order `EvalPlan` Compilation, Stack-Machine Execution & `MatIR` Optimizer:
       - Linear post-order instruction emission (`compilePostOrder`), exact step
         count (`n - 1`) and cost accounting, and stack-machine execution
         soundness (`execEvalPlan_compilePostOrder`).
       - Compiler IR (`MatIR`) chain flattening, 50-matrix-bounded reassociation,
         and semantic preservation (`evalMatIR_optimize`).

    7. Concrete Positive Witness Suite (CLRS 6-matrix chain, exhaustive 5 Catalan
       trees on 4 matrices, 50/51-matrix chunk boundary) and Negative Controls
       (non-associative rounded arithmetic CE1, LTR 10x sub-optimality CE2,
       chunk-boundary sub-optimality CE3).

    8. Unified Master Soundness Theorem
       (`w64_opt_matrix_chain_dp_and_tensor_contraction_master_sound`).

  Zero external dependencies (pure Lean 4 `Init` only; zero Mathlib imports).
  Zero trust assumptions: zero `sorry`, zero `admit`, zero `axiom`, zero
  `native_decide`, zero `unsafe`, zero `partial`, zero warnings.
-/

namespace OptMatrixChainDpAndTensorContractionSound

-- ============================================================================
-- Section 1: Algebraic Semiring / Ring Hierarchy & Finite Sums
-- ============================================================================

/-- An associative unital semiring with absorbing zero and bilateral
    distributivity. Every associative unital ring is an `ExactSemiring`. -/
class ExactSemiring (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_zero : ∀ a : R, add a zero = a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  mul_one : ∀ a : R, mul a one = a
  zero_mul : ∀ a : R, mul zero a = zero
  mul_zero : ∀ a : R, mul a zero = zero
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)

/-- A commutative semiring (used for matrix transpose anti-homomorphism). -/
class CommExactSemiring (R : Type) extends ExactSemiring R where
  mul_comm : ∀ a b : R, mul a b = mul b a

/-- An associative unital ring extending `ExactSemiring` with additive inverses. -/
class ExactRing (R : Type) extends ExactSemiring R where
  neg : R → R
  add_left_neg : ∀ a : R, add (neg a) a = zero

/-- A commutative associative unital ring. -/
class CommExactRing (R : Type) extends ExactRing R where
  mul_comm : ∀ a b : R, mul a b = mul b a

theorem ExactRing.add_right_neg {R : Type} [ExactRing R] (a : R) :
    ExactSemiring.add a (ExactRing.neg a) = ExactSemiring.zero := by
  rw [ExactSemiring.add_comm]
  exact ExactRing.add_left_neg a

-- Verified instances: Nat, Int, ZMod (m + 1), BoolSemiring

instance instCommExactSemiringNat : CommExactSemiring Nat where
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
  left_distrib := Nat.left_distrib
  right_distrib := Nat.right_distrib
  mul_comm := Nat.mul_comm

instance instCommExactRingInt : CommExactRing Int where
  zero := 0
  one := 1
  add := Int.add
  mul := Int.mul
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  mul_comm := Int.mul_comm

/-- Modular residue ring `Z / (m + 1) Z` modeling fixed-width wrapping integer
    rings (e.g., `m + 1 = 2^64` for 64-bit wrapping `i64`/`u64` arithmetic). -/
structure ZMod (m : Nat) where
  val : Nat
  isLt : val < m + 1
  deriving DecidableEq

namespace ZMod

def ofNat (m : Nat) (x : Nat) : ZMod m :=
  ⟨x % (m + 1), Nat.mod_lt x (Nat.succ_pos m)⟩

def zero (m : Nat) : ZMod m := ofNat m 0
def one (m : Nat) : ZMod m := ofNat m 1

def add {m : Nat} (a b : ZMod m) : ZMod m :=
  ofNat m (a.val + b.val)

def mul {m : Nat} (a b : ZMod m) : ZMod m :=
  ofNat m (a.val * b.val)

def neg {m : Nat} (a : ZMod m) : ZMod m :=
  ofNat m ((m + 1) - a.val)

theorem ext {m : Nat} {a b : ZMod m} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  simp only at h
  subst h
  rfl

theorem add_assoc {m : Nat} (a b c : ZMod m) : add (add a b) c = add a (add b c) := by
  apply ext
  simp only [add, ofNat]
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem add_comm {m : Nat} (a b : ZMod m) : add a b = add b a := by
  apply ext
  simp only [add, ofNat]
  rw [Nat.add_comm]

theorem zero_add {m : Nat} (a : ZMod m) : add (zero m) a = a := by
  apply ext
  simp only [add, zero, ofNat, Nat.zero_mod, Nat.zero_add]
  exact Nat.mod_eq_of_lt a.isLt

theorem add_zero {m : Nat} (a : ZMod m) : add a (zero m) = a := by
  rw [add_comm]
  exact zero_add a

theorem add_left_neg {m : Nat} (a : ZMod m) : add (neg a) a = zero m := by
  apply ext
  simp only [add, neg, zero, ofNat, Nat.zero_mod]
  rw [Nat.mod_add_mod]
  have hle : a.val ≤ m + 1 := Nat.le_of_lt a.isLt
  rw [Nat.sub_add_cancel hle, Nat.mod_self]

theorem mul_assoc {m : Nat} (a b c : ZMod m) : mul (mul a b) c = mul a (mul b c) := by
  apply ext
  simp only [mul, ofNat]
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem mul_comm {m : Nat} (a b : ZMod m) : mul a b = mul b a := by
  apply ext
  simp only [mul, ofNat]
  rw [Nat.mul_comm]

theorem one_mul {m : Nat} (a : ZMod m) : mul (one m) a = a := by
  apply ext
  simp only [mul, one, ofNat]
  rw [Nat.mod_mul_mod, Nat.one_mul]
  exact Nat.mod_eq_of_lt a.isLt

theorem mul_one {m : Nat} (a : ZMod m) : mul a (one m) = a := by
  rw [mul_comm]
  exact one_mul a

theorem zero_mul {m : Nat} (a : ZMod m) : mul (zero m) a = zero m := by
  apply ext
  simp only [mul, zero, ofNat, Nat.zero_mod, Nat.zero_mul]

theorem mul_zero {m : Nat} (a : ZMod m) : mul a (zero m) = zero m := by
  rw [mul_comm]
  exact zero_mul a

theorem left_distrib {m : Nat} (a b c : ZMod m) :
    mul a (add b c) = add (mul a b) (mul a c) := by
  apply ext
  simp only [mul, add, ofNat]
  rw [Nat.mul_mod_mod, Nat.left_distrib, Nat.mod_add_mod, Nat.add_mod_mod]

theorem right_distrib {m : Nat} (a b c : ZMod m) :
    mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

end ZMod

instance instCommExactRingZMod (m : Nat) : CommExactRing (ZMod m) where
  zero := ZMod.zero m
  one := ZMod.one m
  add := ZMod.add
  mul := ZMod.mul
  neg := ZMod.neg
  add_assoc := ZMod.add_assoc
  add_comm := ZMod.add_comm
  zero_add := ZMod.zero_add
  add_zero := ZMod.add_zero
  add_left_neg := ZMod.add_left_neg
  mul_assoc := ZMod.mul_assoc
  one_mul := ZMod.one_mul
  mul_one := ZMod.mul_one
  zero_mul := ZMod.zero_mul
  mul_zero := ZMod.mul_zero
  left_distrib := ZMod.left_distrib
  right_distrib := ZMod.right_distrib
  mul_comm := ZMod.mul_comm

/-- Boolean reachability semiring `(Bool, false, true, ||, &&)`. -/
structure BoolSemiring where
  val : Bool
  deriving DecidableEq

instance instCommExactSemiringBool : CommExactSemiring BoolSemiring where
  zero := ⟨false⟩
  one := ⟨true⟩
  add a b := ⟨a.val || b.val⟩
  mul a b := ⟨a.val && b.val⟩
  add_assoc := by intro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> rfl
  zero_add := by intro ⟨a⟩; cases a <;> rfl
  add_zero := by intro ⟨a⟩; cases a <;> rfl
  mul_assoc := by intro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro ⟨a⟩; cases a <;> rfl
  mul_one := by intro ⟨a⟩; cases a <;> rfl
  zero_mul := by intro ⟨a⟩; cases a <;> rfl
  mul_zero := by intro ⟨a⟩; cases a <;> rfl
  left_distrib := by intro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  right_distrib := by intro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> rfl

-- ----------------------------------------------------------------------------
-- Finite Indexed Sums (`finSum`) over any `ExactSemiring`
-- ----------------------------------------------------------------------------

/-- Finite sum `∑_{i : Fin n} f i` over an `ExactSemiring R`. -/
def finSum {R : Type} [ExactSemiring R] : (n : Nat) → (Fin n → R) → R
  | 0, _ => ExactSemiring.zero
  | n + 1, f =>
      ExactSemiring.add
        (finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨n, Nat.lt_succ_self n⟩)

theorem finSum_zero {R : Type} [ExactSemiring R] (f : Fin 0 → R) :
    finSum 0 f = ExactSemiring.zero := rfl

theorem finSum_succ {R : Type} [ExactSemiring R] (n : Nat) (f : Fin (n + 1) → R) :
    finSum (n + 1) f =
      ExactSemiring.add
        (finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨n, Nat.lt_succ_self n⟩) := rfl

theorem finSum_congr {R : Type} [ExactSemiring R] {n : Nat} {f g : Fin n → R}
    (h : ∀ i : Fin n, f i = g i) : finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum_succ]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

theorem finSum_zero_fun {R : Type} [ExactSemiring R] (n : Nat) :
    finSum n (fun _ => (ExactSemiring.zero : R)) = ExactSemiring.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum_succ]
    rw [ih, ExactSemiring.zero_add]

theorem finSum_add {R : Type} [ExactSemiring R] (n : Nat) (f g : Fin n → R) :
    finSum n (fun i => ExactSemiring.add (f i) (g i)) =
      ExactSemiring.add (finSum n f) (finSum n g) := by
  induction n with
  | zero =>
    simp only [finSum_zero]
    exact (ExactSemiring.zero_add ExactSemiring.zero).symm
  | succ n ih =>
    simp only [finSum_succ]
    rw [ih]
    -- ((A + B) + (C + D)) = ((A + C) + (B + D))
    have hswap : ∀ a b c d : R,
        ExactSemiring.add (ExactSemiring.add a b) (ExactSemiring.add c d) =
        ExactSemiring.add (ExactSemiring.add a c) (ExactSemiring.add b d) := by
      intro a b c d
      rw [ExactSemiring.add_assoc a b (ExactSemiring.add c d),
          ← ExactSemiring.add_assoc b c d,
          ExactSemiring.add_comm b c,
          ExactSemiring.add_assoc c b d,
          ← ExactSemiring.add_assoc a c (ExactSemiring.add b d)]
    exact hswap _ _ _ _

theorem finSum_mul_left {R : Type} [ExactSemiring R] (n : Nat) (c : R) (f : Fin n → R) :
    ExactSemiring.mul c (finSum n f) = finSum n (fun i => ExactSemiring.mul c (f i)) := by
  induction n with
  | zero =>
    simp only [finSum_zero]
    exact ExactSemiring.mul_zero c
  | succ n ih =>
    simp only [finSum_succ]
    rw [ExactSemiring.left_distrib, ih]

theorem finSum_mul_right {R : Type} [ExactSemiring R] (n : Nat) (f : Fin n → R) (c : R) :
    ExactSemiring.mul (finSum n f) c = finSum n (fun i => ExactSemiring.mul (f i) c) := by
  induction n with
  | zero =>
    simp only [finSum_zero]
    exact ExactSemiring.zero_mul c
  | succ n ih =>
    simp only [finSum_succ]
    rw [ExactSemiring.right_distrib, ih]

/-- Fubini double-sum interchange theorem over any `ExactSemiring`. -/
theorem finSum_swap {R : Type} [ExactSemiring R] (m n : Nat) (f : Fin m → Fin n → R) :
    finSum m (fun i => finSum n (fun j => f i j)) =
      finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum_zero]
    exact (finSum_zero_fun n).symm
  | succ m ih =>
    simp only [finSum_succ]
    rw [ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)]
    exact (finSum_add n _ _).symm

/-- Kronecker delta collapse on the left: summing `if i = k then f i else 0`
    extracts `f k`. -/
theorem finSum_ite_eq {R : Type} [ExactSemiring R] (n : Nat) (k : Fin n) (f : Fin n → R) :
    finSum n (fun i => if i = k then f i else ExactSemiring.zero) = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSum_succ]
    by_cases hkn : k.val = n
    · have hk_eq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hkn
      subst hk_eq
      have hzero :
          finSum n (fun i : Fin n =>
            if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩
            then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
            else ExactSemiring.zero) = ExactSemiring.zero := by
        rw [finSum_congr (g := fun _ => ExactSemiring.zero)]
        · exact finSum_zero_fun n
        · intro i
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
            intro heq
            have : i.val = n := congrArg Fin.val heq
            exact Nat.ne_of_lt i.isLt this
          simp [hne]
      rw [hzero, ExactSemiring.zero_add]
      simp
    · have hk_lt : k.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hkn
      let k' : Fin n := ⟨k.val, hk_lt⟩
      have hne_top : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k := by
        intro heq
        exact hkn (congrArg Fin.val heq).symm
      simp only [hne_top, ↓reduceIte, ExactSemiring.add_zero]
      have hcongr :
          finSum n (fun i : Fin n =>
            if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = k
            then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
            else ExactSemiring.zero) =
          finSum n (fun i : Fin n =>
            if i = k' then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else ExactSemiring.zero) := by
        apply finSum_congr
        intro i
        have hiff : ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = k) ↔ (i = k') := by
          constructor
          · intro heq
            have hv : i.val = k.val := congrArg Fin.val heq
            exact Fin.ext hv
          · intro heq
            have hv : i.val = k.val := congrArg Fin.val heq
            exact Fin.ext hv
        by_cases h : i = k'
        · subst h
          have h1 : (⟨k'.val, Nat.lt_succ_of_lt k'.isLt⟩ : Fin (n + 1)) = k := Fin.ext rfl
          simp [h1]
        · have h1 : ¬ ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = k) := fun h' => h (hiff.mp h')
          simp only [h1, h, ↓reduceIte]
      rw [hcongr, ih k' (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

/-- Block-partition splitting of a finite sum of length `a + b`. -/
theorem finSum_split {R : Type} [ExactSemiring R] (a b : Nat) (f : Fin (a + b) → R) :
    finSum (a + b) f =
      ExactSemiring.add
        (finSum a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩))
        (finSum b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, finSum_zero, ExactSemiring.add_zero]
    apply finSum_congr
    intro i
    rfl
  | succ b ih =>
    have hsucc : a + (b + 1) = (a + b) + 1 := (Nat.add_assoc a b 1).symm
    simp only [Nat.add_succ, finSum_succ]
    rw [ih (fun k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩), ExactSemiring.add_assoc]

-- ============================================================================
-- Section 2: Dense Matrix Algebra, Row-Major Flat Bridge & Rank-3 Tensors
-- ============================================================================

/-- Dependently-typed dense `r × c` matrix over `R`. -/
abbrev DMat (R : Type) (r c : Nat) := Fin r → Fin c → R

/-- Zero matrix of shape `r × c`. -/
def dMatZero {R : Type} [ExactSemiring R] (r c : Nat) : DMat R r c :=
  fun _ _ => ExactSemiring.zero

/-- Identity matrix of shape `n × n`. -/
def dMatId {R : Type} [ExactSemiring R] (n : Nat) : DMat R n n :=
  fun i j => if i = j then ExactSemiring.one else ExactSemiring.zero

/-- Matrix addition. -/
def dMatAdd {R : Type} [ExactSemiring R] {r c : Nat}
    (A B : DMat R r c) : DMat R r c :=
  fun i j => ExactSemiring.add (A i j) (B i j)

/-- Exact dense matrix multiplication `A (m × k) * B (k × n) -> (m × n)`. -/
def dMatMul {R : Type} [ExactSemiring R] {m k n : Nat}
    (A : DMat R m k) (B : DMat R k n) : DMat R m n :=
  fun i j => finSum k (fun t => ExactSemiring.mul (A i t) (B t j))

/-- Matrix transpose `(r × c) -> (c × r)`. -/
def dMatTranspose {R : Type} {r c : Nat} (A : DMat R r c) : DMat R c r :=
  fun i j => A j i

/-- Core Matrix Multiplication Associativity over ANY `ExactSemiring R`.
    This is the algebraic foundation for all matrix-chain and tensor-contraction
    reassociation optimizations. -/
theorem dMatMul_assoc {R : Type} [ExactSemiring R] {m k p n : Nat}
    (A : DMat R m k) (B : DMat R k p) (C : DMat R p n) :
    dMatMul (dMatMul A B) C = dMatMul A (dMatMul B C) := by
  funext i j
  simp only [dMatMul]
  have h1 :
      finSum p (fun s => ExactSemiring.mul (finSum k (fun t => ExactSemiring.mul (A i t) (B t s))) (C s j)) =
      finSum p (fun s => finSum k (fun t => ExactSemiring.mul (ExactSemiring.mul (A i t) (B t s)) (C s j))) := by
    apply finSum_congr
    intro s
    exact finSum_mul_right k (fun t => ExactSemiring.mul (A i t) (B t s)) (C s j)
  have h2 :
      finSum k (fun t => ExactSemiring.mul (A i t) (finSum p (fun s => ExactSemiring.mul (B t s) (C s j)))) =
      finSum k (fun t => finSum p (fun s => ExactSemiring.mul (A i t) (ExactSemiring.mul (B t s) (C s j)))) := by
    apply finSum_congr
    intro t
    exact finSum_mul_left p (A i t) (fun s => ExactSemiring.mul (B t s) (C s j))
  rw [h1, h2, finSum_swap]
  apply finSum_congr
  intro t
  apply finSum_congr
  intro s
  exact ExactSemiring.mul_assoc (A i t) (B t s) (C s j)

theorem dMatMul_id_left {R : Type} [ExactSemiring R] {m n : Nat} (A : DMat R m n) :
    dMatMul (dMatId m) A = A := by
  funext i j
  simp only [dMatMul, dMatId]
  have hcongr :
      finSum m (fun t => ExactSemiring.mul (if i = t then ExactSemiring.one else ExactSemiring.zero) (A t j)) =
      finSum m (fun t => if t = i then A t j else ExactSemiring.zero) := by
    apply finSum_congr
    intro t
    by_cases h : t = i
    · subst h
      simp [ExactSemiring.one_mul]
    · have hne : i ≠ t := fun heq => h heq.symm
      simp only [hne, h, ↓reduceIte, ExactSemiring.zero_mul]
  rw [hcongr, finSum_ite_eq m i (fun t => A t j)]

theorem dMatMul_id_right {R : Type} [ExactSemiring R] {m n : Nat} (A : DMat R m n) :
    dMatMul A (dMatId n) = A := by
  funext i j
  simp only [dMatMul, dMatId]
  have hcongr :
      finSum n (fun t => ExactSemiring.mul (A i t) (if t = j then ExactSemiring.one else ExactSemiring.zero)) =
      finSum n (fun t => if t = j then A i t else ExactSemiring.zero) := by
    apply finSum_congr
    intro t
    by_cases h : t = j
    · subst h
      simp [ExactSemiring.mul_one]
    · simp only [h, ↓reduceIte, ExactSemiring.mul_zero]
  rw [hcongr, finSum_ite_eq n j (fun t => A i t)]

theorem dMatMul_zero_left {R : Type} [ExactSemiring R] {m k n : Nat} (B : DMat R k n) :
    dMatMul (dMatZero m k) B = dMatZero m n := by
  funext i j
  simp only [dMatMul, dMatZero]
  rw [finSum_congr (g := fun _ => ExactSemiring.zero)]
  · exact finSum_zero_fun k
  · intro t; exact ExactSemiring.zero_mul (B t j)

theorem dMatMul_zero_right {R : Type} [ExactSemiring R] {m k n : Nat} (A : DMat R m k) :
    dMatMul A (dMatZero k n) = dMatZero m n := by
  funext i j
  simp only [dMatMul, dMatZero]
  rw [finSum_congr (g := fun _ => ExactSemiring.zero)]
  · exact finSum_zero_fun k
  · intro t; exact ExactSemiring.mul_zero (A i t)

theorem dMatMul_add_left {R : Type} [ExactSemiring R] {m k n : Nat}
    (A : DMat R m k) (B C : DMat R k n) :
    dMatMul A (dMatAdd B C) = dMatAdd (dMatMul A B) (dMatMul A C) := by
  funext i j
  simp only [dMatMul, dMatAdd]
  rw [← finSum_add]
  apply finSum_congr
  intro t
  exact ExactSemiring.left_distrib (A i t) (B t j) (C t j)

theorem dMatMul_add_right {R : Type} [ExactSemiring R] {m k n : Nat}
    (A B : DMat R m k) (C : DMat R k n) :
    dMatMul (dMatAdd A B) C = dMatAdd (dMatMul A C) (dMatMul B C) := by
  funext i j
  simp only [dMatMul, dMatAdd]
  rw [← finSum_add]
  apply finSum_congr
  intro t
  exact ExactSemiring.right_distrib (A i t) (B i t) (C t j)

theorem dMatTranspose_involutive {R : Type} {r c : Nat} (A : DMat R r c) :
    dMatTranspose (dMatTranspose A) = A := rfl

theorem dMatTranspose_mul {R : Type} [CommExactSemiring R] {m k n : Nat}
    (A : DMat R m k) (B : DMat R k n) :
    dMatTranspose (dMatMul A B) = dMatMul (dMatTranspose B) (dMatTranspose A) := by
  funext i j
  simp only [dMatTranspose, dMatMul]
  apply finSum_congr
  intro t
  exact CommExactSemiring.mul_comm (A j t) (B t i)

-- ----------------------------------------------------------------------------
-- Batched Rank-3 Tensors & Tucker Mode Contractions
-- ----------------------------------------------------------------------------

/-- Rank-3 tensor of shape `b × m × n` (viewed as a batch of `b` matrices of
    shape `m × n`, matching batched GEMM / attention / tensor-chain layers). -/
abbrev Tensor3 (R : Type) (b m n : Nat) := Fin b → DMat R m n

/-- Batched matrix multiplication across batch dimension `b`. -/
def batchedMatMul {R : Type} [ExactSemiring R] {b m k n : Nat}
    (T1 : Tensor3 R b m k) (T2 : Tensor3 R b k n) : Tensor3 R b m n :=
  fun batch => dMatMul (T1 batch) (T2 batch)

theorem batchedMatMul_assoc {R : Type} [ExactSemiring R] {b m k p n : Nat}
    (T1 : Tensor3 R b m k) (T2 : Tensor3 R b k p) (T3 : Tensor3 R b p n) :
    batchedMatMul (batchedMatMul T1 T2) T3 = batchedMatMul T1 (batchedMatMul T2 T3) := by
  funext batch
  exact dMatMul_assoc (T1 batch) (T2 batch) (T3 batch)

/-- Tucker mode-1 contraction `U ×_1 T` multiplying each slice on the left by `U`. -/
def tuckerMode1 {R : Type} [ExactSemiring R] {b m' m n : Nat}
    (U : DMat R m' m) (T : Tensor3 R b m n) : Tensor3 R b m' n :=
  fun batch => dMatMul U (T batch)

/-- Tucker mode-2 contraction `T ×_2 V` multiplying each slice on the right by `V`. -/
def tuckerMode2 {R : Type} [ExactSemiring R] {b m n n' : Nat}
    (T : Tensor3 R b m n) (V : DMat R n n') : Tensor3 R b m n' :=
  fun batch => dMatMul (T batch) V

/-- Mode-1 and mode-2 contractions commute exactly (`(U ×_1 T) ×_2 V = U ×_1 (T ×_2 V)`). -/
theorem tucker_mode1_mode2_comm {R : Type} [ExactSemiring R] {b m' m n n' : Nat}
    (U : DMat R m' m) (T : Tensor3 R b m n) (V : DMat R n n') :
    tuckerMode2 (tuckerMode1 U T) V = tuckerMode1 U (tuckerMode2 T V) := by
  funext batch
  exact dMatMul_assoc U (T batch) V

/-- Sequential mode-1 contractions fuse into a single matrix product. -/
theorem tucker_mode1_compose {R : Type} [ExactSemiring R] {b m'' m' m n : Nat}
    (U2 : DMat R m'' m') (U1 : DMat R m' m) (T : Tensor3 R b m n) :
    tuckerMode1 U2 (tuckerMode1 U1 T) = tuckerMode1 (dMatMul U2 U1) T := by
  funext batch
  exact (dMatMul_assoc U2 U1 (T batch)).symm

/-- Sequential mode-2 contractions fuse into a single matrix product. -/
theorem tucker_mode2_compose {R : Type} [ExactSemiring R] {b m n n' n'' : Nat}
    (T : Tensor3 R b m n) (V1 : DMat R n n') (V2 : DMat R n' n'') :
    tuckerMode2 (tuckerMode2 T V1) V2 = tuckerMode2 T (dMatMul V1 V2) := by
  funext batch
  exact dMatMul_assoc (T batch) V1 V2

-- ----------------------------------------------------------------------------
-- Row-Major Flat Array Bridge (`FlatMat`, matching Zed's `IntMat`)
-- ----------------------------------------------------------------------------

/-- Row-major flat matrix index bound: `i < r ∧ j < c → i * c + j < r * c`. -/
theorem rowMajor_lt {r c i j : Nat} (hi : i < r) (hj : j < c) :
    i * c + j < r * c := by
  have h1 : i * c + j < i * c + c := Nat.add_lt_add_left hj (i * c)
  have h2 : i * c + c = (i + 1) * c := (Nat.succ_mul i c).symm
  have h3 : (i + 1) * c ≤ r * c := Nat.mul_le_mul_right c hi
  exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3

/-- Flat row-major dense matrix matching Zed's `IntMat { rows, cols, data }`. -/
structure FlatMat (R : Type) where
  rows : Nat
  cols : Nat
  data : Array R
  hlen : data.size = rows * cols

def FlatMat.toDMat {R : Type} (M : FlatMat R) : DMat R M.rows M.cols :=
  fun i j => M.data[i.val * M.cols + j.val]'(M.hlen ▸ rowMajor_lt i.isLt j.isLt)

/-- Row-major flat multiplication matching `mul_flat_i64` in `matrix_chain_core.zed`. -/
def FlatMat.mul {R : Type} [ExactSemiring R] (A B : FlatMat R) (h : A.cols = B.rows) :
    FlatMat R :=
  { rows := A.rows
    cols := B.cols
    data := Array.ofFn (n := A.rows * B.cols) fun idx =>
      if hbc : B.cols = 0 then
        ExactSemiring.zero
      else
        let r := idx.val / B.cols
        let c := idx.val % B.cols
        have hr : r < A.rows := by
          have hpos : 0 < B.cols := Nat.pos_of_ne_zero hbc
          exact (Nat.div_lt_iff_lt_mul hpos).mpr idx.isLt
        have hc : c < B.cols := Nat.mod_lt idx.val (Nat.pos_of_ne_zero hbc)
        finSum A.cols fun t =>
          ExactSemiring.mul
            (A.data[r * A.cols + t.val]'(A.hlen ▸ rowMajor_lt hr t.isLt))
            (B.data[t.val * B.cols + c]'(B.hlen ▸ rowMajor_lt (h ▸ t.isLt) hc))
    hlen := by simp }

/-- Exact equivalence between flat row-major multiplication and `dMatMul`. -/
theorem FlatMat.toDMat_mul {R : Type} [ExactSemiring R]
    (A B : FlatMat R) (h : A.cols = B.rows) :
    (A.mul B h).toDMat = dMatMul A.toDMat (h ▸ B.toDMat) := by
  cases A with
  | mk ar ac ad ah =>
    cases B with
    | mk br bc bd bh =>
      simp only at h
      subst h
      funext i j
      simp only [FlatMat.toDMat, FlatMat.mul, dMatMul]
      have hbc : bc ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt)
      have hj_lt : j.val < bc := j.isLt
      simp only [Array.getElem_ofFn, hbc, ↓reduceDIte]
      have hdiv : (i.val * bc + j.val) / bc = i.val := by
        rw [Nat.mul_comm i.val bc, Nat.mul_add_div (Nat.pos_of_ne_zero hbc),
            Nat.div_eq_of_lt hj_lt, Nat.add_zero]
      have hmod : (i.val * bc + j.val) % bc = j.val := by
        rw [Nat.mul_comm i.val bc, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
      apply finSum_congr
      intro t
      simp only [hdiv, hmod]

-- ============================================================================
-- Section 3: Full Parenthesization Trees (`ParenTree`), Cost Model, and
--            Universal Ring-Associative Equivalence
-- ============================================================================

/-- Dependently-typed full binary parenthesization tree covering contiguous
    matrix indices `[lo, hi]` (`lo <= hi`). -/
inductive ParenTree : Nat → Nat → Type where
  | leaf (i : Nat) : ParenTree i i
  | node {lo k hi : Nat} (hk_lo : lo ≤ k) (hk_hi : k < hi)
      (l : ParenTree lo k) (r : ParenTree (k + 1) hi) : ParenTree lo hi

theorem parenTree_le {lo hi : Nat} (t : ParenTree lo hi) : lo ≤ hi := by
  induction t with
  | leaf i => exact Nat.le_refl i
  | node hk_lo hk_hi _ _ => exact Nat.le_trans hk_lo (Nat.le_of_lt hk_hi)

/-- Exact scalar multiplication count (`mul_ops`) of a parenthesization tree
    given dimension function `d : Nat -> Nat` where matrix `i` has shape
    `d i × d (i + 1)`. -/
def mulCost (d : Nat → Nat) : {lo hi : Nat} → ParenTree lo hi → Nat
  | _, _, .leaf _ => 0
  | lo, hi, .node (k := k) _ _ l r =>
      mulCost d l + mulCost d r + d lo * d (k + 1) * d (hi + 1)

/-- Standard GEMM FLOP count (`2 * mul_ops`, matching `MC_GEMM_FLOPS_PER_MAC = 2`). -/
def flopCost (d : Nat → Nat) {lo hi : Nat} (t : ParenTree lo hi) : Nat :=
  2 * mulCost d t

theorem flopCost_eq_two_mul (d : Nat → Nat) {lo hi : Nat} (t : ParenTree lo hi) :
    flopCost d t = 2 * mulCost d t := rfl

/-- Number of leaves (input matrices) in a `ParenTree`. -/
def leafCount : {lo hi : Nat} → ParenTree lo hi → Nat
  | _, _, .leaf _ => 1
  | _, _, .node _ _ l r => leafCount l + leafCount r

/-- Number of internal multiplication nodes in a `ParenTree`. -/
def internalCount : {lo hi : Nat} → ParenTree lo hi → Nat
  | _, _, .leaf _ => 0
  | _, _, .node _ _ l r => internalCount l + internalCount r + 1

theorem leafCount_eq {lo hi : Nat} (t : ParenTree lo hi) :
    leafCount t = hi - lo + 1 := by
  induction t with
  | leaf i => simp [leafCount]
  | @node lo k hi hk_lo hk_hi l r ihl ihr =>
    simp only [leafCount, ihl, ihr]
    omega

theorem internalCount_eq {lo hi : Nat} (t : ParenTree lo hi) :
    internalCount t = hi - lo := by
  induction t with
  | leaf i => simp [internalCount]
  | @node lo k hi hk_lo hk_hi l r ihl ihr =>
    simp only [internalCount, ihl, ihr]
    omega

/-- Monotonicity of `mulCost` with respect to dimension functions. -/
theorem mulCost_mono {d1 d2 : Nat → Nat} (hle : ∀ i, d1 i ≤ d2 i)
    {lo hi : Nat} (t : ParenTree lo hi) :
    mulCost d1 t ≤ mulCost d2 t := by
  induction t with
  | leaf _ => exact Nat.le_refl 0
  | @node lo k hi _ _ l r ihl ihr =>
    simp only [mulCost]
    have hmul : d1 lo * d1 (k + 1) * d1 (hi + 1) ≤ d2 lo * d2 (k + 1) * d2 (hi + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (hle lo) (hle (k + 1))) (hle (hi + 1))
    exact Nat.add_le_add (Nat.add_le_add ihl ihr) hmul

/-- Positive dimensions imply strictly positive cost whenever `lo < hi`. -/
theorem mulCost_pos_of_lt {d : Nat → Nat} (hpos : ∀ i, 0 < d i)
    {lo hi : Nat} (t : ParenTree lo hi) (hlt : lo < hi) :
    0 < mulCost d t := by
  cases t with
  | leaf _ => exact absurd hlt (Nat.lt_irrefl _)
  | @node lo k hi _ _ l r =>
    simp only [mulCost]
    have hp : 0 < d lo * d (k + 1) * d (hi + 1) :=
      Nat.mul_pos (Nat.mul_pos (hpos lo) (hpos (k + 1))) (hpos (hi + 1))
    omega

-- ----------------------------------------------------------------------------
-- Canonical Baseline Trees: Left-to-Right (`ltrTree`) & Right-to-Left (`rtlTree`)
-- ----------------------------------------------------------------------------

/-- Canonical left-associated parenthesization `(((A_lo * A_{lo+1}) * ...) * A_hi)`. -/
def ltrTree (lo : Nat) : (hi : Nat) → lo ≤ hi → ParenTree lo hi
  | 0, h =>
      have h0 : lo = 0 := Nat.eq_zero_of_le_zero h
      h0 ▸ ParenTree.leaf 0
  | hi' + 1, h =>
      if heq : lo = hi' + 1 then
        heq ▸ ParenTree.leaf (hi' + 1)
      else
        have hle : lo ≤ hi' := by omega
        ParenTree.node hle (Nat.lt_succ_self hi') (ltrTree lo hi' hle) (ParenTree.leaf (hi' + 1))

/-- Canonical right-associated parenthesization `(A_lo * (A_{lo+1} * (... * A_hi)))`. -/
def rtlTree (lo hi : Nat) (h : lo ≤ hi) : ParenTree lo hi :=
  if heq : lo = hi then
    heq ▸ ParenTree.leaf lo
  else
    have hlt : lo < hi := Nat.lt_of_le_of_ne h heq
    ParenTree.node (Nat.le_refl lo) hlt (ParenTree.leaf lo) (rtlTree (lo + 1) hi hlt)
termination_by hi - lo
decreasing_by omega

/-- Closed-form left-to-right multiplication cost (matching `mc_left_to_right_core`). -/
def ltrCost (d : Nat → Nat) (lo : Nat) : Nat → Nat
  | 0 => 0
  | hi' + 1 =>
      if hi' + 1 ≤ lo then 0
      else ltrCost d lo hi' + d lo * d (hi' + 1) * d (hi' + 2)

/-- Closed-form right-to-left multiplication cost (matching `mc_right_to_left_core`). -/
def rtlCost (d : Nat → Nat) (lo hi : Nat) : Nat :=
  if hi ≤ lo then 0
  else rtlCost d (lo + 1) hi + d lo * d (lo + 1) * d (hi + 1)
termination_by hi - lo
decreasing_by omega

theorem mulCost_ltrTree_eq (d : Nat → Nat) (lo : Nat) :
    ∀ (hi : Nat) (h : lo ≤ hi), mulCost d (ltrTree lo hi h) = ltrCost d lo hi
  | 0, h => by
    have h0 : lo = 0 := Nat.eq_zero_of_le_zero h
    subst h0
    rfl
  | hi' + 1, h => by
    simp only [ltrTree, ltrCost]
    by_cases heq : lo = hi' + 1
    · subst heq
      simp [mulCost]
    · have hnotle : ¬ hi' + 1 ≤ lo := by omega
      simp only [heq, hnotle, ↓reduceDIte, ↓reduceIte, mulCost, Nat.add_zero]
      rw [mulCost_ltrTree_eq d lo hi' (by omega)]

theorem mulCost_rtlTree_eq (d : Nat → Nat) (lo hi : Nat) (h : lo ≤ hi) :
    mulCost d (rtlTree lo hi h) = rtlCost d lo hi := by
  unfold rtlTree rtlCost
  by_cases heq : lo = hi
  · subst heq
    simp [mulCost]
  · have hlt : lo < hi := Nat.lt_of_le_of_ne h heq
    have hnotle : ¬ hi ≤ lo := Nat.not_le_of_gt hlt
    simp only [heq, hnotle, ↓reduceDIte, ↓reduceIte, mulCost, Nat.zero_add]
    exact congrArg (· + d lo * d (lo + 1) * d (hi + 1)) (mulCost_rtlTree_eq d (lo + 1) hi hlt)
termination_by hi - lo
decreasing_by omega

-- ----------------------------------------------------------------------------
-- Exact Ring-Associative Evaluation of Any Matrix Chain & Batched Tensor Chain
-- ----------------------------------------------------------------------------

/-- Evaluates a `ParenTree lo hi` over an indexed family of matrices
    `mats i : DMat R (d i) (d (i + 1))`. -/
def evalTree {R : Type} [ExactSemiring R] (d : Nat → Nat)
    (mats : ∀ i, DMat R (d i) (d (i + 1))) :
    {lo hi : Nat} → ParenTree lo hi → DMat R (d lo) (d (hi + 1))
  | _, _, .leaf i => mats i
  | _, _, .node _ _ l r => dMatMul (evalTree d mats l) (evalTree d mats r)

/-- Canonical left-to-right chain product `A_lo * A_{lo+1} * ... * A_hi`. -/
def evalLeftToRight {R : Type} [ExactSemiring R] (d : Nat → Nat)
    (mats : ∀ i, DMat R (d i) (d (i + 1))) (lo hi : Nat) (h : lo ≤ hi) :
    DMat R (d lo) (d (hi + 1)) :=
  evalTree d mats (ltrTree lo hi h)

/-- Canonical right-to-left chain product `A_lo * (A_{lo+1} * (... * A_hi))`. -/
def evalRightToLeft {R : Type} [ExactSemiring R] (d : Nat → Nat)
    (mats : ∀ i, DMat R (d i) (d (i + 1))) (lo hi : Nat) (h : lo ≤ hi) :
    DMat R (d lo) (d (hi + 1)) :=
  evalTree d mats (rtlTree lo hi h)

theorem evalLeftToRight_diag {R : Type} [ExactSemiring R] (d : Nat → Nat)
    (mats : ∀ i, DMat R (d i) (d (i + 1))) (i : Nat) :
    evalLeftToRight d mats i i (Nat.le_refl i) = mats i := by
  cases i with
  | zero => rfl
  | succ i' =>
    simp [evalLeftToRight, ltrTree, evalTree]

/-- Unfolding `evalLeftToRight` at the rightmost matrix `A_{hi' + 1}`. -/
theorem evalLeftToRight_step {R : Type} [ExactSemiring R] (d : Nat → Nat)
    (mats : ∀ i, DMat R (d i) (d (i + 1))) {lo hi' : Nat} (hle : lo ≤ hi') :
    evalLeftToRight d mats lo (hi' + 1) (Nat.le_succ_of_le hle) =
      dMatMul (evalLeftToRight d mats lo hi' hle) (mats (hi' + 1)) := by
  have hne : lo ≠ hi' + 1 := by omega
  simp [evalLeftToRight, ltrTree, hne, evalTree]

/-- Key splitting lemma: `evalLeftToRight lo hi` splits cleanly at ANY interior
    index `k` with `lo <= k < hi`. -/
theorem evalLeftToRight_split {R : Type} [ExactSemiring R] (d : Nat → Nat)
    (mats : ∀ i, DMat R (d i) (d (i + 1))) {lo k : Nat} :
    ∀ {hi : Nat} (hk_lo : lo ≤ k) (hk_hi : k < hi),
      evalLeftToRight d mats lo hi (Nat.le_trans hk_lo (Nat.le_of_lt hk_hi)) =
        dMatMul
          (evalLeftToRight d mats lo k hk_lo)
          (evalLeftToRight d mats (k + 1) hi hk_hi)
  | 0, _, hk_hi => absurd hk_hi (Nat.not_lt_zero k)
  | hi' + 1, hk_lo, hk_hi => by
    by_cases hlast : k = hi'
    · subst hlast
      rw [evalLeftToRight_step d mats hk_lo, evalLeftToRight_diag d mats (k + 1)]
    · have hk_lt : k < hi' := by omega
      have hlo_le : lo ≤ hi' := Nat.le_trans hk_lo (Nat.le_of_lt hk_lt)
      have hk1_le : k + 1 ≤ hi' := hk_lt
      rw [evalLeftToRight_step d mats hlo_le,
          evalLeftToRight_step d mats hk1_le,
          evalLeftToRight_split d mats hk_lo hk_lt,
          dMatMul_assoc]

/-- UNIVERSAL PARENTHESIZATION EQUIVALENCE THEOREM:
    Every valid parenthesization tree `t : ParenTree lo hi` evaluates to the
    exact same matrix as the canonical left-to-right product over ANY
    `ExactSemiring R` (including `Int`, `Nat`, `ZMod`, `BoolSemiring`). -/
theorem evalTree_eq_evalLeftToRight {R : Type} [ExactSemiring R] (d : Nat → Nat)
    (mats : ∀ i, DMat R (d i) (d (i + 1))) {lo hi : Nat} (t : ParenTree lo hi) :
    evalTree d mats t = evalLeftToRight d mats lo hi (parenTree_le t) := by
  induction t with
  | leaf i =>
    exact (evalLeftToRight_diag d mats i).symm
  | @node lo k hi hk_lo hk_hi l r ihl ihr =>
    simp only [evalTree]
    rw [ihl, ihr]
    exact (evalLeftToRight_split d mats hk_lo hk_hi).symm

/-- Any two parenthesizations of `[lo, hi]` evaluate to the exact same matrix. -/
theorem evalTree_equiv {R : Type} [ExactSemiring R] (d : Nat → Nat)
    (mats : ∀ i, DMat R (d i) (d (i + 1))) {lo hi : Nat}
    (t1 t2 : ParenTree lo hi) :
    evalTree d mats t1 = evalTree d mats t2 := by
  rw [evalTree_eq_evalLeftToRight d mats t1, evalTree_eq_evalLeftToRight d mats t2]

/-- Every parenthesization also equals the canonical right-to-left product. -/
theorem evalTree_eq_evalRightToLeft {R : Type} [ExactSemiring R] (d : Nat → Nat)
    (mats : ∀ i, DMat R (d i) (d (i + 1))) {lo hi : Nat} (t : ParenTree lo hi) :
    evalTree d mats t = evalRightToLeft d mats lo hi (parenTree_le t) :=
  evalTree_equiv d mats t (rtlTree lo hi (parenTree_le t))

/-- Evaluates a `ParenTree lo hi` over a chain of batched rank-3 tensors
    `tensors i : Tensor3 R b (d i) (d (i + 1))`. -/
def evalTensorTree {R : Type} [ExactSemiring R] (b : Nat) (d : Nat → Nat)
    (tensors : ∀ i, Tensor3 R b (d i) (d (i + 1))) :
    {lo hi : Nat} → ParenTree lo hi → Tensor3 R b (d lo) (d (hi + 1))
  | _, _, .leaf i => tensors i
  | _, _, .node _ _ l r =>
      batchedMatMul (evalTensorTree b d tensors l) (evalTensorTree b d tensors r)

theorem evalTensorTree_slice {R : Type} [ExactSemiring R] (b : Nat) (d : Nat → Nat)
    (tensors : ∀ i, Tensor3 R b (d i) (d (i + 1))) {lo hi : Nat}
    (t : ParenTree lo hi) (batch : Fin b) :
    evalTensorTree b d tensors t batch =
      evalTree d (fun i => tensors i batch) t := by
  induction t with
  | leaf _ => rfl
  | node _ _ _ _ ihl ihr =>
    simp only [evalTensorTree, batchedMatMul, evalTree, ihl, ihr]

/-- Exact Ring-Associative Equivalence for Batched Rank-3 Tensor Chains. -/
theorem evalTensorTree_equiv {R : Type} [ExactSemiring R] (b : Nat) (d : Nat → Nat)
    (tensors : ∀ i, Tensor3 R b (d i) (d (i + 1))) {lo hi : Nat}
    (t1 t2 : ParenTree lo hi) :
    evalTensorTree b d tensors t1 = evalTensorTree b d tensors t2 := by
  funext batch
  rw [evalTensorTree_slice, evalTensorTree_slice]
  exact evalTree_equiv d (fun i => tensors i batch) t1 t2

-- ============================================================================
-- Section 4: Exact O(n^3) Matrix-Chain DP Recurrence, Bellman Optimality &
--            Leftmost Tie-Breaking Uniqueness
-- ============================================================================

/-- Structurally recursive scan selecting the leftmost minimum of `f k` over
    `k ∈ [lo, lo + steps]`. Returns `(minCost, bestK)` with strict `<`
    comparison for leftmost tie-breaking. -/
def argMinSteps (f : Nat → Nat) (lo : Nat) : Nat → Nat × Nat
  | 0 => (f lo, lo)
  | s + 1 =>
      let prev := argMinSteps f lo s
      let cur := f (lo + s + 1)
      if cur < prev.1 then (cur, lo + s + 1) else prev

/-- Total scan selecting the leftmost minimum of `f k` over `k ∈ [lo, kMax]`.
    Structurally recursive via `argMinSteps`, enabling direct kernel reduction. -/
def argMinRange (f : Nat → Nat) (lo kMax : Nat) : Nat × Nat :=
  argMinSteps f lo (kMax - lo)

theorem argMinSteps_snd_bounds (f : Nat → Nat) (lo : Nat) :
    ∀ s : Nat, lo ≤ (argMinSteps f lo s).2 ∧ (argMinSteps f lo s).2 ≤ lo + s
  | 0 => ⟨Nat.le_refl lo, Nat.le_refl lo⟩
  | s + 1 => by
    simp only [argMinSteps]
    have ih := argMinSteps_snd_bounds f lo s
    split
    · exact ⟨by omega, by omega⟩
    · exact ⟨ih.1, by omega⟩

theorem argMinRange_snd_bounds (f : Nat → Nat) (lo kMax : Nat) (h : lo ≤ kMax) :
    lo ≤ (argMinRange f lo kMax).2 ∧ (argMinRange f lo kMax).2 ≤ kMax := by
  unfold argMinRange
  have hb := argMinSteps_snd_bounds f lo (kMax - lo)
  exact ⟨hb.1, by omega⟩

theorem argMinSteps_fst_eq (f : Nat → Nat) (lo : Nat) :
    ∀ s : Nat, (argMinSteps f lo s).1 = f (argMinSteps f lo s).2
  | 0 => rfl
  | s + 1 => by
    simp only [argMinSteps]
    have ih := argMinSteps_fst_eq f lo s
    split
    · rfl
    · exact ih

theorem argMinRange_fst_eq (f : Nat → Nat) (lo kMax : Nat) :
    (argMinRange f lo kMax).1 = f (argMinRange f lo kMax).2 :=
  argMinSteps_fst_eq f lo (kMax - lo)

theorem argMinSteps_le (f : Nat → Nat) (lo : Nat) :
    ∀ (s k : Nat), lo ≤ k → k ≤ lo + s → (argMinSteps f lo s).1 ≤ f k
  | 0, k, hk1, hk2 => by
    have hkeq : k = lo := by omega
    subst hkeq
    exact Nat.le_refl _
  | s + 1, k, hk1, hk2 => by
    simp only [argMinSteps]
    by_cases hkeq : k = lo + s + 1
    · subst hkeq
      split
      · exact Nat.le_refl _
      · rename_i hnot; exact Nat.le_of_not_lt hnot
    · have ih := argMinSteps_le f lo s k hk1 (by omega)
      split
      · rename_i hlt; exact Nat.le_trans (Nat.le_of_lt hlt) ih
      · exact ih

theorem argMinRange_le (f : Nat → Nat) (lo kMax k : Nat)
    (hk_lo : lo ≤ k) (hk_hi : k ≤ kMax) :
    (argMinRange f lo kMax).1 ≤ f k :=
  argMinSteps_le f lo (kMax - lo) k hk_lo (by omega)

theorem argMinSteps_leftmost (f : Nat → Nat) (lo : Nat) :
    ∀ (s k : Nat), lo ≤ k → k < (argMinSteps f lo s).2 → (argMinSteps f lo s).1 < f k
  | 0, k, hk1, hk2 => by
    simp only [argMinSteps] at hk2
    omega
  | s + 1, k, hk1, hk2 => by
    simp only [argMinSteps] at hk2 ⊢
    split at hk2
    · rename_i hcur
      simp only [hcur, ↓reduceIte]
      have hprev := argMinSteps_le f lo s k hk1 (by omega)
      exact Nat.lt_of_lt_of_le hcur hprev
    · rename_i hnot
      simp only [hnot, ↓reduceIte]
      exact argMinSteps_leftmost f lo s k hk1 hk2

/-- Leftmost tie-breaking theorem: any index `k` strictly to the left of
    `bestK` (`lo <= k < bestK`) has strictly larger cost `bestCost < f k`. -/
theorem argMinRange_leftmost (f : Nat → Nat) (lo kMax k : Nat)
    (hk_lo : lo ≤ k) (hk_lt : k < (argMinRange f lo kMax).2) :
    (argMinRange f lo kMax).1 < f k :=
  argMinSteps_leftmost f lo (kMax - lo) k hk_lo hk_lt

theorem argMinSteps_congr {f g : Nat → Nat} (lo : Nat) :
    ∀ s : Nat, (∀ k, lo ≤ k → k ≤ lo + s → f k = g k) →
      argMinSteps f lo s = argMinSteps g lo s
  | 0, h => by
    simp only [argMinSteps, h lo (Nat.le_refl lo) (Nat.le_refl lo)]
  | s + 1, h => by
    simp only [argMinSteps]
    have ih := argMinSteps_congr (f := f) (g := g) lo s (fun k h1 h2 => h k h1 (by omega))
    have htop := h (lo + s + 1) (by omega) (by omega)
    rw [ih, htop]

/-- Congruence lemma for `argMinRange`: equal functions on `[lo, kMax]` produce
    identical `(minCost, bestK)`. -/
theorem argMinRange_congr {f g : Nat → Nat} (lo kMax : Nat) (hle_in : lo ≤ kMax)
    (h : ∀ k, lo ≤ k → k ≤ kMax → f k = g k) :
    argMinRange f lo kMax = argMinRange g lo kMax :=
  argMinSteps_congr lo (kMax - lo) (fun k h1 h2 => h k h1 (by omega))

/-- Exact functional interval DP solving `(dpCost d lo hi, dpBestSplit d lo hi)`.
    Total by structural recursion on interval length `hi - lo`. -/
def dpSolve (d : Nat → Nat) (lo hi : Nat) : Nat × Nat :=
  if h : hi ≤ lo then
    (0, lo)
  else
    argMinRange
      (fun k =>
        if _ : lo ≤ k ∧ k < hi then
          (dpSolve d lo k).1 + (dpSolve d (k + 1) hi).1 + d lo * d (k + 1) * d (hi + 1)
        else 0)
      lo (hi - 1)
termination_by hi - lo
decreasing_by
  · omega
  · omega

/-- Exact optimal scalar multiplication cost `m[lo, hi]` for `A_lo .. A_hi`. -/
def dpCost (d : Nat → Nat) (lo hi : Nat) : Nat :=
  (dpSolve d lo hi).1

/-- Leftmost optimal split index `s[lo, hi]` for `A_lo .. A_hi`. -/
def dpBestSplit (d : Nat → Nat) (lo hi : Nat) : Nat :=
  (dpSolve d lo hi).2

/-- Cost of splitting `[lo, hi]` at `k` using optimal subproblem costs. -/
def splitCost (d : Nat → Nat) (lo k hi : Nat) : Nat :=
  dpCost d lo k + dpCost d (k + 1) hi + d lo * d (k + 1) * d (hi + 1)

theorem dpCost_diag (d : Nat → Nat) (i : Nat) : dpCost d i i = 0 := by
  unfold dpCost dpSolve
  simp

theorem dpCost_of_ge (d : Nat → Nat) {lo hi : Nat} (h : hi ≤ lo) :
    dpCost d lo hi = 0 := by
  unfold dpCost dpSolve
  simp [h]

theorem dpSolve_unfold_lt (d : Nat → Nat) {lo hi : Nat} (hlt : lo < hi) :
    dpSolve d lo hi = argMinRange (fun k => splitCost d lo k hi) lo (hi - 1) := by
  conv => lhs; unfold dpSolve
  have hnotle : ¬ hi ≤ lo := Nat.not_le_of_gt hlt
  simp only [hnotle, ↓reduceDIte]
  apply argMinRange_congr lo (hi - 1) (by omega)
  intro k hk_lo hk_hi
  have hk_lt : k < hi := by omega
  have hcond : lo ≤ k ∧ k < hi := ⟨hk_lo, hk_lt⟩
  simp [hcond, splitCost, dpCost]

theorem dpBestSplit_bounds (d : Nat → Nat) {lo hi : Nat} (hlt : lo < hi) :
    lo ≤ dpBestSplit d lo hi ∧ dpBestSplit d lo hi < hi := by
  unfold dpBestSplit
  rw [dpSolve_unfold_lt d hlt]
  have hb := argMinRange_snd_bounds (fun k => splitCost d lo k hi) lo (hi - 1)
    (Nat.le_sub_one_of_lt hlt)
  exact ⟨hb.1, by omega⟩

theorem dpCost_eq_splitCost (d : Nat → Nat) {lo hi : Nat} (hlt : lo < hi) :
    dpCost d lo hi = splitCost d lo (dpBestSplit d lo hi) hi := by
  unfold dpCost dpBestSplit
  rw [dpSolve_unfold_lt d hlt]
  exact argMinRange_fst_eq (fun k => splitCost d lo k hi) lo (hi - 1)

/-- Bellman Optimality Lower Bound: `dpCost d lo hi <= splitCost d lo k hi`
    for EVERY interior split `lo <= k < hi`. -/
theorem dpCost_le_splitCost (d : Nat → Nat) {lo k hi : Nat}
    (hk_lo : lo ≤ k) (hk_hi : k < hi) :
    dpCost d lo hi ≤ splitCost d lo k hi := by
  have hlt : lo < hi := Nat.lt_of_le_of_lt hk_lo hk_hi
  unfold dpCost
  rw [dpSolve_unfold_lt d hlt]
  exact argMinRange_le (fun s => splitCost d lo s hi) lo (hi - 1) k hk_lo (by omega)

/-- Leftmost tie-breaking uniqueness: no split strictly smaller than
    `dpBestSplit d lo hi` can achieve `dpCost d lo hi`. -/
theorem dpBestSplit_leftmost (d : Nat → Nat) {lo k hi : Nat}
    (hlt : lo < hi) (hk_lo : lo ≤ k) (hk_lt : k < dpBestSplit d lo hi) :
    dpCost d lo hi < splitCost d lo k hi := by
  unfold dpBestSplit at hk_lt
  unfold dpCost
  rw [dpSolve_unfold_lt d hlt] at hk_lt ⊢
  exact argMinRange_leftmost (fun s => splitCost d lo s hi) lo (hi - 1) k hk_lo hk_lt

/-- Reconstructs the optimal `ParenTree lo hi` from `dpBestSplit`. -/
def dpTree (d : Nat → Nat) (lo hi : Nat) (h : lo ≤ hi) : ParenTree lo hi :=
  if heq : lo = hi then
    heq ▸ ParenTree.leaf lo
  else
    have hlt : lo < hi := Nat.lt_of_le_of_ne h heq
    let k := dpBestSplit d lo hi
    have hb : lo ≤ k ∧ k < hi := dpBestSplit_bounds d hlt
    ParenTree.node hb.1 hb.2 (dpTree d lo k hb.1) (dpTree d (k + 1) hi hb.2)
termination_by hi - lo
decreasing_by
  · omega
  · omega

/-- Exact realization: `mulCost d (dpTree d lo hi h) = dpCost d lo hi`. -/
theorem mulCost_dpTree_eq_dpCost (d : Nat → Nat) (lo hi : Nat) (h : lo ≤ hi) :
    mulCost d (dpTree d lo hi h) = dpCost d lo hi := by
  unfold dpTree
  by_cases heq : lo = hi
  · subst heq
    simp [mulCost, dpCost_diag]
  · have hlt : lo < hi := Nat.lt_of_le_of_ne h heq
    simp only [heq, ↓reduceDIte, mulCost]
    have hb := dpBestSplit_bounds d hlt
    have ihl := mulCost_dpTree_eq_dpCost d lo (dpBestSplit d lo hi) hb.1
    have ihr := mulCost_dpTree_eq_dpCost d (dpBestSplit d lo hi + 1) hi hb.2
    rw [ihl, ihr]
    exact (dpCost_eq_splitCost d hlt).symm
termination_by hi - lo
decreasing_by
  · omega
  · omega

/-- GLOBAL OPTIMALITY LOWER BOUND: `dpCost d lo hi <= mulCost d t` for EVERY
    possible parenthesization tree `t : ParenTree lo hi` (across all Catalan
    trees `C_{hi - lo}`). -/
theorem dpCost_le_mulCost (d : Nat → Nat) {lo hi : Nat} (t : ParenTree lo hi) :
    dpCost d lo hi ≤ mulCost d t := by
  induction t with
  | leaf i =>
    rw [dpCost_diag]
    exact Nat.le_refl 0
  | @node lo k hi hk_lo hk_hi l r ihl ihr =>
    simp only [mulCost]
    have hbell := dpCost_le_splitCost d hk_lo hk_hi
    unfold splitCost at hbell
    exact Nat.le_trans hbell (Nat.add_le_add_right (Nat.add_le_add ihl ihr) _)

/-- GLOBAL OPTIMALITY OF `dpTree`: for EVERY parenthesization `t : ParenTree lo hi`,
    `dpTree` achieves minimum scalar multiplications. -/
theorem dpTree_global_optimal (d : Nat → Nat) {lo hi : Nat} (t : ParenTree lo hi) :
    mulCost d (dpTree d lo hi (parenTree_le t)) ≤ mulCost d t := by
  rw [mulCost_dpTree_eq_dpCost]
  exact dpCost_le_mulCost d t

/-- GLOBAL FLOP OPTIMALITY: `dpTree` achieves minimum GEMM FLOPs (`2 * mul_ops`). -/
theorem dpTree_flop_optimal (d : Nat → Nat) {lo hi : Nat} (t : ParenTree lo hi) :
    flopCost d (dpTree d lo hi (parenTree_le t)) ≤ flopCost d t :=
  Nat.mul_le_mul_left 2 (dpTree_global_optimal d t)

/-- Dominance over canonical left-to-right and right-to-left baselines. -/
theorem dpCost_le_ltrCost (d : Nat → Nat) (lo hi : Nat) (h : lo ≤ hi) :
    dpCost d lo hi ≤ ltrCost d lo hi := by
  rw [← mulCost_ltrTree_eq d lo hi h]
  exact dpCost_le_mulCost d (ltrTree lo hi h)

theorem dpCost_le_rtlCost (d : Nat → Nat) (lo hi : Nat) (h : lo ≤ hi) :
    dpCost d lo hi ≤ rtlCost d lo hi := by
  rw [← mulCost_rtlTree_eq d lo hi h]
  exact dpCost_le_mulCost d (rtlTree lo hi h)

/-- Monotonicity of `dpCost` in the dimension vector. -/
theorem dpCost_mono {d1 d2 : Nat → Nat} (hle : ∀ i, d1 i ≤ d2 i) (lo hi : Nat) :
    dpCost d1 lo hi ≤ dpCost d2 lo hi := by
  by_cases h : lo ≤ hi
  · have h1 := dpCost_le_mulCost d1 (dpTree d2 lo hi h)
    have h2 := mulCost_mono hle (dpTree d2 lo hi h)
    rw [mulCost_dpTree_eq_dpCost] at h2
    exact Nat.le_trans h1 h2
  · rw [dpCost_of_ge d1 (Nat.le_of_not_ge h), dpCost_of_ge d2 (Nat.le_of_not_ge h)]
    exact Nat.le_refl 0

/-- Combined Optimality + Exact Ring-Associative Equivalence for `dpTree`. -/
theorem dpTree_sound_and_optimal {R : Type} [ExactSemiring R] (d : Nat → Nat)
    (mats : ∀ i, DMat R (d i) (d (i + 1))) (lo hi : Nat) (h : lo ≤ hi) :
    evalTree d mats (dpTree d lo hi h) = evalLeftToRight d mats lo hi h ∧
    ∀ t : ParenTree lo hi, mulCost d (dpTree d lo hi h) ≤ mulCost d t :=
  ⟨evalTree_eq_evalLeftToRight d mats (dpTree d lo hi h),
   fun t => dpTree_global_optimal d t⟩


-- ============================================================================
-- Section 5: Bottom-Up Tabular O(n^3) DP Equivalence & Exact Complexity Bound
-- ============================================================================

/-- Flat row-major index `i * n + j` used by `MatrixChainTable` in
    `zed/lib/linalg/matrix_chain_dp_helpers.zed`. -/
def flatIdx (n i j : Nat) : Nat := i * n + j

theorem flatIdx_lt {n i j : Nat} (hi : i < n) (hj : j < n) :
    flatIdx n i j < n * n :=
  rowMajor_lt hi hj

theorem flatIdx_inj {n i1 j1 i2 j2 : Nat}
    (hj1 : j1 < n) (hj2 : j2 < n)
    (heq : flatIdx n i1 j1 = flatIdx n i2 j2) :
    i1 = i2 ∧ j1 = j2 := by
  have hnpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j1) hj1
  have h1 : flatIdx n i1 j1 / n = i1 := by
    simp only [flatIdx]
    rw [Nat.mul_comm i1 n, Nat.mul_add_div hnpos, Nat.div_eq_of_lt hj1, Nat.add_zero]
  have h2 : flatIdx n i2 j2 / n = i2 := by
    simp only [flatIdx]
    rw [Nat.mul_comm i2 n, Nat.mul_add_div hnpos, Nat.div_eq_of_lt hj2, Nat.add_zero]
  have m1 : flatIdx n i1 j1 % n = j1 := by
    simp only [flatIdx]
    rw [Nat.mul_comm i1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt hj1]
  have m2 : flatIdx n i2 j2 % n = j2 := by
    simp only [flatIdx]
    rw [Nat.mul_comm i2 n, Nat.mul_add_mod, Nat.mod_eq_of_lt hj2]
  exact ⟨by rw [← h1, heq, h2], by rw [← m1, heq, m2]⟩

/-- Functional state of the bottom-up interval DP table `(cost, split)`. -/
structure DpTableState where
  cost : Nat → Nat → Nat
  split : Nat → Nat → Nat

/-- Initial diagonal state (`len = 0`, i.e., single-matrix subchains `i = j`). -/
def initDpTable : DpTableState where
  cost _ _ := 0
  split i _ := i

/-- Single bottom-up diagonal sweep filling all intervals `(i, i + span)` of
    strictly positive span `span >= 1` using only strictly shorter subproblems
    already stored in `st`. Matches the `chain_len` loop of `mc_dp_exact_core`. -/
def fillDpSpan (d : Nat → Nat) (n span : Nat) (st : DpTableState) : DpTableState where
  cost i j :=
    if j < n ∧ i + span = j ∧ 0 < span then
      (argMinRange
        (fun k => st.cost i k + st.cost (k + 1) j + d i * d (k + 1) * d (j + 1))
        i (j - 1)).1
    else
      st.cost i j
  split i j :=
    if j < n ∧ i + span = j ∧ 0 < span then
      (argMinRange
        (fun k => st.cost i k + st.cost (k + 1) j + d i * d (k + 1) * d (j + 1))
        i (j - 1)).2
    else
      st.split i j

/-- Bottom-up interval DP table construction up to span `maxSpan`. -/
def buildDpTableUpTo (d : Nat → Nat) (n : Nat) : Nat → DpTableState
  | 0 => initDpTable
  | span + 1 => fillDpSpan d n (span + 1) (buildDpTableUpTo d n span)

/-- Complete bottom-up `O(n^3)` DP table for `n` matrices (spans `0 .. n - 1`). -/
def buildDpTable (d : Nat → Nat) (n : Nat) : DpTableState :=
  buildDpTableUpTo d n (n - 1)

/-- Loop invariant for `buildDpTableUpTo d n maxSpan`: every interval
    `i <= j < n` with `j - i <= maxSpan` holds the exact functional `dpCost`
    and (for `i < j`) the exact leftmost optimal split `dpBestSplit`. -/
def DpTableInv (d : Nat → Nat) (n maxSpan : Nat) (st : DpTableState) : Prop :=
  (∀ i j, i ≤ j → j < n → j - i ≤ maxSpan → st.cost i j = dpCost d i j) ∧
  (∀ i j, i < j → j < n → j - i ≤ maxSpan → st.split i j = dpBestSplit d i j)

theorem initDpTable_inv (d : Nat → Nat) (n : Nat) :
    DpTableInv d n 0 initDpTable := by
  constructor
  · intro i j hij _ hspan
    have heq : i = j := by omega
    subst heq
    exact (dpCost_diag d i).symm
  · intro i j hij _ hspan
    omega

theorem fillDpSpan_preserves_inv (d : Nat → Nat) (n span : Nat) (st : DpTableState)
    (hinv : DpTableInv d n span st) :
    DpTableInv d n (span + 1) (fillDpSpan d n (span + 1) st) := by
  constructor
  · intro i j hij hjn hspan
    simp only [fillDpSpan]
    by_cases hcur : j < n ∧ i + (span + 1) = j ∧ 0 < span + 1
    · simp [hcur]
      have hlt : i < j := by omega
      have hcongr :
          argMinRange
            (fun k => st.cost i k + st.cost (k + 1) j + d i * d (k + 1) * d (j + 1))
            i (j - 1) =
          argMinRange (fun k => splitCost d i k j) i (j - 1) := by
        apply argMinRange_congr i (j - 1) (by omega)
        intro k hk1 hk2
        have hleft := hinv.1 i k hk1 (by omega) (by omega)
        have hright := hinv.1 (k + 1) j (by omega) hjn (by omega)
        simp only [splitCost, hleft, hright]
      rw [hcongr]
      unfold dpCost
      rw [dpSolve_unfold_lt d hlt]
    · rw [ite_eq_right (fun h => absurd h hcur)]
      have hle_prev : j - i ≤ span := by omega
      exact hinv.1 i j hij hjn hle_prev
  · intro i j hij hjn hspan
    simp only [fillDpSpan]
    by_cases hcur : j < n ∧ i + (span + 1) = j ∧ 0 < span + 1
    · simp [hcur]
      have hcongr :
          argMinRange
            (fun k => st.cost i k + st.cost (k + 1) j + d i * d (k + 1) * d (j + 1))
            i (j - 1) =
          argMinRange (fun k => splitCost d i k j) i (j - 1) := by
        apply argMinRange_congr i (j - 1) (by omega)
        intro k hk1 hk2
        have hleft := hinv.1 i k hk1 (by omega) (by omega)
        have hright := hinv.1 (k + 1) j (by omega) hjn (by omega)
        simp only [splitCost, hleft, hright]
      rw [hcongr]
      unfold dpBestSplit
      rw [dpSolve_unfold_lt d hij]
    · rw [ite_eq_right (fun h => absurd h hcur)]
      have hle_prev : j - i ≤ span := by omega
      exact hinv.2 i j hij hjn hle_prev

theorem buildDpTableUpTo_inv (d : Nat → Nat) (n maxSpan : Nat) :
    DpTableInv d n maxSpan (buildDpTableUpTo d n maxSpan) := by
  induction maxSpan with
  | zero => exact initDpTable_inv d n
  | succ span ih => exact fillDpSpan_preserves_inv d n span _ ih

/-- BOTTOM-UP TABULAR `O(n^3)` DP SOUNDNESS & COMPLETENESS:
    Every entry `(i, j)` with `i <= j < n` in `buildDpTable d n` equals the
    globally optimal `dpCost d i j`, and every split entry (`i < j`) equals
    the leftmost optimal `dpBestSplit d i j`. -/
theorem buildDpTable_cost_eq (d : Nat → Nat) {n i j : Nat}
    (hij : i ≤ j) (hjn : j < n) :
    (buildDpTable d n).cost i j = dpCost d i j :=
  (buildDpTableUpTo_inv d n (n - 1)).1 i j hij hjn (by omega)

theorem buildDpTable_split_eq (d : Nat → Nat) {n i j : Nat}
    (hij : i < j) (hjn : j < n) :
    (buildDpTable d n).split i j = dpBestSplit d i j :=
  (buildDpTableUpTo_inv d n (n - 1)).2 i j hij hjn (by omega)

-- ----------------------------------------------------------------------------
-- Exact O(n^3) Inner-Loop Complexity Identity (Tetrahedral Formula)
-- ----------------------------------------------------------------------------

/-- Triangular number `T(n) = 1 + 2 + ... + n`. -/
def triNum : Nat → Nat
  | 0 => 0
  | n + 1 => triNum n + (n + 1)

theorem two_mul_triNum (n : Nat) : 2 * triNum n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold triNum
    rw [Nat.mul_add, ih, ← Nat.add_mul, Nat.mul_comm (n + 2) (n + 1)]

/-- Exact number of inner `k`-loop split evaluations performed by the `O(n^3)`
    matrix-chain DP on a chain of `n` matrices:
    adding matrix `n` adds intervals `[i, n]` (`0 <= i < n`) with `n - i` splits
    each, totaling `triNum n` additional inner evaluations. -/
def dpInnerIterations : Nat → Nat
  | 0 => 0
  | n + 1 => dpInnerIterations n + triNum n

/-- EXACT TETRAHEDRAL COMPLEXITY IDENTITY:
    `6 * dpInnerIterations n = n * (n - 1) * (n + 1)` (i.e., `C(n + 1, 3)`). -/
theorem six_mul_dpInnerIterations (n : Nat) :
    6 * dpInnerIterations n = n * (n - 1) * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      have hstep : dpInnerIterations (m + 2) = dpInnerIterations (m + 1) + triNum (m + 1) := rfl
      rw [hstep, Nat.mul_add, ih]
      have htri : 6 * triNum (m + 1) = 3 * ((m + 1) * (m + 2)) := by
        have h2 := two_mul_triNum (m + 1)
        have h63 : 6 * triNum (m + 1) = 3 * (2 * triNum (m + 1)) := by omega
        rw [h63, h2]
      rw [htri]
      have hsub1 : (m + 1) - 1 = m := Nat.add_sub_cancel m 1
      have hsub2 : (m + 2) - 1 = m + 1 := Nat.add_sub_cancel (m + 1) 1
      rw [hsub1, hsub2]
      have hcomm : (m + 1) * m * (m + 2) = (m + 1) * (m + 2) * m := by
        rw [Nat.mul_assoc, Nat.mul_comm m (m + 2), ← Nat.mul_assoc]
      have h3 : 3 * ((m + 1) * (m + 2)) = (m + 1) * (m + 2) * 3 := Nat.mul_comm _ _
      rw [hcomm, h3, ← Nat.mul_add, Nat.mul_comm (m + 1) (m + 2)]

/-- Direct `O(n^3)` upper bound: `dpInnerIterations n <= n^3`. -/
theorem dpInnerIterations_le_cube (n : Nat) :
    dpInnerIterations n ≤ n * n * n := by
  have h6 := six_mul_dpInnerIterations n
  cases n with
  | zero => exact Nat.le_refl 0
  | succ m =>
    have hsub : (m + 1) - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub] at h6
    have ha : m ≤ m + 1 := Nat.le_succ m
    have hb : m + 2 ≤ 2 * (m + 1) := by omega
    have hmul1 : (m + 1) * m ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_left (m + 1) ha
    have hmul2 : (m + 1) * m * (m + 2) ≤ (m + 1) * (m + 1) * (2 * (m + 1)) :=
      Nat.mul_le_mul hmul1 hb
    have h26 : (m + 1) * (m + 1) * (2 * (m + 1)) = 2 * ((m + 1) * (m + 1) * (m + 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm ((m + 1) * (m + 1)) 2, Nat.mul_assoc]
    rw [h26] at hmul2
    have h6' : 6 * dpInnerIterations (m + 1) = (m + 1) * m * (m + 2) := h6
    omega

/-- Exact DP inner-loop count at the `MC_EXACT_LIMIT = 50` threshold: `20825`. -/
theorem dpInnerIterations_50 : dpInnerIterations 50 = 20825 := by
  have h6 := six_mul_dpInnerIterations 50
  omega

-- ============================================================================
-- Section 6: 50-Matrix Chunked Linear-Time Reassociation (`MC_EXACT_LIMIT = 50`)
-- ============================================================================

/-- Maximum chain length solved directly by exact `O(n^3)` DP before switching
    to chunked linear-time reassociation (matching `MC_EXACT_LIMIT = 50` in
    `matrix_chain_dp_helpers.zed` and `MAX_CHAIN_WINDOW = 50` in
    `math/matrix_chain.zed`). -/
def MC_EXACT_LIMIT : Nat := 50

/-- Minimum allowed chunk width for chunked linear-time reassociation. -/
def MC_MIN_CHUNK : Nat := 2

-- ----------------------------------------------------------------------------
-- 6A. Single-Pass Windowed Chunked DP (`chunkedWindowTree`)
-- ----------------------------------------------------------------------------

/-- Partitions `[lo, hi]` into contiguous windows of width at most `W` (`W >= 2`),
    solves each window with exact `O(W^3)` `dpTree`, and combines chunks across
    the chain. When `hi - lo + 1 <= W`, reduces identically to global `dpTree`. -/
def chunkedWindowTree (d : Nat → Nat) (W : Nat) (hW : 2 ≤ W)
    (lo hi : Nat) (h : lo ≤ hi) : ParenTree lo hi :=
  if hle : hi - lo + 1 ≤ W then
    dpTree d lo hi h
  else
    let mid := lo + W - 1
    have hmid_lo : lo ≤ mid := by omega
    have hmid_hi : mid < hi := by omega
    ParenTree.node hmid_lo hmid_hi
      (dpTree d lo mid hmid_lo)
      (chunkedWindowTree d W hW (mid + 1) hi hmid_hi)
termination_by hi - lo
decreasing_by omega

/-- Default 50-matrix chunked reassociation tree. -/
def chunked50Tree (d : Nat → Nat) (lo hi : Nat) (h : lo ≤ hi) : ParenTree lo hi :=
  chunkedWindowTree d MC_EXACT_LIMIT (by decide) lo hi h

/-- Exact Ring-Associative Equivalence for Single-Pass Chunked Reassociation
    over ANY `ExactSemiring R` and ANY chain length `n >= 1`. -/
theorem evalTree_chunkedWindow_eq {R : Type} [ExactSemiring R] (d : Nat → Nat)
    (mats : ∀ i, DMat R (d i) (d (i + 1))) (W : Nat) (hW : 2 ≤ W)
    (lo hi : Nat) (h : lo ≤ hi) :
    evalTree d mats (chunkedWindowTree d W hW lo hi h) =
      evalLeftToRight d mats lo hi h :=
  evalTree_eq_evalLeftToRight d mats (chunkedWindowTree d W hW lo hi h)

/-- Exact Ring-Associative Equivalence for 50-Matrix Chunked Reassociation. -/
theorem evalTree_chunked50_eq {R : Type} [ExactSemiring R] (d : Nat → Nat)
    (mats : ∀ i, DMat R (d i) (d (i + 1))) (lo hi : Nat) (h : lo ≤ hi) :
    evalTree d mats (chunked50Tree d lo hi h) =
      evalLeftToRight d mats lo hi h :=
  evalTree_chunkedWindow_eq d mats MC_EXACT_LIMIT (by decide) lo hi h

/-- Exact Batched Rank-3 Tensor Contraction Equivalence for 50-Matrix Chunked DP. -/
theorem evalTensorTree_chunked50_eq {R : Type} [ExactSemiring R] (b : Nat) (d : Nat → Nat)
    (tensors : ∀ i, Tensor3 R b (d i) (d (i + 1))) (lo hi : Nat) (h : lo ≤ hi) :
    evalTensorTree b d tensors (chunked50Tree d lo hi h) =
      evalTensorTree b d tensors (ltrTree lo hi h) :=
  evalTensorTree_equiv b d tensors (chunked50Tree d lo hi h) (ltrTree lo hi h)

/-- Exact-Mode Agreement: whenever `hi - lo + 1 <= W`, `chunkedWindowTree`
    returns the exact globally optimal `dpTree`. -/
theorem chunkedWindowTree_eq_dpTree_of_le (d : Nat → Nat) (W : Nat) (hW : 2 ≤ W)
    (lo hi : Nat) (h : lo ≤ hi) (hle : hi - lo + 1 ≤ W) :
    chunkedWindowTree d W hW lo hi h = dpTree d lo hi h := by
  unfold chunkedWindowTree
  simp [hle]

/-- Global Optimality for `n <= 50` under `chunked50Tree`. -/
theorem chunked50Tree_global_optimal_le_50 (d : Nat → Nat) {lo hi : Nat}
    (hle : hi - lo + 1 ≤ MC_EXACT_LIMIT) (t : ParenTree lo hi) :
    mulCost d (chunked50Tree d lo hi (parenTree_le t)) ≤ mulCost d t := by
  unfold chunked50Tree
  rw [chunkedWindowTree_eq_dpTree_of_le d MC_EXACT_LIMIT (by decide) lo hi (parenTree_le t) hle]
  exact dpTree_global_optimal d t

-- ----------------------------------------------------------------------------
-- 6B. Exact Linear-Time O(n) Complexity of Single-Pass Chunked DP
-- ----------------------------------------------------------------------------

/-- Number of chunks of width `W` covering `n` matrices. -/
def numChunks (n W : Nat) : Nat :=
  if n = 0 then 0 else (n + W - 1) / W

/-- Total DP inner-loop evaluations performed by single-pass chunked DP of width
    `W` (`2 <= W`) on a chain of `n` matrices. -/
def chunkedDpOps (n W : Nat) (hW : 2 ≤ W) : Nat :=
  if _ : n ≤ W then
    dpInnerIterations n
  else
    dpInnerIterations W + chunkedDpOps (n - W) W hW
termination_by n
decreasing_by omega

/-- EXACT LINEAR-TIME COMPLEXITY THEOREM (Single-Pass Chunked DP):
    For ALL `n` and chunk width `W >= 2`,
      `6 * chunkedDpOps n W hW <= n * (W - 1) * (W + 1)`.
    Thus total DP work scales strictly linearly as `O(n * W^2) = O(n)` for fixed
    `W = 50`. -/
theorem six_mul_chunkedDpOps_le (n W : Nat) (hW : 2 ≤ W) :
    6 * chunkedDpOps n W hW ≤ n * (W - 1) * (W + 1) := by
  unfold chunkedDpOps
  by_cases hle : n ≤ W
  · simp only [hle, ↓reduceDIte]
    rw [six_mul_dpInnerIterations n]
    have h1 : n - 1 ≤ W - 1 := by omega
    have h2 : n + 1 ≤ W + 1 := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_left n h1) h2
  · simp only [hle, ↓reduceDIte]
    rw [Nat.mul_add, six_mul_dpInnerIterations W]
    have ih := six_mul_chunkedDpOps_le (n - W) W hW
    have hsum :
        W * (W - 1) * (W + 1) + (n - W) * (W - 1) * (W + 1) =
        n * (W - 1) * (W + 1) := by
      have hfactor :
          W * (W - 1) * (W + 1) + (n - W) * (W - 1) * (W + 1) =
          (W + (n - W)) * (W - 1) * (W + 1) := by
        rw [Nat.add_mul, Nat.add_mul]
      rw [hfactor]
      have hadd : W + (n - W) = n := by omega
      rw [hadd]
    rw [← hsum]
    exact Nat.add_le_add_left ih (W * (W - 1) * (W + 1))
termination_by n
decreasing_by omega

/-- Explicit linear bound at `W = 50`: `chunkedDpOps n 50 <= 417 * n` for ALL `n`. -/
theorem chunkedDpOps_50_linear (n : Nat) :
    chunkedDpOps n MC_EXACT_LIMIT (by decide) ≤ 417 * n := by
  have h6 := six_mul_chunkedDpOps_le n MC_EXACT_LIMIT (by decide)
  unfold MC_EXACT_LIMIT at h6 ⊢
  omega

-- ----------------------------------------------------------------------------
-- 6C. Multi-Level Hierarchical Chunked DP (matching `mc_build_tree_chunked_core`)
-- ----------------------------------------------------------------------------

/-- Contiguous non-empty forest of `ParenTree`s partitioning `[lo, hi]`.
    Models the `cur_roots` array between hierarchical chunk passes in
    `mc_build_tree_chunked_core`. -/
inductive SegForest : Nat → Nat → Type where
  | single {lo hi : Nat} (t : ParenTree lo hi) : SegForest lo hi
  | cons {lo mid hi : Nat} (hmid : mid < hi)
      (head : ParenTree lo mid) (tail : SegForest (mid + 1) hi) : SegForest lo hi

def SegForest.count : {lo hi : Nat} → SegForest lo hi → Nat
  | _, _, .single _ => 1
  | _, _, .cons _ _ tail => 1 + tail.count

theorem SegForest.count_pos {lo hi : Nat} (f : SegForest lo hi) : 0 < f.count := by
  cases f with
  | single _ => exact Nat.one_pos
  | cons _ _ _ => simp [SegForest.count]; omega

/-- Right-folds a `SegForest lo hi` into a single `ParenTree lo hi`. -/
def SegForest.foldTree : {lo hi : Nat} → SegForest lo hi → ParenTree lo hi
  | _, _, .single t => t
  | _, _, .cons hmid head tail =>
      ParenTree.node (parenTree_le head) hmid head tail.foldTree

/-- Initial leaf forest `[A_lo, A_{lo+1}, ..., A_hi]` of length `hi - lo + 1`. -/
def initLeafForest (lo hi : Nat) (h : lo ≤ hi) : SegForest lo hi :=
  if heq : lo = hi then
    heq ▸ SegForest.single (ParenTree.leaf lo)
  else
    have hlt : lo < hi := Nat.lt_of_le_of_ne h heq
    SegForest.cons hlt (ParenTree.leaf lo) (initLeafForest (lo + 1) hi hlt)
termination_by hi - lo
decreasing_by omega

/-- Packs a `ParenTree` spanning `[lo, mid]` together with an optional strictly
    smaller remaining `SegForest (mid + 1) hi`. -/
structure ChunkSplit (lo hi : Nat) (bound : Nat) where
  mid : Nat
  hmid_le : mid ≤ hi
  chunk : ParenTree lo mid
  rest : Option (Σ' (_ : mid < hi) (t : SegForest (mid + 1) hi), PLift (t.count < bound))

/-- Takes up to `k + 1` adjacent subtrees from a `SegForest` and collapses them
    into a single `ParenTree`, carrying a structural proof that any remainder
    has strictly fewer subtrees. -/
def takeChunk {lo hi : Nat} : (k : Nat) → (f : SegForest lo hi) → ChunkSplit lo hi f.count
  | _, .single t =>
      ⟨hi, Nat.le_refl hi, t, none⟩
  | 0, .cons hmid head tail =>
      ⟨_, Nat.le_of_lt hmid, head, some ⟨hmid, tail, ⟨by simp [SegForest.count]⟩⟩⟩
  | k + 1, .cons hmid head tail =>
      let res := takeChunk k tail
      have hmid_lt_res : _ < res.mid :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (parenTree_le res.chunk)
      let combined := ParenTree.node (parenTree_le head) hmid_lt_res head res.chunk
      let rest' :=
        match res.rest with
        | none => none
        | some ⟨hr, t, ⟨hlt⟩⟩ => some ⟨hr, t, ⟨by simp [SegForest.count]; omega⟩⟩
      ⟨res.mid, res.hmid_le, combined, rest'⟩

/-- One full hierarchical chunking pass reducing a `SegForest` of length `m`
    by grouping contiguous blocks of up to `W` (`2 <= W`) subtrees. -/
def hierPass (W : Nat) (hW : 2 ≤ W) {lo hi : Nat} (f : SegForest lo hi) :
    SegForest lo hi :=
  match takeChunk (W - 1) f with
  | ⟨_, _, _, none⟩ => SegForest.single f.foldTree
  | ⟨_, _, chunk, some ⟨hmid, tail, ⟨_⟩⟩⟩ =>
      SegForest.cons hmid chunk (hierPass W hW tail)
termination_by f.count

/-- Total DP inner-loop work across ALL passes of multi-level hierarchical
    chunked DP of width `W` (`2 <= W`) starting from `m` matrices:
    each pass runs `chunkedDpOps m W` and reduces `m` roots to `ceil(m / W)`. -/
def hierDpOps (m W : Nat) (hW : 2 ≤ W) : Nat :=
  if _ : m ≤ W then
    dpInnerIterations m
  else
    chunkedDpOps m W hW + hierDpOps ((m + W - 1) / W) W hW
termination_by m
decreasing_by
  have hlt : (m + W - 1) / W < m := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have hmul : 2 * m ≤ m * W := by
      rw [Nat.mul_comm 2 m]
      exact Nat.mul_le_mul_left m hW
    omega
  exact hlt

/-- EXACT LINEAR-TIME COMPLEXITY THEOREM (Multi-Level Hierarchical Chunked DP):
    For ALL `m` and chunk width `W >= 2`,
      `6 * hierDpOps m W hW <= 3 * (m - 1) * (W - 1) * (W + 1)`.
    The geometric series across all `O(log_W m)` hierarchy levels converges to a
    strictly linear `O(m * W^2) = O(m)` bound! -/
theorem six_mul_hierDpOps_le (m W : Nat) (hW : 2 ≤ W) :
    6 * hierDpOps m W hW ≤ 3 * (m - 1) * (W - 1) * (W + 1) := by
  unfold hierDpOps
  by_cases hle : m ≤ W
  · simp only [hle, ↓reduceDIte]
    rw [six_mul_dpInnerIterations m]
    cases m with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp
      | succ r =>
        have h1 : r + 2 ≤ 3 * (r + 1) := by omega
        have h2 : r + 1 ≤ W - 1 := by omega
        have h3 : r + 3 ≤ W + 1 := by omega
        have hstep1 : (r + 2) * (r + 1) ≤ (3 * (r + 1)) * (W - 1) :=
          Nat.mul_le_mul h1 h2
        have hstep2 : (r + 2) * (r + 1) * (r + 3) ≤ (3 * (r + 1)) * (W - 1) * (W + 1) :=
          Nat.mul_le_mul hstep1 h3
        simpa [Nat.add_sub_cancel] using hstep2
  · simp only [hle, ↓reduceDIte]
    rw [Nat.mul_add]
    have hcur := six_mul_chunkedDpOps_le m W hW
    have ih := six_mul_hierDpOps_le ((m + W - 1) / W) W hW
    have h3q : 3 * ((m + W - 1) / W) ≤ 2 * m := by
      have hqW : ((m + W - 1) / W) * W ≤ m + W - 1 :=
        Nat.div_mul_le_self (m + W - 1) W
      by_cases hW2 : W = 2
      · subst hW2
        omega
      · have hW3 : 3 ≤ W := by omega
        have hmul3 : ((m + W - 1) / W) * 3 ≤ ((m + W - 1) / W) * W :=
          Nat.mul_le_mul_left _ hW3
        omega
    have hq_ge1 : 1 ≤ (m + W - 1) / W := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      omega
    have hcomb : m + 3 * ((m + W - 1) / W - 1) ≤ 3 * (m - 1) := by omega
    have hmul_comb :
        (m + 3 * ((m + W - 1) / W - 1)) * ((W - 1) * (W + 1)) ≤
        (3 * (m - 1)) * ((W - 1) * (W + 1)) :=
      Nat.mul_le_mul_right ((W - 1) * (W + 1)) hcomb
    rw [Nat.add_mul] at hmul_comb
    have hcur' : 6 * chunkedDpOps m W hW ≤ m * ((W - 1) * (W + 1)) := by
      simpa [Nat.mul_assoc] using hcur
    have ih' : 6 * hierDpOps ((m + W - 1) / W) W hW ≤
        3 * ((m + W - 1) / W - 1) * ((W - 1) * (W + 1)) := by
      simpa [Nat.mul_assoc] using ih
    have htot :
        6 * chunkedDpOps m W hW + 6 * hierDpOps ((m + W - 1) / W) W hW ≤
        3 * (m - 1) * ((W - 1) * (W + 1)) :=
      Nat.le_trans (Nat.add_le_add hcur' ih') hmul_comb
    simpa [Nat.mul_assoc] using htot
termination_by m
decreasing_by
  have hlt : (m + W - 1) / W < m := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have hmul : 2 * m ≤ m * W := by
      rw [Nat.mul_comm 2 m]
      exact Nat.mul_le_mul_left m hW
    omega
  exact hlt

/-- Explicit hierarchical linear bound at `W = 50`:
    `hierDpOps m 50 <= 1250 * m` for ALL `m`. -/
theorem hierDpOps_50_linear (m : Nat) :
    hierDpOps m MC_EXACT_LIMIT (by decide) ≤ 1250 * m := by
  have h6 := six_mul_hierDpOps_le m MC_EXACT_LIMIT (by decide)
  unfold MC_EXACT_LIMIT at h6 ⊢
  omega

/-- Ring-associative equivalence of folding any `SegForest` after `hierPass`. -/
theorem evalTree_hierPass_eq {R : Type} [ExactSemiring R] (d : Nat → Nat)
    (mats : ∀ i, DMat R (d i) (d (i + 1))) (W : Nat) (hW : 2 ≤ W)
    {lo hi : Nat} (f : SegForest lo hi) :
    evalTree d mats (hierPass W hW f).foldTree =
      evalLeftToRight d mats lo hi (parenTree_le f.foldTree) :=
  evalTree_eq_evalLeftToRight d mats (hierPass W hW f).foldTree

-- ----------------------------------------------------------------------------
-- 6D. Guarded 50-Matrix Chunked Planner (LTR/RTL Dominance Guarantee)
-- ----------------------------------------------------------------------------

/-- Selects the minimum-cost parenthesization among `chunkedWindowTree`,
    `ltrTree`, and `rtlTree` (matching the LTR/RTL guard in
    `zed/lib/math/matrix_chain.zed`). -/
def guardedChunkedTree (d : Nat → Nat) (W : Nat) (hW : 2 ≤ W)
    (lo hi : Nat) (h : lo ≤ hi) : ParenTree lo hi :=
  let tC := chunkedWindowTree d W hW lo hi h
  let tL := ltrTree lo hi h
  let tR := rtlTree lo hi h
  let best1 := if mulCost d tC ≤ mulCost d tL then tC else tL
  if mulCost d best1 ≤ mulCost d tR then best1 else tR

theorem evalTree_guardedChunked_eq {R : Type} [ExactSemiring R] (d : Nat → Nat)
    (mats : ∀ i, DMat R (d i) (d (i + 1))) (W : Nat) (hW : 2 ≤ W)
    (lo hi : Nat) (h : lo ≤ hi) :
    evalTree d mats (guardedChunkedTree d W hW lo hi h) =
      evalLeftToRight d mats lo hi h :=
  evalTree_eq_evalLeftToRight d mats (guardedChunkedTree d W hW lo hi h)

theorem mulCost_guardedChunked_le_ltr (d : Nat → Nat) (W : Nat) (hW : 2 ≤ W)
    (lo hi : Nat) (h : lo ≤ hi) :
    mulCost d (guardedChunkedTree d W hW lo hi h) ≤ ltrCost d lo hi := by
  unfold guardedChunkedTree
  rw [← mulCost_ltrTree_eq d lo hi h]
  dsimp only
  by_cases h1 : mulCost d (chunkedWindowTree d W hW lo hi h) ≤ mulCost d (ltrTree lo hi h)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : mulCost d (chunkedWindowTree d W hW lo hi h) ≤ mulCost d (rtlTree lo hi h)
    · simp only [h2, ↓reduceIte]; exact h1
    · simp only [h2, ↓reduceIte]; omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : mulCost d (ltrTree lo hi h) ≤ mulCost d (rtlTree lo hi h)
    · simp only [h2, ↓reduceIte]; exact Nat.le_refl _
    · simp only [h2, ↓reduceIte]; omega

theorem mulCost_guardedChunked_le_rtl (d : Nat → Nat) (W : Nat) (hW : 2 ≤ W)
    (lo hi : Nat) (h : lo ≤ hi) :
    mulCost d (guardedChunkedTree d W hW lo hi h) ≤ rtlCost d lo hi := by
  unfold guardedChunkedTree
  rw [← mulCost_rtlTree_eq d lo hi h]
  dsimp only
  by_cases h1 : mulCost d (chunkedWindowTree d W hW lo hi h) ≤ mulCost d (ltrTree lo hi h)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : mulCost d (chunkedWindowTree d W hW lo hi h) ≤ mulCost d (rtlTree lo hi h)
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]; exact Nat.le_refl _
  · simp only [h1, ↓reduceIte]
    by_cases h2 : mulCost d (ltrTree lo hi h) ≤ mulCost d (rtlTree lo hi h)
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]; exact Nat.le_refl _

theorem mulCost_guardedChunked_le_chunked (d : Nat → Nat) (W : Nat) (hW : 2 ≤ W)
    (lo hi : Nat) (h : lo ≤ hi) :
    mulCost d (guardedChunkedTree d W hW lo hi h) ≤
      mulCost d (chunkedWindowTree d W hW lo hi h) := by
  unfold guardedChunkedTree
  dsimp only
  by_cases h1 : mulCost d (chunkedWindowTree d W hW lo hi h) ≤ mulCost d (ltrTree lo hi h)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : mulCost d (chunkedWindowTree d W hW lo hi h) ≤ mulCost d (rtlTree lo hi h)
    · simp only [h2, ↓reduceIte]; exact Nat.le_refl _
    · simp only [h2, ↓reduceIte]; omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : mulCost d (ltrTree lo hi h) ≤ mulCost d (rtlTree lo hi h)
    · simp only [h2, ↓reduceIte]; omega
    · simp only [h2, ↓reduceIte]; omega

-- ============================================================================
-- Section 7: Post-Order EvalPlan Stack Machine & Compiler MatIR Optimizer
-- ============================================================================

/-- Post-order evaluation instruction emitted by `mc_plan_from_tree_core`. -/
inductive EvalOp where
  | pushLeaf (idx : Nat) : EvalOp
  | mulTop (lo mid hi : Nat) : EvalOp
  deriving DecidableEq

/-- Compiles any `ParenTree lo hi` into a linear post-order `List EvalOp`. -/
def compilePostOrder : {lo hi : Nat} → ParenTree lo hi → List EvalOp
  | _, _, .leaf i => [.pushLeaf i]
  | lo, hi, .node (k := k) _ _ l r =>
      compilePostOrder l ++ compilePostOrder r ++ [.mulTop lo k hi]

/-- Counts multiplication operations in a compiled plan. -/
def planMulCount : List EvalOp → Nat
  | [] => 0
  | .pushLeaf _ :: rest => planMulCount rest
  | .mulTop _ _ _ :: rest => 1 + planMulCount rest

/-- Sums scalar multiplications (`d lo * d (mid + 1) * d (hi + 1)`) across all
    `mulTop` steps of a compiled plan. -/
def planMulCost (d : Nat → Nat) : List EvalOp → Nat
  | [] => 0
  | .pushLeaf _ :: rest => planMulCost d rest
  | .mulTop lo mid hi :: rest =>
      d lo * d (mid + 1) * d (hi + 1) + planMulCost d rest

theorem planMulCount_append (xs ys : List EvalOp) :
    planMulCount (xs ++ ys) = planMulCount xs + planMulCount ys := by
  induction xs with
  | nil => simp [planMulCount]
  | cons x xs ih =>
    cases x <;> simp [planMulCount, ih, Nat.add_assoc]

theorem planMulCost_append (d : Nat → Nat) (xs ys : List EvalOp) :
    planMulCost d (xs ++ ys) = planMulCost d xs + planMulCost d ys := by
  induction xs with
  | nil => simp [planMulCost]
  | cons x xs ih =>
    cases x <;> simp [planMulCost, ih, Nat.add_assoc]

/-- Exact multiplication step count: `planMulCount (compilePostOrder t) = hi - lo`. -/
theorem planMulCount_compilePostOrder {lo hi : Nat} (t : ParenTree lo hi) :
    planMulCount (compilePostOrder t) = hi - lo := by
  induction t with
  | leaf i => simp [compilePostOrder, planMulCount]
  | @node lo k hi hk_lo hk_hi l r ihl ihr =>
    simp only [compilePostOrder, planMulCount_append, ihl, ihr, planMulCount, Nat.add_zero]
    omega

/-- Exact cost accounting: `planMulCost d (compilePostOrder t) = mulCost d t`. -/
theorem planMulCost_compilePostOrder (d : Nat → Nat) {lo hi : Nat} (t : ParenTree lo hi) :
    planMulCost d (compilePostOrder t) = mulCost d t := by
  induction t with
  | leaf i => rfl
  | @node lo k hi _ _ l r ihl ihr =>
    simp only [compilePostOrder, planMulCost_append, ihl, ihr, planMulCost, Nat.add_zero, mulCost]

/-- Dynamically-tagged matrix value on the post-order evaluation stack. -/
structure StackMat (R : Type) (d : Nat → Nat) where
  lo : Nat
  hi : Nat
  mat : DMat R (d lo) (d (hi + 1))

/-- Executes one `EvalOp` on the matrix stack, checking exact shape compatibility
    (`r.lo = l.hi + 1`, `l.lo = lo`, `l.hi = mid`, `r.hi = hi`). -/
def execOp {R : Type} [ExactSemiring R] (d : Nat → Nat)
    (mats : ∀ i, DMat R (d i) (d (i + 1)))
    (op : EvalOp) (stk : List (StackMat R d)) : Option (List (StackMat R d)) :=
  match op with
  | .pushLeaf i => some (⟨i, i, mats i⟩ :: stk)
  | .mulTop lo mid hi =>
      match stk with
      | r :: l :: rest =>
          if h : l.lo = lo ∧ l.hi = mid ∧ r.lo = mid + 1 ∧ r.hi = hi then
            let lm : DMat R (d lo) (d (mid + 1)) := h.1 ▸ h.2.1 ▸ l.mat
            let rm : DMat R (d (mid + 1)) (d (hi + 1)) := h.2.2.1 ▸ h.2.2.2 ▸ r.mat
            some (⟨lo, hi, dMatMul lm rm⟩ :: rest)
          else none
      | _ => none

/-- Executes a list of post-order `EvalOp` instructions on the stack. -/
def execOps {R : Type} [ExactSemiring R] (d : Nat → Nat)
    (mats : ∀ i, DMat R (d i) (d (i + 1))) :
    List EvalOp → List (StackMat R d) → Option (List (StackMat R d))
  | [], stk => some stk
  | op :: ops, stk =>
      match execOp d mats op stk with
      | some stk' => execOps d mats ops stk'
      | none => none

theorem execOps_append {R : Type} [ExactSemiring R] (d : Nat → Nat)
    (mats : ∀ i, DMat R (d i) (d (i + 1)))
    (xs ys : List EvalOp) (stk : List (StackMat R d)) :
    execOps d mats (xs ++ ys) stk =
      match execOps d mats xs stk with
      | some stk' => execOps d mats ys stk'
      | none => none := by
  induction xs generalizing stk with
  | nil => rfl
  | cons op xs ih =>
    simp only [List.cons_append, execOps]
    cases execOp d mats op stk with
    | none => rfl
    | some stk' => exact ih stk'

/-- POST-ORDER PLAN EXECUTION SOUNDNESS:
    Executing `compilePostOrder t` pushes the exact `evalTree d mats t` onto
    any stack `stk` without shape errors! -/
theorem execOps_compilePostOrder {R : Type} [ExactSemiring R] (d : Nat → Nat)
    (mats : ∀ i, DMat R (d i) (d (i + 1))) {lo hi : Nat} (t : ParenTree lo hi)
    (stk : List (StackMat R d)) :
    execOps d mats (compilePostOrder t) stk =
      some (⟨lo, hi, evalTree d mats t⟩ :: stk) := by
  induction t generalizing stk with
  | leaf i => rfl
  | @node lo k hi _ _ l r ihl ihr =>
    simp only [compilePostOrder, execOps_append, ihl, ihr]
    simp [execOps, execOp, evalTree]

-- ----------------------------------------------------------------------------
-- Compiler Matrix-Chain IR (`MatIR`) & 50-Matrix Reassociation Pass Soundness
-- ----------------------------------------------------------------------------

/-- Typed compiler IR for matrix/tensor expressions containing matrix chains
    (with explicit contiguous chain nodes reassociated by the optimizer). -/
inductive MatIR (d : Nat → Nat) : Nat → Nat → Type where
  | chain {lo hi : Nat} (t : ParenTree lo hi) : MatIR d (d lo) (d (hi + 1))
  | add {r c : Nat} (a b : MatIR d r c) : MatIR d r c
  | mul {m k n : Nat} (a : MatIR d m k) (b : MatIR d k n) : MatIR d m n

/-- Denotational semantics of `MatIR` over any `ExactSemiring R`. -/
def evalMatIR {R : Type} [ExactSemiring R] (d : Nat → Nat)
    (mats : ∀ i, DMat R (d i) (d (i + 1))) :
    {r c : Nat} → MatIR d r c → DMat R r c
  | _, _, .chain t => evalTree d mats t
  | _, _, .add a b => dMatAdd (evalMatIR d mats a) (evalMatIR d mats b)
  | _, _, .mul a b => dMatMul (evalMatIR d mats a) (evalMatIR d mats b)

/-- Compiler optimization pass: reassociates every matrix-chain contraction
    node using `guardedChunkedTree` with `MC_EXACT_LIMIT = 50` (exact `O(n^3)`
    DP for `n <= 50`, linear-time 50-matrix chunked DP with LTR/RTL guard for
    `n > 50`). -/
def optimizeMatIR (d : Nat → Nat) : {r c : Nat} → MatIR d r c → MatIR d r c
  | _, _, .chain (lo := lo) (hi := hi) t =>
      .chain (guardedChunkedTree d MC_EXACT_LIMIT (by decide) lo hi (parenTree_le t))
  | _, _, .add a b => .add (optimizeMatIR d a) (optimizeMatIR d b)
  | _, _, .mul a b => .mul (optimizeMatIR d a) (optimizeMatIR d b)

/-- COMPILER PASS SEMANTIC EQUIVALENCE THEOREM:
    `optimizeMatIR` preserves exact denotational semantics over ANY
    `ExactSemiring R` (hence every `ExactRing R`: `Int`, `ZMod`, etc.). -/
theorem evalMatIR_optimize {R : Type} [ExactSemiring R] (d : Nat → Nat)
    (mats : ∀ i, DMat R (d i) (d (i + 1))) {r c : Nat} (e : MatIR d r c) :
    evalMatIR d mats (optimizeMatIR d e) = evalMatIR d mats e := by
  induction e with
  | chain t =>
    simp only [optimizeMatIR, evalMatIR]
    exact evalTree_equiv d mats _ t
  | add _ _ iha ihb =>
    simp only [optimizeMatIR, evalMatIR, iha, ihb]
  | mul _ _ iha ihb =>
    simp only [optimizeMatIR, evalMatIR, iha, ihb]

-- ============================================================================
-- Section 8: Concrete Positive Witness Suite (PW1-PW3) & Negative Controls (CE1-CE3)
-- ============================================================================

-- PW1: CLRS Classic 6-Matrix Chain (`dims = [30, 35, 15, 5, 10, 20, 25]`)
def clrsDims : Nat → Nat
  | 0 => 30
  | 1 => 35
  | 2 => 15
  | 3 => 5
  | 4 => 10
  | 5 => 20
  | 6 => 25
  | _ => 1

theorem pw1_clrs_dpCost : dpCost clrsDims 0 5 = 15125 := by
  rw [← buildDpTable_cost_eq clrsDims (n := 6) (by omega) (by omega)]
  decide

theorem pw1_clrs_flopCost :
    flopCost clrsDims (dpTree clrsDims 0 5 (by omega)) = 30250 := by
  rw [flopCost_eq_two_mul, mulCost_dpTree_eq_dpCost, pw1_clrs_dpCost]

theorem pw1_clrs_ltrCost : ltrCost clrsDims 0 5 = 40500 := by decide

theorem pw1_clrs_rtlCost : rtlCost clrsDims 0 5 = 47500 := by
  unfold rtlCost; simp only [show ¬ (5 ≤ 0) by omega, ↓reduceIte]
  unfold rtlCost; simp only [show ¬ (5 ≤ 1) by omega, ↓reduceIte]
  unfold rtlCost; simp only [show ¬ (5 ≤ 2) by omega, ↓reduceIte]
  unfold rtlCost; simp only [show ¬ (5 ≤ 3) by omega, ↓reduceIte]
  unfold rtlCost; simp only [show ¬ (5 ≤ 4) by omega, ↓reduceIte]
  unfold rtlCost; simp only [show (5 ≤ 5) by omega, ↓reduceIte]
  decide

theorem pw1_clrs_strict_improvement :
    dpCost clrsDims 0 5 < ltrCost clrsDims 0 5 ∧
    ltrCost clrsDims 0 5 < rtlCost clrsDims 0 5 := by
  rw [pw1_clrs_dpCost, pw1_clrs_ltrCost, pw1_clrs_rtlCost]
  omega

-- PW2: Exhaustive Enumeration of All C_3 = 5 Catalan Trees on 4 Matrices
-- `dims = [40, 20, 30, 10, 30]`
def cat4Dims : Nat → Nat
  | 0 => 40
  | 1 => 20
  | 2 => 30
  | 3 => 10
  | 4 => 30
  | _ => 1

/-- All 5 Catalan parenthesizations of 4 matrices `A_0 A_1 A_2 A_3`:
    - `catT1`: `(((A_0 A_1) A_2) A_3)`
    - `catT2`: `((A_0 (A_1 A_2)) A_3)`
    - `catT3`: `((A_0 A_1) (A_2 A_3))`
    - `catT4`: `(A_0 ((A_1 A_2) A_3))`
    - `catT5`: `(A_0 (A_1 (A_2 A_3)))` -/
def catT1 : ParenTree 0 3 :=
  .node (k := 2) (by omega) (by omega)
    (.node (k := 1) (by omega) (by omega)
      (.node (k := 0) (by omega) (by omega) (.leaf 0) (.leaf 1))
      (.leaf 2))
    (.leaf 3)

def catT2 : ParenTree 0 3 :=
  .node (k := 2) (by omega) (by omega)
    (.node (k := 0) (by omega) (by omega)
      (.leaf 0)
      (.node (k := 1) (by omega) (by omega) (.leaf 1) (.leaf 2)))
    (.leaf 3)

def catT3 : ParenTree 0 3 :=
  .node (k := 1) (by omega) (by omega)
    (.node (k := 0) (by omega) (by omega) (.leaf 0) (.leaf 1))
    (.node (k := 2) (by omega) (by omega) (.leaf 2) (.leaf 3))

def catT4 : ParenTree 0 3 :=
  .node (k := 0) (by omega) (by omega)
    (.leaf 0)
    (.node (k := 2) (by omega) (by omega)
      (.node (k := 1) (by omega) (by omega) (.leaf 1) (.leaf 2))
      (.leaf 3))

def catT5 : ParenTree 0 3 :=
  .node (k := 0) (by omega) (by omega)
    (.leaf 0)
    (.node (k := 1) (by omega) (by omega)
      (.leaf 1)
      (.node (k := 2) (by omega) (by omega) (.leaf 2) (.leaf 3)))

theorem pw2_catalan4_costs :
    mulCost cat4Dims catT1 = 48000 ∧
    mulCost cat4Dims catT2 = 26000 ∧
    mulCost cat4Dims catT3 = 69000 ∧
    mulCost cat4Dims catT4 = 36000 ∧
    mulCost cat4Dims catT5 = 51000 ∧
    dpCost cat4Dims 0 3 = 26000 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  rw [← buildDpTable_cost_eq cat4Dims (n := 4) (by omega) (by omega)]
  decide

theorem pw2_catalan4_all_ring_equiv {R : Type} [ExactRing R]
    (mats : ∀ i, DMat R (cat4Dims i) (cat4Dims (i + 1))) :
    evalTree cat4Dims mats catT1 = evalTree cat4Dims mats catT2 ∧
    evalTree cat4Dims mats catT2 = evalTree cat4Dims mats catT3 ∧
    evalTree cat4Dims mats catT3 = evalTree cat4Dims mats catT4 ∧
    evalTree cat4Dims mats catT4 = evalTree cat4Dims mats catT5 :=
  ⟨evalTree_equiv cat4Dims mats catT1 catT2,
   evalTree_equiv cat4Dims mats catT2 catT3,
   evalTree_equiv cat4Dims mats catT3 catT4,
   evalTree_equiv cat4Dims mats catT4 catT5⟩

-- PW3: 50/51-Matrix Chunked Boundary & 100x Scaling Witness
theorem pw3_chunk50_boundary_and_scaling :
    dpInnerIterations 50 = 20825 ∧
    chunkedDpOps 50 MC_EXACT_LIMIT (by decide) = 20825 ∧
    chunkedDpOps 51 MC_EXACT_LIMIT (by decide) = 20825 ∧
    dpInnerIterations 51 = 22100 ∧
    numChunks 50 MC_EXACT_LIMIT = 1 ∧
    numChunks 51 MC_EXACT_LIMIT = 2 ∧
    chunkedDpOps 500 MC_EXACT_LIMIT (by decide) * 100 < dpInnerIterations 500 := by
  have h50 : dpInnerIterations 50 = 20825 := dpInnerIterations_50
  have h51 : dpInnerIterations 51 = 22100 := by
    have h6 := six_mul_dpInnerIterations 51
    omega
  have h500 : dpInnerIterations 500 = 20833250 := by
    have h6 := six_mul_dpInnerIterations 500
    omega
  have hc50 : chunkedDpOps 50 MC_EXACT_LIMIT (by decide) = 20825 := by
    unfold chunkedDpOps MC_EXACT_LIMIT
    simp [h50]
  have hc51 : chunkedDpOps 51 MC_EXACT_LIMIT (by decide) = 20825 := by
    conv => lhs; unfold chunkedDpOps
    simp only [MC_EXACT_LIMIT, show ¬ (51 ≤ 50) by omega, ↓reduceDIte]
    rw [h50]
    conv => lhs; arg 2; unfold chunkedDpOps
    simp [dpInnerIterations, triNum]
  have hc500 : chunkedDpOps 500 MC_EXACT_LIMIT (by decide) ≤ 208250 := by
    have h6 := six_mul_chunkedDpOps_le 500 MC_EXACT_LIMIT (by decide)
    unfold MC_EXACT_LIMIT at h6 ⊢
    omega
  refine ⟨h50, hc50, hc51, h51, rfl, rfl, ?_⟩
  omega

-- CE1: Non-Associative Rounded Arithmetic Counterexample
/-- Fixed-point decimal truncation `(a * b) / 10` modeling finite-precision
    floating-point rounding. Demonstrates why exact ring associativity is
    strictly required for bit-exact matrix-chain reassociation. -/
def roundedMul (a b : Int) : Int := (a * b) / 10

theorem ce1_rounded_mul_not_associative :
    roundedMul (roundedMul 4 4) 8 ≠ roundedMul 4 (roundedMul 4 8) := by
  decide

-- CE2: Greedy Left-to-Right 10x Sub-Optimality Witness (`dims = [50, 5, 100, 10]`)
def ce2Dims : Nat → Nat
  | 0 => 50
  | 1 => 5
  | 2 => 100
  | 3 => 10
  | _ => 1

theorem ce2_ltr_tenfold_suboptimal :
    dpCost ce2Dims 0 2 = 7500 ∧
    ltrCost ce2Dims 0 2 = 75000 ∧
    ltrCost ce2Dims 0 2 = 10 * dpCost ce2Dims 0 2 := by
  have hdp : dpCost ce2Dims 0 2 = 7500 := by
    rw [← buildDpTable_cost_eq ce2Dims (n := 3) (by omega) (by omega)]
    decide
  have hltr : ltrCost ce2Dims 0 2 = 75000 := by decide
  exact ⟨hdp, hltr, by omega⟩

-- CE3: Chunk-Boundary Sub-Optimality Witness (`dims = [10, 10, 100, 100, 1]`, `W = 2`)
def ce3Dims : Nat → Nat
  | 0 => 10
  | 1 => 10
  | 2 => 100
  | 3 => 100
  | 4 => 1
  | _ => 1

theorem ce3_chunk_boundary_strictly_above_global_dp :
    dpCost ce3Dims 0 3 = 11100 ∧
    mulCost ce3Dims (chunkedWindowTree ce3Dims 2 (by omega) 0 3 (by omega)) = 21000 ∧
    dpCost ce3Dims 0 3 < mulCost ce3Dims (chunkedWindowTree ce3Dims 2 (by omega) 0 3 (by omega)) := by
  have hdp : dpCost ce3Dims 0 3 = 11100 := by
    rw [← buildDpTable_cost_eq ce3Dims (n := 4) (by omega) (by omega)]
    decide
  have hch : mulCost ce3Dims (chunkedWindowTree ce3Dims 2 (by omega) 0 3 (by omega)) = 21000 := by
    have hstep1 : chunkedWindowTree ce3Dims 2 (by omega) 0 3 (by omega) =
        ParenTree.node (k := 1) (by omega) (by omega)
          (dpTree ce3Dims 0 1 (by omega))
          (chunkedWindowTree ce3Dims 2 (by omega) 2 3 (by omega)) := by
      conv => lhs; unfold chunkedWindowTree
      simp
    have hstep2 : chunkedWindowTree ce3Dims 2 (by omega) 2 3 (by omega) =
        dpTree ce3Dims 2 3 (by omega) :=
      chunkedWindowTree_eq_dpTree_of_le ce3Dims 2 (by omega) 2 3 (by omega) (by omega)
    rw [hstep1, hstep2]
    simp only [mulCost, mulCost_dpTree_eq_dpCost]
    rw [← buildDpTable_cost_eq ce3Dims (n := 4) (i := 0) (j := 1) (by omega) (by omega)]
    rw [← buildDpTable_cost_eq ce3Dims (n := 4) (i := 2) (j := 3) (by omega) (by omega)]
    decide
  exact ⟨hdp, hch, by omega⟩

-- ============================================================================
-- Section 9: Unified Master Soundness Theorem
-- ============================================================================

/-- Unified Wave 64 Master Soundness Theorem certifying:
    1. Universal ring-associative equivalence of ANY two parenthesizations over
       ANY `ExactSemiring R` (including `Int`, `Nat`, `ZMod`, `BoolSemiring`)
       for both dense matrices and batched rank-3 tensors.
    2. Global optimality and leftmost tie-breaking of exact `O(n^3)` matrix-chain
       DP (`dpTree`), plus bottom-up table equivalence (`buildDpTable`) and
       exact tetrahedral inner-loop count `6 * dpInnerIterations n = n*(n-1)*(n+1)`.
    3. Exact ring-associative equivalence, `n <= 50` global optimality, and
       strictly linear `O(n)` work bounds for both single-pass 50-matrix chunked
       reassociation (`chunkedDpOps n 50 <= 417 * n`) and multi-level
       hierarchical chunked DP (`hierDpOps n 50 <= 1250 * n`), plus guaranteed
       LTR/RTL dominance of `guardedChunkedTree`.
    4. Post-order `EvalPlan` stack-machine execution soundness and `MatIR`
       compiler pass semantic preservation.
    5. Concrete CLRS, Catalan-4, 50/51-matrix scaling, and negative-control
       witnesses. -/
theorem w64_opt_matrix_chain_dp_and_tensor_contraction_master_sound :
    -- (1) Universal matrix-chain & batched tensor-chain ring-associative equivalence
    (∀ {R : Type} [ExactSemiring R] (d : Nat → Nat)
      (mats : ∀ i, DMat R (d i) (d (i + 1))) {lo hi : Nat}
      (t1 t2 : ParenTree lo hi),
      evalTree d mats t1 = evalTree d mats t2) ∧
    (∀ {R : Type} [ExactSemiring R] (b : Nat) (d : Nat → Nat)
      (tensors : ∀ i, Tensor3 R b (d i) (d (i + 1))) {lo hi : Nat}
      (t1 t2 : ParenTree lo hi),
      evalTensorTree b d tensors t1 = evalTensorTree b d tensors t2) ∧
    -- (2) Global optimality & bottom-up tabular equivalence of O(n^3) DP
    (∀ (d : Nat → Nat) {lo hi : Nat} (t : ParenTree lo hi),
      mulCost d (dpTree d lo hi (parenTree_le t)) ≤ mulCost d t) ∧
    (∀ (d : Nat → Nat) {n i j : Nat}, i ≤ j → j < n →
      (buildDpTable d n).cost i j = dpCost d i j) ∧
    (∀ n : Nat, 6 * dpInnerIterations n = n * (n - 1) * (n + 1)) ∧
    -- (3) 50-matrix chunked & hierarchical reassociation: ring-exact, optimal <= 50, O(n)
    (∀ {R : Type} [ExactSemiring R] (d : Nat → Nat)
      (mats : ∀ i, DMat R (d i) (d (i + 1))) (lo hi : Nat) (h : lo ≤ hi),
      evalTree d mats (chunked50Tree d lo hi h) = evalLeftToRight d mats lo hi h) ∧
    (∀ (d : Nat → Nat) {lo hi : Nat}, hi - lo + 1 ≤ MC_EXACT_LIMIT → ∀ (t : ParenTree lo hi),
      mulCost d (chunked50Tree d lo hi (parenTree_le t)) ≤ mulCost d t) ∧
    (∀ n : Nat, chunkedDpOps n MC_EXACT_LIMIT (by decide) ≤ 417 * n) ∧
    (∀ m : Nat, hierDpOps m MC_EXACT_LIMIT (by decide) ≤ 1250 * m) ∧
    (∀ (d : Nat → Nat) (lo hi : Nat) (h : lo ≤ hi),
      mulCost d (guardedChunkedTree d MC_EXACT_LIMIT (by decide) lo hi h) ≤ ltrCost d lo hi ∧
      mulCost d (guardedChunkedTree d MC_EXACT_LIMIT (by decide) lo hi h) ≤ rtlCost d lo hi) ∧
    -- (4) Post-order EvalPlan execution & MatIR compiler optimization soundness
    (∀ {R : Type} [ExactSemiring R] (d : Nat → Nat)
      (mats : ∀ i, DMat R (d i) (d (i + 1))) {lo hi : Nat}
      (t : ParenTree lo hi) (stk : List (StackMat R d)),
      execOps d mats (compilePostOrder t) stk = some (⟨lo, hi, evalTree d mats t⟩ :: stk)) ∧
    (∀ {R : Type} [ExactSemiring R] (d : Nat → Nat)
      (mats : ∀ i, DMat R (d i) (d (i + 1))) {r c : Nat} (e : MatIR d r c),
      evalMatIR d mats (optimizeMatIR d e) = evalMatIR d mats e) ∧
    -- (5) Concrete witnesses & negative controls
    (dpCost clrsDims 0 5 = 15125 ∧
      dpInnerIterations 50 = 20825 ∧
      roundedMul (roundedMul 4 4) 8 ≠ roundedMul 4 (roundedMul 4 8)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ d mats lo hi t1 t2
    exact evalTree_equiv d mats t1 t2
  · intro R _ b d tensors lo hi t1 t2
    exact evalTensorTree_equiv b d tensors t1 t2
  · intro d lo hi t
    exact dpTree_global_optimal d t
  · intro d n i j hij hjn
    exact buildDpTable_cost_eq d hij hjn
  · intro n
    exact six_mul_dpInnerIterations n
  · intro R _ d mats lo hi h
    exact evalTree_chunked50_eq d mats lo hi h
  · intro d lo hi hle t
    exact chunked50Tree_global_optimal_le_50 d hle t
  · intro n
    exact chunkedDpOps_50_linear n
  · intro m
    exact hierDpOps_50_linear m
  · intro d lo hi h
    exact ⟨mulCost_guardedChunked_le_ltr d MC_EXACT_LIMIT (by decide) lo hi h,
           mulCost_guardedChunked_le_rtl d MC_EXACT_LIMIT (by decide) lo hi h⟩
  · intro R _ d mats lo hi t stk
    exact execOps_compilePostOrder d mats t stk
  · intro R _ d mats r c e
    exact evalMatIR_optimize d mats e
  · exact ⟨pw1_clrs_dpCost, dpInnerIterations_50, ce1_rounded_mul_not_associative⟩

end OptMatrixChainDpAndTensorContractionSound
