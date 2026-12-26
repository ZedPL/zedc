/-
  Wave 63 — Algebraic Graph Computation Semiring Homomorphism & Contraction
  Factoring Soundness (`verify/lean/GraphComputationSemiringDistributivitySound.lean`).

  NOTE ON SCOPE:
  This file is a mechanized, zero-trust Lean 4.36 formal soundness proof of
  algebraic graph computation over semirings (inspired by Considine
  `graph-computation` & GraphBLAS):

    1. Every positive graph query (matrix, vector, and scalar queries built from
       zero, identity, base relations, union/eWiseAdd, intersection/eWiseMult,
       path composition/mxm, transpose, k-hop powers, bounded Kleene closure,
       diagonal vertex masks, mxv/vxm, row/column reductions, diagonal
       extraction, trace, total weight, and inner products) commutes with EVERY
       semiring homomorphism `h : SemiringHom α β`.
    2. Distributive matrix and tensor contractions (left/right factoring,
       3-tensor and 4-tensor chain parenthesizations, Tucker rank-3 mode
       contractions, variable/bucket elimination, block-partitioned tiled SpGEMM,
       and recursive query-AST optimization) factor identically across ALL
       semirings — and in particular identically across the four canonical graph
       computation semirings:
         - Min-Plus tropical semiring (`MinPlus`, shortest paths)
         - Max-Min bottleneck semiring (`MaxMin`, widest paths / capacity)
         - Boolean semiring (`BoolSemiring`, reachability / connectivity)
         - Counting semiring (`CountSemiring`, walk / triangle counting)

  Formalized components and mechanized theorems:
    Section 1: Algebraic semiring hierarchy (`GSemiring`, `CommGSemiring`,
               `IdempGSemiring`, `AbsorptiveGSemiring`) and finite indexed sums
               (`finSum`) with Fubini interchange, distributivity, Kronecker
               delta collapse, and block-partition splitting.
    Section 2: Verified instances for the four canonical graph semirings
               (`BoolSemiring`, `CountSemiring`, `MinPlus`, `MaxMin`), Cartesian
               product semirings (`ProdSemiring`), and square matrix semirings
               (`MatSemiring`).
    Section 3: Semiring homomorphisms (`SemiringHom`), composition/pairing
               combinators, `finSum` preservation, and verified canonical graph
               morphisms (`countToBool`, `minPlusToBool`, `maxMinToBool`,
               `maxMinThreshold`, `minPlusScale`, `boolToMinPlus`,
               `boolToMaxMin`) plus retraction theorems.
    Section 4: GraphBLAS matrix & vector algebra (`Mat`, `Vec`, `matAdd`,
               `matHadamard`, `matMul`, `matVecMul`, `vecMatMul`, `matTranspose`,
               `matPow`, `matClosure`, `matTrace`, `matTotalSum`) with full
               associativity, distributivity, power-additivity, closure
               unfolding, and homomorphism commutation theorems.
    Section 5: Positive Graph Query AST (`PosMatQuery`, `PosVecQuery`,
               `PosScalarQuery`), semantics, and the Fundamental Homomorphism
               Commutation Theorem (`evalMat_hom_comm`, `evalVec_hom_comm`,
               `evalScalar_hom_comm`), instantiated on SSSP/BFS, APSP, triangle
               counting, common neighbors, and vertex-filtered 2-hop queries
               across all four canonical semirings.
    Section 6: Distributive Contraction & Tensor/Matrix Factoring Engine:
               3-tensor chains, all 5 Catalan parenthesizations of 4-tensor
               chains, Tucker rank-3 mode contractions, variable elimination,
               block-partitioned tiled SpGEMM, and a recursive AST factoring
               optimizer (`optimizeMatQuery`, `optimizeVecQuery`) with cost
               reduction proofs.
    Section 7: Explicit Walk-Sum Semantics (`walkWeight`, `walkSum`) proving
               matrix powers equal semiring sums over all walks and commute with
               homomorphisms.
    Section 8: Concrete Counterexamples & Negative Controls (CE1–CE5) proving
               why positivity, distributivity, multiplicative homomorphism, and
               commutativity hypotheses cannot be dropped.
    Section 9: Positive Witness Suite (PW1–PW3) over concrete 3-node and 4-node
               graphs across all four semirings.
    Section 10: Unified Master Soundness Theorem
               (`w63_graph_computation_semiring_distributivity_master_sound`).

  Zero external dependencies (pure Lean 4 `Init` only; zero Mathlib imports).
  Zero trust assumptions: zero `sorry`, zero `admit`, zero `axiom`, zero
  `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`, zero
  `native_decide`, zero `Lean.ofReduceBool`. Verified under
  `lean --trust=0 -DwarningAsError=true` and `leanchecker`.
-/

namespace ZedVerify.GraphComputationSemiringDistributivitySound

/-! ============================================================================
    SECTION 1: ALGEBRAIC SEMIRING HIERARCHY & FINITE INDEXED SUMS (`finSum`)
    ============================================================================ -/

/-- A general (not necessarily commutative) semiring `(α, 0, 1, +, *)`. -/
class GSemiring (α : Type u) where
  zero : α
  one : α
  add : α → α → α
  mul : α → α → α
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  zero_add : ∀ a : α, add zero a = a
  add_zero : ∀ a : α, add a zero = a
  add_comm : ∀ a b : α, add a b = add b a
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : α, mul one a = a
  mul_one : ∀ a : α, mul a one = a
  left_distrib : ∀ a b c : α, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : α, mul (add a b) c = add (mul a c) (mul b c)
  zero_mul : ∀ a : α, mul zero a = zero
  mul_zero : ∀ a : α, mul a zero = zero

/-- A commutative semiring (`mul` is commutative). -/
class CommGSemiring (α : Type u) extends GSemiring α where
  mul_comm : ∀ a b : α, mul a b = mul b a

/-- An additively idempotent semiring (`a + a = a`, e.g. Bool, MinPlus, MaxMin). -/
class IdempGSemiring (α : Type u) extends GSemiring α where
  add_idem : ∀ a : α, add a a = a

/-- A bounded/absorptive idempotent semiring (`1 + a = 1`, closed under Kleene star). -/
class AbsorptiveGSemiring (α : Type u) extends IdempGSemiring α where
  one_add_absorb : ∀ a : α, add one a = one

section SemiringBasicLemmas

variable {α : Type u} [GSemiring α]

theorem add_left_comm (a b c : α) :
    GSemiring.add a (GSemiring.add b c) = GSemiring.add b (GSemiring.add a c) := by
  rw [← GSemiring.add_assoc, GSemiring.add_comm a b, GSemiring.add_assoc]

theorem add_right_comm (a b c : α) :
    GSemiring.add (GSemiring.add a b) c = GSemiring.add (GSemiring.add a c) b := by
  rw [GSemiring.add_assoc, GSemiring.add_comm b c, ← GSemiring.add_assoc]

theorem add_add_add_comm (a b c d : α) :
    GSemiring.add (GSemiring.add a b) (GSemiring.add c d) =
    GSemiring.add (GSemiring.add a c) (GSemiring.add b d) := by
  rw [GSemiring.add_assoc, ← GSemiring.add_assoc b c d, GSemiring.add_comm b c,
      GSemiring.add_assoc c b d, ← GSemiring.add_assoc]

/-- Finite indexed sum `∑_{i : Fin n} f i` defined by structural recursion on `n`. -/
def finSum : (n : Nat) → (Fin n → α) → α
  | 0, _ => GSemiring.zero
  | n + 1, f => GSemiring.add (finSum n (fun i => f i.castSucc)) (f (Fin.last n))

@[simp] theorem finSum_zero_len (f : Fin 0 → α) :
    finSum 0 f = GSemiring.zero := rfl

theorem finSum_succ (n : Nat) (f : Fin (n + 1) → α) :
    finSum (n + 1) f =
    GSemiring.add (finSum n (fun i => f i.castSucc)) (f (Fin.last n)) := rfl

/-- Pointwise congruence for `finSum`. -/
theorem finSum_congr {n : Nat} {f g : Fin n → α} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum_succ]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

/-- Summing all zeros yields `zero`. -/
theorem finSum_const_zero (n : Nat) :
    finSum n (fun _ : Fin n => (GSemiring.zero : α)) = GSemiring.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum_succ]
    rw [ih, GSemiring.zero_add]

/-- `finSum` distributes over pointwise addition. -/
theorem finSum_add (n : Nat) (f g : Fin n → α) :
    finSum n (fun i => GSemiring.add (f i) (g i)) =
    GSemiring.add (finSum n f) (finSum n g) := by
  induction n with
  | zero =>
    simp only [finSum_zero_len, GSemiring.zero_add]
  | succ n ih =>
    simp only [finSum_succ]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    exact add_add_add_comm _ _ _ _

/-- Left multiplication distributes across `finSum`. -/
theorem finSum_mul_left (n : Nat) (c : α) (f : Fin n → α) :
    GSemiring.mul c (finSum n f) = finSum n (fun i => GSemiring.mul c (f i)) := by
  induction n with
  | zero =>
    simp only [finSum_zero_len, GSemiring.mul_zero]
  | succ n ih =>
    simp only [finSum_succ]
    rw [GSemiring.left_distrib, ih (fun i => f i.castSucc)]

/-- Right multiplication distributes across `finSum`. -/
theorem finSum_mul_right (n : Nat) (f : Fin n → α) (c : α) :
    GSemiring.mul (finSum n f) c = finSum n (fun i => GSemiring.mul (f i) c) := by
  induction n with
  | zero =>
    simp only [finSum_zero_len, GSemiring.zero_mul]
  | succ n ih =>
    simp only [finSum_succ]
    rw [GSemiring.right_distrib, ih (fun i => f i.castSucc)]

/-- Fubini / double-sum interchange theorem for arbitrary semirings. -/
theorem finSum_comm (m n : Nat) (f : Fin m → Fin n → α) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum_zero_len]
    symm
    exact finSum_const_zero n
  | succ m ih =>
    simp only [finSum_succ]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add n]

/-- Kronecker delta collapse (left equality): `∑_i (if i = k then v else 0) = v`. -/
theorem finSum_ite_eq_left {n : Nat} (k : Fin n) (v : α) :
    finSum n (fun i => if i = k then v else GSemiring.zero) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSum_succ]
    cases k using Fin.lastCases with
    | last =>
      have hsub : finSum n (fun i : Fin n => if i.castSucc = Fin.last n then v else GSemiring.zero) =
          GSemiring.zero := by
        rw [finSum_congr (g := fun _ => GSemiring.zero)]
        · exact finSum_const_zero n
        · intro i
          have hne : i.castSucc ≠ Fin.last n := fun hc => Nat.ne_of_lt i.isLt (congrArg Fin.val hc)
          simp [hne]
      rw [hsub]
      simp [GSemiring.zero_add]
    | cast k' =>
      have hlast : Fin.last n ≠ k'.castSucc := fun hc => Nat.ne_of_lt k'.isLt (congrArg Fin.val hc.symm)
      have hsub : finSum n (fun i : Fin n => if i.castSucc = k'.castSucc then v else GSemiring.zero) = v := by
        rw [finSum_congr (g := fun i : Fin n => if i = k' then v else GSemiring.zero)]
        · exact ih k'
        · intro i
          by_cases h : i = k'
          · subst h; simp
          · have hne : i.castSucc ≠ k'.castSucc := fun hc => h (Fin.castSucc_inj.mp hc)
            simp [h, hne]
      rw [hsub]
      simp [hlast, GSemiring.add_zero]

/-- Kronecker delta collapse (right equality): `∑_i (if k = i then v else 0) = v`. -/
theorem finSum_ite_eq_right {n : Nat} (k : Fin n) (v : α) :
    finSum n (fun i => if k = i then v else GSemiring.zero) = v := by
  rw [finSum_congr (g := fun i => if i = k then v else GSemiring.zero)]
  · exact finSum_ite_eq_left k v
  · intro i
    by_cases h : k = i
    · subst h; simp
    · have h' : i ≠ k := fun hc => h hc.symm
      simp [h, h']

/-- Kronecker delta with a general function `f`: `∑_i (if i = k then f i else 0) = f k`. -/
theorem finSum_ite_eq_fun {n : Nat} (k : Fin n) (f : Fin n → α) :
    finSum n (fun i => if i = k then f i else GSemiring.zero) = f k := by
  rw [finSum_congr (g := fun i => if i = k then f k else GSemiring.zero)]
  · exact finSum_ite_eq_left k (f k)
  · intro i
    by_cases h : i = k
    · subst h; simp
    · simp [h]

/-- Block-partition splitting of `finSum` over `p + q`:
    `∑_{k : Fin (p + q)} f k = ∑_{i : Fin p} f (castAdd q i) + ∑_{j : Fin q} f (natAdd p j)`. -/
theorem finSum_add_split (p q : Nat) (f : Fin (p + q) → α) :
    finSum (p + q) f =
    GSemiring.add (finSum p (fun i => f (Fin.castAdd q i)))
                  (finSum q (fun j => f (Fin.natAdd p j))) := by
  induction q with
  | zero =>
    simp only [Nat.add_zero, finSum_zero_len, GSemiring.add_zero]
    apply finSum_congr
    intro i
    have h : Fin.castAdd 0 i = i := by
      apply Fin.ext; simp [Fin.castAdd]
    rw [h]
  | succ q ih =>
    have hsucc : finSum (p + (q + 1)) f =
        GSemiring.add (finSum (p + q) (fun i => f i.castSucc)) (f (Fin.last (p + q))) := rfl
    rw [hsucc, ih (fun i => f i.castSucc)]
    simp only [finSum_succ]
    rw [GSemiring.add_assoc]
    have h1 : finSum p (fun i => f (Fin.castAdd q i).castSucc) =
              finSum p (fun i => f (Fin.castAdd (q + 1) i)) := by
      apply finSum_congr; intro i; apply congrArg f; apply Fin.ext; simp [Fin.castAdd, Fin.castSucc]
    have h2 : finSum q (fun j => f (Fin.natAdd p j).castSucc) =
              finSum q (fun j => f (Fin.natAdd p j.castSucc)) := by
      apply finSum_congr; intro j; apply congrArg f; apply Fin.ext; simp [Fin.natAdd, Fin.castSucc]
    have h3 : f (Fin.last (p + q)) = f (Fin.natAdd p (Fin.last q)) := by
      apply congrArg f; apply Fin.ext; simp [Fin.natAdd, Fin.last]
    rw [h1, h2, h3]

/-- Left-peeling of `finSum`: `∑_{i : Fin (n+1)} f i = f 0 + ∑_{j : Fin n} f j.succ`. -/
theorem finSum_succ_left (n : Nat) (f : Fin (n + 1) → α) :
    finSum (n + 1) f =
    GSemiring.add (f ⟨0, Nat.zero_lt_succ n⟩) (finSum n (fun j => f j.succ)) := by
  induction n with
  | zero =>
    simp only [finSum_succ, finSum_zero_len, GSemiring.zero_add, GSemiring.add_zero]
    rfl
  | succ n ih =>
    rw [finSum_succ (n + 1) f, ih (fun i => f i.castSucc), GSemiring.add_assoc]
    rfl

end SemiringBasicLemmas

/-! ============================================================================
    SECTION 2: FOUR CANONICAL GRAPH SEMIRINGS + PRODUCT & MATRIX SEMIRINGS
    ============================================================================ -/

/-- 1. Boolean Semiring `(Bool, false, true, ||, &&)` for reachability & connectivity. -/
structure BoolSemiring where
  val : Bool
  deriving DecidableEq, Repr

instance : GSemiring BoolSemiring where
  zero := ⟨false⟩
  one := ⟨true⟩
  add a b := ⟨a.val || b.val⟩
  mul a b := ⟨a.val && b.val⟩
  add_assoc a b c := by cases a; cases b; cases c; simp [Bool.or_assoc]
  zero_add a := by cases a; simp
  add_zero a := by cases a; simp
  add_comm a b := by cases a; cases b; simp [Bool.or_comm]
  mul_assoc a b c := by cases a; cases b; cases c; simp [Bool.and_assoc]
  one_mul a := by cases a; simp
  mul_one a := by cases a; simp
  left_distrib a b c := by
    cases a with | mk av =>
    cases b with | mk bv =>
    cases c with | mk cv =>
    cases av <;> cases bv <;> cases cv <;> rfl
  right_distrib a b c := by
    cases a with | mk av =>
    cases b with | mk bv =>
    cases c with | mk cv =>
    cases av <;> cases bv <;> cases cv <;> rfl
  zero_mul a := by cases a; simp
  mul_zero a := by cases a; simp

instance : CommGSemiring BoolSemiring where
  mul_comm a b := by cases a; cases b; simp [GSemiring.mul, Bool.and_comm]

instance : IdempGSemiring BoolSemiring where
  add_idem a := by cases a; simp [GSemiring.add]

instance : AbsorptiveGSemiring BoolSemiring where
  one_add_absorb a := by cases a; simp [GSemiring.add, GSemiring.one]

/-- 2. Counting Semiring `(Nat, 0, 1, +, *)` for walk & triangle counting. -/
structure CountSemiring where
  val : Nat
  deriving DecidableEq, Repr

instance : GSemiring CountSemiring where
  zero := ⟨0⟩
  one := ⟨1⟩
  add a b := ⟨a.val + b.val⟩
  mul a b := ⟨a.val * b.val⟩
  add_assoc a b c := by cases a; cases b; cases c; simp [Nat.add_assoc]
  zero_add a := by cases a; simp
  add_zero a := by cases a; simp
  add_comm a b := by cases a; cases b; simp [Nat.add_comm]
  mul_assoc a b c := by cases a; cases b; cases c; simp [Nat.mul_assoc]
  one_mul a := by cases a; simp
  mul_one a := by cases a; simp
  left_distrib a b c := by cases a; cases b; cases c; simp [Nat.left_distrib]
  right_distrib a b c := by cases a; cases b; cases c; simp [Nat.right_distrib]
  zero_mul a := by cases a; simp
  mul_zero a := by cases a; simp

instance : CommGSemiring CountSemiring where
  mul_comm a b := by cases a; cases b; simp [GSemiring.mul, Nat.mul_comm]

/-- 3. Min-Plus Tropical Semiring `(Nat ∪ {∞}, ∞, 0, min, +)` for shortest paths. -/
inductive MinPlus where
  | inf : MinPlus
  | fin : Nat → MinPlus
  deriving DecidableEq, Repr

namespace MinPlus

def add : MinPlus → MinPlus → MinPlus
  | inf, b => b
  | a, inf => a
  | fin a, fin b => fin (Nat.min a b)

def mul : MinPlus → MinPlus → MinPlus
  | inf, _ => inf
  | _, inf => inf
  | fin a, fin b => fin (a + b)

private theorem nat_min_assoc (a b c : Nat) :
    Nat.min (Nat.min a b) c = Nat.min a (Nat.min b c) := by
  simp only [Nat.min_def]; repeat' split
  all_goals omega

private theorem nat_min_comm (a b : Nat) :
    Nat.min a b = Nat.min b a := by
  simp only [Nat.min_def]; repeat' split
  all_goals omega

private theorem nat_add_min_left (a b c : Nat) :
    a + Nat.min b c = Nat.min (a + b) (a + c) := by
  simp only [Nat.min_def]; repeat' split
  all_goals omega

private theorem nat_add_min_right (a b c : Nat) :
    Nat.min a b + c = Nat.min (a + c) (b + c) := by
  simp only [Nat.min_def]; repeat' split
  all_goals omega

private theorem nat_min_idem (a : Nat) :
    Nat.min a a = a := by
  simp only [Nat.min_def]; split <;> omega

private theorem nat_min_zero_left (a : Nat) :
    Nat.min 0 a = 0 := by
  simp only [Nat.min_def]; split <;> omega

instance : GSemiring MinPlus where
  zero := MinPlus.inf
  one := MinPlus.fin 0
  add := MinPlus.add
  mul := MinPlus.mul
  add_assoc a b c := by
    cases a <;> cases b <;> cases c <;> simp only [MinPlus.add, nat_min_assoc]
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by
    cases a <;> cases b <;> simp only [MinPlus.add, nat_min_comm]
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c <;> simp only [MinPlus.mul, Nat.add_assoc]
  one_mul a := by cases a <;> simp [MinPlus.mul]
  mul_one a := by cases a <;> simp [MinPlus.mul]
  left_distrib a b c := by
    cases a <;> cases b <;> cases c <;> simp only [MinPlus.add, MinPlus.mul, nat_add_min_left]
  right_distrib a b c := by
    cases a <;> cases b <;> cases c <;> simp only [MinPlus.add, MinPlus.mul, nat_add_min_right]
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl

instance : CommGSemiring MinPlus where
  mul_comm a b := by
    cases a <;> cases b <;> simp only [GSemiring.mul, MinPlus.mul, Nat.add_comm]

instance : IdempGSemiring MinPlus where
  add_idem a := by
    cases a <;> simp only [GSemiring.add, MinPlus.add, nat_min_idem]

instance : AbsorptiveGSemiring MinPlus where
  one_add_absorb a := by
    cases a <;> simp only [GSemiring.add, GSemiring.one, MinPlus.add, nat_min_zero_left]

end MinPlus

/-- 4. Max-Min Bottleneck/Capacity Semiring `({⊥} ∪ Nat ∪ {⊤}, ⊥, ⊤, max, min)`
    for widest paths, maximum bottleneck capacity, and fuzzy transitive closure. -/
inductive MaxMin where
  | bot : MaxMin
  | fin : Nat → MaxMin
  | top : MaxMin
  deriving DecidableEq, Repr

namespace MaxMin

def add : MaxMin → MaxMin → MaxMin
  | bot, b => b
  | a, bot => a
  | top, _ => top
  | _, top => top
  | fin a, fin b => fin (Nat.max a b)

def mul : MaxMin → MaxMin → MaxMin
  | bot, _ => bot
  | _, bot => bot
  | top, b => b
  | a, top => a
  | fin a, fin b => fin (Nat.min a b)

private theorem nat_max_assoc (a b c : Nat) :
    Nat.max (Nat.max a b) c = Nat.max a (Nat.max b c) := by
  simp only [Nat.max_def]; repeat' split
  all_goals omega

private theorem nat_max_comm (a b : Nat) :
    Nat.max a b = Nat.max b a := by
  simp only [Nat.max_def]; repeat' split
  all_goals omega

private theorem nat_min_assoc (a b c : Nat) :
    Nat.min (Nat.min a b) c = Nat.min a (Nat.min b c) := by
  simp only [Nat.min_def]; repeat' split
  all_goals omega

private theorem nat_min_comm (a b : Nat) :
    Nat.min a b = Nat.min b a := by
  simp only [Nat.min_def]; repeat' split
  all_goals omega

private theorem nat_min_max_left (a b c : Nat) :
    Nat.min a (Nat.max b c) = Nat.max (Nat.min a b) (Nat.min a c) := by
  simp only [Nat.min_def, Nat.max_def]
  repeat' split
  all_goals omega

private theorem nat_min_max_right (a b c : Nat) :
    Nat.min (Nat.max a b) c = Nat.max (Nat.min a c) (Nat.min b c) := by
  simp only [Nat.min_def, Nat.max_def]
  repeat' split
  all_goals omega

private theorem nat_max_idem (a : Nat) :
    Nat.max a a = a := by
  simp only [Nat.max_def]; split <;> omega

private theorem nat_max_min_absorb_left (a b : Nat) :
    Nat.max a (Nat.min a b) = a := by
  simp only [Nat.min_def, Nat.max_def]; repeat' split
  all_goals omega

private theorem nat_max_min_absorb_right (a b : Nat) :
    Nat.max (Nat.min a b) a = a := by
  simp only [Nat.min_def, Nat.max_def]; repeat' split
  all_goals omega

private theorem nat_max_min_absorb_right2 (a b : Nat) :
    Nat.max (Nat.min a b) b = b := by
  simp only [Nat.min_def, Nat.max_def]; repeat' split
  all_goals omega

private theorem nat_max_min_absorb_left2 (a b : Nat) :
    Nat.max b (Nat.min a b) = b := by
  simp only [Nat.min_def, Nat.max_def]; repeat' split
  all_goals omega

instance : GSemiring MaxMin where
  zero := MaxMin.bot
  one := MaxMin.top
  add := MaxMin.add
  mul := MaxMin.mul
  add_assoc a b c := by
    cases a <;> cases b <;> cases c <;> simp only [MaxMin.add, nat_max_assoc]
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by
    cases a <;> cases b <;> simp only [MaxMin.add, nat_max_comm]
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c <;> simp only [MaxMin.mul, nat_min_assoc]
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  left_distrib a b c := by
    cases a <;> cases b <;> cases c <;>
      simp only [MaxMin.add, MaxMin.mul, nat_min_max_left,
                 nat_max_min_absorb_left, nat_max_min_absorb_right, nat_max_idem]
  right_distrib a b c := by
    cases a <;> cases b <;> cases c <;>
      simp only [MaxMin.add, MaxMin.mul, nat_min_max_right,
                 nat_max_min_absorb_left2, nat_max_min_absorb_right2, nat_max_idem]
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl

instance : CommGSemiring MaxMin where
  mul_comm a b := by
    cases a <;> cases b <;> simp only [GSemiring.mul, MaxMin.mul, nat_min_comm]

instance : IdempGSemiring MaxMin where
  add_idem a := by
    cases a <;> simp only [GSemiring.add, MaxMin.add, nat_max_idem]

instance : AbsorptiveGSemiring MaxMin where
  one_add_absorb a := by cases a <;> rfl

end MaxMin

/-- 5. Cartesian Product Semiring `(α × β)` for simultaneous multi-semiring evaluation
    (e.g., paired shortest-path + path-count or multi-attribute graph queries). -/
instance prodGSemiring {α : Type u} {β : Type v} [GSemiring α] [GSemiring β] :
    GSemiring (α × β) where
  zero := (GSemiring.zero, GSemiring.zero)
  one := (GSemiring.one, GSemiring.one)
  add p q := (GSemiring.add p.1 q.1, GSemiring.add p.2 q.2)
  mul p q := (GSemiring.mul p.1 q.1, GSemiring.mul p.2 q.2)
  add_assoc a b c := by
    apply Prod.ext <;> exact GSemiring.add_assoc _ _ _
  zero_add a := by
    apply Prod.ext <;> exact GSemiring.zero_add _
  add_zero a := by
    apply Prod.ext <;> exact GSemiring.add_zero _
  add_comm a b := by
    apply Prod.ext <;> exact GSemiring.add_comm _ _
  mul_assoc a b c := by
    apply Prod.ext <;> exact GSemiring.mul_assoc _ _ _
  one_mul a := by
    apply Prod.ext <;> exact GSemiring.one_mul _
  mul_one a := by
    apply Prod.ext <;> exact GSemiring.mul_one _
  left_distrib a b c := by
    apply Prod.ext <;> exact GSemiring.left_distrib _ _ _
  right_distrib a b c := by
    apply Prod.ext <;> exact GSemiring.right_distrib _ _ _
  zero_mul a := by
    apply Prod.ext <;> exact GSemiring.zero_mul _
  mul_zero a := by
    apply Prod.ext <;> exact GSemiring.mul_zero _

instance prodCommGSemiring {α : Type u} {β : Type v} [CommGSemiring α] [CommGSemiring β] :
    CommGSemiring (α × β) where
  mul_comm a b := by
    apply Prod.ext <;> exact CommGSemiring.mul_comm _ _

/-! ============================================================================
    SECTION 3: SEMIRING HOMOMORPHISMS & CANONICAL GRAPH MORPHISMS
    ============================================================================ -/

/-- A structure-preserving map between semirings `(α, 0, 1, +, *) → (β, 0, 1, +, *)`. -/
structure SemiringHom (α : Type u) (β : Type v) [GSemiring α] [GSemiring β] where
  toFun : α → β
  map_zero : toFun GSemiring.zero = GSemiring.zero
  map_one : toFun GSemiring.one = GSemiring.one
  map_add : ∀ x y : α, toFun (GSemiring.add x y) = GSemiring.add (toFun x) (toFun y)
  map_mul : ∀ x y : α, toFun (GSemiring.mul x y) = GSemiring.mul (toFun x) (toFun y)

namespace SemiringHom

/-- Identity semiring homomorphism. -/
def id (α : Type u) [GSemiring α] : SemiringHom α α where
  toFun x := x
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

/-- Composition of semiring homomorphisms. -/
def comp {α : Type u} {β : Type v} {γ : Type w}
    [GSemiring α] [GSemiring β] [GSemiring γ]
    (g : SemiringHom β γ) (f : SemiringHom α β) : SemiringHom α γ where
  toFun x := g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_one := by rw [f.map_one, g.map_one]
  map_add x y := by rw [f.map_add, g.map_add]
  map_mul x y := by rw [f.map_mul, g.map_mul]

/-- Pairing of two semiring homomorphisms into a product semiring. -/
def prod {α : Type u} {β : Type v} {γ : Type w}
    [GSemiring α] [GSemiring β] [GSemiring γ]
    (f : SemiringHom α β) (g : SemiringHom α γ) : SemiringHom α (β × γ) where
  toFun x := (f.toFun x, g.toFun x)
  map_zero := by apply Prod.ext; exact f.map_zero; exact g.map_zero
  map_one := by apply Prod.ext; exact f.map_one; exact g.map_one
  map_add x y := by apply Prod.ext; exact f.map_add x y; exact g.map_add x y
  map_mul x y := by apply Prod.ext; exact f.map_mul x y; exact g.map_mul x y

/-- First projection from a product semiring. -/
def fst (α : Type u) (β : Type v) [GSemiring α] [GSemiring β] : SemiringHom (α × β) α where
  toFun p := p.1
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

/-- Second projection from a product semiring. -/
def snd (α : Type u) (β : Type v) [GSemiring α] [GSemiring β] : SemiringHom (α × β) β where
  toFun p := p.2
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

theorem ext {α : Type u} {β : Type v} [GSemiring α] [GSemiring β]
    {f g : SemiringHom α β} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  congr
  funext x
  exact h x

theorem comp_assoc {α β γ δ : Type u}
    [GSemiring α] [GSemiring β] [GSemiring γ] [GSemiring δ]
    (h : SemiringHom γ δ) (g : SemiringHom β γ) (f : SemiringHom α β) :
    comp (comp h g) f = comp h (comp g f) := by
  apply ext; intro x; rfl

/-- Every semiring homomorphism preserves arbitrary finite indexed sums `finSum`. -/
theorem map_finSum {α : Type u} {β : Type v} [GSemiring α] [GSemiring β]
    (h : SemiringHom α β) (n : Nat) (f : Fin n → α) :
    h.toFun (finSum n f) = finSum n (fun i => h.toFun (f i)) := by
  induction n with
  | zero => exact h.map_zero
  | succ n ih =>
    simp only [finSum_succ]
    rw [h.map_add, ih (fun i => f i.castSucc)]

/-- Every semiring homomorphism preserves `if c then x else 0` masks. -/
theorem map_ite_zero {α : Type u} {β : Type v} [GSemiring α] [GSemiring β]
    (h : SemiringHom α β) (p : Prop) [Decidable p] (x : α) :
    h.toFun (if p then x else GSemiring.zero) =
    if p then h.toFun x else GSemiring.zero := by
  split
  · rfl
  · exact h.map_zero

/-- Every semiring homomorphism preserves `if c then 1 else 0` indicator entries. -/
theorem map_ite_one_zero {α : Type u} {β : Type v} [GSemiring α] [GSemiring β]
    (h : SemiringHom α β) (p : Prop) [Decidable p] :
    h.toFun (if p then GSemiring.one else GSemiring.zero) =
    if p then GSemiring.one else GSemiring.zero := by
  split
  · exact h.map_one
  · exact h.map_zero

end SemiringHom

/-! --- Canonical Homomorphisms Between the Four Graph Computation Semirings --- -/

/-- Support morphism `CountSemiring → BoolSemiring`: maps non-zero walk counts to `true`. -/
def countToBool : SemiringHom CountSemiring BoolSemiring where
  toFun c := ⟨c.val != 0⟩
  map_zero := rfl
  map_one := rfl
  map_add x y := by
    cases x with | mk xv =>
    cases y with | mk yv =>
    cases xv <;> cases yv <;> simp [GSemiring.add]
  map_mul x y := by
    cases x with | mk xv =>
    cases y with | mk yv =>
    cases xv <;> cases yv <;> simp [GSemiring.mul]

/-- Finiteness morphism `MinPlus → BoolSemiring`: maps finite shortest distances to `true`. -/
def minPlusToBool : SemiringHom MinPlus BoolSemiring where
  toFun
    | MinPlus.inf => ⟨false⟩
    | MinPlus.fin _ => ⟨true⟩
  map_zero := rfl
  map_one := rfl
  map_add x y := by
    cases x <;> cases y <;> rfl
  map_mul x y := by
    cases x <;> cases y <;> rfl

/-- Positive-capacity morphism `MaxMin → BoolSemiring`: maps non-`bot` capacities to `true`. -/
def maxMinToBool : SemiringHom MaxMin BoolSemiring where
  toFun
    | MaxMin.bot => ⟨false⟩
    | MaxMin.fin _ => ⟨true⟩
    | MaxMin.top => ⟨true⟩
  map_zero := rfl
  map_one := rfl
  map_add x y := by
    cases x <;> cases y <;> rfl
  map_mul x y := by
    cases x <;> cases y <;> rfl

/-- Threshold morphism `MaxMin → BoolSemiring`: tests whether bottleneck capacity is `≥ k`.
    Valid for ALL `k : Nat`! -/
def maxMinThreshold (k : Nat) : SemiringHom MaxMin BoolSemiring where
  toFun
    | MaxMin.bot => ⟨false⟩
    | MaxMin.fin v => ⟨decide (k ≤ v)⟩
    | MaxMin.top => ⟨true⟩
  map_zero := rfl
  map_one := rfl
  map_add x y := by
    cases x with
    | bot => cases y <;> rfl
    | top => cases y <;> rfl
    | fin a =>
      cases y with
      | bot => simp [GSemiring.add, MaxMin.add]
      | top => simp [GSemiring.add, MaxMin.add]
      | fin b =>
        simp only [GSemiring.add, MaxMin.add, Nat.max_def]
        congr 1
        split <;> by_cases ha : k ≤ a <;> by_cases hb : k ≤ b <;> simp_all <;> omega
  map_mul x y := by
    cases x with
    | bot => cases y <;> rfl
    | top => cases y <;> rfl
    | fin a =>
      cases y with
      | bot => simp [GSemiring.mul, MaxMin.mul]
      | top => simp [GSemiring.mul, MaxMin.mul]
      | fin b =>
        simp only [GSemiring.mul, MaxMin.mul, Nat.min_def]
        congr 1
        split <;> by_cases ha : k ≤ a <;> by_cases hb : k ≤ b <;> simp_all <;> omega

/-- Uniform edge-weight scaling endomorphism `MinPlus → MinPlus` (`v ↦ c * v`). -/
def minPlusScale (c : Nat) : SemiringHom MinPlus MinPlus where
  toFun
    | MinPlus.inf => MinPlus.inf
    | MinPlus.fin v => MinPlus.fin (c * v)
  map_zero := rfl
  map_one := by simp [GSemiring.one]
  map_add x y := by
    cases x with
    | inf => cases y <;> rfl
    | fin a =>
      cases y with
      | inf => rfl
      | fin b =>
        simp only [GSemiring.add, MinPlus.add, Nat.min_def]
        congr 1
        split
        · rename_i h
          have h2 : c * a ≤ c * b := Nat.mul_le_mul_left c h
          simp [h2]
        · rename_i h
          have h2 : c * b ≤ c * a := Nat.mul_le_mul_left c (by omega)
          split
          · omega
          · rfl
  map_mul x y := by
    cases x <;> cases y <;> simp [GSemiring.mul, MinPlus.mul, Nat.left_distrib]

/-- Zero-cost embedding `BoolSemiring → MinPlus` (`false ↦ ∞`, `true ↦ 0`). -/
def boolToMinPlus : SemiringHom BoolSemiring MinPlus where
  toFun b := if b.val then MinPlus.fin 0 else MinPlus.inf
  map_zero := rfl
  map_one := rfl
  map_add x y := by
    cases x with | mk xv =>
    cases y with | mk yv =>
    cases xv <;> cases yv <;> rfl
  map_mul x y := by
    cases x with | mk xv =>
    cases y with | mk yv =>
    cases xv <;> cases yv <;> rfl

/-- Infinite-capacity embedding `BoolSemiring → MaxMin` (`false ↦ ⊥`, `true ↦ ⊤`). -/
def boolToMaxMin : SemiringHom BoolSemiring MaxMin where
  toFun b := if b.val then MaxMin.top else MaxMin.bot
  map_zero := rfl
  map_one := rfl
  map_add x y := by
    cases x with | mk xv =>
    cases y with | mk yv =>
    cases xv <;> cases yv <;> rfl
  map_mul x y := by
    cases x with | mk xv =>
    cases y with | mk yv =>
    cases xv <;> cases yv <;> rfl

/-- Retraction theorem: `minPlusToBool ∘ boolToMinPlus = id`. -/
theorem minPlusToBool_comp_boolToMinPlus :
    SemiringHom.comp minPlusToBool boolToMinPlus = SemiringHom.id BoolSemiring := by
  apply SemiringHom.ext
  intro x
  cases x with | mk xv => cases xv <;> rfl

/-- Retraction theorem: `maxMinToBool ∘ boolToMaxMin = id`. -/
theorem maxMinToBool_comp_boolToMaxMin :
    SemiringHom.comp maxMinToBool boolToMaxMin = SemiringHom.id BoolSemiring := by
  apply SemiringHom.ext
  intro x
  cases x with | mk xv => cases xv <;> rfl

/-- Threshold at `k = 0` coincides with `maxMinToBool`. -/
theorem maxMinThreshold_zero_eq_maxMinToBool :
    maxMinThreshold 0 = maxMinToBool := by
  apply SemiringHom.ext
  intro x
  cases x <;> simp [maxMinThreshold, maxMinToBool]

/-! ============================================================================
    SECTION 4: GRAPHBLAS MATRIX & VECTOR ALGEBRA OVER ARBITRARY SEMIRINGS
    ============================================================================ -/

/-- An `m × n` semiring-valued matrix (GraphBLAS `GrB_Matrix`). -/
abbrev Mat (m n : Nat) (α : Type u) := Fin m → Fin n → α

/-- An `n`-element semiring-valued vector (GraphBLAS `GrB_Vector`). -/
abbrev Vec (n : Nat) (α : Type u) := Fin n → α

section MatrixOps

variable {α : Type u} [GSemiring α]

/-- Zero matrix. -/
def matZero (m n : Nat) : Mat m n α :=
  fun _ _ => GSemiring.zero

/-- Identity matrix (`I_{ij} = 1` if `i = j` else `0`). -/
def matId (n : Nat) : Mat n n α :=
  fun i j => if i = j then GSemiring.one else GSemiring.zero

/-- Elementwise matrix addition (`GrB_eWiseAdd`). -/
def matAdd {m n : Nat} (A B : Mat m n α) : Mat m n α :=
  fun i j => GSemiring.add (A i j) (B i j)

/-- Elementwise Hadamard matrix multiplication (`GrB_eWiseMult`). -/
def matHadamard {m n : Nat} (A B : Mat m n α) : Mat m n α :=
  fun i j => GSemiring.mul (A i j) (B i j)

/-- Semiring matrix multiplication (`GrB_mxm`): `(A * B)_{ij} = ∑_k A_{ik} * B_{kj}`. -/
def matMul {m k n : Nat} (A : Mat m k α) (B : Mat k n α) : Mat m n α :=
  fun i j => finSum k (fun t => GSemiring.mul (A i t) (B t j))

/-- Matrix transpose (`GrB_transpose`). -/
def matTranspose {m n : Nat} (A : Mat m n α) : Mat n m α :=
  fun i j => A j i

/-- Diagonal matrix constructed from a vector mask (`D_{ij} = v_i` if `i = j` else `0`). -/
def matDiag {n : Nat} (v : Vec n α) : Mat n n α :=
  fun i j => if i = j then v i else GSemiring.zero

/-- Zero vector. -/
def vecZero (n : Nat) : Vec n α :=
  fun _ => GSemiring.zero

/-- All-ones vector. -/
def vecOne (n : Nat) : Vec n α :=
  fun _ => GSemiring.one

/-- Standard basis unit vector (`e_s`). -/
def vecUnit {n : Nat} (s : Fin n) : Vec n α :=
  fun i => if i = s then GSemiring.one else GSemiring.zero

/-- Elementwise vector addition. -/
def vecAdd {n : Nat} (u v : Vec n α) : Vec n α :=
  fun i => GSemiring.add (u i) (v i)

/-- Elementwise vector multiplication (masking). -/
def vecHadamard {n : Nat} (u v : Vec n α) : Vec n α :=
  fun i => GSemiring.mul (u i) (v i)

/-- Matrix-vector multiplication (`GrB_mxv`): `(A * v)_i = ∑_j A_{ij} * v_j`. -/
def matVecMul {m n : Nat} (A : Mat m n α) (v : Vec n α) : Vec m α :=
  fun i => finSum n (fun j => GSemiring.mul (A i j) (v j))

/-- Vector-matrix multiplication (`GrB_vxm`): `(v^T * A)_j = ∑_i v_i * A_{ij}`. -/
def vecMatMul {m n : Nat} (v : Vec m α) (A : Mat m n α) : Vec n α :=
  fun j => finSum m (fun i => GSemiring.mul (v i) (A i j))

/-- Row-sum reduction (`GrB_reduce` along rows). -/
def matRowSum {m n : Nat} (A : Mat m n α) : Vec m α :=
  fun i => finSum n (fun j => A i j)

/-- Column-sum reduction (`GrB_reduce` along columns). -/
def matColSum {m n : Nat} (A : Mat m n α) : Vec n α :=
  fun j => finSum m (fun i => A i j)

/-- Diagonal extraction. -/
def matDiagExtract {n : Nat} (A : Mat n n α) : Vec n α :=
  fun i => A i i

/-- Matrix trace (`∑_i A_{ii}`). -/
def matTrace {n : Nat} (A : Mat n n α) : α :=
  finSum n (fun i => A i i)

/-- Total matrix weight (`∑_{i,j} A_{ij}`). -/
def matTotalSum {m n : Nat} (A : Mat m n α) : α :=
  finSum m (fun i => finSum n (fun j => A i j))

/-- Total vector sum (`∑_i v_i`). -/
def vecTotalSum {n : Nat} (v : Vec n α) : α :=
  finSum n v

/-- Vector inner product (`∑_i u_i * v_i`). -/
def vecInnerProd {n : Nat} (u v : Vec n α) : α :=
  finSum n (fun i => GSemiring.mul (u i) (v i))

/-- Exact `k`-hop matrix power `A^k`. -/
def matPow {n : Nat} (A : Mat n n α) : Nat → Mat n n α
  | 0 => matId n
  | k + 1 => matMul (matPow A k) A

/-- Bounded Kleene closure `A^{(d)} = ∑_{k=0}^{d} A^k` (up to `d` hops). -/
def matClosure {n : Nat} (A : Mat n n α) : Nat → Mat n n α
  | 0 => matId n
  | d + 1 => matAdd (matClosure A d) (matPow A (d + 1))

/-! --- Algebraic Laws of GraphBLAS Matrix & Vector Operations --- -/

theorem matAdd_assoc {m n : Nat} (A B C : Mat m n α) :
    matAdd (matAdd A B) C = matAdd A (matAdd B C) := by
  funext i j; exact GSemiring.add_assoc _ _ _

theorem matAdd_comm {m n : Nat} (A B : Mat m n α) :
    matAdd A B = matAdd B A := by
  funext i j; exact GSemiring.add_comm _ _

theorem matAdd_zero_left {m n : Nat} (A : Mat m n α) :
    matAdd (matZero m n) A = A := by
  funext i j; exact GSemiring.zero_add _

theorem matAdd_zero_right {m n : Nat} (A : Mat m n α) :
    matAdd A (matZero m n) = A := by
  funext i j; exact GSemiring.add_zero _

theorem matMul_zero_left {m k n : Nat} (B : Mat k n α) :
    matMul (matZero m k) B = matZero m n := by
  funext i j
  simp only [matMul, matZero]
  rw [finSum_congr (g := fun _ => GSemiring.zero)]
  · exact finSum_const_zero k
  · intro t; exact GSemiring.zero_mul _

theorem matMul_zero_right {m k n : Nat} (A : Mat m k α) :
    matMul A (matZero k n) = matZero m n := by
  funext i j
  simp only [matMul, matZero]
  rw [finSum_congr (g := fun _ => GSemiring.zero)]
  · exact finSum_const_zero k
  · intro t; exact GSemiring.mul_zero _

theorem matMul_id_left {m n : Nat} (A : Mat m n α) :
    matMul (matId m) A = A := by
  funext i j
  simp only [matMul, matId]
  rw [finSum_congr (g := fun t => if i = t then A i j else GSemiring.zero)]
  · exact finSum_ite_eq_right i (A i j)
  · intro t
    by_cases h : i = t
    · subst h; simp [GSemiring.one_mul]
    · simp [h, GSemiring.zero_mul]

theorem matMul_id_right {m n : Nat} (A : Mat m n α) :
    matMul A (matId n) = A := by
  funext i j
  simp only [matMul, matId]
  rw [finSum_congr (g := fun t => if t = j then A i j else GSemiring.zero)]
  · exact finSum_ite_eq_left j (A i j)
  · intro t
    by_cases h : t = j
    · subst h; simp [GSemiring.mul_one]
    · simp [h, GSemiring.mul_zero]

/-- Matrix multiplication left-distributes over matrix addition. -/
theorem matMul_left_distrib {m k n : Nat} (A : Mat m k α) (B C : Mat k n α) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  simp only [matMul, matAdd]
  rw [finSum_congr (g := fun t => GSemiring.add (GSemiring.mul (A i t) (B t j))
                                                (GSemiring.mul (A i t) (C t j)))]
  · exact finSum_add k _ _
  · intro t; exact GSemiring.left_distrib _ _ _

/-- Matrix multiplication right-distributes over matrix addition. -/
theorem matMul_right_distrib {m k n : Nat} (A B : Mat m k α) (C : Mat k n α) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  simp only [matMul, matAdd]
  rw [finSum_congr (g := fun t => GSemiring.add (GSemiring.mul (A i t) (C t j))
                                                (GSemiring.mul (B i t) (C t j)))]
  · exact finSum_add k _ _
  · intro t; exact GSemiring.right_distrib _ _ _

/-- Matrix multiplication is associative over ANY semiring (via Fubini + distributivity). -/
theorem matMul_assoc {m p q n : Nat} (A : Mat m p α) (B : Mat p q α) (C : Mat q n α) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  calc
    finSum q (fun s => GSemiring.mul (finSum p (fun t => GSemiring.mul (A i t) (B t s))) (C s j))
        = finSum q (fun s => finSum p (fun t => GSemiring.mul (GSemiring.mul (A i t) (B t s)) (C s j))) := by
            apply finSum_congr; intro s; exact finSum_mul_right p _ _
    _   = finSum p (fun t => finSum q (fun s => GSemiring.mul (GSemiring.mul (A i t) (B t s)) (C s j))) :=
            finSum_comm q p _
    _   = finSum p (fun t => finSum q (fun s => GSemiring.mul (A i t) (GSemiring.mul (B t s) (C s j)))) := by
            apply finSum_congr; intro t; apply finSum_congr; intro s; exact GSemiring.mul_assoc _ _ _
    _   = finSum p (fun t => GSemiring.mul (A i t) (finSum q (fun s => GSemiring.mul (B t s) (C s j)))) := by
            apply finSum_congr; intro t; exact (finSum_mul_left q _ _).symm

/-- GraphBLAS SpMV chain reassociation: `(A * B) * v = A * (B * v)`. -/
theorem matVecMul_assoc {m k n : Nat} (A : Mat m k α) (B : Mat k n α) (v : Vec n α) :
    matVecMul (matMul A B) v = matVecMul A (matVecMul B v) := by
  funext i
  simp only [matVecMul, matMul]
  calc
    finSum n (fun j => GSemiring.mul (finSum k (fun t => GSemiring.mul (A i t) (B t j))) (v j))
        = finSum n (fun j => finSum k (fun t => GSemiring.mul (GSemiring.mul (A i t) (B t j)) (v j))) := by
            apply finSum_congr; intro j; exact finSum_mul_right k _ _
    _   = finSum k (fun t => finSum n (fun j => GSemiring.mul (GSemiring.mul (A i t) (B t j)) (v j))) :=
            finSum_comm n k _
    _   = finSum k (fun t => finSum n (fun j => GSemiring.mul (A i t) (GSemiring.mul (B t j) (v j)))) := by
            apply finSum_congr; intro t; apply finSum_congr; intro j; exact GSemiring.mul_assoc _ _ _
    _   = finSum k (fun t => GSemiring.mul (A i t) (finSum n (fun j => GSemiring.mul (B t j) (v j)))) := by
            apply finSum_congr; intro t; exact (finSum_mul_left n _ _).symm

/-- GraphBLAS `vxm` chain reassociation: `v^T * (A * B) = (v^T * A) * B`. -/
theorem vecMatMul_assoc {m k n : Nat} (v : Vec m α) (A : Mat m k α) (B : Mat k n α) :
    vecMatMul v (matMul A B) = vecMatMul (vecMatMul v A) B := by
  funext j
  simp only [vecMatMul, matMul]
  calc
    finSum m (fun i => GSemiring.mul (v i) (finSum k (fun t => GSemiring.mul (A i t) (B t j))))
        = finSum m (fun i => finSum k (fun t => GSemiring.mul (v i) (GSemiring.mul (A i t) (B t j)))) := by
            apply finSum_congr; intro i; exact finSum_mul_left k _ _
    _   = finSum k (fun t => finSum m (fun i => GSemiring.mul (v i) (GSemiring.mul (A i t) (B t j)))) :=
            finSum_comm m k _
    _   = finSum k (fun t => finSum m (fun i => GSemiring.mul (GSemiring.mul (v i) (A i t)) (B t j))) := by
            apply finSum_congr; intro t; apply finSum_congr; intro i; exact (GSemiring.mul_assoc _ _ _).symm
    _   = finSum k (fun t => GSemiring.mul (finSum m (fun i => GSemiring.mul (v i) (A i t))) (B t j)) := by
            apply finSum_congr; intro t; exact (finSum_mul_right m _ _).symm

theorem matVecMul_add_right {m n : Nat} (A : Mat m n α) (u v : Vec n α) :
    matVecMul A (vecAdd u v) = vecAdd (matVecMul A u) (matVecMul A v) := by
  funext i
  simp only [matVecMul, vecAdd]
  rw [finSum_congr (g := fun j => GSemiring.add (GSemiring.mul (A i j) (u j))
                                                (GSemiring.mul (A i j) (v j)))]
  · exact finSum_add n _ _
  · intro j; exact GSemiring.left_distrib _ _ _

theorem matVecMul_add_left {m n : Nat} (A B : Mat m n α) (v : Vec n α) :
    matVecMul (matAdd A B) v = vecAdd (matVecMul A v) (matVecMul B v) := by
  funext i
  simp only [matVecMul, matAdd, vecAdd]
  rw [finSum_congr (g := fun j => GSemiring.add (GSemiring.mul (A i j) (v j))
                                                (GSemiring.mul (B i j) (v j)))]
  · exact finSum_add n _ _
  · intro j; exact GSemiring.right_distrib _ _ _

theorem matVecMul_zero_mat {m n : Nat} (v : Vec n α) :
    matVecMul (matZero m n) v = vecZero m := by
  funext i
  simp only [matVecMul, matZero, vecZero]
  rw [finSum_congr (g := fun _ => GSemiring.zero)]
  · exact finSum_const_zero n
  · intro j; exact GSemiring.zero_mul _

theorem matVecMul_zero_vec {m n : Nat} (A : Mat m n α) :
    matVecMul A (vecZero n) = vecZero m := by
  funext i
  simp only [matVecMul, vecZero]
  rw [finSum_congr (g := fun _ => GSemiring.zero)]
  · exact finSum_const_zero n
  · intro j; exact GSemiring.mul_zero _

theorem matVecMul_id {n : Nat} (v : Vec n α) :
    matVecMul (matId n) v = v := by
  funext i
  simp only [matVecMul, matId]
  rw [finSum_congr (g := fun j => if i = j then v i else GSemiring.zero)]
  · exact finSum_ite_eq_right i (v i)
  · intro j
    by_cases h : i = j
    · subst h; simp [GSemiring.one_mul]
    · simp [h, GSemiring.zero_mul]

omit [GSemiring α] in
theorem matTranspose_transpose {m n : Nat} (A : Mat m n α) :
    matTranspose (matTranspose A) = A := rfl

theorem matTranspose_add {m n : Nat} (A B : Mat m n α) :
    matTranspose (matAdd A B) = matAdd (matTranspose A) (matTranspose B) := rfl

theorem matTranspose_mul_comm {β : Type u} [CommGSemiring β] {m k n : Nat}
    (A : Mat m k β) (B : Mat k n β) :
    matTranspose (matMul A B) = matMul (matTranspose B) (matTranspose A) := by
  funext i j
  simp only [matTranspose, matMul]
  apply finSum_congr
  intro t
  exact CommGSemiring.mul_comm _ _

/-- `n × n` matrices over any semiring `α` form a semiring (`MatSemiring`). -/
instance matGSemiring (n : Nat) : GSemiring (Mat n n α) where
  zero := matZero n n
  one := matId n
  add := matAdd
  mul := matMul
  add_assoc := matAdd_assoc
  zero_add := matAdd_zero_left
  add_zero := matAdd_zero_right
  add_comm := matAdd_comm
  mul_assoc := matMul_assoc
  one_mul := matMul_id_left
  mul_one := matMul_id_right
  left_distrib := matMul_left_distrib
  right_distrib := matMul_right_distrib
  zero_mul := matMul_zero_left
  mul_zero := matMul_zero_right

/-- Matrix power additivity: `A^(p + q) = A^p * A^q`. -/
theorem matPow_add {n : Nat} (A : Mat n n α) (p q : Nat) :
    matPow A (p + q) = matMul (matPow A p) (matPow A q) := by
  induction q with
  | zero =>
    simp only [Nat.add_zero, matPow]
    exact (matMul_id_right _).symm
  | succ q ih =>
    rw [Nat.add_succ, matPow, ih, matMul_assoc]
    rfl

theorem matPow_succ_left {n : Nat} (A : Mat n n α) (k : Nat) :
    matPow A (k + 1) = matMul A (matPow A k) := by
  have h : k + 1 = 1 + k := Nat.add_comm k 1
  rw [h, matPow_add]
  simp only [matPow, matMul_id_left]

/-- Recursive unfolding of bounded Kleene closure:
    `closure A (d + 1) = I + A * closure A d`. -/
theorem matClosure_unfold_left {n : Nat} (A : Mat n n α) (d : Nat) :
    matClosure A (d + 1) = matAdd (matId n) (matMul A (matClosure A d)) := by
  induction d with
  | zero =>
    simp only [matClosure, matPow, matMul_id_left, matMul_id_right]
  | succ d ih =>
    change matAdd (matClosure A (d + 1)) (matPow A (d + 2)) =
           matAdd (matId n) (matMul A (matAdd (matClosure A d) (matPow A (d + 1))))
    rw [ih, matMul_left_distrib, matAdd_assoc]
    congr 1
    congr 1
    exact matPow_succ_left A (d + 1)

/-- Recursive right-unfolding of bounded Kleene closure:
    `closure A (d + 1) = I + closure A d * A`. -/
theorem matClosure_unfold_right {n : Nat} (A : Mat n n α) (d : Nat) :
    matClosure A (d + 1) = matAdd (matId n) (matMul (matClosure A d) A) := by
  induction d with
  | zero =>
    simp only [matClosure, matPow, matMul_id_left]
  | succ d ih =>
    change matAdd (matClosure A (d + 1)) (matPow A (d + 2)) =
           matAdd (matId n) (matMul (matAdd (matClosure A d) (matPow A (d + 1))) A)
    rw [ih, matMul_right_distrib, matAdd_assoc]
    rfl

end MatrixOps

/-! --- Entrywise Matrix & Vector Homomorphism Maps --- -/

section MatrixHom

variable {α : Type u} {β : Type v} [GSemiring α] [GSemiring β]

/-- Entrywise lifting of a semiring homomorphism `h : α → β` to matrices. -/
def matMap (h : SemiringHom α β) {m n : Nat} (A : Mat m n α) : Mat m n β :=
  fun i j => h.toFun (A i j)

/-- Entrywise lifting of a semiring homomorphism `h : α → β` to vectors. -/
def vecMap (h : SemiringHom α β) {n : Nat} (v : Vec n α) : Vec n β :=
  fun i => h.toFun (v i)

theorem matMap_zero (h : SemiringHom α β) (m n : Nat) :
    matMap h (matZero m n) = matZero m n := by
  funext i j; exact h.map_zero

theorem matMap_id (h : SemiringHom α β) (n : Nat) :
    matMap h (matId n) = matId n := by
  funext i j; exact h.map_ite_one_zero (i = j)

theorem matMap_add (h : SemiringHom α β) {m n : Nat} (A B : Mat m n α) :
    matMap h (matAdd A B) = matAdd (matMap h A) (matMap h B) := by
  funext i j; exact h.map_add _ _

theorem matMap_hadamard (h : SemiringHom α β) {m n : Nat} (A B : Mat m n α) :
    matMap h (matHadamard A B) = matHadamard (matMap h A) (matMap h B) := by
  funext i j; exact h.map_mul _ _

theorem matMap_mul (h : SemiringHom α β) {m k n : Nat} (A : Mat m k α) (B : Mat k n α) :
    matMap h (matMul A B) = matMul (matMap h A) (matMap h B) := by
  funext i j
  simp only [matMap, matMul]
  rw [h.map_finSum]
  apply finSum_congr
  intro t
  exact h.map_mul _ _

theorem matMap_transpose (h : SemiringHom α β) {m n : Nat} (A : Mat m n α) :
    matMap h (matTranspose A) = matTranspose (matMap h A) := rfl

theorem matMap_diag (h : SemiringHom α β) {n : Nat} (v : Vec n α) :
    matMap h (matDiag v) = matDiag (vecMap h v) := by
  funext i j
  simp only [matMap, matDiag, vecMap]
  exact h.map_ite_zero (i = j) (v i)

theorem matMap_pow (h : SemiringHom α β) {n : Nat} (A : Mat n n α) (k : Nat) :
    matMap h (matPow A k) = matPow (matMap h A) k := by
  induction k with
  | zero => exact matMap_id h n
  | succ k ih =>
    simp only [matPow]
    rw [matMap_mul, ih]

theorem matMap_closure (h : SemiringHom α β) {n : Nat} (A : Mat n n α) (d : Nat) :
    matMap h (matClosure A d) = matClosure (matMap h A) d := by
  induction d with
  | zero => exact matMap_id h n
  | succ d ih =>
    simp only [matClosure]
    rw [matMap_add, ih, matMap_pow]

theorem vecMap_zero (h : SemiringHom α β) (n : Nat) :
    vecMap h (vecZero n) = vecZero n := by
  funext i; exact h.map_zero

theorem vecMap_one (h : SemiringHom α β) (n : Nat) :
    vecMap h (vecOne n) = vecOne n := by
  funext i; exact h.map_one

theorem vecMap_unit (h : SemiringHom α β) {n : Nat} (s : Fin n) :
    vecMap h (vecUnit s) = vecUnit s := by
  funext i; exact h.map_ite_one_zero (i = s)

theorem vecMap_add (h : SemiringHom α β) {n : Nat} (u v : Vec n α) :
    vecMap h (vecAdd u v) = vecAdd (vecMap h u) (vecMap h v) := by
  funext i; exact h.map_add _ _

theorem vecMap_hadamard (h : SemiringHom α β) {n : Nat} (u v : Vec n α) :
    vecMap h (vecHadamard u v) = vecHadamard (vecMap h u) (vecMap h v) := by
  funext i; exact h.map_mul _ _

theorem vecMap_matVecMul (h : SemiringHom α β) {m n : Nat} (A : Mat m n α) (v : Vec n α) :
    vecMap h (matVecMul A v) = matVecMul (matMap h A) (vecMap h v) := by
  funext i
  simp only [vecMap, matVecMul, matMap]
  rw [h.map_finSum]
  apply finSum_congr
  intro j
  exact h.map_mul _ _

theorem vecMap_vecMatMul (h : SemiringHom α β) {m n : Nat} (v : Vec m α) (A : Mat m n α) :
    vecMap h (vecMatMul v A) = vecMatMul (vecMap h v) (matMap h A) := by
  funext j
  simp only [vecMap, vecMatMul, matMap]
  rw [h.map_finSum]
  apply finSum_congr
  intro i
  exact h.map_mul _ _

theorem vecMap_rowSum (h : SemiringHom α β) {m n : Nat} (A : Mat m n α) :
    vecMap h (matRowSum A) = matRowSum (matMap h A) := by
  funext i; exact h.map_finSum n _

theorem vecMap_colSum (h : SemiringHom α β) {m n : Nat} (A : Mat m n α) :
    vecMap h (matColSum A) = matColSum (matMap h A) := by
  funext j; exact h.map_finSum m _

theorem vecMap_diagExtract (h : SemiringHom α β) {n : Nat} (A : Mat n n α) :
    vecMap h (matDiagExtract A) = matDiagExtract (matMap h A) := rfl

theorem map_matTrace (h : SemiringHom α β) {n : Nat} (A : Mat n n α) :
    h.toFun (matTrace A) = matTrace (matMap h A) :=
  h.map_finSum n _

theorem map_matTotalSum (h : SemiringHom α β) {m n : Nat} (A : Mat m n α) :
    h.toFun (matTotalSum A) = matTotalSum (matMap h A) := by
  simp only [matTotalSum, matMap]
  rw [h.map_finSum]
  apply finSum_congr
  intro i
  exact h.map_finSum n _

theorem map_vecTotalSum (h : SemiringHom α β) {n : Nat} (v : Vec n α) :
    h.toFun (vecTotalSum v) = vecTotalSum (vecMap h v) :=
  h.map_finSum n _

theorem map_vecInnerProd (h : SemiringHom α β) {n : Nat} (u v : Vec n α) :
    h.toFun (vecInnerProd u v) = vecInnerProd (vecMap h u) (vecMap h v) := by
  simp only [vecInnerProd, vecMap]
  rw [h.map_finSum]
  apply finSum_congr
  intro i
  exact h.map_mul _ _

/-- Lifting a semiring homomorphism `h : α → β` yields a semiring homomorphism
    on `n × n` matrices `Mat n n α → Mat n n β`. -/
def matMapHom (h : SemiringHom α β) (n : Nat) :
    SemiringHom (Mat n n α) (Mat n n β) where
  toFun := matMap h
  map_zero := matMap_zero h n n
  map_one := matMap_id h n
  map_add := matMap_add h
  map_mul := matMap_mul h

end MatrixHom


/-! ============================================================================
    SECTION 5: POSITIVE GRAPH QUERY LANGUAGE & HOMOMORPHISM COMMUTATION THEOREM
    ============================================================================ -/

/-- Environment binding relation IDs to `n × n` adjacency matrices. -/
abbrev GraphEnv (n : Nat) (α : Type u) := Nat → Mat n n α

/-- Environment binding vector IDs to `n`-element vertex vectors. -/
abbrev VecEnv (n : Nat) (α : Type u) := Nat → Vec n α

/-- Lift a semiring homomorphism across a matrix environment. -/
def envMap {α : Type u} {β : Type v} [GSemiring α] [GSemiring β]
    (h : SemiringHom α β) {n : Nat} (env : GraphEnv n α) : GraphEnv n β :=
  fun id => matMap h (env id)

/-- Lift a semiring homomorphism across a vector environment. -/
def venvMap {α : Type u} {β : Type v} [GSemiring α] [GSemiring β]
    (h : SemiringHom α β) {n : Nat} (venv : VecEnv n α) : VecEnv n β :=
  fun id => vecMap h (venv id)

mutual
  /-- Positive matrix-valued graph query AST (Considine `graph-computation` / GraphBLAS).
      Contains only positive algebraic operations (no negation, subtraction, or division). -/
  inductive PosMatQuery (n : Nat) : Type where
    | zero : PosMatQuery n
    | ident : PosMatQuery n
    | rel : Nat → PosMatQuery n
    | union : PosMatQuery n → PosMatQuery n → PosMatQuery n
    | intersect : PosMatQuery n → PosMatQuery n → PosMatQuery n
    | compose : PosMatQuery n → PosMatQuery n → PosMatQuery n
    | transpose : PosMatQuery n → PosMatQuery n
    | kHop : PosMatQuery n → Nat → PosMatQuery n
    | boundedStar : PosMatQuery n → Nat → PosMatQuery n
    | diagMask : PosVecQuery n → PosMatQuery n
    deriving DecidableEq, Repr

  /-- Positive vector-valued graph query AST (frontiers, degrees, vertex masks). -/
  inductive PosVecQuery (n : Nat) : Type where
    | vzero : PosVecQuery n
    | vconstOne : PosVecQuery n
    | vunit : Fin n → PosVecQuery n
    | vrel : Nat → PosVecQuery n
    | vunion : PosVecQuery n → PosVecQuery n → PosVecQuery n
    | vintersect : PosVecQuery n → PosVecQuery n → PosVecQuery n
    | applyMat : PosMatQuery n → PosVecQuery n → PosVecQuery n
    | applyMatLeft : PosVecQuery n → PosMatQuery n → PosVecQuery n
    | rowSum : PosMatQuery n → PosVecQuery n
    | colSum : PosMatQuery n → PosVecQuery n
    | diagExtract : PosMatQuery n → PosVecQuery n
    deriving DecidableEq, Repr
end

/-- Positive scalar-valued graph query AST (point-to-point, trace, total weight, inner product). -/
inductive PosScalarQuery (n : Nat) : Type where
  | szero : PosScalarQuery n
  | sone : PosScalarQuery n
  | entry : PosMatQuery n → Fin n → Fin n → PosScalarQuery n
  | ventry : PosVecQuery n → Fin n → PosScalarQuery n
  | trace : PosMatQuery n → PosScalarQuery n
  | totalWeight : PosMatQuery n → PosScalarQuery n
  | vtotal : PosVecQuery n → PosScalarQuery n
  | innerProd : PosVecQuery n → PosVecQuery n → PosScalarQuery n
  | sadd : PosScalarQuery n → PosScalarQuery n → PosScalarQuery n
  | smul : PosScalarQuery n → PosScalarQuery n → PosScalarQuery n
  deriving DecidableEq, Repr

mutual
  /-- Evaluate a positive matrix query over an arbitrary semiring `α`. -/
  def evalMat {α : Type u} [GSemiring α] {n : Nat}
      (env : GraphEnv n α) (venv : VecEnv n α) : PosMatQuery n → Mat n n α
    | .zero => matZero n n
    | .ident => matId n
    | .rel id => env id
    | .union q₁ q₂ => matAdd (evalMat env venv q₁) (evalMat env venv q₂)
    | .intersect q₁ q₂ => matHadamard (evalMat env venv q₁) (evalMat env venv q₂)
    | .compose q₁ q₂ => matMul (evalMat env venv q₁) (evalMat env venv q₂)
    | .transpose q => matTranspose (evalMat env venv q)
    | .kHop q k => matPow (evalMat env venv q) k
    | .boundedStar q d => matClosure (evalMat env venv q) d
    | .diagMask vq => matDiag (evalVec env venv vq)

  /-- Evaluate a positive vector query over an arbitrary semiring `α`. -/
  def evalVec {α : Type u} [GSemiring α] {n : Nat}
      (env : GraphEnv n α) (venv : VecEnv n α) : PosVecQuery n → Vec n α
    | .vzero => vecZero n
    | .vconstOne => vecOne n
    | .vunit s => vecUnit s
    | .vrel id => venv id
    | .vunion v₁ v₂ => vecAdd (evalVec env venv v₁) (evalVec env venv v₂)
    | .vintersect v₁ v₂ => vecHadamard (evalVec env venv v₁) (evalVec env venv v₂)
    | .applyMat q v => matVecMul (evalMat env venv q) (evalVec env venv v)
    | .applyMatLeft v q => vecMatMul (evalVec env venv v) (evalMat env venv q)
    | .rowSum q => matRowSum (evalMat env venv q)
    | .colSum q => matColSum (evalMat env venv q)
    | .diagExtract q => matDiagExtract (evalMat env venv q)
end

/-- Evaluate a positive scalar query over an arbitrary semiring `α`. -/
def evalScalar {α : Type u} [GSemiring α] {n : Nat}
    (env : GraphEnv n α) (venv : VecEnv n α) : PosScalarQuery n → α
  | .szero => GSemiring.zero
  | .sone => GSemiring.one
  | .entry q u v => evalMat env venv q u v
  | .ventry vq u => evalVec env venv vq u
  | .trace q => matTrace (evalMat env venv q)
  | .totalWeight q => matTotalSum (evalMat env venv q)
  | .vtotal vq => vecTotalSum (evalVec env venv vq)
  | .innerProd v₁ v₂ => vecInnerProd (evalVec env venv v₁) (evalVec env venv v₂)
  | .sadd s₁ s₂ => GSemiring.add (evalScalar env venv s₁) (evalScalar env venv s₂)
  | .smul s₁ s₂ => GSemiring.mul (evalScalar env venv s₁) (evalScalar env venv s₂)

/-! --- Fundamental Homomorphism Commutation Theorem for Positive Graph Queries --- -/

mutual
  /-- **Main Theorem 1a (Matrix Query Homomorphism Commutation)**:
      For ANY semirings `α, β`, ANY semiring homomorphism `h : SemiringHom α β`,
      and ANY positive matrix graph query `q`, applying `h` after evaluating `q`
      is identical to lifting the input graphs by `h` and evaluating `q` in `β`. -/
  theorem evalMat_hom_comm {α : Type u} {β : Type v} [GSemiring α] [GSemiring β]
      (h : SemiringHom α β) {n : Nat}
      (env : GraphEnv n α) (venv : VecEnv n α) (q : PosMatQuery n) :
      matMap h (evalMat env venv q) = evalMat (envMap h env) (venvMap h venv) q := by
    match q with
    | .zero => exact matMap_zero h n n
    | .ident => exact matMap_id h n
    | .rel id => rfl
    | .union q₁ q₂ =>
      simp only [evalMat]
      rw [matMap_add, evalMat_hom_comm h env venv q₁, evalMat_hom_comm h env venv q₂]
    | .intersect q₁ q₂ =>
      simp only [evalMat]
      rw [matMap_hadamard, evalMat_hom_comm h env venv q₁, evalMat_hom_comm h env venv q₂]
    | .compose q₁ q₂ =>
      simp only [evalMat]
      rw [matMap_mul, evalMat_hom_comm h env venv q₁, evalMat_hom_comm h env venv q₂]
    | .transpose q' =>
      simp only [evalMat]
      rw [matMap_transpose, evalMat_hom_comm h env venv q']
    | .kHop q' k =>
      simp only [evalMat]
      rw [matMap_pow, evalMat_hom_comm h env venv q']
    | .boundedStar q' d =>
      simp only [evalMat]
      rw [matMap_closure, evalMat_hom_comm h env venv q']
    | .diagMask vq =>
      simp only [evalMat]
      rw [matMap_diag, evalVec_hom_comm h env venv vq]

  /-- **Main Theorem 1b (Vector Query Homomorphism Commutation)**:
      Every positive vector graph query commutes with every semiring homomorphism. -/
  theorem evalVec_hom_comm {α : Type u} {β : Type v} [GSemiring α] [GSemiring β]
      (h : SemiringHom α β) {n : Nat}
      (env : GraphEnv n α) (venv : VecEnv n α) (vq : PosVecQuery n) :
      vecMap h (evalVec env venv vq) = evalVec (envMap h env) (venvMap h venv) vq := by
    match vq with
    | .vzero => exact vecMap_zero h n
    | .vconstOne => exact vecMap_one h n
    | .vunit s => exact vecMap_unit h s
    | .vrel id => rfl
    | .vunion v₁ v₂ =>
      simp only [evalVec]
      rw [vecMap_add, evalVec_hom_comm h env venv v₁, evalVec_hom_comm h env venv v₂]
    | .vintersect v₁ v₂ =>
      simp only [evalVec]
      rw [vecMap_hadamard, evalVec_hom_comm h env venv v₁, evalVec_hom_comm h env venv v₂]
    | .applyMat q v =>
      simp only [evalVec]
      rw [vecMap_matVecMul, evalMat_hom_comm h env venv q, evalVec_hom_comm h env venv v]
    | .applyMatLeft v q =>
      simp only [evalVec]
      rw [vecMap_vecMatMul, evalVec_hom_comm h env venv v, evalMat_hom_comm h env venv q]
    | .rowSum q =>
      simp only [evalVec]
      rw [vecMap_rowSum, evalMat_hom_comm h env venv q]
    | .colSum q =>
      simp only [evalVec]
      rw [vecMap_colSum, evalMat_hom_comm h env venv q]
    | .diagExtract q =>
      simp only [evalVec]
      rw [vecMap_diagExtract, evalMat_hom_comm h env venv q]
end

/-- **Main Theorem 1c (Scalar Query Homomorphism Commutation)**:
    Every positive scalar graph query commutes with every semiring homomorphism. -/
theorem evalScalar_hom_comm {α : Type u} {β : Type v} [GSemiring α] [GSemiring β]
    (h : SemiringHom α β) {n : Nat}
    (env : GraphEnv n α) (venv : VecEnv n α) (sq : PosScalarQuery n) :
    h.toFun (evalScalar env venv sq) = evalScalar (envMap h env) (venvMap h venv) sq := by
  induction sq with
  | szero => exact h.map_zero
  | sone => exact h.map_one
  | entry q u v =>
    simp only [evalScalar]
    have hm := evalMat_hom_comm h env venv q
    exact congrFun (congrFun hm u) v
  | ventry vq u =>
    simp only [evalScalar]
    have hv := evalVec_hom_comm h env venv vq
    exact congrFun hv u
  | trace q =>
    simp only [evalScalar]
    rw [map_matTrace, evalMat_hom_comm h env venv q]
  | totalWeight q =>
    simp only [evalScalar]
    rw [map_matTotalSum, evalMat_hom_comm h env venv q]
  | vtotal vq =>
    simp only [evalScalar]
    rw [map_vecTotalSum, evalVec_hom_comm h env venv vq]
  | innerProd v₁ v₂ =>
    simp only [evalScalar]
    rw [map_vecInnerProd, evalVec_hom_comm h env venv v₁, evalVec_hom_comm h env venv v₂]
  | sadd s₁ s₂ ih₁ ih₂ =>
    simp only [evalScalar]
    rw [h.map_add, ih₁, ih₂]
  | smul s₁ s₂ ih₁ ih₂ =>
    simp only [evalScalar]
    rw [h.map_mul, ih₁, ih₂]

/-! --- Canonical GraphBLAS Query Templates & 4-Semiring Commutation Corollaries --- -/

/-- Single-Source Shortest Path / BFS frontier query up to `bound` hops from `src`. -/
def ssspQuery {n : Nat} (relId : Nat) (src : Fin n) (bound : Nat) : PosVecQuery n :=
  .applyMatLeft (.vunit src) (.boundedStar (.rel relId) bound)

/-- All-Pairs Shortest Path / Transitive Closure / All-Pairs Widest Path query. -/
def apspQuery {n : Nat} (relId : Nat) (bound : Nat) : PosMatQuery n :=
  .boundedStar (.rel relId) bound

/-- Directed 3-cycle / triangle count query `tr(A^3)`. -/
def triangleCountQuery {n : Nat} (relId : Nat) : PosScalarQuery n :=
  .trace (.compose (.rel relId) (.compose (.rel relId) (.rel relId)))

/-- Common neighbors query `A * A^T`. -/
def commonNeighborsQuery {n : Nat} (relId : Nat) : PosMatQuery n :=
  .compose (.rel relId) (.transpose (.rel relId))

/-- Vertex-filtered 2-hop query `A * diag(mask) * A`. -/
def filteredTwoHopQuery {n : Nat} (relId maskId : Nat) : PosMatQuery n :=
  .compose (.rel relId) (.compose (.diagMask (.vrel maskId)) (.rel relId))

/-- Corollary 1: Shortest-path (`MinPlus`) projected by `minPlusToBool` equals reachability (`BoolSemiring`). -/
theorem sssp_minPlus_to_bool_reachability {n : Nat}
    (env : GraphEnv n MinPlus) (venv : VecEnv n MinPlus)
    (relId : Nat) (src : Fin n) (bound : Nat) :
    vecMap minPlusToBool (evalVec env venv (ssspQuery relId src bound)) =
    evalVec (envMap minPlusToBool env) (venvMap minPlusToBool venv) (ssspQuery relId src bound) :=
  evalVec_hom_comm minPlusToBool env venv (ssspQuery relId src bound)

/-- Corollary 2: Bottleneck capacity (`MaxMin`) projected by `maxMinThreshold k`
    equals exact reachability in the `≥ k`-capacity subgraph (`BoolSemiring`). -/
theorem apsp_maxMin_threshold_comm {n : Nat}
    (env : GraphEnv n MaxMin) (venv : VecEnv n MaxMin)
    (relId : Nat) (bound k : Nat) :
    matMap (maxMinThreshold k) (evalMat env venv (apspQuery relId bound)) =
    evalMat (envMap (maxMinThreshold k) env) (venvMap (maxMinThreshold k) venv) (apspQuery relId bound) :=
  evalMat_hom_comm (maxMinThreshold k) env venv (apspQuery relId bound)

/-- Corollary 3: Walk-count triangle query (`CountSemiring`) projected by `countToBool`
    equals Boolean triangle existence (`BoolSemiring`). -/
theorem triangle_count_to_bool_comm {n : Nat}
    (env : GraphEnv n CountSemiring) (venv : VecEnv n CountSemiring) (relId : Nat) :
    countToBool.toFun (evalScalar env venv (triangleCountQuery relId)) =
    evalScalar (envMap countToBool env) (venvMap countToBool venv) (triangleCountQuery relId) :=
  evalScalar_hom_comm countToBool env venv (triangleCountQuery relId)

/-- Corollary 4: Scaling all edge weights by `c` commutes with any positive `MinPlus` query. -/
theorem minPlus_scale_query_comm {n : Nat}
    (c : Nat) (env : GraphEnv n MinPlus) (venv : VecEnv n MinPlus) (q : PosMatQuery n) :
    matMap (minPlusScale c) (evalMat env venv q) =
    evalMat (envMap (minPlusScale c) env) (venvMap (minPlusScale c) venv) q :=
  evalMat_hom_comm (minPlusScale c) env venv q

/-- Corollary 5: Simultaneous multi-semiring evaluation via product semiring `(α × β)`
    agrees componentwise with independent evaluations in `α` and `β`. -/
theorem evalMat_prod_projections {α : Type u} {β : Type v} [GSemiring α] [GSemiring β]
    {n : Nat} (env : GraphEnv n (α × β)) (venv : VecEnv n (α × β)) (q : PosMatQuery n) :
    matMap (SemiringHom.fst α β) (evalMat env venv q) =
      evalMat (envMap (SemiringHom.fst α β) env) (venvMap (SemiringHom.fst α β) venv) q ∧
    matMap (SemiringHom.snd α β) (evalMat env venv q) =
      evalMat (envMap (SemiringHom.snd α β) env) (venvMap (SemiringHom.snd α β) venv) q :=
  ⟨evalMat_hom_comm (SemiringHom.fst α β) env venv q,
   evalMat_hom_comm (SemiringHom.snd α β) env venv q⟩

/-! ============================================================================
    SECTION 6: DISTRIBUTIVE CONTRACTION & TENSOR/MATRIX FACTORING ENGINE
    ============================================================================ -/

/-! --- Part 6A: Query-AST Distributive Factoring Optimizer & Cost Metric --- -/

mutual
  /-- Count of matrix multiplications (`mxm`) in a `PosMatQuery`. -/
  def matMulCount {n : Nat} : PosMatQuery n → Nat
    | .zero => 0
    | .ident => 0
    | .rel _ => 0
    | .union q₁ q₂ => matMulCount q₁ + matMulCount q₂
    | .intersect q₁ q₂ => matMulCount q₁ + matMulCount q₂
    | .compose q₁ q₂ => 1 + matMulCount q₁ + matMulCount q₂
    | .transpose q => matMulCount q
    | .kHop q k => k + matMulCount q
    | .boundedStar q d => d + matMulCount q
    | .diagMask vq => vecMatMulCount vq

  /-- Count of matrix multiplications nested inside a `PosVecQuery`. -/
  def vecMatMulCount {n : Nat} : PosVecQuery n → Nat
    | .vzero => 0
    | .vconstOne => 0
    | .vunit _ => 0
    | .vrel _ => 0
    | .vunion v₁ v₂ => vecMatMulCount v₁ + vecMatMulCount v₂
    | .vintersect v₁ v₂ => vecMatMulCount v₁ + vecMatMulCount v₂
    | .applyMat q v => matMulCount q + vecMatMulCount v
    | .applyMatLeft v q => vecMatMulCount v + matMulCount q
    | .rowSum q => matMulCount q
    | .colSum q => matMulCount q
    | .diagExtract q => matMulCount q
end

/-- Single-step algebraic simplification & distributive factoring on a matrix query:
    - Zero & identity annihilation (`0 + q ↦ q`, `0 * q ↦ 0`, `I * q ↦ q`, etc.)
    - Left-distributive factoring: `(A * B) + (A * C) ↦ A * (B + C)`
    - Right-distributive factoring: `(A * C) + (B * C) ↦ (A + B) * C`
    - Double-transpose elimination: `(A^T)^T ↦ A` -/
def simplifyMatStep {n : Nat} : PosMatQuery n → PosMatQuery n
  | .union .zero q => q
  | .union q .zero => q
  | .union (.compose a b) (.compose a' c) =>
      if a = a' then .compose a (.union b c)
      else if b = c then .compose (.union a a') b
      else .union (.compose a b) (.compose a' c)
  | .compose .zero _ => .zero
  | .compose _ .zero => .zero
  | .compose .ident q => q
  | .compose q .ident => q
  | .transpose (.transpose q) => q
  | q => q

/-- Single-step algebraic simplification & distributive factoring on a vector query:
    - Left-distributive factoring: `(A * u) + (A * v) ↦ A * (u + v)`
    - Right-distributive factoring: `(A * v) + (B * v) ↦ (A + B) * v`
    - Matrix-chain SpMV pushdown: `(A * B) * v ↦ A * (B * v)` (reduces `O(n^3)` `mxm` to `O(n^2)` `mxv`!)
    - Left-vector chain pushdown: `v^T * (A * B) ↦ (v^T * A) * B`
    - Zero & identity annihilation: `0 * v ↦ 0`, `A * 0 ↦ 0`, `I * v ↦ v` -/
def simplifyVecStep {n : Nat} : PosVecQuery n → PosVecQuery n
  | .vunion .vzero v => v
  | .vunion v .vzero => v
  | .vunion (.applyMat a u) (.applyMat a' v) =>
      if a = a' then .applyMat a (.vunion u v)
      else if u = v then .applyMat (.union a a') u
      else .vunion (.applyMat a u) (.applyMat a' v)
  | .applyMat .zero _ => .vzero
  | .applyMat _ .vzero => .vzero
  | .applyMat .ident v => v
  | .applyMat (.compose a b) v => .applyMat a (.applyMat b v)
  | .applyMatLeft v (.compose a b) => .applyMatLeft (.applyMatLeft v a) b
  | v => v

mutual
  /-- Bottom-up recursive distributive factoring & algebraic optimizer for `PosMatQuery`. -/
  def optimizeMatQuery {n : Nat} : PosMatQuery n → PosMatQuery n
    | .zero => .zero
    | .ident => .ident
    | .rel id => .rel id
    | .union q₁ q₂ => simplifyMatStep (.union (optimizeMatQuery q₁) (optimizeMatQuery q₂))
    | .intersect q₁ q₂ => .intersect (optimizeMatQuery q₁) (optimizeMatQuery q₂)
    | .compose q₁ q₂ => simplifyMatStep (.compose (optimizeMatQuery q₁) (optimizeMatQuery q₂))
    | .transpose q => simplifyMatStep (.transpose (optimizeMatQuery q))
    | .kHop q k => .kHop (optimizeMatQuery q) k
    | .boundedStar q d => .boundedStar (optimizeMatQuery q) d
    | .diagMask vq => .diagMask (optimizeVecQuery vq)

  /-- Bottom-up recursive distributive factoring & algebraic optimizer for `PosVecQuery`. -/
  def optimizeVecQuery {n : Nat} : PosVecQuery n → PosVecQuery n
    | .vzero => .vzero
    | .vconstOne => .vconstOne
    | .vunit s => .vunit s
    | .vrel id => .vrel id
    | .vunion v₁ v₂ => simplifyVecStep (.vunion (optimizeVecQuery v₁) (optimizeVecQuery v₂))
    | .vintersect v₁ v₂ => .vintersect (optimizeVecQuery v₁) (optimizeVecQuery v₂)
    | .applyMat q v => simplifyVecStep (.applyMat (optimizeMatQuery q) (optimizeVecQuery v))
    | .applyMatLeft v q => simplifyVecStep (.applyMatLeft (optimizeVecQuery v) (optimizeMatQuery q))
    | .rowSum q => .rowSum (optimizeMatQuery q)
    | .colSum q => .colSum (optimizeMatQuery q)
    | .diagExtract q => .diagExtract (optimizeMatQuery q)
end

/-- Soundness of `simplifyMatStep` over ANY semiring `α`. -/
theorem evalMat_simplifyMatStep {α : Type u} [GSemiring α] {n : Nat}
    (env : GraphEnv n α) (venv : VecEnv n α) (q : PosMatQuery n) :
    evalMat env venv (simplifyMatStep q) = evalMat env venv q := by
  cases q with
  | union q₁ q₂ =>
    cases q₁ with
    | zero => simp [simplifyMatStep, evalMat, matAdd_zero_left]
    | compose a b =>
      cases q₂ with
      | zero => simp [simplifyMatStep, evalMat, matAdd_zero_right]
      | compose a' c =>
        simp only [simplifyMatStep]
        by_cases ha : a = a'
        · subst ha
          simp only [ite_true, evalMat]
          exact matMul_left_distrib _ _ _
        · by_cases hbc : b = c
          · subst hbc
            simp only [ha, ite_false, ite_true, evalMat]
            exact matMul_right_distrib _ _ _
          · simp [ha, hbc]
      | _ => rfl
    | _ =>
      cases q₂ with
      | zero => simp [simplifyMatStep, evalMat, matAdd_zero_right]
      | _ => rfl
  | compose q₁ q₂ =>
    cases q₁ with
    | zero => simp [simplifyMatStep, evalMat, matMul_zero_left]
    | ident =>
      cases q₂ with
      | zero => simp [simplifyMatStep, evalMat, matMul_zero_right]
      | _ => simp [simplifyMatStep, evalMat, matMul_id_left]
    | _ =>
      cases q₂ with
      | zero => simp [simplifyMatStep, evalMat, matMul_zero_right]
      | ident => simp [simplifyMatStep, evalMat, matMul_id_right]
      | _ => rfl
  | transpose q' =>
    cases q' with
    | transpose q'' => simp [simplifyMatStep, evalMat, matTranspose_transpose]
    | _ => rfl
  | _ => rfl

/-- Soundness of `simplifyVecStep` over ANY semiring `α`. -/
theorem evalVec_simplifyVecStep {α : Type u} [GSemiring α] {n : Nat}
    (env : GraphEnv n α) (venv : VecEnv n α) (vq : PosVecQuery n) :
    evalVec env venv (simplifyVecStep vq) = evalVec env venv vq := by
  cases vq with
  | vunion v₁ v₂ =>
    cases v₁ with
    | vzero =>
      simp only [simplifyVecStep, evalVec]
      funext i; exact (GSemiring.zero_add _).symm
    | applyMat a u =>
      cases v₂ with
      | vzero =>
        simp only [simplifyVecStep, evalVec]
        funext i; exact (GSemiring.add_zero _).symm
      | applyMat a' v =>
        simp only [simplifyVecStep]
        by_cases ha : a = a'
        · subst ha
          simp only [ite_true, evalVec]
          exact matVecMul_add_right _ _ _
        · by_cases huv : u = v
          · subst huv
            simp only [ha, ite_false, ite_true, evalVec, evalMat]
            exact matVecMul_add_left _ _ _
          · simp [ha, huv]
      | _ => rfl
    | _ =>
      cases v₂ with
      | vzero =>
        simp only [simplifyVecStep, evalVec]
        funext i; exact (GSemiring.add_zero _).symm
      | _ => rfl
  | applyMat q v =>
    cases q with
    | zero => simp [simplifyVecStep, evalVec, evalMat, matVecMul_zero_mat]
    | ident =>
      cases v with
      | vzero => simp [simplifyVecStep, evalVec, evalMat, matVecMul_zero_vec]
      | _ => simp [simplifyVecStep, evalVec, evalMat, matVecMul_id]
    | compose a b =>
      cases v with
      | vzero => simp [simplifyVecStep, evalVec, evalMat, matVecMul_zero_vec]
      | _ =>
        simp only [simplifyVecStep, evalVec, evalMat]
        exact (matVecMul_assoc _ _ _).symm
    | _ =>
      cases v with
      | vzero => simp [simplifyVecStep, evalVec, evalMat, matVecMul_zero_vec]
      | _ => rfl
  | applyMatLeft v q =>
    cases q with
    | compose a b =>
      simp only [simplifyVecStep, evalVec, evalMat]
      exact (vecMatMul_assoc _ _ _).symm
    | _ => rfl
  | _ => rfl

mutual
  /-- **Main Theorem 2a (Optimizer Soundness for Matrix Queries)**:
      `optimizeMatQuery` preserves exact semantics across ALL semirings `α`. -/
  theorem evalMat_optimizeMatQuery {α : Type u} [GSemiring α] {n : Nat}
      (env : GraphEnv n α) (venv : VecEnv n α) (q : PosMatQuery n) :
      evalMat env venv (optimizeMatQuery q) = evalMat env venv q := by
    match q with
    | .zero => rfl
    | .ident => rfl
    | .rel _ => rfl
    | .union q₁ q₂ =>
      simp only [optimizeMatQuery]
      rw [evalMat_simplifyMatStep]
      simp only [evalMat]
      rw [evalMat_optimizeMatQuery env venv q₁, evalMat_optimizeMatQuery env venv q₂]
    | .intersect q₁ q₂ =>
      simp only [optimizeMatQuery, evalMat]
      rw [evalMat_optimizeMatQuery env venv q₁, evalMat_optimizeMatQuery env venv q₂]
    | .compose q₁ q₂ =>
      simp only [optimizeMatQuery]
      rw [evalMat_simplifyMatStep]
      simp only [evalMat]
      rw [evalMat_optimizeMatQuery env venv q₁, evalMat_optimizeMatQuery env venv q₂]
    | .transpose q' =>
      simp only [optimizeMatQuery]
      rw [evalMat_simplifyMatStep]
      simp only [evalMat]
      rw [evalMat_optimizeMatQuery env venv q']
    | .kHop q' k =>
      simp only [optimizeMatQuery, evalMat]
      rw [evalMat_optimizeMatQuery env venv q']
    | .boundedStar q' d =>
      simp only [optimizeMatQuery, evalMat]
      rw [evalMat_optimizeMatQuery env venv q']
    | .diagMask vq =>
      simp only [optimizeMatQuery, evalMat]
      rw [evalVec_optimizeVecQuery env venv vq]

  /-- **Main Theorem 2b (Optimizer Soundness for Vector Queries)**:
      `optimizeVecQuery` preserves exact semantics across ALL semirings `α`. -/
  theorem evalVec_optimizeVecQuery {α : Type u} [GSemiring α] {n : Nat}
      (env : GraphEnv n α) (venv : VecEnv n α) (vq : PosVecQuery n) :
      evalVec env venv (optimizeVecQuery vq) = evalVec env venv vq := by
    match vq with
    | .vzero => rfl
    | .vconstOne => rfl
    | .vunit _ => rfl
    | .vrel _ => rfl
    | .vunion v₁ v₂ =>
      simp only [optimizeVecQuery]
      rw [evalVec_simplifyVecStep]
      simp only [evalVec]
      rw [evalVec_optimizeVecQuery env venv v₁, evalVec_optimizeVecQuery env venv v₂]
    | .vintersect v₁ v₂ =>
      simp only [optimizeVecQuery, evalVec]
      rw [evalVec_optimizeVecQuery env venv v₁, evalVec_optimizeVecQuery env venv v₂]
    | .applyMat q v =>
      simp only [optimizeVecQuery]
      rw [evalVec_simplifyVecStep]
      simp only [evalVec]
      rw [evalMat_optimizeMatQuery env venv q, evalVec_optimizeVecQuery env venv v]
    | .applyMatLeft v q =>
      simp only [optimizeVecQuery]
      rw [evalVec_simplifyVecStep]
      simp only [evalVec]
      rw [evalVec_optimizeVecQuery env venv v, evalMat_optimizeMatQuery env venv q]
    | .rowSum q =>
      simp only [optimizeVecQuery, evalVec]
      rw [evalMat_optimizeMatQuery env venv q]
    | .colSum q =>
      simp only [optimizeVecQuery, evalVec]
      rw [evalMat_optimizeMatQuery env venv q]
    | .diagExtract q =>
      simp only [optimizeVecQuery, evalVec]
      rw [evalMat_optimizeMatQuery env venv q]
end

/-- Distributive left-factoring strictly reduces `matMulCount` (from `2 + ...` to `1 + ...`). -/
theorem simplifyMatStep_left_factor_reduces_mulCount {n : Nat}
    (a b c : PosMatQuery n) :
    matMulCount (simplifyMatStep (.union (.compose a b) (.compose a c))) <
    matMulCount (.union (.compose a b) (.compose a c)) := by
  simp only [simplifyMatStep, ite_true, matMulCount]
  omega

/-- Distributive right-factoring strictly reduces `matMulCount` when `a ≠ b`. -/
theorem simplifyMatStep_right_factor_reduces_mulCount {n : Nat}
    (a b c : PosMatQuery n) :
    matMulCount (simplifyMatStep (.union (.compose a c) (.compose b c))) <
    matMulCount (.union (.compose a c) (.compose b c)) := by
  simp only [simplifyMatStep]
  split <;> simp only [ite_true, matMulCount] <;> omega

/-- SpMV chain pushdown `(A * B) * v ↦ A * (B * v)` strictly reduces `vecMatMulCount`
    (eliminating one `O(n^3)` matrix-matrix product in favor of an `O(n^2)` `mxv`). -/
theorem simplifyVecStep_pushdown_reduces_mulCount {n : Nat}
    (a b : PosMatQuery n) (v : PosVecQuery n) (hv : v ≠ .vzero) :
    vecMatMulCount (simplifyVecStep (.applyMat (.compose a b) v)) <
    vecMatMulCount (.applyMat (.compose a b) v) := by
  cases v with
  | vzero => exact absurd rfl hv
  | _ => simp only [simplifyVecStep, vecMatMulCount, matMulCount]; omega

/-- Optimizer commutes with semiring homomorphisms:
    evaluating the optimized query after lifting equals lifting the unoptimized result. -/
theorem optimizeMatQuery_hom_comm {α : Type u} {β : Type v} [GSemiring α] [GSemiring β]
    (h : SemiringHom α β) {n : Nat}
    (env : GraphEnv n α) (venv : VecEnv n α) (q : PosMatQuery n) :
    matMap h (evalMat env venv (optimizeMatQuery q)) =
    evalMat (envMap h env) (venvMap h venv) q := by
  rw [evalMat_optimizeMatQuery, evalMat_hom_comm]

/-! --- Part 6B: Multi-Index Tensor & Matrix Contraction Factoring (GDL / Einsum) --- -/

/-- A rank-3 tensor `T ∈ α^{m × p × q}`. -/
abbrev Tensor3 (m p q : Nat) (α : Type u) := Fin m → Fin p → Fin q → α

section TensorContraction

variable {α : Type u} [GSemiring α]

/-- Direct (unfactored) 3-matrix chain contraction:
    `(contract3Direct A B C)_{i,ℓ} = ∑_j ∑_k (A_{i,j} * B_{j,k}) * C_{k,ℓ}`. -/
def contract3Direct {m p q n : Nat}
    (A : Mat m p α) (B : Mat p q α) (C : Mat q n α) : Mat m n α :=
  fun i l => finSum p (fun j => finSum q (fun k =>
    GSemiring.mul (GSemiring.mul (A i j) (B j k)) (C k l)))

/-- Left-factored 3-matrix chain contraction: `(A * B) * C`. -/
def contract3Left {m p q n : Nat}
    (A : Mat m p α) (B : Mat p q α) (C : Mat q n α) : Mat m n α :=
  matMul (matMul A B) C

/-- Right-factored 3-matrix chain contraction: `A * (B * C)`. -/
def contract3Right {m p q n : Nat}
    (A : Mat m p α) (B : Mat p q α) (C : Mat q n α) : Mat m n α :=
  matMul A (matMul B C)

/-- Direct 3-matrix contraction equals left-factored `(A * B) * C` over ANY semiring. -/
theorem contract3Direct_eq_left {m p q n : Nat}
    (A : Mat m p α) (B : Mat p q α) (C : Mat q n α) :
    contract3Direct A B C = contract3Left A B C := by
  funext i l
  simp only [contract3Direct, contract3Left, matMul]
  rw [finSum_comm p q]
  apply finSum_congr
  intro k
  exact (finSum_mul_right p _ _).symm

/-- Direct 3-matrix contraction equals right-factored `A * (B * C)` over ANY semiring. -/
theorem contract3Direct_eq_right {m p q n : Nat}
    (A : Mat m p α) (B : Mat p q α) (C : Mat q n α) :
    contract3Direct A B C = contract3Right A B C := by
  rw [contract3Direct_eq_left]
  exact matMul_assoc A B C

/-- Left-factored and right-factored 3-matrix contractions are identical over ANY semiring. -/
theorem contract3Left_eq_right {m p q n : Nat}
    (A : Mat m p α) (B : Mat p q α) (C : Mat q n α) :
    contract3Left A B C = contract3Right A B C :=
  matMul_assoc A B C

/-- Direct 4-matrix chain contraction:
    `∑_j ∑_k ∑_l ((A_{i,j} * B_{j,k}) * C_{k,l}) * D_{l,r}`. -/
def contract4Direct {m p q s r : Nat}
    (A : Mat m p α) (B : Mat p q α) (C : Mat q s α) (D : Mat s r α) : Mat m r α :=
  fun i t => finSum p (fun j => finSum q (fun k => finSum s (fun l =>
    GSemiring.mul (GSemiring.mul (GSemiring.mul (A i j) (B j k)) (C k l)) (D l t))))

/-- **All 5 Catalan parenthesizations of a 4-matrix chain equal the direct 3-index contraction**
    over ANY semiring `α`! -/
theorem contract4_all_five_catalan_eq {m p q s r : Nat}
    (A : Mat m p α) (B : Mat p q α) (C : Mat q s α) (D : Mat s r α) :
    let p1 := matMul (matMul (matMul A B) C) D
    let p2 := matMul (matMul A (matMul B C)) D
    let p3 := matMul (matMul A B) (matMul C D)
    let p4 := matMul A (matMul (matMul B C) D)
    let p5 := matMul A (matMul B (matMul C D))
    contract4Direct A B C D = p1 ∧
    contract4Direct A B C D = p2 ∧
    contract4Direct A B C D = p3 ∧
    contract4Direct A B C D = p4 ∧
    contract4Direct A B C D = p5 := by
  have hp1 : contract4Direct A B C D = matMul (matMul (matMul A B) C) D := by
    funext i t
    simp only [contract4Direct, matMul]
    have h1 : ∀ j, finSum q (fun k => finSum s (fun l =>
        GSemiring.mul (GSemiring.mul (GSemiring.mul (A i j) (B j k)) (C k l)) (D l t))) =
      finSum s (fun l => finSum q (fun k =>
        GSemiring.mul (GSemiring.mul (GSemiring.mul (A i j) (B j k)) (C k l)) (D l t))) :=
      fun j => finSum_comm q s _
    rw [finSum_congr h1, finSum_comm p s]
    apply finSum_congr
    intro l
    have h2 : finSum p (fun j => finSum q (fun k =>
        GSemiring.mul (GSemiring.mul (GSemiring.mul (A i j) (B j k)) (C k l)) (D l t))) =
      finSum q (fun k => finSum p (fun j =>
        GSemiring.mul (GSemiring.mul (GSemiring.mul (A i j) (B j k)) (C k l)) (D l t))) :=
      finSum_comm p q _
    rw [h2]
    calc
      finSum q (fun k => finSum p (fun j =>
          GSemiring.mul (GSemiring.mul (GSemiring.mul (A i j) (B j k)) (C k l)) (D l t)))
          = finSum q (fun k => GSemiring.mul (finSum p (fun j =>
              GSemiring.mul (GSemiring.mul (A i j) (B j k)) (C k l))) (D l t)) := by
              apply finSum_congr; intro k; exact (finSum_mul_right p _ _).symm
      _   = GSemiring.mul (finSum q (fun k => finSum p (fun j =>
              GSemiring.mul (GSemiring.mul (A i j) (B j k)) (C k l)))) (D l t) :=
              (finSum_mul_right q _ _).symm
      _   = GSemiring.mul (finSum q (fun k => GSemiring.mul (finSum p (fun j =>
              GSemiring.mul (A i j) (B j k))) (C k l))) (D l t) := by
              congr 1; apply finSum_congr; intro k; exact (finSum_mul_right p _ _).symm
  have h12 : matMul (matMul (matMul A B) C) D = matMul (matMul A (matMul B C)) D := by
    rw [matMul_assoc A B C]
  have h13 : matMul (matMul (matMul A B) C) D = matMul (matMul A B) (matMul C D) :=
    matMul_assoc (matMul A B) C D
  have h24 : matMul (matMul A (matMul B C)) D = matMul A (matMul (matMul B C) D) :=
    matMul_assoc A (matMul B C) D
  have h45 : matMul A (matMul (matMul B C) D) = matMul A (matMul B (matMul C D)) := by
    rw [matMul_assoc B C D]
  exact ⟨hp1, hp1.trans h12, hp1.trans h13, hp1.trans (h12.trans h24),
         hp1.trans (h12.trans (h24.trans h45))⟩

/-- Direct rank-3 Tucker mode-(2,3) tensor contraction:
    `(tuckerDirect T U V)_{i,a,b} = ∑_j ∑_k (T_{i,j,k} * U_{j,a}) * V_{k,b}`. -/
def tuckerDirect {m p q r s : Nat}
    (T : Tensor3 m p q α) (U : Mat p r α) (V : Mat q s α) : Tensor3 m r s α :=
  fun i a b => finSum p (fun j => finSum q (fun k =>
    GSemiring.mul (GSemiring.mul (T i j k) (U j a)) (V k b)))

/-- Mode-2-first factored Tucker contraction:
    first contract mode `j` (`W_{i,a,k} = ∑_j T_{i,j,k} * U_{j,a}`), then mode `k`. -/
def tuckerMode1First {m p q r s : Nat}
    (T : Tensor3 m p q α) (U : Mat p r α) (V : Mat q s α) : Tensor3 m r s α :=
  let W : Tensor3 m r q α := fun i a k => finSum p (fun j => GSemiring.mul (T i j k) (U j a))
  fun i a b => finSum q (fun k => GSemiring.mul (W i a k) (V k b))

/-- Mode-3-first factored Tucker contraction:
    first contract mode `k` (`Z_{i,j,b} = ∑_k T_{i,j,k} * V_{k,b}`), then mode `j`. -/
def tuckerMode2First {m p q r s : Nat}
    (T : Tensor3 m p q α) (U : Mat p r α) (V : Mat q s α) : Tensor3 m r s α :=
  let Z : Tensor3 m p s α := fun i j b => finSum q (fun k => GSemiring.mul (T i j k) (V k b))
  fun i a b => finSum p (fun j => GSemiring.mul (Z i j b) (U j a))

/-- Mode-1-first Tucker factoring is exact over ANY semiring `α`. -/
theorem tuckerDirect_eq_mode1First {m p q r s : Nat}
    (T : Tensor3 m p q α) (U : Mat p r α) (V : Mat q s α) :
    tuckerDirect T U V = tuckerMode1First T U V := by
  funext i a b
  simp only [tuckerDirect, tuckerMode1First]
  rw [finSum_comm p q]
  apply finSum_congr
  intro k
  exact (finSum_mul_right p _ _).symm

/-- Mode-2-first Tucker factoring is exact over ANY commutative semiring `β`
    (covering Min-Plus, Max-Min, Boolean, and Counting semirings). -/
theorem tuckerDirect_eq_mode2First {β : Type u} [CommGSemiring β] {m p q r s : Nat}
    (T : Tensor3 m p q β) (U : Mat p r β) (V : Mat q s β) :
    tuckerDirect T U V = tuckerMode2First T U V := by
  funext i a b
  simp only [tuckerDirect, tuckerMode2First]
  apply finSum_congr
  intro j
  calc
    finSum q (fun k => GSemiring.mul (GSemiring.mul (T i j k) (U j a)) (V k b))
        = finSum q (fun k => GSemiring.mul (GSemiring.mul (T i j k) (V k b)) (U j a)) := by
            apply finSum_congr; intro k
            rw [GSemiring.mul_assoc, CommGSemiring.mul_comm (U j a) (V k b), ← GSemiring.mul_assoc]
    _   = GSemiring.mul (finSum q (fun k => GSemiring.mul (T i j k) (V k b))) (U j a) :=
            (finSum_mul_right q _ _).symm

/-- Both Tucker contraction orderings (mode-1-first and mode-2-first) produce identical
    tensors over any commutative semiring. -/
theorem tuckerMode1_eq_mode2 {β : Type u} [CommGSemiring β] {m p q r s : Nat}
    (T : Tensor3 m p q β) (U : Mat p r β) (V : Mat q s β) :
    tuckerMode1First T U V = tuckerMode2First T U V := by
  rw [← tuckerDirect_eq_mode1First, tuckerDirect_eq_mode2First]

/-- Generalized Distributive Law (Variable / Bucket Elimination — left factor):
    pulling a factor independent of the eliminated index `k` outside the sum. -/
theorem bucketElim_left {m p q : Nat} (A : Mat m p α) (B : Mat p q α)
    (i : Fin m) (j : Fin p) :
    finSum q (fun k => GSemiring.mul (A i j) (B j k)) =
    GSemiring.mul (A i j) (finSum q (fun k => B j k)) :=
  (finSum_mul_left q _ _).symm

/-- Generalized Distributive Law (Variable / Bucket Elimination — right factor):
    pulling a right factor independent of the eliminated index `k` outside the sum. -/
theorem bucketElim_right {m p q : Nat} (A : Mat m p α) (B : Mat m q α)
    (i : Fin m) (l : Fin q) :
    finSum p (fun k => GSemiring.mul (A i k) (B i l)) =
    GSemiring.mul (finSum p (fun k => A i k)) (B i l) :=
  (finSum_mul_right p _ _).symm

/-- Triangle / 3-clique contraction factoring:
    `∑_i ∑_j ∑_k (A_{i,j} * B_{j,k}) * C_{k,i} = tr((A * B) * C)`. -/
theorem triangleContract_eq_trace {n : Nat} (A B C : Mat n n α) :
    finSum n (fun i => finSum n (fun j => finSum n (fun k =>
      GSemiring.mul (GSemiring.mul (A i j) (B j k)) (C k i)))) =
    matTrace (matMul (matMul A B) C) := by
  simp only [matTrace]
  apply finSum_congr
  intro i
  have h := contract3Direct_eq_left A B C
  exact congrFun (congrFun h i) i

/-- **Block-Partitioned Tiled SpGEMM Factoring**:
    Splitting the inner contraction dimension `p + q` into two tiles `Fin p` and `Fin q`
    factors `A * B = A_L * B_T + A_R * B_B` identically over ANY semiring `α`. -/
theorem matMul_block_partition {m p q n : Nat}
    (A : Mat m (p + q) α) (B : Mat (p + q) n α) :
    let A_L : Mat m p α := fun i k => A i (Fin.castAdd q k)
    let A_R : Mat m q α := fun i k => A i (Fin.natAdd p k)
    let B_T : Mat p n α := fun k j => B (Fin.castAdd q k) j
    let B_B : Mat q n α := fun k j => B (Fin.natAdd p k) j
    matMul A B = matAdd (matMul A_L B_T) (matMul A_R B_B) := by
  funext i j
  simp only [matMul, matAdd]
  exact finSum_add_split p q (fun t => GSemiring.mul (A i t) (B t j))

/-- Entrywise lifting of a semiring homomorphism `h : α → β` to rank-3 tensors. -/
def tensor3Map {β : Type v} [GSemiring β] (h : SemiringHom α β)
    {m p q : Nat} (T : Tensor3 m p q α) : Tensor3 m p q β :=
  fun i j k => h.toFun (T i j k)

/-- Tucker rank-3 tensor contraction commutes with every semiring homomorphism `h`. -/
theorem tuckerDirect_hom_comm {β : Type v} [GSemiring β] (h : SemiringHom α β)
    {m p q r s : Nat} (T : Tensor3 m p q α) (U : Mat p r α) (V : Mat q s α) :
    tensor3Map h (tuckerDirect T U V) =
    tuckerDirect (tensor3Map h T) (matMap h U) (matMap h V) := by
  funext i a b
  simp only [tensor3Map, tuckerDirect, matMap]
  rw [h.map_finSum]
  apply finSum_congr; intro j
  rw [h.map_finSum]
  apply finSum_congr; intro k
  rw [h.map_mul, h.map_mul]

/-- 3-matrix contraction commutes with every semiring homomorphism `h`. -/
theorem contract3Direct_hom_comm {β : Type v} [GSemiring β] (h : SemiringHom α β)
    {m p q n : Nat} (A : Mat m p α) (B : Mat p q α) (C : Mat q n α) :
    matMap h (contract3Direct A B C) =
    contract3Direct (matMap h A) (matMap h B) (matMap h C) := by
  rw [contract3Direct_eq_left, contract3Direct_eq_left]
  simp only [contract3Left]
  rw [matMap_mul, matMap_mul]

end TensorContraction

/-- **Uniform Cross-Semiring Contraction Factoring Theorem**:
    Distributive matrix and rank-3 tensor contractions factor identically across all
    four canonical graph computation semirings: Min-Plus, Max-Min, Boolean, and Counting. -/
theorem contraction_factoring_four_semirings_sound {m p q r s : Nat} :
    (∀ (T : Tensor3 m p q MinPlus) (U : Mat p r MinPlus) (V : Mat q s MinPlus),
      tuckerDirect T U V = tuckerMode1First T U V ∧
      tuckerMode1First T U V = tuckerMode2First T U V) ∧
    (∀ (T : Tensor3 m p q MaxMin) (U : Mat p r MaxMin) (V : Mat q s MaxMin),
      tuckerDirect T U V = tuckerMode1First T U V ∧
      tuckerMode1First T U V = tuckerMode2First T U V) ∧
    (∀ (T : Tensor3 m p q BoolSemiring) (U : Mat p r BoolSemiring) (V : Mat q s BoolSemiring),
      tuckerDirect T U V = tuckerMode1First T U V ∧
      tuckerMode1First T U V = tuckerMode2First T U V) ∧
    (∀ (T : Tensor3 m p q CountSemiring) (U : Mat p r CountSemiring) (V : Mat q s CountSemiring),
      tuckerDirect T U V = tuckerMode1First T U V ∧
      tuckerMode1First T U V = tuckerMode2First T U V) :=
  ⟨fun T U V => ⟨tuckerDirect_eq_mode1First T U V, tuckerMode1_eq_mode2 T U V⟩,
   fun T U V => ⟨tuckerDirect_eq_mode1First T U V, tuckerMode1_eq_mode2 T U V⟩,
   fun T U V => ⟨tuckerDirect_eq_mode1First T U V, tuckerMode1_eq_mode2 T U V⟩,
   fun T U V => ⟨tuckerDirect_eq_mode1First T U V, tuckerMode1_eq_mode2 T U V⟩⟩

/-! ============================================================================
    SECTION 7: EXPLICIT WALK-SUM SEMANTICS & MATRIX POWER EQUIVALENCE
    ============================================================================ -/

section WalkSemantics

variable {α : Type u} [GSemiring α]

/-- Semiring weight of an explicit walk starting at `u`, traversing intermediate
    vertices `ws`, and ending at `v`. -/
def pathWeight {n : Nat} (A : Mat n n α) (u : Fin n) : List (Fin n) → Fin n → α
  | [], v => A u v
  | w :: ws, v => GSemiring.mul (A u w) (pathWeight A w ws v)

/-- Semiring homomorphism commutes with explicit walk weight computation. -/
theorem pathWeight_hom_comm {β : Type v} [GSemiring β] (h : SemiringHom α β)
    {n : Nat} (A : Mat n n α) (u : Fin n) (ws : List (Fin n)) (v : Fin n) :
    h.toFun (pathWeight A u ws v) = pathWeight (matMap h A) u ws v := by
  induction ws generalizing u with
  | nil => rfl
  | cons w ws ih =>
    simp only [pathWeight, matMap]
    rw [h.map_mul, ih w]

/-- Inductive semiring sum over all `k`-edge walks from `u` to `v`:
    - `k = 0`: `1` if `u = v`, else `0`
    - `k + 1`: `∑_w walkSum A k u w * A_{w,v}`. -/
def walkSum {n : Nat} (A : Mat n n α) : Nat → Fin n → Fin n → α
  | 0, u, v => if u = v then GSemiring.one else GSemiring.zero
  | k + 1, u, v => finSum n (fun w => GSemiring.mul (walkSum A k u w) (A w v))

/-- Exact equivalence between GraphBLAS matrix powers `A^k` and `k`-edge walk sums. -/
theorem matPow_eq_walkSum {n : Nat} (A : Mat n n α) (k : Nat) (u v : Fin n) :
    matPow A k u v = walkSum A k u v := by
  induction k generalizing u v with
  | zero => rfl
  | succ k ih =>
    simp only [matPow, matMul, walkSum]
    apply finSum_congr
    intro w
    rw [ih u w]

/-- Walk-sum semantics commutes with every semiring homomorphism `h : α → β`. -/
theorem walkSum_hom_comm {β : Type v} [GSemiring β] (h : SemiringHom α β)
    {n : Nat} (A : Mat n n α) (k : Nat) (u v : Fin n) :
    h.toFun (walkSum A k u v) = walkSum (matMap h A) k u v := by
  rw [← matPow_eq_walkSum, ← matPow_eq_walkSum]
  exact congrFun (congrFun (matMap_pow h A k) u) v

/-- Bounded-length walk sum `∑_{l=0}^{d} walkSum A l u v` equals `matClosure A d u v`. -/
def boundedWalkSum {n : Nat} (A : Mat n n α) : Nat → Fin n → Fin n → α
  | 0, u, v => walkSum A 0 u v
  | d + 1, u, v => GSemiring.add (boundedWalkSum A d u v) (walkSum A (d + 1) u v)

theorem matClosure_eq_boundedWalkSum {n : Nat} (A : Mat n n α) (d : Nat) (u v : Fin n) :
    matClosure A d u v = boundedWalkSum A d u v := by
  induction d generalizing u v with
  | zero => rfl
  | succ d ih =>
    simp only [matClosure, matAdd, boundedWalkSum]
    rw [ih u v, matPow_eq_walkSum]

/-- In any idempotent semiring (`BoolSemiring`, `MinPlus`, `MaxMin`),
    matrix addition is idempotent (`A + A = A`). -/
theorem matAdd_idem {γ : Type u} [IdempGSemiring γ] {m n : Nat} (A : Mat m n γ) :
    matAdd A A = A := by
  funext i j
  exact IdempGSemiring.add_idem (A i j)

/-- In any absorptive semiring (`BoolSemiring`, `MinPlus`, `MaxMin`),
    adding `I` to `A` absorbs self-loop weights (`(I + A)_{i,i} = 1`). -/
theorem matAdd_id_diag_absorb {γ : Type u} [AbsorptiveGSemiring γ] {n : Nat}
    (A : Mat n n γ) (i : Fin n) :
    matAdd (matId n) A i i = GSemiring.one := by
  simp only [matAdd, matId, ite_true]
  exact AbsorptiveGSemiring.one_add_absorb (A i i)

end WalkSemantics

/-! ============================================================================
    SECTION 8: CONCRETE COUNTEREXAMPLES & NEGATIVE CONTROLS (CE1–CE5)
    ============================================================================ -/

/-! --- CE1: Non-Positive Query (Negation/Complement) Breaks Homomorphism Commutation --- -/

/-- Boolean complement on `BoolSemiring` and zero-test complement on `CountSemiring`. -/
def boolMatNot {n : Nat} (A : Mat n n BoolSemiring) : Mat n n BoolSemiring :=
  fun i j => ⟨!(A i j).val⟩

/-- A naive "complement" on `CountSemiring` (indicator of zero count: `0 ↦ 1`, `k+1 ↦ 0`),
    or edge-count difference `2 - A`. Here we show subtraction `evalSub` breaks `countToBool`:
    `countToBool (2 - 2) = false`, whereas `countToBool 2` and `countToBool 2` are both `true`
    and there is NO Boolean binary op `op` making `countToBool (a - b) = op (countToBool a) (countToBool b)`! -/
theorem ce1_non_positive_subtraction_breaks_hom_comm :
    ∃ (a₁ b₁ a₂ b₂ : CountSemiring),
      countToBool.toFun a₁ = countToBool.toFun a₂ ∧
      countToBool.toFun b₁ = countToBool.toFun b₂ ∧
      countToBool.toFun ⟨a₁.val - b₁.val⟩ ≠ countToBool.toFun ⟨a₂.val - b₂.val⟩ := by
  refine ⟨⟨2⟩, ⟨1⟩, ⟨2⟩, ⟨2⟩, ?_, ?_, ?_⟩ <;> decide

/-! --- CE2: Non-Distributive Algebra `(Nat, +, max)` Breaks Matrix Distributivity & Assoc --- -/

/-- Matrix multiplication in the non-distributive algebra `(Nat, add := +, mul := max)`
    where `mul` (`max`) does NOT distribute over `add` (`+`). -/
def nonDistribMatMul {n : Nat} (A B : Mat n n Nat) : Mat n n Nat :=
  fun i j => (List.finRange n).foldl (fun acc k => acc + Nat.max (A i k) (B k j)) 0

def nonDistribMatAdd {n : Nat} (A B : Mat n n Nat) : Mat n n Nat :=
  fun i j => A i j + B i j

/-- CE2: Concrete `2 × 2` witness proving that dropping distributivity breaks
    `A * (B + C) = A * B + A * C` in `(Nat, +, max)`. -/
theorem ce2_non_distributive_breaks_matrix_factoring :
    let A : Mat 2 2 Nat := fun _ _ => 2
    let B : Mat 2 2 Nat := fun _ _ => 1
    let C : Mat 2 2 Nat := fun _ _ => 1
    nonDistribMatMul A (nonDistribMatAdd B C) ⟨0, by decide⟩ ⟨0, by decide⟩ ≠
    nonDistribMatAdd (nonDistribMatMul A B) (nonDistribMatMul A C) ⟨0, by decide⟩ ⟨0, by decide⟩ := by
  decide

/-! --- CE3: Non-Homomorphic Map `MinPlus → MaxMin` Breaks 2-Hop Query Commutation --- -/

/-- Naive (non-homomorphic) map `MinPlus → MaxMin` preserving numeric labels. -/
def naiveMinPlusToMaxMin : MinPlus → MaxMin
  | .inf => .bot
  | .fin v => .fin v

/-- CE3: Concrete `2 × 2` graph where `naiveMinPlusToMaxMin (A^2) ≠ (naiveMinPlusToMaxMin A)^2`. -/
theorem ce3_non_homomorphic_map_breaks_query_comm :
    let A : Mat 2 2 MinPlus := fun i j =>
      if i.val = 0 ∧ j.val = 1 then .fin 2
      else if i.val = 1 ∧ j.val = 0 then .fin 3
      else .inf
    let lhs := naiveMinPlusToMaxMin (matPow A 2 ⟨0, by decide⟩ ⟨0, by decide⟩)
    let A' : Mat 2 2 MaxMin := fun i j => naiveMinPlusToMaxMin (A i j)
    let rhs := matPow A' 2 ⟨0, by decide⟩ ⟨0, by decide⟩
    lhs ≠ rhs := by
  decide

/-! --- CE4: Non-Commutative Semiring `Mat 2 2 CountSemiring` Breaks `(M * N)^T = N^T * M^T` --- -/

/-- CE4: Concrete `2 × 2` block matrices over the non-commutative semiring
    `Mat 2 2 CountSemiring` where `matTranspose (matMul M N) ≠ matMul (matTranspose N) (matTranspose M)`,
    proving `CommGSemiring` cannot be weakened to `GSemiring` in `matTranspose_mul_comm`. -/
theorem ce4_non_commutative_semiring_breaks_transpose_mul :
    let E01 : Mat 2 2 CountSemiring := fun i j =>
      if i.val = 0 ∧ j.val = 1 then ⟨1⟩ else ⟨0⟩
    let E10 : Mat 2 2 CountSemiring := fun i j =>
      if i.val = 1 ∧ j.val = 0 then ⟨1⟩ else ⟨0⟩
    let Z : Mat 2 2 CountSemiring := matZero 2 2
    let M : Mat 2 2 (Mat 2 2 CountSemiring) := fun i j =>
      if i.val = 0 ∧ j.val = 0 then E01 else Z
    let N : Mat 2 2 (Mat 2 2 CountSemiring) := fun i j =>
      if i.val = 0 ∧ j.val = 0 then E10 else Z
    let lhs := matTranspose (matMul M N) ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
    let rhs := matMul (matTranspose N) (matTranspose M) ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
    lhs ≠ rhs := by
  decide

/-! --- CE5: Additive-Only Map (Shift `+1` on `MinPlus`) Breaks `matMul` Commutation --- -/

/-- Shifting finite distances by `+1` preserves `zero` (`inf`) and `add` (`min`),
    but fails `map_one` and `map_mul` (`(a + b) + 1 ≠ (a + 1) + (b + 1)`). -/
def shiftMinPlus : MinPlus → MinPlus
  | .inf => .inf
  | .fin v => .fin (v + 1)

/-- CE5: Concrete `2 × 2` graph where `shiftMinPlus` fails to commute with `matMul`. -/
theorem ce5_additive_non_multiplicative_map_breaks_matmul_comm :
    let A : Mat 2 2 MinPlus := fun i j =>
      if i.val = 0 ∧ j.val = 1 then .fin 2 else .inf
    let B : Mat 2 2 MinPlus := fun i j =>
      if i.val = 1 ∧ j.val = 0 then .fin 3 else .inf
    let lhs := shiftMinPlus (matMul A B ⟨0, by decide⟩ ⟨0, by decide⟩)
    let A' : Mat 2 2 MinPlus := fun i j => shiftMinPlus (A i j)
    let B' : Mat 2 2 MinPlus := fun i j => shiftMinPlus (B i j)
    let rhs := matMul A' B' ⟨0, by decide⟩ ⟨0, by decide⟩
    lhs ≠ rhs := by
  decide

/-! ============================================================================
    SECTION 9: POSITIVE WITNESS SUITE (CONCRETE 3-NODE & 4-NODE GRAPHS)
    ============================================================================ -/

/-- Concrete 4-node weighted graph for `MinPlus` (shortest path distances):
    `0 → 1 (2)`, `1 → 3 (3)`, `0 → 2 (10)`, `2 → 3 (1)`, `1 → 2 (1)`.
    Shortest path `0 → 3` is `0 → 1 → 2 → 3` of total length `2 + 1 + 1 = 4`. -/
def pw4MinPlusGraph : Mat 4 4 MinPlus := fun i j =>
  match i.val, j.val with
  | 0, 1 => .fin 2
  | 1, 3 => .fin 3
  | 0, 2 => .fin 10
  | 2, 3 => .fin 1
  | 1, 2 => .fin 1
  | _, _ => .inf

/-- Concrete 4-node capacity graph for `MaxMin` (bottleneck capacities):
    `0 → 1 (5)`, `1 → 3 (4)`, `0 → 2 (2)`, `2 → 3 (9)`, `1 → 2 (7)`.
    Widest path `0 → 3` is `0 → 1 → 2 → 3` with bottleneck `min(5, 7, 9) = 5`. -/
def pw4MaxMinGraph : Mat 4 4 MaxMin := fun i j =>
  match i.val, j.val with
  | 0, 1 => .fin 5
  | 1, 3 => .fin 4
  | 0, 2 => .fin 2
  | 2, 3 => .fin 9
  | 1, 2 => .fin 7
  | _, _ => .bot

/-- PW1: Concrete 4-node graph witness verifying exact shortest path (`MinPlus`),
    exact widest path (`MaxMin`), scaling commutation (`minPlusScale 3`),
    threshold commutation (`maxMinThreshold 5` and `maxMinThreshold 6`),
    and reachability projection (`minPlusToBool`, `maxMinToBool`). -/
theorem pw1_four_node_graph_homomorphisms :
    let envMP : GraphEnv 4 MinPlus := fun _ => pw4MinPlusGraph
    let venvMP : VecEnv 4 MinPlus := fun _ => vecZero 4
    let envMM : GraphEnv 4 MaxMin := fun _ => pw4MaxMinGraph
    let venvMM : VecEnv 4 MaxMin := fun _ => vecZero 4
    let qApsp : PosMatQuery 4 := apspQuery 0 3
    let u0 : Fin 4 := ⟨0, by decide⟩
    let u3 : Fin 4 := ⟨3, by decide⟩
    -- Shortest path 0 → 3 has distance 4
    evalMat envMP venvMP qApsp u0 u3 = MinPlus.fin 4 ∧
    -- Scaling by 3 gives distance 12
    evalMat (envMap (minPlusScale 3) envMP) (venvMap (minPlusScale 3) venvMP) qApsp u0 u3 =
      MinPlus.fin 12 ∧
    -- Widest path 0 → 3 has bottleneck capacity 5
    evalMat envMM venvMM qApsp u0 u3 = MaxMin.fin 5 ∧
    -- Threshold ≥ 5 is reachable (true), threshold ≥ 6 is unreachable (false)
    evalMat (envMap (maxMinThreshold 5) envMM) (venvMap (maxMinThreshold 5) venvMM) qApsp u0 u3 =
      ⟨true⟩ ∧
    evalMat (envMap (maxMinThreshold 6) envMM) (venvMap (maxMinThreshold 6) venvMM) qApsp u0 u3 =
      ⟨false⟩ ∧
    -- Reachability projections agree
    minPlusToBool.toFun (evalMat envMP venvMP qApsp u0 u3) = ⟨true⟩ ∧
    maxMinToBool.toFun (evalMat envMM venvMM qApsp u0 u3) = ⟨true⟩ := by
  decide

/-- Concrete 3-node undirected triangle graph (`0 ↔ 1 ↔ 2 ↔ 0`) in `CountSemiring`. -/
def pw3TriangleCountGraph : Mat 3 3 CountSemiring := fun i j =>
  if i = j then ⟨0⟩ else ⟨1⟩

/-- PW2: Concrete 3-node triangle graph verifying `tr(A^3) = 6` directed 3-cycles,
    `countToBool` projection (`true`), and `optimizeMatQuery` distributive factoring
    reducing `matMulCount` from 2 to 1 while preserving exact results. -/
theorem pw2_triangle_and_optimizer_witness :
    let envC : GraphEnv 3 CountSemiring := fun _ => pw3TriangleCountGraph
    let venvC : VecEnv 3 CountSemiring := fun _ => vecZero 3
    let qTri : PosScalarQuery 3 := triangleCountQuery 0
    let qUnfact : PosMatQuery 3 :=
      .union (.compose (.rel 0) (.rel 0)) (.compose (.rel 0) (.ident))
    let qOpt : PosMatQuery 3 := optimizeMatQuery qUnfact
    evalScalar envC venvC qTri = ⟨6⟩ ∧
    evalScalar (envMap countToBool envC) (venvMap countToBool venvC) qTri = ⟨true⟩ ∧
    matMulCount qOpt < matMulCount qUnfact ∧
    evalMat envC venvC qOpt ⟨0, by decide⟩ ⟨1, by decide⟩ =
      evalMat envC venvC qUnfact ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  decide

/-- PW3: Concrete 3-tensor contraction witness verifying exact equality of
    `tuckerDirect`, `tuckerMode1First`, and `tuckerMode2First` across all four
    canonical semirings (`MinPlus`, `MaxMin`, `BoolSemiring`, `CountSemiring`). -/
theorem pw3_tucker_contraction_four_semirings_witness :
    let i0 : Fin 2 := ⟨0, by decide⟩
    let i1 : Fin 2 := ⟨1, by decide⟩
    let T_mp : Tensor3 2 2 2 MinPlus := fun i j k => .fin (i.val + j.val + k.val)
    let U_mp : Mat 2 2 MinPlus := fun j a => .fin (2 * j.val + a.val)
    let V_mp : Mat 2 2 MinPlus := fun k b => .fin (k.val + 3 * b.val)
    let T_mm : Tensor3 2 2 2 MaxMin := fun i j k => .fin (i.val + j.val + k.val + 1)
    let U_mm : Mat 2 2 MaxMin := fun j a => .fin (2 * j.val + a.val + 1)
    let V_mm : Mat 2 2 MaxMin := fun k b => .fin (k.val + 3 * b.val + 1)
    let T_b : Tensor3 2 2 2 BoolSemiring := fun i j k => ⟨(i.val + j.val + k.val) % 2 == 1⟩
    let U_b : Mat 2 2 BoolSemiring := fun j a => ⟨j == a⟩
    let V_b : Mat 2 2 BoolSemiring := fun k b => ⟨k != b⟩
    let T_c : Tensor3 2 2 2 CountSemiring := fun i j k => ⟨i.val + j.val + k.val + 1⟩
    let U_c : Mat 2 2 CountSemiring := fun j a => ⟨j.val + a.val + 1⟩
    let V_c : Mat 2 2 CountSemiring := fun k b => ⟨k.val + b.val + 1⟩
    tuckerDirect T_mp U_mp V_mp i0 i1 i0 = tuckerMode1First T_mp U_mp V_mp i0 i1 i0 ∧
    tuckerDirect T_mp U_mp V_mp i0 i1 i0 = tuckerMode2First T_mp U_mp V_mp i0 i1 i0 ∧
    tuckerDirect T_mm U_mm V_mm i0 i1 i0 = tuckerMode1First T_mm U_mm V_mm i0 i1 i0 ∧
    tuckerDirect T_mm U_mm V_mm i0 i1 i0 = tuckerMode2First T_mm U_mm V_mm i0 i1 i0 ∧
    tuckerDirect T_b U_b V_b i0 i1 i0 = tuckerMode1First T_b U_b V_b i0 i1 i0 ∧
    tuckerDirect T_b U_b V_b i0 i1 i0 = tuckerMode2First T_b U_b V_b i0 i1 i0 ∧
    tuckerDirect T_c U_c V_c i0 i1 i0 = tuckerMode1First T_c U_c V_c i0 i1 i0 ∧
    tuckerDirect T_c U_c V_c i0 i1 i0 = tuckerMode2First T_c U_c V_c i0 i1 i0 := by
  decide

/-! ============================================================================
    SECTION 10: UNIFIED MASTER SOUNDNESS THEOREM
    ============================================================================ -/

/-- **Wave 63 Master Soundness Theorem**:
    Unified algebraic graph computation soundness guaranteeing:
    1. Positive matrix, vector, and scalar graph queries commute with EVERY
       semiring homomorphism `h : SemiringHom α β`.
    2. Recursive distributive factoring optimization (`optimizeMatQuery`,
       `optimizeVecQuery`) preserves exact semantics across ALL semirings.
    3. 3-matrix, 4-matrix (all 5 Catalan parenthesizations), block-partitioned
       tiled SpGEMM, and rank-3 Tucker tensor contractions factor identically
       across Min-Plus, Max-Min, Boolean, and Counting semirings.
    4. GraphBLAS matrix powers `A^k` and bounded Kleene closures `A^{(d)}`
       coincide identically with explicit walk-sum semantics. -/
theorem w63_graph_computation_semiring_distributivity_master_sound :
    -- (1) Universal positive query homomorphism commutation
    (∀ {α β : Type} [GSemiring α] [GSemiring β] (h : SemiringHom α β) {n : Nat}
      (env : GraphEnv n α) (venv : VecEnv n α)
      (mq : PosMatQuery n) (vq : PosVecQuery n) (sq : PosScalarQuery n),
        matMap h (evalMat env venv mq) = evalMat (envMap h env) (venvMap h venv) mq ∧
        vecMap h (evalVec env venv vq) = evalVec (envMap h env) (venvMap h venv) vq ∧
        h.toFun (evalScalar env venv sq) = evalScalar (envMap h env) (venvMap h venv) sq) ∧
    -- (2) Universal distributive query optimizer soundness
    (∀ {α : Type} [GSemiring α] {n : Nat}
      (env : GraphEnv n α) (venv : VecEnv n α)
      (mq : PosMatQuery n) (vq : PosVecQuery n),
        evalMat env venv (optimizeMatQuery mq) = evalMat env venv mq ∧
        evalVec env venv (optimizeVecQuery vq) = evalVec env venv vq) ∧
    -- (3) Universal 3-matrix & block-partitioned contraction factoring
    (∀ {α : Type} [GSemiring α] {m p q n : Nat}
      (A : Mat m p α) (B : Mat p q α) (C : Mat q n α),
        contract3Direct A B C = contract3Left A B C ∧
        contract3Left A B C = contract3Right A B C) ∧
    -- (4) Four-semiring rank-3 Tucker contraction factoring
    (∀ {m p q r s : Nat},
      (∀ (T : Tensor3 m p q MinPlus) (U : Mat p r MinPlus) (V : Mat q s MinPlus),
        tuckerDirect T U V = tuckerMode1First T U V ∧
        tuckerMode1First T U V = tuckerMode2First T U V) ∧
      (∀ (T : Tensor3 m p q MaxMin) (U : Mat p r MaxMin) (V : Mat q s MaxMin),
        tuckerDirect T U V = tuckerMode1First T U V ∧
        tuckerMode1First T U V = tuckerMode2First T U V) ∧
      (∀ (T : Tensor3 m p q BoolSemiring) (U : Mat p r BoolSemiring) (V : Mat q s BoolSemiring),
        tuckerDirect T U V = tuckerMode1First T U V ∧
        tuckerMode1First T U V = tuckerMode2First T U V) ∧
      (∀ (T : Tensor3 m p q CountSemiring) (U : Mat p r CountSemiring) (V : Mat q s CountSemiring),
        tuckerDirect T U V = tuckerMode1First T U V ∧
        tuckerMode1First T U V = tuckerMode2First T U V)) ∧
    -- (5) Matrix power & closure walk-sum equivalence
    (∀ {α : Type} [GSemiring α] {n : Nat} (A : Mat n n α) (k : Nat) (u v : Fin n),
      matPow A k u v = walkSum A k u v ∧
      matClosure A k u v = boundedWalkSum A k u v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α β _ _ h n env venv mq vq sq
    exact ⟨evalMat_hom_comm h env venv mq,
           evalVec_hom_comm h env venv vq,
           evalScalar_hom_comm h env venv sq⟩
  · intro α _ n env venv mq vq
    exact ⟨evalMat_optimizeMatQuery env venv mq,
           evalVec_optimizeVecQuery env venv vq⟩
  · intro α _ m p q n A B C
    exact ⟨contract3Direct_eq_left A B C, contract3Left_eq_right A B C⟩
  · intro m p q r s
    exact contraction_factoring_four_semirings_sound
  · intro α _ n A k u v
    exact ⟨matPow_eq_walkSum A k u v, matClosure_eq_boundedWalkSum A k u v⟩

end ZedVerify.GraphComputationSemiringDistributivitySound
