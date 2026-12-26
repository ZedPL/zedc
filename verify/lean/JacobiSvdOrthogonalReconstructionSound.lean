/-!
# CLAUDE_AUDIT N2: One-Sided Jacobi SVD Givens Rotation Orthogonality,
# Gram Eigenvalue Preservation, Off-Diagonal Energy Descent, and
# Orthogonal Reconstruction Soundness

Zero-trust, self-contained Lean 4.36.0 formalization (`Init`-only, zero external imports)
verifying the algebraic and structural soundness of the one-sided Jacobi SVD kernels in
`zed/lib/math/jacobi_core.zed` (`jacobi_cs_raw`, `col_dots_raw`, `rotate_cols_raw`,
`sym_rotate_pair_raw`, `osj_sweep_raw`, `reorder_cols_mat`, `mat_weighted_gram_raw`) and
`zed/lib/math/svd_eigen.zed` (`svd_tall_core`, `jacobi_svd_with`, `svd_reconstruct`).

## Scope of Verified Properties
1. **Abstract Ordered Commutative Ring & Exact Rational Model (`RatQ`, `Q`)**:
   - All matrix, Givens, spectral, and reconstruction theorems are proved parametrically over
     any `OrderedCommRing α` (covering `ℝ`, `ℚ`, and exact quadratic extensions `ℚ(√(1 + τ²))`).
   - Exact rational arithmetic (`RatQ` and its quotient `Q`) instantiates `OrderedCommRing`
     and provides computable `Bool` predicates for executable `rfl` / `decide` witnesses.
2. **2x2 & `n × n` Givens Rotation Orthogonality**:
   - `G(p, q, c, s)^T G(p, q, c, s) = I` and `G(p, q, c, s) G(p, q, c, s)^T = I` whenever
     `p ≠ q` and `c² + s² = 1`.
   - `det(G_2x2) = 1`, orthogonal composition closure, and `rotateCols A p q c s = A * G(p, q, c, s)`.
3. **Frobenius Norm & `A^T A` Eigenvalue Preservation**:
   - Exact row-wise Euclidean norm invariance and full `m × n` Frobenius norm squared
     preservation: `‖A G‖_F² = ‖A‖_F²`.
   - Exact 2x2 principal Gram block similarity: trace, determinant, and characteristic
     polynomial `(a'_pp - λ)(a'_qq - λ) - (a'_pq)² = (a_pp - λ)(a_qq - λ) - a_pq²`.
   - Exact full `n × n` Gram similarity `(A G)^T (A G) = G^T (A^T A) G` and full `n × n`
     eigenvector/eigenvalue preservation: `(A^T A) v = λ v → ((A G)^T (A G)) (G^T v) = λ (G^T v)`.
4. **Jacobi Annihilation & Strict Off-Diagonal Energy Reduction**:
   - Soundness of `jacobi_cs_raw` tangent equation `(1 - t²) a_pq = t (a_qq - a_pp)` with
     `s = t c` and `c² + s² = 1`: exact annihilation `a'_pq = 0` and equivalence with the
     fast diagonal updates `a'_pp = a_pp - t a_pq`, `a'_qq = a_qq + t a_pq` in `sym_rotate_pair_raw`.
   - Cross-column off-diagonal preservation for every `k ∉ {p, q}`.
   - Exact global off-diagonal energy drop:
     `off((A G)^T (A G)) + 2 a_pq² = off(A^T A) + 2 (a'_pq)²`, yielding strict monotone
     reduction `off((A G)^T (A G)) < off(A^T A)` whenever `a_pq ≠ 0` and `a'_pq = 0`.
5. **Multi-Step Sweep Induction & Orthogonal SVD Reconstruction (`A = U Σ V^T`)**:
   - Arbitrary rotation sequences preserve `V^T V = V V^T = I`, `B = A V`, `‖B‖_F² = ‖A‖_F²`,
     and all eigenvalues of `A^T A`, while monotonically reducing `off(B^T B)`.
   - Zero off-diagonal energy characterizes pairwise column orthogonality (`∀ p ≠ q, B_p · B_q = 0`).
   - Exact reconstruction `U * diag(σ) * V^T = A`, Frobenius-singular-value Parseval identity
     `‖A‖_F² = ∑ σ_j²`, and permutation invariance under `reorder_cols_mat`.
6. **Negative-Control Refutations (`¬ ...`) & Executable `rfl`/`decide` Witnesses**:
   - Six concrete negative-control refutation theorems proving that buggy variants (unnormalized
     rotation, symmetric wrong-sign Givens, negated tangent sign, unrotated `V`, unpermuted `V`,
     skipped rotation on nonzero `a_pq`) break orthogonality, norm preservation, energy descent,
     or reconstruction.
   - Seven executable `rfl`/`decide` witnesses on concrete exact-rational `2 × 2` and `3 × 3`
     matrices (including `A = [[4, -3], [6, 8]]` with `(c, s) = (4/5, 3/5)`).

Fully kernel-checked with zero unproved placeholders, custom postulates, or unchecked escapes.
-/

namespace ZedVerify.JacobiSvdOrthogonalReconstructionSound

-- ============================================================================
-- Section 1: Ordered Commutative Ring Typeclass (Init-Only)
-- ============================================================================

/-- Commutative ring with `0`, `1`, `+`, `-`, `*`. -/
class CommRing (α : Type) extends Zero α, One α, Add α, Neg α, Sub α, Mul α where
  add_assoc : ∀ a b c : α, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : α, a + b = b + a
  zero_add : ∀ a : α, 0 + a = a
  add_neg_cancel : ∀ a : α, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : α, a - b = a + (-b)
  mul_assoc : ∀ a b c : α, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : α, a * b = b * a
  one_mul : ∀ a : α, 1 * a = a
  left_distrib : ∀ a b c : α, a * (b + c) = a * b + a * c

/-- Strictly ordered commutative ring (sufficient for Frobenius norms, off-diagonal energy,
    and strict descent). -/
class OrderedCommRing (α : Type) extends CommRing α, LE α, LT α where
  le_refl : ∀ a : α, a ≤ a
  le_trans : ∀ a b c : α, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : α, a ≤ b → b ≤ a → a = b
  lt_iff_le_not_le : ∀ a b : α, a < b ↔ a ≤ b ∧ ¬ b ≤ a
  add_le_add_left : ∀ a b c : α, a ≤ b → c + a ≤ c + b
  sq_nonneg : ∀ a : α, 0 ≤ a * a
  sq_pos_of_ne_zero : ∀ a : α, a ≠ 0 → 0 < a * a
  zero_lt_one : (0 : α) < 1

section CommRingLemmas

variable {α : Type} [CommRing α]

theorem add_zero (a : α) : a + 0 = a := by
  rw [CommRing.add_comm, CommRing.zero_add]

theorem neg_add_cancel (a : α) : -a + a = 0 := by
  rw [CommRing.add_comm, CommRing.add_neg_cancel]

theorem mul_one (a : α) : a * 1 = a := by
  rw [CommRing.mul_comm, CommRing.one_mul]

theorem right_distrib (a b c : α) : (a + b) * c = a * c + b * c := by
  rw [CommRing.mul_comm, CommRing.left_distrib, CommRing.mul_comm c a, CommRing.mul_comm c b]

theorem add_left_cancel {a b c : α} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (-a + ·) h
  rw [← CommRing.add_assoc, ← CommRing.add_assoc, neg_add_cancel,
      CommRing.zero_add, CommRing.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : α} (h : a + c = b + c) : a = b := by
  rw [CommRing.add_comm a c, CommRing.add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : α) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← CommRing.left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : α) : 0 * a = 0 := by
  rw [CommRing.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : α} (h : a + b = 0) : -a = b := by
  have h1 : a + (-a) = a + b := by rw [CommRing.add_neg_cancel, h]
  exact add_left_cancel h1

theorem neg_zero : -(0 : α) = 0 :=
  neg_eq_of_add_eq_zero (add_zero 0)

theorem neg_neg (a : α) : -(-a) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel a)

theorem neg_add (a b : α) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  calc (a + b) + (-a + -b)
      = (a + -a) + (b + -b) := by
          rw [CommRing.add_assoc, ← CommRing.add_assoc b (-a), CommRing.add_comm b (-a),
              CommRing.add_assoc (-a) b, ← CommRing.add_assoc]
    _ = 0 + 0 := by rw [CommRing.add_neg_cancel, CommRing.add_neg_cancel]
    _ = 0 := add_zero 0

theorem mul_neg (a b : α) : a * (-b) = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← CommRing.left_distrib, CommRing.add_neg_cancel, mul_zero]

theorem neg_mul (a b : α) : (-a) * b = -(a * b) := by
  rw [CommRing.mul_comm, mul_neg, CommRing.mul_comm]

theorem neg_mul_neg (a b : α) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : α) : a - a = 0 := by
  rw [CommRing.sub_eq_add_neg, CommRing.add_neg_cancel]

theorem sub_zero (a : α) : a - 0 = a := by
  rw [CommRing.sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (a : α) : 0 - a = -a := by
  rw [CommRing.sub_eq_add_neg, CommRing.zero_add]

theorem mul_sub (a b c : α) : a * (b - c) = a * b - a * c := by
  rw [CommRing.sub_eq_add_neg, CommRing.left_distrib, mul_neg, ← CommRing.sub_eq_add_neg]

theorem sub_mul (a b c : α) : (a - b) * c = a * c - b * c := by
  rw [CommRing.sub_eq_add_neg, right_distrib, neg_mul, ← CommRing.sub_eq_add_neg]

theorem add_sub_cancel (a b : α) : (a + b) - b = a := by
  rw [CommRing.sub_eq_add_neg, CommRing.add_assoc, CommRing.add_neg_cancel, add_zero]

theorem sub_add_cancel (a b : α) : (a - b) + b = a := by
  rw [CommRing.sub_eq_add_neg, CommRing.add_assoc, neg_add_cancel, add_zero]

theorem eq_of_sub_eq_zero {a b : α} (h : a - b = 0) : a = b := by
  calc a = (a - b) + b := (sub_add_cancel a b).symm
    _ = 0 + b := by rw [h]
    _ = b := CommRing.zero_add b

/-- Two as `1 + 1` in any commutative ring. -/
def two (α : Type) [CommRing α] : α := (1 : α) + 1

theorem two_mul (a : α) : two α * a = a + a := by
  unfold two
  rw [right_distrib, CommRing.one_mul]

theorem mul_two (a : α) : a * two α = a + a := by
  rw [CommRing.mul_comm, two_mul]

end CommRingLemmas

section OrderedCommRingLemmas

variable {α : Type} [OrderedCommRing α]

theorem add_le_add_right {a b : α} (c : α) (h : a ≤ b) : a + c ≤ b + c := by
  rw [CommRing.add_comm a c, CommRing.add_comm b c]
  exact OrderedCommRing.add_le_add_left a b c h

theorem add_le_add {a b c d : α} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  OrderedCommRing.le_trans _ _ _ (add_le_add_right c h1) (OrderedCommRing.add_le_add_left c d b h2)

theorem add_nonneg {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add ha hb
  rw [add_zero] at h
  exact h

theorem lt_of_le_of_lt {a b c : α} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [OrderedCommRing.lt_iff_le_not_le] at h2 ⊢
  refine ⟨OrderedCommRing.le_trans a b c h1 h2.1, ?_⟩
  intro hca
  exact h2.2 (OrderedCommRing.le_trans c a b hca h1)

theorem lt_of_lt_of_le {a b c : α} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [OrderedCommRing.lt_iff_le_not_le] at h1 ⊢
  refine ⟨OrderedCommRing.le_trans a b c h1.1 h2, ?_⟩
  intro hca
  exact h1.2 (OrderedCommRing.le_trans b c a h2 hca)

theorem add_lt_add_left {a b : α} (c : α) (h : a < b) : c + a < c + b := by
  rw [OrderedCommRing.lt_iff_le_not_le] at h ⊢
  refine ⟨OrderedCommRing.add_le_add_left a b c h.1, ?_⟩
  intro hba
  have h1 := OrderedCommRing.add_le_add_left (c + b) (c + a) (-c) hba
  rw [← CommRing.add_assoc, ← CommRing.add_assoc, neg_add_cancel,
      CommRing.zero_add, CommRing.zero_add] at h1
  exact h.2 h1

theorem add_pos {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h1 : 0 < a + 0 := by rw [add_zero]; exact ha
  have h2 : a + 0 < a + b := add_lt_add_left a hb
  exact lt_of_lt_of_le h1 (OrderedCommRing.lt_iff_le_not_le _ _ |>.mp h2).1

theorem lt_of_add_pos {a b d : α} (heq : a + d = b) (hd : 0 < d) : a < b := by
  have h : a + 0 < a + d := add_lt_add_left a hd
  rw [add_zero, heq] at h
  exact h

theorem le_of_add_nonneg {a b d : α} (heq : a + d = b) (hd : 0 ≤ d) : a ≤ b := by
  have h : a + 0 ≤ a + d := OrderedCommRing.add_le_add_left 0 d a hd
  rw [add_zero, heq] at h
  exact h

theorem eq_zero_of_add_eq_zero_nonneg {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have ha_le : a ≤ 0 := by
    have h1 := OrderedCommRing.add_le_add_left 0 b a hb
    rw [add_zero, hab] at h1
    exact h1
  have ha0 : a = 0 := OrderedCommRing.le_antisymm a 0 ha_le ha
  have hb0 : b = 0 := by rw [ha0, CommRing.zero_add] at hab; exact hab
  exact ⟨ha0, hb0⟩

theorem eq_zero_of_sq_eq_zero {a : α} (h : a * a = 0) : a = 0 := by
  by_cases ha : a = 0
  · exact ha
  · have hpos := OrderedCommRing.sq_pos_of_ne_zero a ha
    rw [h, OrderedCommRing.lt_iff_le_not_le] at hpos
    exact False.elim (hpos.2 (OrderedCommRing.le_refl 0))

end OrderedCommRingLemmas

-- ============================================================================
-- Section 2: Finite Sums over `Fin n` (Init-Only)
-- ============================================================================

/-- Finite sum `∑_{i : Fin n} f i`. -/
def finSum {α : Type} [Zero α] [Add α] : {n : Nat} → (Fin n → α) → α
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

private theorem castSucc_ne_last {m : Nat} (i : Fin m) : i.castSucc ≠ Fin.last m := by
  intro heq
  have h1 := i.isLt
  have h2 : i.val = m := congrArg Fin.val heq
  omega

section FinSumLemmas

variable {α : Type} [CommRing α]

theorem finSum_congr {n : Nat} {f g : Fin n → α} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : α)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih, add_zero]

theorem finSum_add {n : Nat} (f g : Fin n → α) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero =>
    simp only [finSum]
    exact (add_zero 0).symm
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    calc (finSum (fun i => f i.castSucc) + finSum (fun i => g i.castSucc)) +
           (f (Fin.last k) + g (Fin.last k))
        = (finSum (fun i => f i.castSucc) + f (Fin.last k)) +
          (finSum (fun i => g i.castSucc) + g (Fin.last k)) := by
            rw [CommRing.add_assoc, ← CommRing.add_assoc (finSum (fun i => g i.castSucc)),
                CommRing.add_comm (finSum (fun i => g i.castSucc)) (f (Fin.last k)),
                CommRing.add_assoc (f (Fin.last k)), ← CommRing.add_assoc]

theorem finSum_mul_left {n : Nat} (c : α) (f : Fin n → α) :
    c * finSum f = finSum (fun i => c * f i) := by
  induction n with
  | zero => simp only [finSum]; exact mul_zero c
  | succ k ih =>
    simp only [finSum]
    rw [CommRing.left_distrib, ih]

theorem finSum_mul_right {n : Nat} (f : Fin n → α) (c : α) :
    finSum f * c = finSum (fun i => f i * c) := by
  rw [CommRing.mul_comm, finSum_mul_left]
  exact finSum_congr (fun i => CommRing.mul_comm c (f i))

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → α) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact finSum_zero.symm
  | succ k ih =>
    simp only [finSum]
    rw [ih, ← finSum_add]

theorem finSum_single {n : Nat} (k : Fin n) (f : Fin n → α)
    (hz : ∀ j : Fin n, j ≠ k → f j = 0) :
    finSum f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [finSum]
    by_cases hk : k = Fin.last m
    · subst hk
      have h0 : finSum (fun i : Fin m => f i.castSucc) = 0 := by
        rw [finSum_congr (fun i => hz i.castSucc (castSucc_ne_last i))]
        exact finSum_zero
      rw [h0, CommRing.zero_add]
    · have hlt : k.val < m := by
        have h1 := k.isLt
        have h2 : k.val ≠ m := fun heq => hk (Fin.ext heq)
        omega
      let k' : Fin m := ⟨k.val, hlt⟩
      have hk_eq : k'.castSucc = k := Fin.ext rfl
      have hlast : f (Fin.last m) = 0 := hz (Fin.last m) (Ne.symm hk)
      rw [hlast, add_zero]
      rw [ih k' (fun i => f i.castSucc)]
      · rw [hk_eq]
      · intro j hj
        apply hz j.castSucc
        intro heq
        apply hj
        exact Fin.ext (by simpa [k'] using congrArg Fin.val heq)

/-- Single-index replacement identity for `finSum`. -/
theorem finSum_replace_one {n : Nat} (p : Fin n) (f g : Fin n → α)
    (hrest : ∀ k : Fin n, k ≠ p → g k = f k) :
    finSum g + f p = finSum f + g p := by
  induction n with
  | zero => exact Fin.elim0 p
  | succ m ih =>
    simp only [finSum]
    by_cases hp : p = Fin.last m
    · subst hp
      have hsame : finSum (fun i : Fin m => g i.castSucc) =
                   finSum (fun i : Fin m => f i.castSucc) :=
        finSum_congr (fun i => hrest i.castSucc (castSucc_ne_last i))
      rw [hsame, CommRing.add_assoc, CommRing.add_comm (g (Fin.last m)) (f (Fin.last m)),
          ← CommRing.add_assoc]
    · have hlt : p.val < m := by
        have h1 := p.isLt
        have h2 : p.val ≠ m := fun heq => hp (Fin.ext heq)
        omega
      let p' : Fin m := ⟨p.val, hlt⟩
      have hp_eq : p'.castSucc = p := Fin.ext rfl
      have hlast : g (Fin.last m) = f (Fin.last m) := hrest (Fin.last m) (Ne.symm hp)
      have hsub := ih p' (fun i => f i.castSucc) (fun i => g i.castSucc) (fun k hk => by
        apply hrest k.castSucc
        intro heq
        apply hk
        exact Fin.ext (by simpa [p'] using congrArg Fin.val heq))
      rw [hp_eq] at hsub
      rw [hlast]
      calc (finSum (fun i => g i.castSucc) + f (Fin.last m)) + f p
          = (finSum (fun i => g i.castSucc) + f p) + f (Fin.last m) := by
              rw [CommRing.add_assoc, CommRing.add_comm (f (Fin.last m)), ← CommRing.add_assoc]
        _ = (finSum (fun i => f i.castSucc) + g p) + f (Fin.last m) := by rw [hsub]
        _ = (finSum (fun i => f i.castSucc) + f (Fin.last m)) + g p := by
              rw [CommRing.add_assoc, CommRing.add_comm (g p), ← CommRing.add_assoc]

/-- Two-index replacement identity for `finSum` when `p ≠ q` and all other entries agree. -/
theorem finSum_replace_pair {n : Nat} {p q : Fin n} (hpq : p ≠ q) (f g : Fin n → α)
    (hrest : ∀ k : Fin n, k ≠ p → k ≠ q → g k = f k) :
    finSum g + (f p + f q) = finSum f + (g p + g q) := by
  let h : Fin n → α := fun k => if k = p then g p else f k
  have h1 : finSum h + f p = finSum f + g p := by
    have := finSum_replace_one p f h (fun k hk => by simp [h, hk])
    simpa [h] using this
  have h2 : finSum g + f q = finSum h + g q := by
    have := finSum_replace_one q h g (fun k hk => by
      by_cases hkp : k = p
      · subst hkp; simp [h]
      · simp [h, hkp, hrest k hkp hk])
    simpa [h, Ne.symm hpq] using this
  have hsum : (finSum g + f q) + (finSum h + f p) = (finSum h + g q) + (finSum f + g p) := by
    rw [h2, h1]
  have hcancel : finSum h + (finSum g + (f p + f q)) = finSum h + (finSum f + (g p + g q)) := by
    calc finSum h + (finSum g + (f p + f q))
        = (finSum g + f q) + (finSum h + f p) := by
            rw [CommRing.add_comm (f p) (f q), ← CommRing.add_assoc (finSum g),
                CommRing.add_comm (finSum h), CommRing.add_assoc (finSum g + f q),
                CommRing.add_comm (f p) (finSum h)]
      _ = (finSum h + g q) + (finSum f + g p) := hsum
      _ = finSum h + (finSum f + (g p + g q)) := by
            rw [CommRing.add_assoc (finSum h), CommRing.add_comm (g q),
                CommRing.add_assoc (finSum f), CommRing.add_comm (g p) (g q)]
  exact add_left_cancel hcancel

/-- If `g` differs from `f` only at `p ≠ q` and `g p + g q = f p + f q`, then `finSum g = finSum f`. -/
theorem finSum_pair_invariant {n : Nat} {p q : Fin n} (hpq : p ≠ q) (f g : Fin n → α)
    (hrest : ∀ k : Fin n, k ≠ p → k ≠ q → g k = f k)
    (hpair : g p + g q = f p + f q) :
    finSum g = finSum f := by
  have h := finSum_replace_pair hpq f g hrest
  rw [hpair] at h
  exact add_right_cancel h

end FinSumLemmas

section FinSumOrderedLemmas

variable {α : Type} [OrderedCommRing α]

theorem finSum_nonneg {n : Nat} {f : Fin n → α} (h : ∀ i, 0 ≤ f i) : 0 ≤ finSum f := by
  induction n with
  | zero => exact OrderedCommRing.le_refl 0
  | succ k ih =>
    simp only [finSum]
    exact add_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem finSum_eq_zero_iff {n : Nat} {f : Fin n → α} (h : ∀ i, 0 ≤ f i) :
    finSum f = 0 ↔ ∀ i, f i = 0 := by
  constructor
  · intro hz
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ k ih =>
      simp only [finSum] at hz
      have h1 := eq_zero_of_add_eq_zero_nonneg
        (finSum_nonneg (fun i => h i.castSucc)) (h (Fin.last k)) hz
      intro i
      by_cases hi : i = Fin.last k
      · subst hi; exact h1.2
      · have hlt : i.val < k := by
          have := i.isLt
          have hne : i.val ≠ k := fun heq => hi (Fin.ext heq)
          omega
        exact ih (fun j => h j.castSucc) h1.1 ⟨i.val, hlt⟩
  · intro hz
    rw [finSum_congr hz]
    exact finSum_zero

end FinSumOrderedLemmas

-- ============================================================================
-- Section 3: Matrix Algebra, Givens Rotations, Gram Matrix & Energy
-- ============================================================================

/-- `m × n` matrix over `α`. -/
abbrev Mat (α : Type) (m n : Nat) := Fin m → Fin n → α

section MatrixDefs

variable {α : Type} [CommRing α]

/-- Matrix multiplication `(A * B)_{i,j} = ∑_k A_{i,k} * B_{k,j}`. -/
def matMul {m k n : Nat} (A : Mat α m k) (B : Mat α k n) : Mat α m n :=
  fun i j => finSum (fun r => A i r * B r j)

/-- Matrix transpose `(A^T)_{i,j} = A_{j,i}`. -/
def matTranspose {m n : Nat} (A : Mat α m n) : Mat α n m :=
  fun i j => A j i

/-- Identity matrix `I_n`. -/
def matId (n : Nat) : Mat α n n :=
  fun i j => if i = j then 1 else 0

/-- Diagonal matrix `diag(d)`. -/
def matDiag {n : Nat} (d : Fin n → α) : Mat α n n :=
  fun i j => if i = j then d i else 0

/-- Matrix-vector product `(A v)_i = ∑_j A_{i,j} * v_j`. -/
def matVec {m n : Nat} (A : Mat α m n) (v : Fin n → α) : Fin m → α :=
  fun i => finSum (fun j => A i j * v j)

/-- Scalar-vector product `(λ v)_i = λ * v_i`. -/
def scaleVec {n : Nat} (lam : α) (v : Fin n → α) : Fin n → α :=
  fun i => lam * v i

/-- Column inner product `A_p · A_q = ∑_i A_{i,p} * A_{i,q}` (models `col_dots_raw`). -/
def colDot {m n : Nat} (A : Mat α m n) (p q : Fin n) : α :=
  finSum (fun i => A i p * A i q)

/-- Gram matrix `G(A) = A^T A` (`G(A)_{p,q} = colDot A p q`). -/
def gramMat {m n : Nat} (A : Mat α m n) : Mat α n n :=
  matMul (matTranspose A) A

/-- Squared Frobenius norm `‖A‖_F² = ∑_i ∑_j A_{i,j}²`. -/
def frobSq {m n : Nat} (A : Mat α m n) : α :=
  finSum (fun i => finSum (fun j => A i j * A i j))

/-- Trace of a square matrix `tr(G) = ∑_i G_{i,i}`. -/
def matTrace {n : Nat} (G : Mat α n n) : α :=
  finSum (fun i => G i i)

/-- Diagonal energy `diagEnergy(G) = ∑_i G_{i,i}²`. -/
def diagEnergy {n : Nat} (G : Mat α n n) : α :=
  finSum (fun i => G i i * G i i)

/-- Off-diagonal energy `offDiagEnergy(G) = ∑_i ∑_{j ≠ i} G_{i,j}²`. -/
def offDiagEnergy {n : Nat} (G : Mat α n n) : α :=
  finSum (fun i => finSum (fun j => if i = j then 0 else G i j * G i j))

/-- Weighted Gram reconstruction `U * diag(σ) * V^T` (models `mat_weighted_gram_raw` / `svd_reconstruct`). -/
def svdReconstruct {m n k : Nat} (U : Mat α m k) (sigma : Fin k → α) (V : Mat α n k) : Mat α m n :=
  matMul (matMul U (matDiag sigma)) (matTranspose V)

/-- `n × n` plane Givens rotation matrix `G(p, q, c, s)` acting on plane `(p, q)` with `p ≠ q`. -/
def givensMat {n : Nat} (p q : Fin n) (c s : α) : Mat α n n :=
  fun i j =>
    if i = p ∧ j = p then c
    else if i = q ∧ j = q then c
    else if i = p ∧ j = q then s
    else if i = q ∧ j = p then -s
    else if i = j then 1
    else 0

/-- Direct column-pair rotation of `A` on columns `(p, q)` (models `rotate_cols_raw` in `jacobi_core.zed`):
    - column `p`: `c * A_{i,p} - s * A_{i,q}`
    - column `q`: `s * A_{i,p} + c * A_{i,q}`
    - all other columns unchanged. -/
def rotateCols {m n : Nat} (A : Mat α m n) (p q : Fin n) (c s : α) : Mat α m n :=
  fun i j =>
    if j = p then c * A i p - s * A i q
    else if j = q then s * A i p + c * A i q
    else A i j

/-- Column permutation `(reorderCols A perm)_{i, j} = A_{i, perm j}` (models `reorder_cols_mat`). -/
def reorderCols {m n : Nat} (A : Mat α m n) (perm : Fin n → Fin n) : Mat α m n :=
  fun i j => A i (perm j)

/-- A 2x2 plane rotation parameter bundle `(p, q, c, s)` with `p ≠ q` and `c² + s² = 1`. -/
structure OrthRotation (α : Type) [CommRing α] (n : Nat) where
  p : Fin n
  q : Fin n
  c : α
  s : α
  hpq : p ≠ q
  hunit : c * c + s * s = 1

/-- Apply a list of orthogonal Givens rotations to `(B, V)` (models `osj_sweep_raw`). -/
def applyRotations {m n : Nat} :
    List (OrthRotation α n) → Mat α m n × Mat α n n → Mat α m n × Mat α n n
  | [], st => st
  | r :: rs, (B, V) =>
      applyRotations rs (rotateCols B r.p r.q r.c r.s, rotateCols V r.p r.q r.c r.s)

end MatrixDefs

-- ============================================================================
-- Section 4: Core Matrix Algebra & Givens Orthogonality Theorems
-- ============================================================================

section MatrixAlgebraTheorems

variable {α : Type} [CommRing α]

/-- Theorem 1: Matrix multiplication is associative. -/
theorem matMul_assoc {m k l n : Nat} (A : Mat α m k) (B : Mat α k l) (C : Mat α l n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  calc finSum (fun r => finSum (fun t => A i t * B t r) * C r j)
      = finSum (fun r => finSum (fun t => (A i t * B t r) * C r j)) :=
          finSum_congr (fun r => finSum_mul_right _ _)
    _ = finSum (fun t => finSum (fun r => (A i t * B t r) * C r j)) := finSum_comm _
    _ = finSum (fun t => finSum (fun r => A i t * (B t r * C r j))) :=
          finSum_congr (fun t => finSum_congr (fun r => CommRing.mul_assoc _ _ _))
    _ = finSum (fun t => A i t * finSum (fun r => B t r * C r j)) :=
          finSum_congr (fun t => (finSum_mul_left _ _).symm)

/-- Theorem 2: Transpose of product `(A B)^T = B^T A^T`. -/
theorem matTranspose_mul {m k n : Nat} (A : Mat α m k) (B : Mat α k n) :
    matTranspose (matMul A B) = matMul (matTranspose B) (matTranspose A) := by
  funext i j
  simp only [matTranspose, matMul]
  exact finSum_congr (fun r => CommRing.mul_comm _ _)

/-- Theorem 3: Right identity `A * I = A`. -/
theorem matMul_id_right {m n : Nat} (A : Mat α m n) :
    matMul A (matId n) = A := by
  funext i j
  simp only [matMul, matId]
  rw [finSum_single j]
  · simp [mul_one]
  · intro r hr; simp [hr, mul_zero]

/-- Theorem 4: Left identity `I * A = A`. -/
theorem matMul_id_left {m n : Nat} (A : Mat α m n) :
    matMul (matId m) A = A := by
  funext i j
  simp only [matMul, matId]
  rw [finSum_single i]
  · simp [CommRing.one_mul]
  · intro r hr; simp [Ne.symm hr, zero_mul]

/-- Theorem 5: Matrix-vector multiplication composes with matrix multiplication. -/
theorem matVec_mul {m k n : Nat} (A : Mat α m k) (B : Mat α k n) (v : Fin n → α) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  funext i
  simp only [matVec, matMul]
  calc finSum (fun j => finSum (fun r => A i r * B r j) * v j)
      = finSum (fun j => finSum (fun r => (A i r * B r j) * v j)) :=
          finSum_congr (fun j => finSum_mul_right _ _)
    _ = finSum (fun r => finSum (fun j => (A i r * B r j) * v j)) := finSum_comm _
    _ = finSum (fun r => finSum (fun j => A i r * (B r j * v j))) :=
          finSum_congr (fun r => finSum_congr (fun j => CommRing.mul_assoc _ _ _))
    _ = finSum (fun r => A i r * finSum (fun j => B r j * v j)) :=
          finSum_congr (fun r => (finSum_mul_left _ _).symm)

/-- Theorem 6: Identity matrix acts as identity on vectors. -/
theorem matVec_id {n : Nat} (v : Fin n → α) :
    matVec (matId n) v = v := by
  funext i
  simp only [matVec, matId]
  rw [finSum_single i]
  · simp [CommRing.one_mul]
  · intro r hr; simp [Ne.symm hr, zero_mul]

/-- Theorem 7: Matrix-vector multiplication commutes with scalar multiplication. -/
theorem matVec_scale {m n : Nat} (A : Mat α m n) (lam : α) (v : Fin n → α) :
    matVec A (scaleVec lam v) = scaleVec lam (matVec A v) := by
  funext i
  simp only [matVec, scaleVec]
  rw [finSum_mul_left]
  refine finSum_congr (fun j => ?_)
  rw [← CommRing.mul_assoc, CommRing.mul_comm (A i j) lam, CommRing.mul_assoc]

/-- Theorem 8: Direct column-pair rotation `rotateCols` equals right-multiplication by `givensMat`. -/
theorem rotateCols_eq_matMul_givens {m n : Nat} (A : Mat α m n) {p q : Fin n} (hpq : p ≠ q)
    (c s : α) :
    rotateCols A p q c s = matMul A (givensMat p q c s) := by
  funext i j
  simp only [rotateCols, matMul]
  by_cases hjp : j = p
  · subst hjp
    simp only [↓reduceIte]
    have hfg : ∀ r : Fin n, A i r * givensMat j q c s r j =
        (if r = j then c * A i j else 0) + (if r = q then -(s * A i q) else 0) := by
      intro r
      simp only [givensMat]
      by_cases hrj : r = j
      · subst hrj
        simp only [↓reduceIte, hpq, add_zero]
        exact CommRing.mul_comm _ _
      · by_cases hrq : r = q
        · subst hrq
          simp only [hrj, hpq, ↓reduceIte, and_false, false_and, and_self, CommRing.zero_add]
          rw [mul_neg, CommRing.mul_comm]
        · simp only [hrj, hrq, false_and, ↓reduceIte, mul_zero, add_zero]
    rw [finSum_congr hfg, finSum_add]
    rw [finSum_single j _ (fun r hr => by simp [hr]),
        finSum_single q _ (fun r hr => by simp [hr])]
    simp only [↓reduceIte, CommRing.sub_eq_add_neg]
  · by_cases hjq : j = q
    · subst hjq
      simp only [hjp, ↓reduceIte]
      have hfg : ∀ r : Fin n, A i r * givensMat p j c s r j =
          (if r = p then s * A i p else 0) + (if r = j then c * A i j else 0) := by
        intro r
        simp only [givensMat]
        by_cases hrp : r = p
        · subst hrp
          simp only [hpq, Ne.symm hpq, ↓reduceIte, and_false, false_and, and_self, add_zero]
          exact CommRing.mul_comm _ _
        · by_cases hrj : r = j
          · subst hrj
            simp only [hrp, ↓reduceIte, and_self, CommRing.zero_add]
            exact CommRing.mul_comm _ _
          · simp only [hrp, hrj, false_and, ↓reduceIte, mul_zero, add_zero]
      rw [finSum_congr hfg, finSum_add]
      rw [finSum_single p _ (fun r hr => by simp [hr]),
          finSum_single j _ (fun r hr => by simp [hr])]
      simp only [↓reduceIte]
    · simp only [hjp, hjq, ↓reduceIte]
      rw [finSum_single j]
      · simp [givensMat, hjp, hjq, mul_one]
      · intro r hr
        simp [givensMat, hr, hjp, hjq, mul_zero]

/-- Theorem 9: Exact 2x2 Givens orthogonality `G^T G = I` in arbitrary dimension `n`. -/
theorem givens_orthogonal_left {n : Nat} {p q : Fin n} (hpq : p ≠ q) {c s : α}
    (hunit : c * c + s * s = 1) :
    matMul (matTranspose (givensMat p q c s)) (givensMat p q c s) = matId n := by
  have hG := rotateCols_eq_matMul_givens (matTranspose (givensMat p q c s)) hpq c s
  rw [← hG]
  funext i j
  simp only [rotateCols, matTranspose, givensMat, matId]
  by_cases hjp : j = p
  · subst hjp
    simp only [↓reduceIte]
    by_cases hip : i = j
    · subst hip
      simp only [↓reduceIte, and_self, hpq, Ne.symm hpq, and_false, false_and]
      rw [mul_neg, CommRing.sub_eq_add_neg, neg_neg, hunit]
    · by_cases hiq : i = q
      · subst hiq
        simp only [↓reduceIte, and_self, hpq, Ne.symm hpq, and_false, false_and]
        rw [CommRing.mul_comm c s, sub_self]
      · simp only [hip, hiq, Ne.symm hip, Ne.symm hiq, ↓reduceIte, and_false, mul_zero, sub_self]
  · by_cases hjq : j = q
    · subst hjq
      simp only [hjp, ↓reduceIte]
      by_cases hip : i = p
      · subst hip
        simp only [↓reduceIte, and_self, hpq, and_false, false_and]
        rw [mul_neg, CommRing.mul_comm s c, CommRing.add_neg_cancel]
      · by_cases hiq : i = j
        · subst hiq
          simp only [↓reduceIte, and_self, hpq, Ne.symm hpq, and_false, false_and]
          rw [CommRing.add_comm, hunit]
        · simp only [hip, hiq, Ne.symm hip, Ne.symm hiq, ↓reduceIte, and_false, mul_zero, add_zero]
    · simp only [hjp, hjq, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp [hjp, hjq]
      · simp [hij, Ne.symm hij]

/-- Theorem 10: Transpose of `G(p, q, c, s)` equals `G(p, q, c, -s)`. -/
theorem givens_transpose_eq_neg_sin {n : Nat} {p q : Fin n} (hpq : p ≠ q) (c s : α) :
    matTranspose (givensMat p q c s) = givensMat p q c (-s) := by
  funext i j
  simp only [matTranspose, givensMat]
  by_cases hip : i = p
  · subst hip
    by_cases hjp : j = i
    · subst hjp; simp
    · by_cases hjq : j = q
      · subst hjq; simp [hpq, Ne.symm hpq]
      · simp [hjp, hjq, Ne.symm hjp]
  · by_cases hiq : i = q
    · subst hiq
      by_cases hjp : j = p
      · subst hjp; simp [hpq, Ne.symm hpq, neg_neg]
      · by_cases hjq : j = i
        · subst hjq; simp [Ne.symm hpq]
        · simp [hjp, hjq, Ne.symm hjq, hip]
    · by_cases hij : i = j
      · subst hij; simp [hip, hiq]
      · simp [hip, hiq, hij, Ne.symm hij]

/-- Theorem 11: Exact right orthogonality `G G^T = I` in arbitrary dimension `n`. -/
theorem givens_orthogonal_right {n : Nat} {p q : Fin n} (hpq : p ≠ q) {c s : α}
    (hunit : c * c + s * s = 1) :
    matMul (givensMat p q c s) (matTranspose (givensMat p q c s)) = matId n := by
  have hunit' : c * c + (-s) * (-s) = 1 := by rw [neg_mul_neg]; exact hunit
  have h1 := givens_orthogonal_left hpq hunit'
  rw [givens_transpose_eq_neg_sin hpq c (-s), neg_neg] at h1
  rw [givens_transpose_eq_neg_sin hpq c s]
  exact h1

/-- Theorem 12: 2x2 Givens determinant equals `c² + s² = 1`. -/
theorem givens_det_2x2 {c s : α} (hunit : c * c + s * s = 1) :
    c * c - s * (-s) = 1 := by
  rw [mul_neg, CommRing.sub_eq_add_neg, neg_neg, hunit]

/-- Theorem 13: Composition of two Givens angles preserves unit-circle orthogonality. -/
theorem givens_angle_comp_unit {c1 s1 c2 s2 : α}
    (h1 : c1 * c1 + s1 * s1 = 1) (h2 : c2 * c2 + s2 * s2 = 1) :
    (c1 * c2 - s1 * s2) * (c1 * c2 - s1 * s2) +
    (c1 * s2 + s1 * c2) * (c1 * s2 + s1 * c2) = 1 := by
  have hsq1 : (c1 * c2 - s1 * s2) * (c1 * c2 - s1 * s2) =
      (c1 * c1) * (c2 * c2) + (s1 * s1) * (s2 * s2) -
      ((c1 * c2) * (s1 * s2) + (c1 * c2) * (s1 * s2)) := by
    rw [sub_mul, mul_sub, mul_sub, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg,
        CommRing.sub_eq_add_neg, neg_add, neg_neg, CommRing.mul_comm (s1 * s2) (c1 * c2)]
    have ha : (c1 * c2) * (c1 * c2) = (c1 * c1) * (c2 * c2) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc c2 c1 c2, CommRing.mul_comm c2 c1,
          CommRing.mul_assoc c1 c2 c2, ← CommRing.mul_assoc]
    have hb : (s1 * s2) * (s1 * s2) = (s1 * s1) * (s2 * s2) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc s2 s1 s2, CommRing.mul_comm s2 s1,
          CommRing.mul_assoc s1 s2 s2, ← CommRing.mul_assoc]
    rw [ha, hb, CommRing.sub_eq_add_neg, neg_add]
    rw [CommRing.add_assoc ((c1 * c1) * (c2 * c2)),
        ← CommRing.add_assoc (-((c1 * c2) * (s1 * s2))) (-((c1 * c2) * (s1 * s2))) ((s1 * s1) * (s2 * s2)),
        CommRing.add_comm (-((c1 * c2) * (s1 * s2)) + -((c1 * c2) * (s1 * s2))) ((s1 * s1) * (s2 * s2)),
        ← CommRing.add_assoc]
  have hsq2 : (c1 * s2 + s1 * c2) * (c1 * s2 + s1 * c2) =
      (c1 * c1) * (s2 * s2) + (s1 * s1) * (c2 * c2) +
      ((c1 * c2) * (s1 * s2) + (c1 * c2) * (s1 * s2)) := by
    rw [right_distrib, CommRing.left_distrib, CommRing.left_distrib]
    have ha : (c1 * s2) * (c1 * s2) = (c1 * c1) * (s2 * s2) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc s2 c1 s2, CommRing.mul_comm s2 c1,
          CommRing.mul_assoc c1 s2 s2, ← CommRing.mul_assoc]
    have hb : (s1 * c2) * (s1 * c2) = (s1 * s1) * (c2 * c2) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc c2 s1 c2, CommRing.mul_comm c2 s1,
          CommRing.mul_assoc s1 c2 c2, ← CommRing.mul_assoc]
    have hc : (c1 * s2) * (s1 * c2) = (c1 * c2) * (s1 * s2) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc s2 s1 c2, CommRing.mul_comm s2 s1,
          CommRing.mul_assoc s1 s2 c2, CommRing.mul_comm s2 c2, ← CommRing.mul_assoc s1 c2 s2,
          CommRing.mul_comm s1 c2, CommRing.mul_assoc c2 s1 s2, ← CommRing.mul_assoc]
    rw [ha, hb, CommRing.mul_comm (s1 * c2) (c1 * s2), hc]
    rw [CommRing.add_assoc, ← CommRing.add_assoc ((c1 * c2) * (s1 * s2)) ((c1 * c2) * (s1 * s2)),
        CommRing.add_comm (((c1 * c2) * (s1 * s2)) + ((c1 * c2) * (s1 * s2))),
        ← CommRing.add_assoc]
  rw [hsq1, hsq2, CommRing.sub_eq_add_neg]
  let X := (c1 * c2) * (s1 * s2) + (c1 * c2) * (s1 * s2)
  change (((c1 * c1) * (c2 * c2) + (s1 * s1) * (s2 * s2)) + -X) +
         (((c1 * c1) * (s2 * s2) + (s1 * s1) * (c2 * c2)) + X) = 1
  calc (((c1 * c1) * (c2 * c2) + (s1 * s1) * (s2 * s2)) + -X) +
       (((c1 * c1) * (s2 * s2) + (s1 * s1) * (c2 * c2)) + X)
      = ((c1 * c1) * (c2 * c2) + (s1 * s1) * (s2 * s2)) +
        ((c1 * c1) * (s2 * s2) + (s1 * s1) * (c2 * c2)) + (-X + X) := by
          rw [CommRing.add_assoc, ← CommRing.add_assoc (-X),
              CommRing.add_comm (-X) ((c1 * c1) * (s2 * s2) + (s1 * s1) * (c2 * c2)),
              CommRing.add_assoc ((c1 * c1) * (s2 * s2) + (s1 * s1) * (c2 * c2)),
              ← CommRing.add_assoc]
    _ = ((c1 * c1) * (c2 * c2) + (c1 * c1) * (s2 * s2)) +
        ((s1 * s1) * (s2 * s2) + (s1 * s1) * (c2 * c2)) := by
          rw [neg_add_cancel, add_zero]
          rw [CommRing.add_assoc, ← CommRing.add_assoc ((s1 * s1) * (s2 * s2)),
              CommRing.add_comm ((s1 * s1) * (s2 * s2)) ((c1 * c1) * (s2 * s2)),
              CommRing.add_assoc ((c1 * c1) * (s2 * s2)), ← CommRing.add_assoc]
    _ = (c1 * c1) * (c2 * c2 + s2 * s2) + (s1 * s1) * (c2 * c2 + s2 * s2) := by
          rw [← CommRing.left_distrib, CommRing.add_comm ((s1 * s1) * (s2 * s2)),
              ← CommRing.left_distrib]
    _ = (c1 * c1 + s1 * s1) * (c2 * c2 + s2 * s2) := (right_distrib _ _ _).symm
    _ = 1 * 1 := by rw [h1, h2]
    _ = 1 := CommRing.one_mul 1

/-- Theorem 14: Product of two orthogonal matrices is orthogonal (`(U V)^T (U V) = I`). -/
theorem orthogonal_mul_left {n : Nat} {U V : Mat α n n}
    (hU : matMul (matTranspose U) U = matId n)
    (hV : matMul (matTranspose V) V = matId n) :
    matMul (matTranspose (matMul U V)) (matMul U V) = matId n := by
  rw [matTranspose_mul, matMul_assoc, ← matMul_assoc (matTranspose U) U V,
      hU, matMul_id_left, hV]

/-- Theorem 15: Product of two right-orthogonal matrices is right-orthogonal (`(U V)(U V)^T = I`). -/
theorem orthogonal_mul_right {n : Nat} {U V : Mat α n n}
    (hU : matMul U (matTranspose U) = matId n)
    (hV : matMul V (matTranspose V) = matId n) :
    matMul (matMul U V) (matTranspose (matMul U V)) = matId n := by
  rw [matTranspose_mul, matMul_assoc, ← matMul_assoc V (matTranspose V) (matTranspose U),
      hV, matMul_id_left, hU]

end MatrixAlgebraTheorems

-- ============================================================================
-- Section 5: Frobenius Norm Preservation & Gram Similarity / Eigenvalues
-- ============================================================================

section FrobeniusAndSpectralTheorems

variable {α : Type} [CommRing α]

/-- Theorem 16: Plane rotation preserves the 2D Euclidean norm squared of any pair `(x, y)`. -/
theorem plane_rot_norm_sq {c s : α} (hunit : c * c + s * s = 1) (x y : α) :
    (c * x - s * y) * (c * x - s * y) + (s * x + c * y) * (s * x + c * y) =
    x * x + y * y := by
  have h1 : (c * x - s * y) * (c * x - s * y) =
      (c * c) * (x * x) + (s * s) * (y * y) - ((c * s) * (x * y) + (c * s) * (x * y)) := by
    rw [sub_mul, mul_sub, mul_sub, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg,
        CommRing.sub_eq_add_neg, neg_add, neg_neg, CommRing.mul_comm (s * y) (c * x)]
    have ha : (c * x) * (c * x) = (c * c) * (x * x) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc x c x, CommRing.mul_comm x c,
          CommRing.mul_assoc c x x, ← CommRing.mul_assoc]
    have hb : (s * y) * (s * y) = (s * s) * (y * y) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc y s y, CommRing.mul_comm y s,
          CommRing.mul_assoc s y y, ← CommRing.mul_assoc]
    have hc : (c * x) * (s * y) = (c * s) * (x * y) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc x s y, CommRing.mul_comm x s,
          CommRing.mul_assoc s x y, ← CommRing.mul_assoc]
    rw [ha, hb, hc, CommRing.sub_eq_add_neg, neg_add]
    rw [CommRing.add_assoc ((c * c) * (x * x)),
        ← CommRing.add_assoc (-((c * s) * (x * y))) (-((c * s) * (x * y))) ((s * s) * (y * y)),
        CommRing.add_comm (-((c * s) * (x * y)) + -((c * s) * (x * y))) ((s * s) * (y * y)),
        ← CommRing.add_assoc]
  have h2 : (s * x + c * y) * (s * x + c * y) =
      (s * s) * (x * x) + (c * c) * (y * y) + ((c * s) * (x * y) + (c * s) * (x * y)) := by
    rw [right_distrib, CommRing.left_distrib, CommRing.left_distrib]
    have ha : (s * x) * (s * x) = (s * s) * (x * x) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc x s x, CommRing.mul_comm x s,
          CommRing.mul_assoc s x x, ← CommRing.mul_assoc]
    have hb : (c * y) * (c * y) = (c * c) * (y * y) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc y c y, CommRing.mul_comm y c,
          CommRing.mul_assoc c y y, ← CommRing.mul_assoc]
    have hc : (s * x) * (c * y) = (c * s) * (x * y) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc x c y, CommRing.mul_comm x c,
          CommRing.mul_assoc c x y, ← CommRing.mul_assoc, CommRing.mul_comm s c]
    rw [ha, hb, CommRing.mul_comm (c * y) (s * x), hc]
    rw [CommRing.add_assoc, ← CommRing.add_assoc ((c * s) * (x * y)) ((c * s) * (x * y)),
        CommRing.add_comm (((c * s) * (x * y)) + ((c * s) * (x * y))),
        ← CommRing.add_assoc]
  rw [h1, h2, CommRing.sub_eq_add_neg]
  let X := (c * s) * (x * y) + (c * s) * (x * y)
  change (((c * c) * (x * x) + (s * s) * (y * y)) + -X) +
         (((s * s) * (x * x) + (c * c) * (y * y)) + X) = x * x + y * y
  calc (((c * c) * (x * x) + (s * s) * (y * y)) + -X) +
       (((s * s) * (x * x) + (c * c) * (y * y)) + X)
      = ((c * c) * (x * x) + (s * s) * (y * y)) +
        ((s * s) * (x * x) + (c * c) * (y * y)) + (-X + X) := by
          rw [CommRing.add_assoc, ← CommRing.add_assoc (-X),
              CommRing.add_comm (-X) ((s * s) * (x * x) + (c * c) * (y * y)),
              CommRing.add_assoc ((s * s) * (x * x) + (c * c) * (y * y)),
              ← CommRing.add_assoc]
    _ = ((c * c) * (x * x) + (s * s) * (x * x)) +
        ((c * c) * (y * y) + (s * s) * (y * y)) := by
          rw [neg_add_cancel, add_zero]
          rw [CommRing.add_assoc, ← CommRing.add_assoc ((s * s) * (y * y)),
              CommRing.add_comm ((s * s) * (y * y)) ((s * s) * (x * x)),
              CommRing.add_assoc ((s * s) * (x * x)), ← CommRing.add_assoc,
              CommRing.add_comm ((s * s) * (y * y)) ((c * c) * (y * y))]
    _ = (c * c + s * s) * (x * x) + (c * c + s * s) * (y * y) := by
          rw [← right_distrib, ← right_distrib]
    _ = 1 * (x * x) + 1 * (y * y) := by rw [hunit]
    _ = x * x + y * y := by rw [CommRing.one_mul, CommRing.one_mul]

/-- Theorem 17: Every column Givens rotation preserves the full `m × n` Frobenius norm squared
    `‖rotateCols A p q c s‖_F² = ‖A‖_F²`. -/
theorem frobSq_rotateCols_preserved {m n : Nat} (A : Mat α m n) {p q : Fin n} (hpq : p ≠ q)
    {c s : α} (hunit : c * c + s * s = 1) :
    frobSq (rotateCols A p q c s) = frobSq A := by
  simp only [frobSq]
  refine finSum_congr (fun i => ?_)
  refine finSum_pair_invariant hpq (fun j => A i j * A i j)
    (fun j => rotateCols A p q c s i j * rotateCols A p q c s i j) ?_ ?_
  · intro k hkp hkq
    simp [rotateCols, hkp, hkq]
  · simp only [rotateCols, ↓reduceIte, Ne.symm hpq]
    exact plane_rot_norm_sq hunit (A i p) (A i q)

/-- Theorem 18: Frobenius norm squared equals trace of the Gram matrix: `‖A‖_F² = tr(A^T A)`. -/
theorem frobSq_eq_trace_gram {m n : Nat} (A : Mat α m n) :
    frobSq A = matTrace (gramMat A) := by
  simp only [frobSq, matTrace, gramMat, matMul, matTranspose]
  exact finSum_comm (fun i j => A i j * A i j)

/-- Theorem 19: Full `n × n` Gram similarity `(A G)^T (A G) = G^T (A^T A) G`. -/
theorem gramMat_rotateCols_similarity {m n : Nat} (A : Mat α m n) {p q : Fin n} (hpq : p ≠ q)
    (c s : α) :
    gramMat (rotateCols A p q c s) =
    matMul (matTranspose (givensMat p q c s)) (matMul (gramMat A) (givensMat p q c s)) := by
  rw [rotateCols_eq_matMul_givens A hpq c s]
  simp only [gramMat]
  rw [matTranspose_mul, matMul_assoc, matMul_assoc]

/-- Theorem 20: Exact full `n × n` eigenvalue/eigenvector preservation of `A^T A` under any
    orthogonal Givens rotation: if `(A^T A) v = λ v`, then `((A G)^T (A G)) (G^T v) = λ (G^T v)`. -/
theorem gramMat_eigenvalue_preserved {m n : Nat} (A : Mat α m n) {p q : Fin n} (hpq : p ≠ q)
    {c s : α} (hunit : c * c + s * s = 1) (lam : α) (v : Fin n → α)
    (heig : matVec (gramMat A) v = scaleVec lam v) :
    matVec (gramMat (rotateCols A p q c s)) (matVec (matTranspose (givensMat p q c s)) v) =
    scaleVec lam (matVec (matTranspose (givensMat p q c s)) v) := by
  rw [gramMat_rotateCols_similarity A hpq c s]
  rw [← matVec_mul, matMul_assoc, matMul_assoc,
      givens_orthogonal_right hpq hunit, matMul_id_right]
  rw [matVec_mul, heig, matVec_scale]

/-- Exact 2x2 rotated Gram `(p, p)` entry. -/
def rotGramApp (app aqq apq c s : α) : α :=
  (c * c) * app - two α * (c * s) * apq + (s * s) * aqq

/-- Exact 2x2 rotated Gram `(q, q)` entry. -/
def rotGramAqq (app aqq apq c s : α) : α :=
  (s * s) * app + two α * (c * s) * apq + (c * c) * aqq

/-- Exact 2x2 rotated Gram `(p, q)` entry. -/
def rotGramApq (app aqq apq c s : α) : α :=
  (c * s) * (app - aqq) + (c * c - s * s) * apq

/-- Theorem 21: Rotated `(p, p)` Gram entry equals `rotGramApp`. -/
theorem gram_rot_pp {m n : Nat} (A : Mat α m n) {p q : Fin n} (_hpq : p ≠ q) (c s : α) :
    gramMat (rotateCols A p q c s) p p =
    rotGramApp (gramMat A p p) (gramMat A q q) (gramMat A p q) c s := by
  simp only [gramMat, matMul, matTranspose, rotateCols, ↓reduceIte, rotGramApp]
  rw [finSum_mul_left, finSum_mul_left, finSum_mul_left, two_mul]
  have hterm : ∀ i : Fin m,
      (c * A i p - s * A i q) * (c * A i p - s * A i q) =
      (c * c) * (A i p * A i p) + (-(((c * s) * (A i p * A i q)) + ((c * s) * (A i p * A i q)))) +
      (s * s) * (A i q * A i q) := by
    intro i
    rw [sub_mul, mul_sub, mul_sub, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg,
        CommRing.sub_eq_add_neg, neg_add, neg_neg, CommRing.mul_comm (s * A i q) (c * A i p)]
    have ha : (c * A i p) * (c * A i p) = (c * c) * (A i p * A i p) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc (A i p) c, CommRing.mul_comm (A i p) c,
          CommRing.mul_assoc c (A i p), ← CommRing.mul_assoc]
    have hb : (s * A i q) * (s * A i q) = (s * s) * (A i q * A i q) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc (A i q) s, CommRing.mul_comm (A i q) s,
          CommRing.mul_assoc s (A i q), ← CommRing.mul_assoc]
    have hc : (c * A i p) * (s * A i q) = (c * s) * (A i p * A i q) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc (A i p) s, CommRing.mul_comm (A i p) s,
          CommRing.mul_assoc s (A i p), ← CommRing.mul_assoc]
    rw [ha, hb, hc, neg_add, CommRing.add_assoc, CommRing.add_assoc, ← CommRing.add_assoc (-((c * s) * (A i p * A i q)))]
  rw [finSum_congr hterm, finSum_add, finSum_add]
  have hneg : finSum (fun i => -(((c * s) * (A i p * A i q)) + ((c * s) * (A i p * A i q)))) =
      -(finSum (fun i => (c * s + c * s) * (A i p * A i q))) := by
    symm
    apply neg_eq_of_add_eq_zero
    rw [← finSum_add]
    have hz : ∀ i, (c * s + c * s) * (A i p * A i q) +
        -(((c * s) * (A i p * A i q)) + ((c * s) * (A i p * A i q))) = 0 := by
      intro i; rw [right_distrib, CommRing.add_neg_cancel]
    rw [finSum_congr hz]
    exact finSum_zero
  rw [hneg, CommRing.sub_eq_add_neg]

/-- Theorem 22: Rotated `(q, q)` Gram entry equals `rotGramAqq`. -/
theorem gram_rot_qq {m n : Nat} (A : Mat α m n) {p q : Fin n} (hpq : p ≠ q) (c s : α) :
    gramMat (rotateCols A p q c s) q q =
    rotGramAqq (gramMat A p p) (gramMat A q q) (gramMat A p q) c s := by
  simp only [gramMat, matMul, matTranspose, rotateCols, ↓reduceIte, Ne.symm hpq, rotGramAqq]
  rw [finSum_mul_left, finSum_mul_left, finSum_mul_left, two_mul]
  have hterm : ∀ i : Fin m,
      (s * A i p + c * A i q) * (s * A i p + c * A i q) =
      (s * s) * (A i p * A i p) + (c * s + c * s) * (A i p * A i q) +
      (c * c) * (A i q * A i q) := by
    intro i
    rw [right_distrib, CommRing.left_distrib, CommRing.left_distrib, right_distrib]
    have ha : (s * A i p) * (s * A i p) = (s * s) * (A i p * A i p) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc (A i p) s, CommRing.mul_comm (A i p) s,
          CommRing.mul_assoc s (A i p), ← CommRing.mul_assoc]
    have hb : (c * A i q) * (c * A i q) = (c * c) * (A i q * A i q) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc (A i q) c, CommRing.mul_comm (A i q) c,
          CommRing.mul_assoc c (A i q), ← CommRing.mul_assoc]
    have hc : (s * A i p) * (c * A i q) = (c * s) * (A i p * A i q) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc (A i p) c, CommRing.mul_comm (A i p) c,
          CommRing.mul_assoc c (A i p), ← CommRing.mul_assoc, CommRing.mul_comm s c]
    rw [ha, hb, CommRing.mul_comm (c * A i q) (s * A i p), hc, CommRing.add_assoc,
        ← CommRing.add_assoc ((c * s) * (A i p * A i q)) ((c * s) * (A i p * A i q)),
        ← CommRing.add_assoc]
  rw [finSum_congr hterm, finSum_add, finSum_add]

/-- Theorem 23: Rotated `(p, q)` Gram entry equals `rotGramApq`. -/
theorem gram_rot_pq {m n : Nat} (A : Mat α m n) {p q : Fin n} (hpq : p ≠ q) (c s : α) :
    gramMat (rotateCols A p q c s) p q =
    rotGramApq (gramMat A p p) (gramMat A q q) (gramMat A p q) c s := by
  simp only [gramMat, matMul, matTranspose, rotateCols, ↓reduceIte, Ne.symm hpq, rotGramApq]
  rw [mul_sub, finSum_mul_left, finSum_mul_left, finSum_mul_left, CommRing.sub_eq_add_neg]
  have hneg : -(finSum (fun i => (c * s) * (A i q * A i q))) =
      finSum (fun i => -((c * s) * (A i q * A i q))) := by
    apply neg_eq_of_add_eq_zero
    rw [← finSum_add, finSum_congr (fun i => CommRing.add_neg_cancel _), finSum_zero]
  rw [hneg, ← finSum_add, ← finSum_add]
  refine finSum_congr (fun i => ?_)
  rw [sub_mul, CommRing.left_distrib, CommRing.left_distrib, sub_mul]
  have h1 : (c * A i p) * (s * A i p) = (c * s) * (A i p * A i p) := by
    rw [CommRing.mul_assoc, ← CommRing.mul_assoc (A i p) s, CommRing.mul_comm (A i p) s,
        CommRing.mul_assoc s (A i p), ← CommRing.mul_assoc]
  have h2 : (c * A i p) * (c * A i q) = (c * c) * (A i p * A i q) := by
    rw [CommRing.mul_assoc, ← CommRing.mul_assoc (A i p) c, CommRing.mul_comm (A i p) c,
        CommRing.mul_assoc c (A i p), ← CommRing.mul_assoc]
  have h3 : (s * A i q) * (s * A i p) = (s * s) * (A i p * A i q) := by
    rw [CommRing.mul_assoc, ← CommRing.mul_assoc (A i q) s, CommRing.mul_comm (A i q) s,
        CommRing.mul_assoc s (A i q), ← CommRing.mul_assoc, CommRing.mul_comm (A i q) (A i p)]
  have h4 : (s * A i q) * (c * A i q) = (c * s) * (A i q * A i q) := by
    rw [CommRing.mul_assoc, ← CommRing.mul_assoc (A i q) c, CommRing.mul_comm (A i q) c,
        CommRing.mul_assoc c (A i q), ← CommRing.mul_assoc, CommRing.mul_comm s c]
  rw [h1, h2, h3, h4, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, neg_add]
  rw [CommRing.add_assoc, ← CommRing.add_assoc ((c * c) * (A i p * A i q)),
      CommRing.add_comm ((c * c) * (A i p * A i q)) (-((s * s) * (A i p * A i q))),
      CommRing.add_assoc (-((s * s) * (A i p * A i q))),
      CommRing.add_comm ((c * c) * (A i p * A i q)) (-((c * s) * (A i q * A i q))),
      ← CommRing.add_assoc (-((s * s) * (A i p * A i q))),
      CommRing.add_comm (-((s * s) * (A i p * A i q))) (-((c * s) * (A i q * A i q))),
      CommRing.add_assoc (-((c * s) * (A i q * A i q))),
      CommRing.add_comm (-((s * s) * (A i p * A i q))) ((c * c) * (A i p * A i q)),
      ← CommRing.add_assoc]

/-- Theorem 24: 2x2 Gram block trace preservation: `app' + aqq' = app + aqq`. -/
theorem rotGram_trace_preserved (app aqq apq : α) {c s : α} (hunit : c * c + s * s = 1) :
    rotGramApp app aqq apq c s + rotGramAqq app aqq apq c s = app + aqq := by
  simp only [rotGramApp, rotGramAqq, CommRing.sub_eq_add_neg]
  let X := two α * (c * s) * apq
  change (((c * c) * app + -X) + (s * s) * aqq) + (((s * s) * app + X) + (c * c) * aqq) = app + aqq
  calc (((c * c) * app + -X) + (s * s) * aqq) + (((s * s) * app + X) + (c * c) * aqq)
      = ((c * c) * app + (s * s) * app) + ((c * c) * aqq + (s * s) * aqq) + (-X + X) := by
          rw [CommRing.add_assoc ((c * c) * app) (-X),
              CommRing.add_comm (-X) ((s * s) * aqq), ← CommRing.add_assoc ((c * c) * app),
              CommRing.add_assoc ((s * s) * app) X,
              CommRing.add_comm X ((c * c) * aqq), ← CommRing.add_assoc ((s * s) * app)]
          rw [CommRing.add_assoc, ← CommRing.add_assoc (-X),
              CommRing.add_comm (-X) ((s * s) * app + (c * c) * aqq),
              CommRing.add_assoc ((s * s) * app + (c * c) * aqq), ← CommRing.add_assoc]
          rw [CommRing.add_assoc ((c * c) * app),
              ← CommRing.add_assoc ((s * s) * aqq) ((s * s) * app),
              CommRing.add_comm ((s * s) * aqq) ((s * s) * app),
              CommRing.add_assoc ((s * s) * app), ← CommRing.add_assoc ((c * c) * app),
              CommRing.add_comm ((s * s) * aqq) ((c * c) * aqq)]
    _ = (c * c + s * s) * app + (c * c + s * s) * aqq := by
          rw [neg_add_cancel, add_zero, ← right_distrib, ← right_distrib]
    _ = app + aqq := by rw [hunit, CommRing.one_mul, CommRing.one_mul]

/-- Theorem 25: 2x2 Gram block determinant preservation: `app' * aqq' - (apq')² = app * aqq - apq²`. -/
theorem rotGram_det_preserved (app aqq apq : α) {c s : α} (hunit : c * c + s * s = 1) :
    rotGramApp app aqq apq c s * rotGramAqq app aqq apq c s -
    rotGramApq app aqq apq c s * rotGramApq app aqq apq c s =
    app * aqq - apq * apq := by
  let u00 := c * app - s * apq
  let u01 := s * app + c * apq
  let u10 := c * apq - s * aqq
  let u11 := s * apq + c * aqq
  have hM1 : rotGramApp app aqq apq c s = c * u00 - s * u10 := by
    simp only [rotGramApp, u00, u10, two_mul, mul_sub, right_distrib]
    rw [← CommRing.mul_assoc, ← CommRing.mul_assoc, ← CommRing.mul_assoc, ← CommRing.mul_assoc,
        CommRing.mul_comm s c, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg,
        CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, neg_add, neg_add, neg_neg,
        CommRing.add_assoc, CommRing.add_assoc, CommRing.add_assoc]
  have hM2 : rotGramAqq app aqq apq c s = s * u01 + c * u11 := by
    simp only [rotGramAqq, u01, u11, two_mul, CommRing.left_distrib, right_distrib]
    rw [← CommRing.mul_assoc, ← CommRing.mul_assoc, ← CommRing.mul_assoc, ← CommRing.mul_assoc,
        CommRing.mul_comm s c, CommRing.add_assoc, CommRing.add_assoc, CommRing.add_assoc]
  have hM3 : rotGramApq app aqq apq c s = c * u01 - s * u11 := by
    simp only [rotGramApq, u01, u11, CommRing.left_distrib, mul_sub, sub_mul]
    rw [← CommRing.mul_assoc, ← CommRing.mul_assoc, ← CommRing.mul_assoc, ← CommRing.mul_assoc,
        CommRing.mul_comm s c, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg,
        CommRing.sub_eq_add_neg, neg_add]
    rw [CommRing.add_assoc ((c * s) * app),
        CommRing.add_comm (-((c * s) * aqq)) ((c * c) * apq + -((s * s) * apq)),
        CommRing.add_assoc ((c * c) * apq),
        CommRing.add_assoc ((c * s) * app)]
  have hM4 : rotGramApq app aqq apq c s = s * u00 + c * u10 := by
    simp only [rotGramApq, u00, u10, mul_sub, sub_mul]
    rw [← CommRing.mul_assoc, ← CommRing.mul_assoc, ← CommRing.mul_assoc, ← CommRing.mul_assoc,
        CommRing.mul_comm s c, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg,
        CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg]
    rw [CommRing.add_assoc ((c * s) * app),
        CommRing.add_comm ((c * c) * apq) (-((s * s) * apq)),
        CommRing.add_comm (-((c * s) * aqq)) (-((s * s) * apq) + (c * c) * apq),
        CommRing.add_assoc (-((s * s) * apq)),
        CommRing.add_assoc ((c * s) * app)]
  have hdet2 : ∀ a00 a01 a10 a11 : α,
      (c * a00 - s * a10) * (s * a01 + c * a11) -
      (c * a01 - s * a11) * (s * a00 + c * a10) =
      (c * c + s * s) * (a00 * a11 - a01 * a10) := by
    intro a00 a01 a10 a11
    rw [sub_mul, sub_mul, CommRing.left_distrib, CommRing.left_distrib,
        CommRing.left_distrib, CommRing.left_distrib,
        right_distrib, mul_sub, mul_sub]
    have p1 : (c * a00) * (s * a01) = (c * s) * (a00 * a01) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc a00 s, CommRing.mul_comm a00 s,
          CommRing.mul_assoc s a00, ← CommRing.mul_assoc]
    have p2 : (c * a00) * (c * a11) = (c * c) * (a00 * a11) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc a00 c, CommRing.mul_comm a00 c,
          CommRing.mul_assoc c a00, ← CommRing.mul_assoc]
    have p3 : (s * a10) * (s * a01) = (s * s) * (a01 * a10) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc a10 s, CommRing.mul_comm a10 s,
          CommRing.mul_assoc s a10, ← CommRing.mul_assoc, CommRing.mul_comm a10 a01]
    have p4 : (s * a10) * (c * a11) = (c * s) * (a10 * a11) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc a10 c, CommRing.mul_comm a10 c,
          CommRing.mul_assoc c a10, ← CommRing.mul_assoc, CommRing.mul_comm s c]
    have p5 : (c * a01) * (s * a00) = (c * s) * (a00 * a01) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc a01 s, CommRing.mul_comm a01 s,
          CommRing.mul_assoc s a01, ← CommRing.mul_assoc, CommRing.mul_comm a01 a00]
    have p6 : (c * a01) * (c * a10) = (c * c) * (a01 * a10) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc a01 c, CommRing.mul_comm a01 c,
          CommRing.mul_assoc c a01, ← CommRing.mul_assoc]
    have p7 : (s * a11) * (s * a00) = (s * s) * (a00 * a11) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc a11 s, CommRing.mul_comm a11 s,
          CommRing.mul_assoc s a11, ← CommRing.mul_assoc, CommRing.mul_comm a11 a00]
    have p8 : (s * a11) * (c * a10) = (c * s) * (a10 * a11) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc a11 c, CommRing.mul_comm a11 c,
          CommRing.mul_assoc c a11, ← CommRing.mul_assoc, CommRing.mul_comm s c,
          CommRing.mul_comm a11 a10]
    rw [p1, p2, p3, p4, p5, p6, p7, p8]
    let A1 := (c * s) * (a00 * a01)
    let A2 := (c * c) * (a00 * a11)
    let A3 := (s * s) * (a01 * a10)
    let A4 := (c * s) * (a10 * a11)
    let B1 := (c * c) * (a01 * a10)
    let B2 := (s * s) * (a00 * a11)
    rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg,
        CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg,
        neg_add, neg_add, neg_add, neg_add, neg_add, neg_neg, neg_neg]
    change ((A1 + A2) + (-A3 + -A4)) + ((-A1 + -B1) + (B2 + A4)) = (A2 + -B1) + (B2 + -A3)
    have hL : (A1 + A2) + (-A3 + -A4) = (A2 + -A3) + (A1 + -A4) := by
      rw [CommRing.add_comm A1 A2, CommRing.add_assoc A2 A1,
          ← CommRing.add_assoc A1 (-A3) (-A4), CommRing.add_comm A1 (-A3),
          CommRing.add_assoc (-A3) A1 (-A4), ← CommRing.add_assoc A2 (-A3)]
    have hR : (-A1 + -B1) + (B2 + A4) = (-B1 + B2) + (-A1 + A4) := by
      rw [CommRing.add_comm (-A1) (-B1), CommRing.add_assoc (-B1) (-A1),
          ← CommRing.add_assoc (-A1) B2 A4, CommRing.add_comm (-A1) B2,
          CommRing.add_assoc B2 (-A1) A4, ← CommRing.add_assoc (-B1) B2]
    calc ((A1 + A2) + (-A3 + -A4)) + ((-A1 + -B1) + (B2 + A4))
        = ((A2 + -B1) + (B2 + -A3)) + ((A1 + -A1) + (-A4 + A4)) := by
            rw [hL, hR, CommRing.add_assoc (A2 + -A3),
                ← CommRing.add_assoc (A1 + -A4) (-B1 + B2),
                CommRing.add_comm (A1 + -A4) (-B1 + B2),
                CommRing.add_assoc (-B1 + B2) (A1 + -A4),
                ← CommRing.add_assoc (A2 + -A3) (-B1 + B2)]
            congr 1
            · rw [CommRing.add_assoc A2 (-A3), ← CommRing.add_assoc (-A3) (-B1) B2,
                  CommRing.add_comm (-A3) (-B1), CommRing.add_assoc (-B1) (-A3) B2,
                  CommRing.add_comm (-A3) B2, ← CommRing.add_assoc A2 (-B1)]
            · rw [CommRing.add_assoc A1 (-A4), ← CommRing.add_assoc (-A4) (-A1) A4,
                  CommRing.add_comm (-A4) (-A1), CommRing.add_assoc (-A1) (-A4) A4,
                  ← CommRing.add_assoc A1 (-A1)]
      _ = (A2 + -B1) + (B2 + -A3) := by
            rw [CommRing.add_neg_cancel, neg_add_cancel, add_zero, add_zero]
  rw [hM1, hM2]
  have h34 : rotGramApq app aqq apq c s * rotGramApq app aqq apq c s =
      (c * u01 - s * u11) * (s * u00 + c * u10) := by
    rw [← hM3, ← hM4]
  rw [h34, hdet2 u00 u01 u10 u11, CommRing.mul_comm u01 u10]
  dsimp only [u00, u01, u10, u11]
  rw [hdet2 app apq apq aqq, hunit, CommRing.one_mul, CommRing.one_mul]

/-- Theorem 26: 2x2 Gram block Frobenius norm squared preservation:
    `(app')² + (aqq')² + 2 (apq')² = app² + aqq² + 2 apq²`. -/
theorem rotGram_frobSq_preserved (app aqq apq : α) {c s : α} (hunit : c * c + s * s = 1) :
    rotGramApp app aqq apq c s * rotGramApp app aqq apq c s +
    rotGramAqq app aqq apq c s * rotGramAqq app aqq apq c s +
    two α * (rotGramApq app aqq apq c s * rotGramApq app aqq apq c s) =
    app * app + aqq * aqq + two α * (apq * apq) := by
  have hid : ∀ x y z : α,
      x * x + y * y + two α * (z * z) = (x + y) * (x + y) - two α * (x * y - z * z) := by
    intro x y z
    rw [right_distrib, CommRing.left_distrib, CommRing.left_distrib,
        CommRing.mul_comm y x, mul_sub, two_mul, two_mul,
        CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, neg_add, neg_neg]
    let X := x * x
    let Y := y * y
    let M := x * y
    let Z := z * z
    change (X + Y) + (Z + Z) = ((X + M) + (M + Y)) + (-(M + M) + (Z + Z))
    rw [CommRing.add_assoc X M, ← CommRing.add_assoc M M Y, CommRing.add_comm (M + M) Y,
        ← CommRing.add_assoc X Y (M + M), CommRing.add_assoc (X + Y) (M + M),
        ← CommRing.add_assoc (M + M) (-(M + M)) (Z + Z), CommRing.add_neg_cancel,
        CommRing.zero_add]
  rw [hid, hid, rotGram_trace_preserved app aqq apq hunit,
      rotGram_det_preserved app aqq apq hunit]

/-- Theorem 27: 2x2 Gram characteristic polynomial preservation (exact eigenvalue preservation):
    `∀ λ, (app' - λ)(aqq' - λ) - (apq')² = (app - λ)(aqq - λ) - apq²`. -/
theorem rotGram_charpoly_preserved (app aqq apq : α) {c s : α} (hunit : c * c + s * s = 1)
    (lam : α) :
    (rotGramApp app aqq apq c s - lam) * (rotGramAqq app aqq apq c s - lam) -
    rotGramApq app aqq apq c s * rotGramApq app aqq apq c s =
    (app - lam) * (aqq - lam) - apq * apq := by
  have hexp : ∀ a b e : α,
      (a - lam) * (b - lam) - e * e =
      lam * lam - lam * (a + b) + (a * b - e * e) := by
    intro a b e
    rw [sub_mul, mul_sub, mul_sub, CommRing.left_distrib,
        CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg,
        CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg,
        neg_add, neg_add, neg_neg, CommRing.mul_comm a lam]
    let L := lam * lam
    let P := lam * a
    let Q := lam * b
    let AB := a * b
    let E := e * e
    change ((AB + -P) + (-Q + L)) + -E = (L + (-P + -Q)) + (AB + -E)
    rw [CommRing.add_assoc AB (-P), ← CommRing.add_assoc (-P) (-Q) L,
        CommRing.add_comm (-P + -Q) L, ← CommRing.add_assoc AB L (-P + -Q),
        CommRing.add_comm AB L, CommRing.add_assoc L AB (-P + -Q),
        CommRing.add_comm AB (-P + -Q), ← CommRing.add_assoc L (-P + -Q) AB,
        CommRing.add_assoc (L + (-P + -Q)) AB (-E)]
  rw [hexp, hexp, rotGram_trace_preserved app aqq apq hunit,
      rotGram_det_preserved app aqq apq hunit]

end FrobeniusAndSpectralTheorems

-- ============================================================================
-- Section 6: Jacobi Annihilation & Strict Off-Diagonal Energy Reduction
-- ============================================================================

section JacobiDescentTheorems

variable {α : Type} [CommRing α]

/-- Theorem 28: Soundness of `jacobi_cs_raw` tangent equation:
    if `s = t * c` and `(1 - t²) * apq = t * (aqq - app)`, then `rotGramApq = 0`! -/
theorem jacobi_tangent_annihilates {app aqq apq c s t : α}
    (hs : s = t * c)
    (htan : (1 - t * t) * apq = t * (aqq - app)) :
    rotGramApq app aqq apq c s = 0 := by
  simp only [rotGramApq]
  rw [hs]
  have h1 : c * (t * c) * (app - aqq) = -((c * c) * (t * (aqq - app))) := by
    have hneg : app - aqq = -(aqq - app) := by
      rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, neg_add, neg_neg, CommRing.add_comm]
    rw [hneg, mul_neg]
    congr 1
    rw [CommRing.mul_comm t c, ← CommRing.mul_assoc, CommRing.mul_assoc (c * c) t]
  have h2 : (c * c - (t * c) * (t * c)) * apq = (c * c) * ((1 - t * t) * apq) := by
    have htc : (t * c) * (t * c) = (c * c) * (t * t) := by
      rw [CommRing.mul_assoc, ← CommRing.mul_assoc c t c, CommRing.mul_comm c t,
          CommRing.mul_assoc t c c, ← CommRing.mul_assoc, CommRing.mul_comm (t * t)]
    have hcc1 : c * c - (c * c) * (t * t) = (c * c) * (1 - t * t) := by
      rw [mul_sub, mul_one]
    rw [htc, hcc1, CommRing.mul_assoc]
  rw [h1, h2, htan, neg_add_cancel]

/-- Theorem 29: Fast diagonal update equivalence (verifies `sym_rotate_pair_raw` lines 168-170
    in `zed/lib/math/jacobi_core.zed`): under `s = t * c`, `c² + s² = 1`, and
    `(1 - t²) * apq = t * (aqq - app)`, we have `app' = app - t * apq` and `aqq' = aqq + t * apq`. -/
theorem jacobi_fast_diag_updates {app aqq apq c s t : α}
    (hs : s = t * c)
    (hunit : c * c + s * s = 1)
    (htan : (1 - t * t) * apq = t * (aqq - app)) :
    rotGramApp app aqq apq c s = app - t * apq ∧
    rotGramAqq app aqq apq c s = aqq + t * apq := by
  have hcc : c * c = 1 - s * s := by
    rw [← hunit, add_sub_cancel]
  have hts : (c * c) * (t * t) = s * s := by
    rw [hs]
    calc (c * c) * (t * t)
        = (t * t) * (c * c) := CommRing.mul_comm _ _
      _ = t * (t * (c * c)) := CommRing.mul_assoc _ _ _
      _ = t * ((t * c) * c) := by rw [← CommRing.mul_assoc t c c]
      _ = t * (c * (t * c)) := by rw [CommRing.mul_comm (t * c) c]
      _ = (t * c) * (t * c) := (CommRing.mul_assoc _ _ _).symm
  have h1t2 : (c * c) * (1 + t * t) = 1 := by
    rw [CommRing.left_distrib, mul_one, hts, hunit]
  have happ : rotGramApp app aqq apq c s = app - t * apq := by
    simp only [rotGramApp]
    rw [hcc, sub_mul, CommRing.one_mul]
    have hstep : (app - (s * s) * app) - two α * (c * s) * apq + (s * s) * aqq =
        app + ((s * s) * (aqq - app) - two α * (c * s) * apq) := by
      rw [mul_sub, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg,
          CommRing.sub_eq_add_neg]
      rw [CommRing.add_assoc app, CommRing.add_assoc app]
      congr 1
      rw [CommRing.add_assoc (-((s * s) * app)),
          CommRing.add_comm (-(two α * (c * s) * apq)) ((s * s) * aqq),
          ← CommRing.add_assoc (-((s * s) * app)),
          CommRing.add_comm (-((s * s) * app)) ((s * s) * aqq)]
    rw [hstep]
    have hdelta : (s * s) * (aqq - app) - two α * (c * s) * apq = -(t * apq) := by
      have hss : (s * s) * (aqq - app) = (c * c) * (t * ((1 - t * t) * apq)) := by
        rw [htan, ← hts, CommRing.mul_assoc (c * c), CommRing.mul_assoc t t]
      have h2cs : two α * (c * s) * apq = (c * c) * (two α * (t * apq)) := by
        rw [hs, CommRing.mul_comm t c, ← CommRing.mul_assoc c c t,
            CommRing.mul_comm (two α) ((c * c) * t), CommRing.mul_assoc (c * c) t (two α),
            CommRing.mul_comm t (two α), CommRing.mul_assoc (c * c) (two α * t) apq,
            CommRing.mul_assoc (two α) t apq]
      rw [hss, h2cs, ← mul_sub]
      have hinner : t * ((1 - t * t) * apq) - two α * (t * apq) =
          -((1 + t * t) * (t * apq)) := by
        rw [sub_mul, CommRing.one_mul, mul_sub, two_mul, right_distrib, CommRing.one_mul,
            CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, neg_add, neg_add]
        have h3 : t * ((t * t) * apq) = (t * t) * (t * apq) := by
          rw [← CommRing.mul_assoc t (t * t), CommRing.mul_comm t (t * t), CommRing.mul_assoc]
        rw [h3]
        let U := t * apq
        let V := (t * t) * (t * apq)
        change (U + -V) + (-U + -U) = -U + -V
        calc (U + -V) + (-U + -U)
            = (U + -U) + (-U + -V) := by
                rw [CommRing.add_assoc U (-V), ← CommRing.add_assoc (-V) (-U) (-U),
                    CommRing.add_comm (-V) (-U), CommRing.add_assoc (-U) (-V) (-U),
                    ← CommRing.add_assoc U (-U), CommRing.add_comm (-V) (-U)]
          _ = -U + -V := by rw [CommRing.add_neg_cancel, CommRing.zero_add]
      rw [hinner, mul_neg, ← CommRing.mul_assoc, h1t2, CommRing.one_mul]
    rw [hdelta, ← CommRing.sub_eq_add_neg]
  have haqq : rotGramAqq app aqq apq c s = aqq + t * apq := by
    have htr := rotGram_trace_preserved app aqq apq hunit
    rw [happ] at htr
    have h1 : (app - t * apq) + rotGramAqq app aqq apq c s =
              (app - t * apq) + (aqq + t * apq) := by
      rw [htr, CommRing.sub_eq_add_neg, CommRing.add_assoc app,
          CommRing.add_comm (-(t * apq)), CommRing.add_assoc aqq,
          CommRing.add_neg_cancel, add_zero]
    exact add_left_cancel h1
  exact ⟨happ, haqq⟩

/-- Theorem 30: Frobenius decomposition of any square matrix into diagonal + off-diagonal energy:
    `frobSq G = diagEnergy G + offDiagEnergy G`. -/
theorem frobSq_eq_diag_add_offDiag {n : Nat} (G : Mat α n n) :
    frobSq G = diagEnergy G + offDiagEnergy G := by
  simp only [frobSq, diagEnergy, offDiagEnergy]
  rw [← finSum_add]
  refine finSum_congr (fun i => ?_)
  have h1 : G i i * G i i = finSum (fun j => if i = j then G i j * G i j else 0) := by
    rw [finSum_single i]
    · simp
    · intro j hj; simp [Ne.symm hj]
  rw [h1, ← finSum_add]
  refine finSum_congr (fun j => ?_)
  by_cases hij : i = j
  · subst hij; simp [add_zero]
  · simp [hij, CommRing.zero_add]

/-- Theorem 31: Cross-column Gram preservation: for every `k ∉ {p, q}`,
    `(G'_{k,p})² + (G'_{k,q})² = (G_{k,p})² + (G_{k,q})²`. -/
theorem gram_rot_cross_col_sq {m n : Nat} (A : Mat α m n) {p q k : Fin n}
    (hpq : p ≠ q) (hkp : k ≠ p) (hkq : k ≠ q) {c s : α} (hunit : c * c + s * s = 1) :
    gramMat (rotateCols A p q c s) k p * gramMat (rotateCols A p q c s) k p +
    gramMat (rotateCols A p q c s) k q * gramMat (rotateCols A p q c s) k q =
    gramMat A k p * gramMat A k p + gramMat A k q * gramMat A k q := by
  have h1 : gramMat (rotateCols A p q c s) k p =
      c * gramMat A k p - s * gramMat A k q := by
    simp only [gramMat, matMul, matTranspose, rotateCols, ↓reduceIte, hkp, hkq]
    rw [finSum_mul_left, finSum_mul_left, CommRing.sub_eq_add_neg]
    have hneg : -(finSum (fun i => s * (A i k * A i q))) =
        finSum (fun i => -(s * (A i k * A i q))) := by
      apply neg_eq_of_add_eq_zero
      rw [← finSum_add, finSum_congr (fun i => CommRing.add_neg_cancel _), finSum_zero]
    rw [hneg, ← finSum_add]
    refine finSum_congr (fun i => ?_)
    rw [mul_sub, CommRing.sub_eq_add_neg]
    have ha : A i k * (c * A i p) = c * (A i k * A i p) := by
      rw [← CommRing.mul_assoc, CommRing.mul_comm (A i k) c, CommRing.mul_assoc]
    have hb : A i k * (s * A i q) = s * (A i k * A i q) := by
      rw [← CommRing.mul_assoc, CommRing.mul_comm (A i k) s, CommRing.mul_assoc]
    rw [ha, hb]
  have h2 : gramMat (rotateCols A p q c s) k q =
      s * gramMat A k p + c * gramMat A k q := by
    simp only [gramMat, matMul, matTranspose, rotateCols, ↓reduceIte, hkp, hkq, Ne.symm hpq]
    rw [finSum_mul_left, finSum_mul_left, ← finSum_add]
    refine finSum_congr (fun i => ?_)
    rw [CommRing.left_distrib]
    have ha : A i k * (s * A i p) = s * (A i k * A i p) := by
      rw [← CommRing.mul_assoc, CommRing.mul_comm (A i k) s, CommRing.mul_assoc]
    have hb : A i k * (c * A i q) = c * (A i k * A i q) := by
      rw [← CommRing.mul_assoc, CommRing.mul_comm (A i k) c, CommRing.mul_assoc]
    rw [ha, hb]
  rw [h1, h2]
  exact plane_rot_norm_sq hunit (gramMat A k p) (gramMat A k q)

/-- Helper: Gram matrix is symmetric (`G_{i,j} = G_{j,i}`). -/
theorem gramMat_symm {m n : Nat} (A : Mat α m n) (i j : Fin n) :
    gramMat A i j = gramMat A j i := by
  simp only [gramMat, matMul, matTranspose]
  exact finSum_congr (fun r => CommRing.mul_comm _ _)

/-- Helper: Gram entries outside columns/rows `{p, q}` are untouched. -/
theorem gram_rot_other {m n : Nat} (A : Mat α m n) {p q i j : Fin n}
    (hip : i ≠ p) (hiq : i ≠ q) (hjp : j ≠ p) (hjq : j ≠ q) (c s : α) :
    gramMat (rotateCols A p q c s) i j = gramMat A i j := by
  simp only [gramMat, matMul, matTranspose, rotateCols, hip, hiq, hjp, hjq, ↓reduceIte]

/-- Theorem 32: Full `n × n` Gram Frobenius norm squared preservation:
    `‖(A G)^T (A G)‖_F² = ‖A^T A‖_F²`. -/
theorem gram_frobSq_preserved {m n : Nat} (A : Mat α m n) {p q : Fin n} (hpq : p ≠ q)
    {c s : α} (hunit : c * c + s * s = 1) :
    frobSq (gramMat (rotateCols A p q c s)) = frobSq (gramMat A) := by
  let B := rotateCols A p q c s
  let G := gramMat A
  let G' := gramMat B
  have hrow_other : ∀ k : Fin n, k ≠ p → k ≠ q →
      finSum (fun j => G' k j * G' k j) = finSum (fun j => G k j * G k j) := by
    intro k hkp hkq
    refine finSum_pair_invariant hpq (fun j => G k j * G k j) (fun j => G' k j * G' k j) ?_ ?_
    · intro j hjp hjq
      dsimp only [G', G, B]
      rw [gram_rot_other A hkp hkq hjp hjq]
    · exact gram_rot_cross_col_sq A hpq hkp hkq hunit
  have hrow_pq :
      finSum (fun j => G' p j * G' p j) + finSum (fun j => G' q j * G' q j) =
      finSum (fun j => G p j * G p j) + finSum (fun j => G q j * G q j) := by
    rw [← finSum_add, ← finSum_add]
    refine finSum_pair_invariant hpq
      (fun j => G p j * G p j + G q j * G q j)
      (fun j => G' p j * G' p j + G' q j * G' q j) ?_ ?_
    · intro k hkp hkq
      dsimp only [G', G]
      rw [gramMat_symm B p k, gramMat_symm B q k, gramMat_symm A p k, gramMat_symm A q k]
      exact gram_rot_cross_col_sq A hpq hkp hkq hunit
    · dsimp only [G', G]
      rw [gramMat_symm B q p, gramMat_symm A q p]
      dsimp only [B]
      rw [gram_rot_pp A hpq c s, gram_rot_qq A hpq c s, gram_rot_pq A hpq c s]
      have h2 := rotGram_frobSq_preserved (G p p) (G q q) (G p q) hunit
      rw [two_mul, two_mul] at h2
      have hre : ∀ a b e : α, (a + e) + (e + b) = a + b + (e + e) := by
        intro a b e
        rw [CommRing.add_assoc a e, ← CommRing.add_assoc e e b,
            CommRing.add_comm (e + e) b, ← CommRing.add_assoc a b (e + e)]
      rw [hre, hre]
      exact h2
  simp only [frobSq]
  exact finSum_pair_invariant hpq
    (fun i => finSum (fun j => G i j * G i j))
    (fun i => finSum (fun j => G' i j * G' i j))
    hrow_other hrow_pq

/-- Theorem 33: Exact off-diagonal energy change identity for any `n × n` orthogonal rotation:
    `off((A G)^T (A G)) + 2 * a_pq² = off(A^T A) + 2 * (a'_pq)²`. -/
theorem offDiagEnergy_exact_change {m n : Nat} (A : Mat α m n) {p q : Fin n} (hpq : p ≠ q)
    {c s : α} (hunit : c * c + s * s = 1) :
    offDiagEnergy (gramMat (rotateCols A p q c s)) + two α * (gramMat A p q * gramMat A p q) =
    offDiagEnergy (gramMat A) +
    two α * (gramMat (rotateCols A p q c s) p q * gramMat (rotateCols A p q c s) p q) := by
  let B := rotateCols A p q c s
  let G := gramMat A
  let G' := gramMat B
  have hfrob : diagEnergy G' + offDiagEnergy G' = diagEnergy G + offDiagEnergy G := by
    rw [← frobSq_eq_diag_add_offDiag, ← frobSq_eq_diag_add_offDiag]
    exact gram_frobSq_preserved A hpq hunit
  have hdiag : diagEnergy G' + (G p p * G p p + G q q * G q q) =
      diagEnergy G + (G' p p * G' p p + G' q q * G' q q) := by
    simp only [diagEnergy]
    exact finSum_replace_pair hpq (fun i => G i i * G i i) (fun i => G' i i * G' i i)
      (fun k hkp hkq => by dsimp only [G', G, B]; rw [gram_rot_other A hkp hkq hkp hkq])
  have h2x2 : (G' p p * G' p p + G' q q * G' q q) + two α * (G' p q * G' p q) =
      (G p p * G p p + G q q * G q q) + two α * (G p q * G p q) := by
    dsimp only [G', G, B]
    rw [gram_rot_pp A hpq c s, gram_rot_qq A hpq c s, gram_rot_pq A hpq c s]
    exact rotGram_frobSq_preserved (G p p) (G q q) (G p q) hunit
  have hcomb :
      (diagEnergy G' + (G p p * G p p + G q q * G q q)) +
      (offDiagEnergy G' + two α * (G p q * G p q)) =
      (diagEnergy G' + (G p p * G p p + G q q * G q q)) +
      (offDiagEnergy G + two α * (G' p q * G' p q)) := by
    calc (diagEnergy G' + (G p p * G p p + G q q * G q q)) +
         (offDiagEnergy G' + two α * (G p q * G p q))
        = (diagEnergy G' + offDiagEnergy G') +
          ((G p p * G p p + G q q * G q q) + two α * (G p q * G p q)) := by
            rw [CommRing.add_assoc, ← CommRing.add_assoc (G p p * G p p + G q q * G q q),
                CommRing.add_comm (G p p * G p p + G q q * G q q) (offDiagEnergy G'),
                CommRing.add_assoc (offDiagEnergy G'), ← CommRing.add_assoc]
      _ = (diagEnergy G + offDiagEnergy G) +
          ((G' p p * G' p p + G' q q * G' q q) + two α * (G' p q * G' p q)) := by
            rw [hfrob, ← h2x2]
      _ = (diagEnergy G + (G' p p * G' p p + G' q q * G' q q)) +
          (offDiagEnergy G + two α * (G' p q * G' p q)) := by
            rw [CommRing.add_assoc, ← CommRing.add_assoc (offDiagEnergy G),
                CommRing.add_comm (offDiagEnergy G) (G' p p * G' p p + G' q q * G' q q),
                CommRing.add_assoc (G' p p * G' p p + G' q q * G' q q), ← CommRing.add_assoc]
      _ = (diagEnergy G' + (G p p * G p p + G q q * G q q)) +
          (offDiagEnergy G + two α * (G' p q * G' p q)) := by rw [← hdiag]
  exact add_left_cancel hcomb

/-- Theorem 34: Exact off-diagonal energy drop when `a'_pq = 0`:
    `off((A G)^T (A G)) + 2 * a_pq² = off(A^T A)`. -/
theorem offDiagEnergy_annihilation_drop {m n : Nat} (A : Mat α m n) {p q : Fin n} (hpq : p ≠ q)
    {c s : α} (hunit : c * c + s * s = 1)
    (hannih : gramMat (rotateCols A p q c s) p q = 0) :
    offDiagEnergy (gramMat (rotateCols A p q c s)) + two α * (gramMat A p q * gramMat A p q) =
    offDiagEnergy (gramMat A) := by
  have h := offDiagEnergy_exact_change A hpq hunit
  rw [hannih, mul_zero, mul_zero, add_zero] at h
  exact h

/-- Theorem 35: Exact diagonal energy gain when `a'_pq = 0`:
    `diagEnergy((A G)^T (A G)) = diagEnergy(A^T A) + 2 * a_pq²`. -/
theorem diagEnergy_annihilation_gain {m n : Nat} (A : Mat α m n) {p q : Fin n} (hpq : p ≠ q)
    {c s : α} (hunit : c * c + s * s = 1)
    (hannih : gramMat (rotateCols A p q c s) p q = 0) :
    diagEnergy (gramMat (rotateCols A p q c s)) =
    diagEnergy (gramMat A) + two α * (gramMat A p q * gramMat A p q) := by
  have hfrob : diagEnergy (gramMat (rotateCols A p q c s)) +
      offDiagEnergy (gramMat (rotateCols A p q c s)) =
      diagEnergy (gramMat A) + offDiagEnergy (gramMat A) := by
    rw [← frobSq_eq_diag_add_offDiag, ← frobSq_eq_diag_add_offDiag]
    exact gram_frobSq_preserved A hpq hunit
  have hdrop := offDiagEnergy_annihilation_drop A hpq hunit hannih
  rw [← hdrop, ← CommRing.add_assoc] at hfrob
  have h1 : diagEnergy (gramMat (rotateCols A p q c s)) +
      offDiagEnergy (gramMat (rotateCols A p q c s)) =
      (diagEnergy (gramMat A) + two α * (gramMat A p q * gramMat A p q)) +
      offDiagEnergy (gramMat (rotateCols A p q c s)) := by
    rw [hfrob, CommRing.add_assoc, CommRing.add_comm (offDiagEnergy (gramMat (rotateCols A p q c s))),
        ← CommRing.add_assoc]
  exact add_right_cancel h1

end JacobiDescentTheorems

section StrictDescentTheorems

variable {α : Type} [OrderedCommRing α]

/-- Theorem 36 (CLAUDE_AUDIT N2 Core Strict Descent):
    Whenever `a_pq ≠ 0` and the orthogonal Givens rotation annihilates `a'_pq = 0`,
    the global off-diagonal energy `off(A^T A)` strictly decreases! -/
theorem offDiagEnergy_strict_decrease {m n : Nat} (A : Mat α m n) {p q : Fin n} (hpq : p ≠ q)
    {c s : α} (hunit : c * c + s * s = 1)
    (hannih : gramMat (rotateCols A p q c s) p q = 0)
    (hneq : gramMat A p q ≠ 0) :
    offDiagEnergy (gramMat (rotateCols A p q c s)) < offDiagEnergy (gramMat A) := by
  have hdrop := offDiagEnergy_annihilation_drop A hpq hunit hannih
  have hsq : 0 < gramMat A p q * gramMat A p q := OrderedCommRing.sq_pos_of_ne_zero _ hneq
  have h2sq : 0 < two α * (gramMat A p q * gramMat A p q) := by
    rw [two_mul]
    exact add_pos hsq hsq
  exact lt_of_add_pos hdrop h2sq

/-- Theorem 37: Equivalently, diagonal energy strictly increases whenever `a_pq ≠ 0` and `a'_pq = 0`. -/
theorem diagEnergy_strict_increase {m n : Nat} (A : Mat α m n) {p q : Fin n} (hpq : p ≠ q)
    {c s : α} (hunit : c * c + s * s = 1)
    (hannih : gramMat (rotateCols A p q c s) p q = 0)
    (hneq : gramMat A p q ≠ 0) :
    diagEnergy (gramMat A) < diagEnergy (gramMat (rotateCols A p q c s)) := by
  have hgain := diagEnergy_annihilation_gain A hpq hunit hannih
  have hsq : 0 < gramMat A p q * gramMat A p q := OrderedCommRing.sq_pos_of_ne_zero _ hneq
  have h2sq : 0 < two α * (gramMat A p q * gramMat A p q) := by
    rw [two_mul]
    exact add_pos hsq hsq
  exact lt_of_add_pos hgain.symm h2sq

/-- Theorem 38: Zero off-diagonal energy characterizes pairwise column orthogonality of `B`. -/
theorem offDiagEnergy_zero_iff_col_orthogonal {m n : Nat} (B : Mat α m n) :
    offDiagEnergy (gramMat B) = 0 ↔ ∀ p q : Fin n, p ≠ q → gramMat B p q = 0 := by
  have hinner_nn : ∀ i j : Fin n, 0 ≤ (if i = j then (0 : α) else gramMat B i j * gramMat B i j) := by
    intro i j
    by_cases hij : i = j
    · simp [hij, OrderedCommRing.le_refl]
    · simp [hij, OrderedCommRing.sq_nonneg]
  have houter_nn : ∀ i : Fin n,
      0 ≤ finSum (fun j => if i = j then (0 : α) else gramMat B i j * gramMat B i j) :=
    fun i => finSum_nonneg (hinner_nn i)
  simp only [offDiagEnergy]
  rw [finSum_eq_zero_iff houter_nn]
  constructor
  · intro h p q hpq
    have hp := (finSum_eq_zero_iff (hinner_nn p)).mp (h p) q
    simp only [hpq, ↓reduceIte] at hp
    exact eq_zero_of_sq_eq_zero hp
  · intro horth i
    rw [finSum_eq_zero_iff (hinner_nn i)]
    intro j
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, horth i j hij, mul_zero]

end StrictDescentTheorems

-- ============================================================================
-- Section 7: Multi-Step Sweep Induction & Orthogonal SVD Reconstruction
-- ============================================================================

section SweepAndReconstructionTheorems

variable {α : Type} [CommRing α]

/-- State invariant maintained across every one-sided Jacobi sweep step:
    `V^T V = I`, `V V^T = I`, `B = A V`, and `‖B‖_F² = ‖A‖_F²`. -/
structure OsjInvariant {m n : Nat} (A B : Mat α m n) (V : Mat α n n) : Prop where
  v_orth_left : matMul (matTranspose V) V = matId n
  v_orth_right : matMul V (matTranspose V) = matId n
  factor_eq : B = matMul A V
  frob_eq : frobSq B = frobSq A

/-- Theorem 39: Initial state `(A, I_n)` satisfies `OsjInvariant`. -/
theorem osjInvariant_init {m n : Nat} (A : Mat α m n) :
    OsjInvariant A A (matId n) where
  v_orth_left := by
    have htr : matTranspose (matId n : Mat α n n) = matId n := by
      funext i j; simp only [matTranspose, matId]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [htr, matMul_id_left]
  v_orth_right := by
    have htr : matTranspose (matId n : Mat α n n) = matId n := by
      funext i j; simp only [matTranspose, matId]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [htr, matMul_id_left]
  factor_eq := (matMul_id_right A).symm
  frob_eq := rfl

/-- Theorem 40: Single orthogonal rotation preserves `OsjInvariant`. -/
theorem osjInvariant_step {m n : Nat} {A B : Mat α m n} {V : Mat α n n}
    (hinv : OsjInvariant A B V) (r : OrthRotation α n) :
    OsjInvariant A (rotateCols B r.p r.q r.c r.s) (rotateCols V r.p r.q r.c r.s) where
  v_orth_left := by
    rw [rotateCols_eq_matMul_givens V r.hpq r.c r.s]
    exact orthogonal_mul_left hinv.v_orth_left (givens_orthogonal_left r.hpq r.hunit)
  v_orth_right := by
    rw [rotateCols_eq_matMul_givens V r.hpq r.c r.s]
    exact orthogonal_mul_right hinv.v_orth_right (givens_orthogonal_right r.hpq r.hunit)
  factor_eq := by
    rw [rotateCols_eq_matMul_givens B r.hpq r.c r.s,
        rotateCols_eq_matMul_givens V r.hpq r.c r.s,
        hinv.factor_eq, matMul_assoc]
  frob_eq := by
    rw [frobSq_rotateCols_preserved B r.hpq r.hunit, hinv.frob_eq]

/-- Theorem 41: Arbitrary multi-step sweep (`applyRotations`) preserves `OsjInvariant`
    (`V^T V = V V^T = I`, `B = A V`, `‖B‖_F² = ‖A‖_F²`). -/
theorem osjInvariant_sweep {m n : Nat} (A : Mat α m n) (rs : List (OrthRotation α n))
    {B : Mat α m n} {V : Mat α n n} (hinv : OsjInvariant A B V) :
    let res := applyRotations rs (B, V)
    OsjInvariant A res.1 res.2 := by
  induction rs generalizing B V with
  | nil => exact hinv
  | cons r rest ih =>
    exact ih (osjInvariant_step hinv r)

/-- Theorem 42: Exact orthogonal SVD reconstruction `U * diag(σ) * V^T = A` whenever
    `OsjInvariant A B V` holds and `B = U * diag(σ)`. -/
theorem svd_reconstruction_exact {m n : Nat} {A B U : Mat α m n} {V : Mat α n n}
    {sigma : Fin n → α}
    (hinv : OsjInvariant A B V)
    (hB : B = matMul U (matDiag sigma)) :
    svdReconstruct U sigma V = A := by
  simp only [svdReconstruct]
  rw [← hB, hinv.factor_eq, matMul_assoc, hinv.v_orth_right, matMul_id_right]

/-- Theorem 43: Parseval / Frobenius-singular-value identity: if `OsjInvariant A B V`,
    `B = U * diag(σ)`, and `U^T U = I`, then `‖A‖_F² = ∑_j σ_j²`. -/
theorem svd_frobSq_eq_sum_sigma_sq {m n : Nat} {A B U : Mat α m n} {V : Mat α n n}
    {sigma : Fin n → α}
    (hinv : OsjInvariant A B V)
    (hB : B = matMul U (matDiag sigma))
    (hU : matMul (matTranspose U) U = matId n) :
    frobSq A = finSum (fun j => sigma j * sigma j) := by
  rw [← hinv.frob_eq, frobSq_eq_trace_gram, hB]
  simp only [matTrace, gramMat]
  rw [matTranspose_mul, matMul_assoc, ← matMul_assoc (matTranspose U) U,
      hU, matMul_id_left]
  refine finSum_congr (fun j => ?_)
  simp only [matMul, matTranspose, matDiag]
  rw [finSum_single j]
  · simp
  · intro r hr; simp [hr, mul_zero]

/-- Theorem 44: Column permutation invariance of `svdReconstruct` (`reorder_cols_mat` in
    `jacobi_core.zed`): if `perm` is a bijection with inverse `invPerm`, then reordering
    `U`, `σ`, and `V` by `perm` preserves `U Σ V^T` identically! -/
theorem svd_reconstruct_perm_invariant {m n : Nat} (U : Mat α m n) (sigma : Fin n → α)
    (V : Mat α n n) (perm invPerm : Fin n → Fin n)
    (hleft : ∀ j, invPerm (perm j) = j)
    (hright : ∀ j, perm (invPerm j) = j) :
    svdReconstruct (reorderCols U perm) (fun j => sigma (perm j)) (reorderCols V perm) =
    svdReconstruct U sigma V := by
  have hsum_perm : ∀ {k : Nat} (p q : Fin k → Fin k)
      (_ : ∀ j, q (p j) = j) (_ : ∀ j, p (q j) = j) (f : Fin k → α),
      finSum (fun j => f (p j)) = finSum f := by
    intro k p q hqp hpq f
    have h1 : finSum (fun j => f (p j)) =
        finSum (fun j => finSum (fun r => if p j = r then f r else 0)) := by
      refine finSum_congr (fun j => ?_)
      rw [finSum_single (p j)]
      · simp
      · intro r hr; simp [Ne.symm hr]
    rw [h1, finSum_comm]
    refine finSum_congr (fun r => ?_)
    rw [finSum_single (q r)]
    · simp [hpq r]
    · intro j hj
      have hne : p j ≠ r := by
        intro heq
        apply hj
        rw [← hqp j, heq]
      simp [hne]
  funext i j
  have hsimp : ∀ (X : Mat α m n) (s : Fin n → α) (Y : Mat α n n),
      svdReconstruct X s Y i j = finSum (fun r => (X i r * s r) * Y j r) := by
    intro X s Y
    simp only [svdReconstruct, matMul, matTranspose, matDiag]
    refine finSum_congr (fun r => ?_)
    rw [finSum_single r]
    · simp
    · intro t ht; simp [ht, mul_zero]
  rw [hsimp (reorderCols U perm) (fun r => sigma (perm r)) (reorderCols V perm),
      hsimp U sigma V]
  simp only [reorderCols]
  exact hsum_perm perm invPerm hleft hright (fun r => (U i r * sigma r) * V j r)

end SweepAndReconstructionTheorems

-- ============================================================================
-- Section 8: Executable Exact Rationals (`RatQ`) & OrderedCommRing Instance (`Q`)
-- ============================================================================

/-- Exact positive-denominator rational `num / den` (`den > 0`) for executable witnesses. -/
structure RatQ where
  num : Int
  den : Int
  hden : 0 < den
  deriving Repr

namespace RatQ

def ofInt (z : Int) : RatQ := ⟨z, 1, by omega⟩

def mkQ (n : Int) (d : Int) (hd : 0 < d) : RatQ := ⟨n, d, hd⟩

def add (a b : RatQ) : RatQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.hden b.hden⟩

def neg (a : RatQ) : RatQ :=
  ⟨-a.num, a.den, a.hden⟩

def sub (a b : RatQ) : RatQ :=
  add a (neg b)

def mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.hden b.hden⟩

/-- Exact rational equivalence (`a.num * b.den = b.num * a.den`). -/
def Equiv (a b : RatQ) : Prop :=
  a.num * b.den = b.num * a.den

/-- Computable `Bool` equality test for executable `rfl` / `decide` witnesses. -/
def beq (a b : RatQ) : Bool :=
  a.num * b.den == b.num * a.den

/-- Computable `Bool` strict less-than test for executable `rfl` / `decide` witnesses. -/
def blt (a b : RatQ) : Bool :=
  a.num * b.den < b.num * a.den

def Le (a b : RatQ) : Prop :=
  a.num * b.den ≤ b.num * a.den

def Lt (a b : RatQ) : Prop :=
  a.num * b.den < b.num * a.den

theorem equiv_refl (a : RatQ) : Equiv a a := rfl

theorem equiv_symm {a b : RatQ} (h : Equiv a b) : Equiv b a := h.symm

theorem equiv_trans {a b c : RatQ} (h1 : Equiv a b) (h2 : Equiv b c) : Equiv a c := by
  unfold Equiv at h1 h2 ⊢
  have hb : b.den ≠ 0 := by have := b.hden; omega
  have hmul : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by grind
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by grind
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = c.num * a.den * b.den := by grind
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance ratQSetoid : Setoid RatQ where
  r := Equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

end RatQ

/-- Exact rational field `Q` as the quotient of `RatQ` by cross-multiplication equivalence. -/
abbrev Q := Quotient RatQ.ratQSetoid

namespace Q

def mk (r : RatQ) : Q := Quotient.mk RatQ.ratQSetoid r

def ofInt (z : Int) : Q := mk (RatQ.ofInt z)

instance : Zero Q := ⟨ofInt 0⟩
instance : One Q := ⟨ofInt 1⟩

instance : Add Q := ⟨Quotient.lift₂ (fun a b => mk (RatQ.add a b)) (by
  intro a1 b1 a2 b2 ha hb
  apply Quotient.sound
  change (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den) =
         (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den)
  change a1.num * a2.den = a2.num * a1.den at ha
  change b1.num * b2.den = b2.num * b1.den at hb
  grind)⟩

instance : Neg Q := ⟨Quotient.lift (fun a => mk (RatQ.neg a)) (by
  intro a1 a2 ha
  apply Quotient.sound
  change (-a1.num) * a2.den = (-a2.num) * a1.den
  change a1.num * a2.den = a2.num * a1.den at ha
  grind)⟩

instance : Sub Q := ⟨fun a b => a + (-b)⟩

instance : Mul Q := ⟨Quotient.lift₂ (fun a b => mk (RatQ.mul a b)) (by
  intro a1 b1 a2 b2 ha hb
  apply Quotient.sound
  change (a1.num * b1.num) * (a2.den * b2.den) = (a2.num * b2.num) * (a1.den * b1.den)
  change a1.num * a2.den = a2.num * a1.den at ha
  change b1.num * b2.den = b2.num * b1.den at hb
  grind)⟩

private theorem le_wd {a1 b1 a2 b2 : RatQ} (ha : RatQ.Equiv a1 a2) (hb : RatQ.Equiv b1 b2) :
    RatQ.Le a1 b1 ↔ RatQ.Le a2 b2 := by
  unfold RatQ.Equiv RatQ.Le at *
  have ha1 := a1.hden; have ha2 := a2.hden
  have hb1 := b1.hden; have hb2 := b2.hden
  have hpos1 : 0 < a2.den * b2.den := Int.mul_pos ha2 hb2
  have hpos2 : 0 < a1.den * b1.den := Int.mul_pos ha1 hb1
  constructor
  · intro h
    have h1 : (a1.num * b1.den) * (a2.den * b2.den) ≤ (b1.num * a1.den) * (a2.den * b2.den) :=
      Int.mul_le_mul_of_nonneg_right h (by omega)
    have h2 : (a2.num * b2.den) * (a1.den * b1.den) ≤ (b2.num * a2.den) * (a1.den * b1.den) := by
      have eL : (a1.num * b1.den) * (a2.den * b2.den) = (a2.num * b2.den) * (a1.den * b1.den) := by grind
      have eR : (b1.num * a1.den) * (a2.den * b2.den) = (b2.num * a2.den) * (a1.den * b1.den) := by grind
      omega
    exact Int.le_of_mul_le_mul_right h2 hpos2
  · intro h
    have h1 : (a2.num * b2.den) * (a1.den * b1.den) ≤ (b2.num * a2.den) * (a1.den * b1.den) :=
      Int.mul_le_mul_of_nonneg_right h (by omega)
    have h2 : (a1.num * b1.den) * (a2.den * b2.den) ≤ (b1.num * a1.den) * (a2.den * b2.den) := by
      have eL : (a1.num * b1.den) * (a2.den * b2.den) = (a2.num * b2.den) * (a1.den * b1.den) := by grind
      have eR : (b1.num * a1.den) * (a2.den * b2.den) = (b2.num * a2.den) * (a1.den * b1.den) := by grind
      omega
    exact Int.le_of_mul_le_mul_right h2 hpos1

private theorem lt_wd {a1 b1 a2 b2 : RatQ} (ha : RatQ.Equiv a1 a2) (hb : RatQ.Equiv b1 b2) :
    RatQ.Lt a1 b1 ↔ RatQ.Lt a2 b2 := by
  have h1 := le_wd ha hb
  have h2 := le_wd hb ha
  unfold RatQ.Lt RatQ.Le at *
  omega

instance : LE Q := ⟨Quotient.lift₂ RatQ.Le (fun _ _ _ _ ha hb => propext (le_wd ha hb))⟩
instance : LT Q := ⟨Quotient.lift₂ RatQ.Lt (fun _ _ _ _ ha hb => propext (lt_wd ha hb))⟩

/-- `Q` forms a `CommRing`. -/
instance : CommRing Q where
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
    change ((x.num * y.den + y.num * x.den) * z.den + z.num * (x.den * y.den)) *
           (x.den * (y.den * z.den)) =
           (x.num * (y.den * z.den) + (y.num * z.den + z.num * y.den) * x.den) *
           ((x.den * y.den) * z.den)
    grind
  add_comm a b := by
    refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound ?_)
    change (x.num * y.den + y.num * x.den) * (y.den * x.den) =
           (y.num * x.den + x.num * y.den) * (x.den * y.den)
    grind
  zero_add a := by
    refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
    change (0 * x.den + x.num * 1) * x.den = x.num * (1 * x.den)
    grind
  add_neg_cancel a := by
    refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
    change (x.num * x.den + (-x.num) * x.den) * 1 = 0 * (x.den * x.den)
    grind
  sub_eq_add_neg _ _ := rfl
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
    change (x.num * y.num * z.num) * (x.den * (y.den * z.den)) =
           (x.num * (y.num * z.num)) * (x.den * y.den * z.den)
    grind
  mul_comm a b := by
    refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound ?_)
    change (x.num * y.num) * (y.den * x.den) = (y.num * x.num) * (x.den * y.den)
    grind
  one_mul a := by
    refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
    change (1 * x.num) * x.den = x.num * (1 * x.den)
    grind
  left_distrib a b c := by
    refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
    change (x.num * (y.num * z.den + z.num * y.den)) * ((x.den * y.den) * (x.den * z.den)) =
           ((x.num * y.num) * (x.den * z.den) + (x.num * z.num) * (x.den * y.den)) *
           (x.den * (y.den * z.den))
    grind

/-- `Q` forms an `OrderedCommRing`, so all 44 general theorems apply directly to exact rationals. -/
instance : OrderedCommRing Q where
  le_refl a := Quotient.inductionOn a (fun x => Int.le_refl (x.num * x.den))
  le_trans a b c := by
    refine Quotient.inductionOn₃ a b c (fun x y z h1 h2 => ?_)
    change x.num * y.den ≤ y.num * x.den at h1
    change y.num * z.den ≤ z.num * y.den at h2
    change x.num * z.den ≤ z.num * x.den
    have hx := x.hden; have hy := y.hden; have hz := z.hden
    have m1 : (x.num * y.den) * z.den ≤ (y.num * x.den) * z.den :=
      Int.mul_le_mul_of_nonneg_right h1 (by omega)
    have m2 : (y.num * z.den) * x.den ≤ (z.num * y.den) * x.den :=
      Int.mul_le_mul_of_nonneg_right h2 (by omega)
    have m3 : (x.num * z.den) * y.den ≤ (z.num * x.den) * y.den := by
      have e1 : (x.num * y.den) * z.den = (x.num * z.den) * y.den := by grind
      have e2 : (y.num * x.den) * z.den = (y.num * z.den) * x.den := by grind
      have e3 : (z.num * y.den) * x.den = (z.num * x.den) * y.den := by grind
      omega
    exact Int.le_of_mul_le_mul_right m3 hy
  le_antisymm a b := by
    refine Quotient.inductionOn₂ a b (fun x y h1 h2 => Quotient.sound ?_)
    change x.num * y.den ≤ y.num * x.den at h1
    change y.num * x.den ≤ x.num * y.den at h2
    change x.num * y.den = y.num * x.den
    omega
  lt_iff_le_not_le a b := by
    refine Quotient.inductionOn₂ a b (fun x y => ?_)
    change x.num * y.den < y.num * x.den ↔
           x.num * y.den ≤ y.num * x.den ∧ ¬ y.num * x.den ≤ x.num * y.den
    omega
  add_le_add_left a b c := by
    refine Quotient.inductionOn₃ a b c (fun x y z h => ?_)
    change x.num * y.den ≤ y.num * x.den at h
    change (z.num * x.den + x.num * z.den) * (z.den * y.den) ≤
           (z.num * y.den + y.num * z.den) * (z.den * x.den)
    have hz := z.hden
    have hzz : 0 ≤ z.den * z.den := Int.mul_nonneg (by omega) (by omega)
    have hm := Int.mul_le_mul_of_nonneg_right h hzz
    have eL : (z.num * x.den + x.num * z.den) * (z.den * y.den) =
              z.num * z.den * x.den * y.den + (x.num * y.den) * (z.den * z.den) := by grind
    have eR : (z.num * y.den + y.num * z.den) * (z.den * x.den) =
              z.num * z.den * x.den * y.den + (y.num * x.den) * (z.den * z.den) := by grind
    omega
  sq_nonneg a := by
    refine Quotient.inductionOn a (fun x => ?_)
    change 0 * (x.den * x.den) ≤ (x.num * x.num) * 1
    have h : 0 ≤ x.num * x.num := by
      rcases Int.le_total 0 x.num with h1 | h2
      · exact Int.mul_nonneg h1 h1
      · have h3 : 0 ≤ -x.num := by omega
        have h4 := Int.mul_nonneg h3 h3
        have e : (-x.num) * (-x.num) = x.num * x.num := by grind
        omega
    omega
  sq_pos_of_ne_zero a ha := by
    refine Quotient.inductionOn a (fun x => ?_) ha
    intro hne
    change 0 * (x.den * x.den) < (x.num * x.num) * 1
    have hxne : x.num ≠ 0 := by
      intro h0
      apply hne
      apply Quotient.sound
      change x.num * 1 = 0 * x.den
      omega
    have hpos : 0 < x.num * x.num := by
      rcases Int.lt_trichotomy x.num 0 with hlt | heq | hgt
      · have h1 : 0 < -x.num := by omega
        have h2 := Int.mul_pos h1 h1
        have e : (-x.num) * (-x.num) = x.num * x.num := by grind
        omega
      · exact False.elim (hxne heq)
      · exact Int.mul_pos hgt hgt
    omega
  zero_lt_one := by
    change (0 : Int) * 1 < (1 : Int) * 1
    omega

/-- Theorem 45: Soundness bridge from computable `RatQ.beq` to exact equality in `Q`. -/
theorem eq_of_beq {a b : RatQ} (h : a.beq b = true) : mk a = mk b := by
  apply Quotient.sound
  simp only [RatQ.beq, beq_iff_eq] at h
  exact h

/-- Theorem 46: Soundness bridge from computable `RatQ.blt` to strict `<` in `Q`. -/
theorem lt_of_blt {a b : RatQ} (h : a.blt b = true) : mk a < mk b := by
  simp only [RatQ.blt, decide_eq_true_eq] at h
  exact h

end Q

-- ============================================================================
-- Section 9: Negative-Control Refutation Theorems (6 Buggy Variants Refuted)
-- ============================================================================

section NegativeControls

/-- Helper rational constants for concrete counterexamples. -/
def q0 : Q := 0
def q1 : Q := 1
def q3_5 : Q := Q.mk ⟨3, 5, by omega⟩
def q4_5 : Q := Q.mk ⟨4, 5, by omega⟩
def qm3_5 : Q := Q.mk ⟨-3, 5, by omega⟩

/-- Negative Control 1: Unnormalized Givens rotation (forgetting `1 / sqrt(1 + t²)`,
    e.g., `(c, s) = (1, 1)` so `c² + s² = 2 ≠ 1`) FAILS Frobenius norm preservation! -/
theorem neg_ctrl_1_unnormalized_breaks_frobSq :
    ¬ (∀ (A : Mat Q 2 2),
        frobSq (rotateCols A ⟨0, by omega⟩ ⟨1, by omega⟩ q1 q1) = frobSq A) := by
  intro hall
  have h := hall (matId 2)
  have hL : frobSq (rotateCols (matId 2 : Mat Q 2 2) ⟨0, by omega⟩ ⟨1, by omega⟩ q1 q1) = Q.ofInt 4 := by
    change Q.mk _ = Q.mk ⟨4, 1, _⟩
    exact Quotient.sound rfl
  have hR : frobSq (matId 2 : Mat Q 2 2) = Q.ofInt 2 := by
    change Q.mk _ = Q.mk ⟨2, 1, _⟩
    exact Quotient.sound rfl
  rw [hL, hR] at h
  have hEq : (4 : Int) * 1 = 2 * 1 := Quotient.exact h
  omega

/-- Buggy symmetric Givens matrix `[[c, s], [s, c]]` (missing minus sign on `(q, p)`). -/
def buggySymGivens2 (c s : Q) : Mat Q 2 2 :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then c
    else if i.val = 1 ∧ j.val = 1 then c
    else s

/-- Negative Control 2: Missing minus sign in Givens matrix (`[[c, s], [s, c]]` instead of
    `[[c, s], [-s, c]]`) BREAKS orthogonality `G^T G = I` even when `c² + s² = 1`! -/
theorem neg_ctrl_2_wrong_sign_givens_not_orthogonal :
    ¬ (matMul (matTranspose (buggySymGivens2 q4_5 q3_5)) (buggySymGivens2 q4_5 q3_5) = matId 2) := by
  intro horth
  have h01 := congrFun (congrFun horth ⟨0, by omega⟩) ⟨1, by omega⟩
  have hL : matMul (matTranspose (buggySymGivens2 q4_5 q3_5)) (buggySymGivens2 q4_5 q3_5)
      ⟨0, by omega⟩ ⟨1, by omega⟩ = Q.mk ⟨24, 25, by omega⟩ := by
    change Q.mk _ = Q.mk ⟨24, 25, _⟩
    exact Quotient.sound rfl
  have hR : (matId 2 : Mat Q 2 2) ⟨0, by omega⟩ ⟨1, by omega⟩ = q0 := rfl
  rw [hL, hR] at h01
  have hEq : (24 : Int) * 1 = 0 * 25 := Quotient.exact h01
  omega

/-- Concrete `2 × 2` test matrix `A = [[4, -3], [6, 8]]` whose Gram matrix is `[[52, 36], [36, 73]]`
    and exact Jacobi rotation is `(c, s) = (4/5, 3/5)`. -/
def sampleA2 : Mat Q 2 2 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => Q.ofInt 4
    | 0, 1 => Q.ofInt (-3)
    | 1, 0 => Q.ofInt 6
    | _, _ => Q.ofInt 8

/-- Negative Control 3: Flipping the sign of `s` (`-3/5` instead of `3/5`, i.e., wrong sign on `t`
    in `jacobi_cs_raw`) FAILS to annihilate `a'_pq` on `sampleA2`! -/
theorem neg_ctrl_3_wrong_tangent_sign_fails_annihilation :
    ¬ (gramMat (rotateCols sampleA2 ⟨0, by omega⟩ ⟨1, by omega⟩ q4_5 qm3_5)
        ⟨0, by omega⟩ ⟨1, by omega⟩ = 0) := by
  intro hzero
  have hval : gramMat (rotateCols sampleA2 ⟨0, by omega⟩ ⟨1, by omega⟩ q4_5 qm3_5)
      ⟨0, by omega⟩ ⟨1, by omega⟩ = Q.mk ⟨504, 25, by omega⟩ := by
    change Q.mk _ = Q.mk ⟨504, 25, _⟩
    exact Quotient.sound rfl
  rw [hval] at hzero
  have hEq : (504 : Int) * 1 = 0 * 25 := Quotient.exact hzero
  omega

/-- Negative Control 4: Rotating `B` without applying the same Givens rotation to `V`
    (leaving `V = I`) BREAKS the one-sided invariant `B = A V`! -/
theorem neg_ctrl_4_unrotated_V_breaks_factorization :
    ¬ (rotateCols sampleA2 ⟨0, by omega⟩ ⟨1, by omega⟩ q4_5 q3_5 =
       matMul sampleA2 (matId 2)) := by
  intro heq
  have h00 := congrFun (congrFun heq ⟨0, by omega⟩) ⟨0, by omega⟩
  have hL : rotateCols sampleA2 ⟨0, by omega⟩ ⟨1, by omega⟩ q4_5 q3_5
      ⟨0, by omega⟩ ⟨0, by omega⟩ = Q.ofInt 5 := by
    change Q.mk _ = Q.mk ⟨5, 1, _⟩
    exact Quotient.sound rfl
  have hR : matMul sampleA2 (matId 2) ⟨0, by omega⟩ ⟨0, by omega⟩ = Q.ofInt 4 := by
    rw [matMul_id_right]; rfl
  rw [hL, hR] at h00
  have hEq : (5 : Int) * 1 = 4 * 1 := Quotient.exact h00
  omega

/-- Negative Control 5: Permuting `U` and `σ` to sort singular values descending without
    permuting `V` BREAKS `U * diag(σ) * V^T = A`! -/
theorem neg_ctrl_5_unpermuted_V_breaks_reconstruction :
    let swap : Fin 2 → Fin 2 := fun j => if j.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let U : Mat Q 2 2 := matId 2
    let sigma : Fin 2 → Q := fun j => if j.val = 0 then Q.ofInt 5 else Q.ofInt 10
    let V : Mat Q 2 2 := givensMat ⟨0, by omega⟩ ⟨1, by omega⟩ q4_5 q3_5
    ¬ (svdReconstruct (reorderCols U swap) (fun j => sigma (swap j)) V = sampleA2) := by
  intro swap U sigma V heq
  have h00 := congrFun (congrFun heq ⟨0, by omega⟩) ⟨0, by omega⟩
  have hL : svdReconstruct (reorderCols U swap) (fun j => sigma (swap j)) V
      ⟨0, by omega⟩ ⟨0, by omega⟩ = Q.ofInt 3 := by
    change Q.mk _ = Q.mk ⟨3, 1, _⟩
    exact Quotient.sound rfl
  have hR : sampleA2 ⟨0, by omega⟩ ⟨0, by omega⟩ = Q.ofInt 4 := rfl
  rw [hL, hR] at h00
  have hEq : (3 : Int) * 1 = 4 * 1 := Quotient.exact h00
  omega

/-- Negative Control 6: Skipping rotation (identity `(c, s) = (1, 0)`) on a matrix with
    nonzero off-diagonal Gram entry `a_pq = 36 ≠ 0` FAILS strict off-diagonal energy reduction! -/
theorem neg_ctrl_6_identity_rotation_fails_strict_descent :
    ¬ (offDiagEnergy (gramMat (rotateCols sampleA2 ⟨0, by omega⟩ ⟨1, by omega⟩ q1 q0)) <
       offDiagEnergy (gramMat sampleA2)) := by
  intro hlt
  have hsame : rotateCols sampleA2 ⟨0, by omega⟩ ⟨1, by omega⟩ q1 q0 = sampleA2 := by
    funext i j
    simp only [rotateCols]
    by_cases h0 : j = ⟨0, by omega⟩
    · subst h0
      simp only [↓reduceIte, q1, q0]
      rw [CommRing.one_mul, zero_mul, sub_zero]
    · by_cases h1 : j = ⟨1, by omega⟩
      · subst h1
        simp only [h0, ↓reduceIte, q1, q0]
        rw [CommRing.one_mul, zero_mul, CommRing.zero_add]
      · simp only [h0, h1, ↓reduceIte]
  rw [hsame, OrderedCommRing.lt_iff_le_not_le] at hlt
  exact hlt.2 (OrderedCommRing.le_refl _)

end NegativeControls

-- ============================================================================
-- Section 10: Concrete Executable `rfl` / `decide` Witnesses (7 Witnesses)
-- ============================================================================

section ExecutableWitnesses

/-- Computable `RatQ` Givens unit-circle check `c² + s² == 1`. -/
def execGivensUnit (c s : RatQ) : Bool :=
  (RatQ.add (RatQ.mul c c) (RatQ.mul s s)).beq (RatQ.ofInt 1)

/-- Computable `RatQ` 2x2 rotated Gram entries `(app', aqq', apq')`. -/
def execRotGram2x2 (app aqq apq c s : RatQ) : RatQ × RatQ × RatQ :=
  let c2 := RatQ.mul c c
  let s2 := RatQ.mul s s
  let cs := RatQ.mul c s
  let twoCs := RatQ.add cs cs
  let app' := RatQ.add (RatQ.sub (RatQ.mul c2 app) (RatQ.mul twoCs apq)) (RatQ.mul s2 aqq)
  let aqq' := RatQ.add (RatQ.add (RatQ.mul s2 app) (RatQ.mul twoCs apq)) (RatQ.mul c2 aqq)
  let apq' := RatQ.add (RatQ.mul cs (RatQ.sub app aqq)) (RatQ.mul (RatQ.sub c2 s2) apq)
  (app', aqq', apq')

/-- Computable `RatQ` 2x2 matrix Frobenius norm squared. -/
def execFrobSq2x2 (a00 a01 a10 a11 : RatQ) : RatQ :=
  RatQ.add (RatQ.add (RatQ.mul a00 a00) (RatQ.mul a01 a01))
           (RatQ.add (RatQ.mul a10 a10) (RatQ.mul a11 a11))

/-- Computable `RatQ` column rotation of a `2 × 2` matrix. -/
def execRot2x2 (a00 a01 a10 a11 c s : RatQ) : RatQ × RatQ × RatQ × RatQ :=
  (RatQ.sub (RatQ.mul c a00) (RatQ.mul s a01),
   RatQ.add (RatQ.mul s a00) (RatQ.mul c a01),
   RatQ.sub (RatQ.mul c a10) (RatQ.mul s a11),
   RatQ.add (RatQ.mul s a10) (RatQ.mul c a11))

/-- Computable `RatQ` off-diagonal energy `2 * apq²` for a `2 × 2` symmetric Gram matrix. -/
def execOff2x2 (apq : RatQ) : RatQ :=
  let sq := RatQ.mul apq apq
  RatQ.add sq sq

/-- Computable `RatQ` 3x3 cross-column off-diagonal preservation check for `A3 = [[4,-3,1],[6,8,2],[0,0,7]]`. -/
def execCrossColPreserved3x3 : Bool :=
  let c : RatQ := ⟨4, 5, by omega⟩
  let s : RatQ := ⟨3, 5, by omega⟩
  let g02 := RatQ.ofInt 16
  let g12 := RatQ.ofInt 13
  let g02' := RatQ.sub (RatQ.mul c g02) (RatQ.mul s g12)
  let g12' := RatQ.add (RatQ.mul s g02) (RatQ.mul c g12)
  let lhs := RatQ.add (RatQ.mul g02' g02') (RatQ.mul g12' g12')
  let rhs := RatQ.add (RatQ.mul g02 g02) (RatQ.mul g12 g12)
  g02'.beq (RatQ.ofInt 5) && g12'.beq (RatQ.ofInt 20) && lhs.beq rhs

/-- Witness 1 (`rfl`): Pythagorean Givens `(4/5, 3/5)` satisfies `c² + s² = 1`. -/
theorem witness_1_givens_unit :
    execGivensUnit ⟨4, 5, by omega⟩ ⟨3, 5, by omega⟩ = true := rfl

/-- Witness 2 (`rfl`): Rotating `A = [[4, -3], [6, 8]]` by `(4/5, 3/5)` yields exact
    orthogonal columns `B = [[5, 0], [0, 10]]` with identical Frobenius norm squared `125`. -/
theorem witness_2_frobSq_and_diagonalization :
    let (b00, b01, b10, b11) :=
      execRot2x2 (RatQ.ofInt 4) (RatQ.ofInt (-3)) (RatQ.ofInt 6) (RatQ.ofInt 8)
        ⟨4, 5, by omega⟩ ⟨3, 5, by omega⟩
    (b00.beq (RatQ.ofInt 5) && b01.beq (RatQ.ofInt 0) &&
     b10.beq (RatQ.ofInt 0) && b11.beq (RatQ.ofInt 10) &&
     (execFrobSq2x2 b00 b01 b10 b11).beq (RatQ.ofInt 125)) = true := rfl

/-- Witness 3 (`rfl`): Exact Gram annihilation of `[[52, 36], [36, 73]]` by `(4/5, 3/5)`
    produces diagonal Gram matrix `[[25, 0], [0, 100]]` (eigenvalues `25` and `100`). -/
theorem witness_3_gram_annihilation_and_eigenvalues :
    let (app', aqq', apq') :=
      execRotGram2x2 (RatQ.ofInt 52) (RatQ.ofInt 73) (RatQ.ofInt 36)
        ⟨4, 5, by omega⟩ ⟨3, 5, by omega⟩
    (app'.beq (RatQ.ofInt 25) && aqq'.beq (RatQ.ofInt 100) && apq'.beq (RatQ.ofInt 0)) = true := rfl

/-- Witness 4 (`rfl`): Exact off-diagonal energy drops strictly from `2 * 36² = 2592` to `0`. -/
theorem witness_4_offdiag_energy_strict_drop :
    let (_, _, apq') :=
      execRotGram2x2 (RatQ.ofInt 52) (RatQ.ofInt 73) (RatQ.ofInt 36)
        ⟨4, 5, by omega⟩ ⟨3, 5, by omega⟩
    ((execOff2x2 (RatQ.ofInt 36)).beq (RatQ.ofInt 2592) &&
     (execOff2x2 apq').beq (RatQ.ofInt 0) &&
     (execOff2x2 apq').blt (execOff2x2 (RatQ.ofInt 36))) = true := rfl

/-- Witness 5 (`rfl`): Fast diagonal updates `app - t * apq` and `aqq + t * apq` (`t = 3/4`)
    match `25` and `100` identically. -/
theorem witness_5_fast_diag_update_parity :
    let t : RatQ := ⟨3, 4, by omega⟩
    let app' := RatQ.sub (RatQ.ofInt 52) (RatQ.mul t (RatQ.ofInt 36))
    let aqq' := RatQ.add (RatQ.ofInt 73) (RatQ.mul t (RatQ.ofInt 36))
    (app'.beq (RatQ.ofInt 25) && aqq'.beq (RatQ.ofInt 100)) = true := rfl

/-- Witness 6 (`rfl`): 3x3 cross-column off-diagonal norm squared `(G_{0,2})² + (G_{1,2})² = 425`
    is exactly preserved by rotating columns `(0, 1)` of `A3 = [[4,-3,1],[6,8,2],[0,0,7]]`. -/
theorem witness_6_3x3_cross_column_preserved :
    execCrossColPreserved3x3 = true := rfl

/-- Witness 7 (`decide`): Characteristic polynomial `(app' - λ)(aqq' - λ) - (apq')²` equals
    `(app - λ)(aqq - λ) - apq²` at `λ = 25` and `λ = 100` (both vanish as exact eigenvalues). -/
theorem witness_7_charpoly_roots :
    ((52 - 25) * (73 - 25) - 36 * 36 = 0) ∧
    ((52 - 100) * (73 - 100) - 36 * 36 = 0) ∧
    ((25 - 25) * (100 - 25) - 0 * 0 = 0) ∧
    ((25 - 100) * (100 - 100) - 0 * 0 = 0) := by
  decide

end ExecutableWitnesses

end ZedVerify.JacobiSvdOrthogonalReconstructionSound
