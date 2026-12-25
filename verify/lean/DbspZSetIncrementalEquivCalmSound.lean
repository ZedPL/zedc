/-
  DBSP Z-Set Incremental Operator Equivalence & CALM Monotone Barrier-Free Soundness
  Repository: ZedPL/zedc
  Module: verify/lean/DbspZSetIncrementalEquivCalmSound.lean

  Zero-trust, pure Lean 4.36 formalization (core + Init only, zero external imports):
    1. Z-Sets (`K → Int`) as a finitely supported Abelian group & commutative ring,
       with finite-support closure under +, -, *, scalar scaling, and selection.
    2. Discrete-time streams over Z-sets, delay (`z⁻¹`), differentiation (`D`),
       and integration (`I`), proving `I(D(s)) = s`, `D(I(s)) = s`, linearity,
       causality, and finite-support preservation.
    3. DBSP incrementalization (`Q^Δ = D ∘ Q ∘ I`), chain rule, linear operator
       self-incrementalization (`f^Δ = f`), and bilinear/join incremental equivalence:
         `D(a * b) = D(a) * D(b) + D(a) * z⁻¹(b) + z⁻¹(a) * D(b)`.
    4. CALM monotone-cone coordination-free soundness: order-independent confluence
       under arbitrary asynchronous delta permutations, prefix non-retraction,
       monotone stream preservation, static `pen` vs `commitment` lane soundness,
       and negative-control counterexamples for non-monotone operators (`neg`, `sub`,
       and absence checks) proving epoch barriers are required outside the monotone cone.
-/

namespace ZedVerify.DbspZSetIncrementalEquivCalmSound

/-! ## Section 1: Z-Sets as a Finitely Supported Abelian Group & Commutative Ring -/

/-- A Z-set over key type `K` maps each key to an integer multiplicity. -/
abbrev ZSet (K : Type) : Type := K → Int

/-- Zero Z-set (empty multiset). -/
def zZero {K : Type} : ZSet K := fun _ => 0

/-- Pointwise addition of Z-sets (multiset union with cancellation). -/
def zAdd {K : Type} (a b : ZSet K) : ZSet K := fun k => a k + b k

/-- Pointwise negation of a Z-set (insertion/deletion inversion). -/
def zNeg {K : Type} (a : ZSet K) : ZSet K := fun k => -a k

/-- Pointwise subtraction of Z-sets. -/
def zSub {K : Type} (a b : ZSet K) : ZSet K := fun k => a k - b k

/-- Pointwise multiplication of Z-sets (indexed equi-join / weight product). -/
def zMul {K : Type} (a b : ZSet K) : ZSet K := fun k => a k * b k

/-- Scalar multiplication of a Z-set by an integer factor. -/
def zScale {K : Type} (c : Int) (a : ZSet K) : ZSet K := fun k => c * a k

/-- Selection (filter) operator on a Z-set by a decidable predicate. -/
def zFilter {K : Type} (p : K → Bool) (a : ZSet K) : ZSet K :=
  fun k => if p k then a k else 0

/-- Cartesian product (join) of two Z-sets over key types `K` and `L`. -/
def zCartJoin {K L : Type} (a : ZSet K) (b : ZSet L) : ZSet (K × L) :=
  fun kl => a kl.1 * b kl.2

/-- Finite support predicate: only finitely many keys carry non-zero multiplicity. -/
def FinSupp {K : Type} (a : ZSet K) : Prop :=
  ∃ s : List K, ∀ k, a k ≠ 0 → k ∈ s

/-- Positive cone predicate: all multiplicities are non-negative (a true multiset / bag). -/
def NonNeg {K : Type} (a : ZSet K) : Prop :=
  ∀ k, 0 ≤ a k

/-- Pointwise order on Z-sets. -/
def ZLe {K : Type} (a b : ZSet K) : Prop :=
  ∀ k, a k ≤ b k

theorem zAdd_comm {K : Type} (a b : ZSet K) : zAdd a b = zAdd b a := by
  funext k; exact Int.add_comm (a k) (b k)

theorem zAdd_assoc {K : Type} (a b c : ZSet K) :
    zAdd (zAdd a b) c = zAdd a (zAdd b c) := by
  funext k; exact Int.add_assoc (a k) (b k) (c k)

theorem zAdd_zero_left {K : Type} (a : ZSet K) : zAdd zZero a = a := by
  funext k; exact Int.zero_add (a k)

theorem zAdd_zero_right {K : Type} (a : ZSet K) : zAdd a zZero = a := by
  funext k; exact Int.add_zero (a k)

theorem zAdd_neg_cancel_left {K : Type} (a : ZSet K) : zAdd (zNeg a) a = zZero := by
  funext k; exact Int.add_left_neg (a k)

theorem zAdd_neg_cancel_right {K : Type} (a : ZSet K) : zAdd a (zNeg a) = zZero := by
  funext k; exact Int.add_right_neg (a k)

theorem zSub_eq_add_neg {K : Type} (a b : ZSet K) : zSub a b = zAdd a (zNeg b) := by
  funext k; show a k - b k = a k + -b k; omega

theorem zSub_self {K : Type} (a : ZSet K) : zSub a a = zZero := by
  funext k; exact Int.sub_self (a k)

theorem zAdd_sub_cancel {K : Type} (a b : ZSet K) : zSub (zAdd a b) b = a := by
  funext k; show (a k + b k) - b k = a k; omega

theorem zSub_add_cancel {K : Type} (a b : ZSet K) : zAdd (zSub a b) b = a := by
  funext k; show (a k - b k) + b k = a k; omega

theorem zNeg_add {K : Type} (a b : ZSet K) : zNeg (zAdd a b) = zAdd (zNeg a) (zNeg b) := by
  funext k; show -(a k + b k) = -a k + -b k; omega

theorem zMul_comm {K : Type} (a b : ZSet K) : zMul a b = zMul b a := by
  funext k; exact Int.mul_comm (a k) (b k)

theorem zMul_assoc {K : Type} (a b c : ZSet K) :
    zMul (zMul a b) c = zMul a (zMul b c) := by
  funext k; exact Int.mul_assoc (a k) (b k) (c k)

theorem zMul_add_left {K : Type} (a b c : ZSet K) :
    zMul a (zAdd b c) = zAdd (zMul a b) (zMul a c) := by
  funext k; exact Int.mul_add (a k) (b k) (c k)

theorem zMul_add_right {K : Type} (a b c : ZSet K) :
    zMul (zAdd a b) c = zAdd (zMul a c) (zMul b c) := by
  funext k; exact Int.add_mul (a k) (b k) (c k)

theorem zMul_zero_left {K : Type} (a : ZSet K) : zMul zZero a = zZero := by
  funext k; exact Int.zero_mul (a k)

theorem zMul_zero_right {K : Type} (a : ZSet K) : zMul a zZero = zZero := by
  funext k; exact Int.mul_zero (a k)

theorem finSupp_zero {K : Type} : FinSupp (zZero : ZSet K) :=
  ⟨[], fun _ hk => False.elim (hk rfl)⟩

theorem finSupp_add {K : Type} {a b : ZSet K} (ha : FinSupp a) (hb : FinSupp b) :
    FinSupp (zAdd a b) := by
  rcases ha with ⟨sa, hsa⟩
  rcases hb with ⟨sb, hsb⟩
  refine ⟨sa ++ sb, fun k hk => ?_⟩
  by_cases hka : a k = 0
  · have hkb : b k ≠ 0 := fun h0 => hk (by show a k + b k = 0; omega)
    exact List.mem_append_right sa (hsb k hkb)
  · exact List.mem_append_left sb (hsa k hka)

theorem finSupp_neg {K : Type} {a : ZSet K} (ha : FinSupp a) : FinSupp (zNeg a) := by
  rcases ha with ⟨sa, hsa⟩
  exact ⟨sa, fun k hk => hsa k (fun h0 => hk (by show -a k = 0; omega))⟩

theorem finSupp_sub {K : Type} {a b : ZSet K} (ha : FinSupp a) (hb : FinSupp b) :
    FinSupp (zSub a b) := by
  rw [zSub_eq_add_neg]; exact finSupp_add ha (finSupp_neg hb)

theorem finSupp_mul {K : Type} {a b : ZSet K} (ha : FinSupp a) :
    FinSupp (zMul a b) := by
  rcases ha with ⟨sa, hsa⟩
  exact ⟨sa, fun k hk => hsa k (fun h0 => hk (by show a k * b k = 0; rw [h0, Int.zero_mul]))⟩

theorem finSupp_filter {K : Type} (p : K → Bool) {a : ZSet K} (ha : FinSupp a) :
    FinSupp (zFilter p a) := by
  rcases ha with ⟨sa, hsa⟩
  refine ⟨sa, fun k hk => hsa k (fun h0 => hk ?_)⟩
  simp only [zFilter, h0]; cases p k <;> rfl

theorem finSupp_scale {K : Type} (c : Int) {a : ZSet K} (ha : FinSupp a) :
    FinSupp (zScale c a) := by
  rcases ha with ⟨sa, hsa⟩
  exact ⟨sa, fun k hk => hsa k (fun h0 => hk (by show c * a k = 0; rw [h0, Int.mul_zero]))⟩

theorem zLe_refl {K : Type} (a : ZSet K) : ZLe a a :=
  fun k => Int.le_refl (a k)

theorem zLe_trans {K : Type} {a b c : ZSet K} (hab : ZLe a b) (hbc : ZLe b c) : ZLe a c :=
  fun k => Int.le_trans (hab k) (hbc k)

theorem zLe_antisymm {K : Type} {a b : ZSet K} (hab : ZLe a b) (hba : ZLe b a) : a = b := by
  funext k; exact Int.le_antisymm (hab k) (hba k)

theorem zLe_iff_nonNeg_sub {K : Type} (a b : ZSet K) :
    ZLe a b ↔ NonNeg (zSub b a) := by
  constructor
  · intro h k
    have hk : a k ≤ b k := h k
    show 0 ≤ b k - a k; omega
  · intro h k
    have hk : 0 ≤ b k - a k := h k
    show a k ≤ b k; omega

/-! ## Section 2: Streams over Z-Sets, Delay (`z⁻¹`), Differentiation (`D`), and Integration (`I`) -/

/-- Discrete-time stream of values indexed by logical epoch `t : Nat`. -/
abbrev Stream (A : Type) : Type := Nat → A

def sZero {K : Type} : Stream (ZSet K) := fun _ => zZero
def sAdd {K : Type} (a b : Stream (ZSet K)) : Stream (ZSet K) := fun t => zAdd (a t) (b t)
def sNeg {K : Type} (a : Stream (ZSet K)) : Stream (ZSet K) := fun t => zNeg (a t)
def sSub {K : Type} (a b : Stream (ZSet K)) : Stream (ZSet K) := fun t => zSub (a t) (b t)
def sMul {K : Type} (a b : Stream (ZSet K)) : Stream (ZSet K) := fun t => zMul (a t) (b t)

/-- Stream delay operator `z⁻¹`: shifts a stream forward by one epoch, emitting `0` at `t = 0`. -/
def delay {K : Type} (s : Stream (ZSet K)) : Stream (ZSet K)
  | 0 => zZero
  | t + 1 => s t

/-- Stream differentiation operator `D`: `D(s)(t) = s(t) - z⁻¹(s)(t)`. -/
def diff {K : Type} (s : Stream (ZSet K)) : Stream (ZSet K) :=
  fun t => zSub (s t) (delay s t)

/-- Stream integration operator `I`: cumulative sum `I(s)(t) = ∑_{i ≤ t} s(i)`. -/
def integ {K : Type} (s : Stream (ZSet K)) : Stream (ZSet K)
  | 0 => s 0
  | t + 1 => zAdd (integ s t) (s (t + 1))

/-- Stream finite-support invariant: every epoch snapshot has finite support. -/
def StreamFinSupp {K : Type} (s : Stream (ZSet K)) : Prop :=
  ∀ t, FinSupp (s t)

/-- Fundamental DBSP inversion theorem 1: `I(D(s)) = s`. -/
theorem integ_diff {K : Type} (s : Stream (ZSet K)) : integ (diff s) = s := by
  funext t
  induction t with
  | zero =>
    funext k; show s 0 k - 0 = s 0 k; omega
  | succ n ih =>
    funext k
    have hprev : integ (diff s) n k = s n k := congrFun ih k
    show integ (diff s) n k + (s (n + 1) k - s n k) = s (n + 1) k
    omega

/-- Fundamental DBSP inversion theorem 2: `D(I(s)) = s`. -/
theorem diff_integ {K : Type} (s : Stream (ZSet K)) : diff (integ s) = s := by
  funext t
  cases t with
  | zero =>
    funext k; show s 0 k - 0 = s 0 k; omega
  | succ n =>
    funext k; show (integ s n k + s (n + 1) k) - integ s n k = s (n + 1) k; omega

/-- Finite support preservation under delay. -/
theorem delay_finSupp {K : Type} {s : Stream (ZSet K)} (hs : StreamFinSupp s) :
    StreamFinSupp (delay s) := by
  intro t; cases t with | zero => exact finSupp_zero | succ n => exact hs n

/-- Finite support preservation under differentiation `D`. -/
theorem diff_finSupp {K : Type} {s : Stream (ZSet K)} (hs : StreamFinSupp s) :
    StreamFinSupp (diff s) :=
  fun t => finSupp_sub (hs t) (delay_finSupp hs t)

/-- Finite support preservation under integration `I`. -/
theorem integ_finSupp {K : Type} {s : Stream (ZSet K)} (hs : StreamFinSupp s) :
    StreamFinSupp (integ s) := by
  intro t
  induction t with
  | zero => exact hs 0
  | succ n ih => exact finSupp_add ih (hs (n + 1))

/-- Linearity of delay `z⁻¹` under addition. -/
theorem delay_add {K : Type} (a b : Stream (ZSet K)) :
    delay (sAdd a b) = sAdd (delay a) (delay b) := by
  funext t; cases t with | zero => exact (zAdd_zero_left zZero).symm | succ _ => rfl

/-- Linearity of differentiation `D` under addition. -/
theorem diff_add {K : Type} (a b : Stream (ZSet K)) :
    diff (sAdd a b) = sAdd (diff a) (diff b) := by
  funext t k
  cases t with
  | zero => show (a 0 k + b 0 k) - 0 = (a 0 k - 0) + (b 0 k - 0); omega
  | succ n =>
    show (a (n + 1) k + b (n + 1) k) - (a n k + b n k) =
      (a (n + 1) k - a n k) + (b (n + 1) k - b n k); omega

/-- Linearity of differentiation `D` under negation. -/
theorem diff_neg {K : Type} (a : Stream (ZSet K)) :
    diff (sNeg a) = sNeg (diff a) := by
  funext t k
  cases t with
  | zero => show -a 0 k - 0 = -(a 0 k - 0); omega
  | succ n => show -a (n + 1) k - -a n k = -(a (n + 1) k - a n k); omega

/-- Linearity of integration `I` under addition. -/
theorem integ_add {K : Type} (a b : Stream (ZSet K)) :
    integ (sAdd a b) = sAdd (integ a) (integ b) := by
  funext t
  induction t with
  | zero => rfl
  | succ n ih =>
    funext k
    have hprev : integ (sAdd a b) n k = integ a n k + integ b n k := congrFun ih k
    show integ (sAdd a b) n k + (a (n + 1) k + b (n + 1) k) =
      (integ a n k + a (n + 1) k) + (integ b n k + b (n + 1) k)
    omega

/-- Strict causality of `delay`: output at `t` depends only on inputs strictly before `t`. -/
theorem delay_strictly_causal {K : Type} (a b : Stream (ZSet K)) (t : Nat)
    (h : ∀ i, i < t → a i = b i) : delay a t = delay b t := by
  cases t with | zero => rfl | succ n => exact h n (Nat.lt_succ_self n)

/-- Causality of `diff`: output at `t` depends only on inputs up to `t`. -/
theorem diff_causal {K : Type} (a b : Stream (ZSet K)) (t : Nat)
    (h : ∀ i, i ≤ t → a i = b i) : diff a t = diff b t := by
  have ht : a t = b t := h t (Nat.le_refl t)
  have hd : delay a t = delay b t :=
    delay_strictly_causal a b t (fun i hi => h i (Nat.le_of_lt hi))
  simp only [diff, ht, hd]

/-- Causality of `integ`: output at `t` depends only on inputs up to `t`. -/
theorem integ_causal {K : Type} (a b : Stream (ZSet K)) (t : Nat)
    (h : ∀ i, i ≤ t → a i = b i) : integ a t = integ b t := by
  induction t with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    have hprev := ih (fun i hi => h i (Nat.le_succ_of_le hi))
    have hcurr := h (n + 1) (Nat.le_refl (n + 1))
    simp only [integ, hprev, hcurr]

/-! ## Section 3: Linear & Bilinear Lifting and Incremental Operator Equivalence -/

/-- Lift a unary Z-set operator pointwise to streams. -/
def lift1 {K L : Type} (f : ZSet K → ZSet L) (s : Stream (ZSet K)) : Stream (ZSet L) :=
  fun t => f (s t)

/-- Lift a binary Z-set operator pointwise to streams. -/
def lift2 {K L M : Type} (g : ZSet K → ZSet L → ZSet M)
    (a : Stream (ZSet K)) (b : Stream (ZSet L)) : Stream (ZSet M) :=
  fun t => g (a t) (b t)

/-- DBSP unary incrementalization: `Q^Δ = D ∘ Q ∘ I`. -/
def inc1 {K L : Type} (Q : Stream (ZSet K) → Stream (ZSet L)) :
    Stream (ZSet K) → Stream (ZSet L) :=
  fun ds => diff (Q (integ ds))

/-- DBSP binary incrementalization: `Q^Δ(da, db) = D(Q(I(da), I(db)))`. -/
def inc2 {K L M : Type} (Q : Stream (ZSet K) → Stream (ZSet L) → Stream (ZSet M)) :
    Stream (ZSet K) → Stream (ZSet L) → Stream (ZSet M) :=
  fun da db => diff (Q (integ da) (integ db))

/-- Incrementalization equivalence: integrating the incremental operator on `D(s)` equals `Q(s)`. -/
theorem inc1_equiv {K L : Type} (Q : Stream (ZSet K) → Stream (ZSet L))
    (s : Stream (ZSet K)) : integ (inc1 Q (diff s)) = Q s := by
  simp only [inc1, integ_diff]

/-- DBSP Chain Rule: incrementalization distributes over operator composition. -/
theorem inc1_compose {K L M : Type}
    (Q₁ : Stream (ZSet K) → Stream (ZSet L))
    (Q₂ : Stream (ZSet L) → Stream (ZSet M)) :
    inc1 (fun s => Q₂ (Q₁ s)) = fun ds => inc1 Q₂ (inc1 Q₁ ds) := by
  funext ds; simp only [inc1, integ_diff]

/-- A unary Z-set operator is linear (a group homomorphism on Z-sets). -/
structure IsLinear {K L : Type} (f : ZSet K → ZSet L) : Prop where
  map_zero : f zZero = zZero
  map_add : ∀ x y, f (zAdd x y) = zAdd (f x) (f y)
  map_sub : ∀ x y, f (zSub x y) = zSub (f x) (f y)

/-- Linear lifted operators commute with differentiation `D`. -/
theorem diff_lift1_linear {K L : Type} {f : ZSet K → ZSet L} (hf : IsLinear f)
    (s : Stream (ZSet K)) : diff (lift1 f s) = lift1 f (diff s) := by
  funext t
  cases t with
  | zero =>
    show zSub (f (s 0)) zZero = f (zSub (s 0) zZero)
    rw [← hf.map_zero, ← hf.map_sub]
  | succ n =>
    show zSub (f (s (n + 1))) (f (s n)) = f (zSub (s (n + 1)) (s n))
    exact (hf.map_sub (s (n + 1)) (s n)).symm

/-- Linear lifted operators are their own incremental versions: `(lift1 f)^Δ = lift1 f`. -/
theorem inc1_lift1_linear {K L : Type} {f : ZSet K → ZSet L} (hf : IsLinear f) :
    inc1 (lift1 f) = lift1 f := by
  funext ds; simp only [inc1]; rw [diff_lift1_linear hf, diff_integ]

/-- Selection (`zFilter`) is linear. -/
theorem isLinear_zFilter {K : Type} (p : K → Bool) : IsLinear (zFilter p) where
  map_zero := by funext k; simp only [zFilter, zZero]; cases p k <;> rfl
  map_add := fun x y => by funext k; simp only [zFilter, zAdd]; cases p k <;> simp
  map_sub := fun x y => by funext k; simp only [zFilter, zSub]; cases p k <;> simp

/-- Scalar weighting (`zScale`) is linear. -/
theorem isLinear_zScale {K : Type} (c : Int) : IsLinear (@zScale K c) where
  map_zero := by funext k; exact Int.mul_zero c
  map_add := fun x y => by funext k; exact Int.mul_add c (x k) (y k)
  map_sub := fun x y => by funext k; exact Int.mul_sub c (x k) (y k)

/-- Incremental selection equals direct delta selection: `(zFilter p)^Δ = zFilter p`. -/
theorem inc1_zFilter {K : Type} (p : K → Bool) :
    inc1 (lift1 (zFilter p)) = lift1 (zFilter p) :=
  inc1_lift1_linear (isLinear_zFilter p)

/-- A binary Z-set operator is bilinear if it is additive in both arguments and zero-preserving. -/
structure IsBilinear {K L M : Type} (g : ZSet K → ZSet L → ZSet M) : Prop where
  map_zero_left : ∀ y, g zZero y = zZero
  map_zero_right : ∀ x, g x zZero = zZero
  map_add_left : ∀ x₁ x₂ y, g (zAdd x₁ x₂) y = zAdd (g x₁ y) (g x₂ y)
  map_add_right : ∀ x y₁ y₂, g x (zAdd y₁ y₂) = zAdd (g x y₁) (g x y₂)

/-- Fundamental DBSP Bilinear Differentiation Theorem:
    `D(g(a, b)) = g(D(a), D(b)) + g(D(a), z⁻¹(b)) + g(z⁻¹(a), D(b))`. -/
theorem diff_lift2_bilinear {K L M : Type} {g : ZSet K → ZSet L → ZSet M}
    (hg : IsBilinear g) (a : Stream (ZSet K)) (b : Stream (ZSet L)) :
    diff (lift2 g a b) =
      sAdd (sAdd (lift2 g (diff a) (diff b)) (lift2 g (diff a) (delay b)))
           (lift2 g (delay a) (diff b)) := by
  funext t
  have ha : a t = zAdd (diff a t) (delay a t) := (zSub_add_cancel (a t) (delay a t)).symm
  have hb : b t = zAdd (diff b t) (delay b t) := (zSub_add_cancel (b t) (delay b t)).symm
  have hdel : delay (lift2 g a b) t = g (delay a t) (delay b t) := by
    cases t with
    | zero => exact (hg.map_zero_left zZero).symm
    | succ _ => rfl
  have hexpand :
      g (a t) (b t) =
        zAdd (zAdd (zAdd (g (diff a t) (diff b t)) (g (diff a t) (delay b t)))
                   (g (delay a t) (diff b t)))
             (g (delay a t) (delay b t)) :=
    calc g (a t) (b t)
        = g (zAdd (diff a t) (delay a t)) (zAdd (diff b t) (delay b t)) := by rw [← ha, ← hb]
      _ = zAdd (g (diff a t) (zAdd (diff b t) (delay b t)))
               (g (delay a t) (zAdd (diff b t) (delay b t))) := hg.map_add_left ..
      _ = zAdd (zAdd (g (diff a t) (diff b t)) (g (diff a t) (delay b t)))
               (zAdd (g (delay a t) (diff b t)) (g (delay a t) (delay b t))) := by
            rw [hg.map_add_right, hg.map_add_right]
      _ = zAdd (zAdd (zAdd (g (diff a t) (diff b t)) (g (diff a t) (delay b t)))
                     (g (delay a t) (diff b t)))
               (g (delay a t) (delay b t)) := by
            rw [← zAdd_assoc]
  show zSub (g (a t) (b t)) (delay (lift2 g a b) t) =
    zAdd (zAdd (g (diff a t) (diff b t)) (g (diff a t) (delay b t)))
         (g (delay a t) (diff b t))
  rw [hdel, hexpand, zAdd_sub_cancel]

/-- Pointwise Z-set multiplication (`zMul`) is bilinear. -/
theorem isBilinear_zMul {K : Type} : IsBilinear (zMul : ZSet K → ZSet K → ZSet K) where
  map_zero_left := zMul_zero_left
  map_zero_right := zMul_zero_right
  map_add_left := fun x₁ x₂ y => zMul_add_right x₁ x₂ y
  map_add_right := fun x y₁ y₂ => zMul_add_left x y₁ y₂

/-- Cartesian join (`zCartJoin`) is bilinear. -/
theorem isBilinear_zCartJoin {K L : Type} :
    IsBilinear (zCartJoin : ZSet K → ZSet L → ZSet (K × L)) where
  map_zero_left := fun y => by funext kl; exact Int.zero_mul (y kl.2)
  map_zero_right := fun x => by funext kl; exact Int.mul_zero (x kl.1)
  map_add_left := fun x₁ x₂ y => by funext kl; exact Int.add_mul (x₁ kl.1) (x₂ kl.1) (y kl.2)
  map_add_right := fun x y₁ y₂ => by funext kl; exact Int.mul_add (x kl.1) (y₁ kl.2) (y₂ kl.2)

/-- Iconic DBSP Incremental Join / Product Equivalence:
    `D(a * b) = D(a) * D(b) + D(a) * z⁻¹(b) + z⁻¹(a) * D(b)`. -/
theorem diff_sMul {K : Type} (a b : Stream (ZSet K)) :
    diff (sMul a b) =
      sAdd (sAdd (sMul (diff a) (diff b)) (sMul (diff a) (delay b)))
           (sMul (delay a) (diff b)) :=
  diff_lift2_bilinear isBilinear_zMul a b

/-- Incremental form of `sMul`: expresses `(a * b)^Δ` purely in terms of deltas `da, db`
    and delayed integrated states `z⁻¹(I(da)), z⁻¹(I(db))`. -/
theorem inc2_sMul {K : Type} (da db : Stream (ZSet K)) :
    inc2 sMul da db =
      sAdd (sAdd (sMul da db) (sMul da (delay (integ db))))
           (sMul (delay (integ da)) db) := by
  unfold inc2; rw [diff_sMul, diff_integ, diff_integ]

/-- End-to-end incremental join soundness: integrating incremental join updates
    over `D(a)` and `D(b)` reproduces the batch join `a * b` at every epoch. -/
theorem integ_inc2_sMul {K : Type} (a b : Stream (ZSet K)) :
    integ (inc2 sMul (diff a) (diff b)) = sMul a b := by
  simp only [inc2, integ_diff]

/-- Incremental Cartesian join equivalence:
    `D(a × b) = D(a) × D(b) + D(a) × z⁻¹(b) + z⁻¹(a) × D(b)`. -/
theorem diff_cartJoin {K L : Type} (a : Stream (ZSet K)) (b : Stream (ZSet L)) :
    diff (lift2 zCartJoin a b) =
      sAdd (sAdd (lift2 zCartJoin (diff a) (diff b)) (lift2 zCartJoin (diff a) (delay b)))
           (lift2 zCartJoin (delay a) (diff b)) :=
  diff_lift2_bilinear isBilinear_zCartJoin a b

/-! ## Section 4: Monotone Cones & CALM Coordination-Free Soundness -/

/-- A stream lies in the monotone cone iff every incremental delta is non-negative. -/
def MonotoneStream {K : Type} (s : Stream (ZSet K)) : Prop :=
  ∀ t, NonNeg (diff s t)

/-- A unary Z-set operator is monotone with respect to pointwise multiplicity order. -/
def IsMonotoneOp {K L : Type} (f : ZSet K → ZSet L) : Prop :=
  ∀ x y, ZLe x y → ZLe (f x) (f y)

/-- A Z-set operator is monotone on the non-negative cone (bags / positive Z-sets). -/
def IsConeMonotoneOp {K L : Type} (f : ZSet K → ZSet L) : Prop :=
  ∀ x y, NonNeg x → NonNeg y → ZLe x y → ZLe (f x) (f y)

theorem isMonotoneOp_to_cone {K L : Type} {f : ZSet K → ZSet L} (hf : IsMonotoneOp f) :
    IsConeMonotoneOp f :=
  fun x y _ _ hxy => hf x y hxy

/-- Monotone streams are non-decreasing at every time step (`s(t) ≤ s(t+1)`). -/
theorem monotoneStream_step {K : Type} {s : Stream (ZSet K)} (hs : MonotoneStream s) (t : Nat) :
    ZLe (s t) (s (t + 1)) := by
  rw [zLe_iff_nonNeg_sub]; exact hs (t + 1)

/-- Monotone streams are non-decreasing across arbitrary epochs `t₁ ≤ t₂`. -/
theorem monotoneStream_le {K : Type} {s : Stream (ZSet K)} (hs : MonotoneStream s)
    {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) : ZLe (s t₁) (s t₂) := by
  induction hle with
  | refl => exact zLe_refl (s t₁)
  | @step m _ ih => exact zLe_trans ih (monotoneStream_step hs m)

/-- Every snapshot of a monotone stream lies in the non-negative cone. -/
theorem monotoneStream_nonNeg {K : Type} {s : Stream (ZSet K)} (hs : MonotoneStream s) (t : Nat) :
    NonNeg (s t) := by
  induction t with
  | zero =>
    intro k
    have h0 : 0 ≤ s 0 k - 0 := hs 0 k
    show 0 ≤ s 0 k; omega
  | succ n ih =>
    intro k; exact Int.le_trans (ih k) (monotoneStream_step hs n k)

/-- Every delayed snapshot of a monotone stream lies in the non-negative cone. -/
theorem delay_monotoneStream_nonNeg {K : Type} {s : Stream (ZSet K)}
    (hs : MonotoneStream s) (t : Nat) : NonNeg (delay s t) := by
  cases t with | zero => intro _; exact Int.le_refl 0 | succ n => exact monotoneStream_nonNeg hs n

/-- Monotone operators preserve the monotone stream cone (every output delta is non-negative). -/
theorem calm_monotone_stream_preservation {K L : Type} {f : ZSet K → ZSet L}
    (hf : IsConeMonotoneOp f) (hf0 : NonNeg (f zZero))
    {s : Stream (ZSet K)} (hs : MonotoneStream s) :
    MonotoneStream (lift1 f s) := by
  intro t
  cases t with
  | zero =>
    intro k
    have hle : ZLe zZero (s 0) := fun j => monotoneStream_nonNeg hs 0 j
    have hmono := hf zZero (s 0) (fun _ => Int.le_refl 0) (monotoneStream_nonNeg hs 0) hle k
    have hz := hf0 k
    show 0 ≤ f (s 0) k - 0; omega
  | succ n =>
    show NonNeg (zSub (f (s (n + 1))) (f (s n)))
    rw [← zLe_iff_nonNeg_sub]
    exact hf (s n) (s (n + 1)) (monotoneStream_nonNeg hs n)
      (monotoneStream_nonNeg hs (n + 1)) (monotoneStream_step hs n)

/-- Incremental join of two monotone streams stays inside the monotone cone:
    every delta `D(a * b)(t)` is non-negative. -/
theorem calm_join_monotone_cone {K : Type} {a b : Stream (ZSet K)}
    (ha : MonotoneStream a) (hb : MonotoneStream b) :
    MonotoneStream (sMul a b) := by
  intro t
  rw [diff_sMul]
  intro k
  have h1 : 0 ≤ diff a t k * diff b t k := Int.mul_nonneg (ha t k) (hb t k)
  have h2 : 0 ≤ diff a t k * delay b t k :=
    Int.mul_nonneg (ha t k) (delay_monotoneStream_nonNeg hb t k)
  have h3 : 0 ≤ delay a t k * diff b t k :=
    Int.mul_nonneg (delay_monotoneStream_nonNeg ha t k) (hb t k)
  show 0 ≤ (diff a t k * diff b t k + diff a t k * delay b t k) + delay a t k * diff b t k
  omega

/-- Accumulate a finite list of asynchronously arriving Z-set delta batches. -/
def sumZSet {K : Type} : List (ZSet K) → ZSet K
  | [] => zZero
  | d :: ds => zAdd d (sumZSet ds)

/-- Predicate stating that every delta batch in a delivery log is non-negative (additive). -/
def AllNonNeg {K : Type} (ds : List (ZSet K)) : Prop :=
  ∀ d, d ∈ ds → NonNeg d

theorem sumZSet_append {K : Type} (xs ys : List (ZSet K)) :
    sumZSet (xs ++ ys) = zAdd (sumZSet xs) (sumZSet ys) := by
  induction xs with
  | nil => simp only [List.nil_append, sumZSet, zAdd_zero_left]
  | cons x xs ih => simp only [List.cons_append, sumZSet, ih, zAdd_assoc]

theorem sumZSet_nonNeg {K : Type} {ds : List (ZSet K)} (h : AllNonNeg ds) :
    NonNeg (sumZSet ds) := by
  induction ds with
  | nil => intro _; exact Int.le_refl 0
  | cons d ds ih =>
    have hd : NonNeg d := h d (List.mem_cons_self ..)
    have hds : NonNeg (sumZSet ds) := ih (fun x hx => h x (List.mem_cons_of_mem d hx))
    intro k; have h1 := hd k; have h2 := hds k; show 0 ≤ d k + sumZSet ds k; omega

/-- Asynchronous delivery confluence for Z-set accumulation:
    any permutation of arriving delta batches yields the exact same Z-set state. -/
theorem sumZSet_perm {K : Type} {xs ys : List (ZSet K)} (hp : List.Perm xs ys) :
    sumZSet xs = sumZSet ys := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp only [sumZSet, ih]
  | swap x y _ => simp only [sumZSet]; rw [← zAdd_assoc, zAdd_comm y x, zAdd_assoc]
  | trans _ _ ih₁ ih₂ => exact Eq.trans ih₁ ih₂

/-- CALM Coordination-Free Confluence:
    for any operator `f` and any two asynchronous arrival schedules `xs, ys`
    that are permutations of the same delta multiset, `f` converges to the exact
    same final Z-set without any synchronization barrier. -/
theorem calm_coordination_free_confluence {K L : Type} (f : ZSet K → ZSet L)
    {xs ys : List (ZSet K)} (hp : List.Perm xs ys) :
    f (sumZSet xs) = f (sumZSet ys) := by
  rw [sumZSet_perm hp]

/-- CALM Prefix Non-Retraction Safety:
    for any cone-monotone operator `f`, evaluating `f` on any prefix `xs`
    of non-negative arriving deltas never emits an element or multiplicity that
    will be retracted when the remaining deltas `ys` arrive. -/
theorem calm_prefix_no_retraction {K L : Type} {f : ZSet K → ZSet L}
    (hf : IsConeMonotoneOp f) {xs ys : List (ZSet K)}
    (hxs : AllNonNeg xs) (hys : AllNonNeg ys) :
    ZLe (f (sumZSet xs)) (f (sumZSet (xs ++ ys))) := by
  have hnnX : NonNeg (sumZSet xs) := sumZSet_nonNeg hxs
  have hnnY : NonNeg (sumZSet ys) := sumZSet_nonNeg hys
  have hnnXY : NonNeg (sumZSet (xs ++ ys)) := by
    rw [sumZSet_append]; intro k; have h1 := hnnX k; have h2 := hnnY k
    show 0 ≤ sumZSet xs k + sumZSet ys k; omega
  have hle : ZLe (sumZSet xs) (sumZSet (xs ++ ys)) := by
    rw [sumZSet_append]; intro k; have h2 := hnnY k
    show sumZSet xs k ≤ sumZSet xs k + sumZSet ys k; omega
  exact hf (sumZSet xs) (sumZSet (xs ++ ys)) hnnX hnnXY hle

/-- Stepwise delivery execution of a delta queue starting from an accumulator state. -/
def deliverSteps {K : Type} : ZSet K → List (ZSet K) → ZSet K
  | acc, [] => acc
  | acc, d :: ds => deliverSteps (zAdd acc d) ds

/-- Convergence & Termination: stepwise asynchronous delivery of any finite delta list
    terminates in `ds.length` steps at `acc + sumZSet ds`. -/
theorem calm_delivery_convergence {K : Type} (acc : ZSet K) (ds : List (ZSet K)) :
    deliverSteps acc ds = zAdd acc (sumZSet ds) := by
  induction ds generalizing acc with
  | nil => simp only [deliverSteps, sumZSet, zAdd_zero_right]
  | cons d ds ih => simp only [deliverSteps, sumZSet]; rw [ih (zAdd acc d), zAdd_assoc]

/-- Delivery starting from `zZero` converges to `sumZSet ds` independent of arrival order. -/
theorem calm_delivery_order_independent {K : Type} {xs ys : List (ZSet K)}
    (hp : List.Perm xs ys) :
    deliverSteps zZero xs = deliverSteps zZero ys := by
  rw [calm_delivery_convergence, calm_delivery_convergence, zAdd_zero_left, zAdd_zero_left]
  exact sumZSet_perm hp

/-! ## Section 5: Static CALM Lane Classifier (`pen` vs `commitment`) & Negative Controls -/

/-- Execution lane in Zed's CALM runtime (`pen` = barrier-free, `commitment` = epoch barrier). -/
inductive Lane where
  | pen
  | commitment
  deriving DecidableEq, Repr

/-- Absence-sensitive operator: emits multiplicity 1 when a key has multiplicity 0, else 0. -/
def zAbsence {K : Type} (a : ZSet K) : ZSet K :=
  fun k => if a k == 0 then 1 else 0

/-- Self-join (squaring) operator on a Z-set: `k ↦ (a k) * (a k)`. -/
def zSelfJoin {K : Type} (a : ZSet K) : ZSet K :=
  zMul a a

/-- Core DBSP / CALM operator language over Z-sets. -/
inductive QueryOp (K : Type) where
  | id : QueryOp K
  | filter (p : K → Bool) : QueryOp K
  | scale (c : Int) : QueryOp K
  | selfJoin : QueryOp K
  | negate : QueryOp K
  | absence : QueryOp K
  | comp (op₂ op₁ : QueryOp K) : QueryOp K

/-- Denotational semantics of `QueryOp` on Z-sets. -/
def evalOp {K : Type} : QueryOp K → ZSet K → ZSet K
  | .id, a => a
  | .filter p, a => zFilter p a
  | .scale c, a => zScale c a
  | .selfJoin, a => zSelfJoin a
  | .negate, a => zNeg a
  | .absence, a => zAbsence a
  | .comp op₂ op₁, a => evalOp op₂ (evalOp op₁ a)

/-- Static CALM lane classifier: assigns `pen` only to operators provably
    cone-monotone and non-negative-preserving. -/
def laneOf {K : Type} : QueryOp K → Lane
  | .id => .pen
  | .filter _ => .pen
  | .scale c => if 0 ≤ c then .pen else .commitment
  | .selfJoin => .pen
  | .negate => .commitment
  | .absence => .commitment
  | .comp op₂ op₁ =>
    match laneOf op₂, laneOf op₁ with
    | .pen, .pen => .pen
    | _, _ => .commitment

theorem zFilter_monotone {K : Type} (p : K → Bool) : IsMonotoneOp (zFilter p) := by
  intro x y hxy k; simp only [zFilter]; cases p k
  · exact Int.le_refl 0
  · exact hxy k

theorem zScale_nonneg_monotone {K : Type} {c : Int} (hc : 0 ≤ c) :
    IsMonotoneOp (@zScale K c) :=
  fun _ _ hxy k => Int.mul_le_mul_of_nonneg_left (hxy k) hc

theorem zSelfJoin_cone_monotone {K : Type} : IsConeMonotoneOp (zSelfJoin : ZSet K → ZSet K) := by
  intro x y hx hy hxy k
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (hxy k) (hx k))
                     (Int.mul_le_mul_of_nonneg_right (hxy k) (hy k))

/-- Every operator classified in the `pen` lane preserves the non-negative cone. -/
theorem pen_preserves_nonNeg {K : Type} (op : QueryOp K) (hl : laneOf op = .pen) :
    ∀ a, NonNeg a → NonNeg (evalOp op a) := by
  induction op with
  | id => intro a ha; exact ha
  | filter p =>
    intro a ha k; simp only [evalOp, zFilter]; cases p k
    · exact Int.le_refl 0
    · exact ha k
  | scale c =>
    intro a ha k; simp only [laneOf] at hl
    have hc : 0 ≤ c := by
      by_cases h : 0 ≤ c
      · exact h
      · simp [h] at hl
    exact Int.mul_nonneg hc (ha k)
  | selfJoin => intro a ha k; exact Int.mul_nonneg (ha k) (ha k)
  | negate => simp [laneOf] at hl
  | absence => simp [laneOf] at hl
  | comp op₂ op₁ ih₂ ih₁ =>
    simp only [laneOf] at hl
    cases h₂ : laneOf op₂ <;> cases h₁ : laneOf op₁ <;> simp [h₂, h₁] at hl
    intro a ha; exact ih₂ h₂ (evalOp op₁ a) (ih₁ h₁ a ha)

/-- Main Static CALM Barrier-Free Soundness Theorem:
    Every operator statically classified as `Lane.pen` is cone-monotone, hence
    satisfies both prefix non-retraction and coordination-free confluence without
    any epoch barrier. -/
theorem calm_pen_lane_sound {K : Type} (op : QueryOp K) (hl : laneOf op = .pen) :
    IsConeMonotoneOp (evalOp op) := by
  induction op with
  | id => intro x y _ _ hxy; exact hxy
  | filter p => exact isMonotoneOp_to_cone (zFilter_monotone p)
  | scale c =>
    simp only [laneOf] at hl
    have hc : 0 ≤ c := by
      by_cases h : 0 ≤ c
      · exact h
      · simp [h] at hl
    exact isMonotoneOp_to_cone (zScale_nonneg_monotone hc)
  | selfJoin => exact zSelfJoin_cone_monotone
  | negate => simp [laneOf] at hl
  | absence => simp [laneOf] at hl
  | comp op₂ op₁ ih₂ ih₁ =>
    simp only [laneOf] at hl
    cases h₂ : laneOf op₂ <;> cases h₁ : laneOf op₁ <;> simp [h₂, h₁] at hl
    intro x y hx hy hxy
    exact ih₂ h₂ (evalOp op₁ x) (evalOp op₁ y)
      (pen_preserves_nonNeg op₁ h₁ x hx)
      (pen_preserves_nonNeg op₁ h₁ y hy)
      (ih₁ h₁ x y hx hy hxy)

/-- Corollary: any `pen`-lane operator is prefix retraction-free under arbitrary
    asynchronous non-negative delta arrivals. -/
theorem calm_pen_prefix_safe {K : Type} (op : QueryOp K) (hl : laneOf op = .pen)
    {xs ys : List (ZSet K)} (hxs : AllNonNeg xs) (hys : AllNonNeg ys) :
    ZLe (evalOp op (sumZSet xs)) (evalOp op (sumZSet (xs ++ ys))) :=
  calm_prefix_no_retraction (calm_pen_lane_sound op hl) hxs hys

/-! ### Negative Controls: Non-Monotone Operators Require Epoch Barriers -/

/-- Singleton Z-set placing multiplicity 1 on key `0 : Nat`. -/
def unitKey0 : ZSet Nat := fun k => if k == 0 then 1 else 0

theorem unitKey0_nonNeg : NonNeg unitKey0 := by
  intro k
  cases k with
  | zero => show (0 : Int) ≤ 1; omega
  | succ _ => show (0 : Int) ≤ 0; omega

/-- Negative Control 1: Negation (`zNeg`) is NOT cone-monotone; omitting a barrier
    causes premature emission that must be retracted upon later arrivals. -/
theorem not_coneMonotone_zNeg : ¬ IsConeMonotoneOp (zNeg : ZSet Nat → ZSet Nat) := by
  intro hmono
  have hnn0 : NonNeg (zZero : ZSet Nat) := fun _ => Int.le_refl 0
  have hbad : (0 : Int) ≤ -1 := hmono zZero unitKey0 hnn0 unitKey0_nonNeg unitKey0_nonNeg 0
  omega

/-- Negative Control 2: Absence check (`zAbsence`) is NOT cone-monotone; prefix
    arrival `[]` emits `1` for key `0`, which is retracted to `0` once `[unitKey0]` arrives. -/
theorem absence_premature_retraction_counterexample :
    ¬ ZLe (zAbsence (sumZSet ([] : List (ZSet Nat))))
          (zAbsence (sumZSet (([] : List (ZSet Nat)) ++ [unitKey0]))) := by
  intro hle
  have h0 : (1 : Int) ≤ 0 := hle 0
  omega

/-- Negative Control 3: `zAbsence` is not cone-monotone. -/
theorem not_coneMonotone_zAbsence : ¬ IsConeMonotoneOp (zAbsence : ZSet Nat → ZSet Nat) := by
  intro hmono
  have hxs : AllNonNeg ([] : List (ZSet Nat)) := fun _ hd => nomatch hd
  have hys : AllNonNeg ([unitKey0] : List (ZSet Nat)) := by
    intro d hd; simp only [List.mem_singleton] at hd; rw [hd]; exact unitKey0_nonNeg
  exact absence_premature_retraction_counterexample (calm_prefix_no_retraction hmono hxs hys)

/-- Negative Control 4: Fixed-left set difference `a ↦ zSub unitKey0 a` is NOT
    cone-monotone and suffers premature retraction without an epoch barrier. -/
theorem zSub_premature_retraction_counterexample :
    ¬ IsConeMonotoneOp (fun a : ZSet Nat => zSub unitKey0 a) := by
  intro hmono
  have hnn0 : NonNeg (zZero : ZSet Nat) := fun _ => Int.le_refl 0
  have hbad : (1 : Int) ≤ 0 := hmono zZero unitKey0 hnn0 unitKey0_nonNeg unitKey0_nonNeg 0
  omega

end ZedVerify.DbspZSetIncrementalEquivCalmSound
