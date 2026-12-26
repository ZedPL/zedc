/-
  Wave 91 — Formal Zero-Trust Lean 4 Mechanized Proof (`w91_lean_18_dbsp_zset_inc`)
  Repository: ZedPL/zedc
  Module: verify/lean/w91/DbspZSetIncrementalDiffCorrectSound.lean

  Exactness of DBSP Z-Set Incremental Differentiation / Integration (`I(D(s)) = s`)
  for Linear and Bilinear `@memoized` Queries:

    1. Z-Set Abelian Group & Linear / Bilinear Query Algebra:
         - `ZSet K := K → Int` with complete Abelian group laws (`zero`, `add`,
           `neg`, `sub`, `smul`, `singleton`).
         - Bundled `ZLinear A B` (zero- and additivity-preserving queries) with
           concrete instances: selection (`filterLinear`), weight scaling
           (`scaleLinear`), sum (`addLinear`), and composition (`compLinear`).
         - Bundled `ZBil A B C` (bi-additive, bi-zero-preserving queries) with
           concrete instances: equi-join / pointwise product (`hadamardBil`) and
           Cartesian cross-join (`cartProdBil`).
    2. Stream Algebra, Delay `z⁻¹`, Differentiation `D`, and Integration `I`:
         - `ZStream K := Nat → ZSet K` with Abelian group laws.
         - `zDelay`, `diffD = id - z⁻¹`, recursive `integI`, and iterated `n`-fold
           operators `diffDN`, `integIN`.
         - Exact feedback recurrence `I(s) = s + z⁻¹(I(s))` and uniqueness of `I`.
         - Fundamental inverse theorems `I(D(s)) = s` and `D(I(s)) = s`,
           bijectivity, linearity, commutation with `zDelay`, and `Iⁿ(Dⁿ(s)) = s`.
    3. DBSP Incrementalization (`Q^Δ = D ∘ Q ∘ I`) for Linear & Bilinear Queries:
         - Master unary/binary incrementalization soundness:
           `I(inc1 Q (D s)) = Q s` and `I(inc2 Q (D sa) (D sb)) = Q sa sb`.
         - DBSP chain rule `inc1 (Q₂ ∘ Q₁) = inc1 Q₂ ∘ inc1 Q₁`.
         - Linear exactness: for every `L : ZLinear A B`, `inc1 (lift1 L) = lift1 L`.
         - Bilinear exactness: for every `B : ZBil A B C`, proves exact equality of
           `inc2 (lift2 B)` with both the symmetric 3-term formula
           `(z⁻¹(I da) ⋈ db) + (da ⋈ z⁻¹(I db)) + (da ⋈ db)` and both asymmetric
           2-term AltNeu forms `(I da ⋈ db) + (da ⋈ z⁻¹(I db))` and
           `(z⁻¹(I da) ⋈ db) + (da ⋈ I db)`.
    4. `@memoized` Stateful Incremental Execution Machine & Preservation:
         - O(1)-state tick-by-tick state machines `MemoLinearState` and
           `MemoBilinearState` modeling Zed's `@memoized` incremental query state.
         - Step-invariant preservation theorems and multi-tick trace exactness
           proving `accOut = Q(s)(t)` at every tick `t`.
         - Dirty-cone cutoff soundness (zero-delta stability) and retraction
           cancellation exactness (`+w` then `-w` restores prior state).
    5. Concrete Executable Witnesses (verified by `decide` / `rfl`):
         - Multi-tick insertion, update, and retraction streams over finite keys.
         - Linear filter+scale `@memoized` trace parity and bilinear equi-join
           `@memoized` trace parity with full recomputation.
    6. Six Negative Counterexample Theorems:
         - Dropping the `Δa · Δb` cross-term breaks bilinear exactness.
         - Double-counting `Δa · Δb` (`I(da) ⋈ db + da ⋈ I(db)`) breaks exactness.
         - Non-zero initial `@memoized` delay cache breaks `I(D(s)) = s`.
         - Dropping the `t = 0` impulse (`D₀ s 0 = 0`) breaks `I(D(s)) = s`.
         - Non-linear quadratic query violates stateless `inc1 Q = Q`.
         - Linear but non-time-invariant query violates `inc1 Q = Q`.

  Zero external imports (pure core Lean 4 only), zero `sorry`, zero `admit`,
  zero `axiom`, zero `unsafe`, zero `partial`, zero `native_decide`.
-/

namespace ZedVerify.W91.DbspZSetIncrementalDiffCorrectSound

/-! ## Part 1: Z-Set Abelian Group, Linear Operators, and Bilinear Operators -/

/-- A Z-set maps each tuple/key in `K` to an integer multiplicity (weight).
    Positive weights represent insertions/multiplicities, negative weights
    represent retractions/deletions, and `0` represents absence. -/
abbrev ZSet (K : Type) : Type := K → Int

namespace ZSet

def zero {K : Type} : ZSet K := fun _ => 0

def add {K : Type} (a b : ZSet K) : ZSet K := fun k => a k + b k

def neg {K : Type} (a : ZSet K) : ZSet K := fun k => -a k

def sub {K : Type} (a b : ZSet K) : ZSet K := fun k => a k - b k

def smul {K : Type} (c : Int) (a : ZSet K) : ZSet K := fun k => c * a k

def singleton {K : Type} [DecidableEq K] (k0 : K) (w : Int) : ZSet K :=
  fun k => if k = k0 then w else 0

def mul {K : Type} (a b : ZSet K) : ZSet K := fun k => a k * b k

def filter {K : Type} (p : K → Bool) (a : ZSet K) : ZSet K :=
  fun k => if p k then a k else 0

def cartProd {A B : Type} (a : ZSet A) (b : ZSet B) : ZSet (A × B) :=
  fun pair => a pair.1 * b pair.2

@[simp] theorem zero_apply {K : Type} (k : K) : zero k = 0 := rfl
@[simp] theorem add_apply {K : Type} (a b : ZSet K) (k : K) : add a b k = a k + b k := rfl
@[simp] theorem neg_apply {K : Type} (a : ZSet K) (k : K) : neg a k = -a k := rfl
@[simp] theorem sub_apply {K : Type} (a b : ZSet K) (k : K) : sub a b k = a k - b k := rfl
@[simp] theorem smul_apply {K : Type} (c : Int) (a : ZSet K) (k : K) : smul c a k = c * a k := rfl
@[simp] theorem mul_apply {K : Type} (a b : ZSet K) (k : K) : mul a b k = a k * b k := rfl
@[simp] theorem filter_apply {K : Type} (p : K → Bool) (a : ZSet K) (k : K) :
    filter p a k = if p k then a k else 0 := rfl
@[simp] theorem cartProd_apply {A B : Type} (a : ZSet A) (b : ZSet B) (pair : A × B) :
    cartProd a b pair = a pair.1 * b pair.2 := rfl

theorem ext {K : Type} {a b : ZSet K} (h : ∀ k, a k = b k) : a = b :=
  funext h

theorem add_assoc {K : Type} (a b c : ZSet K) : add (add a b) c = add a (add b c) := by
  funext k; simp [add]; omega

theorem add_comm {K : Type} (a b : ZSet K) : add a b = add b a := by
  funext k; simp [add]; omega

@[simp] theorem zero_add {K : Type} (a : ZSet K) : add zero a = a := by
  funext k; simp [add, zero]

@[simp] theorem add_zero {K : Type} (a : ZSet K) : add a zero = a := by
  funext k; simp [add, zero]

@[simp] theorem add_neg_cancel {K : Type} (a : ZSet K) : add a (neg a) = zero := by
  funext k; simp [add, neg, zero]; omega

@[simp] theorem neg_add_cancel {K : Type} (a : ZSet K) : add (neg a) a = zero := by
  funext k; simp [add, neg, zero]; omega

theorem sub_eq_add_neg {K : Type} (a b : ZSet K) : sub a b = add a (neg b) := by
  funext k; simp [sub, add, neg]; omega

@[simp] theorem sub_zero {K : Type} (a : ZSet K) : sub a zero = a := by
  funext k; simp [sub, zero]

@[simp] theorem zero_sub {K : Type} (a : ZSet K) : sub zero a = neg a := by
  funext k; simp [sub, zero, neg]

@[simp] theorem sub_self {K : Type} (a : ZSet K) : sub a a = zero := by
  funext k; simp [sub, zero]

@[simp] theorem add_sub_cancel {K : Type} (a b : ZSet K) : sub (add a b) b = a := by
  funext k; simp [add, sub]

@[simp] theorem sub_add_cancel {K : Type} (a b : ZSet K) : add (sub a b) b = a := by
  funext k; simp [add, sub]

@[simp] theorem add_sub_cancel_left {K : Type} (a b : ZSet K) : add a (sub b a) = b := by
  funext k; simp [add, sub]; omega

@[simp] theorem neg_zero {K : Type} : neg (zero (K := K)) = zero := by
  funext k; simp [neg, zero]

@[simp] theorem neg_neg {K : Type} (a : ZSet K) : neg (neg a) = a := by
  funext k; simp [neg]

theorem neg_add {K : Type} (a b : ZSet K) : neg (add a b) = add (neg a) (neg b) := by
  funext k; simp [neg, add]; omega

theorem sub_add_sub {K : Type} (a b c d : ZSet K) :
    add (sub a b) (sub c d) = sub (add a c) (add b d) := by
  funext k; simp [add, sub]; omega

theorem singleton_add {K : Type} [DecidableEq K] (k0 : K) (w1 w2 : Int) :
    add (singleton k0 w1) (singleton k0 w2) = singleton k0 (w1 + w2) := by
  funext k
  by_cases h : k = k0
  · simp [add, singleton, h]
  · simp [add, singleton, h]

theorem singleton_zero {K : Type} [DecidableEq K] (k0 : K) :
    singleton k0 0 = zero := by
  funext k
  by_cases h : k = k0 <;> simp [singleton, zero, h]

theorem singleton_retract_cancel {K : Type} [DecidableEq K] (k0 : K) (w : Int) :
    add (singleton k0 w) (singleton k0 (-w)) = zero := by
  rw [singleton_add]
  have h : w + -w = 0 := by omega
  rw [h, singleton_zero]

end ZSet

/-- A linear Z-set query `L : ZSet A → ZSet B` preserves `0` and `+`. -/
structure ZLinear (A B : Type) where
  apply : ZSet A → ZSet B
  map_zero : apply ZSet.zero = ZSet.zero
  map_add : ∀ x y, apply (ZSet.add x y) = ZSet.add (apply x) (apply y)

namespace ZLinear

theorem map_neg {A B : Type} (L : ZLinear A B) (x : ZSet A) :
    L.apply (ZSet.neg x) = ZSet.neg (L.apply x) := by
  funext k
  have h0 : L.apply (ZSet.add x (ZSet.neg x)) k = 0 := by
    rw [ZSet.add_neg_cancel, L.map_zero]; rfl
  rw [L.map_add, ZSet.add_apply] at h0
  simp [ZSet.neg]
  omega

theorem map_sub {A B : Type} (L : ZLinear A B) (x y : ZSet A) :
    L.apply (ZSet.sub x y) = ZSet.sub (L.apply x) (L.apply y) := by
  rw [ZSet.sub_eq_add_neg, L.map_add, L.map_neg, ← ZSet.sub_eq_add_neg]

/-- Selection (`σ_p`) is a linear Z-set operator. -/
def filterLinear {K : Type} (p : K → Bool) : ZLinear K K where
  apply := ZSet.filter p
  map_zero := by
    funext k
    cases h : p k <;> simp [ZSet.filter, h]
  map_add := by
    intro x y
    funext k
    cases h : p k <;> simp [ZSet.filter, h]

/-- Constant multiplicity scaling (`c * ·`) is a linear Z-set operator. -/
def scaleLinear {K : Type} (c : Int) : ZLinear K K where
  apply := ZSet.smul c
  map_zero := by
    funext k
    simp [ZSet.smul]
  map_add := by
    intro x y
    funext k
    simp [ZSet.smul, Int.mul_add]

/-- Composition of linear Z-set operators is linear. -/
def compLinear {A B C : Type} (L2 : ZLinear B C) (L1 : ZLinear A B) : ZLinear A C where
  apply := fun x => L2.apply (L1.apply x)
  map_zero := by
    rw [L1.map_zero, L2.map_zero]
  map_add := by
    intro x y
    rw [L1.map_add, L2.map_add]

/-- Pointwise sum of linear Z-set operators is linear. -/
def addLinear {A B : Type} (L1 L2 : ZLinear A B) : ZLinear A B where
  apply := fun x => ZSet.add (L1.apply x) (L2.apply x)
  map_zero := by
    rw [L1.map_zero, L2.map_zero, ZSet.zero_add]
  map_add := by
    intro x y
    rw [L1.map_add, L2.map_add]
    funext k
    simp [ZSet.add]
    omega

end ZLinear

/-- A bilinear Z-set query `B : ZSet A → ZSet B → ZSet C` is linear in each
    argument independently (e.g., equi-join, natural join, Cartesian product). -/
structure ZBil (A B C : Type) where
  apply : ZSet A → ZSet B → ZSet C
  map_zero_left : ∀ b, apply ZSet.zero b = ZSet.zero
  map_zero_right : ∀ a, apply a ZSet.zero = ZSet.zero
  map_add_left : ∀ a1 a2 b, apply (ZSet.add a1 a2) b = ZSet.add (apply a1 b) (apply a2 b)
  map_add_right : ∀ a b1 b2, apply a (ZSet.add b1 b2) = ZSet.add (apply a b1) (apply a b2)

namespace ZBil

theorem map_neg_left {A B C : Type} (Q : ZBil A B C) (a : ZSet A) (b : ZSet B) :
    Q.apply (ZSet.neg a) b = ZSet.neg (Q.apply a b) := by
  funext k
  have h0 : Q.apply (ZSet.add a (ZSet.neg a)) b k = 0 := by
    rw [ZSet.add_neg_cancel, Q.map_zero_left]; rfl
  rw [Q.map_add_left, ZSet.add_apply] at h0
  simp [ZSet.neg]
  omega

theorem map_neg_right {A B C : Type} (Q : ZBil A B C) (a : ZSet A) (b : ZSet B) :
    Q.apply a (ZSet.neg b) = ZSet.neg (Q.apply a b) := by
  funext k
  have h0 : Q.apply a (ZSet.add b (ZSet.neg b)) k = 0 := by
    rw [ZSet.add_neg_cancel, Q.map_zero_right]; rfl
  rw [Q.map_add_right, ZSet.add_apply] at h0
  simp [ZSet.neg]
  omega

theorem map_sub_left {A B C : Type} (Q : ZBil A B C) (a1 a2 : ZSet A) (b : ZSet B) :
    Q.apply (ZSet.sub a1 a2) b = ZSet.sub (Q.apply a1 b) (Q.apply a2 b) := by
  rw [ZSet.sub_eq_add_neg, Q.map_add_left, Q.map_neg_left, ← ZSet.sub_eq_add_neg]

theorem map_sub_right {A B C : Type} (Q : ZBil A B C) (a : ZSet A) (b1 b2 : ZSet B) :
    Q.apply a (ZSet.sub b1 b2) = ZSet.sub (Q.apply a b1) (Q.apply a b2) := by
  rw [ZSet.sub_eq_add_neg, Q.map_add_right, Q.map_neg_right, ← ZSet.sub_eq_add_neg]

/-- Fundamental bilinear expansion for `(a + da) ⋈ (b + db) - (a ⋈ b)`:
    equals `(a ⋈ db) + (da ⋈ b) + (da ⋈ db)`. -/
theorem delta_expand_three_term {A B C : Type} (Q : ZBil A B C)
    (a da : ZSet A) (b db : ZSet B) :
    ZSet.sub (Q.apply (ZSet.add a da) (ZSet.add b db)) (Q.apply a b) =
      ZSet.add (ZSet.add (Q.apply a db) (Q.apply da b)) (Q.apply da db) := by
  rw [Q.map_add_left, Q.map_add_right, Q.map_add_right]
  funext k
  simp [ZSet.add, ZSet.sub]
  omega

/-- Asymmetric AltNeu (left-updated) expansion:
    `(a + da) ⋈ (b + db) - (a ⋈ b) = ((a + da) ⋈ db) + (da ⋈ b)`. -/
theorem delta_expand_altneu_left {A B C : Type} (Q : ZBil A B C)
    (a da : ZSet A) (b db : ZSet B) :
    ZSet.sub (Q.apply (ZSet.add a da) (ZSet.add b db)) (Q.apply a b) =
      ZSet.add (Q.apply (ZSet.add a da) db) (Q.apply da b) := by
  rw [delta_expand_three_term, Q.map_add_left]
  funext k
  simp [ZSet.add]
  omega

/-- Asymmetric AltNeu (right-updated) expansion:
    `(a + da) ⋈ (b + db) - (a ⋈ b) = (a ⋈ db) + (da ⋈ (b + db))`. -/
theorem delta_expand_altneu_right {A B C : Type} (Q : ZBil A B C)
    (a da : ZSet A) (b db : ZSet B) :
    ZSet.sub (Q.apply (ZSet.add a da) (ZSet.add b db)) (Q.apply a b) =
      ZSet.add (Q.apply a db) (Q.apply da (ZSet.add b db)) := by
  rw [delta_expand_three_term, Q.map_add_right]
  funext k
  simp [ZSet.add]
  omega

/-- Equi-join / pointwise Z-set product (`a k * b k`) is bilinear. -/
def hadamardBil (K : Type) : ZBil K K K where
  apply := ZSet.mul
  map_zero_left := by
    intro b; funext k; simp [ZSet.mul]
  map_zero_right := by
    intro a; funext k; simp [ZSet.mul]
  map_add_left := by
    intro a1 a2 b; funext k; simp [ZSet.mul, Int.add_mul]
  map_add_right := by
    intro a b1 b2; funext k; simp [ZSet.mul, Int.mul_add]

/-- Cartesian cross-join (`a pair.1 * b pair.2`) is bilinear. -/
def cartProdBil (A B : Type) : ZBil A B (A × B) where
  apply := ZSet.cartProd
  map_zero_left := by
    intro b; funext p; simp [ZSet.cartProd]
  map_zero_right := by
    intro a; funext p; simp [ZSet.cartProd]
  map_add_left := by
    intro a1 a2 b; funext p; simp [ZSet.cartProd, Int.add_mul]
  map_add_right := by
    intro a b1 b2; funext p; simp [ZSet.cartProd, Int.mul_add]

/-- Post-composing a bilinear query with a linear query yields a bilinear query
    (e.g., `σ_p(A ⋈ B)`). -/
def postCompLinear {A B C D : Type} (L : ZLinear C D) (Q : ZBil A B C) : ZBil A B D where
  apply := fun a b => L.apply (Q.apply a b)
  map_zero_left := by
    intro b; rw [Q.map_zero_left, L.map_zero]
  map_zero_right := by
    intro a; rw [Q.map_zero_right, L.map_zero]
  map_add_left := by
    intro a1 a2 b; rw [Q.map_add_left, L.map_add]
  map_add_right := by
    intro a b1 b2; rw [Q.map_add_right, L.map_add]

end ZBil

/-! ## Part 2: Z-Set Streams, Delay `z⁻¹`, Differentiation `D`, and Integration `I` -/

/-- A discrete-time stream of Z-sets indexed by logical wave/tick `t : Nat`. -/
abbrev ZStream (K : Type) : Type := Nat → ZSet K

namespace ZStream

def zero {K : Type} : ZStream K := fun _ => ZSet.zero

def add {K : Type} (s1 s2 : ZStream K) : ZStream K :=
  fun t => ZSet.add (s1 t) (s2 t)

def neg {K : Type} (s : ZStream K) : ZStream K :=
  fun t => ZSet.neg (s t)

def sub {K : Type} (s1 s2 : ZStream K) : ZStream K :=
  fun t => ZSet.sub (s1 t) (s2 t)

@[simp] theorem zero_apply {K : Type} (t : Nat) : zero (K := K) t = ZSet.zero := rfl
@[simp] theorem add_apply {K : Type} (s1 s2 : ZStream K) (t : Nat) :
    add s1 s2 t = ZSet.add (s1 t) (s2 t) := rfl
@[simp] theorem neg_apply {K : Type} (s : ZStream K) (t : Nat) :
    neg s t = ZSet.neg (s t) := rfl
@[simp] theorem sub_apply {K : Type} (s1 s2 : ZStream K) (t : Nat) :
    sub s1 s2 t = ZSet.sub (s1 t) (s2 t) := rfl

theorem add_assoc {K : Type} (a b c : ZStream K) : add (add a b) c = add a (add b c) := by
  funext t; exact ZSet.add_assoc (a t) (b t) (c t)

theorem add_comm {K : Type} (a b : ZStream K) : add a b = add b a := by
  funext t; exact ZSet.add_comm (a t) (b t)

@[simp] theorem zero_add {K : Type} (a : ZStream K) : add zero a = a := by
  funext t; exact ZSet.zero_add (a t)

@[simp] theorem add_zero {K : Type} (a : ZStream K) : add a zero = a := by
  funext t; exact ZSet.add_zero (a t)

@[simp] theorem sub_self {K : Type} (a : ZStream K) : sub a a = zero := by
  funext t; exact ZSet.sub_self (a t)

end ZStream

/-- Unit delay operator `z⁻¹`: emits `0` at `t = 0` and `s t` at `t + 1`. -/
def zDelay {K : Type} (s : ZStream K) : ZStream K
  | 0 => ZSet.zero
  | t + 1 => s t

/-- DBSP stream differentiation `D(s) = s - z⁻¹(s)`. -/
def diffD {K : Type} (s : ZStream K) : ZStream K :=
  ZStream.sub s (zDelay s)

/-- DBSP stream integration `I(s)(t) = Σ_{i=0}^{t} s(i)`. -/
def integI {K : Type} (s : ZStream K) : ZStream K
  | 0 => s 0
  | t + 1 => ZSet.add (integI s t) (s (t + 1))

@[simp] theorem zDelay_zero_tick {K : Type} (s : ZStream K) : zDelay s 0 = ZSet.zero := rfl
@[simp] theorem zDelay_succ {K : Type} (s : ZStream K) (t : Nat) : zDelay s (t + 1) = s t := rfl

@[simp] theorem diffD_zero_tick {K : Type} (s : ZStream K) : diffD s 0 = s 0 := by
  simp [diffD]

@[simp] theorem diffD_succ {K : Type} (s : ZStream K) (t : Nat) :
    diffD s (t + 1) = ZSet.sub (s (t + 1)) (s t) := rfl

@[simp] theorem integI_zero_tick {K : Type} (s : ZStream K) : integI s 0 = s 0 := rfl

@[simp] theorem integI_succ {K : Type} (s : ZStream K) (t : Nat) :
    integI s (t + 1) = ZSet.add (integI s t) (s (t + 1)) := rfl

/-- Exact feedback recurrence for integration: `I(s) = s + z⁻¹(I(s))`. -/
theorem integI_recurrence {K : Type} (s : ZStream K) :
    integI s = ZStream.add s (zDelay (integI s)) := by
  funext t
  cases t with
  | zero =>
    simp [ZStream.add]
  | succ t =>
    simp [ZStream.add, ZSet.add_comm]

/-- Uniqueness of integration as the fixed point of `y = s + z⁻¹(y)`. -/
theorem integI_unique {K : Type} (s y : ZStream K)
    (hy : y = ZStream.add s (zDelay y)) : y = integI s := by
  funext t
  induction t with
  | zero =>
    have h0 := congrFun hy 0
    simpa [ZStream.add] using h0
  | succ t ih =>
    have hs := congrFun hy (t + 1)
    rw [hs]
    simp [ZStream.add, ih, ZSet.add_comm]

/-- **Fundamental Theorem 1 (Exact Left Inverse):** `I(D(s)) = s` for every Z-set stream `s`. -/
theorem integI_diffD {K : Type} (s : ZStream K) : integI (diffD s) = s := by
  funext t
  induction t with
  | zero =>
    simp
  | succ t ih =>
    simp [ih]

/-- **Fundamental Theorem 2 (Exact Right Inverse):** `D(I(s)) = s` for every Z-set stream `s`. -/
theorem diffD_integI {K : Type} (s : ZStream K) : diffD (integI s) = s := by
  funext t
  cases t with
  | zero =>
    simp
  | succ t =>
    simp [diffD, integI]
    funext k
    simp [ZSet.add, ZSet.sub]
    omega

/-- `D` is injective (no information is lost by stream differentiation). -/
theorem diffD_injective {K : Type} {s1 s2 : ZStream K} (h : diffD s1 = diffD s2) : s1 = s2 := by
  calc
    s1 = integI (diffD s1) := (integI_diffD s1).symm
    _ = integI (diffD s2) := by rw [h]
    _ = s2 := integI_diffD s2

/-- `I` is injective (distinct delta streams integrate to distinct snapshot streams). -/
theorem integI_injective {K : Type} {s1 s2 : ZStream K} (h : integI s1 = integI s2) : s1 = s2 := by
  calc
    s1 = diffD (integI s1) := (diffD_integI s1).symm
    _ = diffD (integI s2) := by rw [h]
    _ = s2 := diffD_integI s2

/-- Linearity of `zDelay`. -/
theorem zDelay_zero {K : Type} : zDelay (ZStream.zero (K := K)) = ZStream.zero := by
  funext t; cases t <;> rfl

theorem zDelay_add {K : Type} (s1 s2 : ZStream K) :
    zDelay (ZStream.add s1 s2) = ZStream.add (zDelay s1) (zDelay s2) := by
  funext t
  cases t with
  | zero => simp
  | succ t => rfl

theorem zDelay_neg {K : Type} (s : ZStream K) :
    zDelay (ZStream.neg s) = ZStream.neg (zDelay s) := by
  funext t
  cases t with
  | zero => simp
  | succ t => rfl

theorem zDelay_sub {K : Type} (s1 s2 : ZStream K) :
    zDelay (ZStream.sub s1 s2) = ZStream.sub (zDelay s1) (zDelay s2) := by
  funext t
  cases t with
  | zero => simp
  | succ t => rfl

/-- Linearity of `diffD`. -/
theorem diffD_zero {K : Type} : diffD (ZStream.zero (K := K)) = ZStream.zero := by
  funext t; cases t <;> simp

theorem diffD_add {K : Type} (s1 s2 : ZStream K) :
    diffD (ZStream.add s1 s2) = ZStream.add (diffD s1) (diffD s2) := by
  funext t
  cases t with
  | zero => simp
  | succ t =>
    funext k
    simp [diffD, ZStream.add, ZStream.sub, ZSet.add, ZSet.sub]
    omega

theorem diffD_neg {K : Type} (s : ZStream K) :
    diffD (ZStream.neg s) = ZStream.neg (diffD s) := by
  funext t
  cases t with
  | zero => simp
  | succ t =>
    funext k
    simp [diffD, ZStream.neg, ZStream.sub, ZSet.neg, ZSet.sub]
    omega

theorem diffD_sub {K : Type} (s1 s2 : ZStream K) :
    diffD (ZStream.sub s1 s2) = ZStream.sub (diffD s1) (diffD s2) := by
  funext t
  cases t with
  | zero => simp
  | succ t =>
    funext k
    simp [diffD, ZStream.sub, ZSet.sub]
    omega

/-- Linearity of `integI`. -/
theorem integI_zero {K : Type} : integI (ZStream.zero (K := K)) = ZStream.zero := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

theorem integI_add {K : Type} (s1 s2 : ZStream K) :
    integI (ZStream.add s1 s2) = ZStream.add (integI s1) (integI s2) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    funext k
    simp [integI, ZStream.add, ih]
    omega

theorem integI_neg {K : Type} (s : ZStream K) :
    integI (ZStream.neg s) = ZStream.neg (integI s) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    funext k
    simp [integI, ZStream.neg, ih]
    omega

theorem integI_sub {K : Type} (s1 s2 : ZStream K) :
    integI (ZStream.sub s1 s2) = ZStream.sub (integI s1) (integI s2) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    funext k
    simp [integI, ZStream.sub, ih]
    omega

/-- Commutation of `diffD` and `integI` with `zDelay`. -/
theorem diffD_zDelay_comm {K : Type} (s : ZStream K) :
    diffD (zDelay s) = zDelay (diffD s) := by
  funext t
  cases t with
  | zero => simp
  | succ t =>
    cases t with
    | zero => simp
    | succ t => rfl

theorem integI_zDelay_comm {K : Type} (s : ZStream K) :
    integI (zDelay s) = zDelay (integI s) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    cases t with
    | zero => simp
    | succ t =>
      rw [integI_succ, ih]
      rfl

/-- Higher-order `n`-fold differentiation `Dⁿ` and integration `Iⁿ`
    (used for nested incremental scopes in DBSP). -/
def diffDN {K : Type} : Nat → ZStream K → ZStream K
  | 0, s => s
  | n + 1, s => diffD (diffDN n s)

def integIN {K : Type} : Nat → ZStream K → ZStream K
  | 0, s => s
  | n + 1, s => integI (integIN n s)

theorem integIN_diffDN {K : Type} (n : Nat) (s : ZStream K) :
    integIN n (diffDN n s) = s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have hShift : ∀ m (x : ZStream K), integIN (m + 1) x = integIN m (integI x) := by
      intro m
      induction m with
      | zero => intro x; rfl
      | succ m ihm =>
        intro x
        change integI (integIN (m + 1) x) = integI (integIN m (integI x))
        rw [ihm x]
    rw [hShift n (diffDN (n + 1) s)]
    change integIN n (integI (diffD (diffDN n s))) = s
    rw [integI_diffD, ih]

theorem diffDN_integIN {K : Type} (n : Nat) (s : ZStream K) :
    diffDN n (integIN n s) = s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have hShift : ∀ m (x : ZStream K), diffDN (m + 1) x = diffDN m (diffD x) := by
      intro m
      induction m with
      | zero => intro x; rfl
      | succ m ihm =>
        intro x
        change diffD (diffDN (m + 1) x) = diffD (diffDN m (diffD x))
        rw [ihm x]
    rw [hShift n (integIN (n + 1) s)]
    change diffDN n (diffD (integI (integIN n s))) = s
    rw [diffD_integI, ih]

/-! ## Part 3: DBSP Incrementalization (`Q^Δ = D ∘ Q ∘ I`) for Linear & Bilinear Queries -/

/-- Lift a pointwise unary Z-set query to a stream operator. -/
def lift1 {A B : Type} (f : ZSet A → ZSet B) (s : ZStream A) : ZStream B :=
  fun t => f (s t)

/-- Lift a pointwise binary Z-set query to a binary stream operator. -/
def lift2 {A B C : Type} (f : ZSet A → ZSet B → ZSet C)
    (sa : ZStream A) (sb : ZStream B) : ZStream C :=
  fun t => f (sa t) (sb t)

/-- DBSP incrementalized unary operator `Q^Δ = D ∘ Q ∘ I`. -/
def inc1 {A B : Type} (Q : ZStream A → ZStream B) (ds : ZStream A) : ZStream B :=
  diffD (Q (integI ds))

/-- DBSP incrementalized binary operator `Q^Δ(da, db) = D(Q(I(da), I(db)))`. -/
def inc2 {A B C : Type} (Q : ZStream A → ZStream B → ZStream C)
    (da : ZStream A) (db : ZStream B) : ZStream C :=
  diffD (Q (integI da) (integI db))

/-- **Master Unary Incrementalization Soundness:** `I(Q^Δ(D(s))) = Q(s)`. -/
theorem integI_inc1_diffD {A B : Type} (Q : ZStream A → ZStream B) (s : ZStream A) :
    integI (inc1 Q (diffD s)) = Q s := by
  unfold inc1
  rw [integI_diffD, integI_diffD]

/-- **Master Binary Incrementalization Soundness:** `I(Q^Δ(D(sa), D(sb))) = Q(sa, sb)`. -/
theorem integI_inc2_diffD {A B C : Type} (Q : ZStream A → ZStream B → ZStream C)
    (sa : ZStream A) (sb : ZStream B) :
    integI (inc2 Q (diffD sa) (diffD sb)) = Q sa sb := by
  unfold inc2
  rw [integI_diffD, integI_diffD, integI_diffD]

/-- **DBSP Chain Rule:** `(Q₂ ∘ Q₁)^Δ = Q₂^Δ ∘ Q₁^Δ`. -/
theorem inc1_comp {A B C : Type}
    (Q1 : ZStream A → ZStream B) (Q2 : ZStream B → ZStream C) (ds : ZStream A) :
    inc1 (fun s => Q2 (Q1 s)) ds = inc1 Q2 (inc1 Q1 ds) := by
  unfold inc1
  rw [integI_diffD]

/-! ### 3.1 Exactness for Linear Queries (`ZLinear`) -/

theorem lift1_linear_comm_zDelay {A B : Type} (L : ZLinear A B) (s : ZStream A) :
    lift1 L.apply (zDelay s) = zDelay (lift1 L.apply s) := by
  funext t
  cases t with
  | zero => exact L.map_zero
  | succ t => rfl

theorem lift1_linear_comm_diffD {A B : Type} (L : ZLinear A B) (s : ZStream A) :
    lift1 L.apply (diffD s) = diffD (lift1 L.apply s) := by
  funext t
  cases t with
  | zero => simp [lift1]
  | succ t => exact L.map_sub (s (t + 1)) (s t)

theorem lift1_linear_comm_integI {A B : Type} (L : ZLinear A B) (s : ZStream A) :
    lift1 L.apply (integI s) = integI (lift1 L.apply s) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [lift1] at ih
    change L.apply (ZSet.add (integI s t) (s (t + 1))) =
      ZSet.add (integI (lift1 L.apply s) t) (L.apply (s (t + 1)))
    rw [L.map_add, ih]

/-- **Linear Query Zero-Overhead Exactness Theorem:**
    For any linear Z-set query `L`, its incrementalization `inc1 (lift1 L)` is
    identically equal to `lift1 L` itself (no extra state needed beyond the
    delta input). -/
theorem inc1_linear_eq_lift1 {A B : Type} (L : ZLinear A B) (ds : ZStream A) :
    inc1 (lift1 L.apply) ds = lift1 L.apply ds := by
  unfold inc1
  rw [lift1_linear_comm_integI, diffD_integI]

/-- End-to-end exactness for linear queries: `I(L(D(s))) = L(s)`. -/
theorem integI_lift1_linear_diffD {A B : Type} (L : ZLinear A B) (s : ZStream A) :
    integI (lift1 L.apply (diffD s)) = lift1 L.apply s := by
  rw [← inc1_linear_eq_lift1, integI_inc1_diffD]

/-- Corollary: selection (`σ_p`) is self-incremental (`σ_p^Δ = σ_p`). -/
theorem inc1_filter_exact {K : Type} (p : K → Bool) (ds : ZStream K) :
    inc1 (lift1 (ZSet.filter p)) ds = lift1 (ZSet.filter p) ds :=
  inc1_linear_eq_lift1 (ZLinear.filterLinear p) ds

/-- Corollary: scaling (`c * ·`) is self-incremental. -/
theorem inc1_scale_exact {K : Type} (c : Int) (ds : ZStream K) :
    inc1 (lift1 (ZSet.smul c)) ds = lift1 (ZSet.smul c) ds :=
  inc1_linear_eq_lift1 (ZLinear.scaleLinear c) ds

/-! ### 3.2 Exactness for Bilinear Queries (`ZBil`) -/

/-- Symmetric 3-term DBSP bilinear incremental formula:
    `Δ(a ⋈ b) = (z⁻¹(I da) ⋈ db) + (da ⋈ z⁻¹(I db)) + (da ⋈ db)`. -/
def bilIncThreeTerm {A B C : Type} (Q : ZBil A B C)
    (da : ZStream A) (db : ZStream B) : ZStream C :=
  ZStream.add
    (ZStream.add
      (lift2 Q.apply (zDelay (integI da)) db)
      (lift2 Q.apply da (zDelay (integI db))))
    (lift2 Q.apply da db)

/-- Asymmetric 2-term AltNeu bilinear incremental formula (left-updated):
    `Δ(a ⋈ b) = (I(da) ⋈ db) + (da ⋈ z⁻¹(I db))`. -/
def bilIncAltNeuLeft {A B C : Type} (Q : ZBil A B C)
    (da : ZStream A) (db : ZStream B) : ZStream C :=
  ZStream.add
    (lift2 Q.apply (integI da) db)
    (lift2 Q.apply da (zDelay (integI db)))

/-- Asymmetric 2-term AltNeu bilinear incremental formula (right-updated):
    `Δ(a ⋈ b) = (z⁻¹(I da) ⋈ db) + (da ⋈ I(db))`. -/
def bilIncAltNeuRight {A B C : Type} (Q : ZBil A B C)
    (da : ZStream A) (db : ZStream B) : ZStream C :=
  ZStream.add
    (lift2 Q.apply (zDelay (integI da)) db)
    (lift2 Q.apply da (integI db))

/-- **Bilinear 3-Term Exactness Theorem:**
    `Q^Δ(da, db) = (z⁻¹(I da) ⋈ db) + (da ⋈ z⁻¹(I db)) + (da ⋈ db)`. -/
theorem inc2_bilinear_three_term {A B C : Type} (Q : ZBil A B C)
    (da : ZStream A) (db : ZStream B) :
    inc2 (lift2 Q.apply) da db = bilIncThreeTerm Q da db := by
  funext t
  cases t with
  | zero =>
    simp [inc2, bilIncThreeTerm, lift2, Q.map_zero_left, Q.map_zero_right]
  | succ t =>
    change ZSet.sub
        (Q.apply (ZSet.add (integI da t) (da (t + 1))) (ZSet.add (integI db t) (db (t + 1))))
        (Q.apply (integI da t) (integI db t)) =
      ZSet.add
        (ZSet.add (Q.apply (integI da t) (db (t + 1))) (Q.apply (da (t + 1)) (integI db t)))
        (Q.apply (da (t + 1)) (db (t + 1)))
    exact Q.delta_expand_three_term (integI da t) (da (t + 1)) (integI db t) (db (t + 1))

/-- **Bilinear AltNeu (Left) Exactness Theorem:**
    `Q^Δ(da, db) = (I(da) ⋈ db) + (da ⋈ z⁻¹(I db))`. -/
theorem inc2_bilinear_altneu_left {A B C : Type} (Q : ZBil A B C)
    (da : ZStream A) (db : ZStream B) :
    inc2 (lift2 Q.apply) da db = bilIncAltNeuLeft Q da db := by
  funext t
  cases t with
  | zero =>
    simp [inc2, bilIncAltNeuLeft, lift2, Q.map_zero_right]
  | succ t =>
    change ZSet.sub
        (Q.apply (ZSet.add (integI da t) (da (t + 1))) (ZSet.add (integI db t) (db (t + 1))))
        (Q.apply (integI da t) (integI db t)) =
      ZSet.add
        (Q.apply (ZSet.add (integI da t) (da (t + 1))) (db (t + 1)))
        (Q.apply (da (t + 1)) (integI db t))
    exact Q.delta_expand_altneu_left (integI da t) (da (t + 1)) (integI db t) (db (t + 1))

/-- **Bilinear AltNeu (Right) Exactness Theorem:**
    `Q^Δ(da, db) = (z⁻¹(I da) ⋈ db) + (da ⋈ I(db))`. -/
theorem inc2_bilinear_altneu_right {A B C : Type} (Q : ZBil A B C)
    (da : ZStream A) (db : ZStream B) :
    inc2 (lift2 Q.apply) da db = bilIncAltNeuRight Q da db := by
  funext t
  cases t with
  | zero =>
    simp [inc2, bilIncAltNeuRight, lift2, Q.map_zero_left]
  | succ t =>
    change ZSet.sub
        (Q.apply (ZSet.add (integI da t) (da (t + 1))) (ZSet.add (integI db t) (db (t + 1))))
        (Q.apply (integI da t) (integI db t)) =
      ZSet.add
        (Q.apply (integI da t) (db (t + 1)))
        (Q.apply (da (t + 1)) (ZSet.add (integI db t) (db (t + 1))))
    exact Q.delta_expand_altneu_right (integI da t) (da (t + 1)) (integI db t) (db (t + 1))

/-- End-to-end exactness of 3-term incremental bilinear query under `I ∘ Q^Δ ∘ D`. -/
theorem integI_bilIncThreeTerm_exact {A B C : Type} (Q : ZBil A B C)
    (sa : ZStream A) (sb : ZStream B) :
    integI (bilIncThreeTerm Q (diffD sa) (diffD sb)) = lift2 Q.apply sa sb := by
  rw [← inc2_bilinear_three_term, integI_inc2_diffD]

/-- End-to-end exactness of AltNeu incremental bilinear query under `I ∘ Q^Δ ∘ D`. -/
theorem integI_bilIncAltNeuLeft_exact {A B C : Type} (Q : ZBil A B C)
    (sa : ZStream A) (sb : ZStream B) :
    integI (bilIncAltNeuLeft Q (diffD sa) (diffD sb)) = lift2 Q.apply sa sb := by
  rw [← inc2_bilinear_altneu_left, integI_inc2_diffD]

/-- Corollary: equi-join (`hadamardBil`) AltNeu incrementalization is exact. -/
theorem hadamard_join_incremental_exact {K : Type} (sa sb : ZStream K) :
    integI (bilIncAltNeuLeft (ZBil.hadamardBil K) (diffD sa) (diffD sb)) =
      lift2 ZSet.mul sa sb :=
  integI_bilIncAltNeuLeft_exact (ZBil.hadamardBil K) sa sb

/-- Corollary: Cartesian cross-join (`cartProdBil`) AltNeu incrementalization is exact. -/
theorem cartProd_join_incremental_exact {A B : Type} (sa : ZStream A) (sb : ZStream B) :
    integI (bilIncAltNeuLeft (ZBil.cartProdBil A B) (diffD sa) (diffD sb)) =
      lift2 ZSet.cartProd sa sb :=
  integI_bilIncAltNeuLeft_exact (ZBil.cartProdBil A B) sa sb

/-! ## Part 4: `@memoized` Stateful Incremental Execution Machine & Preservation -/

/-- State of a `@memoized` linear DBSP query node:
    caches the previous input snapshot `prevIn` (for `D`) and accumulated
    materialized output `accOut` (for `I`). -/
structure MemoLinearState (A B : Type) where
  prevIn : ZSet A
  accOut : ZSet B

def MemoLinearState.init {A B : Type} : MemoLinearState A B :=
  { prevIn := ZSet.zero, accOut := ZSet.zero }

/-- Single-tick state transition for a `@memoized` linear query on raw snapshot `x`:
    computes `dx = x - prevIn`, applies `L` only to `dx`, and accumulates `accOut + L(dx)`. -/
def memoLinearStep {A B : Type} (L : ZLinear A B)
    (st : MemoLinearState A B) (x : ZSet A) : MemoLinearState A B × ZSet B :=
  let dx := ZSet.sub x st.prevIn
  let dout := L.apply dx
  ({ prevIn := x, accOut := ZSet.add st.accOut dout }, dout)

/-- Run the `@memoized` linear state machine on stream `s` through tick `t` (inclusive). -/
def memoLinearRun {A B : Type} (L : ZLinear A B) (s : ZStream A) :
    Nat → MemoLinearState A B × ZSet B
  | 0 => memoLinearStep L MemoLinearState.init (s 0)
  | t + 1 => memoLinearStep L (memoLinearRun L s t).1 (s (t + 1))

/-- **Step Preservation for `@memoized` Linear Query:**
    If the state holds `(z⁻¹ s t, z⁻¹ (L s) t)`, stepping on `s t` yields
    `(s t, L (s t))` and emits exact output delta `D(L s) t`. -/
theorem memoLinearStep_preserves {A B : Type} (L : ZLinear A B)
    (s : ZStream A) (t : Nat) (st : MemoLinearState A B)
    (hIn : st.prevIn = zDelay s t)
    (hOut : st.accOut = zDelay (lift1 L.apply s) t) :
    (memoLinearStep L st (s t)).1.prevIn = s t ∧
    (memoLinearStep L st (s t)).1.accOut = L.apply (s t) ∧
    (memoLinearStep L st (s t)).2 = diffD (lift1 L.apply s) t := by
  unfold memoLinearStep
  refine ⟨rfl, ?_, ?_⟩
  · cases t with
    | zero =>
      simp [hIn, hOut]
    | succ t =>
      simp [hIn, hOut, lift1, L.map_sub]
  · cases t with
    | zero =>
      simp [hIn, lift1]
    | succ t =>
      simp [hIn, lift1, L.map_sub]

/-- **Multi-Tick Exactness for `@memoized` Linear Query:**
    At every tick `t`, the `@memoized` machine's cached output equals `L(s t)`
    and its emitted delta equals `D(L s) t`. -/
theorem memoLinearRun_exact {A B : Type} (L : ZLinear A B) (s : ZStream A) (t : Nat) :
    (memoLinearRun L s t).1.prevIn = s t ∧
    (memoLinearRun L s t).1.accOut = L.apply (s t) ∧
    (memoLinearRun L s t).2 = diffD (lift1 L.apply s) t := by
  induction t with
  | zero =>
    exact memoLinearStep_preserves L s 0 MemoLinearState.init rfl rfl
  | succ t ih =>
    exact memoLinearStep_preserves L s (t + 1) (memoLinearRun L s t).1 ih.1 ih.2.1

/-- State of a `@memoized` bilinear DBSP query node (e.g., incremental join):
    caches the integrated input tables `accA`, `accB` and materialized output `accOut`. -/
structure MemoBilinearState (A B C : Type) where
  accA : ZSet A
  accB : ZSet B
  accOut : ZSet C

def MemoBilinearState.init {A B C : Type} : MemoBilinearState A B C :=
  { accA := ZSet.zero, accB := ZSet.zero, accOut := ZSet.zero }

/-- Single-tick AltNeu state transition for a `@memoized` bilinear query on deltas `(da, db)`:
    updates `newA = accA + da`, `newB = accB + db`, computes
    `dout = Q(newA, db) + Q(da, accB)`, and accumulates `accOut + dout`. -/
def memoBilinearStep {A B C : Type} (Q : ZBil A B C)
    (st : MemoBilinearState A B C) (da : ZSet A) (db : ZSet B) :
    MemoBilinearState A B C × ZSet C :=
  let newA := ZSet.add st.accA da
  let newB := ZSet.add st.accB db
  let dout := ZSet.add (Q.apply newA db) (Q.apply da st.accB)
  ({ accA := newA, accB := newB, accOut := ZSet.add st.accOut dout }, dout)

/-- Run the `@memoized` bilinear state machine on delta streams `(da, db)` through tick `t`. -/
def memoBilinearRun {A B C : Type} (Q : ZBil A B C)
    (da : ZStream A) (db : ZStream B) :
    Nat → MemoBilinearState A B C × ZSet C
  | 0 => memoBilinearStep Q MemoBilinearState.init (da 0) (db 0)
  | t + 1 => memoBilinearStep Q (memoBilinearRun Q da db t).1 (da (t + 1)) (db (t + 1))

/-- **Step Invariant Preservation for `@memoized` Bilinear Query:**
    Preserves `accA = I(da)`, `accB = I(db)`, `accOut = Q(I(da), I(db))`,
    and emits exact incremental delta `inc2 (lift2 Q) da db t`. -/
theorem memoBilinearStep_preserves {A B C : Type} (Q : ZBil A B C)
    (da : ZStream A) (db : ZStream B) (t : Nat) (st : MemoBilinearState A B C)
    (hA : st.accA = zDelay (integI da) t)
    (hB : st.accB = zDelay (integI db) t)
    (hOut : st.accOut = zDelay (lift2 Q.apply (integI da) (integI db)) t) :
    (memoBilinearStep Q st (da t) (db t)).1.accA = integI da t ∧
    (memoBilinearStep Q st (da t) (db t)).1.accB = integI db t ∧
    (memoBilinearStep Q st (da t) (db t)).1.accOut = Q.apply (integI da t) (integI db t) ∧
    (memoBilinearStep Q st (da t) (db t)).2 = inc2 (lift2 Q.apply) da db t := by
  unfold memoBilinearStep
  cases t with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [hA]
    · simp [hB]
    · simp [hA, hB, hOut, Q.map_zero_right]
    · simp [hA, hB, inc2, lift2, Q.map_zero_right]
  | succ t =>
    have hExp := Q.delta_expand_altneu_left (integI da t) (da (t + 1)) (integI db t) (db (t + 1))
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [hA]
    · simp [hB]
    · simp only [hA, hB, hOut, zDelay_succ, lift2, integI_succ]
      rw [← hExp, ZSet.add_sub_cancel_left]
    · simp only [hA, hB, zDelay_succ, inc2, diffD_succ, lift2, integI_succ]
      exact hExp.symm

/-- **Multi-Tick Exactness for `@memoized` Bilinear Query (Delta Streams):** -/
theorem memoBilinearRun_exact {A B C : Type} (Q : ZBil A B C)
    (da : ZStream A) (db : ZStream B) (t : Nat) :
    (memoBilinearRun Q da db t).1.accA = integI da t ∧
    (memoBilinearRun Q da db t).1.accB = integI db t ∧
    (memoBilinearRun Q da db t).1.accOut = Q.apply (integI da t) (integI db t) ∧
    (memoBilinearRun Q da db t).2 = inc2 (lift2 Q.apply) da db t := by
  induction t with
  | zero =>
    exact memoBilinearStep_preserves Q da db 0 MemoBilinearState.init rfl rfl rfl
  | succ t ih =>
    exact memoBilinearStep_preserves Q da db (t + 1) (memoBilinearRun Q da db t).1
      ih.1 ih.2.1 ih.2.2.1

/-- **End-to-End Snapshot Exactness for `@memoized` Bilinear Query:**
    Feeding differentiated snapshot streams `(D sa, D sb)` into `memoBilinearRun`
    yields exact materialized join output `Q(sa t, sb t)` at every tick `t`. -/
theorem memoBilinearRun_diffD_exact {A B C : Type} (Q : ZBil A B C)
    (sa : ZStream A) (sb : ZStream B) (t : Nat) :
    (memoBilinearRun Q (diffD sa) (diffD sb) t).1.accOut = Q.apply (sa t) (sb t) := by
  have h := (memoBilinearRun_exact Q (diffD sa) (diffD sb) t).2.2.1
  rw [integI_diffD, integI_diffD] at h
  exact h

/-- **Dirty-Cone Cutoff Soundness (`@memoized` Zero-Delta Stability):**
    When both input deltas are zero, `memoBilinearStep` emits a zero delta and
    leaves the entire `@memoized` state bitwise identical—justifying early
    dirty-cone cutoff without recomputation. -/
theorem memoBilinearStep_zero_delta_stable {A B C : Type} (Q : ZBil A B C)
    (st : MemoBilinearState A B C) :
    memoBilinearStep Q st ZSet.zero ZSet.zero = (st, ZSet.zero) := by
  unfold memoBilinearStep
  simp [Q.map_zero_left, Q.map_zero_right]

/-- **Retraction Cancellation Exactness:**
    Applying a delta `(da, db)` followed immediately by its exact negation
    `(-da, -db)` restores the `@memoized` bilinear state (`accA`, `accB`, `accOut`)
    exactly to `st` (provided `st.accOut = Q(st.accA, st.accB)`). -/
theorem memoBilinearStep_retract_exact {A B C : Type} (Q : ZBil A B C)
    (st : MemoBilinearState A B C) (hInv : st.accOut = Q.apply st.accA st.accB)
    (da : ZSet A) (db : ZSet B) :
    (memoBilinearStep Q (memoBilinearStep Q st da db).1 (ZSet.neg da) (ZSet.neg db)).1 = st := by
  cases st with
  | mk accA accB accOut =>
    simp only at hInv
    subst hInv
    unfold memoBilinearStep
    simp only [MemoBilinearState.mk.injEq]
    have hA : ZSet.add (ZSet.add accA da) (ZSet.neg da) = accA := by
      funext k; simp [ZSet.add, ZSet.neg]; omega
    have hB : ZSet.add (ZSet.add accB db) (ZSet.neg db) = accB := by
      funext k; simp [ZSet.add, ZSet.neg]; omega
    refine ⟨hA, hB, ?_⟩
    rw [hA]
    rw [Q.map_add_left, Q.map_neg_right, Q.map_neg_left, Q.map_add_right]
    funext k
    simp [ZSet.add, ZSet.neg]
    omega

/-! ## Part 5: Concrete Executable Witnesses (`decide` / `rfl`) -/

section ConcreteWitnesses

/-- Helper to test equality of two `ZSet Nat` values over finite key domain `{0, 1, 2, 3}`. -/
def zsetEq4 (a b : ZSet Nat) : Bool :=
  (a 0 == b 0) && (a 1 == b 1) && (a 2 == b 2) && (a 3 == b 3)

/-- Concrete 4-tick snapshot stream A with insertions, multiplicity updates,
    and full retraction of key `0` at tick `2`. -/
def sampleStreamA : ZStream Nat
  | 0 => fun k => match k with | 0 => 2 | 1 => 1 | _ => 0
  | 1 => fun k => match k with | 0 => 2 | 1 => 3 | 2 => 1 | _ => 0
  | 2 => fun k => match k with | 0 => 0 | 1 => 3 | 2 => 2 | _ => 0
  | _ => fun k => match k with | 0 => 0 | 1 => 3 | 2 => 2 | _ => 0

/-- Concrete 4-tick snapshot stream B with concurrent updates and a zero-delta
    idle tick at `t = 3`. -/
def sampleStreamB : ZStream Nat
  | 0 => fun k => match k with | 0 => 3 | 2 => 4 | _ => 0
  | 1 => fun k => match k with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 0
  | 2 => fun k => match k with | 0 => 5 | 1 => 2 | 2 => 1 | _ => 0
  | _ => fun k => match k with | 0 => 5 | 1 => 2 | 2 => 1 | _ => 0

/-- Witness 1: Exact `I(D(s)) = s` and `D(I(s)) = s` on ticks `0..3` for `sampleStreamA`. -/
theorem witness_integI_diffD_sampleA :
    zsetEq4 (integI (diffD sampleStreamA) 0) (sampleStreamA 0) = true ∧
    zsetEq4 (integI (diffD sampleStreamA) 1) (sampleStreamA 1) = true ∧
    zsetEq4 (integI (diffD sampleStreamA) 2) (sampleStreamA 2) = true ∧
    zsetEq4 (integI (diffD sampleStreamA) 3) (sampleStreamA 3) = true := by
  decide

/-- Concrete linear query: keep odd keys (`k % 2 == 1`) and scale weight by `5`. -/
def sampleLinearQuery : ZLinear Nat Nat :=
  ZLinear.compLinear (ZLinear.scaleLinear 5) (ZLinear.filterLinear (fun k => k % 2 == 1))

/-- Witness 2: `@memoized` linear machine matches full recomputation on ticks `0..3`. -/
theorem witness_memoLinearRun_parity :
    zsetEq4 (memoLinearRun sampleLinearQuery sampleStreamA 0).1.accOut
            (sampleLinearQuery.apply (sampleStreamA 0)) = true ∧
    zsetEq4 (memoLinearRun sampleLinearQuery sampleStreamA 1).1.accOut
            (sampleLinearQuery.apply (sampleStreamA 1)) = true ∧
    zsetEq4 (memoLinearRun sampleLinearQuery sampleStreamA 2).1.accOut
            (sampleLinearQuery.apply (sampleStreamA 2)) = true ∧
    zsetEq4 (memoLinearRun sampleLinearQuery sampleStreamA 3).1.accOut
            (sampleLinearQuery.apply (sampleStreamA 3)) = true := by
  decide

/-- Witness 3: `@memoized` bilinear equi-join (`hadamardBil`) matches full
    recomputation on ticks `0..3`, including retraction of key `0` at tick `2`
    (which reduces join multiplicity of key `0` from `2` back to `0`). -/
theorem witness_memoBilinearRun_parity :
    let Q := ZBil.hadamardBil Nat
    let da := diffD sampleStreamA
    let db := diffD sampleStreamB
    zsetEq4 (memoBilinearRun Q da db 0).1.accOut (ZSet.mul (sampleStreamA 0) (sampleStreamB 0)) = true ∧
    zsetEq4 (memoBilinearRun Q da db 1).1.accOut (ZSet.mul (sampleStreamA 1) (sampleStreamB 1)) = true ∧
    zsetEq4 (memoBilinearRun Q da db 2).1.accOut (ZSet.mul (sampleStreamA 2) (sampleStreamB 2)) = true ∧
    zsetEq4 (memoBilinearRun Q da db 3).1.accOut (ZSet.mul (sampleStreamA 3) (sampleStreamB 3)) = true ∧
    (memoBilinearRun Q da db 2).1.accOut 0 = 0 ∧
    (memoBilinearRun Q da db 2).1.accOut 1 = 6 ∧
    (memoBilinearRun Q da db 2).1.accOut 2 = 2 := by
  decide

/-- Witness 4: Dirty-cone cutoff at idle tick `t = 3` emits identically zero delta. -/
theorem witness_dirty_cone_zero_delta :
    let Q := ZBil.hadamardBil Nat
    let da := diffD sampleStreamA
    let db := diffD sampleStreamB
    zsetEq4 (memoBilinearRun Q da db 3).2 ZSet.zero = true := by
  decide

end ConcreteWitnesses

/-! ## Part 6: Negative Counterexample Theorems (Soundness Boundaries) -/

section NegativeCounterexamples

/-- Counterexample stream: constant singleton `{0 ↦ 1}` at every tick. -/
def unitConstStream : ZStream Nat := fun _ k => if k = 0 then 1 else 0

/-- Buggy bilinear incremental formula that drops the `Δa · Δb` cross term. -/
def buggyBilNoCross {A B C : Type} (Q : ZBil A B C)
    (da : ZStream A) (db : ZStream B) : ZStream C :=
  ZStream.add
    (lift2 Q.apply (zDelay (integI da)) db)
    (lift2 Q.apply da (zDelay (integI db)))

/-- **Negative Counterexample 1:** Omitting the `Δa · Δb` cross term breaks
    bilinear incremental exactness (at `t = 0`, `buggyBilNoCross` emits `0`
    instead of `1`). -/
theorem neg_bilinear_no_cross_unsound :
    integI (buggyBilNoCross (ZBil.hadamardBil Nat)
              (diffD unitConstStream) (diffD unitConstStream)) ≠
      lift2 (ZBil.hadamardBil Nat).apply unitConstStream unitConstStream := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  simp [integI, buggyBilNoCross, lift2, ZBil.hadamardBil, unitConstStream] at h0

/-- Buggy bilinear incremental formula that uses BOTH updated integrated states
    (`I(da) ⋈ db + da ⋈ I(db)`), double-counting `Δa · Δb`. -/
def buggyBilDoubleCross {A B C : Type} (Q : ZBil A B C)
    (da : ZStream A) (db : ZStream B) : ZStream C :=
  ZStream.add
    (lift2 Q.apply (integI da) db)
    (lift2 Q.apply da (integI db))

/-- **Negative Counterexample 2:** Double-counting `Δa · Δb` (failing to use
    AltNeu's delayed `z⁻¹(I db)` on one side) breaks bilinear exactness
    (at `t = 0`, yields `2` instead of `1`). -/
theorem neg_bilinear_double_cross_unsound :
    integI (buggyBilDoubleCross (ZBil.hadamardBil Nat)
              (diffD unitConstStream) (diffD unitConstStream)) ≠
      lift2 (ZBil.hadamardBil Nat).apply unitConstStream unitConstStream := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  simp [integI, buggyBilDoubleCross, lift2, ZBil.hadamardBil, unitConstStream] at h0

/-- Corrupted delay operator initialized with stale non-zero `@memoized` cache `init`. -/
def buggyDelayStaleInit {K : Type} (init : ZSet K) (s : ZStream K) : ZStream K
  | 0 => init
  | t + 1 => s t

def buggyDiffStaleInit {K : Type} (init : ZSet K) (s : ZStream K) : ZStream K :=
  ZStream.sub s (buggyDelayStaleInit init s)

/-- **Negative Counterexample 3:** A non-zero initial `@memoized` delay cache
    breaks `I(D(s)) = s`. -/
theorem neg_stale_init_breaks_inverse :
    let stale : ZSet Nat := fun k => if k = 0 then 1 else 0
    integI (buggyDiffStaleInit stale unitConstStream) ≠ unitConstStream := by
  intro stale h
  have h0 := congrFun (congrFun h 0) 0
  simp [integI, buggyDiffStaleInit, buggyDelayStaleInit, unitConstStream, stale] at h0

/-- Buggy differentiation that drops the `t = 0` impulse (`D₀ s 0 = 0`). -/
def buggyDiffDropZero {K : Type} (s : ZStream K) : ZStream K
  | 0 => ZSet.zero
  | t + 1 => ZSet.sub (s (t + 1)) (s t)

/-- **Negative Counterexample 4:** Dropping the `t = 0` impulse breaks `I(D(s)) = s`. -/
theorem neg_drop_zero_impulse_breaks_inverse :
    integI (buggyDiffDropZero unitConstStream) ≠ unitConstStream := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  simp [integI, buggyDiffDropZero, unitConstStream] at h0

/-- Non-linear quadratic Z-set operator `sq(a)(k) = a(k) * a(k)`. -/
def quadraticOp (a : ZSet Nat) : ZSet Nat := fun k => a k * a k

/-- Stream with impulse `+1` at `t = 0` and `+1` at `t = 1`. -/
def twoImpulseStream : ZStream Nat
  | 0 => fun k => if k = 0 then 1 else 0
  | 1 => fun k => if k = 0 then 1 else 0
  | _ => ZSet.zero

/-- **Negative Counterexample 5:** Non-linear queries cannot be incrementalized
    statelessly (`inc1 (lift1 sq) ≠ lift1 sq`): at `t = 1`, `sq(2) - sq(1) = 3 ≠ 1 = sq(1)`. -/
theorem neg_nonlinear_query_not_self_incremental :
    inc1 (lift1 quadraticOp) twoImpulseStream ≠ lift1 quadraticOp twoImpulseStream := by
  intro h
  have h1 := congrFun (congrFun h 1) 0
  simp [inc1, diffD, integI, lift1, quadraticOp, twoImpulseStream] at h1

/-- Linear at every tick `t`, but time-varying: `Q_t(s)(k) = (t + 1) * s(k)`. -/
def timeVaryingLinearOp (s : ZStream Nat) : ZStream Nat :=
  fun t k => Int.ofNat (t + 1) * s t k

/-- **Negative Counterexample 6:** A linear but non-time-invariant operator
    violates `inc1 Q = Q`: at `t = 1` on a single impulse at `t = 0`,
    `Q(I(ds))(1) - Q(I(ds))(0) = 2 - 1 = 1 ≠ 0 = Q(ds)(1)`. -/
theorem neg_non_time_invariant_not_self_incremental :
    let singleImpulse : ZStream Nat := fun t k => if t = 0 ∧ k = 0 then 1 else 0
    inc1 timeVaryingLinearOp singleImpulse ≠ timeVaryingLinearOp singleImpulse := by
  intro singleImpulse h
  have h1 := congrFun (congrFun h 1) 0
  simp [inc1, diffD, integI, timeVaryingLinearOp, singleImpulse] at h1

end NegativeCounterexamples

end ZedVerify.W91.DbspZSetIncrementalDiffCorrectSound
