/-
  Wave 87 — Formal Zero-Trust Lean 4.36 Soundness Proof (`w87_lean_08_dbsp_delay_diff`)
  Repository: ZedPL/zedc
  Module: verify/lean/DbspDelayIntegrationDifferentiationSound.lean

  DBSP Z-Set Delay `z⁻¹`, Differentiation `D`, and Integration `I` Inverse
  Identity `I(D(s)) = s` Soundness:
  Formalizes and machine-proves the complete stream-algebraic foundation of
  DBSP (Database Stream Processor) incremental view maintenance over Z-sets:

    1. Abelian Group of Z-Sets (`ZSet K := K → Int`) & Pointwise Streams
       (`ZStream K := Nat → ZSet K`):
         - Complete Abelian group laws (`add`, `neg`, `sub`, `zero`, `smul`,
           `singleton`) for both `ZSet` and `ZStream`.
    2. Stream Operator Semantics:
         - Causality (`Causal`), strict causality (`StrictlyCausal`),
           time-invariance (`TimeInvariant`), and linearity (`StreamLinear`).
         - Composition closure theorems and unique fixed-point theorem for
           strictly causal feedback loops (`strictlyCausal_unique_fixpoint`).
    3. Delay Operator `z⁻¹` (`zDelay`) & `n`-Step Delay `z⁻ⁿ` (`zDelayN`):
         - Strict causality, causality, time-invariance, linearity, injectivity,
           and additive composition `zDelayN m (zDelayN n s) = zDelayN (m + n) s`.
    4. Differentiation `D = id - z⁻¹` & Integration `I`:
         - Exact feedback characterization `I s = s + z⁻¹(I s)` and uniqueness
           of `I` as the unique solution to `y = s + z⁻¹(y)`.
         - Equivalence of recursive `I` with explicit prefix summation `prefixSum`.
         - Causality, time-invariance, linearity, and commutation with `zDelay`.
    5. Fundamental Inverse Identities & DBSP Incrementalization:
         - Left inverse `I (D s) = s` and right inverse `D (I s) = s`.
         - Bijectivity of `D` and `I`.
         - Higher-order `n`-fold inverse laws `Iⁿ (Dⁿ s) = s` and `Dⁿ (Iⁿ s) = s`.
         - Incremental operator `incOp Q = D ∘ Q ∘ I`:
           * Master incrementalization soundness `I (incOp Q (D s)) = Q s`.
           * DBSP chain rule `incOp (Q₁ ∘ Q₂) = incOp Q₁ ∘ incOp Q₂`.
           * Zero-cost LTI theorem: for any linear time-invariant `Q`,
             `incOp Q = Q`.
           * Bilinear product rule & AltNeu incrementalization soundness.
    6. Finite-State Streaming Machine Simulation (`delayStep`, `diffStep`, `integStep`):
         - Proves that O(1)-state tick-by-tick state machines exactly simulate
           `zDelay`, `D`, `I`, and the round-trip pipeline `I ∘ D = id`.
    7. Five Concrete Negative-Control Refutation Theorems:
         - Non-zero initial delay state breaks `I (D s) = s`.
         - Dropping the `t = 0` impulse (`D₀ s 0 = 0`) breaks `I (D s) = s`.
         - Using a 2-step delay `z⁻²` in `D` breaks `I (D₂ s) = s`.
         - A linear non-time-invariant operator violates `incOp Q = Q`.
         - Dropping the `Δa · Δb` cross term breaks bilinear IVM soundness.

  Zero external imports beyond Lean 4 core `Init`, zero `sorry`, zero `axiom`,
  zero `admit`, zero `unsafe`, zero `implemented_by`, zero `native_decide`.
-/

namespace ZedVerify.DbspDelayIntegrationDifferentiationSound

/-! ## Part 1: Z-Set and Z-Stream Abelian Group Algebra -/

/-- A Z-set maps each key in `K` to an integer multiplicity (weight). -/
abbrev ZSet (K : Type) : Type := K → Int

namespace ZSet

def zero {K : Type} : ZSet K := fun _ => 0

def add {K : Type} (a b : ZSet K) : ZSet K := fun k => a k + b k

def neg {K : Type} (a : ZSet K) : ZSet K := fun k => -a k

def sub {K : Type} (a b : ZSet K) : ZSet K := fun k => a k - b k

def smul {K : Type} (c : Int) (a : ZSet K) : ZSet K := fun k => c * a k

def singleton {K : Type} [DecidableEq K] (k0 : K) (w : Int) : ZSet K :=
  fun k => if k = k0 then w else 0

@[simp] theorem zero_apply {K : Type} (k : K) : zero k = 0 := rfl
@[simp] theorem add_apply {K : Type} (a b : ZSet K) (k : K) : add a b k = a k + b k := rfl
@[simp] theorem neg_apply {K : Type} (a : ZSet K) (k : K) : neg a k = -a k := rfl
@[simp] theorem sub_apply {K : Type} (a b : ZSet K) (k : K) : sub a b k = a k - b k := rfl
@[simp] theorem smul_apply {K : Type} (c : Int) (a : ZSet K) (k : K) : smul c a k = c * a k := rfl

theorem add_assoc {K : Type} (a b c : ZSet K) : add (add a b) c = add a (add b c) := by
  funext k; exact Int.add_assoc (a k) (b k) (c k)

theorem add_comm {K : Type} (a b : ZSet K) : add a b = add b a := by
  funext k; exact Int.add_comm (a k) (b k)

@[simp] theorem zero_add {K : Type} (a : ZSet K) : add zero a = a := by
  funext k; exact Int.zero_add (a k)

@[simp] theorem add_zero {K : Type} (a : ZSet K) : add a zero = a := by
  funext k; exact Int.add_zero (a k)

@[simp] theorem add_neg {K : Type} (a : ZSet K) : add a (neg a) = zero := by
  funext k; exact Int.add_right_neg (a k)

@[simp] theorem neg_add {K : Type} (a : ZSet K) : add (neg a) a = zero := by
  funext k; exact Int.add_left_neg (a k)

@[simp] theorem neg_zero {K : Type} : neg (zero : ZSet K) = zero := by
  funext k; exact Int.neg_zero

@[simp] theorem neg_neg {K : Type} (a : ZSet K) : neg (neg a) = a := by
  funext k; exact Int.neg_neg (a k)

theorem sub_eq_add_neg {K : Type} (a b : ZSet K) : sub a b = add a (neg b) := by
  funext k; exact Int.sub_eq_add_neg

@[simp] theorem sub_zero {K : Type} (a : ZSet K) : sub a zero = a := by
  funext k; exact Int.sub_zero (a k)

@[simp] theorem zero_sub {K : Type} (a : ZSet K) : sub zero a = neg a := by
  funext k; exact Int.zero_sub (a k)

@[simp] theorem sub_self {K : Type} (a : ZSet K) : sub a a = zero := by
  funext k; exact Int.sub_self (a k)

@[simp] theorem add_sub_cancel_left {K : Type} (a b : ZSet K) :
    sub (add a b) a = b := by
  funext k; change a k + b k - a k = b k; omega

@[simp] theorem add_sub_cancel_right {K : Type} (a b : ZSet K) :
    sub (add a b) b = a := by
  funext k; change a k + b k - b k = a k; omega

@[simp] theorem sub_add_cancel {K : Type} (a b : ZSet K) :
    add (sub a b) b = a := by
  funext k; change a k - b k + b k = a k; omega

@[simp] theorem add_sub_cancel_alt {K : Type} (a b : ZSet K) :
    add b (sub a b) = a := by
  funext k; change b k + (a k - b k) = a k; omega

theorem sub_add_distrib {K : Type} (a b c d : ZSet K) :
    sub (add a b) (add c d) = add (sub a c) (sub b d) := by
  funext k; change (a k + b k) - (c k + d k) = (a k - c k) + (b k - d k); omega

theorem neg_add_distrib {K : Type} (a b : ZSet K) :
    neg (add a b) = add (neg a) (neg b) := by
  funext k; change -(a k + b k) = -a k + -b k; omega

theorem smul_add {K : Type} (c : Int) (a b : ZSet K) :
    smul c (add a b) = add (smul c a) (smul c b) := by
  funext k; exact Int.mul_add c (a k) (b k)

theorem smul_zero {K : Type} (c : Int) : smul c (zero : ZSet K) = zero := by
  funext k; exact Int.mul_zero c

end ZSet

/-- An infinite discrete-time stream of Z-sets indexed by `t : Nat`. -/
abbrev ZStream (K : Type) : Type := Nat → ZSet K

namespace ZStream

def zero {K : Type} : ZStream K := fun _ => ZSet.zero

def add {K : Type} (s1 s2 : ZStream K) : ZStream K := fun t => ZSet.add (s1 t) (s2 t)

def neg {K : Type} (s : ZStream K) : ZStream K := fun t => ZSet.neg (s t)

def sub {K : Type} (s1 s2 : ZStream K) : ZStream K := fun t => ZSet.sub (s1 t) (s2 t)

def smul {K : Type} (c : Int) (s : ZStream K) : ZStream K := fun t => ZSet.smul c (s t)

@[simp] theorem zero_apply {K : Type} (t : Nat) : (zero : ZStream K) t = ZSet.zero := rfl
@[simp] theorem add_apply {K : Type} (s1 s2 : ZStream K) (t : Nat) :
    add s1 s2 t = ZSet.add (s1 t) (s2 t) := rfl
@[simp] theorem neg_apply {K : Type} (s : ZStream K) (t : Nat) :
    neg s t = ZSet.neg (s t) := rfl
@[simp] theorem sub_apply {K : Type} (s1 s2 : ZStream K) (t : Nat) :
    sub s1 s2 t = ZSet.sub (s1 t) (s2 t) := rfl
@[simp] theorem smul_apply {K : Type} (c : Int) (s : ZStream K) (t : Nat) :
    smul c s t = ZSet.smul c (s t) := rfl

theorem add_assoc {K : Type} (a b c : ZStream K) : add (add a b) c = add a (add b c) := by
  funext t; exact ZSet.add_assoc (a t) (b t) (c t)

theorem add_comm {K : Type} (a b : ZStream K) : add a b = add b a := by
  funext t; exact ZSet.add_comm (a t) (b t)

@[simp] theorem zero_add {K : Type} (a : ZStream K) : add zero a = a := by
  funext t; exact ZSet.zero_add (a t)

@[simp] theorem add_zero {K : Type} (a : ZStream K) : add a zero = a := by
  funext t; exact ZSet.add_zero (a t)

@[simp] theorem add_neg {K : Type} (a : ZStream K) : add a (neg a) = zero := by
  funext t; exact ZSet.add_neg (a t)

@[simp] theorem neg_add {K : Type} (a : ZStream K) : add (neg a) a = zero := by
  funext t; exact ZSet.neg_add (a t)

@[simp] theorem sub_self {K : Type} (a : ZStream K) : sub a a = zero := by
  funext t; exact ZSet.sub_self (a t)

@[simp] theorem sub_add_cancel {K : Type} (a b : ZStream K) : add (sub a b) b = a := by
  funext t; exact ZSet.sub_add_cancel (a t) (b t)

@[simp] theorem add_sub_cancel_right {K : Type} (a b : ZStream K) : sub (add a b) b = a := by
  funext t; exact ZSet.add_sub_cancel_right (a t) (b t)

theorem sub_eq_add_neg {K : Type} (a b : ZStream K) : sub a b = add a (neg b) := by
  funext t; exact ZSet.sub_eq_add_neg (a t) (b t)

end ZStream

/-! ## Part 2: Delay Operator `z⁻¹`, Multi-Step Delay `z⁻ⁿ`, and Stream Properties -/

/-- DBSP unit delay operator `z⁻¹`: outputs `0` at `t = 0` and `s (t - 1)` at `t > 0`. -/
def zDelay {K : Type} (s : ZStream K) : ZStream K
  | 0 => ZSet.zero
  | t + 1 => s t

/-- Multi-step delay operator `z⁻ⁿ`: outputs `0` for `t < n` and `s (t - n)` for `t ≥ n`. -/
def zDelayN {K : Type} (n : Nat) (s : ZStream K) : ZStream K :=
  fun t => if t < n then ZSet.zero else s (t - n)

@[simp] theorem zDelay_zero_time {K : Type} (s : ZStream K) :
    zDelay s 0 = ZSet.zero := rfl

@[simp] theorem zDelay_succ_time {K : Type} (s : ZStream K) (t : Nat) :
    zDelay s (t + 1) = s t := rfl

/-- A stream operator is causal if output at `t` depends only on inputs at `i ≤ t`. -/
def Causal {K : Type} (op : ZStream K → ZStream K) : Prop :=
  ∀ (s1 s2 : ZStream K) (t : Nat), (∀ i, i ≤ t → s1 i = s2 i) → op s1 t = op s2 t

/-- A stream operator is strictly causal if output at `t` depends only on inputs at `i < t`. -/
def StrictlyCausal {K : Type} (op : ZStream K → ZStream K) : Prop :=
  ∀ (s1 s2 : ZStream K) (t : Nat), (∀ i, i < t → s1 i = s2 i) → op s1 t = op s2 t

/-- A stream operator is time-invariant (TI) if it commutes with `zDelay`. -/
def TimeInvariant {K : Type} (op : ZStream K → ZStream K) : Prop :=
  ∀ (s : ZStream K), op (zDelay s) = zDelay (op s)

/-- A stream operator is additive (group homomorphism / linear over `ℤ`). -/
def StreamLinear {K : Type} (op : ZStream K → ZStream K) : Prop :=
  ∀ (s1 s2 : ZStream K), op (ZStream.add s1 s2) = ZStream.add (op s1) (op s2)

/-- A lifted Z-set operator is linear if it preserves Z-set addition. -/
def ZSetLinear {K : Type} (f : ZSet K → ZSet K) : Prop :=
  ∀ (a b : ZSet K), f (ZSet.add a b) = ZSet.add (f a) (f b)

/-- Pointwise lifting of a Z-set operator to a stream operator (`↑f`). -/
def liftZSetOp {K : Type} (f : ZSet K → ZSet K) (s : ZStream K) : ZStream K :=
  fun t => f (s t)

theorem strictlyCausal_implies_causal {K : Type} {op : ZStream K → ZStream K}
    (h : StrictlyCausal op) : Causal op := by
  intro s1 s2 t hEq
  exact h s1 s2 t (fun i hi => hEq i (Nat.le_of_lt hi))

theorem causal_comp {K : Type} {f g : ZStream K → ZStream K}
    (hf : Causal f) (hg : Causal g) : Causal (fun s => f (g s)) := by
  intro s1 s2 t hEq
  exact hf (g s1) (g s2) t (fun i hi => hg s1 s2 i (fun j hj => hEq j (Nat.le_trans hj hi)))

theorem strictlyCausal_comp_causal {K : Type} {f g : ZStream K → ZStream K}
    (hf : StrictlyCausal f) (hg : Causal g) : StrictlyCausal (fun s => f (g s)) := by
  intro s1 s2 t hEq
  exact hf (g s1) (g s2) t (fun i hi => hg s1 s2 i (fun j hj => hEq j (Nat.lt_of_le_of_lt hj hi)))

theorem causal_comp_strictlyCausal {K : Type} {f g : ZStream K → ZStream K}
    (hf : Causal f) (hg : StrictlyCausal g) : StrictlyCausal (fun s => f (g s)) := by
  intro s1 s2 t hEq
  exact hf (g s1) (g s2) t (fun i hi => hg s1 s2 i (fun j hj => hEq j (Nat.lt_of_lt_of_le hj hi)))

theorem timeInvariant_comp {K : Type} {f g : ZStream K → ZStream K}
    (hf : TimeInvariant f) (hg : TimeInvariant g) : TimeInvariant (fun s => f (g s)) := by
  intro s
  dsimp only
  rw [hg s, hf (g s)]

theorem streamLinear_comp {K : Type} {f g : ZStream K → ZStream K}
    (hf : StreamLinear f) (hg : StreamLinear g) : StreamLinear (fun s => f (g s)) := by
  intro s1 s2
  dsimp only
  rw [hg s1 s2, hf (g s1) (g s2)]

theorem streamLinear_preserves_zero {K : Type} {op : ZStream K → ZStream K}
    (hlin : StreamLinear op) : op ZStream.zero = ZStream.zero := by
  have h : op ZStream.zero = ZStream.add (op ZStream.zero) (op ZStream.zero) := by
    have h0 := hlin ZStream.zero ZStream.zero
    simpa [ZStream.zero_add] using h0
  funext t k
  have hk := congrFun (congrFun h t) k
  simp only [ZStream.add, ZSet.add] at hk
  simp only [ZStream.zero, ZSet.zero]
  omega

theorem streamLinear_preserves_neg {K : Type} {op : ZStream K → ZStream K}
    (hlin : StreamLinear op) (s : ZStream K) :
    op (ZStream.neg s) = ZStream.neg (op s) := by
  have hsum : ZStream.add (op s) (op (ZStream.neg s)) = ZStream.zero := by
    rw [← hlin s (ZStream.neg s), ZStream.add_neg, streamLinear_preserves_zero hlin]
  funext t k
  have hk := congrFun (congrFun hsum t) k
  simp only [ZStream.add, ZSet.add, ZStream.zero, ZSet.zero] at hk
  simp only [ZStream.neg, ZSet.neg]
  omega

theorem streamLinear_preserves_sub {K : Type} {op : ZStream K → ZStream K}
    (hlin : StreamLinear op) (s1 s2 : ZStream K) :
    op (ZStream.sub s1 s2) = ZStream.sub (op s1) (op s2) := by
  rw [ZStream.sub_eq_add_neg, hlin, streamLinear_preserves_neg hlin, ← ZStream.sub_eq_add_neg]

theorem zsetLinear_preserves_zero {K : Type} {f : ZSet K → ZSet K}
    (hlin : ZSetLinear f) : f ZSet.zero = ZSet.zero := by
  have h : f ZSet.zero = ZSet.add (f ZSet.zero) (f ZSet.zero) := by
    have h0 := hlin ZSet.zero ZSet.zero
    simpa [ZSet.zero_add] using h0
  funext k
  have hk := congrFun h k
  simp only [ZSet.add] at hk
  simp only [ZSet.zero]
  omega

theorem liftZSetOp_causal {K : Type} (f : ZSet K → ZSet K) : Causal (liftZSetOp f) := by
  intro s1 s2 t hEq
  simp only [liftZSetOp, hEq t (Nat.le_refl t)]

theorem liftZSetOp_linear {K : Type} {f : ZSet K → ZSet K} (hlin : ZSetLinear f) :
    StreamLinear (liftZSetOp f) := by
  intro s1 s2
  funext t
  exact hlin (s1 t) (s2 t)

theorem liftZSetOp_timeInvariant {K : Type} {f : ZSet K → ZSet K}
    (hzero : f ZSet.zero = ZSet.zero) : TimeInvariant (liftZSetOp f) := by
  intro s
  funext t
  cases t with
  | zero => exact hzero
  | succ t' => rfl

/-- Unique fixed-point theorem for strictly causal stream operators (Banach-style
    discrete induction in DBSP). -/
theorem strictlyCausal_unique_fixpoint {K : Type} {F : ZStream K → ZStream K}
    (hsc : StrictlyCausal F) {s1 s2 : ZStream K}
    (h1 : F s1 = s1) (h2 : F s2 = s2) : s1 = s2 := by
  have hPrefix : ∀ n t, t < n → s1 t = s2 t := by
    intro n
    induction n with
    | zero => intro t ht; exact False.elim (Nat.not_lt_zero t ht)
    | succ n ih =>
      intro t ht
      have hEq : F s1 t = F s2 t := hsc s1 s2 t (fun i hi => ih i (Nat.lt_of_lt_of_le hi (Nat.le_of_lt_succ ht)))
      rw [h1, h2] at hEq
      exact hEq
  funext t
  exact hPrefix (t + 1) t (Nat.lt_succ_self t)

/-! ### Properties of `zDelay` and `zDelayN` -/

theorem zDelay_strictlyCausal {K : Type} : StrictlyCausal (@zDelay K) := by
  intro s1 s2 t hEq
  cases t with
  | zero => rfl
  | succ t' => exact hEq t' (Nat.lt_succ_self t')

theorem zDelay_causal {K : Type} : Causal (@zDelay K) :=
  strictlyCausal_implies_causal zDelay_strictlyCausal

theorem zDelay_timeInvariant {K : Type} : TimeInvariant (@zDelay K) := by
  intro s; rfl

theorem zDelay_linear {K : Type} : StreamLinear (@zDelay K) := by
  intro s1 s2
  funext t
  cases t with
  | zero => simp [zDelay, ZStream.add]
  | succ t' => rfl

theorem zDelay_zero {K : Type} : zDelay (ZStream.zero : ZStream K) = ZStream.zero :=
  streamLinear_preserves_zero zDelay_linear

theorem zDelay_neg {K : Type} (s : ZStream K) : zDelay (ZStream.neg s) = ZStream.neg (zDelay s) :=
  streamLinear_preserves_neg zDelay_linear s

theorem zDelay_sub {K : Type} (s1 s2 : ZStream K) :
    zDelay (ZStream.sub s1 s2) = ZStream.sub (zDelay s1) (zDelay s2) :=
  streamLinear_preserves_sub zDelay_linear s1 s2

theorem zDelay_injective {K : Type} {s1 s2 : ZStream K}
    (h : zDelay s1 = zDelay s2) : s1 = s2 := by
  funext t
  have ht := congrFun h (t + 1)
  simpa [zDelay] using ht

theorem zDelayN_zero {K : Type} (s : ZStream K) : zDelayN 0 s = s := by
  funext t
  simp [zDelayN]

theorem zDelayN_one {K : Type} (s : ZStream K) : zDelayN 1 s = zDelay s := by
  funext t
  cases t with
  | zero => simp [zDelayN, zDelay]
  | succ t' => simp [zDelayN, zDelay]

theorem zDelayN_succ {K : Type} (n : Nat) (s : ZStream K) :
    zDelayN (n + 1) s = zDelay (zDelayN n s) := by
  funext t
  cases t with
  | zero => simp [zDelayN, zDelay]
  | succ t' =>
    simp only [zDelayN, zDelay]
    by_cases h : t' < n
    · have h' : t' + 1 < n + 1 := Nat.succ_lt_succ h
      simp [h, h']
    · have h' : ¬ (t' + 1 < n + 1) := fun hc => h (Nat.lt_of_succ_lt_succ hc)
      simp [h, h']

theorem zDelayN_add {K : Type} (m n : Nat) (s : ZStream K) :
    zDelayN m (zDelayN n s) = zDelayN (m + n) s := by
  funext t
  simp only [zDelayN]
  by_cases h1 : t < m
  · have h2 : t < m + n := Nat.lt_of_lt_of_le h1 (Nat.le_add_right m n)
    simp [h1, h2]
  · by_cases h2 : t - m < n
    · have h3 : t < m + n := by omega
      simp [h1, h2, h3]
    · have h3 : ¬ (t < m + n) := by omega
      have hsub : t - m - n = t - (m + n) := Nat.sub_sub t m n
      simp [h1, h2, h3, hsub]

theorem zDelayN_linear {K : Type} (n : Nat) : StreamLinear (@zDelayN K n) := by
  induction n with
  | zero =>
    intro s1 s2
    simp [zDelayN_zero]
  | succ n ih =>
    intro s1 s2
    rw [zDelayN_succ, zDelayN_succ, zDelayN_succ, ih, zDelay_linear]

theorem zDelayN_timeInvariant {K : Type} (n : Nat) : TimeInvariant (@zDelayN K n) := by
  intro s
  rw [← zDelayN_one (zDelayN n s), ← zDelayN_one s, zDelayN_add, zDelayN_add, Nat.add_comm]

/-! ## Part 3: Differentiation `D` and Integration `I` -/

/-- DBSP stream differentiation operator `D = id - z⁻¹`.
    At `t = 0`: `D s 0 = s 0`.
    At `t + 1`: `D s (t + 1) = s (t + 1) - s t`. -/
def D {K : Type} (s : ZStream K) : ZStream K :=
  ZStream.sub s (zDelay s)

@[simp] theorem D_zero_time {K : Type} (s : ZStream K) : D s 0 = s 0 := by
  simp [D, ZStream.sub, zDelay]

@[simp] theorem D_succ_time {K : Type} (s : ZStream K) (t : Nat) :
    D s (t + 1) = ZSet.sub (s (t + 1)) (s t) := rfl

/-- DBSP stream integration operator `I`: running cumulative Z-set sum.
    At `t = 0`: `I s 0 = s 0`.
    At `t + 1`: `I s (t + 1) = I s t + s (t + 1)`. -/
def I {K : Type} (s : ZStream K) : ZStream K
  | 0 => s 0
  | t + 1 => ZSet.add (I s t) (s (t + 1))

@[simp] theorem I_zero_time {K : Type} (s : ZStream K) : I s 0 = s 0 := rfl

@[simp] theorem I_succ_time {K : Type} (s : ZStream K) (t : Nat) :
    I s (t + 1) = ZSet.add (I s t) (s (t + 1)) := rfl

/-- Explicit finite prefix summation `∑_{i=0}^{t} s(i)`. -/
def prefixSum {K : Type} (s : ZStream K) : Nat → ZSet K
  | 0 => s 0
  | t + 1 => ZSet.add (prefixSum s t) (s (t + 1))

theorem I_eq_prefixSum {K : Type} (s : ZStream K) (t : Nat) :
    I s t = prefixSum s t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [I, prefixSum, ih]

/-- DBSP feedback equation for integration: `I(s) = s + z⁻¹(I(s))`. -/
theorem I_feedback_eq {K : Type} (s : ZStream K) :
    I s = ZStream.add s (zDelay (I s)) := by
  funext t
  cases t with
  | zero => simp [I, ZStream.add, zDelay]
  | succ t' =>
    simp only [I, ZStream.add, zDelay]
    exact ZSet.add_comm (I s t') (s (t' + 1))

/-- The feedback step map `y ↦ s + z⁻¹(y)` is strictly causal. -/
theorem feedback_step_strictlyCausal {K : Type} (s : ZStream K) :
    StrictlyCausal (fun y => ZStream.add s (zDelay y)) := by
  intro y1 y2 t hEq
  cases t with
  | zero => rfl
  | succ t' =>
    simp only [ZStream.add, zDelay]
    rw [hEq t' (Nat.lt_succ_self t')]

/-- Uniqueness theorem: `I(s)` is the UNIQUE stream satisfying `y = s + z⁻¹(y)`. -/
theorem I_unique_feedback {K : Type} (s y : ZStream K)
    (hy : y = ZStream.add s (zDelay y)) : y = I s := by
  exact strictlyCausal_unique_fixpoint (feedback_step_strictlyCausal s) hy.symm (I_feedback_eq s).symm

/-! ### Operator Properties of `D` and `I` -/

theorem D_causal {K : Type} : Causal (@D K) := by
  intro s1 s2 t hEq
  cases t with
  | zero =>
    simp only [D_zero_time]
    exact hEq 0 (Nat.le_refl 0)
  | succ t' =>
    simp only [D_succ_time]
    rw [hEq (t' + 1) (Nat.le_refl _), hEq t' (Nat.le_succ t')]

theorem D_linear {K : Type} : StreamLinear (@D K) := by
  intro s1 s2
  funext t
  simp only [D, ZStream.sub, ZStream.add]
  rw [zDelay_linear s1 s2]
  exact ZSet.sub_add_distrib (s1 t) (s2 t) (zDelay s1 t) (zDelay s2 t)

theorem D_timeInvariant {K : Type} : TimeInvariant (@D K) := by
  intro s
  unfold D
  rw [zDelay_sub]

theorem D_zero {K : Type} : D (ZStream.zero : ZStream K) = ZStream.zero :=
  streamLinear_preserves_zero D_linear

theorem D_neg {K : Type} (s : ZStream K) : D (ZStream.neg s) = ZStream.neg (D s) :=
  streamLinear_preserves_neg D_linear s

theorem D_sub {K : Type} (s1 s2 : ZStream K) :
    D (ZStream.sub s1 s2) = ZStream.sub (D s1) (D s2) :=
  streamLinear_preserves_sub D_linear s1 s2

theorem I_causal {K : Type} : Causal (@I K) := by
  intro s1 s2 t hEq
  induction t with
  | zero => exact hEq 0 (Nat.le_refl 0)
  | succ t' ih =>
    simp only [I_succ_time]
    rw [ih (fun i hi => hEq i (Nat.le_trans hi (Nat.le_succ t'))), hEq (t' + 1) (Nat.le_refl _)]

theorem I_linear {K : Type} : StreamLinear (@I K) := by
  intro s1 s2
  funext t
  induction t with
  | zero => rfl
  | succ t' ih =>
    simp only [I_succ_time, ZStream.add] at ih ⊢
    rw [ih]
    funext k
    simp only [ZSet.add]
    omega

theorem I_timeInvariant {K : Type} : TimeInvariant (@I K) := by
  intro s
  funext t
  induction t with
  | zero => rfl
  | succ t' ih =>
    cases t' with
    | zero =>
      simp [I, zDelay]
    | succ t'' =>
      simp only [I_succ_time, zDelay_succ_time] at ih ⊢
      rw [ih]

theorem I_zero {K : Type} : I (ZStream.zero : ZStream K) = ZStream.zero :=
  streamLinear_preserves_zero I_linear

theorem I_neg {K : Type} (s : ZStream K) : I (ZStream.neg s) = ZStream.neg (I s) :=
  streamLinear_preserves_neg I_linear s

theorem I_sub {K : Type} (s1 s2 : ZStream K) :
    I (ZStream.sub s1 s2) = ZStream.sub (I s1) (I s2) :=
  streamLinear_preserves_sub I_linear s1 s2

theorem D_comm_zDelay {K : Type} (s : ZStream K) : D (zDelay s) = zDelay (D s) :=
  D_timeInvariant s

theorem I_comm_zDelay {K : Type} (s : ZStream K) : I (zDelay s) = zDelay (I s) :=
  I_timeInvariant s

/-! ## Part 4: Fundamental Inverse Identities `I(D(s)) = s` and `D(I(s)) = s` -/

/-- **Fundamental Theorem 1 (Left Inverse)**:
    Integrating the differentiation of any Z-set stream recovers the exact
    original stream at every timestamp and every key: `I (D s) = s`. -/
theorem I_D_eq_id {K : Type} (s : ZStream K) : I (D s) = s := by
  funext t
  induction t with
  | zero => exact D_zero_time s
  | succ t' ih =>
    simp only [I_succ_time, ih, D_succ_time]
    exact ZSet.add_sub_cancel_alt (s (t' + 1)) (s t')

/-- Alternative algebraic proof of `I (D s) = s` via feedback uniqueness:
    since `s = D s + z⁻¹(s)`, uniqueness of the feedback fixed point immediately
    forces `s = I (D s)`. -/
theorem I_D_eq_id_via_feedback {K : Type} (s : ZStream K) : I (D s) = s := by
  have hs : s = ZStream.add (D s) (zDelay s) := by
    unfold D
    exact (ZStream.sub_add_cancel s (zDelay s)).symm
  exact (I_unique_feedback (D s) s hs).symm

/-- **Fundamental Theorem 2 (Right Inverse)**:
    Differentiating the integration of any Z-set stream recovers the exact
    original delta stream at every timestamp and every key: `D (I s) = s`. -/
theorem D_I_eq_id {K : Type} (s : ZStream K) : D (I s) = s := by
  unfold D
  have hfb := I_feedback_eq s
  calc
    ZStream.sub (I s) (zDelay (I s))
      = ZStream.sub (ZStream.add s (zDelay (I s))) (zDelay (I s)) := by rw [← hfb]
    _ = s := ZStream.add_sub_cancel_right s (zDelay (I s))

theorem D_injective {K : Type} {s1 s2 : ZStream K} (h : D s1 = D s2) : s1 = s2 := by
  calc
    s1 = I (D s1) := (I_D_eq_id s1).symm
    _  = I (D s2) := by rw [h]
    _  = s2       := I_D_eq_id s2

theorem D_surjective {K : Type} (ds : ZStream K) : ∃ s, D s = ds :=
  ⟨I ds, D_I_eq_id ds⟩

theorem I_injective {K : Type} {s1 s2 : ZStream K} (h : I s1 = I s2) : s1 = s2 := by
  calc
    s1 = D (I s1) := (D_I_eq_id s1).symm
    _  = D (I s2) := by rw [h]
    _  = s2       := D_I_eq_id s2

theorem I_surjective {K : Type} (s : ZStream K) : ∃ ds, I ds = s :=
  ⟨D s, I_D_eq_id s⟩

/-- `n`-fold iteration of a stream operator. -/
def iterOp {K : Type} : Nat → (ZStream K → ZStream K) → ZStream K → ZStream K
  | 0, _, s => s
  | n + 1, op, s => op (iterOp n op s)

theorem iterOp_comm_step {K : Type} (n : Nat) (op : ZStream K → ZStream K) (s : ZStream K) :
    iterOp n op (op s) = op (iterOp n op s) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterOp, ih]

/-- Higher-order left inverse: `Iⁿ (Dⁿ s) = s` for every order `n : Nat`. -/
theorem iter_I_D_eq_id {K : Type} (n : Nat) (s : ZStream K) :
    iterOp n I (iterOp n D s) = s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [iterOp]
    rw [← iterOp_comm_step n I (D (iterOp n D s)), I_D_eq_id, ih]

/-- Higher-order right inverse: `Dⁿ (Iⁿ s) = s` for every order `n : Nat`. -/
theorem iter_D_I_eq_id {K : Type} (n : Nat) (s : ZStream K) :
    iterOp n D (iterOp n I s) = s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [iterOp]
    rw [← iterOp_comm_step n D (I (iterOp n I s)), D_I_eq_id, ih]

/-! ## Part 5: DBSP Incrementalization `Q^Δ = D ∘ Q ∘ I`, Chain Rule, LTI & Bilinear IVM -/

/-- DBSP incremental version of a unary stream operator `Q`: `Q^Δ = D ∘ Q ∘ I`. -/
def incOp {K : Type} (Q : ZStream K → ZStream K) (ds : ZStream K) : ZStream K :=
  D (Q (I ds))

/-- **Master Incrementalization Soundness**:
    Applying `I ∘ Q^Δ ∘ D` to any stream `s` equals `Q s`. -/
theorem incOp_sound {K : Type} (Q : ZStream K → ZStream K) (s : ZStream K) :
    I (incOp Q (D s)) = Q s := by
  unfold incOp
  rw [I_D_eq_id, I_D_eq_id]

/-- Output delta equivalence: `Q^Δ (D s) = D (Q s)`. -/
theorem incOp_on_delta {K : Type} (Q : ZStream K → ZStream K) (s : ZStream K) :
    incOp Q (D s) = D (Q s) := by
  unfold incOp
  rw [I_D_eq_id]

/-- **DBSP Chain Rule**: `(Q₁ ∘ Q₂)^Δ = Q₁^Δ ∘ Q₂^Δ`. -/
theorem incOp_comp {K : Type} (Q1 Q2 : ZStream K → ZStream K) (ds : ZStream K) :
    incOp (fun s => Q1 (Q2 s)) ds = incOp Q1 (incOp Q2 ds) := by
  unfold incOp
  rw [I_D_eq_id]

/-- **Zero-Cost Incrementalization of LTI Operators (DBSP Theorem)**:
    For any linear and time-invariant stream operator `Q`, `Q^Δ = Q`. -/
theorem incOp_linear_ti_eq_self {K : Type} {Q : ZStream K → ZStream K}
    (hlin : StreamLinear Q) (hti : TimeInvariant Q) (ds : ZStream K) :
    incOp Q ds = Q ds := by
  unfold incOp D
  rw [← hti (I ds), ← streamLinear_preserves_sub hlin (I ds) (zDelay (I ds))]
  change Q (D (I ds)) = Q ds
  rw [D_I_eq_id]

/-- Corollary: every lifted linear Z-set operator is its own incremental form. -/
theorem incOp_liftZSetLinear_eq_self {K : Type} {f : ZSet K → ZSet K}
    (hlin : ZSetLinear f) (ds : ZStream K) :
    incOp (liftZSetOp f) ds = liftZSetOp f ds :=
  incOp_linear_ti_eq_self (liftZSetOp_linear hlin)
    (liftZSetOp_timeInvariant (zsetLinear_preserves_zero hlin)) ds

/-- Corollary: `zDelay`, `D`, and `I` are each their own incremental form. -/
theorem incOp_zDelay_eq_self {K : Type} (ds : ZStream K) : incOp zDelay ds = zDelay ds :=
  incOp_linear_ti_eq_self zDelay_linear zDelay_timeInvariant ds

theorem incOp_D_eq_self {K : Type} (ds : ZStream K) : incOp D ds = D ds :=
  incOp_linear_ti_eq_self D_linear D_timeInvariant ds

theorem incOp_I_eq_self {K : Type} (ds : ZStream K) : incOp I ds = I ds :=
  incOp_linear_ti_eq_self I_linear I_timeInvariant ds

/-- Bilinear Z-set operator (e.g., Z-set join / Cartesian product). -/
def ZSetBilinear {K : Type} (B : ZSet K → ZSet K → ZSet K) : Prop :=
  (∀ a1 a2 b, B (ZSet.add a1 a2) b = ZSet.add (B a1 b) (B a2 b)) ∧
  (∀ a b1 b2, B a (ZSet.add b1 b2) = ZSet.add (B a b1) (B a b2))

theorem zsetBilinear_zero_left {K : Type} {B : ZSet K → ZSet K → ZSet K}
    (hB : ZSetBilinear B) (b : ZSet K) : B ZSet.zero b = ZSet.zero :=
  zsetLinear_preserves_zero (f := fun a => B a b) (fun a1 a2 => hB.1 a1 a2 b)

theorem zsetBilinear_zero_right {K : Type} {B : ZSet K → ZSet K → ZSet K}
    (hB : ZSetBilinear B) (a : ZSet K) : B a ZSet.zero = ZSet.zero :=
  zsetLinear_preserves_zero (f := fun b => B a b) (fun b1 b2 => hB.2 a b1 b2)

/-- Pointwise lifted binary Z-set operator on streams. -/
def liftZSetOp2 {K : Type} (B : ZSet K → ZSet K → ZSet K)
    (s1 s2 : ZStream K) : ZStream K :=
  fun t => B (s1 t) (s2 t)

/-- Three-term incremental bilinear delta:
    `Δ(a · b) = Δa · z⁻¹(I(Δb)) + z⁻¹(I(Δa)) · Δb + Δa · Δb`. -/
def incBilinearThreeTerm {K : Type} (B : ZSet K → ZSet K → ZSet K)
    (da db : ZStream K) : ZStream K :=
  ZStream.add
    (ZStream.add
      (liftZSetOp2 B da (zDelay (I db)))
      (liftZSetOp2 B (zDelay (I da)) db))
    (liftZSetOp2 B da db)

/-- Two-term AltNeu incremental bilinear delta:
    `Δ(a · b) = Δa · z⁻¹(I(Δb)) + I(Δa) · Δb`. -/
def incBilinearAltNeu {K : Type} (B : ZSet K → ZSet K → ZSet K)
    (da db : ZStream K) : ZStream K :=
  ZStream.add
    (liftZSetOp2 B da (zDelay (I db)))
    (liftZSetOp2 B (I da) db)

/-- Exact equivalence of the 3-term and 2-term AltNeu bilinear delta formulas. -/
theorem incBilinearThreeTerm_eq_AltNeu {K : Type} {B : ZSet K → ZSet K → ZSet K}
    (hB : ZSetBilinear B) (da db : ZStream K) :
    incBilinearThreeTerm B da db = incBilinearAltNeu B da db := by
  funext t
  simp only [incBilinearThreeTerm, incBilinearAltNeu, ZStream.add, liftZSetOp2]
  rw [ZSet.add_assoc]
  have hfb : I da t = ZSet.add (zDelay (I da) t) (da t) := by
    have h := congrFun (I_feedback_eq da) t
    rw [h, ZStream.add_apply, ZSet.add_comm]
  rw [hfb, hB.1]

/-- **Bilinear Incrementalization Theorem**:
    `D (liftZSetOp2 B (I da) (I db)) = incBilinearAltNeu B da db`. -/
theorem D_bilinear_eq_incBilinearAltNeu {K : Type} {B : ZSet K → ZSet K → ZSet K}
    (hB : ZSetBilinear B) (da db : ZStream K) :
    D (liftZSetOp2 B (I da) (I db)) = incBilinearAltNeu B da db := by
  funext t
  cases t with
  | zero =>
    simp only [D_zero_time, incBilinearAltNeu, ZStream.add, liftZSetOp2, zDelay_zero_time]
    rw [zsetBilinear_zero_right hB, ZSet.zero_add]
    rfl
  | succ t' =>
    simp only [D_succ_time, incBilinearAltNeu, ZStream.add, liftZSetOp2,
      zDelay_succ_time, I_succ_time]
    rw [hB.2 (ZSet.add (I da t') (da (t' + 1))) (I db t') (db (t' + 1))]
    rw [hB.1 (I da t') (da (t' + 1)) (I db t')]
    funext k
    simp only [ZSet.sub, ZSet.add]
    omega

/-- **Master Bilinear IVM Soundness**:
    Integrating the incremental bilinear delta of `(D a, D b)` reproduces
    `liftZSetOp2 B a b` identically. -/
theorem bilinear_ivm_sound {K : Type} {B : ZSet K → ZSet K → ZSet K}
    (hB : ZSetBilinear B) (a b : ZStream K) :
    I (incBilinearAltNeu B (D a) (D b)) = liftZSetOp2 B a b := by
  rw [← D_bilinear_eq_incBilinearAltNeu hB (D a) (D b), I_D_eq_id, I_D_eq_id, I_D_eq_id]

/-! ## Part 6: Concrete O(1)-State Streaming Machine Simulation -/

/-- One-tick stateful step for `zDelay`: emits previous state, stores current input. -/
def delayStep {K : Type} (st x : ZSet K) : ZSet K × ZSet K := (x, st)

/-- One-tick stateful step for `D`: emits `x - st`, stores `x`. -/
def diffStep {K : Type} (st x : ZSet K) : ZSet K × ZSet K := (x, ZSet.sub x st)

/-- One-tick stateful step for `I`: accumulates `acc := st + dx`, emits `acc`. -/
def integStep {K : Type} (st dx : ZSet K) : ZSet K × ZSet K :=
  let acc := ZSet.add st dx
  (acc, acc)

/-- Runs a tick-by-tick state machine `(st, x) ↦ (st', out)` from initial state `st0`
    on stream `s` up to timestamp `t`, returning `(stateAfterTick_t, outputAtTick_t)`. -/
def runMachine {K S : Type} (step : S → ZSet K → S × ZSet K) (st0 : S)
    (s : ZStream K) : Nat → S × ZSet K
  | 0 => step st0 (s 0)
  | t + 1 => step (runMachine step st0 s t).1 (s (t + 1))

theorem runDelayStep_state_and_out {K : Type} (s : ZStream K) (t : Nat) :
    runMachine delayStep ZSet.zero s t = (s t, zDelay s t) := by
  induction t with
  | zero => rfl
  | succ t' ih =>
    simp only [runMachine, ih, delayStep, zDelay_succ_time]

theorem runDelayStep_eq_zDelay {K : Type} (s : ZStream K) :
    (fun t => (runMachine delayStep ZSet.zero s t).2) = zDelay s := by
  funext t
  rw [runDelayStep_state_and_out]

theorem runDiffStep_state_and_out {K : Type} (s : ZStream K) (t : Nat) :
    runMachine diffStep ZSet.zero s t = (s t, D s t) := by
  induction t with
  | zero =>
    simp [runMachine, diffStep, D_zero_time]
  | succ t' ih =>
    simp only [runMachine, ih, diffStep, D_succ_time]

theorem runDiffStep_eq_D {K : Type} (s : ZStream K) :
    (fun t => (runMachine diffStep ZSet.zero s t).2) = D s := by
  funext t
  rw [runDiffStep_state_and_out]

theorem runIntegStep_state_and_out {K : Type} (s : ZStream K) (t : Nat) :
    runMachine integStep ZSet.zero s t = (I s t, I s t) := by
  induction t with
  | zero =>
    simp [runMachine, integStep, I_zero_time]
  | succ t' ih =>
    simp only [runMachine, ih, integStep, I_succ_time]

theorem runIntegStep_eq_I {K : Type} (s : ZStream K) :
    (fun t => (runMachine integStep ZSet.zero s t).2) = I s := by
  funext t
  rw [runIntegStep_state_and_out]

/-- Fused concrete pipeline step: feeds `x` into `diffStep`, then feeds the
    resulting delta directly into `integStep`. -/
def integDiffPipeStep {K : Type} (st : ZSet K × ZSet K) (x : ZSet K) :
    (ZSet K × ZSet K) × ZSet K :=
  let (dSt', dx) := diffStep st.1 x
  let (iSt', out) := integStep st.2 dx
  ((dSt', iSt'), out)

/-- Exact state-invariant and output soundness of the concrete fused `I ∘ D` machine. -/
theorem runIntegDiffPipe_state_and_out {K : Type} (s : ZStream K) (t : Nat) :
    runMachine integDiffPipeStep (ZSet.zero, ZSet.zero) s t = ((s t, s t), s t) := by
  induction t with
  | zero =>
    simp [runMachine, integDiffPipeStep, diffStep, integStep]
  | succ t' ih =>
    simp only [runMachine, ih, integDiffPipeStep, diffStep, integStep, ZSet.add_sub_cancel_alt]

theorem runIntegDiffPipe_eq_id {K : Type} (s : ZStream K) :
    (fun t => (runMachine integDiffPipeStep (ZSet.zero, ZSet.zero) s t).2) = s := by
  funext t
  rw [runIntegDiffPipe_state_and_out]

/-! ## Part 7: Concrete Negative-Control Refutation Theorems -/

/-- Buggy delay with a non-zero initial state `c` at `t = 0`. -/
def badDelayInit {K : Type} (c : ZSet K) (s : ZStream K) : ZStream K
  | 0 => c
  | t + 1 => s t

/-- Buggy differentiation using `badDelayInit c`. -/
def badDiffInit {K : Type} (c : ZSet K) (s : ZStream K) : ZStream K :=
  ZStream.sub s (badDelayInit c s)

/-- Negative Control 1: A non-zero initial delay register (`c ≠ 0`) breaks `I (D s) = s`. -/
theorem neg_nonzero_init_delay_breaks_I_D :
    ∃ (c : ZSet Nat) (s : ZStream Nat), I (badDiffInit c s) ≠ s := by
  refine ⟨ZSet.singleton 0 1, ZStream.zero, ?_⟩
  intro hEq
  have h0 := congrFun (congrFun hEq 0) 0
  simp [I, badDiffInit, badDelayInit, ZStream.sub, ZStream.zero, ZSet.sub, ZSet.singleton] at h0

/-- Buggy differentiation that drops the `t = 0` impulse (`badDiffZeroAt0 s 0 = 0`). -/
def badDiffZeroAt0 {K : Type} (s : ZStream K) : ZStream K
  | 0 => ZSet.zero
  | t + 1 => ZSet.sub (s (t + 1)) (s t)

/-- Negative Control 2: Dropping the `t = 0` initial snapshot breaks `I (D s) = s`. -/
theorem neg_drop_t0_diff_breaks_I_D :
    ∃ (s : ZStream Nat), I (badDiffZeroAt0 s) ≠ s := by
  refine ⟨fun _ => ZSet.singleton 0 1, ?_⟩
  intro hEq
  have h0 := congrFun (congrFun hEq 0) 0
  simp [I, badDiffZeroAt0, ZSet.singleton] at h0

/-- Buggy differentiation using a 2-step delay `z⁻²` instead of `z⁻¹`. -/
def badDiffDelay2 {K : Type} (s : ZStream K) : ZStream K :=
  ZStream.sub s (zDelayN 2 s)

/-- Negative Control 3: Using a 2-step delay `z⁻²` in `D` breaks `I (D₂ s) = s`. -/
theorem neg_delay2_diff_breaks_I_D :
    ∃ (s : ZStream Nat), I (badDiffDelay2 s) ≠ s := by
  refine ⟨fun _ => ZSet.singleton 0 1, ?_⟩
  intro hEq
  have h1 := congrFun (congrFun hEq 1) 0
  simp [I, badDiffDelay2, zDelayN, ZStream.sub, ZSet.sub, ZSet.add, ZSet.singleton] at h1

/-- Linear but non-time-invariant operator: passes `t = 0` and zeroes all `t > 0`. -/
def gateOnlyAt0 {K : Type} (s : ZStream K) : ZStream K
  | 0 => s 0
  | _ + 1 => ZSet.zero

theorem gateOnlyAt0_linear {K : Type} : StreamLinear (@gateOnlyAt0 K) := by
  intro s1 s2
  funext t
  cases t with
  | zero => rfl
  | succ _ => simp [gateOnlyAt0, ZStream.add]

/-- Negative Control 4: Without time-invariance, a linear operator violates `Q^Δ = Q`. -/
theorem neg_non_ti_linear_breaks_inc_eq_self :
    StreamLinear (@gateOnlyAt0 Nat) ∧ ∃ (ds : ZStream Nat), incOp gateOnlyAt0 ds ≠ gateOnlyAt0 ds := by
  refine ⟨gateOnlyAt0_linear, ⟨fun _ => ZSet.singleton 0 1, ?_⟩⟩
  intro hEq
  have h1 := congrFun (congrFun hEq 1) 0
  simp [incOp, D, gateOnlyAt0, I, zDelay, ZStream.sub, ZSet.sub, ZSet.singleton] at h1

/-- Pointwise integer multiplication on Z-sets (bilinear self-join on matching keys). -/
def zMul {K : Type} (a b : ZSet K) : ZSet K := fun k => a k * b k

theorem zMul_bilinear {K : Type} : ZSetBilinear (@zMul K) := by
  constructor
  · intro a1 a2 b; funext k; exact Int.add_mul (a1 k) (a2 k) (b k)
  · intro a b1 b2; funext k; exact Int.mul_add (a k) (b1 k) (b2 k)

/-- Buggy bilinear delta that omits the `Δa · Δb` cross term. -/
def badBilinearNoCross {K : Type} (B : ZSet K → ZSet K → ZSet K)
    (da db : ZStream K) : ZStream K :=
  ZStream.add
    (liftZSetOp2 B da (zDelay (I db)))
    (liftZSetOp2 B (zDelay (I da)) db)

/-- Negative Control 5: Omitting `Δa · Δb` breaks bilinear IVM soundness at `t = 0`. -/
theorem neg_missing_cross_term_breaks_bilinear_ivm :
    ∃ (a b : ZStream Nat), I (badBilinearNoCross zMul (D a) (D b)) ≠ liftZSetOp2 zMul a b := by
  let s : ZStream Nat := fun _ => ZSet.singleton 0 1
  refine ⟨s, s, ?_⟩
  intro hEq
  have h0 := congrFun (congrFun hEq 0) 0
  simp [s, I, badBilinearNoCross, liftZSetOp2, zMul, zDelay, D,
    ZStream.add, ZStream.sub, ZSet.add, ZSet.sub, ZSet.singleton] at h0

/-! ## Part 8: Master Soundness Theorem -/

/-- Master zero-trust soundness theorem for DBSP Z-set delay `z⁻¹`,
    differentiation `D`, and integration `I`. -/
theorem master_dbsp_delay_integration_differentiation_soundness :
    -- 1. Core inverse identities I(D(s)) = s and D(I(s)) = s
    (∀ (K : Type) (s : ZStream K), I (D s) = s ∧ D (I s) = s) ∧
    -- 2. Feedback characterization & uniqueness of I as the solution to y = s + z⁻¹(y)
    (∀ (K : Type) (s y : ZStream K),
      I s = ZStream.add s (zDelay (I s)) ∧
      (y = ZStream.add s (zDelay y) → y = I s)) ∧
    -- 3. Operator algebra: causality, strict causality, time-invariance, linearity
    (∀ (K : Type),
      StrictlyCausal (@zDelay K) ∧ TimeInvariant (@zDelay K) ∧ StreamLinear (@zDelay K) ∧
      Causal (@D K) ∧ TimeInvariant (@D K) ∧ StreamLinear (@D K) ∧
      Causal (@I K) ∧ TimeInvariant (@I K) ∧ StreamLinear (@I K)) ∧
    -- 4. Higher-order n-fold inverse identities Iⁿ(Dⁿ(s)) = s and Dⁿ(Iⁿ(s)) = s
    (∀ (K : Type) (n : Nat) (s : ZStream K),
      iterOp n I (iterOp n D s) = s ∧ iterOp n D (iterOp n I s) = s) ∧
    -- 5. DBSP incrementalization soundness, chain rule, and zero-cost LTI theorem
    (∀ (K : Type) (Q Q1 Q2 : ZStream K → ZStream K) (s ds : ZStream K),
      I (incOp Q (D s)) = Q s ∧
      incOp (fun x => Q1 (Q2 x)) ds = incOp Q1 (incOp Q2 ds) ∧
      (StreamLinear Q → TimeInvariant Q → incOp Q ds = Q ds)) ∧
    -- 6. Bilinear AltNeu incrementalization soundness
    (∀ (K : Type) (B : ZSet K → ZSet K → ZSet K),
      ZSetBilinear B →
      ∀ (a b : ZStream K),
        incBilinearThreeTerm B (D a) (D b) = incBilinearAltNeu B (D a) (D b) ∧
        I (incBilinearAltNeu B (D a) (D b)) = liftZSetOp2 B a b) ∧
    -- 7. Concrete O(1)-state streaming machine simulation & fused I∘D = id
    (∀ (K : Type) (s : ZStream K),
      (fun t => (runMachine delayStep ZSet.zero s t).2) = zDelay s ∧
      (fun t => (runMachine diffStep ZSet.zero s t).2) = D s ∧
      (fun t => (runMachine integStep ZSet.zero s t).2) = I s ∧
      (fun t => (runMachine integDiffPipeStep (ZSet.zero, ZSet.zero) s t).2) = s) ∧
    -- 8. Five concrete negative-control refutations
    ((∃ (c : ZSet Nat) (s : ZStream Nat), I (badDiffInit c s) ≠ s) ∧
     (∃ (s : ZStream Nat), I (badDiffZeroAt0 s) ≠ s) ∧
     (∃ (s : ZStream Nat), I (badDiffDelay2 s) ≠ s) ∧
     (StreamLinear (@gateOnlyAt0 Nat) ∧ ∃ (ds : ZStream Nat), incOp gateOnlyAt0 ds ≠ gateOnlyAt0 ds) ∧
     (∃ (a b : ZStream Nat), I (badBilinearNoCross zMul (D a) (D b)) ≠ liftZSetOp2 zMul a b)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K s
    exact ⟨I_D_eq_id s, D_I_eq_id s⟩
  · intro K s y
    exact ⟨I_feedback_eq s, I_unique_feedback s y⟩
  · intro K
    exact ⟨zDelay_strictlyCausal, zDelay_timeInvariant, zDelay_linear,
           D_causal, D_timeInvariant, D_linear,
           I_causal, I_timeInvariant, I_linear⟩
  · intro K n s
    exact ⟨iter_I_D_eq_id n s, iter_D_I_eq_id n s⟩
  · intro K Q Q1 Q2 s ds
    exact ⟨incOp_sound Q s, incOp_comp Q1 Q2 ds,
           fun hlin hti => incOp_linear_ti_eq_self hlin hti ds⟩
  · intro K B hB a b
    exact ⟨incBilinearThreeTerm_eq_AltNeu hB (D a) (D b), bilinear_ivm_sound hB a b⟩
  · intro K s
    exact ⟨runDelayStep_eq_zDelay s, runDiffStep_eq_D s,
           runIntegStep_eq_I s, runIntegDiffPipe_eq_id s⟩
  · exact ⟨neg_nonzero_init_delay_breaks_I_D,
           neg_drop_t0_diff_breaks_I_D,
           neg_delay2_diff_breaks_I_D,
           neg_non_ti_linear_breaks_inc_eq_self,
           neg_missing_cross_term_breaks_bilinear_ivm⟩

end ZedVerify.DbspDelayIntegrationDifferentiationSound

#print axioms ZedVerify.DbspDelayIntegrationDifferentiationSound.master_dbsp_delay_integration_differentiation_soundness
