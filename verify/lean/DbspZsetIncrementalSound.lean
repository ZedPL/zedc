/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  DBSP Z-Set Incremental View Maintenance & Pen-Lane Non-Retraction
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/DbspZsetIncrementalSound.lean

  Complete zero-trust, zero-import formal proofs covering four DBSP soundness
  pillars plus two explicit fail-closed negative-control counterexample theorems:

    Part 1 — Z-Sets (`K → Int`) as an Abelian Group & DBSP Integration/Differentiation
      - Abelian group laws:
          * `zset_add_assoc`, `zset_add_comm`, `zset_zero_add`, `zset_add_zero`
          * `zset_add_neg`, `zset_neg_add`, `zset_sub_eq_add_neg`
      - Stream temporal operators (`zDelay`, `I`, `D`) and fundamental inverse laws:
          * `dbsp_D_I_eq_id` (`D (I s) = s`)
          * `dbsp_I_D_eq_id` (`I (D s) = s`)
          * `dbsp_zero_init_D_I_and_I_D` (streams starting at 0 preserve 0-init & satisfy both)
          * `dbsp_D_linear`, `dbsp_I_linear`

    Part 2 — Linear Operators (`filter`, `map`, `project`) & `Δ(Op(S)) = Op(Δ(S))`
      - General linear operator incrementalization:
          * `linear_op_preserves_zero`, `linear_op_preserves_neg`, `linear_op_preserves_sub`
          * `linear_op_incremental_eq` (`D (liftStream op s) = liftStream op (D s)`)
          * `linear_op_ivm_sound` (`I (liftStream op (D s)) = liftStream op s`)
          * `linear_comp_linear` (pipeline composition)
      - Concrete relational operators:
          * `zFilter_linear`, `zFilter_incremental_sound`
          * `zMap_linear`, `zMap_incremental_sound`
          * `zProject_linear`, `zProject_incremental_sound`

    Part 3 — Bilinear Join Incrementalization
      - General bilinear product rule & AltNeu equivalence:
          * `bilinear_delta_three_term`
            (`Δ(A * B) = ΔA * B_prev + A_prev * ΔB + ΔA * ΔB`)
          * `bilinear_delta_altneu_equiv`
            (`ΔA * B_prev + A_prev * ΔB + ΔA * ΔB = ΔA * B_prev + A * ΔB`)
          * `bilinear_ivm_sound`
            (`I (incBilinearDelta op A B) = liftStream2 op A B`)
      - Concrete Z-set joins:
          * `zJoin_bilinear`, `zJoin_incremental_sound`
          * `zEquiJoin_bilinear`, `zEquiJoin_incremental_sound`

    Part 4 — Monotone Pen-Lane Operators & Non-Retraction
      - Weight non-negativity preservation:
          * `zFilter_preserves_nonneg`, `zMap_preserves_nonneg`, `zProject_preserves_nonneg`
          * `zAdd_preserves_nonneg`, `zJoin_preserves_nonneg`, `zEquiJoin_preserves_nonneg`
          * `dbsp_I_preserves_nonneg`
      - Pen-lane non-retraction & monotonic view growth:
          * `linear_pen_lane_no_retraction`
          * `bilinear_join_pen_lane_no_retraction`
          * `bilinear_equijoin_pen_lane_no_retraction`
          * `pen_lane_comp_no_retraction`

    Part 5 — Negative Controls (Fail-Closed Counterexamples)
      - Negative Control 1:
          * `neg_ctrl_difference_produces_retraction`
            (non-monotone Z-set difference on append-only streams emits weight `-1`)
          * `neg_ctrl_negation_produces_retraction`
            (unary negation turns non-negative weight `+1` into `-1`)
      - Negative Control 2:
          * `neg_ctrl_missing_cross_term_corrupts_join`
            (omitting `ΔA * ΔB` corrupts simultaneous updates & integrated join view)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/DbspZsetIncrementalSound.lean
-/

namespace ZedVerify.DbspZsetIncrementalSound

/-! ============================================================================
    Part 1: Z-Sets (`K → Int`) as an Abelian Group & DBSP Streams (`I`, `D`)
    ============================================================================ -/

/-- A Z-set maps keys `K` to signed integer weights `Int`
    (`+1` insertion, `-1` retraction, `0` absent). -/
abbrev ZSet (K : Type) := K → Int

/-- The empty Z-set (zero weight at every key). -/
def zZero {K : Type} : ZSet K :=
  fun _ => 0

/-- Pointwise Z-set addition (multiset union / weight sum). -/
def zAdd {K : Type} (a b : ZSet K) : ZSet K :=
  fun k => a k + b k

/-- Pointwise Z-set additive inverse (weight negation / retraction). -/
def zNeg {K : Type} (a : ZSet K) : ZSet K :=
  fun k => -a k

/-- Pointwise Z-set subtraction (`a - b`). -/
def zSub {K : Type} (a b : ZSet K) : ZSet K :=
  fun k => a k - b k

/-- **Theorem 1a (`zset_add_assoc`)**: Z-set addition is associative. -/
theorem zset_add_assoc {K : Type} (a b c : ZSet K) :
    zAdd (zAdd a b) c = zAdd a (zAdd b c) := by
  funext k
  simp only [zAdd]
  omega

/-- **Theorem 1b (`zset_add_comm`)**: Z-set addition is commutative. -/
theorem zset_add_comm {K : Type} (a b : ZSet K) :
    zAdd a b = zAdd b a := by
  funext k
  simp only [zAdd]
  omega

/-- **Theorem 1c (`zset_zero_add`)**: `zZero` is a left additive identity. -/
theorem zset_zero_add {K : Type} (a : ZSet K) :
    zAdd zZero a = a := by
  funext k
  simp only [zAdd, zZero]
  omega

/-- **Theorem 1d (`zset_add_zero`)**: `zZero` is a right additive identity. -/
theorem zset_add_zero {K : Type} (a : ZSet K) :
    zAdd a zZero = a := by
  funext k
  simp only [zAdd, zZero]
  omega

/-- **Theorem 1e (`zset_add_neg`)**: `zNeg a` is a right additive inverse of `a`. -/
theorem zset_add_neg {K : Type} (a : ZSet K) :
    zAdd a (zNeg a) = zZero := by
  funext k
  simp only [zAdd, zNeg, zZero]
  omega

/-- **Theorem 1f (`zset_neg_add`)**: `zNeg a` is a left additive inverse of `a`. -/
theorem zset_neg_add {K : Type} (a : ZSet K) :
    zAdd (zNeg a) a = zZero := by
  funext k
  simp only [zAdd, zNeg, zZero]
  omega

/-- **Theorem 1g (`zset_sub_eq_add_neg`)**: Z-set subtraction equals addition with `zNeg`. -/
theorem zset_sub_eq_add_neg {K : Type} (a b : ZSet K) :
    zSub a b = zAdd a (zNeg b) := by
  funext k
  simp only [zSub, zAdd, zNeg]
  omega

/-- A discrete-time DBSP stream of Z-sets indexed by wave number `t : Nat`. -/
abbrev Stream (K : Type) := Nat → ZSet K

/-- Pointwise stream addition. -/
def sAdd {K : Type} (s₁ s₂ : Stream K) : Stream K :=
  fun t => zAdd (s₁ t) (s₂ t)

/-- Pointwise stream subtraction. -/
def sSub {K : Type} (s₁ s₂ : Stream K) : Stream K :=
  fun t => zSub (s₁ t) (s₂ t)

/-- Unit delay operator `z⁻¹`: `(zDelay s) 0 = 0`, `(zDelay s) (t + 1) = s t`. -/
def zDelay {K : Type} (s : Stream K) : Stream K
  | 0 => zZero
  | t + 1 => s t

/-- DBSP stream differentiation `D`: `D(s)[t] = s[t] - z⁻¹(s)[t]`. -/
def D {K : Type} (s : Stream K) : Stream K :=
  fun t => zSub (s t) (zDelay s t)

/-- DBSP stream integration `I`: `I(s)[t] = Σ_{i ≤ t} s[i]`. -/
def I {K : Type} (s : Stream K) : Stream K
  | 0 => s 0
  | t + 1 => zAdd (I s t) (s (t + 1))

/-- Predicate asserting a stream explicitly starts at `zZero` at wave `0`. -/
def StartsAtZero {K : Type} (s : Stream K) : Prop :=
  s 0 = zZero

/-- **Theorem 1h (`dbsp_D_I_eq_id`)**: Differentiation is the left inverse of integration (`D(I(s)) = s`). -/
theorem dbsp_D_I_eq_id {K : Type} (s : Stream K) :
    D (I s) = s := by
  funext t k
  cases t with
  | zero =>
      simp only [D, I, zDelay, zSub, zZero]
      omega
  | succ n =>
      simp only [D, I, zDelay, zSub, zAdd]
      omega

/-- **Theorem 1i (`dbsp_I_D_eq_id`)**: Integration is the left inverse of differentiation (`I(D(s)) = s`). -/
theorem dbsp_I_D_eq_id {K : Type} (s : Stream K) :
    I (D s) = s := by
  funext t
  induction t with
  | zero =>
      funext k
      simp only [I, D, zDelay, zSub, zZero]
      omega
  | succ n ih =>
      funext k
      have hprev : I (D s) n k = s n k := congrFun ih k
      simp only [I, D, zDelay, zAdd, zSub, hprev]
      omega

/-- **Theorem 1j (`dbsp_zero_init_D_I_and_I_D`)**:
    For any stream starting at `0`, both `I(s)` and `D(s)` start at `0`,
    and `D(I(s)) = s` and `I(D(s)) = s`. -/
theorem dbsp_zero_init_D_I_and_I_D {K : Type} (s : Stream K) (h0 : StartsAtZero s) :
    StartsAtZero (I s) ∧ StartsAtZero (D s) ∧ D (I s) = s ∧ I (D s) = s := by
  refine ⟨?_, ?_, dbsp_D_I_eq_id s, dbsp_I_D_eq_id s⟩
  · exact h0
  · funext k
    simp only [StartsAtZero, D, zDelay, zSub, zZero] at h0 ⊢
    have hk : s 0 k = 0 := congrFun h0 k
    omega

/-- **Theorem 1k (`dbsp_D_linear`)**: Differentiation `D` is additive on streams. -/
theorem dbsp_D_linear {K : Type} (s₁ s₂ : Stream K) :
    D (sAdd s₁ s₂) = sAdd (D s₁) (D s₂) := by
  funext t k
  cases t with
  | zero =>
      simp only [D, sAdd, zDelay, zSub, zAdd, zZero]
      omega
  | succ n =>
      simp only [D, sAdd, zDelay, zSub, zAdd]
      omega

/-- **Theorem 1l (`dbsp_I_linear`)**: Integration `I` is additive on streams. -/
theorem dbsp_I_linear {K : Type} (s₁ s₂ : Stream K) :
    I (sAdd s₁ s₂) = sAdd (I s₁) (I s₂) := by
  funext t
  induction t with
  | zero =>
      funext k
      simp only [I, sAdd, zAdd]
  | succ n ih =>
      funext k
      have hprev : I (sAdd s₁ s₂) n k = sAdd (I s₁) (I s₂) n k := congrFun ih k
      simp only [I, sAdd, zAdd] at hprev ⊢
      omega

/-! ============================================================================
    Part 2: Linearity of `filter`, `map`, `project` & `Δ(Op(S)) = Op(Δ(S))`
    ============================================================================ -/

/-- A Z-set operator `op` is linear (additive) if `op (a + b) = op a + op b`. -/
def IsLinearZOp {K₁ K₂ : Type} (op : ZSet K₁ → ZSet K₂) : Prop :=
  ∀ a b, op (zAdd a b) = zAdd (op a) (op b)

/-- Lift a point-in-time Z-set operator pointwise to a stream operator. -/
def liftStream {K₁ K₂ : Type} (op : ZSet K₁ → ZSet K₂) (s : Stream K₁) : Stream K₂ :=
  fun t => op (s t)

/-- **Theorem 2a (`linear_op_preserves_zero`)**: Every linear Z-set operator maps `zZero` to `zZero`. -/
theorem linear_op_preserves_zero {K₁ K₂ : Type} (op : ZSet K₁ → ZSet K₂)
    (hlin : IsLinearZOp op) :
    op zZero = zZero := by
  have h := hlin zZero zZero
  rw [zset_zero_add] at h
  funext k
  have hk := congrFun h k
  simp only [zAdd, zZero] at hk ⊢
  omega

/-- **Theorem 2b (`linear_op_preserves_neg`)**: Every linear Z-set operator preserves `zNeg`. -/
theorem linear_op_preserves_neg {K₁ K₂ : Type} (op : ZSet K₁ → ZSet K₂)
    (hlin : IsLinearZOp op) (a : ZSet K₁) :
    op (zNeg a) = zNeg (op a) := by
  have h := hlin a (zNeg a)
  rw [zset_add_neg, linear_op_preserves_zero op hlin] at h
  funext k
  have hk := congrFun h k
  simp only [zAdd, zNeg, zZero] at hk ⊢
  omega

/-- **Theorem 2c (`linear_op_preserves_sub`)**: Every linear Z-set operator preserves `zSub`. -/
theorem linear_op_preserves_sub {K₁ K₂ : Type} (op : ZSet K₁ → ZSet K₂)
    (hlin : IsLinearZOp op) (a b : ZSet K₁) :
    op (zSub a b) = zSub (op a) (op b) := by
  rw [zset_sub_eq_add_neg, hlin, linear_op_preserves_neg op hlin, ← zset_sub_eq_add_neg]

/-- **Theorem 2d (`linear_op_incremental_eq`)**:
    Fundamental DBSP linearity theorem: for any linear operator `op`,
    `Δ(Op(S)) = Op(Δ(S))`, i.e. `D (liftStream op s) = liftStream op (D s)`. -/
theorem linear_op_incremental_eq {K₁ K₂ : Type} (op : ZSet K₁ → ZSet K₂)
    (hlin : IsLinearZOp op) (s : Stream K₁) :
    D (liftStream op s) = liftStream op (D s) := by
  funext t
  cases t with
  | zero =>
      simp only [D, liftStream, zDelay]
      rw [linear_op_preserves_sub op hlin, linear_op_preserves_zero op hlin]
  | succ n =>
      simp only [D, liftStream, zDelay]
      rw [linear_op_preserves_sub op hlin]

/-- **Theorem 2e (`linear_op_ivm_sound`)**:
    End-to-end incremental-vs-batch equivalence for any linear operator:
    `I (liftStream op (D s)) = liftStream op s`. -/
theorem linear_op_ivm_sound {K₁ K₂ : Type} (op : ZSet K₁ → ZSet K₂)
    (hlin : IsLinearZOp op) (s : Stream K₁) :
    I (liftStream op (D s)) = liftStream op s := by
  rw [← linear_op_incremental_eq op hlin s]
  exact dbsp_I_D_eq_id (liftStream op s)

/-- **Theorem 2f (`linear_comp_linear`)**: Composition of linear operators is linear. -/
theorem linear_comp_linear {K₁ K₂ K₃ : Type}
    (op₁ : ZSet K₁ → ZSet K₂) (op₂ : ZSet K₂ → ZSet K₃)
    (h₁ : IsLinearZOp op₁) (h₂ : IsLinearZOp op₂) :
    IsLinearZOp (fun a => op₂ (op₁ a)) := by
  intro a b
  dsimp only
  rw [h₁ a b, h₂ (op₁ a) (op₁ b)]

/-- Finite-domain integer sum helper used by `zMap` and `zProject`. -/
def zSumOver {K : Type} : List K → (K → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + zSumOver xs f

private theorem zSumOver_add {K : Type} (dom : List K) (f g : K → Int) :
    zSumOver dom (fun x => f x + g x) = zSumOver dom f + zSumOver dom g := by
  induction dom with
  | nil => rfl
  | cons x xs ih =>
      simp only [zSumOver, ih]
      omega

private theorem zSumOver_nonneg {K : Type} (dom : List K) (f : K → Int)
    (h : ∀ x, 0 ≤ f x) :
    0 ≤ zSumOver dom f := by
  induction dom with
  | nil => simp [zSumOver]
  | cons x xs ih =>
      simp only [zSumOver]
      have hx := h x
      omega

/-- Relational `filter` (`where`) over a Z-set: retains weight iff `p k = true`. -/
def zFilter {K : Type} (p : K → Bool) (a : ZSet K) : ZSet K :=
  fun k => if p k then a k else 0

/-- Relational `map` over a Z-set with finite support `dom`:
    sums weights of all input keys `x ∈ dom` with `f x = y`. -/
def zMap {K₁ K₂ : Type} [DecidableEq K₂] (dom : List K₁) (f : K₁ → K₂)
    (a : ZSet K₁) : ZSet K₂ :=
  fun y => zSumOver dom (fun x => if f x = y then a x else 0)

/-- Relational `project` over a pair Z-set with finite support `dom`:
    projects `(k₁, k₂) ↦ k₁` and sums weights of colliding projections. -/
def zProject {K₁ K₂ : Type} [DecidableEq K₁] (dom : List (K₁ × K₂))
    (a : ZSet (K₁ × K₂)) : ZSet K₁ :=
  zMap dom Prod.fst a

/-- **Theorem 2g (`zFilter_linear`)**: `zFilter` is linear. -/
theorem zFilter_linear {K : Type} (p : K → Bool) :
    IsLinearZOp (zFilter p) := by
  intro a b
  funext k
  simp only [zFilter, zAdd]
  cases p k <;> simp

/-- **Theorem 2h (`zFilter_incremental_sound`)**: `Δ(filter p S) = filter p (ΔS)`. -/
theorem zFilter_incremental_sound {K : Type} (p : K → Bool) (s : Stream K) :
    D (liftStream (zFilter p) s) = liftStream (zFilter p) (D s) :=
  linear_op_incremental_eq (zFilter p) (zFilter_linear p) s

/-- **Theorem 2i (`zMap_linear`)**: `zMap` is linear. -/
theorem zMap_linear {K₁ K₂ : Type} [DecidableEq K₂] (dom : List K₁) (f : K₁ → K₂) :
    IsLinearZOp (zMap dom f) := by
  intro a b
  funext y
  simp only [zMap, zAdd]
  have hpoint : (fun x => if f x = y then a x + b x else 0) =
      (fun x => (if f x = y then a x else 0) + (if f x = y then b x else 0)) := by
    funext x
    by_cases h : f x = y <;> simp [h]
  rw [hpoint, zSumOver_add]

/-- **Theorem 2j (`zMap_incremental_sound`)**: `Δ(map f S) = map f (ΔS)`. -/
theorem zMap_incremental_sound {K₁ K₂ : Type} [DecidableEq K₂]
    (dom : List K₁) (f : K₁ → K₂) (s : Stream K₁) :
    D (liftStream (zMap dom f) s) = liftStream (zMap dom f) (D s) :=
  linear_op_incremental_eq (zMap dom f) (zMap_linear dom f) s

/-- **Theorem 2k (`zProject_linear`)**: `zProject` is linear. -/
theorem zProject_linear {K₁ K₂ : Type} [DecidableEq K₁] (dom : List (K₁ × K₂)) :
    IsLinearZOp (zProject dom) :=
  zMap_linear dom Prod.fst

/-- **Theorem 2l (`zProject_incremental_sound`)**: `Δ(project S) = project (ΔS)`. -/
theorem zProject_incremental_sound {K₁ K₂ : Type} [DecidableEq K₁]
    (dom : List (K₁ × K₂)) (s : Stream (K₁ × K₂)) :
    D (liftStream (zProject dom) s) = liftStream (zProject dom) (D s) :=
  linear_op_incremental_eq (zProject dom) (zProject_linear dom) s

/-! ============================================================================
    Part 3: Bilinear Join Incrementalization
    ============================================================================ -/

/-- A binary Z-set operator `op` is bilinear if it is additive in both arguments. -/
def IsBilinearZOp {KA KB KC : Type} (op : ZSet KA → ZSet KB → ZSet KC) : Prop :=
  (∀ a₁ a₂ b, op (zAdd a₁ a₂) b = zAdd (op a₁ b) (op a₂ b)) ∧
  (∀ a b₁ b₂, op a (zAdd b₁ b₂) = zAdd (op a b₁) (op a b₂))

/-- Lift a binary point-in-time Z-set operator pointwise to streams. -/
def liftStream2 {KA KB KC : Type} (op : ZSet KA → ZSet KB → ZSet KC)
    (A : Stream KA) (B : Stream KB) : Stream KC :=
  fun t => op (A t) (B t)

/-- Three-term incremental bilinear delta circuit:
    `ΔA * B_prev + A_prev * ΔB + ΔA * ΔB`. -/
def incBilinearDelta {KA KB KC : Type} (op : ZSet KA → ZSet KB → ZSet KC)
    (A : Stream KA) (B : Stream KB) : Stream KC :=
  fun t =>
    zAdd (zAdd (op (D A t) (zDelay B t))
               (op (zDelay A t) (D B t)))
         (op (D A t) (D B t))

/-- Two-term AltNeu bilinear delta circuit:
    `ΔA * B_prev + A * ΔB`. -/
def altNeuBilinearDelta {KA KB KC : Type} (op : ZSet KA → ZSet KB → ZSet KC)
    (A : Stream KA) (B : Stream KB) : Stream KC :=
  fun t =>
    zAdd (op (D A t) (zDelay B t))
         (op (A t) (D B t))

private theorem bilinear_zero_left {KA KB KC : Type} (op : ZSet KA → ZSet KB → ZSet KC)
    (hbi : IsBilinearZOp op) (b : ZSet KB) :
    op zZero b = zZero :=
  linear_op_preserves_zero (fun a => op a b) (fun a₁ a₂ => hbi.1 a₁ a₂ b)

private theorem bilinear_zero_right {KA KB KC : Type} (op : ZSet KA → ZSet KB → ZSet KC)
    (hbi : IsBilinearZOp op) (a : ZSet KA) :
    op a zZero = zZero :=
  linear_op_preserves_zero (fun b => op a b) (fun b₁ b₂ => hbi.2 a b₁ b₂)

private theorem stream_eq_delay_add_D {K : Type} (s : Stream K) (t : Nat) :
    s t = zAdd (zDelay s t) (D s t) := by
  funext k
  cases t with
  | zero =>
      simp only [zDelay, D, zAdd, zSub, zZero]
      omega
  | succ n =>
      simp only [zDelay, D, zAdd, zSub]
      omega

/-- **Theorem 3a (`bilinear_delta_three_term`)**:
    Exact DBSP bilinear incrementalization:
    `Δ(A * B) = ΔA * B_prev + A_prev * ΔB + ΔA * ΔB`. -/
theorem bilinear_delta_three_term {KA KB KC : Type} (op : ZSet KA → ZSet KB → ZSet KC)
    (hbi : IsBilinearZOp op) (A : Stream KA) (B : Stream KB) :
    D (liftStream2 op A B) = incBilinearDelta op A B := by
  funext t
  have hA : A t = zAdd (zDelay A t) (D A t) := stream_eq_delay_add_D A t
  have hB : B t = zAdd (zDelay B t) (D B t) := stream_eq_delay_add_D B t
  have hexpand : op (A t) (B t) =
      zAdd (op (zDelay A t) (zDelay B t))
           (incBilinearDelta op A B t) := by
    conv => lhs; rw [hA, hB]
    rw [hbi.1, hbi.2, hbi.2]
    funext k
    simp only [incBilinearDelta, zAdd]
    omega
  cases t with
  | zero =>
      simp only [D, liftStream2, zDelay]
      rw [hexpand]
      simp only [zDelay]
      rw [bilinear_zero_left op hbi, zset_zero_add]
      funext k
      simp only [zSub, zZero]
      omega
  | succ n =>
      simp only [D, liftStream2, zDelay]
      rw [hexpand]
      simp only [zDelay]
      funext k
      simp only [zSub, zAdd]
      omega

/-- **Theorem 3b (`bilinear_delta_altneu_equiv`)**:
    The 3-term bilinear delta equals Zed's 2-term AltNeu delta:
    `ΔA * B_prev + A_prev * ΔB + ΔA * ΔB = ΔA * B_prev + A * ΔB`. -/
theorem bilinear_delta_altneu_equiv {KA KB KC : Type} (op : ZSet KA → ZSet KB → ZSet KC)
    (hbi : IsBilinearZOp op) (A : Stream KA) (B : Stream KB) :
    incBilinearDelta op A B = altNeuBilinearDelta op A B := by
  funext t
  have hA : A t = zAdd (zDelay A t) (D A t) := stream_eq_delay_add_D A t
  simp only [incBilinearDelta, altNeuBilinearDelta]
  rw [hA, hbi.1, zset_add_assoc]

/-- **Theorem 3c (`bilinear_ivm_sound`)**:
    End-to-end incremental-vs-batch equivalence for any bilinear operator:
    `I (incBilinearDelta op A B) = liftStream2 op A B`. -/
theorem bilinear_ivm_sound {KA KB KC : Type} (op : ZSet KA → ZSet KB → ZSet KC)
    (hbi : IsBilinearZOp op) (A : Stream KA) (B : Stream KB) :
    I (incBilinearDelta op A B) = liftStream2 op A B := by
  rw [← bilinear_delta_three_term op hbi A B]
  exact dbsp_I_D_eq_id (liftStream2 op A B)

/-- Key-aligned Z-set join (pointwise weight multiplication `a k * b k`). -/
def zJoin {K : Type} (a b : ZSet K) : ZSet K :=
  fun k => a k * b k

/-- General relational equi-join on `(K₁ × K₂)` matching `k₁ x = k₂ y`. -/
def zEquiJoin {K₁ K₂ J : Type} [DecidableEq J] (k₁ : K₁ → J) (k₂ : K₂ → J)
    (a : ZSet K₁) (b : ZSet K₂) : ZSet (K₁ × K₂) :=
  fun p => if k₁ p.1 = k₂ p.2 then a p.1 * b p.2 else 0

/-- **Theorem 3d (`zJoin_bilinear`)**: Pointwise Z-set join `zJoin` is bilinear. -/
theorem zJoin_bilinear {K : Type} :
    IsBilinearZOp (@zJoin K) := by
  constructor
  · intro a₁ a₂ b
    funext k
    simp only [zJoin, zAdd, Int.add_mul]
  · intro a b₁ b₂
    funext k
    simp only [zJoin, zAdd, Int.mul_add]

/-- **Theorem 3e (`zJoin_incremental_sound`)**:
    `Δ(A * B) = ΔA * B_prev + A_prev * ΔB + ΔA * ΔB` for `zJoin`. -/
theorem zJoin_incremental_sound {K : Type} (A B : Stream K) :
    D (liftStream2 zJoin A B) = incBilinearDelta zJoin A B :=
  bilinear_delta_three_term zJoin zJoin_bilinear A B

/-- **Theorem 3f (`zEquiJoin_bilinear`)**: Relational equi-join `zEquiJoin` is bilinear. -/
theorem zEquiJoin_bilinear {K₁ K₂ J : Type} [DecidableEq J]
    (k₁ : K₁ → J) (k₂ : K₂ → J) :
    IsBilinearZOp (zEquiJoin k₁ k₂) := by
  constructor
  · intro a₁ a₂ b
    funext p
    simp only [zEquiJoin, zAdd]
    by_cases h : k₁ p.1 = k₂ p.2
    · simp [h, Int.add_mul]
    · simp [h]
  · intro a b₁ b₂
    funext p
    simp only [zEquiJoin, zAdd]
    by_cases h : k₁ p.1 = k₂ p.2
    · simp [h, Int.mul_add]
    · simp [h]

/-- **Theorem 3g (`zEquiJoin_incremental_sound`)**:
    `Δ(A ⋈ B) = ΔA ⋈ B_prev + A_prev ⋈ ΔB + ΔA ⋈ ΔB` for `zEquiJoin`. -/
theorem zEquiJoin_incremental_sound {K₁ K₂ J : Type} [DecidableEq J]
    (k₁ : K₁ → J) (k₂ : K₂ → J) (A : Stream K₁) (B : Stream K₂) :
    D (liftStream2 (zEquiJoin k₁ k₂) A B) = incBilinearDelta (zEquiJoin k₁ k₂) A B :=
  bilinear_delta_three_term (zEquiJoin k₁ k₂) (zEquiJoin_bilinear k₁ k₂) A B

/-! ============================================================================
    Part 4: Monotone Pen-Lane Operators & Non-Retraction
    ============================================================================ -/

/-- A Z-set has non-negative weights (a pure bag / positive delta, zero retractions). -/
def NonNegZSet {K : Type} (a : ZSet K) : Prop :=
  ∀ k, 0 ≤ a k

/-- A stream has non-negative weights at every wave `t`. -/
def NonNegStream {K : Type} (s : Stream K) : Prop :=
  ∀ t, NonNegZSet (s t)

/-- A stream is monotonically non-decreasing pointwise across waves
    (emitted outputs are never retracted). -/
def MonotoneStream {K : Type} (s : Stream K) : Prop :=
  ∀ t k, s t k ≤ s (t + 1) k

/-- A Z-set operator preserves non-negative weights. -/
def PreservesNonNeg {K₁ K₂ : Type} (op : ZSet K₁ → ZSet K₂) : Prop :=
  ∀ a, NonNegZSet a → NonNegZSet (op a)

/-- A stream operator is pen-lane non-retracting: append-only input streams
    (non-negative deltas) produce append-only output streams (non-negative deltas). -/
def PenLaneNonRetracting {K₁ K₂ : Type} (F : Stream K₁ → Stream K₂) : Prop :=
  ∀ s, NonNegStream (D s) → NonNegStream (D (F s))

/-- **Theorem 4a (`zFilter_preserves_nonneg`)**: `zFilter` preserves non-negative weights. -/
theorem zFilter_preserves_nonneg {K : Type} (p : K → Bool) :
    PreservesNonNeg (zFilter p) := by
  intro a ha k
  simp only [zFilter]
  cases p k
  · simp
  · exact ha k

/-- **Theorem 4b (`zMap_preserves_nonneg`)**: `zMap` preserves non-negative weights. -/
theorem zMap_preserves_nonneg {K₁ K₂ : Type} [DecidableEq K₂]
    (dom : List K₁) (f : K₁ → K₂) :
    PreservesNonNeg (zMap dom f) := by
  intro a ha y
  simp only [zMap]
  apply zSumOver_nonneg
  intro x
  by_cases h : f x = y
  · simp [h, ha x]
  · simp [h]

/-- **Theorem 4c (`zProject_preserves_nonneg`)**: `zProject` preserves non-negative weights. -/
theorem zProject_preserves_nonneg {K₁ K₂ : Type} [DecidableEq K₁]
    (dom : List (K₁ × K₂)) :
    PreservesNonNeg (zProject dom) :=
  zMap_preserves_nonneg dom Prod.fst

/-- **Theorem 4d (`zAdd_preserves_nonneg`)**: Bag union `zAdd` preserves non-negative weights. -/
theorem zAdd_preserves_nonneg {K : Type} (a b : ZSet K)
    (ha : NonNegZSet a) (hb : NonNegZSet b) :
    NonNegZSet (zAdd a b) := by
  intro k
  have h1 := ha k
  have h2 := hb k
  simp only [zAdd]
  omega

/-- **Theorem 4e (`zJoin_preserves_nonneg`)**: Pointwise join `zJoin` preserves non-negative weights. -/
theorem zJoin_preserves_nonneg {K : Type} (a b : ZSet K)
    (ha : NonNegZSet a) (hb : NonNegZSet b) :
    NonNegZSet (zJoin a b) := by
  intro k
  simp only [zJoin]
  exact Int.mul_nonneg (ha k) (hb k)

/-- **Theorem 4f (`zEquiJoin_preserves_nonneg`)**: Relational equi-join `zEquiJoin` preserves non-negative weights. -/
theorem zEquiJoin_preserves_nonneg {K₁ K₂ J : Type} [DecidableEq J]
    (k₁ : K₁ → J) (k₂ : K₂ → J) (a : ZSet K₁) (b : ZSet K₂)
    (ha : NonNegZSet a) (hb : NonNegZSet b) :
    NonNegZSet (zEquiJoin k₁ k₂ a b) := by
  intro p
  simp only [zEquiJoin]
  by_cases h : k₁ p.1 = k₂ p.2
  · simp only [h, ↓reduceIte]
    exact Int.mul_nonneg (ha p.1) (hb p.2)
  · simp [h]

/-- **Theorem 4g (`dbsp_I_preserves_nonneg`)**:
    Integrating a non-negative delta stream yields a non-negative state stream. -/
theorem dbsp_I_preserves_nonneg {K : Type} (ds : Stream K)
    (hds : NonNegStream ds) :
    NonNegStream (I ds) := by
  intro t
  induction t with
  | zero =>
      exact hds 0
  | succ n ih =>
      exact zAdd_preserves_nonneg (I ds n) (ds (n + 1)) ih (hds (n + 1))

private theorem nonneg_delta_implies_monotone {K : Type} (s : Stream K)
    (h : NonNegStream (D s)) :
    MonotoneStream s := by
  intro t k
  have hd := h (t + 1) k
  simp only [D, zDelay, zSub] at hd
  omega

private theorem nonneg_delta_implies_delay_nonneg {K : Type} (s : Stream K)
    (h : NonNegStream (D s)) (t : Nat) :
    NonNegZSet (zDelay s t) := by
  cases t with
  | zero =>
      intro k
      simp [zDelay, zZero]
  | succ n =>
      have hs : s = I (D s) := (dbsp_I_D_eq_id s).symm
      rw [hs]
      exact dbsp_I_preserves_nonneg (D s) h n

/-- **Theorem 4h (`linear_pen_lane_no_retraction`)**:
    Any linear Z-set operator that preserves non-negative weights (such as `zFilter`,
    `zMap`, `zProject`) is pen-lane non-retracting: append-only inputs produce
    non-negative output deltas and monotonically non-decreasing views. -/
theorem linear_pen_lane_no_retraction {K₁ K₂ : Type} (op : ZSet K₁ → ZSet K₂)
    (hlin : IsLinearZOp op) (hpos : PreservesNonNeg op) :
    PenLaneNonRetracting (liftStream op) ∧
    (∀ s, NonNegStream (D s) → MonotoneStream (liftStream op s)) := by
  have hnr : PenLaneNonRetracting (liftStream op) := by
    intro s hs t
    rw [linear_op_incremental_eq op hlin s]
    exact hpos (D s t) (hs t)
  exact ⟨hnr, fun s hs => nonneg_delta_implies_monotone (liftStream op s) (hnr s hs)⟩

/-- **Theorem 4i (`bilinear_join_pen_lane_no_retraction`)**:
    Pointwise Z-set join `zJoin` on append-only streams never emits negative
    retraction weights and grows monotonically. -/
theorem bilinear_join_pen_lane_no_retraction {K : Type} (A B : Stream K)
    (hA : NonNegStream (D A)) (hB : NonNegStream (D B)) :
    NonNegStream (D (liftStream2 zJoin A B)) ∧ MonotoneStream (liftStream2 zJoin A B) := by
  have hnr : NonNegStream (D (liftStream2 zJoin A B)) := by
    intro t
    rw [zJoin_incremental_sound A B]
    simp only [incBilinearDelta]
    have hAp := nonneg_delta_implies_delay_nonneg A hA t
    have hBp := nonneg_delta_implies_delay_nonneg B hB t
    exact zAdd_preserves_nonneg _ _
      (zAdd_preserves_nonneg _ _
        (zJoin_preserves_nonneg _ _ (hA t) hBp)
        (zJoin_preserves_nonneg _ _ hAp (hB t)))
      (zJoin_preserves_nonneg _ _ (hA t) (hB t))
  exact ⟨hnr, nonneg_delta_implies_monotone (liftStream2 zJoin A B) hnr⟩

/-- **Theorem 4j (`bilinear_equijoin_pen_lane_no_retraction`)**:
    Relational equi-join `zEquiJoin` on append-only streams never emits negative
    retraction weights and grows monotonically. -/
theorem bilinear_equijoin_pen_lane_no_retraction {K₁ K₂ J : Type} [DecidableEq J]
    (k₁ : K₁ → J) (k₂ : K₂ → J) (A : Stream K₁) (B : Stream K₂)
    (hA : NonNegStream (D A)) (hB : NonNegStream (D B)) :
    NonNegStream (D (liftStream2 (zEquiJoin k₁ k₂) A B)) ∧
    MonotoneStream (liftStream2 (zEquiJoin k₁ k₂) A B) := by
  have hnr : NonNegStream (D (liftStream2 (zEquiJoin k₁ k₂) A B)) := by
    intro t
    rw [zEquiJoin_incremental_sound k₁ k₂ A B]
    simp only [incBilinearDelta]
    have hAp := nonneg_delta_implies_delay_nonneg A hA t
    have hBp := nonneg_delta_implies_delay_nonneg B hB t
    exact zAdd_preserves_nonneg _ _
      (zAdd_preserves_nonneg _ _
        (zEquiJoin_preserves_nonneg k₁ k₂ _ _ (hA t) hBp)
        (zEquiJoin_preserves_nonneg k₁ k₂ _ _ hAp (hB t)))
      (zEquiJoin_preserves_nonneg k₁ k₂ _ _ (hA t) (hB t))
  exact ⟨hnr, nonneg_delta_implies_monotone (liftStream2 (zEquiJoin k₁ k₂) A B) hnr⟩

/-- **Theorem 4k (`pen_lane_comp_no_retraction`)**:
    Composing any two pen-lane non-retracting stream operators yields a
    pen-lane non-retracting pipeline. -/
theorem pen_lane_comp_no_retraction {K₁ K₂ K₃ : Type}
    (F₁ : Stream K₁ → Stream K₂) (F₂ : Stream K₂ → Stream K₃)
    (h₁ : PenLaneNonRetracting F₁) (h₂ : PenLaneNonRetracting F₂) :
    PenLaneNonRetracting (fun s => F₂ (F₁ s)) := by
  intro s hs
  exact h₂ (F₁ s) (h₁ s hs)

/-! ============================================================================
    Part 5: Negative Controls (Fail-Closed Counterexamples)
    ============================================================================ -/

/-- Counterexample stream `A` for Negative Control 1: inserts key `0` at wave 0,
    stays constant afterward (strictly append-only). -/
def ncDiffStreamA : Stream Nat
  | _ => fun k => if k = 0 then 1 else 0

/-- Counterexample stream `B` for Negative Control 1: empty at wave 0,
    inserts key `0` at wave 1 (strictly append-only). -/
def ncDiffStreamB : Stream Nat
  | 0 => zZero
  | _ + 1 => fun k => if k = 0 then 1 else 0

/-- **Negative Control 1a (`neg_ctrl_difference_produces_retraction`)**:
    Non-monotone Z-set difference (`A - B`) over strictly append-only input
    streams (`NonNegStream (D A)` and `NonNegStream (D B)`) emits a negative
    retraction weight `-1` at wave 1, violating pen-lane non-retraction. -/
theorem neg_ctrl_difference_produces_retraction :
    NonNegStream (D ncDiffStreamA) ∧
    NonNegStream (D ncDiffStreamB) ∧
    D (liftStream2 zSub ncDiffStreamA ncDiffStreamB) 1 0 = -1 ∧
    ¬ NonNegStream (D (liftStream2 zSub ncDiffStreamA ncDiffStreamB)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t k
    cases t with
    | zero =>
        simp only [D, ncDiffStreamA, zDelay, zSub, zZero]
        split <;> omega
    | succ n =>
        simp only [D, ncDiffStreamA, zDelay, zSub]
        split <;> omega
  · intro t k
    cases t with
    | zero =>
        simp only [D, ncDiffStreamB, zDelay, zSub, zZero]
        omega
    | succ n =>
        cases n with
        | zero =>
            simp only [D, ncDiffStreamB, zDelay, zSub, zZero]
            split <;> omega
        | succ m =>
            simp only [D, ncDiffStreamB, zDelay, zSub]
            split <;> omega
  · decide
  · intro hnn
    have h1 := hnn 1 0
    have hval : D (liftStream2 zSub ncDiffStreamA ncDiffStreamB) 1 0 = -1 := by decide
    omega

/-- **Negative Control 1b (`neg_ctrl_negation_produces_retraction`)**:
    Unary Z-set negation `zNeg` maps a non-negative singleton Z-set to weight `-1`,
    violating `PreservesNonNeg`. -/
theorem neg_ctrl_negation_produces_retraction :
    ∃ a : ZSet Nat, NonNegZSet a ∧ zNeg a 0 = -1 ∧ ¬ NonNegZSet (zNeg a) := by
  refine ⟨fun k => if k = 0 then 1 else 0, ?_, by decide, ?_⟩
  · intro k
    dsimp only
    split <;> omega
  · intro hnn
    have h0 := hnn 0
    simp only [zNeg, ↓reduceIte] at h0
    omega

/-- Buggy incremental join delta that omits the `ΔA * ΔB` cross-term:
    `buggyJoinDelta(A, B) = ΔA * B_prev + A_prev * ΔB`. -/
def buggyJoinDelta {K : Type} (A B : Stream K) : Stream K :=
  fun t => zAdd (zJoin (D A t) (zDelay B t)) (zJoin (zDelay A t) (D B t))

/-- Counterexample stream for Negative Control 2: starts at `0` at wave 0,
    inserts key `0` with weight `+1` at wave 1. -/
def ncSimulStream : Stream Nat
  | 0 => zZero
  | _ + 1 => fun k => if k = 0 then 1 else 0

/-- **Negative Control 2 (`neg_ctrl_missing_cross_term_corrupts_join`)**:
    Omitting the `ΔA * ΔB` cross-term corrupts simultaneous updates on streams
    starting at `0`: at wave 1, the buggy delta emits `0` instead of `+1`,
    and integrating the buggy delta diverges from the true batch join `A * B`. -/
theorem neg_ctrl_missing_cross_term_corrupts_join :
    StartsAtZero ncSimulStream ∧
    buggyJoinDelta ncSimulStream ncSimulStream 1 0 = 0 ∧
    D (liftStream2 zJoin ncSimulStream ncSimulStream) 1 0 = 1 ∧
    buggyJoinDelta ncSimulStream ncSimulStream 1 0 ≠
      D (liftStream2 zJoin ncSimulStream ncSimulStream) 1 0 ∧
    I (buggyJoinDelta ncSimulStream ncSimulStream) ≠
      liftStream2 zJoin ncSimulStream ncSimulStream := by
  refine ⟨rfl, by decide, by decide, by decide, ?_⟩
  intro heq
  have h10 : I (buggyJoinDelta ncSimulStream ncSimulStream) 1 0 =
      liftStream2 zJoin ncSimulStream ncSimulStream 1 0 :=
    congrFun (congrFun heq 1) 0
  have hL : I (buggyJoinDelta ncSimulStream ncSimulStream) 1 0 = 0 := by decide
  have hR : liftStream2 zJoin ncSimulStream ncSimulStream 1 0 = 1 := by decide
  omega

/-! ============================================================================
    Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.DbspZsetIncrementalSound.zset_add_assoc' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.zset_add_assoc

/--
info: 'ZedVerify.DbspZsetIncrementalSound.zset_add_comm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.zset_add_comm

/--
info: 'ZedVerify.DbspZsetIncrementalSound.zset_zero_add' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.zset_zero_add

/--
info: 'ZedVerify.DbspZsetIncrementalSound.zset_add_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.zset_add_zero

/--
info: 'ZedVerify.DbspZsetIncrementalSound.zset_add_neg' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.zset_add_neg

/--
info: 'ZedVerify.DbspZsetIncrementalSound.zset_neg_add' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.zset_neg_add

/--
info: 'ZedVerify.DbspZsetIncrementalSound.zset_sub_eq_add_neg' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.zset_sub_eq_add_neg

/--
info: 'ZedVerify.DbspZsetIncrementalSound.dbsp_D_I_eq_id' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.dbsp_D_I_eq_id

/--
info: 'ZedVerify.DbspZsetIncrementalSound.dbsp_I_D_eq_id' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.dbsp_I_D_eq_id

/--
info: 'ZedVerify.DbspZsetIncrementalSound.dbsp_zero_init_D_I_and_I_D' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.dbsp_zero_init_D_I_and_I_D

/--
info: 'ZedVerify.DbspZsetIncrementalSound.dbsp_D_linear' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.dbsp_D_linear

/--
info: 'ZedVerify.DbspZsetIncrementalSound.dbsp_I_linear' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.dbsp_I_linear

/--
info: 'ZedVerify.DbspZsetIncrementalSound.linear_op_preserves_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.linear_op_preserves_zero

/--
info: 'ZedVerify.DbspZsetIncrementalSound.linear_op_preserves_neg' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.linear_op_preserves_neg

/--
info: 'ZedVerify.DbspZsetIncrementalSound.linear_op_preserves_sub' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.linear_op_preserves_sub

/--
info: 'ZedVerify.DbspZsetIncrementalSound.linear_op_incremental_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.linear_op_incremental_eq

/--
info: 'ZedVerify.DbspZsetIncrementalSound.linear_op_ivm_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.linear_op_ivm_sound

/--
info: 'ZedVerify.DbspZsetIncrementalSound.linear_comp_linear' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.linear_comp_linear

/--
info: 'ZedVerify.DbspZsetIncrementalSound.zFilter_linear' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.zFilter_linear

/--
info: 'ZedVerify.DbspZsetIncrementalSound.zFilter_incremental_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.zFilter_incremental_sound

/--
info: 'ZedVerify.DbspZsetIncrementalSound.zMap_linear' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.zMap_linear

/--
info: 'ZedVerify.DbspZsetIncrementalSound.zMap_incremental_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.zMap_incremental_sound

/--
info: 'ZedVerify.DbspZsetIncrementalSound.zProject_linear' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.zProject_linear

/--
info: 'ZedVerify.DbspZsetIncrementalSound.zProject_incremental_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.zProject_incremental_sound

/--
info: 'ZedVerify.DbspZsetIncrementalSound.bilinear_delta_three_term' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.bilinear_delta_three_term

/--
info: 'ZedVerify.DbspZsetIncrementalSound.bilinear_delta_altneu_equiv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.bilinear_delta_altneu_equiv

/--
info: 'ZedVerify.DbspZsetIncrementalSound.bilinear_ivm_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.bilinear_ivm_sound

/--
info: 'ZedVerify.DbspZsetIncrementalSound.zJoin_bilinear' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.zJoin_bilinear

/--
info: 'ZedVerify.DbspZsetIncrementalSound.zJoin_incremental_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.zJoin_incremental_sound

/--
info: 'ZedVerify.DbspZsetIncrementalSound.zEquiJoin_bilinear' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.zEquiJoin_bilinear

/--
info: 'ZedVerify.DbspZsetIncrementalSound.zEquiJoin_incremental_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.zEquiJoin_incremental_sound

/--
info: 'ZedVerify.DbspZsetIncrementalSound.zFilter_preserves_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.zFilter_preserves_nonneg

/--
info: 'ZedVerify.DbspZsetIncrementalSound.zMap_preserves_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.zMap_preserves_nonneg

/--
info: 'ZedVerify.DbspZsetIncrementalSound.zProject_preserves_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.zProject_preserves_nonneg

/--
info: 'ZedVerify.DbspZsetIncrementalSound.zAdd_preserves_nonneg' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.zAdd_preserves_nonneg

/--
info: 'ZedVerify.DbspZsetIncrementalSound.zJoin_preserves_nonneg' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.zJoin_preserves_nonneg

/--
info: 'ZedVerify.DbspZsetIncrementalSound.zEquiJoin_preserves_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.zEquiJoin_preserves_nonneg

/--
info: 'ZedVerify.DbspZsetIncrementalSound.dbsp_I_preserves_nonneg' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.dbsp_I_preserves_nonneg

/--
info: 'ZedVerify.DbspZsetIncrementalSound.linear_pen_lane_no_retraction' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.linear_pen_lane_no_retraction

/--
info: 'ZedVerify.DbspZsetIncrementalSound.bilinear_join_pen_lane_no_retraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.bilinear_join_pen_lane_no_retraction

/--
info: 'ZedVerify.DbspZsetIncrementalSound.bilinear_equijoin_pen_lane_no_retraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.bilinear_equijoin_pen_lane_no_retraction

/--
info: 'ZedVerify.DbspZsetIncrementalSound.pen_lane_comp_no_retraction' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.pen_lane_comp_no_retraction

/--
info: 'ZedVerify.DbspZsetIncrementalSound.neg_ctrl_difference_produces_retraction' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.neg_ctrl_difference_produces_retraction

/--
info: 'ZedVerify.DbspZsetIncrementalSound.neg_ctrl_negation_produces_retraction' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.neg_ctrl_negation_produces_retraction

/--
info: 'ZedVerify.DbspZsetIncrementalSound.neg_ctrl_missing_cross_term_corrupts_join' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DbspZsetIncrementalSound.neg_ctrl_missing_cross_term_corrupts_join

end ZedVerify.DbspZsetIncrementalSound
