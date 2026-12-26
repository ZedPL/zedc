/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  DBSP Z-Set Abelian-Group Incremental Differentiation, Integration & Retraction Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/DbspZSetIncrementalRetractSound.lean

  Complete zero-trust, zero-import formal proofs over finite-support Z-sets
  (finite maps `K → Int` with pointwise addition and negation):

    Part 1 — Finite-Support Z-Sets (`ZSet K`) as an Abelian Group & Z-Module
      - Explicit finite-support invariant `FinSupport f := ∃ supp : List K, ∀ k, k ∉ supp → f k = 0`
      - Pointwise operations: `zZero`, `zSingleton`, `zAdd`, `zNeg`, `zSub`, `zScale`
      - Full Abelian group laws (`zAdd_assoc`, `zAdd_comm`, `zZero_add`, `zAdd_zero`,
        `zAdd_neg_cancel`, `zNeg_add_cancel`, `zNeg_zero`, `zNeg_neg`, `zNeg_add`,
        `zSub_self`, `zAdd_sub_cancel`, `zSub_add_cancel`)
      - Pointwise retraction cancellation (`zRetract_cancels_insert`)

    Part 2 — Concrete Executable Finite Association Map (`AssocZSet K`) & Compaction
      - Concrete runtime finite map `AssocZSet K := List (K × Int)` with `lookup`,
        `toZSet`, `add`, `neg`, `sub`, `filter`, `mapKeys`, `join`, and `compact`
      - Exact homomorphism theorems preserving `ZSet` semantics across all runtime ops
      - Compaction preserves exact `ZSet` semantics, eliminates all zero-weight retracted
        entries (`compact_no_zeros`), and collapses `a ++ neg a` to `[]` (`compact_retract_empty`)

    Part 3 — Discrete-Time Streams, Delay (`zDelay`), Integration (`I`), Differentiation (`D`)
      - Fundamental Theorem of DBSP Calculus:
          * `dbsp_I_D_eq_id` : `I (D s) = s`
          * `dbsp_D_I_eq_id` : `D (I s) = s`
      - Linearity of `zDelay`, `D`, and `I` over stream addition, negation, and subtraction
      - Stream retraction cancellation (`dbsp_retract_delta_cancels_integral`)

    Part 4 — Linear Operators Commute with `D` and `I`
      - General theorems for any `IsLinear op`:
          * `linear_commutes_zDelay` : `lift1 op (zDelay s) = zDelay (lift1 op s)`
          * `linear_commutes_D`      : `D (lift1 op s) = lift1 op (D s)`
          * `linear_commutes_I`      : `I (lift1 op s) = lift1 op (I s)`
          * `linear_ivm_sound`       : `I (lift1 op (D s)) = lift1 op s`
      - Concrete linear Z-set operators: `zFilter`, `zNeg`, `zScale`, and `AssocZSet.mapKeys`

    Part 5 — Bilinear Operators & Join Inclusion-Exclusion Differentiation
      - General theorem for any `IsBilinear op`:
          * `bilinear_diff_inclusion_exclusion`:
              `D(a ⋈ b) = D(a) ⋈ b + a ⋈ D(b) - D(a) ⋈ D(b)`
          * Equivalence with delayed three-term and AltNeu two-term forms
          * `bilinear_ivm_inclusion_exclusion_sound`:
              `I(D(a) ⋈ b + a ⋈ D(b) - D(a) ⋈ D(b)) = a ⋈ b`
      - Concrete finite-support joins: `zJoin` (Cartesian), `zEquiJoin`, `zThetaJoin`

    Part 6 — Fail-Closed Negative Controls
      - NC1: Omitting `- D(a) ⋈ D(b)` double-counts simultaneous insertions (`1 ≠ 2`)
      - NC2: Adding `+ D(a) ⋈ D(b)` instead of subtracting corrupts join (`1 ≠ 3`)
      - NC3: Non-linear `zDistinct` fails `D (lift1 zDistinct s) = lift1 zDistinct (D s)`
      - NC4: Unsigned `Nat`-clamped streams without negation break `I(D(s)) = s` on retraction

    Part 7 — Master Soundness Theorem & Zero-Trust Axiom Audit
-/

namespace ZedVerify.DbspZSetIncrementalRetractSound

/-! ============================================================================
    PART 1: Finite-Support Z-Sets (`ZSet K`) as an Abelian Group & Z-Module
    ============================================================================ -/

/-- Finite-support predicate: `f : K → Int` is zero outside some finite list of keys. -/
def FinSupport {K : Type} (f : K → Int) : Prop :=
  ∃ supp : List K, ∀ k : K, k ∉ supp → f k = 0

/-- A Z-set over key type `K` is a finite map `K → Int` (a function with finite support). -/
abbrev ZSet (K : Type) : Type := { f : K → Int // FinSupport f }

/-- Lookup the integer multiplicity (weight) of key `k` in Z-set `a`. -/
def zWeight {K : Type} (a : ZSet K) (k : K) : Int := a.val k

/-- Extensionality for finite-support Z-sets. -/
theorem ZSet.ext {K : Type} {a b : ZSet K} (h : ∀ k : K, a.val k = b.val k) : a = b :=
  Subtype.ext (funext h)

/-- The empty Z-set (zero everywhere, supported on `[]`). -/
def zZero {K : Type} : ZSet K :=
  ⟨fun _ => 0, ⟨[], fun _ _ => rfl⟩⟩

/-- Singleton Z-set mapping `k₀` to weight `w` and all other keys to `0`. -/
def zSingleton {K : Type} [DecidableEq K] (k₀ : K) (w : Int) : ZSet K :=
  ⟨fun k => if k = k₀ then w else 0,
   ⟨[k₀], fun k hk => by
     have hne : k ≠ k₀ := fun heq => hk (by simp [heq])
     simp [hne]⟩⟩

/-- Pointwise addition of two finite-support Z-sets. -/
def zAdd {K : Type} (a b : ZSet K) : ZSet K :=
  ⟨fun k => a.val k + b.val k,
   match a.property, b.property with
   | ⟨sa, hsa⟩, ⟨sb, hsb⟩ =>
     ⟨sa ++ sb, fun k hk => by
       have hna : k ∉ sa := fun h => hk (List.mem_append_left sb h)
       have hnb : k ∉ sb := fun h => hk (List.mem_append_right sa h)
       simp [hsa k hna, hsb k hnb]⟩⟩

/-- Pointwise negation (retraction) of a finite-support Z-set. -/
def zNeg {K : Type} (a : ZSet K) : ZSet K :=
  ⟨fun k => -a.val k,
   match a.property with
   | ⟨sa, hsa⟩ => ⟨sa, fun k hk => by simp [hsa k hk]⟩⟩

/-- Pointwise subtraction of two finite-support Z-sets: `a - b = a + (-b)`. -/
def zSub {K : Type} (a b : ZSet K) : ZSet K :=
  zAdd a (zNeg b)

/-- Pointwise integer scalar multiplication on a finite-support Z-set. -/
def zScale {K : Type} (c : Int) (a : ZSet K) : ZSet K :=
  ⟨fun k => c * a.val k,
   match a.property with
   | ⟨sa, hsa⟩ => ⟨sa, fun k hk => by simp [hsa k hk]⟩⟩

@[simp] theorem zZero_val {K : Type} (k : K) : (zZero : ZSet K).val k = 0 := rfl
@[simp] theorem zAdd_val {K : Type} (a b : ZSet K) (k : K) :
    (zAdd a b).val k = a.val k + b.val k := rfl
@[simp] theorem zNeg_val {K : Type} (a : ZSet K) (k : K) :
    (zNeg a).val k = -a.val k := rfl
@[simp] theorem zSub_val {K : Type} (a b : ZSet K) (k : K) :
    (zSub a b).val k = a.val k + -b.val k := rfl
@[simp] theorem zScale_val {K : Type} (c : Int) (a : ZSet K) (k : K) :
    (zScale c a).val k = c * a.val k := rfl

-- Abelian group laws on `ZSet K`

theorem zAdd_assoc {K : Type} (a b c : ZSet K) :
    zAdd (zAdd a b) c = zAdd a (zAdd b c) := by
  apply ZSet.ext; intro k; simp [Int.add_assoc]

theorem zAdd_comm {K : Type} (a b : ZSet K) :
    zAdd a b = zAdd b a := by
  apply ZSet.ext; intro k; simp [Int.add_comm]

theorem zZero_add {K : Type} (a : ZSet K) :
    zAdd zZero a = a := by
  apply ZSet.ext; intro k; simp

theorem zAdd_zero {K : Type} (a : ZSet K) :
    zAdd a zZero = a := by
  apply ZSet.ext; intro k; simp

theorem zAdd_neg_cancel {K : Type} (a : ZSet K) :
    zAdd a (zNeg a) = zZero := by
  apply ZSet.ext; intro k; simp; omega

theorem zNeg_add_cancel {K : Type} (a : ZSet K) :
    zAdd (zNeg a) a = zZero := by
  apply ZSet.ext; intro k; simp; omega

theorem zNeg_zero {K : Type} :
    zNeg (zZero : ZSet K) = zZero := by
  apply ZSet.ext; intro k; simp

theorem zNeg_neg {K : Type} (a : ZSet K) :
    zNeg (zNeg a) = a := by
  apply ZSet.ext; intro k; simp

theorem zNeg_add {K : Type} (a b : ZSet K) :
    zNeg (zAdd a b) = zAdd (zNeg a) (zNeg b) := by
  apply ZSet.ext; intro k; simp [Int.neg_add]

theorem zSub_eq_add_neg {K : Type} (a b : ZSet K) :
    zSub a b = zAdd a (zNeg b) := rfl

theorem zSub_self {K : Type} (a : ZSet K) :
    zSub a a = zZero := by
  apply ZSet.ext; intro k; simp; omega

theorem zSub_zero {K : Type} (a : ZSet K) :
    zSub a zZero = a := by
  apply ZSet.ext; intro k; simp

theorem zZero_sub {K : Type} (a : ZSet K) :
    zSub zZero a = zNeg a := by
  apply ZSet.ext; intro k; simp

theorem zAdd_sub_cancel {K : Type} (a b : ZSet K) :
    zSub (zAdd a b) b = a := by
  apply ZSet.ext; intro k; simp; omega

theorem zSub_add_cancel {K : Type} (a b : ZSet K) :
    zAdd (zSub a b) b = a := by
  apply ZSet.ext; intro k; simp; omega

theorem zRetract_cancels_insert {K : Type} (state delta : ZSet K) :
    zAdd (zAdd state delta) (zNeg delta) = state :=
  zAdd_sub_cancel state delta

-- Z-module laws for `zScale`

theorem zScale_zero {K : Type} (a : ZSet K) : zScale 0 a = zZero := by
  apply ZSet.ext; intro k; simp

theorem zScale_one {K : Type} (a : ZSet K) : zScale 1 a = a := by
  apply ZSet.ext; intro k; simp

theorem zScale_neg_one {K : Type} (a : ZSet K) : zScale (-1) a = zNeg a := by
  apply ZSet.ext; intro k; simp

theorem zScale_add_right {K : Type} (c : Int) (a b : ZSet K) :
    zScale c (zAdd a b) = zAdd (zScale c a) (zScale c b) := by
  apply ZSet.ext; intro k; simp [Int.mul_add]

theorem zScale_add_left {K : Type} (c₁ c₂ : Int) (a : ZSet K) :
    zScale (c₁ + c₂) a = zAdd (zScale c₁ a) (zScale c₂ a) := by
  apply ZSet.ext; intro k; simp [Int.add_mul]

theorem zScale_mul {K : Type} (c₁ c₂ : Int) (a : ZSet K) :
    zScale (c₁ * c₂) a = zScale c₁ (zScale c₂ a) := by
  apply ZSet.ext; intro k; simp [Int.mul_assoc]


/-! ============================================================================
    PART 2: Concrete Executable Finite Map (`AssocZSet K`) & Compaction Bridge
    ============================================================================ -/

/-- Concrete runtime finite-map representation of a Z-set as a list of `(key, weight)` pairs. -/
abbrev AssocZSet (K : Type) : Type := List (K × Int)

namespace AssocZSet

/-- Evaluate the total weight of key `k` in an association-list Z-set. -/
def lookup {K : Type} [DecidableEq K] (m : AssocZSet K) (k : K) : Int :=
  match m with
  | [] => 0
  | (k', w) :: rest => (if k = k' then w else 0) + lookup rest k

theorem lookup_nil {K : Type} [DecidableEq K] (k : K) :
    lookup ([] : AssocZSet K) k = 0 := rfl

theorem lookup_cons {K : Type} [DecidableEq K] (k' : K) (w : Int) (rest : AssocZSet K) (k : K) :
    lookup ((k', w) :: rest) k = (if k = k' then w else 0) + lookup rest k := rfl

theorem lookup_append {K : Type} [DecidableEq K] (a b : AssocZSet K) (k : K) :
    lookup (a ++ b) k = lookup a k + lookup b k := by
  induction a with
  | nil => simp [lookup]
  | cons hd tl ih =>
    cases hd with
    | mk k' w =>
      simp [lookup, ih, Int.add_assoc]

theorem lookup_finSupport {K : Type} [DecidableEq K] (m : AssocZSet K) :
    FinSupport (lookup m) := by
  refine ⟨m.map Prod.fst, ?_⟩
  induction m with
  | nil => intro k _; rfl
  | cons hd tl ih =>
    cases hd with
    | mk k' w =>
      intro k hk
      simp only [List.map_cons, List.mem_cons, not_or] at hk
      have hne : k ≠ k' := hk.1
      have htl : lookup tl k = 0 := ih k hk.2
      simp [lookup, hne, htl]

/-- Abstraction map from concrete `AssocZSet K` to canonical finite-support `ZSet K`. -/
def toZSet {K : Type} [DecidableEq K] (m : AssocZSet K) : ZSet K :=
  ⟨lookup m, lookup_finSupport m⟩

def empty {K : Type} : AssocZSet K := []
def add {K : Type} (a b : AssocZSet K) : AssocZSet K := a ++ b
def neg {K : Type} (a : AssocZSet K) : AssocZSet K := a.map (fun (k, w) => (k, -w))
def sub {K : Type} (a b : AssocZSet K) : AssocZSet K := a ++ neg b
def filter {K : Type} (p : K → Bool) (a : AssocZSet K) : AssocZSet K :=
  List.filter (fun (k, _) => p k) a
def mapKeys {K L : Type} (f : K → L) (a : AssocZSet K) : AssocZSet L :=
  a.map (fun (k, w) => (f k, w))
def join {K₁ K₂ : Type} (a : AssocZSet K₁) (b : AssocZSet K₂) : AssocZSet (K₁ × K₂) :=
  a.flatMap (fun (k₁, w₁) => b.map (fun (k₂, w₂) => ((k₁, k₂), w₁ * w₂)))

/-- Insert/coalesce a single `(k, w)` entry into a compacted list, pruning zero weights. -/
def insertCompact {K : Type} [DecidableEq K] (k : K) (w : Int) (acc : AssocZSet K) : AssocZSet K :=
  if w = 0 then acc
  else
    match acc with
    | [] => [(k, w)]
    | (k', w') :: rest =>
      if k = k' then
        let sum := w + w'
        if sum = 0 then rest else (k', sum) :: rest
      else
        (k', w') :: insertCompact k w rest

/-- Compact an `AssocZSet` by coalescing duplicate keys and dropping zero-weight retractions. -/
def compact {K : Type} [DecidableEq K] (m : AssocZSet K) : AssocZSet K :=
  match m with
  | [] => []
  | (k, w) :: rest => insertCompact k w (compact rest)

-- Homomorphism proofs from `AssocZSet` to `ZSet`

theorem toZSet_empty {K : Type} [DecidableEq K] :
    toZSet (empty : AssocZSet K) = zZero := by
  apply ZSet.ext; intro k; rfl

theorem toZSet_add {K : Type} [DecidableEq K] (a b : AssocZSet K) :
    toZSet (add a b) = zAdd (toZSet a) (toZSet b) := by
  apply ZSet.ext; intro k
  exact lookup_append a b k

theorem lookup_neg {K : Type} [DecidableEq K] (a : AssocZSet K) (k : K) :
    lookup (neg a) k = -lookup a k := by
  induction a with
  | nil => simp [neg, lookup]
  | cons hd tl ih =>
    cases hd with
    | mk k' w =>
      simp only [neg, List.map_cons, lookup]
      change (if k = k' then -w else 0) + lookup (neg tl) k = -((if k = k' then w else 0) + lookup tl k)
      rw [ih]
      by_cases h : k = k'
      · simp [h, Int.neg_add]
      · simp [h]

theorem toZSet_neg {K : Type} [DecidableEq K] (a : AssocZSet K) :
    toZSet (neg a) = zNeg (toZSet a) := by
  apply ZSet.ext; intro k
  exact lookup_neg a k

theorem toZSet_sub {K : Type} [DecidableEq K] (a b : AssocZSet K) :
    toZSet (sub a b) = zSub (toZSet a) (toZSet b) := by
  unfold sub zSub
  rw [← toZSet_neg]
  exact toZSet_add a (neg b)

theorem lookup_filter {K : Type} [DecidableEq K] (p : K → Bool) (a : AssocZSet K) (k : K) :
    lookup (filter p a) k = if p k then lookup a k else 0 := by
  induction a with
  | nil => simp [filter, lookup]
  | cons hd tl ih =>
    cases hd with
    | mk k' w =>
      unfold filter
      simp only [List.filter_cons]
      by_cases hp : p k' = true
      · simp only [hp, ↓reduceIte, lookup]
        change (if k = k' then w else 0) + lookup (filter p tl) k =
               if p k = true then (if k = k' then w else 0) + lookup tl k else 0
        rw [ih]
        by_cases hk : k = k'
        · subst hk; simp [hp]
        · by_cases hpk : p k = true <;> simp [hk, hpk]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        change lookup (filter p tl) k =
               if p k = true then (if k = k' then w else 0) + lookup tl k else 0
        rw [ih]
        by_cases hk : k = k'
        · subst hk; simp [hp]
        · by_cases hpk : p k = true <;> simp [hk, hpk]

theorem toZSet_mapKeys_add {K L : Type} [DecidableEq K] [DecidableEq L]
    (f : K → L) (a b : AssocZSet K) :
    toZSet (mapKeys f (add a b)) = zAdd (toZSet (mapKeys f a)) (toZSet (mapKeys f b)) := by
  unfold mapKeys add
  rw [List.map_append]
  exact toZSet_add (a.map (fun (k, w) => (f k, w))) (b.map (fun (k, w) => (f k, w)))

theorem toZSet_mapKeys_neg {K L : Type} [DecidableEq K] [DecidableEq L]
    (f : K → L) (a : AssocZSet K) :
    toZSet (mapKeys f (neg a)) = zNeg (toZSet (mapKeys f a)) := by
  apply ZSet.ext; intro l
  change lookup (mapKeys f (neg a)) l = -lookup (mapKeys f a) l
  induction a with
  | nil => simp [mapKeys, neg, lookup]
  | cons hd tl ih =>
    cases hd with
    | mk k' w =>
      simp only [mapKeys, neg, List.map_cons, lookup] at *
      rw [ih]
      by_cases h : l = f k'
      · simp [h, Int.neg_add]
      · simp [h]

theorem lookup_join_row {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    (k₁' : K₁) (w₁ : Int) (b : AssocZSet K₂) (k : K₁ × K₂) :
    lookup (b.map (fun (k₂, w₂) => ((k₁', k₂), w₁ * w₂))) k =
      (if k.1 = k₁' then w₁ else 0) * lookup b k.2 := by
  induction b with
  | nil => simp [lookup]
  | cons hd tl ih =>
    cases hd with
    | mk k₂' w₂ =>
      simp only [List.map_cons, lookup]
      rw [ih]
      cases k with
      | mk k₁ k₂ =>
        simp only
        by_cases h1 : k₁ = k₁' <;> by_cases h2 : k₂ = k₂' <;> simp [h1, h2, Int.mul_add]

theorem lookup_join {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    (a : AssocZSet K₁) (b : AssocZSet K₂) (k : K₁ × K₂) :
    lookup (join a b) k = lookup a k.1 * lookup b k.2 := by
  induction a with
  | nil => simp [join, lookup]
  | cons hd tl ih =>
    cases hd with
    | mk k₁' w₁ =>
      simp only [join, List.flatMap_cons]
      rw [lookup_append, lookup_join_row]
      change (if k.1 = k₁' then w₁ else 0) * lookup b k.2 + lookup (join tl b) k =
             ((if k.1 = k₁' then w₁ else 0) + lookup tl k.1) * lookup b k.2
      rw [ih, Int.add_mul]

theorem lookup_insertCompact {K : Type} [DecidableEq K]
    (k₀ : K) (w : Int) (acc : AssocZSet K) (k : K) :
    lookup (insertCompact k₀ w acc) k = (if k = k₀ then w else 0) + lookup acc k := by
  unfold insertCompact
  by_cases hw : w = 0
  · simp [hw]
  · simp only [hw, ↓reduceIte]
    induction acc with
    | nil => simp [lookup]
    | cons hd tl ih =>
      cases hd with
      | mk k' w' =>
        by_cases hkk' : k₀ = k'
        · subst hkk'
          simp only [↓reduceIte]
          by_cases hsum : w + w' = 0
          · simp only [hsum, ↓reduceIte, lookup]
            by_cases hk : k = k₀
            · subst hk; simp; omega
            · simp [hk]
          · simp only [hsum, ↓reduceIte, lookup]
            by_cases hk : k = k₀
            · subst hk; simp [Int.add_assoc]
            · simp [hk]
        · simp only [hkk', ↓reduceIte, lookup]
          change (if k = k' then w' else 0) + lookup (insertCompact k₀ w tl) k =
                 (if k = k₀ then w else 0) + ((if k = k' then w' else 0) + lookup tl k)
          have hstep : lookup (insertCompact k₀ w tl) k = (if k = k₀ then w else 0) + lookup tl k := by
            unfold insertCompact
            simp only [hw, ↓reduceIte]
            exact ih
          rw [hstep]
          omega

theorem toZSet_compact {K : Type} [DecidableEq K] (m : AssocZSet K) :
    toZSet (compact m) = toZSet m := by
  apply ZSet.ext; intro k
  change lookup (compact m) k = lookup m k
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk k' w =>
      simp only [compact, lookup]
      rw [lookup_insertCompact, ih]

theorem insertCompact_no_zeros {K : Type} [DecidableEq K]
    (k₀ : K) (w : Int) (acc : AssocZSet K)
    (hacc : ∀ p ∈ acc, p.2 ≠ 0) :
    ∀ p ∈ insertCompact k₀ w acc, p.2 ≠ 0 := by
  unfold insertCompact
  by_cases hw : w = 0
  · simp only [hw, ↓reduceIte]; exact hacc
  · simp only [hw, ↓reduceIte]
    induction acc with
    | nil =>
      intro p hp
      simp at hp
      rcases hp with rfl
      exact hw
    | cons hd tl ih =>
      cases hd with
      | mk k' w' =>
        have hhd : w' ≠ 0 := hacc (k', w') (by simp)
        have htl : ∀ p ∈ tl, p.2 ≠ 0 := fun p hp => hacc p (List.mem_cons_of_mem _ hp)
        by_cases hkk' : k₀ = k'
        · subst hkk'
          simp only [↓reduceIte]
          by_cases hsum : w + w' = 0
          · simp only [hsum, ↓reduceIte]; exact htl
          · simp only [hsum, ↓reduceIte]
            intro p hp
            simp at hp
            rcases hp with rfl | hp
            · exact hsum
            · exact htl p hp
        · simp only [hkk', ↓reduceIte]
          intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact hhd
          · have hstep : ∀ q ∈ insertCompact k₀ w tl, q.2 ≠ 0 := by
              unfold insertCompact
              simp only [hw, ↓reduceIte]
              exact ih htl
            exact hstep p hp

/-- Every remaining entry in `compact m` has strictly non-zero weight. -/
theorem compact_no_zeros {K : Type} [DecidableEq K] (m : AssocZSet K) :
    ∀ p ∈ compact m, p.2 ≠ 0 := by
  induction m with
  | nil => intro p hp; cases hp
  | cons hd tl ih =>
    cases hd with
    | mk k w =>
      exact insertCompact_no_zeros k w (compact tl) ih

/-- Helper: keys in `insertCompact k w acc` are unique if `acc` has unique keys. -/
theorem insertCompact_nodup {K : Type} [DecidableEq K]
    (k₀ : K) (w : Int) (acc : AssocZSet K)
    (hnodup : (acc.map Prod.fst).Nodup) :
    ((insertCompact k₀ w acc).map Prod.fst).Nodup := by
  unfold insertCompact
  by_cases hw : w = 0
  · simp [hw]; exact hnodup
  · simp only [hw, ↓reduceIte]
    induction acc with
    | nil => simp
    | cons hd tl ih =>
      cases hd with
      | mk k' w' =>
        simp only [List.map_cons, List.nodup_cons] at hnodup
        by_cases hkk' : k₀ = k'
        · subst hkk'
          simp only [↓reduceIte]
          by_cases hsum : w + w' = 0
          · simp only [hsum, ↓reduceIte]; exact hnodup.2
          · simp only [hsum, ↓reduceIte, List.map_cons, List.nodup_cons]
            exact hnodup
        · simp only [hkk', ↓reduceIte, List.map_cons, List.nodup_cons]
          have hsub : ((insertCompact k₀ w tl).map Prod.fst).Nodup := by
            unfold insertCompact; simp only [hw, ↓reduceIte]; exact ih hnodup.2
          refine ⟨?_, hsub⟩
          intro hmem
          have hmem_sub : ∀ k ∈ (insertCompact k₀ w tl).map Prod.fst,
              k = k₀ ∨ k ∈ tl.map Prod.fst := by
            clear hmem hsub ih hnodup
            intro k hk
            induction tl with
            | nil =>
              simp [insertCompact, hw] at hk
              exact Or.inl hk
            | cons hd2 tl2 ih2 =>
              cases hd2 with
              | mk k2 w2 =>
                unfold insertCompact at hk
                simp only [hw, ↓reduceIte] at hk
                by_cases h02 : k₀ = k2
                · subst h02
                  simp only [↓reduceIte] at hk
                  by_cases hs2 : w + w2 = 0
                  · simp only [hs2, ↓reduceIte] at hk
                    exact Or.inr (List.mem_cons_of_mem _ hk)
                  · simp only [hs2, ↓reduceIte, List.map_cons, List.mem_cons] at hk
                    rcases hk with rfl | hk
                    · exact Or.inl rfl
                    · exact Or.inr (List.mem_cons_of_mem _ hk)
                · simp only [h02, ↓reduceIte, List.map_cons, List.mem_cons] at hk
                  rcases hk with rfl | hk
                  · exact Or.inr (List.mem_cons_self ..)
                  · rcases ih2 hk with rfl | hk2
                    · exact Or.inl rfl
                    · exact Or.inr (List.mem_cons_of_mem _ hk2)
          rcases hmem_sub k' hmem with heq | htl_mem
          · exact hkk' heq.symm
          · exact hnodup.1 htl_mem

theorem compact_nodup {K : Type} [DecidableEq K] (m : AssocZSet K) :
    ((compact m).map Prod.fst).Nodup := by
  induction m with
  | nil => simp [compact]
  | cons hd tl ih =>
    cases hd with
    | mk k w => exact insertCompact_nodup k w (compact tl) ih

theorem lookup_eq_of_nodup_cons {K : Type} [DecidableEq K]
    (k : K) (w : Int) (rest : AssocZSet K) (hnot : k ∉ rest.map Prod.fst) :
    lookup ((k, w) :: rest) k = w := by
  have hrest : lookup rest k = 0 := by
    induction rest with
    | nil => rfl
    | cons hd tl ih =>
      cases hd with
      | mk k' w' =>
        simp only [List.map_cons, List.mem_cons, not_or] at hnot
        simp [lookup, hnot.1, ih hnot.2]
  simp [lookup, hrest]

/-- If every key has weight 0, compaction collapses the finite map to the empty list `[]`. -/
theorem compact_eq_nil_of_zero {K : Type} [DecidableEq K] (m : AssocZSet K)
    (hzero : toZSet m = zZero) :
    compact m = [] := by
  have hcz : toZSet (compact m) = zZero := by rw [toZSet_compact, hzero]
  have hnz := compact_no_zeros m
  have hnd := compact_nodup m
  cases hc : compact m with
  | nil => rfl
  | cons hd tl =>
    cases hd with
    | mk k w =>
      rw [hc] at hcz hnz hnd
      have hw0 : w ≠ 0 := hnz (k, w) (by simp)
      simp only [List.map_cons, List.nodup_cons] at hnd
      have hlk : lookup ((k, w) :: tl) k = w := lookup_eq_of_nodup_cons k w tl hnd.1
      have h0 : lookup ((k, w) :: tl) k = 0 := congrArg (fun z => z.val k) hcz
      exact absurd (hlk.symm.trans h0) hw0

/-- Full retraction (`a ++ neg a`) compacts to the empty finite map `[]`. -/
theorem compact_retract_empty {K : Type} [DecidableEq K] (a : AssocZSet K) :
    compact (add a (neg a)) = [] := by
  apply compact_eq_nil_of_zero
  rw [toZSet_add, toZSet_neg, zAdd_neg_cancel]

end AssocZSet


/-! ============================================================================
    PART 3: Discrete-Time Streams, Delay (`zDelay`), `I`, and `D`
    ============================================================================ -/

/-- A discrete-time stream of values indexed by logical timestamp `t : Nat`. -/
abbrev Stream (A : Type) : Type := Nat → A

/-- Zero stream of Z-sets. -/
def sZero {K : Type} : Stream (ZSet K) := fun _ => zZero

/-- Pointwise stream addition. -/
def sAdd {K : Type} (a b : Stream (ZSet K)) : Stream (ZSet K) :=
  fun t => zAdd (a t) (b t)

/-- Pointwise stream negation. -/
def sNeg {K : Type} (a : Stream (ZSet K)) : Stream (ZSet K) :=
  fun t => zNeg (a t)

/-- Pointwise stream subtraction. -/
def sSub {K : Type} (a b : Stream (ZSet K)) : Stream (ZSet K) :=
  fun t => zSub (a t) (b t)

theorem Stream.ext {A : Type} {a b : Stream A} (h : ∀ t : Nat, a t = b t) : a = b :=
  funext h

theorem sAdd_assoc {K : Type} (a b c : Stream (ZSet K)) :
    sAdd (sAdd a b) c = sAdd a (sAdd b c) :=
  Stream.ext fun t => zAdd_assoc (a t) (b t) (c t)

theorem sAdd_comm {K : Type} (a b : Stream (ZSet K)) :
    sAdd a b = sAdd b a :=
  Stream.ext fun t => zAdd_comm (a t) (b t)

theorem sZero_add {K : Type} (a : Stream (ZSet K)) :
    sAdd sZero a = a :=
  Stream.ext fun t => zZero_add (a t)

theorem sAdd_zero {K : Type} (a : Stream (ZSet K)) :
    sAdd a sZero = a :=
  Stream.ext fun t => zAdd_zero (a t)

theorem sAdd_neg_cancel {K : Type} (a : Stream (ZSet K)) :
    sAdd a (sNeg a) = sZero :=
  Stream.ext fun t => zAdd_neg_cancel (a t)

theorem sSub_add_cancel {K : Type} (a b : Stream (ZSet K)) :
    sAdd (sSub a b) b = a :=
  Stream.ext fun t => zSub_add_cancel (a t) (b t)

theorem sAdd_sub_cancel {K : Type} (a b : Stream (ZSet K)) :
    sSub (sAdd a b) b = a :=
  Stream.ext fun t => zAdd_sub_cancel (a t) (b t)

/-- Unit delay operator `z⁻¹` on streams of Z-sets (`0 ↦ zZero`, `t+1 ↦ s t`). -/
def zDelay {K : Type} (s : Stream (ZSet K)) : Stream (ZSet K)
  | 0     => zZero
  | t + 1 => s t

/-- DBSP stream differentiation operator `D(s) = s - z⁻¹(s)`. -/
def D {K : Type} (s : Stream (ZSet K)) : Stream (ZSet K) :=
  fun t => zSub (s t) (zDelay s t)

/-- DBSP stream integration operator `I(s)(t) = ∑_{i ≤ t} s(i)`. -/
def I {K : Type} (s : Stream (ZSet K)) : Stream (ZSet K)
  | 0     => s 0
  | t + 1 => zAdd (I s t) (s (t + 1))

theorem dbsp_zDelay_eq_sub_D {K : Type} (s : Stream (ZSet K)) :
    zDelay s = sSub s (D s) := by
  apply Stream.ext; intro t
  apply ZSet.ext; intro k
  simp [sSub, D]
  omega

theorem dbsp_I_eq_delay_I_add_self {K : Type} (s : Stream (ZSet K)) (t : Nat) :
    I s t = zAdd (zDelay (I s) t) (s t) := by
  cases t with
  | zero => simp [I, zDelay, zZero_add]
  | succ n => rfl

/-- Fundamental Theorem of DBSP Calculus (1): `I(D(s)) = s`. -/
theorem dbsp_I_D_eq_id {K : Type} (s : Stream (ZSet K)) :
    I (D s) = s := by
  apply Stream.ext; intro t
  induction t with
  | zero =>
    simp [I, D, zDelay, zSub_zero]
  | succ n ih =>
    simp only [I, ih, D, zDelay]
    apply ZSet.ext; intro k
    simp; omega

/-- Fundamental Theorem of DBSP Calculus (2): `D(I(s)) = s`. -/
theorem dbsp_D_I_eq_id {K : Type} (s : Stream (ZSet K)) :
    D (I s) = s := by
  apply Stream.ext; intro t
  cases t with
  | zero =>
    simp [D, I, zDelay, zSub_zero]
  | succ n =>
    simp only [D, I, zDelay]
    apply ZSet.ext; intro k
    simp; omega

-- Linearity of `zDelay`, `D`, and `I`

theorem dbsp_zDelay_zero {K : Type} :
    zDelay (sZero : Stream (ZSet K)) = sZero := by
  apply Stream.ext; intro t; cases t <;> rfl

theorem dbsp_zDelay_linear_add {K : Type} (a b : Stream (ZSet K)) :
    zDelay (sAdd a b) = sAdd (zDelay a) (zDelay b) := by
  apply Stream.ext; intro t
  cases t with
  | zero => simp [zDelay, sAdd, zZero_add]
  | succ n => rfl

theorem dbsp_zDelay_linear_neg {K : Type} (a : Stream (ZSet K)) :
    zDelay (sNeg a) = sNeg (zDelay a) := by
  apply Stream.ext; intro t
  cases t with
  | zero => simp [zDelay, sNeg, zNeg_zero]
  | succ n => rfl

theorem dbsp_D_zero {K : Type} :
    D (sZero : Stream (ZSet K)) = sZero := by
  apply Stream.ext; intro t
  simp [D, sZero, dbsp_zDelay_zero, zSub_zero]

theorem dbsp_D_linear_add {K : Type} (a b : Stream (ZSet K)) :
    D (sAdd a b) = sAdd (D a) (D b) := by
  apply Stream.ext; intro t
  apply ZSet.ext; intro k
  have hdel : (zDelay (sAdd a b) t).val k = (zDelay a t).val k + (zDelay b t).val k := by
    rw [dbsp_zDelay_linear_add]; rfl
  simp [D, sAdd, hdel]
  omega

theorem dbsp_D_linear_neg {K : Type} (a : Stream (ZSet K)) :
    D (sNeg a) = sNeg (D a) := by
  apply Stream.ext; intro t
  apply ZSet.ext; intro k
  have hdel : (zDelay (sNeg a) t).val k = -(zDelay a t).val k := by
    rw [dbsp_zDelay_linear_neg]; rfl
  simp [D, sNeg, hdel]
  omega

theorem dbsp_D_linear_sub {K : Type} (a b : Stream (ZSet K)) :
    D (sSub a b) = sSub (D a) (D b) := by
  have hsub : sSub a b = sAdd a (sNeg b) := rfl
  rw [hsub, dbsp_D_linear_add, dbsp_D_linear_neg]
  rfl

theorem dbsp_I_zero {K : Type} :
    I (sZero : Stream (ZSet K)) = sZero := by
  apply Stream.ext; intro t
  induction t with
  | zero => rfl
  | succ n ih => simp [I, ih, sZero, zZero_add]

theorem dbsp_I_linear_add {K : Type} (a b : Stream (ZSet K)) :
    I (sAdd a b) = sAdd (I a) (I b) := by
  apply Stream.ext; intro t
  induction t with
  | zero => rfl
  | succ n ih =>
    simp only [I, sAdd] at *
    rw [ih]
    apply ZSet.ext; intro k
    simp; omega

theorem dbsp_I_linear_neg {K : Type} (a : Stream (ZSet K)) :
    I (sNeg a) = sNeg (I a) := by
  apply Stream.ext; intro t
  induction t with
  | zero => rfl
  | succ n ih =>
    simp only [I, sNeg] at *
    rw [ih]
    apply ZSet.ext; intro k
    simp; omega

theorem dbsp_I_linear_sub {K : Type} (a b : Stream (ZSet K)) :
    I (sSub a b) = sSub (I a) (I b) := by
  have hsub : sSub a b = sAdd a (sNeg b) := rfl
  rw [hsub, dbsp_I_linear_add, dbsp_I_linear_neg]
  rfl

/-- Stream retraction cancellation: inserting `δ` at `t+1` and retracting `-δ` at `t+2`
    restores the exact integrated state from `t`. -/
theorem dbsp_retract_delta_cancels_integral {K : Type} (s : Stream (ZSet K)) (t : Nat)
    (hretract : s (t + 2) = zNeg (s (t + 1))) :
    I s (t + 2) = I s t := by
  simp only [I, hretract]
  exact zRetract_cancels_insert (I s t) (s (t + 1))


/-! ============================================================================
    PART 4: Linear Operators Commute with `D` and `I`
    ============================================================================ -/

/-- A unary Z-set operator is linear (a group homomorphism) iff it preserves `zAdd`. -/
def IsLinear {K L : Type} (op : ZSet K → ZSet L) : Prop :=
  ∀ a b : ZSet K, op (zAdd a b) = zAdd (op a) (op b)

/-- Lift a unary operator pointwise to discrete-time streams. -/
def lift1 {A B : Type} (op : A → B) (s : Stream A) : Stream B :=
  fun t => op (s t)

theorem linear_preserves_zero {K L : Type} (op : ZSet K → ZSet L) (hlin : IsLinear op) :
    op zZero = zZero := by
  have h : op (zAdd zZero zZero) = zAdd (op zZero) (op zZero) := hlin zZero zZero
  rw [zZero_add] at h
  apply ZSet.ext; intro k
  have hk := congrArg (fun z => z.val k) h
  simp at hk
  simp; omega

theorem linear_preserves_neg {K L : Type} (op : ZSet K → ZSet L) (hlin : IsLinear op)
    (a : ZSet K) : op (zNeg a) = zNeg (op a) := by
  have h : zAdd (op a) (op (zNeg a)) = zZero := by
    rw [← hlin, zAdd_neg_cancel, linear_preserves_zero op hlin]
  apply ZSet.ext; intro k
  have hk := congrArg (fun z => z.val k) h
  simp at hk
  simp; omega

theorem linear_preserves_sub {K L : Type} (op : ZSet K → ZSet L) (hlin : IsLinear op)
    (a b : ZSet K) : op (zSub a b) = zSub (op a) (op b) := by
  unfold zSub
  rw [hlin, linear_preserves_neg op hlin]

theorem linear_comp {K L M : Type} {f : ZSet K → ZSet L} {g : ZSet L → ZSet M}
    (hf : IsLinear f) (hg : IsLinear g) : IsLinear (fun x => g (f x)) := by
  intro a b
  dsimp only
  rw [hf, hg]

/-- Any linear operator commutes with unit delay `zDelay`. -/
theorem linear_commutes_zDelay {K L : Type} (op : ZSet K → ZSet L) (hlin : IsLinear op)
    (s : Stream (ZSet K)) :
    lift1 op (zDelay s) = zDelay (lift1 op s) := by
  apply Stream.ext; intro t
  cases t with
  | zero => exact linear_preserves_zero op hlin
  | succ n => rfl

/-- Any linear operator commutes with differentiation `D`: `D(op(s)) = op(D(s))`. -/
theorem linear_commutes_D {K L : Type} (op : ZSet K → ZSet L) (hlin : IsLinear op)
    (s : Stream (ZSet K)) :
    D (lift1 op s) = lift1 op (D s) := by
  apply Stream.ext; intro t
  simp only [D, lift1]
  have hdel : zDelay (lift1 op s) t = op (zDelay s t) :=
    (congrFun (linear_commutes_zDelay op hlin s) t).symm
  rw [hdel, linear_preserves_sub op hlin]

/-- Any linear operator commutes with integration `I`: `I(op(s)) = op(I(s))`. -/
theorem linear_commutes_I {K L : Type} (op : ZSet K → ZSet L) (hlin : IsLinear op)
    (s : Stream (ZSet K)) :
    I (lift1 op s) = lift1 op (I s) := by
  apply Stream.ext; intro t
  induction t with
  | zero => rfl
  | succ n ih =>
    simp only [I, lift1] at *
    rw [ih, hlin]

/-- Incremental View Maintenance soundness for linear operators: `I(op(D(s))) = op(s)`. -/
theorem linear_ivm_sound {K L : Type} (op : ZSet K → ZSet L) (hlin : IsLinear op)
    (s : Stream (ZSet K)) :
    I (lift1 op (D s)) = lift1 op s := by
  rw [← linear_commutes_D op hlin, dbsp_I_D_eq_id]

-- Concrete linear Z-set operators

/-- Filter a finite-support Z-set by a decidable predicate `p : K → Bool`. -/
def zFilter {K : Type} (p : K → Bool) (a : ZSet K) : ZSet K :=
  ⟨fun k => if p k then a.val k else 0,
   match a.property with
   | ⟨sa, hsa⟩ => ⟨sa, fun k hk => by simp [hsa k hk]⟩⟩

theorem zFilter_isLinear {K : Type} (p : K → Bool) : IsLinear (zFilter p) := by
  intro a b
  apply ZSet.ext; intro k
  unfold zFilter
  by_cases h : p k = true <;> simp [h]

theorem zFilter_commutes_D {K : Type} (p : K → Bool) (s : Stream (ZSet K)) :
    D (lift1 (zFilter p) s) = lift1 (zFilter p) (D s) :=
  linear_commutes_D (zFilter p) (zFilter_isLinear p) s

theorem zFilter_commutes_I {K : Type} (p : K → Bool) (s : Stream (ZSet K)) :
    I (lift1 (zFilter p) s) = lift1 (zFilter p) (I s) :=
  linear_commutes_I (zFilter p) (zFilter_isLinear p) s

theorem zNeg_isLinear {K : Type} : IsLinear (zNeg : ZSet K → ZSet K) := by
  intro a b
  exact zNeg_add a b

theorem zScale_isLinear {K : Type} (c : Int) : IsLinear (zScale c : ZSet K → ZSet K) := by
  intro a b
  exact zScale_add_right c a b

theorem zScale_commutes_D {K : Type} (c : Int) (s : Stream (ZSet K)) :
    D (lift1 (zScale c) s) = lift1 (zScale c) (D s) :=
  linear_commutes_D (zScale c) (zScale_isLinear c) s

theorem zScale_commutes_I {K : Type} (c : Int) (s : Stream (ZSet K)) :
    I (lift1 (zScale c) s) = lift1 (zScale c) (I s) :=
  linear_commutes_I (zScale c) (zScale_isLinear c) s

/-- Concrete `AssocZSet.filter` matches `zFilter` under `toZSet`. -/
theorem assoc_filter_matches_zFilter {K : Type} [DecidableEq K]
    (p : K → Bool) (m : AssocZSet K) :
    AssocZSet.toZSet (AssocZSet.filter p m) = zFilter p (AssocZSet.toZSet m) := by
  apply ZSet.ext; intro k
  exact AssocZSet.lookup_filter p m k


/-! ============================================================================
    PART 5: Bilinear Operators & Join Inclusion-Exclusion Differentiation
    ============================================================================ -/

/-- A binary Z-set operator is bilinear iff it is additive in each argument. -/
def IsBilinear {K₁ K₂ K₃ : Type} (op : ZSet K₁ → ZSet K₂ → ZSet K₃) : Prop :=
  (∀ a₁ a₂ b, op (zAdd a₁ a₂) b = zAdd (op a₁ b) (op a₂ b)) ∧
  (∀ a b₁ b₂, op a (zAdd b₁ b₂) = zAdd (op a b₁) (op a b₂))

/-- Lift a binary operator pointwise to discrete-time streams. -/
def lift2 {A B C : Type} (op : A → B → C) (a : Stream A) (b : Stream B) : Stream C :=
  fun t => op (a t) (b t)

theorem bilinear_zero_left {K₁ K₂ K₃ : Type}
    (op : ZSet K₁ → ZSet K₂ → ZSet K₃) (hbi : IsBilinear op) (b : ZSet K₂) :
    op zZero b = zZero :=
  linear_preserves_zero (fun a => op a b) (fun a₁ a₂ => hbi.1 a₁ a₂ b)

theorem bilinear_zero_right {K₁ K₂ K₃ : Type}
    (op : ZSet K₁ → ZSet K₂ → ZSet K₃) (hbi : IsBilinear op) (a : ZSet K₁) :
    op a zZero = zZero :=
  linear_preserves_zero (fun b => op a b) (fun b₁ b₂ => hbi.2 a b₁ b₂)

theorem bilinear_neg_left {K₁ K₂ K₃ : Type}
    (op : ZSet K₁ → ZSet K₂ → ZSet K₃) (hbi : IsBilinear op) (a : ZSet K₁) (b : ZSet K₂) :
    op (zNeg a) b = zNeg (op a b) :=
  linear_preserves_neg (fun x => op x b) (fun a₁ a₂ => hbi.1 a₁ a₂ b) a

theorem bilinear_neg_right {K₁ K₂ K₃ : Type}
    (op : ZSet K₁ → ZSet K₂ → ZSet K₃) (hbi : IsBilinear op) (a : ZSet K₁) (b : ZSet K₂) :
    op a (zNeg b) = zNeg (op a b) :=
  linear_preserves_neg (fun y => op a y) (fun b₁ b₂ => hbi.2 a b₁ b₂) b

theorem bilinear_sub_left {K₁ K₂ K₃ : Type}
    (op : ZSet K₁ → ZSet K₂ → ZSet K₃) (hbi : IsBilinear op)
    (a₁ a₂ : ZSet K₁) (b : ZSet K₂) :
    op (zSub a₁ a₂) b = zSub (op a₁ b) (op a₂ b) :=
  linear_preserves_sub (fun x => op x b) (fun x₁ x₂ => hbi.1 x₁ x₂ b) a₁ a₂

theorem bilinear_sub_right {K₁ K₂ K₃ : Type}
    (op : ZSet K₁ → ZSet K₂ → ZSet K₃) (hbi : IsBilinear op)
    (a : ZSet K₁) (b₁ b₂ : ZSet K₂) :
    op a (zSub b₁ b₂) = zSub (op a b₁) (op a b₂) :=
  linear_preserves_sub (fun y => op a y) (fun y₁ y₂ => hbi.2 a y₁ y₂) b₁ b₂

theorem bilinear_zDelay_lift2 {K₁ K₂ K₃ : Type}
    (op : ZSet K₁ → ZSet K₂ → ZSet K₃) (hbi : IsBilinear op)
    (a : Stream (ZSet K₁)) (b : Stream (ZSet K₂)) :
    zDelay (lift2 op a b) = lift2 op (zDelay a) (zDelay b) := by
  apply Stream.ext; intro t
  cases t with
  | zero => exact (bilinear_zero_left op hbi zZero).symm
  | succ n => rfl

/-- Core DBSP Bilinear Inclusion-Exclusion Differentiation Theorem:
    `D(a ⋈ b) = D(a) ⋈ b + a ⋈ D(b) - D(a) ⋈ D(b)`. -/
theorem bilinear_diff_inclusion_exclusion {K₁ K₂ K₃ : Type}
    (op : ZSet K₁ → ZSet K₂ → ZSet K₃) (hbi : IsBilinear op)
    (a : Stream (ZSet K₁)) (b : Stream (ZSet K₂)) :
    D (lift2 op a b) =
      sSub (sAdd (lift2 op (D a) b) (lift2 op a (D b)))
           (lift2 op (D a) (D b)) := by
  apply Stream.ext; intro t
  have hdel_ab : zDelay (lift2 op a b) t = op (zDelay a t) (zDelay b t) :=
    congrFun (bilinear_zDelay_lift2 op hbi a b) t
  have ha_prev : zDelay a t = zSub (a t) (D a t) :=
    congrFun (dbsp_zDelay_eq_sub_D a) t
  have hb_prev : zDelay b t = zSub (b t) (D b t) :=
    congrFun (dbsp_zDelay_eq_sub_D b) t
  change zSub (op (a t) (b t)) (zDelay (lift2 op a b) t) =
         zSub (zAdd (op (D a t) (b t)) (op (a t) (D b t))) (op (D a t) (D b t))
  rw [hdel_ab, ha_prev, hb_prev]
  rw [bilinear_sub_left op hbi, bilinear_sub_right op hbi, bilinear_sub_right op hbi]
  apply ZSet.ext; intro k
  simp
  omega

/-- Equivalent delayed-state three-term form:
    `D(a ⋈ b) = D(a) ⋈ z⁻¹(b) + z⁻¹(a) ⋈ D(b) + D(a) ⋈ D(b)`. -/
theorem bilinear_diff_delayed_three_term {K₁ K₂ K₃ : Type}
    (op : ZSet K₁ → ZSet K₂ → ZSet K₃) (hbi : IsBilinear op)
    (a : Stream (ZSet K₁)) (b : Stream (ZSet K₂)) :
    D (lift2 op a b) =
      sAdd (sAdd (lift2 op (D a) (zDelay b)) (lift2 op (zDelay a) (D b)))
           (lift2 op (D a) (D b)) := by
  rw [bilinear_diff_inclusion_exclusion op hbi a b]
  apply Stream.ext; intro t
  have ha_prev : zDelay a t = zSub (a t) (D a t) :=
    congrFun (dbsp_zDelay_eq_sub_D a) t
  have hb_prev : zDelay b t = zSub (b t) (D b t) :=
    congrFun (dbsp_zDelay_eq_sub_D b) t
  simp only [sSub, sAdd, lift2]
  rw [ha_prev, hb_prev, bilinear_sub_right op hbi, bilinear_sub_left op hbi]
  apply ZSet.ext; intro k
  simp
  omega

/-- Equivalent AltNeu left two-term form:
    `D(a ⋈ b) = D(a) ⋈ z⁻¹(b) + a ⋈ D(b)`. -/
theorem bilinear_diff_altneu_left {K₁ K₂ K₃ : Type}
    (op : ZSet K₁ → ZSet K₂ → ZSet K₃) (hbi : IsBilinear op)
    (a : Stream (ZSet K₁)) (b : Stream (ZSet K₂)) :
    D (lift2 op a b) =
      sAdd (lift2 op (D a) (zDelay b)) (lift2 op a (D b)) := by
  rw [bilinear_diff_inclusion_exclusion op hbi a b]
  apply Stream.ext; intro t
  have hb_prev : zDelay b t = zSub (b t) (D b t) :=
    congrFun (dbsp_zDelay_eq_sub_D b) t
  simp only [sSub, sAdd, lift2]
  rw [hb_prev, bilinear_sub_right op hbi]
  apply ZSet.ext; intro k
  simp
  omega

/-- Equivalent AltNeu right two-term form:
    `D(a ⋈ b) = D(a) ⋈ b + z⁻¹(a) ⋈ D(b)`. -/
theorem bilinear_diff_altneu_right {K₁ K₂ K₃ : Type}
    (op : ZSet K₁ → ZSet K₂ → ZSet K₃) (hbi : IsBilinear op)
    (a : Stream (ZSet K₁)) (b : Stream (ZSet K₂)) :
    D (lift2 op a b) =
      sAdd (lift2 op (D a) b) (lift2 op (zDelay a) (D b)) := by
  rw [bilinear_diff_inclusion_exclusion op hbi a b]
  apply Stream.ext; intro t
  have ha_prev : zDelay a t = zSub (a t) (D a t) :=
    congrFun (dbsp_zDelay_eq_sub_D a) t
  simp only [sSub, sAdd, lift2]
  rw [ha_prev, bilinear_sub_left op hbi]
  apply ZSet.ext; intro k
  simp
  omega

/-- End-to-end bilinear incremental view maintenance soundness:
    integrating `D(a) ⋈ b + a ⋈ D(b) - D(a) ⋈ D(b)` exactly recovers `a ⋈ b`. -/
theorem bilinear_ivm_inclusion_exclusion_sound {K₁ K₂ K₃ : Type}
    (op : ZSet K₁ → ZSet K₂ → ZSet K₃) (hbi : IsBilinear op)
    (a : Stream (ZSet K₁)) (b : Stream (ZSet K₂)) :
    I (sSub (sAdd (lift2 op (D a) b) (lift2 op a (D b)))
            (lift2 op (D a) (D b))) = lift2 op a b := by
  rw [← bilinear_diff_inclusion_exclusion op hbi a b, dbsp_I_D_eq_id]

-- Concrete finite-support Z-set joins

private theorem mem_flatMap_pair {K₁ K₂ : Type} {sa : List K₁} {sb : List K₂}
    {k₁ : K₁} {k₂ : K₂} (h₁ : k₁ ∈ sa) (h₂ : k₂ ∈ sb) :
    (k₁, k₂) ∈ sa.flatMap (fun x => sb.map (fun y => (x, y))) := by
  rw [List.mem_flatMap]
  refine ⟨k₁, h₁, ?_⟩
  rw [List.mem_map]
  exact ⟨k₂, h₂, rfl⟩

/-- Finite-support Cartesian Z-set join (`a ⋈ b`). -/
def zJoin {K₁ K₂ : Type} (a : ZSet K₁) (b : ZSet K₂) : ZSet (K₁ × K₂) :=
  ⟨fun p => a.val p.1 * b.val p.2,
   match a.property, b.property with
   | ⟨sa, hsa⟩, ⟨sb, hsb⟩ =>
     ⟨sa.flatMap (fun x => sb.map (fun y => (x, y))), fun p hp => by
       cases p with
       | mk k₁ k₂ =>
         by_cases h₁ : k₁ ∈ sa
         · have h₂ : k₂ ∉ sb := fun h₂ => hp (mem_flatMap_pair h₁ h₂)
           simp [hsb k₂ h₂]
         · simp [hsa k₁ h₁]⟩⟩

theorem zJoin_isBilinear {K₁ K₂ : Type} :
    IsBilinear (zJoin : ZSet K₁ → ZSet K₂ → ZSet (K₁ × K₂)) := by
  constructor
  · intro a₁ a₂ b
    apply ZSet.ext; intro p
    simp [zJoin, Int.add_mul]
  · intro a b₁ b₂
    apply ZSet.ext; intro p
    simp [zJoin, Int.mul_add]

/-- Concrete Cartesian join obeys `D(a ⋈ b) = D(a) ⋈ b + a ⋈ D(b) - D(a) ⋈ D(b)`. -/
theorem zJoin_diff_inclusion_exclusion {K₁ K₂ : Type}
    (a : Stream (ZSet K₁)) (b : Stream (ZSet K₂)) :
    D (lift2 zJoin a b) =
      sSub (sAdd (lift2 zJoin (D a) b) (lift2 zJoin a (D b)))
           (lift2 zJoin (D a) (D b)) :=
  bilinear_diff_inclusion_exclusion zJoin zJoin_isBilinear a b

/-- Concrete `AssocZSet.join` matches `zJoin` under `toZSet`. -/
theorem assoc_join_matches_zJoin {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    (a : AssocZSet K₁) (b : AssocZSet K₂) :
    AssocZSet.toZSet (AssocZSet.join a b) = zJoin (AssocZSet.toZSet a) (AssocZSet.toZSet b) := by
  apply ZSet.ext; intro p
  exact AssocZSet.lookup_join a b p

/-- Finite-support theta-join with predicate `pred : K₁ → K₂ → Bool`. -/
def zThetaJoin {K₁ K₂ : Type} (pred : K₁ → K₂ → Bool)
    (a : ZSet K₁) (b : ZSet K₂) : ZSet (K₁ × K₂) :=
  zFilter (fun p => pred p.1 p.2) (zJoin a b)

theorem zThetaJoin_isBilinear {K₁ K₂ : Type} (pred : K₁ → K₂ → Bool) :
    IsBilinear (zThetaJoin pred : ZSet K₁ → ZSet K₂ → ZSet (K₁ × K₂)) := by
  constructor
  · intro a₁ a₂ b
    unfold zThetaJoin
    rw [zJoin_isBilinear.1, zFilter_isLinear]
  · intro a b₁ b₂
    unfold zThetaJoin
    rw [zJoin_isBilinear.2, zFilter_isLinear]

theorem zThetaJoin_diff_inclusion_exclusion {K₁ K₂ : Type} (pred : K₁ → K₂ → Bool)
    (a : Stream (ZSet K₁)) (b : Stream (ZSet K₂)) :
    D (lift2 (zThetaJoin pred) a b) =
      sSub (sAdd (lift2 (zThetaJoin pred) (D a) b) (lift2 (zThetaJoin pred) a (D b)))
           (lift2 (zThetaJoin pred) (D a) (D b)) :=
  bilinear_diff_inclusion_exclusion (zThetaJoin pred) (zThetaJoin_isBilinear pred) a b

/-- Finite-support equi-join matching `keyA k₁ = keyB k₂`. -/
def zEquiJoin {K₁ K₂ J : Type} [DecidableEq J]
    (keyA : K₁ → J) (keyB : K₂ → J) (a : ZSet K₁) (b : ZSet K₂) : ZSet (K₁ × K₂) :=
  zThetaJoin (fun k₁ k₂ => decide (keyA k₁ = keyB k₂)) a b

theorem zEquiJoin_isBilinear {K₁ K₂ J : Type} [DecidableEq J]
    (keyA : K₁ → J) (keyB : K₂ → J) :
    IsBilinear (zEquiJoin keyA keyB : ZSet K₁ → ZSet K₂ → ZSet (K₁ × K₂)) :=
  zThetaJoin_isBilinear (fun k₁ k₂ => decide (keyA k₁ = keyB k₂))

theorem zEquiJoin_diff_inclusion_exclusion {K₁ K₂ J : Type} [DecidableEq J]
    (keyA : K₁ → J) (keyB : K₂ → J)
    (a : Stream (ZSet K₁)) (b : Stream (ZSet K₂)) :
    D (lift2 (zEquiJoin keyA keyB) a b) =
      sSub (sAdd (lift2 (zEquiJoin keyA keyB) (D a) b) (lift2 (zEquiJoin keyA keyB) a (D b)))
           (lift2 (zEquiJoin keyA keyB) (D a) (D b)) :=
  bilinear_diff_inclusion_exclusion (zEquiJoin keyA keyB) (zEquiJoin_isBilinear keyA keyB) a b


/-! ============================================================================
    PART 6: Fail-Closed Negative Controls (Proving Every Hypothesis Is Necessary)
    ============================================================================ -/

/-- Negative Control 1: Omitting the `- D(a) ⋈ D(b)` cross-term double-counts simultaneous
    insertions (`D(a ⋈ b) ≠ D(a) ⋈ b + a ⋈ D(b)`). -/
theorem neg_ctrl_missing_cross_term_corrupts_join :
    ∃ (a b : Stream (ZSet Nat)),
      D (lift2 zJoin a b) ≠ sAdd (lift2 zJoin (D a) b) (lift2 zJoin a (D b)) := by
  let s : Stream (ZSet Nat) := fun _ => zSingleton 0 1
  refine ⟨s, s, ?_⟩
  intro heq
  have h0 := congrArg (fun st => (st 0).val (0, 0)) heq
  simp [s, D, zDelay, zJoin, zSingleton, sAdd, lift2] at h0

/-- Negative Control 2: Using `+ D(a) ⋈ D(b)` instead of `- D(a) ⋈ D(b)` in the current-state
    formula triple-counts simultaneous insertions (`1 ≠ 3`). -/
theorem neg_ctrl_wrong_cross_term_sign_corrupts_join :
    ∃ (a b : Stream (ZSet Nat)),
      D (lift2 zJoin a b) ≠
        sAdd (sAdd (lift2 zJoin (D a) b) (lift2 zJoin a (D b)))
             (lift2 zJoin (D a) (D b)) := by
  let s : Stream (ZSet Nat) := fun _ => zSingleton 0 1
  refine ⟨s, s, ?_⟩
  intro heq
  have h0 := congrArg (fun st => (st 0).val (0, 0)) heq
  simp [s, D, zDelay, zJoin, zSingleton, sAdd, lift2] at h0

/-- Non-linear distinct/threshold operator: clamps positive weights to `1`, non-positive to `0`. -/
def zDistinct {K : Type} (a : ZSet K) : ZSet K :=
  ⟨fun k => if a.val k > 0 then 1 else 0,
   match a.property with
   | ⟨sa, hsa⟩ => ⟨sa, fun k hk => by simp [hsa k hk]⟩⟩

/-- Negative Control 3: Non-linear `zDistinct` does NOT commute with `D`. -/
theorem neg_ctrl_nonlinear_distinct_fails_D_commute :
    ∃ s : Stream (ZSet Nat), D (lift1 zDistinct s) ≠ lift1 zDistinct (D s) := by
  let s : Stream (ZSet Nat) := fun t =>
    if t = 0 then zSingleton 0 1 else zSingleton 0 2
  refine ⟨s, ?_⟩
  intro heq
  have h1 := congrArg (fun st => (st 1).val 0) heq
  simp [s, D, zDelay, zDistinct, zSingleton, lift1] at h1

/-- Unsigned `Nat`-clamped stream differentiation (monus without negative weights). -/
def natDelay (s : Stream Nat) : Stream Nat
  | 0     => 0
  | t + 1 => s t

def natD (s : Stream Nat) : Stream Nat :=
  fun t => s t - natDelay s t

def natI (s : Stream Nat) : Stream Nat
  | 0     => s 0
  | t + 1 => natI s t + s (t + 1)

/-- Negative Control 4: Without signed Abelian-group weights (using `Nat` clamping),
    `I(D(s)) = s` FAILS on retraction (`s 0 = 1, s 1 = 0` gives `natI (natD s) 1 = 1 ≠ 0`). -/
theorem neg_ctrl_unsigned_nat_retraction_breaks_I_D :
    ∃ s : Stream Nat, natI (natD s) ≠ s := by
  let s : Stream Nat := fun t => if t = 0 then 1 else 0
  refine ⟨s, ?_⟩
  intro heq
  have h1 := congrFun heq 1
  simp [s, natI, natD, natDelay] at h1


/-! ============================================================================
    PART 7: Master Soundness Theorem & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- Master DBSP Z-Set Abelian-Group Incremental Differentiation, Integration & Retraction
    Soundness Theorem bundling all algebraic, operational, and negative-control guarantees. -/
theorem dbsp_zset_incremental_retract_master_sound :
    -- (1) Abelian group laws on finite-support Z-sets
    (∀ (K : Type) (a b c : ZSet K),
      zAdd (zAdd a b) c = zAdd a (zAdd b c) ∧
      zAdd a b = zAdd b a ∧
      zAdd zZero a = a ∧
      zAdd a (zNeg a) = zZero) ∧
    -- (2) Fundamental DBSP inverse laws: I(D(s)) = s and D(I(s)) = s
    (∀ (K : Type) (s : Stream (ZSet K)),
      I (D s) = s ∧ D (I s) = s) ∧
    -- (3) Linear operators commute with D and I
    (∀ (K L : Type) (op : ZSet K → ZSet L), IsLinear op →
      ∀ (s : Stream (ZSet K)),
        D (lift1 op s) = lift1 op (D s) ∧
        I (lift1 op s) = lift1 op (I s) ∧
        I (lift1 op (D s)) = lift1 op s) ∧
    -- (4) Concrete linear operators (`zFilter`, `zScale`, `zNeg`) are linear
    (∀ (K : Type) (p : K → Bool) (c : Int),
      IsLinear (zFilter p) ∧ IsLinear (zScale c : ZSet K → ZSet K) ∧ IsLinear (zNeg : ZSet K → ZSet K)) ∧
    -- (5) Bilinear joins obey D(a ⋈ b) = D(a) ⋈ b + a ⋈ D(b) - D(a) ⋈ D(b) & IVM recovery
    (∀ (K₁ K₂ K₃ : Type) (op : ZSet K₁ → ZSet K₂ → ZSet K₃), IsBilinear op →
      ∀ (a : Stream (ZSet K₁)) (b : Stream (ZSet K₂)),
        D (lift2 op a b) =
          sSub (sAdd (lift2 op (D a) b) (lift2 op a (D b)))
               (lift2 op (D a) (D b)) ∧
        I (sSub (sAdd (lift2 op (D a) b) (lift2 op a (D b)))
                (lift2 op (D a) (D b))) = lift2 op a b) ∧
    -- (6) Concrete joins (`zJoin`, `zThetaJoin`, `zEquiJoin`) are bilinear
    (∀ (K₁ K₂ J : Type) [DecidableEq J] (pred : K₁ → K₂ → Bool) (keyA : K₁ → J) (keyB : K₂ → J),
      IsBilinear (zJoin : ZSet K₁ → ZSet K₂ → ZSet (K₁ × K₂)) ∧
      IsBilinear (zThetaJoin pred : ZSet K₁ → ZSet K₂ → ZSet (K₁ × K₂)) ∧
      IsBilinear (zEquiJoin keyA keyB : ZSet K₁ → ZSet K₂ → ZSet (K₁ × K₂))) ∧
    -- (7) Concrete finite-map AssocZSet compaction preserves semantics & erases retracted entries
    (∀ (K : Type) [DecidableEq K] (m : AssocZSet K),
      AssocZSet.toZSet (AssocZSet.compact m) = AssocZSet.toZSet m ∧
      (∀ p ∈ AssocZSet.compact m, p.2 ≠ 0) ∧
      AssocZSet.compact (AssocZSet.add m (AssocZSet.neg m)) = []) ∧
    -- (8) Fail-closed negative controls proving every precondition is necessary
    ((∃ a b : Stream (ZSet Nat), D (lift2 zJoin a b) ≠ sAdd (lift2 zJoin (D a) b) (lift2 zJoin a (D b))) ∧
     (∃ a b : Stream (ZSet Nat),
        D (lift2 zJoin a b) ≠
          sAdd (sAdd (lift2 zJoin (D a) b) (lift2 zJoin a (D b))) (lift2 zJoin (D a) (D b))) ∧
     (∃ s : Stream (ZSet Nat), D (lift1 zDistinct s) ≠ lift1 zDistinct (D s)) ∧
     (∃ s : Stream Nat, natI (natD s) ≠ s)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K a b c
    exact ⟨zAdd_assoc a b c, zAdd_comm a b, zZero_add a, zAdd_neg_cancel a⟩
  · intro K s
    exact ⟨dbsp_I_D_eq_id s, dbsp_D_I_eq_id s⟩
  · intro K L op hlin s
    exact ⟨linear_commutes_D op hlin s, linear_commutes_I op hlin s, linear_ivm_sound op hlin s⟩
  · intro K p c
    exact ⟨zFilter_isLinear p, zScale_isLinear c, zNeg_isLinear⟩
  · intro K₁ K₂ K₃ op hbi a b
    exact ⟨bilinear_diff_inclusion_exclusion op hbi a b,
           bilinear_ivm_inclusion_exclusion_sound op hbi a b⟩
  · intro K₁ K₂ J _ pred keyA keyB
    exact ⟨zJoin_isBilinear, zThetaJoin_isBilinear pred, zEquiJoin_isBilinear keyA keyB⟩
  · intro K _ m
    exact ⟨AssocZSet.toZSet_compact m, AssocZSet.compact_no_zeros m, AssocZSet.compact_retract_empty m⟩
  · exact ⟨neg_ctrl_missing_cross_term_corrupts_join,
           neg_ctrl_wrong_cross_term_sign_corrupts_join,
           neg_ctrl_nonlinear_distinct_fails_D_commute,
           neg_ctrl_unsigned_nat_retraction_breaks_I_D⟩

/-- info: 'ZedVerify.DbspZSetIncrementalRetractSound.dbsp_I_D_eq_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms dbsp_I_D_eq_id

/-- info: 'ZedVerify.DbspZSetIncrementalRetractSound.dbsp_D_I_eq_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms dbsp_D_I_eq_id

/-- info: 'ZedVerify.DbspZSetIncrementalRetractSound.linear_commutes_D' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms linear_commutes_D

/-- info: 'ZedVerify.DbspZSetIncrementalRetractSound.linear_commutes_I' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms linear_commutes_I

/-- info: 'ZedVerify.DbspZSetIncrementalRetractSound.bilinear_diff_inclusion_exclusion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms bilinear_diff_inclusion_exclusion

/--
info: 'ZedVerify.DbspZSetIncrementalRetractSound.zJoin_diff_inclusion_exclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zJoin_diff_inclusion_exclusion

/--
info: 'ZedVerify.DbspZSetIncrementalRetractSound.zEquiJoin_diff_inclusion_exclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zEquiJoin_diff_inclusion_exclusion

/-- info: 'ZedVerify.DbspZSetIncrementalRetractSound.AssocZSet.compact_retract_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms AssocZSet.compact_retract_empty

/--
info: 'ZedVerify.DbspZSetIncrementalRetractSound.dbsp_zset_incremental_retract_master_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dbsp_zset_incremental_retract_master_sound

#print axioms dbsp_zset_incremental_retract_master_sound

end ZedVerify.DbspZSetIncrementalRetractSound
