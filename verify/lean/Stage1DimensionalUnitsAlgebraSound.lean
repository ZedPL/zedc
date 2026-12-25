/-!
# Stage1 Canonical Exponent-Map Physical-Unit Abelian Group Soundness

Formalizes Stage 1 physical-unit dimensional analysis as canonical integer exponent maps
`(BaseUnit -> Int)` forming a free Abelian group under addition, negation, and integer scaling,
backed by strictly ordered, zero-pruned canonical sparse lists (`CanonUnit`).

Proves:
1. Free Abelian group and Z-module laws on `UnitExp := BaseUnit -> Int`.
2. Power and square-root laws, including even-exponent divisibility for `sqrt`.
3. Canonical sparse representation invariants (strict key ordering, zero-pruning),
   commutation with semantic evaluation, and canonical uniqueness (extensionality).
4. Exact `add`/`sub`/`cmp` dimensional compatibility and mismatch rejection.
5. Stage 1 expression type soundness (preservation, progress, termination, and
   payload non-interference).
6. Matrix multiplication contraction unit preservation (uniform and heterogeneous
   row/column dimensional grids).

Pure Lean 4 core + `Init` only; standalone zero-trust kernel proof.
-/

namespace ZedVerify.Stage1DimensionalUnitsAlgebraSound

-- ============================================================================
-- Section 1: Base Units & Free Abelian Group on (BaseUnit -> Int)
-- ============================================================================
/-- SI base physical dimensions. -/
inductive BaseUnit where
  | meter | second | kilogram | ampere | kelvin | mole | candela
  deriving Repr, DecidableEq
/-- Canonical total order rank on `BaseUnit`. -/
def BaseUnit.rank : BaseUnit → Nat
  | .meter    => 0 | .second  => 1 | .kilogram => 2 | .ampere  => 3
  | .kelvin   => 4 | .mole    => 5 | .candela  => 6
/-- Theorem 1: `BaseUnit.rank` is injective. -/
theorem BaseUnit.rank_injective {a b : BaseUnit} (h : a.rank = b.rank) : a = b := by
  cases a <;> cases b <;> simp [BaseUnit.rank] at h <;> rfl
/-- Semantic physical-unit exponent map `(BaseUnit -> Int)`. -/
abbrev UnitExp := BaseUnit → Int
def unitZero : UnitExp := fun _ => 0
def unitSingle (b : BaseUnit) : UnitExp := fun x => if x = b then 1 else 0
def unitAdd (u v : UnitExp) : UnitExp := fun b => u b + v b
def unitNeg (u : UnitExp) : UnitExp := fun b => -u b
def unitSub (u v : UnitExp) : UnitExp := fun b => u b - v b
def unitScale (k : Int) (u : UnitExp) : UnitExp := fun b => k * u b
def AllEven (u : UnitExp) : Prop := ∀ b : BaseUnit, u b % 2 = 0
def unitHalf (u : UnitExp) : UnitExp := fun b => u b / 2
/-- Theorem 2: Unit addition is associative. -/
theorem unitAdd_assoc (u v w : UnitExp) :
    unitAdd (unitAdd u v) w = unitAdd u (unitAdd v w) := by
  funext b; simp only [unitAdd]; exact Int.add_assoc (u b) (v b) (w b)
/-- Theorem 3: Unit addition is commutative. -/
theorem unitAdd_comm (u v : UnitExp) : unitAdd u v = unitAdd v u := by
  funext b; simp only [unitAdd]; exact Int.add_comm (u b) (v b)
/-- Theorem 4: `unitZero` is a right and left identity for `unitAdd`. -/
theorem unitAdd_zero_identities (u : UnitExp) :
    unitAdd u unitZero = u ∧ unitAdd unitZero u = u := by
  constructor <;> funext b <;> simp [unitAdd, unitZero]
/-- Theorem 5: `unitNeg` is a right and left inverse for `unitAdd`. -/
theorem unitAdd_neg_inverses (u : UnitExp) :
    unitAdd u (unitNeg u) = unitZero ∧ unitAdd (unitNeg u) u = unitZero := by
  constructor
  · funext b; simp only [unitAdd, unitNeg, unitZero]; exact Int.add_right_neg (u b)
  · funext b; simp only [unitAdd, unitNeg, unitZero]; exact Int.add_left_neg (u b)
/-- Theorem 6: `unitNeg` is involutive and distributes over `unitAdd`. -/
theorem unitNeg_involutive_and_distrib (u v : UnitExp) :
    unitNeg (unitNeg u) = u ∧ unitNeg (unitAdd u v) = unitAdd (unitNeg u) (unitNeg v) := by
  constructor
  · funext b; simp only [unitNeg]; exact Int.neg_neg (u b)
  · funext b; simp only [unitNeg, unitAdd]; omega
/-- Theorem 7: `unitSub` equals `unitAdd` with `unitNeg`, cancels self to `unitZero`, and cancels `unitAdd`. -/
theorem unitSub_laws (u v : UnitExp) :
    unitSub u v = unitAdd u (unitNeg v) ∧
    unitSub u u = unitZero ∧
    unitSub (unitAdd u v) v = u := by
  refine ⟨?_, ?_, ?_⟩
  · funext b; simp only [unitSub, unitAdd, unitNeg]; omega
  · funext b; simp only [unitSub, unitZero]; exact Int.sub_self (u b)
  · funext b; simp only [unitSub, unitAdd]; omega
/-- Theorem 8: Z-module scaling laws (`0`, `1`, `-1`, exponent addition, exponent multiplication, distributivity). -/
theorem unitScale_module_laws (a b : Int) (u v : UnitExp) :
    unitScale 0 u = unitZero ∧
    unitScale 1 u = u ∧
    unitScale (-1) u = unitNeg u ∧
    unitScale (a + b) u = unitAdd (unitScale a u) (unitScale b u) ∧
    unitScale (a * b) u = unitScale a (unitScale b u) ∧
    unitScale a (unitAdd u v) = unitAdd (unitScale a u) (unitScale a v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext x; simp [unitScale, unitZero]
  · funext x; simp [unitScale]
  · funext x; simp [unitScale, unitNeg]
  · funext x; simp only [unitScale, unitAdd]; exact Int.add_mul a b (u x)
  · funext x; simp only [unitScale]; exact Int.mul_assoc a b (u x)
  · funext x; simp only [unitScale, unitAdd]; exact Int.mul_add a (u x) (v x)

-- ============================================================================
-- Section 2: Power & Square-Root Laws on UnitExp
-- ============================================================================
/-- Theorem 9: Halving then doubling recovers any even-exponent unit. -/
theorem unitHalf_double_of_even {u : UnitExp} (h : AllEven u) :
    unitScale 2 (unitHalf u) = u := by
  funext b; have hb : u b % 2 = 0 := h b; simp only [unitScale, unitHalf]; omega
/-- Theorem 10: Doubling then halving recovers any unit unconditionally. -/
theorem unitHalf_of_double (u : UnitExp) : unitHalf (unitScale 2 u) = u := by
  funext b; simp only [unitHalf, unitScale]; omega
/-- Theorem 11: `unitHalf` distributes over `unitAdd` when both operands have even exponents. -/
theorem unitHalf_add_distrib {u v : UnitExp} (hu : AllEven u) (hv : AllEven v) :
    unitHalf (unitAdd u v) = unitAdd (unitHalf u) (unitHalf v) := by
  funext b; have h1 := hu b; have h2 := hv b; simp only [unitHalf, unitAdd]; omega
/-- Theorem 12: Soundness of odd-exponent rejection for `sqrt`. -/
theorem unitSqrt_rejects_odd {u : UnitExp} (hodd : ∃ b : BaseUnit, u b % 2 ≠ 0) :
    ¬ ∃ v : UnitExp, unitScale 2 v = u := by
  rcases hodd with ⟨b, hb⟩; rintro ⟨v, hv⟩
  have hvb : 2 * v b = u b := congrFun hv b; omega

-- ============================================================================
-- Section 3: Canonical Sparse Exponent Maps & Zero-Pruning
-- ============================================================================
/-- Sparse sorted list representation of a physical unit's nonzero base exponents. -/
abbrev CanonUnit := List (BaseUnit × Int)
def canonEval : CanonUnit → UnitExp
  | [] => unitZero
  | (b, e) :: rest => fun x => if x = b then e else canonEval rest x
def CanonBound : Nat → CanonUnit → Prop
  | _, [] => True
  | lo, (b, e) :: rest => lo ≤ b.rank ∧ e ≠ 0 ∧ CanonBound (b.rank + 1) rest
def IsCanonical (c : CanonUnit) : Prop := CanonBound 0 c
def canonBoundBool : Nat → CanonUnit → Bool
  | _, [] => true
  | lo, (b, e) :: rest => decide (lo ≤ b.rank) && decide (e ≠ 0) && canonBoundBool (b.rank + 1) rest
def isCanonicalBool (c : CanonUnit) : Bool := canonBoundBool 0 c
/-- Theorem 13: `canonBoundBool` reflects `CanonBound` exactly. -/
theorem canonBoundBool_eq_true_iff (lo : Nat) (c : CanonUnit) :
    canonBoundBool lo c = true ↔ CanonBound lo c := by
  induction c generalizing lo with
  | nil => simp [canonBoundBool, CanonBound]
  | cons hd tl ih =>
    rcases hd with ⟨b, e⟩
    simp only [canonBoundBool, CanonBound, Bool.and_eq_true, decide_eq_true_eq, ih]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
def canonZero : CanonUnit := []
def canonSingle (b : BaseUnit) : CanonUnit := [(b, 1)]
/-- Canonical sorted merge with zero-pruning (drops entries whose exponents sum to 0). -/
def canonAdd : CanonUnit → CanonUnit → CanonUnit
  | [], ys => ys
  | xs, [] => xs
  | (b1, e1) :: xs, (b2, e2) :: ys =>
    if b1.rank < b2.rank then (b1, e1) :: canonAdd xs ((b2, e2) :: ys)
    else if b2.rank < b1.rank then (b2, e2) :: canonAdd ((b1, e1) :: xs) ys
    else
      let s := e1 + e2
      if s = 0 then canonAdd xs ys else (b1, s) :: canonAdd xs ys
def canonNeg : CanonUnit → CanonUnit
  | [] => []
  | (b, e) :: rest => (b, -e) :: canonNeg rest
def canonSub (c1 c2 : CanonUnit) : CanonUnit := canonAdd c1 (canonNeg c2)
def canonScaleAux (k : Int) : CanonUnit → CanonUnit
  | [] => []
  | (b, e) :: rest => (b, k * e) :: canonScaleAux k rest
def canonScale (k : Int) (c : CanonUnit) : CanonUnit :=
  if k = 0 then [] else canonScaleAux k c
def canonAllEven : CanonUnit → Bool
  | [] => true
  | (_, e) :: rest => decide (e % 2 = 0) && canonAllEven rest
def canonHalf : CanonUnit → CanonUnit
  | [] => []
  | (b, e) :: rest => (b, e / 2) :: canonHalf rest
theorem canonBound_mono {lo1 lo2 : Nat} {c : CanonUnit}
    (hle : lo1 ≤ lo2) (hc : CanonBound lo2 c) : CanonBound lo1 c := by
  cases c with
  | nil => trivial
  | cons hd tl => rcases hd with ⟨b, e⟩; rcases hc with ⟨hlo, hne, htl⟩; exact ⟨Nat.le_trans hle hlo, hne, htl⟩
/-- Theorem 14: Any key strictly below the canonical lower bound evaluates to `0`. -/
theorem canonEval_eq_zero_of_lt {lo : Nat} {c : CanonUnit}
    (hc : CanonBound lo c) (x : BaseUnit) (hlt : x.rank < lo) :
    canonEval c x = 0 := by
  induction c generalizing lo with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨b, e⟩; rcases hc with ⟨hlo, _, htl⟩
    have hne : x ≠ b := fun heq => by subst heq; omega
    simp only [canonEval, hne, ite_false]
    exact ih htl (by omega)
/-- Theorem 15: Every entry in a canonical unit map has a strictly nonzero exponent (zero-pruning invariant). -/
theorem canon_no_zero_exponents {lo : Nat} {c : CanonUnit} (hc : CanonBound lo c) :
    ∀ p, p ∈ c → p.2 ≠ 0 := by
  induction c generalizing lo with
  | nil => intro p hp; cases hp
  | cons hd tl ih =>
    rcases hd with ⟨b, e⟩; rcases hc with ⟨_, hne, htl⟩
    intro p hp; cases hp with | head => exact hne | tail _ hmem => exact ih htl p hmem
/-- Theorem 16: `canonAdd` preserves `CanonBound` (strict ordering and zero-pruning). -/
theorem canonAdd_preserves_bound :
    ∀ (c1 c2 : CanonUnit) (lo : Nat),
      CanonBound lo c1 → CanonBound lo c2 → CanonBound lo (canonAdd c1 c2)
  | [], ys, _, _, h2 => by simpa [canonAdd] using h2
  | x :: xs, [], _, h1, _ => by simpa [canonAdd] using h1
  | (b1, e1) :: xs, (b2, e2) :: ys, lo, ⟨hlo1, hne1, hxs⟩, ⟨hlo2, hne2, hys⟩ => by
    unfold canonAdd
    split
    · rename_i hlt
      exact ⟨hlo1, hne1, canonAdd_preserves_bound xs ((b2, e2) :: ys) (b1.rank + 1) hxs ⟨hlt, hne2, hys⟩⟩
    · split
      · rename_i _ hlt2
        exact ⟨hlo2, hne2, canonAdd_preserves_bound ((b1, e1) :: xs) ys (b2.rank + 1) ⟨hlt2, hne1, hxs⟩ hys⟩
      · rename_i hge1 hge2
        have hrank : b1.rank = b2.rank := by omega
        dsimp only; split
        · exact canonBound_mono (by omega)
            (canonAdd_preserves_bound xs ys (b1.rank + 1) hxs (by rw [hrank]; exact hys))
        · rename_i hsne
          exact ⟨hlo1, hsne, canonAdd_preserves_bound xs ys (b1.rank + 1) hxs (by rw [hrank]; exact hys)⟩
theorem canonAdd_preserves_canonical {c1 c2 : CanonUnit}
    (h1 : IsCanonical c1) (h2 : IsCanonical c2) : IsCanonical (canonAdd c1 c2) :=
  canonAdd_preserves_bound c1 c2 0 h1 h2
/-- Theorem 17: `canonAdd` commutes with `canonEval` on canonical inputs. -/
theorem canonAdd_eval :
    ∀ (c1 c2 : CanonUnit) (lo : Nat),
      CanonBound lo c1 → CanonBound lo c2 →
      canonEval (canonAdd c1 c2) = unitAdd (canonEval c1) (canonEval c2)
  | [], ys, _, _, _ => by funext x; simp [canonAdd, canonEval, unitAdd, unitZero]
  | x :: xs, [], _, _, _ => by funext y; simp [canonAdd, canonEval, unitAdd, unitZero]
  | (b1, e1) :: xs, (b2, e2) :: ys, lo, ⟨hlo1, hne1, hxs⟩, ⟨hlo2, hne2, hys⟩ => by
    unfold canonAdd
    split
    · rename_i hlt
      have ih := canonAdd_eval xs ((b2, e2) :: ys) (b1.rank + 1) hxs ⟨hlt, hne2, hys⟩
      funext x; simp only [canonEval, unitAdd]
      by_cases hxb1 : x = b1
      · subst hxb1
        have hxb2 : x ≠ b2 := fun h => by subst h; omega
        have hzero := canonEval_eq_zero_of_lt hys x (by omega)
        simp [hxb2, hzero]
      · simp only [hxb1, ite_false]; simpa [canonEval, unitAdd] using congrFun ih x
    · split
      · rename_i _ hlt2
        have ih := canonAdd_eval ((b1, e1) :: xs) ys (b2.rank + 1) ⟨hlt2, hne1, hxs⟩ hys
        funext x; simp only [canonEval, unitAdd]
        by_cases hxb2 : x = b2
        · subst hxb2
          have hxb1 : x ≠ b1 := fun h => by subst h; omega
          have hzero := canonEval_eq_zero_of_lt hxs x (by omega)
          simp [hxb1, hzero]
        · simp only [hxb2, ite_false]; simpa [canonEval, unitAdd] using congrFun ih x
      · rename_i hge1 hge2
        have hb : b1 = b2 := BaseUnit.rank_injective (by omega)
        subst hb
        have ih := canonAdd_eval xs ys (b1.rank + 1) hxs hys
        dsimp only; split
        · rename_i hs0
          funext x; have hx := congrFun ih x; simp only [canonEval, unitAdd] at hx ⊢
          by_cases hxb : x = b1
          · subst hxb
            have hz1 := canonEval_eq_zero_of_lt hxs x (by omega)
            have hz2 := canonEval_eq_zero_of_lt hys x (by omega)
            simp [hx, hz1, hz2, hs0]
          · simp [hxb, hx]
        · funext x; have hx := congrFun ih x; simp only [canonEval, unitAdd] at hx ⊢
          by_cases hxb : x = b1
          · subst hxb; simp
          · simp [hxb, hx]
/-- Theorem 18: `canonNeg` preserves `CanonBound` and commutes with `canonEval`. -/
theorem canonNeg_sound (lo : Nat) (c : CanonUnit) (hc : CanonBound lo c) :
    CanonBound lo (canonNeg c) ∧ canonEval (canonNeg c) = unitNeg (canonEval c) := by
  induction c generalizing lo with
  | nil => refine ⟨trivial, ?_⟩; funext x; simp [canonNeg, canonEval, unitNeg, unitZero]
  | cons hd tl ih =>
    rcases hd with ⟨b, e⟩; rcases hc with ⟨hlo, hne, htl⟩
    rcases ih (b.rank + 1) htl with ⟨htl', heval⟩
    refine ⟨⟨hlo, by omega, htl'⟩, ?_⟩
    funext x; simp only [canonNeg, canonEval, unitNeg]
    by_cases hxb : x = b
    · simp [hxb]
    · simp [hxb, congrFun heval x, unitNeg]
theorem canonScaleAux_sound {k : Int} (hk : k ≠ 0) (lo : Nat) (c : CanonUnit)
    (hc : CanonBound lo c) :
    CanonBound lo (canonScaleAux k c) ∧ canonEval (canonScaleAux k c) = unitScale k (canonEval c) := by
  induction c generalizing lo with
  | nil => refine ⟨trivial, ?_⟩; funext x; simp [canonScaleAux, canonEval, unitScale, unitZero]
  | cons hd tl ih =>
    rcases hd with ⟨b, e⟩; rcases hc with ⟨hb, hne, htl⟩
    rcases ih (b.rank + 1) htl with ⟨htl', heval⟩
    refine ⟨⟨hb, Int.mul_ne_zero hk hne, htl'⟩, ?_⟩
    funext x; simp only [canonScaleAux, canonEval, unitScale]
    by_cases hxb : x = b
    · simp [hxb]
    · simp [hxb, congrFun heval x, unitScale]
/-- Theorem 19: `canonScale` preserves `IsCanonical` and commutes with `canonEval`. -/
theorem canonScale_sound (k : Int) (c : CanonUnit) (hc : IsCanonical c) :
    IsCanonical (canonScale k c) ∧ canonEval (canonScale k c) = unitScale k (canonEval c) := by
  unfold canonScale
  by_cases hk : k = 0
  · subst hk; refine ⟨trivial, ?_⟩; funext x; simp [canonEval, unitScale, unitZero]
  · simp only [hk, ite_false]; exact canonScaleAux_sound hk 0 c hc
/-- Theorem 20: `canonAllEven` reflects `AllEven (canonEval c)` on canonical maps. -/
theorem canonAllEven_iff_allEven {lo : Nat} {c : CanonUnit} (hc : CanonBound lo c) :
    canonAllEven c = true ↔ AllEven (canonEval c) := by
  induction c generalizing lo with
  | nil => simp [canonAllEven, AllEven, canonEval, unitZero]
  | cons hd tl ih =>
    rcases hd with ⟨b, e⟩; rcases hc with ⟨_, _, htl⟩
    simp only [canonAllEven, Bool.and_eq_true, decide_eq_true_eq, ih htl]
    constructor
    · rintro ⟨he, hall⟩ x; simp only [canonEval]
      by_cases hxb : x = b
      · simp [hxb, he]
      · simp [hxb, hall x]
    · intro hall
      refine ⟨by simpa [canonEval] using hall b, ?_⟩
      intro x
      by_cases hxb : x = b
      · subst hxb; simp [canonEval_eq_zero_of_lt htl x (by omega)]
      · simpa [canonEval, hxb] using hall x
/-- Theorem 21: `canonHalf` preserves `IsCanonical` and commutes with `canonEval` when `canonAllEven c = true`. -/
theorem canonHalf_sound {lo : Nat} {c : CanonUnit}
    (hc : CanonBound lo c) (heven : canonAllEven c = true) :
    CanonBound lo (canonHalf c) ∧ canonEval (canonHalf c) = unitHalf (canonEval c) := by
  induction c generalizing lo with
  | nil => refine ⟨trivial, ?_⟩; funext x; simp [canonHalf, canonEval, unitHalf, unitZero]
  | cons hd tl ih =>
    rcases hd with ⟨b, e⟩; rcases hc with ⟨hlo, hne, htl⟩
    simp only [canonAllEven, Bool.and_eq_true, decide_eq_true_eq] at heven
    rcases heven with ⟨he, hev_tl⟩
    rcases ih htl hev_tl with ⟨htl', heval⟩
    refine ⟨⟨hlo, by omega, htl'⟩, ?_⟩
    funext x; simp only [canonHalf, canonEval, unitHalf]
    by_cases hxb : x = b
    · simp [hxb]
    · simp [hxb, congrFun heval x, unitHalf]
/-- Theorem 22 (Canonical Uniqueness / Extensionality): two canonical sparse maps with the same
    semantic exponent function `(BaseUnit -> Int)` are structurally identical. -/
theorem canon_eval_injective :
    ∀ (c1 c2 : CanonUnit) (lo : Nat),
      CanonBound lo c1 → CanonBound lo c2 →
      canonEval c1 = canonEval c2 → c1 = c2
  | [], [], _, _, _, _ => rfl
  | [], (b2, e2) :: _, _, _, ⟨_, hne2, _⟩, heq => by
    have h := congrFun heq b2; simp [canonEval, unitZero] at h; exact absurd h.symm hne2
  | (b1, e1) :: _, [], _, ⟨_, hne1, _⟩, _, heq => by
    have h := congrFun heq b1; simp [canonEval, unitZero] at h; exact absurd h hne1
  | (b1, e1) :: xs, (b2, e2) :: ys, lo, ⟨hlo1, hne1, hxs⟩, ⟨hlo2, hne2, hys⟩, heq => by
    by_cases hlt1 : b1.rank < b2.rank
    · have h := congrFun heq b1
      have hne : b1 ≠ b2 := fun hab => by subst hab; omega
      have hzero := canonEval_eq_zero_of_lt hys b1 (by omega)
      simp [canonEval, hne, hzero] at h; exact absurd h hne1
    · by_cases hlt2 : b2.rank < b1.rank
      · have h := congrFun heq b2
        have hne : b2 ≠ b1 := fun hab => by subst hab; omega
        have hzero := canonEval_eq_zero_of_lt hxs b2 (by omega)
        simp [canonEval, hne, hzero] at h; exact absurd h.symm hne2
      · have hb : b1 = b2 := BaseUnit.rank_injective (by omega)
        subst hb
        have he : e1 = e2 := by simpa [canonEval] using congrFun heq b1
        subst he
        have htl_eq : canonEval xs = canonEval ys := by
          funext x
          by_cases hxb : x = b1
          · subst hxb
            rw [canonEval_eq_zero_of_lt hxs x (by omega), canonEval_eq_zero_of_lt hys x (by omega)]
          · simpa [canonEval, hxb] using congrFun heq x
        rw [canon_eval_injective xs ys (b1.rank + 1) hxs hys htl_eq]
/-- Theorem 23: Canonical group laws on `CanonUnit` (associativity, commutativity, identity, inverse zero-pruning). -/
theorem canon_abelian_group_laws {c1 c2 c3 : CanonUnit}
    (h1 : IsCanonical c1) (h2 : IsCanonical c2) (h3 : IsCanonical c3) :
    canonAdd (canonAdd c1 c2) c3 = canonAdd c1 (canonAdd c2 c3) ∧
    canonAdd c1 c2 = canonAdd c2 c1 ∧
    canonAdd c1 canonZero = c1 ∧
    canonAdd canonZero c1 = c1 ∧
    canonAdd c1 (canonNeg c1) = canonZero := by
  have h12 := canonAdd_preserves_canonical h1 h2
  have h23 := canonAdd_preserves_canonical h2 h3
  have hneg := (canonNeg_sound 0 c1 h1).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply canon_eval_injective _ _ 0
      (canonAdd_preserves_canonical h12 h3) (canonAdd_preserves_canonical h1 h23)
    rw [canonAdd_eval _ _ 0 h12 h3, canonAdd_eval _ _ 0 h1 h2,
        canonAdd_eval _ _ 0 h1 h23, canonAdd_eval _ _ 0 h2 h3]
    exact unitAdd_assoc _ _ _
  · apply canon_eval_injective _ _ 0 h12 (canonAdd_preserves_canonical h2 h1)
    rw [canonAdd_eval _ _ 0 h1 h2, canonAdd_eval _ _ 0 h2 h1]
    exact unitAdd_comm _ _
  · cases c1 <;> simp [canonAdd, canonZero]
  · simp [canonAdd, canonZero]
  · apply canon_eval_injective _ canonZero 0 (canonAdd_preserves_canonical h1 hneg) trivial
    rw [canonAdd_eval _ _ 0 h1 hneg, (canonNeg_sound 0 c1 h1).2]
    exact (unitAdd_neg_inverses _).1
/-- Theorem 24: Structural equality on canonical maps is equivalent to semantic exponent-map equality. -/
theorem canon_eq_iff_semantic_eq {c1 c2 : CanonUnit}
    (h1 : IsCanonical c1) (h2 : IsCanonical c2) :
    c1 = c2 ↔ canonEval c1 = canonEval c2 :=
  ⟨fun h => by rw [h], canon_eval_injective c1 c2 0 h1 h2⟩

-- ============================================================================
-- Section 4: Stage 1 Dimensional Expression Language & Type Soundness
-- ============================================================================
inductive CmpOp where | eq | lt | le deriving Repr, DecidableEq
inductive DimType where
  | tQty  : CanonUnit → DimType
  | tBool : DimType
  deriving Repr, DecidableEq
inductive DimExpr where
  | lit  : Int → CanonUnit → DimExpr
  | add  : DimExpr → DimExpr → DimExpr
  | sub  : DimExpr → DimExpr → DimExpr
  | mul  : DimExpr → DimExpr → DimExpr
  | div  : DimExpr → DimExpr → DimExpr
  | pow  : DimExpr → Int → DimExpr
  | sqrt : DimExpr → DimExpr
  | cmp  : CmpOp → DimExpr → DimExpr → DimExpr
  deriving Repr, DecidableEq
inductive DimVal where
  | vQty  : Int → CanonUnit → DimVal
  | vBool : Bool → DimVal
  deriving Repr, DecidableEq
def valType : DimVal → DimType
  | .vQty _ u => .tQty u
  | .vBool _  => .tBool
/-- Stage 1 static dimensional typechecker. -/
def typecheck : DimExpr → Option DimType
  | .lit _ u => if isCanonicalBool u then some (.tQty u) else none
  | .add e1 e2 =>
    match typecheck e1, typecheck e2 with
    | some (.tQty u1), some (.tQty u2) => if u1 = u2 then some (.tQty u1) else none
    | _, _ => none
  | .sub e1 e2 =>
    match typecheck e1, typecheck e2 with
    | some (.tQty u1), some (.tQty u2) => if u1 = u2 then some (.tQty u1) else none
    | _, _ => none
  | .mul e1 e2 =>
    match typecheck e1, typecheck e2 with
    | some (.tQty u1), some (.tQty u2) => some (.tQty (canonAdd u1 u2))
    | _, _ => none
  | .div e1 e2 =>
    match typecheck e1, typecheck e2 with
    | some (.tQty u1), some (.tQty u2) => some (.tQty (canonSub u1 u2))
    | _, _ => none
  | .pow e k =>
    match typecheck e with
    | some (.tQty u) => some (.tQty (canonScale k u))
    | _ => none
  | .sqrt e =>
    match typecheck e with
    | some (.tQty u) => if canonAllEven u then some (.tQty (canonHalf u)) else none
    | _ => none
  | .cmp _ e1 e2 =>
    match typecheck e1, typecheck e2 with
    | some (.tQty u1), some (.tQty u2) => if u1 = u2 then some .tBool else none
    | _, _ => none
def intPowNat (x : Int) : Nat → Int
  | 0     => 1
  | n + 1 => x * intPowNat x n
def intPow (x k : Int) : Int := if k ≥ 0 then intPowNat x k.toNat else 0
def intSqrtPayload (x : Int) : Int := if x ≥ 0 then Int.ofNat (Nat.sqrt x.toNat) else 0
def evalCmp : CmpOp → Int → Int → Bool
  | .eq, a, b => decide (a = b)
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
/-- Big-step dimensional evaluator (total structural recursion on `DimExpr`). -/
def evalExpr : DimExpr → Option DimVal
  | .lit n u => if isCanonicalBool u then some (.vQty n u) else none
  | .add e1 e2 =>
    match evalExpr e1, evalExpr e2 with
    | some (.vQty n1 u1), some (.vQty n2 u2) => if u1 = u2 then some (.vQty (n1 + n2) u1) else none
    | _, _ => none
  | .sub e1 e2 =>
    match evalExpr e1, evalExpr e2 with
    | some (.vQty n1 u1), some (.vQty n2 u2) => if u1 = u2 then some (.vQty (n1 - n2) u1) else none
    | _, _ => none
  | .mul e1 e2 =>
    match evalExpr e1, evalExpr e2 with
    | some (.vQty n1 u1), some (.vQty n2 u2) => some (.vQty (n1 * n2) (canonAdd u1 u2))
    | _, _ => none
  | .div e1 e2 =>
    match evalExpr e1, evalExpr e2 with
    | some (.vQty n1 u1), some (.vQty n2 u2) => some (.vQty (n1 / n2) (canonSub u1 u2))
    | _, _ => none
  | .pow e k =>
    match evalExpr e with
    | some (.vQty n u) => some (.vQty (intPow n k) (canonScale k u))
    | _ => none
  | .sqrt e =>
    match evalExpr e with
    | some (.vQty n u) => if canonAllEven u then some (.vQty (intSqrtPayload n) (canonHalf u)) else none
    | _ => none
  | .cmp op e1 e2 =>
    match evalExpr e1, evalExpr e2 with
    | some (.vQty n1 u1), some (.vQty n2 u2) => if u1 = u2 then some (.vBool (evalCmp op n1 n2)) else none
    | _, _ => none
/-- Theorem 25 (Canonical Invariant Preservation): every quantity unit inferred by `typecheck` is canonical. -/
theorem typecheck_preserves_canonical (e : DimExpr) :
    ∀ u, typecheck e = some (.tQty u) → IsCanonical u := by
  induction e with
  | lit _ u0 =>
    intro u h; simp only [typecheck] at h
    split at h
    · rename_i hc; cases h; exact (canonBoundBool_eq_true_iff 0 u0).mp hc
    · cases h
  | add e1 e2 ih1 _ =>
    intro u h; simp only [typecheck] at h
    split at h <;> try cases h
    rename_i u1 u2 h1 h2
    split at h <;> try cases h
    exact ih1 u h1
  | sub e1 e2 ih1 _ =>
    intro u h; simp only [typecheck] at h
    split at h <;> try cases h
    rename_i u1 u2 h1 h2
    split at h <;> try cases h
    exact ih1 u h1
  | mul e1 e2 ih1 ih2 =>
    intro u h; simp only [typecheck] at h
    split at h <;> try cases h
    rename_i u1 u2 h1 h2
    exact canonAdd_preserves_canonical (ih1 u1 h1) (ih2 u2 h2)
  | div e1 e2 ih1 ih2 =>
    intro u h; simp only [typecheck] at h
    split at h <;> try cases h
    rename_i u1 u2 h1 h2
    exact canonAdd_preserves_canonical (ih1 u1 h1) (canonNeg_sound 0 u2 (ih2 u2 h2)).1
  | pow e k ih =>
    intro u h; simp only [typecheck] at h
    split at h <;> try cases h
    rename_i u1 h1
    exact (canonScale_sound k u1 (ih u1 h1)).1
  | sqrt e ih =>
    intro u h; simp only [typecheck] at h
    split at h <;> try cases h
    rename_i u1 h1
    split at h <;> try cases h
    rename_i hev
    exact (canonHalf_sound (ih u1 h1) hev).1
  | cmp _ e1 e2 _ _ =>
    intro u h; simp only [typecheck] at h
    split at h <;> try cases h
    split at h <;> cases h
/-- Theorem 26 (Exact Add/Sub/Cmp Compatibility): `add`, `sub`, and `cmp` typecheck iff
    both operands have identical canonical units. -/
theorem exact_add_sub_cmp_compat (op : CmpOp) (e1 e2 : DimExpr) (t : DimType) :
    (typecheck (.add e1 e2) = some t ↔
      ∃ u, typecheck e1 = some (.tQty u) ∧ typecheck e2 = some (.tQty u) ∧ t = .tQty u) ∧
    (typecheck (.sub e1 e2) = some t ↔
      ∃ u, typecheck e1 = some (.tQty u) ∧ typecheck e2 = some (.tQty u) ∧ t = .tQty u) ∧
    (typecheck (.cmp op e1 e2) = some t ↔
      ∃ u, typecheck e1 = some (.tQty u) ∧ typecheck e2 = some (.tQty u) ∧ t = .tBool) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h; simp only [typecheck] at h
      split at h <;> try cases h
      rename_i u1 u2 h1 h2
      split at h <;> try cases h
      rename_i heq; subst heq; exact ⟨u1, h1, h2, rfl⟩
    · rintro ⟨u, h1, h2, rfl⟩; simp [typecheck, h1, h2]
  · constructor
    · intro h; simp only [typecheck] at h
      split at h <;> try cases h
      rename_i u1 u2 h1 h2
      split at h <;> try cases h
      rename_i heq; subst heq; exact ⟨u1, h1, h2, rfl⟩
    · rintro ⟨u, h1, h2, rfl⟩; simp [typecheck, h1, h2]
  · constructor
    · intro h; simp only [typecheck] at h
      split at h <;> try cases h
      rename_i u1 u2 h1 h2
      split at h <;> try cases h
      rename_i heq; subst heq; exact ⟨u1, h1, h2, rfl⟩
    · rintro ⟨u, h1, h2, rfl⟩; simp [typecheck, h1, h2]
/-- Theorem 27 (Dimensional Safety — Mismatch Rejection): adding, subtracting, or comparing
    quantities with distinct semantic units is statically rejected. -/
theorem mismatch_units_rejected {e1 e2 : DimExpr} {u1 u2 : CanonUnit} (op : CmpOp)
    (h1 : typecheck e1 = some (.tQty u1))
    (h2 : typecheck e2 = some (.tQty u2))
    (hne : canonEval u1 ≠ canonEval u2) :
    typecheck (.add e1 e2) = none ∧
    typecheck (.sub e1 e2) = none ∧
    typecheck (.cmp op e1 e2) = none := by
  have hu : u1 ≠ u2 := fun heq => hne (by rw [heq])
  simp [typecheck, h1, h2, hu]
/-- Theorem 28 (Self-Division Dimensionless Cancellation): dividing quantities of the same unit
    always produces dimensionless `canonZero`. -/
theorem div_same_unit_dimensionless {e1 e2 : DimExpr} {u : CanonUnit}
    (h1 : typecheck e1 = some (.tQty u))
    (h2 : typecheck e2 = some (.tQty u)) :
    typecheck (.div e1 e2) = some (.tQty canonZero) := by
  have hc : IsCanonical u := typecheck_preserves_canonical e1 u h1
  have hzero : canonSub u u = canonZero := (canon_abelian_group_laws hc hc hc).2.2.2.2
  simp [typecheck, h1, h2, hzero]
/-- Theorem 29 (Big-Step Soundness: Progress, Preservation & Termination): every statically
    well-typed Stage 1 expression terminates and evaluates to a value of the exact inferred type. -/
theorem typecheck_sound_eval (e : DimExpr) :
    ∀ t, typecheck e = some t → ∃ v, evalExpr e = some v ∧ valType v = t := by
  induction e with
  | lit n u =>
    intro t h; simp only [typecheck] at h
    split at h
    · rename_i hc; cases h; exact ⟨.vQty n u, by simp [evalExpr, hc], rfl⟩
    · cases h
  | add e1 e2 ih1 ih2 =>
    intro t h
    rcases (exact_add_sub_cmp_compat .eq e1 e2 t).1.mp h with ⟨u, h1, h2, rfl⟩
    rcases ih1 (.tQty u) h1 with ⟨v1, hv1, ht1⟩
    rcases ih2 (.tQty u) h2 with ⟨v2, hv2, ht2⟩
    cases v1 with | vBool _ => cases ht1 | vQty n1 _ =>
      cases ht1; cases v2 with | vBool _ => cases ht2 | vQty n2 _ =>
        cases ht2; exact ⟨.vQty (n1 + n2) u, by simp [evalExpr, hv1, hv2], rfl⟩
  | sub e1 e2 ih1 ih2 =>
    intro t h
    rcases (exact_add_sub_cmp_compat .eq e1 e2 t).2.1.mp h with ⟨u, h1, h2, rfl⟩
    rcases ih1 (.tQty u) h1 with ⟨v1, hv1, ht1⟩
    rcases ih2 (.tQty u) h2 with ⟨v2, hv2, ht2⟩
    cases v1 with | vBool _ => cases ht1 | vQty n1 _ =>
      cases ht1; cases v2 with | vBool _ => cases ht2 | vQty n2 _ =>
        cases ht2; exact ⟨.vQty (n1 - n2) u, by simp [evalExpr, hv1, hv2], rfl⟩
  | mul e1 e2 ih1 ih2 =>
    intro t h; simp only [typecheck] at h
    split at h <;> try cases h
    rename_i u1 u2 h1 h2
    rcases ih1 (.tQty u1) h1 with ⟨v1, hv1, ht1⟩
    rcases ih2 (.tQty u2) h2 with ⟨v2, hv2, ht2⟩
    cases v1 with | vBool _ => cases ht1 | vQty n1 _ =>
      cases ht1; cases v2 with | vBool _ => cases ht2 | vQty n2 _ =>
        cases ht2; exact ⟨.vQty (n1 * n2) (canonAdd u1 u2), by simp [evalExpr, hv1, hv2], rfl⟩
  | div e1 e2 ih1 ih2 =>
    intro t h; simp only [typecheck] at h
    split at h <;> try cases h
    rename_i u1 u2 h1 h2
    rcases ih1 (.tQty u1) h1 with ⟨v1, hv1, ht1⟩
    rcases ih2 (.tQty u2) h2 with ⟨v2, hv2, ht2⟩
    cases v1 with | vBool _ => cases ht1 | vQty n1 _ =>
      cases ht1; cases v2 with | vBool _ => cases ht2 | vQty n2 _ =>
        cases ht2; exact ⟨.vQty (n1 / n2) (canonSub u1 u2), by simp [evalExpr, hv1, hv2], rfl⟩
  | pow e k ih =>
    intro t h; simp only [typecheck] at h
    split at h <;> try cases h
    rename_i u1 h1
    rcases ih (.tQty u1) h1 with ⟨v, hv, ht⟩
    cases v with | vBool _ => cases ht | vQty n _ =>
      cases ht; exact ⟨.vQty (intPow n k) (canonScale k u1), by simp [evalExpr, hv], rfl⟩
  | sqrt e ih =>
    intro t h; simp only [typecheck] at h
    split at h <;> try cases h
    rename_i u1 h1
    split at h <;> try cases h
    rename_i hev
    rcases ih (.tQty u1) h1 with ⟨v, hv, ht⟩
    cases v with | vBool _ => cases ht | vQty n _ =>
      cases ht; exact ⟨.vQty (intSqrtPayload n) (canonHalf u1), by simp [evalExpr, hv, hev], rfl⟩
  | cmp op e1 e2 ih1 ih2 =>
    intro t h
    rcases (exact_add_sub_cmp_compat op e1 e2 t).2.2.mp h with ⟨u, h1, h2, rfl⟩
    rcases ih1 (.tQty u) h1 with ⟨v1, hv1, ht1⟩
    rcases ih2 (.tQty u) h2 with ⟨v2, hv2, ht2⟩
    cases v1 with | vBool _ => cases ht1 | vQty n1 _ =>
      cases ht1; cases v2 with | vBool _ => cases ht2 | vQty n2 _ =>
        cases ht2; exact ⟨.vBool (evalCmp op n1 n2), by simp [evalExpr, hv1, hv2], rfl⟩
def relabelPayloads (f : Int → Int) : DimExpr → DimExpr
  | .lit n u      => .lit (f n) u
  | .add e1 e2    => .add (relabelPayloads f e1) (relabelPayloads f e2)
  | .sub e1 e2    => .sub (relabelPayloads f e1) (relabelPayloads f e2)
  | .mul e1 e2    => .mul (relabelPayloads f e1) (relabelPayloads f e2)
  | .div e1 e2    => .div (relabelPayloads f e1) (relabelPayloads f e2)
  | .pow e k      => .pow (relabelPayloads f e) k
  | .sqrt e       => .sqrt (relabelPayloads f e)
  | .cmp op e1 e2 => .cmp op (relabelPayloads f e1) (relabelPayloads f e2)
/-- Theorem 30 (Payload Non-Interference): static dimensional typing is completely independent
    of runtime numeric payload values. -/
theorem typecheck_payload_noninterference (f : Int → Int) (e : DimExpr) :
    typecheck (relabelPayloads f e) = typecheck e := by
  induction e with
  | lit _ _ => rfl
  | add _ _ ih1 ih2 => simp [relabelPayloads, typecheck, ih1, ih2]
  | sub _ _ ih1 ih2 => simp [relabelPayloads, typecheck, ih1, ih2]
  | mul _ _ ih1 ih2 => simp [relabelPayloads, typecheck, ih1, ih2]
  | div _ _ ih1 ih2 => simp [relabelPayloads, typecheck, ih1, ih2]
  | pow _ _ ih => simp [relabelPayloads, typecheck, ih]
  | sqrt _ ih => simp [relabelPayloads, typecheck, ih]
  | cmp _ _ _ ih1 ih2 => simp [relabelPayloads, typecheck, ih1, ih2]
/-- Theorem 31 (Pow/Sqrt Roundtrip Type Equivalence): `sqrt(e^2)` always infers the exact same
    canonical unit as `e`. -/
theorem sqrt_square_type_equiv {e : DimExpr} {u : CanonUnit}
    (h : typecheck e = some (.tQty u)) :
    typecheck (.sqrt (.pow e 2)) = some (.tQty u) := by
  have hc : IsCanonical u := typecheck_preserves_canonical e u h
  have hsc := canonScale_sound 2 u hc
  have hev_sem : AllEven (canonEval (canonScale 2 u)) := by
    rw [hsc.2]; intro b; simp only [unitScale]; omega
  have hev_bool : canonAllEven (canonScale 2 u) = true :=
    (canonAllEven_iff_allEven hsc.1).mpr hev_sem
  have hhalf := canonHalf_sound hsc.1 hev_bool
  have hu_eq : canonHalf (canonScale 2 u) = u := by
    apply canon_eval_injective _ _ 0 hhalf.1 hc
    rw [hhalf.2, hsc.2]; exact unitHalf_of_double (canonEval u)
  simp [typecheck, h, hev_bool, hu_eq]

-- ============================================================================
-- Section 5: Matrix Multiplication Contraction Unit Preservation
-- ============================================================================
def contractUnits : List (CanonUnit × CanonUnit) → Option CanonUnit
  | [] => none
  | [(uA, uB)] => some (canonAdd uA uB)
  | (uA, uB) :: rest =>
    let prodU := canonAdd uA uB
    match contractUnits rest with
    | some accU => if prodU = accU then some prodU else none
    | none => none
def evalDotContract : List (DimVal × DimVal) → Option DimVal
  | [] => none
  | [(.vQty a uA, .vQty b uB)] => some (.vQty (a * b) (canonAdd uA uB))
  | (.vQty a uA, .vQty b uB) :: rest =>
    let prodU := canonAdd uA uB
    match evalDotContract rest with
    | some (.vQty acc accU) =>
      if prodU = accU then some (.vQty (a * b + acc) prodU) else none
    | _ => none
  | _ => none
/-- Theorem 32 (Uniform Matmul Contraction Unit Preservation): for any non-empty contraction
    of `k + 1` pairs with uniform matrix element units `(uA, uB)`, `contractUnits` succeeds
    and preserves the exact canonical unit `canonAdd uA uB`. -/
theorem contractUnits_uniform_preserves (k : Nat) (uA uB : CanonUnit) :
    contractUnits (List.replicate (k + 1) (uA, uB)) = some (canonAdd uA uB) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have hne : List.replicate (n + 1) (uA, uB) ≠ [] := by simp
    cases hrep : List.replicate (n + 1) (uA, uB) with
    | nil => exact absurd hrep hne
    | cons hd tl =>
      rw [hrep] at ih
      rw [List.replicate_succ, hrep]
      simp only [contractUnits, ih, ite_true]
/-- Theorem 33 (Matmul Contraction Runtime Soundness): if every pair in a non-empty contraction
    carries canonical units `(uA, uB)`, then `evalDotContract` terminates with a quantity of exact
    canonical unit `canonAdd uA uB`. -/
theorem evalDotContract_uniform_sound (uA uB : CanonUnit)
    (hA : IsCanonical uA) (hB : IsCanonical uB) :
    ∀ (pairs : List (DimVal × DimVal)),
      pairs ≠ [] →
      (∀ p, p ∈ pairs → ∃ a b, p = (.vQty a uA, .vQty b uB)) →
      ∃ total, evalDotContract pairs = some (.vQty total (canonAdd uA uB)) ∧
               IsCanonical (canonAdd uA uB) := by
  intro pairs
  induction pairs with
  | nil => intro hne; exact absurd rfl hne
  | cons hd tl ih =>
    intro _ hall
    rcases hall hd (List.Mem.head tl) with ⟨a, b, rfl⟩
    cases tl with
    | nil => exact ⟨a * b, rfl, canonAdd_preserves_canonical hA hB⟩
    | cons hd2 tl2 =>
      have htl_all : ∀ p, p ∈ (hd2 :: tl2) → ∃ a' b', p = (.vQty a' uA, .vQty b' uB) :=
        fun p hp => hall p (List.Mem.tail _ hp)
      rcases ih (List.cons_ne_nil _ _) htl_all with ⟨acc, hacc, hcan⟩
      exact ⟨a * b + acc, by simp only [evalDotContract, hacc, ite_true], hcan⟩
/-- Theorem 34 (Matmul Chained Associativity & Dimensionless Identity Preservation). -/
theorem matmul_unit_assoc_and_identity {uA uB uC : CanonUnit}
    (hA : IsCanonical uA) (hB : IsCanonical uB) (hC : IsCanonical uC) :
    canonAdd (canonAdd uA uB) uC = canonAdd uA (canonAdd uB uC) ∧
    canonAdd uA canonZero = uA ∧
    canonAdd canonZero uA = uA := by
  have h := canon_abelian_group_laws hA hB hC
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩
/-- Theorem 35 (Generalized Heterogeneous Dimensional-Grid Matmul Contraction):
    if `A_{i,r}` has unit `rowA i + colA r` and `B_{r,j}` has unit `rowB r + colB j`,
    and the inner contraction exponents balance (`colA r + rowB r = uInner`), then every
    contraction term has the exact same unit `rowA i + uInner + colB j`, independent of `r`. -/
theorem heterogeneous_matmul_contraction_unit_preservation {ι κ γ : Type}
    (rowA : ι → UnitExp) (colA : κ → UnitExp)
    (rowB : κ → UnitExp) (colB : γ → UnitExp)
    (uInner : UnitExp)
    (hbalance : ∀ r : κ, unitAdd (colA r) (rowB r) = uInner)
    (i : ι) (j : γ) (r : κ) :
    unitAdd (unitAdd (rowA i) (colA r)) (unitAdd (rowB r) (colB j)) =
      unitAdd (rowA i) (unitAdd uInner (colB j)) := by
  calc
    unitAdd (unitAdd (rowA i) (colA r)) (unitAdd (rowB r) (colB j))
      = unitAdd (rowA i) (unitAdd (colA r) (unitAdd (rowB r) (colB j))) :=
        unitAdd_assoc (rowA i) (colA r) (unitAdd (rowB r) (colB j))
    _ = unitAdd (rowA i) (unitAdd (unitAdd (colA r) (rowB r)) (colB j)) := by
        rw [← unitAdd_assoc (colA r) (rowB r) (colB j)]
    _ = unitAdd (rowA i) (unitAdd uInner (colB j)) := by
        rw [hbalance r]
/-- Theorem 36 (Heterogeneous Contraction List Soundness): any non-empty contraction list
    of canonical pairs whose semantic units all equal `uOut` (canonical) succeeds in
    `contractUnits` with exact canonical output `uOut`. -/
theorem contractUnits_heterogeneous_sound (uOut : CanonUnit) (hOut : IsCanonical uOut) :
    ∀ (pairs : List (CanonUnit × CanonUnit)),
      pairs ≠ [] →
      (∀ p, p ∈ pairs → IsCanonical p.1 ∧ IsCanonical p.2 ∧
        unitAdd (canonEval p.1) (canonEval p.2) = canonEval uOut) →
      contractUnits pairs = some uOut := by
  intro pairs
  induction pairs with
  | nil => intro hne; exact absurd rfl hne
  | cons hd tl ih =>
    intro _ hall
    rcases hd with ⟨u1, u2⟩
    rcases hall (u1, u2) (List.Mem.head tl) with ⟨hc1, hc2, heval⟩
    have hprod : canonAdd u1 u2 = uOut := by
      apply canon_eval_injective _ _ 0 (canonAdd_preserves_canonical hc1 hc2) hOut
      rw [canonAdd_eval u1 u2 0 hc1 hc2]; exact heval
    cases tl with
    | nil => simp [contractUnits, hprod]
    | cons hd2 tl2 =>
      have htl_all : ∀ p, p ∈ (hd2 :: tl2) → IsCanonical p.1 ∧ IsCanonical p.2 ∧
          unitAdd (canonEval p.1) (canonEval p.2) = canonEval uOut :=
        fun p hp => hall p (List.Mem.tail _ hp)
      have hrest := ih (List.cons_ne_nil _ _) htl_all
      simp only [contractUnits, hrest, hprod, ite_true]

end ZedVerify.Stage1DimensionalUnitsAlgebraSound
