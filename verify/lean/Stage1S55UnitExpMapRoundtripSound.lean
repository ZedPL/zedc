/-!
# S55 Canonical Multi-Denominator Unit Format/Parse Bijection Soundness

Formalizes Stage 1 physical-unit integer-exponent maps `Map BaseUnit Int`,
canonical Abelian group & quotient algebra (`mul`, `div`, `negMap`, `pow`),
the S55 unambiguous slash-separated formatter (`J/K/kg` instead of legacy `J/K*kg`),
and a total structural-recursion parenthesized unit parser.

Proves:
1. Canonical uniqueness (`canonical_ext`) and full Abelian group / quotient
   multiplication and division laws on canonical finite exponent maps.
2. Exact roundtrip bijection `parseUnitTokens (formatUnitMap m) = some m`
   for ALL finite canonical exponent maps `m`, plus formatter injectivity.
3. Zero sign-flip invariant on multi-term denominators, parenthesized group &
   power soundness (`a / (b * c) = (a / b) / c`, `(u)^n = [(u, n)]`), and
   witnesses of the legacy `J/K*kg` and `1/K*kg` sign-flip defects fixed by S55.

Pure Lean 4 core + `Init` only; standalone zero-trust kernel proof.
-/

namespace ZedVerify.Stage1S55UnitExpMapRoundtripSound

-- ============================================================================
-- Section 1: Base Units & Canonical Integer-Exponent Maps
-- ============================================================================
/-- Base physical unit identifier with total strict order on `id`. -/
structure BaseUnit where
  id : Nat
  deriving Repr, DecidableEq
/-- Canonical SI unit constants (ordered so `J < K < kg < m < s`). -/
def unitJ  : BaseUnit := ⟨0⟩
def unitK  : BaseUnit := ⟨1⟩
def unitKg : BaseUnit := ⟨2⟩
def unitM  : BaseUnit := ⟨3⟩
def unitS  : BaseUnit := ⟨4⟩
/-- Finite integer-exponent map represented as an association list. -/
abbrev UnitExpMap := List (BaseUnit × Int)
/-- All keys in `m` are strictly greater than `k`. -/
def AllGt (k : BaseUnit) : UnitExpMap → Prop
  | [] => True
  | (k', _) :: rest => k.id < k'.id ∧ AllGt k rest
/-- Keys appear in strictly ascending order (no duplicates). -/
def Sorted : UnitExpMap → Prop
  | [] => True
  | (k, _) :: rest => AllGt k rest ∧ Sorted rest
/-- Every stored exponent is non-zero (zero-exponent entries are pruned). -/
def NonZero : UnitExpMap → Prop
  | [] => True
  | (_, e) :: rest => e ≠ 0 ∧ NonZero rest
/-- Canonical invariant: strictly sorted keys and non-zero exponents. -/
def Canonical (m : UnitExpMap) : Prop := Sorted m ∧ NonZero m
/-- Pointwise exponent lookup, defaulting to `0` for absent base units. -/
def lookup : UnitExpMap → BaseUnit → Int
  | [], _ => 0
  | (k, e) :: rest, u => if k == u then e else lookup rest u
private theorem beq_false_of_ne (a b : BaseUnit) (h : a ≠ b) : (a == b) = false := by
  cases he : (a == b) with | false => rfl | true => exact absurd (eq_of_beq he) h
private theorem baseUnit_eq_of_id {a b : BaseUnit} (h : a.id = b.id) : a = b := by
  cases a; cases b; simp at h; subst h; rfl
theorem allGt_of_lt {a b : BaseUnit} {m : UnitExpMap}
    (hlt : a.id < b.id) (h : AllGt b m) : AllGt a m := by
  induction m with
  | nil => trivial
  | cons _ _ ih => exact ⟨Nat.lt_trans hlt h.1, ih h.2⟩
/-- Theorem 1: If all keys in `m` exceed `u`, then `lookup m u = 0`. -/
theorem lookup_eq_zero_of_allGt {u : BaseUnit} {m : UnitExpMap}
    (h : AllGt u m) : lookup m u = 0 := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, e⟩
    have hne := beq_false_of_ne k u (fun heq => by subst heq; exact Nat.lt_irrefl _ h.1)
    simp [lookup, hne, ih h.2]
/-- Theorem 2: Extensionality — canonical maps with equal lookups are identical. -/
theorem canonical_ext {m1 m2 : UnitExpMap}
    (h1 : Canonical m1) (h2 : Canonical m2)
    (heq : ∀ u, lookup m1 u = lookup m2 u) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil =>
    cases m2 with
    | nil => rfl
    | cons hd tl => have h0 := heq hd.1; simp [lookup] at h0; exact absurd h0.symm h2.2.1
  | cons hd1 tl1 ih =>
    rcases hd1 with ⟨k1, e1⟩
    cases m2 with
    | nil => have h0 := heq k1; simp [lookup] at h0; exact absurd h0 h1.2.1
    | cons hd2 tl2 =>
      rcases hd2 with ⟨k2, e2⟩
      by_cases hlt1 : k1.id < k2.id
      · have hgt : AllGt k1 ((k2, e2) :: tl2) := ⟨hlt1, allGt_of_lt hlt1 h2.1.1⟩
        have h0 := heq k1; rw [lookup_eq_zero_of_allGt hgt] at h0
        simp [lookup] at h0; exact absurd h0 h1.2.1
      · by_cases hlt2 : k2.id < k1.id
        · have hgt : AllGt k2 ((k1, e1) :: tl1) := ⟨hlt2, allGt_of_lt hlt2 h1.1.1⟩
          have h0 := heq k2; rw [lookup_eq_zero_of_allGt hgt] at h0
          simp [lookup] at h0; exact absurd h0.symm h2.2.1
        · have hk : k1 = k2 := baseUnit_eq_of_id (Nat.le_antisymm (Nat.not_lt.mp hlt2) (Nat.not_lt.mp hlt1))
          subst hk
          have he : e1 = e2 := by have h0 := heq k1; simp [lookup] at h0; exact h0
          subst he; congr 1
          exact ih ⟨h1.1.2, h1.2.2⟩ ⟨h2.1.2, h2.2.2⟩ (fun u => by
            by_cases hu : k1 == u
            · have hku := eq_of_beq hu; subst hku
              rw [lookup_eq_zero_of_allGt h1.1.1, lookup_eq_zero_of_allGt h2.1.1]
            · have h0 := heq u; simp [lookup, hu] at h0; exact h0)
/-- Theorem 3: The empty (dimensionless) map is canonical. -/
theorem canonical_empty : Canonical [] := ⟨trivial, trivial⟩
/-- Theorem 4: Any singleton with non-zero exponent is canonical. -/
theorem canonical_singleton (u : BaseUnit) (e : Int) (hne : e ≠ 0) : Canonical [(u, e)] :=
  ⟨⟨trivial, trivial⟩, ⟨hne, trivial⟩⟩
/-- Canonical exponent update: adds `d` to key `u`, pruning the key if the sum hits `0`. -/
def mapAddExp : UnitExpMap → BaseUnit → Int → UnitExpMap
  | [], u, d => if d == 0 then [] else [(u, d)]
  | (k, e) :: rest, u, d =>
    if u.id < k.id then
      if d == 0 then (k, e) :: rest else (u, d) :: (k, e) :: rest
    else if k.id < u.id then
      (k, e) :: mapAddExp rest u d
    else
      let nxt := e + d
      if nxt == 0 then rest else (k, nxt) :: rest
private theorem allGt_mapAddExp {a u : BaseUnit} {m : UnitExpMap} {d : Int}
    (hau : a.id < u.id) (hm : AllGt a m) : AllGt a (mapAddExp m u d) := by
  induction m with
  | nil => simp only [mapAddExp]; split <;> first | trivial | exact ⟨hau, trivial⟩
  | cons hd tl ih =>
    rcases hd with ⟨k, e⟩; simp only [mapAddExp]
    split
    · split <;> first | exact hm | exact ⟨hau, hm⟩
    · split
      · exact ⟨hm.1, ih hm.2⟩
      · split <;> first | exact hm.2 | exact hm
/-- Theorem 5: `mapAddExp` preserves the `Canonical` invariant. -/
theorem canonical_mapAddExp {m : UnitExpMap} (hm : Canonical m) (u : BaseUnit) (d : Int) :
    Canonical (mapAddExp m u d) := by
  induction m with
  | nil =>
    simp only [mapAddExp]; split
    · exact canonical_empty
    · rename_i hne; exact canonical_singleton u d (fun h => hne (by simp [h]))
  | cons hd tl ih =>
    rcases hd with ⟨k, e⟩; simp only [mapAddExp]
    split
    · rename_i hlt; split
      · exact hm
      · rename_i hne
        exact ⟨⟨⟨hlt, allGt_of_lt hlt hm.1.1⟩, hm.1⟩, ⟨fun h => hne (by simp [h]), hm.2⟩⟩
    · split
      · rename_i _ hlt
        have hrec := ih ⟨hm.1.2, hm.2.2⟩
        exact ⟨⟨allGt_mapAddExp hlt hm.1.1, hrec.1⟩, ⟨hm.2.1, hrec.2⟩⟩
      · split
        · exact ⟨hm.1.2, hm.2.2⟩
        · rename_i hne; exact ⟨hm.1, ⟨fun h => hne (by simp [h]), hm.2.2⟩⟩
/-- Theorem 6: Pointwise lookup law for `mapAddExp`. -/
theorem lookup_mapAddExp {m : UnitExpMap} (hm : Canonical m) (u x : BaseUnit) (d : Int) :
    lookup (mapAddExp m u d) x = if x == u then lookup m x + d else lookup m x := by
  induction m with
  | nil =>
    simp only [mapAddExp]; split
    · rename_i hd0; have h0 := eq_of_beq hd0; subst h0; split <;> simp [lookup]
    · by_cases hxu : x == u
      · have heq := eq_of_beq hxu; subst heq; simp [lookup]
      · have hux := beq_false_of_ne u x (fun h => hxu (by subst h; simp))
        simp [lookup, hxu, hux]
  | cons hd tl ih =>
    rcases hd with ⟨k, e⟩; simp only [mapAddExp]
    split
    · rename_i hlt; split
      · rename_i hd0; have h0 := eq_of_beq hd0; subst h0; split <;> simp
      · by_cases hxu : x == u
        · have heq := eq_of_beq hxu; subst heq
          have hgt : AllGt x ((k, e) :: tl) := ⟨hlt, allGt_of_lt hlt hm.1.1⟩
          rw [lookup_eq_zero_of_allGt hgt]; simp [lookup]
        · have hux := beq_false_of_ne u x (fun h => hxu (by subst h; simp))
          simp [lookup, hxu, hux]
    · rename_i hnl1; split
      · rename_i hlt2
        have hrec := ih ⟨hm.1.2, hm.2.2⟩
        by_cases hkx : k == x
        · have heq := eq_of_beq hkx; subst heq
          have hku := beq_false_of_ne k u (fun h => by subst h; exact Nat.lt_irrefl _ hlt2)
          simp [lookup, hku]
        · simp [lookup, hkx, hrec]
      · rename_i hnl2
        have hku : k = u := baseUnit_eq_of_id (Nat.le_antisymm (Nat.not_lt.mp hnl1) (Nat.not_lt.mp hnl2))
        subst hku; split
        · rename_i hs0; have hsum0 : e + d = 0 := eq_of_beq hs0
          by_cases hxk : x == k
          · have heq := eq_of_beq hxk; subst heq
            rw [lookup_eq_zero_of_allGt hm.1.1]; simp [lookup, hsum0]
          · have hkx := beq_false_of_ne k x (fun h => hxk (by subst h; simp))
            simp [lookup, hxk, hkx]
        · by_cases hxk : x == k
          · have heq := eq_of_beq hxk; subst heq; simp [lookup]
          · have hkx := beq_false_of_ne k x (fun h => hxk (by subst h; simp))
            simp [lookup, hxk, hkx]
/-- Theorem 7: Adding zero exponent leaves a canonical map unchanged. -/
theorem mapAddExp_zero {m : UnitExpMap} (hm : Canonical m) (u : BaseUnit) :
    mapAddExp m u 0 = m := by
  apply canonical_ext (canonical_mapAddExp hm u 0) hm
  intro x; rw [lookup_mapAddExp hm u x 0]; split <;> omega
/-- Theorem 8: Adding `d` and then `-d` cancels back to the original canonical map. -/
theorem mapAddExp_cancel {m : UnitExpMap} (hm : Canonical m) (u : BaseUnit) (d : Int) :
    mapAddExp (mapAddExp m u d) u (-d) = m := by
  have hm1 := canonical_mapAddExp hm u d
  apply canonical_ext (canonical_mapAddExp hm1 u (-d)) hm
  intro x; rw [lookup_mapAddExp hm1 u x (-d), lookup_mapAddExp hm u x d]; split <;> omega

-- ============================================================================
-- Section 2: Canonical Quotient & Abelian Group Algebra
-- ============================================================================
/-- Multiply two unit exponent maps by adding exponents pointwise. -/
def mul (m1 m2 : UnitExpMap) : UnitExpMap :=
  m2.foldl (fun acc kv => mapAddExp acc kv.1 kv.2) m1
/-- Invert a unit exponent map by negating every exponent. -/
def negMap (m : UnitExpMap) : UnitExpMap :=
  m.map (fun kv => (kv.1, -kv.2))
/-- Divide `m1` by `m2` (multiply `m1` by the inverse of `m2`). -/
def div (m1 m2 : UnitExpMap) : UnitExpMap := mul m1 (negMap m2)
/-- Raise a unit exponent map to integer power `n` (pruning all keys when `n = 0`). -/
def pow (m : UnitExpMap) (n : Int) : UnitExpMap :=
  if n == 0 then [] else m.map (fun kv => (kv.1, kv.2 * n))
/-- Total exponent contribution of a raw list for base unit `x`. -/
def sumFor : UnitExpMap → BaseUnit → Int
  | [], _ => 0
  | (k, e) :: rest, x => (if x == k then e else 0) + sumFor rest x
private theorem sumFor_eq_lookup {m : UnitExpMap} (hs : Sorted m) (x : BaseUnit) :
    sumFor m x = lookup m x := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, e⟩; simp only [sumFor, lookup]
    by_cases hkx : k == x
    · have heq := eq_of_beq hkx; subst heq; rw [ih hs.2, lookup_eq_zero_of_allGt hs.1]; simp
    · have hxk := beq_false_of_ne x k (fun h => hkx (by subst h; simp))
      rw [ih hs.2]; simp [hkx, hxk]
/-- Theorem 9: `mul` preserves `Canonical` for any right-hand operand list. -/
theorem canonical_mul {m1 : UnitExpMap} (h1 : Canonical m1) (m2 : UnitExpMap) :
    Canonical (mul m1 m2) := by
  unfold mul
  induction m2 generalizing m1 with
  | nil => exact h1
  | cons hd tl ih => exact ih (canonical_mapAddExp h1 hd.1 hd.2)
private theorem lookup_mul_sumFor {m1 : UnitExpMap} (h1 : Canonical m1)
    (m2 : UnitExpMap) (x : BaseUnit) :
    lookup (mul m1 m2) x = lookup m1 x + sumFor m2 x := by
  unfold mul
  induction m2 generalizing m1 with
  | nil => simp [sumFor]
  | cons hd tl ih =>
    rcases hd with ⟨k, e⟩; simp only [List.foldl, sumFor]
    rw [ih (canonical_mapAddExp h1 k e), lookup_mapAddExp h1 k x e]; split <;> omega
/-- Theorem 10: `lookup (mul m1 m2) x = lookup m1 x + lookup m2 x`. -/
theorem lookup_mul {m1 m2 : UnitExpMap} (h1 : Canonical m1) (h2 : Sorted m2) (x : BaseUnit) :
    lookup (mul m1 m2) x = lookup m1 x + lookup m2 x := by
  rw [lookup_mul_sumFor h1 m2 x, sumFor_eq_lookup h2 x]
private theorem allGt_map_val {a : BaseUnit} {m : UnitExpMap} (f : Int → Int)
    (h : AllGt a m) : AllGt a (m.map (fun kv => (kv.1, f kv.2))) := by
  induction m with | nil => trivial | cons _ _ ih => exact ⟨h.1, ih h.2⟩
private theorem sorted_map_val {m : UnitExpMap} (f : Int → Int)
    (h : Sorted m) : Sorted (m.map (fun kv => (kv.1, f kv.2))) := by
  induction m with | nil => trivial | cons _ _ ih => exact ⟨allGt_map_val f h.1, ih h.2⟩
/-- Theorem 11: `negMap` preserves `Canonical`. -/
theorem canonical_negMap {m : UnitExpMap} (hm : Canonical m) : Canonical (negMap m) := by
  refine ⟨sorted_map_val (fun e => -e) hm.1, ?_⟩
  have hnz := hm.2
  induction m with
  | nil => trivial
  | cons _ _ ih => exact ⟨fun h => hnz.1 (by omega), ih ⟨hm.1.2, hnz.2⟩ hnz.2⟩
/-- Theorem 12: `lookup (negMap m) x = -lookup m x`. -/
theorem lookup_negMap (m : UnitExpMap) (x : BaseUnit) :
    lookup (negMap m) x = -lookup m x := by
  induction m with
  | nil => simp [negMap, lookup]
  | cons hd tl ih =>
    rcases hd with ⟨k, e⟩; simp only [negMap, List.map, lookup]
    split <;> first | rfl | exact ih
/-- Theorem 13: `div` preserves `Canonical`. -/
theorem canonical_div {m1 : UnitExpMap} (h1 : Canonical m1) (m2 : UnitExpMap) :
    Canonical (div m1 m2) := canonical_mul h1 (negMap m2)
/-- Theorem 14: `lookup (div m1 m2) x = lookup m1 x - lookup m2 x`. -/
theorem lookup_div {m1 m2 : UnitExpMap} (h1 : Canonical m1) (h2 : Sorted m2) (x : BaseUnit) :
    lookup (div m1 m2) x = lookup m1 x - lookup m2 x := by
  have hs : Sorted (negMap m2) := sorted_map_val (fun e => -e) h2
  unfold div; rw [lookup_mul h1 hs x, lookup_negMap]; omega
/-- Theorem 15: `pow` preserves `Canonical`. -/
theorem canonical_pow {m : UnitExpMap} (hm : Canonical m) (n : Int) : Canonical (pow m n) := by
  unfold pow; split
  · exact canonical_empty
  · rename_i hn0
    have hn : n ≠ 0 := fun h => hn0 (by simp [h])
    refine ⟨sorted_map_val (fun e => e * n) hm.1, ?_⟩
    have hnz := hm.2
    induction m with
    | nil => trivial
    | cons _ _ ih =>
      refine ⟨fun hp => ?_, ih ⟨hm.1.2, hnz.2⟩ hnz.2⟩
      rcases Int.mul_eq_zero.mp hp with h | h
      · exact hnz.1 h
      · exact hn h
/-- Theorem 16: `lookup (pow m n) x = lookup m x * n`. -/
theorem lookup_pow (m : UnitExpMap) (n : Int) (x : BaseUnit) :
    lookup (pow m n) x = lookup m x * n := by
  unfold pow; split
  · rename_i hn0; have h0 := eq_of_beq hn0; subst h0; simp [lookup]
  · induction m with
    | nil => simp [lookup]
    | cons hd tl ih =>
      rcases hd with ⟨k, e⟩; simp only [List.map, lookup]
      split <;> first | rfl | exact ih
/-- Theorem 17: Multiplication of canonical unit maps is commutative. -/
theorem mul_comm {m1 m2 : UnitExpMap} (h1 : Canonical m1) (h2 : Canonical m2) :
    mul m1 m2 = mul m2 m1 := by
  apply canonical_ext (canonical_mul h1 m2) (canonical_mul h2 m1)
  intro x; rw [lookup_mul h1 h2.1 x, lookup_mul h2 h1.1 x]; omega
/-- Theorem 18: Multiplication of canonical unit maps is associative. -/
theorem mul_assoc {m1 m2 m3 : UnitExpMap}
    (h1 : Canonical m1) (h2 : Canonical m2) (h3 : Canonical m3) :
    mul (mul m1 m2) m3 = mul m1 (mul m2 m3) := by
  have h12 := canonical_mul h1 m2; have h23 := canonical_mul h2 m3
  apply canonical_ext (canonical_mul h12 m3) (canonical_mul h1 (mul m2 m3))
  intro x
  rw [lookup_mul h12 h3.1 x, lookup_mul h1 h2.1 x, lookup_mul h1 h23.1 x, lookup_mul h2 h3.1 x]; omega
/-- Theorem 19: Empty map is a left and right identity for `mul`. -/
theorem mul_empty_left {m : UnitExpMap} (hm : Canonical m) : mul [] m = m := by
  apply canonical_ext (canonical_mul canonical_empty m) hm
  intro x; rw [lookup_mul canonical_empty hm.1 x]; simp [lookup]
theorem mul_empty_right (m : UnitExpMap) : mul m [] = m := rfl
/-- Theorem 20: Dividing any canonical unit map by itself yields the dimensionless map `[]`. -/
theorem div_self_eq_empty {m : UnitExpMap} (hm : Canonical m) : div m m = [] := by
  apply canonical_ext (canonical_div hm m) canonical_empty
  intro x; rw [lookup_div hm hm.1 x]; simp [lookup]
/-- Theorem 21: `(m1 * m2) / m2 = m1`. -/
theorem mul_div_cancel {m1 m2 : UnitExpMap} (h1 : Canonical m1) (h2 : Canonical m2) :
    div (mul m1 m2) m2 = m1 := by
  have h12 := canonical_mul h1 m2
  apply canonical_ext (canonical_div h12 m2) h1
  intro x; rw [lookup_div h12 h2.1 x, lookup_mul h1 h2.1 x]; omega
/-- Theorem 22: `(m1 / m2) * m2 = m1`. -/
theorem div_mul_cancel {m1 m2 : UnitExpMap} (h1 : Canonical m1) (h2 : Canonical m2) :
    mul (div m1 m2) m2 = m1 := by
  have hd := canonical_div h1 m2
  apply canonical_ext (canonical_mul hd m2) h1
  intro x; rw [lookup_mul hd h2.1 x, lookup_div h1 h2.1 x]; omega
/-- Theorem 23: Multi-denominator quotient law `(a / b) / c = a / (b * c)` (`J/K/kg = J/(K*kg)`). -/
theorem div_div_eq_div_mul {a b c : UnitExpMap}
    (ha : Canonical a) (hb : Canonical b) (hc : Canonical c) :
    div (div a b) c = div a (mul b c) := by
  have hab := canonical_div ha b; have hbc := canonical_mul hb c
  apply canonical_ext (canonical_div hab c) (canonical_div ha (mul b c))
  intro x
  rw [lookup_div hab hc.1 x, lookup_div ha hb.1 x, lookup_div ha hbc.1 x, lookup_mul hb hc.1 x]; omega
/-- Theorem 24: Quotient multiplication law `(a / b) * (c / d) = (a * c) / (b * d)`. -/
theorem div_mul_quotient {a b c d : UnitExpMap}
    (ha : Canonical a) (hb : Canonical b) (hc : Canonical c) (hd : Canonical d) :
    mul (div a b) (div c d) = div (mul a c) (mul b d) := by
  have hab := canonical_div ha b; have hcd := canonical_div hc d
  have hac := canonical_mul ha c; have hbd := canonical_mul hb d
  apply canonical_ext (canonical_mul hab (div c d)) (canonical_div hac (mul b d))
  intro x
  rw [lookup_mul hab hcd.1 x, lookup_div ha hb.1 x, lookup_div hc hd.1 x,
      lookup_div hac hbd.1 x, lookup_mul ha hc.1 x, lookup_mul hb hd.1 x]; omega
/-- Theorem 25: Quotient division law `(a / b) / (c / d) = (a * d) / (b * c)`. -/
theorem div_div_quotient {a b c d : UnitExpMap}
    (ha : Canonical a) (hb : Canonical b) (hc : Canonical c) (hd : Canonical d) :
    div (div a b) (div c d) = div (mul a d) (mul b c) := by
  have hab := canonical_div ha b; have hcd := canonical_div hc d
  have had := canonical_mul ha d; have hbc := canonical_mul hb c
  apply canonical_ext (canonical_div hab (div c d)) (canonical_div had (mul b c))
  intro x
  rw [lookup_div hab hcd.1 x, lookup_div ha hb.1 x, lookup_div hc hd.1 x,
      lookup_div had hbc.1 x, lookup_mul ha hd.1 x, lookup_mul hb hc.1 x]; omega
/-- Theorem 26: Power additivity `m^(a + b) = m^a * m^b`. -/
theorem pow_add {m : UnitExpMap} (hm : Canonical m) (a b : Int) :
    pow m (a + b) = mul (pow m a) (pow m b) := by
  have ha := canonical_pow hm a; have hb := canonical_pow hm b
  apply canonical_ext (canonical_pow hm (a + b)) (canonical_mul ha (pow m b))
  intro x; rw [lookup_pow, lookup_mul ha hb.1 x, lookup_pow, lookup_pow, Int.mul_add]
/-- Theorem 27: Power multiplicativity `(m^a)^b = m^(a * b)`. -/
theorem pow_mul {m : UnitExpMap} (hm : Canonical m) (a b : Int) :
    pow (pow m a) b = pow m (a * b) := by
  apply canonical_ext (canonical_pow (canonical_pow hm a) b) (canonical_pow hm (a * b))
  intro x; rw [lookup_pow, lookup_pow, lookup_pow, Int.mul_assoc]
/-- Theorem 28: `m^(-1) = negMap m` and `m^1 = m`. -/
theorem pow_neg_one {m : UnitExpMap} (hm : Canonical m) : pow m (-1) = negMap m := by
  apply canonical_ext (canonical_pow hm (-1)) (canonical_negMap hm)
  intro x; rw [lookup_pow, lookup_negMap]; omega
theorem pow_one {m : UnitExpMap} (hm : Canonical m) : pow m 1 = m := by
  apply canonical_ext (canonical_pow hm 1) hm
  intro x; rw [lookup_pow]; omega

-- ============================================================================
-- Section 3: Unambiguous Slash-Separated Formatter & Parenthesized Parser
-- ============================================================================
/-- Unit expression token alphabet (supporting `*`, `/`, `^`, `1`, and `(...)`). -/
inductive UnitTok where
  | one | atom (u : BaseUnit) | caret | intLit (n : Int)
  | star | slash | lparen | rparen
  deriving Repr, DecidableEq
/-- Positive-exponent entries `(k, e)` with `e > 0`, preserving key order. -/
def posTerms : UnitExpMap → List (BaseUnit × Int)
  | [] => []
  | (k, e) :: rest => if e > 0 then (k, e) :: posTerms rest else posTerms rest
/-- Negative-exponent entries `(k, -e)` with `-e > 0`, preserving key order. -/
def negTerms : UnitExpMap → List (BaseUnit × Int)
  | [] => []
  | (k, e) :: rest => if e < 0 then (k, -e) :: negTerms rest else negTerms rest
/-- Format a single factor `k^mag`, omitting `^1` when `mag = 1`. -/
def formatFactor (k : BaseUnit) (mag : Int) : List UnitTok :=
  if mag == 1 then [.atom k] else [.atom k, .caret, .intLit mag]
/-- Prefix every factor in a list with separator `sep`. -/
def prefixEach (sep : UnitTok) : List (BaseUnit × Int) → List UnitTok
  | [] => []
  | (k, mag) :: rest => sep :: formatFactor k mag ++ prefixEach sep rest
/-- Join a non-empty list of factors with separator token `sep`. -/
def joinFactors (sep : UnitTok) : List (BaseUnit × Int) → List UnitTok
  | [] => []
  | (k, mag) :: rest => formatFactor k mag ++ prefixEach sep rest
/-- S55 unambiguous slash-separated formatter (`J/K/kg`, `1/K/kg`, `m^2/s^2`, `1`). -/
def formatUnitMap (m : UnitExpMap) : List UnitTok :=
  match posTerms m, negTerms m with
  | [], [] => [.one]
  | [], ns => .one :: prefixEach .slash ns
  | ps, [] => joinFactors .star ps
  | ps, ns => joinFactors .star ps ++ prefixEach .slash ns
/-- Legacy pre-S55 formatter that joined denominator terms with `*` (`J/K*kg`). -/
def formatLegacy (m : UnitExpMap) : List UnitTok :=
  match posTerms m, negTerms m with
  | [], [] => [.one]
  | [], ns => .one :: .slash :: joinFactors .star ns
  | ps, [] => joinFactors .star ps
  | ps, ns => joinFactors .star ps ++ [.slash] ++ joinFactors .star ns
mutual
  /-- Parse a primary unit atom (`1`, base unit, or parenthesized sub-expression). -/
  def parsePrimary : Nat → List UnitTok → Option (UnitExpMap × List UnitTok)
    | 0, _ => none
    | _, .one :: rest => some ([], rest)
    | _, .atom u :: rest => some ([(u, 1)], rest)
    | f + 1, .lparen :: rest =>
      match parseExpr f rest with
      | some (m, .rparen :: rest') => some (m, rest')
      | _ => none
    | _, _ => none
  /-- Parse a primary optionally followed by `^n` (`n ≠ 0`). -/
  def parseFactor : Nat → List UnitTok → Option (UnitExpMap × List UnitTok)
    | 0, _ => none
    | f + 1, ts =>
      match parsePrimary f ts with
      | none => none
      | some (m, .caret :: .intLit n :: rest) =>
        if n == 0 then none else some (pow m n, rest)
      | some (m, rest) => some (m, rest)
  /-- Left-associative `*` / `/` chain tail (matching `alg_unit_parse_exp_map`). -/
  def parseExprTail : Nat → UnitExpMap → List UnitTok → Option (UnitExpMap × List UnitTok)
    | 0, _, _ => none
    | f + 1, acc, .star :: rest =>
      match parseFactor f rest with
      | some (m, rest') => parseExprTail f (mul acc m) rest'
      | none => none
    | f + 1, acc, .slash :: rest =>
      match parseFactor f rest with
      | some (m, rest') => parseExprTail f (div acc m) rest'
      | none => none
    | _ + 1, acc, ts => some (acc, ts)
  /-- Parse a full unit expression `Factor (('*' | '/') Factor)*`. -/
  def parseExpr : Nat → List UnitTok → Option (UnitExpMap × List UnitTok)
    | 0, _ => none
    | f + 1, ts =>
      match parseFactor f ts with
      | some (m, rest) => parseExprTail f m rest
      | none => none
end
/-- Top-level total parenthesized unit parser consuming the entire token stream. -/
def parseUnitTokens (ts : List UnitTok) : Option UnitExpMap :=
  match parseExpr (3 * ts.length + 4) ts with
  | some (m, []) => some m
  | _ => none
private theorem allGt_posTerms {a : BaseUnit} {m : UnitExpMap} (h : AllGt a m) :
    AllGt a (posTerms m) := by
  induction m with
  | nil => trivial
  | cons hd tl ih => rcases hd with ⟨k, e⟩; simp only [posTerms]; split <;> first | exact ⟨h.1, ih h.2⟩ | exact ih h.2
private theorem allGt_negTerms {a : BaseUnit} {m : UnitExpMap} (h : AllGt a m) :
    AllGt a (negTerms m) := by
  induction m with
  | nil => trivial
  | cons hd tl ih => rcases hd with ⟨k, e⟩; simp only [negTerms]; split <;> first | exact ⟨h.1, ih h.2⟩ | exact ih h.2
private theorem sorted_posTerms {m : UnitExpMap} (h : Sorted m) : Sorted (posTerms m) := by
  induction m with
  | nil => trivial
  | cons hd tl ih => rcases hd with ⟨k, e⟩; simp only [posTerms]; split <;> first | exact ⟨allGt_posTerms h.1, ih h.2⟩ | exact ih h.2
private theorem sorted_negTerms {m : UnitExpMap} (h : Sorted m) : Sorted (negTerms m) := by
  induction m with
  | nil => trivial
  | cons hd tl ih => rcases hd with ⟨k, e⟩; simp only [negTerms]; split <;> first | exact ⟨allGt_negTerms h.1, ih h.2⟩ | exact ih h.2
private theorem posTerms_all_pos (m : UnitExpMap) : ∀ p ∈ posTerms m, p.2 > 0 := by
  induction m with
  | nil => intro p hp; cases hp
  | cons hd tl ih =>
    rcases hd with ⟨k, e⟩; simp only [posTerms]; split
    · rename_i hpos; intro p hp; cases hp with | head => exact hpos | tail _ h => exact ih p h
    · exact ih
private theorem negTerms_all_pos (m : UnitExpMap) : ∀ p ∈ negTerms m, p.2 > 0 := by
  induction m with
  | nil => intro p hp; cases hp
  | cons hd tl ih =>
    rcases hd with ⟨k, e⟩; simp only [negTerms]; split
    · rename_i hneg; intro p hp; cases hp with | head => omega | tail _ h => exact ih p h
    · exact ih
private theorem lookup_pos_sub_neg {m : UnitExpMap} (hm : Canonical m) (x : BaseUnit) :
    lookup (posTerms m) x - lookup (negTerms m) x = lookup m x := by
  induction m with
  | nil => simp [posTerms, negTerms, lookup]
  | cons hd tl ih =>
    rcases hd with ⟨k, e⟩
    have hrec := ih ⟨hm.1.2, hm.2.2⟩; have hne := hm.2.1
    by_cases hpos : e > 0
    · have hnn : ¬(e < 0) := by omega
      simp only [posTerms, negTerms, hpos, hnn, ite_true, ite_false, lookup]
      by_cases hkx : k == x
      · have heq := eq_of_beq hkx; subst heq; rw [lookup_eq_zero_of_allGt (allGt_negTerms hm.1.1)]; simp
      · simp [hkx, hrec]
    · have hneg : e < 0 := by omega
      simp only [posTerms, negTerms, hpos, hneg, ite_true, ite_false, lookup]
      by_cases hkx : k == x
      · have heq := eq_of_beq hkx; subst heq; rw [lookup_eq_zero_of_allGt (allGt_posTerms hm.1.1)]; simp
      · simp [hkx, hrec]
/-- Theorem 29: Reconstructing a canonical map from its positive and negative partitions. -/
theorem posTerms_negTerms_reconstruct {m : UnitExpMap} (hm : Canonical m) :
    div (mul [] (posTerms m)) (negTerms m) = m := by
  have hpos := canonical_mul canonical_empty (posTerms m)
  apply canonical_ext (canonical_div hpos (negTerms m)) hm
  intro x
  rw [lookup_div hpos (sorted_negTerms hm.1) x, lookup_mul canonical_empty (sorted_posTerms hm.1) x]
  simp only [lookup, Int.zero_add]
  exact lookup_pos_sub_neg hm x
/-- Helper: parsing a single formatted factor `k` or `k^mag` (`mag > 0`). -/
theorem parseFactor_formatFactor (k : BaseUnit) (mag : Int) (hmag : mag > 0)
    (rest : List UnitTok) (hhead : rest.head? ≠ some .caret) (f : Nat) (hf : 2 ≤ f) :
    parseFactor f (formatFactor k mag ++ rest) = some ([(k, mag)], rest) := by
  cases f with
  | zero => omega
  | succ f' =>
    cases f' with
    | zero => omega
    | succ f'' =>
      unfold formatFactor
      by_cases h1 : mag == 1
      · have hm1 := eq_of_beq h1; subst hm1
        simp only [beq_self_eq_true, ite_true, List.singleton_append, parseFactor, parsePrimary]
        cases rest with
        | nil => rfl
        | cons t ts => cases t <;> simp at hhead ⊢
      · have hne0 : (mag == 0) = false := by
          cases h0 : (mag == 0) with | false => rfl | true => have := eq_of_beq h0; omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h h1)]
        simp [parseFactor, parsePrimary, hne0, pow]
private theorem prefixEach_head_ne_caret (sep : UnitTok) (hsep : sep ≠ .caret)
    (fs : List (BaseUnit × Int)) (suffix : List UnitTok)
    (hsuf : suffix.head? ≠ some .caret) :
    (prefixEach sep fs ++ suffix).head? ≠ some .caret := by
  cases fs with
  | nil => exact hsuf
  | cons _ _ => simp only [prefixEach, List.cons_append, List.head?_cons]; intro h; exact hsep (Option.some.inj h)
/-- Theorem 30: Exact fold semantics of `parseExprTail` over `*`-separated numerator chains. -/
theorem parseExprTail_prefixEach_star (ps : List (BaseUnit × Int)) (acc : UnitExpMap)
    (suffix : List UnitTok) (f : Nat)
    (hpos : ∀ p ∈ ps, p.2 > 0) (hsuf : suffix.head? ≠ some .caret) (hf : ps.length + 2 ≤ f) :
    parseExprTail f acc (prefixEach .star ps ++ suffix) =
      parseExprTail (f - ps.length) (mul acc ps) suffix := by
  induction ps generalizing acc f with
  | nil => simp [prefixEach, mul]
  | cons hd tl ih =>
    rcases hd with ⟨k, mag⟩
    cases f with
    | zero => simp at hf
    | succ f' =>
      have hmag : mag > 0 := hpos (k, mag) (List.Mem.head _)
      have htl : ∀ p ∈ tl, p.2 > 0 := fun p hp => hpos p (List.Mem.tail _ hp)
      have hf' : tl.length + 2 ≤ f' := by simp at hf; omega
      have hhd := prefixEach_head_ne_caret .star (by decide) tl suffix hsuf
      simp only [prefixEach, List.cons_append, List.append_assoc, parseExprTail]
      rw [parseFactor_formatFactor k mag hmag (prefixEach .star tl ++ suffix) hhd f' (by omega)]
      dsimp only
      have hrec := ih (mul acc [(k, mag)]) f' htl hf'
      have hmul : mul (mul acc [(k, mag)]) tl = mul acc ((k, mag) :: tl) := rfl
      have hsub : f' - tl.length = f' + 1 - ((k, mag) :: tl).length := by simp
      rw [hrec, hmul, hsub]
/-- Theorem 31: Exact fold semantics of `parseExprTail` over `/`-separated denominator chains. -/
theorem parseExprTail_prefixEach_slash (ns : List (BaseUnit × Int)) (acc : UnitExpMap)
    (suffix : List UnitTok) (f : Nat)
    (hpos : ∀ p ∈ ns, p.2 > 0) (hsuf : suffix.head? ≠ some .caret) (hf : ns.length + 2 ≤ f) :
    parseExprTail f acc (prefixEach .slash ns ++ suffix) =
      parseExprTail (f - ns.length) (div acc ns) suffix := by
  induction ns generalizing acc f with
  | nil => simp [prefixEach, div, negMap, mul]
  | cons hd tl ih =>
    rcases hd with ⟨k, mag⟩
    cases f with
    | zero => simp at hf
    | succ f' =>
      have hmag : mag > 0 := hpos (k, mag) (List.Mem.head _)
      have htl : ∀ p ∈ tl, p.2 > 0 := fun p hp => hpos p (List.Mem.tail _ hp)
      have hf' : tl.length + 2 ≤ f' := by simp at hf; omega
      have hhd := prefixEach_head_ne_caret .slash (by decide) tl suffix hsuf
      simp only [prefixEach, List.cons_append, List.append_assoc, parseExprTail]
      rw [parseFactor_formatFactor k mag hmag (prefixEach .slash tl ++ suffix) hhd f' (by omega)]
      dsimp only
      have hrec := ih (div acc [(k, mag)]) f' htl hf'
      have hdiv : div (div acc [(k, mag)]) tl = div acc ((k, mag) :: tl) := rfl
      have hsub : f' - tl.length = f' + 1 - ((k, mag) :: tl).length := by simp
      rw [hrec, hdiv, hsub]
private theorem parseExprTail_nil (f : Nat) (hf : 1 ≤ f) (acc : UnitExpMap) :
    parseExprTail f acc [] = some (acc, []) := by
  cases f with | zero => omega | succ _ => rfl
private theorem length_formatFactor_ge_one (k : BaseUnit) (mag : Int) :
    1 ≤ (formatFactor k mag).length := by unfold formatFactor; split <;> simp
private theorem length_prefixEach_ge (sep : UnitTok) (fs : List (BaseUnit × Int)) :
    fs.length ≤ (prefixEach sep fs).length := by
  induction fs with
  | nil => simp [prefixEach]
  | cons hd tl ih =>
    rcases hd with ⟨k, mag⟩; simp only [prefixEach, List.length_cons, List.length_append]
    have := length_formatFactor_ge_one k mag; omega
private theorem parseFactor_one_slash (f : Nat) (hf : 2 ≤ f) (ns : List (BaseUnit × Int)) :
    parseFactor f (.one :: prefixEach .slash ns) = some ([], prefixEach .slash ns) := by
  cases f with
  | zero => omega
  | succ f' => cases f' with | zero => omega | succ _ => cases ns <;> rfl
/-- Theorem 32 (Main Roundtrip Bijection): `parseUnitTokens (formatUnitMap m) = some m`
    for ALL finite canonical integer-exponent unit maps `m`. -/
theorem parse_format_roundtrip {m : UnitExpMap} (hm : Canonical m) :
    parseUnitTokens (formatUnitMap m) = some m := by
  have hrecon := posTerms_negTerms_reconstruct hm
  have hp_all := posTerms_all_pos m
  have hn_all := negTerms_all_pos m
  unfold parseUnitTokens formatUnitMap
  generalize hps_eq : posTerms m = ps at hrecon hp_all ⊢
  generalize hns_eq : negTerms m = ns at hrecon hn_all ⊢
  cases ps with
  | nil =>
    cases ns with
    | nil =>
      simp only [mul, div, negMap, List.map, List.foldl] at hrecon; subst hrecon; rfl
    | cons nh nt =>
      dsimp only
      have hln := length_prefixEach_ge .slash (nh :: nt)
      have hlen : (nh :: nt).length + 2 ≤ 3 * (.one :: prefixEach .slash (nh :: nt)).length + 3 := by
        simp only [List.length_cons] at hln ⊢; omega
      simp only [parseExpr]
      rw [parseFactor_one_slash _ (by omega) (nh :: nt)]; dsimp only
      have htail := parseExprTail_prefixEach_slash (nh :: nt) [] [] _ hn_all (by simp) hlen
      simp only [List.append_nil] at htail
      rw [htail, parseExprTail_nil _ (by omega)]
      simp only [mul, List.foldl] at hrecon; rw [hrecon]
  | cons ph pt =>
    rcases ph with ⟨pk, pmag⟩
    have hpmag : pmag > 0 := hp_all (pk, pmag) (List.Mem.head _)
    have hpt_all : ∀ p ∈ pt, p.2 > 0 := fun p hp => hp_all p (List.Mem.tail _ hp)
    have hne0 : (pmag == 0) = false := by
      cases h0 : (pmag == 0) with | false => rfl | true => have := eq_of_beq h0; omega
    cases ns with
    | nil =>
      dsimp only [joinFactors]
      have hlp := length_prefixEach_ge .star pt
      have hlf := length_formatFactor_ge_one pk pmag
      have hhd := prefixEach_head_ne_caret .star (by decide) pt [] (by simp)
      simp only [List.append_nil] at hhd
      have hlen_pt : pt.length + 2 ≤ 3 * (formatFactor pk pmag ++ prefixEach .star pt).length + 3 := by
        simp only [List.length_append]; omega
      simp only [parseExpr]
      rw [parseFactor_formatFactor pk pmag hpmag (prefixEach .star pt) hhd _ (by omega)]; dsimp only
      have htail := parseExprTail_prefixEach_star pt [(pk, pmag)] [] _ hpt_all (by simp) hlen_pt
      simp only [List.append_nil] at htail
      rw [htail, parseExprTail_nil _ (by omega)]
      have hfold : mul [(pk, pmag)] pt = div (mul [] ((pk, pmag) :: pt)) [] := by
        simp [div, negMap, mul, mapAddExp, hne0]
      rw [hfold, hrecon]
    | cons nh nt =>
      dsimp only [joinFactors]; rw [List.append_assoc]
      have hlp := length_prefixEach_ge .star pt
      have hln := length_prefixEach_ge .slash (nh :: nt)
      have hlf := length_formatFactor_ge_one pk pmag
      have hhd_slash : (prefixEach .slash (nh :: nt)).head? ≠ some .caret := by simp [prefixEach]
      have hhd_all := prefixEach_head_ne_caret .star (by decide) pt (prefixEach .slash (nh :: nt)) hhd_slash
      have htot : (formatFactor pk pmag ++ (prefixEach .star pt ++ prefixEach .slash (nh :: nt))).length =
          (formatFactor pk pmag).length + (prefixEach .star pt).length + (prefixEach .slash (nh :: nt)).length := by
        simp [List.length_append, Nat.add_assoc]
      simp only [parseExpr]
      rw [parseFactor_formatFactor pk pmag hpmag
        (prefixEach .star pt ++ prefixEach .slash (nh :: nt)) hhd_all _ (by omega)]; dsimp only
      rw [parseExprTail_prefixEach_star pt [(pk, pmag)]
        (prefixEach .slash (nh :: nt)) _ hpt_all hhd_slash (by omega)]
      have htail_ns := parseExprTail_prefixEach_slash (nh :: nt) (mul [(pk, pmag)] pt) []
        (3 * (formatFactor pk pmag ++ (prefixEach .star pt ++ prefixEach .slash (nh :: nt))).length + 3 - pt.length)
        hn_all (by simp) (by omega)
      simp only [List.append_nil] at htail_ns
      rw [htail_ns, parseExprTail_nil _ (by omega)]
      have hfold : div (mul [(pk, pmag)] pt) (nh :: nt) =
          div (mul [] ((pk, pmag) :: pt)) (nh :: nt) := by
        simp [div, mul, mapAddExp, hne0]
      rw [hfold, hrecon]
/-- Theorem 33: `formatUnitMap` is injective on canonical exponent maps. -/
theorem formatUnitMap_injective {m1 m2 : UnitExpMap}
    (h1 : Canonical m1) (h2 : Canonical m2)
    (heq : formatUnitMap m1 = formatUnitMap m2) : m1 = m2 := by
  have hp1 := parse_format_roundtrip h1; have hp2 := parse_format_roundtrip h2
  rw [heq] at hp1; rw [hp1] at hp2; exact Option.some.inj hp2
/-- Theorem 34: Formatting is idempotent through parsing (`format ∘ parse ∘ format = format`). -/
theorem format_parse_format_idempotent {m : UnitExpMap} (hm : Canonical m) :
    (parseUnitTokens (formatUnitMap m)).map formatUnitMap = some (formatUnitMap m) := by
  rw [parse_format_roundtrip hm]; rfl

-- ============================================================================
-- Section 4: Zero Sign-Flip on Multi-Term Denominators & Parenthesized Parsing
-- ============================================================================
/-- Theorem 35: Zero sign flip — every denominator entry in a canonical map `m`
    retains its exact negative exponent after `formatUnitMap` and `parseUnitTokens`. -/
theorem zero_sign_flip_on_multi_denom {m : UnitExpMap} (hm : Canonical m)
    (u : BaseUnit) (hneg : lookup m u < 0) :
    ∃ m', parseUnitTokens (formatUnitMap m) = some m' ∧
      lookup m' u = lookup m u ∧ lookup m' u < 0 :=
  ⟨m, parse_format_roundtrip hm, rfl, hneg⟩
private theorem mem_allGt_lt {a : BaseUnit} {m : UnitExpMap} (h : AllGt a m) :
    ∀ p ∈ m, a.id < p.1.id := by
  induction m with
  | nil => intro p hp; cases hp
  | cons _ _ ih => intro p hp; cases hp with | head => exact h.1 | tail _ htl => exact ih h.2 p htl
private theorem lookup_eq_of_mem_sorted {m : UnitExpMap} (hs : Sorted m)
    {k : BaseUnit} {mag : Int} (hmem : (k, mag) ∈ m) : lookup m k = mag := by
  induction m with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨k', e'⟩
    cases hmem with
    | head => simp [lookup]
    | tail _ htl =>
      have hne := beq_false_of_ne k' k (fun h => by subst h; exact Nat.lt_irrefl _ (mem_allGt_lt hs.1 (k', mag) htl))
      simp [lookup, hne, ih hs.2 htl]
/-- Theorem 36: Parsing a slash-separated denominator chain `1 / d_1 / ... / d_k`
    assigns strictly negative exponents to every factor `d_i` (zero sign flip). -/
theorem slash_denom_chain_all_negative (ns : List (BaseUnit × Int))
    (hs : Sorted ns) (hpos : ∀ p ∈ ns, p.2 > 0) :
    ∃ m', parseUnitTokens (.one :: prefixEach .slash ns) = some m' ∧
      Canonical m' ∧ ∀ k mag, (k, mag) ∈ ns → lookup m' k = -mag ∧ lookup m' k < 0 := by
  refine ⟨div [] ns, ?_, canonical_div canonical_empty ns, ?_⟩
  · unfold parseUnitTokens
    have hln := length_prefixEach_ge .slash ns
    have hlen : ns.length + 2 ≤ 3 * (.one :: prefixEach .slash ns).length + 3 := by
      simp only [List.length_cons]; omega
    simp only [parseExpr]
    rw [parseFactor_one_slash _ (by omega) ns]; dsimp only
    have htail := parseExprTail_prefixEach_slash ns [] [] _ hpos (by simp) hlen
    simp only [List.append_nil] at htail
    rw [htail, parseExprTail_nil _ (by omega)]
  · intro k mag hmem
    have hmag : mag > 0 := hpos (k, mag) hmem
    rw [lookup_div canonical_empty hs k, lookup_eq_of_mem_sorted hs hmem]
    simp only [lookup]; omega
/-- Theorem 37: Parenthesized power `(u)^n` parses to `[(u, n)]` for all `n ≠ 0`. -/
theorem parse_parenthesized_atom_pow (u : BaseUnit) (n : Int) (hne : n ≠ 0) :
    parseUnitTokens [.lparen, .atom u, .rparen, .caret, .intLit n] = some [(u, n)] := by
  have hne0 : (n == 0) = false := by
    cases h : (n == 0) with | false => rfl | true => exact absurd (eq_of_beq h) hne
  simp [parseUnitTokens, parseExpr, parseFactor, parsePrimary, parseExprTail, pow, hne0]
/-- Theorem 38: Parenthesized multi-denominator equivalence `a / (b * c)` equals `a / b / c`. -/
theorem parse_parenthesized_mul_denom (a b c : BaseUnit) :
    parseUnitTokens [.atom a, .slash, .lparen, .atom b, .star, .atom c, .rparen] =
      parseUnitTokens [.atom a, .slash, .atom b, .slash, .atom c] := by
  have ha := canonical_singleton a 1 (by decide)
  have hb := canonical_singleton b 1 (by decide)
  have hc := canonical_singleton c 1 (by decide)
  have h1 : parseUnitTokens [.atom a, .slash, .lparen, .atom b, .star, .atom c, .rparen] =
      some (div [(a, 1)] (mul [(b, 1)] [(c, 1)])) := by
    simp [parseUnitTokens, parseExpr, parseFactor, parsePrimary, parseExprTail]
  have h2 : parseUnitTokens [.atom a, .slash, .atom b, .slash, .atom c] =
      some (div (div [(a, 1)] [(b, 1)]) [(c, 1)]) := by
    simp [parseUnitTokens, parseExpr, parseFactor, parsePrimary, parseExprTail]
  rw [h1, h2, div_div_eq_div_mul ha hb hc]
/-- Specific heat capacity unit map: `J / K / kg = {J ↦ 1, K ↦ -1, kg ↦ -1}`. -/
def specificHeatMap : UnitExpMap := [(unitJ, 1), (unitK, -1), (unitKg, -1)]
/-- Theorem 39 (S55 Specific Heat Witness): `J/K/kg` roundtrips and matches `J/(K*kg)`,
    while legacy `J/K*kg` flips `kg` from `-1` to `+1`. -/
theorem s55_specific_heat_no_sign_flip :
    Canonical specificHeatMap ∧
    formatUnitMap specificHeatMap = [.atom unitJ, .slash, .atom unitK, .slash, .atom unitKg] ∧
    parseUnitTokens (formatUnitMap specificHeatMap) = some specificHeatMap ∧
    parseUnitTokens [.atom unitJ, .slash, .lparen, .atom unitK, .star, .atom unitKg, .rparen] =
      some specificHeatMap ∧
    parseUnitTokens (formatLegacy specificHeatMap) =
      some [(unitJ, 1), (unitK, -1), (unitKg, 1)] := by
  refine ⟨?_, rfl, by decide, by decide, by decide⟩
  exact ⟨⟨⟨by decide, by decide, trivial⟩, ⟨⟨by decide, trivial⟩, ⟨trivial, trivial⟩⟩⟩,
         ⟨by decide, by decide, by decide, trivial⟩⟩
/-- Pure multi-denominator map: `1 / K / kg = {K ↦ -1, kg ↦ -1}`. -/
def pureMultiDenomMap : UnitExpMap := [(unitK, -1), (unitKg, -1)]
/-- Theorem 40 (S55 Pure Multi-Denominator Witness):
    `1/K/kg` roundtrips with zero sign flip, whereas legacy `1/K*kg` flips `kg` to `+1`. -/
theorem s55_pure_denom_no_sign_flip :
    Canonical pureMultiDenomMap ∧
    formatUnitMap pureMultiDenomMap = [.one, .slash, .atom unitK, .slash, .atom unitKg] ∧
    parseUnitTokens (formatUnitMap pureMultiDenomMap) = some pureMultiDenomMap ∧
    parseUnitTokens (formatLegacy pureMultiDenomMap) = some [(unitK, -1), (unitKg, 1)] := by
  refine ⟨?_, rfl, by decide, by decide⟩
  exact ⟨⟨⟨by decide, trivial⟩, ⟨trivial, trivial⟩⟩, ⟨by decide, by decide, trivial⟩⟩

end ZedVerify.Stage1S55UnitExpMapRoundtripSound
