/-!
# C48 Static #zset Type Soundness, Abelian Group Operations & Zero Runtime Sniffer Invariant

Formalizes Stage 1 static `#zset(K)` typing, compile-time operator dispatch, canonical
Z-set Abelian group & Z-module algebra (pointwise addition with zero-weight pruning),
and proves that static `#zset` typing completely eliminates runtime address/pointer
sniffing (`g_s1_bigint_active`) while preserving exact Z-set canonical form and
Perceus reference-counting (RC) balance.

Pure Lean 4 core + `Init` only; standalone zero-trust kernel proof.
-/

namespace ZedVerify.Stage1C48StaticZSetTypeSound

-- ============================================================================
-- Section 1: Static S1Type & Compile-Time Operator Dispatch
-- ============================================================================

/-- Stage 1 static types with `#zset(K)` distinct from `#int`, `#arr`, and `#map`. -/
inductive S1Type where
  | tInt | tBool | tStr
  | tArr  : S1Type → S1Type
  | tMap  : S1Type → S1Type → S1Type
  | tZSet : S1Type → S1Type
  deriving Repr, DecidableEq

/-- Explicit structural Boolean equality on `S1Type` (transparent to kernel reduction). -/
def S1Type.beq : S1Type → S1Type → Bool
  | .tInt, .tInt | .tBool, .tBool | .tStr, .tStr => true
  | .tArr a, .tArr b => a.beq b
  | .tMap k1 v1, .tMap k2 v2 => k1.beq k2 && v1.beq v2
  | .tZSet k1, .tZSet k2 => k1.beq k2
  | _, _ => false
/-- Theorem 1: `S1Type.beq` is reflexive. -/
theorem S1Type.beq_refl (t : S1Type) : t.beq t = true := by
  induction t with
  | tInt | tBool | tStr => rfl
  | tArr _ ih => exact ih
  | tMap _ _ ihk ihv => simp [S1Type.beq, ihk, ihv]
  | tZSet _ ih => exact ih
/-- Theorem 2: `S1Type.beq` reflects propositional equality. -/
theorem S1Type.beq_eq_true_iff (t1 t2 : S1Type) : t1.beq t2 = true ↔ t1 = t2 := by
  constructor
  · induction t1 generalizing t2 with
    | tInt | tBool | tStr => cases t2 <;> simp [S1Type.beq]
    | tArr _ iha => cases t2 with | tArr b => exact fun h => congrArg S1Type.tArr (iha b h) | _ => simp [S1Type.beq]
    | tMap _ _ ihk ihv =>
      cases t2 with
      | tMap k2 v2 => simp only [S1Type.beq, Bool.and_eq_true]; intro ⟨hk, hv⟩; rw [ihk k2 hk, ihv v2 hv]
      | _ => simp [S1Type.beq]
    | tZSet _ ihk => cases t2 with | tZSet k2 => exact fun h => congrArg S1Type.tZSet (ihk k2 h) | _ => simp [S1Type.beq]
  · intro h; subst h; exact S1Type.beq_refl t1
/-- Theorem 3: `#zset(K)` is disjoint from `#int`, `#arr`, and `#map`. -/
theorem zset_distinct_from_int_arr_map (k e mk mv : S1Type) :
    S1Type.tZSet k ≠ .tInt ∧ S1Type.tZSet k ≠ .tArr e ∧ S1Type.tZSet k ≠ .tMap mk mv := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h
inductive BinOp where | add | sub | mul | eq | lt deriving Repr, DecidableEq
inductive UnOp  where | neg | zsetCount deriving Repr, DecidableEq

/-- Compile-time resolved operator targets (zero runtime tag/address sniffing). -/
inductive OpDispatch where
  | intAdd | intSub | intMul | intEq | intLt | boolEq | strEq
  | zsetAdd | zsetSub | zsetScaleLeft | zsetScaleRight | zsetEq
  | intNeg | zsetNeg | zsetCount
  deriving Repr, DecidableEq

/-- Static binary operator dispatch table. -/
def dispatchBinOp (op : BinOp) (t1 t2 : S1Type) : Option (OpDispatch × S1Type) :=
  match op, t1, t2 with
  | .add, .tInt, .tInt => some (.intAdd, .tInt)
  | .add, .tZSet k1, .tZSet k2 => if k1.beq k2 then some (.zsetAdd, .tZSet k1) else none
  | .sub, .tInt, .tInt => some (.intSub, .tInt)
  | .sub, .tZSet k1, .tZSet k2 => if k1.beq k2 then some (.zsetSub, .tZSet k1) else none
  | .mul, .tInt, .tInt => some (.intMul, .tInt)
  | .mul, .tInt, .tZSet k => some (.zsetScaleLeft, .tZSet k)
  | .mul, .tZSet k, .tInt => some (.zsetScaleRight, .tZSet k)
  | .eq,  .tInt, .tInt => some (.intEq, .tBool)
  | .eq,  .tBool, .tBool => some (.boolEq, .tBool)
  | .eq,  .tStr, .tStr => some (.strEq, .tBool)
  | .eq,  .tZSet k1, .tZSet k2 => if k1.beq k2 then some (.zsetEq, .tBool) else none
  | .lt,  .tInt, .tInt => some (.intLt, .tBool)
  | _, _, _ => none

/-- Static unary / method operator dispatch table (`-x`, `x.zset_count`). -/
def dispatchUnOp (op : UnOp) (t : S1Type) : Option (OpDispatch × S1Type) :=
  match op, t with
  | .neg, .tInt => some (.intNeg, .tInt)
  | .neg, .tZSet k => some (.zsetNeg, .tZSet k)
  | .zsetCount, .tZSet _ => some (.zsetCount, .tInt)
  | _, _ => none
/-- Theorem 4: Ill-typed `zset + int` and `int + zset` are rejected at compile time. -/
theorem reject_zset_add_int (k : S1Type) :
    dispatchBinOp .add (.tZSet k) .tInt = none ∧ dispatchBinOp .add .tInt (.tZSet k) = none :=
  ⟨rfl, rfl⟩
/-- Theorem 5: Ordering `zset < zset` is rejected at compile time for all key types. -/
theorem reject_zset_lt_zset (k1 k2 : S1Type) :
    dispatchBinOp .lt (.tZSet k1) (.tZSet k2) = none := rfl
/-- Theorem 6: `.zset_count` rejects `#arr`, `#map`, `#int`, `#bool`, and `#str`. -/
theorem reject_non_zset_count (e mk mv : S1Type) :
    dispatchUnOp .zsetCount (.tArr e) = none ∧ dispatchUnOp .zsetCount (.tMap mk mv) = none ∧
    dispatchUnOp .zsetCount .tInt = none ∧ dispatchUnOp .zsetCount .tBool = none ∧
    dispatchUnOp .zsetCount .tStr = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
/-- Theorem 7: Any binary op on `#zset(k1)` and `#zset(k2)` with `k1 ≠ k2` is rejected. -/
theorem reject_zset_key_mismatch (op : BinOp) (k1 k2 : S1Type) (hne : k1 ≠ k2) :
    dispatchBinOp op (.tZSet k1) (.tZSet k2) = none := by
  have hbf : k1.beq k2 = false := by
    cases h : k1.beq k2 with | false => rfl | true => exact absurd ((S1Type.beq_eq_true_iff k1 k2).mp h) hne
  cases op <;> simp [dispatchBinOp, hbf]
/-- Theorem 8: Static dispatch inversion for Z-set binary operators. -/
theorem dispatchBinOp_zset_inversion {op : BinOp} {t1 t2 ret : S1Type} {d : OpDispatch}
    (h : dispatchBinOp op t1 t2 = some (d, ret)) :
    (d = .zsetAdd → ∃ k, t1 = .tZSet k ∧ t2 = .tZSet k ∧ ret = .tZSet k) ∧
    (d = .zsetSub → ∃ k, t1 = .tZSet k ∧ t2 = .tZSet k ∧ ret = .tZSet k) ∧
    (d = .zsetEq → ∃ k, t1 = .tZSet k ∧ t2 = .tZSet k ∧ ret = .tBool) ∧
    (d = .zsetScaleLeft → ∃ k, t1 = .tInt ∧ t2 = .tZSet k ∧ ret = .tZSet k) ∧
    (d = .zsetScaleRight → ∃ k, t1 = .tZSet k ∧ t2 = .tInt ∧ ret = .tZSet k) := by
  cases op <;> cases t1 <;> cases t2 <;> simp [dispatchBinOp] at h
  all_goals
    first
    | (rcases h with ⟨rfl, rfl⟩; simp)
    | (rcases h with ⟨heq, rfl, rfl⟩; have hk := (S1Type.beq_eq_true_iff _ _).mp heq; subst hk; simp)

-- ============================================================================
-- Section 2: Canonical Z-Set Representation & Zero-Weight Pruning
-- ============================================================================

abbrev ZKey := Nat
abbrev ZSet := List (ZKey × Int)
def AllGt (lo : ZKey) : ZSet → Prop
  | [] => True | (k, _) :: t => lo < k ∧ AllGt lo t
def StrictSorted : ZSet → Prop
  | [] => True | (k, _) :: t => AllGt k t ∧ StrictSorted t
def NonZeroWeights : ZSet → Prop
  | [] => True | (_, w) :: t => w ≠ 0 ∧ NonZeroWeights t

/-- Canonical Z-set representation: strictly sorted keys and all nonzero weights. -/
def IsCanon (zs : ZSet) : Prop := StrictSorted zs ∧ NonZeroWeights zs
def lookup : ZSet → ZKey → Int
  | [], _ => 0 | (k, w) :: t, q => if q == k then w else lookup t q
def zsetBeq : ZSet → ZSet → Bool
  | [], [] => true
  | (k1, w1) :: t1, (k2, w2) :: t2 => (k1 == k2) && (w1 == w2) && zsetBeq t1 t2
  | _, _ => false

/-- Pointwise Z-set addition with merge-sort ordering and zero-weight pruning. -/
def zsetAdd : ZSet → ZSet → ZSet
  | [], b => b
  | a, [] => a
  | (k1, w1) :: t1, (k2, w2) :: t2 =>
    if k1 < k2 then (k1, w1) :: zsetAdd t1 ((k2, w2) :: t2)
    else if k2 < k1 then (k2, w2) :: zsetAdd ((k1, w1) :: t1) t2
    else if w1 + w2 == 0 then zsetAdd t1 t2
    else (k1, w1 + w2) :: zsetAdd t1 t2
termination_by a b => a.length + b.length
def zsetNeg : ZSet → ZSet
  | [] => [] | (k, w) :: t => (k, -w) :: zsetNeg t
def zsetSub (a b : ZSet) : ZSet := zsetAdd a (zsetNeg b)
def zsetScale (c : Int) (zs : ZSet) : ZSet :=
  if c == 0 then [] else zs.map (fun p => (p.1, c * p.2))
def zsetCount : ZSet → Int
  | [] => 0 | (_, w) :: t => w + zsetCount t
private theorem allGt_mono {lo1 lo2 : ZKey} {zs : ZSet} (hle : lo1 ≤ lo2) (h : AllGt lo2 zs) :
    AllGt lo1 zs := by
  induction zs with
  | nil => trivial
  | cons p _ ih => rcases p with ⟨_, _⟩; exact ⟨Nat.lt_of_le_of_lt hle h.1, ih h.2⟩
/-- Theorem 9: Any key `q ≤ lo` is absent (`lookup = 0`) in a Z-set with `AllGt lo`. -/
theorem lookup_allGt_zero {lo q : ZKey} {zs : ZSet} (h : AllGt lo zs) (hle : q ≤ lo) :
    lookup zs q = 0 := by
  induction zs with
  | nil => rfl
  | cons p _ ih =>
    rcases p with ⟨k, _⟩
    have hbf : (q == k) = false := by simp [Nat.ne_of_lt (Nat.lt_of_le_of_lt hle h.1)]
    simp [lookup, hbf, ih h.2]
/-- Theorem 10: Canonical bijection — canonical Z-sets with equal weights are identical. -/
theorem canon_ext {a b : ZSet} (ha : IsCanon a) (hb : IsCanon b)
    (heq : ∀ k, lookup a k = lookup b k) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons p _ => rcases p with ⟨k, _⟩; have h0 := heq k; simp [lookup] at h0; exact absurd h0.symm hb.2.1
  | cons p1 t1 ih =>
    rcases p1 with ⟨k1, w1⟩
    cases b with
    | nil => have h0 := heq k1; simp [lookup] at h0; exact absurd h0 ha.2.1
    | cons p2 t2 =>
      rcases p2 with ⟨k2, w2⟩
      by_cases hlt1 : k1 < k2
      · have hgt : AllGt k1 ((k2, w2) :: t2) := ⟨hlt1, allGt_mono (Nat.le_of_lt hlt1) hb.1.1⟩
        have h0 := heq k1; rw [lookup_allGt_zero hgt (Nat.le_refl k1)] at h0
        simp [lookup] at h0; exact absurd h0 ha.2.1
      · by_cases hlt2 : k2 < k1
        · have hgt : AllGt k2 ((k1, w1) :: t1) := ⟨hlt2, allGt_mono (Nat.le_of_lt hlt2) ha.1.1⟩
          have h0 := heq k2; rw [lookup_allGt_zero hgt (Nat.le_refl k2)] at h0
          simp [lookup] at h0; exact absurd h0.symm hb.2.1
        · have hk : k1 = k2 := Nat.le_antisymm (Nat.not_lt.mp hlt2) (Nat.not_lt.mp hlt1)
          subst hk
          have hw : w1 = w2 := by simpa [lookup] using heq k1
          subst hw
          have ht : t1 = t2 := ih ⟨ha.1.2, ha.2.2⟩ ⟨hb.1.2, hb.2.2⟩ (fun q => by
            by_cases hq : q = k1
            · subst hq; rw [lookup_allGt_zero ha.1.1 (Nat.le_refl _), lookup_allGt_zero hb.1.1 (Nat.le_refl _)]
            · have hbf : (q == k1) = false := by simp [hq]
              simpa [lookup, hbf] using heq q)
          rw [ht]
private theorem allGt_zsetAdd {lo : ZKey} {a b : ZSet} (ha : AllGt lo a) (hb : AllGt lo b) :
    AllGt lo (zsetAdd a b) := by
  fun_induction zsetAdd a b with
  | case1 => exact hb
  | case2 => exact ha
  | case3 _ _ _ _ _ _ _ ih => exact ⟨ha.1, ih ha.2 hb⟩
  | case4 _ _ _ _ _ _ _ _ ih => exact ⟨hb.1, ih ha hb.2⟩
  | case5 _ _ _ _ _ _ _ _ _ ih => exact ih ha.2 hb.2
  | case6 _ _ _ _ _ _ _ _ _ ih => exact ⟨ha.1, ih ha.2 hb.2⟩
/-- Theorem 11: Pointwise `zsetAdd` preserves the canonical Z-set invariant. -/
theorem zsetAdd_isCanon {a b : ZSet} (ha : IsCanon a) (hb : IsCanon b) :
    IsCanon (zsetAdd a b) := by
  fun_induction zsetAdd a b with
  | case1 => exact hb
  | case2 => exact ha
  | case3 _ _ _ _ _ _ hlt ih =>
    have hr := ih ⟨ha.1.2, ha.2.2⟩ hb
    exact ⟨⟨allGt_zsetAdd ha.1.1 ⟨hlt, allGt_mono (Nat.le_of_lt hlt) hb.1.1⟩, hr.1⟩, ⟨ha.2.1, hr.2⟩⟩
  | case4 _ _ _ _ _ _ _ hlt ih =>
    have hr := ih ha ⟨hb.1.2, hb.2.2⟩
    exact ⟨⟨allGt_zsetAdd ⟨hlt, allGt_mono (Nat.le_of_lt hlt) ha.1.1⟩ hb.1.1, hr.1⟩, ⟨hb.2.1, hr.2⟩⟩
  | case5 _ _ _ _ _ _ _ _ _ ih => exact ih ⟨ha.1.2, ha.2.2⟩ ⟨hb.1.2, hb.2.2⟩
  | case6 k1 w1 _ k2 w2 _ h1 h2 hnz ih =>
    have hk : k1 = k2 := Nat.le_antisymm (Nat.not_lt.mp h2) (Nat.not_lt.mp h1)
    subst hk; have hr := ih ⟨ha.1.2, ha.2.2⟩ ⟨hb.1.2, hb.2.2⟩
    exact ⟨⟨allGt_zsetAdd ha.1.1 hb.1.1, hr.1⟩, ⟨fun h0 => hnz (by simp [h0]), hr.2⟩⟩
/-- Theorem 12: Pointwise weight homomorphism for `zsetAdd`. -/
theorem zsetAdd_lookup {a b : ZSet} (ha : IsCanon a) (hb : IsCanon b) (q : ZKey) :
    lookup (zsetAdd a b) q = lookup a q + lookup b q := by
  fun_induction zsetAdd a b with
  | case1 | case2 => simp [lookup]
  | case3 k1 _ _ k2 w2 t2 hlt ih =>
    by_cases hq : q = k1
    · subst hq
      have hgt : AllGt q ((k2, w2) :: t2) := ⟨hlt, allGt_mono (Nat.le_of_lt hlt) hb.1.1⟩
      rw [lookup_allGt_zero hgt (Nat.le_refl q)]; simp [lookup]
    · have hbf : (q == k1) = false := by simp [hq]
      simp [lookup, hbf, ih ⟨ha.1.2, ha.2.2⟩ hb]
  | case4 k1 w1 t1 k2 _ _ _ hlt ih =>
    by_cases hq : q = k2
    · subst hq
      have hgt : AllGt q ((k1, w1) :: t1) := ⟨hlt, allGt_mono (Nat.le_of_lt hlt) ha.1.1⟩
      rw [lookup_allGt_zero hgt (Nat.le_refl q)]; simp [lookup]
    · have hbf : (q == k2) = false := by simp [hq]
      simp [lookup, hbf, ih ha ⟨hb.1.2, hb.2.2⟩]
  | case5 k1 w1 _ k2 w2 _ h1 h2 hzero ih =>
    have hk : k1 = k2 := Nat.le_antisymm (Nat.not_lt.mp h2) (Nat.not_lt.mp h1)
    subst hk; have hsum : w1 + w2 = 0 := by simpa using hzero
    by_cases hq : q = k1
    · subst hq
      rw [ih ⟨ha.1.2, ha.2.2⟩ ⟨hb.1.2, hb.2.2⟩,
          lookup_allGt_zero ha.1.1 (Nat.le_refl _), lookup_allGt_zero hb.1.1 (Nat.le_refl _)]
      simp [lookup, hsum]
    · have hbf : (q == k1) = false := by simp [hq]
      simp [lookup, hbf, ih ⟨ha.1.2, ha.2.2⟩ ⟨hb.1.2, hb.2.2⟩]
  | case6 k1 _ _ k2 _ _ h1 h2 _ ih =>
    have hk : k1 = k2 := Nat.le_antisymm (Nat.not_lt.mp h2) (Nat.not_lt.mp h1)
    subst hk
    by_cases hq : q = k1
    · subst hq; simp [lookup]
    · have hbf : (q == k1) = false := by simp [hq]
      simp [lookup, hbf, ih ⟨ha.1.2, ha.2.2⟩ ⟨hb.1.2, hb.2.2⟩]
private theorem allGt_zsetNeg {lo : ZKey} {a : ZSet} (h : AllGt lo a) : AllGt lo (zsetNeg a) := by
  induction a with | nil => trivial | cons p _ ih => rcases p with ⟨_, _⟩; exact ⟨h.1, ih h.2⟩
/-- Theorem 13: `zsetNeg` preserves canonical form and negates every pointwise weight. -/
theorem zsetNeg_isCanon_and_lookup {a : ZSet} (ha : IsCanon a) :
    IsCanon (zsetNeg a) ∧ ∀ q, lookup (zsetNeg a) q = -lookup a q := by
  induction a with
  | nil => exact ⟨⟨trivial, trivial⟩, fun _ => rfl⟩
  | cons p _ ih =>
    rcases p with ⟨k, w⟩
    have ⟨hc, hl⟩ := ih ⟨ha.1.2, ha.2.2⟩
    have hnw : -w ≠ 0 := by have hw := ha.2.1; omega
    refine ⟨⟨⟨allGt_zsetNeg ha.1.1, hc.1⟩, ⟨hnw, hc.2⟩⟩, fun q => ?_⟩
    by_cases hq : q = k
    · subst hq; simp [zsetNeg, lookup]
    · have hbf : (q == k) = false := by simp [hq]
      simp [zsetNeg, lookup, hbf, hl q]
private theorem allGt_map_scale {lo : ZKey} {c : Int} {a : ZSet} (h : AllGt lo a) :
    AllGt lo (a.map (fun p => (p.1, c * p.2))) := by
  induction a with | nil => trivial | cons p _ ih => rcases p with ⟨_, _⟩; exact ⟨h.1, ih h.2⟩
/-- Theorem 14: `zsetScale` preserves canonical form and multiplies every weight by `c`. -/
theorem zsetScale_isCanon_and_lookup {c : Int} {a : ZSet} (ha : IsCanon a) :
    IsCanon (zsetScale c a) ∧ ∀ q, lookup (zsetScale c a) q = c * lookup a q := by
  by_cases hc0 : c = 0
  · subst hc0; exact ⟨⟨trivial, trivial⟩, fun _ => by simp [zsetScale, lookup]⟩
  · have hcf : (c == 0) = false := by simp [hc0]
    simp only [zsetScale, hcf, Bool.false_eq_true, ↓reduceIte]
    induction a with
    | nil => exact ⟨⟨trivial, trivial⟩, fun _ => by simp [lookup]⟩
    | cons p _ ih =>
      rcases p with ⟨k, _⟩
      have ⟨hc, hl⟩ := ih ⟨ha.1.2, ha.2.2⟩
      refine ⟨⟨⟨allGt_map_scale ha.1.1, hc.1⟩, ⟨Int.mul_ne_zero hc0 ha.2.1, hc.2⟩⟩, fun q => ?_⟩
      by_cases hq : q = k
      · subst hq; simp [lookup]
      · have hbf : (q == k) = false := by simp [hq]
        simp [lookup, hbf, hl q]

-- ============================================================================
-- Section 3: Abelian Group, Z-Module, Count Homomorphism & Equality Laws
-- ============================================================================
/-- Theorem 15: Commutativity of Z-set addition (`a + b = b + a`). -/
theorem zsetAdd_comm {a b : ZSet} (ha : IsCanon a) (hb : IsCanon b) :
    zsetAdd a b = zsetAdd b a := by
  apply canon_ext (zsetAdd_isCanon ha hb) (zsetAdd_isCanon hb ha)
  intro q; rw [zsetAdd_lookup ha hb q, zsetAdd_lookup hb ha q]; omega
/-- Theorem 16: Associativity of Z-set addition (`(a + b) + c = a + (b + c)`). -/
theorem zsetAdd_assoc {a b c : ZSet} (ha : IsCanon a) (hb : IsCanon b) (hc : IsCanon c) :
    zsetAdd (zsetAdd a b) c = zsetAdd a (zsetAdd b c) := by
  have hab := zsetAdd_isCanon ha hb; have hbc := zsetAdd_isCanon hb hc
  apply canon_ext (zsetAdd_isCanon hab hc) (zsetAdd_isCanon ha hbc)
  intro q; rw [zsetAdd_lookup hab hc q, zsetAdd_lookup ha hb q, zsetAdd_lookup ha hbc q, zsetAdd_lookup hb hc q]; omega
/-- Theorem 17: Empty Z-set `[]` is the two-sided additive identity. -/
theorem zsetAdd_zero_ident (a : ZSet) : zsetAdd [] a = a ∧ zsetAdd a [] = a := by
  exact ⟨by simp [zsetAdd], by cases a <;> simp [zsetAdd]⟩
/-- Theorem 18: Zero-weight pruning guarantees exact additive inverses (`a + (-a) = []`). -/
theorem zsetAdd_neg_cancel {a : ZSet} (ha : IsCanon a) :
    zsetAdd a (zsetNeg a) = [] ∧ zsetAdd (zsetNeg a) a = [] := by
  have ⟨hnc, hnl⟩ := zsetNeg_isCanon_and_lookup ha
  have hempty : IsCanon [] := ⟨trivial, trivial⟩
  constructor
  · apply canon_ext (zsetAdd_isCanon ha hnc) hempty
    intro q; rw [zsetAdd_lookup ha hnc q, hnl q]; simp [lookup]; omega
  · apply canon_ext (zsetAdd_isCanon hnc ha) hempty
    intro q; rw [zsetAdd_lookup hnc ha q, hnl q]; simp [lookup]; omega
/-- Theorem 19: Self-subtraction `a - a` prunes to `[]`, and negation is involutive. -/
theorem zsetSub_self_and_neg_involutive {a : ZSet} (ha : IsCanon a) :
    zsetSub a a = [] ∧ zsetNeg (zsetNeg a) = a := by
  refine ⟨(zsetAdd_neg_cancel ha).1, ?_⟩
  have ⟨hnc, hnl⟩ := zsetNeg_isCanon_and_lookup ha
  have ⟨hnnc, hnnl⟩ := zsetNeg_isCanon_and_lookup hnc
  apply canon_ext hnnc ha; intro q; rw [hnnl q, hnl q]; omega
/-- Theorem 20: Z-module laws for scalar multiplication (`1*a = a`, `0*a = []`, assoc, distrib). -/
theorem zsetScale_module_laws {a b : ZSet} (c c1 c2 : Int) (ha : IsCanon a) (hb : IsCanon b) :
    zsetScale 1 a = a ∧ zsetScale 0 a = [] ∧
    zsetScale (c1 * c2) a = zsetScale c1 (zsetScale c2 a) ∧
    zsetScale c (zsetAdd a b) = zsetAdd (zsetScale c a) (zsetScale c b) := by
  have ⟨h1c, h1l⟩ := zsetScale_isCanon_and_lookup (c := 1) ha
  have ⟨hc2c, hc2l⟩ := zsetScale_isCanon_and_lookup (c := c2) ha
  have ⟨hc12c, hc12l⟩ := zsetScale_isCanon_and_lookup (c := c1 * c2) ha
  have ⟨hc1c2c, hc1c2l⟩ := zsetScale_isCanon_and_lookup (c := c1) hc2c
  have hab := zsetAdd_isCanon ha hb
  have ⟨hcab, hlab⟩ := zsetScale_isCanon_and_lookup (c := c) hab
  have ⟨hca, hla⟩ := zsetScale_isCanon_and_lookup (c := c) ha
  have ⟨hcb, hlb⟩ := zsetScale_isCanon_and_lookup (c := c) hb
  refine ⟨?_, rfl, ?_, ?_⟩
  · apply canon_ext h1c ha; intro q; rw [h1l q, Int.one_mul]
  · apply canon_ext hc12c hc1c2c; intro q; rw [hc12l q, hc1c2l q, hc2l q, Int.mul_assoc]
  · apply canon_ext hcab (zsetAdd_isCanon hca hcb)
    intro q; rw [hlab q, zsetAdd_lookup ha hb q, zsetAdd_lookup hca hcb q, hla q, hlb q, Int.mul_add]
private theorem zsetCount_zsetAdd (a b : ZSet) : zsetCount (zsetAdd a b) = zsetCount a + zsetCount b := by
  fun_induction zsetAdd a b with
  | case1 | case2 => simp [zsetCount]
  | case3 _ _ _ _ _ _ _ ih | case4 _ _ _ _ _ _ _ _ ih | case6 _ _ _ _ _ _ _ _ _ ih => simp [zsetCount, ih]; omega
  | case5 _ w1 _ _ w2 _ _ _ hzero ih => have : w1 + w2 = 0 := by simpa using hzero
                                        simp [zsetCount, ih]; omega
private theorem zsetCount_zsetNeg (a : ZSet) : zsetCount (zsetNeg a) = -zsetCount a := by
  induction a with | nil => rfl | cons p _ ih => rcases p with ⟨_, _⟩; simp [zsetNeg, zsetCount, ih]; omega
private theorem zsetCount_map_scale (c : Int) (a : ZSet) :
    zsetCount (a.map (fun p => (p.1, c * p.2))) = c * zsetCount a := by
  induction a with | nil => simp [zsetCount] | cons p _ ih => rcases p with ⟨_, _⟩; simp [zsetCount, ih, Int.mul_add]
/-- Theorem 21: `.zset_count` is a Z-module homomorphism (`count(a+b) = count(a)+count(b)`, etc.). -/
theorem zsetCount_homomorphism (c : Int) (a b : ZSet) :
    zsetCount (zsetAdd a b) = zsetCount a + zsetCount b ∧
    zsetCount (zsetNeg a) = -zsetCount a ∧
    zsetCount (zsetScale c a) = c * zsetCount a := by
  refine ⟨zsetCount_zsetAdd a b, zsetCount_zsetNeg a, ?_⟩
  by_cases hc0 : c = 0
  · subst hc0; simp [zsetScale, zsetCount]
  · have hcf : (c == 0) = false := by simp [hc0]
    simp [zsetScale, hcf, zsetCount_map_scale]
private theorem zsetBeq_eq_true_iff (a b : ZSet) : zsetBeq a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [zsetBeq]
  | cons p1 _ ih =>
    rcases p1 with ⟨k1, w1⟩
    cases b with
    | nil => simp [zsetBeq]
    | cons p2 _ =>
      rcases p2 with ⟨k2, w2⟩
      simp only [zsetBeq, Bool.and_eq_true, beq_iff_eq, ih]
      exact ⟨fun ⟨⟨hk, hw⟩, ht⟩ => by subst hk; subst hw; subst ht; rfl,
             fun h => by injection h with hp ht; injection hp with hk hw; exact ⟨⟨hk, hw⟩, ht⟩⟩
/-- Theorem 22: Canonical structural `==` (`zsetBeq`) is equivalent to pointwise weight equality. -/
theorem zsetEq_iff_ext {a b : ZSet} (ha : IsCanon a) (hb : IsCanon b) :
    zsetBeq a b = true ↔ ∀ q, lookup a q = lookup b q := by
  rw [zsetBeq_eq_true_iff]
  exact ⟨fun h q => by rw [h], fun h => canon_ext ha hb h⟩

-- ============================================================================
-- Section 4: Static Typed Elaboration, Perceus RC & Zero Sniffer Invariant
-- ============================================================================
inductive Expr where
  | litInt : Int → Expr | litBool : Bool → Expr | litStr : String → Expr
  | litZSet : S1Type → ZSet → Expr | bin : BinOp → Expr → Expr → Expr | un : UnOp → Expr → Expr
inductive TypedExpr where
  | tInt : Int → TypedExpr | tBool : Bool → TypedExpr | tStr : String → TypedExpr
  | tZSet : S1Type → ZSet → TypedExpr | tBin : OpDispatch → TypedExpr → TypedExpr → TypedExpr
  | tUn : OpDispatch → TypedExpr → TypedExpr

/-- Runtime store modeling heap-allocated `#zset` handles, Perceus RC balance, and
    the legacy `g_s1_bigint_active` sniffer flag + probe counter. -/
structure RuntimeState where
  bigintActive  : Bool
  snifferProbes : Nat
  liveRC        : Int
  nextAddr      : Nat
  heap          : List (Nat × ZSet)
def heapLookup : List (Nat × ZSet) → Nat → Option ZSet
  | [], _ => none | (a, zs) :: t, q => if q == a then some zs else heapLookup t q
def allocZSet (st : RuntimeState) (zs : ZSet) : Nat × RuntimeState :=
  (st.nextAddr, { st with liveRC := st.liveRC + 1, nextAddr := st.nextAddr + 1, heap := (st.nextAddr, zs) :: st.heap })
def decRC (st : RuntimeState) : RuntimeState := { st with liveRC := st.liveRC - 1 }
inductive Val where
  | vInt : Int → Val | vBool : Bool → Val | vStr : String → Val | vZSet : Nat → ZSet → Val
def ValHasType (st : RuntimeState) : Val → S1Type → Prop
  | .vInt _, .tInt | .vBool _, .tBool | .vStr _, .tStr => True
  | .vZSet addr zs, .tZSet _ => IsCanon zs ∧ heapLookup st.heap addr = some zs
  | _, _ => False
def rcDelta : S1Type → Int | .tZSet _ => 1 | _ => 0
def allGtBool (lo : ZKey) : ZSet → Bool
  | [] => true | (k, _) :: t => decide (lo < k) && allGtBool lo t
def isCanonBool : ZSet → Bool
  | [] => true | (k, w) :: t => decide (w ≠ 0) && allGtBool k t && isCanonBool t
private theorem allGtBool_sound {lo : ZKey} {zs : ZSet} (h : allGtBool lo zs = true) : AllGt lo zs := by
  induction zs with
  | nil => trivial
  | cons p _ ih => rcases p with ⟨_, _⟩; simp only [allGtBool, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1, ih h.2⟩
private theorem isCanonBool_sound {zs : ZSet} (h : isCanonBool zs = true) : IsCanon zs := by
  induction zs with
  | nil => exact ⟨trivial, trivial⟩
  | cons p _ ih =>
    rcases p with ⟨_, _⟩; simp only [isCanonBool, Bool.and_eq_true, decide_eq_true_eq] at h
    have ⟨hss, hnz⟩ := ih h.2; exact ⟨⟨allGtBool_sound h.1.2, hss⟩, ⟨h.1.1, hnz⟩⟩

/-- Static Stage 1 elaborator: typechecks `Expr` and resolves all operators at compile time. -/
def elabExpr : Expr → Option (TypedExpr × S1Type)
  | .litInt n => some (.tInt n, .tInt)
  | .litBool b => some (.tBool b, .tBool)
  | .litStr s => some (.tStr s, .tStr)
  | .litZSet k zs => if isCanonBool zs then some (.tZSet k zs, .tZSet k) else none
  | .bin op e1 e2 =>
    match elabExpr e1, elabExpr e2 with
    | some (te1, t1), some (te2, t2) =>
      match dispatchBinOp op t1 t2 with | some (d, ret) => some (.tBin d te1 te2, ret) | none => none
    | _, _ => none
  | .un op e =>
    match elabExpr e with
    | some (te, t) =>
      match dispatchUnOp op t with | some (d, ret) => some (.tUn d te, ret) | none => none
    | none => none
inductive WellTyped : TypedExpr → S1Type → Prop where
  | wtInt  (n : Int) : WellTyped (.tInt n) .tInt
  | wtBool (b : Bool) : WellTyped (.tBool b) .tBool
  | wtStr  (s : String) : WellTyped (.tStr s) .tStr
  | wtZSet (k : S1Type) (zs : ZSet) (hc : IsCanon zs) : WellTyped (.tZSet k zs) (.tZSet k)
  | wtBin  {op : BinOp} {d : OpDispatch} {te1 te2 : TypedExpr} {t1 t2 ret : S1Type}
      (h1 : WellTyped te1 t1) (h2 : WellTyped te2 t2)
      (hd : dispatchBinOp op t1 t2 = some (d, ret)) : WellTyped (.tBin d te1 te2) ret
  | wtUn   {op : UnOp} {d : OpDispatch} {te : TypedExpr} {t ret : S1Type}
      (h : WellTyped te t) (hd : dispatchUnOp op t = some (d, ret)) : WellTyped (.tUn d te) ret
/-- Theorem 23: Elaborator soundness — every elaborated expression satisfies `WellTyped`. -/
theorem elabExpr_sound {e : Expr} {te : TypedExpr} {t : S1Type} (h : elabExpr e = some (te, t)) :
    WellTyped te t := by
  induction e generalizing te t with
  | litInt n => simp [elabExpr] at h; rcases h with ⟨rfl, rfl⟩; exact .wtInt n
  | litBool b => simp [elabExpr] at h; rcases h with ⟨rfl, rfl⟩; exact .wtBool b
  | litStr s => simp [elabExpr] at h; rcases h with ⟨rfl, rfl⟩; exact .wtStr s
  | litZSet k zs => simp [elabExpr] at h; rcases h with ⟨hc, rfl, rfl⟩; exact .wtZSet k zs (isCanonBool_sound hc)
  | bin op e1 e2 ih1 ih2 =>
    simp only [elabExpr] at h
    cases h1 : elabExpr e1 with
    | none => simp [h1] at h
    | some p1 =>
      rcases p1 with ⟨te1, t1⟩
      cases h2 : elabExpr e2 with
      | none => simp [h1, h2] at h
      | some p2 =>
        rcases p2 with ⟨te2, t2⟩; simp only [h1, h2] at h
        cases hd : dispatchBinOp op t1 t2 with
        | none => simp [hd] at h
        | some dr => rcases dr with ⟨d, ret⟩; simp [hd] at h; rcases h with ⟨rfl, rfl⟩; exact .wtBin (ih1 h1) (ih2 h2) hd
  | un op e ih =>
    simp only [elabExpr] at h
    cases h1 : elabExpr e with
    | none => simp [h1] at h
    | some p1 =>
      rcases p1 with ⟨te1, t1⟩; simp only [h1] at h
      cases hd : dispatchUnOp op t1 with
      | none => simp [hd] at h
      | some dr => rcases dr with ⟨d, ret⟩; simp [hd] at h; rcases h with ⟨rfl, rfl⟩; exact .wtUn (ih h1) hd
def execScalarBin : OpDispatch → Val → Val → Option Val
  | .intAdd, .vInt a, .vInt b => some (.vInt (a + b))
  | .intSub, .vInt a, .vInt b => some (.vInt (a - b))
  | .intMul, .vInt a, .vInt b => some (.vInt (a * b))
  | .intEq,  .vInt a, .vInt b => some (.vBool (a == b))
  | .intLt,  .vInt a, .vInt b => some (.vBool (decide (a < b)))
  | .boolEq, .vBool a, .vBool b => some (.vBool (a == b))
  | .strEq,  .vStr a, .vStr b => some (.vBool (a == b))
  | _, _, _ => none

/-- Static evaluator using compile-time `OpDispatch` with exact Perceus RC accounting
    and ZERO access to `bigintActive` or `snifferProbes`. -/
def evalTyped (st : RuntimeState) : TypedExpr → Option (Val × RuntimeState)
  | .tInt n => some (.vInt n, st)
  | .tBool b => some (.vBool b, st)
  | .tStr s => some (.vStr s, st)
  | .tZSet _ zs => let (addr, st') := allocZSet st zs; some (.vZSet addr zs, st')
  | .tBin d te1 te2 =>
    match evalTyped st te1 with
    | none => none
    | some (v1, st1) =>
      match evalTyped st1 te2 with
      | none => none
      | some (v2, st2) =>
        match d, v1, v2 with
        | .zsetAdd, .vZSet _ z1, .vZSet _ z2 =>
          let (addr, st3) := allocZSet (decRC (decRC st2)) (zsetAdd z1 z2); some (.vZSet addr (zsetAdd z1 z2), st3)
        | .zsetSub, .vZSet _ z1, .vZSet _ z2 =>
          let (addr, st3) := allocZSet (decRC (decRC st2)) (zsetSub z1 z2); some (.vZSet addr (zsetSub z1 z2), st3)
        | .zsetScaleLeft, .vInt c, .vZSet _ z =>
          let (addr, st3) := allocZSet (decRC st2) (zsetScale c z); some (.vZSet addr (zsetScale c z), st3)
        | .zsetScaleRight, .vZSet _ z, .vInt c =>
          let (addr, st3) := allocZSet (decRC st2) (zsetScale c z); some (.vZSet addr (zsetScale c z), st3)
        | .zsetEq, .vZSet _ z1, .vZSet _ z2 => some (.vBool (zsetBeq z1 z2), decRC (decRC st2))
        | _, _, _ => match execScalarBin d v1 v2 with | some v => some (v, st2) | none => none
  | .tUn d te =>
    match evalTyped st te with
    | none => none
    | some (v, st1) =>
      match d, v with
      | .intNeg, .vInt n => some (.vInt (-n), st1)
      | .zsetNeg, .vZSet _ z =>
        let (addr, st2) := allocZSet (decRC st1) (zsetNeg z); some (.vZSet addr (zsetNeg z), st2)
      | .zsetCount, .vZSet _ z => some (.vInt (zsetCount z), decRC st1)
      | _, _ => none
/-- Theorem 24: Static evaluation NEVER performs runtime sniffer probes and NEVER mutates `g_s1_bigint_active`. -/
theorem evalTyped_zero_sniffer_probes {st st' : RuntimeState} {te : TypedExpr} {v : Val}
    (h : evalTyped st te = some (v, st')) :
    st'.snifferProbes = st.snifferProbes ∧ st'.bigintActive = st.bigintActive := by
  induction te generalizing st st' v with
  | tInt _ | tBool _ | tStr _ => simp [evalTyped] at h; rcases h with ⟨_, rfl⟩; exact ⟨rfl, rfl⟩
  | tZSet _ _ => simp [evalTyped, allocZSet] at h; rcases h with ⟨_, rfl⟩; exact ⟨rfl, rfl⟩
  | tBin d te1 te2 ih1 ih2 =>
    simp only [evalTyped] at h
    cases h1 : evalTyped st te1 with
    | none => simp [h1] at h
    | some p1 =>
      rcases p1 with ⟨v1, st1⟩
      cases h2 : evalTyped st1 te2 with
      | none => simp [h1, h2] at h
      | some p2 =>
        rcases p2 with ⟨v2, st2⟩; simp only [h1, h2] at h
        have ⟨hp1, hb1⟩ := ih1 h1; have ⟨hp2, hb2⟩ := ih2 h2
        cases d <;> cases v1 <;> cases v2 <;> simp [allocZSet, decRC, execScalarBin] at h <;>
          rcases h with ⟨_, rfl⟩ <;> exact ⟨hp2.trans hp1, hb2.trans hb1⟩
  | tUn d te ih =>
    simp only [evalTyped] at h
    cases h1 : evalTyped st te with
    | none => simp [h1] at h
    | some p1 =>
      rcases p1 with ⟨v1, st1⟩; simp only [h1] at h; have ⟨hp1, hb1⟩ := ih h1
      cases d <;> cases v1 <;> simp [allocZSet, decRC] at h <;> rcases h with ⟨_, rfl⟩ <;> exact ⟨hp1, hb1⟩
/-- Theorem 25: Non-interference of `g_s1_bigint_active` — flipping `bigintActive` leaves
    evaluated value, heap, nextAddr, liveRC, and snifferProbes bit-for-bit identical. -/
theorem evalTyped_sniffer_noninterference {st st' : RuntimeState} {te : TypedExpr} {v : Val}
    (b2 : Bool) (h : evalTyped st te = some (v, st')) :
    evalTyped { st with bigintActive := b2 } te = some (v, { st' with bigintActive := b2 }) := by
  induction te generalizing st st' v with
  | tInt _ | tBool _ | tStr _ => simp [evalTyped] at h ⊢; rcases h with ⟨rfl, rfl⟩; simp
  | tZSet _ _ => simp [evalTyped, allocZSet] at h ⊢; rcases h with ⟨rfl, rfl⟩; simp
  | tBin d te1 te2 ih1 ih2 =>
    simp only [evalTyped] at h ⊢
    cases h1 : evalTyped st te1 with
    | none => simp [h1] at h
    | some p1 =>
      rcases p1 with ⟨v1, st1⟩
      cases h2 : evalTyped st1 te2 with
      | none => simp [h1, h2] at h
      | some p2 =>
        rcases p2 with ⟨v2, st2⟩; simp only [h1, h2] at h
        rw [ih1 h1]; simp only []; rw [ih2 h2]; simp only []
        cases d <;> cases v1 <;> cases v2 <;> simp [allocZSet, decRC, execScalarBin] at h ⊢ <;>
          rcases h with ⟨rfl, rfl⟩ <;> simp
  | tUn d te ih =>
    simp only [evalTyped] at h ⊢
    cases h1 : evalTyped st te with
    | none => simp [h1] at h
    | some p1 =>
      rcases p1 with ⟨v1, st1⟩; simp only [h1] at h; rw [ih h1]; simp only []
      cases d <;> cases v1 <;> simp [allocZSet, decRC] at h ⊢ <;> rcases h with ⟨rfl, rfl⟩ <;> simp
/-- Theorem 26 (Master Soundness): Every statically elaborated expression evaluates without
    getting stuck, preserves value type & canonical Z-set heap form, maintains exact
    Perceus RC balance (`liveRC + rcDelta t`), and executes zero sniffer probes. -/
theorem evalTyped_sound_canon_and_rc {te : TypedExpr} {t : S1Type} (hwt : WellTyped te t) :
    ∀ st, ∃ v st',
      evalTyped st te = some (v, st') ∧ ValHasType st' v t ∧
      st'.liveRC = st.liveRC + rcDelta t ∧ st'.snifferProbes = st.snifferProbes := by
  induction hwt with
  | wtInt n => intro st; exact ⟨.vInt n, st, rfl, trivial, by simp [rcDelta], rfl⟩
  | wtBool b => intro st; exact ⟨.vBool b, st, rfl, trivial, by simp [rcDelta], rfl⟩
  | wtStr s => intro st; exact ⟨.vStr s, st, rfl, trivial, by simp [rcDelta], rfl⟩
  | wtZSet _ zs hc =>
    intro st; exact ⟨.vZSet st.nextAddr zs, (allocZSet st zs).2, rfl,
      ⟨hc, by simp [allocZSet, heapLookup]⟩, by simp [allocZSet, rcDelta], rfl⟩
  | @wtBin op d te1 te2 t1 t2 ret _ _ hd ih1 ih2 =>
    intro st
    obtain ⟨v1, st1, he1, ht1, hrc1, hp1⟩ := ih1 st
    obtain ⟨v2, st2, he2, ht2, hrc2, hp2⟩ := ih2 st1
    cases op <;> cases t1 <;> cases t2 <;> simp [dispatchBinOp] at hd
    · rcases hd with ⟨rfl, rfl⟩; cases v1 <;> try exact False.elim ht1
      cases v2 <;> try exact False.elim ht2
      rename_i a b; exact ⟨.vInt (a + b), st2, by simp [evalTyped, he1, he2, execScalarBin], trivial,
        by simp [rcDelta] at hrc1 hrc2 ⊢; omega, hp2.trans hp1⟩
    · rcases hd with ⟨_, rfl, rfl⟩; cases v1 <;> try exact False.elim ht1
      cases v2 <;> try exact False.elim ht2
      rename_i _ z1 _ z2
      exact ⟨.vZSet (allocZSet (decRC (decRC st2)) (zsetAdd z1 z2)).1 (zsetAdd z1 z2),
        (allocZSet (decRC (decRC st2)) (zsetAdd z1 z2)).2, by simp [evalTyped, he1, he2],
        ⟨zsetAdd_isCanon ht1.1 ht2.1, by simp [allocZSet, heapLookup]⟩,
        by simp [allocZSet, decRC, rcDelta] at hrc1 hrc2 ⊢; omega, by simp [allocZSet, decRC, hp2, hp1]⟩
    · rcases hd with ⟨rfl, rfl⟩; cases v1 <;> try exact False.elim ht1
      cases v2 <;> try exact False.elim ht2
      rename_i a b; exact ⟨.vInt (a - b), st2, by simp [evalTyped, he1, he2, execScalarBin], trivial,
        by simp [rcDelta] at hrc1 hrc2 ⊢; omega, hp2.trans hp1⟩
    · rcases hd with ⟨_, rfl, rfl⟩; cases v1 <;> try exact False.elim ht1
      cases v2 <;> try exact False.elim ht2
      rename_i _ z1 _ z2
      exact ⟨.vZSet (allocZSet (decRC (decRC st2)) (zsetSub z1 z2)).1 (zsetSub z1 z2),
        (allocZSet (decRC (decRC st2)) (zsetSub z1 z2)).2, by simp [evalTyped, he1, he2],
        ⟨zsetAdd_isCanon ht1.1 (zsetNeg_isCanon_and_lookup ht2.1).1, by simp [allocZSet, heapLookup]⟩,
        by simp [allocZSet, decRC, rcDelta] at hrc1 hrc2 ⊢; omega, by simp [allocZSet, decRC, hp2, hp1]⟩
    · rcases hd with ⟨rfl, rfl⟩; cases v1 <;> try exact False.elim ht1
      cases v2 <;> try exact False.elim ht2
      rename_i a b; exact ⟨.vInt (a * b), st2, by simp [evalTyped, he1, he2, execScalarBin], trivial,
        by simp [rcDelta] at hrc1 hrc2 ⊢; omega, hp2.trans hp1⟩
    · rcases hd with ⟨rfl, rfl⟩; cases v1 <;> try exact False.elim ht1
      cases v2 <;> try exact False.elim ht2
      rename_i c _ z2
      exact ⟨.vZSet (allocZSet (decRC st2) (zsetScale c z2)).1 (zsetScale c z2),
        (allocZSet (decRC st2) (zsetScale c z2)).2, by simp [evalTyped, he1, he2],
        ⟨(zsetScale_isCanon_and_lookup (c := c) ht2.1).1, by simp [allocZSet, heapLookup]⟩,
        by simp [allocZSet, decRC, rcDelta] at hrc1 hrc2 ⊢; omega, by simp [allocZSet, decRC, hp2, hp1]⟩
    · rcases hd with ⟨rfl, rfl⟩; cases v1 <;> try exact False.elim ht1
      cases v2 <;> try exact False.elim ht2
      rename_i _ z1 c
      exact ⟨.vZSet (allocZSet (decRC st2) (zsetScale c z1)).1 (zsetScale c z1),
        (allocZSet (decRC st2) (zsetScale c z1)).2, by simp [evalTyped, he1, he2],
        ⟨(zsetScale_isCanon_and_lookup (c := c) ht1.1).1, by simp [allocZSet, heapLookup]⟩,
        by simp [allocZSet, decRC, rcDelta] at hrc1 hrc2 ⊢; omega, by simp [allocZSet, decRC, hp2, hp1]⟩
    · rcases hd with ⟨rfl, rfl⟩; cases v1 <;> try exact False.elim ht1
      cases v2 <;> try exact False.elim ht2
      rename_i a b; exact ⟨.vBool (a == b), st2, by simp [evalTyped, he1, he2, execScalarBin], trivial,
        by simp [rcDelta] at hrc1 hrc2 ⊢; omega, hp2.trans hp1⟩
    · rcases hd with ⟨rfl, rfl⟩; cases v1 <;> try exact False.elim ht1
      cases v2 <;> try exact False.elim ht2
      rename_i a b; exact ⟨.vBool (a == b), st2, by simp [evalTyped, he1, he2, execScalarBin], trivial,
        by simp [rcDelta] at hrc1 hrc2 ⊢; omega, hp2.trans hp1⟩
    · rcases hd with ⟨rfl, rfl⟩; cases v1 <;> try exact False.elim ht1
      cases v2 <;> try exact False.elim ht2
      rename_i a b; exact ⟨.vBool (a == b), st2, by simp [evalTyped, he1, he2, execScalarBin], trivial,
        by simp [rcDelta] at hrc1 hrc2 ⊢; omega, hp2.trans hp1⟩
    · rcases hd with ⟨_, rfl, rfl⟩; cases v1 <;> try exact False.elim ht1
      cases v2 <;> try exact False.elim ht2
      rename_i _ z1 _ z2; exact ⟨.vBool (zsetBeq z1 z2), decRC (decRC st2), by simp [evalTyped, he1, he2], trivial,
        by simp [decRC, rcDelta] at hrc1 hrc2 ⊢; omega, by simp [decRC, hp2, hp1]⟩
    · rcases hd with ⟨rfl, rfl⟩; cases v1 <;> try exact False.elim ht1
      cases v2 <;> try exact False.elim ht2
      rename_i a b; exact ⟨.vBool (decide (a < b)), st2, by simp [evalTyped, he1, he2, execScalarBin], trivial,
        by simp [rcDelta] at hrc1 hrc2 ⊢; omega, hp2.trans hp1⟩
  | @wtUn op d te1 t1 ret _ hd ih1 =>
    intro st
    obtain ⟨v1, st1, he1, ht1, hrc1, hp1⟩ := ih1 st
    cases op <;> cases t1 <;> simp [dispatchUnOp] at hd
    · rcases hd with ⟨rfl, rfl⟩; cases v1 <;> try exact False.elim ht1
      rename_i a; exact ⟨.vInt (-a), st1, by simp [evalTyped, he1], trivial, by simp [rcDelta] at hrc1 ⊢; omega, hp1⟩
    · rcases hd with ⟨rfl, rfl⟩; cases v1 <;> try exact False.elim ht1
      rename_i _ z1
      exact ⟨.vZSet (allocZSet (decRC st1) (zsetNeg z1)).1 (zsetNeg z1),
        (allocZSet (decRC st1) (zsetNeg z1)).2, by simp [evalTyped, he1],
        ⟨(zsetNeg_isCanon_and_lookup ht1.1).1, by simp [allocZSet, heapLookup]⟩,
        by simp [allocZSet, decRC, rcDelta] at hrc1 ⊢; omega, by simp [allocZSet, decRC, hp1]⟩
    · rcases hd with ⟨rfl, rfl⟩; cases v1 <;> try exact False.elim ht1
      rename_i _ z1; exact ⟨.vInt (zsetCount z1), decRC st1, by simp [evalTyped, he1], trivial,
        by simp [decRC, rcDelta] at hrc1 ⊢; omega, by simp [decRC, hp1]⟩
/-- Theorem 27: Scalar-returning expressions (e.g. `a == b`, `(a + b).zset_count`) have
    net-zero Perceus RC delta (`st'.liveRC = st.liveRC`), proving zero temporary leaks. -/
theorem elabExpr_scalar_zero_rc_leak {e : Expr} {te : TypedExpr} {t : S1Type}
    (he : elabExpr e = some (te, t)) (hscalar : t = .tInt ∨ t = .tBool ∨ t = .tStr) (st : RuntimeState) :
    ∃ v st', evalTyped st te = some (v, st') ∧
      st'.liveRC = st.liveRC ∧ st'.snifferProbes = st.snifferProbes := by
  obtain ⟨v, st', hev, _, hrc, hp⟩ := evalTyped_sound_canon_and_rc (elabExpr_sound he) st
  have hzero : rcDelta t = 0 := by rcases hscalar with rfl | rfl | rfl <;> rfl
  rw [hzero, Int.add_zero] at hrc; exact ⟨v, st', hev, hrc, hp⟩

/-- Legacy runtime pointer-sniffer model: when `g_s1_bigint_active = true`, an integer equal
    to a live heap address is falsely classified as a Z-set handle. -/
def legacySniffAsZSet (st : RuntimeState) (rawWord : Nat) : Bool :=
  st.bigintActive && (heapLookup st.heap rawWord).isSome
/-- Theorem 28: Static `#zset` typing eliminates pointer-aliasing false positives that
    break the legacy `g_s1_bigint_active` runtime sniffer. -/
theorem static_eliminates_legacy_sniffer_aliasing (k : S1Type) (zs : ZSet) (addr : Nat) :
    let st : RuntimeState :=
      { bigintActive := true, snifferProbes := 0, liveRC := 1,
        nextAddr := addr + 1, heap := [(addr, zs)] }
    legacySniffAsZSet st addr = true ∧
    elabExpr (.bin .add (.litZSet k zs) (.litInt (Int.ofNat addr))) = none := by
  refine ⟨by simp [legacySniffAsZSet, heapLookup], ?_⟩
  simp only [elabExpr]; cases isCanonBool zs <;> simp [dispatchBinOp]

end ZedVerify.Stage1C48StaticZSetTypeSound
