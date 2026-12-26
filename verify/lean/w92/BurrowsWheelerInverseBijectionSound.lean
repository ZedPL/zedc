/-
  Wave 92 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/w92/BurrowsWheelerInverseBijectionSound.lean

  Formalizes the Burrows-Wheeler Transform (BWT) and the LF-mapping inverse
  bijection over arbitrary cyclic byte sequences `s : List UInt8`:

    1. Lexicographic strict/weak total order on `List UInt8` (`lexLt`, `lexLe`),
       with irreflexivity, asymmetry, transitivity, trichotomy, antisymmetry,
       and equal-length prepend/append monotonicity (`lexLe_cons_eq`,
       `lexLe_append_same_singleton`).
    2. Cyclic rotations (`rotAt`, `rot`, `allRotations`), modular predecessor/successor
       (`predMod`, `succMod`), and right-shift algebra (`firstByte`, `lastByte`,
       `initBytes`, `rightShift`), proving the Fundamental BWT Order-Preservation
       Lemma (`lexLe_rightShift_of_lastByte_eq`) and rotation multiset invariance
       (`perm_map_rightShift_rotations`).
    3. Executable lexicographic sorting (`insertLex`, `sortLex`) and BWT matrix
       construction (`bwtMatrix`, `bwtLastCol`, `bwtFirstCol`, `bwtEncode`), proving
       sorted permutation uniqueness (`pairwise_lexLe_perm_eq`), byte-multiset
       preservation (`bwtLastCol_perm_original`), and F-column = sorted L-column.
    4. C-table (`countLt`), prefix occurrence rank (`rankBefore`), LF-mapping
       (`lfMap`), and explicit inverse FL-mapping (`flMap`), proving an exact
       two-sided bijection on `{0, ..., L.length - 1}` for every byte sequence `L`.
    5. Core BWT LF-Mapping Row-Shift Invariant (`bwtMatrix_lfMap`):
       for every non-empty byte sequence `s` (including periodic and constant
       sequences) and every row `r < s.length`,
         `(bwtMatrix s).getD (lfMap L r) [] = rightShift ((bwtMatrix s).getD r [])`.
    6. Inverse BWT decoding (`bwtDecode`), cyclic-rotation recovery
       (`bwtDecode_from_row`), master exact roundtrip bijection theorem
       (`bwt_decode_encode_exact`), encoder injectivity (`bwt_encode_injective`),
       forward FL-decoding soundness (`bwt_forward_decode_via_fl`), and aperiodic
       single-cycle closure (`bwt_cycle_closure_aperiodic`).
    7. Concrete executable witnesses via `rfl`/`decide` (classic BWT inputs,
       periodic strings, constant strings, empty/singleton, full binary `0x00`/`0xFF`)
       and 6 negative counterexample/refutation theorems proving necessity of
       primary index, byte integrity, exact C-table, stable rank order, aperiodicity
       for single-cycle closure, and sorted matrix order.

  Absolute Zero-Trust Verification:
    - ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `unsafe`, ZERO `partial`,
      ZERO `native_decide`, ZERO external imports (pure core Lean 4 only).
    - Verify:
        lean --trust=0 -DwarningAsError=true verify/lean/w92/BurrowsWheelerInverseBijectionSound.lean
-/

namespace ZedVerify.BurrowsWheelerInverseBijectionSound

/-! ## Section 1: Byte Ordering & Lexicographic Total Order on Byte Sequences -/

/-- Strict lexicographic comparison on byte sequences. -/
def lexLt : List UInt8 → List UInt8 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a < b then true
    else if a == b then lexLt as bs
    else false

/-- Weak lexicographic comparison on byte sequences (`x ≤_lex y`). -/
def lexLe (x y : List UInt8) : Bool := !(lexLt y x)

private theorem uint8_lt_iff (a b : UInt8) : (a < b) ↔ a.toNat < b.toNat := Iff.rfl

private theorem uint8_le_iff (a b : UInt8) : (a ≤ b) ↔ a.toNat ≤ b.toNat := Iff.rfl

private theorem uint8_eq_of_toNat_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b := by
  cases a with
  | ofBitVec bv1 =>
    cases b with
    | ofBitVec bv2 =>
      congr
      apply BitVec.eq_of_toNat_eq
      exact h

private theorem uint8_trichotomy (a b : UInt8) : a < b ∨ a = b ∨ b < a := by
  have h : a.toNat < b.toNat ∨ a.toNat = b.toNat ∨ b.toNat < a.toNat := by omega
  rcases h with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr (Or.inl (uint8_eq_of_toNat_eq heq))
  · exact Or.inr (Or.inr hgt)

private theorem uint8_lt_irrefl (a : UInt8) : ¬ (a < a) := by
  rw [uint8_lt_iff]
  omega

private theorem uint8_lt_asymm {a b : UInt8} (h : a < b) : ¬ (b < a) := by
  rw [uint8_lt_iff] at h ⊢
  omega

private theorem uint8_lt_trans {a b c : UInt8} (h1 : a < b) (h2 : b < c) : a < c := by
  rw [uint8_lt_iff] at h1 h2 ⊢
  omega

theorem lexLt_irrefl (x : List UInt8) : lexLt x x = false := by
  induction x with
  | nil => rfl
  | cons a as ih =>
    simp only [lexLt]
    have hlt : ¬ (a < a) := uint8_lt_irrefl a
    simp [hlt, ih]

theorem lexLt_asymm (x y : List UInt8) (h : lexLt x y = true) : lexLt y x = false := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp [lexLt] at h
    | cons b bs => rfl
  | cons a as ih =>
    cases y with
    | nil => simp [lexLt] at h
    | cons b bs =>
      simp only [lexLt] at h ⊢
      by_cases hab : a < b
      · have hba : ¬ (b < a) := uint8_lt_asymm hab
        have hne : (b == a) = false := by
          cases hba' : (b == a)
          · rfl
          · exfalso
            have heq : b = a := eq_of_beq hba'
            subst heq
            exact uint8_lt_irrefl b hab
        simp [hba, hne]
      · simp [hab] at h
        obtain ⟨rfl, htail⟩ := h
        have hna : ¬ (a < a) := uint8_lt_irrefl a
        simp [hna, ih bs htail]

theorem lexLt_trans (x y z : List UInt8)
    (hxy : lexLt x y = true) (hyz : lexLt y z = true) : lexLt x z = true := by
  induction x generalizing y z with
  | nil =>
    cases y with
    | nil => simp [lexLt] at hxy
    | cons b bs =>
      cases z with
      | nil => simp [lexLt] at hyz
      | cons c cs => rfl
  | cons a as ih =>
    cases y with
    | nil => simp [lexLt] at hxy
    | cons b bs =>
      cases z with
      | nil => simp [lexLt] at hyz
      | cons c cs =>
        simp only [lexLt] at hxy hyz ⊢
        by_cases hab : a < b
        · by_cases hbc : b < c
          · have hac : a < c := uint8_lt_trans hab hbc
            simp [hac]
          · simp [hbc] at hyz
            obtain ⟨rfl, _⟩ := hyz
            simp [hab]
        · simp [hab] at hxy
          obtain ⟨rfl, hxy_t⟩ := hxy
          by_cases hbc : a < c
          · simp [hbc]
          · simp [hbc] at hyz ⊢
            obtain ⟨rfl, hyz_t⟩ := hyz
            exact ⟨rfl, ih bs cs hxy_t hyz_t⟩

theorem lexLt_trichotomy (x y : List UInt8) :
    lexLt x y = true ∨ x = y ∨ lexLt y x = true := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact Or.inr (Or.inl rfl)
    | cons b bs => exact Or.inl rfl
  | cons a as ih =>
    cases y with
    | nil => exact Or.inr (Or.inr rfl)
    | cons b bs =>
      rcases uint8_trichotomy a b with hab | hab | hba
      · left
        simp [lexLt, hab]
      · subst hab
        rcases ih bs with hlt | heq | hgt
        · left
          simp [lexLt, hlt]
        · subst heq
          exact Or.inr (Or.inl rfl)
        · right; right
          simp [lexLt, hgt]
      · right; right
        simp [lexLt, hba]

theorem lexLe_refl (x : List UInt8) : lexLe x x = true := by
  simp [lexLe, lexLt_irrefl]

theorem lexLe_antisymm {x y : List UInt8}
    (hxy : lexLe x y = true) (hyx : lexLe y x = true) : x = y := by
  simp only [lexLe, Bool.not_eq_true'] at hxy hyx
  rcases lexLt_trichotomy x y with hlt | heq | hgt
  · rw [hlt] at hyx; cases hyx
  · exact heq
  · rw [hgt] at hxy; cases hxy

theorem lexLe_trans {x y z : List UInt8}
    (hxy : lexLe x y = true) (hyz : lexLe y z = true) : lexLe x z = true := by
  simp only [lexLe, Bool.not_eq_true'] at hxy hyz ⊢
  cases hzx : lexLt z x
  · rfl
  · exfalso
    rcases lexLt_trichotomy y x with hyx | hyx | hxy'
    · rw [hyx] at hxy; cases hxy
    · subst hyx; rw [hzx] at hyz; cases hyz
    · have hzy : lexLt z y = true := lexLt_trans z x y hzx hxy'
      rw [hzy] at hyz; cases hyz

theorem lexLe_total (x y : List UInt8) : lexLe x y = true ∨ lexLe y x = true := by
  rcases lexLt_trichotomy x y with hlt | heq | hgt
  · left
    simp [lexLe, lexLt_asymm x y hlt]
  · subst heq
    exact Or.inl (lexLe_refl x)
  · right
    simp [lexLe, lexLt_asymm y x hgt]

theorem lexLt_cons_lt {a b : UInt8} (h : a < b) (u v : List UInt8) :
    lexLt (a :: u) (b :: v) = true := by
  simp [lexLt, h]

theorem lexLt_cons_eq (c : UInt8) (u v : List UInt8) :
    lexLt (c :: u) (c :: v) = lexLt u v := by
  simp [lexLt]

theorem lexLe_cons_eq (c : UInt8) (u v : List UInt8) :
    lexLe (c :: u) (c :: v) = lexLe u v := by
  simp [lexLe, lexLt_cons_eq]

theorem lexLt_append_same_singleton {u v : List UInt8} (hlen : u.length = v.length) (c : UInt8) :
    lexLt (u ++ [c]) (v ++ [c]) = lexLt u v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [lexLt]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases v with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.cons_append, lexLt]
      by_cases hab : a < b
      · simp [hab]
      · by_cases heq : a == b
        · simp [hab, heq, ih (Nat.succ.inj hlen)]
        · simp [hab, heq]

theorem lexLe_append_same_singleton {u v : List UInt8} (hlen : u.length = v.length) (c : UInt8) :
    lexLe (u ++ [c]) (v ++ [c]) = lexLe u v := by
  simp [lexLe, lexLt_append_same_singleton hlen.symm]

/-! ## Section 2: Cyclic Rotations & Right-Shift Algebra -/

/-- Modular predecessor on `{0, ..., n - 1}` for `n > 0`. -/
def predMod (n k : Nat) : Nat := (k + n - 1) % n

/-- Modular successor on `{0, ..., n - 1}` for `n > 0`. -/
def succMod (n k : Nat) : Nat := (k + 1) % n

theorem predMod_lt {n : Nat} (hn : n > 0) (k : Nat) : predMod n k < n :=
  Nat.mod_lt _ hn

theorem succMod_lt {n : Nat} (hn : n > 0) (k : Nat) : succMod n k < n :=
  Nat.mod_lt _ hn

theorem predMod_zero (m : Nat) : predMod (m + 1) 0 = m := by
  simp [predMod]

theorem predMod_succ {m k : Nat} (hk : k < m) : predMod (m + 1) (k + 1) = k := by
  unfold predMod
  have h1 : k + 1 + (m + 1) - 1 = k + (m + 1) := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- First byte of a byte list (0 if empty). -/
def firstByte : List UInt8 → UInt8
  | [] => 0
  | a :: _ => a

/-- Last byte of a byte list (0 if empty). -/
def lastByte : List UInt8 → UInt8
  | [] => 0
  | [a] => a
  | _ :: t => lastByte t

/-- All bytes except the last byte. -/
def initBytes : List UInt8 → List UInt8
  | [] => []
  | [_] => []
  | a :: t => a :: initBytes t

/-- Cyclic right-shift by 1 byte: moves the last byte to the front. -/
def rightShift : List UInt8 → List UInt8
  | [] => []
  | w => lastByte w :: initBytes w

/-- `t`-fold iterated cyclic right-shift. -/
def rightShiftIter : Nat → List UInt8 → List UInt8
  | 0, w => w
  | t + 1, w => rightShiftIter t (rightShift w)

theorem rightShiftIter_succ_right (t : Nat) (w : List UInt8) :
    rightShift (rightShiftIter t w) = rightShiftIter (t + 1) w := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih => exact ih (rightShift w)

theorem initBytes_append_lastByte {w : List UInt8} (hw : w ≠ []) :
    initBytes w ++ [lastByte w] = w := by
  induction w with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b bs =>
      simp only [initBytes, lastByte, List.cons_append]
      congr 1
      exact ih (by simp)

theorem length_initBytes (w : List UInt8) : (initBytes w).length = w.length - 1 := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b bs =>
      simp only [initBytes, List.length_cons]
      have h := ih
      simp only [List.length_cons] at h
      omega

theorem length_rightShift (w : List UInt8) : (rightShift w).length = w.length := by
  cases w with
  | nil => rfl
  | cons a t =>
    simp only [rightShift, List.length_cons, length_initBytes]
    omega

theorem length_rightShiftIter (t : Nat) (w : List UInt8) :
    (rightShiftIter t w).length = w.length := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih => rw [rightShiftIter, ih, length_rightShift]

theorem firstByte_rightShift {w : List UInt8} (hw : w ≠ []) :
    firstByte (rightShift w) = lastByte w := by
  cases w with
  | nil => contradiction
  | cons a t => rfl

theorem firstByte_le_of_lexLe {u v : List UInt8} (hu : u ≠ []) (hv : v ≠ [])
    (hle : lexLe u v = true) : (firstByte u).toNat ≤ (firstByte v).toNat := by
  cases u with
  | nil => contradiction
  | cons a as =>
    cases v with
    | nil => contradiction
    | cons b bs =>
      simp only [firstByte]
      simp only [lexLe, Bool.not_eq_true'] at hle
      by_cases hba : b < a
      · rw [lexLt_cons_lt hba bs as] at hle
        cases hle
      · rw [uint8_lt_iff] at hba
        omega

/-- **Fundamental BWT Order-Preservation Lemma**:
    Two equal-length non-empty byte strings sharing the same last byte preserve
    their relative lexicographic order under `rightShift`. -/
theorem lexLe_rightShift_of_lastByte_eq {u v : List UInt8}
    (hu : u ≠ []) (hv : v ≠ []) (hlen : u.length = v.length)
    (hlast : lastByte u = lastByte v) :
    lexLe (rightShift u) (rightShift v) = lexLe u v := by
  have hru : rightShift u = lastByte u :: initBytes u := by
    cases u with
    | nil => contradiction
    | cons _ _ => rfl
  have hrv : rightShift v = lastByte v :: initBytes v := by
    cases v with
    | nil => contradiction
    | cons _ _ => rfl
  rw [hru, hrv, ← hlast, lexLe_cons_eq]
  have hlen_init : (initBytes u).length = (initBytes v).length := by
    rw [length_initBytes, length_initBytes, hlen]
  have h1 := lexLe_append_same_singleton hlen_init (lastByte u)
  rw [initBytes_append_lastByte hu] at h1
  rw [hlast, initBytes_append_lastByte hv] at h1
  exact h1.symm

/-- Byte at position `i` of the `k`-th left cyclic rotation of `s`. -/
def rotAt (s : List UInt8) (k i : Nat) : UInt8 :=
  s.getD ((i + k) % s.length) 0

/-- The `k`-th left cyclic rotation of `s`. -/
def rot (s : List UInt8) (k : Nat) : List UInt8 :=
  (List.range s.length).map (rotAt s k)

/-- All `s.length` cyclic rotations of `s` in shift order `0, 1, ..., n - 1`. -/
def allRotations (s : List UInt8) : List (List UInt8) :=
  (List.range s.length).map (rot s)

theorem length_rot (s : List UInt8) (k : Nat) : (rot s k).length = s.length := by
  simp [rot]

theorem length_allRotations (s : List UInt8) : (allRotations s).length = s.length := by
  simp [allRotations]

private theorem getD_map_range {α : Type} (f : Nat → α) (n i : Nat) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD, hi]

private theorem getD_eq_getD_iff {α : Type} (xs ys : List α) (d : α)
    (hlen : xs.length = ys.length)
    (hget : ∀ i, i < xs.length → xs.getD i d = ys.getD i d) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      have h0 := hget 0 (by simp)
      simp [List.getD] at h0
      subst h0
      congr 1
      apply ih bs (Nat.succ.inj hlen)
      intro i hi
      have hsucc := hget (i + 1) (Nat.succ_lt_succ hi)
      simpa [List.getD] using hsucc

theorem getD_rot (s : List UInt8) (k i : Nat) (hi : i < s.length) :
    (rot s k).getD i 0 = s.getD ((i + k) % s.length) 0 := by
  unfold rot
  exact getD_map_range (rotAt s k) s.length i 0 hi

theorem rot_zero (s : List UInt8) : rot s 0 = s := by
  apply getD_eq_getD_iff (rot s 0) s 0 (length_rot s 0)
  intro i hi
  rw [length_rot] at hi
  rw [getD_rot s 0 i hi]
  simp [Nat.mod_eq_of_lt hi]

theorem lastByte_eq_getD {w : List UInt8} (hw : w.length > 0) :
    lastByte w = w.getD (w.length - 1) 0 := by
  induction w with
  | nil => simp at hw
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b bs =>
      simp only [lastByte, List.length_cons]
      have h := ih (by simp)
      simp only [List.length_cons] at h
      rw [h]
      simp [List.getD]

theorem getD_initBytes {w : List UInt8} {i : Nat} (hi : i < w.length - 1) :
    (initBytes w).getD i 0 = w.getD i 0 := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil => simp at hi
    | cons b bs =>
      cases i with
      | zero => rfl
      | succ i' =>
        simp only [initBytes, List.getD, List.getElem?_cons_succ]
        have hi' : i' < (b :: bs).length - 1 := by
          simp only [List.length_cons] at hi ⊢
          omega
        simpa [List.getD] using ih hi'

theorem getD_rightShift {w : List UInt8} (hw : w.length > 0) {i : Nat} (hi : i < w.length) :
    (rightShift w).getD i 0 =
      if i == 0 then w.getD (w.length - 1) 0 else w.getD (i - 1) 0 := by
  cases w with
  | nil => simp at hw
  | cons a t =>
    cases i with
    | zero =>
      simp only [rightShift, List.getD, List.getElem?_cons_zero, Option.getD_some,
        beq_self_eq_true, ↓reduceIte]
      exact lastByte_eq_getD hw
    | succ i' =>
      simp only [rightShift, List.getD, List.getElem?_cons_succ,
        Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel]
      have hi' : i' < (a :: t).length - 1 := by
        simp only [List.length_cons] at hi ⊢
        omega
      simpa [List.getD] using getD_initBytes (w := a :: t) hi'

theorem lastByte_rightShiftIter {w : List UInt8} (hw : w.length > 0)
    {t : Nat} (ht : t < w.length) :
    lastByte (rightShiftIter t w) = w.getD (w.length - 1 - t) 0 := by
  induction t generalizing w with
  | zero =>
    simpa [rightShiftIter] using lastByte_eq_getD hw
  | succ t ih =>
    simp only [rightShiftIter]
    have hlen : (rightShift w).length = w.length := length_rightShift w
    have h1 := ih (w := rightShift w) (by omega) (by omega)
    rw [hlen] at h1
    rw [h1, getD_rightShift hw (by omega)]
    have hnz : (w.length - 1 - t == 0) = false := by
      simp only [beq_eq_false_iff_ne]
      omega
    rw [hnz]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hidx : w.length - 1 - t - 1 = w.length - 1 - (t + 1) := by omega
    rw [hidx]

theorem rightShiftIter_length_eq (w : List UInt8) :
    rightShiftIter w.length w = w := by
  cases hw : w.length with
  | zero =>
    have hnil : w = [] := List.eq_nil_of_length_eq_zero hw
    subst hnil
    rfl
  | succ m =>
    have hpos : w.length > 0 := by omega
    -- Prove generally: for `t ≤ w.length`, `(rightShiftIter t w).getD i 0 = w.getD ((i + w.length - t) % w.length) 0`
    have hgen : ∀ (t : Nat), t ≤ w.length → ∀ (i : Nat), i < w.length →
        (rightShiftIter t w).getD i 0 = w.getD ((i + w.length - t) % w.length) 0 := by
      intro t
      induction t with
      | zero =>
        intro _ i hi
        simp [rightShiftIter, Nat.mod_eq_of_lt hi]
      | succ t ih =>
        intro ht i hi
        rw [← rightShiftIter_succ_right]
        rw [getD_rightShift (by rw [length_rightShiftIter]; exact hpos)
            (by rw [length_rightShiftIter]; exact hi)]
        rw [length_rightShiftIter]
        cases i with
        | zero =>
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [ih (by omega) (w.length - 1) (by omega)]
          congr 1
          have h1 : w.length - 1 + w.length - t = (w.length - (t + 1)) + w.length := by omega
          rw [h1, Nat.add_mod_right, Nat.zero_add]
        | succ i' =>
          simp only [beq_iff_eq, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [ih (by omega) i' (by omega)]
          congr 1
          have h1 : i' + w.length - t = i' + 1 + w.length - (t + 1) := by omega
          rw [h1]
    rw [← hw]
    apply getD_eq_getD_iff (rightShiftIter w.length w) w 0 (length_rightShiftIter w.length w)
    intro i hi
    rw [length_rightShiftIter] at hi
    rw [hgen w.length (Nat.le_refl _) i hi]
    have h1 : i + w.length - w.length = i := by omega
    rw [h1, Nat.mod_eq_of_lt hi]

theorem rightShift_rot {s : List UInt8} (hs : s.length > 0) (k : Nat) :
    rightShift (rot s k) = rot s (predMod s.length k) := by
  apply getD_eq_getD_iff (rightShift (rot s k)) (rot s (predMod s.length k)) 0
    (by rw [length_rightShift, length_rot, length_rot])
  intro i hi
  rw [length_rightShift, length_rot] at hi
  rw [getD_rightShift (by rw [length_rot]; exact hs) (by rw [length_rot]; exact hi)]
  rw [getD_rot s (predMod s.length k) i hi]
  cases i with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte, length_rot]
    rw [getD_rot s k (s.length - 1) (by omega)]
    congr 1
    unfold predMod
    rw [Nat.zero_add, Nat.mod_mod]
    have h1 : s.length - 1 + k = k + s.length - 1 := by omega
    rw [h1]
  | succ i' =>
    simp only [beq_iff_eq, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [getD_rot s k i' (by omega)]
    congr 1
    unfold predMod
    have hmod : (i' + 1 + (k + s.length - 1) % s.length) % s.length =
        (i' + 1 + (k + s.length - 1)) % s.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod]
    have h1 : i' + 1 + (k + s.length - 1) = (i' + k) + s.length := by omega
    rw [h1, Nat.add_mod_right]

theorem lastByte_rot {s : List UInt8} (hs : s.length > 0) (k : Nat) :
    lastByte (rot s k) = s.getD (predMod s.length k) 0 := by
  rw [lastByte_eq_getD (by rw [length_rot]; exact hs)]
  rw [length_rot, getD_rot s k (s.length - 1) (by omega)]
  congr 1
  unfold predMod
  have h1 : s.length - 1 + k = k + s.length - 1 := by omega
  rw [h1]

theorem firstByte_rot {s : List UInt8} (hs : s.length > 0) (k : Nat) :
    firstByte (rot s k) = s.getD (k % s.length) 0 := by
  have hne : rot s k ≠ [] := by
    intro h
    have hlen := length_rot s k
    rw [h] at hlen
    simp at hlen
    omega
  have h0 := getD_rot s k 0 hs
  cases hr : rot s k with
  | nil => exact absurd hr hne
  | cons a as =>
    simp only [firstByte]
    rw [hr] at h0
    simpa [List.getD] using h0

/-- Mapping `predMod n` over `List.range n` is a permutation of `List.range n`. -/
theorem map_predMod_range_perm (n : Nat) :
    ((List.range n).map (predMod n)).Perm (List.range n) := by
  cases n with
  | zero => exact List.Perm.refl []
  | succ m =>
    have hmap : (List.range (m + 1)).map (predMod (m + 1)) = m :: List.range m := by
      apply getD_eq_getD_iff _ _ 0 (by simp)
      intro i hi
      simp only [List.length_map, List.length_range] at hi
      rw [getD_map_range (predMod (m + 1)) (m + 1) i 0 hi]
      cases i with
      | zero =>
        simp [predMod_zero, List.getD]
      | succ i' =>
        have hi' : i' < m := by omega
        rw [predMod_succ hi']
        simp [List.getD, hi']
    rw [hmap, List.range_succ]
    exact (List.perm_append_singleton m (List.range m)).symm

/-- **Rotation Multiset Shift Invariance**:
    Applying `rightShift` to every cyclic rotation of `s` permutes `allRotations s`. -/
theorem perm_map_rightShift_rotations (s : List UInt8) :
    ((allRotations s).map rightShift).Perm (allRotations s) := by
  cases hs : s.length with
  | zero =>
    have hnil : s = [] := List.eq_nil_of_length_eq_zero hs
    subst hnil
    exact List.Perm.refl []
  | succ m =>
    have hpos : s.length > 0 := by omega
    unfold allRotations
    rw [List.map_map]
    have hfun : (rightShift ∘ rot s) = (fun k => rot s (predMod s.length k)) := by
      funext k
      exact rightShift_rot hpos k
    rw [hfun]
    have hcomp : (List.range s.length).map (fun k => rot s (predMod s.length k)) =
        ((List.range s.length).map (predMod s.length)).map (rot s) := by
      rw [List.map_map]
      rfl
    rw [hcomp]
    exact (map_predMod_range_perm s.length).map (rot s)

/-! ## Section 3: Lexicographic Sorting, BWT Matrix & Encoder -/

/-- Insert a byte list into a `lexLe`-sorted list of byte lists. -/
def insertLex (x : List UInt8) : List (List UInt8) → List (List UInt8)
  | [] => [x]
  | y :: ys => if lexLe x y then x :: y :: ys else y :: insertLex x ys

/-- Executable insertion sort on byte lists by `lexLe`. -/
def sortLex : List (List UInt8) → List (List UInt8)
  | [] => []
  | x :: xs => insertLex x (sortLex xs)

theorem perm_insertLex (x : List UInt8) (xs : List (List UInt8)) :
    (insertLex x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl [x]
  | cons y ys ih =>
    simp only [insertLex]
    split
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

theorem perm_sortLex (xs : List (List UInt8)) : (sortLex xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl []
  | cons x xs ih =>
    exact (perm_insertLex x (sortLex xs)).trans (ih.cons x)

theorem pairwise_insertLex (x : List UInt8) {xs : List (List UInt8)}
    (hxs : List.Pairwise (fun a b => lexLe a b = true) xs) :
    List.Pairwise (fun a b => lexLe a b = true) (insertLex x xs) := by
  induction xs with
  | nil => simp [insertLex]
  | cons y ys ih =>
    simp only [insertLex]
    rw [List.pairwise_cons] at hxs
    obtain ⟨hy_all, hys⟩ := hxs
    cases hxy : lexLe x y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.pairwise_cons]
      refine ⟨?_, ih hys⟩
      intro z hz
      have hmem : z ∈ x :: ys := (perm_insertLex x ys).subset hz
      rcases List.mem_cons.mp hmem with rfl | hzy
      · rcases lexLe_total z y with h1 | h2
        · rw [h1] at hxy; cases hxy
        · exact h2
      · exact hy_all z hzy
    · simp only [↓reduceIte]
      rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr ⟨hy_all, hys⟩⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact hxy
      · exact lexLe_trans hxy (hy_all z hzy)

theorem pairwise_sortLex (xs : List (List UInt8)) :
    List.Pairwise (fun a b => lexLe a b = true) (sortLex xs) := by
  induction xs with
  | nil => simp [sortLex]
  | cons x xs ih => exact pairwise_insertLex x ih

/-- **Sorted Permutation Uniqueness**:
    Any two `lexLe`-sorted lists that are permutations of each other are identical. -/
theorem pairwise_lexLe_perm_eq {xs ys : List (List UInt8)}
    (hxs : List.Pairwise (fun a b => lexLe a b = true) xs)
    (hys : List.Pairwise (fun a b => lexLe a b = true) ys)
    (hperm : xs.Perm ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ =>
      have hlen := hperm.length_eq
      simp at hlen
  | cons a as ih =>
    cases ys with
    | nil =>
      have hlen := hperm.length_eq
      simp at hlen
    | cons b bs =>
      rw [List.pairwise_cons] at hxs hys
      have ha_in : a ∈ b :: bs := hperm.subset (List.mem_cons_self ..)
      have hb_in : b ∈ a :: as := hperm.symm.subset (List.mem_cons_self ..)
      have hab : a = b := by
        rcases List.mem_cons.mp ha_in with rfl | ha_bs
        · rfl
        · rcases List.mem_cons.mp hb_in with rfl | hb_as
          · rfl
          · exact lexLe_antisymm (hxs.1 b hb_as) (hys.1 a ha_bs)
      subst hab
      congr 1
      exact ih hxs.2 hys.2 (List.Perm.cons_inv hperm)

/-- The sorted BWT rotation matrix `M` of byte sequence `s`. -/
def bwtMatrix (s : List UInt8) : List (List UInt8) :=
  sortLex (allRotations s)

/-- Last column `L` of a BWT matrix. -/
def bwtLastCol (M : List (List UInt8)) : List UInt8 :=
  M.map lastByte

/-- First column `F` of a BWT matrix. -/
def bwtFirstCol (M : List (List UInt8)) : List UInt8 :=
  M.map firstByte

/-- Linear search returning the first index of `target` in `M`. -/
def findIndexOf (target : List UInt8) : List (List UInt8) → Nat
  | [] => 0
  | x :: xs => if x == target then 0 else 1 + findIndexOf target xs

/-- Encoded Burrows-Wheeler Transform payload: last column `L` and primary row index. -/
structure BwtEncoded where
  lastCol : List UInt8
  primary : Nat
  deriving DecidableEq, Repr

/-- Forward Burrows-Wheeler Transform encoder. -/
def bwtEncode (s : List UInt8) : BwtEncoded :=
  let M := bwtMatrix s
  { lastCol := bwtLastCol M, primary := findIndexOf s M }

theorem bwtMatrix_perm (s : List UInt8) : (bwtMatrix s).Perm (allRotations s) :=
  perm_sortLex (allRotations s)

theorem bwtMatrix_sorted (s : List UInt8) :
    List.Pairwise (fun a b => lexLe a b = true) (bwtMatrix s) :=
  pairwise_sortLex (allRotations s)

theorem bwtMatrix_length (s : List UInt8) : (bwtMatrix s).length = s.length := by
  rw [(bwtMatrix_perm s).length_eq, length_allRotations]

theorem bwtMatrix_mem_length {s w : List UInt8} (hw : w ∈ bwtMatrix s) :
    w.length = s.length := by
  have hmem : w ∈ allRotations s := (bwtMatrix_perm s).subset hw
  unfold allRotations at hmem
  rw [List.mem_map] at hmem
  rcases hmem with ⟨k, _, rfl⟩
  exact length_rot s k

theorem bwtMatrix_mem_ne_nil {s w : List UInt8} (hs : s.length > 0) (hw : w ∈ bwtMatrix s) :
    w ≠ [] := by
  intro hnil
  have hlen := bwtMatrix_mem_length hw
  rw [hnil] at hlen
  simp at hlen
  omega

theorem bwtMatrix_perm_rightShift (s : List UInt8) :
    ((bwtMatrix s).map rightShift).Perm (bwtMatrix s) := by
  have h1 : ((bwtMatrix s).map rightShift).Perm ((allRotations s).map rightShift) :=
    (bwtMatrix_perm s).map rightShift
  exact h1.trans ((perm_map_rightShift_rotations s).trans (bwtMatrix_perm s).symm)

theorem findIndexOf_lt {target : List UInt8} {M : List (List UInt8)} (h : target ∈ M) :
    findIndexOf target M < M.length := by
  induction M with
  | nil => simp at h
  | cons x xs ih =>
    simp only [findIndexOf, List.length_cons]
    split
    · omega
    · rename_i hne
      rcases List.mem_cons.mp h with rfl | hxs
      · simp at hne
      · have := ih hxs; omega

theorem getD_findIndexOf {target : List UInt8} {M : List (List UInt8)} (h : target ∈ M) :
    M.getD (findIndexOf target M) [] = target := by
  induction M with
  | nil => simp at h
  | cons x xs ih =>
    simp only [findIndexOf]
    split
    · rename_i heq
      have hxt : x = target := eq_of_beq heq
      simpa [List.getD] using hxt
    · rename_i hne
      rcases List.mem_cons.mp h with rfl | hxs
      · simp at hne
      · rw [Nat.add_comm 1 (findIndexOf target xs)]
        simpa [List.getD] using ih hxs

theorem mem_bwtMatrix_self {s : List UInt8} (hs : s.length > 0) : s ∈ bwtMatrix s := by
  apply (bwtMatrix_perm s).symm.subset
  unfold allRotations
  rw [List.mem_map]
  exact ⟨0, List.mem_range.mpr hs, rot_zero s⟩

theorem bwtEncode_lastCol_length (s : List UInt8) :
    (bwtEncode s).lastCol.length = s.length := by
  simp [bwtEncode, bwtLastCol, bwtMatrix_length]

theorem bwtEncode_primary_lt {s : List UInt8} (hs : s.length > 0) :
    (bwtEncode s).primary < s.length := by
  rw [← bwtMatrix_length s]
  exact findIndexOf_lt (mem_bwtMatrix_self hs)

theorem bwtMatrix_getD_primary {s : List UInt8} (hs : s.length > 0) :
    (bwtMatrix s).getD (bwtEncode s).primary [] = s :=
  getD_findIndexOf (mem_bwtMatrix_self hs)

/-- **F-column = Permuted L-column**:
    For every byte sequence `s`, `bwtLastCol (bwtMatrix s)` is a permutation of `bwtFirstCol (bwtMatrix s)`. -/
theorem bwtLastCol_perm_bwtFirstCol (s : List UInt8) :
    (bwtLastCol (bwtMatrix s)).Perm (bwtFirstCol (bwtMatrix s)) := by
  cases hs : s.length with
  | zero =>
    have hnil : s = [] := List.eq_nil_of_length_eq_zero hs
    subst hnil
    exact List.Perm.refl []
  | succ m =>
    have hpos : s.length > 0 := by omega
    have hperm := (bwtMatrix_perm_rightShift s).map firstByte
    have heq : ((bwtMatrix s).map rightShift).map firstByte = bwtLastCol (bwtMatrix s) := by
      unfold bwtLastCol
      rw [List.map_map]
      apply List.map_congr_left
      intro w hw
      exact firstByte_rightShift (bwtMatrix_mem_ne_nil hpos hw)
    rw [heq] at hperm
    exact hperm

/-- **Byte-Multiset Preservation**:
    The BWT last column `L` is an exact permutation of the original byte sequence `s`. -/
theorem bwtLastCol_perm_original (s : List UInt8) :
    (bwtEncode s).lastCol.Perm s := by
  cases hs : s.length with
  | zero =>
    have hnil : s = [] := List.eq_nil_of_length_eq_zero hs
    subst hnil
    exact List.Perm.refl []
  | succ m =>
    have hpos : s.length > 0 := by omega
    have h1 : (bwtEncode s).lastCol.Perm ((allRotations s).map lastByte) :=
      (bwtMatrix_perm s).map lastByte
    have h2 : (allRotations s).map lastByte =
        ((List.range s.length).map (predMod s.length)).map (fun j => s.getD j 0) := by
      unfold allRotations
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro k _
      exact lastByte_rot hpos k
    have h3 : ((List.range s.length).map (fun j => s.getD j 0)) = s := by
      apply getD_eq_getD_iff _ _ 0 (by simp)
      intro i hi
      simp only [List.length_map, List.length_range] at hi
      exact getD_map_range (fun j => s.getD j 0) s.length i 0 hi
    rw [h2] at h1
    have h4 := (map_predMod_range_perm s.length).map (fun j => s.getD j 0)
    rw [h3] at h4
    exact h1.trans h4

/-! ## Section 4: C-Table, Prefix Rank, LF-Mapping & Explicit FL-Inverse Bijection -/

/-- Cumulative count `C[c]`: number of bytes in `L` strictly smaller than `c`. -/
def countLt (L : List UInt8) (c : UInt8) : Nat :=
  (L.filter (fun b => b < c)).length

/-- Prefix occurrence rank: number of occurrences of `c` in `L` strictly before index `r`. -/
def rankBefore (L : List UInt8) (c : UInt8) (r : Nat) : Nat :=
  ((L.take r).filter (fun b => b == c)).length

/-- Burrows-Wheeler LF-mapping: `LF(r) = C[L[r]] + rank(L, L[r], r)`. -/
def lfMap (L : List UInt8) (r : Nat) : Nat :=
  let c := L.getD r 0
  countLt L c + rankBefore L c r

/-- `t`-fold iteration of `lfMap L`. -/
def lfIter (L : List UInt8) : Nat → Nat → Nat
  | 0, r => r
  | t + 1, r => lfIter L t (lfMap L r)

/-- Insert a byte into an ascending sorted byte list. -/
def insertByte (x : UInt8) : List UInt8 → List UInt8
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertByte x ys

/-- Executable ascending sort on bytes (constructs F-column directly from `L`). -/
def sortBytes : List UInt8 → List UInt8
  | [] => []
  | x :: xs => insertByte x (sortBytes xs)

/-- Auxiliary helper locating the `k`-th (0-based) occurrence of `c` in `L`. -/
def nthOccAux (c : UInt8) (k idx : Nat) : List UInt8 → Nat
  | [] => idx
  | a :: t =>
    if a == c then
      if k == 0 then idx else nthOccAux c (k - 1) (idx + 1) t
    else
      nthOccAux c k (idx + 1) t

/-- Index of the `k`-th (0-based) occurrence of byte `c` in `L`. -/
def nthOcc (L : List UInt8) (c : UInt8) (k : Nat) : Nat :=
  nthOccAux c k 0 L

/-- Explicit inverse FL-mapping: given row `i` in `F = sortBytes L`, returns the
    unique row `r` in `L` such that `lfMap L r = i`. -/
def flMap (L : List UInt8) (i : Nat) : Nat :=
  let F := sortBytes L
  let c := F.getD i 0
  nthOcc L c (i - countLt L c)

theorem perm_insertByte (x : UInt8) (xs : List UInt8) :
    (insertByte x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl [x]
  | cons y ys ih =>
    simp only [insertByte]
    split
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

theorem perm_sortBytes (xs : List UInt8) : (sortBytes xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl []
  | cons x xs ih => exact (perm_insertByte x (sortBytes xs)).trans (ih.cons x)

theorem pairwise_insertByte (x : UInt8) {xs : List UInt8}
    (hxs : List.Pairwise (fun a b => a.toNat ≤ b.toNat) xs) :
    List.Pairwise (fun a b => a.toNat ≤ b.toNat) (insertByte x xs) := by
  induction xs with
  | nil => simp [insertByte]
  | cons y ys ih =>
    simp only [insertByte]
    rw [List.pairwise_cons] at hxs
    obtain ⟨hy_all, hys⟩ := hxs
    by_cases hxy : x ≤ y
    · simp only [hxy, ↓reduceIte]
      rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr ⟨hy_all, hys⟩⟩
      intro z hz
      rw [uint8_le_iff] at hxy
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact hxy
      · exact Nat.le_trans hxy (hy_all z hzy)
    · simp only [hxy, ↓reduceIte]
      rw [List.pairwise_cons]
      refine ⟨?_, ih hys⟩
      intro z hz
      have hmem : z ∈ x :: ys := (perm_insertByte x ys).subset hz
      rw [uint8_le_iff] at hxy
      rcases List.mem_cons.mp hmem with rfl | hzy
      · omega
      · exact hy_all z hzy

theorem pairwise_sortBytes (xs : List UInt8) :
    List.Pairwise (fun a b => a.toNat ≤ b.toNat) (sortBytes xs) := by
  induction xs with
  | nil => simp [sortBytes]
  | cons x xs ih => exact pairwise_insertByte x ih

theorem pairwise_bytes_perm_eq {xs ys : List UInt8}
    (hxs : List.Pairwise (fun a b => a.toNat ≤ b.toNat) xs)
    (hys : List.Pairwise (fun a b => a.toNat ≤ b.toNat) ys)
    (hperm : xs.Perm ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ =>
      have hlen := hperm.length_eq
      simp at hlen
  | cons a as ih =>
    cases ys with
    | nil =>
      have hlen := hperm.length_eq
      simp at hlen
    | cons b bs =>
      rw [List.pairwise_cons] at hxs hys
      have ha_in : a ∈ b :: bs := hperm.subset (List.mem_cons_self ..)
      have hb_in : b ∈ a :: as := hperm.symm.subset (List.mem_cons_self ..)
      have hab : a = b := by
        rcases List.mem_cons.mp ha_in with rfl | ha_bs
        · rfl
        · rcases List.mem_cons.mp hb_in with rfl | hb_as
          · rfl
          · exact uint8_eq_of_toNat_eq (Nat.le_antisymm (hxs.1 b hb_as) (hys.1 a ha_bs))
      subst hab
      congr 1
      exact ih hxs.2 hys.2 (List.Perm.cons_inv hperm)

/-- **Three-way monotonic key partition**:
    Any list sorted by non-decreasing `UInt8` key `key` splits cleanly into
    `< c`, `== c`, and `> c` contiguous segments. -/
theorem pairwise_partition_by_key {α : Type} (key : α → UInt8) (xs : List α) (c : UInt8)
    (hxs : List.Pairwise (fun u v => (key u).toNat ≤ (key v).toNat) xs) :
    xs = xs.filter (fun u => decide (key u < c)) ++
         xs.filter (fun u => key u == c) ++
         xs.filter (fun u => decide (c < key u)) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [List.pairwise_cons] at hxs
    obtain ⟨ha_all, has⟩ := hxs
    have hih := ih has
    rcases uint8_trichotomy (key a) c with hlt | heq | hgt
    · have hne : (key a == c) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h; rw [h] at hlt; exact uint8_lt_irrefl c hlt
      have hngt : ¬ (c < key a) := uint8_lt_asymm hlt
      simp only [List.filter_cons, decide_eq_true_eq, hlt, hne, hngt,
        Bool.false_eq_true, ↓reduceIte, List.cons_append]
      congr 1
    · have hnlt : ¬ (key a < c) := by rw [heq]; exact uint8_lt_irrefl c
      have hngt : ¬ (c < key a) := by rw [heq]; exact uint8_lt_irrefl c
      have hlt_nil : as.filter (fun u => decide (key u < c)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu
        have hle := ha_all u hu
        rw [heq] at hle
        simp only [decide_eq_true_eq, uint8_lt_iff]
        omega
      simp only [List.filter_cons, decide_eq_true_eq, heq, uint8_lt_irrefl, beq_self_eq_true,
        ↓reduceIte, hlt_nil, List.nil_append, List.cons_append]
      rw [hlt_nil, List.nil_append] at hih
      congr 1
    · have hnlt : ¬ (key a < c) := uint8_lt_asymm hgt
      have hne : (key a == c) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h; rw [h] at hgt; exact uint8_lt_irrefl c hgt
      have hlt_nil : as.filter (fun u => decide (key u < c)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu
        have hle := ha_all u hu
        rw [uint8_lt_iff] at hgt
        simp only [decide_eq_true_eq, uint8_lt_iff]
        omega
      have heq_nil : as.filter (fun u => key u == c) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu
        have hle := ha_all u hu
        rw [uint8_lt_iff] at hgt
        simp only [beq_iff_eq]
        intro hequ
        rw [hequ] at hle
        omega
      simp only [List.filter_cons, decide_eq_true_eq, hnlt, hne, hgt,
        Bool.false_eq_true, ↓reduceIte, hlt_nil, heq_nil, List.nil_append]
      rw [hlt_nil, heq_nil, List.nil_append, List.nil_append] at hih
      congr 1

private theorem getD_append_left {α : Type} (xs ys : List α) (i : Nat) (d : α)
    (hi : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  simp [List.getD, List.getElem?_append_left hi]

private theorem getD_append_right {α : Type} (xs ys : List α) (i : Nat) (d : α)
    (hi : xs.length ≤ i) : (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  simp [List.getD, List.getElem?_append_right hi]

private theorem getD_mem {α : Type} {xs : List α} {i : Nat} {d : α} (hi : i < xs.length) :
    xs.getD i d ∈ xs := by
  simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem rank_lt_filter_length {α : Type} (p : α → Bool) (xs : List α) (r : Nat) (d : α)
    (hr : r < xs.length) (hp : p (xs.getD r d) = true) :
    ((xs.take r).filter p).length < (xs.filter p).length := by
  induction xs generalizing r with
  | nil => simp at hr
  | cons a as ih =>
    cases r with
    | zero =>
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hp
      simp [hp]
    | succ r' =>
      simp only [List.length_cons] at hr
      simp only [List.getD, List.getElem?_cons_succ] at hp
      have hih := ih r' (by omega) hp
      simp only [List.take_succ_cons, List.filter_cons]
      cases p a <;> simp <;> omega

theorem filter_getD_rank {α : Type} (p : α → Bool) (xs : List α) (r : Nat) (d : α)
    (hr : r < xs.length) (hp : p (xs.getD r d) = true) :
    (xs.filter p).getD ((xs.take r).filter p).length d = xs.getD r d := by
  induction xs generalizing r with
  | nil => simp at hr
  | cons a as ih =>
    cases r with
    | zero =>
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hp ⊢
      simp [hp]
    | succ r' =>
      simp only [List.length_cons] at hr
      simp only [List.getD, List.getElem?_cons_succ] at hp ⊢
      have hih := ih r' (by omega) hp
      simp only [List.take_succ_cons, List.filter_cons]
      cases p a
      · simpa [List.getD] using hih
      · simpa [List.getD] using hih

private theorem nthOccAux_shift (c : UInt8) (k idx : Nat) (L : List UInt8) :
    nthOccAux c k idx L = idx + nthOccAux c k 0 L := by
  induction L generalizing k idx with
  | nil => simp [nthOccAux]
  | cons a t ih =>
    simp only [nthOccAux]
    split
    · split
      · omega
      · rw [ih (k - 1) (idx + 1), ih (k - 1) 1]
        omega
    · rw [ih k (idx + 1), ih k 1]
      omega

theorem nthOcc_lt (L : List UInt8) (c : UInt8) (k : Nat)
    (hk : k < (L.filter (fun b => b == c)).length) :
    nthOcc L c k < L.length := by
  unfold nthOcc
  induction L generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    simp only [nthOccAux, List.length_cons]
    simp only [List.filter_cons] at hk
    by_cases hac : a == c
    · simp only [hac, ↓reduceIte] at hk ⊢
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel]
        rw [nthOccAux_shift]
        simp only [List.length_cons] at hk
        have := ih k' (by omega)
        omega
    · simp only [hac, Bool.false_eq_true, ↓reduceIte] at hk ⊢
      rw [nthOccAux_shift]
      have := ih k hk
      omega

theorem getD_nthOcc (L : List UInt8) (c : UInt8) (k : Nat)
    (hk : k < (L.filter (fun b => b == c)).length) :
    L.getD (nthOcc L c k) 0 = c := by
  unfold nthOcc
  induction L generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    simp only [nthOccAux]
    simp only [List.filter_cons] at hk
    by_cases hac : a == c
    · simp only [hac, ↓reduceIte] at hk ⊢
      cases k with
      | zero =>
        simp only [beq_self_eq_true, ↓reduceIte, List.getD, List.getElem?_cons_zero,
          Option.getD_some]
        exact eq_of_beq hac
      | succ k' =>
        simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel]
        rw [nthOccAux_shift, Nat.add_comm 1 _]
        simp only [List.length_cons] at hk
        simpa [List.getD] using ih k' (by omega)
    · simp only [hac, Bool.false_eq_true, ↓reduceIte] at hk ⊢
      rw [nthOccAux_shift, Nat.add_comm 1 _]
      simpa [List.getD] using ih k hk

theorem rankBefore_nthOcc (L : List UInt8) (c : UInt8) (k : Nat)
    (hk : k < (L.filter (fun b => b == c)).length) :
    rankBefore L c (nthOcc L c k) = k := by
  unfold nthOcc rankBefore
  induction L generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    simp only [nthOccAux]
    simp only [List.filter_cons] at hk
    cases hac : (a == c)
    · simp only [hac, Bool.false_eq_true, ↓reduceIte] at hk ⊢
      rw [nthOccAux_shift, Nat.add_comm 1 _, List.take_succ_cons, List.filter_cons, hac]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih k hk
    · simp only [hac, ↓reduceIte] at hk ⊢
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel]
        rw [nthOccAux_shift, Nat.add_comm 1 _, List.take_succ_cons, List.filter_cons, hac]
        simp only [↓reduceIte, List.length_cons]
        simp only [List.length_cons] at hk
        rw [ih k' (by omega)]

theorem nthOcc_rankBefore (L : List UInt8) (r : Nat) (hr : r < L.length) :
    nthOcc L (L.getD r 0) (rankBefore L (L.getD r 0) r) = r := by
  unfold nthOcc rankBefore
  induction L generalizing r with
  | nil => simp at hr
  | cons a t ih =>
    cases r with
    | zero =>
      simp [nthOccAux, List.getD]
    | succ r' =>
      simp only [List.length_cons] at hr
      simp only [List.getD, List.getElem?_cons_succ, List.take_succ_cons, List.filter_cons]
      have hih := ih r' (by omega)
      simp only [List.getD] at hih
      cases hac : (a == t[r']?.getD 0)
      · simp only [hac, Bool.false_eq_true, ↓reduceIte, nthOccAux]
        rw [nthOccAux_shift, hih]
        omega
      · simp only [hac, ↓reduceIte, List.length_cons, nthOccAux, Nat.succ_ne_zero,
          beq_iff_eq, Nat.add_sub_cancel]
        rw [nthOccAux_shift, hih]
        omega

private theorem countLt_perm {L1 L2 : List UInt8} (h : L1.Perm L2) (c : UInt8) :
    countLt L1 c = countLt L2 c :=
  (h.filter (fun b => decide (b < c))).length_eq

private theorem countEq_perm {L1 L2 : List UInt8} (h : L1.Perm L2) (c : UInt8) :
    (L1.filter (fun b => b == c)).length = (L2.filter (fun b => b == c)).length :=
  (h.filter (fun b => b == c)).length_eq

theorem lfMap_lt (L : List UInt8) {r : Nat} (hr : r < L.length) :
    lfMap L r < L.length := by
  unfold lfMap
  dsimp only
  have hrank : rankBefore L (L.getD r 0) r < (L.filter (fun b => b == L.getD r 0)).length :=
    rank_lt_filter_length (fun b => b == L.getD r 0) L r 0 hr (by simp)
  have hF_perm : (sortBytes L).Perm L := perm_sortBytes L
  have hpart := pairwise_partition_by_key id (sortBytes L) (L.getD r 0) (pairwise_sortBytes L)
  have hlen : (sortBytes L).length =
      ((sortBytes L).filter (fun b => decide (b < L.getD r 0))).length +
      ((sortBytes L).filter (fun b => b == L.getD r 0)).length +
      ((sortBytes L).filter (fun b => decide (L.getD r 0 < b))).length := by
    have htmp := congrArg List.length hpart
    simpa [List.length_append, Nat.add_assoc] using htmp
  have hF_len : (sortBytes L).length = L.length := hF_perm.length_eq
  have hlt_eq : ((sortBytes L).filter (fun b => decide (b < L.getD r 0))).length = countLt L (L.getD r 0) :=
    countLt_perm hF_perm (L.getD r 0)
  have heq_eq : ((sortBytes L).filter (fun b => b == L.getD r 0)).length =
      (L.filter (fun b => b == L.getD r 0)).length := countEq_perm hF_perm (L.getD r 0)
  omega

theorem sortBytes_getD_bucket (L : List UInt8) (c : UInt8) (k : Nat)
    (hk : k < (L.filter (fun b => b == c)).length) :
    (sortBytes L).getD (countLt L c + k) 0 = c := by
  have hF_perm : (sortBytes L).Perm L := perm_sortBytes L
  have hpart := pairwise_partition_by_key id (sortBytes L) c (pairwise_sortBytes L)
  have hlt_eq : ((sortBytes L).filter (fun b => decide (b < c))).length = countLt L c :=
    countLt_perm hF_perm c
  have heq_eq : ((sortBytes L).filter (fun b => b == c)).length =
      (L.filter (fun b => b == c)).length := countEq_perm hF_perm c
  let A := (sortBytes L).filter (fun b => decide (b < c))
  let B := (sortBytes L).filter (fun b => b == c)
  let C := (sortBytes L).filter (fun b => decide (c < b))
  have hget : (sortBytes L).getD (countLt L c + k) 0 = B.getD k 0 := by
    have h1 := congrArg (fun xs => xs.getD (countLt L c + k) 0) hpart
    change (sortBytes L).getD (countLt L c + k) 0 = ((A ++ B) ++ C).getD (countLt L c + k) 0 at h1
    rw [h1]
    rw [getD_append_left (A ++ B) C (countLt L c + k) 0 (by simp [List.length_append, A, B]; omega)]
    rw [getD_append_right A B (countLt L c + k) 0 (by simp [A]; omega)]
    have hsub : countLt L c + k - A.length = k := by simp [A]; omega
    rw [hsub]
  rw [hget]
  have hB_len : B.length = (L.filter (fun b => b == c)).length := heq_eq
  have hmem : B.getD k 0 ∈ B := getD_mem (by omega)
  have hpred := (List.mem_filter.mp hmem).2
  exact eq_of_beq hpred

theorem sortBytes_bucket_bounds (L : List UInt8) {i : Nat} (hi : i < L.length) :
    let c := (sortBytes L).getD i 0
    countLt L c ≤ i ∧ i < countLt L c + (L.filter (fun b => b == c)).length := by
  dsimp only
  have hF_perm : (sortBytes L).Perm L := perm_sortBytes L
  have hF_len : (sortBytes L).length = L.length := hF_perm.length_eq
  have hpart := pairwise_partition_by_key id (sortBytes L) ((sortBytes L).getD i 0) (pairwise_sortBytes L)
  have hlt_eq : ((sortBytes L).filter (fun b => decide (b < (sortBytes L).getD i 0))).length =
      countLt L ((sortBytes L).getD i 0) :=
    countLt_perm hF_perm ((sortBytes L).getD i 0)
  have heq_eq : ((sortBytes L).filter (fun b => b == (sortBytes L).getD i 0)).length =
      (L.filter (fun b => b == (sortBytes L).getD i 0)).length :=
    countEq_perm hF_perm ((sortBytes L).getD i 0)
  let A := (sortBytes L).filter (fun b => decide (b < (sortBytes L).getD i 0))
  let B := (sortBytes L).filter (fun b => b == (sortBytes L).getD i 0)
  let C := (sortBytes L).filter (fun b => decide ((sortBytes L).getD i 0 < b))
  have hpart' : sortBytes L = (A ++ B) ++ C := hpart
  constructor
  · by_cases hle : countLt L ((sortBytes L).getD i 0) ≤ i
    · exact hle
    · exfalso
      have hA_len : A.length = countLt L ((sortBytes L).getD i 0) := hlt_eq
      have hiA : i < A.length := by omega
      have hget : (sortBytes L).getD i 0 = A.getD i 0 := by
        have h1 := congrArg (fun xs => xs.getD i 0) hpart'
        rw [h1]
        rw [getD_append_left (A ++ B) C i 0 (by simp [List.length_append]; omega)]
        rw [getD_append_left A B i 0 hiA]
      have hmem : A.getD i 0 ∈ A := getD_mem hiA
      have hpred : A.getD i 0 < (sortBytes L).getD i 0 := by
        have := (List.mem_filter.mp hmem).2
        simpa [A] using this
      rw [← hget] at hpred
      exact uint8_lt_irrefl _ hpred
  · by_cases hlt : i < countLt L ((sortBytes L).getD i 0) + (L.filter (fun b => b == (sortBytes L).getD i 0)).length
    · exact hlt
    · exfalso
      have hiAB : (A ++ B).length ≤ i := by
        simp only [List.length_append, A, B]
        omega
      have hget : (sortBytes L).getD i 0 = C.getD (i - (A ++ B).length) 0 := by
        have h1 := congrArg (fun xs => xs.getD i 0) hpart'
        rw [h1]
        rw [getD_append_right (A ++ B) C i 0 hiAB]
      have hlenC : (sortBytes L).length = (A ++ B).length + C.length := by
        have h1 := congrArg List.length hpart'
        simpa [List.length_append, Nat.add_assoc] using h1
      have hmem : C.getD (i - (A ++ B).length) 0 ∈ C := getD_mem (by omega)
      have hpred : (sortBytes L).getD i 0 < C.getD (i - (A ++ B).length) 0 := by
        have := (List.mem_filter.mp hmem).2
        simpa [C] using this
      rw [← hget] at hpred
      exact uint8_lt_irrefl _ hpred

/-- **Left Inverse (`FL ∘ LF = id`)**:
    For every byte list `L` and every valid index `r < L.length`, `flMap L (lfMap L r) = r`. -/
theorem flMap_lfMap (L : List UInt8) {r : Nat} (hr : r < L.length) :
    flMap L (lfMap L r) = r := by
  unfold flMap lfMap
  dsimp only
  have hk : rankBefore L (L.getD r 0) r < (L.filter (fun b => b == L.getD r 0)).length :=
    rank_lt_filter_length (fun b => b == L.getD r 0) L r 0 hr (by simp)
  have hc : (sortBytes L).getD (countLt L (L.getD r 0) + rankBefore L (L.getD r 0) r) 0 = L.getD r 0 :=
    sortBytes_getD_bucket L (L.getD r 0) (rankBefore L (L.getD r 0) r) hk
  rw [hc, Nat.add_sub_cancel_left]
  exact nthOcc_rankBefore L r hr

/-- **Right Inverse (`LF ∘ FL = id`)**:
    For every byte list `L` and every valid index `i < L.length`, `lfMap L (flMap L i) = i`. -/
theorem lfMap_flMap (L : List UInt8) {i : Nat} (hi : i < L.length) :
    lfMap L (flMap L i) = i := by
  unfold lfMap flMap
  dsimp only
  have ⟨hle, hlt⟩ := sortBytes_bucket_bounds L hi
  have hk : i - countLt L ((sortBytes L).getD i 0) <
      (L.filter (fun b => b == (sortBytes L).getD i 0)).length := by omega
  have hbyte : L.getD (nthOcc L ((sortBytes L).getD i 0) (i - countLt L ((sortBytes L).getD i 0))) 0 =
      (sortBytes L).getD i 0 := getD_nthOcc L _ _ hk
  have hrank : rankBefore L ((sortBytes L).getD i 0)
      (nthOcc L ((sortBytes L).getD i 0) (i - countLt L ((sortBytes L).getD i 0))) =
      i - countLt L ((sortBytes L).getD i 0) := rankBefore_nthOcc L _ _ hk
  rw [hbyte, hrank]
  omega

/-- `flMap L` maps `{0, ..., L.length - 1}` into `{0, ..., L.length - 1}`. -/
theorem flMap_lt (L : List UInt8) {i : Nat} (hi : i < L.length) :
    flMap L i < L.length := by
  unfold flMap
  dsimp only
  have ⟨hle, hlt⟩ := sortBytes_bucket_bounds L hi
  exact nthOcc_lt L ((sortBytes L).getD i 0) (i - countLt L ((sortBytes L).getD i 0)) (by omega)

/-- **LF-Mapping Bijection Theorem**:
    `lfMap L` is both injective and surjective on `{0, ..., L.length - 1}`. -/
theorem lfMap_injective (L : List UInt8) {r1 r2 : Nat}
    (hr1 : r1 < L.length) (hr2 : r2 < L.length) (heq : lfMap L r1 = lfMap L r2) :
    r1 = r2 := by
  have h1 := flMap_lfMap L hr1
  have h2 := flMap_lfMap L hr2
  rw [heq] at h1
  rw [← h1, h2]

theorem lfMap_surjective (L : List UInt8) {i : Nat} (hi : i < L.length) :
    ∃ r, r < L.length ∧ lfMap L r = i :=
  ⟨flMap L i, flMap_lt L hi, lfMap_flMap L hi⟩

theorem lfIter_lt (L : List UInt8) (t : Nat) {r : Nat} (hr : r < L.length) :
    lfIter L t r < L.length := by
  induction t generalizing r with
  | zero => exact hr
  | succ t ih => exact ih (lfMap_lt L hr)

/-! ## Section 5: Core BWT LF-Mapping Row-Shift Invariant -/

private theorem bwtMatrix_firstByte_pairwise {s : List UInt8} (hs : s.length > 0) :
    List.Pairwise (fun u v => (firstByte u).toNat ≤ (firstByte v).toNat) (bwtMatrix s) := by
  have hsorted := bwtMatrix_sorted s
  have hne : ∀ w ∈ bwtMatrix s, w ≠ [] := fun w hw => bwtMatrix_mem_ne_nil hs hw
  -- Generalize to any list with pairwise lexLe and all elements nonempty
  have hgen : ∀ (M : List (List UInt8)),
      List.Pairwise (fun u v => lexLe u v = true) M →
      (∀ w ∈ M, w ≠ []) →
      List.Pairwise (fun u v => (firstByte u).toNat ≤ (firstByte v).toNat) M := by
    intro M hM hMne
    induction M with
    | nil => exact List.Pairwise.nil
    | cons a as ih =>
      rw [List.pairwise_cons] at hM ⊢
      refine ⟨?_, ih hM.2 (fun w hw => hMne w (List.mem_cons_of_mem a hw))⟩
      intro b hb
      exact firstByte_le_of_lexLe (hMne a (List.mem_cons_self ..))
        (hMne b (List.mem_cons_of_mem a hb)) (hM.1 b hb)
  exact hgen (bwtMatrix s) hsorted hne

private theorem bwtFirstCol_eq_sortBytes_lastCol {s : List UInt8} (hs : s.length > 0) :
    bwtFirstCol (bwtMatrix s) = sortBytes (bwtLastCol (bwtMatrix s)) := by
  have hF_sorted : List.Pairwise (fun a b => a.toNat ≤ b.toNat) (bwtFirstCol (bwtMatrix s)) := by
    unfold bwtFirstCol
    rw [List.pairwise_map]
    exact bwtMatrix_firstByte_pairwise hs
  have hS_sorted := pairwise_sortBytes (bwtLastCol (bwtMatrix s))
  have hperm : (bwtFirstCol (bwtMatrix s)).Perm (sortBytes (bwtLastCol (bwtMatrix s))) :=
    (bwtLastCol_perm_bwtFirstCol s).symm.trans (perm_sortBytes _).symm
  exact pairwise_bytes_perm_eq hF_sorted hS_sorted hperm

private theorem filter_map_eq_map_filter {α β : Type} (f : α → β) (p : β → Bool) (q : α → Bool)
    (xs : List α) (hpq : ∀ x ∈ xs, p (f x) = q x) :
    (xs.map f).filter p = (xs.filter q).map f := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have ha : p (f a) = q a := hpq a (List.mem_cons_self ..)
    have hih := ih (fun x hx => hpq x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, List.filter_cons, ha]
    cases q a <;> simp [hih]

/-- **Bucket Identity (`F`-bucket = `rightShift` of `L`-bucket)**:
    For every non-empty byte sequence `s` and byte `c`, the sorted block of BWT
    matrix rows starting with `c` equals the image under `rightShift` of the block
    of rows ending with `c` (preserving relative order). -/
theorem bwtMatrix_filter_firstByte_eq {s : List UInt8} (hs : s.length > 0) (c : UInt8) :
    (bwtMatrix s).filter (fun w => firstByte w == c) =
    ((bwtMatrix s).filter (fun w => lastByte w == c)).map rightShift := by
  let M := bwtMatrix s
  let A := M.filter (fun w => firstByte w == c)
  let B := (M.filter (fun w => lastByte w == c)).map rightShift
  have hB_eq : (M.map rightShift).filter (fun w => firstByte w == c) = B := by
    apply filter_map_eq_map_filter
    intro w hw
    rw [firstByte_rightShift (bwtMatrix_mem_ne_nil hs hw)]
  have hperm : A.Perm B := by
    rw [← hB_eq]
    exact ((bwtMatrix_perm_rightShift s).symm.filter (fun w => firstByte w == c))
  have hA_sorted : List.Pairwise (fun u v => lexLe u v = true) A :=
    (bwtMatrix_sorted s).filter (fun w => firstByte w == c)
  have hB_sorted : List.Pairwise (fun u v => lexLe u v = true) B := by
    rw [List.pairwise_map]
    have hfilt : List.Pairwise (fun u v => lexLe u v = true)
        (M.filter (fun w => lastByte w == c)) :=
      (bwtMatrix_sorted s).filter (fun w => lastByte w == c)
    have hmem_all : ∀ w ∈ M.filter (fun w => lastByte w == c),
        w ≠ [] ∧ w.length = s.length ∧ lastByte w = c := by
      intro w hw
      have ⟨hwM, hwc⟩ := List.mem_filter.mp hw
      exact ⟨bwtMatrix_mem_ne_nil hs hwM, bwtMatrix_mem_length hwM, eq_of_beq hwc⟩
    -- Upgrade Pairwise using lexLe_rightShift_of_lastByte_eq
    have hgen : ∀ (xs : List (List UInt8)),
        List.Pairwise (fun u v => lexLe u v = true) xs →
        (∀ w ∈ xs, w ≠ [] ∧ w.length = s.length ∧ lastByte w = c) →
        List.Pairwise (fun u v => lexLe (rightShift u) (rightShift v) = true) xs := by
      intro xs hxs hall
      induction xs with
      | nil => exact List.Pairwise.nil
      | cons a as ih =>
        rw [List.pairwise_cons] at hxs ⊢
        refine ⟨?_, ih hxs.2 (fun w hw => hall w (List.mem_cons_of_mem a hw))⟩
        intro b hb
        have ⟨ha_ne, ha_len, ha_c⟩ := hall a (List.mem_cons_self ..)
        have ⟨hb_ne, hb_len, hb_c⟩ := hall b (List.mem_cons_of_mem a hb)
        rw [lexLe_rightShift_of_lastByte_eq ha_ne hb_ne (by omega) (by rw [ha_c, hb_c])]
        exact hxs.1 b hb
    exact hgen _ hfilt hmem_all
  exact pairwise_lexLe_perm_eq hA_sorted hB_sorted hperm

/-- **CORE THEOREM — BWT LF-Mapping Row-Shift Invariant**:
    For every non-empty byte sequence `s` (whether aperiodic, periodic, or constant)
    and every row `r < s.length`, stepping through `lfMap` moves from row `r` to a
    row whose cyclic rotation is the exact 1-byte `rightShift` of row `r`:
      `M[LF(r)] = rightShift (M[r])`. -/
theorem bwtMatrix_lfMap {s : List UInt8} (hs : s.length > 0) {r : Nat} (hr : r < s.length) :
    let M := bwtMatrix s
    let L := bwtLastCol M
    M.getD (lfMap L r) [] = rightShift (M.getD r []) := by
  let M := bwtMatrix s
  let L := bwtLastCol M
  have hM_len : M.length = s.length := bwtMatrix_length s
  have hL_len : L.length = s.length := by simp [L, bwtLastCol, hM_len]
  have hL_get : L.getD r 0 = lastByte (M.getD r []) := by
    simp only [L, bwtLastCol, List.getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega : r < M.length), Option.map_some, Option.getD_some]
  let c := L.getD r 0
  let k := rankBefore L c r
  -- Step 1: Partition M by firstByte around c
  have hpart := pairwise_partition_by_key firstByte M c (bwtMatrix_firstByte_pairwise hs)
  let A_lt := M.filter (fun w => decide (firstByte w < c))
  let A_eq := M.filter (fun w => firstByte w == c)
  let A_gt := M.filter (fun w => decide (c < firstByte w))
  -- Step 2: |A_lt| = countLt L c
  have hAlt_len : A_lt.length = countLt L c := by
    have h1 : A_lt.length = ((bwtFirstCol M).filter (fun b => decide (b < c))).length := by
      unfold A_lt bwtFirstCol
      rw [filter_map_eq_map_filter firstByte (fun b => decide (b < c))
          (fun w => decide (firstByte w < c)) M (fun _ _ => rfl)]
      simp
    rw [h1]
    exact countLt_perm (bwtLastCol_perm_bwtFirstCol s).symm c
  -- Step 3: k = rankBefore L c r equals rank in M by lastByte == c
  have hk_eq : k = ((M.take r).filter (fun w => lastByte w == c)).length := by
    unfold k rankBefore L bwtLastCol
    rw [← List.map_take]
    rw [filter_map_eq_map_filter lastByte (fun b => b == c) (fun w => lastByte w == c)
        (M.take r) (fun _ _ => rfl)]
    simp
  have hlast_r : (lastByte (M.getD r []) == c) = true := by
    rw [beq_iff_eq]
    exact hL_get.symm
  have hk_lt_last : k < (M.filter (fun w => lastByte w == c)).length := by
    rw [hk_eq]
    exact rank_lt_filter_length (fun w => lastByte w == c) M r [] (by omega) hlast_r
  -- Step 4: A_eq = (M.filter (lastByte == c)).map rightShift
  have hAeq_eq : A_eq = (M.filter (fun w => lastByte w == c)).map rightShift :=
    bwtMatrix_filter_firstByte_eq hs c
  have hk_lt_Aeq : k < A_eq.length := by
    rw [hAeq_eq, List.length_map]
    exact hk_lt_last
  -- Step 5: Index into M at lfMap L r = countLt L c + k
  have hM_get : M.getD (lfMap L r) [] = A_eq.getD k [] := by
    unfold lfMap
    change M.getD (countLt L c + k) [] = A_eq.getD k []
    have h1 := congrArg (fun xs => xs.getD (countLt L c + k) []) hpart
    change M.getD (countLt L c + k) [] = ((A_lt ++ A_eq) ++ A_gt).getD (countLt L c + k) [] at h1
    rw [h1]
    rw [getD_append_left (A_lt ++ A_eq) A_gt (countLt L c + k) []
        (by simp [List.length_append]; omega)]
    rw [getD_append_right A_lt A_eq (countLt L c + k) [] (by omega)]
    have hsub : countLt L c + k - A_lt.length = k := by omega
    rw [hsub]
  dsimp only
  change M.getD (lfMap L r) [] = rightShift (M.getD r [])
  rw [hM_get, hAeq_eq]
  -- Step 6: Extract k-th element of mapped filter
  have hmap_get : ((M.filter (fun w => lastByte w == c)).map rightShift).getD k [] =
      rightShift ((M.filter (fun w => lastByte w == c)).getD k []) := by
    simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hk_lt_last]
  rw [hmap_get, hk_eq]
  rw [filter_getD_rank (fun w => lastByte w == c) M r [] (by omega) hlast_r]

/-- Iterated BWT LF-mapping row-shift invariant:
    `t` steps of `lfMap` correspond to `t` steps of `rightShift` on the matrix row. -/
theorem bwtMatrix_lfIter {s : List UInt8} (hs : s.length > 0) (t : Nat) {r : Nat}
    (hr : r < s.length) :
    let M := bwtMatrix s
    let L := bwtLastCol M
    M.getD (lfIter L t r) [] = rightShiftIter t (M.getD r []) := by
  induction t generalizing r with
  | zero => rfl
  | succ t ih =>
    let M := bwtMatrix s
    let L := bwtLastCol M
    have hL_len : L.length = s.length := by simp [L, M, bwtLastCol, bwtMatrix_length]
    have hnext : lfMap L r < s.length := by
      rw [← hL_len]
      exact lfMap_lt L (by omega)
    simp only [lfIter, rightShiftIter]
    rw [ih hnext]
    rw [bwtMatrix_lfMap hs hr]

/-! ## Section 6: Inverse BWT Decoder, Master Roundtrip & Cycle Closure -/

/-- Backward LF-walk decoder collecting bytes from right to left. -/
def bwtDecodeLoop (L : List UInt8) : Nat → Nat → List UInt8 → List UInt8
  | 0, _, acc => acc
  | steps + 1, r, acc => bwtDecodeLoop L steps (lfMap L r) (L.getD r 0 :: acc)

/-- Inverse Burrows-Wheeler Transform decoder (uses ONLY `lastCol` and `primary`). -/
def bwtDecode (enc : BwtEncoded) : List UInt8 :=
  bwtDecodeLoop enc.lastCol enc.lastCol.length enc.primary []

private theorem getD_cons_drop {α : Type} (w : List α) (k : Nat) (d : α) (hk : k < w.length) :
    w.getD k d :: w.drop (k + 1) = w.drop k := by
  induction w generalizing k with
  | nil => simp at hk
  | cons a as ih =>
    cases k with
    | zero => simp [List.getD]
    | succ k' =>
      simp only [List.length_cons] at hk
      simp only [List.getD, List.getElem?_cons_succ, List.drop_succ_cons]
      exact ih k' (by omega)

private theorem bwtDecodeLoop_invariant {s w : List UInt8} (hs : s.length > 0)
    (hw_len : w.length = s.length) (steps : Nat) (hsteps : steps ≤ s.length)
    (r : Nat) (hr : r < s.length)
    (hrow : (bwtMatrix s).getD r [] = rightShiftIter (s.length - steps) w) :
    bwtDecodeLoop (bwtLastCol (bwtMatrix s)) steps r (w.drop steps) = w := by
  induction steps generalizing r with
  | zero =>
    simp [bwtDecodeLoop]
  | succ steps' ih =>
    let M := bwtMatrix s
    let L := bwtLastCol M
    have hM_len : M.length = s.length := bwtMatrix_length s
    have hL_len : L.length = s.length := by simp [L, bwtLastCol, hM_len]
    have hL_get : L.getD r 0 = lastByte (M.getD r []) := by
      simp only [L, bwtLastCol, List.getD, List.getElem?_map,
        List.getElem?_eq_getElem (by omega : r < M.length), Option.map_some, Option.getD_some]
    have hbyte : L.getD r 0 = w.getD steps' 0 := by
      rw [hL_get, hrow]
      rw [lastByte_rightShiftIter (by omega) (by omega)]
      congr 1
      omega
    have hacc : L.getD r 0 :: w.drop (steps' + 1) = w.drop steps' := by
      rw [hbyte]
      exact getD_cons_drop w steps' 0 (by omega)
    have hnext_r : lfMap L r < s.length := by
      rw [← hL_len]
      exact lfMap_lt L (by omega)
    have hnext_row : M.getD (lfMap L r) [] = rightShiftIter (s.length - steps') w := by
      rw [bwtMatrix_lfMap hs hr, hrow, rightShiftIter_succ_right]
      congr 1
      omega
    simp only [bwtDecodeLoop]
    rw [hacc]
    exact ih (by omega) (lfMap L r) hnext_r hnext_row

/-- **Cyclic-Rotation Recovery Theorem**:
    Starting `bwtDecodeLoop` at ANY row `r < s.length` of the BWT matrix recovers
    that exact cyclic rotation `(bwtMatrix s).getD r []`. -/
theorem bwtDecode_from_row {s : List UInt8} (hs : s.length > 0) {r : Nat} (hr : r < s.length) :
    bwtDecodeLoop (bwtLastCol (bwtMatrix s)) s.length r [] = (bwtMatrix s).getD r [] := by
  let M := bwtMatrix s
  let w := M.getD r []
  have hM_len : M.length = s.length := bwtMatrix_length s
  have hw_mem : w ∈ M := getD_mem (by omega)
  have hw_len : w.length = s.length := bwtMatrix_mem_length hw_mem
  have hdrop : w.drop s.length = [] := List.drop_eq_nil_of_le (by omega)
  have hinv := bwtDecodeLoop_invariant hs hw_len s.length (Nat.le_refl _) r hr
    (by simp [rightShiftIter, w, M])
  rw [hdrop] at hinv
  exact hinv

/-- **MASTER THEOREM 1 — Exact BWT Inverse Roundtrip Bijection**:
    For EVERY finite byte sequence `s : List UInt8` (empty, singleton, aperiodic,
    periodic, constant, or arbitrary binary), `bwtDecode (bwtEncode s) = s`. -/
theorem bwt_decode_encode_exact (s : List UInt8) :
    bwtDecode (bwtEncode s) = s := by
  cases hs : s.length with
  | zero =>
    have hnil : s = [] := List.eq_nil_of_length_eq_zero hs
    subst hnil
    rfl
  | succ m =>
    have hpos : s.length > 0 := by omega
    unfold bwtDecode bwtEncode
    have hL_len : (bwtLastCol (bwtMatrix s)).length = s.length := by
      simp [bwtLastCol, bwtMatrix_length]
    simp only [hL_len]
    have hprim : findIndexOf s (bwtMatrix s) < s.length :=
      bwtEncode_primary_lt hpos
    have hrec := bwtDecode_from_row hpos hprim
    rw [hrec]
    exact bwtMatrix_getD_primary hpos

/-- **MASTER THEOREM 2 — BWT Encoder Injectivity**:
    Distinct byte sequences never produce the same `(lastCol, primary)` BWT encoding. -/
theorem bwt_encode_injective {s1 s2 : List UInt8} (h : bwtEncode s1 = bwtEncode s2) :
    s1 = s2 := by
  have h1 := bwt_decode_encode_exact s1
  have h2 := bwt_decode_encode_exact s2
  rw [h] at h1
  rw [← h1, h2]

/-- **Forward FL-Walk Decoder**:
    Recovers bytes left-to-right using `F = sortBytes L` and `flMap L`. -/
def bwtDecodeForwardLoop (L F : List UInt8) : Nat → Nat → List UInt8
  | 0, _ => []
  | steps + 1, r => F.getD r 0 :: bwtDecodeForwardLoop L F steps (flMap L r)

def bwtDecodeForward (enc : BwtEncoded) : List UInt8 :=
  bwtDecodeForwardLoop enc.lastCol (sortBytes enc.lastCol) enc.lastCol.length enc.primary

/-- Row-shift property for the inverse `flMap`:
    `rightShift (M[flMap L i]) = M[i]`. -/
theorem bwtMatrix_flMap {s : List UInt8} (hs : s.length > 0) {i : Nat} (hi : i < s.length) :
    let M := bwtMatrix s
    let L := bwtLastCol M
    rightShift (M.getD (flMap L i) []) = M.getD i [] := by
  dsimp only
  have hL_len : (bwtLastCol (bwtMatrix s)).length = s.length := by
    simp [bwtLastCol, bwtMatrix_length]
  have hfl_lt : flMap (bwtLastCol (bwtMatrix s)) i < s.length := by
    rw [← hL_len]
    exact flMap_lt (bwtLastCol (bwtMatrix s)) (by omega)
  have h1 : (bwtMatrix s).getD (lfMap (bwtLastCol (bwtMatrix s)) (flMap (bwtLastCol (bwtMatrix s)) i)) [] =
      rightShift ((bwtMatrix s).getD (flMap (bwtLastCol (bwtMatrix s)) i) []) :=
    bwtMatrix_lfMap hs hfl_lt
  rw [lfMap_flMap (bwtLastCol (bwtMatrix s)) (by omega)] at h1
  exact h1.symm

private theorem firstByte_eq_getD {w : List UInt8} (hw : w.length > 0) :
    firstByte w = w.getD 0 0 := by
  cases w with
  | nil => simp at hw
  | cons a _ => rfl

/-- **MASTER THEOREM 3 — Forward FL-Decoder Exact Soundness**:
    Walking forward via `flMap` and reading from `F = sortBytes L` also recovers
    every byte sequence `s : List UInt8` exactly left-to-right. -/
theorem bwt_forward_decode_via_fl (s : List UInt8) :
    bwtDecodeForward (bwtEncode s) = s := by
  cases hs : s.length with
  | zero =>
    have hnil : s = [] := List.eq_nil_of_length_eq_zero hs
    subst hnil
    rfl
  | succ m =>
    have hpos : s.length > 0 := by omega
    let M := bwtMatrix s
    let L := bwtLastCol M
    let F := sortBytes L
    have hM_len : M.length = s.length := bwtMatrix_length s
    have hL_len : L.length = s.length := by simp [L, bwtLastCol, hM_len]
    have hF_eq : F = bwtFirstCol M := (bwtFirstCol_eq_sortBytes_lastCol hpos).symm
    -- Step-by-step invariant: for any `steps ≤ s.length`, `r < s.length`,
    -- `bwtDecodeForwardLoop L F steps r` equals the first `steps` bytes of `M.getD r []`.
    have hloop : ∀ (steps : Nat), steps ≤ s.length → ∀ (r : Nat), r < s.length →
        bwtDecodeForwardLoop L F steps r = (M.getD r []).take steps := by
      intro steps
      induction steps with
      | zero =>
        intro _ r _
        rfl
      | succ steps' ih =>
        intro hsteps r hr
        simp only [bwtDecodeForwardLoop]
        have hF_get : F.getD r 0 = firstByte (M.getD r []) := by
          rw [hF_eq]
          simp only [bwtFirstCol, List.getD, List.getElem?_map,
            List.getElem?_eq_getElem (by omega : r < M.length), Option.map_some, Option.getD_some]
        have hfl_lt : flMap L r < s.length := by
          rw [← hL_len]
          exact flMap_lt L (by omega)
        rw [hF_get, ih (by omega) (flMap L r) hfl_lt]
        let u := M.getD (flMap L r) []
        let v := M.getD r []
        have hu_mem : u ∈ M := getD_mem (by omega)
        have hv_mem : v ∈ M := getD_mem (by omega)
        have hu_len : u.length = s.length := bwtMatrix_mem_length hu_mem
        have hv_len : v.length = s.length := bwtMatrix_mem_length hv_mem
        have hshift : rightShift u = v := bwtMatrix_flMap hpos hr
        -- Match head and tail of `v.take (steps' + 1)` using `rightShift u = v`
        have hv_ne : v ≠ [] := bwtMatrix_mem_ne_nil hpos hv_mem
        have hlen_lhs : (firstByte v :: u.take steps').length = steps' + 1 := by
          simp only [List.length_cons, List.length_take]
          omega
        have hlen_rhs : (v.take (steps' + 1)).length = steps' + 1 := by
          simp only [List.length_take]
          omega
        change firstByte v :: u.take steps' = v.take (steps' + 1)
        apply getD_eq_getD_iff (firstByte v :: u.take steps') (v.take (steps' + 1)) 0 (by omega)
        intro j hj
        rw [hlen_lhs] at hj
        cases j with
        | zero =>
          simp only [List.getD, List.getElem?_cons_zero, Option.getD_some,
            List.getElem?_take_of_lt (by omega : 0 < steps' + 1)]
          exact firstByte_eq_getD (by omega)
        | succ j' =>
          simp only [List.getD, List.getElem?_cons_succ,
            List.getElem?_take_of_lt (by omega : j' < steps'),
            List.getElem?_take_of_lt (by omega : j' + 1 < steps' + 1)]
          have hget_v : v.getD (j' + 1) 0 = u.getD j' 0 := by
            rw [← hshift, getD_rightShift (by omega) (by omega)]
            simp
          simpa [List.getD] using hget_v.symm
    unfold bwtDecodeForward bwtEncode
    change bwtDecodeForwardLoop L F L.length (findIndexOf s M) = s
    rw [hL_len, hloop s.length (Nat.le_refl _) (findIndexOf s M) (bwtEncode_primary_lt hpos)]
    have hprim_eq : M.getD (findIndexOf s M) [] = s := bwtMatrix_getD_primary hpos
    rw [hprim_eq]
    exact List.take_length

/-- **MASTER THEOREM 4 — Aperiodic Cycle Closure**:
    When all cyclic rotations of `s` are distinct (`(bwtMatrix s).Nodup`, e.g., when
    `s` contains a unique sentinel byte or is a primitive word), `lfMap L` has
    exact period `s.length` on every row `r < s.length`: `lfIter L s.length r = r`. -/
theorem bwt_cycle_closure_aperiodic {s : List UInt8} (hs : s.length > 0)
    (hnodup : (bwtMatrix s).Nodup) {r : Nat} (hr : r < s.length) :
    lfIter (bwtLastCol (bwtMatrix s)) s.length r = r := by
  let M := bwtMatrix s
  let L := bwtLastCol M
  have hM_len : M.length = s.length := bwtMatrix_length s
  have hL_len : L.length = s.length := by simp [L, bwtLastCol, hM_len]
  have hr' : lfIter L s.length r < s.length := by
    have htmp := lfIter_lt L s.length (by rw [hL_len]; exact hr)
    rw [hL_len] at htmp
    exact htmp
  have hrow : M.getD (lfIter L s.length r) [] = M.getD r [] := by
    have hit : M.getD (lfIter L s.length r) [] = rightShiftIter s.length (M.getD r []) :=
      bwtMatrix_lfIter hs s.length hr
    rw [hit]
    have hw_mem : M.getD r [] ∈ M := getD_mem (xs := M) (i := r) (d := []) (by omega)
    have hw_len : (M.getD r []).length = s.length := bwtMatrix_mem_length hw_mem
    rw [← hw_len]
    exact rightShiftIter_length_eq (M.getD r [])
  -- In a Nodup list, equal elements at two valid indices must have equal indices
  have hnodup_inj : ∀ (xs : List (List UInt8)), xs.Nodup →
      ∀ (i j : Nat), i < xs.length → j < xs.length →
      xs.getD i [] = xs.getD j [] → i = j := by
    intro xs hnd
    induction xs with
    | nil => intro i _ hi; simp at hi
    | cons a as ih =>
      rw [List.nodup_cons] at hnd
      intro i j hi hj hij
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j' =>
          simp only [List.length_cons] at hj
          simp only [List.getD, List.getElem?_cons_zero, Option.getD_some,
            List.getElem?_cons_succ] at hij
          have hmem : as.getD j' [] ∈ as := getD_mem (by omega)
          simp only [List.getD] at hmem
          rw [← hij] at hmem
          exact absurd hmem hnd.1
      | succ i' =>
        cases j with
        | zero =>
          simp only [List.length_cons] at hi
          simp only [List.getD, List.getElem?_cons_zero, Option.getD_some,
            List.getElem?_cons_succ] at hij
          have hmem : as.getD i' [] ∈ as := getD_mem (by omega)
          simp only [List.getD] at hmem
          rw [hij] at hmem
          exact absurd hmem hnd.1
        | succ j' =>
          simp only [List.length_cons] at hi hj
          simp only [List.getD, List.getElem?_cons_succ] at hij
          congr 1
          exact ih hnd.2 i' j' (by omega) (by omega) hij
  exact hnodup_inj M hnodup (lfIter L s.length r) r (by rw [hM_len]; exact hr') (by rw [hM_len]; exact hr) hrow

/-! ## Section 7: Concrete Executable Witnesses (`rfl` / `decide`) -/

/-- Classic BWT witness: `"banana$"` (`[98, 97, 110, 97, 110, 97, 36]`). -/
def wBanana : List UInt8 := [98, 97, 110, 97, 110, 97, 36]

/-- Classic BWT witness: `"abracadabra"`. -/
def wAbracadabra : List UInt8 := [97, 98, 114, 97, 99, 97, 100, 97, 98, 114, 97]

/-- Classic BWT witness: `"mississippi"`. -/
def wMississippi : List UInt8 := [109, 105, 115, 115, 105, 115, 115, 105, 112, 112, 105]

/-- Periodic byte sequence `"abab"` (period 2, length 4). -/
def wAbab : List UInt8 := [97, 98, 97, 98]

/-- Constant byte sequence `"aaaa"`. -/
def wAaaa : List UInt8 := [97, 97, 97, 97]

/-- Full binary edge-case sequence with `0x00` and `0xFF`. -/
def wBinary : List UInt8 := [0, 255, 128, 0, 255, 1]

/-- Singleton byte sequence `[42]`. -/
def wSingle : List UInt8 := [42]

theorem witness_banana_encode :
    bwtEncode wBanana = { lastCol := [97, 110, 110, 98, 36, 97, 97], primary := 4 } := by
  decide

theorem witness_banana_roundtrip :
    bwtDecode (bwtEncode wBanana) = wBanana := by
  rfl

theorem witness_banana_forward_roundtrip :
    bwtDecodeForward (bwtEncode wBanana) = wBanana := by
  rfl

theorem witness_banana_lf_fl_table :
    (List.range 7).map (fun r => flMap (bwtEncode wBanana).lastCol (lfMap (bwtEncode wBanana).lastCol r)) =
    [0, 1, 2, 3, 4, 5, 6] := by
  decide

theorem witness_banana_single_cycle :
    lfIter (bwtEncode wBanana).lastCol 7 4 = 4 ∧
    (List.range 6).all (fun t => lfIter (bwtEncode wBanana).lastCol (t + 1) 4 != 4) = true := by
  decide

theorem witness_abracadabra_roundtrip :
    bwtDecode (bwtEncode wAbracadabra) = wAbracadabra ∧
    bwtDecodeForward (bwtEncode wAbracadabra) = wAbracadabra := by
  decide

theorem witness_mississippi_roundtrip :
    bwtDecode (bwtEncode wMississippi) = wMississippi ∧
    bwtDecodeForward (bwtEncode wMississippi) = wMississippi := by
  decide

theorem witness_periodic_abab_roundtrip :
    bwtDecode (bwtEncode wAbab) = wAbab ∧
    bwtDecodeForward (bwtEncode wAbab) = wAbab := by
  decide

theorem witness_constant_aaaa_roundtrip :
    bwtDecode (bwtEncode wAaaa) = wAaaa ∧
    bwtDecodeForward (bwtEncode wAaaa) = wAaaa := by
  decide

theorem witness_binary_00_ff_roundtrip :
    bwtDecode (bwtEncode wBinary) = wBinary ∧
    bwtDecodeForward (bwtEncode wBinary) = wBinary := by
  decide

theorem witness_singleton_and_empty_roundtrip :
    bwtDecode (bwtEncode wSingle) = wSingle ∧
    bwtDecode (bwtEncode []) = [] := by
  decide

/-! ## Section 8: Negative Counterexample & Precondition Refutation Theorems -/

/-- Negative Counterexample 1: Wrong `primary` index recovers a shifted rotation,
    failing exact original sequence recovery. -/
theorem neg_wrong_primary_fails_recovery :
    let enc := bwtEncode wBanana
    let badEnc : BwtEncoded := { lastCol := enc.lastCol, primary := 0 }
    badEnc.primary ≠ enc.primary ∧ bwtDecode badEnc ≠ wBanana := by
  decide

/-- Negative Counterexample 2: Corrupting a single byte in `lastCol` breaks
    BWT roundtrip recovery. -/
theorem neg_corrupted_lastCol_breaks_roundtrip :
    let enc := bwtEncode wBanana
    let corrupted : BwtEncoded :=
      { lastCol := [98, 110, 110, 98, 36, 97, 97], primary := enc.primary }
    corrupted.lastCol.length = enc.lastCol.length ∧ bwtDecode corrupted ≠ wBanana := by
  decide

/-- Defective LF-mapping with an off-by-one C-table (`countLt + 1`). -/
def buggyLfOffByOne (L : List UInt8) (r : Nat) : Nat :=
  let c := L.getD r 0
  (countLt L c + 1) + rankBefore L c r

/-- Negative Counterexample 3: Off-by-one `C`-table violates in-bounds bijectivity
    of `LF` (maps a valid row out of range `≥ L.length`). -/
theorem neg_wrong_c_table_breaks_lf_bounds :
    let L := (bwtEncode wBanana).lastCol
    ∃ r, r < L.length ∧ buggyLfOffByOne L r ≥ L.length := by
  refine ⟨2, by decide, by decide⟩

/-- Defective LF-mapping using reverse rank (counting occurrences *after* `r`
    instead of *before* `r`), violating equal-byte stability. -/
def buggyLfReverseRank (L : List UInt8) (r : Nat) : Nat :=
  let c := L.getD r 0
  let rankAfter := ((L.drop (r + 1)).filter (fun b => b == c)).length
  countLt L c + rankAfter

/-- Negative Counterexample 4: Reversing equal-byte rank order breaks the core
    BWT row-shift invariant `M[LF(r)] = rightShift(M[r])`. -/
theorem neg_reversed_rank_breaks_lf_invariant :
    let M := bwtMatrix wBanana
    let L := bwtLastCol M
    ∃ r, r < wBanana.length ∧
      M.getD (buggyLfReverseRank L r) [] ≠ rightShift (M.getD r []) := by
  refine ⟨1, by decide, by decide⟩

/-- Negative Counterexample 5: On the periodic string `"abab"`, `LF` splits into
    2 disjoint cycles of length 2 (`lfIter L 2 0 = 0` with `2 < 4`), proving that
    aperiodicity (`Nodup`) is necessary for a single `n`-cycle even though
    `bwtDecode (bwtEncode wAbab) = wAbab` still holds! -/
theorem neg_periodic_string_lf_not_single_cycle :
    let L := (bwtEncode wAbab).lastCol
    wAbab.length = 4 ∧
    lfIter L 2 0 = 0 ∧
    lfIter L 2 1 = 1 ∧
    bwtDecode (bwtEncode wAbab) = wAbab := by
  decide

/-- Negative Counterexample 6: Using an unsorted permutation of rotations
    (`allRotations wBanana`) breaks the LF-mapping row-shift invariant. -/
theorem neg_unsorted_matrix_breaks_lf :
    let M := allRotations wBanana
    let L := bwtLastCol M
    ∃ r, r < wBanana.length ∧
      M.getD (lfMap L r) [] ≠ rightShift (M.getD r []) := by
  refine ⟨0, by decide, by decide⟩

end ZedVerify.BurrowsWheelerInverseBijectionSound
