/-
  Zero-Trust Lean 4.36 Proof: Codex T11 / T12 — Widened 128-Bit Signed Window Boundary
  Arithmetic (Overflow-Free Across Full Int64 Range) & O(B log B) Sorted Bucket Merge
  Equivalence to Unsorted Fold
  Repository: ZedPL/zedc
  Module: verify/lean/CodexT11T12WindowAggInt128NoOverflowSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formalization with ZERO `sorry`, ZERO `axiom`, ZERO `admit`,
  ZERO `sorryAx`, and ZERO `native_decide`.

  Contents:
    Part 1 — Signed 64-bit / 128-bit Range Model & Overflow-Free Widened Arithmetic
    Part 2 — Widened 128-bit Tumbling/Sliding Window Boundaries & Watermark Exactness
    Part 3 — O(B log B) Merge Sort + Sorted Bucket Coalescing Matches Unsorted Fold
    Part 4 — End-to-End Composition (128-bit Windowing + O(B log B) Sorted Bucket Merge)
    Part 5 — Fail-Closed Negative-Control Theorems (64-bit Wrap Bugs & Unsorted Coalesce)
    Part 6 — Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
-/

namespace CodexT11T12WindowAggInt128NoOverflowSound

/-! ## Part 1: Signed 64-Bit & 128-Bit Integer Bounds and Overflow-Free Arithmetic -/

abbrev INT64_MIN : Int := -9223372036854775808
abbrev INT64_MAX : Int := 9223372036854775807

abbrev INT128_MIN : Int := -170141183460469231731687303715884105728
abbrev INT128_MAX : Int := 170141183460469231731687303715884105727

abbrev TWO64 : Int := 18446744073709551616

/-- Membership in signed 64-bit two's-complement range `[INT64_MIN, INT64_MAX]`. -/
abbrev InI64 (x : Int) : Prop := INT64_MIN ≤ x ∧ x ≤ INT64_MAX

/-- Membership in signed 128-bit two's-complement range `[INT128_MIN, INT128_MAX]`. -/
abbrev InI128 (x : Int) : Prop := INT128_MIN ≤ x ∧ x ≤ INT128_MAX

/-- Two's-complement 64-bit wrapping arithmetic (used in negative controls). -/
def wrapI64 (x : Int) : Int :=
  ((x - INT64_MIN) % TWO64) + INT64_MIN

/-- Widened 128-bit clamping back to `[INT64_MIN, INT64_MAX]`. -/
def clampI128ToI64 (v : Int) : Int :=
  if v < INT64_MIN then INT64_MIN
  else if v > INT64_MAX then INT64_MAX
  else v

theorem inI64_implies_inI128 {x : Int} (hx : InI64 x) : InI128 x := by
  dsimp only [InI64, InI128, INT64_MIN, INT64_MAX, INT128_MIN, INT128_MAX] at *
  omega

theorem clampI128ToI64_in_i64 (v : Int) : InI64 (clampI128ToI64 v) := by
  unfold clampI128ToI64
  dsimp only [InI64, INT64_MIN, INT64_MAX]
  split
  · omega
  · split <;> omega

theorem clampI128ToI64_mono {a b : Int} (h : a ≤ b) :
    clampI128ToI64 a ≤ clampI128ToI64 b := by
  unfold clampI128ToI64
  dsimp only [INT64_MIN, INT64_MAX]
  split <;> split <;> first | omega | (split <;> omega)

theorem clampI128ToI64_exact {v : Int} (hv : InI64 v) : clampI128ToI64 v = v := by
  unfold clampI128ToI64
  dsimp only [InI64, INT64_MIN, INT64_MAX] at *
  split
  · omega
  · split <;> omega

/-- Theorem 1: Any signed 64-bit sum, difference, or product fits strictly inside signed 128-bit
    range without overflow, including `INT64_MIN` and `INT64_MAX` extremes. -/
theorem i64_arith_fits_i128 {a b : Int} (ha : InI64 a) (hb : InI64 b) :
    InI128 (a + b) ∧ InI128 (a - b) ∧ InI128 (a * b) := by
  dsimp only [InI64, InI128, INT64_MIN, INT64_MAX, INT128_MIN, INT128_MAX] at *
  refine ⟨by omega, by omega, ?_⟩
  have hbound : a.natAbs ≤ 9223372036854775808 := by omega
  have hboundb : b.natAbs ≤ 9223372036854775808 := by omega
  have hmul_nat : (a * b).natAbs ≤ 9223372036854775808 * 9223372036854775808 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hbound hboundb
  omega

/-! ## Part 2: Widened 128-Bit Window Boundaries & Watermark Arithmetic (T11) -/

/-- Euclidean floor remainder `ts % step` in `[0, step)` for `step > 0`. -/
def floorRemI128 (ts step : Int) : Int :=
  ts % step

/-- Concrete 128-bit widened window boundary record paired with clamped 64-bit endpoints. -/
structure WindowBoundsI128 where
  start128 : Int
  end128 : Int
  startI64 : Int
  endI64 : Int
deriving DecidableEq, Repr

/-- Tumbling window boundary computation in widened 128-bit signed arithmetic. -/
def tumblingWindowI128 (ts wsize : Int) : WindowBoundsI128 :=
  let rem := floorRemI128 ts wsize
  let s128 := ts - rem
  let e128 := s128 + wsize
  { start128 := s128
    end128 := e128
    startI64 := clampI128ToI64 s128
    endI64 := clampI128ToI64 e128 }

/-- Sliding window k-th covering window boundary (stepping backward by `k * slide`). -/
def slidingWindowStepI128 (ts wsize slide : Int) (k : Nat) : WindowBoundsI128 :=
  let anchor := ts - floorRemI128 ts slide
  let s128 := anchor - (Int.ofNat k) * slide
  let e128 := s128 + wsize
  { start128 := s128
    end128 := e128
    startI64 := clampI128ToI64 s128
    endI64 := clampI128ToI64 e128 }

/-- Widened 128-bit watermark lateness predicate: `end128 ≤ watermark - allowedLateness`. -/
def isLateI128 (wb : WindowBoundsI128) (watermark allowedLateness : Int) : Bool :=
  decide (wb.end128 ≤ watermark - allowedLateness)

theorem floorRemI128_bounds {ts step : Int} (hs : 0 < step) :
    0 ≤ floorRemI128 ts step ∧ floorRemI128 ts step < step := by
  unfold floorRemI128
  exact ⟨Int.emod_nonneg ts (by omega), Int.emod_lt_of_pos ts hs⟩

theorem floorRemI128_sub_dvd {ts step : Int} :
    (ts - floorRemI128 ts step) % step = 0 := by
  unfold floorRemI128
  have hdiv : step * (ts / step) + ts % step = ts := Int.mul_ediv_add_emod ts step
  have hsub : ts - ts % step = step * (ts / step) := by omega
  rw [hsub, Int.mul_emod_right]

/-- Theorem 2: Widened 128-bit tumbling window boundary arithmetic is completely overflow-free
    across the entire signed 64-bit range (including `INT64_MIN` and `INT64_MAX`), preserves
    half-open containment `start128 ≤ ts < end128`, exact width `wsize`, grid alignment,
    and valid ordered clamped 64-bit bounds. -/
theorem tumblingWindowI128_no_overflow {ts wsize : Int}
    (hts : InI64 ts) (hw64 : InI64 wsize) (hw : 0 < wsize) :
    let wb := tumblingWindowI128 ts wsize
    InI128 wb.start128 ∧
    InI128 wb.end128 ∧
    wb.start128 ≤ ts ∧
    ts < wb.end128 ∧
    wb.end128 - wb.start128 = wsize ∧
    wb.start128 % wsize = 0 ∧
    InI64 wb.startI64 ∧
    InI64 wb.endI64 ∧
    wb.startI64 ≤ wb.endI64 := by
  dsimp only [tumblingWindowI128]
  have hrem := floorRemI128_bounds (ts := ts) hw
  have hdvd := floorRemI128_sub_dvd (ts := ts) (step := wsize)
  have hclampS := clampI128ToI64_in_i64 (ts - floorRemI128 ts wsize)
  have hclampE := clampI128ToI64_in_i64 (ts - floorRemI128 ts wsize + wsize)
  have hmono : clampI128ToI64 (ts - floorRemI128 ts wsize) ≤
      clampI128ToI64 (ts - floorRemI128 ts wsize + wsize) :=
    clampI128ToI64_mono (by omega)
  dsimp only [InI64, InI128, INT64_MIN, INT64_MAX, INT128_MIN, INT128_MAX] at hts hw64 ⊢
  refine ⟨by omega, by omega, by omega, by omega, by omega, hdvd, hclampS, hclampE, hmono⟩

/-- Theorem 3: Widened 128-bit sliding window step arithmetic is overflow-free for every
    covering window `k` (`k * slide < wsize`) across the entire signed 64-bit range. -/
theorem slidingWindowStepI128_no_overflow {ts wsize slide : Int} {k : Nat}
    (hts : InI64 ts) (hw64 : InI64 wsize) (hs64 : InI64 slide)
    (hw : 0 < wsize) (hs : 0 < slide) (hk : (Int.ofNat k) * slide < wsize) :
    let wb := slidingWindowStepI128 ts wsize slide k
    InI128 wb.start128 ∧
    InI128 wb.end128 ∧
    wb.start128 ≤ ts ∧
    wb.end128 - wb.start128 = wsize ∧
    InI64 wb.startI64 ∧
    InI64 wb.endI64 ∧
    wb.startI64 ≤ wb.endI64 := by
  dsimp only [slidingWindowStepI128]
  have hrem := floorRemI128_bounds (ts := ts) hs
  have hk_nonneg : 0 ≤ (Int.ofNat k) * slide := Int.mul_nonneg (Int.natCast_nonneg k) (by omega)
  have hclampS := clampI128ToI64_in_i64 (ts - floorRemI128 ts slide - ↑k * slide)
  have hclampE := clampI128ToI64_in_i64 (ts - floorRemI128 ts slide - ↑k * slide + wsize)
  have hmono : clampI128ToI64 (ts - floorRemI128 ts slide - ↑k * slide) ≤
      clampI128ToI64 (ts - floorRemI128 ts slide - ↑k * slide + wsize) :=
    clampI128ToI64_mono (by omega)
  dsimp only [InI64, InI128, INT64_MIN, INT64_MAX, INT128_MIN, INT128_MAX] at hts hw64 hs64 ⊢
  refine ⟨by omega, by omega, by omega, by omega, hclampS, hclampE, hmono⟩

/-- Theorem 4: Widened 128-bit watermark comparison is overflow-free across the entire
    signed 64-bit range and never spuriously drops an on-time event (`watermark ≤ ts`). -/
theorem watermarkI128_no_overflow_and_exact {ts wsize watermark lateness : Int}
    (hts : InI64 ts) (hw64 : InI64 wsize) (hwm : InI64 watermark) (hlat64 : InI64 lateness)
    (hw : 0 < wsize) (hlat : 0 ≤ lateness) :
    let wb := tumblingWindowI128 ts wsize
    InI128 wb.end128 ∧
    InI128 (watermark - lateness) ∧
    (watermark ≤ ts → isLateI128 wb watermark lateness = false) := by
  have htb := tumblingWindowI128_no_overflow hts hw64 hw
  have hsub := (i64_arith_fits_i128 hwm hlat64).2.1
  refine ⟨htb.2.1, hsub, ?_⟩
  intro hwm_le
  unfold isLateI128
  simp only [decide_eq_false_iff_not]
  have hlt : ts < (tumblingWindowI128 ts wsize).end128 := htb.2.2.2.1
  omega

/-! ## Part 3: O(B log B) Sorted Bucket Merge Matches Unsorted Fold (T12) -/

/-- Canonical window bucket key: `(startI64, endI64)`. -/
abbrev WinKey := Int × Int

/-- Strict lexicographic ordering on `WinKey`. -/
def keyLt (a b : WinKey) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2))

/-- Non-strict lexicographic ordering on `WinKey`. -/
def keyLe (a b : WinKey) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))

theorem keyLt_irrefl (a : WinKey) : keyLt a a = false := by
  unfold keyLt; simp

theorem keyLt_trans {a b c : WinKey} (hab : keyLt a b = true) (hbc : keyLt b c = true) :
    keyLt a c = true := by
  unfold keyLt at *; simp only [decide_eq_true_eq] at *; omega

theorem keyLe_refl (a : WinKey) : keyLe a a = true := by
  unfold keyLe; simp

theorem keyLe_trans {a b c : WinKey} (hab : keyLe a b = true) (hbc : keyLe b c = true) :
    keyLe a c = true := by
  unfold keyLe at *; simp only [decide_eq_true_eq] at *; omega

theorem keyLe_antisymm {a b : WinKey} (hab : keyLe a b = true) (hba : keyLe b a = true) :
    a = b := by
  unfold keyLe at *; simp only [decide_eq_true_eq] at *
  cases a; cases b; simp at *; omega

theorem keyLe_total_of_false {a b : WinKey} (h : keyLe a b = false) :
    keyLe b a = true := by
  unfold keyLe at *; simp only [decide_eq_false_iff_not, decide_eq_true_eq] at *; omega

theorem keyLe_of_keyLt {a b : WinKey} (h : keyLt a b = true) : keyLe a b = true := by
  unfold keyLt keyLe at *; simp only [decide_eq_true_eq] at *; omega

theorem keyLt_of_keyLe_ne {a b : WinKey} (hle : keyLe a b = true) (hne : a ≠ b) :
    keyLt a b = true := by
  unfold keyLt keyLe at *; simp only [decide_eq_true_eq] at *
  cases a; cases b; simp at *; omega

/-- Reference unsorted fold: sums all payloads matching `k` in arbitrary list order. -/
def unsortedFoldSum (xs : List (WinKey × Int)) (k : WinKey) : Int :=
  match xs with
  | [] => 0
  | (k', v) :: rest => (if k' = k then v else 0) + unsortedFoldSum rest k

theorem unsortedFoldSum_nil (k : WinKey) : unsortedFoldSum [] k = 0 := rfl

theorem unsortedFoldSum_append (xs ys : List (WinKey × Int)) (k : WinKey) :
    unsortedFoldSum (xs ++ ys) k = unsortedFoldSum xs k + unsortedFoldSum ys k := by
  induction xs with
  | nil => simp [unsortedFoldSum]
  | cons hd tl ih =>
    rcases hd with ⟨k', v⟩
    simp only [List.cons_append, unsortedFoldSum, ih]
    omega

theorem unsortedFoldSum_perm {xs ys : List (WinKey × Int)} (hp : List.Perm xs ys) (k : WinKey) :
    unsortedFoldSum xs k = unsortedFoldSum ys k := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    rcases x with ⟨k', v⟩
    simp only [unsortedFoldSum, ih]
  | swap x y l =>
    rcases x with ⟨k1, v1⟩
    rcases y with ⟨k2, v2⟩
    simp only [unsortedFoldSum]
    omega
  | trans _ _ ih1 ih2 =>
    exact ih1.trans ih2

/-- Merge two sorted bucket lists in `O(|xs| + |ys|)` time. -/
def mergeSorted : List (WinKey × Int) → List (WinKey × Int) → List (WinKey × Int)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if keyLe x.1 y.1 then
      x :: mergeSorted xs (y :: ys)
    else
      y :: mergeSorted (x :: xs) ys
termination_by xs ys => xs.length + ys.length

/-- Split a list into two halves by alternating elements (`O(B)` time, balanced split). -/
def splitHalf : List α → List α × List α
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
    let (l, r) := splitHalf rest
    (x :: l, y :: r)

theorem splitHalf_length_le (xs : List α) :
    (splitHalf xs).1.length ≤ xs.length ∧ (splitHalf xs).2.length ≤ xs.length := by
  match xs with
  | [] => simp [splitHalf]
  | [_] => simp [splitHalf]
  | _ :: _ :: rest =>
    have ih := splitHalf_length_le rest
    simp only [splitHalf, List.length_cons]
    omega

theorem splitHalf_length_lt {x y : α} (rest : List α) :
    (splitHalf (x :: y :: rest)).1.length < (x :: y :: rest).length ∧
    (splitHalf (x :: y :: rest)).2.length < (x :: y :: rest).length := by
  have ih := splitHalf_length_le rest
  simp only [splitHalf, List.length_cons]
  omega

theorem splitHalf_perm (xs : List α) :
    List.Perm ((splitHalf xs).1 ++ (splitHalf xs).2) xs := by
  match xs with
  | [] => simp [splitHalf]
  | [x] => simp [splitHalf]
  | x :: y :: rest =>
    have ih := splitHalf_perm rest
    simp only [splitHalf, List.cons_append]
    have h1 : List.Perm ((splitHalf rest).1 ++ y :: (splitHalf rest).2)
                        (y :: ((splitHalf rest).1 ++ (splitHalf rest).2)) :=
      List.perm_middle
    exact List.Perm.cons x (h1.trans (List.Perm.cons y ih))

/-- Genuine `O(B log B)` top-down merge sort on bucket lists. -/
def mergeSortBuckets (xs : List (WinKey × Int)) : List (WinKey × Int) :=
  match xs with
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    let halves := splitHalf (x :: y :: rest)
    mergeSorted (mergeSortBuckets halves.1) (mergeSortBuckets halves.2)
termination_by xs.length
decreasing_by all_goals (have hlt := splitHalf_length_lt (x := x) (y := y) rest; simp only [List.length_cons] at hlt ⊢; omega)

/-- Linear-time `O(B)` coalescing pass merging adjacent equal keys in a sorted bucket list. -/
def coalesceSorted : List (WinKey × Int) → List (WinKey × Int)
  | [] => []
  | [(k, v)] => [(k, v)]
  | (k1, v1) :: (k2, v2) :: rest =>
    if k1 = k2 then
      coalesceSorted ((k1, v1 + v2) :: rest)
    else
      (k1, v1) :: coalesceSorted ((k2, v2) :: rest)
termination_by xs => xs.length

/-- Complete `O(B log B)` sorted bucket merge pipeline: merge sort + linear coalescing. -/
def sortedBucketMerge (xs : List (WinKey × Int)) : List (WinKey × Int) :=
  coalesceSorted (mergeSortBuckets xs)

/-- Weakly sorted predicate (`keyLe` between every adjacent pair). -/
def WeaklySorted : List (WinKey × Int) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => keyLe a.1 b.1 = true ∧ WeaklySorted (b :: rest)

/-- Strictly sorted predicate (`keyLt` between every adjacent pair, guaranteeing unique keys). -/
def StrictlySorted : List (WinKey × Int) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => keyLt a.1 b.1 = true ∧ StrictlySorted (b :: rest)

theorem mergeSorted_perm (xs ys : List (WinKey × Int)) :
    List.Perm (mergeSorted xs ys) (xs ++ ys) := by
  match xs, ys with
  | [], ys => simp [mergeSorted]
  | x :: xs, [] => simp [mergeSorted]
  | x :: xs, y :: ys =>
    unfold mergeSorted
    split
    · exact List.Perm.cons x (mergeSorted_perm xs (y :: ys))
    · have ih := mergeSorted_perm (x :: xs) ys
      have hmid : List.Perm (y :: ((x :: xs) ++ ys)) ((x :: xs) ++ y :: ys) :=
        List.perm_middle.symm
      exact (List.Perm.cons y ih).trans hmid
termination_by xs.length + ys.length

/-- Theorem 5: `mergeSortBuckets` is an exact permutation of its input (zero lost or duplicated
    bucket entries). -/
theorem mergeSortBuckets_perm (xs : List (WinKey × Int)) :
    List.Perm (mergeSortBuckets xs) xs := by
  match xs with
  | [] => simp [mergeSortBuckets]
  | [x] => simp [mergeSortBuckets]
  | x :: y :: rest =>
    unfold mergeSortBuckets
    dsimp only
    have ih1 := mergeSortBuckets_perm (splitHalf (x :: y :: rest)).1
    have ih2 := mergeSortBuckets_perm (splitHalf (x :: y :: rest)).2
    have hm := mergeSorted_perm (mergeSortBuckets (splitHalf (x :: y :: rest)).1)
                                (mergeSortBuckets (splitHalf (x :: y :: rest)).2)
    have hsp := splitHalf_perm (x :: y :: rest)
    exact hm.trans ((ih1.append ih2).trans hsp)
termination_by xs.length
decreasing_by all_goals (have hlt := splitHalf_length_lt (x := x) (y := y) rest; simp only [List.length_cons] at hlt ⊢; omega)

theorem mergeSorted_head_le {xs ys : List (WinKey × Int)} {k : WinKey}
    (hx : ∀ a, xs.head? = some a → keyLe k a.1 = true)
    (hy : ∀ b, ys.head? = some b → keyLe k b.1 = true) :
    ∀ c, (mergeSorted xs ys).head? = some c → keyLe k c.1 = true := by
  match xs, ys with
  | [], ys => simpa [mergeSorted] using hy
  | x :: xs, [] => simpa [mergeSorted] using hx
  | x :: xs, y :: ys =>
    unfold mergeSorted
    split
    · intro c hc; simp at hc; rw [← hc]; exact hx x rfl
    · intro c hc; simp at hc; rw [← hc]; exact hy y rfl

theorem mergeSorted_sorted {xs ys : List (WinKey × Int)}
    (hxs : WeaklySorted xs) (hys : WeaklySorted ys) :
    WeaklySorted (mergeSorted xs ys) := by
  match xs, ys with
  | [], ys => simpa [mergeSorted] using hys
  | x :: xs, [] => simpa [mergeSorted] using hxs
  | x :: xs, y :: ys =>
    unfold mergeSorted
    split
    · rename_i hle
      have hrest : WeaklySorted (mergeSorted xs (y :: ys)) := by
        cases xs with
        | nil => simpa [mergeSorted] using hys
        | cons x2 xs2 => exact mergeSorted_sorted hxs.2 hys
      have hhd : ∀ c, (mergeSorted xs (y :: ys)).head? = some c → keyLe x.1 c.1 = true := by
        apply mergeSorted_head_le
        · intro a ha
          cases xs with
          | nil => simp at ha
          | cons x2 xs2 => simp at ha; rw [← ha]; exact hxs.1
        · intro b hb; simp at hb; rw [← hb]; exact hle
      cases hm : mergeSorted xs (y :: ys) with
      | nil => trivial
      | cons c cs =>
        refine ⟨hhd c (by simp [hm]), ?_⟩
        rw [← hm]; exact hrest
    · rename_i hnle
      have hle_yx : keyLe y.1 x.1 = true := by
        cases h : keyLe x.1 y.1 with
        | true => exact absurd h hnle
        | false => exact keyLe_total_of_false h
      have hrest : WeaklySorted (mergeSorted (x :: xs) ys) := by
        cases ys with
        | nil => simpa [mergeSorted] using hxs
        | cons y2 ys2 => exact mergeSorted_sorted hxs hys.2
      have hhd : ∀ c, (mergeSorted (x :: xs) ys).head? = some c → keyLe y.1 c.1 = true := by
        apply mergeSorted_head_le
        · intro a ha; simp at ha; rw [← ha]; exact hle_yx
        · intro b hb
          cases ys with
          | nil => simp at hb
          | cons y2 ys2 => simp at hb; rw [← hb]; exact hys.1
      cases hm : mergeSorted (x :: xs) ys with
      | nil => trivial
      | cons c cs =>
        refine ⟨hhd c (by simp [hm]), ?_⟩
        rw [← hm]; exact hrest
termination_by xs.length + ys.length

/-- Theorem 6: `mergeSortBuckets` produces a weakly sorted list of bucket entries. -/
theorem mergeSortBuckets_sorted (xs : List (WinKey × Int)) :
    WeaklySorted (mergeSortBuckets xs) := by
  match xs with
  | [] => simp [mergeSortBuckets, WeaklySorted]
  | [_] => simp [mergeSortBuckets, WeaklySorted]
  | x :: y :: rest =>
    unfold mergeSortBuckets
    dsimp only
    exact mergeSorted_sorted
      (mergeSortBuckets_sorted (splitHalf (x :: y :: rest)).1)
      (mergeSortBuckets_sorted (splitHalf (x :: y :: rest)).2)
termination_by xs.length
decreasing_by all_goals (have hlt := splitHalf_length_lt (x := x) (y := y) rest; simp only [List.length_cons] at hlt ⊢; omega)

theorem coalesceSorted_head_key :
    ∀ (xs : List (WinKey × Int)) (k : WinKey) (v : Int),
      xs.head? = some (k, v) →
      ∃ v', (coalesceSorted xs).head? = some (k, v') := by
  intro xs
  match xs with
  | [] => intro k v h; simp at h
  | [(k1, v1)] =>
    intro k v h; simp at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨v1, by simp [coalesceSorted]⟩
  | (k1, v1) :: (k2, v2) :: rest =>
    intro k v h; simp at h; rcases h with ⟨rfl, rfl⟩
    unfold coalesceSorted
    split
    · exact coalesceSorted_head_key ((k1, v1 + v2) :: rest) k1 (v1 + v2) rfl
    · exact ⟨v1, rfl⟩
termination_by xs => xs.length

theorem coalesceSorted_strictlySorted {xs : List (WinKey × Int)} (hs : WeaklySorted xs) :
    StrictlySorted (coalesceSorted xs) := by
  match xs with
  | [] => simp [coalesceSorted, StrictlySorted]
  | [(_, _)] => simp [coalesceSorted, StrictlySorted]
  | (k1, v1) :: (k2, v2) :: rest =>
    unfold coalesceSorted
    split
    · rename_i heq
      subst heq
      have hws' : WeaklySorted ((k1, v1 + v2) :: rest) := by
        cases rest with
        | nil => trivial
        | cons r rs => exact ⟨hs.2.1, hs.2.2⟩
      exact coalesceSorted_strictlySorted hws'
    · rename_i hne
      have hlt : keyLt k1 k2 = true := keyLt_of_keyLe_ne hs.1 hne
      have htail : StrictlySorted (coalesceSorted ((k2, v2) :: rest)) :=
        coalesceSorted_strictlySorted hs.2
      obtain ⟨v2', hhd⟩ := coalesceSorted_head_key ((k2, v2) :: rest) k2 v2 rfl
      cases hc : coalesceSorted ((k2, v2) :: rest) with
      | nil => simp [hc] at hhd
      | cons c cs =>
        simp [hc] at hhd
        rw [hhd]
        refine ⟨hlt, ?_⟩
        rw [← hhd, ← hc]; exact htail
termination_by xs.length

/-- Theorem 7: `sortedBucketMerge` always emits a strictly sorted bucket list with unique keys. -/
theorem sortedBucketMerge_strictlySorted (xs : List (WinKey × Int)) :
    StrictlySorted (sortedBucketMerge xs) :=
  coalesceSorted_strictlySorted (mergeSortBuckets_sorted xs)

theorem coalesceSorted_preserves_foldSum (xs : List (WinKey × Int)) (k : WinKey) :
    unsortedFoldSum (coalesceSorted xs) k = unsortedFoldSum xs k := by
  match xs with
  | [] => simp [coalesceSorted]
  | [(_, _)] => simp [coalesceSorted]
  | (k1, v1) :: (k2, v2) :: rest =>
    unfold coalesceSorted
    split
    · rename_i heq
      subst heq
      rw [coalesceSorted_preserves_foldSum ((k1, v1 + v2) :: rest) k]
      simp only [unsortedFoldSum]
      split <;> omega
    · simp only [unsortedFoldSum]
      rw [coalesceSorted_preserves_foldSum ((k2, v2) :: rest) k]
      simp only [unsortedFoldSum]
termination_by xs.length

/-- Lookup aggregate value for key `k` in a merged bucket list (0 if absent). -/
def lookupBucket (bs : List (WinKey × Int)) (k : WinKey) : Int :=
  match bs with
  | [] => 0
  | (k', v) :: rest => if k' = k then v else lookupBucket rest k

theorem strictlySorted_head_lt_mem {a : WinKey × Int} {rest : List (WinKey × Int)}
    (hs : StrictlySorted (a :: rest)) :
    ∀ x ∈ rest, keyLt a.1 x.1 = true := by
  induction rest generalizing a with
  | nil => intro x hx; cases hx
  | cons b bs ih =>
    intro x hx
    cases hx with
    | head => exact hs.1
    | tail _ hmem => exact keyLt_trans hs.1 (ih hs.2 x hmem)

theorem strictlySorted_foldSum_eq_zero_of_lt {bs : List (WinKey × Int)} {k : WinKey}
    (h : ∀ x ∈ bs, keyLt k x.1 = true) :
    unsortedFoldSum bs k = 0 := by
  induction bs with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨k', v⟩
    have hlt : keyLt k k' = true := h (k', v) List.mem_cons_self
    have hne : k' ≠ k := by
      intro heq; subst heq; rw [keyLt_irrefl] at hlt; cases hlt
    simp only [unsortedFoldSum, hne, ↓reduceIte]
    have hrest : ∀ x ∈ rest, keyLt k x.1 = true := fun x hx =>
      h x (List.mem_cons_of_mem _ hx)
    rw [ih hrest]
    omega

theorem strictlySorted_lookup_eq_foldSum {bs : List (WinKey × Int)} (hs : StrictlySorted bs)
    (k : WinKey) :
    lookupBucket bs k = unsortedFoldSum bs k := by
  induction bs with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨k', v⟩
    simp only [lookupBucket, unsortedFoldSum]
    split
    · rename_i heq
      subst heq
      have hzero : unsortedFoldSum rest k' = 0 :=
        strictlySorted_foldSum_eq_zero_of_lt (strictlySorted_head_lt_mem hs)
      omega
    · have htail : StrictlySorted rest := by
        cases rest with
        | nil => trivial
        | cons _ _ => exact hs.2
      rw [ih htail]
      omega

/-- Theorem 8 (Core T12 Soundness): For EVERY input list `xs` and EVERY window key `k`,
    looking up `k` in the `O(B log B)` `sortedBucketMerge xs` produces the EXACT same
    aggregate sum as `unsortedFoldSum xs k`. -/
theorem sortedBucketMerge_matches_unsortedFold (xs : List (WinKey × Int)) (k : WinKey) :
    lookupBucket (sortedBucketMerge xs) k = unsortedFoldSum xs k := by
  rw [strictlySorted_lookup_eq_foldSum (sortedBucketMerge_strictlySorted xs) k]
  unfold sortedBucketMerge
  rw [coalesceSorted_preserves_foldSum]
  exact unsortedFoldSum_perm (mergeSortBuckets_perm xs) k

/-- Membership helper for `coalesceSorted`: every emitted key came from the input. -/
theorem coalesceSorted_mem_key {xs : List (WinKey × Int)} {k : WinKey} {v : Int}
    (hm : (k, v) ∈ coalesceSorted xs) :
    ∃ v0, (k, v0) ∈ xs := by
  match xs with
  | [] => simp [coalesceSorted] at hm
  | [(k1, v1)] =>
    simp [coalesceSorted] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨v, List.mem_cons_self⟩
  | (k1, v1) :: (k2, v2) :: rest =>
    unfold coalesceSorted at hm
    split at hm
    · rename_i heq
      subst heq
      obtain ⟨v0, hm0⟩ := coalesceSorted_mem_key hm
      cases hm0 with
      | head => exact ⟨v1, List.mem_cons_self⟩
      | tail _ hrest => exact ⟨v0, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest)⟩
    · cases hm with
      | head => exact ⟨v, List.mem_cons_self⟩
      | tail _ hrest =>
        obtain ⟨v0, hm0⟩ := coalesceSorted_mem_key hrest
        exact ⟨v0, List.mem_cons_of_mem _ hm0⟩
termination_by xs.length

theorem coalesceSorted_key_of_mem {xs : List (WinKey × Int)} {k : WinKey} {v0 : Int}
    (hm : (k, v0) ∈ xs) :
    ∃ v, (k, v) ∈ coalesceSorted xs := by
  match xs with
  | [] => cases hm
  | [(k1, v1)] =>
    simp at hm; rcases hm with ⟨rfl, rfl⟩
    exact ⟨v0, by simp [coalesceSorted]⟩
  | (k1, v1) :: (k2, v2) :: rest =>
    unfold coalesceSorted
    split
    · rename_i heq
      subst heq
      cases hm with
      | head => exact coalesceSorted_key_of_mem (v0 := v0 + v2) List.mem_cons_self
      | tail _ h1 =>
        cases h1 with
        | head => exact coalesceSorted_key_of_mem (v0 := v1 + v0) List.mem_cons_self
        | tail _ hrest => exact coalesceSorted_key_of_mem (List.mem_cons_of_mem _ hrest)
    · cases hm with
      | head => exact ⟨v0, List.mem_cons_self⟩
      | tail _ h1 =>
        obtain ⟨v, hv⟩ := coalesceSorted_key_of_mem h1
        exact ⟨v, List.mem_cons_of_mem _ hv⟩
termination_by xs.length

theorem strictlySorted_ext {xs ys : List (WinKey × Int)}
    (hxs : StrictlySorted xs) (hys : StrictlySorted ys)
    (hkeys : ∀ k, (∃ v, (k, v) ∈ xs) ↔ (∃ v, (k, v) ∈ ys))
    (hvals : ∀ k, lookupBucket xs k = lookupBucket ys k) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys' =>
      rcases y with ⟨ky, vy⟩
      have ⟨v, hv⟩ := (hkeys ky).mpr ⟨vy, List.mem_cons_self⟩
      cases hv
  | cons x xs' ih =>
    rcases x with ⟨kx, vx⟩
    cases ys with
    | nil =>
      have ⟨v, hv⟩ := (hkeys kx).mp ⟨vx, List.mem_cons_self⟩
      cases hv
    | cons y ys' =>
      rcases y with ⟨ky, vy⟩
      have hkx_in_y : ∃ v, (kx, v) ∈ (ky, vy) :: ys' := (hkeys kx).mp ⟨vx, List.mem_cons_self⟩
      have hky_in_x : ∃ v, (ky, v) ∈ (kx, vx) :: xs' := (hkeys ky).mpr ⟨vy, List.mem_cons_self⟩
      have hkeq : kx = ky := by
        rcases hkx_in_y with ⟨v1, hv1⟩
        rcases hky_in_x with ⟨v2, hv2⟩
        cases hv1 with
        | head => rfl
        | tail _ h1 =>
          cases hv2 with
          | head => rfl
          | tail _ h2 =>
            have hlt1 : keyLt ky kx = true := strictlySorted_head_lt_mem hys (kx, v1) h1
            have hlt2 : keyLt kx ky = true := strictlySorted_head_lt_mem hxs (ky, v2) h2
            have hlt3 := keyLt_trans hlt1 hlt2
            rw [keyLt_irrefl] at hlt3
            cases hlt3
      subst hkeq
      have hveq : vx = vy := by
        have hv := hvals kx
        simp only [lookupBucket, ↓reduceIte] at hv
        exact hv
      subst hveq
      congr 1
      have hxs' : StrictlySorted xs' := by
        cases xs' with
        | nil => trivial
        | cons _ _ => exact hxs.2
      have hys' : StrictlySorted ys' := by
        cases ys' with
        | nil => trivial
        | cons _ _ => exact hys.2
      apply ih hxs' hys'
      · intro k
        constructor
        · intro ⟨v, hv⟩
          have hlt : keyLt kx k = true := strictlySorted_head_lt_mem hxs (k, v) hv
          have hne : kx ≠ k := by intro heq; subst heq; rw [keyLt_irrefl] at hlt; cases hlt
          obtain ⟨v', hv'⟩ := (hkeys k).mp ⟨v, List.mem_cons_of_mem _ hv⟩
          cases hv' with
          | head => exact absurd rfl hne
          | tail _ hmem => exact ⟨v', hmem⟩
        · intro ⟨v, hv⟩
          have hlt : keyLt kx k = true := strictlySorted_head_lt_mem hys (k, v) hv
          have hne : kx ≠ k := by intro heq; subst heq; rw [keyLt_irrefl] at hlt; cases hlt
          obtain ⟨v', hv'⟩ := (hkeys k).mpr ⟨v, List.mem_cons_of_mem _ hv⟩
          cases hv' with
          | head => exact absurd rfl hne
          | tail _ hmem => exact ⟨v', hmem⟩
      · intro k
        by_cases heq : kx = k
        · subst heq
          rw [strictlySorted_lookup_eq_foldSum hxs' kx,
              strictlySorted_lookup_eq_foldSum hys' kx,
              strictlySorted_foldSum_eq_zero_of_lt (strictlySorted_head_lt_mem hxs),
              strictlySorted_foldSum_eq_zero_of_lt (strictlySorted_head_lt_mem hys)]
        · have hv := hvals k
          simp only [lookupBucket, heq, ↓reduceIte] at hv
          exact hv

/-- Theorem 9: `sortedBucketMerge` is strictly permutation-invariant — any reordering of input
    bucket updates yields the exact same canonical sorted output list. -/
theorem sortedBucketMerge_perm_invariant {xs ys : List (WinKey × Int)} (hp : List.Perm xs ys) :
    sortedBucketMerge xs = sortedBucketMerge ys := by
  apply strictlySorted_ext (sortedBucketMerge_strictlySorted xs) (sortedBucketMerge_strictlySorted ys)
  · intro k
    constructor
    · intro ⟨v, hv⟩
      obtain ⟨v0, hm0⟩ := coalesceSorted_mem_key hv
      have hm1 : (k, v0) ∈ xs := (mergeSortBuckets_perm xs).subset hm0
      have hm2 : (k, v0) ∈ ys := hp.subset hm1
      have hm3 : (k, v0) ∈ mergeSortBuckets ys := (mergeSortBuckets_perm ys).symm.subset hm2
      exact coalesceSorted_key_of_mem hm3
    · intro ⟨v, hv⟩
      obtain ⟨v0, hm0⟩ := coalesceSorted_mem_key hv
      have hm1 : (k, v0) ∈ ys := (mergeSortBuckets_perm ys).subset hm0
      have hm2 : (k, v0) ∈ xs := hp.symm.subset hm1
      have hm3 : (k, v0) ∈ mergeSortBuckets xs := (mergeSortBuckets_perm xs).symm.subset hm2
      exact coalesceSorted_key_of_mem hm3
  · intro k
    rw [sortedBucketMerge_matches_unsortedFold xs k,
        sortedBucketMerge_matches_unsortedFold ys k]
    exact unsortedFoldSum_perm hp k

/-! ## Part 4: End-to-End Composition (128-Bit Windowing + O(B log B) Bucket Merge) -/

structure TimedEvent where
  ts : Int
  val : Int
deriving DecidableEq, Repr

/-- Project a stream of timed events into `(startI64, endI64) × val` tumbling window updates
    using widened 128-bit arithmetic. -/
def expandTumblingI128 (wsize : Int) (evs : List TimedEvent) : List (WinKey × Int) :=
  evs.map fun ev =>
    let wb := tumblingWindowI128 ev.ts wsize
    ((wb.startI64, wb.endI64), ev.val)

/-- Complete tumbling window aggregation pipeline: 128-bit boundary expansion + `O(B log B)`
    sorted bucket merge. -/
def tumblingAggI128 (wsize : Int) (evs : List TimedEvent) : List (WinKey × Int) :=
  sortedBucketMerge (expandTumblingI128 wsize evs)

/-- Theorem 10 (End-to-End Soundness): For any `wsize ∈ (0, INT64_MAX]` and any stream of
    64-bit timed events:
      (1) every intermediate 128-bit window boundary is overflow-free,
      (2) the `O(B log B)` sorted bucket merge matches the unsorted fold for every key,
      (3) the output is strictly sorted and permutation-invariant, and
      (4) every emitted bucket key satisfies `InI64 start ∧ InI64 end ∧ start ≤ end`. -/
theorem endToEnd_tumblingAggI128_sound {wsize : Int}
    (hw64 : InI64 wsize) (hw : 0 < wsize)
    {evs1 evs2 : List TimedEvent} (hp : List.Perm evs1 evs2)
    (hevs : ∀ ev ∈ evs1, InI64 ev.ts) :
    tumblingAggI128 wsize evs1 = tumblingAggI128 wsize evs2 ∧
    StrictlySorted (tumblingAggI128 wsize evs1) ∧
    (∀ k, lookupBucket (tumblingAggI128 wsize evs1) k =
          unsortedFoldSum (expandTumblingI128 wsize evs1) k) ∧
    (∀ b ∈ tumblingAggI128 wsize evs1,
      InI64 b.1.1 ∧ InI64 b.1.2 ∧ b.1.1 ≤ b.1.2) ∧
    (∀ ev ∈ evs1,
      InI128 (tumblingWindowI128 ev.ts wsize).start128 ∧
      InI128 (tumblingWindowI128 ev.ts wsize).end128) := by
  have hpExp : List.Perm (expandTumblingI128 wsize evs1) (expandTumblingI128 wsize evs2) :=
    hp.map _
  refine ⟨sortedBucketMerge_perm_invariant hpExp,
          sortedBucketMerge_strictlySorted _,
          fun k => sortedBucketMerge_matches_unsortedFold _ k,
          ?_,
          ?_⟩
  · intro b hb
    rcases b with ⟨k, v⟩
    obtain ⟨v0, hm0⟩ := coalesceSorted_mem_key hb
    have hm1 : (k, v0) ∈ expandTumblingI128 wsize evs1 :=
      (mergeSortBuckets_perm _).subset hm0
    unfold expandTumblingI128 at hm1
    rw [List.mem_map] at hm1
    rcases hm1 with ⟨ev, hev_mem, heq⟩
    have hkeq : k = ((tumblingWindowI128 ev.ts wsize).startI64,
                     (tumblingWindowI128 ev.ts wsize).endI64) :=
      (Prod.mk.inj heq).1.symm
    rw [hkeq]
    have htb := tumblingWindowI128_no_overflow (hevs ev hev_mem) hw64 hw
    exact ⟨htb.2.2.2.2.2.2.1, htb.2.2.2.2.2.2.2.1, htb.2.2.2.2.2.2.2.2⟩
  · intro ev hev_mem
    have htb := tumblingWindowI128_no_overflow (hevs ev hev_mem) hw64 hw
    exact ⟨htb.1, htb.2.1⟩

/-! ## Part 5: Fail-Closed Negative-Control Theorems -/

/-- Negative Control 1: Naive 64-bit wrapping arithmetic overflows `INT64_MAX` at
    `ts = INT64_MAX, wsize = 10`, wrapping `end` negative (`wrapI64 end < ts`), whereas
    widened 128-bit arithmetic stays in `InI128` and preserves `ts < end128`. -/
theorem neg_i64_wrapping_end_overflows_at_INT64_MAX :
    let wb := tumblingWindowI128 INT64_MAX 10
    wrapI64 wb.end128 < INT64_MAX ∧
    ¬ InI64 wb.end128 ∧
    InI128 wb.end128 ∧
    INT64_MAX < wb.end128 := by
  decide

/-- Negative Control 2: Naive 64-bit wrapping arithmetic underflows `INT64_MIN` at
    `ts = INT64_MIN + 1, wsize = 10`, wrapping `start` positive (`INT64_MIN + 1 < wrapI64 start`),
    whereas widened 128-bit arithmetic stays in `InI128` and preserves `start128 ≤ ts`. -/
theorem neg_i64_wrapping_start_underflows_at_INT64_MIN :
    let wb := tumblingWindowI128 (INT64_MIN + 1) 10
    INT64_MIN + 1 < wrapI64 wb.start128 ∧
    ¬ InI64 wb.start128 ∧
    InI128 wb.start128 ∧
    wb.start128 ≤ INT64_MIN + 1 := by
  decide

/-- Negative Control 3: Naive 64-bit wrapping watermark subtraction `INT64_MIN - 1` wraps
    to `INT64_MAX`, falsely marking an active window late, whereas widened 128-bit subtraction
    stays strictly inside `InI128` and preserves exactness. -/
theorem neg_i64_wrapping_watermark_underflow :
    wrapI64 (INT64_MIN - 1) = INT64_MAX ∧
    ¬ InI64 (INT64_MIN - 1) ∧
    InI128 (INT64_MIN - 1) ∧
    isLateI128 (tumblingWindowI128 0 10) INT64_MIN 1 = false := by
  decide

/-- Negative Control 4: Running `coalesceSorted` WITHOUT `mergeSortBuckets` on interleaved
    unsorted buckets fails to merge split keys, causing `lookupBucket` to disagree with
    `unsortedFoldSum` (returns 3 instead of 10). -/
theorem neg_coalesce_without_sort_disagrees_with_unsortedFold :
    let xs : List (WinKey × Int) := [((0, 10), 3), ((10, 20), 5), ((0, 10), 7)]
    lookupBucket (coalesceSorted xs) (0, 10) ≠ unsortedFoldSum xs (0, 10) ∧
    lookupBucket (sortedBucketMerge xs) (0, 10) = unsortedFoldSum xs (0, 10) := by
  refine ⟨?_, sortedBucketMerge_matches_unsortedFold _ _⟩
  simp [coalesceSorted, lookupBucket, unsortedFoldSum]

/-- Negative Control 5: Without `0 < wsize`, half-open containment `ts < end128` fails. -/
theorem neg_nonpositive_wsize_breaks_containment :
    ¬ (42 < (tumblingWindowI128 42 0).end128) := by
  decide

/-! ## Part 6: Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`) -/

/-- info: 'CodexT11T12WindowAggInt128NoOverflowSound.i64_arith_fits_i128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms i64_arith_fits_i128

/-- info: 'CodexT11T12WindowAggInt128NoOverflowSound.tumblingWindowI128_no_overflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tumblingWindowI128_no_overflow

/-- info: 'CodexT11T12WindowAggInt128NoOverflowSound.slidingWindowStepI128_no_overflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms slidingWindowStepI128_no_overflow

/-- info: 'CodexT11T12WindowAggInt128NoOverflowSound.watermarkI128_no_overflow_and_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms watermarkI128_no_overflow_and_exact

/-- info: 'CodexT11T12WindowAggInt128NoOverflowSound.sortedBucketMerge_matches_unsortedFold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sortedBucketMerge_matches_unsortedFold

/-- info: 'CodexT11T12WindowAggInt128NoOverflowSound.sortedBucketMerge_perm_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sortedBucketMerge_perm_invariant

/-- info: 'CodexT11T12WindowAggInt128NoOverflowSound.endToEnd_tumblingAggI128_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms endToEnd_tumblingAggI128_sound

end CodexT11T12WindowAggInt128NoOverflowSound
