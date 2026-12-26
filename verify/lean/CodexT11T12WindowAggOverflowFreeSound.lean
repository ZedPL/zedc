/-
  Zero-Trust Lean 4.36 Proof: Codex T11 / T12 — Overflow-Free Event-Time Window Boundaries
  & O(B log B) Permutation-Invariant Bucket Aggregation
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CodexT11T12WindowAggOverflowFreeSound.lean
  Source Reference: zed/selfhost/stage1_driver/rt_shim.c
    (`s1_win_floor_rem_u64`, `s1_win_clamp_i64`, `s1_win_bounds_clipped`,
     `s1_arr_window_late`, `s1_arr_sliding_window_step`,
     `s1_window_bucket_add_rc`, `s1_win_buckets_sort`, `s1_window_buckets_finish`)

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:
    Part 1 — Widened Exact Integer Clamping & Rejection on `[INT64_MIN, INT64_MAX]` (T11)
    Part 2 — Overflow-Free Tumbling & Sliding Window Boundaries + Watermark Soundness (T11)
    Part 3 — O(B log B) Bucket Aggregation & Exact Permutation Invariance (T12)
    Part 4 — End-to-End Tumbling/Sliding Event-Stream Composition (T11 + T12)
    Part 5 — Negative-Control Counterexamples Proving Precondition & Guard Necessity
-/

namespace CodexT11T12WindowAggOverflowFreeSound

/-! ## Part 1: Widened Exact Integer Bounds, Clamping & Rejection (T11) -/

abbrev INT64_MIN : Int := -9223372036854775808
abbrev INT64_MAX : Int := 9223372036854775807

/-- Membership in signed 64-bit two's-complement range `[INT64_MIN, INT64_MAX]`. -/
abbrev InI64 (x : Int) : Prop := INT64_MIN ≤ x ∧ x ≤ INT64_MAX

/-- Widened exact integer clamping to `[INT64_MIN, INT64_MAX]` (`s1_win_clamp_i64`). -/
def clampI64 (v : Int) : Int :=
  if v < INT64_MIN then INT64_MIN
  else if v > INT64_MAX then INT64_MAX
  else v

/-- Strict rejection outside `[INT64_MIN, INT64_MAX]` for checked int64 conversion. -/
def checkedI64 (v : Int) : Option Int :=
  if INT64_MIN ≤ v ∧ v ≤ INT64_MAX then some v else none

theorem clampI64_in_i64 (v : Int) : InI64 (clampI64 v) := by
  unfold clampI64
  dsimp only [InI64, INT64_MIN, INT64_MAX]
  split
  · omega
  · split <;> omega

theorem clampI64_exact_of_in_i64 {v : Int} (h : InI64 v) : clampI64 v = v := by
  unfold clampI64
  split
  · omega
  · split <;> omega

theorem clampI64_mono {a b : Int} (h : a ≤ b) : clampI64 a ≤ clampI64 b := by
  unfold clampI64
  dsimp only [INT64_MIN, INT64_MAX]
  split
  · split
    · omega
    · split <;> omega
  · split
    · split
      · omega
      · split <;> omega
    · split
      · omega
      · split <;> omega

theorem checkedI64_sound {v x : Int} (h : checkedI64 v = some x) : InI64 x ∧ x = v := by
  unfold checkedI64 at h
  split at h
  · cases h; exact ⟨‹_›, rfl⟩
  · cases h

theorem checkedI64_none_iff_oob (v : Int) :
    checkedI64 v = none ↔ v < INT64_MIN ∨ v > INT64_MAX := by
  unfold checkedI64
  split <;> constructor <;> intro h <;> try omega
  · cases h
  · rfl

/-! ## Part 2: Overflow-Free Tumbling & Sliding Window Boundaries (T11) -/

structure WinBounds where
  startExact : Int
  endExact   : Int
  startI64   : Int
  endI64     : Int
  deriving Repr, DecidableEq

/-- Widened window boundary computation (`s1_win_bounds_clipped`). -/
def winBoundsAt (ts wsize d : Int) : WinBounds :=
  let s := ts - d
  let e := s + wsize
  { startExact := s, endExact := e, startI64 := clampI64 s, endI64 := clampI64 e }

/-- Tumbling window boundary for timestamp `ts` and window size `wsize > 0`. -/
def tumblingBounds (ts wsize : Int) : WinBounds :=
  winBoundsAt ts wsize (ts % wsize)

/-- Exact widened watermark late-window predicate (`s1_arr_window_late`). -/
def isLateExact (wb : WinBounds) (maxTs lateness : Int) : Bool :=
  decide (wb.endExact ≤ maxTs - lateness)

theorem winBoundsAt_sound {ts wsize d : Int}
    (hd0 : 0 ≤ d) (hdw : d < wsize) :
    let wb := winBoundsAt ts wsize d
    InI64 wb.startI64 ∧ InI64 wb.endI64 ∧ wb.startI64 ≤ wb.endI64 ∧
    wb.startExact ≤ ts ∧ ts < wb.endExact ∧ wb.endExact - wb.startExact = wsize := by
  refine ⟨clampI64_in_i64 _, clampI64_in_i64 _, clampI64_mono (by omega), ?_, ?_, ?_⟩
  all_goals simp only [winBoundsAt]; omega

theorem tumblingBounds_zero_overflow {ts wsize : Int} (hw : 0 < wsize) :
    let wb := tumblingBounds ts wsize
    InI64 wb.startI64 ∧ InI64 wb.endI64 ∧ wb.startI64 ≤ wb.endI64 ∧
    wb.startExact ≤ ts ∧ ts < wb.endExact ∧ wb.endExact - wb.startExact = wsize ∧
    wb.startExact % wsize = 0 := by
  have hd0 : 0 ≤ ts % wsize := Int.emod_nonneg ts (by omega)
  have hdw : ts % wsize < wsize := Int.emod_lt_of_pos ts hw
  have hb := winBoundsAt_sound (ts := ts) hd0 hdw
  refine ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2, ?_⟩
  simp only [tumblingBounds, winBoundsAt]
  have hdiv : ts - ts % wsize = wsize * (ts / wsize) := by
    have h := Int.mul_ediv_add_emod ts wsize; omega
  rw [hdiv, Int.mul_emod_right]

/-- Exact widened bounds fit strictly inside signed 128-bit range `[-2^64, 2^64]`. -/
theorem tumblingBounds_widened_i128_safe {ts wsize : Int}
    (hts : InI64 ts) (hw0 : 0 < wsize) (hwm : wsize ≤ INT64_MAX) :
    let wb := tumblingBounds ts wsize
    2 * INT64_MIN ≤ wb.startExact ∧ wb.endExact ≤ 2 * INT64_MAX + 1 := by
  have hd0 : 0 ≤ ts % wsize := Int.emod_nonneg ts (by omega)
  have hdw : ts % wsize < wsize := Int.emod_lt_of_pos ts hw0
  dsimp only [InI64, tumblingBounds, winBoundsAt, INT64_MIN, INT64_MAX] at *
  omega

/-- Exact widened watermark never spuriously drops an active event's own window
    (including at `ts = INT64_MAX`, where clamped `endI64` saturates). -/
theorem tumblingBounds_terminal_watermark_not_dropped {ts wsize lateness : Int}
    (hw : 0 < wsize) (hlate : 0 ≤ lateness) :
    isLateExact (tumblingBounds ts wsize) ts lateness = false := by
  have hlt : ts < (tumblingBounds ts wsize).endExact :=
    (tumblingBounds_zero_overflow hw).2.2.2.2.1
  unfold isLateExact
  rw [decide_eq_false_iff_not]
  omega

def slidingDistancesAux (d wsize slide : Int) : Nat → List Int
  | 0 => []
  | fuel + 1 =>
    if d < wsize then d :: slidingDistancesAux (d + slide) wsize slide fuel
    else []

def slidingBounds (ts wsize slide : Int) : List WinBounds :=
  if wsize ≤ 0 ∨ slide ≤ 0 then []
  else (slidingDistancesAux (ts % slide) wsize slide wsize.toNat).map (winBoundsAt ts wsize)

private theorem slidingDistancesAux_mem {d0 wsize slide : Int} {fuel : Nat}
    (hs : 0 < slide) (hd0 : 0 ≤ d0) :
    ∀ d ∈ slidingDistancesAux d0 wsize slide fuel,
      0 ≤ d ∧ d < wsize ∧ d % slide = d0 % slide := by
  induction fuel generalizing d0 with
  | zero => intro d hd; cases hd
  | succ f ih =>
    intro d hd
    unfold slidingDistancesAux at hd
    split at hd
    · simp only [List.mem_cons] at hd
      rcases hd with rfl | htail
      · exact ⟨hd0, ‹_›, rfl⟩
      · have hrec := ih (by omega) d htail
        refine ⟨hrec.1, hrec.2.1, ?_⟩
        rw [hrec.2.2, Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
    · cases hd

theorem slidingBounds_sound {ts wsize slide : Int} (hw : 0 < wsize) (hs : 0 < slide) :
    ∀ wb ∈ slidingBounds ts wsize slide,
      InI64 wb.startI64 ∧ InI64 wb.endI64 ∧ wb.startI64 ≤ wb.endI64 ∧
      wb.startExact ≤ ts ∧ ts < wb.endExact ∧ wb.endExact - wb.startExact = wsize ∧
      wb.startExact % slide = 0 := by
  intro wb hwb
  unfold slidingBounds at hwb
  have hcond : ¬ (wsize ≤ 0 ∨ slide ≤ 0) := by omega
  simp only [hcond, ↓reduceIte, List.mem_map] at hwb
  rcases hwb with ⟨d, hd, rfl⟩
  have hrem0 : 0 ≤ ts % slide := Int.emod_nonneg ts (by omega)
  have hinfo := slidingDistancesAux_mem hs hrem0 d hd
  have hb := winBoundsAt_sound (ts := ts) hinfo.1 hinfo.2.1
  refine ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2, ?_⟩
  simp only [winBoundsAt]
  have hmod : d % slide = ts % slide := by rw [hinfo.2.2, Int.emod_emod]
  rw [Int.sub_emod, hmod, Int.sub_self, Int.zero_emod]

/-- When `slide = wsize > 0`, sliding windows degenerate identically to tumbling windows. -/
theorem slidingBounds_eq_tumbling_of_slide_eq_wsize {ts wsize : Int} (hw : 0 < wsize) :
    slidingBounds ts wsize wsize = [tumblingBounds ts wsize] := by
  unfold slidingBounds
  have hcond : ¬ (wsize ≤ 0 ∨ wsize ≤ 0) := by omega
  simp only [hcond, ↓reduceIte]
  obtain ⟨k, hk⟩ : ∃ k, wsize.toNat = k + 1 := ⟨wsize.toNat - 1, by omega⟩
  rw [hk]
  unfold slidingDistancesAux
  have hrem0 : 0 ≤ ts % wsize := Int.emod_nonneg ts (by omega)
  have hremlt : ts % wsize < wsize := Int.emod_lt_of_pos ts hw
  simp only [hremlt, ↓reduceIte]
  have htail : slidingDistancesAux (ts % wsize + wsize) wsize wsize k = [] := by
    cases k with
    | zero => rfl
    | succ k' =>
      unfold slidingDistancesAux
      have hge : ¬ (ts % wsize + wsize < wsize) := by omega
      simp [hge]
  rw [htail]; rfl

/-! ## Part 3: O(B log B) Bucket Aggregation & Exact Permutation Invariance (T12) -/

abbrev WinKey := Int × Int

/-- Strict lexicographic bucket order matching `s1_win_bucket_less`. -/
abbrev KeyLt (a b : WinKey) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

def keyLt (a b : WinKey) : Bool := decide (KeyLt a b)

theorem keyLt_iff (a b : WinKey) : keyLt a b = true ↔ KeyLt a b := by
  simp [keyLt]

theorem KeyLt_irrefl (a : WinKey) : ¬ KeyLt a a := by omega

theorem KeyLt_trans {a b c : WinKey} (hab : KeyLt a b) (hbc : KeyLt b c) : KeyLt a c := by
  omega

theorem KeyLt_trichotomy (a b : WinKey) : KeyLt a b ∨ a = b ∨ KeyLt b a := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  by_cases h1 : a1 < b1
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : b1 < a1
    · exact Or.inr (Or.inr (Or.inl h2))
    · have heq1 : a1 = b1 := by omega
      subst heq1
      by_cases h3 : a2 < b2
      · exact Or.inl (Or.inr ⟨rfl, h3⟩)
      · by_cases h4 : b2 < a2
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, h4⟩))
        · have heq2 : a2 = b2 := by omega
          subst heq2; exact Or.inr (Or.inl rfl)

def lookupKey : List (WinKey × Int) → WinKey → Int
  | [], _ => 0
  | (k', w') :: rest, k => if k' = k then w' else lookupKey rest k

def hasKey (t : List (WinKey × Int)) (k : WinKey) : Prop :=
  ∃ w, (k, w) ∈ t

def NoDupKeys : List (WinKey × Int) → Prop
  | [] => True
  | (k, _) :: rest => ¬ hasKey rest k ∧ NoDupKeys rest

def sumForKey : List (WinKey × Int) → WinKey → Int
  | [], _ => 0
  | (k', w') :: rest, k => (if k' = k then w' else 0) + sumForKey rest k

theorem sumForKey_perm {xs ys : List (WinKey × Int)} (hp : List.Perm xs ys) (q : WinKey) :
    sumForKey xs q = sumForKey ys q := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [sumForKey, ih]
  | swap x y l => simp [sumForKey]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Phase 1: Hash-table bucket insertion (`s1_window_bucket_add_rc`). -/
def tableAdd (k : WinKey) (w : Int) : List (WinKey × Int) → List (WinKey × Int)
  | [] => [(k, w)]
  | (k', w') :: rest =>
    if k' = k then (k', w' + w) :: rest
    else (k', w') :: tableAdd k w rest

def buildBucketTable (items : List (WinKey × Int)) : List (WinKey × Int) :=
  items.foldl (fun acc p => tableAdd p.1 p.2 acc) []

private theorem tableAdd_hasKey (t : List (WinKey × Int)) (k q : WinKey) (w : Int) :
    hasKey (tableAdd k w t) q ↔ q = k ∨ hasKey t q := by
  induction t with
  | nil => simp [tableAdd, hasKey]
  | cons p rest ih =>
    rcases p with ⟨k', w'⟩
    simp only [tableAdd]
    split
    · subst_vars
      constructor
      · intro ⟨v, hv⟩
        simp only [List.mem_cons, Prod.mk.injEq] at hv
        rcases hv with ⟨rfl, _⟩ | hrest
        · exact Or.inl rfl
        · exact Or.inr ⟨v, List.mem_cons_of_mem _ hrest⟩
      · intro h
        rcases h with rfl | ⟨v, hv⟩
        · exact ⟨w' + w, List.mem_cons_self⟩
        · simp only [List.mem_cons, Prod.mk.injEq] at hv
          rcases hv with ⟨rfl, _⟩ | hrest
          · exact ⟨w' + w, List.mem_cons_self⟩
          · exact ⟨v, List.mem_cons_of_mem _ hrest⟩
    · constructor
      · intro ⟨v, hv⟩
        simp only [List.mem_cons, Prod.mk.injEq] at hv
        rcases hv with ⟨rfl, rfl⟩ | hrest
        · exact Or.inr ⟨v, List.mem_cons_self⟩
        · rcases ih.mp ⟨v, hrest⟩ with rfl | ⟨v2, hv2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨v2, List.mem_cons_of_mem _ hv2⟩
      · intro h
        rcases h with rfl | ⟨v, hv⟩
        · obtain ⟨v2, hv2⟩ := ih.mpr (Or.inl rfl)
          exact ⟨v2, List.mem_cons_of_mem _ hv2⟩
        · simp only [List.mem_cons, Prod.mk.injEq] at hv
          rcases hv with ⟨rfl, rfl⟩ | hrest
          · exact ⟨v, List.mem_cons_self⟩
          · obtain ⟨v2, hv2⟩ := ih.mpr (Or.inr ⟨v, hrest⟩)
            exact ⟨v2, List.mem_cons_of_mem _ hv2⟩

private theorem tableAdd_noDupKeys {t : List (WinKey × Int)} (h : NoDupKeys t) (k : WinKey) (w : Int) :
    NoDupKeys (tableAdd k w t) := by
  induction t with
  | nil => exact ⟨(by intro ⟨_, hm⟩; cases hm), trivial⟩
  | cons p rest ih =>
    rcases p with ⟨k', w'⟩
    rcases h with ⟨hnot, hnd⟩
    simp only [tableAdd]
    split
    · exact ⟨hnot, hnd⟩
    · next hne =>
      refine ⟨?_, ih hnd⟩
      intro hm
      rcases (tableAdd_hasKey rest k k' w).mp hm with rfl | hrest
      · exact hne rfl
      · exact hnot hrest

private theorem tableAdd_lookup {t : List (WinKey × Int)} (h : NoDupKeys t) (k q : WinKey) (w : Int) :
    lookupKey (tableAdd k w t) q = lookupKey t q + (if k = q then w else 0) := by
  induction t with
  | nil => simp only [tableAdd, lookupKey]; split <;> omega
  | cons p rest ih =>
    rcases p with ⟨k', w'⟩
    rcases h with ⟨_, hnd⟩
    simp only [tableAdd]
    split
    · next heq => subst heq; simp only [lookupKey]; split <;> omega
    · next hne =>
      simp only [lookupKey]
      split
      · next heq2 =>
        have hkq : k ≠ q := fun h' => hne (heq2.trans h'.symm)
        simp [hkq]
      · exact ih hnd

private theorem foldl_tableAdd_inv (items acc : List (WinKey × Int)) (hacc : NoDupKeys acc) :
    NoDupKeys (items.foldl (fun a p => tableAdd p.1 p.2 a) acc) ∧
    ∀ q, lookupKey (items.foldl (fun a p => tableAdd p.1 p.2 a) acc) q =
         lookupKey acc q + sumForKey items q := by
  induction items generalizing acc with
  | nil => exact ⟨hacc, fun q => by simp [sumForKey]⟩
  | cons p rest ih =>
    rcases p with ⟨k, w⟩
    have hrec := ih (tableAdd k w acc) (tableAdd_noDupKeys hacc k w)
    refine ⟨hrec.1, fun q => ?_⟩
    simp only [List.foldl_cons, sumForKey]
    rw [hrec.2 q, tableAdd_lookup hacc k q w]; omega

theorem buildBucketTable_sound (items : List (WinKey × Int)) :
    NoDupKeys (buildBucketTable items) ∧
    ∀ q, lookupKey (buildBucketTable items) q = sumForKey items q := by
  have h := foldl_tableAdd_inv items [] trivial
  exact ⟨h.1, fun q => by simpa [buildBucketTable, lookupKey] using h.2 q⟩

/-- Phase 2: O(B log B) comparison-based merge sort (`s1_win_buckets_sort` abstraction). -/
def splitHalf {α : Type} : List α → List α × List α
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest => let p := splitHalf rest; (x :: p.1, y :: p.2)

private theorem splitHalf_lengths {α : Type} : ∀ xs : List α,
    (splitHalf xs).1.length = (xs.length + 1) / 2 ∧
    (splitHalf xs).2.length = xs.length / 2
  | [] => by simp [splitHalf]
  | [_] => by simp [splitHalf]
  | _ :: _ :: rest => by
    have ih := splitHalf_lengths rest
    simp only [splitHalf, List.length_cons]; omega

private theorem splitHalf_perm {α : Type} : ∀ xs : List α,
    List.Perm xs ((splitHalf xs).1 ++ (splitHalf xs).2)
  | [] => List.Perm.nil
  | [x] => List.Perm.refl [x]
  | x :: y :: rest => by
    simp only [splitHalf, List.cons_append]
    have h1 := List.Perm.cons x (List.Perm.cons y (splitHalf_perm rest))
    exact h1.trans (List.Perm.cons x List.perm_middle.symm)

def mergeByKey : List (WinKey × Int) → List (WinKey × Int) → List (WinKey × Int)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if keyLt x.1 y.1 then x :: mergeByKey xs (y :: ys)
    else y :: mergeByKey (x :: xs) ys

def msortByKey : List (WinKey × Int) → List (WinKey × Int)
  | [] => []
  | [x] => [x]
  | a :: b :: rest =>
    let p := splitHalf (a :: b :: rest)
    mergeByKey (msortByKey p.1) (msortByKey p.2)
termination_by xs => xs.length
decreasing_by
  all_goals
    have hlen := splitHalf_lengths (a :: b :: rest)
    simp only [List.length_cons] at hlen ⊢; omega

def mergeByKeyComps : List (WinKey × Int) → List (WinKey × Int) → Nat
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys =>
    if keyLt x.1 y.1 then 1 + mergeByKeyComps xs (y :: ys)
    else 1 + mergeByKeyComps (x :: xs) ys

def msortByKeyComps : List (WinKey × Int) → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest =>
    let p := splitHalf (a :: b :: rest)
    msortByKeyComps p.1 + msortByKeyComps p.2 + mergeByKeyComps (msortByKey p.1) (msortByKey p.2)
termination_by xs => xs.length
decreasing_by
  all_goals
    have hlen := splitHalf_lengths (a :: b :: rest)
    simp only [List.length_cons] at hlen ⊢; omega

def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

private theorem mergeByKeyComps_le : ∀ xs ys : List (WinKey × Int),
    mergeByKeyComps xs ys ≤ xs.length + ys.length
  | [], _ => by simp [mergeByKeyComps]
  | _ :: _, [] => by simp [mergeByKeyComps]
  | x :: xs', y :: ys' => by
    simp only [mergeByKeyComps]
    split
    · have ih := mergeByKeyComps_le xs' (y :: ys')
      simp only [List.length_cons] at ih ⊢; omega
    · have ih := mergeByKeyComps_le (x :: xs') ys'
      simp only [List.length_cons] at ih ⊢; omega

private theorem mergeByKey_perm : ∀ xs ys : List (WinKey × Int),
    List.Perm (mergeByKey xs ys) (xs ++ ys)
  | [], ys => by simp [mergeByKey]
  | _ :: _, [] => by simp [mergeByKey]
  | x :: xs', y :: ys' => by
    simp only [mergeByKey]
    split
    · exact List.Perm.cons x (mergeByKey_perm xs' (y :: ys'))
    · exact (List.Perm.cons y (mergeByKey_perm (x :: xs') ys')).trans List.perm_middle.symm

theorem msortByKey_perm : ∀ xs : List (WinKey × Int), List.Perm (msortByKey xs) xs
  | [] => by simp [msortByKey]
  | [x] => by simp [msortByKey]
  | a :: b :: rest => by
    unfold msortByKey
    have hp1 := msortByKey_perm (splitHalf (a :: b :: rest)).1
    have hp2 := msortByKey_perm (splitHalf (a :: b :: rest)).2
    have hm := mergeByKey_perm (msortByKey (splitHalf (a :: b :: rest)).1)
                               (msortByKey (splitHalf (a :: b :: rest)).2)
    exact hm.trans ((hp1.append hp2).trans (splitHalf_perm (a :: b :: rest)).symm)
termination_by xs => xs.length
decreasing_by
  all_goals
    have hlen := splitHalf_lengths (a :: b :: rest)
    simp only [List.length_cons] at hlen ⊢; omega

private theorem ceilLog2_half_lt {n : Nat} (hn : 2 ≤ n) :
    ceilLog2 ((n + 1) / 2) + 1 ≤ ceilLog2 n ∧ ceilLog2 (n / 2) + 1 ≤ ceilLog2 n := by
  have h1 : ¬ (n ≤ 1) := by omega
  unfold ceilLog2
  simp only [h1, ↓reduceIte]
  have hlog : ∀ m, 1 ≤ m → m ≤ (n + 1) / 2 →
      (if m ≤ 1 then 0 else Nat.log2 (m - 1) + 1) + 1 ≤ Nat.log2 (n - 1) + 1 := by
    intro m hm1 hm2
    split
    · omega
    · have hlt : m - 1 ≤ (n - 1) / 2 := by omega
      have hstep : Nat.log2 (n - 1) = Nat.log2 ((n - 1) / 2) + 1 := by
        rw [Nat.log2_eq_iff (by omega)]
        have hlo := Nat.log2_self_le (n := (n - 1) / 2) (by omega)
        have hhi := Nat.lt_log2_self (n := (n - 1) / 2)
        constructor <;> (rw [Nat.pow_succ]; omega)
      have hmono : Nat.log2 (m - 1) ≤ Nat.log2 ((n - 1) / 2) := by
        by_cases h0 : m - 1 = 0
        · simp [h0]
        · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le h0) hlt)
      omega
  exact ⟨hlog ((n + 1) / 2) (by omega) (Nat.le_refl _), hlog (n / 2) (by omega) (by omega)⟩

/-- Exact O(B log B) comparison upper bound on `msortByKey` over `B` buckets. -/
theorem msortByKeyComps_le_n_log_n : ∀ xs : List (WinKey × Int),
    msortByKeyComps xs ≤ xs.length * ceilLog2 xs.length
  | [] => by simp [msortByKeyComps, ceilLog2]
  | [_] => by simp [msortByKeyComps, ceilLog2]
  | a :: b :: rest => by
    unfold msortByKeyComps
    have hlen := splitHalf_lengths (a :: b :: rest)
    have hih1 := msortByKeyComps_le_n_log_n (splitHalf (a :: b :: rest)).1
    have hih2 := msortByKeyComps_le_n_log_n (splitHalf (a :: b :: rest)).2
    have hm := mergeByKeyComps_le (msortByKey (splitHalf (a :: b :: rest)).1)
                                  (msortByKey (splitHalf (a :: b :: rest)).2)
    have hlp1 := (msortByKey_perm (splitHalf (a :: b :: rest)).1).length_eq
    have hlp2 := (msortByKey_perm (splitHalf (a :: b :: rest)).2).length_eq
    let n := (a :: b :: rest).length
    have hsum : (splitHalf (a :: b :: rest)).1.length + (splitHalf (a :: b :: rest)).2.length = n := by omega
    have hcl := ceilLog2_half_lt (n := n) (by simp [n])
    have hc1 : ceilLog2 (splitHalf (a :: b :: rest)).1.length + 1 ≤ ceilLog2 n := by rw [hlen.1]; exact hcl.1
    have hc2 : ceilLog2 (splitHalf (a :: b :: rest)).2.length + 1 ≤ ceilLog2 n := by rw [hlen.2]; exact hcl.2
    have hmul1 : (splitHalf (a :: b :: rest)).1.length * ceilLog2 (splitHalf (a :: b :: rest)).1.length +
        (splitHalf (a :: b :: rest)).1.length ≤ (splitHalf (a :: b :: rest)).1.length * ceilLog2 n := by
      have := Nat.mul_le_mul_left (splitHalf (a :: b :: rest)).1.length hc1; omega
    have hmul2 : (splitHalf (a :: b :: rest)).2.length * ceilLog2 (splitHalf (a :: b :: rest)).2.length +
        (splitHalf (a :: b :: rest)).2.length ≤ (splitHalf (a :: b :: rest)).2.length * ceilLog2 n := by
      have := Nat.mul_le_mul_left (splitHalf (a :: b :: rest)).2.length hc2; omega
    have hdist : (splitHalf (a :: b :: rest)).1.length * ceilLog2 n +
        (splitHalf (a :: b :: rest)).2.length * ceilLog2 n = n * ceilLog2 n := by
      rw [← Nat.add_mul, hsum]
    dsimp only
    change _ ≤ n * ceilLog2 n
    omega
termination_by xs => xs.length
decreasing_by
  all_goals
    have hlen := splitHalf_lengths (a :: b :: rest)
    simp only [List.length_cons] at hlen ⊢; omega

inductive SortedKeys : List (WinKey × Int) → Prop
  | nil : SortedKeys []
  | cons {x xs} : (∀ y ∈ xs, KeyLt x.1 y.1 ∨ x.1 = y.1) → SortedKeys xs → SortedKeys (x :: xs)

inductive StrictlySorted : List (WinKey × Int) → Prop
  | nil : StrictlySorted []
  | cons {x xs} : (∀ y ∈ xs, KeyLt x.1 y.1) → StrictlySorted xs → StrictlySorted (x :: xs)

private theorem mergeByKey_sorted : ∀ {xs ys : List (WinKey × Int)},
    SortedKeys xs → SortedKeys ys → SortedKeys (mergeByKey xs ys)
  | [], _, _, hys => by simpa [mergeByKey] using hys
  | _ :: _, [], hxs, _ => by simpa [mergeByKey] using hxs
  | x :: xs', y :: ys', SortedKeys.cons hx hxs', SortedKeys.cons hy hys' => by
    simp only [mergeByKey]
    split
    · next hlt =>
      have hxy : KeyLt x.1 y.1 := (keyLt_iff x.1 y.1).mp hlt
      refine SortedKeys.cons ?_ (mergeByKey_sorted hxs' (SortedKeys.cons hy hys'))
      intro z hz
      have hz' := (mergeByKey_perm xs' (y :: ys')).subset hz
      simp only [List.mem_append, List.mem_cons] at hz'
      rcases hz' with hzx | rfl | hzy
      · exact hx z hzx
      · exact Or.inl hxy
      · rcases hy z hzy with h1 | h2
        · exact Or.inl (KeyLt_trans hxy h1)
        · exact Or.inl (h2 ▸ hxy)
    · next hnlt =>
      have hyx : KeyLt y.1 x.1 ∨ y.1 = x.1 := by
        rcases KeyLt_trichotomy x.1 y.1 with h1 | h2 | h3
        · exact False.elim (hnlt ((keyLt_iff x.1 y.1).mpr h1))
        · exact Or.inr h2.symm
        · exact Or.inl h3
      refine SortedKeys.cons ?_ (mergeByKey_sorted (SortedKeys.cons hx hxs') hys')
      intro z hz
      have hz' := (mergeByKey_perm (x :: xs') ys').subset hz
      simp only [List.mem_append, List.mem_cons] at hz'
      rcases hz' with (rfl | hzx) | hzy
      · exact hyx
      · rcases hyx with h1 | h2
        · rcases hx z hzx with h3 | h4
          · exact Or.inl (KeyLt_trans h1 h3)
          · exact Or.inl (h4 ▸ h1)
        · exact h2.symm ▸ hx z hzx
      · exact hy z hzy

theorem msortByKey_sorted : ∀ xs : List (WinKey × Int), SortedKeys (msortByKey xs)
  | [] => by simp [msortByKey]; exact SortedKeys.nil
  | [_] => by simp [msortByKey]; exact SortedKeys.cons (fun _ h => by cases h) SortedKeys.nil
  | a :: b :: rest => by
    unfold msortByKey
    exact mergeByKey_sorted (msortByKey_sorted (splitHalf (a :: b :: rest)).1)
                            (msortByKey_sorted (splitHalf (a :: b :: rest)).2)
termination_by xs => xs.length
decreasing_by
  all_goals
    have hlen := splitHalf_lengths (a :: b :: rest)
    simp only [List.length_cons] at hlen ⊢; omega

private theorem perm_noDupKeys {xs ys : List (WinKey × Int)}
    (hp : List.Perm xs ys) (h : NoDupKeys xs) : NoDupKeys ys := by
  induction hp with
  | nil => trivial
  | cons x hp' ih =>
    rcases x with ⟨k, w⟩; rcases h with ⟨hnot, hnd⟩
    exact ⟨fun ⟨v, hv⟩ => hnot ⟨v, hp'.symm.subset hv⟩, ih hnd⟩
  | swap x y l =>
    rcases x with ⟨kx, wx⟩; rcases y with ⟨ky, wy⟩
    rcases h with ⟨hnoty, hnotx, hndl⟩
    refine ⟨fun ⟨v, hv⟩ => ?_, fun ⟨v, hv⟩ => hnoty ⟨v, List.mem_cons_of_mem _ hv⟩, hndl⟩
    simp only [List.mem_cons, Prod.mk.injEq] at hv
    rcases hv with ⟨hxy, _⟩ | hl
    · exact hnoty ⟨wx, hxy ▸ List.mem_cons_self⟩
    · exact hnotx ⟨v, hl⟩
  | trans _ _ ih1 ih2 => exact ih2 (ih1 h)

private theorem perm_lookupKey {xs ys : List (WinKey × Int)}
    (hxs : NoDupKeys xs) (hp : List.Perm xs ys) (q : WinKey) :
    lookupKey xs q = lookupKey ys q := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    rcases x with ⟨k, w⟩; rcases hxs with ⟨_, hnd⟩
    simp only [lookupKey]
    split
    · rfl
    · exact ih hnd
  | swap x y l =>
    rcases x with ⟨kx, wx⟩; rcases y with ⟨ky, wy⟩
    rcases hxs with ⟨hnoty, _, _⟩
    simp only [lookupKey]
    by_cases h1 : ky = q
    · subst h1
      have hne : kx ≠ ky := fun heq => hnoty ⟨wx, heq ▸ List.mem_cons_self⟩
      simp [hne]
    · simp [h1]
  | trans hp1 _ ih1 ih2 => exact (ih1 hxs).trans (ih2 (perm_noDupKeys hp1 hxs))

private theorem sorted_noDup_strictlySorted {xs : List (WinKey × Int)}
    (hs : SortedKeys xs) (hnd : NoDupKeys xs) : StrictlySorted xs := by
  induction hs with
  | nil => exact StrictlySorted.nil
  | @cons x rest hle _ ih =>
    rcases x with ⟨kx, wx⟩; rcases hnd with ⟨hnot, hndr⟩
    refine StrictlySorted.cons ?_ (ih hndr)
    intro y hy
    rcases y with ⟨ky, wy⟩
    rcases hle (ky, wy) hy with hlt | heq
    · exact hlt
    · simp only at heq; subst heq; exact False.elim (hnot ⟨wy, hy⟩)

/-- Phase 3: Drop zero-weight buckets (`if (t->items[i].zset == 0) continue;`). -/
def filterNonZero (xs : List (WinKey × Int)) : List (WinKey × Int) :=
  xs.filter (fun p => p.2 != 0)

/-- Full T12 bucket aggregation pipeline: hash-table build → O(B log B) sort → drop zeros. -/
def bucketAgg (items : List (WinKey × Int)) : List (WinKey × Int) :=
  filterNonZero (msortByKey (buildBucketTable items))

private theorem filterNonZero_strictlySorted {xs : List (WinKey × Int)}
    (h : StrictlySorted xs) : StrictlySorted (filterNonZero xs) := by
  induction h with
  | nil => exact StrictlySorted.nil
  | @cons x rest hlt _ ih =>
    simp only [filterNonZero, List.filter_cons]
    split
    · exact StrictlySorted.cons (fun y hy => hlt y (List.mem_filter.mp hy).1) ih
    · exact ih

private theorem filterNonZero_lookup {xs : List (WinKey × Int)}
    (hnd : NoDupKeys xs) (q : WinKey) :
    lookupKey (filterNonZero xs) q = lookupKey xs q := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, w⟩; rcases hnd with ⟨hnot, hndr⟩
    unfold filterNonZero at ih ⊢
    simp only [List.filter_cons]
    by_cases hw : w = 0
    · subst hw
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, lookupKey]
      split
      · next hkq =>
        subst hkq; rw [ih hndr]
        have hzero : ∀ l : List (WinKey × Int), ¬ hasKey l k → lookupKey l k = 0 := by
          intro l hl
          induction l with
          | nil => rfl
          | cons hd tl iht =>
            rcases hd with ⟨kh, wh⟩
            simp only [lookupKey]
            split
            · next heq => exact False.elim (hl ⟨wh, heq ▸ List.mem_cons_self⟩)
            · exact iht (fun ⟨v, hv⟩ => hl ⟨v, List.mem_cons_of_mem _ hv⟩)
        exact hzero rest hnot
      · exact ih hndr
    · have hne : (w != 0) = true := by simp [hw]
      simp only [hne, ↓reduceIte, lookupKey]
      split
      · rfl
      · exact ih hndr

private theorem strictlySorted_lookup_zero_of_lt {xs : List (WinKey × Int)}
    (hs : StrictlySorted xs) {q : WinKey} (h : ∀ y ∈ xs, KeyLt q y.1) :
    lookupKey xs q = 0 := by
  induction hs with
  | nil => rfl
  | @cons x rest _ _ ih =>
    rcases x with ⟨kx, wx⟩
    have hlt : KeyLt q kx := h (kx, wx) List.mem_cons_self
    have hne : kx ≠ q := fun heq => KeyLt_irrefl q (heq ▸ hlt)
    simp only [lookupKey, hne, ↓reduceIte]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem strictlySorted_lookup_of_mem {xs : List (WinKey × Int)}
    (hs : StrictlySorted xs) {p : WinKey × Int} (hp : p ∈ xs) :
    lookupKey xs p.1 = p.2 := by
  induction hs with
  | nil => cases hp
  | @cons x rest hlt _ ih =>
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hrest
    · simp [lookupKey]
    · have hne : x.1 ≠ p.1 := fun heq => KeyLt_irrefl p.1 (heq ▸ hlt p hrest)
      simp only [lookupKey, hne, ↓reduceIte]
      exact ih hrest

/-- Canonical uniqueness: two strictly sorted, non-zero bucket lists agreeing on all keys are equal. -/
theorem strictlySorted_nonzero_unique {xs ys : List (WinKey × Int)}
    (hxs : StrictlySorted xs) (hys : StrictlySorted ys)
    (hxnz : ∀ p ∈ xs, p.2 ≠ 0) (hynz : ∀ p ∈ ys, p.2 ≠ 0)
    (hlu : ∀ q, lookupKey xs q = lookupKey ys q) : xs = ys := by
  induction hxs generalizing ys with
  | nil =>
    cases hys with
    | nil => rfl
    | @cons y ys' _ _ =>
      have h0 := hlu y.1; simp [lookupKey] at h0
      exact False.elim (hynz y List.mem_cons_self h0.symm)
  | @cons x xs' hltX hssX ih =>
    cases hys with
    | nil =>
      have h0 := hlu x.1; simp [lookupKey] at h0
      exact False.elim (hxnz x List.mem_cons_self h0)
    | @cons y ys' hltY hssY =>
      rcases KeyLt_trichotomy x.1 y.1 with hxy | hxy | hyx
      · have h0 := hlu x.1
        have hright : lookupKey (y :: ys') x.1 = 0 :=
          strictlySorted_lookup_zero_of_lt (StrictlySorted.cons hltY hssY) (fun z hz => by
            simp only [List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact hxy
            · exact KeyLt_trans hxy (hltY z hz'))
        rw [hright] at h0; simp [lookupKey] at h0
        exact False.elim (hxnz x List.mem_cons_self h0)
      · have hw : x.2 = y.2 := by
          have h0 := hlu x.1; simp [lookupKey, hxy] at h0; exact h0
        have hxy_eq : x = y := Prod.ext hxy hw
        subst hxy_eq; congr 1
        apply ih hssY
        · intro p hp; exact hxnz p (List.mem_cons_of_mem _ hp)
        · intro p hp; exact hynz p (List.mem_cons_of_mem _ hp)
        · intro q
          by_cases hq : x.1 = q
          · subst hq
            rw [strictlySorted_lookup_zero_of_lt hssX hltX,
                strictlySorted_lookup_zero_of_lt hssY hltY]
          · have h0 := hlu q; simp [lookupKey, hq] at h0; exact h0
      · have h0 := hlu y.1
        have hleft : lookupKey (x :: xs') y.1 = 0 :=
          strictlySorted_lookup_zero_of_lt (StrictlySorted.cons hltX hssX) (fun z hz => by
            simp only [List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact hyx
            · exact KeyLt_trans hyx (hltX z hz'))
        rw [hleft] at h0; simp [lookupKey] at h0
        exact False.elim (hynz y List.mem_cons_self h0.symm)

theorem bucketAgg_invariants (items : List (WinKey × Int)) :
    StrictlySorted (bucketAgg items) ∧
    (∀ p ∈ bucketAgg items, p.2 ≠ 0) ∧
    (∀ q, lookupKey (bucketAgg items) q = sumForKey items q) := by
  have htab := buildBucketTable_sound items
  have hperm := msortByKey_perm (buildBucketTable items)
  have hndS := perm_noDupKeys hperm.symm htab.1
  have hssS := sorted_noDup_strictlySorted (msortByKey_sorted _) hndS
  refine ⟨filterNonZero_strictlySorted hssS, ?_, ?_⟩
  · intro p hp
    simp only [bucketAgg, filterNonZero, List.mem_filter, bne_iff_ne, ne_eq] at hp
    exact hp.2
  · intro q
    unfold bucketAgg
    rw [filterNonZero_lookup hndS q, ← perm_lookupKey htab.1 hperm.symm q, htab.2 q]

/-- Main T12 Theorem: `bucketAgg` is **exactly permutation-invariant** (canonical equality). -/
theorem bucketAgg_perm_invariant {xs ys : List (WinKey × Int)} (hp : List.Perm xs ys) :
    bucketAgg xs = bucketAgg ys := by
  have hx := bucketAgg_invariants xs
  have hy := bucketAgg_invariants ys
  refine strictlySorted_nonzero_unique hx.1 hy.1 hx.2.1 hy.2.1 (fun q => ?_)
  rw [hx.2.2 q, hy.2.2 q, sumForKey_perm hp q]

/-! ## Part 4: End-to-End Tumbling & Sliding Event-Stream Composition (T11 + T12) -/

structure TimedEvent where
  ts     : Int
  weight : Int
  deriving Repr, DecidableEq

def tumblingExpand (wsize : Int) (evs : List TimedEvent) : List (WinKey × Int) :=
  if wsize ≤ 0 then []
  else evs.map (fun ev =>
    let wb := tumblingBounds ev.ts wsize
    ((wb.startI64, wb.endI64), ev.weight))

def slidingExpand (wsize slide : Int) (evs : List TimedEvent) : List (WinKey × Int) :=
  evs.flatMap (fun ev =>
    (slidingBounds ev.ts wsize slide).map (fun wb => ((wb.startI64, wb.endI64), ev.weight)))

def tumblingWindowAgg (wsize : Int) (evs : List TimedEvent) : List (WinKey × Int) :=
  bucketAgg (tumblingExpand wsize evs)

def slidingWindowAgg (wsize slide : Int) (evs : List TimedEvent) : List (WinKey × Int) :=
  bucketAgg (slidingExpand wsize slide evs)

private theorem perm_flatMap {α β : Type} (f : α → List β) {xs ys : List α}
    (hp : List.Perm xs ys) : List.Perm (xs.flatMap f) (ys.flatMap f) := by
  induction hp with
  | nil => exact List.Perm.nil
  | cons x _ ih => simp only [List.flatMap_cons]; exact List.Perm.append_left (f x) ih
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.Perm.append_right (l.flatMap f) List.perm_append_comm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem sumForKey_ne_zero_mem {l : List (WinKey × Int)} {q : WinKey}
    (h : sumForKey l q ≠ 0) : ∃ w, (q, w) ∈ l := by
  induction l with
  | nil => exact False.elim (h rfl)
  | cons hd tl ih =>
    simp only [sumForKey] at h
    by_cases heq : hd.1 = q
    · exact ⟨hd.2, by rw [← heq]; exact List.mem_cons_self⟩
    · simp only [heq, ↓reduceIte, Int.zero_add] at h
      obtain ⟨w, hw⟩ := ih h
      exact ⟨w, List.mem_cons_of_mem _ hw⟩

/-- End-to-End T11+T12 Theorem: Tumbling window aggregation is permutation-invariant,
    strictly sorted, and every emitted bucket bound lies in `[INT64_MIN, INT64_MAX]`. -/
theorem tumblingWindowAgg_sound_and_perm_invariant {wsize : Int} (hw : 0 < wsize)
    {evs1 evs2 : List TimedEvent} (hp : List.Perm evs1 evs2) :
    tumblingWindowAgg wsize evs1 = tumblingWindowAgg wsize evs2 ∧
    StrictlySorted (tumblingWindowAgg wsize evs1) ∧
    ∀ p ∈ tumblingWindowAgg wsize evs1,
      InI64 p.1.1 ∧ InI64 p.1.2 ∧ p.1.1 ≤ p.1.2 ∧ p.2 ≠ 0 := by
  have hnot : ¬ (wsize ≤ 0) := by omega
  have hpermExp : List.Perm (tumblingExpand wsize evs1) (tumblingExpand wsize evs2) := by
    unfold tumblingExpand; simp only [hnot, ↓reduceIte]; exact hp.map _
  have hinv := bucketAgg_invariants (tumblingExpand wsize evs1)
  refine ⟨bucketAgg_perm_invariant hpermExp, hinv.1, fun p hp_mem => ?_⟩
  have hnz : p.2 ≠ 0 := hinv.2.1 p hp_mem
  have hsum : sumForKey (tumblingExpand wsize evs1) p.1 ≠ 0 := by
    rw [← hinv.2.2 p.1, strictlySorted_lookup_of_mem hinv.1 hp_mem]; exact hnz
  obtain ⟨_, hmem⟩ := sumForKey_ne_zero_mem hsum
  unfold tumblingExpand at hmem
  simp only [hnot, ↓reduceIte, List.mem_map] at hmem
  rcases hmem with ⟨ev, _, heq⟩
  have hk : p.1 = ((tumblingBounds ev.ts wsize).startI64, (tumblingBounds ev.ts wsize).endI64) :=
    (Prod.mk.inj heq).1.symm
  rw [hk]
  have htb := tumblingBounds_zero_overflow (ts := ev.ts) hw
  exact ⟨htb.1, htb.2.1, htb.2.2.1, hnz⟩

/-- End-to-End T11+T12 Theorem: Sliding window aggregation is exact permutation-invariant. -/
theorem slidingWindowAgg_perm_invariant (wsize slide : Int)
    {evs1 evs2 : List TimedEvent} (hp : List.Perm evs1 evs2) :
    slidingWindowAgg wsize slide evs1 = slidingWindowAgg wsize slide evs2 :=
  bucketAgg_perm_invariant (perm_flatMap _ hp)

/-! ## Part 5: Negative-Control Counterexamples (Necessity of Preconditions & Guards) -/

/-- Counterexample 1: Without clamping, `endExact` overflows `INT64_MAX` at `ts = INT64_MAX`. -/
theorem neg_unclamped_end_overflows_i64 :
    ¬ InI64 (tumblingBounds INT64_MAX 10).endExact := by decide

/-- Counterexample 2: Without clamping, `startExact` underflows `INT64_MIN` near `INT64_MIN`. -/
theorem neg_unclamped_start_underflows_i64 :
    ¬ InI64 (tumblingBounds (INT64_MIN + 1) 10).startExact := by decide

/-- Counterexample 3: Using clamped `endI64` instead of widened `endExact` in watermark checks
    spuriously drops an active event at `ts = INT64_MAX`, whereas `isLateExact` retains it. -/
theorem neg_clamped_watermark_spurious_drop :
    let wb := tumblingBounds INT64_MAX 10
    decide (wb.endI64 ≤ INT64_MAX - 0) = true ∧ isLateExact wb INT64_MAX 0 = false := by decide

/-- Counterexample 4: Without the O(B log B) sort phase, raw hash-table bucket lists are NOT
    permutation-invariant (swapping two distinct buckets changes the emitted order). -/
theorem neg_unsorted_table_not_perm_invariant :
    ∃ xs ys : List (WinKey × Int),
      List.Perm xs ys ∧ buildBucketTable xs ≠ buildBucketTable ys := by
  refine ⟨[((0, 10), 1), ((10, 20), 2)], [((10, 20), 2), ((0, 10), 1)], List.Perm.swap _ _ [], ?_⟩
  decide

/-- Counterexample 5: Without `wsize > 0`, strict upper-bound containment `ts < endExact` fails. -/
theorem neg_nonpositive_wsize_breaks_containment :
    ¬ (5 < (tumblingBounds 5 0).endExact) := by decide

end CodexT11T12WindowAggOverflowFreeSound
