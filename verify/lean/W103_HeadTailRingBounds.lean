/-!
# W103_HeadTailRingBounds

Self-contained, stdlib-only Lean 4 formalization of bounded ring-buffer
streaming `tail -n k` (and companion bounded `head -n k`) over a list `xs`.

Core kernel-checked theorems:
1. Ring-buffer well-formedness & O(k) capacity invariant:
   `(RingBuf.pushAll (RingBuf.empty k) xs).buf.size = min k xs.length` and `≤ k`.
2. Exact streaming `tail -n k` specification:
   `tailRing k xs = xs.drop (xs.length - k)`.
3. Exact output length bound:
   `(tailRing k xs).length = min k xs.length`.
4. Circular modulo-index readout equivalence & in-bounds access safety:
   `r.toListCircular = r.toList`, with every index strictly `< r.buf.size`.
5. Algebraic properties (`k = 0`, empty input, `xs.length ≤ k`, suffix dominance,
   idempotence, nested `tailRing`) and `head`/`tail` partition duality
   `headBounded (xs.length - k) xs ++ tailRing k xs = xs`.
-/

namespace W103.HeadTailRingBounds

universe u

/-! ## 1. Fixed-Capacity Ring Buffer Model -/

/-- Fixed-capacity circular ring buffer backing streaming `tail -n k`.
    While `buf.size < cap`, elements are appended and `writePos = buf.size`.
    Once full (`buf.size = cap`), incoming elements overwrite `buf[writePos]`
    and `writePos` advances modulo `cap`, always pointing to the oldest slot. -/
structure RingBuf (α : Type u) where
  cap      : Nat
  buf      : Array α
  writePos : Nat
  deriving Repr, BEq

/-- Structural invariant maintained by every ring-buffer operation. -/
structure RingBuf.WellFormed {α : Type u} (r : RingBuf α) : Prop where
  size_le_cap : r.buf.size ≤ r.cap
  writePos_ok :
    if r.cap = 0 then r.writePos = 0
    else if r.buf.size < r.cap then r.writePos = r.buf.size
    else r.writePos < r.cap

/-- Construct an empty ring buffer with maximum capacity `k`. -/
def RingBuf.empty (k : Nat) : RingBuf α :=
  { cap := k, buf := #[], writePos := 0 }

/-- Push one element into the bounded ring buffer, evicting the oldest element
    when the buffer is already at full capacity `r.cap`. -/
def RingBuf.push {α : Type u} (r : RingBuf α) (x : α) : RingBuf α :=
  if r.cap = 0 then
    r
  else if r.buf.size < r.cap then
    { cap := r.cap, buf := r.buf.push x, writePos := (r.writePos + 1) % r.cap }
  else if hw : r.writePos < r.buf.size then
    { cap := r.cap, buf := r.buf.set r.writePos x hw, writePos := (r.writePos + 1) % r.cap }
  else
    r

/-- Stream an entire list of elements left-to-right into a ring buffer. -/
def RingBuf.pushAll {α : Type u} (r : RingBuf α) (xs : List α) : RingBuf α :=
  xs.foldl RingBuf.push r

/-- Drain the ring buffer in oldest-to-newest (FIFO) order via slice rotation. -/
def RingBuf.toList {α : Type u} (r : RingBuf α) : List α :=
  if r.buf.size < r.cap then r.buf.toList
  else r.buf.toList.drop r.writePos ++ r.buf.toList.take r.writePos

/-- Starting slot index of the oldest element currently stored in the buffer. -/
def RingBuf.oldestIdx {α : Type u} (r : RingBuf α) : Nat :=
  if r.buf.size < r.cap then 0 else r.writePos

/-- Drain the ring buffer by explicit modulo-indexed circular array reads. -/
def RingBuf.toListCircular {α : Type u} (r : RingBuf α) : List α :=
  if hsz : r.buf.size = 0 then []
  else
    let start := r.oldestIdx
    (List.range r.buf.size).map fun i =>
      r.buf[(start + i) % r.buf.size]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hsz))

/-- Bounded ring-buffer `tail -n k` over a list `xs`. -/
def tailRing {α : Type u} (k : Nat) (xs : List α) : List α :=
  (RingBuf.pushAll (RingBuf.empty k) xs).toList

/-! ## 2. Auxiliary List Lemmas -/

private theorem list_drop_set_of_lt {α : Type u} :
    ∀ (l : List α) (w : Nat) (x : α), (l.set w x).drop (w + 1) = l.drop (w + 1)
  | [], _, _ => by simp
  | _ :: _, 0, _ => by simp
  | _ :: tl, w + 1, x => by
      simp only [List.set_cons_succ, List.drop_succ_cons]
      exact list_drop_set_of_lt tl w x

private theorem list_take_set_succ {α : Type u} :
    ∀ (l : List α) (w : Nat) (x : α), w < l.length → (l.set w x).take (w + 1) = l.take w ++ [x]
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, _ => by simp
  | _ :: tl, w + 1, x, h => by
      simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append]
      congr 1
      exact list_take_set_succ tl w x (Nat.lt_of_succ_lt_succ h)

private theorem list_set_last {α : Type u} :
    ∀ (l : List α) (w : Nat) (x : α), w + 1 = l.length → l.set w x = l.take w ++ [x]
  | [], _, _, h => by simp at h
  | [_], 0, _, _ => by simp
  | _ :: _ :: _, 0, _, h => by simp at h
  | _ :: tl, w + 1, x, h => by
      simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append]
      congr 1
      exact list_set_last tl w x (by simp at h; omega)

private theorem list_drop_one_append_drop {α : Type u} (l : List α) (w : Nat) (x : α)
    (hw : w < l.length) :
    ((l.drop w ++ l.take w) ++ [x]).drop 1 = l.drop (w + 1) ++ l.take w ++ [x] := by
  have hne : l.drop w ≠ [] := by
    intro h
    have hlen : (l.drop w).length = 0 := by simp [h]
    simp at hlen; omega
  cases hdw : l.drop w with
  | nil => exact False.elim (hne hdw)
  | cons a rest =>
      have hrest : rest = l.drop (w + 1) := by
        have hdrop1 : (l.drop w).drop 1 = l.drop (w + 1) := by rw [List.drop_drop, Nat.add_comm]
        rw [hdw] at hdrop1
        simpa using hdrop1
      simp [List.append_assoc, hrest]

private theorem drop_arith (len k : Nat) :
    (len - k) + (min k len + 1 - k) = (len + 1) - k := by omega

/-! ## 3. Well-Formedness & Single-Step Push Correctness -/

theorem RingBuf.wellFormed_empty (k : Nat) : (RingBuf.empty (α := α) k).WellFormed := by
  refine ⟨Nat.zero_le k, ?_⟩
  by_cases hk : k = 0
  · simp [RingBuf.empty, hk]
  · simp [RingBuf.empty, hk, Nat.pos_of_ne_zero hk]

theorem RingBuf.push_cap {α : Type u} (r : RingBuf α) (x : α) :
    (r.push x).cap = r.cap := by
  unfold RingBuf.push
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem RingBuf.push_wellFormed {α : Type u} (r : RingBuf α) (x : α)
    (h : r.WellFormed) : (r.push x).WellFormed := by
  unfold RingBuf.push
  split
  · exact h
  · rename_i hcap
    split
    · rename_i hlt
      have hw : r.writePos = r.buf.size := by
        have hwo := h.writePos_ok; simp [hcap, hlt] at hwo; exact hwo
      refine ⟨by simp only [Array.size_push]; omega, ?_⟩
      simp only [hcap, ↓reduceIte, Array.size_push]
      split
      · rename_i hlt'; rw [hw, Nat.mod_eq_of_lt hlt']
      · exact Nat.mod_lt _ (Nat.pos_of_ne_zero hcap)
    · rename_i hge
      have hsz : r.buf.size = r.cap := by have := h.size_le_cap; omega
      have hw_lt : r.writePos < r.buf.size := by
        have hwo := h.writePos_ok; simp [hcap, hge] at hwo; omega
      simp only [hw_lt, ↓reduceDIte]
      refine ⟨by simp [hsz], ?_⟩
      simp only [hcap, ↓reduceIte, Array.size_set, hge]
      exact Nat.mod_lt _ (Nat.pos_of_ne_zero hcap)

theorem RingBuf.push_buf_size {α : Type u} (r : RingBuf α) (x : α) (h : r.WellFormed) :
    (r.push x).buf.size = min r.cap (r.buf.size + 1) := by
  unfold RingBuf.push
  split
  · have := h.size_le_cap; omega
  · rename_i hcap
    split
    · simp only [Array.size_push]; omega
    · rename_i hge
      have hsz : r.buf.size = r.cap := by have := h.size_le_cap; omega
      have hw_lt : r.writePos < r.buf.size := by
        have hwo := h.writePos_ok; simp [hcap, hge] at hwo; omega
      simp only [hw_lt, ↓reduceDIte, Array.size_set]; omega

theorem RingBuf.toList_length {α : Type u} (r : RingBuf α) (h : r.WellFormed) :
    r.toList.length = r.buf.size := by
  unfold RingBuf.toList
  split
  · simp
  · rename_i hge
    have hsz : r.buf.size = r.cap := by have := h.size_le_cap; omega
    by_cases hcap : r.cap = 0
    · have h0 : r.buf.size = 0 := by omega
      have hw0 : r.writePos = 0 := by have hwo := h.writePos_ok; simp [hcap] at hwo; exact hwo
      simp [hw0, h0]
    · have hw_lt : r.writePos < r.buf.size := by
        have hwo := h.writePos_ok; simp [hcap, hge] at hwo; omega
      simp only [List.length_append, List.length_drop, List.length_take, Array.length_toList]
      omega

theorem RingBuf.toList_push {α : Type u} (r : RingBuf α) (x : α) (h : r.WellFormed) :
    (r.push x).toList = (r.toList ++ [x]).drop ((r.toList.length + 1) - r.cap) := by
  have hlen := r.toList_length h
  rw [hlen]
  unfold RingBuf.push
  split
  · rename_i hcap
    have hsz : r.buf.size = 0 := by have := h.size_le_cap; omega
    have hnil : r.toList = [] := by rw [← List.length_eq_zero_iff, hlen, hsz]
    simp [hnil, hcap, hsz]
  · rename_i hcap
    split
    · rename_i hlt
      have hw : r.writePos = r.buf.size := by
        have hwo := h.writePos_ok; simp [hcap, hlt] at hwo; exact hwo
      have hsub : r.buf.size + 1 - r.cap = 0 := by omega
      have htl : r.toList = r.buf.toList := by simp [RingBuf.toList, hlt]
      rw [hsub, List.drop_zero, htl]
      unfold RingBuf.toList
      simp only [Array.size_push]
      split
      · simp [Array.toList_push]
      · have heq : r.buf.size + 1 = r.cap := by omega
        have hmod : (r.writePos + 1) % r.cap = 0 := by rw [hw, heq, Nat.mod_self]
        simp [hmod, Array.toList_push]
    · rename_i hge
      have hsz : r.buf.size = r.cap := by have := h.size_le_cap; omega
      have hw_lt : r.writePos < r.buf.size := by
        have hwo := h.writePos_ok; simp [hcap, hge] at hwo; omega
      have hsub : r.buf.size + 1 - r.cap = 1 := by omega
      have htl : r.toList = r.buf.toList.drop r.writePos ++ r.buf.toList.take r.writePos := by
        simp [RingBuf.toList, hge]
      simp only [hw_lt, ↓reduceDIte]
      rw [hsub, htl]
      have hlw : r.writePos < r.buf.toList.length := by simpa using hw_lt
      rw [list_drop_one_append_drop r.buf.toList r.writePos x hlw]
      unfold RingBuf.toList
      simp only [Array.size_set, hge, ↓reduceIte, Array.toList_set]
      by_cases hwrap : r.writePos + 1 < r.cap
      · rw [Nat.mod_eq_of_lt hwrap, list_drop_set_of_lt,
            list_take_set_succ r.buf.toList r.writePos x hlw]
        simp [List.append_assoc]
      · have hlast : r.writePos + 1 = r.buf.toList.length := by
          simp only [Array.length_toList]; omega
        have hmod : (r.writePos + 1) % r.cap = 0 := by
          have : r.writePos + 1 = r.cap := by omega
          rw [this, Nat.mod_self]
        have hdrop_empty : r.buf.toList.drop (r.writePos + 1) = [] := by
          rw [List.drop_eq_nil_iff]; omega
        rw [hmod, List.drop_zero, List.take_zero, List.append_nil,
            list_set_last r.buf.toList r.writePos x hlast, hdrop_empty, List.nil_append]

/-! ## 4. Main Streaming `tail -n k` Theorems -/

private theorem pushAll_step_inv {α : Type u} (k : Nat) :
    ∀ (xs acc : List α) (r : RingBuf α),
      r.WellFormed → r.cap = k → r.toList = acc.drop (acc.length - k) →
      (r.pushAll xs).WellFormed ∧ (r.pushAll xs).cap = k ∧
      (r.pushAll xs).toList = (acc ++ xs).drop ((acc ++ xs).length - k)
  | [], acc, r, hwf, hcap, hinv => by simp [RingBuf.pushAll, hwf, hcap, hinv]
  | x :: xs, acc, r, hwf, hcap, hinv => by
      have hwf' : (r.push x).WellFormed := r.push_wellFormed x hwf
      have hcap' : (r.push x).cap = k := by rw [r.push_cap, hcap]
      have hto' : (r.push x).toList = (acc ++ [x]).drop ((acc ++ [x]).length - k) := by
        rw [r.toList_push x hwf, hcap, hinv]
        have hlen_drop : (acc.drop (acc.length - k)).length = min k acc.length := by
          simp only [List.length_drop]; omega
        rw [hlen_drop, ← List.drop_append_of_le_length (Nat.sub_le acc.length k),
            List.drop_drop, drop_arith acc.length k]
        simp
      have ih := pushAll_step_inv k xs (acc ++ [x]) (r.push x) hwf' hcap' hto'
      simpa [RingBuf.pushAll, List.foldl_cons, List.append_assoc] using ih

/-- Main Theorem 1: Bounded ring-buffer `tail -n k` equals `xs.drop (xs.length - k)`. -/
theorem tailRing_eq_drop {α : Type u} (k : Nat) (xs : List α) :
    tailRing k xs = xs.drop (xs.length - k) := by
  have h := pushAll_step_inv k xs [] (RingBuf.empty k)
    (RingBuf.wellFormed_empty k) rfl (by simp [RingBuf.empty, RingBuf.toList])
  simpa [tailRing] using h.2.2

/-- Main Theorem 2: Output length of bounded ring-buffer `tail -n k` is `min k xs.length`. -/
theorem tailRing_length {α : Type u} (k : Nat) (xs : List α) :
    (tailRing k xs).length = min k xs.length := by
  rw [tailRing_eq_drop, List.length_drop]; omega

/-- Main Theorem 3: The ring buffer remains well-formed after streaming any list. -/
theorem pushAll_empty_wellFormed {α : Type u} (k : Nat) (xs : List α) :
    (RingBuf.pushAll (RingBuf.empty k) xs).WellFormed :=
  (pushAll_step_inv k xs [] (RingBuf.empty k)
    (RingBuf.wellFormed_empty k) rfl (by simp [RingBuf.empty, RingBuf.toList])).1

/-- Main Theorem 4: Internal backing array size is `min k xs.length` (O(k) memory bound). -/
theorem pushAll_empty_buf_size {α : Type u} (k : Nat) (xs : List α) :
    (RingBuf.pushAll (RingBuf.empty k) xs).buf.size = min k xs.length := by
  rw [← RingBuf.toList_length _ (pushAll_empty_wellFormed k xs)]
  exact tailRing_length k xs

theorem pushAll_empty_buf_size_le {α : Type u} (k : Nat) (xs : List α) :
    (RingBuf.pushAll (RingBuf.empty k) xs).buf.size ≤ k := by
  rw [pushAll_empty_buf_size]; exact Nat.min_le_left k xs.length

/-! ## 5. Circular Modulo-Index Readout Equivalence -/

private theorem range_map_eq_drop_append_take {α : Type u} (a : Array α) (w : Nat)
    (hsz : a.size ≠ 0) (hw : w < a.size) :
    ((List.range a.size).map fun i =>
      a[(w + i) % a.size]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hsz))) =
      a.toList.drop w ++ a.toList.take w := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_append, List.length_drop,
               List.length_take, Array.length_toList]
    omega
  · intro i hi1 hi2
    have hi : i < a.size := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range]
    by_cases hlt : i < a.size - w
    · have hmod : (w + i) % a.size = w + i := Nat.mod_eq_of_lt (by omega)
      have hlt' : i < (a.toList.drop w).length := by simp; omega
      rw [List.getElem_append_left hlt', List.getElem_drop]
      simp [hmod]
    · have hmod : (w + i) % a.size = w + i - a.size := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hge' : (a.toList.drop w).length ≤ i := by simp; omega
      rw [List.getElem_append_right hge', List.getElem_take]
      simp only [hmod, Array.getElem_toList]
      congr 1
      simp only [List.length_drop, Array.length_toList]
      omega

/-- Circular modulo-indexed readout matches the slice-rotation readout `toList`. -/
theorem RingBuf.toListCircular_eq_toList {α : Type u} (r : RingBuf α) (h : r.WellFormed) :
    r.toListCircular = r.toList := by
  unfold RingBuf.toListCircular RingBuf.toList RingBuf.oldestIdx
  by_cases hsz : r.buf.size = 0
  · simp only [hsz, ↓reduceDIte]
    have hnil : r.buf.toList = [] := by rw [← List.length_eq_zero_iff]; simpa using hsz
    split <;> simp [hnil]
  · simp only [hsz, ↓reduceDIte]
    split
    · simpa using range_map_eq_drop_append_take r.buf 0 hsz (Nat.pos_of_ne_zero hsz)
    · rename_i hge
      have hcap : r.cap ≠ 0 := by have := h.size_le_cap; omega
      have hw : r.writePos < r.buf.size := by
        have hwo := h.writePos_ok; simp [hcap, hge] at hwo; have := h.size_le_cap; omega
      exact range_map_eq_drop_append_take r.buf r.writePos hsz hw

theorem tailRing_circular_eq_drop {α : Type u} (k : Nat) (xs : List α) :
    (RingBuf.pushAll (RingBuf.empty k) xs).toListCircular = xs.drop (xs.length - k) := by
  rw [RingBuf.toListCircular_eq_toList _ (pushAll_empty_wellFormed k xs)]
  exact tailRing_eq_drop k xs

/-! ## 6. Algebraic Properties & Bounded `head -n k` Duality -/

theorem tailRing_zero {α : Type u} (xs : List α) : tailRing 0 xs = [] := by
  rw [tailRing_eq_drop]; simp

theorem tailRing_nil {α : Type u} (k : Nat) : tailRing (α := α) k [] = [] := by
  rw [tailRing_eq_drop]; simp

theorem tailRing_of_le {α : Type u} {k : Nat} {xs : List α} (h : xs.length ≤ k) :
    tailRing k xs = xs := by
  rw [tailRing_eq_drop, Nat.sub_eq_zero_of_le h, List.drop_zero]

theorem tailRing_self {α : Type u} (xs : List α) : tailRing xs.length xs = xs :=
  tailRing_of_le (Nat.le_refl _)

theorem tailRing_append_right {α : Type u} {k : Nat} (xs ys : List α) (h : k ≤ ys.length) :
    tailRing k (xs ++ ys) = tailRing k ys := by
  rw [tailRing_eq_drop, tailRing_eq_drop, List.length_append, List.drop_append]
  have hnil : xs.drop (xs.length + ys.length - k) = [] := by
    rw [List.drop_eq_nil_iff]; omega
  rw [hnil, List.nil_append]
  congr 1; omega

theorem tailRing_tailRing {α : Type u} (k₁ k₂ : Nat) (xs : List α) :
    tailRing k₁ (tailRing k₂ xs) = tailRing (min k₁ k₂) xs := by
  rw [tailRing_eq_drop, tailRing_eq_drop, tailRing_eq_drop, List.drop_drop, List.length_drop]
  congr 1; omega

theorem tailRing_idempotent {α : Type u} (k : Nat) (xs : List α) :
    tailRing k (tailRing k xs) = tailRing k xs := by
  rw [tailRing_tailRing, Nat.min_self]

/-- Streaming bounded `head -n k`: buffers at most `k` elements and ignores the rest. -/
def headStep {α : Type u} (k : Nat) (acc : Array α) (x : α) : Array α :=
  if acc.size < k then acc.push x else acc

def headBounded {α : Type u} (k : Nat) (xs : List α) : List α :=
  (xs.foldl (headStep k) #[]).toList

private theorem headStep_foldl_inv {α : Type u} (k : Nat) :
    ∀ (xs pref : List α) (acc : Array α),
      acc.toList = pref.take k →
      (xs.foldl (headStep k) acc).toList = (pref ++ xs).take k
  | [], pref, acc, hinv => by simp [hinv]
  | x :: xs, pref, acc, hinv => by
      have hinv' : (headStep k acc x).toList = (pref ++ [x]).take k := by
        unfold headStep
        have hlen : acc.size = min k pref.length := by
          have := congrArg List.length hinv
          simpa [List.length_take] using this
        split
        · rename_i hlt
          have hpref : pref.length < k := by omega
          rw [Array.toList_push, hinv, List.take_of_length_le (Nat.le_of_lt hpref),
              List.take_of_length_le (by simp; omega)]
        · rename_i hge
          rw [hinv, List.take_append_of_le_length (by omega)]
      have ih := headStep_foldl_inv k xs (pref ++ [x]) (headStep k acc x) hinv'
      simpa [List.foldl_cons, List.append_assoc] using ih

theorem headBounded_eq_take {α : Type u} (k : Nat) (xs : List α) :
    headBounded k xs = xs.take k := by
  simpa [headBounded] using headStep_foldl_inv k xs [] #[] (by simp)

theorem headBounded_length {α : Type u} (k : Nat) (xs : List α) :
    (headBounded k xs).length = min k xs.length := by
  rw [headBounded_eq_take, List.length_take]

/-- Head/tail partition duality: taking the first `xs.length - k` elements and
    concatenating `tail -n k` reconstructs `xs` losslessly. -/
theorem head_tail_partition {α : Type u} (k : Nat) (xs : List α) :
    headBounded (xs.length - k) xs ++ tailRing k xs = xs := by
  rw [headBounded_eq_take, tailRing_eq_drop, List.take_append_drop]

/-! ## 7. Kernel-Checked Concrete Test Vectors -/

theorem test_tailRing_zero : tailRing 0 [1, 2, 3, 4] = [] := rfl
theorem test_tailRing_nil : tailRing (α := Nat) 3 [] = [] := rfl
theorem test_tailRing_underfull : tailRing 5 [10, 20, 30] = [10, 20, 30] := rfl
theorem test_tailRing_exact : tailRing 3 [10, 20, 30] = [10, 20, 30] := rfl
theorem test_tailRing_wrap_once : tailRing 3 [1, 2, 3, 4] = [2, 3, 4] := rfl
theorem test_tailRing_wrap_multi : tailRing 3 [1, 2, 3, 4, 5, 6, 7, 8] = [6, 7, 8] := rfl
theorem test_tailRing_cap_one : tailRing 1 [1, 2, 3, 4, 5] = [5] := rfl
theorem test_circular_wrap_multi :
    (RingBuf.pushAll (RingBuf.empty 3) [1, 2, 3, 4, 5, 6, 7, 8]).toListCircular = [6, 7, 8] := rfl
theorem test_head_tail_partition :
    headBounded (8 - 3) [1, 2, 3, 4, 5, 6, 7, 8] ++ tailRing 3 [1, 2, 3, 4, 5, 6, 7, 8] =
      [1, 2, 3, 4, 5, 6, 7, 8] := rfl

end W103.HeadTailRingBounds
