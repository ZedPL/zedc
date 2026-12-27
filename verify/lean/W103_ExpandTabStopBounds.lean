/-!
# W103_ExpandTabStopBounds

Self-contained, stdlib-only Lean 4 formalization of fixed-width tab expansion
(`tabsize ≥ 1`) matching `zed/lib/coreutils/cu_expand.zed` and POSIX `expand(1)`.

Core kernel-checked theorems:
1. Exact equivalence between remainder-based expansion (`col + (tabsize - col % tabsize)`)
   and division-based tab stops (`(col / tabsize + 1) * tabsize`).
2. Every expanded tab strictly advances the column (`col' > col`), lands on a multiple
   of `tabsize` (`col' % tabsize = 0`), advances by `1 ≤ adv ≤ tabsize` spaces, and is
   the unique least multiple of `tabsize` strictly greater than `col`.
3. Monotonicity, tab-at-stop behavior (`col % tabsize = 0 → col' = col + tabsize`),
   iterated consecutive tabs, and `tabsize = 1` unit advance.
4. Byte-stream expansion model (`stepByte` / `expandBytes`): every tab transition
   advances to the next multiple of `tabsize`, emits `col' - col` ASCII spaces,
   eliminates all tab bytes in full-expansion mode, preserves chunk-streaming
   compositionality, conserves column-to-length alignment on single lines without
   backspaces, and bounds output expansion by `bs.length * tabsize`.
5. Concrete kernel-checked vectors and a negative control showing `tabsize = 0`
   violates strict column advance.
-/

namespace W103.ExpandTabStopBounds

/-! ## 1. Fixed-Width Tab-Stop Arithmetic -/

/-- Number of spaces emitted to advance from 0-based column `col` to the next
    fixed-width tab stop of width `tabsize`. -/
def tabAdvance (col tabsize : Nat) : Nat :=
  tabsize - col % tabsize

/-- Next tab-stop column via remainder advance: `col + (tabsize - col % tabsize)`. -/
def nextTabStop (col tabsize : Nat) : Nat :=
  col + tabAdvance col tabsize

/-- Next tab-stop column via integer division, matching `cu_expand.zed`:
    `(col / tabsize + 1) * tabsize`. -/
def nextTabStopDiv (col tabsize : Nat) : Nat :=
  (col / tabsize + 1) * tabsize

/-- Iterated application of `nextTabStop` for `k` consecutive horizontal tabs. -/
def iterNextTabStop (col tabsize : Nat) : Nat → Nat
  | 0 => col
  | k + 1 => iterNextTabStop (nextTabStop col tabsize) tabsize k

theorem tabAdvance_pos (col tabsize : Nat) (ht : tabsize ≥ 1) :
    1 ≤ tabAdvance col tabsize := by
  unfold tabAdvance
  have hlt : col % tabsize < tabsize := Nat.mod_lt col (by omega)
  omega

theorem tabAdvance_le (col tabsize : Nat) :
    tabAdvance col tabsize ≤ tabsize := by
  unfold tabAdvance
  omega

theorem tabAdvance_bounds (col tabsize : Nat) (ht : tabsize ≥ 1) :
    1 ≤ tabAdvance col tabsize ∧ tabAdvance col tabsize ≤ tabsize :=
  ⟨tabAdvance_pos col tabsize ht, tabAdvance_le col tabsize⟩

/-- Equivalence of remainder-based and division-based fixed-width tab-stop formulas. -/
theorem nextTabStop_eq_div (col tabsize : Nat) (ht : tabsize ≥ 1) :
    nextTabStop col tabsize = nextTabStopDiv col tabsize := by
  unfold nextTabStop tabAdvance nextTabStopDiv
  have hdiv : tabsize * (col / tabsize) + col % tabsize = col := Nat.div_add_mod col tabsize
  have hlt : col % tabsize < tabsize := Nat.mod_lt col (by omega)
  have hmul : (col / tabsize + 1) * tabsize = tabsize * (col / tabsize) + tabsize := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  omega

/-- Every expanded tab strictly advances the column: `col' > col`. -/
theorem nextTabStop_gt (col tabsize : Nat) (ht : tabsize ≥ 1) :
    nextTabStop col tabsize > col := by
  unfold nextTabStop
  have hpos := tabAdvance_pos col tabsize ht
  omega

/-- Every expanded tab advances by at most `tabsize` columns. -/
theorem nextTabStop_le (col tabsize : Nat) :
    nextTabStop col tabsize ≤ col + tabsize := by
  unfold nextTabStop
  have hle := tabAdvance_le col tabsize
  omega

/-- Every expanded tab lands on an exact multiple of `tabsize`: `col' % tabsize = 0`. -/
theorem nextTabStop_mod_zero (col tabsize : Nat) (ht : tabsize ≥ 1) :
    nextTabStop col tabsize % tabsize = 0 := by
  rw [nextTabStop_eq_div col tabsize ht]
  unfold nextTabStopDiv
  exact Nat.mul_mod_left (col / tabsize + 1) tabsize

/-- Minimality: `nextTabStop col tabsize` is the least multiple of `tabsize`
    strictly greater than `col`. -/
theorem nextTabStop_is_next_multiple (col tabsize m : Nat) (ht : tabsize ≥ 1)
    (hgt : m > col) (hmod : m % tabsize = 0) :
    nextTabStop col tabsize ≤ m := by
  rw [nextTabStop_eq_div col tabsize ht]
  unfold nextTabStopDiv
  have hm : tabsize * (m / tabsize) + m % tabsize = m := Nat.div_add_mod m tabsize
  have hc : tabsize * (col / tabsize) + col % tabsize = col := Nat.div_add_mod col tabsize
  have hdiv_lt : col / tabsize < m / tabsize := by
    cases Nat.lt_or_ge (col / tabsize) (m / tabsize) with
    | inl hlt => exact hlt
    | inr hle =>
      have hmul : tabsize * (m / tabsize) ≤ tabsize * (col / tabsize) :=
        Nat.mul_le_mul_left tabsize hle
      omega
  have hmul_le : (col / tabsize + 1) * tabsize ≤ (m / tabsize) * tabsize :=
    Nat.mul_le_mul_right tabsize hdiv_lt
  rw [Nat.mul_comm (m / tabsize) tabsize] at hmul_le
  omega

/-- Full specification theorem: `col' = nextTabStop col tabsize` satisfies
    `col' > col`, `col' % tabsize = 0`, `col' ≤ col + tabsize`, and minimality. -/
theorem nextTabStop_spec (col tabsize : Nat) (ht : tabsize ≥ 1) :
    nextTabStop col tabsize > col ∧
    nextTabStop col tabsize % tabsize = 0 ∧
    nextTabStop col tabsize ≤ col + tabsize ∧
    (∀ m : Nat, m > col → m % tabsize = 0 → nextTabStop col tabsize ≤ m) :=
  ⟨nextTabStop_gt col tabsize ht,
   nextTabStop_mod_zero col tabsize ht,
   nextTabStop_le col tabsize,
   fun m hgt hmod => nextTabStop_is_next_multiple col tabsize m ht hgt hmod⟩

/-- Uniqueness of the next tab stop: any `col'` that is the least multiple of
    `tabsize` strictly greater than `col` equals `nextTabStop col tabsize`. -/
theorem nextTabStop_unique (col tabsize col' : Nat) (ht : tabsize ≥ 1)
    (hgt : col' > col) (hmod : col' % tabsize = 0)
    (hmin : ∀ m : Nat, m > col → m % tabsize = 0 → col' ≤ m) :
    col' = nextTabStop col tabsize := by
  have h1 := nextTabStop_is_next_multiple col tabsize col' ht hgt hmod
  have h2 := hmin (nextTabStop col tabsize)
    (nextTabStop_gt col tabsize ht) (nextTabStop_mod_zero col tabsize ht)
  omega

/-- Starting directly on a tab stop advances by a full `tabsize` columns. -/
theorem nextTabStop_at_multiple (col tabsize : Nat) (hmod : col % tabsize = 0) :
    nextTabStop col tabsize = col + tabsize := by
  unfold nextTabStop tabAdvance
  rw [hmod]
  omega

/-- Monotonicity of `nextTabStop` with respect to starting column. -/
theorem nextTabStop_monotone (col₁ col₂ tabsize : Nat) (ht : tabsize ≥ 1) (hle : col₁ ≤ col₂) :
    nextTabStop col₁ tabsize ≤ nextTabStop col₂ tabsize := by
  apply nextTabStop_is_next_multiple col₁ tabsize (nextTabStop col₂ tabsize) ht
  · have hgt := nextTabStop_gt col₂ tabsize ht
    omega
  · exact nextTabStop_mod_zero col₂ tabsize ht

/-- Unit tab width (`tabsize = 1`) always advances by 1 column. -/
theorem nextTabStop_tabsize_one (col : Nat) :
    nextTabStop col 1 = col + 1 := by
  unfold nextTabStop tabAdvance
  rw [Nat.mod_one]

/-- Two consecutive tabs land exactly `tabsize` columns past the first tab stop. -/
theorem nextTabStop_consecutive (col tabsize : Nat) (ht : tabsize ≥ 1) :
    nextTabStop (nextTabStop col tabsize) tabsize = nextTabStop col tabsize + tabsize :=
  nextTabStop_at_multiple (nextTabStop col tabsize) tabsize (nextTabStop_mod_zero col tabsize ht)

/-- Closed form for `k + 1` consecutive tabs from column `col`. -/
theorem iterNextTabStop_succ (col tabsize k : Nat) (ht : tabsize ≥ 1) :
    iterNextTabStop col tabsize (k + 1) = nextTabStop col tabsize + k * tabsize := by
  induction k generalizing col with
  | zero =>
    simp [iterNextTabStop]
  | succ k ih =>
    change iterNextTabStop (nextTabStop col tabsize) tabsize (k + 1) =
      nextTabStop col tabsize + (k + 1) * tabsize
    rw [ih (nextTabStop col tabsize)]
    rw [nextTabStop_consecutive col tabsize ht]
    rw [Nat.succ_mul]
    omega

/-- After `k + 1` consecutive tabs, the column is strictly greater than `col`
    and aligned to `tabsize`. -/
theorem iterNextTabStop_bounds (col tabsize k : Nat) (ht : tabsize ≥ 1) :
    iterNextTabStop col tabsize (k + 1) > col ∧
    iterNextTabStop col tabsize (k + 1) % tabsize = 0 := by
  rw [iterNextTabStop_succ col tabsize k ht]
  have hgt := nextTabStop_gt col tabsize ht
  have hmod := nextTabStop_mod_zero col tabsize ht
  constructor
  · omega
  · rw [Nat.add_mod, hmod, Nat.mul_mod_left]
    simp

/-! ## 2. Byte-Stream Tab Expansion Model -/

/-- ASCII backspace (`'\b'`, 0x08). -/
def byteBS : UInt8 := 8

/-- ASCII horizontal tab (`'\t'`, 0x09). -/
def byteTab : UInt8 := 9

/-- ASCII line feed (`'\n'`, 0x0A). -/
def byteNL : UInt8 := 10

/-- ASCII space (`' '`, 0x20). -/
def byteSpace : UInt8 := 32

/-- Streaming state for fixed-width tab expansion over ASCII/single-column bytes. -/
structure ExpandState where
  col : Nat
  inLeading : Bool
  out : List UInt8
  deriving Repr, DecidableEq

/-- Initial streaming state at column 0 in leading-blank mode with empty output. -/
def ExpandState.init : ExpandState :=
  { col := 0, inLeading := true, out := [] }

/-- Bytes emitted for a single input byte at `(col, inLeading)`. -/
def emitForByte (tabsize : Nat) (initialOnly : Bool) (col : Nat) (inLeading : Bool) (b : UInt8) :
    List UInt8 :=
  if b == byteTab then
    if !initialOnly || inLeading then List.replicate (tabAdvance col tabsize) byteSpace
    else [byteTab]
  else
    [b]

/-- Single-byte transition of the fixed-width tab-expansion automaton. -/
def stepByte (tabsize : Nat) (initialOnly : Bool) (st : ExpandState) (b : UInt8) : ExpandState :=
  let emitted := emitForByte tabsize initialOnly st.col st.inLeading b
  if b == byteTab then
    { col := nextTabStop st.col tabsize
      inLeading := if !initialOnly || st.inLeading then st.inLeading else false
      out := st.out ++ emitted }
  else if b == byteNL then
    { col := 0, inLeading := true, out := st.out ++ emitted }
  else if b == byteBS then
    { col := st.col - 1, inLeading := false, out := st.out ++ emitted }
  else if b == byteSpace then
    { col := st.col + 1, inLeading := st.inLeading, out := st.out ++ emitted }
  else
    { col := st.col + 1, inLeading := false, out := st.out ++ emitted }

/-- Expand a stream of bytes sequentially from state `st`. -/
def expandBytes (tabsize : Nat) (initialOnly : Bool) (st : ExpandState) :
    List UInt8 → ExpandState
  | [] => st
  | b :: bs => expandBytes tabsize initialOnly (stepByte tabsize initialOnly st b) bs

/-- Convenience one-shot expansion from `ExpandState.init`. -/
def expandAll (tabsize : Nat) (initialOnly : Bool) (bs : List UInt8) : List UInt8 :=
  (expandBytes tabsize initialOnly ExpandState.init bs).out

/-! ## 3. Stream & Automaton Soundness Theorems -/

/-- Every tab transition advances the state's column to the next multiple of `tabsize`. -/
theorem stepByte_tab_column (tabsize : Nat) (initialOnly : Bool) (st : ExpandState)
    (ht : tabsize ≥ 1) :
    let st' := stepByte tabsize initialOnly st byteTab
    st'.col > st.col ∧
    st'.col % tabsize = 0 ∧
    st'.col ≤ st.col + tabsize ∧
    (∀ m : Nat, m > st.col → m % tabsize = 0 → st'.col ≤ m) := by
  dsimp only [stepByte]
  simp only [beq_self_eq_true, ↓reduceIte]
  exact nextTabStop_spec st.col tabsize ht

/-- When a tab is expanded (`!initialOnly || st.inLeading`), the emitted bytes are
    exactly `st'.col - st.col` ASCII spaces, with `1 ≤ count ≤ tabsize`. -/
theorem stepByte_tab_emitted_spaces (tabsize : Nat) (initialOnly : Bool) (st : ExpandState)
    (ht : tabsize ≥ 1) (hexp : (!initialOnly || st.inLeading) = true) :
    let st' := stepByte tabsize initialOnly st byteTab
    let emitted := emitForByte tabsize initialOnly st.col st.inLeading byteTab
    emitted = List.replicate (st'.col - st.col) byteSpace ∧
    1 ≤ emitted.length ∧
    emitted.length ≤ tabsize ∧
    (∀ c ∈ emitted, c = byteSpace) := by
  dsimp only [stepByte, emitForByte]
  simp only [beq_self_eq_true, ↓reduceIte, hexp]
  have hsub : nextTabStop st.col tabsize - st.col = tabAdvance st.col tabsize := by
    unfold nextTabStop
    omega
  refine ⟨by rw [hsub], ?_, ?_, ?_⟩
  · simp only [List.length_replicate]
    exact tabAdvance_pos st.col tabsize ht
  · simp only [List.length_replicate]
    exact tabAdvance_le st.col tabsize
  · intro c hc
    exact List.eq_of_mem_replicate hc

/-- Newline resets the column to `0` (already aligned to `tabsize`) and restores leading mode. -/
theorem stepByte_newline_reset (tabsize : Nat) (initialOnly : Bool) (st : ExpandState) :
    let st' := stepByte tabsize initialOnly st byteNL
    st'.col = 0 ∧ st'.col % tabsize = 0 ∧ st'.inLeading = true := by
  dsimp only [stepByte]
  have hne : (byteNL == byteTab) = false := rfl
  simp [hne]

/-- Backspace decrements column saturating at `0` and leaves leading-blank mode. -/
theorem stepByte_backspace_col (tabsize : Nat) (initialOnly : Bool) (st : ExpandState) :
    let st' := stepByte tabsize initialOnly st byteBS
    st'.col = st.col - 1 ∧ st'.col ≤ st.col ∧ st'.inLeading = false := by
  dsimp only [stepByte]
  have h1 : (byteBS == byteTab) = false := rfl
  have h2 : (byteBS == byteNL) = false := rfl
  simp [h1, h2]

/-- Streaming chunk compositionality: expanding `xs ++ ys` in one pass equals
    feeding `xs` and then `ys`. -/
theorem expandBytes_append (tabsize : Nat) (initialOnly : Bool) (st : ExpandState)
    (xs ys : List UInt8) :
    expandBytes tabsize initialOnly st (xs ++ ys) =
      expandBytes tabsize initialOnly (expandBytes tabsize initialOnly st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, expandBytes]
    exact ih (stepByte tabsize initialOnly st x)

/-- In full-expansion mode (`initialOnly = false`), no single step ever emits `byteTab`. -/
theorem emitForByte_full_no_tab (tabsize col : Nat) (inLeading : Bool) (b : UInt8) :
    byteTab ∉ emitForByte tabsize false col inLeading b := by
  unfold emitForByte
  by_cases h : b = byteTab
  · subst h
    simp only [beq_self_eq_true, Bool.not_false, Bool.true_or, ↓reduceIte]
    intro hmem
    have heq := List.eq_of_mem_replicate hmem
    exact absurd heq (by decide)
  · have hbeq : (b == byteTab) = false := beq_false_of_ne h
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
    intro heq
    exact h heq.symm

private theorem stepByte_out_eq (tabsize : Nat) (initialOnly : Bool) (st : ExpandState) (b : UInt8) :
    (stepByte tabsize initialOnly st b).out =
      st.out ++ emitForByte tabsize initialOnly st.col st.inLeading b := by
  unfold stepByte
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

/-- In full-expansion mode (`initialOnly = false`), expanding any byte stream from a
    tab-free accumulator produces a tab-free output. -/
theorem expandBytes_full_no_tabs (tabsize : Nat) (st : ExpandState) (bs : List UInt8)
    (hinit : byteTab ∉ st.out) :
    byteTab ∉ (expandBytes tabsize false st bs).out := by
  induction bs generalizing st with
  | nil => exact hinit
  | cons b bs ih =>
    simp only [expandBytes]
    apply ih
    rw [stepByte_out_eq]
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hinit h1
    · exact emitForByte_full_no_tab tabsize st.col st.inLeading b h2

/-- Corollary: `expandAll tabsize false bs` contains zero horizontal tab bytes. -/
theorem expandAll_full_no_tabs (tabsize : Nat) (bs : List UInt8) :
    byteTab ∉ expandAll tabsize false bs :=
  expandBytes_full_no_tabs tabsize ExpandState.init bs (by simp [ExpandState.init])

/-- Every single-byte step emits at most `tabsize` bytes (when `tabsize ≥ 1`). -/
theorem emitForByte_length_le (tabsize : Nat) (initialOnly : Bool) (col : Nat)
    (inLeading : Bool) (b : UInt8) (ht : tabsize ≥ 1) :
    (emitForByte tabsize initialOnly col inLeading b).length ≤ tabsize := by
  unfold emitForByte
  split
  · split
    · simp only [List.length_replicate]
      exact tabAdvance_le col tabsize
    · simp only [List.length_singleton]
      exact ht
  · simp only [List.length_singleton]
    exact ht

/-- Output length upper bound: expanding `bs` adds at most `bs.length * tabsize` bytes. -/
theorem expandBytes_length_le (tabsize : Nat) (initialOnly : Bool) (st : ExpandState)
    (bs : List UInt8) (ht : tabsize ≥ 1) :
    (expandBytes tabsize initialOnly st bs).out.length ≤ st.out.length + bs.length * tabsize := by
  induction bs generalizing st with
  | nil => simp [expandBytes]
  | cons b bs ih =>
    simp only [expandBytes, List.length_cons]
    have hstep := ih (stepByte tabsize initialOnly st b)
    rw [stepByte_out_eq, List.length_append] at hstep
    have hle := emitForByte_length_le tabsize initialOnly st.col st.inLeading b ht
    rw [Nat.succ_mul]
    omega

/-- Single-line column conservation: without newlines or backspaces, full expansion
    keeps `col` equal to `st.col + emitted.length` at every step. -/
theorem expandBytes_single_line_col_eq_len (tabsize : Nat) (st : ExpandState)
    (bs : List UInt8) (hnoNL : byteNL ∉ bs) (hnoBS : byteBS ∉ bs) :
    (expandBytes tabsize false st bs).col - st.col =
      (expandBytes tabsize false st bs).out.length - st.out.length ∧
    st.col ≤ (expandBytes tabsize false st bs).col ∧
    st.out.length ≤ (expandBytes tabsize false st bs).out.length := by
  induction bs generalizing st with
  | nil => simp [expandBytes]
  | cons b bs ih =>
    simp only [expandBytes]
    have hbNL : b ≠ byteNL := fun h => hnoNL (h ▸ List.mem_cons_self)
    have hbBS : b ≠ byteBS := fun h => hnoBS (h ▸ List.mem_cons_self)
    have hbsNL : byteNL ∉ bs := fun h => hnoNL (List.mem_cons_of_mem b h)
    have hbsBS : byteBS ∉ bs := fun h => hnoBS (List.mem_cons_of_mem b h)
    have hnext := ih (stepByte tabsize false st b) hbsNL hbsBS
    have hstep :
        (stepByte tabsize false st b).col =
          st.col + (emitForByte tabsize false st.col st.inLeading b).length := by
      unfold stepByte emitForByte
      by_cases ht : b = byteTab
      · subst ht
        simp [nextTabStop]
      · have hbt : (b == byteTab) = false := beq_false_of_ne ht
        have hbn : (b == byteNL) = false := beq_false_of_ne hbNL
        have hbb : (b == byteBS) = false := beq_false_of_ne hbBS
        simp only [hbt, hbn, hbb, Bool.false_eq_true, ↓reduceIte, List.length_singleton]
        split <;> rfl
    have hout : (stepByte tabsize false st b).out.length =
        st.out.length + (emitForByte tabsize false st.col st.inLeading b).length := by
      rw [stepByte_out_eq, List.length_append]
    omega

/-! ## 4. Concrete Kernel-Checked Test Vectors & Negative Control -/

theorem vec_posix8_col0 : nextTabStop 0 8 = 8 ∧ nextTabStop 0 8 % 8 = 0 := by decide
theorem vec_posix8_col1 : nextTabStop 1 8 = 8 ∧ nextTabStop 1 8 % 8 = 0 := by decide
theorem vec_posix8_col7 : nextTabStop 7 8 = 8 ∧ nextTabStop 7 8 % 8 = 0 := by decide
theorem vec_posix8_col8 : nextTabStop 8 8 = 16 ∧ nextTabStop 8 8 % 8 = 0 := by decide
theorem vec_posix8_col9 : nextTabStop 9 8 = 16 ∧ nextTabStop 9 8 % 8 = 0 := by decide
theorem vec_tab4_col3 : nextTabStop 3 4 = 4 ∧ nextTabStop 3 4 % 4 = 0 := by decide
theorem vec_tab4_col4 : nextTabStop 4 4 = 8 ∧ nextTabStop 4 4 % 4 = 0 := by decide
theorem vec_tab1_col5 : nextTabStop 5 1 = 6 ∧ nextTabStop 5 1 % 1 = 0 := by decide

theorem vec_expand_a_tab_b :
    expandAll 4 false [97, byteTab, 98] = [97, byteSpace, byteSpace, byteSpace, 98] := by
  decide

theorem vec_expand_initial_only :
    expandAll 4 true [byteTab, 97, byteTab, 98] =
      [byteSpace, byteSpace, byteSpace, byteSpace, 97, byteTab, 98] := by
  decide

/-- Negative control: `tabsize = 0` violates strict column advance (`col' > col`),
    confirming the necessity of the `tabsize ≥ 1` precondition. -/
theorem neg_control_tabsize_zero_no_advance (col : Nat) :
    ¬ (nextTabStop col 0 > col) := by
  unfold nextTabStop tabAdvance
  simp

end W103.ExpandTabStopBounds
