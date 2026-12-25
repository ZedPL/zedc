/-
  Beyond-Perceus — Automatic Recurrence-to-DP Ring-Buffer Reuse Soundness
  Repository: ZedPL/zedc
  Module: verify/lean/BeyondPerceusRecurrenceDpMemoReuseSound.lean

  Formalizes automatic lowering of a bounded-depth mathematical recurrence
  of window depth `k` into an in-place `O(k)` sliding-window ring buffer
  that overwrites generation `t - k` at slot `t % k`.

  Mechanized theorems:
    1. `recVal_unfold`                    — Exact mathematical recurrence equation
    2. `evicted_gen_same_slot`            — Slot `t % k` aliases generation `t - k`
    3. `window_slot_disjoint`             — Active window slots never alias `t % k`
    4. `ring_window_preservation`         — Inductive preservation of window + O(k) space
    5. `ring_dp_lowering_sound`           — End-to-end exact value & O(k) space soundness
    6. `ring_space_and_reuse_exact`       — Exact O(k) memory & `n - k` in-place reuses
    7. `ring_window_snapshot_sound`       — Direct live-window query soundness
    8. `tribonacci_ring_sound`            — Verified depth-3 Tribonacci instantiation
    9. `neg_undersized_ring_corrupts`     — Negative control: capacity `m < k` corrupts
   10. `neg_unbounded_depth_corrupts`     — Negative control: read past depth `k` corrupts
   11. `neg_shifted_write_index_corrupts` — Negative control: off-by-one write slot corrupts

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/BeyondPerceusRecurrenceDpMemoReuseSound.lean
-/

namespace ZedVerify.BeyondPerceusRecurrenceDpMemoReuseSound

/-! ## Section 1: Bounded-Depth Mathematical Recurrence Semantics -/

/-- A transition `step` has bounded recurrence depth `k` when for every `t ≥ k`,
    its value depends solely on generations `j` in `[t - k, t)`. -/
def BoundedDepth {Val : Type} (k : Nat) (step : Nat → (Nat → Val) → Val) : Prop :=
  ∀ (t : Nat) (h1 h2 : Nat → Val),
    k ≤ t →
    (∀ j, t - k ≤ j → j < t → h1 j = h2 j) →
    step t h1 = step t h2

/-- Specification of a bounded-depth recurrence over `Val`. -/
structure RecurrenceSpec (Val : Type) where
  k       : Nat
  hk      : 0 < k
  base    : Nat → Val
  step    : Nat → (Nat → Val) → Val
  bounded : BoundedDepth k step

/-- Reference unbounded DP memo table after computing generations `0, ..., n - 1`. -/
def recHist {Val : Type} (spec : RecurrenceSpec Val) : Nat → (Nat → Val)
  | 0     => fun _ => spec.base 0
  | t + 1 =>
      let prev := recHist spec t
      let v := if t < spec.k then spec.base t else spec.step t prev
      fun i => if i = t then v else prev i

/-- Exact mathematical recurrence value at generation `t`. -/
def recVal {Val : Type} (spec : RecurrenceSpec Val) (t : Nat) : Val :=
  recHist spec (t + 1) t

/-- Once computed, historical entries in `recHist` are immutable. -/
theorem recHist_stable {Val : Type} (spec : RecurrenceSpec Val) :
    ∀ (m n j : Nat), j < n → recHist spec (n + m) j = recHist spec n j := by
  intro m
  induction m with
  | zero =>
      intro n j _
      rfl
  | succ m ih =>
      intro n j hj
      have hne : j ≠ n + m := by omega
      show (if j = n + m then _ else recHist spec (n + m) j) = recHist spec n j
      simp only [hne, ite_false]
      exact ih n j hj

/-- Every generation `j < n` in `recHist spec n` equals `recVal spec j`. -/
theorem recHist_eq_recVal {Val : Type} (spec : RecurrenceSpec Val)
    {n j : Nat} (hj : j < n) : recHist spec n j = recVal spec j := by
  have hsplit : n = (j + 1) + (n - (j + 1)) := by omega
  rw [hsplit]
  exact recHist_stable spec (n - (j + 1)) (j + 1) j (by omega)

/-- Theorem 1: `recVal` satisfies the exact mathematical recurrence equation. -/
theorem recVal_unfold {Val : Type} (spec : RecurrenceSpec Val) (t : Nat) :
    recVal spec t = if t < spec.k then spec.base t else spec.step t (recVal spec) := by
  change recHist spec (t + 1) t = _
  simp only [recHist, ite_true]
  split
  · rfl
  · rename_i hnotlt
    apply spec.bounded t (recHist spec t) (recVal spec) (by omega)
    intro j _ hj
    exact recHist_eq_recVal spec hj

/-! ## Section 2: Modular Arithmetic for Sliding-Window Ring Indexing -/

/-- Theorem 2: For `t ≥ k > 0`, writing generation `t` at `t % k` overwrites
    precisely the slot holding evicted generation `t - k`. -/
theorem evicted_gen_same_slot {k t : Nat} (ht : k ≤ t) :
    (t - k) % k = t % k := by
  have h : t = (t - k) + k := by omega
  conv => rhs; rw [h]
  rw [Nat.add_mod_right]

/-- Theorem 3: Every live generation `j` in `[t + 1 - k, t)` maps to a
    strictly distinct ring slot from `t % k`. -/
theorem window_slot_disjoint {k t j : Nat}
    (hlo : t + 1 - k ≤ j) (hhi : j < t) : j % k ≠ t % k := by
  intro heq
  have hj := Nat.div_add_mod j k
  have ht := Nat.div_add_mod t k
  have hq : j / k < t / k ∨ t / k ≤ j / k := Nat.lt_or_ge (j / k) (t / k)
  cases hq with
  | inl hlt =>
      have hge : k * (j / k + 1) ≤ k * (t / k) := Nat.mul_le_mul_left k hlt
      rw [Nat.mul_add, Nat.mul_one] at hge
      omega
  | inr hle =>
      have hle' : k * (t / k) ≤ k * (j / k) := Nat.mul_le_mul_left k hle
      omega

/-! ## Section 3: Lowered O(k) Ring-Buffer DP Machine -/

/-- Fixed-size ring-buffer state for the lowered DP loop. -/
structure RingState (Val : Type) where
  buf        : List Val
  nextGen    : Nat
  overwrites : Nat
  heapAllocs : Nat
  deriving DecidableEq, Repr

/-- Allocate the `O(k)` ring buffer once before entering the DP loop. -/
def RingState.init {Val : Type} (k : Nat) (defaultVal : Val) : RingState Val :=
  { buf := List.replicate k defaultVal
    nextGen := 0
    overwrites := 0
    heapAllocs := k }

/-- Read generation `j` from the ring buffer at slot `j % cap`. -/
def RingState.readSlot {Val : Type} (st : RingState Val) (cap : Nat)
    (defaultVal : Val) (j : Nat) : Val :=
  st.buf.getD (j % cap) defaultVal

/-- Helper: `List.getD` at the updated index returns the newly written value. -/
theorem list_getD_set_self {Val : Type} (l : List Val) (i : Nat)
    (v d : Val) (hi : i < l.length) :
    (l.set i v).getD i d = v := by
  induction l generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
      cases i with
      | zero => simp [List.set, List.getD]
      | succ i' =>
          simp only [List.set, List.getD, List.getElem?_cons_succ]
          exact ih i' (by simpa using hi)

/-- Helper: `List.getD` at any index `j ≠ i` is preserved by `List.set`. -/
theorem list_getD_set_ne {Val : Type} (l : List Val) (i j : Nat)
    (v d : Val) (hne : j ≠ i) :
    (l.set i v).getD j d = l.getD j d := by
  induction l generalizing i j with
  | nil => rfl
  | cons hd tl ih =>
      cases i with
      | zero =>
          cases j with
          | zero => exact absurd rfl hne
          | succ j' => simp [List.set, List.getD]
      | succ i' =>
          cases j with
          | zero => simp [List.set, List.getD]
          | succ j' =>
              simp only [List.set, List.getD, List.getElem?_cons_succ]
              exact ih i' j' (by omega)

/-- Single DP step with explicit ring capacity `cap` (equals `spec.k` in the
    sound lowering; parameterized to allow negative-control capacity bugs). -/
def ringStepCap {Val : Type} (spec : RecurrenceSpec Val) (cap : Nat)
    (st : RingState Val) : RingState Val :=
  let t := st.nextGen
  let v := if t < spec.k then spec.base t
           else spec.step t (fun j => st.readSlot cap (spec.base 0) j)
  { buf := st.buf.set (t % cap) v
    nextGen := t + 1
    overwrites := if t < cap then st.overwrites else st.overwrites + 1
    heapAllocs := st.heapAllocs }

/-- Execute `n` steps of the lowered ring-buffer DP with capacity `cap`. -/
def ringRunCap {Val : Type} (spec : RecurrenceSpec Val) (cap : Nat) :
    Nat → RingState Val
  | 0     => RingState.init cap (spec.base 0)
  | n + 1 => ringStepCap spec cap (ringRunCap spec cap n)

/-- Sound automatic DP lowering uses capacity `cap = spec.k`. -/
def ringRun {Val : Type} (spec : RecurrenceSpec Val) (n : Nat) : RingState Val :=
  ringRunCap spec spec.k n

theorem ringRun_succ {Val : Type} (spec : RecurrenceSpec Val) (n : Nat) :
    ringRun spec (n + 1) = ringStepCap spec spec.k (ringRun spec n) := rfl

/-! ## Section 4: Preservation, Soundness, and O(k) Space Theorems -/

/-- Ring-buffer invariant at step `n`: exact generation counter, exact `O(k)`
    buffer length and allocation count, exact reuse count, and exact values
    for every generation in the active sliding window `[n - k, n)`. -/
def RingInvariant {Val : Type} (spec : RecurrenceSpec Val) (n : Nat)
    (st : RingState Val) : Prop :=
  st.nextGen = n ∧
  st.buf.length = spec.k ∧
  st.heapAllocs = spec.k ∧
  st.overwrites = n - spec.k ∧
  (∀ j, n - spec.k ≤ j → j < n →
    st.readSlot spec.k (spec.base 0) j = recVal spec j)

/-- Theorem 4: Inductive preservation of the sliding-window ring invariant. -/
theorem ring_window_preservation {Val : Type} (spec : RecurrenceSpec Val) :
    ∀ n : Nat, RingInvariant spec n (ringRun spec n) := by
  intro n
  induction n with
  | zero =>
      refine ⟨rfl, List.length_replicate, rfl, ?_, ?_⟩
      · simp [ringRun, ringRunCap, RingState.init]
      · intro j _ hlt
        omega
  | succ n ih =>
      rcases ih with ⟨hgen, hlen, halloc, hov, hwin⟩
      have hval :
          (if n < spec.k then spec.base n
           else spec.step n (fun j => (ringRun spec n).readSlot spec.k (spec.base 0) j)) =
          recVal spec n := by
        rw [recVal_unfold]
        split
        · rfl
        · rename_i hnotlt
          apply spec.bounded n _ _ (by omega)
          intro j hlo hhi
          exact hwin j hlo hhi
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [ringRun_succ]; simp [ringStepCap, hgen]
      · rw [ringRun_succ]; simp [ringStepCap, hlen]
      · rw [ringRun_succ]; simp [ringStepCap, halloc]
      · rw [ringRun_succ]
        simp only [ringStepCap, hgen, hov]
        split <;> omega
      · intro j hlo hhi
        rw [ringRun_succ]
        simp only [ringStepCap, RingState.readSlot, hgen]
        by_cases hjn : j = n
        · subst hjn
          have hmod : j % spec.k < (ringRun spec j).buf.length := by
            rw [hlen]
            exact Nat.mod_lt j spec.hk
          rw [list_getD_set_self (ringRun spec j).buf (j % spec.k) _ (spec.base 0) hmod]
          exact hval
        · have hlt : j < n := by omega
          have hne : j % spec.k ≠ n % spec.k :=
            window_slot_disjoint hlo hlt
          rw [list_getD_set_ne (ringRun spec n).buf (n % spec.k) (j % spec.k) _ (spec.base 0) hne]
          exact hwin j (by omega) hlt

/-- Theorem 5: Main end-to-end soundness of automatic recurrence-to-DP
    ring-buffer lowering — exact mathematical value with `O(k)` space. -/
theorem ring_dp_lowering_sound {Val : Type} (spec : RecurrenceSpec Val) (n : Nat) :
    (ringRun spec (n + 1)).readSlot spec.k (spec.base 0) n = recVal spec n ∧
    (ringRun spec (n + 1)).buf.length = spec.k ∧
    (ringRun spec (n + 1)).heapAllocs = spec.k := by
  have hk := spec.hk
  rcases ring_window_preservation spec (n + 1) with ⟨_, hlen, halloc, _, hwin⟩
  refine ⟨hwin n (by omega) (by omega), hlen, halloc⟩

/-- Theorem 6: Exact `O(k)` memory footprint and exact in-place reuse count
    (every generation `t ≥ k` overwrites slot `t % k` with zero extra allocs). -/
theorem ring_space_and_reuse_exact {Val : Type} (spec : RecurrenceSpec Val) (n : Nat) :
    (ringRun spec n).buf.length = spec.k ∧
    (ringRun spec n).heapAllocs = spec.k ∧
    (ringRun spec n).overwrites = n - spec.k := by
  rcases ring_window_preservation spec n with ⟨_, hlen, halloc, hov, _⟩
  exact ⟨hlen, halloc, hov⟩

/-- Theorem 7: Any generation `j` in the active window `[n - k, n)` can be
    read directly from the ring buffer at step `n` with exact value. -/
theorem ring_window_snapshot_sound {Val : Type} (spec : RecurrenceSpec Val)
    {n j : Nat} (hlo : n - spec.k ≤ j) (hhi : j < n) :
    (ringRun spec n).readSlot spec.k (spec.base 0) j = recVal spec j := by
  rcases ring_window_preservation spec n with ⟨_, _, _, _, hwin⟩
  exact hwin j hlo hhi

/-! ## Section 5: Verified Depth-3 Concrete Instantiation (Tribonacci) -/

def tribBase : Nat → Nat
  | 0 => 0
  | 1 => 1
  | _ => 1

def tribStep (t : Nat) (h : Nat → Nat) : Nat :=
  h (t - 1) + h (t - 2) + h (t - 3)

theorem tribStep_bounded : BoundedDepth 3 tribStep := by
  intro t h1 h2 ht hagree
  unfold tribStep
  have h1eq := hagree (t - 1) (by omega) (by omega)
  have h2eq := hagree (t - 2) (by omega) (by omega)
  have h3eq := hagree (t - 3) (by omega) (by omega)
  rw [h1eq, h2eq, h3eq]

def tribonacciSpec : RecurrenceSpec Nat :=
  { k := 3, hk := by omega, base := tribBase, step := tribStep, bounded := tribStep_bounded }

/-- Theorem 8: Lowering depth-3 Tribonacci into a 3-slot ring buffer computes
    exact Tribonacci numbers for every `n` using strictly 3 slots. -/
theorem tribonacci_ring_sound (n : Nat) :
    (ringRun tribonacciSpec (n + 1)).readSlot 3 0 n = recVal tribonacciSpec n ∧
    (ringRun tribonacciSpec (n + 1)).buf.length = 3 := by
  rcases ring_dp_lowering_sound tribonacciSpec n with ⟨heq, hlen, _⟩
  exact ⟨heq, hlen⟩

/-! ## Section 6: Fail-Closed Negative-Control Counterexample Theorems -/

/-- Theorem 9 (Negative Control 1): Lowering a depth-3 recurrence into an
    undersized 2-slot ring buffer (`cap = 2 < k = 3`) overwrites `T(0) = 0`
    with `T(2) = 1` and corrupts `T(3)` (`3 ≠ 2`). -/
theorem neg_undersized_ring_corrupts :
    (ringRunCap tribonacciSpec 2 4).readSlot 2 0 3 ≠ recVal tribonacciSpec 3 := by
  decide

/-- Raw unbounded recurrence machine (without a `BoundedDepth` proof) used to
    demonstrate failure when a recurrence reads beyond window depth `k`. -/
def rawHist (k : Nat) (base : Nat → Nat) (step : Nat → (Nat → Nat) → Nat) :
    Nat → (Nat → Nat)
  | 0     => fun _ => base 0
  | t + 1 =>
      let prev := rawHist k base step t
      let v := if t < k then base t else step t prev
      fun i => if i = t then v else prev i

def rawRingRun (k : Nat) (base : Nat → Nat) (step : Nat → (Nat → Nat) → Nat) :
    Nat → RingState Nat
  | 0     => RingState.init k (base 0)
  | n + 1 =>
      let st := rawRingRun k base step n
      let t := st.nextGen
      let v := if t < k then base t else step t (fun j => st.readSlot k (base 0) j)
      { buf := st.buf.set (t % k) v
        nextGen := t + 1
        overwrites := if t < k then st.overwrites else st.overwrites + 1
        heapAllocs := st.heapAllocs }

def anchorBase : Nat → Nat
  | 0 => 5
  | _ => 1

/-- Transition reading generation `0` directly: escapes any fixed window `k = 2`. -/
def anchorZeroStep (t : Nat) (h : Nat → Nat) : Nat :=
  h 0 + h (t - 1)

/-- Theorem 10 (Negative Control 2): A recurrence reading generation `0` at
    `t = 3` violates `BoundedDepth 2`, and the 2-slot ring buffer silently
    overwrites generation `0` at `t = 2`, corrupting generation `3` (`12 ≠ 11`). -/
theorem neg_unbounded_depth_corrupts :
    ¬ BoundedDepth 2 anchorZeroStep ∧
    (rawRingRun 2 anchorBase anchorZeroStep 4).readSlot 2 5 3 ≠
      rawHist 2 anchorBase anchorZeroStep 4 3 := by
  constructor
  · intro hbd
    have heq := hbd 3 (fun j => if j = 0 then 5 else 1) (fun _ => 1) (by omega)
      (by intro j hlo _; simp [show j ≠ 0 by omega])
    simp [anchorZeroStep] at heq
  · decide

/-- Buggy ring step with an off-by-one write index `(t + 1) % k` while readers
    still index `j % k`. -/
def ringStepShifted {Val : Type} (spec : RecurrenceSpec Val) (st : RingState Val) :
    RingState Val :=
  let t := st.nextGen
  let v := if t < spec.k then spec.base t
           else spec.step t (fun j => st.readSlot spec.k (spec.base 0) j)
  { buf := st.buf.set ((t + 1) % spec.k) v
    nextGen := t + 1
    overwrites := if t < spec.k then st.overwrites else st.overwrites + 1
    heapAllocs := st.heapAllocs }

def ringRunShifted {Val : Type} (spec : RecurrenceSpec Val) : Nat → RingState Val
  | 0     => RingState.init spec.k (spec.base 0)
  | n + 1 => ringStepShifted spec (ringRunShifted spec n)

def fibBase : Nat → Nat
  | 0 => 1
  | _ => 2

def fibStep (t : Nat) (h : Nat → Nat) : Nat :=
  h (t - 1) + h (t - 2)

theorem fibStep_bounded : BoundedDepth 2 fibStep := by
  intro t h1 h2 ht hagree
  unfold fibStep
  rw [hagree (t - 1) (by omega) (by omega), hagree (t - 2) (by omega) (by omega)]

def fibSpec : RecurrenceSpec Nat :=
  { k := 2, hk := by omega, base := fibBase, step := fibStep, bounded := fibStep_bounded }

/-- Theorem 11 (Negative Control 3): Off-by-one write indexing `(t + 1) % k`
    breaks slot alignment and corrupts `fibSpec` at generation `2` (`2 ≠ 3`). -/
theorem neg_shifted_write_index_corrupts :
    (ringRunShifted fibSpec 3).readSlot 2 1 2 ≠ recVal fibSpec 2 := by
  decide

end ZedVerify.BeyondPerceusRecurrenceDpMemoReuseSound

#print axioms ZedVerify.BeyondPerceusRecurrenceDpMemoReuseSound.recVal_unfold
#print axioms ZedVerify.BeyondPerceusRecurrenceDpMemoReuseSound.evicted_gen_same_slot
#print axioms ZedVerify.BeyondPerceusRecurrenceDpMemoReuseSound.window_slot_disjoint
#print axioms ZedVerify.BeyondPerceusRecurrenceDpMemoReuseSound.ring_window_preservation
#print axioms ZedVerify.BeyondPerceusRecurrenceDpMemoReuseSound.ring_dp_lowering_sound
#print axioms ZedVerify.BeyondPerceusRecurrenceDpMemoReuseSound.ring_space_and_reuse_exact
#print axioms ZedVerify.BeyondPerceusRecurrenceDpMemoReuseSound.ring_window_snapshot_sound
#print axioms ZedVerify.BeyondPerceusRecurrenceDpMemoReuseSound.tribonacci_ring_sound
#print axioms ZedVerify.BeyondPerceusRecurrenceDpMemoReuseSound.neg_undersized_ring_corrupts
#print axioms ZedVerify.BeyondPerceusRecurrenceDpMemoReuseSound.neg_unbounded_depth_corrupts
#print axioms ZedVerify.BeyondPerceusRecurrenceDpMemoReuseSound.neg_shifted_write_index_corrupts
