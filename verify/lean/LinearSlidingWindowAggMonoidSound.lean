/-
  Zero-Trust Lean 4.36 Proof: CODEX_AUDIT T11 — O(n) Two-Stack & Monotonic-Deque
  Sliding-Window Aggregation Soundness, Amortized O(1)-Per-Step Cost Bound,
  and Fail-Closed OOM Semantics
  Repository: ZedPL/zedc
  Module: verify/lean/LinearSlidingWindowAggMonoidSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formalization with ZERO `sorry`, ZERO `axiom`, ZERO `admit`,
  ZERO `unsafe`, ZERO `implemented_by`, and ZERO `native_decide`.

  Contents:
    Part 1 — Associative Semigroup Algebra & Quadratic Reference Sliding-Window Spec
    Part 2 — Two-Stack Queue (SWAG) Data Structure, Invariants & Exact Fold Soundness
    Part 3 — Amortized O(1)-Per-Step Potential-Method Cost Proof (Total Work ≤ 2m)
    Part 4 — End-to-End Linear Sliding-Window Equivalence to Quadratic Recomputation
    Part 5 — Monotonic-Deque Sliding-Window Minimum Specialization & Pruning Soundness
    Part 6 — Fail-Closed OOM Budgeted Allocator Model & Zero Silent Corruption
    Part 7 — Negative-Control Refutation Theorems (`¬ ...`)
    Part 8 — Executable `rfl` / `decide` Witnesses
    Part 9 — Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
-/

namespace LinearSlidingWindowAggMonoidSound

/-! ## Part 1: Associative Semigroup Algebra & Quadratic Reference Specification -/

/-- Any associative binary operation (semigroup; no commutativity or inverses required). -/
structure AssocSemigroup (α : Type u) where
  op : α → α → α
  assoc : ∀ a b c : α, op (op a b) c = op a (op b c)

/-- Lift a semigroup operation to `Option α`, treating `none` as the empty-window identity. -/
def optCombine {α : Type u} (S : AssocSemigroup α) : Option α → Option α → Option α
  | none, y => y
  | x, none => x
  | some a, some b => some (S.op a b)

/-- Left-to-right semigroup fold over a list, returning `none` on the empty list. -/
def foldS {α : Type u} (S : AssocSemigroup α) : List α → Option α
  | [] => none
  | x :: xs => some (xs.foldl S.op x)

theorem optCombine_none_left {α : Type u} (S : AssocSemigroup α) (x : Option α) :
    optCombine S none x = x := by
  cases x <;> rfl

theorem optCombine_none_right {α : Type u} (S : AssocSemigroup α) (x : Option α) :
    optCombine S x none = x := by
  cases x <;> rfl

theorem optCombine_assoc {α : Type u} (S : AssocSemigroup α) (x y z : Option α) :
    optCombine S (optCombine S x y) z = optCombine S x (optCombine S y z) := by
  cases x <;> cases y <;> cases z <;> simp [optCombine, S.assoc]

theorem foldl_op_shift {α : Type u} (S : AssocSemigroup α) (a b : α) (xs : List α) :
    xs.foldl S.op (S.op a b) = S.op a (xs.foldl S.op b) := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [S.assoc a b x, ih a (S.op b x)]

theorem foldS_cons {α : Type u} (S : AssocSemigroup α) (x : α) (xs : List α) :
    foldS S (x :: xs) = optCombine S (some x) (foldS S xs) := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    simp only [foldS, optCombine, List.foldl_cons]
    rw [foldl_op_shift]

theorem foldS_append {α : Type u} (S : AssocSemigroup α) (xs ys : List α) :
    foldS S (xs ++ ys) = optCombine S (foldS S xs) (foldS S ys) := by
  induction xs with
  | nil =>
    simp [foldS, optCombine_none_left]
  | cons x xs ih =>
    simp only [List.cons_append]
    rw [foldS_cons, ih, foldS_cons, optCombine_assoc]

theorem foldS_snoc {α : Type u} (S : AssocSemigroup α) (xs : List α) (y : α) :
    foldS S (xs ++ [y]) = optCombine S (foldS S xs) (some y) := by
  rw [foldS_append]
  rfl

/-- Contiguous slice `[i, i + w)` of `xs`. -/
def windowSlice {α : Type u} (xs : List α) (w i : Nat) : List α :=
  (xs.drop i).take w

/-- Quadratic reference sliding-window aggregation: for each full window `[i, i + w)`
    with `0 ≤ i ≤ xs.length - w`, recomputes `foldS S (windowSlice xs w i)` from scratch. -/
def quadSlidingAux {α : Type u} (S : AssocSemigroup α) (w : Nat) (xs : List α)
    (i : Nat) : Nat → List (Option α)
  | 0 => []
  | k + 1 => foldS S (windowSlice xs w i) :: quadSlidingAux S w xs (i + 1) k

def quadSlidingAgg {α : Type u} (S : AssocSemigroup α) (w : Nat) (xs : List α) : List (Option α) :=
  if w = 0 then []
  else if xs.length < w then []
  else quadSlidingAux S w xs 0 (xs.length - w + 1)

theorem quadSlidingAgg_length {α : Type u} (S : AssocSemigroup α) (w : Nat) (xs : List α) :
    (quadSlidingAgg S w xs).length =
      if w = 0 ∨ xs.length < w then 0 else xs.length - w + 1 := by
  have haux : ∀ i k, (quadSlidingAux S w xs i k).length = k := by
    intro i k
    induction k generalizing i with
    | zero => rfl
    | succ k ih => simp [quadSlidingAux, ih]
  unfold quadSlidingAgg
  split
  · rename_i hw; simp [hw]
  · rename_i hw
    split
    · rename_i hlt; simp [hlt]
    · rename_i hge; simp [hw, hge, haux]

/-! ## Part 2: Two-Stack Queue (SWAG) with Cached Prefix/Suffix Aggregates -/

/-- Entry in either the front or back stack, caching the partial semigroup aggregate. -/
structure StackEntry (α : Type u) where
  val : α
  agg : α
  deriving DecidableEq, Repr

/-- Two-stack sliding-window queue (Okasaki / SWAG):
    - `front` holds older elements (head = oldest); each entry caches the left-to-right
      fold from itself down to the bottom of `front`.
    - `back` holds newer elements (head = newest); each entry caches the left-to-right
      fold from the bottom of `back` up to itself. -/
structure TwoStackQ (α : Type u) where
  front : List (StackEntry α)
  back : List (StackEntry α)
  deriving DecidableEq, Repr

def TwoStackQ.empty {α : Type u} : TwoStackQ α := ⟨[], []⟩

def TwoStackQ.size {α : Type u} (q : TwoStackQ α) : Nat :=
  q.front.length + q.back.length

/-- Logical FIFO contents of the two-stack queue from oldest to newest. -/
def TwoStackQ.toList {α : Type u} (q : TwoStackQ α) : List α :=
  q.front.map StackEntry.val ++ (q.back.map StackEntry.val).reverse

/-- Front-stack aggregate invariant: every entry caches the left-to-right fold of itself
    followed by all entries below it. -/
def FrontWF {α : Type u} (S : AssocSemigroup α) : List (StackEntry α) → Prop
  | [] => True
  | e :: es => FrontWF S es ∧ foldS S (e.val :: es.map StackEntry.val) = some e.agg

/-- Back-stack aggregate invariant: every entry caches the left-to-right fold of the
    reversed prefix (oldest-to-newest) ending at itself. -/
def BackWF {α : Type u} (S : AssocSemigroup α) : List (StackEntry α) → Prop
  | [] => True
  | e :: es => BackWF S es ∧ foldS S ((e.val :: es.map StackEntry.val).reverse) = some e.agg

/-- Combined well-formedness invariant of the two-stack queue. -/
def QueueWF {α : Type u} (S : AssocSemigroup α) (q : TwoStackQ α) : Prop :=
  FrontWF S q.front ∧ BackWF S q.back

/-- O(1) worst-case window aggregate query (at most 1 semigroup operation). -/
def TwoStackQ.query {α : Type u} (S : AssocSemigroup α) (q : TwoStackQ α) : Option α :=
  match q.front, q.back with
  | [], [] => none
  | f :: _, [] => some f.agg
  | [], b :: _ => some b.agg
  | f :: _, b :: _ => some (S.op f.agg b.agg)

/-- O(1) worst-case enqueue at the back of the window. -/
def TwoStackQ.push {α : Type u} (S : AssocSemigroup α) (q : TwoStackQ α) (x : α) : TwoStackQ α :=
  let newAgg := match q.back with
    | [] => x
    | b :: _ => S.op b.agg x
  ⟨q.front, ⟨x, newAgg⟩ :: q.back⟩

/-- Pour elements from `back` onto `accFront`, reversing order and recomputing suffix folds. -/
def pourAux {α : Type u} (S : AssocSemigroup α) :
    List (StackEntry α) → List (StackEntry α) → List (StackEntry α)
  | [], acc => acc
  | e :: es, acc =>
    let newAgg := match acc with
      | [] => e.val
      | f :: _ => S.op e.val f.agg
    pourAux S es (⟨e.val, newAgg⟩ :: acc)

/-- Amortized O(1) dequeue from the front of the window. -/
def TwoStackQ.pop {α : Type u} (S : AssocSemigroup α) (q : TwoStackQ α) : TwoStackQ α :=
  match q.front with
  | _ :: fs => ⟨fs, q.back⟩
  | [] =>
    match pourAux S q.back [] with
    | [] => ⟨[], []⟩
    | _ :: fs => ⟨fs, []⟩

theorem empty_wf {α : Type u} (S : AssocSemigroup α) :
    QueueWF S (TwoStackQ.empty : TwoStackQ α) :=
  ⟨trivial, trivial⟩

theorem empty_toList {α : Type u} :
    (TwoStackQ.empty : TwoStackQ α).toList = [] := rfl

theorem size_eq_toList_length {α : Type u} (q : TwoStackQ α) :
    q.size = q.toList.length := by
  simp [TwoStackQ.size, TwoStackQ.toList]

/-- Exact O(1) query soundness: for any well-formed two-stack queue, `query` equals
    the full left-to-right semigroup fold `foldS S q.toList`. -/
theorem query_eq_foldS {α : Type u} (S : AssocSemigroup α) {q : TwoStackQ α}
    (hwf : QueueWF S q) :
    q.query S = foldS S q.toList := by
  rcases q with ⟨fr, bk⟩
  rcases hwf with ⟨hfr, hbk⟩
  cases fr with
  | nil =>
    cases bk with
    | nil => rfl
    | cons b bs =>
      simp only [TwoStackQ.query, TwoStackQ.toList, List.map_nil, List.nil_append, List.map_cons]
      exact hbk.2.symm
  | cons f fs =>
    cases bk with
    | nil =>
      simp only [TwoStackQ.query, TwoStackQ.toList, List.map_cons, List.map_nil,
        List.reverse_nil, List.append_nil]
      exact hfr.2.symm
    | cons b bs =>
      simp only [TwoStackQ.query, TwoStackQ.toList, List.map_cons]
      rw [foldS_append, hfr.2, hbk.2]
      rfl

theorem push_toList {α : Type u} (S : AssocSemigroup α) (q : TwoStackQ α) (x : α) :
    (q.push S x).toList = q.toList ++ [x] := by
  rcases q with ⟨fr, bk⟩
  simp [TwoStackQ.push, TwoStackQ.toList, List.append_assoc]

theorem push_size {α : Type u} (S : AssocSemigroup α) (q : TwoStackQ α) (x : α) :
    (q.push S x).size = q.size + 1 := by
  rcases q with ⟨fr, bk⟩
  simp [TwoStackQ.push, TwoStackQ.size]
  omega

theorem push_wf {α : Type u} (S : AssocSemigroup α) {q : TwoStackQ α}
    (hwf : QueueWF S q) (x : α) :
    QueueWF S (q.push S x) := by
  rcases q with ⟨fr, bk⟩
  rcases hwf with ⟨hfr, hbk⟩
  refine ⟨hfr, ?_⟩
  cases bk with
  | nil =>
    simp [TwoStackQ.push, BackWF, foldS]
  | cons b bs =>
    refine ⟨hbk, ?_⟩
    have h2 : foldS S ((b.val :: bs.map StackEntry.val).reverse) = some b.agg := hbk.2
    simp only [List.map_cons, List.reverse_cons] at h2 ⊢
    rw [foldS_snoc, h2]
    rfl

theorem pourAux_vals {α : Type u} (S : AssocSemigroup α)
    (bs acc : List (StackEntry α)) :
    (pourAux S bs acc).map StackEntry.val =
      (bs.map StackEntry.val).reverse ++ acc.map StackEntry.val := by
  induction bs generalizing acc with
  | nil => simp [pourAux]
  | cons e es ih =>
    simp only [pourAux, List.map_cons, List.reverse_cons, List.append_assoc]
    rw [ih]
    simp

theorem pourAux_length {α : Type u} (S : AssocSemigroup α)
    (bs acc : List (StackEntry α)) :
    (pourAux S bs acc).length = bs.length + acc.length := by
  have h := congrArg List.length (pourAux_vals S bs acc)
  simp only [List.length_map, List.length_append, List.length_reverse] at h
  exact h

theorem pourAux_wf {α : Type u} (S : AssocSemigroup α)
    (bs acc : List (StackEntry α)) (hacc : FrontWF S acc) :
    FrontWF S (pourAux S bs acc) := by
  induction bs generalizing acc with
  | nil => exact hacc
  | cons e es ih =>
    simp only [pourAux]
    apply ih
    cases acc with
    | nil =>
      exact ⟨trivial, rfl⟩
    | cons f fs =>
      refine ⟨hacc, ?_⟩
      simp only [List.map_cons]
      rw [foldS_cons, hacc.2]
      rfl

theorem pop_wf {α : Type u} (S : AssocSemigroup α) {q : TwoStackQ α}
    (hwf : QueueWF S q) :
    QueueWF S (q.pop S) := by
  rcases q with ⟨fr, bk⟩
  rcases hwf with ⟨hfr, hbk⟩
  cases fr with
  | cons f fs =>
    exact ⟨hfr.1, hbk⟩
  | nil =>
    simp only [TwoStackQ.pop]
    have hp : FrontWF S (pourAux S bk []) := pourAux_wf S bk [] trivial
    cases h : pourAux S bk [] with
    | nil => exact ⟨trivial, trivial⟩
    | cons f fs =>
      rw [h] at hp
      exact ⟨hp.1, trivial⟩

theorem pop_toList {α : Type u} (S : AssocSemigroup α) (q : TwoStackQ α) :
    (q.pop S).toList = q.toList.tail := by
  rcases q with ⟨fr, bk⟩
  cases fr with
  | cons f fs =>
    simp [TwoStackQ.pop, TwoStackQ.toList]
  | nil =>
    simp only [TwoStackQ.pop, TwoStackQ.toList, List.map_nil, List.nil_append]
    have hv := pourAux_vals S bk []
    simp only [List.map_nil, List.append_nil] at hv
    cases h : pourAux S bk [] with
    | nil =>
      rw [h] at hv
      simp only [List.map_nil] at hv
      rw [← hv]
      rfl
    | cons f fs =>
      rw [h] at hv
      simp only [List.map_cons] at hv
      rw [← hv]
      simp [List.tail_cons]

theorem pop_size {α : Type u} (S : AssocSemigroup α) (q : TwoStackQ α) :
    (q.pop S).size = q.size - 1 := by
  rw [size_eq_toList_length, pop_toList, size_eq_toList_length]
  cases q.toList <;> simp

/-- Single sliding-window step (pop oldest, then push newest): preserves `QueueWF`,
    keeps queue size invariant for non-empty windows, and computes the exact next fold. -/
def TwoStackQ.slideStep {α : Type u} (S : AssocSemigroup α) (q : TwoStackQ α) (x : α) :
    TwoStackQ α :=
  (q.pop S).push S x

theorem slideStep_sound {α : Type u} (S : AssocSemigroup α) {q : TwoStackQ α}
    (hwf : QueueWF S q) (x : α) :
    QueueWF S (q.slideStep S x) ∧
    (q.slideStep S x).toList = q.toList.tail ++ [x] ∧
    (q.slideStep S x).query S = foldS S (q.toList.tail ++ [x]) := by
  have hwf' : QueueWF S (q.slideStep S x) := push_wf S (pop_wf S hwf) x
  have hlist : (q.slideStep S x).toList = q.toList.tail ++ [x] := by
    simp [TwoStackQ.slideStep, push_toList, pop_toList]
  refine ⟨hwf', hlist, ?_⟩
  rw [query_eq_foldS S hwf', hlist]

/-! ## Part 3: Amortized O(1)-Per-Step Cost Analysis (Potential Method) -/

/-- Exact step cost of `push`: 1 stack insertion (at most 1 semigroup op). -/
def pushCost {α : Type u} (_q : TwoStackQ α) : Nat := 1

/-- Exact step cost of `pop`: 1 when `front` is non-empty; `1 + back.length` when pouring `back`. -/
def popCost {α : Type u} (q : TwoStackQ α) : Nat :=
  match q.front with
  | _ :: _ => 1
  | [] => 1 + q.back.length

/-- Banker's / Physicist's potential function: `Φ(q) = q.back.length`.
    Every element pushed onto `back` stores 1 credit to pay for its future pour into `front`. -/
def potential {α : Type u} (q : TwoStackQ α) : Nat :=
  q.back.length

/-- Amortized push bound: `actual + Φ(q') ≤ Φ(q) + 2`. -/
theorem push_amortized_bound {α : Type u} (S : AssocSemigroup α) (q : TwoStackQ α) (x : α) :
    pushCost q + potential (q.push S x) ≤ potential q + 2 := by
  simp [pushCost, potential, TwoStackQ.push]
  omega

/-- Amortized pop bound: `actual + Φ(q') ≤ Φ(q) + 1`. -/
theorem pop_amortized_bound {α : Type u} (S : AssocSemigroup α) (q : TwoStackQ α) :
    popCost q + potential (q.pop S) ≤ potential q + 1 := by
  rcases q with ⟨fr, bk⟩
  cases fr with
  | cons f fs =>
    simp [popCost, potential, TwoStackQ.pop]
    omega
  | nil =>
    simp only [popCost, potential, TwoStackQ.pop]
    cases pourAux S bk [] <;> simp <;> omega

/-- Queue operation trace for arbitrary mixed push/pop sequences. -/
inductive QueueOp (α : Type u) where
  | push (x : α)
  | pop
  deriving DecidableEq, Repr

def stepOp {α : Type u} (S : AssocSemigroup α) (q : TwoStackQ α) : QueueOp α → TwoStackQ α
  | .push x => q.push S x
  | .pop => q.pop S

def opCost {α : Type u} (q : TwoStackQ α) : QueueOp α → Nat
  | .push _ => pushCost q
  | .pop => popCost q

def execOps {α : Type u} (S : AssocSemigroup α) (q : TwoStackQ α) : List (QueueOp α) → TwoStackQ α
  | [] => q
  | op :: ops => execOps S (stepOp S q op) ops

def totalCost {α : Type u} (S : AssocSemigroup α) (q : TwoStackQ α) : List (QueueOp α) → Nat
  | [] => 0
  | op :: ops => opCost q op + totalCost S (stepOp S q op) ops

/-- Telescoping potential theorem: for ANY sequence of `m` pushes/pops from ANY initial queue,
    `totalCost + Φ(final) ≤ Φ(initial) + 2 * m`. -/
theorem trace_amortized_bound {α : Type u} (S : AssocSemigroup α)
    (q : TwoStackQ α) (ops : List (QueueOp α)) :
    totalCost S q ops + potential (execOps S q ops) ≤ potential q + 2 * ops.length := by
  induction ops generalizing q with
  | nil =>
    simp [totalCost, execOps]
  | cons op ops ih =>
    simp only [totalCost, execOps, List.length_cons]
    have hstep : opCost q op + potential (stepOp S q op) ≤ potential q + 2 := by
      cases op with
      | push x => exact push_amortized_bound S q x
      | pop =>
        simp only [opCost, stepOp]
        have hp := pop_amortized_bound S q
        omega
    have hih := ih (stepOp S q op)
    omega

/-- Master Amortized O(1) Complexity Theorem: starting from an empty queue,
    ANY sequence of `m` operations incurs at most `2 * m` total work (strictly O(1) amortized). -/
theorem trace_from_empty_linear {α : Type u} (S : AssocSemigroup α) (ops : List (QueueOp α)) :
    totalCost S TwoStackQ.empty ops ≤ 2 * ops.length := by
  have h := trace_amortized_bound S TwoStackQ.empty ops
  have h0 : potential (TwoStackQ.empty : TwoStackQ α) = 0 := rfl
  omega

/-! ## Part 4: End-to-End Linear Sliding-Window Equivalence to Quadratic Recomputation -/

/-- Prime the two-stack queue by pushing a list of initial elements. -/
def pushMany {α : Type u} (S : AssocSemigroup α) (q : TwoStackQ α) : List α → TwoStackQ α
  | [] => q
  | x :: xs => pushMany S (q.push S x) xs

theorem pushMany_wf {α : Type u} (S : AssocSemigroup α) {q : TwoStackQ α}
    (hwf : QueueWF S q) (xs : List α) :
    QueueWF S (pushMany S q xs) := by
  induction xs generalizing q with
  | nil => exact hwf
  | cons x xs ih => exact ih (push_wf S hwf x)

theorem pushMany_toList {α : Type u} (S : AssocSemigroup α) (q : TwoStackQ α) (xs : List α) :
    (pushMany S q xs).toList = q.toList ++ xs := by
  induction xs generalizing q with
  | nil => simp [pushMany]
  | cons x xs ih =>
    simp only [pushMany]
    rw [ih, push_toList, List.append_assoc]
    rfl

/-- Emit the current window query and advance through the remaining suffix in O(1) amortized/step. -/
def linearSlidingStep {α : Type u} (S : AssocSemigroup α) (q : TwoStackQ α) :
    List α → List (Option α)
  | [] => [q.query S]
  | x :: rest => q.query S :: linearSlidingStep S (q.slideStep S x) rest

/-- Full O(n) linear-time sliding-window aggregation via two-stack queue. -/
def linearSlidingAgg {α : Type u} (S : AssocSemigroup α) (w : Nat) (xs : List α) :
    List (Option α) :=
  if w = 0 then []
  else if xs.length < w then []
  else
    let q0 := pushMany S TwoStackQ.empty (xs.take w)
    linearSlidingStep S q0 (xs.drop w)

/-- Helper: advancing a window slice of width `w ≥ 1` by 1 equals dropping its head and
    appending the next element `x`. -/
private theorem windowSlice_step {α : Type u} {xs : List α} {w i : Nat} {x : α} {rest : List α}
    (hw : 0 < w) (hdrop : xs.drop (i + w) = x :: rest) :
    windowSlice xs w (i + 1) = (windowSlice xs w i).tail ++ [x] := by
  have hlen : i + w < xs.length :=
    Nat.lt_of_not_ge fun hge => by
      rw [List.drop_eq_nil_of_le hge] at hdrop
      cases hdrop
  have hi : i < xs.length := by omega
  have hdrop_i : xs.drop i = xs[i] :: xs.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hi]
  have hdrop_iw : xs.drop (i + w) = (xs.drop (i + 1)).drop (w - 1) := by
    rw [List.drop_drop]
    have heq : i + 1 + (w - 1) = i + w := by omega
    rw [heq]
  have htake_i : (xs.drop i).take w = xs[i] :: (xs.drop (i + 1)).take (w - 1) := by
    cases w with
    | zero => omega
    | succ w' =>
      rw [hdrop_i]
      rfl
  have htail : (windowSlice xs w i).tail = (xs.drop (i + 1)).take (w - 1) := by
    simp [windowSlice, htake_i]
  rw [htail]
  unfold windowSlice
  have hlt_d1 : w - 1 < (xs.drop (i + 1)).length := by
    simp [List.length_drop]
    omega
  have hget : (xs.drop (i + 1))[w - 1] = x := by
    have hd := List.drop_eq_getElem_cons hlt_d1
    rw [← hdrop_iw, hdrop] at hd
    injection hd with hx _
    exact hx.symm
  have htake_step : (xs.drop (i + 1)).take ((w - 1) + 1) =
      (xs.drop (i + 1)).take (w - 1) ++ [x] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlt_d1, Option.toList_some, hget]
  have hw1 : (w - 1) + 1 = w := by omega
  rw [← hw1]
  exact htake_step

/-- Inductive correspondence between `linearSlidingStep` and `quadSlidingAux`. -/
theorem linearSlidingStep_eq_quadSlidingAux {α : Type u} (S : AssocSemigroup α)
    {w : Nat} (hw : 0 < w) (xs : List α) :
    ∀ (rest : List α) (i : Nat) (q : TwoStackQ α),
      QueueWF S q →
      q.toList = windowSlice xs w i →
      xs.drop (i + w) = rest →
      linearSlidingStep S q rest = quadSlidingAux S w xs i (rest.length + 1) := by
  intro rest
  induction rest with
  | nil =>
    intro i q hwf hlist _
    simp only [linearSlidingStep, quadSlidingAux, List.length_nil]
    rw [query_eq_foldS S hwf, hlist]
  | cons x rest ih =>
    intro i q hwf hlist hdrop
    simp only [linearSlidingStep, quadSlidingAux, List.length_cons]
    have hhead : q.query S = foldS S (windowSlice xs w i) := by
      rw [query_eq_foldS S hwf, hlist]
    rw [hhead]
    congr 1
    have hstep := slideStep_sound S hwf x
    have hnext_slice : windowSlice xs w (i + 1) = (windowSlice xs w i).tail ++ [x] :=
      windowSlice_step hw hdrop
    have hnext_list : (q.slideStep S x).toList = windowSlice xs w (i + 1) := by
      rw [hstep.2.1, hlist, hnext_slice]
    have hnext_drop : xs.drop (i + 1 + w) = rest := by
      have h1 : xs.drop (i + 1 + w) = (xs.drop (i + w)).drop 1 := by
        rw [List.drop_drop]
        have heq : i + w + 1 = i + 1 + w := by omega
        rw [heq]
      rw [h1, hdrop]
      rfl
    exact ih (i + 1) (q.slideStep S x) hstep.1 hnext_list hnext_drop

/-- Master Semantic Equivalence Theorem (CODEX_AUDIT T11):
    For ANY associative semigroup `S`, ANY window width `w`, and ANY input list `xs`,
    the O(n) two-stack sliding-window aggregation produces the EXACT same output list
    as quadratic O(n·w) recomputation. -/
theorem linearSlidingAgg_eq_quadSlidingAgg {α : Type u} (S : AssocSemigroup α)
    (w : Nat) (xs : List α) :
    linearSlidingAgg S w xs = quadSlidingAgg S w xs := by
  unfold linearSlidingAgg quadSlidingAgg
  split
  · rfl
  · rename_i hw0
    split
    · rfl
    · rename_i hge
      have hw : 0 < w := Nat.pos_of_ne_zero hw0
      have hq0_wf : QueueWF S (pushMany S TwoStackQ.empty (xs.take w)) :=
        pushMany_wf S (empty_wf S) (xs.take w)
      have hq0_list : (pushMany S TwoStackQ.empty (xs.take w)).toList = windowSlice xs w 0 := by
        rw [pushMany_toList, empty_toList, List.nil_append]
        rfl
      have hdrop0 : xs.drop (0 + w) = xs.drop w := by simp
      have hlen : (xs.drop w).length = xs.length - w := List.length_drop
      rw [linearSlidingStep_eq_quadSlidingAux S hw xs (xs.drop w) 0 _ hq0_wf hq0_list hdrop0, hlen]

/-! ## Part 5: Monotonic-Deque Sliding-Window Minimum Specialization -/

/-- Indexed element for monotonic-deque sliding-window minimum. -/
structure IndexedVal where
  idx : Nat
  val : Int
  deriving DecidableEq, Repr

/-- Executable integer minimum. -/
def intMin (a b : Int) : Int :=
  if a ≤ b then a else b

/-- Standard integer minimum associative semigroup. -/
def intMinSG : AssocSemigroup Int where
  op := intMin
  assoc := fun a b c => by
    simp only [intMin]
    by_cases hab : a ≤ b <;> by_cases hbc : b ≤ c <;> by_cases hac : a ≤ c <;>
      simp [hab, hbc, hac] <;> omega

/-- Minimum value across a list of `IndexedVal`s (using `foldS intMinSG`). -/
def dequeMin (dq : List IndexedVal) : Option Int :=
  foldS intMinSG (dq.map IndexedVal.val)

/-- Drop dominated entries (`entry.val ≥ iv.val`) from the back of the monotonic deque,
    then append `iv` at the back. -/
def monoPruneBack (v : Int) : List IndexedVal → List IndexedVal
  | [] => []
  | e :: es =>
    match monoPruneBack v es with
    | [] => if v ≤ e.val then [] else [e]
    | rest => e :: rest

def monoPush (dq : List IndexedVal) (iv : IndexedVal) : List IndexedVal :=
  monoPruneBack iv.val dq ++ [iv]

/-- Evict expired entries from the front whose index is `< minIdx`. -/
def monoEvict (minIdx : Nat) : List IndexedVal → List IndexedVal
  | [] => []
  | e :: es => if e.idx < minIdx then monoEvict minIdx es else e :: es

/-- Weakly increasing value invariant of a monotonic-min deque. -/
def SortedByVal : List IndexedVal → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.val ≤ b.val ∧ SortedByVal (b :: rest)

/-- Pruning dominated entries from the back followed by pushing `iv` preserves the exact
    minimum of the deque! -/
theorem monoPush_preserves_min (dq : List IndexedVal) (iv : IndexedVal) :
    dequeMin (monoPush dq iv) = optCombine intMinSG (dequeMin dq) (some iv.val) := by
  induction dq with
  | nil =>
    simp [monoPush, monoPruneBack, dequeMin, foldS, optCombine]
  | cons e es ih =>
    simp only [monoPush, monoPruneBack]
    cases hpr : monoPruneBack iv.val es with
    | nil =>
      rw [monoPush, hpr, List.nil_append] at ih
      have hsub : optCombine intMinSG (foldS intMinSG (es.map IndexedVal.val)) (some iv.val) =
          some iv.val := ih.symm
      by_cases hle : iv.val ≤ e.val
      · simp only [hle, ↓reduceIte, List.nil_append, dequeMin, List.map_cons]
        rw [foldS_cons intMinSG e.val, optCombine_assoc, hsub]
        simp only [optCombine, intMinSG, intMin, foldS, List.map_nil, List.foldl_nil]
        by_cases he : e.val ≤ iv.val <;> simp [he] <;> omega
      · simp only [hle, ↓reduceIte, List.singleton_append, dequeMin, List.map_cons]
        rw [foldS_cons intMinSG e.val, foldS_cons intMinSG e.val, optCombine_assoc, hsub]
        simp [foldS, optCombine]
    | cons r rs =>
      rw [monoPush, hpr] at ih
      simp only [List.cons_append, dequeMin, List.map_cons] at ih ⊢
      rw [foldS_cons intMinSG e.val, ih, ← optCombine_assoc, ← foldS_cons]

/-- In any sorted monotonic-min deque, the front element's value IS the exact minimum. -/
theorem sortedByVal_head_eq_dequeMin {e : IndexedVal} {es : List IndexedVal}
    (hs : SortedByVal (e :: es)) :
    dequeMin (e :: es) = some e.val := by
  induction es generalizing e with
  | nil => rfl
  | cons b bs ih =>
    rcases hs with ⟨hle, hbs⟩
    simp only [dequeMin, List.map_cons]
    rw [foldS_cons]
    have htail : foldS intMinSG (b.val :: bs.map IndexedVal.val) = some b.val := ih hbs
    rw [htail]
    simp only [optCombine, intMinSG, intMin]
    simp [hle]

/-- Evicting expired elements from the front preserves `SortedByVal`. -/
theorem monoEvict_preserves_sorted (minIdx : Nat) (dq : List IndexedVal)
    (hs : SortedByVal dq) :
    SortedByVal (monoEvict minIdx dq) := by
  induction dq with
  | nil => trivial
  | cons e es ih =>
    simp only [monoEvict]
    split
    · cases es with
      | nil => trivial
      | cons b bs => exact ih hs.2
    · exact hs

/-! ## Part 6: Fail-Closed OOM Budgeted Allocator Model (CODEX_AUDIT T11) -/

/-- Fail-closed window aggregation outcome: either exact `.ok` result or `.oomAbort`. -/
inductive WinResult (β : Type u) where
  | ok (v : β)
  | oomAbort
  deriving DecidableEq, Repr

/-- Allocation capacity budget modeling heap growth limits (`calloc`/`realloc`). -/
structure AllocBudget where
  cap : Nat
  deriving DecidableEq, Repr

/-- Checked push: succeeds iff current queue size is strictly below `budget.cap`;
    otherwise fails closed with `.oomAbort` (zero NULL deref, zero silent truncation). -/
def checkedPush {α : Type u} (S : AssocSemigroup α) (budget : AllocBudget)
    (q : TwoStackQ α) (x : α) : WinResult (TwoStackQ α) :=
  if q.size < budget.cap then .ok (q.push S x) else .oomAbort

/-- Checked priming of the initial window elements. -/
def checkedPushMany {α : Type u} (S : AssocSemigroup α) (budget : AllocBudget)
    (q : TwoStackQ α) : List α → WinResult (TwoStackQ α)
  | [] => .ok q
  | x :: xs =>
    match checkedPush S budget q x with
    | .oomAbort => .oomAbort
    | .ok q' => checkedPushMany S budget q' xs

/-- Checked linear sliding step: pops oldest FIRST (freeing 1 slot), then calls `checkedPush`. -/
def checkedLinearSlidingStep {α : Type u} (S : AssocSemigroup α) (budget : AllocBudget)
    (q : TwoStackQ α) : List α → WinResult (List (Option α))
  | [] => .ok [q.query S]
  | x :: rest =>
    match checkedPush S budget (q.pop S) x with
    | .oomAbort => .oomAbort
    | .ok q' =>
      match checkedLinearSlidingStep S budget q' rest with
      | .oomAbort => .oomAbort
      | .ok tl => .ok (q.query S :: tl)

/-- Full OOM-checked O(n) linear sliding-window aggregation. -/
def checkedLinearSlidingAgg {α : Type u} (S : AssocSemigroup α) (budget : AllocBudget)
    (w : Nat) (xs : List α) : WinResult (List (Option α)) :=
  if w = 0 then .ok []
  else if xs.length < w then .ok []
  else
    match checkedPushMany S budget TwoStackQ.empty (xs.take w) with
    | .oomAbort => .oomAbort
    | .ok q0 => checkedLinearSlidingStep S budget q0 (xs.drop w)

theorem checkedPush_ok_iff {α : Type u} (S : AssocSemigroup α) (budget : AllocBudget)
    (q : TwoStackQ α) (x : α) :
    checkedPush S budget q x = .ok (q.push S x) ↔ q.size < budget.cap := by
  unfold checkedPush
  split
  · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h; exact ⟨(fun h' => nomatch h'), (fun h' => absurd h' h)⟩

theorem checkedPush_oom_of_ge {α : Type u} (S : AssocSemigroup α) (budget : AllocBudget)
    {q : TwoStackQ α} (hge : budget.cap ≤ q.size) (x : α) :
    checkedPush S budget q x = .oomAbort := by
  unfold checkedPush
  have hnot : ¬ (q.size < budget.cap) := Nat.not_lt.mpr hge
  simp [hnot]

theorem checkedPushMany_ok_within_budget {α : Type u} (S : AssocSemigroup α)
    (budget : AllocBudget) (q : TwoStackQ α) (xs : List α)
    (hcap : q.size + xs.length ≤ budget.cap) :
    checkedPushMany S budget q xs = .ok (pushMany S q xs) := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    simp only [checkedPushMany, pushMany]
    simp only [List.length_cons] at hcap
    have hlt : q.size < budget.cap := by omega
    rw [(checkedPush_ok_iff S budget q x).mpr hlt]
    apply ih
    rw [push_size]
    omega

theorem checkedPushMany_oom_of_exceeds {α : Type u} (S : AssocSemigroup α)
    (budget : AllocBudget) (q : TwoStackQ α) (xs : List α)
    (hq : q.size ≤ budget.cap) (hgt : budget.cap < q.size + xs.length) :
    checkedPushMany S budget q xs = .oomAbort := by
  induction xs generalizing q with
  | nil =>
    simp only [List.length_nil] at hgt
    omega
  | cons x xs ih =>
    simp only [checkedPushMany]
    simp only [List.length_cons] at hgt
    by_cases hlt : q.size < budget.cap
    · rw [(checkedPush_ok_iff S budget q x).mpr hlt]
      apply ih
      · rw [push_size]; omega
      · rw [push_size]; omega
    · rw [checkedPush_oom_of_ge S budget (Nat.le_of_not_lt hlt) x]

theorem checkedLinearSlidingStep_ok_within_budget {α : Type u} (S : AssocSemigroup α)
    (budget : AllocBudget) (q : TwoStackQ α) (rest : List α)
    (hpos : 0 < q.size) (hcap : q.size ≤ budget.cap) :
    checkedLinearSlidingStep S budget q rest = .ok (linearSlidingStep S q rest) := by
  induction rest generalizing q with
  | nil => rfl
  | cons x rest ih =>
    simp only [checkedLinearSlidingStep, linearSlidingStep]
    have hpop_lt : (q.pop S).size < budget.cap := by
      rw [pop_size]
      omega
    rw [(checkedPush_ok_iff S budget (q.pop S) x).mpr hpop_lt]
    dsimp only
    have hsz' : ((q.pop S).push S x).size = q.size := by
      rw [push_size, pop_size]
      omega
    rw [ih ((q.pop S).push S x) (by omega) (by omega)]
    rfl

/-- Master Budget-Sufficiency Theorem: whenever `w ≤ budget.cap`, the OOM-checked
    O(n) linear sliding-window aggregator succeeds with `.ok` and matches quadratic
    recomputation identically. -/
theorem checkedLinearSlidingAgg_exact_within_budget {α : Type u} (S : AssocSemigroup α)
    (budget : AllocBudget) (w : Nat) (xs : List α) (hcap : w ≤ budget.cap) :
    checkedLinearSlidingAgg S budget w xs = .ok (quadSlidingAgg S w xs) := by
  rw [← linearSlidingAgg_eq_quadSlidingAgg]
  unfold checkedLinearSlidingAgg linearSlidingAgg
  split
  · rfl
  · rename_i hw0
    split
    · rfl
    · rename_i hge
      have hlen_take : (xs.take w).length = w := List.length_take_of_le (Nat.le_of_not_lt hge)
      have hprime : checkedPushMany S budget TwoStackQ.empty (xs.take w) =
          .ok (pushMany S TwoStackQ.empty (xs.take w)) := by
        apply checkedPushMany_ok_within_budget
        simp [TwoStackQ.empty, TwoStackQ.size, hlen_take]
        exact hcap
      rw [hprime]
      apply checkedLinearSlidingStep_ok_within_budget
      · rw [size_eq_toList_length, pushMany_toList, empty_toList, List.nil_append, hlen_take]
        exact Nat.pos_of_ne_zero hw0
      · rw [size_eq_toList_length, pushMany_toList, empty_toList, List.nil_append, hlen_take]
        exact hcap

/-- Master Fail-Closed OOM Theorem: whenever a non-empty window is required (`0 < w ≤ xs.length`)
    and `budget.cap < w`, `checkedLinearSlidingAgg` deterministically returns `.oomAbort`
    (never partial/corrupt `.ok`). -/
theorem checkedLinearSlidingAgg_fail_closed_oom {α : Type u} (S : AssocSemigroup α)
    (budget : AllocBudget) {w : Nat} {xs : List α}
    (hw : 0 < w) (hlen : w ≤ xs.length) (hoom : budget.cap < w) :
    checkedLinearSlidingAgg S budget w xs = .oomAbort := by
  unfold checkedLinearSlidingAgg
  have hw0 : w ≠ 0 := Nat.ne_of_gt hw
  have hnotlt : ¬ (xs.length < w) := Nat.not_lt.mpr hlen
  simp only [hw0, ↓reduceIte, hnotlt]
  have hlen_take : (xs.take w).length = w := List.length_take_of_le hlen
  have hprime : checkedPushMany S budget TwoStackQ.empty (xs.take w) = .oomAbort := by
    apply checkedPushMany_oom_of_exceeds
    · simp [TwoStackQ.empty, TwoStackQ.size]
    · simp [TwoStackQ.empty, TwoStackQ.size, hlen_take]
      exact hoom
  rw [hprime]

/-- Zero-Silent-Corruption Dichotomy Theorem: for EVERY budget, window width, and input,
    `checkedLinearSlidingAgg` either fails closed (`.oomAbort`) OR returns the EXACT
    quadratic specification `.ok (quadSlidingAgg S w xs)`. -/
theorem checkedLinearSlidingAgg_sound_or_oom {α : Type u} (S : AssocSemigroup α)
    (budget : AllocBudget) (w : Nat) (xs : List α) :
    checkedLinearSlidingAgg S budget w xs = .oomAbort ∨
    checkedLinearSlidingAgg S budget w xs = .ok (quadSlidingAgg S w xs) := by
  by_cases hcap : w ≤ budget.cap
  · exact Or.inr (checkedLinearSlidingAgg_exact_within_budget S budget w xs hcap)
  · have hoom : budget.cap < w := Nat.lt_of_not_ge hcap
    by_cases hw0 : w = 0
    · exact Or.inr (by simp [checkedLinearSlidingAgg, quadSlidingAgg, hw0])
    · by_cases hlt : xs.length < w
      · exact Or.inr (by simp [checkedLinearSlidingAgg, quadSlidingAgg, hw0, hlt])
      · exact Or.inl (checkedLinearSlidingAgg_fail_closed_oom S budget
          (Nat.pos_of_ne_zero hw0) (Nat.le_of_not_lt hlt) hoom)

/-! ## Part 7: Concrete Negative-Control Refutation Theorems (`¬ ...`) -/

/-- Standard integer addition semigroup. -/
def intAddSG : AssocSemigroup Int where
  op := (· + ·)
  assoc := Int.add_assoc

/-- Non-commutative associative semigroup: list concatenation (`List Nat`). -/
def listAppendSG : AssocSemigroup (List Nat) where
  op := (· ++ ·)
  assoc := List.append_assoc

/-- Negative Control 1: Non-associative operator (integer subtraction `a - b`) BREAKS
    two-stack sliding-window equivalence against left-to-right quadratic fold! -/
def rawFoldL (op : Int → Int → Int) : List Int → Option Int
  | [] => none
  | x :: xs => some (xs.foldl op x)

def rawPush (op : Int → Int → Int) (q : TwoStackQ Int) (x : Int) : TwoStackQ Int :=
  let newAgg := match q.back with
    | [] => x
    | b :: _ => op b.agg x
  ⟨q.front, ⟨x, newAgg⟩ :: q.back⟩

def rawPour (op : Int → Int → Int) : List (StackEntry Int) → List (StackEntry Int) → List (StackEntry Int)
  | [], acc => acc
  | e :: es, acc =>
    let newAgg := match acc with
      | [] => e.val
      | f :: _ => op e.val f.agg
    rawPour op es (⟨e.val, newAgg⟩ :: acc)

def rawPop (op : Int → Int → Int) (q : TwoStackQ Int) : TwoStackQ Int :=
  match q.front with
  | _ :: fs => ⟨fs, q.back⟩
  | [] =>
    match rawPour op q.back [] with
    | [] => ⟨[], []⟩
    | _ :: fs => ⟨fs, []⟩

def rawQuery (op : Int → Int → Int) (q : TwoStackQ Int) : Option Int :=
  match q.front, q.back with
  | [], [] => none
  | f :: _, [] => some f.agg
  | [], b :: _ => some b.agg
  | f :: _, b :: _ => some (op f.agg b.agg)

theorem neg_non_associative_sub_fails :
    ¬ (∀ (a b c d : Int),
        let q0 := rawPush (· - ·) (rawPush (· - ·) (rawPush (· - ·) (rawPush (· - ·) TwoStackQ.empty a) b) c) d
        let q1 := rawPop (· - ·) q0
        rawQuery (· - ·) q1 = rawFoldL (· - ·) [b, c, d]) := by
  intro h
  have h1 := h 0 10 5 2
  simp [rawPush, rawPop, rawPour, rawQuery, rawFoldL, TwoStackQ.empty] at h1

/-- Negative Control 2: Buggy `query` that combines `S.op b.agg f.agg` (reversed order)
    FAILS for non-commutative associative semigroups (`List.append`). -/
def buggyReversedQuery {α : Type u} (S : AssocSemigroup α) (q : TwoStackQ α) : Option α :=
  match q.front, q.back with
  | [], [] => none
  | f :: _, [] => some f.agg
  | [], b :: _ => some b.agg
  | f :: _, b :: _ => some (S.op b.agg f.agg)

theorem neg_buggy_reversed_query_fails :
    ¬ (∀ q : TwoStackQ (List Nat), QueueWF listAppendSG q →
        buggyReversedQuery listAppendSG q = foldS listAppendSG q.toList) := by
  intro h
  let q : TwoStackQ (List Nat) := ⟨[⟨[1], [1]⟩], [⟨[2], [2]⟩]⟩
  have hwf : QueueWF listAppendSG q := ⟨⟨trivial, rfl⟩, ⟨trivial, rfl⟩⟩
  have hbad := h q hwf
  simp [q, buggyReversedQuery, listAppendSG, foldS, TwoStackQ.toList] at hbad

/-- Negative Control 3: Buggy `pour` that forgets to reverse `back` into `front`
    FAILS to preserve FIFO queue order on non-commutative semigroups. -/
def buggyNoReversePop {α : Type u} (_S : AssocSemigroup α) (q : TwoStackQ α) : TwoStackQ α :=
  match q.front with
  | _ :: fs => ⟨fs, q.back⟩
  | [] =>
    match q.back with
    | [] => ⟨[], []⟩
    | _ :: bs => ⟨bs, []⟩

theorem neg_buggy_no_reverse_pop_fails :
    ¬ (∀ q : TwoStackQ (List Nat),
        (buggyNoReversePop listAppendSG q).toList = q.toList.tail) := by
  intro h
  let q : TwoStackQ (List Nat) :=
    (TwoStackQ.empty.push listAppendSG [1]).push listAppendSG [2]
  have hbad := h q
  simp [q, buggyNoReversePop, TwoStackQ.push, TwoStackQ.empty, TwoStackQ.toList] at hbad

/-- Negative Control 4: Buggy OOM handler that silently drops elements on OOM instead of
    failing closed violates the zero-silent-corruption dichotomy (returns `.ok` with wrong sum!). -/
def buggyDropOnOomPush {α : Type u} (S : AssocSemigroup α) (budget : AllocBudget)
    (q : TwoStackQ α) (x : α) : TwoStackQ α :=
  if q.size < budget.cap then q.push S x else q

def buggyDropOnOomAgg {α : Type u} (S : AssocSemigroup α) (budget : AllocBudget)
    (w : Nat) (xs : List α) : WinResult (List (Option α)) :=
  if w = 0 then .ok []
  else if xs.length < w then .ok []
  else
    let q0 := (xs.take w).foldl (buggyDropOnOomPush S budget) TwoStackQ.empty
    .ok (linearSlidingStep S q0 (xs.drop w))

theorem neg_buggy_drop_on_oom_corrupts :
    ¬ (∀ (budget : AllocBudget) (w : Nat) (xs : List Int),
        buggyDropOnOomAgg intAddSG budget w xs = .oomAbort ∨
        buggyDropOnOomAgg intAddSG budget w xs = .ok (quadSlidingAgg intAddSG w xs)) := by
  intro h
  have hbad := h ⟨2⟩ 3 [10, 20, 30]
  rcases hbad with h1 | h2
  · simp [buggyDropOnOomAgg] at h1
  · simp [buggyDropOnOomAgg, buggyDropOnOomPush, TwoStackQ.push, TwoStackQ.empty,
      TwoStackQ.size, TwoStackQ.query, linearSlidingStep, quadSlidingAgg, quadSlidingAux,
      windowSlice, foldS, intAddSG] at h2

/-- Negative Control 5: Buggy monotonic-deque eviction using `≤` instead of `<`
    (off-by-one eviction of the still-in-window boundary element) loses the true minimum! -/
def buggyOffByOneEvict (minIdx : Nat) : List IndexedVal → List IndexedVal
  | [] => []
  | e :: es => if e.idx ≤ minIdx then buggyOffByOneEvict minIdx es else e :: es

theorem neg_buggy_off_by_one_evict_loses_min :
    ¬ (∀ (dq : List IndexedVal) (minIdx : Nat),
        dequeMin (buggyOffByOneEvict minIdx dq) = dequeMin (monoEvict minIdx dq)) := by
  intro h
  have hbad := h [⟨1, 5⟩, ⟨2, 9⟩] 1
  simp [buggyOffByOneEvict, monoEvict, dequeMin, foldS, intMinSG, intMin] at hbad

/-! ## Part 8: Executable `rfl` / `decide` Witnesses -/

/-- Witness 1 (`rfl`): Integer sum sliding window `[1, 2, 3, 4, 5]` with `w = 3`. -/
theorem witness_int_add_sliding_window :
    linearSlidingAgg intAddSG 3 [1, 2, 3, 4, 5] = [some 6, some 9, some 12] := rfl

/-- Witness 2 (`rfl`): Non-commutative list-concatenation sliding window preserves exact order. -/
theorem witness_noncommutative_concat_sliding_window :
    linearSlidingAgg listAppendSG 3 [[1], [2], [3], [4], [5]] =
      [some [1, 2, 3], some [2, 3, 4], some [3, 4, 5]] := rfl

/-- Witness 3 (`rfl`): Sliding-window minimum matches quadratic recomputation. -/
theorem witness_int_min_matches_quad :
    linearSlidingAgg intMinSG 3 [5, 2, 8, 1, 4, 3] =
      quadSlidingAgg intMinSG 3 [5, 2, 8, 1, 4, 3] := rfl

/-- Witness 4 (`rfl`): Checked OOM fails closed when `budget.cap < w`. -/
theorem witness_checked_oom_fail_closed :
    checkedLinearSlidingAgg intAddSG ⟨2⟩ 3 [1, 2, 3, 4] = .oomAbort := rfl

/-- Witness 5 (`rfl`): Checked OOM succeeds with exact result when `budget.cap = w`. -/
theorem witness_checked_within_budget_ok :
    checkedLinearSlidingAgg intAddSG ⟨3⟩ 3 [1, 2, 3, 4, 5] =
      .ok [some 6, some 9, some 12] := rfl

/-- Witness 6 (`decide`): Concrete 8-operation mixed trace satisfies `totalCost ≤ 2 * m`. -/
theorem witness_amortized_cost_concrete :
    let ops : List (QueueOp Int) :=
      [.push 10, .push 20, .push 30, .pop, .push 40, .pop, .pop, .push 50]
    totalCost intAddSG TwoStackQ.empty ops ≤ 2 * ops.length := by
  decide

/-! ## Part 9: Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`) -/

/-- info: 'LinearSlidingWindowAggMonoidSound.query_eq_foldS' depends on axioms: [propext] -/
#guard_msgs in
#print axioms query_eq_foldS

/-- info: 'LinearSlidingWindowAggMonoidSound.trace_from_empty_linear' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms trace_from_empty_linear

/-- info: 'LinearSlidingWindowAggMonoidSound.linearSlidingAgg_eq_quadSlidingAgg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms linearSlidingAgg_eq_quadSlidingAgg

/-- info: 'LinearSlidingWindowAggMonoidSound.monoPush_preserves_min' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms monoPush_preserves_min

/-- info: 'LinearSlidingWindowAggMonoidSound.checkedLinearSlidingAgg_exact_within_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms checkedLinearSlidingAgg_exact_within_budget

/-- info: 'LinearSlidingWindowAggMonoidSound.checkedLinearSlidingAgg_fail_closed_oom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms checkedLinearSlidingAgg_fail_closed_oom

/-- info: 'LinearSlidingWindowAggMonoidSound.checkedLinearSlidingAgg_sound_or_oom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms checkedLinearSlidingAgg_sound_or_oom

end LinearSlidingWindowAggMonoidSound
