/-
  Wave 44 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/BeyondPerceusStreamFusionZeroAllocSound.lean

  Beyond-Perceus Producer-Consumer Stream Fusion Soundness:
  Proves that fusing `arr.where(p).map(f).fold(z, op)` eliminates all
  intermediate array allocations (2 -> 0) while preserving:
    1. Exact output value and short-circuit failure propagation
    2. Exact left-to-right element order observed by `op`
    3. Zero Perceus leaks on both normal completion and early error
    4. Three concrete fail-closed negative controls (missing error tail-drop,
       reversed traversal order, and blindly fusing a fallible mapper)

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/BeyondPerceusStreamFusionZeroAllocSound.lean
-/

namespace ZedVerify.BeyondPerceusStreamFusionZeroAllocSound

/-! ## Section 1: Core Execution & Perceus Accounting Model -/

/-- Fallible step outcome supporting short-circuit error propagation. -/
inductive Outcome (ε α : Type) where
  | ok (val : α)
  | err (e : ε)
  deriving DecidableEq, Repr

/-- Perceus heap allocation and liveness accounting. -/
structure HeapStats where
  intermArrayAllocs : Nat
  liveIntermArrays  : Nat
  liveOwnedElems    : Nat
  deriving DecidableEq, Repr

/-- Observable pipeline result: final outcome, ordered trace of elements fed to `op`,
    and Perceus heap statistics. -/
structure ExecResult (ε β γ : Type) where
  outcome : Outcome ε γ
  trace   : List β
  stats   : HeapStats
  deriving DecidableEq, Repr

/-! ## Section 2: Unfused Staged Perceus Semantics (`arr.where(p).map(f).fold(z, op)`) -/

def perceusWhereLoop (p : α → Bool) : List α → Nat → List α × Nat
  | [], live => ([], live)
  | x :: xs, live =>
      if p x then
        let (kept, live') := perceusWhereLoop p xs live
        (x :: kept, live')
      else
        perceusWhereLoop p xs (live - 1)

/-- Stage 1 (`arr.where(p)`): allocates 1 intermediate array and drops rejected elements. -/
def perceusWhere (arr : List α) (p : α → Bool) (st : HeapStats) : List α × HeapStats :=
  let (kept, live') := perceusWhereLoop p arr st.liveOwnedElems
  (kept, { intermArrayAllocs := st.intermArrayAllocs + 1
           liveIntermArrays  := st.liveIntermArrays + 1
           liveOwnedElems    := live' })

/-- Stage 2 (`arr1.map(f)`): allocates 1 intermediate array, maps owned elements in-order,
    and frees the Stage-1 intermediate array at completion. -/
def perceusMap (arr1 : List α) (f : α → β) (st : HeapStats) : List β × HeapStats :=
  (arr1.map f, { intermArrayAllocs := st.intermArrayAllocs + 1
                 liveIntermArrays  := st.liveIntermArrays
                 liveOwnedElems    := st.liveOwnedElems })

/-- Stage 3 (`arr2.fold(z, op)`): left-to-right short-circuit fold recording every element
    observed by `op`; on `.err e`, Perceus unwind drops all remaining elements `ys`
    and frees the Stage-2 intermediate array. -/
def perceusFoldLoop (op : γ → β → Outcome ε γ) :
    List β → γ → List β → HeapStats → ExecResult ε β γ
  | [], acc, revTrace, st =>
      { outcome := .ok acc
        trace   := revTrace.reverse
        stats   := { st with liveIntermArrays := st.liveIntermArrays - 1 } }
  | y :: ys, acc, revTrace, st =>
      let stAfterY := { st with liveOwnedElems := st.liveOwnedElems - 1 }
      match op acc y with
      | .ok acc' => perceusFoldLoop op ys acc' (y :: revTrace) stAfterY
      | .err e =>
          { outcome := .err e
            trace   := (y :: revTrace).reverse
            stats   := { intermArrayAllocs := stAfterY.intermArrayAllocs
                         liveIntermArrays  := stAfterY.liveIntermArrays - 1
                         liveOwnedElems    := stAfterY.liveOwnedElems - ys.length } }

/-- Full unfused Perceus execution starting with `arr.length` owned elements. -/
def execUnfused (arr : List α) (p : α → Bool) (f : α → β)
    (z : γ) (op : γ → β → Outcome ε γ) : ExecResult ε β γ :=
  let (arr1, st1) := perceusWhere arr p
    { intermArrayAllocs := 0, liveIntermArrays := 0, liveOwnedElems := arr.length }
  let (arr2, st2) := perceusMap arr1 f st1
  perceusFoldLoop op arr2 z [] st2

/-! ## Section 3: Fused Beyond-Perceus Zero-Alloc Semantics -/

/-- Single-pass fused loop: zero intermediate array allocations, drops rejected elements
    immediately, feeds `f x` to `op` in order, and drops remaining tail `xs` on `.err e`. -/
def fusedLoop (p : α → Bool) (f : α → β) (op : γ → β → Outcome ε γ) :
    List α → γ → List β → HeapStats → ExecResult ε β γ
  | [], acc, revTrace, st =>
      { outcome := .ok acc, trace := revTrace.reverse, stats := st }
  | x :: xs, acc, revTrace, st =>
      let stAfterX := { st with liveOwnedElems := st.liveOwnedElems - 1 }
      if p x then
        let y := f x
        match op acc y with
        | .ok acc' => fusedLoop p f op xs acc' (y :: revTrace) stAfterX
        | .err e =>
            { outcome := .err e
              trace   := (y :: revTrace).reverse
              stats   := { stAfterX with liveOwnedElems := stAfterX.liveOwnedElems - xs.length } }
      else
        fusedLoop p f op xs acc revTrace stAfterX

/-- Full fused Beyond-Perceus execution of `arr.where(p).map(f).fold(z, op)`. -/
def execFused (arr : List α) (p : α → Bool) (f : α → β)
    (z : γ) (op : γ → β → Outcome ε γ) : ExecResult ε β γ :=
  fusedLoop p f op arr z []
    { intermArrayAllocs := 0, liveIntermArrays := 0, liveOwnedElems := arr.length }

/-! ## Section 4: Structural Lemmas -/

private theorem perceusWhereLoop_fst (p : α → Bool) :
    ∀ (arr : List α) (live : Nat), (perceusWhereLoop p arr live).1 = arr.filter p
  | [], _ => rfl
  | x :: xs, live => by
      simp only [perceusWhereLoop, List.filter]
      cases p x <;> simp [perceusWhereLoop_fst]

private theorem perceusWhereLoop_snd (p : α → Bool) :
    ∀ (arr : List α) (extra : Nat),
      (perceusWhereLoop p arr (arr.length + extra)).2 = (arr.filter p).length + extra
  | [], extra => by simp [perceusWhereLoop]
  | x :: xs, extra => by
      simp only [perceusWhereLoop, List.filter, List.length_cons]
      cases p x
      · have hsub : xs.length + 1 + extra - 1 = xs.length + extra := by omega
        simp only [Bool.false_eq_true, ↓reduceIte, hsub]
        exact perceusWhereLoop_snd p xs extra
      · have hadd : xs.length + 1 + extra = xs.length + (extra + 1) := by omega
        simp only [↓reduceIte, hadd]
        have ih := perceusWhereLoop_snd p xs (extra + 1)
        simp only [List.length_cons]
        omega

private theorem execUnfused_eq (arr : List α) (p : α → Bool) (f : α → β)
    (z : γ) (op : γ → β → Outcome ε γ) :
    execUnfused arr p f z op =
    perceusFoldLoop op ((arr.filter p).map f) z []
      { intermArrayAllocs := 2
        liveIntermArrays  := 1
        liveOwnedElems    := ((arr.filter p).map f).length } := by
  have hfst := perceusWhereLoop_fst p arr arr.length
  have hsnd := perceusWhereLoop_snd p arr 0
  simp only [Nat.add_zero] at hsnd
  unfold execUnfused perceusWhere perceusMap
  simp only [List.length_map]
  rw [show perceusWhereLoop p arr arr.length = (arr.filter p, (arr.filter p).length) from
    Prod.ext hfst hsnd]

private theorem fusedLoop_eq_perceusFoldLoop_outcome_trace
    (p : α → Bool) (f : α → β) (op : γ → β → Outcome ε γ) :
    ∀ (arr : List α) (acc : γ) (revTrace : List β) (stF stU : HeapStats),
      (fusedLoop p f op arr acc revTrace stF).outcome =
        (perceusFoldLoop op ((arr.filter p).map f) acc revTrace stU).outcome ∧
      (fusedLoop p f op arr acc revTrace stF).trace =
        (perceusFoldLoop op ((arr.filter p).map f) acc revTrace stU).trace
  | [], acc, revTrace, stF, stU => by simp [fusedLoop, perceusFoldLoop]
  | x :: xs, acc, revTrace, stF, stU => by
      simp only [fusedLoop, List.filter]
      cases p x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact fusedLoop_eq_perceusFoldLoop_outcome_trace p f op xs acc revTrace
          { stF with liveOwnedElems := stF.liveOwnedElems - 1 } stU
      · simp only [↓reduceIte, List.map_cons, perceusFoldLoop]
        cases op acc (f x) with
        | ok acc' =>
            exact fusedLoop_eq_perceusFoldLoop_outcome_trace p f op xs acc' (f x :: revTrace)
              { stF with liveOwnedElems := stF.liveOwnedElems - 1 }
              { stU with liveOwnedElems := stU.liveOwnedElems - 1 }
        | err e => exact ⟨rfl, rfl⟩

private theorem fusedLoop_stats
    (p : α → Bool) (f : α → β) (op : γ → β → Outcome ε γ) :
    ∀ (arr : List α) (acc : γ) (revTrace : List β) (allocs liveArr : Nat),
      (fusedLoop p f op arr acc revTrace
        { intermArrayAllocs := allocs, liveIntermArrays := liveArr, liveOwnedElems := arr.length }).stats =
      { intermArrayAllocs := allocs, liveIntermArrays := liveArr, liveOwnedElems := 0 }
  | [], _, _, _, _ => by simp [fusedLoop]
  | x :: xs, acc, revTrace, allocs, liveArr => by
      simp only [fusedLoop, List.length_cons, Nat.add_sub_cancel]
      cases p x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact fusedLoop_stats p f op xs acc revTrace allocs liveArr
      · simp only [↓reduceIte]
        cases op acc (f x) with
        | ok acc' => exact fusedLoop_stats p f op xs acc' (f x :: revTrace) allocs liveArr
        | err e   => simp

private theorem perceusFoldLoop_stats (op : γ → β → Outcome ε γ) :
    ∀ (ys : List β) (acc : γ) (revTrace : List β) (allocs : Nat),
      (perceusFoldLoop op ys acc revTrace
        { intermArrayAllocs := allocs, liveIntermArrays := 1, liveOwnedElems := ys.length }).stats =
      { intermArrayAllocs := allocs, liveIntermArrays := 0, liveOwnedElems := 0 }
  | [], _, _, _ => by simp [perceusFoldLoop]
  | y :: ys, acc, revTrace, allocs => by
      simp only [perceusFoldLoop, List.length_cons, Nat.add_sub_cancel]
      cases op acc y with
      | ok acc' => exact perceusFoldLoop_stats op ys acc' (y :: revTrace) allocs
      | err e   => simp

private theorem fusedLoop_append_ok
    (p : α → Bool) (f : α → β) (op : γ → β → Outcome ε γ) :
    ∀ (pre post : List α) (acc accPre : γ) (revTrace : List β) (st : HeapStats),
      st.liveOwnedElems = (pre ++ post).length →
      (fusedLoop p f op pre acc revTrace
        { st with liveOwnedElems := pre.length }).outcome = .ok accPre →
      fusedLoop p f op (pre ++ post) acc revTrace st =
      fusedLoop p f op post accPre
        (((pre.filter p).map f).reverse ++ revTrace)
        { st with liveOwnedElems := post.length }
  | [], post, acc, accPre, revTrace, st, hlive, hok => by
      simp only [fusedLoop, Outcome.ok.injEq] at hok
      subst hok
      simp only [List.nil_append, List.filter_nil, List.map_nil, List.reverse_nil] at hlive ⊢
      cases st
      simp only at hlive ⊢
      simp [hlive]
  | x :: pre, post, acc, accPre, revTrace, st, hlive, hok => by
      simp only [List.cons_append, List.length_cons] at hlive ⊢
      have hsub : st.liveOwnedElems - 1 = (pre ++ post).length := by omega
      simp only [fusedLoop] at hok ⊢
      cases hp : p x
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.add_sub_cancel] at hok ⊢
        simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
        exact fusedLoop_append_ok p f op pre post acc accPre revTrace
          { st with liveOwnedElems := st.liveOwnedElems - 1 } hsub hok
      · simp only [hp, ↓reduceIte, List.length_cons, Nat.add_sub_cancel] at hok ⊢
        cases hop : op acc (f x) with
        | err e => simp [hop] at hok
        | ok acc' =>
            simp only [hop] at hok ⊢
            have ih := fusedLoop_append_ok p f op pre post acc' accPre (f x :: revTrace)
              { st with liveOwnedElems := st.liveOwnedElems - 1 } hsub hok
            simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons,
              List.reverse_cons, List.append_assoc, List.singleton_append]
            exact ih

/-! ## Section 5: Main Mechanized Soundness Theorems -/

/-- Theorem 1: Fused execution produces the exact same outcome (both `ok` value and
    short-circuit `err` error) as unfused `arr.where(p).map(f).fold(z, op)`. -/
theorem fused_exact_value_and_short_circuit_sound
    (arr : List α) (p : α → Bool) (f : α → β) (z : γ) (op : γ → β → Outcome ε γ) :
    (execFused arr p f z op).outcome = (execUnfused arr p f z op).outcome := by
  rw [execUnfused_eq]
  exact (fusedLoop_eq_perceusFoldLoop_outcome_trace p f op arr z [] _ _).1

/-- Theorem 2: Fused execution feeds the exact same sequence of mapped elements in the
    exact same order to `op` (including up to any short-circuit failure). -/
theorem fused_exact_element_order_sound
    (arr : List α) (p : α → Bool) (f : α → β) (z : γ) (op : γ → β → Outcome ε γ) :
    (execFused arr p f z op).trace = (execUnfused arr p f z op).trace := by
  rw [execUnfused_eq]
  exact (fusedLoop_eq_perceusFoldLoop_outcome_trace p f op arr z [] _ _).2

/-- Theorem 3: Stream fusion eliminates both intermediate array allocations (`2 -> 0`). -/
theorem fused_zero_interm_alloc
    (arr : List α) (p : α → Bool) (f : α → β) (z : γ) (op : γ → β → Outcome ε γ) :
    (execFused arr p f z op).stats.intermArrayAllocs = 0 ∧
    (execUnfused arr p f z op).stats.intermArrayAllocs = 2 := by
  rw [execFused, fusedLoop_stats, execUnfused_eq, perceusFoldLoop_stats]
  exact ⟨rfl, rfl⟩

/-- Theorem 4: Fused execution has zero Perceus leaks (0 live intermediate arrays and
    0 live owned elements) on every path, including early short-circuit failure. -/
theorem fused_zero_perceus_leaks
    (arr : List α) (p : α → Bool) (f : α → β) (z : γ) (op : γ → β → Outcome ε γ) :
    (execFused arr p f z op).stats.liveIntermArrays = 0 ∧
    (execFused arr p f z op).stats.liveOwnedElems = 0 := by
  rw [execFused, fusedLoop_stats]
  exact ⟨rfl, rfl⟩

/-- Theorem 5: Unfused reference Perceus execution also terminates with zero leaks,
    confirming that fusion preserves the reference Perceus leak-freedom invariant. -/
theorem unfused_zero_perceus_leaks
    (arr : List α) (p : α → Bool) (f : α → β) (z : γ) (op : γ → β → Outcome ε γ) :
    (execUnfused arr p f z op).stats.liveIntermArrays = 0 ∧
    (execUnfused arr p f z op).stats.liveOwnedElems = 0 := by
  rw [execUnfused_eq, perceusFoldLoop_stats]
  exact ⟨rfl, rfl⟩

/-- Theorem 6: Explicit short-circuit prefix theorem — when `pre` succeeds with `accPre`,
    `p x = true`, and `op accPre (f x) = .err e`, `post` is never evaluated or traced,
    yet every element of `post` is cleanly dropped with zero Perceus leaks. -/
theorem fused_short_circuit_prefix_sound
    (pre post : List α) (x : α) (p : α → Bool) (f : α → β)
    (z accPre : γ) (op : γ → β → Outcome ε γ) (e : ε)
    (hpre : (execFused pre p f z op).outcome = .ok accPre)
    (hpx  : p x = true)
    (herr : op accPre (f x) = .err e) :
    (execFused (pre ++ x :: post) p f z op).outcome = .err e ∧
    (execFused (pre ++ x :: post) p f z op).trace = (pre.filter p).map f ++ [f x] ∧
    (execFused (pre ++ x :: post) p f z op).stats =
      { intermArrayAllocs := 0, liveIntermArrays := 0, liveOwnedElems := 0 } := by
  unfold execFused at hpre ⊢
  rw [fusedLoop_append_ok p f op pre (x :: post) z accPre [] _ rfl hpre]
  simp only [List.append_nil, fusedLoop, List.length_cons, Nat.add_sub_cancel, hpx, ↓reduceIte, herr,
    Nat.sub_self, List.reverse_cons, List.reverse_reverse, and_self]

/-- Theorem 7 (Master Soundness): Fusing `arr.where(p).map(f).fold(z, op)` preserves exact
    outcome, exact element order, eliminates both intermediate allocations (`2 -> 0`),
    and guarantees zero Perceus leaks. -/
theorem beyond_perceus_stream_fusion_master_sound
    (arr : List α) (p : α → Bool) (f : α → β) (z : γ) (op : γ → β → Outcome ε γ) :
    (execFused arr p f z op).outcome = (execUnfused arr p f z op).outcome ∧
    (execFused arr p f z op).trace = (execUnfused arr p f z op).trace ∧
    (execFused arr p f z op).stats.intermArrayAllocs = 0 ∧
    (execUnfused arr p f z op).stats.intermArrayAllocs = 2 ∧
    (execFused arr p f z op).stats.liveIntermArrays = 0 ∧
    (execFused arr p f z op).stats.liveOwnedElems = 0 :=
  ⟨fused_exact_value_and_short_circuit_sound arr p f z op,
   fused_exact_element_order_sound arr p f z op,
   (fused_zero_interm_alloc arr p f z op).1,
   (fused_zero_interm_alloc arr p f z op).2,
   (fused_zero_perceus_leaks arr p f z op).1,
   (fused_zero_perceus_leaks arr p f z op).2⟩

/-! ## Section 6: Concrete Negative-Control Counterexamples -/

/-- Buggy fused loop #1: forgets to run Perceus tail-drop on remaining elements `xs`
    when `op` short-circuits with `.err e`. -/
def buggyFusedNoErrDrop (p : α → Bool) (f : α → β) (op : γ → β → Outcome ε γ) :
    List α → γ → List β → HeapStats → ExecResult ε β γ
  | [], acc, revTrace, st => { outcome := .ok acc, trace := revTrace.reverse, stats := st }
  | x :: xs, acc, revTrace, st =>
      let stAfterX := { st with liveOwnedElems := st.liveOwnedElems - 1 }
      if p x then
        let y := f x
        match op acc y with
        | .ok acc' => buggyFusedNoErrDrop p f op xs acc' (y :: revTrace) stAfterX
        | .err e   => { outcome := .err e, trace := (y :: revTrace).reverse, stats := stAfterX }
      else
        buggyFusedNoErrDrop p f op xs acc revTrace stAfterX

/-- Negative Control 1: Omitting Perceus tail-drop on short-circuit error leaks 2 owned
    elements (`liveOwnedElems = 2 ≠ 0`), whereas `execFused` leaks 0. -/
theorem neg_buggy_fusion_missing_err_drop_leaks :
    let arr : List Nat := [1, 2, 3]
    let p : Nat → Bool := fun _ => true
    let f : Nat → Nat := fun x => x * 10
    let op : Nat → Nat → Outcome Nat Nat := fun _ y => if y == 10 then .err 99 else .ok y
    let buggy := buggyFusedNoErrDrop p f op arr 0 []
      { intermArrayAllocs := 0, liveIntermArrays := 0, liveOwnedElems := arr.length }
    let sound := execFused arr p f 0 op
    buggy.outcome = .err 99 ∧
    buggy.stats.liveOwnedElems = 2 ∧
    buggy.stats.liveOwnedElems ≠ 0 ∧
    sound.stats.liveOwnedElems = 0 := by
  decide

/-- Buggy fused loop #2: traverses the input right-to-left (`arr.reverse`), violating
    left-to-right element order for non-commutative folds. -/
def buggyFusedReverse (arr : List α) (p : α → Bool) (f : α → β)
    (z : γ) (op : γ → β → Outcome ε γ) : ExecResult ε β γ :=
  execFused arr.reverse p f z op

/-- Negative Control 2: Reversing traversal order corrupts both the observed element trace
    (`[30, 10] ≠ [10, 30]`) and a non-commutative fold outcome (`ok (-20) ≠ ok 20`). -/
theorem neg_buggy_right_fold_fusion_breaks_order_and_value :
    let arr : List Int := [1, 2, 3]
    let p : Int → Bool := fun x => x != 2
    let f : Int → Int := fun x => x * 10
    let op : Int → Int → Outcome Nat Int := fun acc y => .ok (y - acc)
    let buggy := buggyFusedReverse arr p f 0 op
    let ref   := execUnfused arr p f 0 op
    buggy.trace = [30, 10] ∧ ref.trace = [10, 30] ∧ buggy.trace ≠ ref.trace ∧
    buggy.outcome = .ok (-20) ∧ ref.outcome = .ok 20 ∧ buggy.outcome ≠ ref.outcome := by
  decide

/-- Eager staged vs. single-pass fused pipelines with a *fallible* mapper `f`. -/
def mapFallible (f : α → Outcome ε β) : List α → Outcome ε (List β)
  | [] => .ok []
  | x :: xs =>
      match f x with
      | .err e => .err e
      | .ok y  => match mapFallible f xs with
                  | .err e  => .err e
                  | .ok ys  => .ok (y :: ys)

def foldFallible (op : γ → β → Outcome ε γ) : List β → γ → Outcome ε γ
  | [], acc => .ok acc
  | y :: ys, acc =>
      match op acc y with
      | .err e   => .err e
      | .ok acc' => foldFallible op ys acc'

def eagerFalliblePipeline (arr : List α) (p : α → Bool)
    (f : α → Outcome ε β) (z : γ) (op : γ → β → Outcome ε γ) : Outcome ε γ :=
  match mapFallible f (arr.filter p) with
  | .err e   => .err e
  | .ok arr2 => foldFallible op arr2 z

def fusedFalliblePipeline (arr : List α) (p : α → Bool)
    (f : α → Outcome ε β) (z : γ) (op : γ → β → Outcome ε γ) : Outcome ε γ :=
  match arr with
  | [] => .ok z
  | x :: xs =>
      if p x then
        match f x with
        | .err e => .err e
        | .ok y  => match op z y with
                    | .err e => .err e
                    | .ok z' => fusedFalliblePipeline xs p f z' op
      else
        fusedFalliblePipeline xs p f z op

/-- Negative Control 3: Blindly fusing an eager pipeline when `f` can also fail is UNSOUND
    when `op` can fail: eager `map` fails on element `1` with `err 1` before `fold` runs,
    whereas fused execution fails earlier in `op` on element `0` with `err 2`. -/
theorem neg_buggy_fallible_map_fusion_changes_error :
    let arr : List Nat := [0, 1]
    let p : Nat → Bool := fun _ => true
    let f : Nat → Outcome Nat Nat := fun x => if x == 1 then .err 1 else .ok x
    let op : Nat → Nat → Outcome Nat Nat := fun _ y => if y == 0 then .err 2 else .ok y
    eagerFalliblePipeline arr p f 0 op = .err 1 ∧
    fusedFalliblePipeline arr p f 0 op = .err 2 ∧
    eagerFalliblePipeline arr p f 0 op ≠ fusedFalliblePipeline arr p f 0 op := by
  decide

/-! ## Section 7: Zero-Trust Axiom Audit -/

#print axioms ZedVerify.BeyondPerceusStreamFusionZeroAllocSound.fused_exact_value_and_short_circuit_sound
#print axioms ZedVerify.BeyondPerceusStreamFusionZeroAllocSound.fused_exact_element_order_sound
#print axioms ZedVerify.BeyondPerceusStreamFusionZeroAllocSound.fused_zero_interm_alloc
#print axioms ZedVerify.BeyondPerceusStreamFusionZeroAllocSound.fused_zero_perceus_leaks
#print axioms ZedVerify.BeyondPerceusStreamFusionZeroAllocSound.unfused_zero_perceus_leaks
#print axioms ZedVerify.BeyondPerceusStreamFusionZeroAllocSound.fused_short_circuit_prefix_sound
#print axioms ZedVerify.BeyondPerceusStreamFusionZeroAllocSound.beyond_perceus_stream_fusion_master_sound
#print axioms ZedVerify.BeyondPerceusStreamFusionZeroAllocSound.neg_buggy_fusion_missing_err_drop_leaks
#print axioms ZedVerify.BeyondPerceusStreamFusionZeroAllocSound.neg_buggy_right_fold_fusion_breaks_order_and_value
#print axioms ZedVerify.BeyondPerceusStreamFusionZeroAllocSound.neg_buggy_fallible_map_fusion_changes_error

end ZedVerify.BeyondPerceusStreamFusionZeroAllocSound
