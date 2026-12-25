/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Binary-Search & Dense Jump-Table Match Dispatch Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/SwitchJumpTableSound.lean
  Mirrors:
    zed/selfhost/codegen/match_gen.zed
    zed/backend/x64_full/x64_switch_opt.zed
    zed/backend/x64/switch_lut.zed
    zed/backend/arm64/switch_lut.zed
    zed/backend/wasm/switch_br_table.zed

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing exact semantic equivalence between
  sequential linear compare-chain `match` dispatch, balanced `O(log K)` binary-search
  decision-tree lowering (both two-way `CC_L`/`CC_E` and three-way `<`/`==`/`>`),
  dense offset-indexed jump-table dispatch (`k - k_min < span`), 64-bit unsigned
  single-branch range checks (`(k - k_min) <ᵤ span`), boxed atom-tag guards, and
  `@cryptosafe` branchless select lowering, together with explicit out-of-range
  fallback proofs, gap-slot fallback proofs, logarithmic depth bounds, and
  fail-closed negative-control counterexamples:

    Part 1 — Sorted Distinct Key-Arm Specifications & Linear Compare-Chain Semantics
      - `ArmEntry`, `StrictlySorted`, `DistinctKeys`, `isStrictlySorted`
      - `isStrictlySorted_eq_true_iff`
      - `evalLinear`, `evalLinear_not_mem`, `evalLinear_mem_of_distinct`, `evalLinear_mem_of_sorted`
      - `evalLinear_append_eq_left`, `evalLinear_append_eq_right`
      - `evalLinear_below_head`, `evalLinear_above_all`, `evalLinear_perm_eq`

    Part 2 — Balanced Binary-Search Decision Trees (`CC_L`/`CC_E` & 3-Way `<`/`==`/`>`)
      - `BSearchTree`, `evalBSearchTree`, `buildBSearchTree`, `treeDepth`
      - `evalBSearchTree_build_eq_evalLinear`
      - `evalBSearchTree_hit`, `evalBSearchTree_gap_fallback`, `evalBSearchTree_out_of_range`
      - `treeDepth_build_le` (exact `entries.length ≤ 2 ^ d → treeDepth ≤ d`)
      - `BSearchTree3`, `evalBSearchTree3`, `buildBSearchTree3`, `treeDepth3`
      - `evalBSearchTree3_build_eq_evalLinear`, `treeDepth3_build_le`

    Part 3 — Dense Offset-Indexed Jump-Table Dispatch (`k - k_min < span`)
      - `InRange`, `JumpTable`, `evalJumpTable`, `scatterSlots`, `buildJumpTable`
      - `evalJumpTable_below_min`, `evalJumpTable_above_span`, `evalJumpTable_out_of_range`
      - `evalJumpTable_gap_slot`, `evalJumpTable_hit`
      - `evalJumpTable_eq_evalLinear`
      - `buildTightJumpTable`, `inRange_tight`, `evalJumpTable_tight_eq_evalLinear`

    Part 4 — 64-Bit Unsigned Single-Branch Range Check (`(k - k_min) <ᵤ span`)
      - `u64InSpan`, `u64InSpan_iff_signed_range`, `u64_offset_eq_signed_diff`
      - `evalJumpTableU64`, `evalJumpTableU64_eq_evalLinear`
      - `evalJumpTableU64_out_of_range`, `evalJumpTableU64_gap_slot`

    Part 5 — Boxed Atom-Tag Guard, `@cryptosafe` Branchless Select & Master Equivalence
      - `BoxedVal`, `evalGuardedDispatch`, `evalGuardedDispatch_tag_mismatch`
      - `evalBranchlessCT`, `evalBranchlessCT_eq_evalLinear`
      - `match_dispatch_all_backends_sound`

    Part 6 — Fail-Closed Negative Controls & Kernel-Checked Executable Witnesses
      - `neg_unsorted_bsearch_unsound`
      - `neg_duplicate_keys_unsound`
      - `neg_span_too_small_unsound`
      - `neg_u64_wraparound_unsound`
      - `decide`-checked witnesses across signed integer, negative, gap, atom-tag, and 64-bit tables

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/SwitchJumpTableSound.lean
-/

namespace ZedVerify.SwitchJumpTableSound

/-! ============================================================================
    Part 1: Sorted Distinct Key-Arm Specifications & Linear Compare-Chain Semantics
    ============================================================================ -/

/-- A single match arm binding an integer or atom-tag key `key` to target arm `arm`. -/
structure ArmEntry (Arm : Type) where
  key : Int
  arm : Arm
  deriving DecidableEq, Repr

/-- Strictly increasing key order (`k_0 < k_1 < ... < k_{n-1}`), which implies distinct keys. -/
def StrictlySorted {Arm : Type} (entries : List (ArmEntry Arm)) : Prop :=
  entries.Pairwise (fun a b => a.key < b.key)

/-- Pairwise distinct keys (`k_i ≠ k_j` for `i ≠ j`). -/
def DistinctKeys {Arm : Type} (entries : List (ArmEntry Arm)) : Prop :=
  entries.Pairwise (fun a b => a.key ≠ b.key)

/-- Strictly sorted entries automatically have pairwise distinct keys. -/
theorem StrictlySorted.distinctKeys {Arm : Type} {entries : List (ArmEntry Arm)}
    (h : StrictlySorted entries) : DistinctKeys entries :=
  h.imp (fun hlt => Int.ne_of_lt hlt)

/-- Executable boolean checker for strictly sorted key lists. -/
def isStrictlySorted {Arm : Type} : List (ArmEntry Arm) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a.key < b.key) && isStrictlySorted (b :: rest)

private theorem pairwise_lt_of_chain {Arm : Type} :
    ∀ (a : ArmEntry Arm) (rest : List (ArmEntry Arm)),
      StrictlySorted (a :: rest) →
      ∀ x : ArmEntry Arm, x.key < a.key → ∀ y ∈ a :: rest, x.key < y.key := by
  intro a rest hSorted x hx y hy
  rcases List.mem_cons.mp hy with rfl | hyRest
  · exact hx
  · have hAll := (List.pairwise_cons.mp hSorted).1
    exact Int.lt_trans hx (hAll y hyRest)

/-- `isStrictlySorted` is exact: it returns `true` iff `StrictlySorted` holds. -/
theorem isStrictlySorted_eq_true_iff {Arm : Type} :
    ∀ (entries : List (ArmEntry Arm)),
      isStrictlySorted entries = true ↔ StrictlySorted entries
  | [] => by simp [isStrictlySorted, StrictlySorted]
  | [a] => by simp [isStrictlySorted, StrictlySorted]
  | a :: b :: rest => by
    simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq]
    rw [isStrictlySorted_eq_true_iff (b :: rest)]
    constructor
    · rintro ⟨hab, hTail⟩
      exact List.pairwise_cons.mpr ⟨pairwise_lt_of_chain b rest hTail a hab, hTail⟩
    · intro hAll
      rcases List.pairwise_cons.mp hAll with ⟨ha, hTail⟩
      exact ⟨ha b (List.mem_cons_self ..), hTail⟩

/-- Sequential linear compare-chain evaluation of a multi-arm match with default arm. -/
def evalLinear {Arm : Type} (entries : List (ArmEntry Arm)) (defaultArm : Arm) (k : Int) : Arm :=
  match entries with
  | [] => defaultArm
  | e :: rest => if k = e.key then e.arm else evalLinear rest defaultArm k

@[simp] theorem evalLinear_nil {Arm : Type} (d : Arm) (k : Int) :
    evalLinear [] d k = d := rfl

@[simp] theorem evalLinear_cons {Arm : Type} (e : ArmEntry Arm) (rest : List (ArmEntry Arm))
    (d : Arm) (k : Int) :
    evalLinear (e :: rest) d k = if k = e.key then e.arm else evalLinear rest d k := rfl

/-- If no entry matches `k`, linear compare-chain evaluation returns `defaultArm`. -/
theorem evalLinear_not_mem {Arm : Type} :
    ∀ (entries : List (ArmEntry Arm)) (d : Arm) (k : Int),
      (∀ e ∈ entries, e.key ≠ k) →
      evalLinear entries d k = d
  | [], _, _, _ => rfl
  | e :: rest, d, k, h => by
    have hNe : k ≠ e.key := fun hEq => h e (List.mem_cons_self ..) hEq.symm
    simp only [evalLinear_cons, hNe, ↓reduceIte]
    exact evalLinear_not_mem rest d k (fun x hx => h x (List.mem_cons_of_mem e hx))

/-- On a list with distinct keys, every entry `(k_i, arm_i)` evaluates to `arm_i`. -/
theorem evalLinear_mem_of_distinct {Arm : Type} :
    ∀ {entries : List (ArmEntry Arm)} {e : ArmEntry Arm} {d : Arm},
      DistinctKeys entries →
      e ∈ entries →
      evalLinear entries d e.key = e.arm
  | [], _, _, _, hMem => nomatch hMem
  | a :: rest, e, d, hDist, hMem => by
    rcases List.pairwise_cons.mp hDist with ⟨ha, hRest⟩
    rcases List.mem_cons.mp hMem with rfl | hInRest
    · simp [evalLinear]
    · have hNe : e.key ≠ a.key := fun hEq => ha e hInRest hEq.symm
      simp only [evalLinear_cons, hNe, ↓reduceIte]
      exact evalLinear_mem_of_distinct hRest hInRest

/-- On a strictly sorted list, every entry `(k_i, arm_i)` evaluates to `arm_i`. -/
theorem evalLinear_mem_of_sorted {Arm : Type} {entries : List (ArmEntry Arm)}
    {e : ArmEntry Arm} {d : Arm}
    (hSorted : StrictlySorted entries) (hMem : e ∈ entries) :
    evalLinear entries d e.key = e.arm :=
  evalLinear_mem_of_distinct hSorted.distinctKeys hMem

/-- Splitting `evalLinear` across `left ++ right` when `k` does not appear in `left`. -/
theorem evalLinear_append_eq_right {Arm : Type} :
    ∀ (left right : List (ArmEntry Arm)) (d : Arm) (k : Int),
      (∀ e ∈ left, e.key ≠ k) →
      evalLinear (left ++ right) d k = evalLinear right d k
  | [], _, _, _, _ => rfl
  | a :: lrest, right, d, k, h => by
    have hNe : k ≠ a.key := fun hEq => h a (List.mem_cons_self ..) hEq.symm
    simp only [List.cons_append, evalLinear_cons, hNe, ↓reduceIte]
    exact evalLinear_append_eq_right lrest right d k
      (fun x hx => h x (List.mem_cons_of_mem a hx))

/-- Splitting `evalLinear` across `left ++ right` when `k` does not appear in `right`. -/
theorem evalLinear_append_eq_left {Arm : Type} :
    ∀ (left right : List (ArmEntry Arm)) (d : Arm) (k : Int),
      (∀ e ∈ right, e.key ≠ k) →
      evalLinear (left ++ right) d k = evalLinear left d k
  | [], right, d, k, h => evalLinear_not_mem right d k h
  | a :: lrest, right, d, k, h => by
    simp only [List.cons_append, evalLinear_cons]
    split
    · rfl
    · exact evalLinear_append_eq_left lrest right d k h

/-- Out-of-range fallback below the minimum key of a strictly sorted match table. -/
theorem evalLinear_below_head {Arm : Type} {e : ArmEntry Arm} {rest : List (ArmEntry Arm)}
    {d : Arm} {k : Int}
    (hSorted : StrictlySorted (e :: rest)) (hLt : k < e.key) :
    evalLinear (e :: rest) d k = d := by
  apply evalLinear_not_mem
  intro x hx hEq
  have hAll := (List.pairwise_cons.mp hSorted).1
  rcases List.mem_cons.mp hx with rfl | hxRest
  · omega
  · have hEx := hAll x hxRest
    omega

/-- Out-of-range fallback above all keys in a match table. -/
theorem evalLinear_above_all {Arm : Type} {entries : List (ArmEntry Arm)} {d : Arm} {k : Int}
    (hGt : ∀ e ∈ entries, e.key < k) :
    evalLinear entries d k = d := by
  apply evalLinear_not_mem
  intro x hx hEq
  have := hGt x hx
  omega

/-- Order-invariance of `evalLinear` on duplicate-free key lists: sorting unsorted distinct
    match arms preserves linear semantics for every scrutinee `k`. -/
theorem evalLinear_perm_eq {Arm : Type} {l₁ l₂ : List (ArmEntry Arm)} {d : Arm}
    (hDist₁ : DistinctKeys l₁) (hDist₂ : DistinctKeys l₂)
    (hSame : ∀ e, e ∈ l₁ ↔ e ∈ l₂) (k : Int) :
    evalLinear l₁ d k = evalLinear l₂ d k := by
  by_cases hEx : ∃ e ∈ l₁, e.key = k
  · rcases hEx with ⟨e, hIn₁, rfl⟩
    have hIn₂ : e ∈ l₂ := (hSame e).mp hIn₁
    rw [evalLinear_mem_of_distinct hDist₁ hIn₁, evalLinear_mem_of_distinct hDist₂ hIn₂]
  · have hNo₁ : ∀ e ∈ l₁, e.key ≠ k := fun e hIn hEq => hEx ⟨e, hIn, hEq⟩
    have hNo₂ : ∀ e ∈ l₂, e.key ≠ k := fun e hIn hEq => hEx ⟨e, (hSame e).mpr hIn, hEq⟩
    rw [evalLinear_not_mem l₁ d k hNo₁, evalLinear_not_mem l₂ d k hNo₂]

/-! ============================================================================
    Helper Lemmas on `List.Pairwise` Splits (`take` / `drop`)
    ============================================================================ -/

private theorem pairwise_append_inv {α : Type} {R : α → α → Prop} :
    ∀ {l₁ l₂ : List α},
      (l₁ ++ l₂).Pairwise R →
      l₁.Pairwise R ∧ l₂.Pairwise R ∧ (∀ a ∈ l₁, ∀ b ∈ l₂, R a b)
  | [], _, h => ⟨List.Pairwise.nil, h, fun _ hMem => nomatch hMem⟩
  | a :: l₁, l₂, h => by
    rcases List.pairwise_cons.mp h with ⟨ha, hRest⟩
    rcases pairwise_append_inv hRest with ⟨hl₁, hl₂, hCross⟩
    refine ⟨List.pairwise_cons.mpr ⟨fun x hx => ha x (List.mem_append_left l₂ hx), hl₁⟩,
            hl₂, ?_⟩
    intro x hx b hb
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha b (List.mem_append_right l₁ hb)
    · exact hCross x hx' b hb

private theorem strictlySorted_split {Arm : Type} {entries : List (ArmEntry Arm)} (mid : Nat)
    (hSorted : StrictlySorted entries) :
    StrictlySorted (entries.take mid) ∧
    StrictlySorted (entries.drop mid) ∧
    (∀ a ∈ entries.take mid, ∀ b ∈ entries.drop mid, a.key < b.key) := by
  have hApp : entries.take mid ++ entries.drop mid = entries := List.take_append_drop mid entries
  rw [← hApp] at hSorted
  exact pairwise_append_inv hSorted

/-! ============================================================================
    Part 2: Balanced Binary-Search Decision Tree Lowering (`O(log K)`)
    ============================================================================ -/

/-- Two-way balanced binary-search decision tree (`CC_L` internal splits, `CC_E` leaves),
    directly modeling `zed/backend/x64_full/x64_switch_opt.zed` and `switch_lut.zed`. -/
inductive BSearchTree (Arm : Type) where
  | leafDefault : BSearchTree Arm
  | leafEq (key : Int) (arm : Arm) : BSearchTree Arm
  | branchLt (pivot : Int) (ltTree geTree : BSearchTree Arm) : BSearchTree Arm
  deriving DecidableEq, Repr

/-- Semantics of a two-way `CC_L`/`CC_E` binary-search decision tree. -/
def evalBSearchTree {Arm : Type} (t : BSearchTree Arm) (d : Arm) (k : Int) : Arm :=
  match t with
  | .leafDefault => d
  | .leafEq key arm => if k = key then arm else d
  | .branchLt pivot ltTree geTree =>
    if k < pivot then evalBSearchTree ltTree d k else evalBSearchTree geTree d k

/-- Structurally recursive balanced midpoint lowering (`fuel ≥ entries.length` guarantees
    exact completion and kernel reduction under `decide`). -/
def buildBSearchTreeAux {Arm : Type} : Nat → List (ArmEntry Arm) → BSearchTree Arm
  | 0, _ => .leafDefault
  | _, [] => .leafDefault
  | _, [e] => .leafEq e.key e.arm
  | fuel + 1, entries@(_ :: _ :: _) =>
    let mid := entries.length / 2
    let left := entries.take mid
    let right := entries.drop mid
    match right with
    | [] => .leafDefault
    | r0 :: _ =>
      .branchLt r0.key (buildBSearchTreeAux fuel left) (buildBSearchTreeAux fuel right)

/-- Balanced midpoint lowering from a sorted entry list to a `CC_L`/`CC_E` decision tree. -/
def buildBSearchTree {Arm : Type} (entries : List (ArmEntry Arm)) : BSearchTree Arm :=
  buildBSearchTreeAux entries.length entries

/-- Internal branch depth of a two-way binary-search decision tree. -/
def treeDepth {Arm : Type} : BSearchTree Arm → Nat
  | .leafDefault => 0
  | .leafEq _ _ => 0
  | .branchLt _ l r => 1 + max (treeDepth l) (treeDepth r)

private theorem evalBSearchTree_aux_eq_evalLinear {Arm : Type} :
    ∀ (fuel : Nat) (entries : List (ArmEntry Arm)) (d : Arm) (k : Int),
      entries.length ≤ fuel →
      StrictlySorted entries →
      evalBSearchTree (buildBSearchTreeAux fuel entries) d k = evalLinear entries d k
  | 0, [], _, _, _, _ => rfl
  | 0, _ :: _, _, _, hLen, _ => by simp at hLen
  | _ + 1, [], _, _, _, _ => rfl
  | _ + 1, [e], d, k, _, _ => by simp [buildBSearchTreeAux, evalBSearchTree, evalLinear]
  | fuel + 1, a :: b :: rest, d, k, hLen, hSorted => by
    let entries := a :: b :: rest
    let mid := entries.length / 2
    let left := entries.take mid
    let right := entries.drop mid
    have hRightPos : 0 < right.length := by
      simp only [right, List.length_drop, mid, entries, List.length_cons]
      omega
    have hLeftFuel : left.length ≤ fuel := by
      simp only [left, List.length_take, mid, entries, List.length_cons]
      simp only [List.length_cons] at hLen
      omega
    have hRightFuel : right.length ≤ fuel := by
      simp only [right, List.length_drop, mid, entries, List.length_cons]
      simp only [List.length_cons] at hLen
      omega
    rcases strictlySorted_split mid hSorted with ⟨hSortL, hSortR, hCross⟩
    have hTakeDrop : left ++ right = entries := List.take_append_drop mid entries
    cases hR : right with
    | nil =>
      simp [hR] at hRightPos
    | cons r0 rrest =>
      have hSortR' : StrictlySorted (r0 :: rrest) := hR ▸ hSortR
      have hRightFuel' : (r0 :: rrest).length ≤ fuel := hR ▸ hRightFuel
      have hTakeDrop' : left ++ (r0 :: rrest) = entries := by rw [← hR]; exact hTakeDrop
      have hUnfold :
          buildBSearchTreeAux (fuel + 1) entries =
            .branchLt r0.key (buildBSearchTreeAux fuel left)
              (buildBSearchTreeAux fuel (r0 :: rrest)) := by
        simp only [buildBSearchTreeAux, entries, mid, left, right, hR]
      change evalBSearchTree (buildBSearchTreeAux (fuel + 1) entries) d k = evalLinear entries d k
      rw [hUnfold, evalBSearchTree, ← hTakeDrop']
      split
      · rename_i hLt
        rw [evalBSearchTree_aux_eq_evalLinear fuel left d k hLeftFuel hSortL]
        have hNotRight : ∀ e ∈ r0 :: rrest, e.key ≠ k := by
          intro e he hKeyEq
          rcases List.mem_cons.mp he with rfl | heRest
          · omega
          · have hR0Lt := (List.pairwise_cons.mp hSortR').1 e heRest
            omega
        exact (evalLinear_append_eq_left left (r0 :: rrest) d k hNotRight).symm
      · rename_i hNotLt
        rw [evalBSearchTree_aux_eq_evalLinear fuel (r0 :: rrest) d k hRightFuel' hSortR']
        have hNotLeft : ∀ e ∈ left, e.key ≠ k := by
          intro e he hKeyEq
          have hr0InRight : r0 ∈ right := by rw [hR]; exact List.mem_cons_self ..
          have hELtPivot : e.key < r0.key := hCross e he r0 hr0InRight
          omega
        exact (evalLinear_append_eq_right left (r0 :: rrest) d k hNotLeft).symm

/-- Exact equivalence between balanced `CC_L`/`CC_E` binary-search tree dispatch and
    sequential linear compare-chain evaluation for all keys `k : Int`. -/
theorem evalBSearchTree_build_eq_evalLinear {Arm : Type}
    (entries : List (ArmEntry Arm)) (d : Arm) (k : Int)
    (hSorted : StrictlySorted entries) :
    evalBSearchTree (buildBSearchTree entries) d k = evalLinear entries d k :=
  evalBSearchTree_aux_eq_evalLinear entries.length entries d k (Nat.le_refl _) hSorted

private theorem treeDepth_aux_le {Arm : Type} :
    ∀ (d fuel : Nat) (entries : List (ArmEntry Arm)),
      entries.length ≤ fuel →
      entries.length ≤ 2 ^ d →
      treeDepth (buildBSearchTreeAux fuel entries) ≤ d
  | 0, 0, _, _, _ => by simp [buildBSearchTreeAux, treeDepth]
  | 0, _ + 1, [], _, _ => by simp [buildBSearchTreeAux, treeDepth]
  | 0, _ + 1, [_], _, _ => by simp [buildBSearchTreeAux, treeDepth]
  | 0, _ + 1, _ :: _ :: _, _, hPow => by simp at hPow
  | m + 1, 0, _, _, _ => by simp [buildBSearchTreeAux, treeDepth]
  | m + 1, _ + 1, [], _, _ => by simp [buildBSearchTreeAux, treeDepth]
  | m + 1, _ + 1, [_], _, _ => by simp [buildBSearchTreeAux, treeDepth]
  | m + 1, fuel + 1, a :: b :: rest, hFuel, hPow => by
    let entries := a :: b :: rest
    let mid := entries.length / 2
    let left := entries.take mid
    let right := entries.drop mid
    have hPow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
    have hLeftFuel : left.length ≤ fuel := by
      simp only [left, List.length_take, mid, entries, List.length_cons]
      simp only [List.length_cons] at hFuel
      omega
    have hRightFuel : right.length ≤ fuel := by
      simp only [right, List.length_drop, mid, entries, List.length_cons]
      simp only [List.length_cons] at hFuel
      omega
    have hLeftPow : left.length ≤ 2 ^ m := by
      simp only [left, List.length_take, mid, entries]
      omega
    have hRightPow : right.length ≤ 2 ^ m := by
      simp only [right, List.length_drop, mid, entries]
      omega
    cases hR : right with
    | nil =>
      change treeDepth (buildBSearchTreeAux (fuel + 1) entries) ≤ m + 1
      simp only [buildBSearchTreeAux, entries, mid, right, hR, treeDepth]
      omega
    | cons r0 rrest =>
      have hUnfold :
          buildBSearchTreeAux (fuel + 1) entries =
            .branchLt r0.key (buildBSearchTreeAux fuel left)
              (buildBSearchTreeAux fuel (r0 :: rrest)) := by
        simp only [buildBSearchTreeAux, entries, mid, left, right, hR]
      change treeDepth (buildBSearchTreeAux (fuel + 1) entries) ≤ m + 1
      rw [hUnfold, treeDepth]
      have hDL := treeDepth_aux_le m fuel left hLeftFuel hLeftPow
      have hDR := treeDepth_aux_le m fuel (r0 :: rrest) (hR ▸ hRightFuel) (hR ▸ hRightPow)
      omega

/-- Balanced logarithmic depth bound: `entries.length ≤ 2 ^ d → treeDepth ≤ d`. -/
theorem treeDepth_build_le {Arm : Type} (d : Nat) (entries : List (ArmEntry Arm))
    (hLen : entries.length ≤ 2 ^ d) :
    treeDepth (buildBSearchTree entries) ≤ d :=
  treeDepth_aux_le d entries.length entries (Nat.le_refl _) hLen

/-- Exact hit corollary for the balanced binary-search tree. -/
theorem evalBSearchTree_hit {Arm : Type} {entries : List (ArmEntry Arm)}
    {e : ArmEntry Arm} {d : Arm}
    (hSorted : StrictlySorted entries) (hMem : e ∈ entries) :
    evalBSearchTree (buildBSearchTree entries) d e.key = e.arm := by
  rw [evalBSearchTree_build_eq_evalLinear entries d e.key hSorted]
  exact evalLinear_mem_of_sorted hSorted hMem

/-- Explicit gap-key fallback corollary for the balanced binary-search tree. -/
theorem evalBSearchTree_gap_fallback {Arm : Type} {entries : List (ArmEntry Arm)}
    {d : Arm} {k : Int}
    (hSorted : StrictlySorted entries) (hNotMem : ∀ e ∈ entries, e.key ≠ k) :
    evalBSearchTree (buildBSearchTree entries) d k = d := by
  rw [evalBSearchTree_build_eq_evalLinear entries d k hSorted]
  exact evalLinear_not_mem entries d k hNotMem

/-- Explicit out-of-range fallback corollary for the balanced binary-search tree. -/
theorem evalBSearchTree_out_of_range {Arm : Type} {entries : List (ArmEntry Arm)}
    {d : Arm} {k : Int}
    (hSorted : StrictlySorted entries)
    (hOob : (∀ e ∈ entries, k < e.key) ∨ (∀ e ∈ entries, e.key < k)) :
    evalBSearchTree (buildBSearchTree entries) d k = d := by
  apply evalBSearchTree_gap_fallback hSorted
  intro e he hEq
  rcases hOob with hLow | hHigh
  · have := hLow e he; omega
  · have := hHigh e he; omega

/-! ### Three-Way `< / == / >` Balanced Binary-Search Decision Tree -/

/-- Classic three-way (`<`, `==`, `>`) balanced binary-search decision tree. -/
inductive BSearchTree3 (Arm : Type) where
  | leafDefault : BSearchTree3 Arm
  | node (key : Int) (arm : Arm) (ltTree gtTree : BSearchTree3 Arm) : BSearchTree3 Arm
  deriving DecidableEq, Repr

/-- Semantics of a three-way binary-search decision tree. -/
def evalBSearchTree3 {Arm : Type} (t : BSearchTree3 Arm) (d : Arm) (k : Int) : Arm :=
  match t with
  | .leafDefault => d
  | .node key arm ltTree gtTree =>
    if k < key then evalBSearchTree3 ltTree d k
    else if k = key then arm
    else evalBSearchTree3 gtTree d k

/-- Structurally recursive balanced midpoint lowering to a three-way binary-search tree. -/
def buildBSearchTree3Aux {Arm : Type} : Nat → List (ArmEntry Arm) → BSearchTree3 Arm
  | 0, _ => .leafDefault
  | _, [] => .leafDefault
  | fuel + 1, entries@(_ :: _) =>
    let mid := entries.length / 2
    let left := entries.take mid
    match entries.drop mid with
    | [] => .leafDefault
    | pivot :: right =>
      .node pivot.key pivot.arm
        (buildBSearchTree3Aux fuel left)
        (buildBSearchTree3Aux fuel right)

/-- Balanced midpoint lowering to a three-way binary-search decision tree. -/
def buildBSearchTree3 {Arm : Type} (entries : List (ArmEntry Arm)) : BSearchTree3 Arm :=
  buildBSearchTree3Aux entries.length entries

/-- Height of a three-way binary-search decision tree. -/
def treeDepth3 {Arm : Type} : BSearchTree3 Arm → Nat
  | .leafDefault => 0
  | .node _ _ l r => 1 + max (treeDepth3 l) (treeDepth3 r)

private theorem evalBSearchTree3_aux_eq_evalLinear {Arm : Type} :
    ∀ (fuel : Nat) (entries : List (ArmEntry Arm)) (d : Arm) (k : Int),
      entries.length ≤ fuel →
      StrictlySorted entries →
      evalBSearchTree3 (buildBSearchTree3Aux fuel entries) d k = evalLinear entries d k
  | 0, [], _, _, _, _ => rfl
  | 0, _ :: _, _, _, hLen, _ => by simp at hLen
  | _ + 1, [], _, _, _, _ => rfl
  | fuel + 1, a :: rest, d, k, hLen, hSorted => by
    let entries := a :: rest
    let mid := entries.length / 2
    let left := entries.take mid
    have hDropPos : 0 < (entries.drop mid).length := by
      simp only [List.length_drop, mid, entries, List.length_cons]
      omega
    have hLeftFuel : left.length ≤ fuel := by
      simp only [left, List.length_take, mid, entries, List.length_cons]
      simp only [List.length_cons] at hLen
      omega
    cases hD : entries.drop mid with
    | nil =>
      simp [hD] at hDropPos
    | cons pivot right =>
      have hRightFuel : right.length ≤ fuel := by
        have hDropLen : (entries.drop mid).length = entries.length - mid := List.length_drop
        rw [hD, List.length_cons] at hDropLen
        simp only [mid, entries, List.length_cons] at hDropLen
        simp only [List.length_cons] at hLen
        omega
      have hDecomp : left ++ (pivot :: right) = entries := by
        rw [← hD]
        exact List.take_append_drop mid entries
      have hSortedApp : StrictlySorted (left ++ (pivot :: right)) := by
        rw [hDecomp]
        exact hSorted
      rcases pairwise_append_inv hSortedApp with ⟨hSortL, hSortPR, hCross⟩
      rcases List.pairwise_cons.mp hSortPR with ⟨hPivotLtR, hSortR⟩
      have hUnfold :
          buildBSearchTree3Aux (fuel + 1) entries =
            .node pivot.key pivot.arm
              (buildBSearchTree3Aux fuel left)
              (buildBSearchTree3Aux fuel right) := by
        simp only [buildBSearchTree3Aux, entries, mid, left, hD]
      change evalBSearchTree3 (buildBSearchTree3Aux (fuel + 1) entries) d k = evalLinear entries d k
      rw [hUnfold, evalBSearchTree3, ← hDecomp]
      split
      · rename_i hLt
        rw [evalBSearchTree3_aux_eq_evalLinear fuel left d k hLeftFuel hSortL]
        have hNotPR : ∀ e ∈ pivot :: right, e.key ≠ k := by
          intro e he hKeyEq
          rcases List.mem_cons.mp he with rfl | heR
          · omega
          · have := hPivotLtR e heR; omega
        exact (evalLinear_append_eq_left left (pivot :: right) d k hNotPR).symm
      · rename_i hNotLt
        split
        · rename_i hKeyEq
          have hNotL : ∀ e ∈ left, e.key ≠ k := by
            intro e he hEKey
            have := hCross e he pivot (List.mem_cons_self ..)
            omega
          rw [evalLinear_append_eq_right left (pivot :: right) d k hNotL]
          simp [evalLinear, hKeyEq]
        · rename_i hNe
          rw [evalBSearchTree3_aux_eq_evalLinear fuel right d k hRightFuel hSortR]
          have hNotL : ∀ e ∈ left, e.key ≠ k := by
            intro e he hEKey
            have := hCross e he pivot (List.mem_cons_self ..)
            omega
          rw [evalLinear_append_eq_right left (pivot :: right) d k hNotL]
          simp [evalLinear, hNe]

/-- Exact equivalence between three-way balanced binary-search tree dispatch and
    sequential linear compare-chain evaluation for all keys `k : Int`. -/
theorem evalBSearchTree3_build_eq_evalLinear {Arm : Type}
    (entries : List (ArmEntry Arm)) (d : Arm) (k : Int)
    (hSorted : StrictlySorted entries) :
    evalBSearchTree3 (buildBSearchTree3 entries) d k = evalLinear entries d k :=
  evalBSearchTree3_aux_eq_evalLinear entries.length entries d k (Nat.le_refl _) hSorted

private theorem treeDepth3_aux_le {Arm : Type} :
    ∀ (d fuel : Nat) (entries : List (ArmEntry Arm)),
      entries.length ≤ fuel →
      entries.length < 2 ^ d →
      treeDepth3 (buildBSearchTree3Aux fuel entries) ≤ d
  | 0, 0, _, _, _ => by simp [buildBSearchTree3Aux, treeDepth3]
  | 0, _ + 1, [], _, _ => by simp [buildBSearchTree3Aux, treeDepth3]
  | 0, _ + 1, _ :: _, _, hPow => by simp at hPow
  | m + 1, 0, _, _, _ => by simp [buildBSearchTree3Aux, treeDepth3]
  | m + 1, _ + 1, [], _, _ => by simp [buildBSearchTree3Aux, treeDepth3]
  | m + 1, fuel + 1, a :: rest, hFuel, hPow => by
    let entries := a :: rest
    let mid := entries.length / 2
    let left := entries.take mid
    have hPow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
    have hLeftFuel : left.length ≤ fuel := by
      simp only [left, List.length_take, mid, entries, List.length_cons]
      simp only [List.length_cons] at hFuel
      omega
    have hLeftPow : left.length < 2 ^ m := by
      simp only [left, List.length_take, mid, entries]
      omega
    cases hD : entries.drop mid with
    | nil =>
      change treeDepth3 (buildBSearchTree3Aux (fuel + 1) entries) ≤ m + 1
      simp only [buildBSearchTree3Aux, entries, mid, hD, treeDepth3]
      omega
    | cons pivot right =>
      have hDropLen : (entries.drop mid).length = entries.length - mid := List.length_drop
      rw [hD, List.length_cons] at hDropLen
      have hRightFuel : right.length ≤ fuel := by
        simp only [mid, entries, List.length_cons] at hDropLen
        simp only [List.length_cons] at hFuel
        omega
      have hRightPow : right.length < 2 ^ m := by
        simp only [mid, entries] at hDropLen
        omega
      have hUnfold :
          buildBSearchTree3Aux (fuel + 1) entries =
            .node pivot.key pivot.arm
              (buildBSearchTree3Aux fuel left)
              (buildBSearchTree3Aux fuel right) := by
        simp only [buildBSearchTree3Aux, entries, mid, left, hD]
      change treeDepth3 (buildBSearchTree3Aux (fuel + 1) entries) ≤ m + 1
      rw [hUnfold, treeDepth3]
      have hDL := treeDepth3_aux_le m fuel left hLeftFuel hLeftPow
      have hDR := treeDepth3_aux_le m fuel right hRightFuel hRightPow
      omega

/-- Logarithmic height bound for the three-way balanced binary-search tree:
    `entries.length < 2 ^ d → treeDepth3 (buildBSearchTree3 entries) ≤ d`. -/
theorem treeDepth3_build_le {Arm : Type} (d : Nat) (entries : List (ArmEntry Arm))
    (hLen : entries.length < 2 ^ d) :
    treeDepth3 (buildBSearchTree3 entries) ≤ d :=
  treeDepth3_aux_le d entries.length entries (Nat.le_refl _) hLen

/-! ============================================================================
    Part 3: Dense Offset-Indexed Jump-Table Dispatch (`k - k_min < span`)
    ============================================================================ -/

/-- All match arm keys lie inside the half-open dense jump-table window `[kMin, kMin + span)`. -/
def InRange {Arm : Type} (entries : List (ArmEntry Arm)) (kMin : Int) (span : Nat) : Prop :=
  ∀ e ∈ entries, kMin ≤ e.key ∧ e.key < kMin + (span : Int)

/-- Proof-carrying dense offset-indexed jump table (`slots.length = span`). -/
structure JumpTable (Arm : Type) where
  kMin : Int
  span : Nat
  slots : List Arm
  defaultArm : Arm
  slots_len : slots.length = span

/-- Offset-indexed jump-table dispatch:
    if `0 ≤ k - kMin < span`, jump to `slots[(k - kMin).toNat]`; otherwise fall back to `defaultArm`. -/
def evalJumpTable {Arm : Type} (jt : JumpTable Arm) (k : Int) : Arm :=
  if h : 0 ≤ k - jt.kMin ∧ k - jt.kMin < (jt.span : Int) then
    jt.slots[(k - jt.kMin).toNat]'(by
      have hLen := jt.slots_len
      omega)
  else
    jt.defaultArm

/-- Imperative `O(K)` scatter-write loop populating jump-table slots from `(k_i, arm_i)` entries. -/
def scatterSlots {Arm : Type} (entries : List (ArmEntry Arm)) (kMin : Int)
    (slots : List Arm) : List Arm :=
  match entries with
  | [] => slots
  | e :: rest =>
    let slots' :=
      if kMin ≤ e.key then
        slots.set (e.key - kMin).toNat e.arm
      else
        slots
    scatterSlots rest kMin slots'

@[simp] theorem scatterSlots_length {Arm : Type} :
    ∀ (entries : List (ArmEntry Arm)) (kMin : Int) (slots : List Arm),
      (scatterSlots entries kMin slots).length = slots.length
  | [], _, _ => rfl
  | e :: rest, kMin, slots => by
    simp only [scatterSlots]
    rw [scatterSlots_length]
    split <;> simp

/-- Construct a dense offset-indexed jump table by initializing `span` slots to `defaultArm`
    and scatter-writing each `(k_i, arm_i)` at offset `k_i - kMin`. -/
def buildJumpTable {Arm : Type} (entries : List (ArmEntry Arm))
    (kMin : Int) (span : Nat) (defaultArm : Arm) : JumpTable Arm where
  kMin := kMin
  span := span
  slots := scatterSlots entries kMin (List.replicate span defaultArm)
  defaultArm := defaultArm
  slots_len := by
    rw [scatterSlots_length, List.length_replicate]

/-- Slot-lookup invariant for `scatterSlots` over distinct in-range entries:
    at any slot index `i < slots.length`, if an entry has key `kMin + i` it wins,
    otherwise the prior slot value `slots[i]` is preserved. -/
theorem scatterSlots_getElem {Arm : Type} :
    ∀ (entries : List (ArmEntry Arm)) (kMin : Int) (slots : List Arm) (i : Nat)
      (hi : i < slots.length),
      DistinctKeys entries →
      InRange entries kMin slots.length →
      (scatterSlots entries kMin slots)[i]'(by rw [scatterSlots_length]; exact hi) =
        evalLinear entries (slots[i]'hi) (kMin + (i : Int))
  | [], _, _, _, _, _, _ => rfl
  | e :: rest, kMin, slots, i, hi, hDist, hRange => by
    rcases List.pairwise_cons.mp hDist with ⟨heDist, hRestDist⟩
    have heRange : kMin ≤ e.key ∧ e.key < kMin + (slots.length : Int) :=
      hRange e (List.mem_cons_self ..)
    have hRestRange : InRange rest kMin slots.length :=
      fun x hx => hRange x (List.mem_cons_of_mem e hx)
    have hGe : kMin ≤ e.key := heRange.1
    let idx := (e.key - kMin).toNat
    have hIdxLt : idx < slots.length := by omega
    let slots' := slots.set idx e.arm
    have hSlots'Len : slots'.length = slots.length := by simp [slots']
    have hi' : i < slots'.length := by omega
    have hRestRange' : InRange rest kMin slots'.length := by
      rw [hSlots'Len]; exact hRestRange
    have hStep :
        scatterSlots (e :: rest) kMin slots = scatterSlots rest kMin slots' := by
      simp [scatterSlots, hGe, slots', idx]
    simp only [hStep]
    rw [scatterSlots_getElem rest kMin slots' i hi' hRestDist hRestRange']
    simp only [evalLinear_cons]
    by_cases hEq : kMin + (i : Int) = e.key
    · have hIdxEq : idx = i := by omega
      have hNoRest : ∀ x ∈ rest, x.key ≠ e.key := by
        intro x hx hXEq
        exact heDist x hx hXEq.symm
      simp only [hEq, ↓reduceIte]
      rw [evalLinear_not_mem rest _ _ hNoRest]
      simp [slots', hIdxEq]
    · have hIdxNe : idx ≠ i := by omega
      simp only [hEq, ↓reduceIte]
      have hSlotEq : slots'[i]'hi' = slots[i]'hi := by
        simp [slots', List.getElem_set_ne hIdxNe]
      rw [hSlotEq]

/-- Explicit out-of-range fallback below `kMin`. -/
theorem evalJumpTable_below_min {Arm : Type} (jt : JumpTable Arm) (k : Int)
    (hLow : k < jt.kMin) :
    evalJumpTable jt k = jt.defaultArm := by
  unfold evalJumpTable
  split
  · omega
  · rfl

/-- Explicit out-of-range fallback at or above `kMin + span`. -/
theorem evalJumpTable_above_span {Arm : Type} (jt : JumpTable Arm) (k : Int)
    (hHigh : jt.kMin + (jt.span : Int) ≤ k) :
    evalJumpTable jt k = jt.defaultArm := by
  unfold evalJumpTable
  split
  · omega
  · rfl

/-- Combined out-of-range fallback theorem (`k < kMin ∨ kMin + span ≤ k`). -/
theorem evalJumpTable_out_of_range {Arm : Type} (jt : JumpTable Arm) (k : Int)
    (hOob : k < jt.kMin ∨ jt.kMin + (jt.span : Int) ≤ k) :
    evalJumpTable jt k = jt.defaultArm := by
  rcases hOob with hLow | hHigh
  · exact evalJumpTable_below_min jt k hLow
  · exact evalJumpTable_above_span jt k hHigh

/-- Exact equivalence between dense offset-indexed jump-table dispatch and sequential
    linear compare-chain evaluation for all keys `k : Int`. -/
theorem evalJumpTable_eq_evalLinear_of_distinct {Arm : Type}
    (entries : List (ArmEntry Arm)) (kMin : Int) (span : Nat) (d : Arm) (k : Int)
    (hDist : DistinctKeys entries) (hRange : InRange entries kMin span) :
    evalJumpTable (buildJumpTable entries kMin span d) k = evalLinear entries d k := by
  unfold evalJumpTable buildJumpTable
  dsimp only
  split
  · rename_i hIn
    let i := (k - kMin).toNat
    have hi : i < (List.replicate span d).length := by
      rw [List.length_replicate]; omega
    have hRangeRep : InRange entries kMin (List.replicate span d).length := by
      rw [List.length_replicate]; exact hRange
    have hGet := scatterSlots_getElem entries kMin (List.replicate span d) i hi hDist hRangeRep
    have hKeyEq : kMin + (i : Int) = k := by omega
    have hRepElem : (List.replicate span d)[i]'hi = d := List.getElem_replicate hi
    rw [hKeyEq, hRepElem] at hGet
    exact hGet
  · rename_i hOut
    symm
    apply evalLinear_not_mem
    intro e he hKeyEq
    have := hRange e he
    omega

/-- Exact equivalence between dense jump-table dispatch and linear compare-chain evaluation
    on strictly sorted keys. -/
theorem evalJumpTable_eq_evalLinear {Arm : Type}
    (entries : List (ArmEntry Arm)) (kMin : Int) (span : Nat) (d : Arm) (k : Int)
    (hSorted : StrictlySorted entries) (hRange : InRange entries kMin span) :
    evalJumpTable (buildJumpTable entries kMin span d) k = evalLinear entries d k :=
  evalJumpTable_eq_evalLinear_of_distinct entries kMin span d k hSorted.distinctKeys hRange

/-- Explicit in-range gap-slot fallback theorem: when `kMin ≤ k < kMin + span` and `k` is
    not present in `entries`, the jump-table slot contains `defaultArm` and evaluates to `defaultArm`. -/
theorem evalJumpTable_gap_slot {Arm : Type}
    (entries : List (ArmEntry Arm)) (kMin : Int) (span : Nat) (d : Arm) (k : Int)
    (hDist : DistinctKeys entries) (hRange : InRange entries kMin span)
    (_hLo : kMin ≤ k) (_hHi : k < kMin + (span : Int))
    (hGap : ∀ e ∈ entries, e.key ≠ k) :
    evalJumpTable (buildJumpTable entries kMin span d) k = d := by
  rw [evalJumpTable_eq_evalLinear_of_distinct entries kMin span d k hDist hRange]
  exact evalLinear_not_mem entries d k hGap

/-- Explicit hit theorem for dense jump-table dispatch: every in-range entry `(k_i, arm_i)`
    dispatches directly to `arm_i`. -/
theorem evalJumpTable_hit {Arm : Type}
    (entries : List (ArmEntry Arm)) (kMin : Int) (span : Nat) (d : Arm) (e : ArmEntry Arm)
    (hDist : DistinctKeys entries) (hRange : InRange entries kMin span) (hMem : e ∈ entries) :
    evalJumpTable (buildJumpTable entries kMin span d) e.key = e.arm := by
  rw [evalJumpTable_eq_evalLinear_of_distinct entries kMin span d e.key hDist hRange]
  exact evalLinear_mem_of_distinct hDist hMem

/-! ### Tight-Span Jump-Table Construction (`kMin = k_0`, `span = k_{n-1} - k_0 + 1`) -/

/-- Minimum key of a non-empty sorted match table. -/
def tightKMin {Arm : Type} (e : ArmEntry Arm) : Int := e.key

/-- Maximum key of a non-empty sorted match table. -/
def tightKMax {Arm : Type} (e : ArmEntry Arm) (rest : List (ArmEntry Arm)) : Int :=
  ((e :: rest).getLast (List.cons_ne_nil e rest)).key

/-- Tight span `k_max - k_min + 1` of a non-empty sorted match table. -/
def tightSpan {Arm : Type} (e : ArmEntry Arm) (rest : List (ArmEntry Arm)) : Nat :=
  (tightKMax e rest - tightKMin e).toNat + 1

private theorem le_getLast_of_strictlySorted {Arm : Type} :
    ∀ (e : ArmEntry Arm) (rest : List (ArmEntry Arm)),
      StrictlySorted (e :: rest) →
      ∀ x ∈ e :: rest, x.key ≤ tightKMax e rest := by
  intro e rest
  induction rest generalizing e with
  | nil =>
    intro _ x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Int.le_refl _
    · exact nomatch hx'
  | cons b brest ih =>
    intro hSorted x hx
    rcases List.pairwise_cons.mp hSorted with ⟨he, hTail⟩
    have hLastEq : tightKMax e (b :: brest) = tightKMax b brest := rfl
    rw [hLastEq]
    rcases List.mem_cons.mp hx with rfl | hxTail
    · have hEB : x.key < b.key := he b (List.mem_cons_self ..)
      have hBLe : b.key ≤ tightKMax b brest := ih b hTail b (List.mem_cons_self ..)
      omega
    · exact ih b hTail x hxTail

/-- Every entry of a non-empty strictly sorted list lies within `[tightKMin, tightKMin + tightSpan)`. -/
theorem inRange_tight {Arm : Type} (e : ArmEntry Arm) (rest : List (ArmEntry Arm))
    (hSorted : StrictlySorted (e :: rest)) :
    InRange (e :: rest) (tightKMin e) (tightSpan e rest) := by
  intro x hx
  have hMin : tightKMin e ≤ x.key := by
    rcases List.mem_cons.mp hx with hEq | hxRest
    · subst hEq; exact Int.le_refl _
    · have hLt := (List.pairwise_cons.mp hSorted).1 x hxRest
      exact Int.le_of_lt hLt
  have hMax : x.key ≤ tightKMax e rest := le_getLast_of_strictlySorted e rest hSorted x hx
  have hMinLeMax : tightKMin e ≤ tightKMax e rest := Int.le_trans hMin hMax
  unfold tightSpan
  omega

/-- Tight-span jump-table builder for non-empty sorted match tables. -/
def buildTightJumpTable {Arm : Type} (e : ArmEntry Arm) (rest : List (ArmEntry Arm))
    (defaultArm : Arm) : JumpTable Arm :=
  buildJumpTable (e :: rest) (tightKMin e) (tightSpan e rest) defaultArm

/-- Soundness of the tight-span jump-table builder for every scrutinee `k : Int`. -/
theorem evalJumpTable_tight_eq_evalLinear {Arm : Type}
    (e : ArmEntry Arm) (rest : List (ArmEntry Arm)) (d : Arm) (k : Int)
    (hSorted : StrictlySorted (e :: rest)) :
    evalJumpTable (buildTightJumpTable e rest d) k = evalLinear (e :: rest) d k :=
  evalJumpTable_eq_evalLinear (e :: rest) (tightKMin e) (tightSpan e rest) d k
    hSorted (inRange_tight e rest hSorted)

/-! ============================================================================
    Part 4: 64-Bit Unsigned Single-Branch Range Check (`(k - k_min) <ᵤ span`)
    ============================================================================ -/

/-- Single-branch unsigned 64-bit range check emitted by x86-64 (`sub; cmp; jae`),
    ARM64 (`SUB; CMP; B.HS`), and Wasm (`i64.sub; i64.ge_u`). -/
def u64InSpan (k kMin : BitVec 64) (span : Nat) : Bool :=
  decide ((k - kMin).toNat < span)

private theorem bv64_toInt_eq_toNat_sub (x : BitVec 64) :
    (x.toNat < 2 ^ 63 ∧ x.toInt = (x.toNat : Int)) ∨
    (2 ^ 63 ≤ x.toNat ∧ x.toInt = (x.toNat : Int) - (2 ^ 64 : Int)) := by
  have h := x.toInt_eq_toNat_cond
  split at h
  · rename_i hlt
    left
    refine ⟨?_, h⟩
    omega
  · rename_i hge
    right
    refine ⟨?_, h⟩
    omega

/-- Exact modular-arithmetic equivalence between the single-branch unsigned 64-bit check
    `(k - kMin) <ᵤ span` and the two-sided signed range check `kMin ≤ k < kMin + span`,
    under the tight non-overflow guard `kMin.toInt + span ≤ 2^63`. -/
theorem u64InSpan_iff_signed_range (k kMin : BitVec 64) (span : Nat)
    (hNoOverflow : kMin.toInt + (span : Int) ≤ (2 ^ 63 : Int)) :
    u64InSpan k kMin span = true ↔
      kMin.toInt ≤ k.toInt ∧ k.toInt < kMin.toInt + (span : Int) := by
  unfold u64InSpan
  rw [decide_eq_true_eq]
  have hSub : (k - kMin).toNat = (2 ^ 64 - kMin.toNat + k.toNat) % 2 ^ 64 :=
    BitVec.toNat_sub k kMin
  have hkLt : k.toNat < 2 ^ 64 := k.isLt
  have hMinLt : kMin.toNat < 2 ^ 64 := kMin.isLt
  rcases bv64_toInt_eq_toNat_sub k with ⟨hkPos, hkEq⟩ | ⟨hkNeg, hkEq⟩ <;>
  rcases bv64_toInt_eq_toNat_sub kMin with ⟨hmPos, hmEq⟩ | ⟨hmNeg, hmEq⟩ <;>
  · rw [hSub, hkEq, hmEq]
    rw [hmEq] at hNoOverflow
    omega

/-- When `u64InSpan k kMin span = true` (under `kMin.toInt + span ≤ 2^63`), the unsigned
    64-bit difference `(k - kMin).toNat` equals the exact mathematical offset `(k.toInt - kMin.toInt).toNat`. -/
theorem u64_offset_eq_signed_diff (k kMin : BitVec 64) (span : Nat)
    (hNoOverflow : kMin.toInt + (span : Int) ≤ (2 ^ 63 : Int))
    (hIn : u64InSpan k kMin span = true) :
    (k - kMin).toNat = (k.toInt - kMin.toInt).toNat := by
  have hRange := (u64InSpan_iff_signed_range k kMin span hNoOverflow).mp hIn
  have hSub : (k - kMin).toNat = (2 ^ 64 - kMin.toNat + k.toNat) % 2 ^ 64 :=
    BitVec.toNat_sub k kMin
  have hkLt : k.toNat < 2 ^ 64 := k.isLt
  have hMinLt : kMin.toNat < 2 ^ 64 := kMin.isLt
  rcases bv64_toInt_eq_toNat_sub k with ⟨hkPos, hkEq⟩ | ⟨hkNeg, hkEq⟩ <;>
  rcases bv64_toInt_eq_toNat_sub kMin with ⟨hmPos, hmEq⟩ | ⟨hmNeg, hmEq⟩ <;>
  · rw [hSub, hkEq, hmEq]
    rw [hkEq, hmEq] at hRange
    rw [hmEq] at hNoOverflow
    omega

/-- Machine-level 64-bit jump-table dispatch using a single unsigned subtraction and bounds check. -/
def evalJumpTableU64 {Arm : Type} (jt : JumpTable Arm) (kMin64 : BitVec 64)
    (k : BitVec 64) : Arm :=
  if h : (k - kMin64).toNat < jt.span then
    jt.slots[(k - kMin64).toNat]'(by rw [jt.slots_len]; exact h)
  else
    jt.defaultArm

/-- Machine-level single-branch unsigned 64-bit jump-table dispatch is identical to
    mathematical `evalJumpTable` (and hence `evalLinear`) whenever `kMin64.toInt = jt.kMin`
    and `kMin64.toInt + jt.span ≤ 2^63`. -/
theorem evalJumpTableU64_eq_evalJumpTable {Arm : Type}
    (jt : JumpTable Arm) (kMin64 : BitVec 64) (k : BitVec 64)
    (hKMin : kMin64.toInt = jt.kMin)
    (hNoOverflow : kMin64.toInt + (jt.span : Int) ≤ (2 ^ 63 : Int)) :
    evalJumpTableU64 jt kMin64 k = evalJumpTable jt k.toInt := by
  unfold evalJumpTableU64 evalJumpTable
  have hIff := u64InSpan_iff_signed_range k kMin64 jt.span hNoOverflow
  unfold u64InSpan at hIff
  rw [decide_eq_true_eq] at hIff
  split
  · rename_i hU64
    have hSigned : kMin64.toInt ≤ k.toInt ∧ k.toInt < kMin64.toInt + (jt.span : Int) :=
      hIff.mp hU64
    have hIn : 0 ≤ k.toInt - jt.kMin ∧ k.toInt - jt.kMin < (jt.span : Int) := by omega
    have hOff : (k - kMin64).toNat = (k.toInt - jt.kMin).toNat := by
      rw [← hKMin]
      exact u64_offset_eq_signed_diff k kMin64 jt.span hNoOverflow
        (by unfold u64InSpan; exact decide_eq_true hU64)
    split
    · simp [hOff]
    · exfalso; contradiction
  · rename_i hNotU64
    split
    · rename_i hIn
      exfalso
      exact hNotU64 (hIff.mpr (by omega))
    · rfl

/-- End-to-end 64-bit machine jump-table equivalence to linear compare-chain evaluation. -/
theorem evalJumpTableU64_eq_evalLinear {Arm : Type}
    (entries : List (ArmEntry Arm)) (kMin64 : BitVec 64) (span : Nat) (d : Arm) (k : BitVec 64)
    (hSorted : StrictlySorted entries)
    (hRange : InRange entries kMin64.toInt span)
    (hNoOverflow : kMin64.toInt + (span : Int) ≤ (2 ^ 63 : Int)) :
    evalJumpTableU64 (buildJumpTable entries kMin64.toInt span d) kMin64 k =
      evalLinear entries d k.toInt := by
  rw [evalJumpTableU64_eq_evalJumpTable _ kMin64 k rfl hNoOverflow]
  exact evalJumpTable_eq_evalLinear entries kMin64.toInt span d k.toInt hSorted hRange

/-- Explicit 64-bit out-of-range fallback theorem. -/
theorem evalJumpTableU64_out_of_range {Arm : Type}
    (jt : JumpTable Arm) (kMin64 : BitVec 64) (k : BitVec 64)
    (hKMin : kMin64.toInt = jt.kMin)
    (hNoOverflow : kMin64.toInt + (jt.span : Int) ≤ (2 ^ 63 : Int))
    (hOob : k.toInt < jt.kMin ∨ jt.kMin + (jt.span : Int) ≤ k.toInt) :
    evalJumpTableU64 jt kMin64 k = jt.defaultArm := by
  rw [evalJumpTableU64_eq_evalJumpTable jt kMin64 k hKMin hNoOverflow]
  exact evalJumpTable_out_of_range jt k.toInt hOob

/-- Explicit 64-bit gap-slot fallback theorem. -/
theorem evalJumpTableU64_gap_slot {Arm : Type}
    (entries : List (ArmEntry Arm)) (kMin64 : BitVec 64) (span : Nat) (d : Arm) (k : BitVec 64)
    (hSorted : StrictlySorted entries)
    (hRange : InRange entries kMin64.toInt span)
    (hNoOverflow : kMin64.toInt + (span : Int) ≤ (2 ^ 63 : Int))
    (hLo : kMin64.toInt ≤ k.toInt) (hHi : k.toInt < kMin64.toInt + (span : Int))
    (hGap : ∀ e ∈ entries, e.key ≠ k.toInt) :
    evalJumpTableU64 (buildJumpTable entries kMin64.toInt span d) kMin64 k = d := by
  rw [evalJumpTableU64_eq_evalJumpTable _ kMin64 k rfl hNoOverflow]
  exact evalJumpTable_gap_slot entries kMin64.toInt span d k.toInt
    hSorted.distinctKeys hRange hLo hHi hGap

/-! ============================================================================
    Part 5: Boxed Atom-Tag Guard, `@cryptosafe` Branchless Select & Master Theorem
    ============================================================================ -/

/-- Boxed `Unknown` scrutinee carrying a runtime type/atom tag and an integer payload. -/
structure BoxedVal where
  tag : Int
  payload : Int
  deriving DecidableEq, Repr

/-- Tag-guarded dispatch wrapper matching `expected_tag >= 0` in `arm64/switch_lut.zed`,
    `x64/switch_lut.zed`, and `wasm/switch_br_table.zed`. -/
def evalGuardedDispatch {Arm : Type} (expectedTag : Int) (dispatch : Int → Arm)
    (defaultArm : Arm) (v : BoxedVal) : Arm :=
  if 0 ≤ expectedTag then
    if v.tag = expectedTag then dispatch v.payload else defaultArm
  else
    dispatch v.payload

/-- Mismatched runtime tag always falls back to `defaultArm` when `expectedTag ≥ 0`. -/
theorem evalGuardedDispatch_tag_mismatch {Arm : Type}
    (expectedTag : Int) (dispatch : Int → Arm) (d : Arm) (v : BoxedVal)
    (hGuard : 0 ≤ expectedTag) (hMismatch : v.tag ≠ expectedTag) :
    evalGuardedDispatch expectedTag dispatch d v = d := by
  simp [evalGuardedDispatch, hGuard, hMismatch]

/-- Congruence of tag-guarded dispatch across any two semantically equivalent lowerings. -/
theorem evalGuardedDispatch_congr {Arm : Type}
    (expectedTag : Int) (f g : Int → Arm) (d : Arm) (v : BoxedVal)
    (hEq : ∀ k, f k = g k) :
    evalGuardedDispatch expectedTag f d v = evalGuardedDispatch expectedTag g d v := by
  unfold evalGuardedDispatch
  split
  · split
    · exact hEq v.payload
    · rfl
  · exact hEq v.payload

/-- `@cryptosafe` constant-time branchless select chain (`cmov` / `CSEL` / Wasm `select`)
    scanning every arm without key-dependent control flow. -/
def evalBranchlessCT {Arm : Type} (entries : List (ArmEntry Arm)) (d : Arm) (k : Int) : Arm :=
  entries.foldr (fun e acc => if k = e.key then e.arm else acc) d

/-- Exact equivalence between `@cryptosafe` branchless select and linear compare-chain dispatch. -/
theorem evalBranchlessCT_eq_evalLinear {Arm : Type} :
    ∀ (entries : List (ArmEntry Arm)) (d : Arm) (k : Int),
      evalBranchlessCT entries d k = evalLinear entries d k
  | [], _, _ => rfl
  | e :: rest, d, k => by
    simp only [evalBranchlessCT, List.foldr_cons, evalLinear_cons]
    split
    · rfl
    · exact evalBranchlessCT_eq_evalLinear rest d k

/-- Master unified soundness theorem: for any strictly sorted match table `(k_i, arm_i)`
    within `[kMin, kMin + span)`, all dispatch lowerings — sequential linear compare-chain,
    two-way `CC_L`/`CC_E` balanced binary-search tree, three-way `<`/`==`/`>` binary-search tree,
    dense offset-indexed jump table, and `@cryptosafe` branchless select — are observationally
    identical for every scrutinee `k : Int`. -/
theorem match_dispatch_all_backends_sound {Arm : Type}
    (entries : List (ArmEntry Arm)) (kMin : Int) (span : Nat) (d : Arm) (k : Int)
    (hSorted : StrictlySorted entries) (hRange : InRange entries kMin span) :
    evalBSearchTree (buildBSearchTree entries) d k = evalLinear entries d k ∧
    evalBSearchTree3 (buildBSearchTree3 entries) d k = evalLinear entries d k ∧
    evalJumpTable (buildJumpTable entries kMin span d) k = evalLinear entries d k ∧
    evalBranchlessCT entries d k = evalLinear entries d k :=
  ⟨evalBSearchTree_build_eq_evalLinear entries d k hSorted,
   evalBSearchTree3_build_eq_evalLinear entries d k hSorted,
   evalJumpTable_eq_evalLinear entries kMin span d k hSorted hRange,
   evalBranchlessCT_eq_evalLinear entries d k⟩

/-! ============================================================================
    Part 6: Fail-Closed Negative Controls & Kernel-Checked Executable Witnesses
    ============================================================================ -/

/-- Negative control 1: unsorted keys break binary-search tree equivalence.
    With `[(10, 1), (0, 2)]`, `pivot = 0` routes `k = 10` to the right subtree (`10 ≥ 0`)
    and misses `10`, returning default `99` instead of arm `1`. -/
theorem neg_unsorted_bsearch_unsound :
    let bad : List (ArmEntry Nat) := [⟨10, 1⟩, ⟨0, 2⟩]
    evalBSearchTree (buildBSearchTree bad) 99 10 ≠ evalLinear bad 99 10 := by
  decide

/-- Negative control 2: duplicate keys break scatter-write jump-table equivalence
    (first-match linear semantics returns arm `1`, whereas scatter-write overwrites slot with arm `2`). -/
theorem neg_duplicate_keys_unsound :
    let dup : List (ArmEntry Nat) := [⟨5, 1⟩, ⟨5, 2⟩]
    evalJumpTable (buildJumpTable dup 0 10 99) 5 ≠ evalLinear dup 99 5 := by
  decide

/-- Negative control 3: a jump-table `span` too small to cover `k_max` silently drops high keys
    to `defaultArm`, breaking equivalence with `evalLinear`. -/
theorem neg_span_too_small_unsound :
    let entries : List (ArmEntry Nat) := [⟨0, 1⟩, ⟨5, 2⟩]
    evalJumpTable (buildJumpTable entries 0 4 99) 5 ≠ evalLinear entries 99 5 := by
  decide

/-- Negative control 4: omitting the `kMin.toInt + span ≤ 2^63` guard breaks the single-branch
    unsigned 64-bit range check `(k - kMin) <ᵤ span`, producing a false in-range hit when
    `k = -2^63` wraps modulo `2^64` above `kMin = 2^63 - 2`. -/
theorem neg_u64_wraparound_unsound :
    let kMin : BitVec 64 := 0x7FFFFFFFFFFFFFFE#64
    let k    : BitVec 64 := 0x8000000000000000#64
    u64InSpan k kMin 4 = true ∧ k.toInt < kMin.toInt := by
  decide

/-- Executable kernel-checked witness: 7-arm signed integer switch with negative keys,
    gaps (`-9`, `-4`, `-1`, `1`, `3`, `6`), and out-of-range probes (`-100`, `-11`, `8`, `999`). -/
theorem witness_signed_sparse_with_gaps :
    let entries : List (ArmEntry Nat) :=
      [⟨-10, 10⟩, ⟨-5, 20⟩, ⟨0, 30⟩, ⟨2, 40⟩, ⟨4, 50⟩, ⟨5, 60⟩, ⟨7, 70⟩]
    let d : Nat := 999
    let bt2 := buildBSearchTree entries
    let bt3 := buildBSearchTree3 entries
    let jt := buildJumpTable entries (-10) 18 d
    let probes : List Int :=
      [-100, -11, -10, -9, -5, -4, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 999]
    isStrictlySorted entries = true ∧
    treeDepth bt2 = 3 ∧
    probes.all (fun k =>
      let ref := evalLinear entries d k
      evalBSearchTree bt2 d k == ref &&
      evalBSearchTree3 bt3 d k == ref &&
      evalJumpTable jt k == ref &&
      evalBranchlessCT entries d k == ref) = true := by
  decide

/-- Executable kernel-checked witness: atom-tag dispatch with boxed `Unknown` tag guard
    (`expectedTag = 7`), verifying matching tags, mismatched tags, gaps, and out-of-range keys. -/
theorem witness_atom_tag_boxed_guard :
    let entries : List (ArmEntry Nat) :=
      [⟨0, 1⟩, ⟨1, 2⟩, ⟨3, 4⟩, ⟨4, 5⟩, ⟨7, 8⟩]
    let d : Nat := 0
    let bt2 := buildBSearchTree entries
    let jt := buildJumpTable entries 0 8 d
    let inputs : List BoxedVal :=
      [⟨7, -1⟩, ⟨7, 0⟩, ⟨7, 1⟩, ⟨7, 2⟩, ⟨7, 3⟩, ⟨7, 4⟩, ⟨7, 5⟩, ⟨7, 7⟩, ⟨7, 8⟩,
       ⟨6, 0⟩, ⟨6, 3⟩, ⟨0, 7⟩]
    inputs.all (fun v =>
      let ref := evalGuardedDispatch 7 (evalLinear entries d) d v
      evalGuardedDispatch 7 (evalBSearchTree bt2 d) d v == ref &&
      evalGuardedDispatch 7 (evalJumpTable jt) d v == ref) = true := by
  decide

/-- Executable kernel-checked witness: 64-bit unsigned single-branch jump-table dispatch
    at negative-to-positive boundary (`kMin = -4`, `span = 10`) including `INT64_MIN` and `INT64_MAX`. -/
theorem witness_u64_single_branch_dispatch :
    let entries : List (ArmEntry Nat) :=
      [⟨-4, 1⟩, ⟨-1, 2⟩, ⟨0, 3⟩, ⟨2, 4⟩, ⟨5, 5⟩]
    let d : Nat := 42
    let kMin64 : BitVec 64 := BitVec.ofInt 64 (-4)
    let jt := buildJumpTable entries (-4) 10 d
    let probes : List (BitVec 64) :=
      [0x8000000000000000#64, BitVec.ofInt 64 (-5), BitVec.ofInt 64 (-4),
       BitVec.ofInt 64 (-3), BitVec.ofInt 64 (-1), 0#64, 1#64, 2#64, 5#64,
       6#64, 0x7FFFFFFFFFFFFFFF#64]
    probes.all (fun k =>
      evalJumpTableU64 jt kMin64 k == evalLinear entries d k.toInt) = true := by
  decide

/-- Executable kernel-checked witness: degenerate empty and single-arm match tables. -/
theorem witness_empty_and_singleton :
    let empty : List (ArmEntry Nat) := []
    let single : List (ArmEntry Nat) := [⟨42, 7⟩]
    let probes : List Int := [-1, 0, 41, 42, 43]
    probes.all (fun k =>
      evalBSearchTree (buildBSearchTree empty) 99 k == 99 &&
      evalBSearchTree3 (buildBSearchTree3 empty) 99 k == 99 &&
      evalJumpTable (buildJumpTable empty 0 0 99) k == 99 &&
      evalBSearchTree (buildBSearchTree single) 99 k == evalLinear single 99 k &&
      evalBSearchTree3 (buildBSearchTree3 single) 99 k == evalLinear single 99 k &&
      evalJumpTable (buildJumpTable single 42 1 99) k == evalLinear single 99 k) = true := by
  decide

end ZedVerify.SwitchJumpTableSound
