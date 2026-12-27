/-
  Zero-trust Lean 4 (`--trust=0`) Formal Proof:
  `leaf_inline` `ValueRepr` Narrowing Guard & Boundary Representation Preservation.

  Matches:
  - `zed/selfhost/zir/facts.zed` (`ValueRepr`), `zed/selfhost/codegen/abi_dual/codec.zed` (`NichedPtr`), & `zed/selfhost/codegen/abi_map.zed`
  - `zed/selfhost/zir/validate/repr.zed` (Apply / Gamma / Theta boundary checks; former repr_conflict, BoundaryReprMismatch moved/refactored)
  - `zed/selfhost/codegen/leaf_inline.zed` & `zed/selfhost/codegen/leaf_inline_restitute.zed`
    (`resolve_subst`; former helpers splice_leaf_call, apply_subst_in_regions were removed/refactored)

  Proves:
  1. `ValueRepr` (`Mixed`, `UnboxedScalar`, `HeapRc`, `NichedPtr`) forms a bounded join-semilattice
     with top `Mixed`, and `!narrowsRepr old new` is equivalent to the lattice order `old ⊑ new`
     AND to universal compatibility preservation `∀ partner, reprCompat old partner → reprCompat new partner`.
  2. Substitution across `Apply`, `Gamma`, and `Theta` boundary slots preserves boundary validity
     whenever every substituted edge satisfies `!narrowsRepr`, and non-narrowing substitutions compose.
  3. Whenever `!narrowsRepr param_repr arg_repr` (for all parameter/argument pairs) and
     `!narrowsRepr call_out_repr body_res_repr` and every internal boundary slot is preserved,
     inlining a leaf callee NEVER introduces a `BoundaryReprMismatch` (including passthrough callees).
  4. Widening any argument, body result, or boundary slot to `Mixed` is always sound.
  5. Concrete counterexample theorems proving that omitting the narrowing guard violates boundary
     validity (`Mixed -> UnboxedScalar` vs `HeapRc` at `Gamma`/`Theta`/`Apply` slots, and
     `Mixed -> NichedPtr` vs `HeapRc`).
-/

namespace ZedVerify.LeafInlineReprSound

/-- Runtime representation lattice combining `zed/selfhost/zir/` `ValueRepr` and `NichedPtr`. -/
inductive ValueRepr where
  | mixed
  | unboxedScalar
  | heapRc
  | nichedPtr
  deriving Repr, DecidableEq, BEq

/-- Lattice order `a ⊑ b`: `Mixed` is top (`⊤`), concrete reprs are mutually incomparable. -/
def reprLe (a b : ValueRepr) : Bool :=
  decide (b = .mixed) || decide (a = b)

/-- Join (`⊔`) in the `ValueRepr` flat lattice with top `Mixed`. -/
def reprJoin (a b : ValueRepr) : ValueRepr :=
  if a = b then a else .mixed

/-- Narrowing predicate: `narrows_repr(old, new) := new != Mixed && new != old`. -/
def narrowsRepr (old new : ValueRepr) : Bool :=
  decide (new ≠ .mixed) && decide (new ≠ old)

/-- Boundary representation conflict (mirrors former helper repr_conflict (refactored/removed from `zed/selfhost/zir/validate/repr.zed`),
    extended to `NichedPtr`): two distinct non-`Mixed` representations conflict. -/
def reprConflict (outer inner : ValueRepr) : Bool :=
  decide (outer ≠ .mixed) && decide (inner ≠ .mixed) && decide (outer ≠ inner)

/-- Boundary representation compatibility: negation of `reprConflict`. -/
def reprCompat (outer inner : ValueRepr) : Bool :=
  !reprConflict outer inner

/-- Structural ZIR boundary slot kinds checked by `check_boundary_reprs`. -/
inductive BoundaryKind where
  | applyArg
  | applyResult
  | gammaParam
  | gammaResult
  | thetaInit
  | thetaBackedge
  | thetaResult
  deriving Repr, DecidableEq, BEq

/-- A single cross-region or call boundary slot pairing an outer and inner `ValueId`. -/
structure BoundarySlot where
  kind : BoundaryKind
  slotIdx : Nat
  outerVal : Nat
  innerVal : Nat
  deriving Repr, DecidableEq

/-- Representation assignment mapping each `ValueId` (`Nat`) to its `ValueRepr`. -/
abbrev ReprEnv := Nat → ValueRepr

/-- Value substitution mapping old `ValueId`s to replacement `ValueId`s (`vmap` / `subst`). -/
abbrev Subst := Nat → Nat

/-- Error payload mirroring `ZirError::BoundaryReprMismatch`. -/
structure BoundaryReprMismatch where
  slot : BoundarySlot
  outer : ValueRepr
  inner : ValueRepr
  deriving Repr, DecidableEq

/-- Boolean validity check for a single boundary slot under `env`. -/
def slotValid (env : ReprEnv) (s : BoundarySlot) : Bool :=
  reprCompat (env s.outerVal) (env s.innerVal)

/-- Decidable validator for a single boundary slot, returning `BoundaryReprMismatch` on conflict. -/
def checkSlot (env : ReprEnv) (s : BoundarySlot) : Except BoundaryReprMismatch Unit :=
  if reprConflict (env s.outerVal) (env s.innerVal) then
    .error { slot := s, outer := env s.outerVal, inner := env s.innerVal }
  else
    .ok ()

/-- Boolean validity check across a list of boundary slots. -/
def allSlotsValid (env : ReprEnv) (slots : List BoundarySlot) : Bool :=
  slots.all (slotValid env)

/-- Sequential boundary validator mirroring `check_boundary_reprs`. -/
def checkAllSlots (env : ReprEnv) : List BoundarySlot → Except BoundaryReprMismatch Unit
  | [] => .ok ()
  | s :: rest =>
    match checkSlot env s with
    | .error e => .error e
    | .ok () => checkAllSlots env rest

/-- Apply a value substitution to a single boundary slot. -/
def substSlot (σ : Subst) (s : BoundarySlot) : BoundarySlot :=
  { s with outerVal := σ s.outerVal, innerVal := σ s.innerVal }

/-- Apply a value substitution across all boundary slots. -/
def substSlots (σ : Subst) (slots : List BoundarySlot) : List BoundarySlot :=
  slots.map (substSlot σ)

/-- Pointwise non-narrowing invariant for a substitution `σ` under `env`. -/
def SubstNonNarrowing (env : ReprEnv) (σ : Subst) : Prop :=
  ∀ v : Nat, narrowsRepr (env v) (env (σ v)) = false

/-- Single-binding substitution `old ↦ rep`. -/
def singleSubst (old rep : Nat) : Subst :=
  fun v => if v = old then rep else v

/-- Multi-parameter binding substitution `[(p_0, a_0), ..., (p_{k-1}, a_{k-1})]` (mirrors `vmap`). -/
def buildVmap : List (Nat × Nat) → Subst
  | [] => fun v => v
  | (p, a) :: rest => fun v => if v = p then a else buildVmap rest v

/-- Composed substitution `σ₂ ∘ σ₁` (mirrors chained `resolve_subst`). -/
def composeSubst (σ₂ σ₁ : Subst) : Subst :=
  fun v => σ₂ (σ₁ v)

/-- Guard predicate for single-parameter leaf inlining. -/
def leafInlineGuard (env : ReprEnv) (paramVal argVal callOutVal bodyResVal : Nat) : Bool :=
  !narrowsRepr (env paramVal) (env argVal) && !narrowsRepr (env callOutVal) (env bodyResVal)

/-- Guard predicate for multi-parameter leaf inlining. -/
def leafInlineMultiGuard (env : ReprEnv) (paramArgs : List (Nat × Nat))
    (callOutVal bodyResVal : Nat) : Bool :=
  paramArgs.all (fun pa => !narrowsRepr (env pa.1) (env pa.2)) &&
    !narrowsRepr (env callOutVal) (env bodyResVal)

/-- Spliced boundary slots produced by inlining a leaf callee (mirrors `splice_leaf_call` +
    `apply_subst_in_regions`): caller slots undergo `callOut ↦ vmap(bodyRes)`, and cloned
    callee internal slots undergo `vmap`. -/
def inlineLeafSlots (paramArgs : List (Nat × Nat)) (callOutVal bodyResVal : Nat)
    (callerSlots calleeSlots : List BoundarySlot) : List BoundarySlot :=
  let vmap := buildVmap paramArgs
  let callSubst := singleSubst callOutVal (vmap bodyResVal)
  substSlots callSubst callerSlots ++ substSlots vmap calleeSlots

-- ============================================================================
-- Section 1: ValueRepr Lattice Laws & Narrowing Equivalence
-- ============================================================================

/-- `reprLe` is reflexive. -/
theorem repr_le_refl (a : ValueRepr) : reprLe a a = true := by
  cases a <;> rfl

/-- `reprLe` is antisymmetric. -/
theorem repr_le_antisymm (a b : ValueRepr)
    (h1 : reprLe a b = true) (h2 : reprLe b a = true) : a = b := by
  cases a <;> cases b <;> simp [reprLe] at h1 h2 ⊢

/-- `reprLe` is transitive. -/
theorem repr_le_trans (a b c : ValueRepr)
    (h1 : reprLe a b = true) (h2 : reprLe b c = true) : reprLe a c = true := by
  cases a <;> cases b <;> cases c <;> simp [reprLe] at h1 h2 ⊢

/-- `Mixed` is the top element of the `ValueRepr` lattice. -/
theorem repr_le_mixed_top (a : ValueRepr) : reprLe a .mixed = true := by
  cases a <;> rfl

/-- `reprJoin` is an upper bound on both operands and the least upper bound. -/
theorem repr_join_lub (a b c : ValueRepr) :
    reprLe a (reprJoin a b) = true ∧
    reprLe b (reprJoin a b) = true ∧
    (reprLe a c = true → reprLe b c = true → reprLe (reprJoin a b) c = true) := by
  cases a <;> cases b <;> cases c <;> decide

/-- `reprJoin` is commutative, associative, and absorbs into `Mixed`. -/
theorem repr_join_algebra (a b c : ValueRepr) :
    reprJoin a b = reprJoin b a ∧
    reprJoin (reprJoin a b) c = reprJoin a (reprJoin b c) ∧
    reprJoin a .mixed = .mixed := by
  cases a <;> cases b <;> cases c <;> decide

/-- Core equivalence: `!narrowsRepr old new` iff `old ⊑ new` (`new = Mixed ∨ new = old`). -/
theorem not_narrows_iff_repr_le (old new : ValueRepr) :
    narrowsRepr old new = false ↔ reprLe old new = true := by
  cases old <;> cases new <;> decide

/-- Non-narrowing is reflexive: keeping the same representation never narrows. -/
theorem narrows_refl (r : ValueRepr) : narrowsRepr r r = false := by
  cases r <;> rfl

/-- Non-narrowing is transitive: chained non-narrowing substitutions never narrow. -/
theorem not_narrows_trans (a b c : ValueRepr)
    (h1 : narrowsRepr a b = false) (h2 : narrowsRepr b c = false) :
    narrowsRepr a c = false := by
  cases a <;> cases b <;> cases c <;> simp [narrowsRepr] at h1 h2 ⊢

/-- Widening to `Mixed` NEVER narrows any representation. -/
theorem widening_to_mixed_never_narrows (old : ValueRepr) :
    narrowsRepr old .mixed = false := by
  cases old <;> rfl

-- ============================================================================
-- Section 2: Boundary Compatibility & Exact Characterization of Narrowing
-- ============================================================================

/-- `reprCompat` is reflexive and symmetric, and `Mixed` is compatible with every repr. -/
theorem repr_compat_laws (a b : ValueRepr) :
    reprCompat a a = true ∧
    reprCompat a b = reprCompat b a ∧
    reprCompat .mixed a = true ∧
    reprCompat a .mixed = true := by
  cases a <;> cases b <;> decide

/-- Soundness of non-narrowing on the left side of a boundary pair. -/
theorem repr_compat_preserve_left (a a' b : ValueRepr)
    (hcompat : reprCompat a b = true)
    (hnn : narrowsRepr a a' = false) :
    reprCompat a' b = true := by
  cases a <;> cases a' <;> cases b <;> simp [reprCompat, reprConflict, narrowsRepr] at hcompat hnn ⊢

/-- Soundness of non-narrowing on the right side of a boundary pair. -/
theorem repr_compat_preserve_right (a b b' : ValueRepr)
    (hcompat : reprCompat a b = true)
    (hnn : narrowsRepr b b' = false) :
    reprCompat a b' = true := by
  cases a <;> cases b <;> cases b' <;> simp [reprCompat, reprConflict, narrowsRepr] at hcompat hnn ⊢

/-- Simultaneous preservation when both sides of a boundary slot undergo non-narrowing. -/
theorem repr_compat_preserve_both (a a' b b' : ValueRepr)
    (hcompat : reprCompat a b = true)
    (h1 : narrowsRepr a a' = false)
    (h2 : narrowsRepr b b' = false) :
    reprCompat a' b' = true :=
  repr_compat_preserve_right a' b b' (repr_compat_preserve_left a a' b hcompat h1) h2

/-- Exact iff characterization: `!narrowsRepr old new` is both necessary and sufficient for
    preserving boundary compatibility against every compatible partner `ValueRepr`. -/
theorem not_narrows_iff_universal_compat_preservation (old new : ValueRepr) :
    narrowsRepr old new = false ↔
    (∀ partner : ValueRepr, reprCompat old partner = true → reprCompat new partner = true) := by
  constructor
  · intro hnn partner hcompat
    exact repr_compat_preserve_left old new partner hcompat hnn
  · intro hall
    cases old <;> cases new
    all_goals first
      | rfl
      | exact absurd (hall .heapRc (by rfl)) (by decide)
      | exact absurd (hall .unboxedScalar (by rfl)) (by decide)
      | exact absurd (hall .nichedPtr (by rfl)) (by decide)

-- ============================================================================
-- Section 3: Boundary Slot Validator & Substitution Preservation (Apply/Gamma/Theta)
-- ============================================================================

/-- `checkSlot` succeeds iff `slotValid` is `true`. -/
theorem check_slot_ok_iff_valid (env : ReprEnv) (s : BoundarySlot) :
    checkSlot env s = .ok () ↔ slotValid env s = true := by
  unfold checkSlot slotValid reprCompat
  cases h : reprConflict (env s.outerVal) (env s.innerVal) <;> simp

/-- `checkAllSlots` returns `.ok ()` (no `BoundaryReprMismatch`) iff `allSlotsValid` is `true`. -/
theorem check_all_slots_ok_iff_valid (env : ReprEnv) (slots : List BoundarySlot) :
    checkAllSlots env slots = .ok () ↔ allSlotsValid env slots = true := by
  induction slots with
  | nil => simp [checkAllSlots, allSlotsValid]
  | cons s rest ih =>
    simp only [checkAllSlots, allSlotsValid, List.all_cons, Bool.and_eq_true]
    cases h : checkSlot env s with
    | error e =>
      have hbad : slotValid env s = false := by
        cases hv : slotValid env s with
        | false => rfl
        | true =>
          have hok := (check_slot_ok_iff_valid env s).2 hv
          rw [hok] at h
          cases h
      simp only [hbad, Bool.false_eq_true, false_and, iff_false]
      intro hc
      cases hc
    | ok u =>
      have hv : slotValid env s = true := (check_slot_ok_iff_valid env s).1 h
      simp only [hv, true_and]
      exact ih

/-- Non-narrowing substitution preserves validity of any single `Apply`/`Gamma`/`Theta` slot. -/
theorem subst_slot_preserves_valid (env : ReprEnv) (σ : Subst) (s : BoundarySlot)
    (hvalid : slotValid env s = true)
    (hnn : SubstNonNarrowing env σ) :
    slotValid env (substSlot σ s) = true := by
  unfold slotValid substSlot
  exact repr_compat_preserve_both
    (env s.outerVal) (env (σ s.outerVal))
    (env s.innerVal) (env (σ s.innerVal))
    hvalid (hnn s.outerVal) (hnn s.innerVal)

/-- Non-narrowing substitution preserves `allSlotsValid` across all `Apply`/`Gamma`/`Theta` slots. -/
theorem subst_slots_preserves_all_valid (env : ReprEnv) (σ : Subst) (slots : List BoundarySlot)
    (hvalid : allSlotsValid env slots = true)
    (hnn : SubstNonNarrowing env σ) :
    allSlotsValid env (substSlots σ slots) = true := by
  induction slots with
  | nil => rfl
  | cons s rest ih =>
    simp only [allSlotsValid, substSlots, List.map_cons, List.all_cons, Bool.and_eq_true] at hvalid ⊢
    exact ⟨subst_slot_preserves_valid env σ s hvalid.1 hnn, ih hvalid.2⟩

/-- Composition of two non-narrowing substitutions is non-narrowing (chained `resolve_subst`). -/
theorem compose_subst_non_narrowing (env : ReprEnv) (σ₁ σ₂ : Subst)
    (h1 : SubstNonNarrowing env σ₁) (h2 : SubstNonNarrowing env σ₂) :
    SubstNonNarrowing env (composeSubst σ₂ σ₁) := by
  intro v
  exact not_narrows_trans (env v) (env (σ₁ v)) (env (σ₂ (σ₁ v))) (h1 v) (h2 (σ₁ v))

/-- A single binding `old ↦ rep` is non-narrowing whenever `!narrowsRepr (env old) (env rep)`. -/
theorem single_subst_non_narrowing (env : ReprEnv) (old rep : Nat)
    (h : narrowsRepr (env old) (env rep) = false) :
    SubstNonNarrowing env (singleSubst old rep) := by
  intro v
  unfold singleSubst
  by_cases hv : v = old
  · subst hv
    simp [h]
  · simp [hv, narrows_refl]

/-- A multi-parameter `vmap` is non-narrowing whenever every `(param, arg)` pair is non-narrowing. -/
theorem build_vmap_non_narrowing (env : ReprEnv) (paramArgs : List (Nat × Nat))
    (h : paramArgs.all (fun pa => !narrowsRepr (env pa.1) (env pa.2)) = true) :
    SubstNonNarrowing env (buildVmap paramArgs) := by
  induction paramArgs with
  | nil =>
    intro v
    exact narrows_refl (env v)
  | cons pa rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro v
    unfold buildVmap
    by_cases hv : v = pa.1
    · subst hv
      simp [h.1]
    · simp [hv]
      exact ih h.2 v

/-- Concatenating two valid slot lists stays valid. -/
theorem all_slots_valid_append (env : ReprEnv) (xs ys : List BoundarySlot)
    (hx : allSlotsValid env xs = true) (hy : allSlotsValid env ys = true) :
    allSlotsValid env (xs ++ ys) = true := by
  simp only [allSlotsValid, List.all_append, Bool.and_eq_true]
  exact ⟨hx, hy⟩

-- ============================================================================
-- Section 4: Main Leaf Inlining Boundary Representation Preservation Theorems
-- ============================================================================

/-- Main Theorem (Multi-Parameter): Whenever every `(param, arg)` pair satisfies
    `!narrowsRepr (env param) (env arg)`, the call output satisfies
    `!narrowsRepr (env callOut) (env bodyRes)`, and all caller & callee boundary slots
    are valid, inlining the leaf callee NEVER introduces a `BoundaryReprMismatch`
    (including for passthrough callees where `bodyRes` is one of the formal parameters). -/
theorem leaf_inline_multi_no_mismatch (env : ReprEnv)
    (paramArgs : List (Nat × Nat)) (callOutVal bodyResVal : Nat)
    (callerSlots calleeSlots : List BoundarySlot)
    (hcaller : allSlotsValid env callerSlots = true)
    (hcallee : allSlotsValid env calleeSlots = true)
    (hguard : leafInlineMultiGuard env paramArgs callOutVal bodyResVal = true) :
    checkAllSlots env (inlineLeafSlots paramArgs callOutVal bodyResVal callerSlots calleeSlots) =
      .ok () := by
  unfold leafInlineMultiGuard at hguard
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hguard
  have hvmap : SubstNonNarrowing env (buildVmap paramArgs) :=
    build_vmap_non_narrowing env paramArgs (by
      simpa [Bool.not_eq_true'] using hguard.1)
  have hout : narrowsRepr (env callOutVal) (env (buildVmap paramArgs bodyResVal)) = false :=
    not_narrows_trans
      (env callOutVal) (env bodyResVal) (env (buildVmap paramArgs bodyResVal))
      hguard.2 (hvmap bodyResVal)
  have hcall : SubstNonNarrowing env (singleSubst callOutVal (buildVmap paramArgs bodyResVal)) :=
    single_subst_non_narrowing env callOutVal (buildVmap paramArgs bodyResVal) hout
  rw [check_all_slots_ok_iff_valid]
  unfold inlineLeafSlots
  exact all_slots_valid_append env _ _
    (subst_slots_preserves_all_valid env _ callerSlots hcaller hcall)
    (subst_slots_preserves_all_valid env _ calleeSlots hcallee hvmap)

/-- Main Theorem (Single-Parameter Specialization): Whenever `!narrowsRepr param_repr arg_repr`
    and `!narrowsRepr call_out_repr body_res_repr` and every caller/callee boundary slot is
    preserved, inlining the leaf callee NEVER introduces a `BoundaryReprMismatch`. -/
theorem leaf_inline_single_no_mismatch (env : ReprEnv)
    (paramVal argVal callOutVal bodyResVal : Nat)
    (callerSlots calleeSlots : List BoundarySlot)
    (hcaller : allSlotsValid env callerSlots = true)
    (hcallee : allSlotsValid env calleeSlots = true)
    (hguard : leafInlineGuard env paramVal argVal callOutVal bodyResVal = true) :
    checkAllSlots env
      (inlineLeafSlots [(paramVal, argVal)] callOutVal bodyResVal callerSlots calleeSlots) =
      .ok () := by
  apply leaf_inline_multi_no_mismatch env [(paramVal, argVal)] callOutVal bodyResVal
    callerSlots calleeSlots hcaller hcallee
  unfold leafInlineGuard at hguard
  unfold leafInlineMultiGuard
  simpa using hguard

/-- Widening Soundness Theorem: Widening the argument and/or body result to `Mixed` ALWAYS
    satisfies the guard and preserves boundary validity across all `Apply`/`Gamma`/`Theta` slots. -/
theorem widening_to_mixed_always_sound (env : ReprEnv)
    (paramVal argVal callOutVal bodyResVal : Nat)
    (callerSlots calleeSlots : List BoundarySlot)
    (hcaller : allSlotsValid env callerSlots = true)
    (hcallee : allSlotsValid env calleeSlots = true)
    (harg : env argVal = .mixed)
    (hres : env bodyResVal = .mixed) :
    leafInlineGuard env paramVal argVal callOutVal bodyResVal = true ∧
    checkAllSlots env
      (inlineLeafSlots [(paramVal, argVal)] callOutVal bodyResVal callerSlots calleeSlots) =
      .ok () := by
  have hg : leafInlineGuard env paramVal argVal callOutVal bodyResVal = true := by
    unfold leafInlineGuard
    rw [harg, hres, widening_to_mixed_never_narrows, widening_to_mixed_never_narrows]
    rfl
  exact ⟨hg, leaf_inline_single_no_mismatch env paramVal argVal callOutVal bodyResVal
    callerSlots calleeSlots hcaller hcallee hg⟩

/-- Widening a single slot's outer or inner value to `Mixed` is always compatible regardless
    of the partner's representation. -/
theorem widening_slot_to_mixed_sound (env : ReprEnv) (s : BoundarySlot) (mixedVal : Nat)
    (hm : env mixedVal = .mixed) :
    slotValid env { s with outerVal := mixedVal } = true ∧
    slotValid env { s with innerVal := mixedVal } = true := by
  unfold slotValid
  simp [hm, reprCompat, reprConflict]

-- ============================================================================
-- Section 5: Concrete Counterexample Theorems (Omitting the Narrowing Guard)
-- ============================================================================

/-- Counterexample environment:
    - val 0 (`callOutVal`): `Mixed` (e.g. polymorphic call result feeding a `Gamma` merge)
    - val 1 (`gammaOutVal`): `HeapRc` (caller `Gamma` output, compatible with `Mixed`)
    - val 2 (`bodyResVal`): `UnboxedScalar` (leaf callee returns an unboxed scalar)
    - val 3 (`paramVal`): `Mixed` (callee formal parameter)
    - val 4 (`argVal`): `UnboxedScalar` (caller passes unboxed scalar)
    - val 5 (`nichedVal`): `NichedPtr` (callee returns niched pointer) -/
def cexEnv : ReprEnv
  | 0 => .mixed
  | 1 => .heapRc
  | 2 => .unboxedScalar
  | 3 => .mixed
  | 4 => .unboxedScalar
  | 5 => .nichedPtr
  | _ => .mixed

/-- Caller `Gamma` result slot pairing `gammaOutVal` (`HeapRc`) with `callOutVal` (`Mixed`). -/
def cexGammaSlot : BoundarySlot :=
  { kind := .gammaResult, slotIdx := 0, outerVal := 1, innerVal := 0 }

/-- Caller `Theta` back-edge slot pairing `thetaParam` (`HeapRc`) with `callOutVal` (`Mixed`). -/
def cexThetaSlot : BoundarySlot :=
  { kind := .thetaBackedge, slotIdx := 0, outerVal := 1, innerVal := 0 }

/-- Callee internal `Apply` arg slot pairing `paramVal` (`Mixed`) with a `HeapRc` inner param. -/
def cexCalleeApplySlot : BoundarySlot :=
  { kind := .applyArg, slotIdx := 0, outerVal := 3, innerVal := 1 }

/-- Counterexample 1 (Return Narrowing `Mixed -> UnboxedScalar` vs `HeapRc` at `Gamma` result):
    Before inlining, both the caller `Gamma` slot (`HeapRc` vs `Mixed`) and the `Apply` boundary
    (`Mixed` vs `UnboxedScalar`) are valid. The narrowing guard detects `narrowsRepr Mixed UnboxedScalar = true`
    and rejects inlining; omitting the guard produces a `BoundaryReprMismatch` (`HeapRc` vs `UnboxedScalar`). -/
theorem cex_omit_guard_return_narrowing_gamma_mismatch :
    allSlotsValid cexEnv [cexGammaSlot] = true ∧
    reprCompat (cexEnv 0) (cexEnv 2) = true ∧
    narrowsRepr (cexEnv 0) (cexEnv 2) = true ∧
    leafInlineGuard cexEnv 3 3 0 2 = false ∧
    checkAllSlots cexEnv (inlineLeafSlots [(3, 3)] 0 2 [cexGammaSlot] []) =
      .error {
        slot := { kind := .gammaResult, slotIdx := 0, outerVal := 1, innerVal := 2 },
        outer := .heapRc,
        inner := .unboxedScalar
      } :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Counterexample 2 (Return Narrowing `Mixed -> UnboxedScalar` vs `HeapRc` at `Theta` back-edge):
    Omitting the guard on a `Theta` back-edge slot likewise produces `BoundaryReprMismatch`. -/
theorem cex_omit_guard_theta_backedge_mismatch :
    allSlotsValid cexEnv [cexThetaSlot] = true ∧
    narrowsRepr (cexEnv 0) (cexEnv 2) = true ∧
    checkAllSlots cexEnv (inlineLeafSlots [(3, 3)] 0 2 [cexThetaSlot] []) =
      .error {
        slot := { kind := .thetaBackedge, slotIdx := 0, outerVal := 1, innerVal := 2 },
        outer := .heapRc,
        inner := .unboxedScalar
      } :=
  ⟨rfl, rfl, rfl⟩

/-- Counterexample 3 (Parameter Narrowing `Mixed -> UnboxedScalar` vs `HeapRc` inside callee):
    Passing an `UnboxedScalar` argument into a `Mixed` callee parameter used at an internal `Apply`
    slot expecting `HeapRc` violates boundary validity when the parameter narrowing guard is omitted. -/
theorem cex_omit_guard_param_narrowing_callee_mismatch :
    allSlotsValid cexEnv [cexCalleeApplySlot] = true ∧
    reprCompat (cexEnv 3) (cexEnv 4) = true ∧
    narrowsRepr (cexEnv 3) (cexEnv 4) = true ∧
    leafInlineGuard cexEnv 3 4 0 0 = false ∧
    checkAllSlots cexEnv (inlineLeafSlots [(3, 4)] 0 0 [] [cexCalleeApplySlot]) =
      .error {
        slot := { kind := .applyArg, slotIdx := 0, outerVal := 4, innerVal := 1 },
        outer := .unboxedScalar,
        inner := .heapRc
      } :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Counterexample 4 (`Mixed -> NichedPtr` vs `HeapRc` at `Gamma` result):
    Narrowing `Mixed` to `NichedPtr` against a `HeapRc` boundary also triggers `BoundaryReprMismatch`. -/
theorem cex_omit_guard_niched_ptr_mismatch :
    allSlotsValid cexEnv [cexGammaSlot] = true ∧
    narrowsRepr (cexEnv 0) (cexEnv 5) = true ∧
    leafInlineGuard cexEnv 3 3 0 5 = false ∧
    checkAllSlots cexEnv (inlineLeafSlots [(3, 3)] 0 5 [cexGammaSlot] []) =
      .error {
        slot := { kind := .gammaResult, slotIdx := 0, outerVal := 1, innerVal := 5 },
        outer := .heapRc,
        inner := .nichedPtr
      } :=
  ⟨rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- Section 6: Explicit Zero-Trust `#print axioms` Guards (1:1 Coverage)
-- ============================================================================

/-- info: 'ZedVerify.LeafInlineReprSound.repr_le_refl' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.repr_le_refl

/-- info: 'ZedVerify.LeafInlineReprSound.repr_le_antisymm' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.repr_le_antisymm

/-- info: 'ZedVerify.LeafInlineReprSound.repr_le_trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.repr_le_trans

/-- info: 'ZedVerify.LeafInlineReprSound.repr_le_mixed_top' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.repr_le_mixed_top

/-- info: 'ZedVerify.LeafInlineReprSound.repr_join_lub' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.repr_join_lub

/-- info: 'ZedVerify.LeafInlineReprSound.repr_join_algebra' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.repr_join_algebra

/-- info: 'ZedVerify.LeafInlineReprSound.not_narrows_iff_repr_le' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.not_narrows_iff_repr_le

/-- info: 'ZedVerify.LeafInlineReprSound.narrows_refl' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.narrows_refl

/-- info: 'ZedVerify.LeafInlineReprSound.not_narrows_trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.not_narrows_trans

/-- info: 'ZedVerify.LeafInlineReprSound.widening_to_mixed_never_narrows' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.widening_to_mixed_never_narrows

/-- info: 'ZedVerify.LeafInlineReprSound.repr_compat_laws' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.repr_compat_laws

/-- info: 'ZedVerify.LeafInlineReprSound.repr_compat_preserve_left' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.repr_compat_preserve_left

/-- info: 'ZedVerify.LeafInlineReprSound.repr_compat_preserve_right' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.repr_compat_preserve_right

/-- info: 'ZedVerify.LeafInlineReprSound.repr_compat_preserve_both' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.repr_compat_preserve_both

/-- info: 'ZedVerify.LeafInlineReprSound.not_narrows_iff_universal_compat_preservation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.not_narrows_iff_universal_compat_preservation

/-- info: 'ZedVerify.LeafInlineReprSound.check_slot_ok_iff_valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.check_slot_ok_iff_valid

/-- info: 'ZedVerify.LeafInlineReprSound.check_all_slots_ok_iff_valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.check_all_slots_ok_iff_valid

/-- info: 'ZedVerify.LeafInlineReprSound.subst_slot_preserves_valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.subst_slot_preserves_valid

/-- info: 'ZedVerify.LeafInlineReprSound.subst_slots_preserves_all_valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.subst_slots_preserves_all_valid

/-- info: 'ZedVerify.LeafInlineReprSound.compose_subst_non_narrowing' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.compose_subst_non_narrowing

/-- info: 'ZedVerify.LeafInlineReprSound.single_subst_non_narrowing' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.single_subst_non_narrowing

/-- info: 'ZedVerify.LeafInlineReprSound.build_vmap_non_narrowing' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.build_vmap_non_narrowing

/-- info: 'ZedVerify.LeafInlineReprSound.all_slots_valid_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.all_slots_valid_append

/-- info: 'ZedVerify.LeafInlineReprSound.leaf_inline_multi_no_mismatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.leaf_inline_multi_no_mismatch

/-- info: 'ZedVerify.LeafInlineReprSound.leaf_inline_single_no_mismatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.leaf_inline_single_no_mismatch

/-- info: 'ZedVerify.LeafInlineReprSound.widening_to_mixed_always_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.widening_to_mixed_always_sound

/-- info: 'ZedVerify.LeafInlineReprSound.widening_slot_to_mixed_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.widening_slot_to_mixed_sound

/-- info: 'ZedVerify.LeafInlineReprSound.cex_omit_guard_return_narrowing_gamma_mismatch' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.cex_omit_guard_return_narrowing_gamma_mismatch

/-- info: 'ZedVerify.LeafInlineReprSound.cex_omit_guard_theta_backedge_mismatch' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.cex_omit_guard_theta_backedge_mismatch

/-- info: 'ZedVerify.LeafInlineReprSound.cex_omit_guard_param_narrowing_callee_mismatch' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.cex_omit_guard_param_narrowing_callee_mismatch

/-- info: 'ZedVerify.LeafInlineReprSound.cex_omit_guard_niched_ptr_mismatch' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.LeafInlineReprSound.cex_omit_guard_niched_ptr_mismatch

end ZedVerify.LeafInlineReprSound
