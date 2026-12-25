/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Map[k] #outOfBounds / #notFound Static Match Preservation in v4_atom_tag_static

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/MapIndexOutOfBoundsMatchSound.lean
  Grounded in:
    - zed/selfhost/stage1_driver/s1_types.zed (`S1Type`, `atom_tag_id`, `s1_union_members_env`, `s1_union_merge`)
    - zed/selfhost/stage1_driver/lower_surface.zed (`lower_map_index` -> `s1_map_index_get`, static `V | #notFound`)
    - zed/selfhost/stage1_driver/lower_rt.zed (`Map.get` -> `s1_map_get`, static `V | #notFound`)
    - zed/selfhost/stage1_driver/lower_display.zed (contiguous literal-int display maps marked with aux bit 4)
    - zed/selfhost/stage1_driver/rt_shim.c (`s1_map_get`, `s1_map_index_get` aux & 4u -> oob_tag vs nf_tag)
    - zed/selfhost/stage1_driver/lower_match.zed (`step_match_arm`, static atom-tag classification)
    - zed/selfhost/stage1_driver/lower_pat.zed & lower_match_util.zed (`#outOfBounds`/`#notFound` handling)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering:

    Part 1 — Atom Identifiers, Positive Discriminator Tags (`atomTagId`), and the
             `{#outOfBounds, #notFound}` Dynamic Equivalence Class
    Part 2 — `S1Type` Static Type Model, Alias Expansion, Union Flattening, and Union Merge
    Part 3 — Runtime `S1Word` & `RuntimeMap` Semantics: `Map[k]` (`s1_map_index_get`) vs
             `Map.get(k)` (`s1_map_get`)
    Part 4 — Runtime-to-Static Inhabitance Relation (`WordInhabitsS1Type`) and Soundness
             of `Map[k]` / `Map.get(k)` Typing
    Part 5 — Static Atom-Tag Classifier `v4_atom_tag_static` and Soundness / Non-Elision
             Theorems (Including Narrowed Unions and Unrelated-Atom Precision)
    Part 6 — Multi-Arm Match Lowering (`optMatchArms`) and End-to-End Semantic Equivalence
    Part 7 — Constructive Negative-Control Counterexamples Proving Strict Necessity of the
             `{#outOfBounds, #notFound}` Equivalence Class
    Part 8 — Executable Kernel Witnesses (`decide`), Master Soundness Theorem, and
             Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/MapIndexOutOfBoundsMatchSound.lean
-/

namespace ZedVerify.MapIndexOutOfBoundsMatchSound

/-! ============================================================================
    Part 1: Atom Identifiers, Positive Discriminator Tags, and the
            `{#outOfBounds, #notFound}` Dynamic Equivalence Class
    ============================================================================ -/

/-- Runtime 64-bit discriminator tag identifier (`0` is reserved for single-non-atom). -/
abbrev TagId := Nat

/-- Interned atom identifier covering Zed's built-in failure atoms and user atoms. -/
inductive AtomName where
  | outOfBounds : AtomName
  | notFound    : AtomName
  | none        : AtomName
  | empty       : AtomName
  | divByZero   : AtomName
  | notFinite   : AtomName
  | other (id : Nat) : AtomName
  deriving DecidableEq, Repr

/-- Canonical injective encoding of `AtomName` into `Nat`. -/
def atomCode : AtomName → Nat
  | .outOfBounds => 0
  | .notFound    => 1
  | .none        => 2
  | .empty       => 3
  | .divByZero   => 4
  | .notFinite   => 5
  | .other id    => 6 + id

theorem atomCode_injective : ∀ {a b : AtomName}, atomCode a = atomCode b → a = b := by
  intro a b h
  cases a <;> cases b <;> simp [atomCode] at h ⊢ <;> omega

/-- Deterministic positive odd discriminator tag for an atom (`atom_tag_id` in `s1_types.zed`).
    Tag `0` is strictly reserved for non-atom values inside unions (`T | #notFound`). -/
def atomTagId (a : AtomName) : TagId := 2 * atomCode a + 1

theorem atomTagId_pos (a : AtomName) : atomTagId a > 0 :=
  Nat.succ_pos (2 * atomCode a)

theorem atomTagId_ne_zero (a : AtomName) : atomTagId a ≠ 0 :=
  Nat.succ_ne_zero (2 * atomCode a)

theorem atomTagId_injective : ∀ {a b : AtomName}, atomTagId a = atomTagId b → a = b := by
  intro a b h
  have h1 : 2 * atomCode a + 1 = 2 * atomCode b + 1 := h
  have hc : atomCode a = atomCode b := by omega
  exact atomCode_injective hc

theorem atomTagId_oob_ne_nf : atomTagId .outOfBounds ≠ atomTagId .notFound := by
  intro h
  have heq := atomTagId_injective h
  cases heq

/-- Predicate identifying the two container-lookup miss atoms `{#outOfBounds, #notFound}`. -/
def isLookupMissAtom : AtomName → Bool
  | .outOfBounds => true
  | .notFound    => true
  | _            => false

/-- Dynamic equivalence relation on atom names that merges `{#outOfBounds, #notFound}`
    into a single equivalence class while keeping all other atoms singleton classes. -/
def lookupMissEquiv (a b : AtomName) : Bool :=
  (a == b) || (isLookupMissAtom a && isLookupMissAtom b)

theorem lookupMissEquiv_refl (a : AtomName) : lookupMissEquiv a a = true := by
  simp [lookupMissEquiv]

theorem lookupMissEquiv_symm (a b : AtomName) :
    lookupMissEquiv a b = lookupMissEquiv b a := by
  unfold lookupMissEquiv
  have hbeq : (a == b) = (b == a) := by
    cases h1 : (a == b) with
    | true =>
        have heq : a = b := beq_iff_eq.mp h1
        subst heq
        simp
    | false =>
        cases h2 : (b == a) with
        | false => rfl
        | true =>
            have heq : b = a := beq_iff_eq.mp h2
            subst heq
            simp at h1
  rw [hbeq, Bool.and_comm]

theorem lookupMissEquiv_trans (a b c : AtomName)
    (hab : lookupMissEquiv a b = true) (hbc : lookupMissEquiv b c = true) :
    lookupMissEquiv a c = true := by
  cases a <;> cases b <;> cases c <;> simp [lookupMissEquiv, isLookupMissAtom] at hab hbc ⊢
  omega

theorem lookupMissEquiv_oob_nf : lookupMissEquiv .outOfBounds .notFound = true := rfl

theorem lookupMissEquiv_nf_oob : lookupMissEquiv .notFound .outOfBounds = true := rfl

theorem lookupMissEquiv_non_miss (a b : AtomName) (ha : isLookupMissAtom a = false) :
    lookupMissEquiv a b = (a == b) := by
  simp [lookupMissEquiv, ha]

theorem lookupMissEquiv_class_exact (a b : AtomName)
    (ha : isLookupMissAtom a = true) :
    lookupMissEquiv a b = true ↔ b = .outOfBounds ∨ b = .notFound := by
  cases a <;> cases b <;> simp [lookupMissEquiv, isLookupMissAtom] at ha ⊢

/-! ============================================================================
    Part 2: `S1Type` Static Type Model, Alias Expansion, and Union Members
    ============================================================================ -/

/-- Static compile-time type mirroring `S1Type` in `zed/selfhost/stage1_driver/s1_types.zed`. -/
inductive S1Type where
  | tInt      : S1Type
  | tF64      : S1Type
  | tBool     : S1Type
  | tStr      : S1Type
  | tBytes    : S1Type
  | tUnit     : S1Type
  | tStruct   (id : Nat) : S1Type
  | tArray    (elem : S1Type) : S1Type
  | tMap      (key : S1Type) (val : S1Type) : S1Type
  | tSet      (elem : S1Type) : S1Type
  | tAtom     (name : AtomName) : S1Type
  | tAtomVal  (name : AtomName) (payload : S1Type) : S1Type
  | tUnion    (members : List S1Type) : S1Type
  | tAlias    (id : Nat) : S1Type
  | tVoid     : S1Type
  | tAny      : S1Type
  deriving Repr

/-- Alias environment mapping `#alias(id)` to its target `S1Type`. -/
abbrev AliasEnv := Nat → Option S1Type

/-- Empty alias environment. -/
def emptyAliasEnv : AliasEnv := fun _ => none

/-- Fuel-bounded iterative alias expansion mirroring `s1_expand_alias`. -/
def expandAlias : Nat → AliasEnv → S1Type → S1Type
  | 0, _, ty => ty
  | fuel + 1, env, .tAlias id =>
      match env id with
      | some nxt => expandAlias fuel env nxt
      | none     => .tAlias id
  | _, _, ty => ty

/-- Flattens a type into its union member list, expanding outer `#alias` references,
    mirroring `s1_union_members_env` in `s1_types.zed`. -/
def s1UnionMembers : Nat → AliasEnv → S1Type → List S1Type
  | 0, _, ty => [ty]
  | fuel + 1, env, ty =>
      match expandAlias (fuel + 1) env ty with
      | .tUnion ms => ms.flatMap (s1UnionMembers fuel env)
      | other      => [other]

/-- Returns `true` iff `ty` uses the 2-word tagged representation (`s1_type_is_tagged`). -/
def s1TypeIsTagged : S1Type → Bool
  | .tAtom _      => true
  | .tAtomVal _ _ => true
  | .tAlias _     => true
  | .tUnion ms    => ms.length > 1
  | _             => false

/-- Merges two `S1Type` values into a flattened union (`s1_union_merge` in `s1_types.zed`). -/
def s1UnionMerge (a b : S1Type) : S1Type :=
  match a, b with
  | .tUnion ma, .tUnion mb => .tUnion (ma ++ mb)
  | .tUnion ma, other      => .tUnion (ma ++ [other])
  | other, .tUnion mb      => .tUnion (other :: mb)
  | x, y                   => .tUnion [x, y]

theorem expandAlias_union (fuel : Nat) (env : AliasEnv) (ms : List S1Type) :
    expandAlias (fuel + 1) env (.tUnion ms) = .tUnion ms := rfl

theorem expandAlias_atom (fuel : Nat) (env : AliasEnv) (a : AtomName) :
    expandAlias (fuel + 1) env (.tAtom a) = .tAtom a := rfl

theorem s1UnionMembers_atom (fuel : Nat) (env : AliasEnv) (a : AtomName) :
    s1UnionMembers (fuel + 1) env (.tAtom a) = [.tAtom a] := rfl

theorem s1UnionMembers_union (fuel : Nat) (env : AliasEnv) (ms : List S1Type) :
    s1UnionMembers (fuel + 1) env (.tUnion ms) = ms.flatMap (s1UnionMembers fuel env) := rfl

theorem mem_s1UnionMembers_merge_right_atom (fuel : Nat) (env : AliasEnv)
    (vty : S1Type) (a : AtomName) :
    S1Type.tAtom a ∈ s1UnionMembers (fuel + 2) env (s1UnionMerge vty (.tAtom a)) := by
  cases vty with
  | tUnion ms =>
      simp only [s1UnionMerge, s1UnionMembers_union, List.mem_flatMap]
      refine ⟨.tAtom a, ?_, ?_⟩
      · exact List.mem_append_right ms (List.mem_cons_self ..)
      · simp [s1UnionMembers_atom]
  | _ =>
      simp only [s1UnionMerge, s1UnionMembers_union, List.mem_flatMap]
      refine ⟨.tAtom a, ?_, ?_⟩
      · simp
      · simp [s1UnionMembers_atom]

/-- Predicate: `ty` is a concrete non-atom, non-alias, non-union scalar/container value type
    whose runtime hit word has discriminator tag `0`. -/
def isPlainNonAtomType : S1Type → Bool
  | .tInt      => true
  | .tF64      => true
  | .tBool     => true
  | .tStr      => true
  | .tBytes    => true
  | .tUnit     => true
  | .tStruct _ => true
  | .tArray _  => true
  | .tMap _ _  => true
  | .tSet _    => true
  | .tVoid     => true
  | _          => false

theorem s1UnionMembers_plain (fuel : Nat) (env : AliasEnv) (vty : S1Type)
    (h : isPlainNonAtomType vty = true) :
    s1UnionMembers (fuel + 1) env vty = [vty] := by
  cases vty <;> simp [isPlainNonAtomType] at h <;> rfl

theorem mem_s1UnionMembers_merge_left_plain (fuel : Nat) (env : AliasEnv)
    (vty : S1Type) (hv : isPlainNonAtomType vty = true) (a : AtomName) :
    vty ∈ s1UnionMembers (fuel + 2) env (s1UnionMerge vty (.tAtom a)) := by
  cases vty <;> simp [isPlainNonAtomType] at hv <;>
    simp [s1UnionMerge, s1UnionMembers, expandAlias]

/-! ============================================================================
    Part 3: Runtime `S1Word` & `RuntimeMap` Semantics (`Map[k]` vs `Map.get(k)`)
    ============================================================================ -/

/-- Two-word runtime tagged value mirroring `typedef struct { int64_t tag; int64_t val; } S1Word;`
    in `zed/selfhost/stage1_driver/rt_shim.c`. -/
structure S1Word where
  tag     : TagId
  payload : Nat
  deriving DecidableEq, Repr

/-- Runtime persistent map representation mirroring `S1MapNode` in `rt_shim.c`.
    `isDisplayOob = true` models a non-null root with `(s1_hdr_aux(s1_chdr(root)) & 4u) != 0u`,
    set exclusively for contiguous literal-integer display maps (`lower_display.zed:264`). -/
structure RuntimeMap where
  entries      : List (Nat × Nat)
  isDisplayOob : Bool
  deriving DecidableEq, Repr

/-- Key lookup in `RuntimeMap`. -/
def mapLookup : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (k', v) :: rest, k => if k == k' then some v else mapLookup rest k

/-- Models `s1_map_get(m_ptr, k, kkind, nf_tag)` in `rt_shim.c:6759`. -/
def s1MapGet (m : RuntimeMap) (k : Nat) (nfTag : TagId) : S1Word :=
  match mapLookup m.entries k with
  | some v => { tag := 0, payload := v }
  | none   => { tag := nfTag, payload := 0 }

/-- Models `s1_map_index_get(m_ptr, k, kkind, oob_tag, nf_tag)` in `rt_shim.c:6813`:
    `miss_tag = (root != NULL && (aux & 4u) != 0u) ? oob_tag : nf_tag`. -/
def s1MapIndexGet (m : RuntimeMap) (k : Nat) (oobTag nfTag : TagId) : S1Word :=
  let missTag := if m.isDisplayOob then oobTag else nfTag
  s1MapGet m k missTag

/-- Runtime evaluation of `m.get(k)` (`lower_rt.zed:324-326`). -/
def evalMapDotGet (m : RuntimeMap) (k : Nat) : S1Word :=
  s1MapGet m k (atomTagId .notFound)

/-- Runtime evaluation of `m[k]` (`lower_surface.zed:138-145`). -/
def evalMapIndex (m : RuntimeMap) (k : Nat) : S1Word :=
  s1MapIndexGet m k (atomTagId .outOfBounds) (atomTagId .notFound)

/-- Static `S1Type` assigned by `stage1_driver` to `Map(K, V).get(k)` (`lower_rt.zed:330`). -/
def mapDotGetStaticTy (vty : S1Type) : S1Type :=
  s1UnionMerge vty (.tAtom .notFound)

/-- Static `S1Type` assigned by `stage1_driver` to `Map(K, V)[k]` (`lower_surface.zed:149`).
    Note that the static type is `V | #notFound` even though `s1_map_index_get` dynamically
    emits `atomTagId .outOfBounds` when `m.isDisplayOob = true`. -/
def mapIndexStaticTy (vty : S1Type) : S1Type :=
  s1UnionMerge vty (.tAtom .notFound)

theorem evalMapDotGet_hit (m : RuntimeMap) (k v : Nat)
    (h : mapLookup m.entries k = some v) :
    evalMapDotGet m k = { tag := 0, payload := v } := by
  simp [evalMapDotGet, s1MapGet, h]

theorem evalMapDotGet_miss (m : RuntimeMap) (k : Nat)
    (h : mapLookup m.entries k = none) :
    evalMapDotGet m k = { tag := atomTagId .notFound, payload := 0 } := by
  simp [evalMapDotGet, s1MapGet, h]

theorem evalMapDotGet_never_oob (m : RuntimeMap) (k : Nat) :
    (evalMapDotGet m k).tag ≠ atomTagId .outOfBounds := by
  unfold evalMapDotGet s1MapGet
  cases mapLookup m.entries k with
  | some v =>
      exact Ne.symm (atomTagId_ne_zero .outOfBounds)
  | none =>
      exact Ne.symm atomTagId_oob_ne_nf

theorem evalMapIndex_hit (m : RuntimeMap) (k v : Nat)
    (h : mapLookup m.entries k = some v) :
    evalMapIndex m k = { tag := 0, payload := v } := by
  simp [evalMapIndex, s1MapIndexGet, s1MapGet, h]

theorem evalMapIndex_miss_display_oob (m : RuntimeMap) (k : Nat)
    (hoob : m.isDisplayOob = true) (hmiss : mapLookup m.entries k = none) :
    evalMapIndex m k = { tag := atomTagId .outOfBounds, payload := 0 } := by
  simp [evalMapIndex, s1MapIndexGet, s1MapGet, hoob, hmiss]

theorem evalMapIndex_miss_regular_nf (m : RuntimeMap) (k : Nat)
    (hreg : m.isDisplayOob = false) (hmiss : mapLookup m.entries k = none) :
    evalMapIndex m k = { tag := atomTagId .notFound, payload := 0 } := by
  simp [evalMapIndex, s1MapIndexGet, s1MapGet, hreg, hmiss]

theorem evalMapIndex_miss_tag_in_equiv_class (m : RuntimeMap) (k : Nat)
    (hmiss : mapLookup m.entries k = none) :
    (evalMapIndex m k).tag = atomTagId .outOfBounds ∨
    (evalMapIndex m k).tag = atomTagId .notFound := by
  cases hoob : m.isDisplayOob with
  | true  => exact Or.inl (by simp [evalMapIndex_miss_display_oob m k hoob hmiss])
  | false => exact Or.inr (by simp [evalMapIndex_miss_regular_nf m k hoob hmiss])

/-! ============================================================================
    Part 4: Runtime-to-Static Inhabitance Relation (`WordInhabitsS1Type`)
    ============================================================================ -/

/-- Specifies which runtime discriminator tags a single flattened `S1Type` union member
    can dynamically produce.
    Crucially, a bare `#atom(a)` member admits any tag `atomTagId b` in the dynamic
    `lookupMissEquiv` equivalence class of `a` (so `#notFound` admits both `#notFound`
    and `#outOfBounds` dynamically). -/
def memberAllowsTag : S1Type → TagId → Prop
  | .tAtom a, tag      => ∃ b : AtomName, lookupMissEquiv a b = true ∧ tag = atomTagId b
  | .tAtomVal a _, tag => tag = atomTagId a
  | .tAny, _           => True
  | .tUnion _, _       => True
  | .tAlias _, _       => True
  | _, tag             => ∀ a : AtomName, tag ≠ atomTagId a

/-- A runtime `S1Word` inhabits static type `ty` iff at least one flattened union member
    of `ty` allows `w.tag`. -/
def WordInhabitsS1Type (fuel : Nat) (env : AliasEnv) (w : S1Word) (ty : S1Type) : Prop :=
  ∃ m ∈ s1UnionMembers fuel env ty, memberAllowsTag m w.tag

theorem memberAllowsTag_plain_zero (vty : S1Type) (h : isPlainNonAtomType vty = true) :
    memberAllowsTag vty 0 := by
  cases vty <;> simp [isPlainNonAtomType] at h
  all_goals (intro a; exact Ne.symm (atomTagId_ne_zero a))

theorem memberAllowsTag_notFound_allows_oob :
    memberAllowsTag (.tAtom .notFound) (atomTagId .outOfBounds) :=
  ⟨.outOfBounds, lookupMissEquiv_nf_oob, rfl⟩

theorem memberAllowsTag_notFound_allows_nf :
    memberAllowsTag (.tAtom .notFound) (atomTagId .notFound) :=
  ⟨.notFound, lookupMissEquiv_refl .notFound, rfl⟩

/-- `Map.get(k)` always produces a runtime `S1Word` inhabiting its static type `V | #notFound`. -/
theorem evalMapDotGet_inhabits_staticTy (fuel : Nat) (env : AliasEnv)
    (vty : S1Type) (hv : isPlainNonAtomType vty = true)
    (m : RuntimeMap) (k : Nat) :
    WordInhabitsS1Type (fuel + 2) env (evalMapDotGet m k) (mapDotGetStaticTy vty) := by
  cases hlu : mapLookup m.entries k with
  | some v =>
      rw [evalMapDotGet_hit m k v hlu]
      exact ⟨vty, mem_s1UnionMembers_merge_left_plain fuel env vty hv .notFound,
             memberAllowsTag_plain_zero vty hv⟩
  | none =>
      rw [evalMapDotGet_miss m k hlu]
      exact ⟨.tAtom .notFound, mem_s1UnionMembers_merge_right_atom fuel env vty .notFound,
             memberAllowsTag_notFound_allows_nf⟩

/-- `Map[k]` ALWAYS produces a runtime `S1Word` inhabiting its static type `V | #notFound`,
    including when `m.isDisplayOob = true` returns `#outOfBounds` dynamically. -/
theorem evalMapIndex_inhabits_staticTy (fuel : Nat) (env : AliasEnv)
    (vty : S1Type) (hv : isPlainNonAtomType vty = true)
    (m : RuntimeMap) (k : Nat) :
    WordInhabitsS1Type (fuel + 2) env (evalMapIndex m k) (mapIndexStaticTy vty) := by
  cases hlu : mapLookup m.entries k with
  | some v =>
      rw [evalMapIndex_hit m k v hlu]
      exact ⟨vty, mem_s1UnionMembers_merge_left_plain fuel env vty hv .notFound,
             memberAllowsTag_plain_zero vty hv⟩
  | none =>
      cases hoob : m.isDisplayOob with
      | true =>
          rw [evalMapIndex_miss_display_oob m k hoob hlu]
          exact ⟨.tAtom .notFound, mem_s1UnionMembers_merge_right_atom fuel env vty .notFound,
                 memberAllowsTag_notFound_allows_oob⟩
      | false =>
          rw [evalMapIndex_miss_regular_nf m k hoob hlu]
          exact ⟨.tAtom .notFound, mem_s1UnionMembers_merge_right_atom fuel env vty .notFound,
                 memberAllowsTag_notFound_allows_nf⟩

/-! ============================================================================
    Part 5: Static Atom-Tag Classifier `v4_atom_tag_static` and Non-Elision Proofs
    ============================================================================ -/

/-- Three-valued static classification for an `#atom(patAtom)` match arm against
    a scrutinee of static type `scrutTy`. -/
inductive StaticTagOutcome where
  | alwaysMatch : StaticTagOutcome
  | alwaysMiss  : StaticTagOutcome
  | dynamic     : StaticTagOutcome
  deriving DecidableEq, Repr

/-- Returns `true` iff union member `m` can dynamically produce `atomTagId patAtom`
    under the `{#outOfBounds, #notFound}` dynamic equivalence class. -/
def memberCouldMatchAtom (m : S1Type) (patAtom : AtomName) : Bool :=
  match m with
  | .tAtom a      => lookupMissEquiv a patAtom
  | .tAtomVal a _ => a == patAtom
  | .tAny         => true
  | .tUnion _     => true
  | .tAlias _     => true
  | _             => false

/-- Returns `true` iff every runtime inhabitant of union member `m` is guaranteed
    to carry `atomTagId patAtom`.
    For lookup-miss atoms (`#outOfBounds`, `#notFound`), this is `false` because
    either member of the equivalence class can appear dynamically. -/
def memberMustMatchAtom (m : S1Type) (patAtom : AtomName) : Bool :=
  match m with
  | .tAtom a      => (a == patAtom) && !(isLookupMissAtom a)
  | .tAtomVal a _ => a == patAtom
  | _             => false

/-- Static atom-tag classifier treating `{#outOfBounds, #notFound}` as a dynamic
    equivalence class. -/
def v4_atom_tag_static (fuel : Nat) (env : AliasEnv)
    (scrutTy : S1Type) (patAtom : AtomName) : StaticTagOutcome :=
  let ms := s1UnionMembers fuel env scrutTy
  if ms.isEmpty then
    .dynamic
  else if ms.all (fun m => memberMustMatchAtom m patAtom) then
    .alwaysMatch
  else if ms.any (fun m => memberCouldMatchAtom m patAtom) then
    .dynamic
  else
    .alwaysMiss

theorem memberAllowsTag_implies_couldMatch (m : S1Type) (patAtom : AtomName)
    (hallow : memberAllowsTag m (atomTagId patAtom)) :
    memberCouldMatchAtom m patAtom = true := by
  cases m with
  | tAtom a =>
      rcases hallow with ⟨b, heq, htag⟩
      have hba : patAtom = b := atomTagId_injective htag
      subst hba
      exact heq
  | tAtomVal a p =>
      have hpa : patAtom = a := atomTagId_injective hallow
      subst hpa
      simp [memberCouldMatchAtom]
  | tAny => rfl
  | tUnion _ => rfl
  | tAlias _ => rfl
  | tInt => exact absurd rfl (hallow patAtom)
  | tF64 => exact absurd rfl (hallow patAtom)
  | tBool => exact absurd rfl (hallow patAtom)
  | tStr => exact absurd rfl (hallow patAtom)
  | tBytes => exact absurd rfl (hallow patAtom)
  | tUnit => exact absurd rfl (hallow patAtom)
  | tStruct _ => exact absurd rfl (hallow patAtom)
  | tArray _ => exact absurd rfl (hallow patAtom)
  | tMap _ _ => exact absurd rfl (hallow patAtom)
  | tSet _ => exact absurd rfl (hallow patAtom)
  | tVoid => exact absurd rfl (hallow patAtom)

theorem memberMustMatch_implies_tag_eq (m : S1Type) (patAtom : AtomName) (tag : TagId)
    (hmust : memberMustMatchAtom m patAtom = true)
    (hallow : memberAllowsTag m tag) :
    tag = atomTagId patAtom := by
  cases m with
  | tAtom a =>
      simp only [memberMustMatchAtom, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hmust
      rcases hmust with ⟨rfl, hnotmiss⟩
      rcases hallow with ⟨b, heq, htag⟩
      rw [lookupMissEquiv_non_miss a b hnotmiss, beq_iff_eq] at heq
      subst heq
      exact htag
  | tAtomVal a p =>
      simp only [memberMustMatchAtom, beq_iff_eq] at hmust
      subst hmust
      exact hallow
  | _ =>
      simp [memberMustMatchAtom] at hmust

/-- Soundness of `.alwaysMiss`: if `v4_atom_tag_static` classifies `patAtom` as dead,
    no runtime inhabitant of `scrutTy` can ever have `w.tag = atomTagId patAtom`. -/
theorem v4_atom_tag_static_alwaysMiss_sound (fuel : Nat) (env : AliasEnv)
    (scrutTy : S1Type) (patAtom : AtomName) (w : S1Word)
    (hinh : WordInhabitsS1Type fuel env w scrutTy)
    (hmiss : v4_atom_tag_static fuel env scrutTy patAtom = .alwaysMiss) :
    w.tag ≠ atomTagId patAtom := by
  intro htag
  unfold v4_atom_tag_static at hmiss
  dsimp only at hmiss
  split at hmiss
  · cases hmiss
  · split at hmiss
    · cases hmiss
    · split at hmiss
      · cases hmiss
      · rename_i _ _ hany
        rcases hinh with ⟨m, hm, hallow⟩
        rw [htag] at hallow
        have hcould := memberAllowsTag_implies_couldMatch m patAtom hallow
        have hex : (s1UnionMembers fuel env scrutTy).any (fun x => memberCouldMatchAtom x patAtom) = true :=
          List.any_eq_true.mpr ⟨m, hm, hcould⟩
        exact hany hex

/-- Soundness of `.alwaysMatch`: if `v4_atom_tag_static` classifies `patAtom` as guaranteed,
    every runtime inhabitant of `scrutTy` has `w.tag = atomTagId patAtom`. -/
theorem v4_atom_tag_static_alwaysMatch_sound (fuel : Nat) (env : AliasEnv)
    (scrutTy : S1Type) (patAtom : AtomName) (w : S1Word)
    (hinh : WordInhabitsS1Type fuel env w scrutTy)
    (hmatch : v4_atom_tag_static fuel env scrutTy patAtom = .alwaysMatch) :
    w.tag = atomTagId patAtom := by
  unfold v4_atom_tag_static at hmatch
  dsimp only at hmatch
  split at hmatch
  · cases hmatch
  · split at hmatch
    · rename_i _ hall
      rcases hinh with ⟨m, hm, hallow⟩
      have hmust : memberMustMatchAtom m patAtom = true :=
        List.all_eq_true.mp hall m hm
      exact memberMustMatch_implies_tag_eq m patAtom w.tag hmust hallow
    · split at hmatch <;> cases hmatch

/-- Contrapositive (No Reachable Arm Ever Elided): if any runtime inhabitant `w` of
    `scrutTy` carries `atomTagId patAtom`, `v4_atom_tag_static` NEVER returns `.alwaysMiss`. -/
theorem v4_atom_tag_static_reachable_never_elided (fuel : Nat) (env : AliasEnv)
    (scrutTy : S1Type) (patAtom : AtomName) (w : S1Word)
    (hinh : WordInhabitsS1Type fuel env w scrutTy)
    (htag : w.tag = atomTagId patAtom) :
    v4_atom_tag_static fuel env scrutTy patAtom ≠ .alwaysMiss := by
  intro hmiss
  exact v4_atom_tag_static_alwaysMiss_sound fuel env scrutTy patAtom w hinh hmiss htag

/-- Direct theorem for `Map[k]` static type `V | #notFound`: `#outOfBounds` is ALWAYS
    classified as `.dynamic` (never `.alwaysMiss` / never elided). -/
theorem v4_atom_tag_static_map_index_oob_dynamic (fuel : Nat) (env : AliasEnv)
    (vty : S1Type) :
    v4_atom_tag_static (fuel + 2) env (mapIndexStaticTy vty) .outOfBounds = .dynamic := by
  unfold v4_atom_tag_static mapIndexStaticTy
  have hmem : S1Type.tAtom .notFound ∈ s1UnionMembers (fuel + 2) env (s1UnionMerge vty (.tAtom .notFound)) :=
    mem_s1UnionMembers_merge_right_atom fuel env vty .notFound
  have hne : (s1UnionMembers (fuel + 2) env (s1UnionMerge vty (.tAtom .notFound))).isEmpty = false := by
    cases h : s1UnionMembers (fuel + 2) env (s1UnionMerge vty (.tAtom .notFound)) with
    | nil => rw [h] at hmem; cases hmem
    | cons _ _ => rfl
  have hnotall : (s1UnionMembers (fuel + 2) env (s1UnionMerge vty (.tAtom .notFound))).all
      (fun m => memberMustMatchAtom m .outOfBounds) = false := by
    cases hall : (s1UnionMembers (fuel + 2) env (s1UnionMerge vty (.tAtom .notFound))).all
        (fun m => memberMustMatchAtom m .outOfBounds) with
    | false => rfl
    | true =>
        have hbad := List.all_eq_true.mp hall (.tAtom .notFound) hmem
        simp [memberMustMatchAtom] at hbad
  have hany : (s1UnionMembers (fuel + 2) env (s1UnionMerge vty (.tAtom .notFound))).any
      (fun m => memberCouldMatchAtom m .outOfBounds) = true :=
    List.any_eq_true.mpr ⟨.tAtom .notFound, hmem, lookupMissEquiv_nf_oob⟩
  simp [hne, hnotall, hany]

/-- Direct theorem for `Map[k]` static type `V | #notFound`: `#notFound` is also
    classified as `.dynamic` (neither elided nor unsoundly folded to `.alwaysMatch`). -/
theorem v4_atom_tag_static_map_index_nf_dynamic (fuel : Nat) (env : AliasEnv)
    (vty : S1Type) :
    v4_atom_tag_static (fuel + 2) env (mapIndexStaticTy vty) .notFound = .dynamic := by
  unfold v4_atom_tag_static mapIndexStaticTy
  have hmem : S1Type.tAtom .notFound ∈ s1UnionMembers (fuel + 2) env (s1UnionMerge vty (.tAtom .notFound)) :=
    mem_s1UnionMembers_merge_right_atom fuel env vty .notFound
  have hne : (s1UnionMembers (fuel + 2) env (s1UnionMerge vty (.tAtom .notFound))).isEmpty = false := by
    cases h : s1UnionMembers (fuel + 2) env (s1UnionMerge vty (.tAtom .notFound)) with
    | nil => rw [h] at hmem; cases hmem
    | cons _ _ => rfl
  have hnotall : (s1UnionMembers (fuel + 2) env (s1UnionMerge vty (.tAtom .notFound))).all
      (fun m => memberMustMatchAtom m .notFound) = false := by
    cases hall : (s1UnionMembers (fuel + 2) env (s1UnionMerge vty (.tAtom .notFound))).all
        (fun m => memberMustMatchAtom m .notFound) with
    | false => rfl
    | true =>
        have hbad := List.all_eq_true.mp hall (.tAtom .notFound) hmem
        simp [memberMustMatchAtom, isLookupMissAtom] at hbad
  have hany : (s1UnionMembers (fuel + 2) env (s1UnionMerge vty (.tAtom .notFound))).any
      (fun m => memberCouldMatchAtom m .notFound) = true :=
    List.any_eq_true.mpr ⟨.tAtom .notFound, hmem, lookupMissEquiv_refl .notFound⟩
  simp [hne, hnotall, hany]

/-- Even after union narrowing strips `V` leaving bare `.tAtom .notFound`,
    `v4_atom_tag_static` still classifies both `#outOfBounds` and `#notFound` as `.dynamic`. -/
theorem v4_atom_tag_static_narrowed_nf_both_dynamic (fuel : Nat) (env : AliasEnv) :
    v4_atom_tag_static (fuel + 1) env (.tAtom .notFound) .outOfBounds = .dynamic ∧
    v4_atom_tag_static (fuel + 1) env (.tAtom .notFound) .notFound = .dynamic := by
  constructor <;>
    simp [v4_atom_tag_static, s1UnionMembers_atom, memberMustMatchAtom,
          memberCouldMatchAtom, isLookupMissAtom, lookupMissEquiv]

/-- Precision preservation: for any plain value type `vty` and any atom `other` outside
    `{#outOfBounds, #notFound}`, `v4_atom_tag_static` still elides `other` as `.alwaysMiss`. -/
theorem v4_atom_tag_static_map_index_unrelated_atom_elided (fuel : Nat) (env : AliasEnv)
    (vty : S1Type) (hv : isPlainNonAtomType vty = true)
    (other : AtomName) (hnotmiss : isLookupMissAtom other = false) :
    v4_atom_tag_static (fuel + 2) env (mapIndexStaticTy vty) other = .alwaysMiss := by
  have hms : s1UnionMembers (fuel + 2) env (mapIndexStaticTy vty) = [vty, .tAtom .notFound] := by
    cases vty <;> simp [isPlainNonAtomType] at hv <;>
      simp [mapIndexStaticTy, s1UnionMerge, s1UnionMembers, expandAlias]
  have hmust_v : memberMustMatchAtom vty other = false := by
    cases vty <;> simp [isPlainNonAtomType] at hv <;> rfl
  have hcould_v : memberCouldMatchAtom vty other = false := by
    cases vty <;> simp [isPlainNonAtomType] at hv <;> rfl
  have hmust_nf : memberMustMatchAtom (.tAtom .notFound) other = false := by
    simp [memberMustMatchAtom, isLookupMissAtom]
  have hcould_nf : memberCouldMatchAtom (.tAtom .notFound) other = false := by
    cases other <;> simp [isLookupMissAtom] at hnotmiss <;>
      simp [memberCouldMatchAtom, lookupMissEquiv, isLookupMissAtom]
  unfold v4_atom_tag_static
  rw [hms]
  simp [hmust_v, hmust_nf, hcould_v, hcould_nf]

/-! ============================================================================
    Part 6: Multi-Arm Match Lowering (`optMatchArms`) & Semantic Preservation
    ============================================================================ -/

/-- Match arm pattern syntax relevant to static atom-tag dispatch. -/
inductive MatchPat where
  | pAtom    (name : AtomName) : MatchPat
  | pNonAtom : MatchPat
  | pWild    : MatchPat
  deriving DecidableEq, Repr

/-- A single match arm carrying its pattern and target arm identifier. -/
structure MatchArm where
  pat   : MatchPat
  armId : Nat
  deriving DecidableEq, Repr

/-- Dynamic runtime pattern match predicate against a tagged `S1Word`. -/
def patMatchesWord (p : MatchPat) (w : S1Word) : Bool :=
  match p with
  | .pAtom a  => w.tag == atomTagId a
  | .pNonAtom => w.tag == 0
  | .pWild    => true

/-- Reference dynamic match evaluation: returns the `armId` of the first matching arm. -/
def evalMatch : List MatchArm → S1Word → Option Nat
  | [], _ => none
  | arm :: rest, w =>
      if patMatchesWord arm.pat w then some arm.armId else evalMatch rest w

/-- Compiler match-arm specialization driven by a static atom-tag oracle `oracle`. -/
def specializeMatchArms (oracle : AtomName → StaticTagOutcome) :
    List MatchArm → List MatchArm
  | [] => []
  | arm :: rest =>
      match arm.pat with
      | .pAtom a =>
          match oracle a with
          | .alwaysMiss  => specializeMatchArms oracle rest
          | .alwaysMatch => [{ pat := .pWild, armId := arm.armId }]
          | .dynamic     => arm :: specializeMatchArms oracle rest
      | _ => arm :: specializeMatchArms oracle rest

/-- `v4_atom_tag_static`-driven match-arm optimizer. -/
def optMatchArms (fuel : Nat) (env : AliasEnv) (scrutTy : S1Type)
    (arms : List MatchArm) : List MatchArm :=
  specializeMatchArms (v4_atom_tag_static fuel env scrutTy) arms

/-- End-to-end multi-arm match preservation: for any runtime word `w` inhabiting
    `scrutTy`, `optMatchArms` produces the exact same arm selection as `evalMatch`. -/
theorem optMatchArms_preserves_evalMatch (fuel : Nat) (env : AliasEnv)
    (scrutTy : S1Type) (arms : List MatchArm) (w : S1Word)
    (hinh : WordInhabitsS1Type fuel env w scrutTy) :
    evalMatch (optMatchArms fuel env scrutTy arms) w = evalMatch arms w := by
  induction arms with
  | nil => rfl
  | cons arm rest ih =>
      simp only [optMatchArms] at ih ⊢
      cases hpat : arm.pat with
      | pAtom a =>
          simp only [specializeMatchArms, hpat]
          cases hst : v4_atom_tag_static fuel env scrutTy a with
          | alwaysMiss =>
              have hne : w.tag ≠ atomTagId a :=
                v4_atom_tag_static_alwaysMiss_sound fuel env scrutTy a w hinh hst
              have hfalse : (w.tag == atomTagId a) = false := beq_false_of_ne hne
              simp [evalMatch, patMatchesWord, hpat, hfalse, ih]
          | alwaysMatch =>
              have heq : w.tag = atomTagId a :=
                v4_atom_tag_static_alwaysMatch_sound fuel env scrutTy a w hinh hst
              have htrue : (w.tag == atomTagId a) = true := beq_iff_eq.mpr heq
              simp [evalMatch, patMatchesWord, hpat, htrue]
          | dynamic =>
              simp only [evalMatch, patMatchesWord, hpat]
              cases hcond : (w.tag == atomTagId a)
              · simp [ih]
              · simp
      | pNonAtom =>
          simp only [specializeMatchArms, evalMatch, patMatchesWord, hpat]
          cases hcond : (w.tag == 0)
          · simp [ih]
          · simp
      | pWild =>
          simp [specializeMatchArms, evalMatch, patMatchesWord, hpat]

/-- End-to-end preservation for `match m[k] { ... }` under `v4_atom_tag_static`. -/
theorem mapIndex_match_preserved (fuel : Nat) (env : AliasEnv)
    (vty : S1Type) (hv : isPlainNonAtomType vty = true)
    (arms : List MatchArm) (m : RuntimeMap) (k : Nat) :
    evalMatch (optMatchArms (fuel + 2) env (mapIndexStaticTy vty) arms) (evalMapIndex m k) =
    evalMatch arms (evalMapIndex m k) :=
  optMatchArms_preserves_evalMatch (fuel + 2) env (mapIndexStaticTy vty) arms (evalMapIndex m k)
    (evalMapIndex_inhabits_staticTy fuel env vty hv m k)

/-- End-to-end preservation for `match m.get(k) { ... }` under `v4_atom_tag_static`. -/
theorem mapDotGet_match_preserved (fuel : Nat) (env : AliasEnv)
    (vty : S1Type) (hv : isPlainNonAtomType vty = true)
    (arms : List MatchArm) (m : RuntimeMap) (k : Nat) :
    evalMatch (optMatchArms (fuel + 2) env (mapDotGetStaticTy vty) arms) (evalMapDotGet m k) =
    evalMatch arms (evalMapDotGet m k) :=
  optMatchArms_preserves_evalMatch (fuel + 2) env (mapDotGetStaticTy vty) arms (evalMapDotGet m k)
    (evalMapDotGet_inhabits_staticTy fuel env vty hv m k)

/-- Syntactic preservation: every `#outOfBounds` arm present before any unconditional
    `.alwaysMatch` arm in `arms` is retained verbatim by `optMatchArms` on `Map[k]`. -/
theorem mapIndex_oob_arm_not_dropped (fuel : Nat) (env : AliasEnv)
    (vty : S1Type) (armId : Nat) (rest : List MatchArm) :
    optMatchArms (fuel + 2) env (mapIndexStaticTy vty)
      ({ pat := .pAtom .outOfBounds, armId := armId } :: rest) =
    { pat := .pAtom .outOfBounds, armId := armId } ::
      optMatchArms (fuel + 2) env (mapIndexStaticTy vty) rest := by
  simp only [optMatchArms, specializeMatchArms, v4_atom_tag_static_map_index_oob_dynamic]

/-! ============================================================================
    Part 7: Constructive Negative-Control Counterexamples (Strict Necessity)
    ============================================================================ -/

/-- Naive static atom-tag classifier that uses strict syntactic equality (`a == patAtom`)
    instead of the `{#outOfBounds, #notFound}` dynamic equivalence class. -/
def naiveMemberCouldMatchAtom (m : S1Type) (patAtom : AtomName) : Bool :=
  match m with
  | .tAtom a      => a == patAtom
  | .tAtomVal a _ => a == patAtom
  | .tAny         => true
  | .tUnion _     => true
  | .tAlias _     => true
  | _             => false

def naiveMemberMustMatchAtom (m : S1Type) (patAtom : AtomName) : Bool :=
  match m with
  | .tAtom a      => a == patAtom
  | .tAtomVal a _ => a == patAtom
  | _             => false

def naive_atom_tag_static (fuel : Nat) (env : AliasEnv)
    (scrutTy : S1Type) (patAtom : AtomName) : StaticTagOutcome :=
  let ms := s1UnionMembers fuel env scrutTy
  if ms.isEmpty then
    .dynamic
  else if ms.all (fun m => naiveMemberMustMatchAtom m patAtom) then
    .alwaysMatch
  else if ms.any (fun m => naiveMemberCouldMatchAtom m patAtom) then
    .dynamic
  else
    .alwaysMiss

def naiveOptMatchArms (fuel : Nat) (env : AliasEnv) (scrutTy : S1Type)
    (arms : List MatchArm) : List MatchArm :=
  specializeMatchArms (naive_atom_tag_static fuel env scrutTy) arms

/-- Concrete contiguous literal-integer display map (`aux & 4u != 0u`). -/
def sampleDisplayOobMap : RuntimeMap :=
  { entries := [(0, 10), (1, 20)], isDisplayOob := true }

/-- Concrete regular hash/tree map (`aux & 4u == 0u`). -/
def sampleRegularMap : RuntimeMap :=
  { entries := [(0, 10), (1, 20)], isDisplayOob := false }

/-- Concrete match distinguishing `#outOfBounds` (arm 100), `#notFound` (arm 200),
    and fallback/value (arm 300). -/
def sampleMatchArms : List MatchArm :=
  [ { pat := .pAtom .outOfBounds, armId := 100 }
  , { pat := .pAtom .notFound,    armId := 200 }
  , { pat := .pWild,              armId := 300 }
  ]

/-- Negative Control 1: Without the `{#outOfBounds, #notFound}` equivalence class,
    `naive_atom_tag_static` classifies `#outOfBounds` on `Map(int, int)[5]` as
    `.alwaysMiss`, elides the reachable arm 100, and miscompiles the match to arm 300,
    whereas `v4_atom_tag_static` preserves arm 100. -/
theorem neg_ctrl_1_naive_elides_reachable_oob_arm :
    naive_atom_tag_static 4 emptyAliasEnv (mapIndexStaticTy .tInt) .outOfBounds = .alwaysMiss ∧
    evalMatch sampleMatchArms (evalMapIndex sampleDisplayOobMap 5) = some 100 ∧
    evalMatch (naiveOptMatchArms 4 emptyAliasEnv (mapIndexStaticTy .tInt) sampleMatchArms)
      (evalMapIndex sampleDisplayOobMap 5) = some 300 ∧
    evalMatch (optMatchArms 4 emptyAliasEnv (mapIndexStaticTy .tInt) sampleMatchArms)
      (evalMapIndex sampleDisplayOobMap 5) = some 100 := by
  decide

/-- Negative Control 2: On a narrowed scrutinee type `.tAtom .notFound` (e.g. after a
    non-atom value arm), `naive_atom_tag_static` unsoundly folds `#notFound` to
    `.alwaysMatch`, causing a display-OOB miss (`#outOfBounds`) to take arm 200 instead
    of arm 100, whereas `v4_atom_tag_static` keeps both `.dynamic` and preserves arm 100. -/
theorem neg_ctrl_2_naive_alwaysMatch_nf_unsound_on_narrowed :
    let armsNF :=
      [ { pat := .pAtom .notFound,    armId := 200 }
      , { pat := .pAtom .outOfBounds, armId := 100 }
      ]
    naive_atom_tag_static 4 emptyAliasEnv (.tAtom .notFound) .notFound = .alwaysMatch ∧
    evalMatch armsNF (evalMapIndex sampleDisplayOobMap 5) = some 100 ∧
    evalMatch (naiveOptMatchArms 4 emptyAliasEnv (.tAtom .notFound) armsNF)
      (evalMapIndex sampleDisplayOobMap 5) = some 200 ∧
    evalMatch (optMatchArms 4 emptyAliasEnv (.tAtom .notFound) armsNF)
      (evalMapIndex sampleDisplayOobMap 5) = some 100 := by
  decide

/-! ============================================================================
    Part 8: Executable Kernel Witnesses, Master Soundness Theorem & Axiom Audit
    ============================================================================ -/

theorem witness_1_display_oob_map_index_hits_oob_arm :
    evalMatch (optMatchArms 4 emptyAliasEnv (mapIndexStaticTy .tInt) sampleMatchArms)
      (evalMapIndex sampleDisplayOobMap 5) = some 100 := by
  decide

theorem witness_2_regular_map_index_hits_nf_arm :
    evalMatch (optMatchArms 4 emptyAliasEnv (mapIndexStaticTy .tInt) sampleMatchArms)
      (evalMapIndex sampleRegularMap 5) = some 200 := by
  decide

theorem witness_3_display_oob_map_dot_get_hits_nf_arm :
    evalMatch (optMatchArms 4 emptyAliasEnv (mapDotGetStaticTy .tInt) sampleMatchArms)
      (evalMapDotGet sampleDisplayOobMap 5) = some 200 := by
  decide

theorem witness_4_map_index_hit_selects_non_atom_arm :
    let armsWithVal :=
      [ { pat := .pAtom .outOfBounds, armId := 100 }
      , { pat := .pAtom .notFound,    armId := 200 }
      , { pat := .pNonAtom,           armId := 400 }
      ]
    evalMatch (optMatchArms 4 emptyAliasEnv (mapIndexStaticTy .tInt) armsWithVal)
      (evalMapIndex sampleDisplayOobMap 1) = some 400 := by
  decide

theorem witness_5_unrelated_atom_still_elided :
    v4_atom_tag_static 4 emptyAliasEnv (mapIndexStaticTy .tInt) .empty = .alwaysMiss ∧
    v4_atom_tag_static 4 emptyAliasEnv (mapIndexStaticTy .tInt) .divByZero = .alwaysMiss ∧
    v4_atom_tag_static 4 emptyAliasEnv (mapIndexStaticTy .tInt) .outOfBounds = .dynamic ∧
    v4_atom_tag_static 4 emptyAliasEnv (mapIndexStaticTy .tInt) .notFound = .dynamic := by
  decide

/-- Master End-to-End Soundness Theorem for `v4_atom_tag_static` and `Map[k]` / `Map.get(k)`. -/
theorem map_index_oob_match_master_soundness :
    (∀ (fuel : Nat) (env : AliasEnv) (vty : S1Type),
      v4_atom_tag_static (fuel + 2) env (mapIndexStaticTy vty) .outOfBounds = .dynamic ∧
      v4_atom_tag_static (fuel + 2) env (mapIndexStaticTy vty) .notFound = .dynamic) ∧
    (∀ (fuel : Nat) (env : AliasEnv) (scrutTy : S1Type) (patAtom : AtomName) (w : S1Word),
      WordInhabitsS1Type fuel env w scrutTy →
      w.tag = atomTagId patAtom →
      v4_atom_tag_static fuel env scrutTy patAtom ≠ .alwaysMiss) ∧
    (∀ (fuel : Nat) (env : AliasEnv) (vty : S1Type),
      isPlainNonAtomType vty = true →
      ∀ (arms : List MatchArm) (m : RuntimeMap) (k : Nat),
        evalMatch (optMatchArms (fuel + 2) env (mapIndexStaticTy vty) arms) (evalMapIndex m k) =
          evalMatch arms (evalMapIndex m k) ∧
        evalMatch (optMatchArms (fuel + 2) env (mapDotGetStaticTy vty) arms) (evalMapDotGet m k) =
          evalMatch arms (evalMapDotGet m k)) ∧
    (∀ (m : RuntimeMap) (k : Nat),
      (evalMapDotGet m k).tag ≠ atomTagId .outOfBounds) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro fuel env vty
    exact ⟨v4_atom_tag_static_map_index_oob_dynamic fuel env vty,
           v4_atom_tag_static_map_index_nf_dynamic fuel env vty⟩
  · intro fuel env scrutTy patAtom w hinh htag
    exact v4_atom_tag_static_reachable_never_elided fuel env scrutTy patAtom w hinh htag
  · intro fuel env vty hv arms m k
    exact ⟨mapIndex_match_preserved fuel env vty hv arms m k,
           mapDotGet_match_preserved fuel env vty hv arms m k⟩
  · intro m k
    exact evalMapDotGet_never_oob m k

end ZedVerify.MapIndexOutOfBoundsMatchSound

/-! ============================================================================
    Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.MapIndexOutOfBoundsMatchSound.lookupMissEquiv_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MapIndexOutOfBoundsMatchSound.lookupMissEquiv_trans

/-- info: 'ZedVerify.MapIndexOutOfBoundsMatchSound.evalMapDotGet_never_oob' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MapIndexOutOfBoundsMatchSound.evalMapDotGet_never_oob

/-- info: 'ZedVerify.MapIndexOutOfBoundsMatchSound.evalMapIndex_inhabits_staticTy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MapIndexOutOfBoundsMatchSound.evalMapIndex_inhabits_staticTy

/-- info: 'ZedVerify.MapIndexOutOfBoundsMatchSound.v4_atom_tag_static_alwaysMiss_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MapIndexOutOfBoundsMatchSound.v4_atom_tag_static_alwaysMiss_sound

/-- info: 'ZedVerify.MapIndexOutOfBoundsMatchSound.v4_atom_tag_static_alwaysMatch_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MapIndexOutOfBoundsMatchSound.v4_atom_tag_static_alwaysMatch_sound

/-- info: 'ZedVerify.MapIndexOutOfBoundsMatchSound.v4_atom_tag_static_reachable_never_elided' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MapIndexOutOfBoundsMatchSound.v4_atom_tag_static_reachable_never_elided

/-- info: 'ZedVerify.MapIndexOutOfBoundsMatchSound.v4_atom_tag_static_map_index_oob_dynamic' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MapIndexOutOfBoundsMatchSound.v4_atom_tag_static_map_index_oob_dynamic

/-- info: 'ZedVerify.MapIndexOutOfBoundsMatchSound.optMatchArms_preserves_evalMatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MapIndexOutOfBoundsMatchSound.optMatchArms_preserves_evalMatch

/-- info: 'ZedVerify.MapIndexOutOfBoundsMatchSound.map_index_oob_match_master_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.MapIndexOutOfBoundsMatchSound.map_index_oob_match_master_soundness

/-- info: 'ZedVerify.MapIndexOutOfBoundsMatchSound.neg_ctrl_1_naive_elides_reachable_oob_arm' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.MapIndexOutOfBoundsMatchSound.neg_ctrl_1_naive_elides_reachable_oob_arm

/-- info: 'ZedVerify.MapIndexOutOfBoundsMatchSound.neg_ctrl_2_naive_alwaysMatch_nf_unsound_on_narrowed' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.MapIndexOutOfBoundsMatchSound.neg_ctrl_2_naive_alwaysMatch_nf_unsound_on_narrowed
