/-
  Wave 41 — Stage 1 S29/S30 Body-First Lambda Return-Type & Failure-Atom Inference Soundness.

  Models `zed/selfhost/stage1_driver/lower_closure.zed`, `check_ret_infer.zed`,
  `lower_is_ranges.zed`, `s1_types.zed`, and `rc_lower.zed`:
  1. Canonical union algebra (`unionMerge`, `unionAll`) over `S1Type`:
     - Union of all reachable branch and early-return types preserves every atom and every
       failure atom (`#outOfBounds`, `#notFound`, `#divByZero`, `#overflow`, `#parseErr`)
       without ever erasing concrete types to `#any`.
     - Proves membership characterization, commutativity/associativity/idempotence on atoms,
       and `#any`-freedom closure.
  2. Body-first lambda return-type and failure-atom inference (`inferBody`, `inferLambdaBodyFirst`):
     - Infers closure return types directly from the lowered body's reachable branches,
       early returns, array/map/division failure sites, and `else` failure handlers.
     - Partial `else` handlers eliminate only handled failure atoms while preserving every
       unhandled failure atom in the inferred union (never dropping or erasing to `#any`).
     - Strict `else` boundaries, infallible return contracts, empty `match` expressions, and
       value-position `if` expressions missing an `else` branch are all rejected fail-closed.
  3. Big-step operational semantics (`Eval`) & type preservation (`inferBody_sound`):
     - Proves every concrete value produced at runtime inhabits the inferred `S1Type`.
     - Proves every dynamically reachable failure atom is statically present in the inferred
       return type, and that verified strict `else` handlers guarantee zero unhandled failure
       atoms at runtime.
  4. S30 `#any` pair-payload load guard & buggy syntactic baseline contrast:
     - Proves every body-first inferred lambda return type passes the S30 `#any` load guard.
     - Proves constructive negative-control counterexamples comparing body-first inference
       against buggy pre-S29 syntactic `#any` erasure and missing-`else` acceptance.

  Standalone zero-trust Lean 4.36 proof (zero imports, zero `sorry`, zero `admit`,
  zero custom axioms, zero `opaque`, zero `native_decide`, zero `implemented_by`).
-/

namespace ZedVerify.Stage1S29S30LambdaBodyReturnInferSound

/-! ============================================================================
    PART 1: STAGE 1 TYPES (`S1Type`), DECIDABLE EQUALITY, & FAILURE ATOMS
    ============================================================================ -/

/-- Interned atom identifier (mirrors `atom_tag_id` in `s1_types.zed`). -/
abbrev AtomId := Nat

/-- Distinguished compiler failure atoms. -/
def ATOM_OUT_OF_BOUNDS : AtomId := 1
def ATOM_NOT_FOUND : AtomId := 2
def ATOM_DIV_BY_ZERO : AtomId := 3
def ATOM_OVERFLOW : AtomId := 4
def ATOM_PARSE_ERR : AtomId := 5

/-- Representative non-failure user atoms. -/
def ATOM_OK : AtomId := 10
def ATOM_ERR : AtomId := 11
def ATOM_NONE : AtomId := 12

/-- Classification of built-in compiler failure atoms. -/
def isFailureAtom (a : AtomId) : Bool :=
  a == ATOM_OUT_OF_BOUNDS ||
  a == ATOM_NOT_FOUND ||
  a == ATOM_DIV_BY_ZERO ||
  a == ATOM_OVERFLOW ||
  a == ATOM_PARSE_ERR

theorem isFailureAtom_oob : isFailureAtom ATOM_OUT_OF_BOUNDS = true := rfl
theorem isFailureAtom_notFound : isFailureAtom ATOM_NOT_FOUND = true := rfl
theorem isFailureAtom_divByZero : isFailureAtom ATOM_DIV_BY_ZERO = true := rfl
theorem isFailureAtom_overflow : isFailureAtom ATOM_OVERFLOW = true := rfl
theorem isFailureAtom_parseErr : isFailureAtom ATOM_PARSE_ERR = true := rfl
theorem isFailureAtom_ok : isFailureAtom ATOM_OK = false := rfl

/-- Stage 1 static type subset for body-first lambda return-type and failure-atom inference. -/
inductive S1Type where
  | anyTy
  | intTy
  | boolTy
  | strTy
  | unitTy
  | arrayTy (elem : S1Type)
  | mapTy (key : S1Type) (val : S1Type)
  | atomTy (a : AtomId)
  | atomValTy (a : AtomId) (payload : S1Type)
  | unionTy (members : List S1Type)
  deriving Repr

/-- Structural boolean equality on `S1Type`. -/
def s1TypeEq : S1Type → S1Type → Bool
  | .anyTy, .anyTy => true
  | .intTy, .intTy => true
  | .boolTy, .boolTy => true
  | .strTy, .strTy => true
  | .unitTy, .unitTy => true
  | .arrayTy e1, .arrayTy e2 => s1TypeEq e1 e2
  | .mapTy k1 v1, .mapTy k2 v2 => s1TypeEq k1 k2 && s1TypeEq v1 v2
  | .atomTy a1, .atomTy a2 => a1 == a2
  | .atomValTy a1 p1, .atomValTy a2 p2 => a1 == a2 && s1TypeEq p1 p2
  | .unionTy m1, .unionTy m2 => s1TypeListEq m1 m2
  | _, _ => false
where
  s1TypeListEq : List S1Type → List S1Type → Bool
    | [], [] => true
    | x :: xs, y :: ys => s1TypeEq x y && s1TypeListEq xs ys
    | _, _ => false

theorem s1TypeEq_refl : ∀ t : S1Type, s1TypeEq t t = true
  | .anyTy => rfl
  | .intTy => rfl
  | .boolTy => rfl
  | .strTy => rfl
  | .unitTy => rfl
  | .arrayTy e => s1TypeEq_refl e
  | .mapTy k v => by simp [s1TypeEq, s1TypeEq_refl k, s1TypeEq_refl v]
  | .atomTy a => by simp [s1TypeEq]
  | .atomValTy a p => by simp [s1TypeEq, s1TypeEq_refl p]
  | .unionTy ms => s1TypeListEq_refl ms
where
  s1TypeListEq_refl : ∀ ms : List S1Type, s1TypeEq.s1TypeListEq ms ms = true
    | [] => rfl
    | x :: xs => by simp [s1TypeEq.s1TypeListEq, s1TypeEq_refl x, s1TypeListEq_refl xs]

theorem s1TypeEq_eq_true : ∀ {t1 t2 : S1Type}, s1TypeEq t1 t2 = true → t1 = t2
  | .anyTy, .anyTy, _ => rfl
  | .intTy, .intTy, _ => rfl
  | .boolTy, .boolTy, _ => rfl
  | .strTy, .strTy, _ => rfl
  | .unitTy, .unitTy, _ => rfl
  | .arrayTy e1, .arrayTy e2, h => congrArg S1Type.arrayTy (s1TypeEq_eq_true h)
  | .mapTy k1 v1, .mapTy k2 v2, h => by
    simp only [s1TypeEq, Bool.and_eq_true] at h
    rw [s1TypeEq_eq_true h.1, s1TypeEq_eq_true h.2]
  | .atomTy a1, .atomTy a2, h => by
    simp only [s1TypeEq, beq_iff_eq] at h
    rw [h]
  | .atomValTy a1 p1, .atomValTy a2 p2, h => by
    simp only [s1TypeEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, s1TypeEq_eq_true h.2]
  | .unionTy m1, .unionTy m2, h => congrArg S1Type.unionTy (s1TypeListEq_eq_true h)
  | .anyTy, .intTy, h => by simp [s1TypeEq] at h
  | .anyTy, .boolTy, h => by simp [s1TypeEq] at h
  | .anyTy, .strTy, h => by simp [s1TypeEq] at h
  | .anyTy, .unitTy, h => by simp [s1TypeEq] at h
  | .anyTy, .arrayTy _, h => by simp [s1TypeEq] at h
  | .anyTy, .mapTy _ _, h => by simp [s1TypeEq] at h
  | .anyTy, .atomTy _, h => by simp [s1TypeEq] at h
  | .anyTy, .atomValTy _ _, h => by simp [s1TypeEq] at h
  | .anyTy, .unionTy _, h => by simp [s1TypeEq] at h
  | .intTy, .anyTy, h => by simp [s1TypeEq] at h
  | .intTy, .boolTy, h => by simp [s1TypeEq] at h
  | .intTy, .strTy, h => by simp [s1TypeEq] at h
  | .intTy, .unitTy, h => by simp [s1TypeEq] at h
  | .intTy, .arrayTy _, h => by simp [s1TypeEq] at h
  | .intTy, .mapTy _ _, h => by simp [s1TypeEq] at h
  | .intTy, .atomTy _, h => by simp [s1TypeEq] at h
  | .intTy, .atomValTy _ _, h => by simp [s1TypeEq] at h
  | .intTy, .unionTy _, h => by simp [s1TypeEq] at h
  | .boolTy, .anyTy, h => by simp [s1TypeEq] at h
  | .boolTy, .intTy, h => by simp [s1TypeEq] at h
  | .boolTy, .strTy, h => by simp [s1TypeEq] at h
  | .boolTy, .unitTy, h => by simp [s1TypeEq] at h
  | .boolTy, .arrayTy _, h => by simp [s1TypeEq] at h
  | .boolTy, .mapTy _ _, h => by simp [s1TypeEq] at h
  | .boolTy, .atomTy _, h => by simp [s1TypeEq] at h
  | .boolTy, .atomValTy _ _, h => by simp [s1TypeEq] at h
  | .boolTy, .unionTy _, h => by simp [s1TypeEq] at h
  | .strTy, .anyTy, h => by simp [s1TypeEq] at h
  | .strTy, .intTy, h => by simp [s1TypeEq] at h
  | .strTy, .boolTy, h => by simp [s1TypeEq] at h
  | .strTy, .unitTy, h => by simp [s1TypeEq] at h
  | .strTy, .arrayTy _, h => by simp [s1TypeEq] at h
  | .strTy, .mapTy _ _, h => by simp [s1TypeEq] at h
  | .strTy, .atomTy _, h => by simp [s1TypeEq] at h
  | .strTy, .atomValTy _ _, h => by simp [s1TypeEq] at h
  | .strTy, .unionTy _, h => by simp [s1TypeEq] at h
  | .unitTy, .anyTy, h => by simp [s1TypeEq] at h
  | .unitTy, .intTy, h => by simp [s1TypeEq] at h
  | .unitTy, .boolTy, h => by simp [s1TypeEq] at h
  | .unitTy, .strTy, h => by simp [s1TypeEq] at h
  | .unitTy, .arrayTy _, h => by simp [s1TypeEq] at h
  | .unitTy, .mapTy _ _, h => by simp [s1TypeEq] at h
  | .unitTy, .atomTy _, h => by simp [s1TypeEq] at h
  | .unitTy, .atomValTy _ _, h => by simp [s1TypeEq] at h
  | .unitTy, .unionTy _, h => by simp [s1TypeEq] at h
  | .arrayTy _, .anyTy, h => by simp [s1TypeEq] at h
  | .arrayTy _, .intTy, h => by simp [s1TypeEq] at h
  | .arrayTy _, .boolTy, h => by simp [s1TypeEq] at h
  | .arrayTy _, .strTy, h => by simp [s1TypeEq] at h
  | .arrayTy _, .unitTy, h => by simp [s1TypeEq] at h
  | .arrayTy _, .mapTy _ _, h => by simp [s1TypeEq] at h
  | .arrayTy _, .atomTy _, h => by simp [s1TypeEq] at h
  | .arrayTy _, .atomValTy _ _, h => by simp [s1TypeEq] at h
  | .arrayTy _, .unionTy _, h => by simp [s1TypeEq] at h
  | .mapTy _ _, .anyTy, h => by simp [s1TypeEq] at h
  | .mapTy _ _, .intTy, h => by simp [s1TypeEq] at h
  | .mapTy _ _, .boolTy, h => by simp [s1TypeEq] at h
  | .mapTy _ _, .strTy, h => by simp [s1TypeEq] at h
  | .mapTy _ _, .unitTy, h => by simp [s1TypeEq] at h
  | .mapTy _ _, .arrayTy _, h => by simp [s1TypeEq] at h
  | .mapTy _ _, .atomTy _, h => by simp [s1TypeEq] at h
  | .mapTy _ _, .atomValTy _ _, h => by simp [s1TypeEq] at h
  | .mapTy _ _, .unionTy _, h => by simp [s1TypeEq] at h
  | .atomTy _, .anyTy, h => by simp [s1TypeEq] at h
  | .atomTy _, .intTy, h => by simp [s1TypeEq] at h
  | .atomTy _, .boolTy, h => by simp [s1TypeEq] at h
  | .atomTy _, .strTy, h => by simp [s1TypeEq] at h
  | .atomTy _, .unitTy, h => by simp [s1TypeEq] at h
  | .atomTy _, .arrayTy _, h => by simp [s1TypeEq] at h
  | .atomTy _, .mapTy _ _, h => by simp [s1TypeEq] at h
  | .atomTy _, .atomValTy _ _, h => by simp [s1TypeEq] at h
  | .atomTy _, .unionTy _, h => by simp [s1TypeEq] at h
  | .atomValTy _ _, .anyTy, h => by simp [s1TypeEq] at h
  | .atomValTy _ _, .intTy, h => by simp [s1TypeEq] at h
  | .atomValTy _ _, .boolTy, h => by simp [s1TypeEq] at h
  | .atomValTy _ _, .strTy, h => by simp [s1TypeEq] at h
  | .atomValTy _ _, .unitTy, h => by simp [s1TypeEq] at h
  | .atomValTy _ _, .arrayTy _, h => by simp [s1TypeEq] at h
  | .atomValTy _ _, .mapTy _ _, h => by simp [s1TypeEq] at h
  | .atomValTy _ _, .atomTy _, h => by simp [s1TypeEq] at h
  | .atomValTy _ _, .unionTy _, h => by simp [s1TypeEq] at h
  | .unionTy _, .anyTy, h => by simp [s1TypeEq] at h
  | .unionTy _, .intTy, h => by simp [s1TypeEq] at h
  | .unionTy _, .boolTy, h => by simp [s1TypeEq] at h
  | .unionTy _, .strTy, h => by simp [s1TypeEq] at h
  | .unionTy _, .unitTy, h => by simp [s1TypeEq] at h
  | .unionTy _, .arrayTy _, h => by simp [s1TypeEq] at h
  | .unionTy _, .mapTy _ _, h => by simp [s1TypeEq] at h
  | .unionTy _, .atomTy _, h => by simp [s1TypeEq] at h
  | .unionTy _, .atomValTy _ _, h => by simp [s1TypeEq] at h
where
  s1TypeListEq_eq_true : ∀ {l1 l2 : List S1Type}, s1TypeEq.s1TypeListEq l1 l2 = true → l1 = l2
    | [], [], _ => rfl
    | _ :: _, [], h => by simp [s1TypeEq.s1TypeListEq] at h
    | [], _ :: _, h => by simp [s1TypeEq.s1TypeListEq] at h
    | x :: xs, y :: ys, h => by
      simp only [s1TypeEq.s1TypeListEq, Bool.and_eq_true] at h
      rw [s1TypeEq_eq_true h.1, s1TypeListEq_eq_true h.2]

instance : BEq S1Type where
  beq := s1TypeEq

instance : LawfulBEq S1Type where
  eq_of_beq h := s1TypeEq_eq_true h
  rfl {a} := s1TypeEq_refl a

instance : DecidableEq S1Type := fun a b =>
  match h : s1TypeEq a b with
  | true => isTrue (s1TypeEq_eq_true h)
  | false => isFalse (fun heq => by subst heq; rw [s1TypeEq_refl] at h; exact Bool.noConfusion h)

/-- Flatten nested `unionTy` nodes into their atomic member list. -/
def flattenMembers : S1Type → List S1Type
  | .unionTy ms => flattenList ms
  | t => [t]
where
  flattenList : List S1Type → List S1Type
    | [] => []
    | m :: ms => flattenMembers m ++ flattenList ms

/-- Recursively check whether `#any` occurs anywhere in a type (top-level, union, or payload). -/
def containsAny : S1Type → Bool
  | .anyTy => true
  | .intTy => false
  | .boolTy => false
  | .strTy => false
  | .unitTy => false
  | .arrayTy e => containsAny e
  | .mapTy k v => containsAny k || containsAny v
  | .atomTy _ => false
  | .atomValTy _ p => containsAny p
  | .unionTy ms => containsAnyList ms
where
  containsAnyList : List S1Type → Bool
    | [] => false
    | m :: ms => containsAny m || containsAnyList ms

/-- Proposition: a type is completely free of `#any` at all depths. -/
def anyFree (t : S1Type) : Prop := containsAny t = false

theorem anyFree_ne_any {t : S1Type} (h : anyFree t) : t ≠ .anyTy := by
  intro heq
  subst heq
  simp [anyFree, containsAny] at h

/-- Check whether bare atom `#a` is a top-level member of `t`. -/
def hasAtom (a : AtomId) (t : S1Type) : Bool :=
  (flattenMembers t).any (fun m => match m with | .atomTy b => b == a | _ => false)

/-- Collect all top-level bare atom identifiers from `t`. -/
def atomsOf (t : S1Type) : List AtomId :=
  (flattenMembers t).filterMap (fun m =>
    match m with
    | .atomTy a => some a
    | _ => none)

/-- Collect all top-level failure atom identifiers from `t`. -/
def failureAtomsOf (t : S1Type) : List AtomId :=
  (atomsOf t).filter isFailureAtom

theorem hasAtom_iff_mem_flatten (a : AtomId) (t : S1Type) :
    hasAtom a t = true ↔ .atomTy a ∈ flattenMembers t := by
  unfold hasAtom
  rw [List.any_eq_true]
  constructor
  · rintro ⟨m, hm, heq⟩
    cases m <;> simp at heq
    subst heq
    exact hm
  · intro h
    exact ⟨.atomTy a, h, by simp⟩

theorem mem_atomsOf_iff (a : AtomId) (t : S1Type) :
    a ∈ atomsOf t ↔ .atomTy a ∈ flattenMembers t := by
  unfold atomsOf
  constructor
  · intro h
    rw [List.mem_filterMap] at h
    rcases h with ⟨m, hm, heq⟩
    cases m <;> simp at heq
    subst heq
    exact hm
  · intro h
    rw [List.mem_filterMap]
    exact ⟨.atomTy a, h, rfl⟩

theorem mem_failureAtomsOf_iff (a : AtomId) (t : S1Type) :
    a ∈ failureAtomsOf t ↔ hasAtom a t = true ∧ isFailureAtom a = true := by
  unfold failureAtomsOf
  rw [List.mem_filter, mem_atomsOf_iff, hasAtom_iff_mem_flatten]

/-! ============================================================================
    PART 2: CANONICAL NON-ERASING UNION ALGEBRA (`unionMerge`, `unionAll`)
    ============================================================================ -/

/-- Deduplicate a list of types while preserving order. -/
def dedupList : List S1Type → List S1Type
  | [] => []
  | x :: xs =>
    let rest := dedupList xs
    if rest.contains x then rest else x :: rest

theorem mem_dedupList_iff (x : S1Type) (xs : List S1Type) :
    x ∈ dedupList xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupList]
  | cons y ys ih =>
    simp only [dedupList]
    by_cases h : (dedupList ys).contains y = true
    · simp only [h, ↓reduceIte]
      have hy : y ∈ dedupList ys := List.contains_iff_mem.mp h
      rw [ih]
      constructor
      · intro hx; exact List.mem_cons_of_mem y hx
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ih.mp hy
        · exact hx'
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rw [ih]

/-- Wrap a flattened, deduplicated list of types into a canonical `S1Type`. -/
def mkUnion : List S1Type → S1Type
  | [] => .unitTy
  | [x] => x
  | xs => .unionTy xs

/-- Non-erasing canonical union merge of two Stage 1 types. -/
def unionMerge (a b : S1Type) : S1Type :=
  mkUnion (dedupList (flattenMembers a ++ flattenMembers b))

/-- Merge a non-empty list of reachable branch/return types via `unionMerge`. -/
def unionAll : List S1Type → Option S1Type
  | [] => none
  | [t] => some t
  | t :: ts =>
    match unionAll ts with
    | none => some t
    | some u => some (unionMerge t u)

/-- Helper: every element produced by `flattenMembers` is not itself a `.unionTy`. -/
theorem flattenMembers_not_union :
    ∀ t : S1Type, ∀ x ∈ flattenMembers t, ∀ ms, x ≠ .unionTy ms
  | .anyTy, x, hx, ms => by simp [flattenMembers] at hx; subst hx; simp
  | .intTy, x, hx, ms => by simp [flattenMembers] at hx; subst hx; simp
  | .boolTy, x, hx, ms => by simp [flattenMembers] at hx; subst hx; simp
  | .strTy, x, hx, ms => by simp [flattenMembers] at hx; subst hx; simp
  | .unitTy, x, hx, ms => by simp [flattenMembers] at hx; subst hx; simp
  | .arrayTy _, x, hx, ms => by simp [flattenMembers] at hx; subst hx; simp
  | .mapTy _ _, x, hx, ms => by simp [flattenMembers] at hx; subst hx; simp
  | .atomTy _, x, hx, ms => by simp [flattenMembers] at hx; subst hx; simp
  | .atomValTy _ _, x, hx, ms => by simp [flattenMembers] at hx; subst hx; simp
  | .unionTy ys, x, hx, ms => flattenList_not_union ys x hx ms
where
  flattenList_not_union :
      ∀ ys : List S1Type, ∀ x ∈ flattenMembers.flattenList ys, ∀ ms, x ≠ .unionTy ms
    | [], _, hx, _ => by simp [flattenMembers.flattenList] at hx
    | y :: ys, x, hx, ms => by
      simp [flattenMembers.flattenList] at hx
      rcases hx with h1 | h2
      · exact flattenMembers_not_union y x h1 ms
      · exact flattenList_not_union ys x h2 ms

theorem flattenList_flat_eq (xs : List S1Type)
    (hflat : ∀ x ∈ xs, ∀ ms, x ≠ .unionTy ms) :
    flattenMembers.flattenList xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : ∀ ms, x ≠ .unionTy ms := hflat x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, ∀ ms, y ≠ .unionTy ms :=
      fun y hy => hflat y (List.mem_cons_of_mem x hy)
    have hsingle : flattenMembers x = [x] := by
      cases x with
      | unionTy ms => exact False.elim (hx ms rfl)
      | _ => rfl
    simp [flattenMembers.flattenList, hsingle, ih hxs]

theorem flatten_mkUnion_flat (xs : List S1Type) (hne : xs ≠ [])
    (hflat : ∀ x ∈ xs, ∀ ms, x ≠ .unionTy ms) :
    flattenMembers (mkUnion xs) = xs := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons x rest =>
    cases rest with
    | nil =>
      have hx : ∀ ms, x ≠ .unionTy ms := hflat x (List.mem_cons_self ..)
      cases x with
      | unionTy ms => exact False.elim (hx ms rfl)
      | _ => rfl
    | cons y ys =>
      simp only [mkUnion, flattenMembers]
      exact flattenList_flat_eq (x :: y :: ys) hflat

theorem flattenMembers_nonempty_of_not_empty_union (a b : S1Type)
    (h : flattenMembers a ≠ [] ∨ flattenMembers b ≠ []) :
    dedupList (flattenMembers a ++ flattenMembers b) ≠ [] := by
  intro heq
  rcases h with ha | hb
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ ha
    have hmem : x ∈ dedupList (flattenMembers a ++ flattenMembers b) :=
      (mem_dedupList_iff x _).mpr (List.mem_append_left _ hx)
    rw [heq] at hmem
    exact List.not_mem_nil hmem
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hb
    have hmem : x ∈ dedupList (flattenMembers a ++ flattenMembers b) :=
      (mem_dedupList_iff x _).mpr (List.mem_append_right _ hx)
    rw [heq] at hmem
    exact List.not_mem_nil hmem

theorem mem_flatten_unionMerge_iff (x a b : S1Type)
    (hne : flattenMembers a ≠ [] ∨ flattenMembers b ≠ []) :
    x ∈ flattenMembers (unionMerge a b) ↔ x ∈ flattenMembers a ∨ x ∈ flattenMembers b := by
  unfold unionMerge
  have hdne : dedupList (flattenMembers a ++ flattenMembers b) ≠ [] :=
    flattenMembers_nonempty_of_not_empty_union a b hne
  have hflat : ∀ y ∈ dedupList (flattenMembers a ++ flattenMembers b), ∀ ms, y ≠ .unionTy ms := by
    intro y hy ms
    have hy' := (mem_dedupList_iff y _).mp hy
    rcases List.mem_append.mp hy' with h1 | h2
    · exact flattenMembers_not_union a y h1 ms
    · exact flattenMembers_not_union b y h2 ms
  rw [flatten_mkUnion_flat _ hdne hflat, mem_dedupList_iff, List.mem_append]

/-- **Theorem (`unionMerge_preserves_atom_left`)**:
    Merging `t₁` with any `t₂` preserves every atom in `t₁`. -/
theorem unionMerge_preserves_atom_left (a : AtomId) (t₁ t₂ : S1Type)
    (h : hasAtom a t₁ = true) : hasAtom a (unionMerge t₁ t₂) = true := by
  rw [hasAtom_iff_mem_flatten] at h ⊢
  have hne : flattenMembers t₁ ≠ [] := List.ne_nil_of_mem h
  exact (mem_flatten_unionMerge_iff (.atomTy a) t₁ t₂ (Or.inl hne)).mpr (Or.inl h)

/-- **Theorem (`unionMerge_preserves_atom_right`)**:
    Merging `t₁` with `t₂` preserves every atom in `t₂`. -/
theorem unionMerge_preserves_atom_right (a : AtomId) (t₁ t₂ : S1Type)
    (h : hasAtom a t₂ = true) : hasAtom a (unionMerge t₁ t₂) = true := by
  rw [hasAtom_iff_mem_flatten] at h ⊢
  have hne : flattenMembers t₂ ≠ [] := List.ne_nil_of_mem h
  exact (mem_flatten_unionMerge_iff (.atomTy a) t₁ t₂ (Or.inr hne)).mpr (Or.inr h)

/-- **Theorem (`unionMerge_hasAtom_iff`)**:
    An atom `#a` is in `unionMerge t₁ t₂` if and only if it is in `t₁` or in `t₂`. -/
theorem unionMerge_hasAtom_iff (a : AtomId) (t₁ t₂ : S1Type) :
    hasAtom a (unionMerge t₁ t₂) = true ↔ hasAtom a t₁ = true ∨ hasAtom a t₂ = true := by
  constructor
  · intro h
    by_cases hne : flattenMembers t₁ ≠ [] ∨ flattenMembers t₂ ≠ []
    · rw [hasAtom_iff_mem_flatten] at h
      have hmem := (mem_flatten_unionMerge_iff (.atomTy a) t₁ t₂ hne).mp h
      rcases hmem with h1 | h2
      · exact Or.inl ((hasAtom_iff_mem_flatten a t₁).mpr h1)
      · exact Or.inr ((hasAtom_iff_mem_flatten a t₂).mpr h2)
    · have h1 : flattenMembers t₁ = [] := by
        cases hc : flattenMembers t₁ with
        | nil => rfl
        | cons z zs => exact False.elim (hne (Or.inl (by simp [hc])))
      have h2 : flattenMembers t₂ = [] := by
        cases hc : flattenMembers t₂ with
        | nil => rfl
        | cons z zs => exact False.elim (hne (Or.inr (by simp [hc])))
      unfold unionMerge at h
      rw [h1, h2] at h
      simp [dedupList, mkUnion, hasAtom, flattenMembers] at h
  · intro h
    rcases h with h1 | h2
    · exact unionMerge_preserves_atom_left a t₁ t₂ h1
    · exact unionMerge_preserves_atom_right a t₁ t₂ h2

theorem unionMerge_comm_atoms (a : AtomId) (t₁ t₂ : S1Type) :
    hasAtom a (unionMerge t₁ t₂) = hasAtom a (unionMerge t₂ t₁) := by
  apply Bool.eq_iff_iff.mpr
  rw [unionMerge_hasAtom_iff, unionMerge_hasAtom_iff, Or.comm]

theorem unionMerge_assoc_atoms (a : AtomId) (t₁ t₂ t₃ : S1Type) :
    hasAtom a (unionMerge (unionMerge t₁ t₂) t₃) =
    hasAtom a (unionMerge t₁ (unionMerge t₂ t₃)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [unionMerge_hasAtom_iff]
  constructor
  · rintro ((h1 | h2) | h3)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · rintro (h1 | (h2 | h3))
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3

theorem unionMerge_idem_atoms (a : AtomId) (t : S1Type) :
    hasAtom a (unionMerge t t) = hasAtom a t := by
  apply Bool.eq_iff_iff.mpr
  simp [unionMerge_hasAtom_iff]

/-- Helper: `containsAny` is false on every element of `flattenMembers t` if `containsAny t = false`. -/
theorem containsAny_flatten_false :
    ∀ t : S1Type, containsAny t = false → ∀ x ∈ flattenMembers t, containsAny x = false
  | .anyTy, h, _, _ => by simp [containsAny] at h
  | .intTy, _, x, hx => by simp [flattenMembers] at hx; subst hx; rfl
  | .boolTy, _, x, hx => by simp [flattenMembers] at hx; subst hx; rfl
  | .strTy, _, x, hx => by simp [flattenMembers] at hx; subst hx; rfl
  | .unitTy, _, x, hx => by simp [flattenMembers] at hx; subst hx; rfl
  | .arrayTy _, h, x, hx => by simp [flattenMembers] at hx; subst hx; exact h
  | .mapTy _ _, h, x, hx => by simp [flattenMembers] at hx; subst hx; exact h
  | .atomTy _, _, x, hx => by simp [flattenMembers] at hx; subst hx; rfl
  | .atomValTy _ _, h, x, hx => by simp [flattenMembers] at hx; subst hx; exact h
  | .unionTy ms, h, x, hx => containsAny_flattenList_false ms h x hx
where
  containsAny_flattenList_false :
      ∀ ms : List S1Type, containsAny.containsAnyList ms = false →
        ∀ x ∈ flattenMembers.flattenList ms, containsAny x = false
    | [], _, _, hx => by simp [flattenMembers.flattenList] at hx
    | m :: ms, h, x, hx => by
      simp [containsAny.containsAnyList] at h
      simp [flattenMembers.flattenList] at hx
      rcases hx with h1 | h2
      · exact containsAny_flatten_false m h.1 x h1
      · exact containsAny_flattenList_false ms h.2 x h2

theorem containsAnyList_false_of_forall (xs : List S1Type)
    (h : ∀ x ∈ xs, containsAny x = false) :
    containsAny.containsAnyList xs = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [containsAny.containsAnyList, h x (List.mem_cons_self ..),
          ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem containsAny_mkUnion_false (xs : List S1Type)
    (h : ∀ x ∈ xs, containsAny x = false) :
    containsAny (mkUnion xs) = false := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    cases rest with
    | nil => exact h x (List.mem_cons_self ..)
    | cons y ys =>
      simp only [mkUnion, containsAny]
      exact containsAnyList_false_of_forall (x :: y :: ys) h

/-- **Theorem (`unionMerge_preserves_anyFree`)**:
    Merging two `#any`-free types NEVER introduces or erases to `#any`. -/
theorem unionMerge_preserves_anyFree {t₁ t₂ : S1Type}
    (h₁ : anyFree t₁) (h₂ : anyFree t₂) : anyFree (unionMerge t₁ t₂) := by
  unfold anyFree unionMerge
  apply containsAny_mkUnion_false
  intro x hx
  have hx' := (mem_dedupList_iff x _).mp hx
  rcases List.mem_append.mp hx' with h1 | h2
  · exact containsAny_flatten_false t₁ h₁ x h1
  · exact containsAny_flatten_false t₂ h₂ x h2

theorem unionMerge_ne_any {t₁ t₂ : S1Type}
    (h₁ : anyFree t₁) (h₂ : anyFree t₂) : unionMerge t₁ t₂ ≠ .anyTy :=
  anyFree_ne_any (unionMerge_preserves_anyFree h₁ h₂)

/-- **Theorem (`unionAll_preserves_every_atom`)**:
    For any list of branch types `ts`, if `unionAll ts = some u`, then every atom
    present in any reachable branch `t ∈ ts` is preserved in `u`. -/
theorem unionAll_preserves_every_atom (ts : List S1Type) (u : S1Type)
    (h : unionAll ts = some u) :
    ∀ t ∈ ts, ∀ a : AtomId, hasAtom a t = true → hasAtom a u = true := by
  induction ts generalizing u with
  | nil => simp [unionAll] at h
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp [unionAll] at h
      subst h
      intro t ht a ha
      simp at ht
      subst ht
      exact ha
    | cons y ys =>
      simp only [unionAll] at h
      cases hrec : unionAll (y :: ys) with
      | none =>
        exfalso
        cases ys with
        | nil => simp [unionAll] at hrec
        | cons z zs =>
          simp only [unionAll] at hrec
          split at hrec <;> simp at hrec
      | some u' =>
        rw [hrec] at h
        simp at h
        subst h
        intro t ht a ha
        rcases List.mem_cons.mp ht with rfl | hmem
        · exact unionMerge_preserves_atom_left a t u' ha
        · exact unionMerge_preserves_atom_right a x u' (ih u' hrec t hmem a ha)

/-- **Theorem (`unionAll_preserves_anyFree`)**:
    If every reachable branch type in `ts` is `#any`-free and `unionAll ts = some u`,
    then `u` is `#any`-free (and in particular `u ≠ .anyTy`). -/
theorem unionAll_preserves_anyFree (ts : List S1Type) (u : S1Type)
    (h : unionAll ts = some u) (hall : ∀ t ∈ ts, anyFree t) :
    anyFree u := by
  induction ts generalizing u with
  | nil => simp [unionAll] at h
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp [unionAll] at h
      subst h
      exact hall x (List.mem_cons_self ..)
    | cons y ys =>
      simp only [unionAll] at h
      cases hrec : unionAll (y :: ys) with
      | none =>
        rw [hrec] at h
        simp at h
        subst h
        exact hall x (List.mem_cons_self ..)
      | some u' =>
        rw [hrec] at h
        simp at h
        subst h
        apply unionMerge_preserves_anyFree
        · exact hall x (List.mem_cons_self ..)
        · exact ih u' hrec (fun t ht => hall t (List.mem_cons_of_mem x ht))

/-! ============================================================================
    PART 3: FAILURE-ATOM REMOVAL FOR `else` HANDLERS
    ============================================================================ -/

/-- Filter predicate keeping members of a union that are NOT handled bare atoms. -/
def keepUnhandled (handled : List AtomId) : S1Type → Bool
  | .atomTy a => !(handled.contains a)
  | _ => true

/-- Remove all bare atoms listed in `handled` from a union type `t`. -/
def removeHandledAtoms (t : S1Type) (handled : List AtomId) : Option S1Type :=
  match (flattenMembers t).filter (keepUnhandled handled) with
  | [] => none
  | xs => some (mkUnion (dedupList xs))

/-- Failure atoms present in `t` that are NOT covered by `handled`. -/
def missingFailureAtoms (t : S1Type) (handled : List AtomId) : List AtomId :=
  (failureAtomsOf t).filter (fun a => !(handled.contains a))

theorem removeHandledAtoms_preserves_unhandled_atom (t : S1Type) (handled : List AtomId)
    (a : AtomId) (ha : hasAtom a t = true) (hnot : handled.contains a = false) :
    ∃ rem, removeHandledAtoms t handled = some rem ∧ hasAtom a rem = true := by
  unfold removeHandledAtoms
  have hmem : .atomTy a ∈ flattenMembers t := (hasAtom_iff_mem_flatten a t).mp ha
  have hkeep : .atomTy a ∈ (flattenMembers t).filter (keepUnhandled handled) := by
    rw [List.mem_filter]
    exact ⟨hmem, by rw [keepUnhandled, hnot]; rfl⟩
  generalize hrlDef : (flattenMembers t).filter (keepUnhandled handled) = remList at hkeep ⊢
  cases remList with
  | nil => exact False.elim (List.not_mem_nil hkeep)
  | cons r rs =>
    refine ⟨mkUnion (dedupList (r :: rs)), rfl, ?_⟩
    rw [hasAtom_iff_mem_flatten]
    have hdne : dedupList (r :: rs) ≠ [] := by
      intro heq
      have h0 : r ∈ dedupList (r :: rs) := (mem_dedupList_iff r _).mpr (List.mem_cons_self ..)
      rw [heq] at h0
      exact List.not_mem_nil h0
    have hflat : ∀ y ∈ dedupList (r :: rs), ∀ ms, y ≠ .unionTy ms := by
      intro y hy ms
      have hy1 : y ∈ r :: rs := (mem_dedupList_iff y _).mp hy
      rw [← hrlDef] at hy1
      exact flattenMembers_not_union t y (List.mem_filter.mp hy1).1 ms
    rw [flatten_mkUnion_flat _ hdne hflat, mem_dedupList_iff]
    exact hkeep

theorem removeHandledAtoms_eliminates_handled_atom (t : S1Type) (handled : List AtomId)
    (rem : S1Type) (hrem : removeHandledAtoms t handled = some rem)
    (a : AtomId) (hhand : handled.contains a = true) :
    hasAtom a rem = false := by
  unfold removeHandledAtoms at hrem
  generalize hrlDef : (flattenMembers t).filter (keepUnhandled handled) = remList at hrem
  cases remList with
  | nil => simp at hrem
  | cons r rs =>
    simp at hrem
    subst hrem
    cases hchk : hasAtom a (mkUnion (dedupList (r :: rs))) with
    | false => rfl
    | true =>
      exfalso
      rw [hasAtom_iff_mem_flatten] at hchk
      have hdne : dedupList (r :: rs) ≠ [] := by
        intro heq
        have h0 : r ∈ dedupList (r :: rs) := (mem_dedupList_iff r _).mpr (List.mem_cons_self ..)
        rw [heq] at h0
        exact List.not_mem_nil h0
      have hflat : ∀ y ∈ dedupList (r :: rs), ∀ ms, y ≠ .unionTy ms := by
        intro y hy ms
        have hy1 : y ∈ r :: rs := (mem_dedupList_iff y _).mp hy
        rw [← hrlDef] at hy1
        exact flattenMembers_not_union t y (List.mem_filter.mp hy1).1 ms
      rw [flatten_mkUnion_flat _ hdne hflat, mem_dedupList_iff, ← hrlDef] at hchk
      have hf := (List.mem_filter.mp hchk).2
      rw [keepUnhandled, hhand] at hf; exact Bool.false_ne_true hf

theorem removeHandledAtoms_preserves_anyFree (t : S1Type) (handled : List AtomId)
    (rem : S1Type) (ht : anyFree t) (hrem : removeHandledAtoms t handled = some rem) :
    anyFree rem := by
  unfold removeHandledAtoms at hrem
  generalize hrlDef : (flattenMembers t).filter (keepUnhandled handled) = remList at hrem
  cases remList with
  | nil => simp at hrem
  | cons r rs =>
    simp at hrem
    subst hrem
    unfold anyFree
    apply containsAny_mkUnion_false
    intro x hx
    have hx1 : x ∈ r :: rs := (mem_dedupList_iff x _).mp hx
    rw [← hrlDef] at hx1
    exact containsAny_flatten_false t ht x (List.mem_filter.mp hx1).1

theorem missingFailureAtoms_nil_iff (t : S1Type) (handled : List AtomId) :
    missingFailureAtoms t handled = [] ↔
      ∀ a : AtomId, hasAtom a t = true → isFailureAtom a = true → handled.contains a = true := by
  unfold missingFailureAtoms
  constructor
  · intro h a ha hfail
    have hmem : a ∈ failureAtomsOf t := (mem_failureAtomsOf_iff a t).mpr ⟨ha, hfail⟩
    cases hc : handled.contains a with
    | true => rfl
    | false =>
      exfalso
      have hfilt : a ∈ (failureAtomsOf t).filter (fun b => !(handled.contains b)) := by
        rw [List.mem_filter]
        refine ⟨hmem, ?_⟩
        rw [hc]
        rfl
      rw [h] at hfilt
      exact List.not_mem_nil hfilt
  · intro hall
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    rw [List.mem_filter] at ha
    rcases ha with ⟨hmem, hnot⟩
    have ⟨hhas, hfail⟩ := (mem_failureAtomsOf_iff a t).mp hmem
    have hc := hall a hhas hfail
    rw [hc] at hnot
    exact Bool.false_ne_true hnot

/-! ============================================================================
    PART 4: LAMBDA BODY AST, ERROR MODEL, & BODY-FIRST RETURN-TYPE INFERENCE
    ============================================================================ -/

abbrev VarId := Nat
abbrev TypeEnv := VarId → Option S1Type

/-- Structured fail-closed inference errors. -/
inductive InferError where
  | unboundVar (x : VarId)
  | anyLeakDetected
  | missingElseBranch
  | missingElseHandler (missing : List AtomId)
  | emptyMatchArms
  | invalidIndexTarget
  | invalidMapTarget
  | typeMismatch
  deriving Repr, BEq, DecidableEq

instance [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error e1, .error e2 =>
    if h : e1 = e2 then isTrue (congrArg Except.error h)
    else isFalse (fun heq => by injection heq with h'; exact h h')
  | .ok v1, .ok v2 =>
    if h : v1 = v2 then isTrue (congrArg Except.ok h)
    else isFalse (fun heq => by injection heq with h'; exact h h')
  | .error _, .ok _ => isFalse (fun h => by cases h)
  | .ok _, .error _ => isFalse (fun h => by cases h)


/-- Lambda body expression language modeling Zed Stage 1 expressions, branches,
    early returns, failure-producing operations, and `else` handlers. -/
inductive LamExpr where
  | litInt (n : Int)
  | litBool (b : Bool)
  | litStr (s : Nat)
  | litUnit
  | var (x : VarId)
  | atomLit (a : AtomId)
  | atomWrap (a : AtomId) (payload : LamExpr)
  | arrIndex (arr : LamExpr) (idx : LamExpr)
  | mapGet (mp : LamExpr) (key : LamExpr)
  | intDiv (lhs : LamExpr) (rhs : LamExpr)
  | ifExpr (cond : LamExpr) (thenBr : LamExpr) (elseBr : LamExpr)
  | ifWithoutElse (cond : LamExpr) (thenBr : LamExpr)
  | matchExpr (scrut : LamExpr) (arms : List LamExpr)
  | earlyReturn (val : LamExpr)
  | seq (first : LamExpr) (second : LamExpr)
  | elseHandle (target : LamExpr) (handlers : List (AtomId × LamExpr)) (requireAll : Bool)
  deriving Repr

/-- Merge an optional remaining type with a list of handler result types. -/
def mergeOptionalWithList (base : Option S1Type) (hs : List S1Type) : Option S1Type :=
  match base with
  | none => unionAll hs
  | some b => unionAll (b :: hs)

/-- Body-first type and failure-atom inference for a lambda body expression.
    Every branch, early return, and failure site contributes to the canonical union;
    `#any` is strictly rejected; missing `else` branches and missing strict `else` handlers
    are rejected fail-closed. -/
def inferBody (env : TypeEnv) : LamExpr → Except InferError S1Type
  | .litInt _ => .ok .intTy
  | .litBool _ => .ok .boolTy
  | .litStr _ => .ok .strTy
  | .litUnit => .ok .unitTy
  | .var x =>
    match env x with
    | none => .error (.unboundVar x)
    | some ty =>
      if containsAny ty then .error .anyLeakDetected else .ok ty
  | .atomLit a => .ok (.atomTy a)
  | .atomWrap a payload =>
    match inferBody env payload with
    | .error e => .error e
    | .ok pty =>
      if containsAny pty then .error .anyLeakDetected else .ok (.atomValTy a pty)
  | .arrIndex arr idx =>
    match inferBody env arr, inferBody env idx with
    | .error e, _ => .error e
    | _, .error e => .error e
    | .ok (.arrayTy elem), .ok .intTy =>
      if containsAny elem then .error .anyLeakDetected
      else .ok (unionMerge elem (.atomTy ATOM_OUT_OF_BOUNDS))
    | .ok _, .ok _ => .error .invalidIndexTarget
  | .mapGet mp key =>
    match inferBody env mp, inferBody env key with
    | .error e, _ => .error e
    | _, .error e => .error e
    | .ok (.mapTy kty vty), .ok argTy =>
      if kty != argTy then .error .typeMismatch
      else if containsAny vty then .error .anyLeakDetected
      else .ok (unionMerge vty (.atomTy ATOM_NOT_FOUND))
    | .ok _, .ok _ => .error .invalidMapTarget
  | .intDiv lhs rhs =>
    match inferBody env lhs, inferBody env rhs with
    | .error e, _ => .error e
    | _, .error e => .error e
    | .ok .intTy, .ok .intTy => .ok (unionMerge .intTy (.atomTy ATOM_DIV_BY_ZERO))
    | .ok _, .ok _ => .error .typeMismatch
  | .ifExpr (.litBool true) thenBr _ => inferBody env thenBr
  | .ifExpr (.litBool false) _ elseBr => inferBody env elseBr
  | .ifExpr cond thenBr elseBr =>
    match inferBody env cond with
    | .error e => .error e
    | .ok .boolTy =>
      match inferBody env thenBr, inferBody env elseBr with
      | .error e, _ => .error e
      | _, .error e => .error e
      | .ok t1, .ok t2 => .ok (unionMerge t1 t2)
    | .ok _ => .error .typeMismatch
  | .ifWithoutElse _ _ =>
    .error .missingElseBranch
  | .matchExpr scrut arms =>
    match inferBody env scrut with
    | .error e => .error e
    | .ok _ =>
      match inferArms env arms with
      | .error e => .error e
      | .ok armTys =>
        match unionAll armTys with
        | none => .error .emptyMatchArms
        | some u => .ok u
  | .earlyReturn val => inferBody env val
  | .seq (.earlyReturn val) _ => inferBody env val
  | .seq (.ifExpr cond (.earlyReturn val) .litUnit) second =>
    match inferBody env cond with
    | .error e => .error e
    | .ok .boolTy =>
      match inferBody env val, inferBody env second with
      | .error e, _ => .error e
      | _, .error e => .error e
      | .ok tRet, .ok tCont => .ok (unionMerge tRet tCont)
    | .ok _ => .error .typeMismatch
  | .seq first second =>
    match inferBody env first with
    | .error e => .error e
    | .ok _ => inferBody env second
  | .elseHandle target handlers requireAll =>
    match inferBody env target with
    | .error e => .error e
    | .ok targetTy =>
      let handledAtoms := handlers.map Prod.fst
      let missing := missingFailureAtoms targetTy handledAtoms
      if requireAll && !missing.isEmpty then
        .error (.missingElseHandler missing)
      else
        match inferHandlers env handlers with
        | .error e => .error e
        | .ok handlerTys =>
          let remOpt := removeHandledAtoms targetTy handledAtoms
          match mergeOptionalWithList remOpt handlerTys with
          | none => .ok targetTy
          | some u => .ok u
where
  inferArms (env : TypeEnv) : List LamExpr → Except InferError (List S1Type)
    | [] => .ok []
    | a :: as =>
      match inferBody env a, inferArms env as with
      | .error e, _ => .error e
      | _, .error e => .error e
      | .ok t, .ok ts => .ok (t :: ts)
  inferHandlers (env : TypeEnv) : List (AtomId × LamExpr) → Except InferError (List S1Type)
    | [] => .ok []
    | (_, h) :: hs =>
      match inferBody env h, inferHandlers env hs with
      | .error e, _ => .error e
      | _, .error e => .error e
      | .ok t, .ok ts => .ok (t :: ts)


theorem inferBody_ifExpr_general (env : TypeEnv) (cond thenBr elseBr : LamExpr)
    (h1 : cond ≠ .litBool true) (h2 : cond ≠ .litBool false) :
    inferBody env (.ifExpr cond thenBr elseBr) =
      match inferBody env cond with
      | .error e => .error e
      | .ok .boolTy =>
        match inferBody env thenBr, inferBody env elseBr with
        | .error e, _ => .error e
        | _, .error e => .error e
        | .ok t1, .ok t2 => .ok (unionMerge t1 t2)
      | .ok _ => .error .typeMismatch := by
  cases cond with
  | litBool b => cases b <;> first | exact False.elim (h1 rfl) | exact False.elim (h2 rfl)
  | _ => rfl

theorem inferBody_seq_normal (env : TypeEnv) (first second : LamExpr)
    (h1 : ∀ x, first ≠ .earlyReturn x)
    (h2 : ∀ c x, first ≠ .ifExpr c (.earlyReturn x) .litUnit) :
    inferBody env (.seq first second) =
      match inferBody env first with
      | .error e => .error e
      | .ok _ => inferBody env second := by
  cases first with
  | earlyReturn x => exact False.elim (h1 x rfl)
  | ifExpr c t e =>
    cases t with
    | earlyReturn x =>
      cases e with
      | litUnit => exact False.elim (h2 c x rfl)
      | _ => rfl
    | _ => rfl
  | _ => rfl

/-- **Theorem (`inferBody_anyFree`)**:
    Every type successfully inferred by `inferBody` is strictly `#any`-free
    (never erases any branch, payload, or failure atom to `#any`). -/
theorem inferBody_anyFree (env : TypeEnv) :
    ∀ e : LamExpr, ∀ ty : S1Type, inferBody env e = .ok ty → anyFree ty
  | .litInt _, ty, h => by simp [inferBody] at h; subst h; rfl
  | .litBool _, ty, h => by simp [inferBody] at h; subst h; rfl
  | .litStr _, ty, h => by simp [inferBody] at h; subst h; rfl
  | .litUnit, ty, h => by simp [inferBody] at h; subst h; rfl
  | .var x, ty, h => by
    simp only [inferBody] at h
    cases hx : env x with
    | none => simp [hx] at h
    | some t =>
      simp only [hx] at h
      split at h
      · simp at h
      · simp at h; subst h
        rename_i hc
        simpa [anyFree] using hc
  | .atomLit _, ty, h => by simp [inferBody] at h; subst h; rfl
  | .atomWrap a p, ty, h => by
    simp only [inferBody] at h
    cases hp : inferBody env p with
    | error e => simp [hp] at h
    | ok pty =>
      simp only [hp] at h
      split at h
      · simp at h
      · simp at h; subst h
        rename_i hc
        simpa [anyFree, containsAny] using hc
  | .arrIndex arr idx, ty, h => by
    simp only [inferBody] at h
    cases ha : inferBody env arr with
    | error e => simp [ha] at h
    | ok aty =>
      cases hi : inferBody env idx with
      | error e => simp [ha, hi] at h
      | ok ity =>
        simp only [ha, hi] at h
        cases aty <;> cases ity <;> simp at h
        rename_i elem
        split at h
        · simp at h
        · simp at h; subst h
          rename_i hc
          exact unionMerge_preserves_anyFree (by simpa [anyFree] using hc) rfl
  | .mapGet mp key, ty, h => by
    simp only [inferBody] at h
    cases hm : inferBody env mp with
    | error e => simp [hm] at h
    | ok mty =>
      cases hk : inferBody env key with
      | error e => simp [hm, hk] at h
      | ok kty =>
        simp only [hm, hk] at h
        cases mty <;> simp only [] at h
        all_goals try (simp at h; done)
        rename_i mk mv
        cases hneq : (mk != kty) with
        | true => simp [hneq] at h
        | false =>
          cases hc : containsAny mv with
          | true => simp [hneq, hc] at h
          | false =>
            simp [hneq, hc] at h
            subst h
            exact unionMerge_preserves_anyFree (by exact hc) rfl
  | .intDiv lhs rhs, ty, h => by
    simp only [inferBody] at h
    cases hl : inferBody env lhs with
    | error e => simp [hl] at h
    | ok lty =>
      cases hr : inferBody env rhs with
      | error e => simp [hl, hr] at h
      | ok rty =>
        simp only [hl, hr] at h
        cases lty <;> cases rty <;> simp at h
        subst h
        exact unionMerge_preserves_anyFree rfl rfl
  | .ifExpr cond thenBr elseBr, ty, h => by
    by_cases hct : cond = .litBool true
    · subst hct; exact inferBody_anyFree env thenBr ty h
    · by_cases hcf : cond = .litBool false
      · subst hcf; exact inferBody_anyFree env elseBr ty h
      · rw [inferBody_ifExpr_general env cond thenBr elseBr hct hcf] at h
        cases hc : inferBody env cond with
        | error e => simp [hc] at h
        | ok cty =>
          rw [hc] at h
          cases cty <;> simp only [] at h
          all_goals try (simp at h; done)
          cases ht : inferBody env thenBr with
          | error e => simp [ht] at h
          | ok t1 =>
            cases he : inferBody env elseBr with
            | error e => simp [ht, he] at h
            | ok t2 =>
              simp [ht, he] at h
              subst h
              exact unionMerge_preserves_anyFree
                (inferBody_anyFree env thenBr t1 ht)
                (inferBody_anyFree env elseBr t2 he)
  | .ifWithoutElse _ _, _, h => by simp [inferBody] at h
  | .matchExpr scrut arms, ty, h => by
    simp only [inferBody] at h
    cases hs : inferBody env scrut with
    | error e => simp [hs] at h
    | ok _ =>
      simp only [hs] at h
      cases ha : inferBody.inferArms env arms with
      | error e => simp [ha] at h
      | ok armTys =>
        simp only [ha] at h
        cases hu : unionAll armTys with
        | none => simp [hu] at h
        | some u =>
          simp [hu] at h
          subst h
          exact unionAll_preserves_anyFree armTys u hu (inferArms_anyFree env arms armTys ha)
  | .earlyReturn val, ty, h => inferBody_anyFree env val ty h
  | .seq first second, ty, h => by
    by_cases hEarly : ∃ val, first = .earlyReturn val
    · rcases hEarly with ⟨val, rfl⟩
      exact inferBody_anyFree env val ty h
    · by_cases hIfRet : ∃ c val, first = .ifExpr c (.earlyReturn val) .litUnit
      · rcases hIfRet with ⟨c, val, rfl⟩
        simp only [inferBody] at h
        cases hc : inferBody env c with
        | error err => simp [hc] at h
        | ok cty =>
          rw [hc] at h
          cases cty <;> simp only [] at h
          all_goals try (simp at h; done)
          cases hv : inferBody env val with
          | error err => simp [hv] at h
          | ok tRet =>
            cases hs : inferBody env second with
            | error err => simp [hv, hs] at h
            | ok tCont =>
              simp [hv, hs] at h
              subst h
              exact unionMerge_preserves_anyFree
                (inferBody_anyFree env val tRet hv)
                (inferBody_anyFree env second tCont hs)
      · have h1 : ∀ x, first ≠ .earlyReturn x := fun x hx => hEarly ⟨x, hx⟩
        have h2 : ∀ c x, first ≠ .ifExpr c (.earlyReturn x) .litUnit :=
          fun c x hx => hIfRet ⟨c, x, hx⟩
        rw [inferBody_seq_normal env first second h1 h2] at h
        cases hf : inferBody env first with
        | error err => simp [hf] at h
        | ok _ => rw [hf] at h; exact inferBody_anyFree env second ty h
  | .elseHandle target handlers reqAll, ty, h => by
    simp only [inferBody] at h
    cases ht : inferBody env target with
    | error e => simp [ht] at h
    | ok targetTy =>
      simp only [ht] at h
      have hTargetFree : anyFree targetTy := inferBody_anyFree env target targetTy ht
      split at h
      · simp at h
      · cases hh : inferBody.inferHandlers env handlers with
        | error e => simp [hh] at h
        | ok hTys =>
          simp only [hh] at h
          have hHandlersFree : ∀ t ∈ hTys, anyFree t :=
            inferHandlers_anyFree env handlers hTys hh
          cases hrem : removeHandledAtoms targetTy (handlers.map Prod.fst) with
          | none =>
            simp only [hrem, mergeOptionalWithList] at h
            cases hu : unionAll hTys with
            | none => simp [hu] at h; subst h; exact hTargetFree
            | some u =>
              simp [hu] at h; subst h
              exact unionAll_preserves_anyFree hTys u hu hHandlersFree
          | some rem =>
            simp only [hrem, mergeOptionalWithList] at h
            have hRemFree : anyFree rem :=
              removeHandledAtoms_preserves_anyFree targetTy _ rem hTargetFree hrem
            cases hu : unionAll (rem :: hTys) with
            | none => simp [hu] at h; subst h; exact hTargetFree
            | some u =>
              simp [hu] at h; subst h
              apply unionAll_preserves_anyFree (rem :: hTys) u hu
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hRemFree
              · exact hHandlersFree x hx'
where
  inferArms_anyFree (env : TypeEnv) :
      ∀ arms : List LamExpr, ∀ tys : List S1Type,
        inferBody.inferArms env arms = .ok tys → ∀ t ∈ tys, anyFree t
    | [], tys, h => by simp [inferBody.inferArms] at h; subst h; intro t ht; simp at ht
    | a :: as, tys, h => by
      simp only [inferBody.inferArms] at h
      cases ha : inferBody env a with
      | error e => simp [ha] at h
      | ok ta =>
        cases has : inferBody.inferArms env as with
        | error e => simp [ha, has] at h
        | ok tas =>
          simp [ha, has] at h
          subst h
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact inferBody_anyFree env a t ha
          · exact inferArms_anyFree env as tas has t ht'
  inferHandlers_anyFree (env : TypeEnv) :
      ∀ hs : List (AtomId × LamExpr), ∀ tys : List S1Type,
        inferBody.inferHandlers env hs = .ok tys → ∀ t ∈ tys, anyFree t
    | [], tys, h => by simp [inferBody.inferHandlers] at h; subst h; intro t ht; simp at ht
    | (_, b) :: hs, tys, h => by
      simp only [inferBody.inferHandlers] at h
      cases hb : inferBody env b with
      | error e => simp [hb] at h
      | ok tb =>
        cases hhs : inferBody.inferHandlers env hs with
        | error e => simp [hb, hhs] at h
        | ok ths =>
          simp [hb, hhs] at h
          subst h
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact inferBody_anyFree env b t hb
          · exact inferHandlers_anyFree env hs ths hhs t ht'

/-- **Corollary (`inferBody_never_erases_to_any`)**:
    `inferBody` never returns `.anyTy`. -/
theorem inferBody_never_erases_to_any (env : TypeEnv) (e : LamExpr) (ty : S1Type)
    (h : inferBody env e = .ok ty) : ty ≠ .anyTy :=
  anyFree_ne_any (inferBody_anyFree env e ty h)

/-- **Theorem (`inferBody_rejects_missing_else_branch`)**:
    A value-position `if` without an `else` branch is always rejected fail-closed. -/
theorem inferBody_rejects_missing_else_branch (env : TypeEnv) (cond thenBr : LamExpr) :
    inferBody env (.ifWithoutElse cond thenBr) = .error .missingElseBranch := rfl

/-- **Theorem (`inferBody_rejects_missing_strict_else_handler`)**:
    If `target` infers `targetTy` containing a failure atom `a` that is NOT in `handlers`,
    then `elseHandle target handlers true` rejects fail-closed with `.error (.missingElseHandler _)`. -/
theorem inferBody_rejects_missing_strict_else_handler (env : TypeEnv)
    (target : LamExpr) (handlers : List (AtomId × LamExpr))
    (targetTy : S1Type) (a : AtomId)
    (ht : inferBody env target = .ok targetTy)
    (ha : hasAtom a targetTy = true)
    (hfail : isFailureAtom a = true)
    (hmiss : (handlers.map Prod.fst).contains a = false) :
    ∃ ms, ms ≠ [] ∧ a ∈ ms ∧
      inferBody env (.elseHandle target handlers true) = .error (.missingElseHandler ms) := by
  have hmem : a ∈ missingFailureAtoms targetTy (handlers.map Prod.fst) := by
    unfold missingFailureAtoms
    rw [List.mem_filter]
    refine ⟨(mem_failureAtomsOf_iff a targetTy).mpr ⟨ha, hfail⟩, ?_⟩
    rw [hmiss]
    rfl
  have hne : missingFailureAtoms targetTy (handlers.map Prod.fst) ≠ [] :=
    List.ne_nil_of_mem hmem
  refine ⟨missingFailureAtoms targetTy (handlers.map Prod.fst), hne, hmem, ?_⟩
  simp only [inferBody, ht]
  cases hml : missingFailureAtoms targetTy (handlers.map Prod.fst) with
  | nil => exact False.elim (hne hml)
  | cons _ _ => simp

/-- **Theorem (`inferBody_partial_else_preserves_unhandled_failure`)**:
    Under a partial `else` handler (`requireAll = false`), every unhandled failure atom
    from `target` is preserved in the resulting union type (never silently dropped). -/
theorem inferBody_partial_else_preserves_unhandled_failure (env : TypeEnv)
    (target : LamExpr) (handlers : List (AtomId × LamExpr))
    (targetTy resTy : S1Type) (a : AtomId)
    (ht : inferBody env target = .ok targetTy)
    (hres : inferBody env (.elseHandle target handlers false) = .ok resTy)
    (ha : hasAtom a targetTy = true)
    (hnot : (handlers.map Prod.fst).contains a = false) :
    hasAtom a resTy = true := by
  simp only [inferBody, ht, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hres
  cases hh : inferBody.inferHandlers env handlers with
  | error e => simp [hh] at hres
  | ok hTys =>
    simp only [hh] at hres
    obtain ⟨rem, hrem, hremAtom⟩ :=
      removeHandledAtoms_preserves_unhandled_atom targetTy (handlers.map Prod.fst) a ha hnot
    simp only [hrem, mergeOptionalWithList] at hres
    cases hu : unionAll (rem :: hTys) with
    | none =>
      simp [hu] at hres
      subst hres
      exact ha
    | some u =>
      simp [hu] at hres
      subst hres
      exact unionAll_preserves_every_atom (rem :: hTys) u hu rem (List.mem_cons_self ..) a hremAtom

/-! ============================================================================
    PART 5: CONCRETE OPERATIONAL SEMANTICS & TYPE/FAILURE-ATOM SOUNDNESS
    ============================================================================ -/

/-- Runtime values in the Stage 1 closure operational semantics. -/
inductive Val where
  | vInt (n : Int)
  | vBool (b : Bool)
  | vStr (s : Nat)
  | vUnit
  | vArray (elems : List Val)
  | vMap (entries : List (Val × Val))
  | vAtom (a : AtomId)
  | vAtomVal (a : AtomId) (payload : Val)
  deriving Repr

/-- Static-to-dynamic typing relation `ValHasType v ty`. -/
inductive ValHasType : Val → S1Type → Prop where
  | tInt (n : Int) : ValHasType (.vInt n) .intTy
  | tBool (b : Bool) : ValHasType (.vBool b) .boolTy
  | tStr (s : Nat) : ValHasType (.vStr s) .strTy
  | tUnit : ValHasType .vUnit .unitTy
  | tArray {elems : List Val} {e : S1Type}
      (h : ∀ v ∈ elems, ValHasType v e) :
      ValHasType (.vArray elems) (.arrayTy e)
  | tMap {entries : List (Val × Val)} {k v : S1Type}
      (hk : ∀ p ∈ entries, ValHasType p.1 k)
      (hv : ∀ p ∈ entries, ValHasType p.2 v) :
      ValHasType (.vMap entries) (.mapTy k v)
  | tAtom (a : AtomId) : ValHasType (.vAtom a) (.atomTy a)
  | tAtomVal {a : AtomId} {p : Val} {pty : S1Type}
      (hp : ValHasType p pty) :
      ValHasType (.vAtomVal a p) (.atomValTy a pty)
  | tUnion {val : Val} {m : S1Type} {ms : List S1Type}
      (hmem : m ∈ ms) (hm : ValHasType val m) :
      ValHasType val (.unionTy ms)

theorem valHasType_of_mem_flatten {v : Val} {m : S1Type} :
    ∀ {t : S1Type}, m ∈ flattenMembers t → ValHasType v m → ValHasType v t
  | .anyTy, hmem, hm => by simp [flattenMembers] at hmem; subst hmem; exact hm
  | .intTy, hmem, hm => by simp [flattenMembers] at hmem; subst hmem; exact hm
  | .boolTy, hmem, hm => by simp [flattenMembers] at hmem; subst hmem; exact hm
  | .strTy, hmem, hm => by simp [flattenMembers] at hmem; subst hmem; exact hm
  | .unitTy, hmem, hm => by simp [flattenMembers] at hmem; subst hmem; exact hm
  | .arrayTy _, hmem, hm => by simp [flattenMembers] at hmem; subst hmem; exact hm
  | .mapTy _ _, hmem, hm => by simp [flattenMembers] at hmem; subst hmem; exact hm
  | .atomTy _, hmem, hm => by simp [flattenMembers] at hmem; subst hmem; exact hm
  | .atomValTy _ _, hmem, hm => by simp [flattenMembers] at hmem; subst hmem; exact hm
  | .unionTy ms, hmem, hm => valHasType_of_mem_flattenList ms hmem hm
where
  valHasType_of_mem_flattenList :
      ∀ ms : List S1Type, m ∈ flattenMembers.flattenList ms →
        ValHasType v m → ValHasType v (.unionTy ms)
    | [], hmem, _ => by simp [flattenMembers.flattenList] at hmem
    | x :: xs, hmem, hm => by
      simp [flattenMembers.flattenList] at hmem
      rcases hmem with h1 | h2
      · exact ValHasType.tUnion (List.mem_cons_self ..) (valHasType_of_mem_flatten h1 hm)
      · have ih := valHasType_of_mem_flattenList xs h2 hm
        cases ih with
        | tUnion hmx hvm => exact ValHasType.tUnion (List.mem_cons_of_mem x hmx) hvm

theorem valHasType_exists_mem_flatten {v : Val} {t : S1Type}
    (hv : ValHasType v t) : ∃ m ∈ flattenMembers t, ValHasType v m := by
  induction hv with
  | tInt n => exact ⟨.intTy, by simp [flattenMembers], ValHasType.tInt n⟩
  | tBool b => exact ⟨.boolTy, by simp [flattenMembers], ValHasType.tBool b⟩
  | tStr s => exact ⟨.strTy, by simp [flattenMembers], ValHasType.tStr s⟩
  | tUnit => exact ⟨.unitTy, by simp [flattenMembers], ValHasType.tUnit⟩
  | tArray h => exact ⟨.arrayTy _, by simp [flattenMembers], ValHasType.tArray h⟩
  | tMap hk hv => exact ⟨.mapTy _ _, by simp [flattenMembers], ValHasType.tMap hk hv⟩
  | tAtom a => exact ⟨.atomTy a, by simp [flattenMembers], ValHasType.tAtom a⟩
  | tAtomVal hp => exact ⟨.atomValTy _ _, by simp [flattenMembers], ValHasType.tAtomVal hp⟩
  | tUnion hmem hm ih =>
    rcases ih with ⟨m0, hm0, hvm0⟩
    exact ⟨m0, mem_flattenList_of_mem _ hmem hm0, hvm0⟩
where
  mem_flattenList_of_mem {m0 m : S1Type} :
      ∀ ms : List S1Type, m ∈ ms → m0 ∈ flattenMembers m →
        m0 ∈ flattenMembers.flattenList ms
    | [], hm, _ => by simp at hm
    | x :: xs, hm, hm0 => by
      simp [flattenMembers.flattenList]
      rcases List.mem_cons.mp hm with rfl | hxs
      · exact Or.inl hm0
      · exact Or.inr (mem_flattenList_of_mem xs hxs hm0)

theorem valHasType_unionMerge_left {v : Val} {t₁ t₂ : S1Type}
    (hv : ValHasType v t₁) : ValHasType v (unionMerge t₁ t₂) := by
  rcases valHasType_exists_mem_flatten hv with ⟨m, hm, hvm⟩
  have hne : flattenMembers t₁ ≠ [] := List.ne_nil_of_mem hm
  have hmem := (mem_flatten_unionMerge_iff m t₁ t₂ (Or.inl hne)).mpr (Or.inl hm)
  exact valHasType_of_mem_flatten hmem hvm

theorem valHasType_unionMerge_right {v : Val} {t₁ t₂ : S1Type}
    (hv : ValHasType v t₂) : ValHasType v (unionMerge t₁ t₂) := by
  rcases valHasType_exists_mem_flatten hv with ⟨m, hm, hvm⟩
  have hne : flattenMembers t₂ ≠ [] := List.ne_nil_of_mem hm
  have hmem := (mem_flatten_unionMerge_iff m t₁ t₂ (Or.inr hne)).mpr (Or.inr hm)
  exact valHasType_of_mem_flatten hmem hvm

theorem valHasType_unionAll {v : Val} {t u : S1Type} {ts : List S1Type}
    (hu : unionAll ts = some u) (hmem : t ∈ ts) (hv : ValHasType v t) :
    ValHasType v u := by
  induction ts generalizing u with
  | nil => simp [unionAll] at hu
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp [unionAll] at hu
      subst hu
      simp at hmem
      subst hmem
      exact hv
    | cons y ys =>
      simp only [unionAll] at hu
      cases hrec : unionAll (y :: ys) with
      | none =>
        exfalso
        cases ys with
        | nil => simp [unionAll] at hrec
        | cons z zs =>
          simp only [unionAll] at hrec
          split at hrec <;> simp at hrec
      | some u' =>
        rw [hrec] at hu
        simp at hu
        subst hu
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact valHasType_unionMerge_left hv
        · exact valHasType_unionMerge_right (ih hrec hmem')

theorem valHasType_vAtom_implies_hasAtom {a : AtomId} {t : S1Type}
    (hv : ValHasType (.vAtom a) t) : hasAtom a t = true := by
  rcases valHasType_exists_mem_flatten hv with ⟨m, hm, hvm⟩
  cases hvm with
  | tAtom => exact (hasAtom_iff_mem_flatten a t).mpr hm
  | tUnion _ _ => exact False.elim (flattenMembers_not_union t _ hm _ rfl)

theorem valHasType_removeHandledAtoms {v : Val} {t rem : S1Type} {handled : List AtomId}
    (hv : ValHasType v t)
    (hnotHandled : ∀ a, v = .vAtom a → handled.contains a = false)
    (hrem : removeHandledAtoms t handled = some rem) :
    ValHasType v rem := by
  rcases valHasType_exists_mem_flatten hv with ⟨m, hm, hvm⟩
  have hkeep : m ∈ (flattenMembers t).filter (keepUnhandled handled) := by
    rw [List.mem_filter]
    refine ⟨hm, ?_⟩
    cases m with
    | atomTy b =>
      cases hvm with
      | tAtom =>
        have hc := hnotHandled b rfl
        rw [keepUnhandled, hc]; rfl
    | _ => rfl
  unfold removeHandledAtoms at hrem
  generalize hrlDef : (flattenMembers t).filter (keepUnhandled handled) = remList at hkeep hrem
  cases remList with
  | nil => exact False.elim (List.not_mem_nil hkeep)
  | cons r rs =>
    simp at hrem
    subst hrem
    have hdne : dedupList (r :: rs) ≠ [] := by
      intro heq
      have h0 : r ∈ dedupList (r :: rs) := (mem_dedupList_iff r _).mpr (List.mem_cons_self ..)
      rw [heq] at h0
      exact List.not_mem_nil h0
    have hflat : ∀ y ∈ dedupList (r :: rs), ∀ ms, y ≠ .unionTy ms := by
      intro y hy ms
      have hy1 : y ∈ r :: rs := (mem_dedupList_iff y _).mp hy
      rw [← hrlDef] at hy1
      exact flattenMembers_not_union t y (List.mem_filter.mp hy1).1 ms
    have hm' : m ∈ flattenMembers (mkUnion (dedupList (r :: rs))) := by
      rw [flatten_mkUnion_flat _ hdne hflat, mem_dedupList_iff]
      exact hkeep
    exact valHasType_of_mem_flatten hm' hvm

/-- Runtime value environment. -/
abbrev ValEnv := VarId → Option Val

/-- Environment typing invariant. -/
def EnvTyped (venv : ValEnv) (tenv : TypeEnv) : Prop :=
  ∀ x ty, tenv x = some ty → ∃ v, venv x = some v ∧ ValHasType v ty

/-- Big-step operational semantics for `LamExpr`.
    Captures in-bounds/out-of-bounds array indexing, map hit/miss, division by zero,
    dynamic branches, early returns, and `else` handler dispatch. -/
inductive Eval (venv : ValEnv) : LamExpr → Val → Prop where
  | eLitInt (n : Int) : Eval venv (.litInt n) (.vInt n)
  | eLitBool (b : Bool) : Eval venv (.litBool b) (.vBool b)
  | eLitStr (s : Nat) : Eval venv (.litStr s) (.vStr s)
  | eLitUnit : Eval venv .litUnit .vUnit
  | eVar {x : VarId} {v : Val} (h : venv x = some v) : Eval venv (.var x) v
  | eAtomLit (a : AtomId) : Eval venv (.atomLit a) (.vAtom a)
  | eAtomWrap {a : AtomId} {p : LamExpr} {v : Val}
      (hp : Eval venv p v) : Eval venv (.atomWrap a p) (.vAtomVal a v)
  | eArrIndexHit {arr idx : LamExpr} {elems : List Val} {i : Int} {v : Val}
      (ha : Eval venv arr (.vArray elems))
      (hi : Eval venv idx (.vInt i))
      (hmem : v ∈ elems) :
      Eval venv (.arrIndex arr idx) v
  | eArrIndexOob {arr idx : LamExpr} {elems : List Val} {i : Int}
      (ha : Eval venv arr (.vArray elems))
      (hi : Eval venv idx (.vInt i)) :
      Eval venv (.arrIndex arr idx) (.vAtom ATOM_OUT_OF_BOUNDS)
  | eMapGetHit {mp key : LamExpr} {entries : List (Val × Val)} {kv vv : Val}
      (hm : Eval venv mp (.vMap entries))
      (hk : Eval venv key kv)
      (hmem : (kv, vv) ∈ entries) :
      Eval venv (.mapGet mp key) vv
  | eMapGetMiss {mp key : LamExpr} {entries : List (Val × Val)} {kv : Val}
      (hm : Eval venv mp (.vMap entries))
      (hk : Eval venv key kv) :
      Eval venv (.mapGet mp key) (.vAtom ATOM_NOT_FOUND)
  | eIntDivOk {lhs rhs : LamExpr} {a b : Int}
      (hl : Eval venv lhs (.vInt a))
      (hr : Eval venv rhs (.vInt b))
      (hb : b ≠ 0) :
      Eval venv (.intDiv lhs rhs) (.vInt (a / b))
  | eIntDivZero {lhs rhs : LamExpr} {a : Int}
      (hl : Eval venv lhs (.vInt a))
      (hr : Eval venv rhs (.vInt 0)) :
      Eval venv (.intDiv lhs rhs) (.vAtom ATOM_DIV_BY_ZERO)
  | eIfTrue {cond t e : LamExpr} {v : Val}
      (hc : Eval venv cond (.vBool true))
      (ht : Eval venv t v) :
      Eval venv (.ifExpr cond t e) v
  | eIfFalse {cond t e : LamExpr} {v : Val}
      (hc : Eval venv cond (.vBool false))
      (he : Eval venv e v) :
      Eval venv (.ifExpr cond t e) v
  | eMatchArm {scrut arm : LamExpr} {arms : List LamExpr} {vs v : Val}
      (hs : Eval venv scrut vs)
      (hmem : arm ∈ arms)
      (ha : Eval venv arm v) :
      Eval venv (.matchExpr scrut arms) v
  | eEarlyReturn {val : LamExpr} {v : Val}
      (hv : Eval venv val v) :
      Eval venv (.earlyReturn val) v
  | eSeqEarlyReturn {val second : LamExpr} {v : Val}
      (hv : Eval venv val v) :
      Eval venv (.seq (.earlyReturn val) second) v
  | eSeqIfReturnTaken {cond val second : LamExpr} {v : Val}
      (hc : Eval venv cond (.vBool true))
      (hv : Eval venv val v) :
      Eval venv (.seq (.ifExpr cond (.earlyReturn val) .litUnit) second) v
  | eSeqIfReturnSkip {cond val second : LamExpr} {v : Val}
      (hc : Eval venv cond (.vBool false))
      (hs : Eval venv second v) :
      Eval venv (.seq (.ifExpr cond (.earlyReturn val) .litUnit) second) v
  | eSeqNormal {first second : LamExpr} {v1 v2 : Val}
      (hnotEarly : ∀ x, first ≠ .earlyReturn x)
      (hnotIfRet : ∀ c x, first ≠ .ifExpr c (.earlyReturn x) .litUnit)
      (h1 : Eval venv first v1)
      (h2 : Eval venv second v2) :
      Eval venv (.seq first second) v2
  | eElseHandled {target hBody : LamExpr} {handlers : List (AtomId × LamExpr)}
      {reqAll : Bool} {a : AtomId} {v : Val}
      (ht : Eval venv target (.vAtom a))
      (hmem : (a, hBody) ∈ handlers)
      (hh : Eval venv hBody v) :
      Eval venv (.elseHandle target handlers reqAll) v
  | eElsePassThrough {target : LamExpr} {handlers : List (AtomId × LamExpr)}
      {reqAll : Bool} {v : Val}
      (ht : Eval venv target v)
      (hnotHandled : ∀ a, v = .vAtom a → (handlers.map Prod.fst).contains a = false) :
      Eval venv (.elseHandle target handlers reqAll) v

theorem inferArms_mem_lookup (env : TypeEnv) {arms : List LamExpr} {armTys : List S1Type}
    (h : inferBody.inferArms env arms = .ok armTys) {arm : LamExpr} (hmem : arm ∈ arms) :
    ∃ t ∈ armTys, inferBody env arm = .ok t := by
  induction arms generalizing armTys with
  | nil => simp at hmem
  | cons a as ih =>
    simp only [inferBody.inferArms] at h
    cases ha : inferBody env a with
    | error e => simp [ha] at h
    | ok ta =>
      cases has : inferBody.inferArms env as with
      | error e => simp [ha, has] at h
      | ok tas =>
        simp [ha, has] at h
        subst h
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact ⟨ta, List.mem_cons_self .., ha⟩
        · rcases ih has hmem' with ⟨t, ht, hok⟩
          exact ⟨t, List.mem_cons_of_mem ta ht, hok⟩

theorem inferHandlers_mem_lookup (env : TypeEnv)
    {handlers : List (AtomId × LamExpr)} {hTys : List S1Type}
    (h : inferBody.inferHandlers env handlers = .ok hTys)
    {a : AtomId} {hBody : LamExpr} (hmem : (a, hBody) ∈ handlers) :
    ∃ t ∈ hTys, inferBody env hBody = .ok t := by
  induction handlers generalizing hTys with
  | nil => simp at hmem
  | cons p ps ih =>
    cases p with
    | mk aid body =>
      simp only [inferBody.inferHandlers] at h
      cases hb : inferBody env body with
      | error e => simp [hb] at h
      | ok tb =>
        cases hps : inferBody.inferHandlers env ps with
        | error e => simp [hb, hps] at h
        | ok tps =>
          simp [hb, hps] at h
          subst h
          rcases List.mem_cons.mp hmem with heq | hmem'
          · injection heq with _ hbody
            subst hbody
            exact ⟨tb, List.mem_cons_self .., hb⟩
          · rcases ih hps hmem' with ⟨t, ht, hok⟩
            exact ⟨t, List.mem_cons_of_mem tb ht, hok⟩

theorem valHasType_array_inv {elems : List Val} {t : S1Type}
    (hv : ValHasType (.vArray elems) (.arrayTy t)) :
    ∀ v ∈ elems, ValHasType v t := by
  cases hv with
  | tArray h => exact h

theorem valHasType_map_inv {entries : List (Val × Val)} {k v : S1Type}
    (hv : ValHasType (.vMap entries) (.mapTy k v)) :
    ∀ p ∈ entries, ValHasType p.2 v := by
  cases hv with
  | tMap _ hval => exact hval

/-- **Master Operational Soundness Theorem (`inferBody_sound`)**:
    Under a well-typed environment, if `inferBody tenv e = .ok ty` and `Eval venv e v`,
    then `ValHasType v ty`. -/
theorem inferBody_sound {venv : ValEnv} {tenv : TypeEnv}
    (henv : EnvTyped venv tenv) {e : LamExpr} {v : Val}
    (heval : Eval venv e v) :
    ∀ {ty : S1Type}, inferBody tenv e = .ok ty → ValHasType v ty := by
  induction heval with
  | eLitInt n => intro ty h; simp [inferBody] at h; subst h; exact ValHasType.tInt n
  | eLitBool b => intro ty h; simp [inferBody] at h; subst h; exact ValHasType.tBool b
  | eLitStr s => intro ty h; simp [inferBody] at h; subst h; exact ValHasType.tStr s
  | eLitUnit => intro ty h; simp [inferBody] at h; subst h; exact ValHasType.tUnit
  | @eVar x val hlookup =>
    intro ty h
    simp only [inferBody] at h
    cases hx : tenv x with
    | none => simp [hx] at h
    | some t =>
      simp only [hx] at h
      split at h
      · simp at h
      · simp at h; subst h
        obtain ⟨v', hv', hvt⟩ := henv x t hx
        rw [hlookup] at hv'
        injection hv' with heq
        subst heq
        exact hvt
  | eAtomLit a => intro ty h; simp [inferBody] at h; subst h; exact ValHasType.tAtom a
  | @eAtomWrap a p pv _ ih =>
    intro ty h
    simp only [inferBody] at h
    cases hp : inferBody tenv p with
    | error e => simp [hp] at h
    | ok pty =>
      simp only [hp] at h
      split at h
      · simp at h
      · simp at h; subst h
        exact ValHasType.tAtomVal (ih hp)
  | @eArrIndexHit arr idx elems i val _ _ hmem iha _ =>
    intro ty h
    simp only [inferBody] at h
    cases ha : inferBody tenv arr with
    | error e => simp [ha] at h
    | ok aty =>
      cases hi : inferBody tenv idx with
      | error e => simp [ha, hi] at h
      | ok ity =>
        simp only [ha, hi] at h
        cases aty <;> cases ity <;> simp at h
        split at h
        · simp at h
        · simp at h; subst h
          have harr := iha ha
          exact valHasType_unionMerge_left (valHasType_array_inv harr _ hmem)
  | @eArrIndexOob arr idx elems i _ _ _ _ =>
    intro ty h
    simp only [inferBody] at h
    cases ha : inferBody tenv arr with
    | error e => simp [ha] at h
    | ok aty =>
      cases hi : inferBody tenv idx with
      | error e => simp [ha, hi] at h
      | ok ity =>
        simp only [ha, hi] at h
        cases aty <;> cases ity <;> simp at h
        split at h
        · simp at h
        · simp at h; subst h
          exact valHasType_unionMerge_right (ValHasType.tAtom ATOM_OUT_OF_BOUNDS)
  | @eMapGetHit mp key entries kv vv _ _ hmem ihm _ =>
    intro ty h
    simp only [inferBody] at h
    cases hm : inferBody tenv mp with
    | error e => simp [hm] at h
    | ok mty =>
      cases hk : inferBody tenv key with
      | error e => simp [hm, hk] at h
      | ok kty =>
        simp only [hm, hk] at h
        cases mty <;> simp only [] at h
        all_goals try (simp at h; done)
        rename_i mk mv
        cases hneq : (mk != kty) with
        | true => simp [hneq] at h
        | false =>
          cases hc : containsAny mv with
          | true => simp [hneq, hc] at h
          | false =>
            simp [hneq, hc] at h
            subst h
            have hmap := ihm hm
            exact valHasType_unionMerge_left (valHasType_map_inv hmap _ hmem)
  | @eMapGetMiss mp key entries kv _ _ _ _ =>
    intro ty h
    simp only [inferBody] at h
    cases hm : inferBody tenv mp with
    | error e => simp [hm] at h
    | ok mty =>
      cases hk : inferBody tenv key with
      | error e => simp [hm, hk] at h
      | ok kty =>
        simp only [hm, hk] at h
        cases mty <;> simp only [] at h
        all_goals try (simp at h; done)
        rename_i mk mv
        cases hneq : (mk != kty) with
        | true => simp [hneq] at h
        | false =>
          cases hc : containsAny mv with
          | true => simp [hneq, hc] at h
          | false =>
            simp [hneq, hc] at h
            subst h
            exact valHasType_unionMerge_right (ValHasType.tAtom ATOM_NOT_FOUND)
  | @eIntDivOk lhs rhs a b _ _ _ _ _ =>
    intro ty h
    simp only [inferBody] at h
    cases hl : inferBody tenv lhs with
    | error e => simp [hl] at h
    | ok lty =>
      cases hr : inferBody tenv rhs with
      | error e => simp [hl, hr] at h
      | ok rty =>
        simp only [hl, hr] at h
        cases lty <;> cases rty <;> simp at h
        subst h
        exact valHasType_unionMerge_left (ValHasType.tInt _)
  | @eIntDivZero lhs rhs a _ _ _ _ =>
    intro ty h
    simp only [inferBody] at h
    cases hl : inferBody tenv lhs with
    | error e => simp [hl] at h
    | ok lty =>
      cases hr : inferBody tenv rhs with
      | error e => simp [hl, hr] at h
      | ok rty =>
        simp only [hl, hr] at h
        cases lty <;> cases rty <;> simp at h
        subst h
        exact valHasType_unionMerge_right (ValHasType.tAtom ATOM_DIV_BY_ZERO)
  | @eIfTrue cond tBr eBr val hc _ _ iht =>
    intro ty h
    by_cases hct : cond = .litBool true
    · subst hct; exact iht h
    · by_cases hcf : cond = .litBool false
      · subst hcf; cases hc
      · rw [inferBody_ifExpr_general tenv cond tBr eBr hct hcf] at h
        cases hci : inferBody tenv cond with
        | error e => simp [hci] at h
        | ok cty =>
          rw [hci] at h
          cases cty <;> simp only [] at h
          all_goals try (simp at h; done)
          cases hti : inferBody tenv tBr with
          | error e => simp [hti] at h
          | ok t1 =>
            cases hei : inferBody tenv eBr with
            | error e => simp [hti, hei] at h
            | ok t2 =>
              simp [hti, hei] at h
              subst h
              exact valHasType_unionMerge_left (iht hti)
  | @eIfFalse cond tBr eBr val hc _ _ ihe =>
    intro ty h
    by_cases hct : cond = .litBool true
    · subst hct; cases hc
    · by_cases hcf : cond = .litBool false
      · subst hcf; exact ihe h
      · rw [inferBody_ifExpr_general tenv cond tBr eBr hct hcf] at h
        cases hci : inferBody tenv cond with
        | error e => simp [hci] at h
        | ok cty =>
          rw [hci] at h
          cases cty <;> simp only [] at h
          all_goals try (simp at h; done)
          cases hti : inferBody tenv tBr with
          | error e => simp [hti] at h
          | ok t1 =>
            cases hei : inferBody tenv eBr with
            | error e => simp [hti, hei] at h
            | ok t2 =>
              simp [hti, hei] at h
              subst h
              exact valHasType_unionMerge_right (ihe hei)
  | @eMatchArm scrut arm arms vs val _ hmem _ _ iha =>
    intro ty h
    simp only [inferBody] at h
    cases hsi : inferBody tenv scrut with
    | error e => simp [hsi] at h
    | ok _ =>
      simp only [hsi] at h
      cases hai : inferBody.inferArms tenv arms with
      | error e => simp [hai] at h
      | ok armTys =>
        simp only [hai] at h
        cases hu : unionAll armTys with
        | none => simp [hu] at h
        | some u =>
          simp [hu] at h
          subst h
          obtain ⟨tArm, htArmMem, htArmOk⟩ := inferArms_mem_lookup tenv hai hmem
          exact valHasType_unionAll hu htArmMem (iha htArmOk)
  | eEarlyReturn _ ih => intro ty h; exact ih h
  | eSeqEarlyReturn _ ih => intro ty h; exact ih h
  | @eSeqIfReturnTaken cond val second res _ _ _ ihv =>
    intro ty h
    simp only [inferBody] at h
    cases hci : inferBody tenv cond with
    | error e => simp [hci] at h
    | ok cty =>
      simp only [hci] at h
      cases cty <;> simp at h
      cases hvi : inferBody tenv val with
      | error e => simp [hvi] at h
      | ok tRet =>
        cases hsi : inferBody tenv second with
        | error e => simp [hvi, hsi] at h
        | ok tCont =>
          simp [hvi, hsi] at h
          subst h
          exact valHasType_unionMerge_left (ihv hvi)
  | @eSeqIfReturnSkip cond val second res _ _ _ ihs =>
    intro ty h
    simp only [inferBody] at h
    cases hci : inferBody tenv cond with
    | error e => simp [hci] at h
    | ok cty =>
      simp only [hci] at h
      cases cty <;> simp at h
      cases hvi : inferBody tenv val with
      | error e => simp [hvi] at h
      | ok tRet =>
        cases hsi : inferBody tenv second with
        | error e => simp [hvi, hsi] at h
        | ok tCont =>
          simp [hvi, hsi] at h
          subst h
          exact valHasType_unionMerge_right (ihs hsi)
  | @eSeqNormal first second v1 v2 hnotEarly hnotIfRet _ _ _ ih2 =>
    intro ty h
    rw [inferBody_seq_normal tenv first second hnotEarly hnotIfRet] at h
    cases hf : inferBody tenv first with
    | error err => simp [hf] at h
    | ok _ => rw [hf] at h; exact ih2 h
  | @eElseHandled target hBody handlers reqAll a val _ hmem _ _ ihh =>
    intro ty h
    simp only [inferBody] at h
    cases hti : inferBody tenv target with
    | error e => simp [hti] at h
    | ok targetTy =>
      simp only [hti] at h
      split at h
      · simp at h
      · cases hhi : inferBody.inferHandlers tenv handlers with
        | error e => simp [hhi] at h
        | ok hTys =>
          simp only [hhi] at h
          obtain ⟨tH, htHMem, htHOk⟩ := inferHandlers_mem_lookup tenv hhi hmem
          have hvH : ValHasType val tH := ihh htHOk
          cases hrem : removeHandledAtoms targetTy (handlers.map Prod.fst) with
          | none =>
            simp only [hrem, mergeOptionalWithList] at h
            cases hu : unionAll hTys with
            | none =>
              exfalso
              cases hTys with
              | nil => exact List.not_mem_nil htHMem
              | cons x xs =>
                cases xs with
                | nil => simp [unionAll] at hu
                | cons y ys =>
                  simp only [unionAll] at hu
                  split at hu <;> simp at hu
            | some u =>
              simp [hu] at h; subst h
              exact valHasType_unionAll hu htHMem hvH
          | some rem =>
            simp only [hrem, mergeOptionalWithList] at h
            cases hu : unionAll (rem :: hTys) with
            | none =>
              exfalso
              cases hTys with
              | nil => simp [unionAll] at hu
              | cons y ys =>
                simp only [unionAll] at hu
                split at hu <;> simp at hu
            | some u =>
              simp [hu] at h; subst h
              exact valHasType_unionAll hu (List.mem_cons_of_mem rem htHMem) hvH
  | @eElsePassThrough target handlers reqAll val _ hnotHandled iht =>
    intro ty h
    simp only [inferBody] at h
    cases hti : inferBody tenv target with
    | error e => simp [hti] at h
    | ok targetTy =>
      simp only [hti] at h
      have hvTarget : ValHasType val targetTy := iht hti
      split at h
      · simp at h
      · cases hhi : inferBody.inferHandlers tenv handlers with
        | error e => simp [hhi] at h
        | ok hTys =>
          simp only [hhi] at h
          cases hrem : removeHandledAtoms targetTy (handlers.map Prod.fst) with
          | none =>
            exfalso
            rcases valHasType_exists_mem_flatten hvTarget with ⟨m, hm, hvm⟩
            have hkeep : m ∈ (flattenMembers targetTy).filter (keepUnhandled (handlers.map Prod.fst)) := by
              rw [List.mem_filter]
              refine ⟨hm, ?_⟩
              cases m with
              | atomTy b =>
                cases hvm with
                | tAtom =>
                  have hc := hnotHandled b rfl
                  rw [keepUnhandled, hc]; rfl
              | _ => rfl
            unfold removeHandledAtoms at hrem
            generalize (flattenMembers targetTy).filter (keepUnhandled (handlers.map Prod.fst)) = remList at hkeep hrem
            cases remList with
            | nil => exact List.not_mem_nil hkeep
            | cons _ _ => simp at hrem
          | some rem =>
            have hvRem : ValHasType val rem :=
              valHasType_removeHandledAtoms hvTarget hnotHandled hrem
            simp only [hrem, mergeOptionalWithList] at h
            cases hu : unionAll (rem :: hTys) with
            | none =>
              simp [hu] at h; subst h; exact hvTarget
            | some u =>
              simp [hu] at h; subst h
              exact valHasType_unionAll hu (List.mem_cons_self ..) hvRem

/-- **Theorem (`eval_failure_atom_preserved_in_inferred_type`)**:
    If a lambda body can evaluate to any failure atom `vAtom a` at runtime and
    `inferBody tenv e = .ok retTy`, then `a` is statically preserved in `retTy`,
    `retTy` is `#any`-free, and `retTy ≠ .anyTy`. -/
theorem eval_failure_atom_preserved_in_inferred_type
    {venv : ValEnv} {tenv : TypeEnv} (henv : EnvTyped venv tenv)
    {e : LamExpr} {a : AtomId} {retTy : S1Type}
    (heval : Eval venv e (.vAtom a))
    (hinfer : inferBody tenv e = .ok retTy) :
    hasAtom a retTy = true ∧ anyFree retTy ∧ retTy ≠ .anyTy := by
  have hv := inferBody_sound henv heval hinfer
  have hfree := inferBody_anyFree tenv e retTy hinfer
  exact ⟨valHasType_vAtom_implies_hasAtom hv, hfree, anyFree_ne_any hfree⟩

/-- **Theorem (`strict_else_no_failure_atoms_in_type`)**:
    If `inferBody tenv (.elseHandle target handlers true) = .ok retTy` and every handler
    produces a failure-atom-free type, then `retTy` contains ZERO failure atoms. -/
theorem strict_else_no_failure_atoms_in_type
    {tenv : TypeEnv} {target : LamExpr} {handlers : List (AtomId × LamExpr)}
    {retTy : S1Type}
    (hinfer : inferBody tenv (.elseHandle target handlers true) = .ok retTy)
    (hHandlersClean : ∀ p ∈ handlers, ∀ th, inferBody tenv p.2 = .ok th →
      ∀ a, isFailureAtom a = true → hasAtom a th = false) :
    ∀ a : AtomId, isFailureAtom a = true → hasAtom a retTy = false := by
  intro a hfail
  simp only [inferBody] at hinfer
  cases hti : inferBody tenv target with
  | error e => simp [hti] at hinfer
  | ok targetTy =>
    simp only [hti] at hinfer
    cases hmiss : (missingFailureAtoms targetTy (handlers.map Prod.fst)).isEmpty with
    | false => simp [hmiss] at hinfer
    | true =>
      have hmissNil : missingFailureAtoms targetTy (handlers.map Prod.fst) = [] := by
        cases hm : missingFailureAtoms targetTy (handlers.map Prod.fst) with
        | nil => rfl
        | cons _ _ => simp [hm] at hmiss
      have hallCovered := (missingFailureAtoms_nil_iff targetTy (handlers.map Prod.fst)).mp hmissNil
      simp only [hmiss, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hinfer
      cases hhi : inferBody.inferHandlers tenv handlers with
      | error e => simp [hhi] at hinfer
      | ok hTys =>
        simp only [hhi] at hinfer
        have hTysClean : ∀ t ∈ hTys, hasAtom a t = false := by
          intro t ht
          obtain ⟨p, hpMem, hpOk⟩ := inferHandlers_mem_reverse tenv hhi ht
          exact hHandlersClean p hpMem t hpOk a hfail
        cases hrem : removeHandledAtoms targetTy (handlers.map Prod.fst) with
        | none =>
          simp only [hrem, mergeOptionalWithList] at hinfer
          cases hu : unionAll hTys with
          | none =>
            simp [hu] at hinfer
            subst hinfer
            cases haT : hasAtom a targetTy with
            | false => rfl
            | true =>
              exfalso
              have hcov := hallCovered a haT hfail
              cases hH : handlers with
              | nil => simp [hH] at hcov
              | cons hd tl =>
                rw [hH] at hhi
                simp only [inferBody.inferHandlers] at hhi
                cases hb : inferBody tenv hd.2 with
                | error e => simp [hb] at hhi
                | ok tb =>
                  cases htl : inferBody.inferHandlers tenv tl with
                  | error e => simp [hb, htl] at hhi
                  | ok ttl =>
                    simp [hb, htl] at hhi
                    subst hhi
                    cases ttl with
                    | nil => simp [unionAll] at hu
                    | cons z zs =>
                      simp only [unionAll] at hu
                      split at hu <;> simp at hu
          | some u =>
            simp [hu] at hinfer
            subst hinfer
            exact unionAll_no_atom hTys u hu a hTysClean
        | some rem =>
          simp only [hrem, mergeOptionalWithList] at hinfer
          have hRemClean : hasAtom a rem = false := by
            cases haT : hasAtom a targetTy with
            | true =>
              exact removeHandledAtoms_eliminates_handled_atom targetTy _ rem hrem a (hallCovered a haT hfail)
            | false =>
              cases haR : hasAtom a rem with
              | false => rfl
              | true =>
                exfalso
                unfold removeHandledAtoms at hrem
                generalize hrlDef : (flattenMembers targetTy).filter (keepUnhandled (handlers.map Prod.fst)) = remList at hrem
                cases remList with
                | nil => simp at hrem
                | cons r rs =>
                  simp at hrem
                  subst hrem
                  rw [hasAtom_iff_mem_flatten] at haR
                  have hdne : dedupList (r :: rs) ≠ [] := by
                    intro heq
                    have h0 : r ∈ dedupList (r :: rs) := (mem_dedupList_iff r _).mpr (List.mem_cons_self ..)
                    rw [heq] at h0; exact List.not_mem_nil h0
                  have hflat : ∀ y ∈ dedupList (r :: rs), ∀ ms, y ≠ .unionTy ms := by
                    intro y hy ms
                    have hy1 : y ∈ r :: rs := (mem_dedupList_iff y _).mp hy
                    rw [← hrlDef] at hy1
                    exact flattenMembers_not_union targetTy y (List.mem_filter.mp hy1).1 ms
                  rw [flatten_mkUnion_flat _ hdne hflat, mem_dedupList_iff, ← hrlDef] at haR
                  have hmemT := (List.mem_filter.mp haR).1
                  have htrue := (hasAtom_iff_mem_flatten a targetTy).mpr hmemT
                  rw [haT] at htrue
                  exact Bool.false_ne_true htrue
          cases hu : unionAll (rem :: hTys) with
          | none =>
            exfalso
            cases hTys with
            | nil => simp [unionAll] at hu
            | cons z zs =>
              simp only [unionAll] at hu
              split at hu <;> simp at hu
          | some u =>
            simp [hu] at hinfer
            subst hinfer
            apply unionAll_no_atom (rem :: hTys) u hu a
            intro t ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact hRemClean
            · exact hTysClean t ht'
where
  inferHandlers_mem_reverse (env : TypeEnv) :
      ∀ {hs : List (AtomId × LamExpr)} {tys : List S1Type},
        inferBody.inferHandlers env hs = .ok tys →
        ∀ {t : S1Type}, t ∈ tys → ∃ p ∈ hs, inferBody env p.2 = .ok t
    | [], tys, h, t, ht => by simp [inferBody.inferHandlers] at h; subst h; simp at ht
    | p :: ps, tys, h, t, ht => by
      simp only [inferBody.inferHandlers] at h
      cases hp : inferBody env p.2 with
      | error e => simp [hp] at h
      | ok tp =>
        cases hps : inferBody.inferHandlers env ps with
        | error e => simp [hp, hps] at h
        | ok tps =>
          simp [hp, hps] at h
          subst h
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact ⟨p, List.mem_cons_self .., hp⟩
          · rcases inferHandlers_mem_reverse env hps ht' with ⟨q, hqMem, hqOk⟩
            exact ⟨q, List.mem_cons_of_mem p hqMem, hqOk⟩
  unionAll_no_atom :
      ∀ (ts : List S1Type) (u : S1Type), unionAll ts = some u →
        ∀ a, (∀ t ∈ ts, hasAtom a t = false) → hasAtom a u = false
    | [], _, h, _, _ => by simp [unionAll] at h
    | [x], u, h, a, hall => by
      simp [unionAll] at h; subst h
      exact hall x (List.mem_cons_self ..)
    | x :: y :: ys, u, h, a, hall => by
      simp only [unionAll] at h
      cases hrec : unionAll (y :: ys) with
      | none =>
        rw [hrec] at h; simp at h; subst h
        exact hall x (List.mem_cons_self ..)
      | some u' =>
        rw [hrec] at h; simp at h; subst h
        have hx := hall x (List.mem_cons_self ..)
        have hu' := unionAll_no_atom (y :: ys) u' hrec a (fun t ht => hall t (List.mem_cons_of_mem x ht))
        cases hchk : hasAtom a (unionMerge x u') with
        | false => rfl
        | true =>
          rcases (unionMerge_hasAtom_iff a x u').mp hchk with h1 | h2
          · rw [hx] at h1; exact False.elim (Bool.false_ne_true h1)
          · rw [hu'] at h2; exact False.elim (Bool.false_ne_true h2)

/-- **Theorem (`strict_else_blocks_unhandled_runtime_failure`)**:
    No runtime evaluation of a verified strict `else` expression with failure-free handlers
    can ever produce an unhandled failure atom. -/
theorem strict_else_blocks_unhandled_runtime_failure
    {venv : ValEnv} {tenv : TypeEnv} (henv : EnvTyped venv tenv)
    {target : LamExpr} {handlers : List (AtomId × LamExpr)}
    {retTy : S1Type} {a : AtomId}
    (hinfer : inferBody tenv (.elseHandle target handlers true) = .ok retTy)
    (hHandlersClean : ∀ p ∈ handlers, ∀ th, inferBody tenv p.2 = .ok th →
      ∀ b, isFailureAtom b = true → hasAtom b th = false)
    (hfail : isFailureAtom a = true) :
    ¬ Eval venv (.elseHandle target handlers true) (.vAtom a) := by
  intro heval
  have ⟨hhas, _, _⟩ := eval_failure_atom_preserved_in_inferred_type henv heval hinfer
  have hno := strict_else_no_failure_atoms_in_type hinfer hHandlersClean a hfail
  rw [hno] at hhas
  exact Bool.false_ne_true hhas

/-! ============================================================================
    PART 6: BODY-FIRST LAMBDA INFERENCE, S30 `#any` GUARD, & BUGGY BASELINE
    ============================================================================ -/

/-- Lambda declaration with parameter bindings, optional declared return contract, and body. -/
structure LambdaDecl where
  params : List (VarId × S1Type)
  declaredRet : Option S1Type
  body : LamExpr
  deriving Repr

/-- Extend a `TypeEnv` with lambda parameter bindings. -/
def extendEnv (base : TypeEnv) : List (VarId × S1Type) → TypeEnv
  | [] => base
  | (x, ty) :: ps =>
    let rest := extendEnv base ps
    fun y => if y == x then some ty else rest y

/-- Check that every parameter type is `#any`-free. -/
def paramsAnyFree : List (VarId × S1Type) → Bool
  | [] => true
  | (_, ty) :: ps => !containsAny ty && paramsAnyFree ps

/-- S30 pair-payload load guard: strictly refuses `#any` or any union/payload containing `#any`. -/
def checkS30PairPayloadLoad (ty : S1Type) : Except InferError Unit :=
  if containsAny ty then .error .anyLeakDetected else .ok ()

/-- Check that `actual` is assignable to `expected` (every flattened member of `actual`
    appears in `flattenMembers expected`), reporting missing failure atoms first. -/
def checkReturnContract (actual expected : S1Type) : Except InferError S1Type :=
  let expectedAtoms := atomsOf expected
  let missingFails := missingFailureAtoms actual expectedAtoms
  if !missingFails.isEmpty then
    .error (.missingElseHandler missingFails)
  else if containsAny expected then
    .error .anyLeakDetected
  else if (flattenMembers actual).all (fun m => (flattenMembers expected).contains m) then
    .ok expected
  else
    .error .typeMismatch

/-- **S29/S30 Body-First Lambda Return-Type & Failure-Atom Inference**:
    1. Rejects `#any` parameter types.
    2. Infers the exact return type and failure atoms directly from the lowered body.
    3. Verifies `#any`-freedom (passes S30 pair-payload guard).
    4. If a return contract is declared, rejects missing failure-atom handlers fail-closed. -/
def inferLambdaBodyFirst (outer : TypeEnv) (lam : LambdaDecl) : Except InferError S1Type :=
  if !paramsAnyFree lam.params then
    .error .anyLeakDetected
  else
    let bodyEnv := extendEnv outer lam.params
    match inferBody bodyEnv lam.body with
    | .error e => .error e
    | .ok bodyTy =>
      match checkS30PairPayloadLoad bodyTy with
      | .error e => .error e
      | .ok () =>
        match lam.declaredRet with
        | none => .ok bodyTy
        | some expected => checkReturnContract bodyTy expected

/-- **Theorem (`inferLambdaBodyFirst_passes_s30_guard`)**:
    Every return type produced by `inferLambdaBodyFirst` is `#any`-free and passes
    the S30 pair-payload load guard. -/
theorem inferLambdaBodyFirst_passes_s30_guard (outer : TypeEnv) (lam : LambdaDecl) (retTy : S1Type)
    (h : inferLambdaBodyFirst outer lam = .ok retTy) :
    anyFree retTy ∧ checkS30PairPayloadLoad retTy = .ok () := by
  unfold inferLambdaBodyFirst at h
  split at h
  · simp at h
  · cases hb : inferBody (extendEnv outer lam.params) lam.body with
    | error e => simp [hb] at h
    | ok bodyTy =>
      simp only [hb] at h
      have hBodyFree : anyFree bodyTy := inferBody_anyFree _ _ _ hb
      have hS30 : checkS30PairPayloadLoad bodyTy = .ok () := by
        simp [checkS30PairPayloadLoad, show containsAny bodyTy = false from hBodyFree]
      simp only [hS30] at h
      cases hd : lam.declaredRet with
      | none =>
        simp [hd] at h; subst h
        exact ⟨hBodyFree, hS30⟩
      | some expected =>
        simp only [hd, checkReturnContract] at h
        split at h
        · simp at h
        · split at h
          · simp at h
          · rename_i hNotAny
            split at h
            · simp at h; subst h
              have hExpFree : anyFree expected := by simpa [anyFree] using hNotAny
              exact ⟨hExpFree, by simp [checkS30PairPayloadLoad, show containsAny expected = false from hExpFree]⟩
            · simp at h

/-- **Buggy Pre-S29 Syntactic Inference Baseline** (for negative-control counterexamples):
    Pre-lowering syntactic guesser that erases heterogeneous branches, indexing, map lookup,
    and missing-`else` forms to `#any` instead of preserving failure atoms or failing closed. -/
def inferBodyBuggySyntactic (env : TypeEnv) : LamExpr → S1Type
  | .litInt _ => .intTy
  | .litBool _ => .boolTy
  | .litStr _ => .strTy
  | .litUnit => .unitTy
  | .var x => (env x).getD .anyTy
  | .atomLit a => .atomTy a
  | .atomWrap _ _ => .anyTy
  | .arrIndex _ _ => .anyTy
  | .mapGet _ _ => .anyTy
  | .intDiv _ _ => .anyTy
  | .ifExpr _ t e =>
    let t1 := inferBodyBuggySyntactic env t
    let t2 := inferBodyBuggySyntactic env e
    if t1 == t2 then t1 else .anyTy
  | .ifWithoutElse _ _ => .anyTy
  | .matchExpr _ _ => .anyTy
  | .earlyReturn v => inferBodyBuggySyntactic env v
  | .seq _ s => inferBodyBuggySyntactic env s
  | .elseHandle target _ _ => inferBodyBuggySyntactic env target

/-! ============================================================================
    PART 7: MASTER UNIFIED SOUNDNESS THEOREM
    ============================================================================ -/

/-- **Master Unified Soundness Theorem (`master_s29_s30_lambda_body_return_infer_soundness`)**:
    Combines all six core safety and algebraic guarantees of Stage 1 S29/S30
    body-first lambda return-type and failure-atom inference:
    1. Canonical union merge preserves every atom from both branches and stays `#any`-free.
    2. Operational type & failure-atom soundness: every runtime value (including every
       failure atom) produced by a verified lambda body is statically preserved in the
       inferred return type without erasing to `#any`.
    3. Value-position `if` missing an `else` branch is rejected fail-closed.
    4. Strict `else` handlers missing any failure atom are rejected fail-closed.
    5. Verified strict `else` handlers with clean fallback bodies block all unhandled
       runtime failure atoms.
    6. Every body-first inferred lambda return type passes the S30 `#any` pair-payload guard. -/
theorem master_s29_s30_lambda_body_return_infer_soundness :
    (∀ a t₁ t₂, hasAtom a (unionMerge t₁ t₂) = true ↔
        hasAtom a t₁ = true ∨ hasAtom a t₂ = true) ∧
    (∀ t₁ t₂, anyFree t₁ → anyFree t₂ → anyFree (unionMerge t₁ t₂) ∧ unionMerge t₁ t₂ ≠ .anyTy) ∧
    (∀ venv tenv e a retTy, EnvTyped venv tenv →
        Eval venv e (.vAtom a) → inferBody tenv e = .ok retTy →
        hasAtom a retTy = true ∧ anyFree retTy ∧ retTy ≠ .anyTy) ∧
    (∀ env c t, inferBody env (.ifWithoutElse c t) = .error .missingElseBranch) ∧
    (∀ env target handlers targetTy a,
        inferBody env target = .ok targetTy →
        hasAtom a targetTy = true → isFailureAtom a = true →
        (handlers.map Prod.fst).contains a = false →
        ∃ ms, ms ≠ [] ∧ a ∈ ms ∧
          inferBody env (.elseHandle target handlers true) = .error (.missingElseHandler ms)) ∧
    (∀ outer lam retTy, inferLambdaBodyFirst outer lam = .ok retTy →
        anyFree retTy ∧ checkS30PairPayloadLoad retTy = .ok ()) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact unionMerge_hasAtom_iff
  · intro t₁ t₂ h1 h2
    exact ⟨unionMerge_preserves_anyFree h1 h2, unionMerge_ne_any h1 h2⟩
  · intro venv tenv e a retTy henv heval hinfer
    exact eval_failure_atom_preserved_in_inferred_type henv heval hinfer
  · exact inferBody_rejects_missing_else_branch
  · intro env target handlers targetTy a ht ha hfail hmiss
    exact inferBody_rejects_missing_strict_else_handler env target handlers targetTy a ht ha hfail hmiss
  · exact inferLambdaBodyFirst_passes_s30_guard

/-! ============================================================================
    PART 8: EXECUTABLE `decide` WITNESSES & NEGATIVE-CONTROL COUNTEREXAMPLES
    ============================================================================ -/

/-- Test environment:
    - var 0: `cond : #bool`
    - var 1: `xs : [#int]`
    - var 2: `i : #int`
    - var 3: `m : Map(#str, #str)`
    - var 4: `k : #str`
    - var 5: `d : #int` -/
def testEnv : TypeEnv
  | 0 => some .boolTy
  | 1 => some (.arrayTy .intTy)
  | 2 => some .intTy
  | 3 => some (.mapTy .strTy .strTy)
  | 4 => some .strTy
  | 5 => some .intTy
  | _ => none

/-- **Positive Witness 1 (`pos_branch_union_preserves_both_failure_atoms`)**:
    `if cond then xs[i] else m.get(k)` infers `#int | #outOfBounds | #str | #notFound`,
    preserving BOTH `#outOfBounds` and `#notFound`, `#any`-free, passing S30. -/
theorem pos_branch_union_preserves_both_failure_atoms :
    let body := LamExpr.ifExpr (.var 0) (.arrIndex (.var 1) (.var 2)) (.mapGet (.var 3) (.var 4))
    let lam : LambdaDecl := { params := [], declaredRet := none, body := body }
    (match inferLambdaBodyFirst testEnv lam with
    | .ok ty =>
      hasAtom ATOM_OUT_OF_BOUNDS ty &&
      hasAtom ATOM_NOT_FOUND ty &&
      !containsAny ty &&
      (ty != .anyTy) &&
      decide (checkS30PairPayloadLoad ty = .ok ())
    | .error _ => false) = true := by
  decide

/-- **Positive Witness 2 (`pos_early_return_and_fallthrough_union`)**:
    `if cond { return #ok("hit") }; xs[i]` preserves `#ok(#str)`, `#int`, and `#outOfBounds`
    without erasing to `#any`. -/
theorem pos_early_return_and_fallthrough_union :
    let body := LamExpr.seq
      (.ifExpr (.var 0) (.earlyReturn (.atomWrap ATOM_OK (.litStr 42))) .litUnit)
      (.arrIndex (.var 1) (.var 2))
    let lam : LambdaDecl := { params := [], declaredRet := none, body := body }
    (match inferLambdaBodyFirst testEnv lam with
    | .ok ty =>
      hasAtom ATOM_OUT_OF_BOUNDS ty &&
      (flattenMembers ty).contains (.atomValTy ATOM_OK .strTy) &&
      (flattenMembers ty).contains .intTy &&
      !containsAny ty
    | .error _ => false) = true := by
  decide

/-- **Positive Witness 3 (`pos_strict_else_exhaustive_removes_failure_atom`)**:
    `(xs[i] else #outOfBounds -> 0)` with strict `requireAll = true` and declared infallible
    return `#int` succeeds, removes `#outOfBounds`, and produces pure `#int`. -/
theorem pos_strict_else_exhaustive_removes_failure_atom :
    let body := LamExpr.elseHandle
      (.arrIndex (.var 1) (.var 2))
      [(ATOM_OUT_OF_BOUNDS, .litInt 0)]
      true
    let lam : LambdaDecl := { params := [], declaredRet := some .intTy, body := body }
    inferLambdaBodyFirst testEnv lam = .ok .intTy := by
  decide

/-- **Positive Witness 4 (`pos_partial_else_keeps_unhandled_failure_atom`)**:
    Handling only `#outOfBounds` on `(if cond then xs[i] else m.get(k))` with `requireAll = false`
    eliminates `#outOfBounds` while preserving `#notFound` and `#any`-freedom. -/
theorem pos_partial_else_keeps_unhandled_failure_atom :
    let target := LamExpr.ifExpr (.var 0) (.arrIndex (.var 1) (.var 2)) (.mapGet (.var 3) (.var 4))
    let body := LamExpr.elseHandle target [(ATOM_OUT_OF_BOUNDS, .litInt 0)] false
    (match inferBody testEnv body with
    | .ok ty =>
      !hasAtom ATOM_OUT_OF_BOUNDS ty &&
      hasAtom ATOM_NOT_FOUND ty &&
      !containsAny ty
    | .error _ => false) = true := by
  decide

/-- **Positive Witness 5 (`pos_static_dead_branch_not_polluting`)**:
    `if true then xs[i] else m.get(k)` only visits the reachable `then` branch, preserving
    `#outOfBounds` without pulling in unreachable `#notFound`. -/
theorem pos_static_dead_branch_not_polluting :
    let body := LamExpr.ifExpr (.litBool true) (.arrIndex (.var 1) (.var 2)) (.mapGet (.var 3) (.var 4))
    (match inferBody testEnv body with
    | .ok ty =>
      hasAtom ATOM_OUT_OF_BOUNDS ty &&
      !hasAtom ATOM_NOT_FOUND ty &&
      !containsAny ty
    | .error _ => false) = true := by
  decide

/-- **Positive Witness 6 (`pos_match_all_arms_preserve_three_failure_atoms`)**:
    A 3-arm `match` combining `xs[i]`, `m.get(k)`, and `i / d` preserves all three failure
    atoms (`#outOfBounds`, `#notFound`, `#divByZero`) without erasing to `#any`. -/
theorem pos_match_all_arms_preserve_three_failure_atoms :
    let body := LamExpr.matchExpr (.var 2) [
      .arrIndex (.var 1) (.var 2),
      .mapGet (.var 3) (.var 4),
      .intDiv (.var 2) (.var 5)
    ]
    (match inferBody testEnv body with
    | .ok ty =>
      hasAtom ATOM_OUT_OF_BOUNDS ty &&
      hasAtom ATOM_NOT_FOUND ty &&
      hasAtom ATOM_DIV_BY_ZERO ty &&
      !containsAny ty
    | .error _ => false) = true := by
  decide

/-- **Negative Control 1 (`neg_missing_strict_else_handler_rejected`)**:
    `xs[i]` at a strict `else` boundary with empty handlers is rejected fail-closed with
    `.error (.missingElseHandler [ATOM_OUT_OF_BOUNDS])`. -/
theorem neg_missing_strict_else_handler_rejected :
    let body := LamExpr.elseHandle (.arrIndex (.var 1) (.var 2)) [] true
    inferBody testEnv body = .error (.missingElseHandler [ATOM_OUT_OF_BOUNDS]) := by
  decide

/-- **Negative Control 2 (`neg_partial_strict_else_missing_notFound_rejected`)**:
    Handling `#outOfBounds` while omitting `#notFound` on `if cond then xs[i] else m.get(k)`
    under strict `requireAll = true` is rejected fail-closed with `[ATOM_NOT_FOUND]`. -/
theorem neg_partial_strict_else_missing_notFound_rejected :
    let target := LamExpr.ifExpr (.var 0) (.arrIndex (.var 1) (.var 2)) (.mapGet (.var 3) (.var 4))
    let body := LamExpr.elseHandle target [(ATOM_OUT_OF_BOUNDS, .litInt 0)] true
    inferBody testEnv body = .error (.missingElseHandler [ATOM_NOT_FOUND]) := by
  decide

/-- **Negative Control 3 (`neg_missing_else_branch_rejected_fail_closed`)**:
    A value-position `if` missing its `else` branch is rejected fail-closed with
    `.error .missingElseBranch` (never erased to `#any` as in buggy baseline). -/
theorem neg_missing_else_branch_rejected_fail_closed :
    let body := LamExpr.ifWithoutElse (.var 0) (.litInt 7)
    inferBody testEnv body = .error .missingElseBranch ∧
    inferBodyBuggySyntactic testEnv body = .anyTy := by
  decide

/-- **Negative Control 4 (`neg_infallible_contract_rejects_unhandled_failure`)**:
    A lambda declaring return type `#int` whose body performs unhandled `xs[i]` is rejected
    fail-closed with `.error (.missingElseHandler [ATOM_OUT_OF_BOUNDS])`. -/
theorem neg_infallible_contract_rejects_unhandled_failure :
    let lam : LambdaDecl := {
      params := [],
      declaredRet := some .intTy,
      body := .arrIndex (.var 1) (.var 2)
    }
    inferLambdaBodyFirst testEnv lam = .error (.missingElseHandler [ATOM_OUT_OF_BOUNDS]) := by
  decide

/-- **Negative Control 5 (`neg_buggy_syntactic_erases_failure_atoms_and_fails_s30`)**:
    Contrasts body-first inference against buggy pre-S29 syntactic inference on `xs[i]`:
    buggy inference erases to `#any`, drops `#outOfBounds`, and fails the S30 pair-payload
    load guard, while body-first inference preserves `#outOfBounds` and passes S30. -/
theorem neg_buggy_syntactic_erases_failure_atoms_and_fails_s30 :
    let expr := LamExpr.arrIndex (.var 1) (.var 2)
    let buggyTy := inferBodyBuggySyntactic testEnv expr
    buggyTy = .anyTy ∧
    hasAtom ATOM_OUT_OF_BOUNDS buggyTy = false ∧
    checkS30PairPayloadLoad buggyTy = .error .anyLeakDetected ∧
    inferBody testEnv expr = .ok (unionMerge .intTy (.atomTy ATOM_OUT_OF_BOUNDS)) ∧
    checkS30PairPayloadLoad (unionMerge .intTy (.atomTy ATOM_OUT_OF_BOUNDS)) = .ok () := by
  decide

/-- **Negative Control 6 (`neg_empty_match_arms_rejected_fail_closed`)**:
    A `match` expression with zero arms is rejected fail-closed with `.error .emptyMatchArms`. -/
theorem neg_empty_match_arms_rejected_fail_closed :
    inferBody testEnv (.matchExpr (.var 2) []) = .error .emptyMatchArms := by
  decide

/-! ============================================================================
    KERNEL FOUNDATION VERIFICATION (`#print axioms`)
    ============================================================================ -/

#print axioms ZedVerify.Stage1S29S30LambdaBodyReturnInferSound.unionMerge_hasAtom_iff
#print axioms ZedVerify.Stage1S29S30LambdaBodyReturnInferSound.unionMerge_preserves_anyFree
#print axioms ZedVerify.Stage1S29S30LambdaBodyReturnInferSound.unionAll_preserves_every_atom
#print axioms ZedVerify.Stage1S29S30LambdaBodyReturnInferSound.unionAll_preserves_anyFree
#print axioms ZedVerify.Stage1S29S30LambdaBodyReturnInferSound.inferBody_anyFree
#print axioms ZedVerify.Stage1S29S30LambdaBodyReturnInferSound.inferBody_never_erases_to_any
#print axioms ZedVerify.Stage1S29S30LambdaBodyReturnInferSound.inferBody_rejects_missing_else_branch
#print axioms ZedVerify.Stage1S29S30LambdaBodyReturnInferSound.inferBody_rejects_missing_strict_else_handler
#print axioms ZedVerify.Stage1S29S30LambdaBodyReturnInferSound.inferBody_partial_else_preserves_unhandled_failure
#print axioms ZedVerify.Stage1S29S30LambdaBodyReturnInferSound.inferBody_sound
#print axioms ZedVerify.Stage1S29S30LambdaBodyReturnInferSound.eval_failure_atom_preserved_in_inferred_type
#print axioms ZedVerify.Stage1S29S30LambdaBodyReturnInferSound.strict_else_no_failure_atoms_in_type
#print axioms ZedVerify.Stage1S29S30LambdaBodyReturnInferSound.strict_else_blocks_unhandled_runtime_failure
#print axioms ZedVerify.Stage1S29S30LambdaBodyReturnInferSound.inferLambdaBodyFirst_passes_s30_guard
#print axioms ZedVerify.Stage1S29S30LambdaBodyReturnInferSound.master_s29_s30_lambda_body_return_infer_soundness
#print axioms ZedVerify.Stage1S29S30LambdaBodyReturnInferSound.pos_branch_union_preserves_both_failure_atoms
#print axioms ZedVerify.Stage1S29S30LambdaBodyReturnInferSound.pos_early_return_and_fallthrough_union
#print axioms ZedVerify.Stage1S29S30LambdaBodyReturnInferSound.pos_strict_else_exhaustive_removes_failure_atom
#print axioms ZedVerify.Stage1S29S30LambdaBodyReturnInferSound.pos_partial_else_keeps_unhandled_failure_atom
#print axioms ZedVerify.Stage1S29S30LambdaBodyReturnInferSound.pos_static_dead_branch_not_polluting
#print axioms ZedVerify.Stage1S29S30LambdaBodyReturnInferSound.pos_match_all_arms_preserve_three_failure_atoms
#print axioms ZedVerify.Stage1S29S30LambdaBodyReturnInferSound.neg_missing_strict_else_handler_rejected
#print axioms ZedVerify.Stage1S29S30LambdaBodyReturnInferSound.neg_partial_strict_else_missing_notFound_rejected
#print axioms ZedVerify.Stage1S29S30LambdaBodyReturnInferSound.neg_missing_else_branch_rejected_fail_closed
#print axioms ZedVerify.Stage1S29S30LambdaBodyReturnInferSound.neg_infallible_contract_rejects_unhandled_failure
#print axioms ZedVerify.Stage1S29S30LambdaBodyReturnInferSound.neg_buggy_syntactic_erases_failure_atoms_and_fails_s30
#print axioms ZedVerify.Stage1S29S30LambdaBodyReturnInferSound.neg_empty_match_arms_rejected_fail_closed

end ZedVerify.Stage1S29S30LambdaBodyReturnInferSound
