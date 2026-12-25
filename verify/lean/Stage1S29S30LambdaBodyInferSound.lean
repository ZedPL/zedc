/-
  Wave 42 — Stage 1 S29 & S30 Body-First Lambda Return Type Inference Soundness.

  Formalizes two Stage 1 compiler safety invariants (`CLAUDE_AUDIT.md` S29 & S30):
  1. S29 (Exact `#atomVal(tag, payload)` Perceus RC Ownership — Zero `#any` Payload UAF):
     - Body-first lambda return inference evaluates the lambda body under the lexically
       extended parameter environment to produce `#atomVal(tag, exactPayloadTy)` instead
       of pre-lowering syntactic `#atomVal(tag, #any)`.
     - Models Perceus RC heap cells (`S1_KIND_PAIR` transport box + RC payload object),
       `rcInc`, `rcDrop`, and `emitLoadTaggedPair`.
     - Proves that body-first inferred `#atomVal(tag, P)` preserves exact payload RC
       ownership on unboxing and transport-pair deallocation, eliminating payload
       Use-After-Free (UAF) and transport-pair leaks.
  2. S30 (Unhandled `#outOfBounds` / `#notFound` Failure-Atom Preservation Across Shadowed
     Lambda Parameters):
     - Models lexical parameter shadowing (outer env vs. lambda parameters, `let` bindings,
       and nested lambdas) together with array indexing (`#outOfBounds`), array `.set`
       (`#outOfBounds`), map lookup (`#notFound`), and selective `else` handlers.
     - Proves that every unhandled `#outOfBounds` and `#notFound` failure atom emitted by
       a lambda body under shadowed parameters is preserved in the inferred return `S1Type`
       and forces a tagged 2-word representation (`isTagged = true`), preventing raw
       `S1_KIND_PAIR` heap-address leaks.
  3. Constructive Negative-Control Counterexamples & Impossibility Proofs:
     - Proves constructive UAF under legacy syntactic `#atomVal(tag, #any)` guessing,
       raw pair-pointer leak under outer-env shadowing leakage, and missed `#notFound`
       under over-broad `else` stripping, alongside impossibility proofs showing each
       failure mode cannot occur under body-first inference.

  Standalone zero-trust Lean 4.36 proof (zero external imports, zero custom foundations).
-/

namespace ZedVerify.Stage1S29S30LambdaBodyInferSound

/-! ============================================================================
    PART 1: STAGE 1 `S1Type`, FAILURE ATOMS, & PERCEUS RC CLASSIFICATION
    ============================================================================ -/

/-- Interned atom identifier. -/
abbrev AtomId := Nat

/-- Variable identifier for lexical environments and lambda parameters. -/
abbrev VarId := Nat

/-- Distinguished failure atom `#outOfBounds` (array index / `.set`). -/
def ATOM_OUT_OF_BOUNDS : AtomId := 1

/-- Distinguished failure atom `#notFound` (map `.get`). -/
def ATOM_NOT_FOUND : AtomId := 2

/-- Representative user-defined atoms for payload-carrying tagged unions. -/
def ATOM_OK : AtomId := 10
def ATOM_ERR : AtomId := 11
def ATOM_SOME : AtomId := 12
def ATOM_NONE : AtomId := 13

/-- Runtime tag word `0` reserved for the non-atom value arm of `T | #outOfBounds`
    and `T | #notFound`. -/
def TAG_NON_ATOM : Nat := 0

/-- Runtime tag word for atom `a`; always strictly positive and disjoint from `TAG_NON_ATOM`. -/
def atomTagId (a : AtomId) : Nat := a + 1

/-- Predicate identifying the two Stage 1 runtime failure atoms tracked by S30. -/
def isFailureAtom (a : AtomId) : Bool :=
  a == ATOM_OUT_OF_BOUNDS || a == ATOM_NOT_FOUND

theorem atomTagId_ne_non_atom (a : AtomId) : atomTagId a ≠ TAG_NON_ATOM := by
  simp [atomTagId, TAG_NON_ATOM]

theorem atomTagId_injective {a b : AtomId} (h : atomTagId a = atomTagId b) : a = b := by
  simp [atomTagId] at h
  exact h

/-- Stage 1 static type algebra relevant to lambda return inference, tagged unions,
    and Perceus reference counting. -/
inductive S1Type where
  | anyTy
  | intTy
  | boolTy
  | strTy
  | arrayTy (elem : S1Type)
  | mapTy (key : S1Type) (val : S1Type)
  | atomTy (a : AtomId)
  | atomValTy (a : AtomId) (payload : S1Type)
  | unionTy (members : List S1Type)
  | fnTy (params : List S1Type) (ret : S1Type)
  deriving Repr

mutual
  /-- Decidable structural equality for `S1Type`. -/
  def beqS1Type : S1Type → S1Type → Bool
    | .anyTy, .anyTy => true
    | .intTy, .intTy => true
    | .boolTy, .boolTy => true
    | .strTy, .strTy => true
    | .arrayTy e1, .arrayTy e2 => beqS1Type e1 e2
    | .mapTy k1 v1, .mapTy k2 v2 => beqS1Type k1 k2 && beqS1Type v1 v2
    | .atomTy a1, .atomTy a2 => a1 == a2
    | .atomValTy a1 p1, .atomValTy a2 p2 => a1 == a2 && beqS1Type p1 p2
    | .unionTy ms1, .unionTy ms2 => beqS1TypeList ms1 ms2
    | .fnTy ps1 r1, .fnTy ps2 r2 => beqS1TypeList ps1 ps2 && beqS1Type r1 r2
    | _, _ => false

  /-- Decidable structural equality for `List S1Type`. -/
  def beqS1TypeList : List S1Type → List S1Type → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqS1Type x y && beqS1TypeList xs ys
    | _, _ => false
end

instance : BEq S1Type where
  beq := beqS1Type

/-- Returns `true` iff `ty` uses the 2-word tagged representation (`(tag, payload)`),
    which is heap-boxed into an `S1_KIND_PAIR` across 1-word closure ABI boundaries.
    Crucially, `isTagged .anyTy = false`. -/
def isTagged : S1Type → Bool
  | .atomTy _ => true
  | .atomValTy _ _ => true
  | .unionTy _ => true
  | _ => false

/-- Returns `true` iff a single 64-bit word of static type `ty` owns a Perceus RC
    heap pointer (mirrors `s1_type_word_is_rc` in `rc_meta.zed`).
    Crucially, `wordIsRc .anyTy = false`: an `#any` payload omits `rcInc`! -/
def wordIsRc : S1Type → Bool
  | .strTy => true
  | .arrayTy _ => true
  | .mapTy _ _ => true
  | .atomTy _ => true
  | .atomValTy _ _ => true
  | .unionTy _ => true
  | .fnTy _ _ => true
  | .anyTy => false
  | .intTy => false
  | .boolTy => false

/-- Flattens one level of `unionTy` into its member list. -/
def unionMembers : S1Type → List S1Type
  | .unionTy ms => ms
  | t => [t]

/-- Appends `t` into a union member list if not already structurally present. -/
def insertUniqueTy (ms : List S1Type) (t : S1Type) : List S1Type :=
  if ms.any (fun m => beqS1Type m t) then ms else ms ++ [t]

/-- Folds a list of candidate union members into `acc`, deduplicating structurally. -/
def mergeMemberList (acc : List S1Type) : List S1Type → List S1Type
  | [] => acc
  | m :: rest => mergeMemberList (insertUniqueTy acc m) rest

/-- Stage 1 union merge (`s1_union_merge`): merges two `S1Type` values into a flat union.
    If either operand is `.anyTy`, fails closed to `.anyTy`. -/
def s1UnionMerge (a b : S1Type) : S1Type :=
  match a, b with
  | .anyTy, _ => .anyTy
  | _, .anyTy => .anyTy
  | _, _ =>
      if beqS1Type a b then a
      else
        match mergeMemberList (unionMembers a) (unionMembers b) with
        | [single] => single
        | ms => .unionTy ms

/-- Checks whether a type `ty` contains the bare atom `#atom(a)` either directly
    or as a member of a `unionTy`. -/
def containsAtom (ty : S1Type) (a : AtomId) : Bool :=
  match ty with
  | .atomTy b => b == a
  | .unionTy ms => ms.any (fun m => match m with | .atomTy b => b == a | _ => false)
  | _ => false

mutual
  /-- Checks whether a type `ty` is free of `#any` at top level and inside `#atomVal`
      payloads and `unionTy` members. -/
  def noAnyPayload : S1Type → Bool
    | .anyTy => false
    | .intTy => true
    | .boolTy => true
    | .strTy => true
    | .arrayTy e => noAnyPayload e
    | .mapTy k v => noAnyPayload k && noAnyPayload v
    | .atomTy _ => true
    | .atomValTy _ p => noAnyPayload p
    | .unionTy ms => noAnyPayloadList ms
    | .fnTy ps r => noAnyPayloadList ps && noAnyPayload r

  /-- List helper for `noAnyPayload`. -/
  def noAnyPayloadList : List S1Type → Bool
    | [] => true
    | t :: ts => noAnyPayload t && noAnyPayloadList ts
end

/-- Removes bare atom `#atom(a)` from a union's member list (used by `else` handlers). -/
def removeAtomFromTy (ty : S1Type) (a : AtomId) : S1Type :=
  match ty with
  | .atomTy b => if b == a then .unionTy [] else .atomTy b
  | .unionTy ms =>
      .unionTy (ms.filter (fun m => match m with | .atomTy b => !(b == a) | _ => true))
  | other => other

mutual
  /-- Helper: `beqS1Type` implies propositional equality. -/
  theorem beqS1Type_eq : ∀ {t1 t2 : S1Type}, beqS1Type t1 t2 = true → t1 = t2
    | .anyTy, .anyTy, _ => rfl
    | .intTy, .intTy, _ => rfl
    | .boolTy, .boolTy, _ => rfl
    | .strTy, .strTy, _ => rfl
    | .arrayTy e1, .arrayTy e2, h => by
        simp [beqS1Type] at h
        rw [beqS1Type_eq h]
    | .mapTy k1 v1, .mapTy k2 v2, h => by
        simp [beqS1Type] at h
        rw [beqS1Type_eq h.1, beqS1Type_eq h.2]
    | .atomTy a1, .atomTy a2, h => by
        simp [beqS1Type] at h
        rw [h]
    | .atomValTy a1 p1, .atomValTy a2 p2, h => by
        simp [beqS1Type] at h
        rw [h.1, beqS1Type_eq h.2]
    | .unionTy ms1, .unionTy ms2, h => by
        simp [beqS1Type] at h
        rw [beqS1TypeList_eq h]
    | .fnTy ps1 r1, .fnTy ps2 r2, h => by
        simp [beqS1Type] at h
        rw [beqS1TypeList_eq h.1, beqS1Type_eq h.2]
    | .anyTy, .intTy, h | .anyTy, .boolTy, h | .anyTy, .strTy, h
    | .anyTy, .arrayTy _, h | .anyTy, .mapTy _ _, h | .anyTy, .atomTy _, h
    | .anyTy, .atomValTy _ _, h | .anyTy, .unionTy _, h | .anyTy, .fnTy _ _, h
    | .intTy, .anyTy, h | .intTy, .boolTy, h | .intTy, .strTy, h
    | .intTy, .arrayTy _, h | .intTy, .mapTy _ _, h | .intTy, .atomTy _, h
    | .intTy, .atomValTy _ _, h | .intTy, .unionTy _, h | .intTy, .fnTy _ _, h
    | .boolTy, .anyTy, h | .boolTy, .intTy, h | .boolTy, .strTy, h
    | .boolTy, .arrayTy _, h | .boolTy, .mapTy _ _, h | .boolTy, .atomTy _, h
    | .boolTy, .atomValTy _ _, h | .boolTy, .unionTy _, h | .boolTy, .fnTy _ _, h
    | .strTy, .anyTy, h | .strTy, .intTy, h | .strTy, .boolTy, h
    | .strTy, .arrayTy _, h | .strTy, .mapTy _ _, h | .strTy, .atomTy _, h
    | .strTy, .atomValTy _ _, h | .strTy, .unionTy _, h | .strTy, .fnTy _ _, h
    | .arrayTy _, .anyTy, h | .arrayTy _, .intTy, h | .arrayTy _, .boolTy, h
    | .arrayTy _, .strTy, h | .arrayTy _, .mapTy _ _, h | .arrayTy _, .atomTy _, h
    | .arrayTy _, .atomValTy _ _, h | .arrayTy _, .unionTy _, h | .arrayTy _, .fnTy _ _, h
    | .mapTy _ _, .anyTy, h | .mapTy _ _, .intTy, h | .mapTy _ _, .boolTy, h
    | .mapTy _ _, .strTy, h | .mapTy _ _, .arrayTy _, h | .mapTy _ _, .atomTy _, h
    | .mapTy _ _, .atomValTy _ _, h | .mapTy _ _, .unionTy _, h | .mapTy _ _, .fnTy _ _, h
    | .atomTy _, .anyTy, h | .atomTy _, .intTy, h | .atomTy _, .boolTy, h
    | .atomTy _, .strTy, h | .atomTy _, .arrayTy _, h | .atomTy _, .mapTy _ _, h
    | .atomTy _, .atomValTy _ _, h | .atomTy _, .unionTy _, h | .atomTy _, .fnTy _ _, h
    | .atomValTy _ _, .anyTy, h | .atomValTy _ _, .intTy, h | .atomValTy _ _, .boolTy, h
    | .atomValTy _ _, .strTy, h | .atomValTy _ _, .arrayTy _, h | .atomValTy _ _, .mapTy _ _, h
    | .atomValTy _ _, .atomTy _, h | .atomValTy _ _, .unionTy _, h | .atomValTy _ _, .fnTy _ _, h
    | .unionTy _, .anyTy, h | .unionTy _, .intTy, h | .unionTy _, .boolTy, h
    | .unionTy _, .strTy, h | .unionTy _, .arrayTy _, h | .unionTy _, .mapTy _ _, h
    | .unionTy _, .atomTy _, h | .unionTy _, .atomValTy _ _, h | .unionTy _, .fnTy _ _, h
    | .fnTy _ _, .anyTy, h | .fnTy _ _, .intTy, h | .fnTy _ _, .boolTy, h
    | .fnTy _ _, .strTy, h | .fnTy _ _, .arrayTy _, h | .fnTy _ _, .mapTy _ _, h
    | .fnTy _ _, .atomTy _, h | .fnTy _ _, .atomValTy _ _, h | .fnTy _ _, .unionTy _, h => by
        simp [beqS1Type] at h

  /-- Helper: `beqS1TypeList` implies propositional equality. -/
  theorem beqS1TypeList_eq : ∀ {xs ys : List S1Type}, beqS1TypeList xs ys = true → xs = ys
    | [], [], _ => rfl
    | x :: xs, y :: ys, h => by
        simp [beqS1TypeList] at h
        rw [beqS1Type_eq h.1, beqS1TypeList_eq h.2]
    | [], _ :: _, h => by simp [beqS1TypeList] at h
    | _ :: _, [], h => by simp [beqS1TypeList] at h
end

/-- Helper: `insertUniqueTy` preserves all previously present members. -/
theorem mem_insertUniqueTy_of_mem {ms : List S1Type} {t x : S1Type}
    (hx : x ∈ ms) : x ∈ insertUniqueTy ms t := by
  unfold insertUniqueTy
  split
  · exact hx
  · exact List.mem_append_left [t] hx

/-- Helper: `insertUniqueTy` always contains the inserted element `t`. -/
theorem mem_insertUniqueTy_self (ms : List S1Type) (t : S1Type) :
    t ∈ insertUniqueTy ms t := by
  unfold insertUniqueTy
  split
  · rename_i h
    rw [List.any_eq_true] at h
    rcases h with ⟨m, hm, hbeq⟩
    have hmt : m = t := beqS1Type_eq hbeq
    rw [← hmt]
    exact hm
  · exact List.mem_append_right ms (List.Mem.head [])

/-- Helper: `mergeMemberList` preserves all members already in `acc`. -/
theorem mem_mergeMemberList_left (acc rest : List S1Type) {x : S1Type}
    (hx : x ∈ acc) : x ∈ mergeMemberList acc rest := by
  induction rest generalizing acc with
  | nil => exact hx
  | cons m ms ih =>
      exact ih (insertUniqueTy acc m) (mem_insertUniqueTy_of_mem hx)

/-- Helper: `mergeMemberList` includes every member of `rest`. -/
theorem mem_mergeMemberList_right (acc rest : List S1Type) {x : S1Type}
    (hx : x ∈ rest) : x ∈ mergeMemberList acc rest := by
  induction rest generalizing acc with
  | nil => cases hx
  | cons m ms ih =>
      cases hx with
      | head =>
          exact mem_mergeMemberList_left (insertUniqueTy acc x) ms (mem_insertUniqueTy_self acc x)
      | tail _ htail =>
          exact ih (insertUniqueTy acc m) htail

/-- Helper: `mergeMemberList` introduces no elements outside `acc` or `rest`. -/
theorem mem_mergeMemberList_elim (acc rest : List S1Type) {x : S1Type}
    (hx : x ∈ mergeMemberList acc rest) : x ∈ acc ∨ x ∈ rest := by
  induction rest generalizing acc with
  | nil => exact Or.inl hx
  | cons m ms ih =>
      rcases ih (insertUniqueTy acc m) hx with h1 | h2
      · unfold insertUniqueTy at h1
        split at h1
        · exact Or.inl h1
        · rcases List.mem_append.mp h1 with ha | hm
          · exact Or.inl ha
          · cases hm with
            | head => exact Or.inr (List.Mem.head ms)
            | tail _ hnil => cases hnil
      · exact Or.inr (List.Mem.tail m h2)

/-- Helper: `containsAtom ty a = true` iff `.atomTy a ∈ unionMembers ty`. -/
theorem containsAtom_iff_mem_unionMembers (ty : S1Type) (a : AtomId) :
    containsAtom ty a = true ↔ S1Type.atomTy a ∈ unionMembers ty := by
  cases ty with
  | atomTy b =>
      simp [containsAtom, unionMembers]
      constructor
      · intro h; exact h.symm
      · intro h; exact h.symm
  | unionTy ms =>
      simp [containsAtom, unionMembers, List.any_eq_true]
      constructor
      · rintro ⟨m, hm, hmatch⟩
        cases m <;> simp at hmatch
        subst hmatch
        exact hm
      · intro hmem
        exact ⟨.atomTy a, hmem, by simp⟩
  | anyTy | intTy | boolTy | strTy | arrayTy _ | mapTy _ _ | atomValTy _ _ | fnTy _ _ =>
      simp [containsAtom, unionMembers]

/-- Helper: any type containing an atom is guaranteed to be tagged (`isTagged = true`). -/
theorem isTagged_of_containsAtom {ty : S1Type} {a : AtomId}
    (h : containsAtom ty a = true) : isTagged ty = true := by
  cases ty <;> simp [containsAtom, isTagged] at h ⊢

/-- Helper: simplifies `s1UnionMerge` when both operands are non-`#any`. -/
theorem s1UnionMerge_of_ne_any {a b : S1Type} (ha : a ≠ .anyTy) (hb : b ≠ .anyTy) :
    s1UnionMerge a b =
      if beqS1Type a b then a
      else
        match mergeMemberList (unionMembers a) (unionMembers b) with
        | [single] => single
        | ms => .unionTy ms := by
  cases a <;> cases b <;>
    first | exact False.elim (ha rfl) | exact False.elim (hb rfl) | rfl

/-- Theorem 1: `s1UnionMerge` preserves every atom present in the left operand
    (provided neither operand is `.anyTy`). -/
theorem s1UnionMerge_preserves_atom_left {t1 t2 : S1Type} {a : AtomId}
    (h1 : t1 ≠ .anyTy) (h2 : t2 ≠ .anyTy)
    (ha : containsAtom t1 a = true) :
    containsAtom (s1UnionMerge t1 t2) a = true := by
  have hmem : S1Type.atomTy a ∈ unionMembers t1 :=
    (containsAtom_iff_mem_unionMembers t1 a).mp ha
  rw [s1UnionMerge_of_ne_any h1 h2]
  split
  · exact ha
  · have hmem_ms : S1Type.atomTy a ∈ mergeMemberList (unionMembers t1) (unionMembers t2) :=
      mem_mergeMemberList_left (unionMembers t1) (unionMembers t2) hmem
    generalize hms : mergeMemberList (unionMembers t1) (unionMembers t2) = ms at hmem_ms ⊢
    cases ms with
    | nil => cases hmem_ms
    | cons x xs =>
        cases xs with
        | nil =>
            cases hmem_ms with
            | head => simp [containsAtom]
            | tail _ hnil => cases hnil
        | cons y ys =>
            exact (containsAtom_iff_mem_unionMembers (.unionTy (x :: y :: ys)) a).mpr hmem_ms

/-- Theorem 2: `s1UnionMerge` preserves every atom present in the right operand
    (provided neither operand is `.anyTy`). -/
theorem s1UnionMerge_preserves_atom_right {t1 t2 : S1Type} {a : AtomId}
    (h1 : t1 ≠ .anyTy) (h2 : t2 ≠ .anyTy)
    (ha : containsAtom t2 a = true) :
    containsAtom (s1UnionMerge t1 t2) a = true := by
  have hmem : S1Type.atomTy a ∈ unionMembers t2 :=
    (containsAtom_iff_mem_unionMembers t2 a).mp ha
  rw [s1UnionMerge_of_ne_any h1 h2]
  split
  · rename_i hbeq
    rw [beqS1Type_eq hbeq]
    exact ha
  · have hmem_ms : S1Type.atomTy a ∈ mergeMemberList (unionMembers t1) (unionMembers t2) :=
      mem_mergeMemberList_right (unionMembers t1) (unionMembers t2) hmem
    generalize hms : mergeMemberList (unionMembers t1) (unionMembers t2) = ms at hmem_ms ⊢
    cases ms with
    | nil => cases hmem_ms
    | cons x xs =>
        cases xs with
        | nil =>
            cases hmem_ms with
            | head => simp [containsAtom]
            | tail _ hnil => cases hnil
        | cons y ys =>
            exact (containsAtom_iff_mem_unionMembers (.unionTy (x :: y :: ys)) a).mpr hmem_ms

/-- Helper: `noAnyPayloadList` holds iff every element satisfies `noAnyPayload`. -/
theorem noAnyPayloadList_iff (ms : List S1Type) :
    noAnyPayloadList ms = true ↔ ∀ m ∈ ms, noAnyPayload m = true := by
  induction ms with
  | nil => simp [noAnyPayloadList]
  | cons x xs ih =>
      simp [noAnyPayloadList, ih]

/-- Helper: every member of `unionMembers t` satisfies `noAnyPayload` when `t` does. -/
theorem noAnyPayload_unionMembers {t : S1Type} (ht : noAnyPayload t = true) :
    ∀ m ∈ unionMembers t, noAnyPayload m = true := by
  cases t with
  | unionTy ms =>
      simp [unionMembers]
      exact (noAnyPayloadList_iff ms).mp ht
  | anyTy => simp [noAnyPayload] at ht
  | intTy | boolTy | strTy | arrayTy _ | mapTy _ _ | atomTy _ | atomValTy _ _ | fnTy _ _ =>
      intro m hm
      simp [unionMembers] at hm
      subst hm
      exact ht

/-- Theorem 3: `s1UnionMerge` preserves `#any`-payload-freedom (`noAnyPayload`). -/
theorem s1UnionMerge_preserves_noAnyPayload {t1 t2 : S1Type}
    (h1 : noAnyPayload t1 = true) (h2 : noAnyPayload t2 = true) :
    noAnyPayload (s1UnionMerge t1 t2) = true := by
  have h1ne : t1 ≠ .anyTy := by intro h; subst h; simp [noAnyPayload] at h1
  have h2ne : t2 ≠ .anyTy := by intro h; subst h; simp [noAnyPayload] at h2
  rw [s1UnionMerge_of_ne_any h1ne h2ne]
  split
  · exact h1
  · have hall : ∀ m ∈ mergeMemberList (unionMembers t1) (unionMembers t2), noAnyPayload m = true := by
      intro m hm
      rcases mem_mergeMemberList_elim (unionMembers t1) (unionMembers t2) hm with hl | hr
      · exact noAnyPayload_unionMembers h1 m hl
      · exact noAnyPayload_unionMembers h2 m hr
    generalize hms : mergeMemberList (unionMembers t1) (unionMembers t2) = ms at hall ⊢
    cases ms with
    | nil => simp [noAnyPayload, noAnyPayloadList]
    | cons x xs =>
        cases xs with
        | nil =>
            exact hall x (List.Mem.head [])
        | cons y ys =>
            simp [noAnyPayload]
            exact (noAnyPayloadList_iff (x :: y :: ys)).mpr hall

/-- Theorem 4: `removeAtomFromTy` preserves every atom `b ≠ a`. -/
theorem removeAtomFromTy_preserves_other {ty : S1Type} {a b : AtomId}
    (hne : b ≠ a) (hb : containsAtom ty b = true) :
    containsAtom (removeAtomFromTy ty a) b = true := by
  cases ty with
  | atomTy c =>
      simp [containsAtom] at hb
      subst hb
      have hca : (c == a) = false := beq_false_of_ne hne
      simp [removeAtomFromTy, hca, containsAtom]
  | unionTy ms =>
      have hmem : S1Type.atomTy b ∈ ms :=
        (containsAtom_iff_mem_unionMembers (.unionTy ms) b).mp hb
      have hba : (b == a) = false := beq_false_of_ne hne
      have hmem_kept : S1Type.atomTy b ∈
          ms.filter (fun m => match m with | .atomTy c => !(c == a) | _ => true) := by
        rw [List.mem_filter]
        exact ⟨hmem, by simp [hba]⟩
      exact (containsAtom_iff_mem_unionMembers (removeAtomFromTy (.unionTy ms) a) b).mpr hmem_kept
  | anyTy | intTy | boolTy | strTy | arrayTy _ | mapTy _ _ | atomValTy _ _ | fnTy _ _ =>
      simp [containsAtom] at hb

/-- Theorem 5: `removeAtomFromTy` cleanly removes the handled atom `a`. -/
theorem removeAtomFromTy_removes_self (ty : S1Type) (a : AtomId) :
    containsAtom (removeAtomFromTy ty a) a = false := by
  cases ty with
  | atomTy c =>
      unfold removeAtomFromTy
      by_cases h : c = a
      · subst h; simp [containsAtom]
      · have hca : (c == a) = false := beq_false_of_ne h
        simp [hca, containsAtom]
  | unionTy ms =>
      cases hc : containsAtom (removeAtomFromTy (.unionTy ms) a) a with
      | false => rfl
      | true =>
          have hm := (containsAtom_iff_mem_unionMembers (removeAtomFromTy (.unionTy ms) a) a).mp hc
          simp [removeAtomFromTy, unionMembers, List.mem_filter] at hm
  | anyTy | intTy | boolTy | strTy | arrayTy _ | mapTy _ _ | atomValTy _ _ | fnTy _ _ =>
      simp [removeAtomFromTy, containsAtom]

/-- Theorem 6: `removeAtomFromTy` preserves `noAnyPayload`. -/
theorem removeAtomFromTy_preserves_noAnyPayload {ty : S1Type} (a : AtomId)
    (ht : noAnyPayload ty = true) :
    noAnyPayload (removeAtomFromTy ty a) = true := by
  cases ty with
  | atomTy c =>
      unfold removeAtomFromTy
      by_cases h : c = a
      · subst h; simp [noAnyPayload, noAnyPayloadList]
      · have hca : (c == a) = false := beq_false_of_ne h
        simp [hca, noAnyPayload]
  | unionTy ms =>
      simp [removeAtomFromTy, noAnyPayload]
      rw [noAnyPayloadList_iff]
      intro m hm
      exact (noAnyPayloadList_iff ms).mp ht m (List.mem_filter.mp hm).1
  | anyTy | intTy | boolTy | strTy | arrayTy _ | mapTy _ _ | atomValTy _ _ | fnTy _ _ =>
      exact ht

/-! ============================================================================
    PART 2: LEXICAL ENVIRONMENTS, PARAMETER SHADOWING, & LAMBDA BODY AST
    ============================================================================ -/

/-- Lexical type environment mapping variables to their static `S1Type`
    (most recent / innermost binding at the head). -/
abbrev TyEnv := List (VarId × S1Type)

/-- Looks up variable `x` in lexical environment `env`, returning `.anyTy` if unbound. -/
def envLookup : TyEnv → VarId → S1Type
  | [], _ => .anyTy
  | (y, ty) :: rest, x => if y == x then ty else envLookup rest x

/-- Extends `env` with a single shadowing binding `(x, ty)`. -/
def envExtend (env : TyEnv) (x : VarId) (ty : S1Type) : TyEnv :=
  (x, ty) :: env

/-- Extends `env` with a list of lambda parameter bindings `params` so that later
    (or inner) bindings shadow outer bindings in `env`. -/
def envExtendMany (env : TyEnv) (params : List (VarId × S1Type)) : TyEnv :=
  params.foldl (fun acc p => envExtend acc p.1 p.2) env

/-- Theorem 7: Shadowing a variable `x` with `ty` always resolves `x` to `ty`,
    completely independent of any outer binding in `env`. -/
theorem envLookup_extend_same (env : TyEnv) (x : VarId) (ty : S1Type) :
    envLookup (envExtend env x ty) x = ty := by
  simp [envExtend, envLookup]

/-- Theorem 8: Extending `env` with `y ≠ x` preserves the outer binding of `x`. -/
theorem envLookup_extend_other (env : TyEnv) {x y : VarId} (hne : y ≠ x) (ty : S1Type) :
    envLookup (envExtend env y ty) x = envLookup env x := by
  have hyx : (y == x) = false := beq_false_of_ne hne
  simp [envExtend, envLookup, hyx]

/-- Theorem 9: Nested lambda parameter shadowing: an inner parameter `(x, tInner)`
    strictly shadows an outer parameter `(x, tOuter)`. -/
theorem envLookup_nested_shadow (outerEnv : TyEnv) (x : VarId) (tOuter tInner : S1Type) :
    envLookup (envExtend (envExtend outerEnv x tOuter) x tInner) x = tInner := by
  simp [envExtend, envLookup]

/-- Theorem 10: Single-parameter `envExtendMany` shadows any outer binding of `x`. -/
theorem envLookup_extendMany_single (outerEnv : TyEnv) (x : VarId) (ty : S1Type) :
    envLookup (envExtendMany outerEnv [(x, ty)]) x = ty := by
  simp [envExtendMany, envExtend, envLookup]

/-- Theorem 11: In a multi-parameter list `[(x, tx), (y, ty)]` with `y ≠ x`,
    both parameters shadow their outer bindings cleanly. -/
theorem envLookup_extendMany_pair (outerEnv : TyEnv) {x y : VarId} (hne : y ≠ x)
    (tx ty : S1Type) :
    envLookup (envExtendMany outerEnv [(x, tx), (y, ty)]) x = tx ∧
    envLookup (envExtendMany outerEnv [(x, tx), (y, ty)]) y = ty := by
  have hyx : (y == x) = false := beq_false_of_ne hne
  simp [envExtendMany, envExtend, envLookup, hyx]

/-- Abstract syntax of Stage 1 lambda bodies covering S29 (`#atomVal` constructors)
    and S30 (array index `#outOfBounds`, array `.set` `#outOfBounds`, map `.get`
    `#notFound`, `else` failure handling, `if` branches, `let` shadowing, and
    nested lambdas). -/
inductive LamExpr where
  | litInt (n : Int)
  | litBool (b : Bool)
  | litStr (s : String)
  | litAtom (a : AtomId)
  | var (x : VarId)
  | atomCtor (tag : AtomId) (payload : LamExpr)
  | arrIndex (arr : LamExpr) (idx : LamExpr)
  | arrSet (arr : LamExpr) (idx : LamExpr) (val : LamExpr)
  | mapGet (mp : LamExpr) (key : LamExpr)
  | ifExpr (cond : LamExpr) (thenBr : LamExpr) (elseBr : LamExpr)
  | letExpr (x : VarId) (rhs : LamExpr) (body : LamExpr)
  | elseHandle (body : LamExpr) (handledAtom : AtomId) (fallback : LamExpr)
  | lamExpr (params : List (VarId × S1Type)) (body : LamExpr)
  deriving Repr

/-! ============================================================================
    PART 3: BODY-FIRST LAMBDA RETURN TYPE INFERENCE & FAILURE-ATOM PRESERVATION
    ============================================================================ -/

/-- Body-first Stage 1 expression type inference under lexical environment `env`.
    Key S29 & S30 guarantees:
    - `atomCtor tag e` infers `.atomValTy tag (inferBodyTy env e)` (exact payload type!).
    - `arrIndex a i` on `.arrayTy et` infers `et | #outOfBounds`.
    - `arrSet a i v` on `.arrayTy et` infers `.arrayTy et | #outOfBounds`.
    - `mapGet m k` on `.mapTy _ vt` infers `vt | #notFound`.
    - `elseHandle body h fb` removes ONLY `h` from `body`'s type and merges `fb`,
      preserving every other unhandled failure atom `a ≠ h`. -/
def inferBodyTy (env : TyEnv) : LamExpr → S1Type
  | .litInt _ => .intTy
  | .litBool _ => .boolTy
  | .litStr _ => .strTy
  | .litAtom a => .atomTy a
  | .var x => envLookup env x
  | .atomCtor tag payload =>
      let pt := inferBodyTy env payload
      .atomValTy tag pt
  | .arrIndex arr _ =>
      match inferBodyTy env arr with
      | .arrayTy et => s1UnionMerge et (.atomTy ATOM_OUT_OF_BOUNDS)
      | _ => .anyTy
  | .arrSet arr _ _ =>
      match inferBodyTy env arr with
      | .arrayTy et => s1UnionMerge (.arrayTy et) (.atomTy ATOM_OUT_OF_BOUNDS)
      | _ => .anyTy
  | .mapGet mp _ =>
      match inferBodyTy env mp with
      | .mapTy _ vt => s1UnionMerge vt (.atomTy ATOM_NOT_FOUND)
      | _ => .anyTy
  | .ifExpr _ thenBr elseBr =>
      s1UnionMerge (inferBodyTy env thenBr) (inferBodyTy env elseBr)
  | .letExpr x rhs body =>
      let rt := inferBodyTy env rhs
      inferBodyTy (envExtend env x rt) body
  | .elseHandle body handledAtom fallback =>
      let bt := inferBodyTy env body
      let ft := inferBodyTy env fallback
      let rem := removeAtomFromTy bt handledAtom
      match rem with
      | .unionTy [] => ft
      | _ => s1UnionMerge rem ft
  | .lamExpr params body =>
      let pTys := params.map Prod.snd
      let rTy := inferBodyTy (envExtendMany env params) body
      .fnTy pTys rTy

/-- Top-level body-first lambda return type inference (S29 & S30):
    extends `outerEnv` with `params` (shadowing any outer variables of the same name)
    and infers the return `S1Type` directly from the lowered body. -/
def inferLambdaRetTy (outerEnv : TyEnv) (params : List (VarId × S1Type)) (body : LamExpr) : S1Type :=
  inferBodyTy (envExtendMany outerEnv params) body

/-- Inductive predicate `WellTypedBody env e` asserting that every variable, array
    receiver, map receiver, and branch in `e` has concrete (non-`#any`) static types
    under `env`. -/
inductive WellTypedBody : TyEnv → LamExpr → Prop where
  | litInt (env : TyEnv) (n : Int) : WellTypedBody env (.litInt n)
  | litBool (env : TyEnv) (b : Bool) : WellTypedBody env (.litBool b)
  | litStr (env : TyEnv) (s : String) : WellTypedBody env (.litStr s)
  | litAtom (env : TyEnv) (a : AtomId) : WellTypedBody env (.litAtom a)
  | var (env : TyEnv) (x : VarId)
      (h : noAnyPayload (envLookup env x) = true) :
      WellTypedBody env (.var x)
  | atomCtor (env : TyEnv) (tag : AtomId) (e : LamExpr)
      (he : WellTypedBody env e) :
      WellTypedBody env (.atomCtor tag e)
  | arrIndex (env : TyEnv) (a i : LamExpr) (et : S1Type)
      (ha : WellTypedBody env a)
      (hi : WellTypedBody env i)
      (hty : inferBodyTy env a = .arrayTy et) :
      WellTypedBody env (.arrIndex a i)
  | arrSet (env : TyEnv) (a i v : LamExpr) (et : S1Type)
      (ha : WellTypedBody env a)
      (hi : WellTypedBody env i)
      (hv : WellTypedBody env v)
      (hty : inferBodyTy env a = .arrayTy et) :
      WellTypedBody env (.arrSet a i v)
  | mapGet (env : TyEnv) (m k : LamExpr) (kt vt : S1Type)
      (hm : WellTypedBody env m)
      (hk : WellTypedBody env k)
      (hty : inferBodyTy env m = .mapTy kt vt) :
      WellTypedBody env (.mapGet m k)
  | ifExpr (env : TyEnv) (c t f : LamExpr)
      (hc : WellTypedBody env c)
      (ht : WellTypedBody env t)
      (hf : WellTypedBody env f) :
      WellTypedBody env (.ifExpr c t f)
  | letExpr (env : TyEnv) (x : VarId) (rhs body : LamExpr)
      (hrhs : WellTypedBody env rhs)
      (hbody : WellTypedBody (envExtend env x (inferBodyTy env rhs)) body) :
      WellTypedBody env (.letExpr x rhs body)
  | elseHandle (env : TyEnv) (body fb : LamExpr) (h : AtomId)
      (hbody : WellTypedBody env body)
      (hfb : WellTypedBody env fb) :
      WellTypedBody env (.elseHandle body h fb)
  | lamExpr (env : TyEnv) (params : List (VarId × S1Type)) (body : LamExpr)
      (hp : ∀ p ∈ params, noAnyPayload p.2 = true)
      (hbody : WellTypedBody (envExtendMany env params) body) :
      WellTypedBody env (.lamExpr params body)

/-- Theorem 12 (S29 Core `#any`-Payload-Freedom):
    For every well-typed lambda body `e` under `env`, `inferBodyTy env e` is
    guaranteed `#any`-payload-free (`noAnyPayload = true`). -/
theorem inferBodyTy_noAnyPayload {env : TyEnv} {e : LamExpr}
    (hw : WellTypedBody env e) : noAnyPayload (inferBodyTy env e) = true := by
  induction hw with
  | litInt _ _ => rfl
  | litBool _ _ => rfl
  | litStr _ _ => rfl
  | litAtom _ _ => rfl
  | var _ _ h => exact h
  | atomCtor _ _ _ _ ih =>
      simp [inferBodyTy, noAnyPayload, ih]
  | arrIndex env a i et _ _ hty iha _ =>
      simp [inferBodyTy, hty]
      rw [hty] at iha
      simp [noAnyPayload] at iha
      exact s1UnionMerge_preserves_noAnyPayload iha rfl
  | arrSet env a i v et _ _ _ hty iha _ _ =>
      simp [inferBodyTy, hty]
      rw [hty] at iha
      exact s1UnionMerge_preserves_noAnyPayload iha rfl
  | mapGet env m k kt vt _ _ hty ihm _ =>
      simp [inferBodyTy, hty]
      rw [hty] at ihm
      simp [noAnyPayload] at ihm
      exact s1UnionMerge_preserves_noAnyPayload ihm.2 rfl
  | ifExpr _ _ _ _ _ _ _ _ iht ihf =>
      simp [inferBodyTy]
      exact s1UnionMerge_preserves_noAnyPayload iht ihf
  | letExpr _ _ _ _ _ _ _ ihb =>
      simp [inferBodyTy]
      exact ihb
  | elseHandle env body fb h _ _ ihb ihf =>
      simp [inferBodyTy]
      have hrem : noAnyPayload (removeAtomFromTy (inferBodyTy env body) h) = true :=
        removeAtomFromTy_preserves_noAnyPayload h ihb
      cases hr : removeAtomFromTy (inferBodyTy env body) h with
      | unionTy ms =>
          cases ms with
          | nil => exact ihf
          | cons x xs =>
              rw [hr] at hrem
              exact s1UnionMerge_preserves_noAnyPayload hrem ihf
      | anyTy | intTy | boolTy | strTy | arrayTy _ | mapTy _ _ | atomTy _ | atomValTy _ _ | fnTy _ _ =>
          rw [hr] at hrem
          exact s1UnionMerge_preserves_noAnyPayload hrem ihf
  | lamExpr env params body hp _ ihb =>
      simp [inferBodyTy, noAnyPayload]
      refine ⟨?_, ihb⟩
      rw [noAnyPayloadList_iff]
      intro m hm
      rw [List.mem_map] at hm
      rcases hm with ⟨p, hpm, rfl⟩
      exact hp p hpm

/-- Corollary: `inferBodyTy` on a well-typed body is never `.anyTy`. -/
theorem inferBodyTy_ne_any {env : TyEnv} {e : LamExpr}
    (hw : WellTypedBody env e) : inferBodyTy env e ≠ .anyTy := by
  intro h
  have hno := inferBodyTy_noAnyPayload hw
  rw [h] at hno
  simp [noAnyPayload] at hno

/-- Theorem 13 (S29 Exact `#atomVal` Constructor Inference):
    Body-first lambda inference on `#tag(payload)` always yields `.atomValTy tag P`
    where `P` is the exact inferred type of `payload` under the shadowed environment
    (and `P ≠ .anyTy` whenever `payload` is well-typed). -/
theorem inferLambdaRetTy_atomCtor_exact (outerEnv : TyEnv) (params : List (VarId × S1Type))
    (tag : AtomId) (payload : LamExpr)
    (hw : WellTypedBody (envExtendMany outerEnv params) payload) :
    inferLambdaRetTy outerEnv params (.atomCtor tag payload) =
      .atomValTy tag (inferBodyTy (envExtendMany outerEnv params) payload) ∧
    inferBodyTy (envExtendMany outerEnv params) payload ≠ .anyTy ∧
    noAnyPayload (inferLambdaRetTy outerEnv params (.atomCtor tag payload)) = true := by
  refine ⟨rfl, inferBodyTy_ne_any hw, ?_⟩
  exact inferBodyTy_noAnyPayload (WellTypedBody.atomCtor _ tag payload hw)

/-- Semantic judgment `MayEmitFailure env e a` characterizing every unhandled failure
    atom `a` (`#outOfBounds` or `#notFound`) that expression `e` can emit at runtime
    under lexical environment `env`. -/
inductive MayEmitFailure : TyEnv → LamExpr → AtomId → Prop where
  | litAtom (env : TyEnv) (a : AtomId) :
      MayEmitFailure env (.litAtom a) a
  | arrIndex (env : TyEnv) (a i : LamExpr) (et : S1Type)
      (hty : inferBodyTy env a = .arrayTy et) :
      MayEmitFailure env (.arrIndex a i) ATOM_OUT_OF_BOUNDS
  | arrSet (env : TyEnv) (a i v : LamExpr) (et : S1Type)
      (hty : inferBodyTy env a = .arrayTy et) :
      MayEmitFailure env (.arrSet a i v) ATOM_OUT_OF_BOUNDS
  | mapGet (env : TyEnv) (m k : LamExpr) (kt vt : S1Type)
      (hty : inferBodyTy env m = .mapTy kt vt) :
      MayEmitFailure env (.mapGet m k) ATOM_NOT_FOUND
  | ifThen (env : TyEnv) (c t f : LamExpr) (a : AtomId)
      (ht : MayEmitFailure env t a) :
      MayEmitFailure env (.ifExpr c t f) a
  | ifElse (env : TyEnv) (c t f : LamExpr) (a : AtomId)
      (hf : MayEmitFailure env f a) :
      MayEmitFailure env (.ifExpr c t f) a
  | letBody (env : TyEnv) (x : VarId) (rhs body : LamExpr) (a : AtomId)
      (hb : MayEmitFailure (envExtend env x (inferBodyTy env rhs)) body a) :
      MayEmitFailure env (.letExpr x rhs body) a
  | elseUnhandled (env : TyEnv) (body fb : LamExpr) (h a : AtomId)
      (hne : a ≠ h)
      (hb : MayEmitFailure env body a) :
      MayEmitFailure env (.elseHandle body h fb) a
  | elseFallback (env : TyEnv) (body fb : LamExpr) (h a : AtomId)
      (hfb : MayEmitFailure env fb a) :
      MayEmitFailure env (.elseHandle body h fb) a

/-- Theorem 14 (S30 Universal Unhandled Failure-Atom Preservation):
    For ANY well-typed expression `e` under `env` and ANY failure atom `a`, if `e`
    can emit unhandled failure atom `a`, then `inferBodyTy env e` MUST contain `a`
    (`containsAtom = true`) and MUST be tagged (`isTagged = true`). -/
theorem inferBodyTy_preserves_unhandled_failure {env : TyEnv} {e : LamExpr} {a : AtomId}
    (hw : WellTypedBody env e) (hf : MayEmitFailure env e a) :
    containsAtom (inferBodyTy env e) a = true ∧ isTagged (inferBodyTy env e) = true := by
  have hcontains : containsAtom (inferBodyTy env e) a = true := by
    induction hf with
    | litAtom env a =>
        simp [inferBodyTy, containsAtom]
    | arrIndex env arr idx et hty =>
        cases hw with
        | arrIndex _ _ _ et' ha _ hty' =>
            rw [hty] at hty'
            cases hty'
            have het_ne : et ≠ .anyTy := by
              have hno := inferBodyTy_noAnyPayload ha
              rw [hty] at hno
              simp [noAnyPayload] at hno
              intro heq; subst heq; simp [noAnyPayload] at hno
            simp [inferBodyTy, hty]
            exact s1UnionMerge_preserves_atom_right het_ne (by simp) (by simp [containsAtom])
    | arrSet env arr idx val et hty =>
        cases hw with
        | arrSet _ _ _ _ et' ha _ _ hty' =>
            rw [hty] at hty'
            cases hty'
            simp [inferBodyTy, hty]
            exact s1UnionMerge_preserves_atom_right (by simp) (by simp) (by simp [containsAtom])
    | mapGet env mp key kt vt hty =>
        cases hw with
        | mapGet _ _ _ kt' vt' hm _ hty' =>
            rw [hty] at hty'
            cases hty'
            have hvt_ne : vt ≠ .anyTy := by
              have hno := inferBodyTy_noAnyPayload hm
              rw [hty] at hno
              simp [noAnyPayload] at hno
              intro heq; subst heq; simp [noAnyPayload] at hno
            simp [inferBodyTy, hty]
            exact s1UnionMerge_preserves_atom_right hvt_ne (by simp) (by simp [containsAtom])
    | ifThen env c t f a _ ih =>
        cases hw with
        | ifExpr _ _ _ _ _ hwt hwf =>
            simp [inferBodyTy]
            exact s1UnionMerge_preserves_atom_left
              (inferBodyTy_ne_any hwt) (inferBodyTy_ne_any hwf) (ih hwt)
    | ifElse env c t f a _ ih =>
        cases hw with
        | ifExpr _ _ _ _ _ hwt hwf =>
            simp [inferBodyTy]
            exact s1UnionMerge_preserves_atom_right
              (inferBodyTy_ne_any hwt) (inferBodyTy_ne_any hwf) (ih hwf)
    | letBody env x rhs body a _ ih =>
        cases hw with
        | letExpr _ _ _ _ _ hwb =>
            simp [inferBodyTy]
            exact ih hwb
    | elseUnhandled env body fb h a hne _ ih =>
        cases hw with
        | elseHandle _ _ _ _ hwb hwf =>
            simp [inferBodyTy]
            have hrem_a : containsAtom (removeAtomFromTy (inferBodyTy env body) h) a = true :=
              removeAtomFromTy_preserves_other hne (ih hwb)
            have hrem_ne : removeAtomFromTy (inferBodyTy env body) h ≠ .anyTy := by
              intro heq
              rw [heq] at hrem_a
              simp [containsAtom] at hrem_a
            cases hrem : removeAtomFromTy (inferBodyTy env body) h with
            | unionTy ms =>
                cases ms with
                | nil =>
                    rw [hrem] at hrem_a
                    simp [containsAtom] at hrem_a
                | cons x xs =>
                    rw [hrem] at hrem_a
                    exact s1UnionMerge_preserves_atom_left
                      (by simp) (inferBodyTy_ne_any hwf) hrem_a
            | anyTy =>
                exact False.elim (hrem_ne hrem)
            | intTy | boolTy | strTy | arrayTy _ | mapTy _ _ | atomTy _ | atomValTy _ _ | fnTy _ _ =>
                rw [hrem] at hrem_a
                exact s1UnionMerge_preserves_atom_left
                  (by simp) (inferBodyTy_ne_any hwf) hrem_a
    | elseFallback env body fb h a _ ih =>
        cases hw with
        | elseHandle _ _ _ _ hwb hwf =>
            simp [inferBodyTy]
            have hfb_a := ih hwf
            have hrem_no := removeAtomFromTy_preserves_noAnyPayload h (inferBodyTy_noAnyPayload hwb)
            cases hrem : removeAtomFromTy (inferBodyTy env body) h with
            | unionTy ms =>
                cases ms with
                | nil => exact hfb_a
                | cons x xs =>
                    exact s1UnionMerge_preserves_atom_right
                      (by simp) (inferBodyTy_ne_any hwf) hfb_a
            | anyTy =>
                rw [hrem] at hrem_no
                simp [noAnyPayload] at hrem_no
            | intTy | boolTy | strTy | arrayTy _ | mapTy _ _ | atomTy _ | atomValTy _ _ | fnTy _ _ =>
                exact s1UnionMerge_preserves_atom_right
                  (by simp) (inferBodyTy_ne_any hwf) hfb_a
  exact ⟨hcontains, isTagged_of_containsAtom hcontains⟩

/-- Theorem 15 (S30 Shadowed-Parameter Failure-Atom Preservation):
    Across ANY outer environment `outerEnv` (even when `outerEnv` binds the same variable
    names to scalar types like `#int`), `inferLambdaRetTy` preserves every unhandled
    `#outOfBounds` and `#notFound` failure atom emitted by the lambda body under `params`. -/
theorem inferLambdaRetTy_preserves_failure_across_shadowing
    (outerEnv : TyEnv) (params : List (VarId × S1Type)) (body : LamExpr) (a : AtomId)
    (hw : WellTypedBody (envExtendMany outerEnv params) body)
    (hf : MayEmitFailure (envExtendMany outerEnv params) body a) :
    containsAtom (inferLambdaRetTy outerEnv params body) a = true ∧
    isTagged (inferLambdaRetTy outerEnv params body) = true :=
  inferBodyTy_preserves_unhandled_failure hw hf

/-- Theorem 16 (S30 Shadowed Array Parameter `#outOfBounds` Invariance):
    When outer variable `x` has ANY type (e.g. `#int`), a lambda `λ(x : #array(et)) => x[0]`
    infers `s1UnionMerge et #outOfBounds`, preserving `#outOfBounds` and taggedness. -/
theorem shadowed_array_param_preserves_oob (outerEnv : TyEnv) (x : VarId) (et : S1Type)
    (het : noAnyPayload et = true) :
    containsAtom (inferLambdaRetTy outerEnv [(x, .arrayTy et)] (.arrIndex (.var x) (.litInt 0)))
      ATOM_OUT_OF_BOUNDS = true ∧
    isTagged (inferLambdaRetTy outerEnv [(x, .arrayTy et)] (.arrIndex (.var x) (.litInt 0))) = true := by
  have hw_arr : WellTypedBody (envExtendMany outerEnv [(x, .arrayTy et)]) (.var x) := by
    apply WellTypedBody.var
    rw [envLookup_extendMany_single]
    exact het
  have hty : inferBodyTy (envExtendMany outerEnv [(x, .arrayTy et)]) (.var x) = .arrayTy et := by
    simp [inferBodyTy, envLookup_extendMany_single]
  have hw : WellTypedBody (envExtendMany outerEnv [(x, .arrayTy et)]) (.arrIndex (.var x) (.litInt 0)) :=
    WellTypedBody.arrIndex _ _ _ et hw_arr (WellTypedBody.litInt _ 0) hty
  have hf : MayEmitFailure (envExtendMany outerEnv [(x, .arrayTy et)]) (.arrIndex (.var x) (.litInt 0))
      ATOM_OUT_OF_BOUNDS :=
    MayEmitFailure.arrIndex _ _ _ et hty
  exact inferLambdaRetTy_preserves_failure_across_shadowing outerEnv [(x, .arrayTy et)] _ _ hw hf

/-- Theorem 17 (S30 Shadowed Map Parameter `#notFound` Invariance):
    When outer variable `x` has ANY type (e.g. `#int`), a lambda `λ(x : #map(kt, vt)) => x.get(0)`
    infers `s1UnionMerge vt #notFound`, preserving `#notFound` and taggedness. -/
theorem shadowed_map_param_preserves_notFound (outerEnv : TyEnv) (x : VarId) (kt vt : S1Type)
    (hkt : noAnyPayload kt = true) (hvt : noAnyPayload vt = true) :
    containsAtom (inferLambdaRetTy outerEnv [(x, .mapTy kt vt)] (.mapGet (.var x) (.litInt 0)))
      ATOM_NOT_FOUND = true ∧
    isTagged (inferLambdaRetTy outerEnv [(x, .mapTy kt vt)] (.mapGet (.var x) (.litInt 0))) = true := by
  have hw_map : WellTypedBody (envExtendMany outerEnv [(x, .mapTy kt vt)]) (.var x) := by
    apply WellTypedBody.var
    rw [envLookup_extendMany_single]
    simp [noAnyPayload, hkt, hvt]
  have hty : inferBodyTy (envExtendMany outerEnv [(x, .mapTy kt vt)]) (.var x) = .mapTy kt vt := by
    simp [inferBodyTy, envLookup_extendMany_single]
  have hw : WellTypedBody (envExtendMany outerEnv [(x, .mapTy kt vt)]) (.mapGet (.var x) (.litInt 0)) :=
    WellTypedBody.mapGet _ _ _ kt vt hw_map (WellTypedBody.litInt _ 0) hty
  have hf : MayEmitFailure (envExtendMany outerEnv [(x, .mapTy kt vt)]) (.mapGet (.var x) (.litInt 0))
      ATOM_NOT_FOUND :=
    MayEmitFailure.mapGet _ _ _ kt vt hty
  exact inferLambdaRetTy_preserves_failure_across_shadowing outerEnv [(x, .mapTy kt vt)] _ _ hw hf

/-- Theorem 18 (S30 Selective `else` Handler Preserves Unhandled `#notFound`):
    Handling `#outOfBounds` with `else #outOfBounds -> 0` on a branch that may also
    fail with `#notFound` preserves `#notFound` in the inferred lambda return type. -/
theorem selective_else_preserves_unhandled_notFound (outerEnv : TyEnv)
    (x y : VarId) (hne : y ≠ x) :
    let params := [(x, S1Type.arrayTy .intTy), (y, S1Type.mapTy .intTy .strTy)]
    let body := LamExpr.elseHandle
      (.ifExpr (.litBool true) (.arrIndex (.var x) (.litInt 0)) (.mapGet (.var y) (.litInt 0)))
      ATOM_OUT_OF_BOUNDS
      (.litInt 0)
    containsAtom (inferLambdaRetTy outerEnv params body) ATOM_NOT_FOUND = true ∧
    isTagged (inferLambdaRetTy outerEnv params body) = true := by
  intro params body
  have hpair := envLookup_extendMany_pair outerEnv hne (S1Type.arrayTy .intTy) (S1Type.mapTy .intTy .strTy)
  have hwx : WellTypedBody (envExtendMany outerEnv params) (.var x) := by
    apply WellTypedBody.var; rw [hpair.1]; rfl
  have hwy : WellTypedBody (envExtendMany outerEnv params) (.var y) := by
    apply WellTypedBody.var; rw [hpair.2]; rfl
  have htx : inferBodyTy (envExtendMany outerEnv params) (.var x) = .arrayTy .intTy := hpair.1
  have hty : inferBodyTy (envExtendMany outerEnv params) (.var y) = .mapTy .intTy .strTy := hpair.2
  have hw_if : WellTypedBody (envExtendMany outerEnv params)
      (.ifExpr (.litBool true) (.arrIndex (.var x) (.litInt 0)) (.mapGet (.var y) (.litInt 0))) :=
    WellTypedBody.ifExpr _ _ _ _ (WellTypedBody.litBool _ true)
      (WellTypedBody.arrIndex _ _ _ .intTy hwx (WellTypedBody.litInt _ 0) htx)
      (WellTypedBody.mapGet _ _ _ .intTy .strTy hwy (WellTypedBody.litInt _ 0) hty)
  have hw : WellTypedBody (envExtendMany outerEnv params) body :=
    WellTypedBody.elseHandle _ _ _ ATOM_OUT_OF_BOUNDS hw_if (WellTypedBody.litInt _ 0)
  have hf : MayEmitFailure (envExtendMany outerEnv params) body ATOM_NOT_FOUND :=
    MayEmitFailure.elseUnhandled _ _ _ ATOM_OUT_OF_BOUNDS ATOM_NOT_FOUND (by decide)
      (MayEmitFailure.ifElse _ _ _ _ ATOM_NOT_FOUND
        (MayEmitFailure.mapGet _ _ _ .intTy .strTy hty))
  exact inferLambdaRetTy_preserves_failure_across_shadowing outerEnv params body ATOM_NOT_FOUND hw hf

/-! ============================================================================
    PART 4: PERCEUS RC HEAP, `S1_KIND_PAIR` UNBOXING, & ZERO-UAF SOUNDNESS (S29)
    ============================================================================ -/

/-- A single Perceus RC heap allocation cell. -/
structure HeapCell where
  rc : Nat
  alive : Bool
  deriving Repr, DecidableEq

/-- Perceus RC heap modeling the `S1_KIND_PAIR` transport box (slot 0) and
    the RC payload object (slot 1) returned across a closure boundary. -/
structure PairHeap where
  pairCell : HeapCell
  payCell : HeapCell
  deriving Repr, DecidableEq

/-- Increments refcount on a live cell. -/
def cellInc (c : HeapCell) : HeapCell :=
  if c.alive then { c with rc := c.rc + 1 } else c

/-- Decrements refcount on a live cell; frees it (`alive := false`) when `rc` reaches 0. -/
def cellDrop (c : HeapCell) : HeapCell :=
  if c.alive then
    if c.rc ≤ 1 then { rc := 0, alive := false }
    else { c with rc := c.rc - 1 }
  else c

/-- Initial heap state when a closure returns a freshly boxed `S1_KIND_PAIR`
    containing an RC-owned payload object:
    - `pairCell` has `rc = 1, alive = true` (owned by caller until unboxed)
    - `payCell` has `rc = 1, alive = true` (owned exclusively by `pairCell`). -/
def boxedPairInitHeap : PairHeap :=
  { pairCell := { rc := 1, alive := true }
    payCell := { rc := 1, alive := true } }

/-- Determines whether `emit_load_tagged_pair` marks the loaded payload word `pv`
    as RC-managed for runtime tag `tagWord` given static return type `ty`.
    Mirrors `s1_tagged_rc_info` + `s1_type_word_is_rc` in `rc_meta.zed`. -/
def payloadNeedsRcForTag (ty : S1Type) (tagWord : Nat) : Bool :=
  match ty with
  | .atomValTy a p =>
      if atomTagId a == tagWord then wordIsRc p else false
  | .unionTy ms =>
      ms.any fun m =>
        match m with
        | .atomValTy a p => if atomTagId a == tagWord then wordIsRc p else false
        | .atomTy _ => false
        | other => if tagWord == TAG_NON_ATOM then wordIsRc other else false
  | _ => false

/-- S30/S29 load-site safety check: refuses `#any` or any tagged type containing
    an `#any` payload before emitting `emit_load_tagged_pair`. -/
def checkTaggedPairLoadSafe (ty : S1Type) : Bool :=
  isTagged ty && noAnyPayload ty

/-- Models the Stage 1 indirect-call unboxing sequence (`emit_load_tagged_pair`
    followed by dropping the temporary `S1_KIND_PAIR` transport box):
    1. If `isTagged inferredTy = false`, the caller does NOT unbox at all (raw pair
       pointer leak — the transport pair stays unfreed with `rc = 1`).
    2. If `isTagged inferredTy = true`:
       - Loads `(tagWord, pv)` from `pairCell`.
       - If `payloadNeedsRcForTag inferredTy tagWord = true`, emits `rcInc payCell`
         so the caller's `pv` vreg takes an independent RC reference.
       - Drops `pairCell`; when `pairCell` is freed (`rc = 0`), its runtime pair
         destructor drops the owned `payCell` field (`cellDrop`). -/
def execIndirectCallUnbox (inferredTy : S1Type) (actualTagWord : Nat) (h : PairHeap) : PairHeap :=
  if !isTagged inferredTy then
    h
  else
    let h1 :=
      if payloadNeedsRcForTag inferredTy actualTagWord then
        { h with payCell := cellInc h.payCell }
      else
        h
    let pairAfter := cellDrop h1.pairCell
    let payAfter := if !pairAfter.alive then cellDrop h1.payCell else h1.payCell
    { pairCell := pairAfter, payCell := payAfter }

/-- Theorem 19 (S29 Exact `#atomVal` RC Recognition):
    For any `#atomVal(tag, P)` where `wordIsRc P = true`, `payloadNeedsRcForTag`
    returns `true` for `atomTagId tag`. -/
theorem payloadNeedsRc_atomVal_rc (tag : AtomId) (p : S1Type) (hrc : wordIsRc p = true) :
    payloadNeedsRcForTag (.atomValTy tag p) (atomTagId tag) = true := by
  simp [payloadNeedsRcForTag, hrc]

/-- Theorem 20 (S29 Zero-UAF & Zero-Leak Unboxing for `#atomVal(tag, P)`):
    When a closure returns a boxed `#atomVal(tag, P)` with an RC payload (`wordIsRc P = true`),
    unboxing under the exact type `.atomValTy tag P`:
    1. Cleanly frees the temporary `S1_KIND_PAIR` transport box (`rc = 0, alive = false`), AND
    2. Preserves exact caller ownership of the payload (`rc = 1, alive = true`) — ZERO UAF! -/
theorem unbox_atomVal_zero_uaf_zero_leak (tag : AtomId) (p : S1Type) (hrc : wordIsRc p = true) :
    let hOut := execIndirectCallUnbox (.atomValTy tag p) (atomTagId tag) boxedPairInitHeap
    hOut.pairCell.alive = false ∧ hOut.pairCell.rc = 0 ∧
    hOut.payCell.alive = true ∧ hOut.payCell.rc = 1 := by
  simp [execIndirectCallUnbox, isTagged, payloadNeedsRcForTag, hrc,
        boxedPairInitHeap, cellInc, cellDrop]

/-- Theorem 21 (S29 Zero-UAF for Union Return Type `#atomVal(tag, P) | #notFound`):
    When a lambda returns `#ok(s)` on one branch and `#notFound` on another,
    `s1UnionMerge (.atomValTy ATOM_OK .strTy) (.atomTy ATOM_NOT_FOUND)` preserves
    `payloadNeedsRcForTag = true` on the `#ok` arm and guarantees zero UAF on unboxing. -/
theorem unbox_atomVal_union_zero_uaf :
    let ty := s1UnionMerge (.atomValTy ATOM_OK .strTy) (.atomTy ATOM_NOT_FOUND)
    let hOut := execIndirectCallUnbox ty (atomTagId ATOM_OK) boxedPairInitHeap
    hOut.pairCell.alive = false ∧ hOut.payCell.alive = true ∧ hOut.payCell.rc = 1 := by
  decide

/-- Theorem 22 (S29/S30 Zero-UAF for Hit Arm of `#str | #outOfBounds`):
    When a lambda returns `xs[i]` where `xs : #array(#str)`, the inferred union type
    `#str | #outOfBounds` marks the `TAG_NON_ATOM` hit arm as RC-managed, guaranteeing
    zero UAF and clean transport-pair deallocation on unboxing. -/
theorem unbox_str_or_oob_hit_zero_uaf :
    let ty := s1UnionMerge .strTy (.atomTy ATOM_OUT_OF_BOUNDS)
    let hOut := execIndirectCallUnbox ty TAG_NON_ATOM boxedPairInitHeap
    hOut.pairCell.alive = false ∧ hOut.payCell.alive = true ∧ hOut.payCell.rc = 1 := by
  decide

/-- Theorem 23 (S29/S30 End-to-End Body-First Lambda Unboxing Soundness):
    For ANY outer environment `outerEnv`, ANY shadowing parameter list `params`, and ANY
    well-typed payload expression `e` whose body-first inferred type is an RC heap type,
    `inferLambdaRetTy outerEnv params (.atomCtor tag e)` passes `checkTaggedPairLoadSafe`
    and guarantees zero payload UAF and zero transport-pair leak at indirect call sites! -/
theorem end_to_end_body_first_atomVal_sound
    (outerEnv : TyEnv) (params : List (VarId × S1Type)) (tag : AtomId) (e : LamExpr)
    (hw : WellTypedBody (envExtendMany outerEnv params) e)
    (hrc : wordIsRc (inferBodyTy (envExtendMany outerEnv params) e) = true) :
    let rty := inferLambdaRetTy outerEnv params (.atomCtor tag e)
    let hOut := execIndirectCallUnbox rty (atomTagId tag) boxedPairInitHeap
    checkTaggedPairLoadSafe rty = true ∧
    hOut.pairCell.alive = false ∧ hOut.pairCell.rc = 0 ∧
    hOut.payCell.alive = true ∧ hOut.payCell.rc = 1 := by
  intro rty hOut
  have hsafe : checkTaggedPairLoadSafe rty = true := by
    simp [checkTaggedPairLoadSafe, rty, inferLambdaRetTy, inferBodyTy, isTagged]
    exact inferBodyTy_noAnyPayload hw
  have hunbox := unbox_atomVal_zero_uaf_zero_leak tag
    (inferBodyTy (envExtendMany outerEnv params) e) hrc
  exact ⟨hsafe, hunbox⟩

/-- Theorem 24 (S30 Strict Load Guard Rejects `#any` Payloads):
    `checkTaggedPairLoadSafe` strictly rejects `#any` and every `#atomVal(tag, #any)`. -/
theorem checkTaggedPairLoadSafe_rejects_any_payload (tag : AtomId) :
    checkTaggedPairLoadSafe .anyTy = false ∧
    checkTaggedPairLoadSafe (.atomValTy tag .anyTy) = false := by
  simp [checkTaggedPairLoadSafe, isTagged, noAnyPayload]

/-! ============================================================================
    PART 5: CONSTRUCTIVE NEGATIVE-CONTROL COUNTEREXAMPLES & IMPOSSIBILITY PROOFS
    ============================================================================ -/

/-- Models the legacy pre-lowering syntactic lambda return guesser
    (`lower_is_ranges.zed:419` before S29/S30 hardening):
    - Emits `.atomValTy tag .anyTy` for `#tag(e)` (root cause of S29 payload UAF).
    - Drops `#outOfBounds` / `#notFound` by returning raw element type or `.anyTy`.
    - Leaks outer environment bindings before checking shadowed lambda parameters. -/
def legacySyntacticInfer (outerEnv : TyEnv) (params : List (VarId × S1Type)) : LamExpr → S1Type
  | .atomCtor tag _ => .atomValTy tag .anyTy
  | .arrIndex (.var x) _ =>
      -- Bug: checks outerEnv first (ignoring shadowing) and omits `#outOfBounds`
      match envLookup outerEnv x with
      | .anyTy =>
          match envLookup params x with
          | .arrayTy et => et
          | other => other
      | outerTy => outerTy
  | .mapGet (.var x) _ =>
      match envLookup outerEnv x with
      | .anyTy =>
          match envLookup params x with
          | .mapTy _ vt => vt
          | other => other
      | outerTy => outerTy
  | .elseHandle body _ fb =>
      -- Bug: strips ALL failure atoms instead of only the handled atom
      let bt := legacySyntacticInfer outerEnv params body
      let ft := legacySyntacticInfer outerEnv params fb
      s1UnionMerge (removeAtomFromTy (removeAtomFromTy bt ATOM_OUT_OF_BOUNDS) ATOM_NOT_FOUND) ft
  | _ => .anyTy

/-- Theorem 25 (Negative Control 1 — Constructive S29 `#any` Payload UAF):
    Under `legacySyntacticInfer`, `λ(s : #str) => #ok(s)` infers `#atomVal(ATOM_OK, #any)`.
    Because `wordIsRc .anyTy = false`, `execIndirectCallUnbox` omits `rcInc` on the string
    payload; dropping the `S1_KIND_PAIR` transport box drops `payCell` to `rc = 0, alive = false`
    while the caller still holds the dangling payload pointer — a constructive UAF! -/
theorem neg_control_s29_legacy_any_payload_uaf :
    let legacyTy := legacySyntacticInfer [] [(0, .strTy)] (.atomCtor ATOM_OK (.var 0))
    let hOut := execIndirectCallUnbox legacyTy (atomTagId ATOM_OK) boxedPairInitHeap
    legacyTy = .atomValTy ATOM_OK .anyTy ∧
    checkTaggedPairLoadSafe legacyTy = false ∧
    hOut.payCell.alive = false ∧ hOut.payCell.rc = 0 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Theorem 26 (S29 Impossibility of Payload UAF under Body-First Inference):
    For the exact same lambda `λ(s : #str) => #ok(s)`, body-first `inferLambdaRetTy`
    makes payload UAF (`payCell.alive = false`) provably IMPOSSIBLE. -/
theorem s29_body_first_uaf_impossible (outerEnv : TyEnv) :
    let rty := inferLambdaRetTy outerEnv [(0, .strTy)] (.atomCtor ATOM_OK (.var 0))
    let hOut := execIndirectCallUnbox rty (atomTagId ATOM_OK) boxedPairInitHeap
    hOut.payCell.alive ≠ false := by
  intro rty hOut
  have h := end_to_end_body_first_atomVal_sound outerEnv [(0, .strTy)] ATOM_OK (.var 0)
    (by apply WellTypedBody.var; rw [envLookup_extendMany_single]; rfl)
    (by simp [inferBodyTy, envLookup_extendMany_single, wordIsRc])
  have halive : hOut.payCell.alive = true := h.2.2.2.1
  rw [halive]
  decide

/-- Theorem 27 (Negative Control 2 — Constructive S30 Shadowed-Parameter Pair Leak):
    With outer `x : #int`, legacy inference on `λ(x : #array(#str)) => x[0]` leaks
    outer `#int` (`isTagged = false`, `#outOfBounds` dropped!), so `execIndirectCallUnbox`
    fails to unbox the `S1_KIND_PAIR` transport box (`pairCell.alive = true`, raw pair leak). -/
theorem neg_control_s30_legacy_shadow_pair_leak :
    let outerEnv : TyEnv := [(0, .intTy)]
    let legacyTy := legacySyntacticInfer outerEnv [(0, .arrayTy .strTy)] (.arrIndex (.var 0) (.litInt 0))
    let hOut := execIndirectCallUnbox legacyTy TAG_NON_ATOM boxedPairInitHeap
    legacyTy = .intTy ∧
    containsAtom legacyTy ATOM_OUT_OF_BOUNDS = false ∧
    isTagged legacyTy = false ∧
    hOut.pairCell.alive = true := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Theorem 28 (S30 Impossibility of Shadowed-Parameter `#outOfBounds` Drop):
    Under body-first `inferLambdaRetTy`, the exact same shadowed lambda
    `λ(x : #array(#str)) => x[0]` with outer `x : #int` CANNOT drop `#outOfBounds`
    and CANNOT leak the raw `S1_KIND_PAIR` pointer (`pairCell.alive ≠ true`). -/
theorem s30_body_first_shadow_leak_impossible :
    let outerEnv : TyEnv := [(0, .intTy)]
    let rty := inferLambdaRetTy outerEnv [(0, .arrayTy .strTy)] (.arrIndex (.var 0) (.litInt 0))
    let hOut := execIndirectCallUnbox rty TAG_NON_ATOM boxedPairInitHeap
    containsAtom rty ATOM_OUT_OF_BOUNDS ≠ false ∧
    hOut.pairCell.alive ≠ true ∧
    hOut.payCell.alive = true := by
  decide

/-- Theorem 29 (Negative Control 3 — Over-Broad `else` Stripping Drops `#notFound`):
    Under a naive `else` rule that strips both failure atoms, handling `#outOfBounds`
    wrongly drops `#notFound`, whereas `inferLambdaRetTy` preserves `#notFound` and
    cleanly removes `#outOfBounds`. -/
theorem neg_control_s30_selective_else_vs_naive :
    let outerEnv : TyEnv := [(0, .intTy), (1, .boolTy)]
    let params := [(0, S1Type.arrayTy .intTy), (1, S1Type.mapTy .intTy .strTy)]
    let body := LamExpr.elseHandle
      (.ifExpr (.litBool true) (.arrIndex (.var 0) (.litInt 0)) (.mapGet (.var 1) (.litInt 0)))
      ATOM_OUT_OF_BOUNDS
      (.litInt 0)
    let rty := inferLambdaRetTy outerEnv params body
    containsAtom rty ATOM_NOT_FOUND = true ∧
    containsAtom rty ATOM_OUT_OF_BOUNDS = false ∧
    isTagged rty = true := by
  decide

end ZedVerify.Stage1S29S30LambdaBodyInferSound

/-! ============================================================================
    ZERO-TRUST FOUNDATION AUDIT (`#print axioms`)
    ============================================================================ -/
#print axioms ZedVerify.Stage1S29S30LambdaBodyInferSound.inferBodyTy_noAnyPayload
#print axioms ZedVerify.Stage1S29S30LambdaBodyInferSound.inferLambdaRetTy_atomCtor_exact
#print axioms ZedVerify.Stage1S29S30LambdaBodyInferSound.inferBodyTy_preserves_unhandled_failure
#print axioms ZedVerify.Stage1S29S30LambdaBodyInferSound.inferLambdaRetTy_preserves_failure_across_shadowing
#print axioms ZedVerify.Stage1S29S30LambdaBodyInferSound.unbox_atomVal_zero_uaf_zero_leak
#print axioms ZedVerify.Stage1S29S30LambdaBodyInferSound.end_to_end_body_first_atomVal_sound
#print axioms ZedVerify.Stage1S29S30LambdaBodyInferSound.neg_control_s29_legacy_any_payload_uaf
#print axioms ZedVerify.Stage1S29S30LambdaBodyInferSound.s29_body_first_uaf_impossible
#print axioms ZedVerify.Stage1S29S30LambdaBodyInferSound.neg_control_s30_legacy_shadow_pair_leak
#print axioms ZedVerify.Stage1S29S30LambdaBodyInferSound.s30_body_first_shadow_leak_impossible
#print axioms ZedVerify.Stage1S29S30LambdaBodyInferSound.neg_control_s30_selective_else_vs_naive
