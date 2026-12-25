/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  v19b Tagged-Union Pattern Match Dispatch, Single-Tag Load Sharing,
  and Checked Union Dereference Proving Zero Null-Pointer Derefs

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/LowerPatMatchUnionTagSound.lean
  Grounded in:
    - zed/selfhost/stage1_driver/lower_match.zed
    - zed/selfhost/stage1_driver/lower_match_helpers.zed
    - zed/selfhost/stage1_driver/lower_match_util.zed
    - zed/selfhost/stage1_driver/lower_pat_deep.zed
    - zed/selfhost/stage1_driver/lower_pat_bind.zed
    - zed/selfhost/stage1_driver/lower_union.zed
    - zed/backend/x64_full/x64_switch_opt.zed

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering:

    Part 1 — Tagged-Union Representation, Discriminator Algebra, Multi-Non-Atom
             Tag Disjointness & Well-Formed Heap Layout (`TaggedUnionWF`)
    Part 2 — Surface Pattern AST, Pure Denotational Match Semantics, Triviality,
             and Covered-Variant Union Narrowing Soundness
    Part 3 — Low-ZIR SSA IR, Fault-Tracking Operational Semantics (Explicit
             `nullDeref` / `oobDeref` Traps), and Short-Circuit Guard Joins
    Part 4 — v19b Single-Tag Load Sharing, Canonical `#or` Compare Chains,
             Constant-Key Folding (`@cryptosafe` Fail-Closed), and Binary-Search
             Switch Dispatch Equivalence
    Part 5 — Checked Union Dereference Discipline (`guard_tagged_sub`, `open_guard`,
             `close_guard_join`), Zero Null-Pointer Dereference Soundness, and
             End-to-End Multi-Arm Match Simulation
    Part 6 — Constructive Negative-Control Counterexample Theorems (Proving
             Strict Necessity of Every Guard & Invariant)
    Part 7 — Executable Finite-Heap Kernel Witnesses (`decide`) & Master
             End-to-End Soundness Theorem
    Part 8 — Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/LowerPatMatchUnionTagSound.lean
-/

namespace ZedVerify.LowerPatMatchUnionTagSound

/-! ============================================================================
    Part 1: Tagged-Union Representation, Discriminator Algebra, Multi-Non-Atom
            Tag Disjointness & Well-Formed Heap Layout
    ============================================================================ -/

/-- Runtime 64-bit discriminator tag identifier (`0` reserved for single-non-atom). -/
abbrev TagId := Nat

/-- Heap address (`0` is strictly reserved for NULL). -/
abbrev Addr := Nat

/-- SSA virtual register identifier. -/
abbrev Reg := Nat

/-- Basic block identifier in a Low-ZIR CFG. -/
abbrev BlockId := Nat

/-- Match arm identifier returned on match dispatch. -/
abbrev ArmId := Nat

/-- Interned atom identifier (strictly positive tag via `atomTagId`). -/
abbrev AtomId := Nat

/-- Interned struct identifier. -/
abbrev StructId := Nat

/-- Interned string literal identifier. -/
abbrev StrId := Nat

/-- Distinguished NULL pointer address. -/
def nullAddr : Addr := 0

/-- Deterministic positive discriminator tag for an atom (`atom_tag_id` in `s1_types.zed`).
    We model the collision-free domain with odd positive tags `2 * a + 1` for atoms and
    even positive tags `2 * k + 2` for non-atom multi-union members so tags are
    provably positive and disjoint between atoms and non-atoms. -/
def atomTagId (a : AtomId) : TagId := 2 * a + 1

/-- Non-atom member kind inside a union (`s1_non_atom_tag_key` in `lower_union.zed`). -/
inductive NonAtomKind where
  | kInt
  | kBool
  | kStr
  | kArray
  | kRecord
  | kTuple (arity : Nat)
  | kStruct (sid : StructId)
  deriving DecidableEq, Repr

/-- Encodes a `NonAtomKind` into a unique natural index (injective). -/
def NonAtomKind.code : NonAtomKind → Nat
  | .kInt       => 0
  | .kBool      => 1
  | .kStr       => 2
  | .kArray     => 3
  | .kRecord    => 4
  | .kTuple n   => 5 + 2 * n
  | .kStruct s  => 6 + 2 * s

theorem NonAtomKind.code_injective (k1 k2 : NonAtomKind)
    (h : k1.code = k2.code) : k1 = k2 := by
  cases k1 <;> cases k2 <;> simp [NonAtomKind.code] at h <;> try rfl
  all_goals first | omega | (congr 1; exact Nat.eq_of_mul_eq_mul_left (by decide) h)

/-- Deterministic positive discriminator tag for a non-atom member inside a
    multi-non-atom union (`s1_non_atom_tag_id` in `lower_union.zed`). -/
def nonAtomTagId (k : NonAtomKind) : TagId := 2 * k.code + 2

theorem atomTagId_pos (a : AtomId) : 0 < atomTagId a := by
  dsimp [atomTagId]; exact Nat.zero_lt_succ (2 * a)

theorem atomTagId_ne_zero (a : AtomId) : atomTagId a ≠ 0 := by
  dsimp [atomTagId]; exact Nat.succ_ne_zero (2 * a)

theorem nonAtomTagId_pos (k : NonAtomKind) : 0 < nonAtomTagId k := by
  dsimp [nonAtomTagId]; exact Nat.zero_lt_succ (2 * k.code + 1)

theorem nonAtomTagId_ne_zero (k : NonAtomKind) : nonAtomTagId k ≠ 0 := by
  dsimp [nonAtomTagId]; exact Nat.succ_ne_zero (2 * k.code + 1)

theorem atomTagId_injective (a1 a2 : AtomId) (h : atomTagId a1 = atomTagId a2) :
    a1 = a2 := by
  have h1 : 2 * a1 = 2 * a2 := Nat.add_right_cancel h
  exact Nat.eq_of_mul_eq_mul_left (by decide) h1

theorem nonAtomTagId_injective (k1 k2 : NonAtomKind)
    (h : nonAtomTagId k1 = nonAtomTagId k2) : k1 = k2 := by
  have h1 : 2 * k1.code = 2 * k2.code := Nat.add_right_cancel h
  exact NonAtomKind.code_injective k1 k2 (Nat.eq_of_mul_eq_mul_left (by decide) h1)

theorem atomTagId_ne_nonAtomTagId (a : AtomId) (k : NonAtomKind) :
    atomTagId a ≠ nonAtomTagId k := by
  intro h
  have hmod : (atomTagId a) % 2 = (nonAtomTagId k) % 2 := congrArg (· % 2) h
  have h1 : (2 * a + 1) % 2 = 1 := Nat.mul_add_mod_self_left 2 a 1
  have h2 : (2 * k.code + 2) % 2 = 0 := by
    rw [Nat.mul_add_mod_self_left]
  dsimp [atomTagId, nonAtomTagId] at hmod
  rw [h1, h2] at hmod
  exact Nat.one_ne_zero hmod

/-- Payload representation shape for an atom or non-atom union variant. -/
inductive PayloadShape where
  | bare                    -- bare atom: payload word is NULL (0), never dereferenced
  | scalarInt               -- unboxed i64 scalar
  | scalarBool              -- unboxed bool (0 or 1)
  | strPtr                  -- non-null pointer to a string heap object
  | tuplePtr (arity : Nat)  -- non-null pointer to a tuple box with `arity` slots
  | structPtr (sid : StructId) (arity : Nat) -- non-null pointer to struct box
  | arrayPtr                -- non-null pointer to a dynamic array header+elements
  | atomBoxPtr (arity : Nat) -- non-null pointer to multi-field atom payload box
  deriving DecidableEq, Repr

/-- One member of a static tagged union schema (`S1Type` union member). -/
inductive UnionMember where
  | atomBare (a : AtomId)
  | atomPayload (a : AtomId) (shape : PayloadShape)
  | nonAtom (k : NonAtomKind) (shape : PayloadShape)
  deriving DecidableEq, Repr

/-- Whether a union member is a non-atom member. -/
def UnionMember.isNonAtom : UnionMember → Bool
  | .nonAtom _ _ => true
  | _            => false

/-- Extract the `NonAtomKind` when a member is non-atom. -/
def UnionMember.nonAtomKind? : UnionMember → Option NonAtomKind
  | .nonAtom k _ => some k
  | _            => none

/-- Extract the `AtomId` when a member is an atom variant. -/
def UnionMember.atomId? : UnionMember → Option AtomId
  | .atomBare a      => some a
  | .atomPayload a _ => some a
  | .nonAtom _ _     => none

/-- Extract the payload shape of a union member. -/
def UnionMember.shape : UnionMember → PayloadShape
  | .atomBare _        => .bare
  | .atomPayload _ sh  => sh
  | .nonAtom _ sh      => sh

/-- Static tagged union schema: list of union members. -/
abbrev UnionSchema := List UnionMember

/-- Count distinct non-atom kinds in a schema (`s1_union_multi_non_atom` in `lower_union.zed`). -/
def collectNonAtomKinds : UnionSchema → List NonAtomKind
  | [] => []
  | m :: ms =>
    let rest := collectNonAtomKinds ms
    match m.nonAtomKind? with
    | none   => rest
    | some k => if rest.contains k then rest else k :: rest

/-- Returns `true` iff the union schema has ≥ 2 distinct non-atom members, requiring
    per-type positive discriminator tags (`nonAtomTagId k`) instead of tag `0`. -/
def isMultiNonAtom (s : UnionSchema) : Bool :=
  (collectNonAtomKinds s).length ≥ 2

/-- Expected runtime tag for a non-atom kind `k` under union schema `s`
    (mirrors `if s1_union_multi_non_atom(...) then s1_non_atom_tag_id(tty) else 0`). -/
def expectedNonAtomTag (s : UnionSchema) (k : NonAtomKind) : TagId :=
  if isMultiNonAtom s then nonAtomTagId k else 0

/-- Runtime discriminator tag assigned to a union member under schema `s`. -/
def memberTag (s : UnionSchema) : UnionMember → TagId
  | .atomBare a      => atomTagId a
  | .atomPayload a _ => atomTagId a
  | .nonAtom k _     => expectedNonAtomTag s k

theorem expectedNonAtomTag_ne_atomTag (s : UnionSchema) (k : NonAtomKind) (a : AtomId) :
    expectedNonAtomTag s k ≠ atomTagId a := by
  unfold expectedNonAtomTag
  cases isMultiNonAtom s
  · simp [atomTagId_ne_zero a |>.symm]
  · simp [atomTagId_ne_nonAtomTagId a k |>.symm]

theorem memberTag_atom_ne_nonAtom (s : UnionSchema) (a : AtomId) (k : NonAtomKind)
    (sh : PayloadShape) :
    memberTag s (.atomBare a) ≠ memberTag s (.nonAtom k sh) ∧
    memberTag s (.atomPayload a sh) ≠ memberTag s (.nonAtom k sh) := by
  constructor <;> simp [memberTag, (expectedNonAtomTag_ne_atomTag s k a).symm]

/-- Schema well-formedness: all atom IDs are distinct, and if `isMultiNonAtom s = false`,
    at most one non-atom kind appears (so tag `0` is unambiguous). -/
def SchemaWF (s : UnionSchema) : Prop :=
  (∀ m1 m2, m1 ∈ s → m2 ∈ s → memberTag s m1 = memberTag s m2 → m1 = m2)

theorem schemaWF_member_unique {s : UnionSchema} (hwf : SchemaWF s)
    {m1 m2 : UnionMember} (h1 : m1 ∈ s) (h2 : m2 ∈ s)
    (htag : memberTag s m1 = memberTag s m2) : m1 = m2 :=
  hwf m1 m2 h1 h2 htag

theorem schemaWF_tail {m : UnionMember} {ms : UnionSchema}
    (h1 : ∀ x y, x ∈ (m :: ms) → y ∈ (m :: ms) → memberTag (m :: ms) x = memberTag (m :: ms) y → x = y)
    (hmulti : isMultiNonAtom ms = isMultiNonAtom (m :: ms)) :
    SchemaWF ms := by
  intro x y hx hy htag
  apply h1 x y (List.mem_cons_of_mem m hx) (List.mem_cons_of_mem m hy)
  cases x <;> cases y <;> simp [memberTag, expectedNonAtomTag, hmulti] at htag ⊢ <;> exact htag

/-- Machine 64-bit word value stored in SSA registers, union payloads, and heap slots. -/
inductive Word where
  | null                   -- 0 (NULL pointer or bare-atom sentinel)
  | intVal  (n : Int)      -- unboxed integer scalar
  | boolVal (b : Bool)     -- unboxed boolean (0 / 1)
  | tagVal  (t : TagId)    -- discriminator tag value
  | ptr     (a : Addr)     -- heap pointer (valid iff `a ≠ 0 ∧ a ∈ heap`)
  deriving DecidableEq, Repr

/-- Convert a `Word` to its raw integer representation for `IR_CMP` / `IR_AND` / `IR_OR`. -/
def Word.toInt : Word → Int
  | .null      => 0
  | .intVal n  => n
  | .boolVal b => if b then 1 else 0
  | .tagVal t  => Int.ofNat t
  | .ptr a     => Int.ofNat a

/-- Extract the heap address of a `Word` when dereferenced as a pointer.
    Only `.ptr a` with `a ≠ 0` is a valid non-null address; `.null` and non-pointer
    scalars yield `nullAddr = 0` (triggering a null-deref fault if dereferenced!). -/
def Word.asPtr : Word → Addr
  | .ptr a => a
  | _      => nullAddr

theorem Word.asPtr_null : Word.null.asPtr = nullAddr := rfl
theorem Word.asPtr_intVal (n : Int) : (Word.intVal n).asPtr = nullAddr := rfl
theorem Word.asPtr_boolVal (b : Bool) : (Word.boolVal b).asPtr = nullAddr := rfl
theorem Word.asPtr_tagVal (t : TagId) : (Word.tagVal t).asPtr = nullAddr := rfl
theorem Word.asPtr_ptr (a : Addr) : (Word.ptr a).asPtr = a := rfl

/-- Runtime tagged union pair `#tagged(tv, pv, bty)` in Zed's Low-ZIR representation. -/
structure TaggedVal where
  tag     : TagId
  payload : Word
  deriving DecidableEq, Repr

/-- Heap object kind stored at a non-null heap address. -/
inductive HeapObj where
  | strObj    (sid : StrId)
  | tupleObj  (slots : List Word)
  | structObj (sid : StructId) (slots : List Word)
  | arrayObj  (elems : List Word)
  | atomBox   (slots : List Word)
  | unionBox  (tv : TaggedVal)
  deriving DecidableEq, Repr

/-- Slot list of a slot-bearing heap object (`none` for strings/union boxes). -/
def HeapObj.slots? : HeapObj → Option (List Word)
  | .tupleObj xs    => some xs
  | .structObj _ xs => some xs
  | .arrayObj xs    => some xs
  | .atomBox xs     => some xs
  | _               => none

/-- Abstract functional heap mapping non-null addresses to heap objects. -/
structure Heap where
  objs : Addr → Option HeapObj
  nullEmpty : objs nullAddr = none

/-- Lookup an object in the heap. -/
def Heap.lookup (h : Heap) (a : Addr) : Option HeapObj :=
  if a == nullAddr then none else h.objs a

theorem Heap.lookup_null (h : Heap) : h.lookup nullAddr = none := by
  simp [Heap.lookup]

theorem Heap.lookup_some_ne_null {h : Heap} {a : Addr} {obj : HeapObj}
    (hl : h.lookup a = some obj) : a ≠ nullAddr := by
  intro heq
  rw [heq, Heap.lookup_null] at hl
  cases hl

/-- Memory fault classification in our operational semantics. -/
inductive MemFault where
  | nullDeref     -- attempted dereference of `nullAddr` (0) or dangling/non-pointer word
  | oobDeref      -- attempted slot/element load out of bounds
  | kindMismatch  -- attempted string/array/slot load on wrong heap object kind
  | badBlock      -- CFG jumped to an invalid block ID
  deriving DecidableEq, Repr

/-- Checked payload word satisfaction against a `PayloadShape` in heap `h`. -/
def PayloadMatchesShape (h : Heap) (w : Word) : PayloadShape → Prop
  | .bare => w = .null
  | .scalarInt => ∃ n, w = .intVal n
  | .scalarBool => ∃ b, w = .boolVal b
  | .strPtr => ∃ a sid, w = .ptr a ∧ a ≠ nullAddr ∧ h.lookup a = some (.strObj sid)
  | .tuplePtr ar => ∃ a xs, w = .ptr a ∧ a ≠ nullAddr ∧ h.lookup a = some (.tupleObj xs) ∧ xs.length = ar
  | .structPtr sid ar => ∃ a xs, w = .ptr a ∧ a ≠ nullAddr ∧ h.lookup a = some (.structObj sid xs) ∧ xs.length = ar
  | .arrayPtr => ∃ a xs, w = .ptr a ∧ a ≠ nullAddr ∧ h.lookup a = some (.arrayObj xs)
  | .atomBoxPtr ar => ∃ a xs, w = .ptr a ∧ a ≠ nullAddr ∧ h.lookup a = some (.atomBox xs) ∧ xs.length = ar

/-- Tagged-Union Well-Formedness Invariant:
    A runtime `TaggedVal` conforms to `schema` in `heap` iff there exists a schema
    member `m ∈ schema` whose discriminator tag matches `tv.tag` and whose payload
    matches `m.shape` in `heap`. -/
def TaggedUnionWF (s : UnionSchema) (h : Heap) (tv : TaggedVal) : Prop :=
  SchemaWF s ∧ ∃ m ∈ s, memberTag s m = tv.tag ∧ PayloadMatchesShape h tv.payload m.shape

/-- Boxed union pointer well-formedness: `ptr` is non-null and points to a `unionBox tv`
    satisfying `TaggedUnionWF s h tv`. -/
def BoxedUnionWF (s : UnionSchema) (h : Heap) (p : Addr) (tv : TaggedVal) : Prop :=
  p ≠ nullAddr ∧ h.lookup p = some (.unionBox tv) ∧ TaggedUnionWF s h tv

/-- Fundamental tag-to-shape refinement lemma:
    If `TaggedUnionWF s h tv` holds and `m ∈ s` has `memberTag s m = tv.tag`, then
    `tv.payload` MUST satisfy `m.shape`! This is the exact semantic foundation of
    checked union dereference in `lower_pat_deep.zed`. -/
theorem taggedUnionWF_tag_implies_shape {s : UnionSchema} {h : Heap} {tv : TaggedVal}
    (hwf : TaggedUnionWF s h tv) {m : UnionMember} (hm : m ∈ s)
    (htag : tv.tag = memberTag s m) :
    PayloadMatchesShape h tv.payload m.shape := by
  rcases hwf with ⟨hswf, m', hm', htag', hpay'⟩
  have heq : m' = m := hswf m' m hm' hm (htag'.trans htag)
  subst heq
  exact hpay'

/-- Corollary: when the tag matches a string member, the payload is guaranteed non-null
    and points to a valid `strObj`. -/
theorem taggedUnionWF_str_nonNull {s : UnionSchema} {h : Heap} {tv : TaggedVal}
    (hwf : TaggedUnionWF s h tv) (hm : .nonAtom .kStr .strPtr ∈ s)
    (htag : tv.tag = expectedNonAtomTag s .kStr) :
    ∃ a sid, tv.payload = .ptr a ∧ a ≠ nullAddr ∧ h.lookup a = some (.strObj sid) := by
  exact taggedUnionWF_tag_implies_shape hwf hm htag

/-- Corollary: when the tag matches a tuple member of arity `ar`, the payload is non-null
    and points to a `tupleObj` of length `ar`. -/
theorem taggedUnionWF_tuple_nonNull {s : UnionSchema} {h : Heap} {tv : TaggedVal} {ar : Nat}
    (hwf : TaggedUnionWF s h tv) (hm : .nonAtom (.kTuple ar) (.tuplePtr ar) ∈ s)
    (htag : tv.tag = expectedNonAtomTag s (.kTuple ar)) :
    ∃ a xs, tv.payload = .ptr a ∧ a ≠ nullAddr ∧ h.lookup a = some (.tupleObj xs) ∧ xs.length = ar := by
  exact taggedUnionWF_tag_implies_shape hwf hm htag

/-- Corollary: when the tag matches a struct member `sid` of arity `ar`, the payload is
    non-null and points to a `structObj sid` of length `ar`. -/
theorem taggedUnionWF_struct_nonNull {s : UnionSchema} {h : Heap} {tv : TaggedVal}
    {sid : StructId} {ar : Nat}
    (hwf : TaggedUnionWF s h tv) (hm : .nonAtom (.kStruct sid) (.structPtr sid ar) ∈ s)
    (htag : tv.tag = expectedNonAtomTag s (.kStruct sid)) :
    ∃ a xs, tv.payload = .ptr a ∧ a ≠ nullAddr ∧ h.lookup a = some (.structObj sid xs) ∧ xs.length = ar := by
  exact taggedUnionWF_tag_implies_shape hwf hm htag

/-- Corollary: when the tag matches an array member, the payload is non-null and points
    to an `arrayObj`. -/
theorem taggedUnionWF_array_nonNull {s : UnionSchema} {h : Heap} {tv : TaggedVal}
    (hwf : TaggedUnionWF s h tv) (hm : .nonAtom .kArray .arrayPtr ∈ s)
    (htag : tv.tag = expectedNonAtomTag s .kArray) :
    ∃ a xs, tv.payload = .ptr a ∧ a ≠ nullAddr ∧ h.lookup a = some (.arrayObj xs) := by
  exact taggedUnionWF_tag_implies_shape hwf hm htag

/-- Corollary: when the tag matches a boxed-payload atom `a`, the payload is non-null
    and points to an `atomBox` of length `ar`. -/
theorem taggedUnionWF_atomBox_nonNull {s : UnionSchema} {h : Heap} {tv : TaggedVal}
    {a : AtomId} {ar : Nat}
    (hwf : TaggedUnionWF s h tv) (hm : .atomPayload a (.atomBoxPtr ar) ∈ s)
    (htag : tv.tag = atomTagId a) :
    ∃ p xs, tv.payload = .ptr p ∧ p ≠ nullAddr ∧ h.lookup p = some (.atomBox xs) ∧ xs.length = ar := by
  exact taggedUnionWF_tag_implies_shape hwf hm htag

/-- Corollary: a bare atom member carries `payload = .null`, proving why unguarded
    dereferencing of `tv.payload` is a null-pointer dereference! -/
theorem taggedUnionWF_bare_atom_is_null {s : UnionSchema} {h : Heap} {tv : TaggedVal}
    {a : AtomId} (hwf : TaggedUnionWF s h tv) (hm : .atomBare a ∈ s)
    (htag : tv.tag = atomTagId a) :
    tv.payload = .null := by
  exact taggedUnionWF_tag_implies_shape hwf hm htag


/-! ============================================================================
    Part 2: Surface Pattern AST, Pure Denotational Match Semantics, Triviality,
            and Covered-Variant Union Narrowing Soundness
    ============================================================================ -/

/-- Leaf slot sub-pattern tested after a union variant tag guard passes. -/
inductive SlotPat where
  | wild
  | bind
  | eqInt (n : Int)
  | eqBool (b : Bool)
  deriving DecidableEq, Repr

/-- Whether a `SlotPat` is trivial (`_ ` or binder, matching `pat_is_trivial`). -/
def SlotPat.isTrivial : SlotPat → Bool
  | .wild => true
  | .bind => true
  | _     => false

/-- Pure denotational semantics of a `SlotPat` against a slot word. -/
def evalSlotPat (w : Word) : SlotPat → Bool
  | .wild     => true
  | .bind     => true
  | .eqInt n  => match w with | .intVal k => k == n | _ => false
  | .eqBool b => match w with | .boolVal c => c == b | _ => false

theorem evalSlotPat_trivial (w : Word) (sp : SlotPat) (ht : sp.isTrivial = true) :
    evalSlotPat w sp = true := by
  cases sp <;> simp [SlotPat.isTrivial, evalSlotPat] at ht ⊢

/-- Evaluate a list of `(slotIndex, SlotPat)` checks against a heap object's slots. -/
def evalSlotPats (slots : List Word) : List (Nat × SlotPat) → Bool
  | [] => true
  | (idx, sp) :: rest =>
    match slots[idx]? with
    | none   => false
    | some w => evalSlotPat w sp && evalSlotPats slots rest

/-- Whether all slot patterns in a list are trivial (`all_pats_trivial` / `!fields_refutable`). -/
def allSlotPatsTrivial : List (Nat × SlotPat) → Bool
  | []              => true
  | (_, sp) :: rest => sp.isTrivial && allSlotPatsTrivial rest

theorem allSlotPatsTrivial_eval_true (slots : List Word) (ps : List (Nat × SlotPat))
    (ht : allSlotPatsTrivial ps = true)
    (hb : ∀ p ∈ ps, p.1 < slots.length) :
    evalSlotPats slots ps = true := by
  induction ps with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨idx, sp⟩
    simp [allSlotPatsTrivial] at ht
    rcases ht with ⟨hsp, htl⟩
    have hidx : idx < slots.length := hb (idx, sp) (by simp)
    have hget : ∃ w, slots[idx]? = some w := ⟨slots[idx], getElem?_pos slots idx hidx⟩
    rcases hget with ⟨w, hw⟩
    simp [evalSlotPats, hw, evalSlotPat_trivial w sp hsp]
    exact ih htl (fun p hp => hb p (List.mem_cons_of_mem _ hp))

/-- Surface pattern AST for tagged-union pattern matching (mirrors `lower_pat_deep.zed`). -/
inductive Pat where
  | wild
  | var
  | intLit  (n : Int)
  | boolLit (b : Bool)
  | strLit  (sid : StrId)
  | atom    (a : AtomId) (slotPats : List (Nat × SlotPat))
  | tuple   (arity : Nat) (slotPats : List (Nat × SlotPat))
  | ctor    (sid : StructId) (arity : Nat) (fieldPats : List (Nat × SlotPat))
  | listPat (elemPats : List SlotPat) (hasRest : Bool)
  | orAtom  (atoms : List AtomId)  -- canonical `#or` of irrefutable atom patterns
  deriving DecidableEq, Repr

/-- Whether a pattern is statically irrefutable (`pat_is_trivial` / `pat_is_irrefutable`). -/
def Pat.isIrrefutable : Pat → Bool
  | .wild => true
  | .var  => true
  | _     => false

/-- Helper to evaluate sequential list element patterns `0, 1, ..., k-1`. -/
def evalListElemPats (elems : List Word) (idx : Nat) : List SlotPat → Bool
  | [] => true
  | sp :: rest =>
    match elems[idx]? with
    | none   => false
    | some w => evalSlotPat w sp && evalListElemPats elems (idx + 1) rest

/-- Pure denotational semantics of pattern matching a tagged union `tv` under schema `s`
    in heap `h`. Never faults by construction. -/
def patMatches (s : UnionSchema) (h : Heap) (tv : TaggedVal) : Pat → Bool
  | .wild => true
  | .var  => true
  | .intLit n =>
    (tv.tag == expectedNonAtomTag s .kInt) &&
    (match tv.payload with | .intVal k => k == n | _ => false)
  | .boolLit b =>
    (tv.tag == expectedNonAtomTag s .kBool) &&
    (match tv.payload with | .boolVal c => c == b | _ => false)
  | .strLit sid =>
    (tv.tag == expectedNonAtomTag s .kStr) &&
    (match tv.payload with
     | .ptr a =>
       match h.lookup a with
       | some (.strObj sid') => sid' == sid
       | _ => false
     | _ => false)
  | .atom a sps =>
    (tv.tag == atomTagId a) &&
    (if allSlotPatsTrivial sps then true
     else match tv.payload with
          | .ptr p =>
            match h.lookup p with
            | some (.atomBox slots) => evalSlotPats slots sps
            | _ => false
          | _ => false)
  | .tuple ar sps =>
    (tv.tag == expectedNonAtomTag s (.kTuple ar)) &&
    (if allSlotPatsTrivial sps then true
     else match tv.payload with
          | .ptr p =>
            match h.lookup p with
            | some (.tupleObj slots) => evalSlotPats slots sps
            | _ => false
          | _ => false)
  | .ctor sid _ar fps =>
    (tv.tag == expectedNonAtomTag s (.kStruct sid)) &&
    (if allSlotPatsTrivial fps then true
     else match tv.payload with
          | .ptr p =>
            match h.lookup p with
            | some (.structObj sid' slots) => (sid' == sid) && evalSlotPats slots fps
            | _ => false
          | _ => false)
  | .listPat eps hasRest =>
    (tv.tag == expectedNonAtomTag s .kArray) &&
    (match tv.payload with
     | .ptr p =>
       match h.lookup p with
       | some (.arrayObj elems) =>
         let lenOk := if hasRest then elems.length ≥ eps.length else elems.length == eps.length
         lenOk && evalListElemPats elems 0 eps
       | _ => false
     | _ => false)
  | .orAtom atoms =>
    atoms.any (fun a => tv.tag == atomTagId a)

theorem patMatches_irrefutable (s : UnionSchema) (h : Heap) (tv : TaggedVal) (p : Pat)
    (hi : p.isIrrefutable = true) : patMatches s h tv p = true := by
  cases p <;> simp [Pat.isIrrefutable, patMatches] at hi ⊢

theorem patMatches_orAtom_iff (s : UnionSchema) (h : Heap) (tv : TaggedVal) (atoms : List AtomId) :
    patMatches s h tv (.orAtom atoms) = true ↔ ∃ a ∈ atoms, tv.tag = atomTagId a := by
  simp [patMatches, List.any_eq_true]

/-- A match arm pairing a pattern with its arm identifier. -/
structure MatchArm where
  pat   : Pat
  armId : ArmId
  deriving DecidableEq, Repr

/-- Pure denotational first-match-wins evaluation of a `match` expression. -/
def evalMatchDenot (s : UnionSchema) (h : Heap) (tv : TaggedVal) : List MatchArm → Option ArmId
  | [] => none
  | arm :: rest =>
    if patMatches s h tv arm.pat then some arm.armId
    else evalMatchDenot s h tv rest

theorem evalMatchDenot_cons_hit (s : UnionSchema) (h : Heap) (tv : TaggedVal)
    (arm : MatchArm) (rest : List MatchArm) (hh : patMatches s h tv arm.pat = true) :
    evalMatchDenot s h tv (arm :: rest) = some arm.armId := by
  simp [evalMatchDenot, hh]

theorem evalMatchDenot_cons_miss (s : UnionSchema) (h : Heap) (tv : TaggedVal)
    (arm : MatchArm) (rest : List MatchArm) (hm : patMatches s h tv arm.pat = false) :
    evalMatchDenot s h tv (arm :: rest) = evalMatchDenot s h tv rest := by
  simp [evalMatchDenot, hm]

theorem evalMatchDenot_append (s : UnionSchema) (h : Heap) (tv : TaggedVal)
    (arms1 arms2 : List MatchArm) :
    evalMatchDenot s h tv (arms1 ++ arms2) =
    match evalMatchDenot s h tv arms1 with
    | some id => some id
    | none    => evalMatchDenot s h tv arms2 := by
  induction arms1 with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.cons_append, evalMatchDenot]
    cases hpat : patMatches s h tv a.pat <;> simp [ih]

/-- Covered atom tags collected from irrefutable atom / `#or` arms
    (mirrors `add_covered_arm_atoms` in `lower_match_util.zed`). -/
def coveredAtomsOfPat : Pat → List AtomId
  | .atom a sps => if allSlotPatsTrivial sps then [a] else []
  | .orAtom as  => as
  | _           => []

/-- Subtract covered atoms from a union schema (`narrow_union_after_atoms` in `lower_pat.zed`). -/
def narrowSchemaAfterAtoms (s : UnionSchema) (covered : List AtomId) : UnionSchema :=
  s.filter (fun m =>
    match m.atomId? with
    | none   => true
    | some a => !(covered.contains a))

theorem narrowSchema_preserves_multiNonAtom (s : UnionSchema) (covered : List AtomId) :
    collectNonAtomKinds (narrowSchemaAfterAtoms s covered) = collectNonAtomKinds s := by
  induction s with
  | nil => rfl
  | cons m ms ih =>
    cases m with
    | atomBare a =>
      by_cases hm : a ∈ covered
      · have hstep : narrowSchemaAfterAtoms (.atomBare a :: ms) covered =
            narrowSchemaAfterAtoms ms covered := by
          unfold narrowSchemaAfterAtoms; rw [List.filter_cons]; simp [UnionMember.atomId?, hm]
        rw [hstep]; simp [collectNonAtomKinds, UnionMember.nonAtomKind?, ih]
      · have hstep : narrowSchemaAfterAtoms (.atomBare a :: ms) covered =
            .atomBare a :: narrowSchemaAfterAtoms ms covered := by
          unfold narrowSchemaAfterAtoms; rw [List.filter_cons]; simp [UnionMember.atomId?, hm]
        rw [hstep]; simp [collectNonAtomKinds, UnionMember.nonAtomKind?, ih]
    | atomPayload a sh =>
      by_cases hm : a ∈ covered
      · have hstep : narrowSchemaAfterAtoms (.atomPayload a sh :: ms) covered =
            narrowSchemaAfterAtoms ms covered := by
          unfold narrowSchemaAfterAtoms; rw [List.filter_cons]; simp [UnionMember.atomId?, hm]
        rw [hstep]; simp [collectNonAtomKinds, UnionMember.nonAtomKind?, ih]
      · have hstep : narrowSchemaAfterAtoms (.atomPayload a sh :: ms) covered =
            .atomPayload a sh :: narrowSchemaAfterAtoms ms covered := by
          unfold narrowSchemaAfterAtoms; rw [List.filter_cons]; simp [UnionMember.atomId?, hm]
        rw [hstep]; simp [collectNonAtomKinds, UnionMember.nonAtomKind?, ih]
    | nonAtom k sh =>
      have hstep : narrowSchemaAfterAtoms (.nonAtom k sh :: ms) covered =
          .nonAtom k sh :: narrowSchemaAfterAtoms ms covered := rfl
      rw [hstep]
      simp [collectNonAtomKinds, UnionMember.nonAtomKind?, ih]

theorem narrowSchema_isMultiNonAtom_eq (s : UnionSchema) (covered : List AtomId) :
    isMultiNonAtom (narrowSchemaAfterAtoms s covered) = isMultiNonAtom s := by
  simp [isMultiNonAtom, narrowSchema_preserves_multiNonAtom]

theorem narrowSchema_memberTag_eq (s : UnionSchema) (covered : List AtomId) (m : UnionMember) :
    memberTag (narrowSchemaAfterAtoms s covered) m = memberTag s m := by
  cases m <;> simp [memberTag, expectedNonAtomTag, narrowSchema_isMultiNonAtom_eq]

/-- If a scrutinee missed a pattern `p`, its tag cannot equal any atom in `coveredAtomsOfPat p`. -/
theorem miss_pat_not_in_covered (s : UnionSchema) (h : Heap) (tv : TaggedVal) (p : Pat)
    (hmiss : patMatches s h tv p = false) :
    ∀ a ∈ coveredAtomsOfPat p, tv.tag ≠ atomTagId a := by
  cases p with
  | atom a sps =>
    intro a' ha' heq
    unfold coveredAtomsOfPat at ha'
    cases htriv : allSlotPatsTrivial sps
    · simp [htriv] at ha'
    · simp [htriv] at ha'
      subst ha'
      simp [patMatches, htriv, heq] at hmiss
  | orAtom atoms =>
    intro a' ha' heq
    unfold coveredAtomsOfPat at ha'
    have hhit : patMatches s h tv (.orAtom atoms) = true :=
      (patMatches_orAtom_iff s h tv atoms).mpr ⟨a', ha', heq⟩
    rw [hhit] at hmiss
    cases hmiss
  | wild => simp [coveredAtomsOfPat]
  | var => simp [coveredAtomsOfPat]
  | intLit _ => simp [coveredAtomsOfPat]
  | boolLit _ => simp [coveredAtomsOfPat]
  | strLit _ => simp [coveredAtomsOfPat]
  | tuple _ _ => simp [coveredAtomsOfPat]
  | ctor _ _ _ => simp [coveredAtomsOfPat]
  | listPat _ _ => simp [coveredAtomsOfPat]

/-- Union Narrowing Soundness Theorem (`narrow_scrut_var_env` in `lower_match_util.zed`):
    If `TaggedUnionWF s h tv` holds and `tv.tag` is disjoint from every atom in `covered`,
    then `TaggedUnionWF (narrowSchemaAfterAtoms s covered) h tv` still holds! -/
theorem narrowSchema_preserves_wf {s : UnionSchema} {h : Heap} {tv : TaggedVal}
    (hwf : TaggedUnionWF s h tv) (covered : List AtomId)
    (hdisj : ∀ a ∈ covered, tv.tag ≠ atomTagId a) :
    TaggedUnionWF (narrowSchemaAfterAtoms s covered) h tv := by
  rcases hwf with ⟨hswf, m, hm, htag, hpay⟩
  constructor
  · intro m1 m2 h1 h2 hteq
    have h1' : m1 ∈ s := (List.mem_filter.mp h1).1
    have h2' : m2 ∈ s := (List.mem_filter.mp h2).1
    rw [narrowSchema_memberTag_eq, narrowSchema_memberTag_eq] at hteq
    exact hswf m1 m2 h1' h2' hteq
  · refine ⟨m, ?_, ?_, hpay⟩
    · apply List.mem_filter.mpr
      refine ⟨hm, ?_⟩
      cases m with
      | nonAtom k sh => simp [UnionMember.atomId?]
      | atomBare a =>
        simp only [UnionMember.atomId?, Bool.not_eq_true']
        cases hc : covered.contains a
        · rfl
        · have ha : a ∈ covered := List.contains_iff_mem.mp hc
          exfalso
          exact hdisj a ha (by simp [memberTag] at htag; exact htag.symm)
      | atomPayload a sh =>
        simp only [UnionMember.atomId?, Bool.not_eq_true']
        cases hc : covered.contains a
        · rfl
        · have ha : a ∈ covered := List.contains_iff_mem.mp hc
          exfalso
          exact hdisj a ha (by simp [memberTag] at htag; exact htag.symm)
    · rw [narrowSchema_memberTag_eq]
      exact htag


/-! ============================================================================
    Part 3: Low-ZIR SSA IR, Fault-Tracking Operational Semantics, and
            Short-Circuit Guard Joins (`open_guard` / `close_guard_join`)
    ============================================================================ -/

/-- Low-ZIR SSA instruction subset used by v19b pattern match lowering.
    Note that every instruction here is strictly read-only with respect to `Heap`. -/
inductive IrInstr where
  | constI64    (dst : Reg) (imm : Int)
  | constTag    (dst : Reg) (tag : TagId)
  | mov         (dst : Reg) (src : Reg)
  | loadTag     (dst : Reg) (boxPtr : Reg)       -- loads `tv.tag` from boxed union
  | loadPayload (dst : Reg) (boxPtr : Reg)       -- loads `tv.payload` from boxed union
  | loadSlot    (dst : Reg) (ptr : Reg) (idx : Nat) -- derefs `ptr`, reads slot `idx`
  | loadArrLen  (dst : Reg) (ptr : Reg)          -- derefs `ptr`, reads array length
  | strEqLit    (dst : Reg) (ptr : Reg) (sid : StrId) -- derefs `ptr` as `strObj`, compares `sid`
  | cmpEq       (dst : Reg) (r1 r2 : Reg)        -- `r1 == r2` -> bool (0/1)
  | cmpGe       (dst : Reg) (r1 r2 : Reg)        -- `r1 >= r2` -> bool (0/1)
  | cmpLt       (dst : Reg) (r1 r2 : Reg)        -- `r1 < r2`  -> bool (0/1) for BST switch
  | bitAnd      (dst : Reg) (r1 r2 : Reg)        -- `r1 & r2`  -> bool (0/1)
  | bitOr       (dst : Reg) (r1 r2 : Reg)        -- `r1 | r2`  -> bool (0/1)
  deriving DecidableEq, Repr

/-- Basic block terminator in our Low-ZIR CFG. -/
inductive IrTerm where
  | brIf    (cond : Reg) (thenBlk : BlockId) (elseBlk : BlockId)
  | jmp     (target : BlockId) (phiVal : Option (Reg × Reg)) -- optional `(phiDst, srcReg)` edge copy
  | retArm  (armId : ArmId)
  | retMiss
  deriving DecidableEq, Repr

/-- A Low-ZIR basic block. -/
structure IrBlock where
  instrs : List IrInstr
  term   : IrTerm
  deriving DecidableEq, Repr

/-- A Low-ZIR control-flow graph. -/
abbrev IrCfg := List IrBlock

/-- SSA register environment mapping virtual registers to machine `Word`s. -/
abbrev RegEnv := Reg → Word

/-- Update one SSA register in `env`. -/
def setReg (env : RegEnv) (r : Reg) (w : Word) : RegEnv :=
  fun r' => if r' == r then w else env r'

theorem setReg_eq (env : RegEnv) (r : Reg) (w : Word) :
    setReg env r w r = w := by
  simp [setReg]

theorem setReg_ne (env : RegEnv) (r r' : Reg) (w : Word) (h : r' ≠ r) :
    setReg env r w r' = env r' := by
  simp [setReg, h]

/-- Execution telemetry counters tracked by the operational semantics. -/
structure ExecStats where
  tagLoads   : Nat := 0
  slotLoads  : Nat := 0
  cmpOps     : Nat := 0
  deriving DecidableEq, Repr

/-- Combine two `ExecStats` records additively. -/
def ExecStats.add (a b : ExecStats) : ExecStats :=
  { tagLoads  := a.tagLoads + b.tagLoads
  , slotLoads := a.slotLoads + b.slotLoads
  , cmpOps    := a.cmpOps + b.cmpOps }

theorem ExecStats.add_zero_left (s : ExecStats) :
    ExecStats.add {} s = s := by
  cases s; simp [ExecStats.add]

theorem ExecStats.add_zero_right (s : ExecStats) :
    ExecStats.add s {} = s := by
  cases s; simp [ExecStats.add]

theorem ExecStats.add_assoc (a b c : ExecStats) :
    ExecStats.add (ExecStats.add a b) c = ExecStats.add a (ExecStats.add b c) := by
  cases a; cases b; cases c
  simp [ExecStats.add, Nat.add_assoc]

/-- Outcome of executing a single instruction or instruction sequence. -/
inductive StepOutcome (α : Type) where
  | ok    (val : α) (stats : ExecStats)
  | fault (f : MemFault)
  deriving DecidableEq, Repr

/-- Execute one Low-ZIR instruction with explicit NULL-pointer and bounds fault detection! -/
def execInstr (h : Heap) (env : RegEnv) : IrInstr → StepOutcome RegEnv
  | .constI64 dst imm =>
    .ok (setReg env dst (.intVal imm)) {}
  | .constTag dst tag =>
    .ok (setReg env dst (.tagVal tag)) {}
  | .mov dst src =>
    .ok (setReg env dst (env src)) {}
  | .loadTag dst boxPtr =>
    let a := (env boxPtr).asPtr
    if a == nullAddr then .fault .nullDeref
    else match h.lookup a with
         | some (.unionBox tv) =>
           .ok (setReg env dst (.tagVal tv.tag)) { tagLoads := 1 }
         | some _ => .fault .kindMismatch
         | none   => .fault .nullDeref
  | .loadPayload dst boxPtr =>
    let a := (env boxPtr).asPtr
    if a == nullAddr then .fault .nullDeref
    else match h.lookup a with
         | some (.unionBox tv) =>
           .ok (setReg env dst tv.payload) {}
         | some _ => .fault .kindMismatch
         | none   => .fault .nullDeref
  | .loadSlot dst ptr idx =>
    let a := (env ptr).asPtr
    if a == nullAddr then .fault .nullDeref
    else match h.lookup a with
         | none => .fault .nullDeref
         | some obj =>
           match obj.slots? with
           | none => .fault .kindMismatch
           | some xs =>
             match xs[idx]? with
             | none   => .fault .oobDeref
             | some w => .ok (setReg env dst w) { slotLoads := 1 }
  | .loadArrLen dst ptr =>
    let a := (env ptr).asPtr
    if a == nullAddr then .fault .nullDeref
    else match h.lookup a with
         | some (.arrayObj elems) =>
           .ok (setReg env dst (.intVal (Int.ofNat elems.length))) { slotLoads := 1 }
         | some _ => .fault .kindMismatch
         | none   => .fault .nullDeref
  | .strEqLit dst ptr sid =>
    let a := (env ptr).asPtr
    if a == nullAddr then .fault .nullDeref
    else match h.lookup a with
         | some (.strObj sid') =>
           .ok (setReg env dst (.boolVal (sid' == sid))) { slotLoads := 1, cmpOps := 1 }
         | some _ => .fault .kindMismatch
         | none   => .fault .nullDeref
  | .cmpEq dst r1 r2 =>
    let eq := (env r1).toInt == (env r2).toInt
    .ok (setReg env dst (.boolVal eq)) { cmpOps := 1 }
  | .cmpGe dst r1 r2 =>
    let ge := decide ((env r1).toInt ≥ (env r2).toInt)
    .ok (setReg env dst (.boolVal ge)) { cmpOps := 1 }
  | .cmpLt dst r1 r2 =>
    let lt := decide ((env r1).toInt < (env r2).toInt)
    .ok (setReg env dst (.boolVal lt)) { cmpOps := 1 }
  | .bitAnd dst r1 r2 =>
    let b1 := (env r1).toInt != 0
    let b2 := (env r2).toInt != 0
    .ok (setReg env dst (.boolVal (b1 && b2))) {}
  | .bitOr dst r1 r2 =>
    let b1 := (env r1).toInt != 0
    let b2 := (env r2).toInt != 0
    .ok (setReg env dst (.boolVal (b1 || b2))) {}

/-- Execute a list of Low-ZIR instructions sequentially, threading `RegEnv` and `ExecStats`. -/
def execInstrs (h : Heap) (env : RegEnv) : List IrInstr → StepOutcome RegEnv
  | [] => .ok env {}
  | ins :: rest =>
    match execInstr h env ins with
    | .fault f => .fault f
    | .ok env1 st1 =>
      match execInstrs h env1 rest with
      | .fault f => .fault f
      | .ok env2 st2 => .ok env2 (ExecStats.add st1 st2)

theorem execInstrs_nil (h : Heap) (env : RegEnv) :
    execInstrs h env [] = .ok env {} := rfl

theorem execInstrs_append (h : Heap) (env : RegEnv) (xs ys : List IrInstr) :
    execInstrs h env (xs ++ ys) =
    match execInstrs h env xs with
    | .fault f => .fault f
    | .ok env1 st1 =>
      match execInstrs h env1 ys with
      | .fault f => .fault f
      | .ok env2 st2 => .ok env2 (ExecStats.add st1 st2) := by
  induction xs generalizing env with
  | nil =>
    simp [execInstrs]
    cases execInstrs h env ys with
    | fault f => rfl
    | ok env2 st2 => simp [ExecStats.add_zero_left]
  | cons ins rest ih =>
    simp only [List.cons_append, execInstrs]
    cases execInstr h env ins with
    | fault f => rfl
    | ok env1 st1 =>
      dsimp only
      rw [ih env1]
      cases execInstrs h env1 rest with
      | fault f => rfl
      | ok env2 st2 =>
        dsimp only
        cases execInstrs h env2 ys with
        | fault f => rfl
        | ok env3 st3 =>
          simp [ExecStats.add_assoc]

/-- Destination register written by an instruction. -/
def IrInstr.dst : IrInstr → Reg
  | .constI64 d _    => d
  | .constTag d _    => d
  | .mov d _         => d
  | .loadTag d _     => d
  | .loadPayload d _ => d
  | .loadSlot d _ _  => d
  | .loadArrLen d _  => d
  | .strEqLit d _ _  => d
  | .cmpEq d _ _     => d
  | .cmpGe d _ _     => d
  | .cmpLt d _ _     => d
  | .bitAnd d _ _    => d
  | .bitOr d _ _     => d

/-- Any register not equal to `ins.dst` is preserved by `execInstr`. -/
theorem execInstr_preserves_other {h : Heap} {env env' : RegEnv} {ins : IrInstr}
    {st : ExecStats} (hex : execInstr h env ins = .ok env' st)
    {r : Reg} (hne : r ≠ ins.dst) :
    env' r = env r := by
  cases ins with
  | constI64 d imm =>
    simp [execInstr] at hex; rcases hex with ⟨rfl, _⟩; exact setReg_ne env d r _ hne
  | constTag d tag =>
    simp [execInstr] at hex; rcases hex with ⟨rfl, _⟩; exact setReg_ne env d r _ hne
  | mov d s =>
    simp [execInstr] at hex; rcases hex with ⟨rfl, _⟩; exact setReg_ne env d r _ hne
  | loadTag d p =>
    simp only [execInstr] at hex
    split at hex
    · cases hex
    · split at hex
      · cases hex; exact setReg_ne env d r _ hne
      · cases hex
      · cases hex
  | loadPayload d p =>
    simp only [execInstr] at hex
    split at hex
    · cases hex
    · split at hex
      · cases hex; exact setReg_ne env d r _ hne
      · cases hex
      · cases hex
  | loadSlot d p i =>
    simp only [execInstr] at hex
    split at hex
    · cases hex
    · split at hex
      · cases hex
      · split at hex
        · cases hex
        · split at hex
          · cases hex
          · cases hex; exact setReg_ne env d r _ hne
  | loadArrLen d p =>
    simp only [execInstr] at hex
    split at hex
    · cases hex
    · split at hex
      · cases hex; exact setReg_ne env d r _ hne
      · cases hex
      · cases hex
  | strEqLit d p s =>
    simp only [execInstr] at hex
    split at hex
    · cases hex
    · split at hex
      · cases hex; exact setReg_ne env d r _ hne
      · cases hex
      · cases hex
  | cmpEq d r1 r2 =>
    simp [execInstr] at hex; rcases hex with ⟨rfl, _⟩; exact setReg_ne env d r _ hne
  | cmpGe d r1 r2 =>
    simp [execInstr] at hex; rcases hex with ⟨rfl, _⟩; exact setReg_ne env d r _ hne
  | cmpLt d r1 r2 =>
    simp [execInstr] at hex; rcases hex with ⟨rfl, _⟩; exact setReg_ne env d r _ hne
  | bitAnd d r1 r2 =>
    simp [execInstr] at hex; rcases hex with ⟨rfl, _⟩; exact setReg_ne env d r _ hne
  | bitOr d r1 r2 =>
    simp [execInstr] at hex; rcases hex with ⟨rfl, _⟩; exact setReg_ne env d r _ hne

/-- If `r` is not written by any instruction in `insList`, `execInstrs` preserves `env r`. -/
theorem execInstrs_preserves_unwritten {h : Heap} {env env' : RegEnv}
    {insList : List IrInstr} {st : ExecStats}
    (hex : execInstrs h env insList = .ok env' st)
    {r : Reg} (hnot : ∀ ins ∈ insList, r ≠ ins.dst) :
    env' r = env r := by
  induction insList generalizing env st with
  | nil =>
    simp [execInstrs] at hex
    rcases hex with ⟨rfl, _⟩; rfl
  | cons ins rest ih =>
    simp only [execInstrs] at hex
    cases h1 : execInstr h env ins with
    | fault f => simp [h1] at hex
    | ok env1 st1 =>
      simp only [h1] at hex
      cases h2 : execInstrs h env1 rest with
      | fault f => simp [h2] at hex
      | ok env2 st2 =>
        simp only [h2] at hex
        injection hex with henv _
        subst henv
        have hr1 : env1 r = env r :=
          execInstr_preserves_other h1 (hnot ins (by simp))
        have hr2 : env2 r = env1 r :=
          ih h2 (fun i hi => hnot i (List.mem_cons_of_mem ins hi))
        exact hr2.trans hr1

/-- Whether an instruction is a tag load (`loadTag`). -/
def IrInstr.isTagLoad : IrInstr → Bool
  | .loadTag _ _ => true
  | _            => false

theorem execInstr_tagLoads_zero_of_not_loadTag {h : Heap} {env env' : RegEnv}
    {ins : IrInstr} {st : ExecStats}
    (hex : execInstr h env ins = .ok env' st) (hnt : ins.isTagLoad = false) :
    st.tagLoads = 0 := by
  cases ins with
  | loadTag _ _ => simp [IrInstr.isTagLoad] at hnt
  | constI64 _ _ => simp [execInstr] at hex; rcases hex with ⟨_, rfl⟩; rfl
  | constTag _ _ => simp [execInstr] at hex; rcases hex with ⟨_, rfl⟩; rfl
  | mov _ _ => simp [execInstr] at hex; rcases hex with ⟨_, rfl⟩; rfl
  | loadPayload _ _ =>
    simp only [execInstr] at hex
    split at hex
    · cases hex
    · split at hex
      · cases hex; rfl
      · cases hex
      · cases hex
  | loadSlot _ _ _ =>
    simp only [execInstr] at hex
    split at hex
    · cases hex
    · split at hex
      · cases hex
      · split at hex
        · cases hex
        · split at hex
          · cases hex
          · cases hex; rfl
  | loadArrLen _ _ =>
    simp only [execInstr] at hex
    split at hex
    · cases hex
    · split at hex
      · cases hex; rfl
      · cases hex
      · cases hex
  | strEqLit _ _ _ =>
    simp only [execInstr] at hex
    split at hex
    · cases hex
    · split at hex
      · cases hex; rfl
      · cases hex
      · cases hex
  | cmpEq _ _ _ => simp [execInstr] at hex; rcases hex with ⟨_, rfl⟩; rfl
  | cmpGe _ _ _ => simp [execInstr] at hex; rcases hex with ⟨_, rfl⟩; rfl
  | cmpLt _ _ _ => simp [execInstr] at hex; rcases hex with ⟨_, rfl⟩; rfl
  | bitAnd _ _ _ => simp [execInstr] at hex; rcases hex with ⟨_, rfl⟩; rfl
  | bitOr _ _ _ => simp [execInstr] at hex; rcases hex with ⟨_, rfl⟩; rfl

theorem execInstrs_tagLoads_zero_of_no_loadTag {h : Heap} {env env' : RegEnv}
    {insList : List IrInstr} {st : ExecStats}
    (hex : execInstrs h env insList = .ok env' st)
    (hnt : ∀ ins ∈ insList, ins.isTagLoad = false) :
    st.tagLoads = 0 := by
  induction insList generalizing env st with
  | nil =>
    simp [execInstrs] at hex
    rcases hex with ⟨_, rfl⟩; rfl
  | cons ins rest ih =>
    simp only [execInstrs] at hex
    cases h1 : execInstr h env ins with
    | fault f => simp [h1] at hex
    | ok env1 st1 =>
      simp only [h1] at hex
      cases h2 : execInstrs h env1 rest with
      | fault f => simp [h2] at hex
      | ok env2 st2 =>
        simp only [h2] at hex
        rcases hex with ⟨_, rfl⟩
        have ht1 := execInstr_tagLoads_zero_of_not_loadTag h1 (hnt ins (by simp))
        have ht2 := ih h2 (fun i hi => hnt i (List.mem_cons_of_mem ins hi))
        simp [ExecStats.add, ht1, ht2]

/-- Final execution outcome of a Low-ZIR CFG. -/
inductive CfgOutcome where
  | done      (res : Option ArmId) (stats : ExecStats)
  | fault     (f : MemFault)
  | outOfFuel
  deriving DecidableEq, Repr

/-- Fuel-indexed operational semantics of a Low-ZIR CFG. -/
def execCfg (h : Heap) (cfg : IrCfg) : Nat → BlockId → RegEnv → CfgOutcome
  | 0, _, _ => .outOfFuel
  | fuel + 1, blkId, env =>
    match cfg[blkId]? with
    | none => .fault .badBlock
    | some blk =>
      match execInstrs h env blk.instrs with
      | .fault f => .fault f
      | .ok env1 st1 =>
        match blk.term with
        | .retArm id => .done (some id) st1
        | .retMiss   => .done none st1
        | .jmp tgt phi =>
          let env2 := match phi with
                      | none => env1
                      | some (dst, src) => setReg env1 dst (env1 src)
          match execCfg h cfg fuel tgt env2 with
          | .done res st2 => .done res (ExecStats.add st1 st2)
          | other         => other
        | .brIf cond tb fb =>
          let nextBlk := if (env1 cond).toInt != 0 then tb else fb
          match execCfg h cfg fuel nextBlk env1 with
          | .done res st2 => .done res (ExecStats.add st1 st2)
          | other         => other

/-- Structured short-circuit guarded predicate IR (`PatIr`) mirroring `open_guard` and
    `close_guard_join` in `lower_pat_deep.zed` and `lower_pat_bind.zed`.
    Using a structured tree representation for guarded predicate sub-CFGs lets us prove
    both exact short-circuit null-safety AND direct compilation into flat `IrCfg` blocks! -/
inductive GuardedPredIr where
  | alwaysTrue
  | alwaysFalse
  | straight (instrs : List IrInstr) (predReg : Reg)
  | guard    (guardInstrs : List IrInstr) (guardReg : Reg) (sub : GuardedPredIr)
  | disj     (lhs rhs : GuardedPredIr)
  deriving DecidableEq, Repr

/-- Operational evaluation of `GuardedPredIr` with explicit short-circuiting on `guard`:
    When `guardReg == 0`, `sub` is **never** executed (zero derefs, zero faults),
    returning `false` directly — matching `open_guard` + `close_guard_join`! -/
def execGuardedPred (h : Heap) (env : RegEnv) : GuardedPredIr → StepOutcome (Bool × RegEnv)
  | .alwaysTrue => .ok (true, env) {}
  | .alwaysFalse => .ok (false, env) {}
  | .straight ins predReg =>
    match execInstrs h env ins with
    | .fault f => .fault f
    | .ok env1 st1 => .ok ((env1 predReg).toInt != 0, env1) st1
  | .guard gIns gReg sub =>
    match execInstrs h env gIns with
    | .fault f => .fault f
    | .ok env1 st1 =>
      if (env1 gReg).toInt != 0 then
        match execGuardedPred h env1 sub with
        | .fault f => .fault f
        | .ok (b, env2) st2 => .ok (b, env2) (ExecStats.add st1 st2)
      else
        -- Short-circuit fail path (`close_guard_join` phi = 0): `sub` is NOT executed!
        .ok (false, env1) st1
  | .disj lhs rhs =>
    match execGuardedPred h env lhs with
    | .fault f => .fault f
    | .ok (true, env1) st1 => .ok (true, env1) st1
    | .ok (false, env1) st1 =>
      match execGuardedPred h env1 rhs with
      | .fault f => .fault f
      | .ok (b, env2) st2 => .ok (b, env2) (ExecStats.add st1 st2)

/-- Short-circuit guard theorem (false branch):
    Whenever `guardInstrs` succeeds with `guardReg == 0`, `execGuardedPred` NEVER executes
    `sub` and ALWAYS returns `.ok (false, env1) st1` — even if `sub` would fault! -/
theorem execGuardedPred_guard_short_circuit {h : Heap} {env env1 : RegEnv}
    {gIns : List IrInstr} {gReg : Reg} {sub : GuardedPredIr} {st1 : ExecStats}
    (hg : execInstrs h env gIns = .ok env1 st1)
    (hfalse : (env1 gReg).toInt = 0) :
    execGuardedPred h env (.guard gIns gReg sub) = .ok (false, env1) st1 := by
  simp [execGuardedPred, hg, hfalse]

/-- Short-circuit guard theorem (true branch):
    Whenever `guardInstrs` succeeds with `guardReg ≠ 0`, `execGuardedPred` executes `sub`
    under `env1` and combines stats. -/
theorem execGuardedPred_guard_taken {h : Heap} {env env1 : RegEnv}
    {gIns : List IrInstr} {gReg : Reg} {sub : GuardedPredIr} {st1 : ExecStats}
    (hg : execInstrs h env gIns = .ok env1 st1)
    (htrue : (env1 gReg).toInt ≠ 0) :
    execGuardedPred h env (.guard gIns gReg sub) =
    match execGuardedPred h env1 sub with
    | .fault f => .fault f
    | .ok (b, env2) st2 => .ok (b, env2) (ExecStats.add st1 st2) := by
  simp [execGuardedPred, hg, htrue]

/-- Predicate asserting that no `loadTag` instruction appears inside a `GuardedPredIr`. -/
def GuardedPredIr.noTagLoads : GuardedPredIr → Prop
  | .alwaysTrue => True
  | .alwaysFalse => True
  | .straight ins _ => ∀ i ∈ ins, i.isTagLoad = false
  | .guard gIns _ sub => (∀ i ∈ gIns, i.isTagLoad = false) ∧ sub.noTagLoads
  | .disj lhs rhs => lhs.noTagLoads ∧ rhs.noTagLoads

/-- If `gp.noTagLoads` holds, executing `gp` performs **zero** tag loads! -/
theorem execGuardedPred_noTagLoads {h : Heap} {env env' : RegEnv} {gp : GuardedPredIr}
    {b : Bool} {st : ExecStats}
    (hex : execGuardedPred h env gp = .ok (b, env') st)
    (hnt : gp.noTagLoads) :
    st.tagLoads = 0 := by
  induction gp generalizing env env' b st with
  | alwaysTrue =>
    simp [execGuardedPred] at hex; rcases hex with ⟨_, _, rfl⟩; rfl
  | alwaysFalse =>
    simp [execGuardedPred] at hex; rcases hex with ⟨_, _, rfl⟩; rfl
  | straight ins predReg =>
    simp only [execGuardedPred] at hex
    cases h1 : execInstrs h env ins with
    | fault f => simp [h1] at hex
    | ok env1 st1 =>
      simp [h1] at hex
      rcases hex with ⟨_, _, rfl⟩
      exact execInstrs_tagLoads_zero_of_no_loadTag h1 hnt
  | guard gIns gReg sub ih =>
    rcases hnt with ⟨hgnt, hsubnt⟩
    simp only [execGuardedPred] at hex
    cases h1 : execInstrs h env gIns with
    | fault f => simp [h1] at hex
    | ok env1 st1 =>
      simp only [h1] at hex
      have ht1 := execInstrs_tagLoads_zero_of_no_loadTag h1 hgnt
      split at hex
      · cases h2 : execGuardedPred h env1 sub with
        | fault f => simp [h2] at hex
        | ok p2 st2 =>
          rcases p2 with ⟨b2, env2⟩
          simp [h2] at hex
          rcases hex with ⟨_, _, rfl⟩
          have ht2 := ih h2 hsubnt
          simp [ExecStats.add, ht1, ht2]
      · simp at hex
        rcases hex with ⟨_, _, rfl⟩
        exact ht1
  | disj lhs rhs ihl ihr =>
    rcases hnt with ⟨hlnt, hrnt⟩
    simp only [execGuardedPred] at hex
    cases h1 : execGuardedPred h env lhs with
    | fault f => simp [h1] at hex
    | ok p1 st1 =>
      rcases p1 with ⟨b1, env1⟩
      cases b1
      · simp only [h1] at hex
        cases h2 : execGuardedPred h env1 rhs with
        | fault f => simp [h2] at hex
        | ok p2 st2 =>
          rcases p2 with ⟨b2, env2⟩
          simp [h2] at hex
          rcases hex with ⟨_, _, rfl⟩
          have ht1 := ihl h1 hlnt
          have ht2 := ihr h2 hrnt
          simp [ExecStats.add, ht1, ht2]
      · simp [h1] at hex
        rcases hex with ⟨_, _, rfl⟩
        exact ihl h1 hlnt

/-- Predicate asserting that register `r` is never written by any instruction in `gp`. -/
def GuardedPredIr.preservesReg (r : Reg) : GuardedPredIr → Prop
  | .alwaysTrue => True
  | .alwaysFalse => True
  | .straight ins _ => ∀ i ∈ ins, r ≠ i.dst
  | .guard gIns _ sub => (∀ i ∈ gIns, r ≠ i.dst) ∧ sub.preservesReg r
  | .disj lhs rhs => lhs.preservesReg r ∧ rhs.preservesReg r

/-- If `gp.preservesReg r` holds, executing `gp` leaves `env r` unchanged! -/
theorem execGuardedPred_preservesReg {h : Heap} {env env' : RegEnv} {gp : GuardedPredIr}
    {b : Bool} {st : ExecStats} {r : Reg}
    (hex : execGuardedPred h env gp = .ok (b, env') st)
    (hpr : gp.preservesReg r) :
    env' r = env r := by
  induction gp generalizing env env' b st with
  | alwaysTrue =>
    simp [execGuardedPred] at hex; rcases hex with ⟨⟨_, rfl⟩, _⟩; rfl
  | alwaysFalse =>
    simp [execGuardedPred] at hex; rcases hex with ⟨⟨_, rfl⟩, _⟩; rfl
  | straight ins predReg =>
    simp only [execGuardedPred] at hex
    cases h1 : execInstrs h env ins with
    | fault f => simp [h1] at hex
    | ok env1 st1 =>
      simp [h1] at hex
      rcases hex with ⟨⟨_, rfl⟩, _⟩
      exact execInstrs_preserves_unwritten h1 hpr
  | guard gIns gReg sub ih =>
    rcases hpr with ⟨hgpr, hsubpr⟩
    simp only [execGuardedPred] at hex
    cases h1 : execInstrs h env gIns with
    | fault f => simp [h1] at hex
    | ok env1 st1 =>
      simp only [h1] at hex
      have hr1 := execInstrs_preserves_unwritten h1 hgpr
      split at hex
      · cases h2 : execGuardedPred h env1 sub with
        | fault f => simp [h2] at hex
        | ok p2 st2 =>
          rcases p2 with ⟨b2, env2⟩
          simp [h2] at hex
          rcases hex with ⟨⟨_, rfl⟩, _⟩
          exact (ih h2 hsubpr).trans hr1
      · simp at hex
        rcases hex with ⟨⟨_, rfl⟩, _⟩
        exact hr1
  | disj lhs rhs ihl ihr =>
    rcases hpr with ⟨hlpr, hrpr⟩
    simp only [execGuardedPred] at hex
    cases h1 : execGuardedPred h env lhs with
    | fault f => simp [h1] at hex
    | ok p1 st1 =>
      rcases p1 with ⟨b1, env1⟩
      cases b1
      · simp only [h1] at hex
        cases h2 : execGuardedPred h env1 rhs with
        | fault f => simp [h2] at hex
        | ok p2 st2 =>
          rcases p2 with ⟨b2, env2⟩
          simp [h2] at hex
          rcases hex with ⟨⟨_, rfl⟩, _⟩
          exact (ihr h2 hrpr).trans (ihl h1 hlpr)
      · simp [h1] at hex
        rcases hex with ⟨⟨_, rfl⟩, _⟩
        exact ihl h1 hlpr


/-! ============================================================================
    Part 4: v19b Single-Tag Load Sharing, Canonical `#or` Compare Chains,
            Constant-Key Folding (`@cryptosafe` Fail-Closed), and
            Binary-Search Switch Dispatch Equivalence
    ============================================================================ -/

/-- Reserved SSA register convention for v19b tagged-union pattern match lowering.
    All arm predicates write only to scratch registers `≥ 3`, preserving `regBoxPtr`,
    `regTag`, and `regPay` across the entire match dispatch chain. -/
def regBoxPtr : Reg := 0
def regTag    : Reg := 1
def regPay    : Reg := 2
def regTmp1   : Reg := 3
def regTmp2   : Reg := 4
def regPred   : Reg := 5

/-- Canonical `#or` atom compare chain (`emit_or_lit_chain` in `lower_match_helpers.zed`).
    Compares the already-loaded `regTag` against each `atomTagId a` with ZERO tag reloads. -/
def lowerOrAtomChain : List AtomId → GuardedPredIr
  | [] => .alwaysFalse
  | [a] =>
    .straight [.constTag regTmp1 (atomTagId a), .cmpEq regPred regTag regTmp1] regPred
  | a :: rest =>
    .disj
      (.straight [.constTag regTmp1 (atomTagId a), .cmpEq regPred regTag regTmp1] regPred)
      (lowerOrAtomChain rest)

theorem lowerOrAtomChain_noTagLoads (atoms : List AtomId) :
    (lowerOrAtomChain atoms).noTagLoads := by
  induction atoms with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro i hi
      simp at hi
      rcases hi with rfl | rfl <;> rfl
    | cons b bs =>
      constructor
      · intro i hi
        simp at hi
        rcases hi with rfl | rfl <;> rfl
      · exact ih

theorem lowerOrAtomChain_preservesReg (atoms : List AtomId) {r : Reg}
    (h1 : r ≠ regTmp1) (h2 : r ≠ regPred) :
    (lowerOrAtomChain atoms).preservesReg r := by
  induction atoms with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro i hi
      simp at hi
      rcases hi with rfl | rfl <;> simp [IrInstr.dst, h1, h2]
    | cons b bs =>
      constructor
      · intro i hi
        simp at hi
        rcases hi with rfl | rfl <;> simp [IrInstr.dst, h1, h2]
      · exact ih

/-- Helper: executing a single tag equality check `[constTag regTmp1 t, cmpEq regPred regTag regTmp1]`
    against `env regTag = .tagVal actualTag` succeeds with `actualTag == t` and zero tag loads. -/
theorem exec_tag_cmp_exact (h : Heap) (env : RegEnv) (actualTag wantTag : TagId)
    (htag : env regTag = .tagVal actualTag) :
    ∃ env1 st1,
      execInstrs h env [.constTag regTmp1 wantTag, .cmpEq regPred regTag regTmp1] = .ok env1 st1 ∧
      (env1 regPred).toInt = (if actualTag == wantTag then 1 else 0) ∧
      st1.tagLoads = 0 ∧
      env1 regTag = .tagVal actualTag ∧
      env1 regPay = env regPay := by
  let env1 := setReg (setReg env regTmp1 (.tagVal wantTag)) regPred
                (.boolVal ((Int.ofNat actualTag) == (Int.ofNat wantTag)))
  refine ⟨env1, { cmpOps := 1 }, ?_, ?_, rfl, ?_, ?_⟩
  · have h1 : setReg env regTmp1 (.tagVal wantTag) regTag = .tagVal actualTag := by
      rw [setReg_ne _ _ _ _ (by decide)]; exact htag
    have h2 : setReg env regTmp1 (.tagVal wantTag) regTmp1 = .tagVal wantTag := setReg_eq _ _ _
    simp only [execInstrs, execInstr, h1, h2, Word.toInt, ExecStats.add, Nat.zero_add, env1]
  · simp only [env1, setReg_eq, Word.toInt]
    by_cases heq : actualTag = wantTag
    · subst heq; simp
    · have hne : (Int.ofNat actualTag == Int.ofNat wantTag) = false := by
        rw [beq_eq_false_iff_ne]; intro h'; exact heq (Int.ofNat.inj h')
      have hne2 : (actualTag == wantTag) = false := by rw [beq_eq_false_iff_ne]; exact heq
      rw [hne, hne2]
  · simp only [env1]
    rw [setReg_ne _ _ _ _ (by decide), setReg_ne _ _ _ _ (by decide)]; exact htag
  · simp only [env1]
    rw [setReg_ne _ _ _ _ (by decide), setReg_ne _ _ _ _ (by decide)]

/-- Soundness of `lowerOrAtomChain`: never faults, executes `0` tag loads, preserves
    `regTag` and `regPay`, and returns `true` iff `∃ a ∈ atoms, tv.tag = atomTagId a`. -/
theorem lowerOrAtomChain_sound (h : Heap) (env : RegEnv) (tv : TaggedVal) (atoms : List AtomId)
    (htag : env regTag = .tagVal tv.tag) (hpay : env regPay = tv.payload) :
    ∃ env' st,
      execGuardedPred h env (lowerOrAtomChain atoms) = .ok (atoms.any (fun a => tv.tag == atomTagId a), env') st ∧
      st.tagLoads = 0 ∧
      env' regTag = .tagVal tv.tag ∧
      env' regPay = tv.payload := by
  induction atoms generalizing env with
  | nil =>
    exact ⟨env, {}, rfl, rfl, htag, hpay⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      rcases exec_tag_cmp_exact h env tv.tag (atomTagId a) htag with
        ⟨env1, st1, hex1, hpred1, htl1, htag1, hpay1⟩
      refine ⟨env1, st1, ?_, htl1, htag1, hpay1.trans hpay⟩
      simp only [lowerOrAtomChain, execGuardedPred, hex1, List.any_cons, List.any_nil, Bool.or_false]
      rw [hpred1]
      cases tv.tag == atomTagId a <;> rfl
    | cons b bs =>
      rcases exec_tag_cmp_exact h env tv.tag (atomTagId a) htag with
        ⟨env1, st1, hex1, hpred1, htl1, htag1, hpay1⟩
      have hpay1' : env1 regPay = tv.payload := hpay1.trans hpay
      by_cases hhit : (tv.tag == atomTagId a) = true
      · refine ⟨env1, st1, ?_, htl1, htag1, hpay1'⟩
        simp only [lowerOrAtomChain, execGuardedPred, hex1, hpred1, hhit, List.any_cons, Bool.true_or]
        rfl
      · have hfalse : (tv.tag == atomTagId a) = false := by
          cases h : (tv.tag == atomTagId a) <;> simp_all
        rcases ih env1 htag1 hpay1' with ⟨env2, st2, hex2, htl2, htag2, hpay2⟩
        refine ⟨env2, ExecStats.add st1 st2, ?_, ?_, htag2, hpay2⟩
        · simp only [lowerOrAtomChain, execGuardedPred, hex1, hpred1, hfalse, List.any_cons, Bool.false_or]
          change (match execGuardedPred h env1 (lowerOrAtomChain (b :: bs)) with
                  | StepOutcome.fault f => StepOutcome.fault f
                  | StepOutcome.ok (b_1, env2) st2 => StepOutcome.ok (b_1, env2) (st1.add st2)) = _
          rw [hex2]; rfl
        · simp [ExecStats.add, htl1, htl2]

/-- Constant-scrutinee key folding outcome (`const_keys_hit` in `lower_match_helpers.zed`). -/
inductive ConstFoldResult where
  | alwaysHit   -- `1`: scrutinee is known non-secret constant in `keys` (skip branch!)
  | alwaysDead  -- `0`: scrutinee is known non-secret constant not in `keys` (eliminate arm!)
  | dynamic     -- `-1`: non-constant, secret, or `@cryptosafe` (must emit dynamic compare)
  deriving DecidableEq, Repr

/-- Models `const_keys_hit` + `collect_pat_keys`'s `ro.is_cryptosafe` fail-closed guard. -/
def constKeysHit (isCryptoSafe isSecret : Bool) (constTag? : Option TagId)
    (keys : List TagId) : ConstFoldResult :=
  if isCryptoSafe || isSecret then .dynamic
  else match constTag? with
       | none   => .dynamic
       | some c => if keys.contains c then .alwaysHit else .alwaysDead

theorem constKeysHit_cryptosafe_fail_closed (isSecret : Bool) (c? : Option TagId)
    (keys : List TagId) :
    constKeysHit true isSecret c? keys = .dynamic := by
  simp [constKeysHit]

theorem constKeysHit_secret_fail_closed (isCryptoSafe : Bool) (c? : Option TagId)
    (keys : List TagId) :
    constKeysHit isCryptoSafe true c? keys = .dynamic := by
  simp [constKeysHit]

theorem constKeysHit_alwaysHit_mem {cs sec : Bool} {c : TagId} {keys : List TagId}
    (h : constKeysHit cs sec (some c) keys = .alwaysHit) :
    c ∈ keys := by
  unfold constKeysHit at h
  cases cs <;> cases sec
  · dsimp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
    cases hc : keys.contains c
    · rw [hc] at h; cases h
    · exact List.contains_iff_mem.mp hc
  · simp at h
  · simp at h
  · simp at h

theorem constKeysHit_alwaysDead_not_mem {cs sec : Bool} {c : TagId} {keys : List TagId}
    (h : constKeysHit cs sec (some c) keys = .alwaysDead) :
    c ∉ keys := by
  unfold constKeysHit at h
  cases cs <;> cases sec
  · dsimp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
    cases hc : keys.contains c
    · intro hmem
      have := List.contains_iff_mem.mpr hmem
      rw [hc] at this; cases this
    · rw [hc] at h; cases h
  · simp at h
  · simp at h
  · simp at h

/-- Binary-search switch tree (`x64_switch_opt.zed`) over sorted tag keys, reusing the
    single hoisted `regTag` without any tag reload. -/
inductive SwitchTree where
  | leaf (defaultArm : Option ArmId)
  | node (pivot : TagId) (eqArm : ArmId) (ltSub gtSub : SwitchTree)
  deriving DecidableEq, Repr

/-- Evaluate a `SwitchTree` on a runtime tag `t` (0 memory loads, `O(log k)` comparisons). -/
def evalSwitchTree : SwitchTree → TagId → Option ArmId
  | .leaf d, _ => d
  | .node piv arm ltSub gtSub, t =>
    if t == piv then some arm
    else if t < piv then evalSwitchTree ltSub t
    else evalSwitchTree gtSub t

/-- Linear arm-by-arm tag dispatch over an association list of `(TagId, ArmId)` pairs. -/
def linearTagDispatch (cases : List (TagId × ArmId)) (defaultArm : Option ArmId)
    (t : TagId) : Option ArmId :=
  match cases with
  | [] => defaultArm
  | (k, arm) :: rest => if t == k then some arm else linearTagDispatch rest defaultArm t

theorem linearTagDispatch_append (xs ys : List (TagId × ArmId)) (d : Option ArmId) (t : TagId) :
    linearTagDispatch (xs ++ ys) d t =
    match linearTagDispatch xs none t with
    | some a => some a
    | none   => linearTagDispatch ys d t := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, arm⟩
    simp only [List.cons_append, linearTagDispatch]
    cases (t == k) <;> simp [ih]

/-- All keys in a list are strictly less than `bound`. -/
def AllKeysLt (xs : List (TagId × ArmId)) (bound : TagId) : Prop :=
  ∀ p ∈ xs, p.1 < bound

/-- All keys in a list are strictly greater than `bound`. -/
def AllKeysGt (xs : List (TagId × ArmId)) (bound : TagId) : Prop :=
  ∀ p ∈ xs, bound < p.1

theorem linearTagDispatch_none_of_allLt {xs : List (TagId × ArmId)} {bound t : TagId}
    (hlt : AllKeysLt xs bound) (hge : bound ≤ t) :
    linearTagDispatch xs none t = none := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, arm⟩
    have hk : k < bound := hlt (k, arm) (by simp)
    have hne : (t == k) = false := by
      rw [beq_eq_false_iff_ne]; exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hk hge)
    simp [linearTagDispatch, hne]
    exact ih (fun q hq => hlt q (List.mem_cons_of_mem _ hq))

theorem linearTagDispatch_none_of_allGt {xs : List (TagId × ArmId)} {bound t : TagId}
    (hgt : AllKeysGt xs bound) (hle : t ≤ bound) :
    linearTagDispatch xs none t = none := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, arm⟩
    have hk : bound < k := hgt (k, arm) (by simp)
    have hne : (t == k) = false := by
      rw [beq_eq_false_iff_ne]; exact Nat.ne_of_lt (Nat.lt_of_le_of_lt hle hk)
    simp [linearTagDispatch, hne]
    exact ih (fun q hq => hgt q (List.mem_cons_of_mem _ hq))

/-- Relational specification asserting that `tree` is a valid BST switch representation of
    sorted `(TagId × ArmId)` list `cases` with fallback `defaultArm`. -/
inductive SwitchTreeValid (d : Option ArmId) : SwitchTree → List (TagId × ArmId) → Prop where
  | leaf : SwitchTreeValid d (.leaf d) []
  | node (piv : TagId) (arm : ArmId)
      (ltSub gtSub : SwitchTree) (ltCases gtCases : List (TagId × ArmId)) :
      AllKeysLt ltCases piv →
      AllKeysGt gtCases piv →
      SwitchTreeValid d ltSub ltCases →
      SwitchTreeValid d gtSub gtCases →
      SwitchTreeValid d (.node piv arm ltSub gtSub) (ltCases ++ (piv, arm) :: gtCases)

/-- Binary-Search Switch Dispatch Soundness Theorem (`x64_switch_opt.zed`):
    Any valid BST `SwitchTree` produces the EXACT same `Option ArmId` as linear
    arm-by-arm tag dispatch for every runtime tag `t`! -/
theorem switchTree_equiv_linear {d : Option ArmId} {tree : SwitchTree}
    {cases : List (TagId × ArmId)} (hval : SwitchTreeValid d tree cases) (t : TagId) :
    evalSwitchTree tree t = linearTagDispatch cases d t := by
  induction hval with
  | leaf => rfl
  | node piv arm ltSub gtSub ltCases gtCases hlt hgt _ _ ihlt ihgt =>
    rw [linearTagDispatch_append]
    unfold evalSwitchTree
    by_cases heq : t = piv
    · subst heq
      have hltNone : linearTagDispatch ltCases none t = none :=
        linearTagDispatch_none_of_allLt hlt (Nat.le_refl t)
      simp [hltNone, linearTagDispatch]
    · have hne : (t == piv) = false := by simp [beq_eq_false_iff_ne, heq]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt_t : t < piv
      · simp only [hlt_t, ↓reduceIte]
        rw [ihlt]
        have hgtNone : linearTagDispatch gtCases none t = none :=
          linearTagDispatch_none_of_allGt hgt (Nat.le_of_lt hlt_t)
        -- If `ltCases` hits, both sides return that hit; if `ltCases` misses, both return `d`
        have hlt_split : linearTagDispatch ltCases d t =
            match linearTagDispatch ltCases none t with
            | some a => some a
            | none   => d := by
          have := linearTagDispatch_append ltCases [] d t
          simpa [linearTagDispatch] using this
        rw [hlt_split]
        cases hres : linearTagDispatch ltCases none t with
        | some a => rfl
        | none =>
          simp only [linearTagDispatch, hne, Bool.false_eq_true, ↓reduceIte]
          have hgt_split : linearTagDispatch gtCases d t =
              match linearTagDispatch gtCases none t with
              | some a => some a
              | none   => d := by
            have := linearTagDispatch_append gtCases [] d t
            simpa [linearTagDispatch] using this
          rw [hgt_split, hgtNone]
      · simp only [hlt_t, ↓reduceIte]
        have hge : piv ≤ t := Nat.le_of_not_lt hlt_t
        have hltNone : linearTagDispatch ltCases none t = none :=
          linearTagDispatch_none_of_allLt hlt hge
        simp [hltNone, linearTagDispatch, hne, ihgt]

/-- Cost comparison: naive unshared dispatch performs 1 tag load per tested arm (`k` loads
    for `k` tested arms), whereas v19b single-tag load sharing performs at most `1` tag load
    total (`1` for boxed unions, `0` for unboxed `#tagged(tv, pv)` or constant-folded). -/
def naiveTagLoadCost (armsTested : Nat) : Nat := armsTested
def v19bBoxedTagLoadCost (_armsTested : Nat) : Nat := 1
def v19bUnboxedTagLoadCost (_armsTested : Nat) : Nat := 0

theorem v19b_boxed_le_naive (k : Nat) (hk : 1 ≤ k) :
    v19bBoxedTagLoadCost k ≤ naiveTagLoadCost k := hk

theorem v19b_boxed_strictly_lt_naive (k : Nat) (hk : 2 ≤ k) :
    v19bBoxedTagLoadCost k < naiveTagLoadCost k := hk

theorem v19b_unboxed_le_naive (k : Nat) :
    v19bUnboxedTagLoadCost k ≤ naiveTagLoadCost k := Nat.zero_le k


/-! ============================================================================
    Part 5: Checked Union Dereference Discipline (`guard_tagged_sub`,
            `open_guard`, `close_guard_join`), Zero Null-Pointer Dereference
            Soundness, and End-to-End Multi-Arm Match Simulation
    ============================================================================ -/

/-- Lower a single `(slotIndex, SlotPat)` check assuming `regPay` has ALREADY been
    guarded to point to a valid slot-bearing heap object of sufficient arity. -/
def lowerOneSlotPat (idx : Nat) : SlotPat → GuardedPredIr
  | .wild => .alwaysTrue
  | .bind => .alwaysTrue
  | .eqInt n =>
    .straight
      [ .loadSlot regTmp1 regPay idx
      , .constI64 regTmp2 n
      , .cmpEq regPred regTmp1 regTmp2 ]
      regPred
  | .eqBool b =>
    .straight
      [ .loadSlot regTmp1 regPay idx
      , .constI64 regTmp2 (if b then 1 else 0)
      , .cmpEq regPred regTmp1 regTmp2 ]
      regPred

/-- Lower a list of `(slotIndex, SlotPat)` checks sequentially using nested `guard`
    short-circuit conjunctions. -/
def lowerSlotPatChecks : List (Nat × SlotPat) → GuardedPredIr
  | [] => .alwaysTrue
  | (idx, sp) :: rest =>
    match sp with
    | .wild => lowerSlotPatChecks rest
    | .bind => lowerSlotPatChecks rest
    | .eqInt n =>
      .guard
        [ .loadSlot regTmp1 regPay idx
        , .constI64 regTmp2 n
        , .cmpEq regPred regTmp1 regTmp2 ]
        regPred
        (lowerSlotPatChecks rest)
    | .eqBool b =>
      .guard
        [ .loadSlot regTmp1 regPay idx
        , .constI64 regTmp2 (if b then 1 else 0)
        , .cmpEq regPred regTmp1 regTmp2 ]
        regPred
        (lowerSlotPatChecks rest)

/-- Lower sequential list element patterns `0, 1, ..., k-1` (guarded by prior tag & length checks). -/
def lowerListElemChecks (idx : Nat) : List SlotPat → GuardedPredIr
  | [] => .alwaysTrue
  | sp :: rest =>
    match sp with
    | .wild => lowerListElemChecks (idx + 1) rest
    | .bind => lowerListElemChecks (idx + 1) rest
    | .eqInt n =>
      .guard
        [ .loadSlot regTmp1 regPay idx
        , .constI64 regTmp2 n
        , .cmpEq regPred regTmp1 regTmp2 ]
        regPred
        (lowerListElemChecks (idx + 1) rest)
    | .eqBool b =>
      .guard
        [ .loadSlot regTmp1 regPay idx
        , .constI64 regTmp2 (if b then 1 else 0)
        , .cmpEq regPred regTmp1 regTmp2 ]
        regPred
        (lowerListElemChecks (idx + 1) rest)

/-- v19b Checked Union Pattern Predicate Lowering (`emit_pat_test_deep` + `guard_tagged_sub`
    + `open_guard` / `close_guard_join` in `lower_pat_deep.zed` & `lower_pat_bind.zed`).
    Crucially:
    1. Every heap dereference (`strEqLit`, `loadSlot`, `loadArrLen`) is STRICTLY dominated
       by a `guard` verifying `regTag == expectedTag`!
    2. Every array element `loadSlot` is additionally dominated by a `guard` verifying
       `len == k` (or `len >= k` for `..rest`)!
    3. Zero `loadTag` instructions are ever emitted — every test reuses `regTag`! -/
def lowerPatTest (s : UnionSchema) : Pat → GuardedPredIr
  | .wild => .alwaysTrue
  | .var  => .alwaysTrue
  | .intLit n =>
    .guard
      [ .constTag regTmp1 (expectedNonAtomTag s .kInt)
      , .cmpEq regPred regTag regTmp1 ]
      regPred
      (.straight [ .constI64 regTmp2 n, .cmpEq regPred regPay regTmp2 ] regPred)
  | .boolLit b =>
    .guard
      [ .constTag regTmp1 (expectedNonAtomTag s .kBool)
      , .cmpEq regPred regTag regTmp1 ]
      regPred
      (.straight [ .constI64 regTmp2 (if b then 1 else 0), .cmpEq regPred regPay regTmp2 ] regPred)
  | .strLit sid =>
    .guard
      [ .constTag regTmp1 (expectedNonAtomTag s .kStr)
      , .cmpEq regPred regTag regTmp1 ]
      regPred
      (.straight [ .strEqLit regPred regPay sid ] regPred)
  | .atom a sps =>
    if allSlotPatsTrivial sps then
      .straight [ .constTag regTmp1 (atomTagId a), .cmpEq regPred regTag regTmp1 ] regPred
    else
      .guard
        [ .constTag regTmp1 (atomTagId a)
        , .cmpEq regPred regTag regTmp1 ]
        regPred
        (lowerSlotPatChecks sps)
  | .tuple ar sps =>
    if allSlotPatsTrivial sps then
      .straight [ .constTag regTmp1 (expectedNonAtomTag s (.kTuple ar)), .cmpEq regPred regTag regTmp1 ] regPred
    else
      .guard
        [ .constTag regTmp1 (expectedNonAtomTag s (.kTuple ar))
        , .cmpEq regPred regTag regTmp1 ]
        regPred
        (lowerSlotPatChecks sps)
  | .ctor sid _ar fps =>
    if allSlotPatsTrivial fps then
      .straight [ .constTag regTmp1 (expectedNonAtomTag s (.kStruct sid)), .cmpEq regPred regTag regTmp1 ] regPred
    else
      .guard
        [ .constTag regTmp1 (expectedNonAtomTag s (.kStruct sid))
        , .cmpEq regPred regTag regTmp1 ]
        regPred
        (lowerSlotPatChecks fps)
  | .listPat eps hasRest =>
    let lenCmp := if hasRest then IrInstr.cmpGe regPred regTmp1 regTmp2
                  else IrInstr.cmpEq regPred regTmp1 regTmp2
    .guard
      [ .constTag regTmp1 (expectedNonAtomTag s .kArray)
      , .cmpEq regPred regTag regTmp1 ]
      regPred
      (.guard
        [ .loadArrLen regTmp1 regPay
        , .constI64 regTmp2 (Int.ofNat eps.length)
        , lenCmp ]
        regPred
        (lowerListElemChecks 0 eps))
  | .orAtom atoms =>
    lowerOrAtomChain atoms

/-- Static typing & layout discipline enforced by stage1 typecheck before lowering a
    pattern against `UnionSchema s`:
    1. Any scalar-literal or refutable compound pattern corresponds to a schema member in `s`
       (so tag equality implies the exact `PayloadShape`);
    2. Every slot pattern index is strictly within the variant's static arity;
    3. Slot words tested by `eqInt` / `eqBool` have matching scalar representation. -/
def SlotsTypedFor (slots : List Word) (sps : List (Nat × SlotPat)) : Prop :=
  ∀ p ∈ sps,
    p.1 < slots.length ∧
    match p.2 with
    | .eqInt _  => ∃ n, slots[p.1]? = some (.intVal n)
    | .eqBool _ => ∃ b, slots[p.1]? = some (.boolVal b)
    | _         => True

def ListElemsTypedFor (elems : List Word) (idx : Nat) : List SlotPat → Prop
  | [] => True
  | sp :: rest =>
    (match sp with
     | .eqInt _  => ∃ n, elems[idx]? = some (.intVal n)
     | .eqBool _ => ∃ b, elems[idx]? = some (.boolVal b)
     | _         => True) ∧
    ListElemsTypedFor elems (idx + 1) rest

/-- Static schema-typing judgment for a pattern `p` against union schema `s` and heap `h`. -/
def PatTypedForSchema (s : UnionSchema) (h : Heap) : Pat → Prop
  | .wild => True
  | .var  => True
  | .intLit _ => .nonAtom .kInt .scalarInt ∈ s
  | .boolLit _ => .nonAtom .kBool .scalarBool ∈ s
  | .strLit _ => .nonAtom .kStr .strPtr ∈ s
  | .atom a sps =>
    allSlotPatsTrivial sps = true ∨
    (∃ ar, .atomPayload a (.atomBoxPtr ar) ∈ s ∧
      (∀ p xs, h.lookup p = some (.atomBox xs) → xs.length = ar → SlotsTypedFor xs sps))
  | .tuple ar sps =>
    allSlotPatsTrivial sps = true ∨
    (.nonAtom (.kTuple ar) (.tuplePtr ar) ∈ s ∧
      (∀ p xs, h.lookup p = some (.tupleObj xs) → xs.length = ar → SlotsTypedFor xs sps))
  | .ctor sid ar fps =>
    allSlotPatsTrivial fps = true ∨
    (.nonAtom (.kStruct sid) (.structPtr sid ar) ∈ s ∧
      (∀ p xs, h.lookup p = some (.structObj sid xs) → xs.length = ar → SlotsTypedFor xs fps))
  | .listPat eps hasRest =>
    .nonAtom .kArray .arrayPtr ∈ s ∧
    (∀ p elems, h.lookup p = some (.arrayObj elems) →
      (if hasRest then elems.length ≥ eps.length else elems.length = eps.length) →
      ListElemsTypedFor elems 0 eps)
  | .orAtom _ => True

theorem lowerSlotPatChecks_noTagLoads (sps : List (Nat × SlotPat)) :
    (lowerSlotPatChecks sps).noTagLoads := by
  induction sps with
  | nil => trivial
  | cons hd rest ih =>
    rcases hd with ⟨idx, sp⟩
    cases sp with
    | wild => exact ih
    | bind => exact ih
    | eqInt n =>
      constructor
      · intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> rfl
      · exact ih
    | eqBool b =>
      constructor
      · intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> rfl
      · exact ih

theorem lowerListElemChecks_noTagLoads (idx : Nat) (eps : List SlotPat) :
    (lowerListElemChecks idx eps).noTagLoads := by
  induction eps generalizing idx with
  | nil => trivial
  | cons sp rest ih =>
    cases sp with
    | wild => exact ih (idx + 1)
    | bind => exact ih (idx + 1)
    | eqInt n =>
      constructor
      · intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> rfl
      · exact ih (idx + 1)
    | eqBool b =>
      constructor
      · intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> rfl
      · exact ih (idx + 1)

/-- Theorem: `lowerPatTest` NEVER emits any `loadTag` instruction! -/
theorem lowerPatTest_noTagLoads (s : UnionSchema) (p : Pat) :
    (lowerPatTest s p).noTagLoads := by
  cases p with
  | wild => trivial
  | var => trivial
  | intLit n =>
    constructor
    · intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl
    · intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl
  | boolLit b =>
    constructor
    · intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl
    · intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl
  | strLit sid =>
    constructor
    · intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl
    · intro i hi; simp at hi; rcases hi with rfl; rfl
  | atom a sps =>
    dsimp only [lowerPatTest]
    split
    · intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl
    · constructor
      · intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl
      · exact lowerSlotPatChecks_noTagLoads sps
  | tuple ar sps =>
    dsimp only [lowerPatTest]
    split
    · intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl
    · constructor
      · intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl
      · exact lowerSlotPatChecks_noTagLoads sps
  | ctor sid ar fps =>
    dsimp only [lowerPatTest]
    split
    · intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl
    · constructor
      · intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl
      · exact lowerSlotPatChecks_noTagLoads fps
  | listPat eps hasRest =>
    unfold lowerPatTest
    constructor
    · intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl
    · constructor
      · intro i hi; simp at hi
        rcases hi with rfl | rfl | rfl
        · rfl
        · rfl
        · cases hasRest <;> rfl
      · exact lowerListElemChecks_noTagLoads 0 eps
  | orAtom atoms =>
    exact lowerOrAtomChain_noTagLoads atoms

theorem lowerSlotPatChecks_preservesReg (sps : List (Nat × SlotPat)) {r : Reg}
    (h1 : r ≠ regTmp1) (h2 : r ≠ regTmp2) (h3 : r ≠ regPred) :
    (lowerSlotPatChecks sps).preservesReg r := by
  induction sps with
  | nil => trivial
  | cons hd rest ih =>
    rcases hd with ⟨idx, sp⟩
    cases sp with
    | wild => exact ih
    | bind => exact ih
    | eqInt n =>
      constructor
      · intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> simp [IrInstr.dst, h1, h2, h3]
      · exact ih
    | eqBool b =>
      constructor
      · intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> simp [IrInstr.dst, h1, h2, h3]
      · exact ih

theorem lowerListElemChecks_preservesReg (idx : Nat) (eps : List SlotPat) {r : Reg}
    (h1 : r ≠ regTmp1) (h2 : r ≠ regTmp2) (h3 : r ≠ regPred) :
    (lowerListElemChecks idx eps).preservesReg r := by
  induction eps generalizing idx with
  | nil => trivial
  | cons sp rest ih =>
    cases sp with
    | wild => exact ih (idx + 1)
    | bind => exact ih (idx + 1)
    | eqInt n =>
      constructor
      · intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> simp [IrInstr.dst, h1, h2, h3]
      · exact ih (idx + 1)
    | eqBool b =>
      constructor
      · intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> simp [IrInstr.dst, h1, h2, h3]
      · exact ih (idx + 1)

/-- Theorem: `lowerPatTest` NEVER overwrites `regTag` or `regPay`! -/
theorem lowerPatTest_preservesReg (s : UnionSchema) (p : Pat) {r : Reg}
    (h1 : r ≠ regTmp1) (h2 : r ≠ regTmp2) (h3 : r ≠ regPred) :
    (lowerPatTest s p).preservesReg r := by
  cases p with
  | wild => trivial
  | var => trivial
  | intLit n =>
    constructor
    · intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [IrInstr.dst, h1, h3]
    · intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [IrInstr.dst, h2, h3]
  | boolLit b =>
    constructor
    · intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [IrInstr.dst, h1, h3]
    · intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [IrInstr.dst, h2, h3]
  | strLit sid =>
    constructor
    · intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [IrInstr.dst, h1, h3]
    · intro i hi; simp at hi; rcases hi with rfl; simp [IrInstr.dst, h3]
  | atom a sps =>
    dsimp only [lowerPatTest]
    split
    · intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [IrInstr.dst, h1, h3]
    · constructor
      · intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [IrInstr.dst, h1, h3]
      · exact lowerSlotPatChecks_preservesReg sps h1 h2 h3
  | tuple ar sps =>
    dsimp only [lowerPatTest]
    split
    · intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [IrInstr.dst, h1, h3]
    · constructor
      · intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [IrInstr.dst, h1, h3]
      · exact lowerSlotPatChecks_preservesReg sps h1 h2 h3
  | ctor sid ar fps =>
    dsimp only [lowerPatTest]
    split
    · intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [IrInstr.dst, h1, h3]
    · constructor
      · intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [IrInstr.dst, h1, h3]
      · exact lowerSlotPatChecks_preservesReg fps h1 h2 h3
  | listPat eps hasRest =>
    unfold lowerPatTest
    constructor
    · intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [IrInstr.dst, h1, h3]
    · constructor
      · intro i hi; simp at hi
        rcases hi with rfl | rfl | rfl
        · simp [IrInstr.dst, h1]
        · simp [IrInstr.dst, h2]
        · cases hasRest <;> simp [IrInstr.dst, h3]
      · exact lowerListElemChecks_preservesReg 0 eps h1 h2 h3
  | orAtom atoms =>
    exact lowerOrAtomChain_preservesReg atoms h1 h3

/-- Helper lemma: executing `lowerSlotPatChecks` against a verified non-null slot-bearing
    heap object never faults and returns exact `evalSlotPats slots sps`. -/
theorem lowerSlotPatChecks_sound (h : Heap) (env : RegEnv) (a : Addr) (obj : HeapObj)
    (slots : List Word) (sps : List (Nat × SlotPat))
    (hpay : env regPay = .ptr a) (hne : a ≠ nullAddr)
    (hlookup : h.lookup a = some obj) (hslots : obj.slots? = some slots)
    (htyped : SlotsTypedFor slots sps) :
    ∃ env' st,
      execGuardedPred h env (lowerSlotPatChecks sps) = .ok (evalSlotPats slots sps, env') st ∧
      st.tagLoads = 0 ∧
      env' regTag = env regTag ∧
      env' regPay = .ptr a := by
  induction sps generalizing env with
  | nil =>
    exact ⟨env, {}, rfl, rfl, rfl, hpay⟩
  | cons hd rest ih =>
    rcases hd with ⟨idx, sp⟩
    have hhd := htyped (idx, sp) (by simp)
    have hrest : SlotsTypedFor slots rest := fun q hq => htyped q (List.mem_cons_of_mem _ hq)
    rcases hhd with ⟨hidx_lt, hsp_ty⟩
    have hget : ∃ w, slots[idx]? = some w := ⟨slots[idx], getElem?_pos slots idx hidx_lt⟩
    rcases hget with ⟨w, hw⟩
    have hne_beq : (a == nullAddr) = false := by simp [beq_eq_false_iff_ne, hne]
    cases sp with
    | wild =>
      simp only [lowerSlotPatChecks, evalSlotPats, hw, evalSlotPat, Bool.true_and]
      exact ih env hpay hrest
    | bind =>
      simp only [lowerSlotPatChecks, evalSlotPats, hw, evalSlotPat, Bool.true_and]
      exact ih env hpay hrest
    | eqInt n =>
      rcases hsp_ty with ⟨k, hk⟩
      rw [hw] at hk; injection hk with hwk; subst hwk
      let env1 := setReg (setReg (setReg env regTmp1 (.intVal k)) regTmp2 (.intVal n))
                    regPred (.boolVal (k == n))
      have hex1 : execInstrs h env
          [ .loadSlot regTmp1 regPay idx
          , .constI64 regTmp2 n
          , .cmpEq regPred regTmp1 regTmp2 ] = .ok env1 { slotLoads := 1, cmpOps := 1 } := by
        simp [execInstrs, execInstr, hpay, Word.asPtr, hne_beq, hlookup, hslots, hw,
              setReg, regTmp1, regTmp2, regPred, Word.toInt, ExecStats.add, env1]
      have hpay1 : env1 regPay = .ptr a := by
        simp only [env1]
        rw [setReg_ne _ _ _ _ (by decide), setReg_ne _ _ _ _ (by decide), setReg_ne _ _ _ _ (by decide)]
        exact hpay
      have htag1 : env1 regTag = env regTag := by
        simp [env1, setReg, regTag, regTmp1, regTmp2, regPred]
      simp only [lowerSlotPatChecks, evalSlotPats, hw, evalSlotPat]
      by_cases heq : (k == n) = true
      · simp only [heq, Bool.true_and]
        rcases ih env1 hpay1 hrest with ⟨env2, st2, hex2, htl2, htag2, hpay2⟩
        refine ⟨env2, ExecStats.add { slotLoads := 1, cmpOps := 1 } st2, ?_, ?_, htag2.trans htag1, hpay2⟩
        · rw [execGuardedPred_guard_taken hex1 (by simp [env1, setReg_eq, Word.toInt, heq])]
          rw [hex2]
        · simp [ExecStats.add, htl2]
      · have hfalse : (k == n) = false := by cases h : (k == n) <;> simp_all
        simp only [hfalse, Bool.false_and]
        refine ⟨env1, { slotLoads := 1, cmpOps := 1 }, ?_, rfl, htag1, hpay1⟩
        exact execGuardedPred_guard_short_circuit hex1 (by simp [env1, setReg_eq, Word.toInt, hfalse])
    | eqBool b =>
      rcases hsp_ty with ⟨c, hc⟩
      rw [hw] at hc; injection hc with hwc; subst hwc
      let bInt : Int := if b then 1 else 0
      let cInt : Int := if c then 1 else 0
      have hcmp_eq : (cInt == bInt) = (c == b) := by
        cases c <;> cases b <;> rfl
      let env1 := setReg (setReg (setReg env regTmp1 (.boolVal c)) regTmp2 (.intVal bInt))
                    regPred (.boolVal (c == b))
      have hex1 : execInstrs h env
          [ .loadSlot regTmp1 regPay idx
          , .constI64 regTmp2 bInt
          , .cmpEq regPred regTmp1 regTmp2 ] = .ok env1 { slotLoads := 1, cmpOps := 1 } := by
        simp [execInstrs, execInstr, hpay, Word.asPtr, hne_beq, hlookup, hslots, hw,
              setReg, regTmp1, regTmp2, regPred, Word.toInt, ExecStats.add, env1, bInt, cInt, hcmp_eq]
      have hpay1 : env1 regPay = .ptr a := by
        simp only [env1]
        rw [setReg_ne _ _ _ _ (by decide), setReg_ne _ _ _ _ (by decide), setReg_ne _ _ _ _ (by decide)]
        exact hpay
      have htag1 : env1 regTag = env regTag := by
        simp [env1, setReg, regTag, regTmp1, regTmp2, regPred]
      simp only [lowerSlotPatChecks, evalSlotPats, hw, evalSlotPat]
      by_cases heq : (c == b) = true
      · simp only [heq, Bool.true_and]
        rcases ih env1 hpay1 hrest with ⟨env2, st2, hex2, htl2, htag2, hpay2⟩
        refine ⟨env2, ExecStats.add { slotLoads := 1, cmpOps := 1 } st2, ?_, ?_, htag2.trans htag1, hpay2⟩
        · rw [execGuardedPred_guard_taken hex1 (by simp [env1, setReg_eq, Word.toInt, heq])]
          rw [hex2]
        · simp [ExecStats.add, htl2]
      · have hfalse : (c == b) = false := by cases h : (c == b) <;> simp_all
        simp only [hfalse, Bool.false_and]
        refine ⟨env1, { slotLoads := 1, cmpOps := 1 }, ?_, rfl, htag1, hpay1⟩
        exact execGuardedPred_guard_short_circuit hex1 (by simp [env1, setReg_eq, Word.toInt, hfalse])

/-- Helper lemma: executing `lowerListElemChecks` against a verified non-null `arrayObj`
    whose length is at least `idx + eps.length` never faults and returns exact
    `evalListElemPats elems idx eps`. -/
theorem lowerListElemChecks_sound (h : Heap) (env : RegEnv) (a : Addr) (elems : List Word)
    (idx : Nat) (eps : List SlotPat)
    (hpay : env regPay = .ptr a) (hne : a ≠ nullAddr)
    (hlookup : h.lookup a = some (.arrayObj elems))
    (hlen : idx + eps.length ≤ elems.length)
    (htyped : ListElemsTypedFor elems idx eps) :
    ∃ env' st,
      execGuardedPred h env (lowerListElemChecks idx eps) = .ok (evalListElemPats elems idx eps, env') st ∧
      st.tagLoads = 0 ∧
      env' regTag = env regTag ∧
      env' regPay = .ptr a := by
  induction eps generalizing env idx with
  | nil =>
    exact ⟨env, {}, rfl, rfl, rfl, hpay⟩
  | cons sp rest ih =>
    rcases htyped with ⟨hsp_ty, hrest_ty⟩
    have hidx_lt : idx < elems.length := by simp at hlen; omega
    have hlen' : (idx + 1) + rest.length ≤ elems.length := by simp at hlen; omega
    have hget : ∃ w, elems[idx]? = some w := ⟨elems[idx], getElem?_pos elems idx hidx_lt⟩
    rcases hget with ⟨w, hw⟩
    have hne_beq : (a == nullAddr) = false := by simp [beq_eq_false_iff_ne, hne]
    cases sp with
    | wild =>
      simp only [lowerListElemChecks, evalListElemPats, hw, evalSlotPat, Bool.true_and]
      exact ih env (idx + 1) hpay hlen' hrest_ty
    | bind =>
      simp only [lowerListElemChecks, evalListElemPats, hw, evalSlotPat, Bool.true_and]
      exact ih env (idx + 1) hpay hlen' hrest_ty
    | eqInt n =>
      rcases hsp_ty with ⟨k, hk⟩
      rw [hw] at hk; injection hk with hwk; subst hwk
      let env1 := setReg (setReg (setReg env regTmp1 (.intVal k)) regTmp2 (.intVal n))
                    regPred (.boolVal (k == n))
      have hex1 : execInstrs h env
          [ .loadSlot regTmp1 regPay idx
          , .constI64 regTmp2 n
          , .cmpEq regPred regTmp1 regTmp2 ] = .ok env1 { slotLoads := 1, cmpOps := 1 } := by
        simp [execInstrs, execInstr, hpay, Word.asPtr, hne_beq, hlookup, HeapObj.slots?, hw,
              setReg, regTmp1, regTmp2, regPred, Word.toInt, ExecStats.add, env1]
      have hpay1 : env1 regPay = .ptr a := by
        simp only [env1]
        rw [setReg_ne _ _ _ _ (by decide), setReg_ne _ _ _ _ (by decide), setReg_ne _ _ _ _ (by decide)]
        exact hpay
      have htag1 : env1 regTag = env regTag := by
        simp [env1, setReg, regTag, regTmp1, regTmp2, regPred]
      simp only [lowerListElemChecks, evalListElemPats, hw, evalSlotPat]
      by_cases heq : (k == n) = true
      · simp only [heq, Bool.true_and]
        rcases ih env1 (idx + 1) hpay1 hlen' hrest_ty with ⟨env2, st2, hex2, htl2, htag2, hpay2⟩
        refine ⟨env2, ExecStats.add { slotLoads := 1, cmpOps := 1 } st2, ?_, ?_, htag2.trans htag1, hpay2⟩
        · rw [execGuardedPred_guard_taken hex1 (by simp [env1, setReg_eq, Word.toInt, heq])]
          rw [hex2]
        · simp [ExecStats.add, htl2]
      · have hfalse : (k == n) = false := by cases h : (k == n) <;> simp_all
        simp only [hfalse, Bool.false_and]
        refine ⟨env1, { slotLoads := 1, cmpOps := 1 }, ?_, rfl, htag1, hpay1⟩
        exact execGuardedPred_guard_short_circuit hex1 (by simp [env1, setReg_eq, Word.toInt, hfalse])
    | eqBool b =>
      rcases hsp_ty with ⟨c, hc⟩
      rw [hw] at hc; injection hc with hwc; subst hwc
      let bInt : Int := if b then 1 else 0
      let cInt : Int := if c then 1 else 0
      have hcmp_eq : (cInt == bInt) = (c == b) := by cases c <;> cases b <;> rfl
      let env1 := setReg (setReg (setReg env regTmp1 (.boolVal c)) regTmp2 (.intVal bInt))
                    regPred (.boolVal (c == b))
      have hex1 : execInstrs h env
          [ .loadSlot regTmp1 regPay idx
          , .constI64 regTmp2 bInt
          , .cmpEq regPred regTmp1 regTmp2 ] = .ok env1 { slotLoads := 1, cmpOps := 1 } := by
        simp [execInstrs, execInstr, hpay, Word.asPtr, hne_beq, hlookup, HeapObj.slots?, hw,
              setReg, regTmp1, regTmp2, regPred, Word.toInt, ExecStats.add, env1, bInt, cInt, hcmp_eq]
      have hpay1 : env1 regPay = .ptr a := by
        simp only [env1]
        rw [setReg_ne _ _ _ _ (by decide), setReg_ne _ _ _ _ (by decide), setReg_ne _ _ _ _ (by decide)]
        exact hpay
      have htag1 : env1 regTag = env regTag := by
        simp [env1, setReg, regTag, regTmp1, regTmp2, regPred]
      simp only [lowerListElemChecks, evalListElemPats, hw, evalSlotPat]
      by_cases heq : (c == b) = true
      · simp only [heq, Bool.true_and]
        rcases ih env1 (idx + 1) hpay1 hlen' hrest_ty with ⟨env2, st2, hex2, htl2, htag2, hpay2⟩
        refine ⟨env2, ExecStats.add { slotLoads := 1, cmpOps := 1 } st2, ?_, ?_, htag2.trans htag1, hpay2⟩
        · rw [execGuardedPred_guard_taken hex1 (by simp [env1, setReg_eq, Word.toInt, heq])]
          rw [hex2]
        · simp [ExecStats.add, htl2]
      · have hfalse : (c == b) = false := by cases h : (c == b) <;> simp_all
        simp only [hfalse, Bool.false_and]
        refine ⟨env1, { slotLoads := 1, cmpOps := 1 }, ?_, rfl, htag1, hpay1⟩
        exact execGuardedPred_guard_short_circuit hex1 (by simp [env1, setReg_eq, Word.toInt, hfalse])

/-- MAIN CHECKED-DEREF & ZERO-NULL-DEREF PATTERN SOUNDNESS THEOREM:
    For ANY well-formed tagged union `tv` (`TaggedUnionWF s h tv`) and any schema-typed
    pattern `p` (`PatTypedForSchema s h p`), executing `lowerPatTest s p` with `regTag = tv.tag`
    and `regPay = tv.payload`:
    (1) NEVER faults (ZERO `nullDeref`, ZERO `oobDeref`, ZERO `kindMismatch`);
    (2) Returns the EXACT boolean result `patMatches s h tv p`;
    (3) Performs ZERO tag loads (`st.tagLoads = 0`);
    (4) Preserves `regTag` and `regPay` for subsequent arms! -/
theorem lowerPatTest_sound_and_null_safe
    (s : UnionSchema) (h : Heap) (tv : TaggedVal) (p : Pat) (env : RegEnv)
    (hwf : TaggedUnionWF s h tv)
    (htyped : PatTypedForSchema s h p)
    (htag : env regTag = .tagVal tv.tag)
    (hpay : env regPay = tv.payload) :
    ∃ env' st,
      execGuardedPred h env (lowerPatTest s p) = .ok (patMatches s h tv p, env') st ∧
      st.tagLoads = 0 ∧
      env' regTag = .tagVal tv.tag ∧
      env' regPay = tv.payload := by
  cases p with
  | wild =>
    exact ⟨env, {}, rfl, rfl, htag, hpay⟩
  | var =>
    exact ⟨env, {}, rfl, rfl, htag, hpay⟩
  | intLit n =>
    rcases exec_tag_cmp_exact h env tv.tag (expectedNonAtomTag s .kInt) htag with
      ⟨env1, st1, hex1, hpred1, htl1, htag1, hpay1⟩
    have hpay1' : env1 regPay = tv.payload := hpay1.trans hpay
    by_cases heq : tv.tag = expectedNonAtomTag s .kInt
    · have hbeq : (tv.tag == expectedNonAtomTag s .kInt) = true := by simp [heq]
      have hsh : PayloadMatchesShape h tv.payload .scalarInt :=
        taggedUnionWF_tag_implies_shape hwf htyped heq
      rcases hsh with ⟨k, hk⟩
      let env2 := setReg (setReg env1 regTmp2 (.intVal n)) regPred (.boolVal (k == n))
      have hpay_s : setReg env1 regTmp2 (.intVal n) regPay = .intVal k := by
        rw [setReg_ne _ _ _ _ (by decide), hpay1', hk]
      have htmp_s : setReg env1 regTmp2 (.intVal n) regTmp2 = .intVal n := setReg_eq _ _ _
      have hex2 : execInstrs h env1 [.constI64 regTmp2 n, .cmpEq regPred regPay regTmp2] =
          .ok env2 { cmpOps := 1 } := by
        simp only [execInstrs, execInstr, hpay_s, htmp_s, Word.toInt, ExecStats.add, Nat.zero_add, env2]
      refine ⟨env2, ExecStats.add st1 { cmpOps := 1 }, ?_, ?_, ?_, ?_⟩
      · simp only [lowerPatTest, patMatches, hbeq, Bool.true_and, hk]
        rw [execGuardedPred_guard_taken hex1 (by rw [hpred1, hbeq]; decide)]
        simp only [execGuardedPred, hex2]
        simp only [env2, setReg_eq, Word.toInt]
        cases (k == n) <;> rfl
      · simp [ExecStats.add, htl1]
      · simp only [env2]; rw [setReg_ne _ _ _ _ (by decide), setReg_ne _ _ _ _ (by decide)]; exact htag1
      · simp only [env2]; rw [setReg_ne _ _ _ _ (by decide), setReg_ne _ _ _ _ (by decide)]; exact hpay1'
    · have hbeq : (tv.tag == expectedNonAtomTag s .kInt) = false := by
        simp [beq_eq_false_iff_ne, heq]
      refine ⟨env1, st1, ?_, htl1, htag1, hpay1'⟩
      simp only [lowerPatTest, patMatches, hbeq, Bool.false_and]
      exact execGuardedPred_guard_short_circuit hex1 (by rw [hpred1, hbeq]; rfl)
  | boolLit b =>
    rcases exec_tag_cmp_exact h env tv.tag (expectedNonAtomTag s .kBool) htag with
      ⟨env1, st1, hex1, hpred1, htl1, htag1, hpay1⟩
    have hpay1' : env1 regPay = tv.payload := hpay1.trans hpay
    by_cases heq : tv.tag = expectedNonAtomTag s .kBool
    · have hbeq : (tv.tag == expectedNonAtomTag s .kBool) = true := by simp [heq]
      have hsh : PayloadMatchesShape h tv.payload .scalarBool :=
        taggedUnionWF_tag_implies_shape hwf htyped heq
      rcases hsh with ⟨c, hc⟩
      let bInt : Int := if b then 1 else 0
      let cInt : Int := if c then 1 else 0
      have hcmp_eq : (cInt == bInt) = (c == b) := by cases c <;> cases b <;> rfl
      let env2 := setReg (setReg env1 regTmp2 (.intVal bInt)) regPred (.boolVal (c == b))
      have hpay_s : setReg env1 regTmp2 (.intVal bInt) regPay = .boolVal c := by
        rw [setReg_ne _ _ _ _ (by decide), hpay1', hc]
      have htmp_s : setReg env1 regTmp2 (.intVal bInt) regTmp2 = .intVal bInt := setReg_eq _ _ _
      have hex2 : execInstrs h env1 [.constI64 regTmp2 (if b then 1 else 0), .cmpEq regPred regPay regTmp2] =
          .ok env2 { cmpOps := 1 } := by
        change execInstrs h env1 [.constI64 regTmp2 bInt, .cmpEq regPred regPay regTmp2] =
          .ok env2 { cmpOps := 1 }
        simp only [execInstrs, execInstr, hpay_s, htmp_s, Word.toInt, ExecStats.add, Nat.zero_add, env2]
        have hce : ((if c = true then (1 : Int) else 0) == bInt) = (c == b) := hcmp_eq
        rw [hce]
      refine ⟨env2, ExecStats.add st1 { cmpOps := 1 }, ?_, ?_, ?_, ?_⟩
      · simp only [lowerPatTest, patMatches, hbeq, Bool.true_and, hc]
        rw [execGuardedPred_guard_taken hex1 (by rw [hpred1, hbeq]; decide)]
        simp only [execGuardedPred, hex2]
        simp only [env2, setReg_eq, Word.toInt]
        cases (c == b) <;> rfl
      · simp [ExecStats.add, htl1]
      · simp only [env2]; rw [setReg_ne _ _ _ _ (by decide), setReg_ne _ _ _ _ (by decide)]; exact htag1
      · simp only [env2]; rw [setReg_ne _ _ _ _ (by decide), setReg_ne _ _ _ _ (by decide)]; exact hpay1'
    · have hbeq : (tv.tag == expectedNonAtomTag s .kBool) = false := by
        simp [beq_eq_false_iff_ne, heq]
      refine ⟨env1, st1, ?_, htl1, htag1, hpay1'⟩
      simp only [lowerPatTest, patMatches, hbeq, Bool.false_and]
      exact execGuardedPred_guard_short_circuit hex1 (by rw [hpred1, hbeq]; rfl)
  | strLit sid =>
    rcases exec_tag_cmp_exact h env tv.tag (expectedNonAtomTag s .kStr) htag with
      ⟨env1, st1, hex1, hpred1, htl1, htag1, hpay1⟩
    have hpay1' : env1 regPay = tv.payload := hpay1.trans hpay
    by_cases heq : tv.tag = expectedNonAtomTag s .kStr
    · have hbeq : (tv.tag == expectedNonAtomTag s .kStr) = true := by simp [heq]
      rcases taggedUnionWF_str_nonNull hwf htyped heq with ⟨a, sid', hptr, hne, hlu⟩
      have hne_beq : (a == nullAddr) = false := by simp [beq_eq_false_iff_ne, hne]
      let env2 := setReg env1 regPred (.boolVal (sid' == sid))
      have hex2 : execInstrs h env1 [.strEqLit regPred regPay sid] =
          .ok env2 { slotLoads := 1, cmpOps := 1 } := by
        simp [execInstrs, execInstr, hpay1', hptr, Word.asPtr, hne_beq, hlu,
              ExecStats.add, env2]
      refine ⟨env2, ExecStats.add st1 { slotLoads := 1, cmpOps := 1 }, ?_, ?_, ?_, ?_⟩
      · simp only [lowerPatTest, patMatches, hbeq, Bool.true_and, hptr, hlu]
        rw [execGuardedPred_guard_taken hex1 (by rw [hpred1, hbeq]; decide)]
        simp only [execGuardedPred, hex2]
        simp only [env2, setReg_eq, Word.toInt]
        cases (sid' == sid) <;> rfl
      · simp [ExecStats.add, htl1]
      · simp only [env2]; rw [setReg_ne _ _ _ _ (by decide)]; exact htag1
      · simp only [env2]; rw [setReg_ne _ _ _ _ (by decide)]; exact hpay1'
    · have hbeq : (tv.tag == expectedNonAtomTag s .kStr) = false := by
        simp [beq_eq_false_iff_ne, heq]
      refine ⟨env1, st1, ?_, htl1, htag1, hpay1'⟩
      simp only [lowerPatTest, patMatches, hbeq, Bool.false_and]
      exact execGuardedPred_guard_short_circuit hex1 (by rw [hpred1, hbeq]; rfl)
  | atom a sps =>
    rcases exec_tag_cmp_exact h env tv.tag (atomTagId a) htag with
      ⟨env1, st1, hex1, hpred1, htl1, htag1, hpay1⟩
    have hpay1' : env1 regPay = tv.payload := hpay1.trans hpay
    cases htriv : allSlotPatsTrivial sps
    · -- Non-trivial atom payload: guarded deref!
      rcases htyped with htriv' | ⟨ar, hm, hst⟩
      · rw [htriv] at htriv'; cases htriv'
      · by_cases heq : tv.tag = atomTagId a
        · have hbeq : (tv.tag == atomTagId a) = true := by simp [heq]
          rcases taggedUnionWF_atomBox_nonNull hwf hm heq with ⟨p, xs, hptr, hne, hlu, hlen⟩
          have hpay1_ptr : env1 regPay = .ptr p := hpay1'.trans hptr
          rcases lowerSlotPatChecks_sound h env1 p (.atomBox xs) xs sps hpay1_ptr hne hlu rfl
              (hst p xs hlu hlen) with ⟨env2, st2, hex2, htl2, htag2, hpay2⟩
          refine ⟨env2, ExecStats.add st1 st2, ?_, ?_, htag2.trans htag1, hpay2.trans hptr.symm⟩
          · simp only [lowerPatTest, patMatches, htriv, Bool.false_eq_true, ↓reduceIte,
                       hbeq, Bool.true_and, hptr, hlu]
            rw [execGuardedPred_guard_taken hex1 (by rw [hpred1, hbeq]; decide)]
            rw [hex2]
          · simp [ExecStats.add, htl1, htl2]
        · have hbeq : (tv.tag == atomTagId a) = false := by simp [beq_eq_false_iff_ne, heq]
          refine ⟨env1, st1, ?_, htl1, htag1, hpay1'⟩
          simp only [lowerPatTest, patMatches, htriv, Bool.false_eq_true, ↓reduceIte,
                     hbeq, Bool.false_and]
          exact execGuardedPred_guard_short_circuit hex1 (by rw [hpred1, hbeq]; rfl)
    · -- Trivial atom payload: tag check only, zero deref!
      refine ⟨env1, st1, ?_, htl1, htag1, hpay1'⟩
      simp only [lowerPatTest, patMatches, htriv, ↓reduceIte, Bool.and_true, execGuardedPred, hex1, hpred1]
      cases (tv.tag == atomTagId a) <;> rfl
  | tuple ar sps =>
    rcases exec_tag_cmp_exact h env tv.tag (expectedNonAtomTag s (.kTuple ar)) htag with
      ⟨env1, st1, hex1, hpred1, htl1, htag1, hpay1⟩
    have hpay1' : env1 regPay = tv.payload := hpay1.trans hpay
    cases htriv : allSlotPatsTrivial sps
    · rcases htyped with htriv' | ⟨hm, hst⟩
      · rw [htriv] at htriv'; cases htriv'
      · by_cases heq : tv.tag = expectedNonAtomTag s (.kTuple ar)
        · have hbeq : (tv.tag == expectedNonAtomTag s (.kTuple ar)) = true := by simp [heq]
          rcases taggedUnionWF_tuple_nonNull hwf hm heq with ⟨p, xs, hptr, hne, hlu, hlen⟩
          have hpay1_ptr : env1 regPay = .ptr p := hpay1'.trans hptr
          rcases lowerSlotPatChecks_sound h env1 p (.tupleObj xs) xs sps hpay1_ptr hne hlu rfl
              (hst p xs hlu hlen) with ⟨env2, st2, hex2, htl2, htag2, hpay2⟩
          refine ⟨env2, ExecStats.add st1 st2, ?_, ?_, htag2.trans htag1, hpay2.trans hptr.symm⟩
          · simp only [lowerPatTest, patMatches, htriv, Bool.false_eq_true, ↓reduceIte,
                       hbeq, Bool.true_and, hptr, hlu]
            rw [execGuardedPred_guard_taken hex1 (by rw [hpred1, hbeq]; decide)]
            rw [hex2]
          · simp [ExecStats.add, htl1, htl2]
        · have hbeq : (tv.tag == expectedNonAtomTag s (.kTuple ar)) = false := by
            simp [beq_eq_false_iff_ne, heq]
          refine ⟨env1, st1, ?_, htl1, htag1, hpay1'⟩
          simp only [lowerPatTest, patMatches, htriv, Bool.false_eq_true, ↓reduceIte,
                     hbeq, Bool.false_and]
          exact execGuardedPred_guard_short_circuit hex1 (by rw [hpred1, hbeq]; rfl)
    · refine ⟨env1, st1, ?_, htl1, htag1, hpay1'⟩
      simp only [lowerPatTest, patMatches, htriv, ↓reduceIte, Bool.and_true, execGuardedPred, hex1, hpred1]
      cases (tv.tag == expectedNonAtomTag s (.kTuple ar)) <;> rfl
  | ctor sid ar fps =>
    rcases exec_tag_cmp_exact h env tv.tag (expectedNonAtomTag s (.kStruct sid)) htag with
      ⟨env1, st1, hex1, hpred1, htl1, htag1, hpay1⟩
    have hpay1' : env1 regPay = tv.payload := hpay1.trans hpay
    cases htriv : allSlotPatsTrivial fps
    · rcases htyped with htriv' | ⟨hm, hst⟩
      · rw [htriv] at htriv'; cases htriv'
      · by_cases heq : tv.tag = expectedNonAtomTag s (.kStruct sid)
        · have hbeq : (tv.tag == expectedNonAtomTag s (.kStruct sid)) = true := by simp [heq]
          rcases taggedUnionWF_struct_nonNull hwf hm heq with ⟨p, xs, hptr, hne, hlu, hlen⟩
          have hpay1_ptr : env1 regPay = .ptr p := hpay1'.trans hptr
          rcases lowerSlotPatChecks_sound h env1 p (.structObj sid xs) xs fps hpay1_ptr hne hlu rfl
              (hst p xs hlu hlen) with ⟨env2, st2, hex2, htl2, htag2, hpay2⟩
          refine ⟨env2, ExecStats.add st1 st2, ?_, ?_, htag2.trans htag1, hpay2.trans hptr.symm⟩
          · simp only [lowerPatTest, patMatches, htriv, Bool.false_eq_true, ↓reduceIte,
                       hbeq, Bool.true_and, hptr, hlu, beq_self_eq_true]
            rw [execGuardedPred_guard_taken hex1 (by rw [hpred1, hbeq]; decide)]
            rw [hex2]
          · simp [ExecStats.add, htl1, htl2]
        · have hbeq : (tv.tag == expectedNonAtomTag s (.kStruct sid)) = false := by
            simp [beq_eq_false_iff_ne, heq]
          refine ⟨env1, st1, ?_, htl1, htag1, hpay1'⟩
          simp only [lowerPatTest, patMatches, htriv, Bool.false_eq_true, ↓reduceIte,
                     hbeq, Bool.false_and]
          exact execGuardedPred_guard_short_circuit hex1 (by rw [hpred1, hbeq]; rfl)
    · refine ⟨env1, st1, ?_, htl1, htag1, hpay1'⟩
      simp only [lowerPatTest, patMatches, htriv, ↓reduceIte, Bool.and_true, execGuardedPred, hex1, hpred1]
      cases (tv.tag == expectedNonAtomTag s (.kStruct sid)) <;> rfl
  | listPat eps hasRest =>
    rcases htyped with ⟨hm, hlst⟩
    rcases exec_tag_cmp_exact h env tv.tag (expectedNonAtomTag s .kArray) htag with
      ⟨env1, st1, hex1, hpred1, htl1, htag1, hpay1⟩
    have hpay1' : env1 regPay = tv.payload := hpay1.trans hpay
    by_cases heq : tv.tag = expectedNonAtomTag s .kArray
    · have hbeq : (tv.tag == expectedNonAtomTag s .kArray) = true := by simp [heq]
      rcases taggedUnionWF_array_nonNull hwf hm heq with ⟨p, elems, hptr, hne, hlu⟩
      have hpay1_ptr : env1 regPay = .ptr p := hpay1'.trans hptr
      have hne_beq : (p == nullAddr) = false := by simp [beq_eq_false_iff_ne, hne]
      let lenOk : Bool := if hasRest then decide (elems.length ≥ eps.length)
                          else (elems.length == eps.length)
      let lenCmp := if hasRest then IrInstr.cmpGe regPred regTmp1 regTmp2
                    else IrInstr.cmpEq regPred regTmp1 regTmp2
      let env2 := setReg (setReg (setReg env1 regTmp1 (.intVal (Int.ofNat elems.length)))
                    regTmp2 (.intVal (Int.ofNat eps.length))) regPred (.boolVal lenOk)
      have hex2 : execInstrs h env1
          [ .loadArrLen regTmp1 regPay
          , .constI64 regTmp2 (Int.ofNat eps.length)
          , lenCmp ] = .ok env2 { slotLoads := 1, cmpOps := 1 } := by
        cases hasRest
        · simp [lenCmp, lenOk, execInstrs, execInstr, hpay1_ptr, Word.asPtr, hne_beq, hlu,
                setReg, regTmp1, regTmp2, regPred, Word.toInt, ExecStats.add, env2]
          by_cases hlen' : elems.length = eps.length
          · simp [hlen']
          · have h1 : ((elems.length : Int) == (eps.length : Int)) = false := by
              rw [beq_eq_false_iff_ne]; intro he; exact hlen' (Int.ofNat.inj he)
            have h2 : (elems.length == eps.length) = false := by
              rw [beq_eq_false_iff_ne]; exact hlen'
            rw [h1, h2]
        · simp [lenCmp, lenOk, execInstrs, execInstr, hpay1_ptr, Word.asPtr, hne_beq, hlu,
                setReg, regTmp1, regTmp2, regPred, Word.toInt, ExecStats.add, env2]
      have hpay2 : env2 regPay = .ptr p := by
        simp only [env2]
        rw [setReg_ne _ _ _ _ (by decide), setReg_ne _ _ _ _ (by decide), setReg_ne _ _ _ _ (by decide)]
        exact hpay1_ptr
      have htag2 : env2 regTag = .tagVal tv.tag := by
        simp only [env2]
        rw [setReg_ne _ _ _ _ (by decide), setReg_ne _ _ _ _ (by decide), setReg_ne _ _ _ _ (by decide)]
        exact htag1
      by_cases hlenok : lenOk = true
      · have hlen_prop : (if hasRest then elems.length ≥ eps.length else elems.length = eps.length) := by
          cases hasRest
          · simp [lenOk] at hlenok; exact hlenok
          · simp [lenOk] at hlenok; exact hlenok
        have hlen_ge : 0 + eps.length ≤ elems.length := by
          cases hasRest
          · simp at hlen_prop; omega
          · simp at hlen_prop; omega
        rcases lowerListElemChecks_sound h env2 p elems 0 eps hpay2 hne hlu hlen_ge
            (hlst p elems hlu hlen_prop) with ⟨env3, st3, hex3, htl3, htag3, hpay3⟩
        refine ⟨env3, ExecStats.add st1 (ExecStats.add { slotLoads := 1, cmpOps := 1 } st3),
                ?_, ?_, htag3.trans htag2, hpay3.trans hptr.symm⟩
        · have hdec : decide (if hasRest = true then elems.length ≥ eps.length else (elems.length == eps.length) = true) = true := by
            cases hasRest <;> simp [lenOk] at hlenok ⊢ <;> exact hlenok
          simp only [lowerPatTest, patMatches, hbeq, Bool.true_and, hptr, hlu, hdec]
          rw [execGuardedPred_guard_taken hex1 (by rw [hpred1, hbeq]; decide)]
          change (match execGuardedPred h env1
              (.guard [.loadArrLen regTmp1 regPay, .constI64 regTmp2 (Int.ofNat eps.length), lenCmp]
                      regPred (lowerListElemChecks 0 eps)) with
                 | StepOutcome.fault f => StepOutcome.fault f
                 | StepOutcome.ok (b, env2) st2 => StepOutcome.ok (b, env2) (st1.add st2)) = _
          rw [execGuardedPred_guard_taken hex2 (by simp [env2, setReg_eq, Word.toInt, hlenok])]
          rw [hex3]
        · simp [ExecStats.add, htl1, htl3]
      · have hlenfalse : lenOk = false := by cases h : lenOk <;> simp_all
        refine ⟨env2, ExecStats.add st1 { slotLoads := 1, cmpOps := 1 }, ?_, ?_, htag2, hpay2.trans hptr.symm⟩
        · have hdec : decide (if hasRest = true then elems.length ≥ eps.length else (elems.length == eps.length) = true) = false := by
            cases hasRest <;> simp [lenOk] at hlenfalse ⊢ <;> exact hlenfalse
          simp only [lowerPatTest, patMatches, hbeq, Bool.true_and, hptr, hlu, hdec, Bool.false_and]
          rw [execGuardedPred_guard_taken hex1 (by rw [hpred1, hbeq]; decide)]
          change (match execGuardedPred h env1
              (.guard [.loadArrLen regTmp1 regPay, .constI64 regTmp2 (Int.ofNat eps.length), lenCmp]
                      regPred (lowerListElemChecks 0 eps)) with
                 | StepOutcome.fault f => StepOutcome.fault f
                 | StepOutcome.ok (b, env2) st2 => StepOutcome.ok (b, env2) (st1.add st2)) = _
          rw [execGuardedPred_guard_short_circuit hex2 (by simp [env2, setReg_eq, Word.toInt, hlenfalse])]
        · simp [ExecStats.add, htl1]
    · have hbeq : (tv.tag == expectedNonAtomTag s .kArray) = false := by
        simp [beq_eq_false_iff_ne, heq]
      refine ⟨env1, st1, ?_, htl1, htag1, hpay1'⟩
      simp only [lowerPatTest, patMatches, hbeq, Bool.false_and]
      exact execGuardedPred_guard_short_circuit hex1 (by rw [hpred1, hbeq]; rfl)
  | orAtom atoms =>
    exact lowerOrAtomChain_sound h env tv atoms htag hpay

/-- Lowered v19b multi-arm match representation: each arm pairs its guarded predicate IR
    with its target `ArmId`. -/
abbrev LoweredMatchArms := List (GuardedPredIr × ArmId)

/-- Lower an entire list of `MatchArm`s against schema `s`, sharing `regTag` and `regPay`. -/
def lowerMatchArms (s : UnionSchema) (arms : List MatchArm) : LoweredMatchArms :=
  arms.map (fun arm => (lowerPatTest s arm.pat, arm.armId))

/-- Execute lowered match arms sequentially starting from an already-loaded `(regTag, regPay)`
    environment (shared across all arms). -/
def execLoweredArms (h : Heap) (env : RegEnv) : LoweredMatchArms → StepOutcome (Option ArmId)
  | [] => .ok none {}
  | (predIr, aid) :: rest =>
    match execGuardedPred h env predIr with
    | .fault f => .fault f
    | .ok (true, _) st1 => .ok (some aid) st1
    | .ok (false, env1) st1 =>
      match execLoweredArms h env1 rest with
      | .fault f => .fault f
      | .ok res st2 => .ok res (ExecStats.add st1 st2)

/-- Full v19b boxed-union match execution: hoists a SINGLE `loadTag` + `loadPayload`
    at match entry, then dispatches all arms reusing `regTag` and `regPay`! -/
def execV19bBoxedMatch (h : Heap) (env0 : RegEnv) (s : UnionSchema)
    (arms : List MatchArm) : StepOutcome (Option ArmId) :=
  match execInstrs h env0 [.loadTag regTag regBoxPtr, .loadPayload regPay regBoxPtr] with
  | .fault f => .fault f
  | .ok env1 stPrologue =>
    match execLoweredArms h env1 (lowerMatchArms s arms) with
    | .fault f => .fault f
    | .ok res stArms => .ok res (ExecStats.add stPrologue stArms)

/-- Unboxed `#tagged(tv, pv)` match execution: `regTag` and `regPay` are already in SSA
    registers, so ZERO tag loads are executed across all arms! -/
theorem execLoweredArms_sound_zero_tag_loads
    (s : UnionSchema) (h : Heap) (tv : TaggedVal) (arms : List MatchArm) (env : RegEnv)
    (hwf : TaggedUnionWF s h tv)
    (htyped : ∀ a ∈ arms, PatTypedForSchema s h a.pat)
    (htag : env regTag = .tagVal tv.tag)
    (hpay : env regPay = tv.payload) :
    ∃ st,
      execLoweredArms h env (lowerMatchArms s arms) = .ok (evalMatchDenot s h tv arms) st ∧
      st.tagLoads = 0 := by
  induction arms generalizing env with
  | nil =>
    exact ⟨{}, rfl, rfl⟩
  | cons arm rest ih =>
    have harm_ty : PatTypedForSchema s h arm.pat := htyped arm (by simp)
    have hrest_ty : ∀ a ∈ rest, PatTypedForSchema s h a.pat :=
      fun a ha => htyped a (List.mem_cons_of_mem arm ha)
    rcases lowerPatTest_sound_and_null_safe s h tv arm.pat env hwf harm_ty htag hpay with
      ⟨env1, st1, hex1, htl1, htag1, hpay1⟩
    simp only [lowerMatchArms, List.map_cons, execLoweredArms, evalMatchDenot]
    rw [hex1]
    cases hmatch : patMatches s h tv arm.pat
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases ih env1 hrest_ty htag1 hpay1 with ⟨st2, hex2, htl2⟩
      refine ⟨ExecStats.add st1 st2, ?_, ?_⟩
      · change (match execLoweredArms h env1 (lowerMatchArms s rest) with
                | StepOutcome.fault f => StepOutcome.fault f
                | StepOutcome.ok res st2 => StepOutcome.ok res (st1.add st2)) = _
        rw [hex2]
      · simp [ExecStats.add, htl1, htl2]
    · simp only [↓reduceIte]
      exact ⟨st1, rfl, htl1⟩

/-- END-TO-END v19b BOXED-UNION MATCH DISPATCH SOUNDNESS THEOREM:
    For ANY boxed tagged union (`BoxedUnionWF s h boxAddr tv`) and ANY `n`-arm match
    whose patterns are schema-typed:
    (1) `execV19bBoxedMatch` NEVER faults (ZERO null-pointer derefs, ZERO OOB derefs);
    (2) Returns the EXACT same `Option ArmId` as pure denotational `evalMatchDenot`;
    (3) Executes **EXACTLY 1** tag load (`st.tagLoads = 1`) regardless of arm count `n`! -/
theorem v19b_boxed_match_sound_single_tag_zero_null_deref
    (s : UnionSchema) (h : Heap) (boxAddr : Addr) (tv : TaggedVal)
    (arms : List MatchArm) (env0 : RegEnv)
    (hbwf : BoxedUnionWF s h boxAddr tv)
    (htyped : ∀ a ∈ arms, PatTypedForSchema s h a.pat)
    (hptr : env0 regBoxPtr = .ptr boxAddr) :
    ∃ st,
      execV19bBoxedMatch h env0 s arms = .ok (evalMatchDenot s h tv arms) st ∧
      st.tagLoads = 1 := by
  rcases hbwf with ⟨hne, hlu, hwf⟩
  have hne_beq : (boxAddr == nullAddr) = false := by simp [beq_eq_false_iff_ne, hne]
  let env1 := setReg (setReg env0 regTag (.tagVal tv.tag)) regPay tv.payload
  have hptr1 : setReg env0 regTag (.tagVal tv.tag) regBoxPtr = .ptr boxAddr := by
    rw [setReg_ne _ _ _ _ (by decide)]; exact hptr
  have hpro : execInstrs h env0 [.loadTag regTag regBoxPtr, .loadPayload regPay regBoxPtr] =
      .ok env1 { tagLoads := 1 } := by
    simp only [execInstrs, execInstr, hptr, hptr1, Word.asPtr, hne_beq, hlu,
               Bool.false_eq_true, ↓reduceIte, ExecStats.add, Nat.add_zero, env1]
  have htag1 : env1 regTag = .tagVal tv.tag := by
    simp [env1, setReg, regTag, regPay]
  have hpay1 : env1 regPay = tv.payload := by
    simp [env1, setReg, regPay]
  rcases execLoweredArms_sound_zero_tag_loads s h tv arms env1 hwf htyped htag1 hpay1 with
    ⟨stArms, hexArms, htlArms⟩
  refine ⟨ExecStats.add { tagLoads := 1 } stArms, ?_, ?_⟩
  · unfold execV19bBoxedMatch
    rw [hpro]
    dsimp only
    rw [hexArms]
  · simp [ExecStats.add, htlArms]


/-! ============================================================================
    Part 6: Constructive Negative-Control Counterexample Theorems
            (Proving Strict Necessity of Every Guard & Invariant)
    ============================================================================ -/

/-- Empty heap (maps every address including `0` to `none`). -/
def emptyHeap : Heap :=
  { objs := fun _ => none
  , nullEmpty := rfl }

/-- Helper to construct a register environment with initial `(boxPtr, tag, pay)` values. -/
def mkEnv (boxPtr tag pay : Word) : RegEnv :=
  setReg (setReg (setReg (fun _ => .null) regBoxPtr boxPtr) regTag tag) regPay pay

/-- Negative Control 1: Omitting `open_guard` before loading an atom payload slot
    crashes with `MemFault.nullDeref` on a bare atom `#none` (`payload = .null`),
    whereas v19b checked `lowerPatTest` short-circuits cleanly to `false` with 0 faults! -/
theorem neg_ctrl_1_unguarded_atom_payload_deref_null_fault :
    let s : UnionSchema := [.atomBare 0, .atomPayload 1 (.atomBoxPtr 2)]
    let tv : TaggedVal := { tag := atomTagId 0, payload := .null }
    let env := mkEnv .null (.tagVal tv.tag) tv.payload
    -- Unguarded slot load faults with `nullDeref`:
    execGuardedPred emptyHeap env (lowerSlotPatChecks [(0, .eqInt 42)]) = .fault .nullDeref ∧
    -- Checked v19b `lowerPatTest` short-circuits cleanly with zero faults:
    (∃ env' st, execGuardedPred emptyHeap env (lowerPatTest s (.atom 1 [(0, .eqInt 42)])) =
      .ok (false, env') st ∧ st.tagLoads = 0) := by
  exact ⟨rfl, _, _, rfl, rfl⟩

/-- Negative Control 2: Omitting `open_guard` before `s1_str_eq` (`strEqLit`) crashes
    with `MemFault.nullDeref` on a bare atom `#notFound` (`payload = .null`), whereas
    v19b checked `lowerPatTest` short-circuits cleanly to `false`! -/
theorem neg_ctrl_2_unguarded_str_eq_on_bare_atom_null_fault :
    let s : UnionSchema := [.atomBare 0, .nonAtom .kStr .strPtr]
    let tv : TaggedVal := { tag := atomTagId 0, payload := .null }
    let env := mkEnv .null (.tagVal tv.tag) tv.payload
    -- Unguarded `strEqLit` crashes with `nullDeref`:
    execGuardedPred emptyHeap env (.straight [.strEqLit regPred regPay 7] regPred) = .fault .nullDeref ∧
    -- Checked v19b `lowerPatTest` short-circuits cleanly:
    (∃ env' st, execGuardedPred emptyHeap env (lowerPatTest s (.strLit 7)) =
      .ok (false, env') st ∧ st.tagLoads = 0) := by
  exact ⟨rfl, _, _, rfl, rfl⟩

/-- Heap containing a 1-element array `[10]` at address 30. -/
def oneElemArrHeap : Heap :=
  { objs := fun a => if a == 30 then some (.arrayObj [.intVal 10]) else none
  , nullEmpty := rfl }

/-- Negative Control 3: Omitting the array length guard (`loadArrLen` + `cmpEq`/`cmpGe`)
    before loading list element 1 on a 1-element array crashes with `MemFault.oobDeref`,
    whereas v19b checked `lowerPatTest` short-circuits cleanly to `false`! -/
theorem neg_ctrl_3_unguarded_list_elem_deref_oob_fault :
    let s : UnionSchema := [.atomBare 0, .nonAtom .kArray .arrayPtr]
    let tv : TaggedVal := { tag := expectedNonAtomTag s .kArray, payload := .ptr 30 }
    let env := mkEnv .null (.tagVal tv.tag) tv.payload
    -- Unguarded element load at index 1 crashes with `oobDeref`:
    execGuardedPred oneElemArrHeap env (lowerListElemChecks 0 [.eqInt 10, .eqInt 20]) = .fault .oobDeref ∧
    -- Checked v19b `lowerPatTest` guards length first and returns `false` cleanly:
    (∃ env' st, execGuardedPred oneElemArrHeap env (lowerPatTest s (.listPat [.eqInt 10, .eqInt 20] false)) =
      .ok (false, env') st ∧ st.tagLoads = 0) := by
  exact ⟨rfl, _, _, rfl, rfl⟩

/-- Negative Control 4: In a multi-non-atom union (`Struct 3 | Tuple 2`), collapsing both
    non-atom variants to tag `0` causes a tag collision (violating `SchemaWF`), whereas
    `expectedNonAtomTag` assigns distinct positive tags `nonAtomTagId`! -/
theorem neg_ctrl_4_multi_non_atom_zero_tag_collision_unsound :
    let s : UnionSchema :=
      [.atomBare 0, .nonAtom (.kStruct 3) (.structPtr 3 2), .nonAtom (.kTuple 2) (.tuplePtr 2)]
    isMultiNonAtom s = true ∧
    expectedNonAtomTag s (.kStruct 3) ≠ expectedNonAtomTag s (.kTuple 2) ∧
    expectedNonAtomTag s (.kStruct 3) ≠ 0 ∧
    expectedNonAtomTag s (.kTuple 2) ≠ 0 := by
  decide

/-- Negative Control 5: Proves strict necessity of the `@cryptosafe` and secret-taint
    fail-closed guards in `constKeysHit` (`lower_match_helpers.zed`). -/
theorem neg_ctrl_5_cryptosafe_forbids_const_folding :
    constKeysHit false false (some (atomTagId 0)) [atomTagId 0, atomTagId 1] = .alwaysHit ∧
    constKeysHit true  false (some (atomTagId 0)) [atomTagId 0, atomTagId 1] = .dynamic ∧
    constKeysHit false true  (some (atomTagId 0)) [atomTagId 0, atomTagId 1] = .dynamic := by
  decide

/-- Negative Control 6: If a heap mutation overwrites a boxed union's tag in memory
    between arms, reusing the hoisted tag register disagrees with reloading from memory —
    proving that read-only dispatch is strictly necessary for single-tag load sharing! -/
theorem neg_ctrl_6_stale_tag_after_mutation_diverges :
    let hBefore : Heap :=
      { objs := fun a => if a == 1 then some (.unionBox { tag := atomTagId 0, payload := .null }) else none
      , nullEmpty := rfl }
    let hAfter : Heap :=
      { objs := fun a => if a == 1 then some (.unionBox { tag := atomTagId 1, payload := .null }) else none
      , nullEmpty := rfl }
    let env0 := mkEnv (.ptr 1) .null .null
    -- Loading tag before mutation yields `atomTagId 0`, whereas reloading after mutation yields `atomTagId 1`:
    (match execInstr hBefore env0 (.loadTag regTag regBoxPtr),
           execInstr hAfter  env0 (.loadTag regTag regBoxPtr) with
     | .ok e1 _, .ok e2 _ => e1 regTag != e2 regTag
     | _, _ => false) = true := rfl


/-! ============================================================================
    Part 7: Executable Finite-Heap Kernel Witnesses (`decide`) &
            Master End-to-End Soundness Theorem
    ============================================================================ -/

/-- Rich multi-variant union schema exercising bare atoms, boxed payload atoms,
    strings, structs, tuples, and arrays simultaneously (`isMultiNonAtom = true`). -/
def witnessSchema : UnionSchema :=
  [ .atomBare 0                                     -- #none (payload = NULL!)
  , .atomPayload 1 (.atomBoxPtr 2)                  -- #pair(int, int)
  , .atomBare 2                                     -- #eq
  , .atomBare 4                                     -- #lt
  , .nonAtom .kStr .strPtr                          -- Utf8String
  , .nonAtom (.kStruct 3) (.structPtr 3 2)          -- Point { x: int, ok: bool }
  , .nonAtom .kArray .arrayPtr                      -- [int]
  ]

/-- Concrete finite heap hosting all 5 boxed tagged-union scrutinees and their payloads. -/
def witnessHeap : Heap :=
  { objs := fun a =>
      if a == 1 then some (.unionBox { tag := atomTagId 0, payload := .null })
      else if a == 2 then some (.unionBox { tag := atomTagId 1, payload := .ptr 10 })
      else if a == 3 then some (.unionBox { tag := expectedNonAtomTag witnessSchema .kStr, payload := .ptr 20 })
      else if a == 4 then some (.unionBox { tag := expectedNonAtomTag witnessSchema .kArray, payload := .ptr 30 })
      else if a == 5 then some (.unionBox { tag := expectedNonAtomTag witnessSchema (.kStruct 3), payload := .ptr 40 })
      else if a == 10 then some (.atomBox [.intVal 42, .intVal 99])
      else if a == 20 then some (.strObj 7)
      else if a == 30 then some (.arrayObj [.intVal 10, .intVal 20])
      else if a == 40 then some (.structObj 3 [.intVal 7, .boolVal true])
      else none
  , nullEmpty := rfl }

/-- Six-arm match exercising every checked dereference path before reaching `#none` / `_`. -/
def witnessArms : List MatchArm :=
  [ { pat := .atom 1 [(0, .eqInt 42), (1, .eqInt 99)], armId := 1 }
  , { pat := .strLit 7, armId := 2 }
  , { pat := .ctor 3 2 [(0, .eqInt 7), (1, .eqBool true)], armId := 3 }
  , { pat := .listPat [.eqInt 10, .eqInt 20] false, armId := 4 }
  , { pat := .orAtom [0, 2, 4], armId := 5 }
  , { pat := .wild, armId := 6 }
  ]

/-- Witness 1: Bare `#none` (Addr 1, `payload = NULL`) passes through `#pair(42, 99)`,
    `#str(7)`, `Point(7, true)`, and `[10, 20]` with ZERO null-pointer derefs,
    matches arm 5 (`#orAtom [0, 2, 4]`), and performs EXACTLY 1 tag load! -/
theorem witness_1_bare_none_zero_null_deref_single_tag :
    (match execV19bBoxedMatch witnessHeap (mkEnv (.ptr 1) .null .null) witnessSchema witnessArms with
     | .ok (some 5) st => st.tagLoads == 1 && st.slotLoads == 0
     | _ => false) = true := rfl

/-- Witness 2: Boxed `#pair(42, 99)` (Addr 2) hits arm 1 with `tagLoads = 1` and `slotLoads = 2`. -/
theorem witness_2_boxed_atom_pair_exact_hit_single_tag :
    (match execV19bBoxedMatch witnessHeap (mkEnv (.ptr 2) .null .null) witnessSchema witnessArms with
     | .ok (some 1) st => st.tagLoads == 1 && st.slotLoads == 2
     | _ => false) = true := rfl

/-- Witness 3: Multi-non-atom string (Addr 3) hits arm 2, and struct `Point` (Addr 5)
    hits arm 3, each with `tagLoads = 1` and zero false collisions! -/
theorem witness_3_multi_non_atom_str_and_struct_disjoint :
    ((match execV19bBoxedMatch witnessHeap (mkEnv (.ptr 3) .null .null) witnessSchema witnessArms with
      | .ok (some 2) st => st.tagLoads == 1
      | _ => false) = true) ∧
    ((match execV19bBoxedMatch witnessHeap (mkEnv (.ptr 5) .null .null) witnessSchema witnessArms with
      | .ok (some 3) st => st.tagLoads == 1
      | _ => false) = true) := ⟨rfl, rfl⟩

/-- Witness 4: Array `[10, 20]` (Addr 4) passes tag guard, length guard, and element checks
    to hit arm 4 with `tagLoads = 1`. -/
theorem witness_4_list_pat_checked_len_and_elem :
    (match execV19bBoxedMatch witnessHeap (mkEnv (.ptr 4) .null .null) witnessSchema witnessArms with
     | .ok (some 4) st => st.tagLoads == 1
     | _ => false) = true := rfl

/-- Witness 5: Balanced 6-key BST `SwitchTree` matches `linearTagDispatch` on all 6 keys
    and on an unmatched tag! -/
def witnessSwitchCases : List (TagId × ArmId) :=
  [(1, 10), (3, 20), (5, 30), (7, 40), (9, 50), (11, 60)]

def witnessSwitchTree : SwitchTree :=
  .node 5 30
    (.node 3 20 (.node 1 10 (.leaf (some 99)) (.leaf (some 99))) (.leaf (some 99)))
    (.node 9 50 (.node 7 40 (.leaf (some 99)) (.leaf (some 99)))
                (.node 11 60 (.leaf (some 99)) (.leaf (some 99))))

theorem witness_5_switch_tree_matches_linear_6_tags :
    [1, 3, 5, 7, 9, 11, 4, 13].all (fun t =>
      evalSwitchTree witnessSwitchTree t == linearTagDispatch witnessSwitchCases (some 99) t) = true := by
  decide

/-- Witness 6: Covered-atom narrowing strips bare atoms `[0, 2, 4]` from `witnessSchema`
    while preserving `isMultiNonAtom` and all non-atom discriminator tags! -/
theorem witness_6_covered_atom_narrowing_preserves_tags :
    let narrowed := narrowSchemaAfterAtoms witnessSchema [0, 2, 4]
    isMultiNonAtom narrowed = true ∧
    narrowed.length = 4 ∧
    expectedNonAtomTag narrowed .kStr = expectedNonAtomTag witnessSchema .kStr ∧
    expectedNonAtomTag narrowed (.kStruct 3) = expectedNonAtomTag witnessSchema (.kStruct 3) := by
  decide

/-- MASTER END-TO-END SOUNDNESS THEOREM:
    Bundles all five core guarantees of v19b tagged-union pattern match dispatch,
    single-tag load sharing, and checked union dereference into a single kernel-checked
    theorem:
    (1) Boxed-union match dispatch NEVER faults (zero NULL/OOB derefs), returns exact
        denotational `evalMatchDenot`, and performs EXACTLY 1 tag load (`st.tagLoads = 1`);
    (2) Unboxed `#tagged(tv, pv)` match dispatch NEVER faults, returns exact
        `evalMatchDenot`, and performs 0 tag loads (`st.tagLoads = 0`);
    (3) Covered-atom narrowing preserves `TaggedUnionWF`;
    (4) Any valid binary-search `SwitchTree` equals linear arm-by-arm tag dispatch;
    (5) v19b tag-load cost is bounded by naive unshared dispatch (`1 ≤ k`), and
        `@cryptosafe` / secret scrutinees fail closed to `.dynamic`. -/
theorem lower_pat_match_union_tag_master_soundness
    (s : UnionSchema) (h : Heap) (boxAddr : Addr) (tv : TaggedVal)
    (arms : List MatchArm) (env0 envUnboxed : RegEnv)
    (covered : List AtomId)
    (d : Option ArmId) (tree : SwitchTree) (swCases : List (TagId × ArmId))
    (hbwf : BoxedUnionWF s h boxAddr tv)
    (htyped : ∀ a ∈ arms, PatTypedForSchema s h a.pat)
    (hptr : env0 regBoxPtr = .ptr boxAddr)
    (htagU : envUnboxed regTag = .tagVal tv.tag)
    (hpayU : envUnboxed regPay = tv.payload)
    (hdisj : ∀ a ∈ covered, tv.tag ≠ atomTagId a)
    (hsw : SwitchTreeValid d tree swCases) :
    (∃ st, execV19bBoxedMatch h env0 s arms = .ok (evalMatchDenot s h tv arms) st ∧
           st.tagLoads = 1) ∧
    (∃ st, execLoweredArms h envUnboxed (lowerMatchArms s arms) = .ok (evalMatchDenot s h tv arms) st ∧
           st.tagLoads = 0) ∧
    TaggedUnionWF (narrowSchemaAfterAtoms s covered) h tv ∧
    (∀ t : TagId, evalSwitchTree tree t = linearTagDispatch swCases d t) ∧
    ((∀ k : Nat, 1 ≤ k → v19bBoxedTagLoadCost k ≤ naiveTagLoadCost k) ∧
     (∀ sec c? ks, constKeysHit true sec c? ks = .dynamic)) := by
  refine ⟨v19b_boxed_match_sound_single_tag_zero_null_deref s h boxAddr tv arms env0 hbwf htyped hptr,
          execLoweredArms_sound_zero_tag_loads s h tv arms envUnboxed hbwf.2.2 htyped htagU hpayU,
          narrowSchema_preserves_wf hbwf.2.2 covered hdisj,
          fun t => switchTree_equiv_linear hsw t,
          fun k hk => v19b_boxed_le_naive k hk,
          fun sec c? ks => constKeysHit_cryptosafe_fail_closed sec c? ks⟩

/-! ============================================================================
    Part 8: Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

end ZedVerify.LowerPatMatchUnionTagSound

/-- info: 'ZedVerify.LowerPatMatchUnionTagSound.NonAtomKind.code_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LowerPatMatchUnionTagSound.NonAtomKind.code_injective

/-- info: 'ZedVerify.LowerPatMatchUnionTagSound.atomTagId_ne_nonAtomTagId' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.LowerPatMatchUnionTagSound.atomTagId_ne_nonAtomTagId

/-- info: 'ZedVerify.LowerPatMatchUnionTagSound.taggedUnionWF_tag_implies_shape' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.LowerPatMatchUnionTagSound.taggedUnionWF_tag_implies_shape

/-- info: 'ZedVerify.LowerPatMatchUnionTagSound.narrowSchema_preserves_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LowerPatMatchUnionTagSound.narrowSchema_preserves_wf

/-- info: 'ZedVerify.LowerPatMatchUnionTagSound.execGuardedPred_noTagLoads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LowerPatMatchUnionTagSound.execGuardedPred_noTagLoads

/-- info: 'ZedVerify.LowerPatMatchUnionTagSound.lowerOrAtomChain_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LowerPatMatchUnionTagSound.lowerOrAtomChain_sound

/-- info: 'ZedVerify.LowerPatMatchUnionTagSound.switchTree_equiv_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LowerPatMatchUnionTagSound.switchTree_equiv_linear

/-- info: 'ZedVerify.LowerPatMatchUnionTagSound.lowerPatTest_sound_and_null_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LowerPatMatchUnionTagSound.lowerPatTest_sound_and_null_safe

/-- info: 'ZedVerify.LowerPatMatchUnionTagSound.v19b_boxed_match_sound_single_tag_zero_null_deref' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LowerPatMatchUnionTagSound.v19b_boxed_match_sound_single_tag_zero_null_deref

/-- info: 'ZedVerify.LowerPatMatchUnionTagSound.lower_pat_match_union_tag_master_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LowerPatMatchUnionTagSound.lower_pat_match_union_tag_master_soundness

/-- info: 'ZedVerify.LowerPatMatchUnionTagSound.neg_ctrl_1_unguarded_atom_payload_deref_null_fault' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LowerPatMatchUnionTagSound.neg_ctrl_1_unguarded_atom_payload_deref_null_fault

/-- info: 'ZedVerify.LowerPatMatchUnionTagSound.neg_ctrl_2_unguarded_str_eq_on_bare_atom_null_fault' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LowerPatMatchUnionTagSound.neg_ctrl_2_unguarded_str_eq_on_bare_atom_null_fault

/-- info: 'ZedVerify.LowerPatMatchUnionTagSound.neg_ctrl_3_unguarded_list_elem_deref_oob_fault' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LowerPatMatchUnionTagSound.neg_ctrl_3_unguarded_list_elem_deref_oob_fault

/-- info: 'ZedVerify.LowerPatMatchUnionTagSound.witness_1_bare_none_zero_null_deref_single_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.LowerPatMatchUnionTagSound.witness_1_bare_none_zero_null_deref_single_tag

/-- info: 'ZedVerify.LowerPatMatchUnionTagSound.witness_5_switch_tree_matches_linear_6_tags' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.LowerPatMatchUnionTagSound.witness_5_switch_tree_matches_linear_6_tags
