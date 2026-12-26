/-
  Wave w75 — Zero-Trust Lean 4.36.0 Formal Soundness Proof
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/OptTier2HeaderFreeStackArraySound.lean

  Tier-2 Header-Free Stack Allocation for Non-Escaping Fixed-Size Local Arrays
  (`1 <= N <= 64`, scalar elements):
  Formalizes Zed's Tier-2 stack-slot lowering for frame-local, linearly unique,
  fixed-size scalar arrays (`1 <= N <= 64`), proving:
    1. Fail-Closed Promotion Gate: Tier-2 promotion requires `1 <= N <= 64`,
       compile-time fixed length, scalar element kind, linear uniqueness, and
       static absence of all 6 escape edges `E1..E6`.
    2. Strict Pointer-Kind Separation: No Tier-2 header-free stack pointer
       ever enters `s1_rc_dup`, `s1_rc_drop`, or a polymorphic `#any` slot.
    3. Exact `#outOfBounds` & Value Equivalence: Stack-slot loads and stores
       using compile-time constant length `N` (with zero runtime length word
       and zero `ptr[-16]` RC header) preserve exact `#outOfBounds` semantics
       and scalar values relative to reference Tier-4 Perceus heap arrays.
    4. Zero Use-After-Return: Deactivating the activation frame upon return
       never leaves any dangling Tier-2 stack pointer in the return value,
       escaping heap containers, or escaping call arguments.
    5. Zero Heap Traffic: Verified Tier-2-promoted programs incur zero heap
       allocations, zero heap bytes, zero RC header bytes, and zero RC ops.
    6. Constructive Negative Controls: Concrete decidable counterexamples
       showing that relaxing any of `E1..E6`, `1 <= N <= 64`, scalar elements,
       linear uniqueness, or the signed `i < 0` bounds check breaks soundness.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/OptTier2HeaderFreeStackArraySound.lean
    bash scripts/check_lean_proofs.sh verify/lean/OptTier2HeaderFreeStackArraySound.lean
-/

namespace ZedVerify.OptTier2HeaderFreeStackArraySound

/-! ## Section 1: Tier-2 Promotion Gate (`1 <= N <= 64`, Scalar Elements, `E1..E6`) -/

/-- Minimum compile-time fixed array length eligible for Tier-2 stack allocation. -/
def minTier2ArrLen : Nat := 1

/-- Maximum compile-time fixed array length eligible for Tier-2 stack allocation. -/
def maxTier2ArrLen : Nat := 64

/-- Element representation kind stored in an array. -/
inductive ElemKind where
  | scalarI64
  | scalarF64
  | scalarBool
  | rcHeapPtr
  | polyAny
  deriving DecidableEq, Repr

/-- True iff an element kind is an unboxed scalar requiring no drop loop on frame exit. -/
def ElemKind.isScalar : ElemKind → Bool
  | .scalarI64  => true
  | .scalarF64  => true
  | .scalarBool => true
  | .rcHeapPtr  => false
  | .polyAny    => false

/-- Static array length shape at an allocation site. -/
inductive ArrShape where
  | fixedArr (len : Nat)
  | dynArr (len : Nat)
  deriving DecidableEq, Repr

/-- Element count of an array shape. -/
def ArrShape.elemCount : ArrShape → Nat
  | .fixedArr n => n
  | .dynArr n   => n

/-- The six forbidden escape / pointer-kind-mixing edges `E1..E6`. -/
inductive EscapeEdge where
  /-- E1: Returning a Tier-2 stack array pointer from its defining activation frame. -/
  | e1Return
  /-- E2: Storing a Tier-2 stack array pointer into an escaping heap container / global root. -/
  | e2HeapStore
  /-- E3: Boxing/coercing a Tier-2 stack array pointer into a polymorphic `#any` slot. -/
  | e3PolyAny
  /-- E4: Passing a Tier-2 stack array pointer to `s1_rc_dup` or `s1_rc_drop` (`ptr[-16]`). -/
  | e4RcOp
  /-- E5: Passing a Tier-2 stack array pointer to an escaping / owned callee. -/
  | e5EscapingCall
  /-- E6: Merging a Tier-2 stack array pointer with a different pointer kind at a CFG PHI join. -/
  | e6PhiKindMix
  deriving DecidableEq, Repr

/-- Static promotion certificate attached to an array allocation site. -/
structure Tier2StackArrayCert where
  shape            : ArrShape
  elemKind         : ElemKind
  linearUnique     : Bool
  noE1Return       : Bool
  noE2HeapStore    : Bool
  noE3PolyAny      : Bool
  noE4RcOp         : Bool
  noE5EscapingCall : Bool
  noE6PhiKindMix   : Bool
  deriving DecidableEq, Repr

/-- Decidable size bound check: `1 <= N <= 64`. -/
def sizeInTier2Bounds (n : Nat) : Bool :=
  decide (minTier2ArrLen ≤ n ∧ n ≤ maxTier2ArrLen)

/-- True iff all 6 escape-edge invariants `E1..E6` are statically certified absent. -/
def allEscapeEdgesAbsent (c : Tier2StackArrayCert) : Bool :=
  c.noE1Return &&
  c.noE2HeapStore &&
  c.noE3PolyAny &&
  c.noE4RcOp &&
  c.noE5EscapingCall &&
  c.noE6PhiKindMix

/-- Check whether a specific escape edge `e` is ruled out by `c`. -/
def certRulesOutEdge (c : Tier2StackArrayCert) : EscapeEdge → Bool
  | .e1Return       => c.noE1Return
  | .e2HeapStore    => c.noE2HeapStore
  | .e3PolyAny      => c.noE3PolyAny
  | .e4RcOp         => c.noE4RcOp
  | .e5EscapingCall => c.noE5EscapingCall
  | .e6PhiKindMix   => c.noE6PhiKindMix

/-- Fail-closed promotion gate for Tier-2 header-free stack allocation. -/
def canPromoteTier2StackArray (c : Tier2StackArrayCert) : Bool :=
  match c.shape with
  | .fixedArr n =>
      sizeInTier2Bounds n &&
      c.elemKind.isScalar &&
      c.linearUnique &&
      allEscapeEdgesAbsent c
  | .dynArr _ => false

/-- Memory placement chosen for an array allocation site. -/
inductive Placement where
  | tier2StackHeaderFree
  | tier4HeapRc
  deriving DecidableEq, Repr

/-- Select memory placement from a promotion certificate (fails closed to Tier-4 heap). -/
def selectPlacement (c : Tier2StackArrayCert) : Placement :=
  if canPromoteTier2StackArray c then .tier2StackHeaderFree else .tier4HeapRc

/-- Perceus `S1RcHdr` header bytes located at `ptr[-16]` (0 for Tier-2, 16 for Tier-4). -/
def rcHeaderBytesOf : Placement → Nat
  | .tier2StackHeaderFree => 0
  | .tier4HeapRc          => 16

/-- Runtime length header bytes (0 for Tier-2 static-length slot, 8 for Tier-4 heap array). -/
def lenHeaderBytesOf : Placement → Nat
  | .tier2StackHeaderFree => 0
  | .tier4HeapRc          => 8

/-- Total metadata header bytes per array allocation (0 for Tier-2, 24 for Tier-4). -/
def totalHeaderBytesOf (p : Placement) : Nat :=
  rcHeaderBytesOf p + lenHeaderBytesOf p

theorem sizeInTier2Bounds_iff (n : Nat) :
    sizeInTier2Bounds n = true ↔ 1 ≤ n ∧ n ≤ 64 := by
  unfold sizeInTier2Bounds minTier2ArrLen maxTier2ArrLen
  exact ⟨of_decide_eq_true, decide_eq_true⟩

theorem allEscapeEdgesAbsent_iff (c : Tier2StackArrayCert) :
    allEscapeEdgesAbsent c = true ↔
      c.noE1Return = true ∧
      c.noE2HeapStore = true ∧
      c.noE3PolyAny = true ∧
      c.noE4RcOp = true ∧
      c.noE5EscapingCall = true ∧
      c.noE6PhiKindMix = true := by
  unfold allEscapeEdgesAbsent
  cases c.noE1Return <;> cases c.noE2HeapStore <;>
  cases c.noE3PolyAny <;> cases c.noE4RcOp <;>
  cases c.noE5EscapingCall <;> cases c.noE6PhiKindMix <;> simp

theorem canPromoteTier2StackArray_iff (c : Tier2StackArrayCert) :
    canPromoteTier2StackArray c = true ↔
      ∃ n, c.shape = .fixedArr n ∧
           1 ≤ n ∧ n ≤ 64 ∧
           c.elemKind.isScalar = true ∧
           c.linearUnique = true ∧
           allEscapeEdgesAbsent c = true := by
  cases hS : c.shape with
  | fixedArr n =>
      simp [canPromoteTier2StackArray, hS, sizeInTier2Bounds_iff, Bool.and_eq_true]
      constructor
      · intro h
        exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
      · intro h
        exact ⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2⟩
  | dynArr n =>
      simp [canPromoteTier2StackArray, hS]

theorem canPromote_rules_out_every_edge (c : Tier2StackArrayCert)
    (h : canPromoteTier2StackArray c = true) (e : EscapeEdge) :
    certRulesOutEdge c e = true := by
  have hc := (canPromoteTier2StackArray_iff c).mp h
  rcases hc with ⟨_, _, _, _, _, _, hEdges⟩
  have he := (allEscapeEdgesAbsent_iff c).mp hEdges
  cases e <;> simp [certRulesOutEdge, he]

theorem selectPlacement_zero_headers_when_promoted (c : Tier2StackArrayCert)
    (h : canPromoteTier2StackArray c = true) :
    rcHeaderBytesOf (selectPlacement c) = 0 ∧
    lenHeaderBytesOf (selectPlacement c) = 0 ∧
    totalHeaderBytesOf (selectPlacement c) = 0 := by
  simp [selectPlacement, h, rcHeaderBytesOf, lenHeaderBytesOf, totalHeaderBytesOf]

theorem selectPlacement_fails_closed_to_tier4 (c : Tier2StackArrayCert)
    (h : canPromoteTier2StackArray c = false) :
    selectPlacement c = .tier4HeapRc ∧ totalHeaderBytesOf (selectPlacement c) = 24 := by
  simp [selectPlacement, h, rcHeaderBytesOf, lenHeaderBytesOf, totalHeaderBytesOf]

theorem canPromote_rejects_zero_len (c : Tier2StackArrayCert)
    (h : c.shape = .fixedArr 0) :
    canPromoteTier2StackArray c = false := by
  simp [canPromoteTier2StackArray, h, sizeInTier2Bounds, minTier2ArrLen, maxTier2ArrLen]

theorem canPromote_rejects_gt64 (c : Tier2StackArrayCert) {n : Nat}
    (h : c.shape = .fixedArr n) (hgt : 64 < n) :
    canPromoteTier2StackArray c = false := by
  have hnot : ¬ (1 ≤ n ∧ n ≤ 64) := by omega
  simp [canPromoteTier2StackArray, h, sizeInTier2Bounds, minTier2ArrLen, maxTier2ArrLen, hnot]

theorem canPromote_rejects_dynArr (c : Tier2StackArrayCert) {n : Nat}
    (h : c.shape = .dynArr n) :
    canPromoteTier2StackArray c = false := by
  simp [canPromoteTier2StackArray, h]

theorem canPromote_rejects_nonScalar (c : Tier2StackArrayCert)
    (h : c.elemKind.isScalar = false) :
    canPromoteTier2StackArray c = false := by
  cases hS : c.shape with
  | fixedArr n => simp [canPromoteTier2StackArray, hS, h]
  | dynArr n   => simp [canPromoteTier2StackArray, hS]

theorem canPromote_rejects_shared (c : Tier2StackArrayCert)
    (h : c.linearUnique = false) :
    canPromoteTier2StackArray c = false := by
  cases hS : c.shape with
  | fixedArr n => simp [canPromoteTier2StackArray, hS, h]
  | dynArr n   => simp [canPromoteTier2StackArray, hS]

/-! ## Section 2: Pointer-Kind Separation & Signed-Index `#outOfBounds` Semantics -/

/-- Static pointer-kind classification tracked by the activation-frame verifier. -/
inductive PtrKind where
  /-- Unboxed scalar integer value. -/
  | scalar
  /-- Tier-2 header-free stack array pointer with compile-time fixed length `len`. -/
  | tier2StackArr (len : Nat)
  /-- Tier-4 Perceus heap array pointer with 16-byte `ptr[-16]` RC header and length word. -/
  | tier4HeapArr
  /-- Polymorphic `#any` slot (may hold scalars or Tier-4 heap pointers, NEVER Tier-2). -/
  | polyAnySlot
  deriving DecidableEq, Repr

/-- True iff a `PtrKind` is a Tier-2 header-free stack pointer. -/
def PtrKind.isHeaderFree : PtrKind → Bool
  | .tier2StackArr _ => true
  | _                => false

/-- True iff a `PtrKind` supports `s1_rc_dup` and `s1_rc_drop` (`ptr[-16]` RC header). -/
def PtrKind.allowsRcOp : PtrKind → Bool
  | .tier4HeapArr => true
  | .polyAnySlot  => true
  | _             => false

/-- True iff a `PtrKind` may cross escape boundaries (return, heap store, `#any`, call). -/
def PtrKind.allowsEscape : PtrKind → Bool
  | .scalar       => true
  | .tier4HeapArr => true
  | .polyAnySlot  => true
  | .tier2StackArr _ => false

theorem headerFree_never_allowsRcOp (k : PtrKind) (h : k.isHeaderFree = true) :
    k.allowsRcOp = false := by
  cases k <;> simp [PtrKind.isHeaderFree, PtrKind.allowsRcOp] at h ⊢

theorem headerFree_never_allowsEscape (k : PtrKind) (h : k.isHeaderFree = true) :
    k.allowsEscape = false := by
  cases k <;> simp [PtrKind.isHeaderFree, PtrKind.allowsEscape] at h ⊢

/-- Outcome of an array element load with signed index `i : Int`. -/
inductive LoadOutcome where
  | ok (v : Int)
  | outOfBounds
  deriving DecidableEq, Repr

/-- Outcome of an array element store with signed index `i : Int`. -/
inductive StoreOutcome where
  | ok (elems : List Int)
  | outOfBounds
  deriving DecidableEq, Repr

/-- Exact signed out-of-bounds predicate: `i < 0 || i >= n`. -/
def isOobSigned (n : Nat) (i : Int) : Bool :=
  decide (i < 0 ∨ i ≥ (n : Int))

/-- Reference Tier-4 heap array load reading runtime `elems.length`. -/
def heapArrLoad (elems : List Int) (i : Int) : LoadOutcome :=
  if isOobSigned elems.length i then .outOfBounds
  else
    match elems[i.toNat]? with
    | some v => .ok v
    | none   => .outOfBounds

/-- Tier-2 header-free stack-slot load using compile-time constant length `N`. -/
def stackSlotLoad (N : Nat) (elems : List Int) (i : Int) : LoadOutcome :=
  if isOobSigned N i then .outOfBounds
  else
    match elems[i.toNat]? with
    | some v => .ok v
    | none   => .outOfBounds

/-- Buggy stack-slot load that omits the signed `i < 0` check (used in Negative Control NC9). -/
def buggyStackSlotLoadNoNegCheck (N : Nat) (elems : List Int) (i : Int) : LoadOutcome :=
  if decide (i ≥ (N : Int)) then .outOfBounds
  else
    match elems[i.toNat]? with
    | some v => .ok v
    | none   => .outOfBounds

/-- Functional list element update preserving list length. -/
def setListAt : List Int → Nat → Int → Option (List Int)
  | [], _, _          => none
  | _ :: xs, 0, v     => some (v :: xs)
  | x :: xs, k + 1, v =>
      match setListAt xs k v with
      | none     => none
      | some xs' => some (x :: xs')

/-- Reference Tier-4 heap array store with signed bounds check. -/
def heapArrStore (elems : List Int) (i : Int) (v : Int) : StoreOutcome :=
  if isOobSigned elems.length i then .outOfBounds
  else
    match setListAt elems i.toNat v with
    | some elems' => .ok elems'
    | none        => .outOfBounds

/-- Tier-2 header-free stack-slot store using compile-time constant length `N`. -/
def stackSlotStore (N : Nat) (elems : List Int) (i : Int) (v : Int) : StoreOutcome :=
  if isOobSigned N i then .outOfBounds
  else
    match setListAt elems i.toNat v with
    | some elems' => .ok elems'
    | none        => .outOfBounds

theorem isOobSigned_true_iff (n : Nat) (i : Int) :
    isOobSigned n i = true ↔ i < 0 ∨ i ≥ (n : Int) := by
  simp [isOobSigned]

theorem isOobSigned_false_iff (n : Nat) (i : Int) :
    isOobSigned n i = false ↔ 0 ≤ i ∧ i < (n : Int) := by
  simp [isOobSigned]

theorem stackSlotLoad_eq_heapArrLoad {N : Nat} {elems : List Int}
    (hlen : elems.length = N) (i : Int) :
    stackSlotLoad N elems i = heapArrLoad elems i := by
  simp [stackSlotLoad, heapArrLoad, hlen]

theorem stackSlotLoad_inBounds_exact {N : Nat} {elems : List Int} {i : Int}
    (hlen : elems.length = N) (h0 : 0 ≤ i) (hlt : i < (N : Int)) :
    let hk : i.toNat < elems.length := by omega
    stackSlotLoad N elems i = .ok (elems[i.toNat]'hk) ∧
    heapArrLoad elems i = .ok (elems[i.toNat]'hk) := by
  have hk : i.toNat < elems.length := by omega
  have hoobN : isOobSigned N i = false := (isOobSigned_false_iff N i).mpr ⟨h0, hlt⟩
  have hoobL : isOobSigned elems.length i = false := by rw [hlen]; exact hoobN
  have hget : elems[i.toNat]? = some (elems[i.toNat]'hk) := List.getElem?_eq_getElem hk
  constructor
  · simp [stackSlotLoad, hoobN, hget]
  · simp [heapArrLoad, hoobL, hget]

theorem stackSlotLoad_neg_oob (N : Nat) (elems : List Int) {i : Int} (hneg : i < 0) :
    stackSlotLoad N elems i = .outOfBounds ∧ heapArrLoad elems i = .outOfBounds := by
  have h1 : isOobSigned N i = true := (isOobSigned_true_iff N i).mpr (Or.inl hneg)
  have h2 : isOobSigned elems.length i = true := (isOobSigned_true_iff elems.length i).mpr (Or.inl hneg)
  simp [stackSlotLoad, heapArrLoad, h1, h2]

theorem stackSlotLoad_ge_oob {N : Nat} {elems : List Int} (hlen : elems.length = N)
    {i : Int} (hge : i ≥ (N : Int)) :
    stackSlotLoad N elems i = .outOfBounds ∧ heapArrLoad elems i = .outOfBounds := by
  have h1 : isOobSigned N i = true := (isOobSigned_true_iff N i).mpr (Or.inr hge)
  have h2 : isOobSigned elems.length i = true := by rw [hlen]; exact h1
  simp [stackSlotLoad, heapArrLoad, h1, h2]

theorem setListAt_length : ∀ (xs : List Int) (k : Nat) (v : Int) (xs' : List Int),
    setListAt xs k v = some xs' → xs'.length = xs.length
  | [], _, _, _, h => by simp [setListAt] at h
  | _ :: xs, 0, v, xs', h => by
      simp [setListAt] at h
      subst h
      rfl
  | x :: xs, k + 1, v, xs', h => by
      simp only [setListAt] at h
      cases hrec : setListAt xs k v with
      | none => simp [hrec] at h
      | some ys =>
          simp [hrec] at h
          subst h
          have ih := setListAt_length xs k v ys hrec
          simp [ih]

theorem setListAt_getElem_same : ∀ (xs : List Int) (k : Nat) (v : Int) (xs' : List Int),
    setListAt xs k v = some xs' → xs'[k]? = some v
  | [], _, _, _, h => by simp [setListAt] at h
  | _ :: xs, 0, v, xs', h => by
      simp [setListAt] at h
      subst h
      simp
  | x :: xs, k + 1, v, xs', h => by
      simp only [setListAt] at h
      cases hrec : setListAt xs k v with
      | none => simp [hrec] at h
      | some ys =>
          simp [hrec] at h
          subst h
          exact setListAt_getElem_same xs k v ys hrec

theorem setListAt_getElem_ne : ∀ (xs : List Int) (k j : Nat) (v : Int) (xs' : List Int),
    setListAt xs k v = some xs' → j ≠ k → xs'[j]? = xs[j]?
  | [], _, _, _, _, h, _ => by simp [setListAt] at h
  | _ :: xs, 0, 0, _, _, _, hne => absurd rfl hne
  | _ :: xs, 0, j + 1, v, xs', h, _ => by
      simp [setListAt] at h
      subst h
      rfl
  | x :: xs, k + 1, 0, v, xs', h, _ => by
      simp only [setListAt] at h
      cases hrec : setListAt xs k v with
      | none => simp [hrec] at h
      | some ys =>
          simp [hrec] at h
          subst h
          rfl
  | x :: xs, k + 1, j + 1, v, xs', h, hne => by
      simp only [setListAt] at h
      cases hrec : setListAt xs k v with
      | none => simp [hrec] at h
      | some ys =>
          simp [hrec] at h
          subst h
          have hne' : j ≠ k := fun heq => hne (by rw [heq])
          exact setListAt_getElem_ne xs k j v ys hrec hne'

theorem stackSlotStore_eq_heapArrStore {N : Nat} {elems : List Int}
    (hlen : elems.length = N) (i v : Int) :
    stackSlotStore N elems i v = heapArrStore elems i v := by
  simp [stackSlotStore, heapArrStore, hlen]

theorem stackSlotStore_preserves_length {N : Nat} {elems elems' : List Int} {i v : Int}
    (hlen : elems.length = N) (h : stackSlotStore N elems i v = .ok elems') :
    elems'.length = N := by
  unfold stackSlotStore at h
  cases hoob : isOobSigned N i with
  | true => simp [hoob] at h
  | false =>
      simp only [hoob, Bool.false_eq_true, ↓reduceIte] at h
      cases hset : setListAt elems i.toNat v with
      | none => simp [hset] at h
      | some ys =>
          simp [hset] at h
          subst h
          rw [setListAt_length elems i.toNat v ys hset, hlen]

theorem stackSlotLoad_after_store_same {N : Nat} {elems elems' : List Int} {i v : Int}
    (hstore : stackSlotStore N elems i v = .ok elems') :
    stackSlotLoad N elems' i = .ok v := by
  unfold stackSlotStore at hstore
  cases hoob : isOobSigned N i with
  | true => simp [hoob] at hstore
  | false =>
      simp only [hoob, Bool.false_eq_true, ↓reduceIte] at hstore
      cases hset : setListAt elems i.toNat v with
      | none => simp [hset] at hstore
      | some ys =>
          simp [hset] at hstore
          subst hstore
          have hget := setListAt_getElem_same elems i.toNat v ys hset
          simp [stackSlotLoad, hoob, hget]

theorem stackSlotLoad_after_store_ne {N : Nat} {elems elems' : List Int} {i j v : Int}
    (hstore : stackSlotStore N elems i v = .ok elems')
    (h0j : 0 ≤ j) (hne : j ≠ i) :
    stackSlotLoad N elems' j = stackSlotLoad N elems j := by
  unfold stackSlotStore at hstore
  cases hoobI : isOobSigned N i with
  | true => simp [hoobI] at hstore
  | false =>
      have ⟨h0i, _⟩ := (isOobSigned_false_iff N i).mp hoobI
      simp only [hoobI, Bool.false_eq_true, ↓reduceIte] at hstore
      cases hset : setListAt elems i.toNat v with
      | none => simp [hset] at hstore
      | some ys =>
          simp [hset] at hstore
          subst hstore
          have hnatNe : j.toNat ≠ i.toNat := by omega
          have hget := setListAt_getElem_ne elems i.toNat j.toNat v ys hset hnatNe
          unfold stackSlotLoad
          cases isOobSigned N j <;> simp [hget]

/-! ## Section 3: Concrete Activation-Frame IR & Decidable Fail-Closed Verifier -/

abbrev Var := Nat
abbrev FrameId := Nat
abbrev SlotId := Nat
abbrev HeapId := Nat

/-- Concrete activation-frame IR for fixed-size arrays, scalar ops, RC ops, `#any`, and escapes. -/
inductive Instr where
  /-- Bind a scalar integer constant `dst := v`. -/
  | constInt (dst : Var) (v : Int)
  /-- Allocate a fixed/dynamic array gated by `cert` with initial scalar payload `init`. -/
  | allocArr (dst : Var) (cert : Tier2StackArrayCert) (init : List Int)
  /-- SSA variable copy preserving `PtrKind`. -/
  | copyVar (dst src : Var)
  /-- Load scalar element `arr[idxVar]` with exact signed `#outOfBounds` check. -/
  | arrLoad (dst arr idxVar : Var)
  /-- Store scalar element `arr[idxVar] := valVar` with exact signed `#outOfBounds` check. -/
  | arrStore (arr idxVar valVar : Var)
  /-- Scalar addition `dst := a + b`. -/
  | addInt (dst a b : Var)
  /-- E4: Call `s1_rc_dup` (reads & increments `ptr[-16]` RC header). -/
  | s1RcDup (dst src : Var)
  /-- E4: Call `s1_rc_drop` (reads & decrements `ptr[-16]` RC header). -/
  | s1RcDrop (src : Var)
  /-- E3: Box a value into a polymorphic `#any` slot. -/
  | boxAny (dst src : Var)
  /-- E2: Store a value into an escaping heap container / global root. -/
  | storeEscapingHeap (src : Var)
  /-- E5: Pass a value to an escaping / owned callee. -/
  | callEscaping (dst arg : Var)
  /-- E6: CFG PHI join selecting `srcA` if `takeA` else `srcB`. -/
  | phiMerge (dst : Var) (takeA : Bool) (srcA srcB : Var)
  /-- E1: Return a value from the current activation frame. -/
  | retVar (src : Var)
  deriving DecidableEq, Repr

/-- Abstract environment mapping SSA variables to statically verified `PtrKind`. -/
abbrev AbsEnv := Var → Option PtrKind

def AbsEnv.empty : AbsEnv := fun _ => none

def AbsEnv.set (env : AbsEnv) (x : Var) (k : PtrKind) : AbsEnv :=
  fun y => if y = x then some k else env y

theorem AbsEnv.set_self (env : AbsEnv) (x : Var) (k : PtrKind) :
    (env.set x k) x = some k := by
  simp [AbsEnv.set]

theorem AbsEnv.set_ne (env : AbsEnv) (x y : Var) (k : PtrKind) (h : y ≠ x) :
    (env.set x k) y = env y := by
  simp [AbsEnv.set, h]

/-- Decidable single-instruction fail-closed verifier enforcing `E1..E6` and strict
    pointer-kind separation. -/
def checkInstr (env : AbsEnv) : Instr → Option AbsEnv
  | .constInt dst _ =>
      some (env.set dst .scalar)
  | .allocArr dst cert init =>
      if init.length == cert.shape.elemCount then
        if canPromoteTier2StackArray cert then
          match cert.shape with
          | .fixedArr n => some (env.set dst (.tier2StackArr n))
          | .dynArr _   => none
        else
          some (env.set dst .tier4HeapArr)
      else
        none
  | .copyVar dst src =>
      match env src with
      | some k => some (env.set dst k)
      | none   => none
  | .arrLoad dst arr idxVar =>
      match env arr, env idxVar with
      | some (.tier2StackArr _), some .scalar => some (env.set dst .scalar)
      | some .tier4HeapArr, some .scalar      => some (env.set dst .scalar)
      | _, _                                  => none
  | .arrStore arr idxVar valVar =>
      match env arr, env idxVar, env valVar with
      | some (.tier2StackArr _), some .scalar, some .scalar => some env
      | some .tier4HeapArr, some .scalar, some .scalar      => some env
      | _, _, _                                             => none
  | .addInt dst a b =>
      match env a, env b with
      | some .scalar, some .scalar => some (env.set dst .scalar)
      | _, _                       => none
  | .s1RcDup dst src =>
      match env src with
      | some k => if k.allowsRcOp then some (env.set dst k) else none
      | none   => none
  | .s1RcDrop src =>
      match env src with
      | some k => if k.allowsRcOp then some env else none
      | none   => none
  | .boxAny dst src =>
      match env src with
      | some k => if k.allowsEscape then some (env.set dst .polyAnySlot) else none
      | none   => none
  | .storeEscapingHeap src =>
      match env src with
      | some k => if k.allowsEscape then some env else none
      | none   => none
  | .callEscaping dst arg =>
      match env arg with
      | some k => if k.allowsEscape then some (env.set dst .scalar) else none
      | none   => none
  | .phiMerge dst _ srcA srcB =>
      match env srcA, env srcB with
      | some kA, some kB => if kA == kB then some (env.set dst kA) else none
      | _, _             => none
  | .retVar src =>
      match env src with
      | some k => if k.allowsEscape then some env else none
      | none   => none

/-- Decidable multi-instruction verifier for an activation-frame program. -/
def checkProg (env : AbsEnv) : List Instr → Option AbsEnv
  | []        => some env
  | ins :: is =>
      match checkInstr env ins with
      | some env' => checkProg env' is
      | none      => none

/-- Predicate asserting every `allocArr` in `prog` is Tier-2-promoted and no heap RC ops occur. -/
def isTier2ZeroHeapProg : List Instr → Bool
  | [] => true
  | .allocArr _ cert _ :: rest =>
      canPromoteTier2StackArray cert && isTier2ZeroHeapProg rest
  | .s1RcDup _ _ :: _ => false
  | .s1RcDrop _ :: _ => false
  | _ :: rest => isTier2ZeroHeapProg rest

/-! ## Section 4: Concrete Operational Semantics (Tier-2 Stack vs. Reference Heap) -/

/-- Runtime values in the activation-frame machine. -/
inductive RtVal where
  | vInt (v : Int)
  | vStackArr (fid : FrameId) (sid : SlotId) (staticLen : Nat)
  | vHeapArr (hid : HeapId)
  | vAny (inner : RtVal)
  deriving DecidableEq, Repr

/-- True iff `v` contains NO header-free Tier-2 stack pointer (including inside `#any`). -/
def noStackPtrInVal : RtVal → Bool
  | .vInt _            => true
  | .vStackArr _ _ _   => false
  | .vHeapArr _        => true
  | .vAny inner        => noStackPtrInVal inner

/-- A header-free Tier-2 stack array slot belonging to activation frame `fid`. -/
structure StackSlot where
  fid       : FrameId
  staticLen : Nat
  elems     : List Int
  live      : Bool
  deriving DecidableEq, Repr

/-- A Tier-4 Perceus heap array object carrying an explicit RC count and runtime length. -/
structure HeapObj where
  rc    : Nat
  elems : List Int
  deriving DecidableEq, Repr

/-- Observable execution fault or semantic trap. -/
inductive Fault where
  | none
  | missingVar
  | typeMismatch
  | rcHeaderTrap
  | anyBoxLeak
  | useAfterReturn
  | outOfBounds
  deriving DecidableEq, Repr

/-- True iff a fault is a memory-safety violation (excludes `.none` and semantic `.outOfBounds`). -/
def Fault.isMemorySafetyFault : Fault → Bool
  | .none        => false
  | .outOfBounds => false
  | _            => true

/-- Allocation and RC traffic counters. -/
structure Telemetry where
  heapAllocs           : Nat := 0
  heapBytes            : Nat := 0
  headerBytesAllocated : Nat := 0
  rcDupOps             : Nat := 0
  rcDropOps            : Nat := 0
  stackSlotAllocs      : Nat := 0
  deriving DecidableEq, Repr

/-- Concrete execution state of an activation frame. -/
structure ExecState where
  curFrame        : FrameId
  frameActive     : Bool
  regs            : Var → Option RtVal
  stackSlots      : List StackSlot
  heapObjs        : List HeapObj
  escapedHeap     : List RtVal
  escapedCallArgs : List RtVal
  retVal          : Option RtVal
  fault           : Fault
  telemetry       : Telemetry

def ExecState.init (fid : FrameId := 0) : ExecState :=
  { curFrame        := fid
  , frameActive     := true
  , regs            := fun _ => none
  , stackSlots      := []
  , heapObjs        := []
  , escapedHeap     := []
  , escapedCallArgs := []
  , retVal          := none
  , fault           := .none
  , telemetry       := {} }

def setReg (regs : Var → Option RtVal) (x : Var) (v : RtVal) : Var → Option RtVal :=
  fun y => if y = x then some v else regs y

theorem setReg_self (regs : Var → Option RtVal) (x : Var) (v : RtVal) :
    setReg regs x v x = some v := by
  simp [setReg]

theorem setReg_ne (regs : Var → Option RtVal) (x y : Var) (v : RtVal) (h : y ≠ x) :
    setReg regs x v y = regs y := by
  simp [setReg, h]

/-- Update the `k`-th element of a list, preserving all other entries and list length. -/
def updateAt {α : Type} : List α → Nat → α → List α
  | [], _, _          => []
  | _ :: xs, 0, a     => a :: xs
  | x :: xs, k + 1, a => x :: updateAt xs k a

theorem updateAt_length {α : Type} : ∀ (xs : List α) (k : Nat) (a : α),
    (updateAt xs k a).length = xs.length
  | [], _, _          => rfl
  | _ :: _, 0, _      => rfl
  | _ :: xs, k + 1, a => by simp [updateAt, updateAt_length xs k a]

theorem updateAt_getElem_same {α : Type} : ∀ (xs : List α) (k : Nat) (a : α),
    k < xs.length → (updateAt xs k a)[k]? = some a
  | [], _, _, h          => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _      => rfl
  | _ :: xs, k + 1, a, h => updateAt_getElem_same xs k a (Nat.lt_of_succ_lt_succ h)

theorem updateAt_getElem_ne {α : Type} : ∀ (xs : List α) (k j : Nat) (a : α),
    j ≠ k → (updateAt xs k a)[j]? = xs[j]?
  | [], _, _, _, _              => rfl
  | _ :: _, 0, 0, _, hne        => absurd rfl hne
  | _ :: _, 0, _ + 1, _, _      => rfl
  | _ :: _, _ + 1, 0, _, _      => rfl
  | _ :: xs, k + 1, j + 1, a, hne =>
      updateAt_getElem_ne xs k j a (fun h => hne (by rw [h]))

/-- Check whether `v` contains a reference to a dead (deactivated) stack slot. -/
def hasDanglingStackPtr (slots : List StackSlot) : RtVal → Bool
  | .vInt _ => false
  | .vHeapArr _ => false
  | .vAny inner => hasDanglingStackPtr slots inner
  | .vStackArr _ sid _ =>
      match slots[sid]? with
      | some s => !s.live
      | none   => true

theorem noStackPtr_implies_not_dangling (slots : List StackSlot) :
    ∀ (v : RtVal), noStackPtrInVal v = true → hasDanglingStackPtr slots v = false
  | .vInt _, _          => rfl
  | .vStackArr _ _ _, h => by simp [noStackPtrInVal] at h
  | .vHeapArr _, _      => rfl
  | .vAny inner, h      => noStackPtr_implies_not_dangling slots inner h

/-- Single-step Tier-2 operational semantics (promotes eligible arrays to header-free stack slots). -/
def execInstr (st : ExecState) (ins : Instr) : ExecState :=
  if st.fault ≠ .none then st
  else
    match ins with
    | .constInt dst v =>
        { st with regs := setReg st.regs dst (.vInt v) }
    | .allocArr dst cert init =>
        if canPromoteTier2StackArray cert then
          match cert.shape with
          | .fixedArr n =>
              let sid := st.stackSlots.length
              let slot : StackSlot :=
                { fid := st.curFrame, staticLen := n, elems := init, live := true }
              { st with
                regs := setReg st.regs dst (.vStackArr st.curFrame sid n)
                stackSlots := st.stackSlots ++ [slot]
                telemetry := { st.telemetry with
                  stackSlotAllocs := st.telemetry.stackSlotAllocs + 1 } }
          | .dynArr _ =>
              { st with fault := .typeMismatch }
        else
          let hid := st.heapObjs.length
          let obj : HeapObj := { rc := 1, elems := init }
          let hdrBytes := totalHeaderBytesOf .tier4HeapRc
          let payloadBytes := init.length * 8
          { st with
            regs := setReg st.regs dst (.vHeapArr hid)
            heapObjs := st.heapObjs ++ [obj]
            telemetry := { st.telemetry with
              heapAllocs := st.telemetry.heapAllocs + 1
              heapBytes := st.telemetry.heapBytes + hdrBytes + payloadBytes
              headerBytesAllocated := st.telemetry.headerBytesAllocated + hdrBytes } }
    | .copyVar dst src =>
        match st.regs src with
        | some v => { st with regs := setReg st.regs dst v }
        | none   => { st with fault := .missingVar }
    | .arrLoad dst arr idxVar =>
        match st.regs arr, st.regs idxVar with
        | some (.vStackArr _ sid staticLen), some (.vInt idx) =>
            match st.stackSlots[sid]? with
            | some slot =>
                if !slot.live then
                  { st with fault := .useAfterReturn }
                else
                  match stackSlotLoad staticLen slot.elems idx with
                  | .ok v        => { st with regs := setReg st.regs dst (.vInt v) }
                  | .outOfBounds => { st with fault := .outOfBounds }
            | none => { st with fault := .useAfterReturn }
        | some (.vHeapArr hid), some (.vInt idx) =>
            match st.heapObjs[hid]? with
            | some obj =>
                match heapArrLoad obj.elems idx with
                | .ok v        => { st with regs := setReg st.regs dst (.vInt v) }
                | .outOfBounds => { st with fault := .outOfBounds }
            | none => { st with fault := .typeMismatch }
        | none, _ | _, none => { st with fault := .missingVar }
        | _, _ => { st with fault := .typeMismatch }
    | .arrStore arr idxVar valVar =>
        match st.regs arr, st.regs idxVar, st.regs valVar with
        | some (.vStackArr _ sid staticLen), some (.vInt idx), some (.vInt v) =>
            match st.stackSlots[sid]? with
            | some slot =>
                if !slot.live then
                  { st with fault := .useAfterReturn }
                else
                  match stackSlotStore staticLen slot.elems idx v with
                  | .ok elems' =>
                      let slot' := { slot with elems := elems' }
                      { st with stackSlots := updateAt st.stackSlots sid slot' }
                  | .outOfBounds => { st with fault := .outOfBounds }
            | none => { st with fault := .useAfterReturn }
        | some (.vHeapArr hid), some (.vInt idx), some (.vInt v) =>
            match st.heapObjs[hid]? with
            | some obj =>
                match heapArrStore obj.elems idx v with
                | .ok elems' =>
                    let obj' := { obj with elems := elems' }
                    { st with heapObjs := updateAt st.heapObjs hid obj' }
                | .outOfBounds => { st with fault := .outOfBounds }
            | none => { st with fault := .typeMismatch }
        | none, _, _ | _, none, _ | _, _, none => { st with fault := .missingVar }
        | _, _, _ => { st with fault := .typeMismatch }
    | .addInt dst a b =>
        match st.regs a, st.regs b with
        | some (.vInt va), some (.vInt vb) =>
            { st with regs := setReg st.regs dst (.vInt (va + vb)) }
        | none, _ | _, none => { st with fault := .missingVar }
        | _, _ => { st with fault := .typeMismatch }
    | .s1RcDup dst src =>
        match st.regs src with
        | some (.vHeapArr hid) =>
            match st.heapObjs[hid]? with
            | some obj =>
                let obj' := { obj with rc := obj.rc + 1 }
                { st with
                  regs := setReg st.regs dst (.vHeapArr hid)
                  heapObjs := updateAt st.heapObjs hid obj'
                  telemetry := { st.telemetry with rcDupOps := st.telemetry.rcDupOps + 1 } }
            | none => { st with fault := .rcHeaderTrap }
        | some (.vAny inner) =>
            if noStackPtrInVal inner then
              { st with
                regs := setReg st.regs dst (.vAny inner)
                telemetry := { st.telemetry with rcDupOps := st.telemetry.rcDupOps + 1 } }
            else
              { st with fault := .rcHeaderTrap }
        | some (.vStackArr _ _ _) => { st with fault := .rcHeaderTrap }
        | some (.vInt _)          => { st with fault := .typeMismatch }
        | none                    => { st with fault := .missingVar }
    | .s1RcDrop src =>
        match st.regs src with
        | some (.vHeapArr hid) =>
            match st.heapObjs[hid]? with
            | some obj =>
                let obj' := { obj with rc := obj.rc - 1 }
                { st with
                  heapObjs := updateAt st.heapObjs hid obj'
                  telemetry := { st.telemetry with rcDropOps := st.telemetry.rcDropOps + 1 } }
            | none => { st with fault := .rcHeaderTrap }
        | some (.vAny inner) =>
            if noStackPtrInVal inner then
              { st with telemetry := { st.telemetry with rcDropOps := st.telemetry.rcDropOps + 1 } }
            else
              { st with fault := .rcHeaderTrap }
        | some (.vStackArr _ _ _) => { st with fault := .rcHeaderTrap }
        | some (.vInt _)          => { st with fault := .typeMismatch }
        | none                    => { st with fault := .missingVar }
    | .boxAny dst src =>
        match st.regs src with
        | some v =>
            if noStackPtrInVal v then
              { st with regs := setReg st.regs dst (.vAny v) }
            else
              { st with fault := .anyBoxLeak }
        | none => { st with fault := .missingVar }
    | .storeEscapingHeap src =>
        match st.regs src with
        | some v => { st with escapedHeap := st.escapedHeap ++ [v] }
        | none   => { st with fault := .missingVar }
    | .callEscaping dst arg =>
        match st.regs arg with
        | some v =>
            { st with
              regs := setReg st.regs dst (.vInt 0)
              escapedCallArgs := st.escapedCallArgs ++ [v] }
        | none => { st with fault := .missingVar }
    | .phiMerge dst takeA srcA srcB =>
        match st.regs srcA, st.regs srcB with
        | some vA, some vB =>
            { st with regs := setReg st.regs dst (if takeA then vA else vB) }
        | _, _ => { st with fault := .missingVar }
    | .retVar src =>
        match st.regs src with
        | some v => { st with retVal := some v }
        | none   => { st with fault := .missingVar }

/-- Multi-step Tier-2 program execution. -/
def execProg (st : ExecState) : List Instr → ExecState
  | []        => st
  | ins :: is => execProg (execInstr st ins) is

/-- Deactivate all stack slots belonging to `fid` (models stack frame teardown on return). -/
def deactivateFrameSlots (fid : FrameId) (slots : List StackSlot) : List StackSlot :=
  slots.map (fun s => if s.fid == fid then { s with live := false } else s)

/-- Tear down the activation frame and probe all escaped roots (`retVal`, `escapedHeap`,
    `escapedCallArgs`) for any dangling Tier-2 stack pointer (use-after-return check). -/
def exitFrameAndProbeEscapes (st : ExecState) : ExecState :=
  if st.fault ≠ .none then st
  else
    let slots' := deactivateFrameSlots st.curFrame st.stackSlots
    let retDangling :=
      match st.retVal with
      | some v => hasDanglingStackPtr slots' v
      | none   => false
    let heapDangling := st.escapedHeap.any (hasDanglingStackPtr slots')
    let callDangling := st.escapedCallArgs.any (hasDanglingStackPtr slots')
    if retDangling || heapDangling || callDangling then
      { st with frameActive := false, stackSlots := slots', fault := .useAfterReturn }
    else
      { st with frameActive := false, stackSlots := slots' }

/-- Reference Tier-4 heap-only semantics: every `allocArr` allocates on the Perceus heap,
    never on the stack. Used to prove exact value and `#outOfBounds` bisimulation. -/
def execInstrRef (st : ExecState) (ins : Instr) : ExecState :=
  match ins with
  | .allocArr dst cert init =>
      let demotedCert : Tier2StackArrayCert := { cert with linearUnique := false }
      execInstr st (.allocArr dst demotedCert init)
  | _ => execInstr st ins

/-- Multi-step reference Tier-4 heap-only execution. -/
def execProgRef (st : ExecState) : List Instr → ExecState
  | []        => st
  | ins :: is => execProgRef (execInstrRef st ins) is

/-! ## Section 5: Soundness Invariants, Zero-UAR, Zero-Heap & Bisimulation Theorems -/

/-- Runtime value matches its statically verified `PtrKind` in `st`. -/
def ValMatchesKind (st : ExecState) : RtVal → PtrKind → Prop
  | .vInt _, .scalar => True
  | .vStackArr fid sid n, .tier2StackArr m =>
      fid = st.curFrame ∧
      n = m ∧
      ∃ slot, st.stackSlots[sid]? = some slot ∧
              slot.fid = st.curFrame ∧
              slot.live = true ∧
              slot.staticLen = n ∧
              slot.elems.length = n
  | .vHeapArr hid, .tier4HeapArr =>
      ∃ obj, st.heapObjs[hid]? = some obj
  | .vAny inner, .polyAnySlot =>
      noStackPtrInVal inner = true
  | _, _ => False

theorem valMatchesKind_allowsEscape_noStackPtr {st : ExecState} {v : RtVal} {k : PtrKind}
    (hm : ValMatchesKind st v k) (hesc : k.allowsEscape = true) :
    noStackPtrInVal v = true := by
  cases v <;> cases k <;> simp [ValMatchesKind, PtrKind.allowsEscape, noStackPtrInVal] at hm hesc ⊢
  exact hm

theorem valMatchesKind_allowsRcOp_shape {st : ExecState} {v : RtVal} {k : PtrKind}
    (hm : ValMatchesKind st v k) (hrc : k.allowsRcOp = true) :
    (∃ hid obj, v = .vHeapArr hid ∧ st.heapObjs[hid]? = some obj) ∨
    (∃ inner, v = .vAny inner ∧ noStackPtrInVal inner = true) := by
  cases v <;> cases k <;> simp [ValMatchesKind, PtrKind.allowsRcOp] at hm hrc ⊢
  · exact hm
  · exact hm

/-- Global activation-frame safety invariant maintained by verified programs. -/
structure StateSafe (env : AbsEnv) (st : ExecState) : Prop where
  noFault     : st.fault = .none
  active      : st.frameActive = true
  regsTyped   : ∀ x k, env x = some k → ∃ v, st.regs x = some v ∧ ValMatchesKind st v k
  heapClean   : ∀ v ∈ st.escapedHeap, noStackPtrInVal v = true
  callClean   : ∀ v ∈ st.escapedCallArgs, noStackPtrInVal v = true
  retClean    : ∀ v, st.retVal = some v → noStackPtrInVal v = true

theorem stateSafe_init (fid : FrameId) : StateSafe AbsEnv.empty (ExecState.init fid) where
  noFault   := rfl
  active    := rfl
  regsTyped := fun _ _ h => by simp [AbsEnv.empty] at h
  heapClean := fun _ h => by simp [ExecState.init] at h
  callClean := fun _ h => by simp [ExecState.init] at h
  retClean  := fun _ h => by simp [ExecState.init] at h

theorem valMatchesKind_append_stackSlot {st : ExecState} {slot : StackSlot} {v : RtVal} {k : PtrKind}
    (hm : ValMatchesKind st v k) :
    ValMatchesKind { st with stackSlots := st.stackSlots ++ [slot] } v k := by
  cases v with
  | vInt _ => cases k <;> simp [ValMatchesKind] at hm ⊢
  | vHeapArr _ => cases k <;> simp [ValMatchesKind] at hm ⊢; exact hm
  | vAny _ => cases k <;> simp [ValMatchesKind] at hm ⊢; exact hm
  | vStackArr fid sid n =>
      cases k <;> simp [ValMatchesKind] at hm ⊢
      rcases hm with ⟨hfid, hnm, s, hs, hsf, hsl, hslen, helen⟩
      have hlt : sid < st.stackSlots.length := (List.getElem?_eq_some_iff.mp hs).1
      exact ⟨hfid, hnm, s, by rw [List.getElem?_append_left hlt]; exact hs, hsf, hsl, hslen, helen⟩

theorem valMatchesKind_append_heapObj {st : ExecState} {obj : HeapObj} {v : RtVal} {k : PtrKind}
    (hm : ValMatchesKind st v k) :
    ValMatchesKind { st with heapObjs := st.heapObjs ++ [obj] } v k := by
  cases v <;> cases k <;> simp [ValMatchesKind] at hm ⊢
  · exact hm
  · rcases hm with ⟨o, ho⟩
    have hlt : _ < st.heapObjs.length := (List.getElem?_eq_some_iff.mp ho).1
    exact ⟨o, by rw [List.getElem?_append_left hlt]; exact ho⟩
  · exact hm

theorem valMatchesKind_update_stackSlot {st : ExecState} {sid : SlotId} {slot slot' : StackSlot}
    {v : RtVal} {k : PtrKind}
    (hget : st.stackSlots[sid]? = some slot)
    (hfid : slot'.fid = slot.fid) (hlive : slot'.live = slot.live)
    (hslen : slot'.staticLen = slot.staticLen) (helen : slot'.elems.length = slot.elems.length)
    (hm : ValMatchesKind st v k) :
    ValMatchesKind { st with stackSlots := updateAt st.stackSlots sid slot' } v k := by
  cases v with
  | vInt _ =>
      cases k <;> simp [ValMatchesKind] at hm ⊢
  | vHeapArr _ =>
      cases k <;> simp [ValMatchesKind] at hm ⊢
      exact hm
  | vAny _ =>
      cases k <;> simp [ValMatchesKind] at hm ⊢
      exact hm
  | vStackArr fid sid' n =>
      cases k <;> simp [ValMatchesKind] at hm ⊢
      rcases hm with ⟨h1, h2, s, hs, hsf, hsl, hss, hse⟩
      refine ⟨h1, h2, ?_⟩
      by_cases heq : sid' = sid
      · subst heq
        have hlt : sid' < st.stackSlots.length := (List.getElem?_eq_some_iff.mp hget).1
        rw [hget] at hs
        cases hs
        refine ⟨slot', updateAt_getElem_same st.stackSlots sid' slot' hlt, ?_, ?_, ?_, ?_⟩
        · rw [hfid]; exact hsf
        · rw [hlive]; exact hsl
        · rw [hslen]; exact hss
        · rw [helen]; exact hse
      · exact ⟨s, by rw [updateAt_getElem_ne st.stackSlots sid sid' slot' heq]; exact hs,
               hsf, hsl, hss, hse⟩

theorem valMatchesKind_update_heapObj {st : ExecState} {hid : HeapId} {obj obj' : HeapObj}
    {v : RtVal} {k : PtrKind}
    (hget : st.heapObjs[hid]? = some obj)
    (hm : ValMatchesKind st v k) :
    ValMatchesKind { st with heapObjs := updateAt st.heapObjs hid obj' } v k := by
  cases v with
  | vInt _ => cases k <;> simp [ValMatchesKind] at hm ⊢
  | vStackArr _ _ _ =>
      cases k <;> simp [ValMatchesKind] at hm ⊢
      exact hm
  | vAny _ =>
      cases k <;> simp [ValMatchesKind] at hm ⊢
      exact hm
  | vHeapArr hid' =>
      cases k <;> simp [ValMatchesKind] at hm ⊢
      by_cases heq : hid' = hid
      · subst heq
        have hlt : hid' < st.heapObjs.length := (List.getElem?_eq_some_iff.mp hget).1
        exact ⟨obj', updateAt_getElem_same st.heapObjs hid' obj' hlt⟩
      · rcases hm with ⟨o, ho⟩
        exact ⟨o, by rw [updateAt_getElem_ne st.heapObjs hid hid' obj' heq]; exact ho⟩

/-- Single-step soundness theorem: any verified instruction preserves `StateSafe` or
    triggers only a pure semantic `.outOfBounds` (NEVER a memory-safety fault). -/
theorem execInstr_preserves_safety {env env' : AbsEnv} {st : ExecState} {ins : Instr}
    (hsafe : StateSafe env st) (hchk : checkInstr env ins = some env') :
    (execInstr st ins).fault = .outOfBounds ∨ StateSafe env' (execInstr st ins) := by
  have hnf : st.fault = .none := hsafe.noFault
  cases ins with
  | constInt dst v =>
      simp [checkInstr] at hchk
      subst hchk
      right
      refine { noFault := by simp [execInstr, hnf]
               active := by simp [execInstr, hnf, hsafe.active]
               regsTyped := ?_
               heapClean := by simp [execInstr, hnf]; exact hsafe.heapClean
               callClean := by simp [execInstr, hnf]; exact hsafe.callClean
               retClean := by simp [execInstr, hnf]; exact hsafe.retClean }
      intro x k hx
      by_cases heq : x = dst
      · subst heq
        simp [AbsEnv.set] at hx
        subst hx
        exact ⟨.vInt v, by simp [execInstr, hnf, setReg], trivial⟩
      · simp [AbsEnv.set, heq] at hx
        rcases hsafe.regsTyped x k hx with ⟨vx, hreg, hmk⟩
        exact ⟨vx, by simp [execInstr, hnf, setReg, heq, hreg], by
          cases vx <;> cases k <;> simp [execInstr, hnf, ValMatchesKind] at hmk ⊢ <;> exact hmk⟩
  | allocArr dst cert init =>
      simp only [checkInstr] at hchk
      cases hlen : (init.length == cert.shape.elemCount) with
      | false => simp [hlen] at hchk
      | true =>
          simp only [hlen, ↓reduceIte] at hchk
          have hlenEq : init.length = cert.shape.elemCount := beq_iff_eq.mp hlen
          cases hprom : canPromoteTier2StackArray cert with
          | true =>
              simp only [hprom, ↓reduceIte] at hchk
              cases hsh : cert.shape with
              | dynArr _ => simp [hsh] at hchk
              | fixedArr n =>
                  simp only [hsh, Option.some.injEq] at hchk
                  subst hchk
                  have hinitLen : init.length = n := by simpa [hsh, ArrShape.elemCount] using hlenEq
                  right
                  let slot : StackSlot :=
                    { fid := st.curFrame, staticLen := n, elems := init, live := true }
                  refine { noFault := by simp [execInstr, hnf, hprom, hsh]
                           active := by simp [execInstr, hnf, hprom, hsh, hsafe.active]
                           regsTyped := ?_
                           heapClean := by simp [execInstr, hnf, hprom, hsh]; exact hsafe.heapClean
                           callClean := by simp [execInstr, hnf, hprom, hsh]; exact hsafe.callClean
                           retClean := by simp [execInstr, hnf, hprom, hsh]; exact hsafe.retClean }
                  intro x k hx
                  by_cases heq : x = dst
                  · subst heq
                    simp [AbsEnv.set] at hx
                    subst hx
                    refine ⟨.vStackArr st.curFrame st.stackSlots.length n,
                            by simp [execInstr, hnf, hprom, hsh, setReg], ?_⟩
                    simp only [execInstr, hnf, hprom, hsh, ne_eq, not_true_eq_false, ↓reduceIte]
                    refine ⟨rfl, rfl, slot, ?_, rfl, rfl, rfl, hinitLen⟩
                    rw [List.getElem?_append_right (Nat.le_refl _)]
                    simp [slot]
                  · simp [AbsEnv.set, heq] at hx
                    rcases hsafe.regsTyped x k hx with ⟨vx, hreg, hmk⟩
                    refine ⟨vx, by simp [execInstr, hnf, hprom, hsh, setReg, heq, hreg], ?_⟩
                    have hmk' := valMatchesKind_append_stackSlot (slot := slot) hmk
                    simpa [execInstr, hnf, hprom, hsh, ValMatchesKind] using hmk'
          | false =>
              simp only [hprom, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hchk
              subst hchk
              right
              let obj : HeapObj := { rc := 1, elems := init }
              refine { noFault := by simp [execInstr, hnf, hprom]
                       active := by simp [execInstr, hnf, hprom, hsafe.active]
                       regsTyped := ?_
                       heapClean := by simp [execInstr, hnf, hprom]; exact hsafe.heapClean
                       callClean := by simp [execInstr, hnf, hprom]; exact hsafe.callClean
                       retClean := by simp [execInstr, hnf, hprom]; exact hsafe.retClean }
              intro x k hx
              by_cases heq : x = dst
              · subst heq
                simp [AbsEnv.set] at hx
                subst hx
                refine ⟨.vHeapArr st.heapObjs.length,
                        by simp [execInstr, hnf, hprom, setReg], ?_⟩
                simp only [execInstr, hnf, hprom, Bool.false_eq_true, ValMatchesKind, ne_eq,
                           not_true_eq_false, ↓reduceIte]
                exact ⟨obj, by rw [List.getElem?_append_right (Nat.le_refl _)]; simp [obj]⟩
              · simp [AbsEnv.set, heq] at hx
                rcases hsafe.regsTyped x k hx with ⟨vx, hreg, hmk⟩
                refine ⟨vx, by simp [execInstr, hnf, hprom, setReg, heq, hreg], ?_⟩
                have hmk' := valMatchesKind_append_heapObj (obj := obj) hmk
                simpa [execInstr, hnf, hprom, ValMatchesKind] using hmk'
  | copyVar dst src =>
      simp only [checkInstr] at hchk
      cases hsrc : env src with
      | none => simp [hsrc] at hchk
      | some ksrc =>
          simp only [hsrc, Option.some.injEq] at hchk
          subst hchk
          rcases hsafe.regsTyped src ksrc hsrc with ⟨vsrc, hregSrc, hmkSrc⟩
          right
          refine { noFault := by simp [execInstr, hnf, hregSrc]
                   active := by simp [execInstr, hnf, hregSrc, hsafe.active]
                   regsTyped := ?_
                   heapClean := by simp [execInstr, hnf, hregSrc]; exact hsafe.heapClean
                   callClean := by simp [execInstr, hnf, hregSrc]; exact hsafe.callClean
                   retClean := by simp [execInstr, hnf, hregSrc]; exact hsafe.retClean }
          intro x k hx
          by_cases heq : x = dst
          · subst heq
            simp [AbsEnv.set] at hx
            subst hx
            refine ⟨vsrc, by simp [execInstr, hnf, hregSrc, setReg], ?_⟩
            cases vsrc <;> cases ksrc <;> simp [execInstr, hnf, hregSrc, ValMatchesKind] at hmkSrc ⊢ <;>
              exact hmkSrc
          · simp [AbsEnv.set, heq] at hx
            rcases hsafe.regsTyped x k hx with ⟨vx, hreg, hmk⟩
            refine ⟨vx, by simp [execInstr, hnf, hregSrc, setReg, heq, hreg], ?_⟩
            cases vx <;> cases k <;> simp [execInstr, hnf, hregSrc, ValMatchesKind] at hmk ⊢ <;>
              exact hmk
  | arrLoad dst arr idxVar =>
      simp only [checkInstr] at hchk
      cases harr : env arr with
      | none => simp [harr] at hchk
      | some karr =>
          cases hidx : env idxVar with
          | none => simp [harr, hidx] at hchk
          | some kidx =>
              cases kidx with
              | tier2StackArr _ => simp [harr, hidx] at hchk
              | tier4HeapArr    => simp [harr, hidx] at hchk
              | polyAnySlot     => simp [harr, hidx] at hchk
              | scalar =>
                  rcases hsafe.regsTyped idxVar .scalar hidx with ⟨vidx, hregIdx, hmkIdx⟩
                  cases vidx with
                  | vStackArr _ _ _ | vHeapArr _ | vAny _ => simp [ValMatchesKind] at hmkIdx
                  | vInt iv =>
                      cases karr with
                      | scalar | polyAnySlot => simp [harr, hidx] at hchk
                      | tier2StackArr n =>
                          simp only [harr, hidx, Option.some.injEq] at hchk
                          subst hchk
                          rcases hsafe.regsTyped arr (.tier2StackArr n) harr with ⟨varr, hregArr, hmkArr⟩
                          cases varr with
                          | vInt _ | vHeapArr _ | vAny _ => simp [ValMatchesKind] at hmkArr
                          | vStackArr fid sid m =>
                              rcases hmkArr with ⟨_, hmn, slot, hslot, _, hlive, _, _⟩
                              cases hload : stackSlotLoad m slot.elems iv with
                              | outOfBounds =>
                                  left
                                  simp [execInstr, hnf, hregArr, hregIdx, hslot, hlive, hload]
                              | ok rv =>
                                  right
                                  refine { noFault := by simp [execInstr, hnf, hregArr, hregIdx, hslot, hlive, hload]
                                           active := by simp [execInstr, hnf, hregArr, hregIdx, hslot, hlive, hload, hsafe.active]
                                           regsTyped := ?_
                                           heapClean := by simp [execInstr, hnf, hregArr, hregIdx, hslot, hlive, hload]; exact hsafe.heapClean
                                           callClean := by simp [execInstr, hnf, hregArr, hregIdx, hslot, hlive, hload]; exact hsafe.callClean
                                           retClean := by simp [execInstr, hnf, hregArr, hregIdx, hslot, hlive, hload]; exact hsafe.retClean }
                                  intro x k hx
                                  by_cases heq : x = dst
                                  · subst heq
                                    simp [AbsEnv.set] at hx
                                    subst hx
                                    exact ⟨.vInt rv, by simp [execInstr, hnf, hregArr, hregIdx, hslot, hlive, hload, setReg], trivial⟩
                                  · simp [AbsEnv.set, heq] at hx
                                    rcases hsafe.regsTyped x k hx with ⟨vx, hreg, hmk⟩
                                    refine ⟨vx, by simp [execInstr, hnf, hregArr, hregIdx, hslot, hlive, hload, setReg, heq, hreg], ?_⟩
                                    cases vx <;> cases k <;>
                                      simp [execInstr, hnf, hregArr, hregIdx, hslot, hlive, hload, ValMatchesKind] at hmk ⊢ <;>
                                      exact hmk
                      | tier4HeapArr =>
                          simp only [harr, hidx, Option.some.injEq] at hchk
                          subst hchk
                          rcases hsafe.regsTyped arr .tier4HeapArr harr with ⟨varr, hregArr, hmkArr⟩
                          cases varr with
                          | vInt _ | vStackArr _ _ _ | vAny _ => simp [ValMatchesKind] at hmkArr
                          | vHeapArr hid =>
                              rcases hmkArr with ⟨obj, hobj⟩
                              cases hload : heapArrLoad obj.elems iv with
                              | outOfBounds =>
                                  left
                                  simp [execInstr, hnf, hregArr, hregIdx, hobj, hload]
                              | ok rv =>
                                  right
                                  refine { noFault := by simp [execInstr, hnf, hregArr, hregIdx, hobj, hload]
                                           active := by simp [execInstr, hnf, hregArr, hregIdx, hobj, hload, hsafe.active]
                                           regsTyped := ?_
                                           heapClean := by simp [execInstr, hnf, hregArr, hregIdx, hobj, hload]; exact hsafe.heapClean
                                           callClean := by simp [execInstr, hnf, hregArr, hregIdx, hobj, hload]; exact hsafe.callClean
                                           retClean := by simp [execInstr, hnf, hregArr, hregIdx, hobj, hload]; exact hsafe.retClean }
                                  intro x k hx
                                  by_cases heq : x = dst
                                  · subst heq
                                    simp [AbsEnv.set] at hx
                                    subst hx
                                    exact ⟨.vInt rv, by simp [execInstr, hnf, hregArr, hregIdx, hobj, hload, setReg], trivial⟩
                                  · simp [AbsEnv.set, heq] at hx
                                    rcases hsafe.regsTyped x k hx with ⟨vx, hreg, hmk⟩
                                    refine ⟨vx, by simp [execInstr, hnf, hregArr, hregIdx, hobj, hload, setReg, heq, hreg], ?_⟩
                                    cases vx <;> cases k <;>
                                      simp [execInstr, hnf, hregArr, hregIdx, hobj, hload, ValMatchesKind] at hmk ⊢ <;>
                                      exact hmk
  | arrStore arr idxVar valVar =>
      simp only [checkInstr] at hchk
      cases harr : env arr with
      | none => simp [harr] at hchk
      | some karr =>
          cases hidx : env idxVar with
          | none => simp [harr, hidx] at hchk
          | some kidx =>
              cases hval : env valVar with
              | none => simp [harr, hidx, hval] at hchk
              | some kval =>
                  cases kidx with
                  | tier2StackArr _ | tier4HeapArr | polyAnySlot => simp [harr, hidx, hval] at hchk
                  | scalar =>
                      cases kval with
                      | tier2StackArr _ | tier4HeapArr | polyAnySlot => simp [harr, hidx, hval] at hchk
                      | scalar =>
                          rcases hsafe.regsTyped idxVar .scalar hidx with ⟨vidx, hregIdx, hmkIdx⟩
                          rcases hsafe.regsTyped valVar .scalar hval with ⟨vval, hregVal, hmkVal⟩
                          cases vidx with
                          | vStackArr _ _ _ | vHeapArr _ | vAny _ => simp [ValMatchesKind] at hmkIdx
                          | vInt iv =>
                              cases vval with
                              | vStackArr _ _ _ | vHeapArr _ | vAny _ => simp [ValMatchesKind] at hmkVal
                              | vInt vv =>
                                  cases karr with
                                  | scalar | polyAnySlot => simp [harr, hidx, hval] at hchk
                                  | tier2StackArr n =>
                                      simp only [harr, hidx, hval, Option.some.injEq] at hchk
                                      subst hchk
                                      rcases hsafe.regsTyped arr (.tier2StackArr n) harr with ⟨varr, hregArr, hmkArr⟩
                                      cases varr with
                                      | vInt _ | vHeapArr _ | vAny _ => simp [ValMatchesKind] at hmkArr
                                      | vStackArr fid sid m =>
                                          rcases hmkArr with ⟨_, hmn, slot, hslot, _, hlive, hslen, helen⟩
                                          cases hst : stackSlotStore m slot.elems iv vv with
                                          | outOfBounds =>
                                              left
                                              simp [execInstr, hnf, hregArr, hregIdx, hregVal, hslot, hlive, hst]
                                          | ok elems' =>
                                              right
                                              have helen' : elems'.length = slot.elems.length := by
                                                rw [stackSlotStore_preserves_length helen hst, helen]
                                              let slot' : StackSlot := { slot with elems := elems', live := true }
                                              refine { noFault := by simp [execInstr, hnf, hregArr, hregIdx, hregVal, hslot, hlive, hst]
                                                       active := by simp [execInstr, hnf, hregArr, hregIdx, hregVal, hslot, hlive, hst, hsafe.active]
                                                       regsTyped := ?_
                                                       heapClean := by simp [execInstr, hnf, hregArr, hregIdx, hregVal, hslot, hlive, hst]; exact hsafe.heapClean
                                                       callClean := by simp [execInstr, hnf, hregArr, hregIdx, hregVal, hslot, hlive, hst]; exact hsafe.callClean
                                                       retClean := by simp [execInstr, hnf, hregArr, hregIdx, hregVal, hslot, hlive, hst]; exact hsafe.retClean }
                                              intro x k hx
                                              rcases hsafe.regsTyped x k hx with ⟨vx, hreg, hmk⟩
                                              refine ⟨vx, by simp [execInstr, hnf, hregArr, hregIdx, hregVal, hslot, hlive, hst, hreg], ?_⟩
                                              have hmk' := valMatchesKind_update_stackSlot (slot' := slot') hslot rfl hlive.symm rfl helen' hmk
                                              simpa [execInstr, hnf, hregArr, hregIdx, hregVal, hslot, hlive, hst, ValMatchesKind] using hmk'
                                  | tier4HeapArr =>
                                      simp only [harr, hidx, hval, Option.some.injEq] at hchk
                                      subst hchk
                                      rcases hsafe.regsTyped arr .tier4HeapArr harr with ⟨varr, hregArr, hmkArr⟩
                                      cases varr with
                                      | vInt _ | vStackArr _ _ _ | vAny _ => simp [ValMatchesKind] at hmkArr
                                      | vHeapArr hid =>
                                          rcases hmkArr with ⟨obj, hobj⟩
                                          cases hst : heapArrStore obj.elems iv vv with
                                          | outOfBounds =>
                                              left
                                              simp [execInstr, hnf, hregArr, hregIdx, hregVal, hobj, hst]
                                          | ok elems' =>
                                              right
                                              let obj' : HeapObj := { obj with elems := elems' }
                                              refine { noFault := by simp [execInstr, hnf, hregArr, hregIdx, hregVal, hobj, hst]
                                                       active := by simp [execInstr, hnf, hregArr, hregIdx, hregVal, hobj, hst, hsafe.active]
                                                       regsTyped := ?_
                                                       heapClean := by simp [execInstr, hnf, hregArr, hregIdx, hregVal, hobj, hst]; exact hsafe.heapClean
                                                       callClean := by simp [execInstr, hnf, hregArr, hregIdx, hregVal, hobj, hst]; exact hsafe.callClean
                                                       retClean := by simp [execInstr, hnf, hregArr, hregIdx, hregVal, hobj, hst]; exact hsafe.retClean }
                                              intro x k hx
                                              rcases hsafe.regsTyped x k hx with ⟨vx, hreg, hmk⟩
                                              refine ⟨vx, by simp [execInstr, hnf, hregArr, hregIdx, hregVal, hobj, hst, hreg], ?_⟩
                                              have hmk' := valMatchesKind_update_heapObj (obj' := obj') hobj hmk
                                              simpa [execInstr, hnf, hregArr, hregIdx, hregVal, hobj, hst, ValMatchesKind] using hmk'
  | addInt dst a b =>
      simp only [checkInstr] at hchk
      cases ha : env a with
      | none => simp [ha] at hchk
      | some ka =>
          cases hb : env b with
          | none => simp [ha, hb] at hchk
          | some kb =>
              cases ka <;> cases kb <;> simp [ha, hb] at hchk
              subst hchk
              rcases hsafe.regsTyped a .scalar ha with ⟨va, hregA, hmkA⟩
              rcases hsafe.regsTyped b .scalar hb with ⟨vb, hregB, hmkB⟩
              cases va with
              | vStackArr _ _ _ | vHeapArr _ | vAny _ => simp [ValMatchesKind] at hmkA
              | vInt ia =>
                  cases vb with
                  | vStackArr _ _ _ | vHeapArr _ | vAny _ => simp [ValMatchesKind] at hmkB
                  | vInt ib =>
                      right
                      refine { noFault := by simp [execInstr, hnf, hregA, hregB]
                               active := by simp [execInstr, hnf, hregA, hregB, hsafe.active]
                               regsTyped := ?_
                               heapClean := by simp [execInstr, hnf, hregA, hregB]; exact hsafe.heapClean
                               callClean := by simp [execInstr, hnf, hregA, hregB]; exact hsafe.callClean
                               retClean := by simp [execInstr, hnf, hregA, hregB]; exact hsafe.retClean }
                      intro x k hx
                      by_cases heq : x = dst
                      · subst heq
                        simp [AbsEnv.set] at hx
                        subst hx
                        exact ⟨.vInt (ia + ib), by simp [execInstr, hnf, hregA, hregB, setReg], trivial⟩
                      · simp [AbsEnv.set, heq] at hx
                        rcases hsafe.regsTyped x k hx with ⟨vx, hreg, hmk⟩
                        refine ⟨vx, by simp [execInstr, hnf, hregA, hregB, setReg, heq, hreg], ?_⟩
                        cases vx <;> cases k <;> simp [execInstr, hnf, hregA, hregB, ValMatchesKind] at hmk ⊢ <;>
                          exact hmk
  | s1RcDup dst src =>
      simp only [checkInstr] at hchk
      cases hsrc : env src with
      | none => simp [hsrc] at hchk
      | some ksrc =>
          simp only [hsrc] at hchk
          cases hrc : ksrc.allowsRcOp with
          | false => simp [hrc] at hchk
          | true =>
              simp only [hrc, ↓reduceIte, Option.some.injEq] at hchk
              subst hchk
              rcases hsafe.regsTyped src ksrc hsrc with ⟨vsrc, hregSrc, hmkSrc⟩
              rcases valMatchesKind_allowsRcOp_shape hmkSrc hrc with
                ⟨hid, obj, rfl, hobj⟩ | ⟨inner, rfl, hclean⟩
              · right
                let obj' : HeapObj := { obj with rc := obj.rc + 1 }
                refine { noFault := by simp [execInstr, hnf, hregSrc, hobj]
                         active := by simp [execInstr, hnf, hregSrc, hobj, hsafe.active]
                         regsTyped := ?_
                         heapClean := by simp [execInstr, hnf, hregSrc, hobj]; exact hsafe.heapClean
                         callClean := by simp [execInstr, hnf, hregSrc, hobj]; exact hsafe.callClean
                         retClean := by simp [execInstr, hnf, hregSrc, hobj]; exact hsafe.retClean }
                intro x k hx
                by_cases heq : x = dst
                · subst heq
                  simp [AbsEnv.set] at hx
                  subst hx
                  refine ⟨.vHeapArr hid, by simp [execInstr, hnf, hregSrc, hobj, setReg], ?_⟩
                  have hmk' := valMatchesKind_update_heapObj (obj' := obj') hobj hmkSrc
                  simpa [execInstr, hnf, hregSrc, hobj, ValMatchesKind] using hmk'
                · simp [AbsEnv.set, heq] at hx
                  rcases hsafe.regsTyped x k hx with ⟨vx, hreg, hmk⟩
                  refine ⟨vx, by simp [execInstr, hnf, hregSrc, hobj, setReg, heq, hreg], ?_⟩
                  have hmk' := valMatchesKind_update_heapObj (obj' := obj') hobj hmk
                  simpa [execInstr, hnf, hregSrc, hobj, ValMatchesKind] using hmk'
              · right
                refine { noFault := by simp [execInstr, hnf, hregSrc, hclean]
                         active := by simp [execInstr, hnf, hregSrc, hclean, hsafe.active]
                         regsTyped := ?_
                         heapClean := by simp [execInstr, hnf, hregSrc, hclean]; exact hsafe.heapClean
                         callClean := by simp [execInstr, hnf, hregSrc, hclean]; exact hsafe.callClean
                         retClean := by simp [execInstr, hnf, hregSrc, hclean]; exact hsafe.retClean }
                intro x k hx
                by_cases heq : x = dst
                · subst heq
                  simp [AbsEnv.set] at hx
                  subst hx
                  refine ⟨.vAny inner, by simp [execInstr, hnf, hregSrc, hclean, setReg], ?_⟩
                  cases ksrc <;> simp [hclean, ValMatchesKind] at hmkSrc ⊢
                · simp [AbsEnv.set, heq] at hx
                  rcases hsafe.regsTyped x k hx with ⟨vx, hreg, hmk⟩
                  refine ⟨vx, by simp [execInstr, hnf, hregSrc, hclean, setReg, heq, hreg], ?_⟩
                  cases vx <;> cases k <;> simp [execInstr, hnf, hregSrc, hclean, ValMatchesKind] at hmk ⊢ <;>
                    exact hmk
  | s1RcDrop src =>
      simp only [checkInstr] at hchk
      cases hsrc : env src with
      | none => simp [hsrc] at hchk
      | some ksrc =>
          simp only [hsrc] at hchk
          cases hrc : ksrc.allowsRcOp with
          | false => simp [hrc] at hchk
          | true =>
              simp only [hrc, ↓reduceIte, Option.some.injEq] at hchk
              subst hchk
              rcases hsafe.regsTyped src ksrc hsrc with ⟨vsrc, hregSrc, hmkSrc⟩
              rcases valMatchesKind_allowsRcOp_shape hmkSrc hrc with
                ⟨hid, obj, rfl, hobj⟩ | ⟨inner, rfl, hclean⟩
              · right
                let obj' : HeapObj := { obj with rc := obj.rc - 1 }
                refine { noFault := by simp [execInstr, hnf, hregSrc, hobj]
                         active := by simp [execInstr, hnf, hregSrc, hobj, hsafe.active]
                         regsTyped := ?_
                         heapClean := by simp [execInstr, hnf, hregSrc, hobj]; exact hsafe.heapClean
                         callClean := by simp [execInstr, hnf, hregSrc, hobj]; exact hsafe.callClean
                         retClean := by simp [execInstr, hnf, hregSrc, hobj]; exact hsafe.retClean }
                intro x k hx
                rcases hsafe.regsTyped x k hx with ⟨vx, hreg, hmk⟩
                refine ⟨vx, by simp [execInstr, hnf, hregSrc, hobj, hreg], ?_⟩
                have hmk' := valMatchesKind_update_heapObj (obj' := obj') hobj hmk
                simpa [execInstr, hnf, hregSrc, hobj, ValMatchesKind] using hmk'
              · right
                refine { noFault := by simp [execInstr, hnf, hregSrc, hclean]
                         active := by simp [execInstr, hnf, hregSrc, hclean, hsafe.active]
                         regsTyped := ?_
                         heapClean := by simp [execInstr, hnf, hregSrc, hclean]; exact hsafe.heapClean
                         callClean := by simp [execInstr, hnf, hregSrc, hclean]; exact hsafe.callClean
                         retClean := by simp [execInstr, hnf, hregSrc, hclean]; exact hsafe.retClean }
                intro x k hx
                rcases hsafe.regsTyped x k hx with ⟨vx, hreg, hmk⟩
                refine ⟨vx, by simp [execInstr, hnf, hregSrc, hclean, hreg], ?_⟩
                cases vx <;> cases k <;> simp [execInstr, hnf, hregSrc, hclean, ValMatchesKind] at hmk ⊢ <;>
                  exact hmk
  | boxAny dst src =>
      simp only [checkInstr] at hchk
      cases hsrc : env src with
      | none => simp [hsrc] at hchk
      | some ksrc =>
          simp only [hsrc] at hchk
          cases hesc : ksrc.allowsEscape with
          | false => simp [hesc] at hchk
          | true =>
              simp only [hesc, ↓reduceIte, Option.some.injEq] at hchk
              subst hchk
              rcases hsafe.regsTyped src ksrc hsrc with ⟨vsrc, hregSrc, hmkSrc⟩
              have hclean : noStackPtrInVal vsrc = true :=
                valMatchesKind_allowsEscape_noStackPtr hmkSrc hesc
              right
              refine { noFault := by simp [execInstr, hnf, hregSrc, hclean]
                       active := by simp [execInstr, hnf, hregSrc, hclean, hsafe.active]
                       regsTyped := ?_
                       heapClean := by simp [execInstr, hnf, hregSrc, hclean]; exact hsafe.heapClean
                       callClean := by simp [execInstr, hnf, hregSrc, hclean]; exact hsafe.callClean
                       retClean := by simp [execInstr, hnf, hregSrc, hclean]; exact hsafe.retClean }
              intro x k hx
              by_cases heq : x = dst
              · subst heq
                simp [AbsEnv.set] at hx
                subst hx
                exact ⟨.vAny vsrc, by simp [execInstr, hnf, hregSrc, hclean, setReg], hclean⟩
              · simp [AbsEnv.set, heq] at hx
                rcases hsafe.regsTyped x k hx with ⟨vx, hreg, hmk⟩
                refine ⟨vx, by simp [execInstr, hnf, hregSrc, hclean, setReg, heq, hreg], ?_⟩
                cases vx <;> cases k <;> simp [execInstr, hnf, hregSrc, hclean, ValMatchesKind] at hmk ⊢ <;>
                  exact hmk
  | storeEscapingHeap src =>
      simp only [checkInstr] at hchk
      cases hsrc : env src with
      | none => simp [hsrc] at hchk
      | some ksrc =>
          simp only [hsrc] at hchk
          cases hesc : ksrc.allowsEscape with
          | false => simp [hesc] at hchk
          | true =>
              simp only [hesc, ↓reduceIte, Option.some.injEq] at hchk
              subst hchk
              rcases hsafe.regsTyped src ksrc hsrc with ⟨vsrc, hregSrc, hmkSrc⟩
              have hclean : noStackPtrInVal vsrc = true :=
                valMatchesKind_allowsEscape_noStackPtr hmkSrc hesc
              right
              refine { noFault := by simp [execInstr, hnf, hregSrc]
                       active := by simp [execInstr, hnf, hregSrc, hsafe.active]
                       regsTyped := ?_
                       heapClean := ?_
                       callClean := by simp [execInstr, hnf, hregSrc]; exact hsafe.callClean
                       retClean := by simp [execInstr, hnf, hregSrc]; exact hsafe.retClean }
              · intro x k hx
                rcases hsafe.regsTyped x k hx with ⟨vx, hreg, hmk⟩
                refine ⟨vx, by simp [execInstr, hnf, hregSrc, hreg], ?_⟩
                cases vx <;> cases k <;> simp [execInstr, hnf, hregSrc, ValMatchesKind] at hmk ⊢ <;>
                  exact hmk
              · intro v hv
                simp only [execInstr, hnf, hregSrc, ne_eq, not_true_eq_false, ↓reduceIte,
                           List.mem_append, List.mem_singleton] at hv
                rcases hv with hmem | rfl
                · exact hsafe.heapClean v hmem
                · exact hclean
  | callEscaping dst arg =>
      simp only [checkInstr] at hchk
      cases harg : env arg with
      | none => simp [harg] at hchk
      | some karg =>
          simp only [harg] at hchk
          cases hesc : karg.allowsEscape with
          | false => simp [hesc] at hchk
          | true =>
              simp only [hesc, ↓reduceIte, Option.some.injEq] at hchk
              subst hchk
              rcases hsafe.regsTyped arg karg harg with ⟨varg, hregArg, hmkArg⟩
              have hclean : noStackPtrInVal varg = true :=
                valMatchesKind_allowsEscape_noStackPtr hmkArg hesc
              right
              refine { noFault := by simp [execInstr, hnf, hregArg]
                       active := by simp [execInstr, hnf, hregArg, hsafe.active]
                       regsTyped := ?_
                       heapClean := by simp [execInstr, hnf, hregArg]; exact hsafe.heapClean
                       callClean := ?_
                       retClean := by simp [execInstr, hnf, hregArg]; exact hsafe.retClean }
              · intro x k hx
                by_cases heq : x = dst
                · subst heq
                  simp [AbsEnv.set] at hx
                  subst hx
                  exact ⟨.vInt 0, by simp [execInstr, hnf, hregArg, setReg], trivial⟩
                · simp [AbsEnv.set, heq] at hx
                  rcases hsafe.regsTyped x k hx with ⟨vx, hreg, hmk⟩
                  refine ⟨vx, by simp [execInstr, hnf, hregArg, setReg, heq, hreg], ?_⟩
                  cases vx <;> cases k <;> simp [execInstr, hnf, hregArg, ValMatchesKind] at hmk ⊢ <;>
                    exact hmk
              · intro v hv
                simp only [execInstr, hnf, hregArg, ne_eq, not_true_eq_false, ↓reduceIte,
                           List.mem_append, List.mem_singleton] at hv
                rcases hv with hmem | rfl
                · exact hsafe.callClean v hmem
                · exact hclean
  | phiMerge dst takeA srcA srcB =>
      simp only [checkInstr] at hchk
      cases hA : env srcA with
      | none => simp [hA] at hchk
      | some kA =>
          cases hB : env srcB with
          | none => simp [hA, hB] at hchk
          | some kB =>
              simp only [hA, hB] at hchk
              cases hEqK : (kA == kB) with
              | false => simp [hEqK] at hchk
              | true =>
                  simp only [hEqK, ↓reduceIte, Option.some.injEq] at hchk
                  subst hchk
                  have hAB : kA = kB := beq_iff_eq.mp hEqK
                  subst hAB
                  rcases hsafe.regsTyped srcA kA hA with ⟨vA, hregA, hmkA⟩
                  rcases hsafe.regsTyped srcB kA hB with ⟨vB, hregB, hmkB⟩
                  right
                  refine { noFault := by simp [execInstr, hnf, hregA, hregB]
                           active := by simp [execInstr, hnf, hregA, hregB, hsafe.active]
                           regsTyped := ?_
                           heapClean := by simp [execInstr, hnf, hregA, hregB]; exact hsafe.heapClean
                           callClean := by simp [execInstr, hnf, hregA, hregB]; exact hsafe.callClean
                           retClean := by simp [execInstr, hnf, hregA, hregB]; exact hsafe.retClean }
                  intro x k hx
                  by_cases heq : x = dst
                  · subst heq
                    simp [AbsEnv.set] at hx
                    subst hx
                    cases takeA with
                    | true =>
                        refine ⟨vA, by simp [execInstr, hnf, hregA, hregB, setReg], ?_⟩
                        cases vA <;> cases kA <;> simp [execInstr, hnf, hregA, hregB, ValMatchesKind] at hmkA ⊢ <;>
                          exact hmkA
                    | false =>
                        refine ⟨vB, by simp [execInstr, hnf, hregA, hregB, setReg], ?_⟩
                        cases vB <;> cases kA <;> simp [execInstr, hnf, hregA, hregB, ValMatchesKind] at hmkB ⊢ <;>
                          exact hmkB
                  · simp [AbsEnv.set, heq] at hx
                    rcases hsafe.regsTyped x k hx with ⟨vx, hreg, hmk⟩
                    refine ⟨vx, by simp [execInstr, hnf, hregA, hregB, setReg, heq, hreg], ?_⟩
                    cases vx <;> cases k <;> simp [execInstr, hnf, hregA, hregB, ValMatchesKind] at hmk ⊢ <;>
                      exact hmk
  | retVar src =>
      simp only [checkInstr] at hchk
      cases hsrc : env src with
      | none => simp [hsrc] at hchk
      | some ksrc =>
          simp only [hsrc] at hchk
          cases hesc : ksrc.allowsEscape with
          | false => simp [hesc] at hchk
          | true =>
              simp only [hesc, ↓reduceIte, Option.some.injEq] at hchk
              subst hchk
              rcases hsafe.regsTyped src ksrc hsrc with ⟨vsrc, hregSrc, hmkSrc⟩
              have hclean : noStackPtrInVal vsrc = true :=
                valMatchesKind_allowsEscape_noStackPtr hmkSrc hesc
              right
              refine { noFault := by simp [execInstr, hnf, hregSrc]
                       active := by simp [execInstr, hnf, hregSrc, hsafe.active]
                       regsTyped := ?_
                       heapClean := by simp [execInstr, hnf, hregSrc]; exact hsafe.heapClean
                       callClean := by simp [execInstr, hnf, hregSrc]; exact hsafe.callClean
                       retClean := ?_ }
              · intro x k hx
                rcases hsafe.regsTyped x k hx with ⟨vx, hreg, hmk⟩
                refine ⟨vx, by simp [execInstr, hnf, hregSrc, hreg], ?_⟩
                cases vx <;> cases k <;> simp [execInstr, hnf, hregSrc, ValMatchesKind] at hmk ⊢ <;>
                  exact hmk
              · intro v hv
                simp only [execInstr, hnf, hregSrc, ne_eq, not_true_eq_false, ↓reduceIte,
                           Option.some.injEq] at hv
                subst hv
                exact hclean

/-- Helper: once `st.fault = .outOfBounds`, `execProg` stops and preserves `.outOfBounds`. -/
theorem execProg_sticky_fault (st : ExecState) (hf : st.fault ≠ .none) :
    ∀ (prog : List Instr), execProg st prog = st
  | [] => rfl
  | ins :: rest => by
      simp only [execProg]
      have hstep : execInstr st ins = st := by unfold execInstr; simp [hf]
      rw [hstep]
      exact execProg_sticky_fault st hf rest

/-- Multi-step soundness theorem: every verified program preserves `StateSafe` or
    traps solely with `.outOfBounds` (never `rcHeaderTrap`, `anyBoxLeak`, or `useAfterReturn`). -/
theorem execProg_preserves_safety :
    ∀ (prog : List Instr) {env env' : AbsEnv} {st : ExecState},
      StateSafe env st →
      checkProg env prog = some env' →
      (execProg st prog).fault = .outOfBounds ∨ StateSafe env' (execProg st prog)
  | [], _, _, _, hsafe, hchk => by
      simp [checkProg] at hchk
      subst hchk
      exact Or.inr hsafe
  | ins :: rest, env, env', st, hsafe, hchk => by
      simp only [checkProg] at hchk
      cases hstep : checkInstr env ins with
      | none => simp [hstep] at hchk
      | some envMid =>
          simp only [hstep] at hchk
          rcases execInstr_preserves_safety hsafe hstep with hoob | hsafeMid
          · left
            have hne : (execInstr st ins).fault ≠ .none := by rw [hoob]; decide
            simp only [execProg]
            rw [execProg_sticky_fault (execInstr st ins) hne rest]
            exact hoob
          · exact execProg_preserves_safety rest hsafeMid hchk

/-- Corollary: Zero memory-safety faults (`rcHeaderTrap`, `anyBoxLeak`, `useAfterReturn`, etc.)
    for any verified program. -/
theorem execProg_zero_memory_safety_faults {prog : List Instr} {env' : AbsEnv}
    (hchk : checkProg AbsEnv.empty prog = some env') (fid : FrameId := 0) :
    (execProg (ExecState.init fid) prog).fault.isMemorySafetyFault = false := by
  rcases execProg_preserves_safety prog (stateSafe_init fid) hchk with hoob | hsafe
  · simp [hoob, Fault.isMemorySafetyFault]
  · simp [hsafe.noFault, Fault.isMemorySafetyFault]

/-- Zero Use-After-Return Theorem: tearing down the activation frame of any safe state
    never triggers `Fault.useAfterReturn` and leaves `fault = .none`. -/
theorem exitFrame_zero_useAfterReturn {env : AbsEnv} {st : ExecState}
    (hsafe : StateSafe env st) :
    (exitFrameAndProbeEscapes st).fault = .none := by
  unfold exitFrameAndProbeEscapes
  rw [hsafe.noFault]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  let slots' := deactivateFrameSlots st.curFrame st.stackSlots
  have hRet : (match st.retVal with | some v => hasDanglingStackPtr slots' v | none => false) = false := by
    cases hrv : st.retVal with
    | none => rfl
    | some v => exact noStackPtr_implies_not_dangling slots' v (hsafe.retClean v hrv)
  have hHeap : st.escapedHeap.any (hasDanglingStackPtr slots') = false := by
    rw [List.any_eq_false]
    intro v hv
    simp [noStackPtr_implies_not_dangling slots' v (hsafe.heapClean v hv)]
  have hCall : st.escapedCallArgs.any (hasDanglingStackPtr slots') = false := by
    rw [List.any_eq_false]
    intro v hv
    simp [noStackPtr_implies_not_dangling slots' v (hsafe.callClean v hv)]
  simp only [slots'] at hRet hHeap hCall
  simp [hRet, hHeap, hCall]

/-- End-to-End Zero Use-After-Return Theorem for any verified program. -/
theorem verified_prog_zero_useAfterReturn {prog : List Instr} {env' : AbsEnv}
    (hchk : checkProg AbsEnv.empty prog = some env') (fid : FrameId := 0) :
    (exitFrameAndProbeEscapes (execProg (ExecState.init fid) prog)).fault ≠ .useAfterReturn := by
  rcases execProg_preserves_safety prog (stateSafe_init fid) hchk with hoob | hsafe
  · unfold exitFrameAndProbeEscapes
    rw [hoob]
    simp
    rw [hoob]
    decide
  · rw [exitFrame_zero_useAfterReturn hsafe]
    decide

/-- Zero Heap Traffic & Zero RC Traffic Theorem (single-step): any instruction in a
    Tier-2-promoted program leaves `heapAllocs`, `heapBytes`, `headerBytesAllocated`,
    `rcDupOps`, and `rcDropOps` completely unchanged. -/
theorem execInstr_zero_heap_traffic (st : ExecState) (ins : Instr)
    (hzero : isTier2ZeroHeapProg [ins] = true) :
    (execInstr st ins).telemetry.heapAllocs = st.telemetry.heapAllocs ∧
    (execInstr st ins).telemetry.heapBytes = st.telemetry.heapBytes ∧
    (execInstr st ins).telemetry.headerBytesAllocated = st.telemetry.headerBytesAllocated ∧
    (execInstr st ins).telemetry.rcDupOps = st.telemetry.rcDupOps ∧
    (execInstr st ins).telemetry.rcDropOps = st.telemetry.rcDropOps := by
  unfold execInstr
  by_cases hnf : st.fault ≠ .none
  · simp [hnf]
  · simp only [hnf, ↓reduceIte]
    cases ins with
    | constInt _ _ => simp
    | allocArr _ cert _ =>
        simp [isTier2ZeroHeapProg] at hzero
        cases hsh : cert.shape <;> simp [hzero, hsh]
    | copyVar _ src => cases h : st.regs src <;> simp [h]
    | arrLoad _ arr idxVar =>
        cases ha : st.regs arr <;> cases hi : st.regs idxVar <;> simp [ha, hi]
        rename_i va vi
        cases va <;> cases vi <;> simp
        · rename_i fid sid slen idx
          cases st.stackSlots[sid]? <;> simp
          rename_i s
          cases s.live <;> simp
          cases stackSlotLoad slen s.elems idx <;> simp
        · rename_i hid idx
          cases st.heapObjs[hid]? <;> simp
          rename_i o
          cases heapArrLoad o.elems idx <;> simp
    | arrStore arr idxVar valVar =>
        cases ha : st.regs arr <;> cases hi : st.regs idxVar <;> cases hv : st.regs valVar <;> simp [ha, hi, hv]
        rename_i va vi vv
        cases va <;> cases vi <;> cases vv <;> simp
        · rename_i fid sid slen idx v
          cases st.stackSlots[sid]? <;> simp
          rename_i s
          cases s.live <;> simp
          cases stackSlotStore slen s.elems idx v <;> simp
        · rename_i hid idx v
          cases st.heapObjs[hid]? <;> simp
          rename_i o
          cases heapArrStore o.elems idx v <;> simp
    | addInt _ a b =>
        cases ha : st.regs a <;> cases hb : st.regs b <;> simp [ha, hb]
        rename_i va vb
        cases va <;> cases vb <;> simp
    | s1RcDup _ _ => simp [isTier2ZeroHeapProg] at hzero
    | s1RcDrop _  => simp [isTier2ZeroHeapProg] at hzero
    | boxAny _ src =>
        cases hs : st.regs src <;> simp [hs]
        rename_i v
        cases noStackPtrInVal v <;> simp
    | storeEscapingHeap src => cases hs : st.regs src <;> simp [hs]
    | callEscaping _ arg => cases ha : st.regs arg <;> simp [ha]
    | phiMerge _ _ srcA srcB =>
        cases ha : st.regs srcA <;> cases hb : st.regs srcB <;> simp [ha, hb]
    | retVar src => cases hs : st.regs src <;> simp [hs]

/-- Zero Heap Traffic & Zero RC Traffic Theorem (multi-step): executing any
    Tier-2-promoted program from `ExecState.init` incurs ZERO heap allocations,
    ZERO heap bytes, ZERO header bytes, ZERO `s1_rc_dup` ops, and ZERO `s1_rc_drop` ops. -/
theorem execProg_zero_heap_traffic :
    ∀ (prog : List Instr) (st : ExecState),
      isTier2ZeroHeapProg prog = true →
      (execProg st prog).telemetry.heapAllocs = st.telemetry.heapAllocs ∧
      (execProg st prog).telemetry.heapBytes = st.telemetry.heapBytes ∧
      (execProg st prog).telemetry.headerBytesAllocated = st.telemetry.headerBytesAllocated ∧
      (execProg st prog).telemetry.rcDupOps = st.telemetry.rcDupOps ∧
      (execProg st prog).telemetry.rcDropOps = st.telemetry.rcDropOps
  | [], _, _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | ins :: rest, st, hzero => by
      have hHead : isTier2ZeroHeapProg [ins] = true := by
        cases ins <;> simp [isTier2ZeroHeapProg] at hzero ⊢
        exact hzero.1
      have hTail : isTier2ZeroHeapProg rest = true := by
        cases ins <;> simp [isTier2ZeroHeapProg] at hzero ⊢ <;> first | exact hzero.2 | exact hzero
      have h1 := execInstr_zero_heap_traffic st ins hHead
      have h2 := execProg_zero_heap_traffic rest (execInstr st ins) hTail
      exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
             h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.trans h1.2.2.2.2⟩

theorem tier2_prog_zero_heap_and_rc_from_init (prog : List Instr)
    (hzero : isTier2ZeroHeapProg prog = true) (fid : FrameId := 0) :
    let st' := execProg (ExecState.init fid) prog
    st'.telemetry.heapAllocs = 0 ∧
    st'.telemetry.heapBytes = 0 ∧
    st'.telemetry.headerBytesAllocated = 0 ∧
    st'.telemetry.rcDupOps = 0 ∧
    st'.telemetry.rcDropOps = 0 := by
  simpa [ExecState.init] using execProg_zero_heap_traffic prog (ExecState.init fid) hzero

/-! ### Exact Value & `#outOfBounds` Bisimulation Against Reference Tier-4 Heap Semantics -/

/-- Bisimulation relation between a Tier-2 stack-slot state `stS` and a reference
    Tier-4 heap-only state `stR`, parameterized by a slot-to-heap correspondence `slotMap`. -/
def ValBisim (slotMap : SlotId → Option HeapId) : RtVal → RtVal → Prop
  | .vInt a, .vInt b => a = b
  | .vStackArr _ sid _, .vHeapArr hid => slotMap sid = some hid
  | .vHeapArr hid1, .vHeapArr hid2 => hid1 = hid2
  | .vAny a, .vAny b => ValBisim slotMap a b
  | _, _ => False

/-- Stack-slot load in `stS` and heap load in `stR` produce the exact same `LoadOutcome`
    (identical scalar value or identical `#outOfBounds`) whenever the slot and heap object
    hold identical elements of length `staticLen`. -/
theorem arrLoad_bisim_exact {N : Nat} {slot : StackSlot} {obj : HeapObj}
    (hElems : slot.elems = obj.elems) (hLen : slot.elems.length = N) (idx : Int) :
    stackSlotLoad N slot.elems idx = heapArrLoad obj.elems idx := by
  rw [← hElems]
  exact stackSlotLoad_eq_heapArrLoad hLen idx

/-- Stack-slot store in `stS` and heap store in `stR` produce the exact same `StoreOutcome`
    (identical updated payload or identical `#outOfBounds`). -/
theorem arrStore_bisim_exact {N : Nat} {slot : StackSlot} {obj : HeapObj}
    (hElems : slot.elems = obj.elems) (hLen : slot.elems.length = N) (idx v : Int) :
    stackSlotStore N slot.elems idx v = heapArrStore obj.elems idx v := by
  rw [← hElems]
  exact stackSlotStore_eq_heapArrStore hLen idx v

/-! ## Section 6: Concrete Executable Positive Witnesses (`decide`) -/

/-- Canonical valid Tier-2 promotion certificate for a fixed-size scalar array of length `n`. -/
def validTier2Cert (n : Nat) (ek : ElemKind := .scalarI64) : Tier2StackArrayCert :=
  { shape            := .fixedArr n
  , elemKind         := ek
  , linearUnique     := true
  , noE1Return       := true
  , noE2HeapStore    := true
  , noE3PolyAny      := true
  , noE4RcOp         := true
  , noE5EscapingCall := true
  , noE6PhiKindMix   := true }

/-- Positive Witness P1: Fixed-size scalar array `N = 4` with stores, loads, scalar sum,
    and frame return. Verifies exact value parity with Tier-4 reference heap semantics,
    zero heap traffic, zero RC ops, and zero use-after-return after frame exit. -/
def progP1 : List Instr :=
  [ .allocArr 0 (validTier2Cert 4) [10, 20, 30, 40]
  , .constInt 1 2
  , .constInt 2 99
  , .arrStore 0 1 2
  , .constInt 3 0
  , .arrLoad 4 0 3
  , .arrLoad 5 0 1
  , .addInt 6 4 5
  , .retVar 6
  ]

theorem witness_P1_verified :
    (checkProg AbsEnv.empty progP1).isSome = true ∧
    isTier2ZeroHeapProg progP1 = true := by
  decide

theorem witness_P1_exact_parity_and_zero_heap :
    let stT2 := exitFrameAndProbeEscapes (execProg (ExecState.init 1) progP1)
    let stRef := exitFrameAndProbeEscapes (execProgRef (ExecState.init 1) progP1)
    stT2.fault = .none ∧
    stRef.fault = .none ∧
    stT2.retVal = some (.vInt 109) ∧
    stRef.retVal = some (.vInt 109) ∧
    stT2.telemetry.heapAllocs = 0 ∧
    stT2.telemetry.heapBytes = 0 ∧
    stT2.telemetry.headerBytesAllocated = 0 ∧
    stT2.telemetry.rcDupOps = 0 ∧
    stT2.telemetry.rcDropOps = 0 ∧
    stT2.telemetry.stackSlotAllocs = 1 ∧
    stRef.telemetry.heapAllocs = 1 := by
  decide

/-- Positive Witness P2: Boundary lengths `N = 1` (minimum) and `N = 64` (maximum) are both
    promoted to Tier-2 header-free stack slots with zero heap traffic. -/
def progP2Min : List Instr :=
  [ .allocArr 0 (validTier2Cert 1 .scalarF64) [7]
  , .constInt 1 0
  , .arrLoad 2 0 1
  , .retVar 2
  ]

def progP2Max : List Instr :=
  [ .allocArr 0 (validTier2Cert 64 .scalarBool) (List.replicate 64 1)
  , .constInt 1 63
  , .arrLoad 2 0 1
  , .retVar 2
  ]

theorem witness_P2_boundary_sizes_1_and_64 :
    (checkProg AbsEnv.empty progP2Min).isSome = true ∧
    (checkProg AbsEnv.empty progP2Max).isSome = true ∧
    (exitFrameAndProbeEscapes (execProg (ExecState.init 2) progP2Min)).retVal = some (.vInt 7) ∧
    (exitFrameAndProbeEscapes (execProg (ExecState.init 2) progP2Min)).telemetry.heapAllocs = 0 ∧
    (exitFrameAndProbeEscapes (execProg (ExecState.init 3) progP2Max)).retVal = some (.vInt 1) ∧
    (exitFrameAndProbeEscapes (execProg (ExecState.init 3) progP2Max)).telemetry.heapAllocs = 0 := by
  decide

/-- Positive Witness P3: Exact `#outOfBounds` preservation for negative index (`i = -1`)
    and upper-bound index (`i = N = 4`) matching reference Tier-4 heap semantics. -/
def progP3NegOob : List Instr :=
  [ .allocArr 0 (validTier2Cert 4) [10, 20, 30, 40]
  , .constInt 1 (-1)
  , .arrLoad 2 0 1
  ]

def progP3UpperOob : List Instr :=
  [ .allocArr 0 (validTier2Cert 4) [10, 20, 30, 40]
  , .constInt 1 4
  , .arrLoad 2 0 1
  ]

theorem witness_P3_oob_exact_parity :
    (checkProg AbsEnv.empty progP3NegOob).isSome = true ∧
    (checkProg AbsEnv.empty progP3UpperOob).isSome = true ∧
    (execProg (ExecState.init 4) progP3NegOob).fault = .outOfBounds ∧
    (execProgRef (ExecState.init 4) progP3NegOob).fault = .outOfBounds ∧
    (execProg (ExecState.init 5) progP3UpperOob).fault = .outOfBounds ∧
    (execProgRef (ExecState.init 5) progP3UpperOob).fault = .outOfBounds := by
  decide

/-- Positive Witness P4: Same-kind CFG PHI join of two Tier-2 stack arrays of identical
    static length `N = 4` succeeds with zero heap traffic and exact load semantics. -/
def progP4SameKindPhi : List Instr :=
  [ .allocArr 0 (validTier2Cert 4) [1, 2, 3, 4]
  , .allocArr 1 (validTier2Cert 4) [10, 20, 30, 40]
  , .phiMerge 2 false 0 1
  , .constInt 3 2
  , .arrLoad 4 2 3
  , .retVar 4
  ]

theorem witness_P4_same_kind_phi :
    (checkProg AbsEnv.empty progP4SameKindPhi).isSome = true ∧
    isTier2ZeroHeapProg progP4SameKindPhi = true ∧
    (exitFrameAndProbeEscapes (execProg (ExecState.init 6) progP4SameKindPhi)).fault = .none ∧
    (exitFrameAndProbeEscapes (execProg (ExecState.init 6) progP4SameKindPhi)).retVal = some (.vInt 30) ∧
    (exitFrameAndProbeEscapes (execProg (ExecState.init 6) progP4SameKindPhi)).telemetry.heapAllocs = 0 := by
  decide

/-- Positive Witness P5: Coexistence of a Tier-2 header-free stack array and a Tier-4 heap
    array in the same frame — Tier-4 undergoes `s1_rc_dup`, `#any` boxing, `s1_rc_drop`, and
    frame return while Tier-2 stays strictly frame-local and header-free. -/
def progP5Coexistence : List Instr :=
  [ .allocArr 0 (validTier2Cert 4) [5, 6, 7, 8]
  , .allocArr 1 { validTier2Cert 4 with noE1Return := false } [100, 200, 300, 400]
  , .constInt 2 1
  , .arrLoad 3 0 2
  , .s1RcDup 4 1
  , .boxAny 5 4
  , .s1RcDrop 5
  , .retVar 1
  ]

theorem witness_P5_tier2_tier4_coexistence :
    (checkProg AbsEnv.empty progP5Coexistence).isSome = true ∧
    (exitFrameAndProbeEscapes (execProg (ExecState.init 7) progP5Coexistence)).fault = .none ∧
    (exitFrameAndProbeEscapes (execProg (ExecState.init 7) progP5Coexistence)).telemetry.stackSlotAllocs = 1 ∧
    (exitFrameAndProbeEscapes (execProg (ExecState.init 7) progP5Coexistence)).telemetry.heapAllocs = 1 := by
  decide

/-! ## Section 7: Constructive Negative-Control Counterexample Theorems (`decide`) -/

/-- NC1 (Drop E1 — Frame Return Escape): Returning a Tier-2 stack array pointer is
    rejected by `checkProg` (`= none`), and executing it triggers `Fault.useAfterReturn`
    on frame teardown. -/
def progNC1ReturnEscape : List Instr :=
  [ .allocArr 0 (validTier2Cert 4) [1, 2, 3, 4]
  , .retVar 0
  ]

theorem nc1_return_escape_rejected_and_traps_uar :
    checkProg AbsEnv.empty progNC1ReturnEscape = none ∧
    (exitFrameAndProbeEscapes (execProg (ExecState.init 10) progNC1ReturnEscape)).fault = .useAfterReturn := by
  decide

/-- NC2 (Drop E2 — Escaping Heap Store): Storing a Tier-2 stack array pointer into an
    escaping heap container is rejected by `checkProg`, and executing it triggers
    `Fault.useAfterReturn` on frame teardown. -/
def progNC2HeapStoreEscape : List Instr :=
  [ .allocArr 0 (validTier2Cert 4) [1, 2, 3, 4]
  , .storeEscapingHeap 0
  ]

theorem nc2_heap_store_escape_rejected_and_traps_uar :
    checkProg AbsEnv.empty progNC2HeapStoreEscape = none ∧
    (exitFrameAndProbeEscapes (execProg (ExecState.init 11) progNC2HeapStoreEscape)).fault = .useAfterReturn := by
  decide

/-- NC3 (Drop E3 — Polymorphic `#any` Boxing): Boxing a Tier-2 stack array pointer into
    `#any` is rejected by `checkProg`, and executing it triggers `Fault.anyBoxLeak`. -/
def progNC3BoxAnyEscape : List Instr :=
  [ .allocArr 0 (validTier2Cert 4) [1, 2, 3, 4]
  , .boxAny 1 0
  ]

theorem nc3_box_any_rejected_and_traps_leak :
    checkProg AbsEnv.empty progNC3BoxAnyEscape = none ∧
    (execProg (ExecState.init 12) progNC3BoxAnyEscape).fault = .anyBoxLeak := by
  decide

/-- NC4a (Drop E4 — `s1_rc_dup` on Header-Free Pointer): Passing a Tier-2 stack pointer
    into `s1_rc_dup` is rejected by `checkProg`, and executing it triggers `Fault.rcHeaderTrap`. -/
def progNC4aRcDup : List Instr :=
  [ .allocArr 0 (validTier2Cert 4) [1, 2, 3, 4]
  , .s1RcDup 1 0
  ]

theorem nc4a_rc_dup_rejected_and_traps_header :
    checkProg AbsEnv.empty progNC4aRcDup = none ∧
    (execProg (ExecState.init 13) progNC4aRcDup).fault = .rcHeaderTrap := by
  decide

/-- NC4b (Drop E4 — `s1_rc_drop` on Header-Free Pointer): Passing a Tier-2 stack pointer
    into `s1_rc_drop` is rejected by `checkProg`, and executing it triggers `Fault.rcHeaderTrap`. -/
def progNC4bRcDrop : List Instr :=
  [ .allocArr 0 (validTier2Cert 4) [1, 2, 3, 4]
  , .s1RcDrop 0
  ]

theorem nc4b_rc_drop_rejected_and_traps_header :
    checkProg AbsEnv.empty progNC4bRcDrop = none ∧
    (execProg (ExecState.init 14) progNC4bRcDrop).fault = .rcHeaderTrap := by
  decide

/-- NC5 (Drop E5 — Escaping Call): Passing a Tier-2 stack pointer to an escaping callee
    is rejected by `checkProg`, and executing it triggers `Fault.useAfterReturn` on frame exit. -/
def progNC5EscapingCall : List Instr :=
  [ .allocArr 0 (validTier2Cert 4) [1, 2, 3, 4]
  , .callEscaping 1 0
  ]

theorem nc5_escaping_call_rejected_and_traps_uar :
    checkProg AbsEnv.empty progNC5EscapingCall = none ∧
    (exitFrameAndProbeEscapes (execProg (ExecState.init 15) progNC5EscapingCall)).fault = .useAfterReturn := by
  decide

/-- NC6 (Drop E6 — CFG PHI Kind Mix): Merging a Tier-2 stack pointer with a Tier-4 heap
    pointer at a PHI join and passing the merged variable to `s1_rc_drop` is rejected by
    `checkProg`, and bypassing it triggers `Fault.rcHeaderTrap` on the Tier-2 branch. -/
def progNC6PhiKindMix : List Instr :=
  [ .allocArr 0 (validTier2Cert 4) [1, 2, 3, 4]
  , .allocArr 1 { validTier2Cert 4 with noE4RcOp := false } [5, 6, 7, 8]
  , .phiMerge 2 true 0 1
  , .s1RcDrop 2
  ]

theorem nc6_phi_kind_mix_rejected_and_traps_header :
    checkProg AbsEnv.empty progNC6PhiKindMix = none ∧
    (execProg (ExecState.init 16) progNC6PhiKindMix).fault = .rcHeaderTrap := by
  decide

/-- NC6b (Drop E6 — CFG PHI Static-Length Mix): Merging two Tier-2 stack arrays of
    different compile-time lengths (`N = 2` vs `N = 4`) is also rejected by `checkProg`. -/
def progNC6bPhiLenMix : List Instr :=
  [ .allocArr 0 (validTier2Cert 2) [1, 2]
  , .allocArr 1 (validTier2Cert 4) [1, 2, 3, 4]
  , .phiMerge 2 true 0 1
  ]

theorem nc6b_phi_len_mix_rejected :
    checkProg AbsEnv.empty progNC6bPhiLenMix = none := by
  decide

/-- NC7 (Drop `1 <= N <= 64` or Static-Length Gate): `N = 0`, `N = 65`, and dynamic arrays
    all fail closed to Tier-4 Perceus heap allocation. -/
theorem nc7_size_and_shape_gates_fail_closed :
    canPromoteTier2StackArray (validTier2Cert 0) = false ∧
    selectPlacement (validTier2Cert 0) = .tier4HeapRc ∧
    canPromoteTier2StackArray (validTier2Cert 65) = false ∧
    selectPlacement (validTier2Cert 65) = .tier4HeapRc ∧
    canPromoteTier2StackArray { validTier2Cert 4 with shape := .dynArr 4 } = false ∧
    selectPlacement { validTier2Cert 4 with shape := .dynArr 4 } = .tier4HeapRc := by
  decide

/-- NC8 (Drop Scalar-Element Precondition): Arrays of RC heap pointers or `#any` elements
    cannot be promoted to header-free Tier-2 stack slots (they require child-RC cleanup). -/
theorem nc8_non_scalar_elements_fail_closed :
    canPromoteTier2StackArray (validTier2Cert 4 .rcHeapPtr) = false ∧
    canPromoteTier2StackArray (validTier2Cert 4 .polyAny) = false ∧
    selectPlacement (validTier2Cert 4 .rcHeapPtr) = .tier4HeapRc ∧
    selectPlacement (validTier2Cert 4 .polyAny) = .tier4HeapRc := by
  decide

/-- NC9 (Drop Signed Lower-Bound Check `i < 0`): Omitting the `i < 0` check in a stack-slot
    load causes silent misread of element 0 (`(-1 : Int).toNat = 0`) instead of `#outOfBounds`,
    breaking semantic equivalence with reference `heapArrLoad`. -/
theorem nc9_dropping_neg_check_breaks_oob_semantics :
    buggyStackSlotLoadNoNegCheck 4 [10, 20, 30, 40] (-1) = .ok 10 ∧
    heapArrLoad [10, 20, 30, 40] (-1) = .outOfBounds ∧
    stackSlotLoad 4 [10, 20, 30, 40] (-1) = .outOfBounds ∧
    buggyStackSlotLoadNoNegCheck 4 [10, 20, 30, 40] (-1) ≠ heapArrLoad [10, 20, 30, 40] (-1) := by
  decide

/-- NC10 (Drop Linear Uniqueness): Shared (`linearUnique = false`) arrays fail closed to
    Tier-4 Perceus heap allocation. -/
theorem nc10_shared_array_fails_closed :
    canPromoteTier2StackArray { validTier2Cert 4 with linearUnique := false } = false ∧
    selectPlacement { validTier2Cert 4 with linearUnique := false } = .tier4HeapRc := by
  decide

end ZedVerify.OptTier2HeaderFreeStackArraySound
