/-
  Zero-Trust Lean 4 Formal Verification (`w107_01_W107ZeroCopyBorrowedFfiSound`)
  Repository: ZedPL/zedc (Zero-Copy `@borrowed` Read-Only `(ptr, len)` Slice FFI)
  Module: verify/lean/W107ZeroCopyBorrowedFfiSound.lean
  Formalizes and machine-checks:
  1. Backing-buffer flattening soundness (`borrow_flat_view` zero-copy on flat
     `S1Arr` (`[f64]`, `[int]`, `[f32]`, `[u8]`, `@unboxed [T]`), `Bytes`, and
     `Utf8String`, plus observationally identical auto-flattening for persistent
     wide-trie views with exact element equality).
  2. Read-only (`const T *`) `@borrowed` immutability and RC soundness
     (`rc_after = rc_before`, shared `rc >= 2` alias immutability, zero
     post-return pointer retention, and write rejection).
  3. Alignment and bounds safety (`len >= 0`, `ptr_align % elem_align = 0`,
     per-element address alignment, and out-of-bounds offset `>= len` rejection).
  4. Unique out-buffer soundness (freshly allocated `rc = 1` output buffer
     from a `@foreign` call preserves single-ownership linearity, zero aliasing,
     heap well-formedness, and safe in-place reuse).
  Pure Lean 4 core + `Init` (zero external imports, zero soundness escapes).
-/

namespace ZedVerify.W107ZeroCopyBorrowedFfiSound

/-! ## Section 1: Element Kinds, Buffer Kinds & Persistent Wide-Trie Backing -/
inductive ElemKind where
  | f64 | int64 | f32 | u8 | unboxed (size align : Nat)
  deriving DecidableEq
def elemSize : ElemKind → Nat
  | .f64 => 8 | .int64 => 8 | .f32 => 4 | .u8 => 1 | .unboxed sz _ => sz
def elemAlign : ElemKind → Nat
  | .f64 => 8 | .int64 => 8 | .f32 => 4 | .u8 => 1 | .unboxed _ al => al
def ElemKindWellFormed (ek : ElemKind) : Prop :=
  elemAlign ek > 0 ∧ elemSize ek > 0 ∧ elemSize ek % elemAlign ek = 0
theorem elemKindWellFormed_primitives :
    ElemKindWellFormed .f64 ∧ ElemKindWellFormed .int64 ∧
    ElemKindWellFormed .f32 ∧ ElemKindWellFormed .u8 := by
  unfold ElemKindWellFormed elemAlign elemSize; decide
inductive BufferKind where
  | s1Arr (ek : ElemKind) | bytes | utf8String
  deriving DecidableEq
def bufferElemKind : BufferKind → ElemKind
  | .s1Arr ek => ek | .bytes => .u8 | .utf8String => .u8
inductive WideTrie where
  | leaf (chunk : List Nat)
  | branch (children : List WideTrie)
def trieToList : WideTrie → List Nat
  | .leaf chunk => chunk
  | .branch cs => trieListToList cs
where
  trieListToList : List WideTrie → List Nat
    | [] => []
    | c :: rest => trieToList c ++ trieListToList rest
def trieLen : WideTrie → Nat
  | .leaf chunk => chunk.length
  | .branch cs => trieListLen cs
where
  trieListLen : List WideTrie → Nat
    | [] => 0
    | c :: rest => trieLen c + trieListLen rest
def flattenTrie (t : WideTrie) : List Nat := trieToList t
theorem trieLen_eq_length : ∀ t : WideTrie, trieLen t = (trieToList t).length
  | .leaf _ => rfl
  | .branch cs => trieListLen_eq_length cs
where
  trieListLen_eq_length : ∀ cs : List WideTrie,
      trieLen.trieListLen cs = (trieToList.trieListToList cs).length
    | [] => rfl
    | c :: rest => by
      simp only [trieLen.trieListLen, trieToList.trieListToList, List.length_append]
      rw [trieLen_eq_length c, trieListLen_eq_length rest]
theorem flattenTrie_eq_logical (t : WideTrie) : flattenTrie t = trieToList t := rfl
theorem flattenTrie_length (t : WideTrie) : (flattenTrie t).length = trieLen t := by
  rw [flattenTrie_eq_logical, trieLen_eq_length]
inductive BackingRepr where
  | flat (ptr : Nat) (ptrAlign : Nat) (buf : List Nat)
  | wideTrie (t : WideTrie) (freshPtr : Nat) (freshAlign : Nat)
structure ZedBuffer where
  bufId : Nat
  kind : BufferKind
  repr : BackingRepr
def logicalElems (b : ZedBuffer) : List Nat :=
  match b.repr with
  | .flat _ _ buf => buf
  | .wideTrie t _ _ => trieToList t
def logicalLen (b : ZedBuffer) : Nat := (logicalElems b).length

/-! ## Section 2: `borrow_flat_view` & Flattening Soundness -/
structure BorrowedSlice where
  ptr : Nat
  len : Nat
  elemKind : ElemKind
  ptrAlign : Nat
  data : List Nat
  readOnly : Bool
  originId : Nat
  ownedTemp : Bool
  deriving DecidableEq
structure BorrowViewResult where
  slice : BorrowedSlice
  copies : Nat
  deriving DecidableEq
def borrowFlatView (b : ZedBuffer) : BorrowViewResult :=
  let ek := bufferElemKind b.kind
  match b.repr with
  | .flat ptr ptrAlign buf =>
    { slice := {
        ptr := ptr, len := buf.length, elemKind := ek, ptrAlign := ptrAlign
        data := buf, readOnly := true, originId := b.bufId, ownedTemp := false }
      copies := 0 }
  | .wideTrie t freshPtr freshAlign =>
    let flatBuf := flattenTrie t
    { slice := {
        ptr := freshPtr, len := flatBuf.length, elemKind := ek, ptrAlign := freshAlign
        data := flatBuf, readOnly := true, originId := b.bufId, ownedTemp := true }
      copies := flatBuf.length }
/-- Flat `S1Arr`/`Bytes`/`Utf8String` borrowing performs 0 copies with exact `(ptr, len)`. -/
theorem borrowFlatView_flat_zero_copy (b : ZedBuffer) (ptr ptrAlign : Nat) (buf : List Nat)
    (hflat : b.repr = .flat ptr ptrAlign buf) :
    let res := borrowFlatView b
    res.copies = 0 ∧ res.slice.ptr = ptr ∧ res.slice.len = buf.length ∧
    res.slice.ownedTemp = false ∧ res.slice.readOnly = true := by
  simp [borrowFlatView, hflat]
/-- Flat borrowing satisfies exact element equality `ptr[i] = logical[i]` for `0 <= i < len`. -/
theorem borrowFlatView_flat_elem_eq (b : ZedBuffer) (ptr ptrAlign : Nat) (buf : List Nat)
    (hflat : b.repr = .flat ptr ptrAlign buf) (i : Nat)
    (_hi : i < (borrowFlatView b).slice.len) :
    (borrowFlatView b).slice.data[i]? = (logicalElems b)[i]? := by
  simp [borrowFlatView, logicalElems, hflat]
/-- Zero-copy soundness across all flat buffer kinds (`[f64]`, `[int]`, `[f32]`, `[u8]`,
    `@unboxed [T]`, `Bytes`, `Utf8String`). -/
theorem borrowFlatView_flat_all_kinds (id ptr ptrAlign : Nat) (buf : List Nat) (k : BufferKind) :
    let b : ZedBuffer := { bufId := id, kind := k, repr := .flat ptr ptrAlign buf }
    let res := borrowFlatView b
    res.copies = 0 ∧ res.slice.ptr = ptr ∧ res.slice.len = buf.length ∧
    res.slice.elemKind = bufferElemKind k ∧
    ∀ i, i < res.slice.len → res.slice.data[i]? = (logicalElems b)[i]? := by
  simp [borrowFlatView, logicalElems]
/-- Wide-trie borrowing auto-flattens to an observationally identical contiguous array. -/
theorem borrowFlatView_wideTrie_observational_equiv (b : ZedBuffer) (t : WideTrie)
    (freshPtr freshAlign : Nat) (hwt : b.repr = .wideTrie t freshPtr freshAlign) :
    let res := borrowFlatView b
    res.slice.len = trieLen t ∧
    res.slice.data = logicalElems b ∧
    res.slice.ownedTemp = true ∧
    res.slice.readOnly = true ∧
    ∀ i, i < res.slice.len → res.slice.data[i]? = (logicalElems b)[i]? := by
  simp [borrowFlatView, logicalElems, hwt, flattenTrie_eq_logical, trieLen_eq_length]
/-- Unified flattening soundness covering both flat and persistent wide-trie views. -/
theorem borrowFlatView_universal_equiv (b : ZedBuffer) :
    let res := borrowFlatView b
    res.slice.len = logicalLen b ∧ res.slice.data = logicalElems b ∧
    res.slice.readOnly = true ∧ res.slice.originId = b.bufId ∧
    ∀ i, i < res.slice.len → res.slice.data[i]? = (logicalElems b)[i]? := by
  cases h : b.repr with
  | flat ptr ptrAlign buf => simp [borrowFlatView, logicalLen, logicalElems, h]
  | wideTrie t freshPtr freshAlign =>
    simp [borrowFlatView, logicalLen, logicalElems, flattenTrie, h]

/-! ## Section 3: Alignment & Bounds Safety -/
def WellAlignedBuffer (b : ZedBuffer) : Prop :=
  let ek := bufferElemKind b.kind
  ElemKindWellFormed ek ∧
  match b.repr with
  | .flat ptr ptrAlign _ =>
    ptrAlign > 0 ∧ ptrAlign % elemAlign ek = 0 ∧ ptr % elemAlign ek = 0
  | .wideTrie _ freshPtr freshAlign =>
    freshAlign > 0 ∧ freshAlign % elemAlign ek = 0 ∧ freshPtr % elemAlign ek = 0
def readSliceAt (s : BorrowedSlice) (offset : Nat) : Option Nat :=
  if offset < s.len then s.data[offset]? else none
def readSliceAtInt (s : BorrowedSlice) (offset : Int) : Option Nat :=
  if offset < 0 then none
  else if offset ≥ (s.len : Int) then none
  else s.data[offset.toNat]?
def sliceElemAddr (s : BorrowedSlice) (offset : Nat) : Nat :=
  s.ptr + offset * elemSize s.elemKind
/-- Every borrowed slice satisfies `len >= 0`. -/
theorem borrowedSlice_len_nonneg (s : BorrowedSlice) : (s.len : Int) ≥ 0 :=
  Int.natCast_nonneg s.len
/-- Borrowing any well-aligned buffer preserves `ptr_align % elem_align = 0` and pointer alignment. -/
theorem borrowFlatView_alignment_safe (b : ZedBuffer) (hw : WellAlignedBuffer b) :
    let s := (borrowFlatView b).slice
    elemAlign s.elemKind > 0 ∧ s.ptrAlign % elemAlign s.elemKind = 0 ∧
    s.ptr % elemAlign s.elemKind = 0 := by
  rcases hw with ⟨⟨halPos, _, _⟩, hrepr⟩
  cases h : b.repr with
  | flat ptr ptrAlign buf =>
    simp only [h] at hrepr; simp only [borrowFlatView, h]; exact ⟨halPos, hrepr.2.1, hrepr.2.2⟩
  | wideTrie t freshPtr freshAlign =>
    simp only [h] at hrepr; simp only [borrowFlatView, h]; exact ⟨halPos, hrepr.2.1, hrepr.2.2⟩
theorem mod_add_mul_zero {a b c m : Nat} (ha : a % m = 0) (hc : c % m = 0) :
    (a + b * c) % m = 0 := by
  have h1 : (b * c) % m = 0 := by rw [Nat.mul_mod, hc, Nat.mul_zero, Nat.zero_mod]
  rw [Nat.add_mod, ha, h1]; exact Nat.zero_mod m
/-- Every element address `ptr + i * elem_size` is aligned to `elem_align`. -/
theorem borrowFlatView_elem_addr_aligned (b : ZedBuffer) (hw : WellAlignedBuffer b)
    (offset : Nat) :
    let s := (borrowFlatView b).slice
    sliceElemAddr s offset % elemAlign s.elemKind = 0 := by
  rcases hw with ⟨⟨_, _, hstride⟩, hrepr⟩
  cases h : b.repr with
  | flat ptr ptrAlign buf =>
    simp only [h] at hrepr; simp only [borrowFlatView, sliceElemAddr, h]
    exact mod_add_mul_zero hrepr.2.2 hstride
  | wideTrie t freshPtr freshAlign =>
    simp only [h] at hrepr; simp only [borrowFlatView, sliceElemAddr, h]
    exact mod_add_mul_zero hrepr.2.2 hstride
/-- Out-of-bounds `Nat` offset `>= len` is rejected. -/
theorem readSliceAt_oob_rejected (s : BorrowedSlice) (offset : Nat) (hoob : offset ≥ s.len) :
    readSliceAt s offset = none := by
  simp [readSliceAt, Nat.not_lt.mpr hoob]
/-- Out-of-bounds `Int` offset (`< 0` or `>= len`) is rejected. -/
theorem readSliceAtInt_oob_rejected (s : BorrowedSlice) (offset : Int)
    (hoob : offset < 0 ∨ offset ≥ (s.len : Int)) :
    readSliceAtInt s offset = none := by
  unfold readSliceAtInt
  rcases hoob with hneg | hge
  · simp [hneg]
  · by_cases hneg : offset < 0 <;> simp [hneg, hge]
/-- In-bounds read on a borrowed view succeeds and matches `logicalElems`. -/
theorem readSliceAt_inbounds_matches_logical (b : ZedBuffer) (offset : Nat)
    (hin : offset < (borrowFlatView b).slice.len) :
    readSliceAt (borrowFlatView b).slice offset = (logicalElems b)[offset]? ∧
    (readSliceAt (borrowFlatView b).slice offset).isSome = true := by
  have huniv := borrowFlatView_universal_equiv b
  have hlen : (borrowFlatView b).slice.len = (logicalElems b).length := huniv.1
  have hdata : (borrowFlatView b).slice.data = logicalElems b := huniv.2.1
  have hlt : offset < (logicalElems b).length := by omega
  exact ⟨by simp [readSliceAt, hin, hdata],
         by simp [readSliceAt, hin, hdata, List.getElem?_eq_getElem hlt]⟩

/-! ## Section 4: Read-Only Immutability & RC Soundness -/
def writeSliceAt (s : BorrowedSlice) (offset val : Nat) : Option (List Nat) :=
  if s.readOnly then none
  else if offset < s.len then some (s.data.set offset val)
  else none
/-- Any write through a read-only (`const T *`) borrowed slice is rejected. -/
theorem writeSliceAt_readonly_rejected (s : BorrowedSlice) (hro : s.readOnly = true)
    (offset val : Nat) : writeSliceAt s offset val = none := by
  simp [writeSliceAt, hro]
structure AddrRange where
  base : Nat
  bytes : Nat
  deriving DecidableEq
def DisjointRange (r1 r2 : AddrRange) : Prop :=
  r1.base + r1.bytes ≤ r2.base ∨ r2.base + r2.bytes ≤ r1.base
theorem disjointRange_symm {r1 r2 : AddrRange} (h : DisjointRange r1 r2) :
    DisjointRange r2 r1 :=
  h.elim Or.inr Or.inl
def bufferAddrRange (b : ZedBuffer) : AddrRange :=
  let stride := elemSize (bufferElemKind b.kind)
  match b.repr with
  | .flat ptr _ buf => { base := ptr, bytes := buf.length * stride }
  | .wideTrie t freshPtr _ => { base := freshPtr, bytes := trieLen t * stride }
structure HeapCell where
  buf : ZedBuffer
  rc : Nat
  retainedBorrows : Nat
abbrev Heap := Nat → Option HeapCell
def rcOf (h : Heap) (id : Nat) : Nat := match h id with | some c => c.rc | none => 0
def retainedOf (h : Heap) (id : Nat) : Nat :=
  match h id with | some c => c.retainedBorrows | none => 0
def IsSharedAlias (h : Heap) (id : Nat) : Prop := ∃ c, h id = some c ∧ c.rc ≥ 2
def heapSet (h : Heap) (id : Nat) (cell : HeapCell) : Heap :=
  fun k => if k = id then some cell else h k
theorem heapSet_self (h : Heap) (id : Nat) (cell : HeapCell) :
    heapSet h id cell id = some cell := by simp [heapSet]
theorem heapSet_other (h : Heap) (id k : Nat) (cell : HeapCell) (hne : k ≠ id) :
    heapSet h id cell k = h k := by simp [heapSet, hne]
def pinBorrow (h : Heap) (id : Nat) : Heap :=
  match h id with
  | some c => heapSet h id { c with rc := c.rc + 1, retainedBorrows := c.retainedBorrows + 1 }
  | none => h
def unpinBorrow (h : Heap) (id : Nat) : Heap :=
  match h id with
  | some c => heapSet h id { c with rc := c.rc - 1, retainedBorrows := c.retainedBorrows - 1 }
  | none => h
structure ReadOnlyForeignFn where
  eval : List Nat → Nat
  retainsPtr : Bool
  nonRetaining : retainsPtr = false
def execReadOnlyBorrowedCall (h : Heap) (id : Nat) (f : ReadOnlyForeignFn) :
    Option (Heap × Nat) :=
  match h id with
  | none => none
  | some c =>
    let view := borrowFlatView c.buf
    some (unpinBorrow (pinBorrow h id) id, f.eval view.slice.data)
/-- Pin followed by unpin restores the exact heap state pointwise. -/
theorem unpin_pin_heap_eq (h : Heap) (id : Nat) :
    ∀ k, unpinBorrow (pinBorrow h id) id k = h k := by
  intro k
  cases hid : h id with
  | none => simp [pinBorrow, unpinBorrow, hid]
  | some c =>
    by_cases hki : k = id
    · subst hki; simp [pinBorrow, unpinBorrow, hid, heapSet]
    · simp [pinBorrow, unpinBorrow, hid, heapSet, hki]
/-- Read-only non-retaining `@borrowed` C call preserves RC invariance (`rc_after = rc_before`). -/
theorem ro_borrowed_ffi_rc_invariant (h hAfter : Heap) (id outVal : Nat)
    (f : ReadOnlyForeignFn)
    (hexec : execReadOnlyBorrowedCall h id f = some (hAfter, outVal)) :
    ∀ k, rcOf hAfter k = rcOf h k := by
  cases hid : h id with
  | none => simp [execReadOnlyBorrowedCall, hid] at hexec
  | some c =>
    simp only [execReadOnlyBorrowedCall, hid, Option.some.injEq, Prod.mk.injEq] at hexec
    rcases hexec with ⟨rfl, _⟩; intro k; simp only [rcOf, unpin_pin_heap_eq h id k]
/-- Read-only `@borrowed` C call never mutates any shared (`rc >= 2`) alias. -/
theorem ro_borrowed_ffi_shared_alias_immutable (h hAfter : Heap) (id aliasId outVal : Nat)
    (f : ReadOnlyForeignFn)
    (hexec : execReadOnlyBorrowedCall h id f = some (hAfter, outVal))
    (hshared : IsSharedAlias h aliasId) :
    hAfter aliasId = h aliasId ∧ rcOf hAfter aliasId ≥ 2 ∧
    ∀ c, h aliasId = some c →
      ∃ c', hAfter aliasId = some c' ∧
        logicalElems c'.buf = logicalElems c.buf ∧ c'.rc = c.rc := by
  cases hid : h id with
  | none => simp [execReadOnlyBorrowedCall, hid] at hexec
  | some c0 =>
    simp only [execReadOnlyBorrowedCall, hid, Option.some.injEq, Prod.mk.injEq] at hexec
    rcases hexec with ⟨rfl, _⟩
    have hcell := unpin_pin_heap_eq h id aliasId
    rcases hshared with ⟨cs, hcs, hrc2⟩
    refine ⟨hcell, by simp [rcOf, hcell, hcs, hrc2],
            fun c hc => ⟨c, by rw [hcell, hc], rfl, rfl⟩⟩
/-- Post-return retained pointer count stays `0`, preventing dangling references. -/
theorem ro_borrowed_ffi_no_retention (h hAfter : Heap) (id outVal : Nat)
    (f : ReadOnlyForeignFn)
    (hexec : execReadOnlyBorrowedCall h id f = some (hAfter, outVal))
    (hzero : retainedOf h id = 0) :
    retainedOf hAfter id = 0 ∧ f.retainsPtr = false := by
  cases hid : h id with
  | none => simp [execReadOnlyBorrowedCall, hid] at hexec
  | some c0 =>
    simp only [execReadOnlyBorrowedCall, hid, Option.some.injEq, Prod.mk.injEq] at hexec
    rcases hexec with ⟨rfl, _⟩
    exact ⟨by simpa [retainedOf, unpin_pin_heap_eq h id id] using hzero, f.nonRetaining⟩

/-! ## Section 5: Unique Out-Buffer Soundness & Single-Ownership Linearity -/
def HeapWellFormed (h : Heap) : Prop :=
  (∀ id c, h id = some c → c.rc ≥ 1 ∧ c.buf.bufId = id) ∧
  (∀ id1 id2 c1 c2, id1 ≠ id2 → h id1 = some c1 → h id2 = some c2 →
    DisjointRange (bufferAddrRange c1.buf) (bufferAddrRange c2.buf))
def ZeroAliasing (h : Heap) (id : Nat) : Prop :=
  ∃ c, h id = some c ∧
    ∀ otherId otherCell, otherId ≠ id → h otherId = some otherCell →
      DisjointRange (bufferAddrRange c.buf) (bufferAddrRange otherCell.buf)
def UniqueOwnership (h : Heap) (id : Nat) : Prop :=
  (∃ c, h id = some c ∧ c.rc = 1 ∧ c.retainedBorrows = 0) ∧ ZeroAliasing h id
structure FreshOutAlloc (h : Heap) where
  outId : Nat
  kind : BufferKind
  outPtr : Nat
  outAlign : Nat
  outData : List Nat
  freshId : h outId = none
  elemWf : ElemKindWellFormed (bufferElemKind kind)
  alignOk : outAlign > 0 ∧ outAlign % elemAlign (bufferElemKind kind) = 0 ∧
            outPtr % elemAlign (bufferElemKind kind) = 0
  disjointFromExisting :
    ∀ id c, h id = some c →
      DisjointRange
        { base := outPtr, bytes := outData.length * elemSize (bufferElemKind kind) }
        (bufferAddrRange c.buf)
def freshOutBuffer {h : Heap} (spec : FreshOutAlloc h) : ZedBuffer :=
  { bufId := spec.outId, kind := spec.kind
    repr := .flat spec.outPtr spec.outAlign spec.outData }
def allocUniqueOutBuffer (h : Heap) (spec : FreshOutAlloc h) : Heap :=
  heapSet h spec.outId { buf := freshOutBuffer spec, rc := 1, retainedBorrows := 0 }
/-- Freshly allocated `@foreign` unique output buffer has `rc = 1`, zero aliasing, and linearity. -/
theorem foreign_unique_out_linear_ownership (h : Heap) (spec : FreshOutAlloc h) :
    let h' := allocUniqueOutBuffer h spec
    rcOf h' spec.outId = 1 ∧ UniqueOwnership h' spec.outId ∧
    WellAlignedBuffer (freshOutBuffer spec) := by
  refine ⟨by simp [allocUniqueOutBuffer, rcOf, heapSet], ⟨?_, ?_⟩, ⟨spec.elemWf, spec.alignOk⟩⟩
  · exact ⟨{ buf := freshOutBuffer spec, rc := 1, retainedBorrows := 0 },
      by simp [allocUniqueOutBuffer, heapSet], rfl, rfl⟩
  · refine ⟨{ buf := freshOutBuffer spec, rc := 1, retainedBorrows := 0 },
      by simp [allocUniqueOutBuffer, heapSet], ?_⟩
    intro otherId otherCell hne hother
    rw [allocUniqueOutBuffer, heapSet_other h spec.outId otherId _ hne] at hother
    exact spec.disjointFromExisting otherId otherCell hother
/-- Allocating a unique output buffer preserves global `HeapWellFormed`. -/
theorem foreign_unique_out_preserves_wf (h : Heap) (spec : FreshOutAlloc h)
    (hwf : HeapWellFormed h) : HeapWellFormed (allocUniqueOutBuffer h spec) := by
  rcases hwf with ⟨hrcId, hdisj⟩
  refine ⟨?_, ?_⟩
  · intro id c hc
    by_cases heq : id = spec.outId
    · subst heq; simp only [allocUniqueOutBuffer, heapSet_self, Option.some.injEq] at hc
      subst hc; exact ⟨Nat.le_refl 1, rfl⟩
    · rw [allocUniqueOutBuffer, heapSet_other h spec.outId id _ heq] at hc; exact hrcId id c hc
  · intro id1 id2 c1 c2 hne hc1 hc2
    by_cases h1 : id1 = spec.outId
    · subst h1; have h2 : id2 ≠ spec.outId := Ne.symm hne
      simp only [allocUniqueOutBuffer, heapSet_self, Option.some.injEq] at hc1
      rw [allocUniqueOutBuffer, heapSet_other h spec.outId id2 _ h2] at hc2
      subst hc1; exact spec.disjointFromExisting id2 c2 hc2
    · by_cases h2 : id2 = spec.outId
      · subst h2
        rw [allocUniqueOutBuffer, heapSet_other h spec.outId id1 _ h1] at hc1
        simp only [allocUniqueOutBuffer, heapSet_self, Option.some.injEq] at hc2
        subst hc2; exact disjointRange_symm (spec.disjointFromExisting id1 c1 hc1)
      · rw [allocUniqueOutBuffer, heapSet_other h spec.outId id1 _ h1] at hc1
        rw [allocUniqueOutBuffer, heapSet_other h spec.outId id2 _ h2] at hc2
        exact hdisj id1 id2 c1 c2 hne hc1 hc2
/-- Allocating a unique output buffer leaves every pre-existing heap cell and RC unchanged. -/
theorem foreign_unique_out_preserves_existing (h : Heap) (spec : FreshOutAlloc h)
    (id : Nat) (hne : id ≠ spec.outId) :
    allocUniqueOutBuffer h spec id = h id ∧
    rcOf (allocUniqueOutBuffer h spec) id = rcOf h id := by
  have hcell := heapSet_other h spec.outId id
    { buf := freshOutBuffer spec, rc := 1, retainedBorrows := 0 } hne
  exact ⟨hcell, by simp [allocUniqueOutBuffer, rcOf, hcell]⟩
def mutateUniqueInPlace (h : Heap) (id offset val : Nat) : Option Heap :=
  match h id with
  | some c =>
    if c.rc = 1 then
      match c.buf.repr with
      | .flat ptr ptrAlign buf =>
        if offset < buf.length then
          let b' : ZedBuffer := { c.buf with repr := .flat ptr ptrAlign (buf.set offset val) }
          some (heapSet h id { c with buf := b' })
        else none
      | .wideTrie _ _ _ => none
    else none
  | none => none
/-- In-place mutation on the returned unique out-buffer preserves `rc = 1` and zero aliasing. -/
theorem foreign_unique_out_inplace_mut_sound (h : Heap) (spec : FreshOutAlloc h)
    (offset val : Nat) (hin : offset < spec.outData.length) :
    let h1 := allocUniqueOutBuffer h spec
    ∃ h2, mutateUniqueInPlace h1 spec.outId offset val = some h2 ∧
      UniqueOwnership h2 spec.outId ∧
      (∀ otherId, otherId ≠ spec.outId → h2 otherId = h1 otherId) := by
  intro h1
  let b' : ZedBuffer := {
    bufId := spec.outId, kind := spec.kind
    repr := .flat spec.outPtr spec.outAlign (spec.outData.set offset val) }
  let c' : HeapCell := { buf := b', rc := 1, retainedBorrows := 0 }
  refine ⟨heapSet h1 spec.outId c',
    by simp [h1, allocUniqueOutBuffer, mutateUniqueInPlace, freshOutBuffer, heapSet, hin, c', b'],
    ⟨⟨c', heapSet_self h1 spec.outId c', rfl, rfl⟩, ?_⟩,
    fun otherId hne => heapSet_other h1 spec.outId otherId c' hne⟩
  refine ⟨c', heapSet_self h1 spec.outId c', ?_⟩
  intro otherId otherCell hne hother
  rw [heapSet_other h1 spec.outId otherId c' hne] at hother
  rw [show h1 = allocUniqueOutBuffer h spec from rfl,
    allocUniqueOutBuffer, heapSet_other h spec.outId otherId _ hne] at hother
  have hrange : bufferAddrRange c'.buf =
      { base := spec.outPtr,
        bytes := spec.outData.length * elemSize (bufferElemKind spec.kind) } := by
    simp [c', b', bufferAddrRange]
  rw [hrange]; exact spec.disjointFromExisting otherId otherCell hother

/-! ## Section 6: Master End-to-End Zero-Copy Borrowed FFI Soundness Theorem -/
/-- Master Theorem combining flattening equivalence, alignment/bounds safety, read-only RC
    invariance & shared-alias immutability, and unique (`rc = 1`) out-buffer linearity. -/
theorem w107_zero_copy_borrowed_ffi_master_sound
    (h hMid : Heap) (inId outVal : Nat) (f : ReadOnlyForeignFn)
    (hwf : HeapWellFormed h)
    (hinCell : ∃ c, h inId = some c ∧ WellAlignedBuffer c.buf)
    (hexec : execReadOnlyBorrowedCall h inId f = some (hMid, outVal))
    (spec : FreshOutAlloc hMid) :
    let hFinal := allocUniqueOutBuffer hMid spec
    (∀ k, rcOf hMid k = rcOf h k) ∧
    (∀ aliasId, IsSharedAlias h aliasId → hMid aliasId = h aliasId) ∧
    (∀ c, h inId = some c →
      let res := borrowFlatView c.buf
      (res.slice.len : Int) ≥ 0 ∧
      res.slice.ptrAlign % elemAlign res.slice.elemKind = 0 ∧
      res.slice.readOnly = true ∧
      (∀ i, i < res.slice.len → readSliceAt res.slice i = (logicalElems c.buf)[i]?) ∧
      (∀ i, i ≥ res.slice.len → readSliceAt res.slice i = none)) ∧
    rcOf hFinal spec.outId = 1 ∧ UniqueOwnership hFinal spec.outId ∧ HeapWellFormed hFinal := by
  have hrc := ro_borrowed_ffi_rc_invariant h hMid inId outVal f hexec
  have hwfMid : HeapWellFormed hMid := by
    cases hid : h inId with
    | none => simp [execReadOnlyBorrowedCall, hid] at hexec
    | some c0 =>
      simp only [execReadOnlyBorrowedCall, hid, Option.some.injEq, Prod.mk.injEq] at hexec
      rcases hexec with ⟨rfl, _⟩
      simpa [funext (unpin_pin_heap_eq h inId)] using hwf
  have hout := foreign_unique_out_linear_ownership hMid spec
  refine ⟨hrc, ?_, ?_, hout.1, hout.2.1, foreign_unique_out_preserves_wf hMid spec hwfMid⟩
  · intro aliasId hshared
    exact (ro_borrowed_ffi_shared_alias_immutable h hMid inId aliasId outVal f hexec hshared).1
  · intro c hc
    rcases hinCell with ⟨c0, hc0, halign0⟩
    have hceq : c = c0 := Option.some.inj (hc.symm.trans hc0)
    subst hceq
    have halign := borrowFlatView_alignment_safe c.buf halign0
    have huniv := borrowFlatView_universal_equiv c.buf
    exact ⟨borrowedSlice_len_nonneg _, halign.2.1, huniv.2.2.1,
      fun i hi => (readSliceAt_inbounds_matches_logical c.buf i hi).1,
      fun i hi => readSliceAt_oob_rejected _ i hi⟩

end ZedVerify.W107ZeroCopyBorrowedFfiSound
