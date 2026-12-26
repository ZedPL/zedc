/-!
# Wasm32 Linear-Memory `(ptr, len)` Slice Bounds & Disjointness Safety

Standalone zero-trust Lean 4 formalization (`Init` only, kernel-checked, `--trust=0`)
modeling the browser playground Wasm32 linear-memory ABI in:
- `docs/site/wasm/playground_mem.zed` (`pg_valid_span`, `pg_align8`, `pack_ptr_len`,
  `pg_mem_alloc`, `pg_mem_dealloc`, `pg_disjoint_out_ptr`)
- `docs/site/runtime/playground_wasm.js` (`invoke` host/guest buffer lifecycle)

Proves bounds safety (`ptr + len ≤ memSize`), frame non-interference and write
commutativity for disjoint slices, 8-byte alignment and `(ptr << 32) | len` ABI
packing injectivity, `PgArena` (`bump` + `reuse` + `dealloc`) invariant preservation,
end-to-end playground `invoke` roundtrip safety, and 3 negative-control counterexamples.
-/

namespace ZedWasmLinmemSliceBounds

/-! ## 1. Wasm32 Playground Constants & Slice Predicates -/

def PG_HEAP_BASE  : Nat := 65536
def PG_OUT_BASE   : Nat := 8388608
def PG_HEAP_LIMIT : Nat := 16777216
def PG_ALIGN      : Nat := 8
def U32_LIMIT     : Nat := 4294967296

structure Slice where
  ptr : Nat
  len : Nat
  deriving DecidableEq, Repr

namespace Slice

def contains (s : Slice) (addr : Nat) : Prop := s.ptr ≤ addr ∧ addr < s.ptr + s.len
def inBounds (memSize : Nat) (s : Slice) : Prop := s.ptr + s.len ≤ memSize
def inHeap (heapBase memSize : Nat) (s : Slice) : Prop :=
  heapBase ≤ s.ptr ∧ s.ptr + s.len ≤ memSize
def disjoint (a b : Slice) : Prop := a.ptr + a.len ≤ b.ptr ∨ b.ptr + b.len ≤ a.ptr

theorem inBounds_addr_lt {memSize : Nat} {s : Slice} {addr : Nat}
    (hb : s.inBounds memSize) (hc : s.contains addr) : addr < memSize := by
  unfold inBounds at hb; unfold contains at hc; omega

theorem inBounds_offset_lt {memSize : Nat} {s : Slice} {i : Nat}
    (hb : s.inBounds memSize) (hi : i < s.len) : s.ptr + i < memSize := by
  unfold inBounds at hb; omega

theorem disjoint_symm {a b : Slice} : a.disjoint b ↔ b.disjoint a := Or.comm

theorem disjoint_no_shared_addr {a b : Slice} (hd : a.disjoint b) (addr : Nat) :
    ¬ (a.contains addr ∧ b.contains addr) := by
  unfold disjoint at hd; unfold contains; omega

theorem disjoint_iff_no_shared_addr {a b : Slice} (ha : 0 < a.len) (hb : 0 < b.len) :
    a.disjoint b ↔ ∀ addr, ¬ (a.contains addr ∧ b.contains addr) := by
  constructor
  · exact disjoint_no_shared_addr
  · intro h
    by_cases hle : a.ptr ≤ b.ptr
    · left; by_cases hgt : a.ptr + a.len ≤ b.ptr
      · exact hgt
      · exfalso; exact h b.ptr ⟨by unfold contains; omega, by unfold contains; omega⟩
    · right; by_cases hgt : b.ptr + b.len ≤ a.ptr
      · exact hgt
      · exfalso; exact h a.ptr ⟨by unfold contains; omega, by unfold contains; omega⟩

theorem subslice_inBounds {memSize off subLen : Nat} {s : Slice}
    (hb : s.inBounds memSize) (hsub : off + subLen ≤ s.len) :
    (Slice.mk (s.ptr + off) subLen).inBounds memSize := by
  unfold inBounds at hb ⊢; dsimp only; omega

theorem subslice_disjoint_left {a b : Slice} {off subLen : Nat}
    (hd : a.disjoint b) (hsub : off + subLen ≤ a.len) :
    (Slice.mk (a.ptr + off) subLen).disjoint b := by
  unfold disjoint at hd ⊢; dsimp only; omega

theorem shrink_disjoint {a b : Slice} {la lb : Nat}
    (hd : a.disjoint b) (hla : la ≤ a.len) (hlb : lb ≤ b.len) :
    (Slice.mk a.ptr la).disjoint (Slice.mk b.ptr lb) := by
  unfold disjoint at hd ⊢; dsimp only; omega

end Slice

/-! ## 2. Linear Memory Byte Store & Disjoint Read/Write Non-Interference -/

abbrev LinMem := Nat → UInt8

def writeBytes (mem : LinMem) (ptr : Nat) : List UInt8 → LinMem
  | [] => mem
  | b :: bs => writeBytes (fun a => if a = ptr then b else mem a) (ptr + 1) bs

def readBytes (mem : LinMem) (ptr : Nat) : Nat → List UInt8
  | 0 => []
  | n + 1 => mem ptr :: readBytes mem (ptr + 1) n

theorem readBytes_length (mem : LinMem) (ptr len : Nat) :
    (readBytes mem ptr len).length = len := by
  induction len generalizing ptr with
  | zero => rfl
  | succ n ih => simp [readBytes, ih]

theorem writeBytes_outside (mem : LinMem) (ptr : Nat) (bs : List UInt8) (addr : Nat)
    (hout : addr < ptr ∨ ptr + bs.length ≤ addr) :
    writeBytes mem ptr bs addr = mem addr := by
  induction bs generalizing mem ptr with
  | nil => rfl
  | cons b tl ih =>
      simp only [writeBytes, List.length_cons] at hout ⊢
      have hne : addr ≠ ptr := by omega
      rw [ih _ (ptr + 1) (by omega)]; simp [hne]

theorem writeBytes_inside (mem : LinMem) (ptr : Nat) (bs : List UInt8) (i : Nat)
    (hi : i < bs.length) : writeBytes mem ptr bs (ptr + i) = bs[i] := by
  induction bs generalizing mem ptr i with
  | nil => cases hi
  | cons b tl ih =>
      cases i with
      | zero =>
          simp only [writeBytes, Nat.add_zero, List.getElem_cons_zero]
          rw [writeBytes_outside _ (ptr + 1) tl ptr (Or.inl (Nat.lt_succ_self ptr))]; simp
      | succ k =>
          simp only [writeBytes, List.getElem_cons_succ]
          have hidx : ptr + (k + 1) = (ptr + 1) + k := by omega
          rw [hidx]; exact ih _ (ptr + 1) k (Nat.lt_of_succ_lt_succ hi)

theorem readBytes_eq_of_pointwise {m1 m2 : LinMem} (ptr len : Nat)
    (h : ∀ a, ptr ≤ a → a < ptr + len → m1 a = m2 a) :
    readBytes m1 ptr len = readBytes m2 ptr len := by
  induction len generalizing ptr with
  | zero => rfl
  | succ n ih =>
      simp only [readBytes]; congr 1
      · exact h ptr (Nat.le_refl ptr) (by omega)
      · exact ih (ptr + 1) (fun a hlo hhi => h a (by omega) (by omega))

theorem readBytes_writeBytes_same (mem : LinMem) (ptr : Nat) (bs : List UInt8) :
    readBytes (writeBytes mem ptr bs) ptr bs.length = bs := by
  induction bs generalizing mem ptr with
  | nil => rfl
  | cons b tl ih =>
      simp only [List.length_cons, readBytes, writeBytes]; congr 1
      · rw [writeBytes_outside _ (ptr + 1) tl ptr (Or.inl (Nat.lt_succ_self ptr))]; simp
      · exact ih _ (ptr + 1)

theorem readBytes_writeBytes_disjoint (mem : LinMem) (rPtr rLen wPtr : Nat) (bs : List UInt8)
    (hdisj : Slice.disjoint ⟨rPtr, rLen⟩ ⟨wPtr, bs.length⟩) :
    readBytes (writeBytes mem wPtr bs) rPtr rLen = readBytes mem rPtr rLen := by
  apply readBytes_eq_of_pointwise; intro a hlo hhi
  apply writeBytes_outside; unfold Slice.disjoint at hdisj; dsimp only at hdisj; omega

theorem writeBytes_comm_disjoint (mem : LinMem) (p1 p2 : Nat) (d1 d2 : List UInt8)
    (hdisj : Slice.disjoint ⟨p1, d1.length⟩ ⟨p2, d2.length⟩) :
    writeBytes (writeBytes mem p1 d1) p2 d2 = writeBytes (writeBytes mem p2 d2) p1 d1 := by
  funext addr; unfold Slice.disjoint at hdisj; dsimp only at hdisj
  by_cases h1 : p1 ≤ addr ∧ addr < p1 + d1.length
  · rw [writeBytes_outside _ p2 d2 addr (by omega)]
    have heq1 : p1 + (addr - p1) = addr := by omega
    rw [← heq1, writeBytes_inside mem p1 d1 (addr - p1) (by omega),
        writeBytes_inside (writeBytes mem p2 d2) p1 d1 (addr - p1) (by omega)]
  · by_cases h2 : p2 ≤ addr ∧ addr < p2 + d2.length
    · rw [writeBytes_outside _ p1 d1 addr (by omega)]
      have heq2 : p2 + (addr - p2) = addr := by omega
      rw [← heq2, writeBytes_inside (writeBytes mem p1 d1) p2 d2 (addr - p2) (by omega),
          writeBytes_inside mem p2 d2 (addr - p2) (by omega)]
    · rw [writeBytes_outside _ p2 d2 addr (by omega), writeBytes_outside _ p1 d1 addr (by omega),
          writeBytes_outside _ p1 d1 addr (by omega), writeBytes_outside _ p2 d2 addr (by omega)]

def checkedRead (memSize : Nat) (mem : LinMem) (ptr len : Nat) : Option (List UInt8) :=
  if ptr + len ≤ memSize then some (readBytes mem ptr len) else none

def checkedWrite (memSize : Nat) (mem : LinMem) (ptr : Nat) (bs : List UInt8) : Option LinMem :=
  if ptr + bs.length ≤ memSize then some (writeBytes mem ptr bs) else none

theorem checkedWrite_checkedRead_disjoint_frame
    {memSize rPtr rLen wPtr : Nat} {mem : LinMem} {bs : List UInt8}
    (hr : Slice.inBounds memSize ⟨rPtr, rLen⟩)
    (hw : Slice.inBounds memSize ⟨wPtr, bs.length⟩)
    (hdisj : Slice.disjoint ⟨rPtr, rLen⟩ ⟨wPtr, bs.length⟩) :
    ∃ mem', checkedWrite memSize mem wPtr bs = some mem' ∧
      checkedRead memSize mem' wPtr bs.length = some bs ∧
      checkedRead memSize mem' rPtr rLen = checkedRead memSize mem rPtr rLen := by
  unfold Slice.inBounds at hr hw; dsimp only at hr hw
  refine ⟨writeBytes mem wPtr bs, by simp [checkedWrite, hw],
    by simp [checkedRead, hw, readBytes_writeBytes_same],
    by simp [checkedRead, hr, readBytes_writeBytes_disjoint mem rPtr rLen wPtr bs hdisj]⟩

/-! ## 3. 8-Byte Alignment & Packed `(ptr << 32) | len` ABI Word Roundtrip -/

def pgAlign8 (size : Nat) : Nat :=
  if size ≤ PG_ALIGN then PG_ALIGN else ((size + PG_ALIGN - 1) / PG_ALIGN) * PG_ALIGN

theorem pgAlign8_ge (size : Nat) : size ≤ pgAlign8 size := by unfold pgAlign8 PG_ALIGN; split <;> omega
theorem pgAlign8_pos (size : Nat) : PG_ALIGN ≤ pgAlign8 size := by unfold pgAlign8 PG_ALIGN; split <;> omega
theorem pgAlign8_aligned (size : Nat) : pgAlign8 size % PG_ALIGN = 0 := by
  unfold pgAlign8 PG_ALIGN; split
  · decide
  · exact Nat.mul_mod_left _ 8

def packPtrLen (ptr len : Nat) : Nat := (ptr % U32_LIMIT) * U32_LIMIT + (len % U32_LIMIT)
def unpackPtr (w : Nat) : Nat := (w / U32_LIMIT) % U32_LIMIT
def unpackLen (w : Nat) : Nat := w % U32_LIMIT

theorem unpackPtr_packPtrLen {ptr len : Nat} (hp : ptr < U32_LIMIT) :
    unpackPtr (packPtrLen ptr len) = ptr := by
  unfold unpackPtr packPtrLen; unfold U32_LIMIT at hp ⊢; omega

theorem unpackLen_packPtrLen {ptr len : Nat} (hl : len < U32_LIMIT) :
    unpackLen (packPtrLen ptr len) = len := by
  unfold unpackLen packPtrLen; unfold U32_LIMIT at hl ⊢; omega

theorem pack_inBounds_u32_safe {s : Slice} (hb : s.inBounds PG_HEAP_LIMIT) :
    unpackPtr (packPtrLen s.ptr s.len) = s.ptr ∧ unpackLen (packPtrLen s.ptr s.len) = s.len := by
  unfold Slice.inBounds PG_HEAP_LIMIT at hb
  exact ⟨unpackPtr_packPtrLen (by unfold U32_LIMIT; omega),
         unpackLen_packPtrLen (by unfold U32_LIMIT; omega)⟩

/-! ## 4. Arena Allocator (`PgArena`: Bump + Free-List Reuse + Dealloc) -/

structure PgBlock where
  ptr    : Nat
  cap    : Nat
  reqLen : Nat
  live   : Bool
  deriving DecidableEq, Repr

def PgBlock.capSlice (b : PgBlock) : Slice := ⟨b.ptr, b.cap⟩
def PgBlock.reqSlice (b : PgBlock) : Slice := ⟨b.ptr, b.reqLen⟩

structure PgArena where
  heapBase : Nat
  memSize  : Nat
  nextPtr  : Nat
  blocks   : List PgBlock
  deriving DecidableEq, Repr

def PgArena.WellFormed (a : PgArena) : Prop :=
  a.heapBase ≤ a.nextPtr ∧ a.nextPtr ≤ a.memSize ∧
  (∀ i (hi : i < a.blocks.length),
    let b := a.blocks[i]
    a.heapBase ≤ b.ptr ∧ 0 < b.cap ∧ b.reqLen ≤ b.cap ∧ b.ptr + b.cap ≤ a.nextPtr) ∧
  (∀ i j (hi : i < a.blocks.length) (hj : j < a.blocks.length),
    i ≠ j → (a.blocks[i]).capSlice.disjoint (a.blocks[j]).capSlice)

def arenaInit (heapBase memSize : Nat) : PgArena := ⟨heapBase, memSize, heapBase, []⟩

theorem arenaInit_wf {heapBase memSize : Nat} (h : heapBase ≤ memSize) :
    (arenaInit heapBase memSize).WellFormed :=
  ⟨Nat.le_refl _, h, fun _ hi => by simp [arenaInit] at hi, fun _ _ hi _ _ => by simp [arenaInit] at hi⟩

def arenaBumpAlloc (a : PgArena) (size : Nat) : Option (PgArena × Nat) :=
  let need := pgAlign8 size
  if a.nextPtr + need ≤ a.memSize then
    some ({ a with nextPtr := a.nextPtr + need, blocks := a.blocks ++ [⟨a.nextPtr, need, size, true⟩] }, a.nextPtr)
  else none

theorem arenaBumpAlloc_preserves_wf {a a' : PgArena} {size ptr : Nat}
    (hwf : a.WellFormed) (hall : arenaBumpAlloc a size = some (a', ptr)) :
    a'.WellFormed ∧ (Slice.mk ptr size).inHeap a.heapBase a.memSize ∧
    (∀ i (hi : i < a.blocks.length), (Slice.mk ptr size).disjoint (a.blocks[i]).capSlice) := by
  rcases hwf with ⟨hbase, hlim, hblks, hdisj⟩
  unfold arenaBumpAlloc at hall; dsimp only at hall
  split at hall
  · rename_i hfit; injection hall with heq; cases heq
    have hge := pgAlign8_ge size
    have hpos : 0 < pgAlign8 size := by have := pgAlign8_pos size; unfold PG_ALIGN at this; omega
    refine ⟨⟨by dsimp only; omega, hfit, ?_, ?_⟩, ⟨hbase, by dsimp only; omega⟩, ?_⟩
    · intro i hi; simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < a.blocks.length
      · dsimp only; rw [List.getElem_append_left hlt]; have hb := hblks i hlt
        exact ⟨hb.1, hb.2.1, hb.2.2.1, by omega⟩
      · have hiEq : i = a.blocks.length := by omega
        subst hiEq; dsimp only
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
        exact ⟨hbase, hpos, hge, Nat.le_refl _⟩
    · intro i j hi hj hne; simp only [List.length_append, List.length_singleton] at hi hj; dsimp only
      by_cases hli : i < a.blocks.length <;> by_cases hlj : j < a.blocks.length
      · rw [List.getElem_append_left hli, List.getElem_append_left hlj]; exact hdisj i j hli hlj hne
      · have hjEq : j = a.blocks.length := by omega
        subst hjEq; rw [List.getElem_append_left hli]
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
        exact Or.inl (hblks i hli).2.2.2
      · have hiEq : i = a.blocks.length := by omega
        subst hiEq; rw [List.getElem_append_left hlj]
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
        exact Or.inr (hblks j hlj).2.2.2
      · omega
    · intro i hi; exact Or.inr (hblks i hi).2.2.2
  · cases hall

private theorem capSlice_set_preserves (bs : List PgBlock) (bi : Nat) (hbi : bi < bs.length)
    (reqLen : Nat) (live : Bool) (k : Nat) (hk : k < bs.length) :
    let blk := PgBlock.mk bs[bi].ptr bs[bi].cap reqLen live
    ((bs.set bi blk)[k]'(by rw [List.length_set]; exact hk)).capSlice = bs[k].capSlice := by
  dsimp only
  by_cases h : k = bi
  · subst h; rw [List.getElem_set_self]; rfl
  · rw [List.getElem_set_ne (Ne.symm h)]

def arenaReuseAlloc (a : PgArena) (bi size : Nat) : Option (PgArena × Nat) :=
  if hbi : bi < a.blocks.length then
    let old := a.blocks[bi]
    if !old.live && pgAlign8 size ≤ old.cap then
      some ({ a with blocks := a.blocks.set bi (PgBlock.mk old.ptr old.cap size true) }, old.ptr)
    else none
  else none

theorem arenaReuseAlloc_preserves_wf {a a' : PgArena} {bi size ptr : Nat}
    (hwf : a.WellFormed) (hall : arenaReuseAlloc a bi size = some (a', ptr)) :
    a'.WellFormed ∧ (Slice.mk ptr size).inHeap a.heapBase a.memSize ∧
    (∀ i (hi : i < a.blocks.length), a.blocks[i].live = true →
      (Slice.mk ptr size).disjoint a.blocks[i].capSlice) := by
  rcases hwf with ⟨hbase, hlim, hblks, hdisj⟩
  unfold arenaReuseAlloc at hall; split at hall
  · rename_i hbi; dsimp only at hall; split at hall
    · rename_i hcond; injection hall with heq; cases heq
      have hc : a.blocks[bi].live = false ∧ pgAlign8 size ≤ a.blocks[bi].cap := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond; exact hcond
      have hge := pgAlign8_ge size; have hold := hblks bi hbi
      refine ⟨⟨hbase, hlim, ?_, ?_⟩, ⟨hold.1, by dsimp only; omega⟩, ?_⟩
      · intro i hi; dsimp only at hi ⊢; rw [List.length_set] at hi
        by_cases heqi : i = bi
        · subst heqi; rw [List.getElem_set_self]; exact ⟨hold.1, hold.2.1, by dsimp only; omega, hold.2.2.2⟩
        · rw [List.getElem_set_ne (Ne.symm heqi)]; exact hblks i hi
      · intro i j hi hj hne; dsimp only at hi hj ⊢; rw [List.length_set] at hi hj
        rw [capSlice_set_preserves a.blocks bi hbi size true i hi,
            capSlice_set_preserves a.blocks bi hbi size true j hj]
        exact hdisj i j hi hj hne
      · intro i hi hlive
        have hne : bi ≠ i := fun h => by subst h; rw [hc.1] at hlive; cases hlive
        exact Slice.shrink_disjoint (hdisj bi i hbi hi hne) (by dsimp only [PgBlock.capSlice]; omega) (Nat.le_refl _)
    · cases hall
  · cases hall

def arenaDealloc (a : PgArena) (bi : Nat) : Option PgArena :=
  if hbi : bi < a.blocks.length then
    let old := a.blocks[bi]
    if old.live then some { a with blocks := a.blocks.set bi (PgBlock.mk old.ptr old.cap 0 false) }
    else none
  else none

theorem arenaDealloc_preserves_wf {a a' : PgArena} {bi : Nat}
    (hwf : a.WellFormed) (hde : arenaDealloc a bi = some a') : a'.WellFormed := by
  rcases hwf with ⟨hbase, hlim, hblks, hdisj⟩
  unfold arenaDealloc at hde; split at hde
  · rename_i hbi; dsimp only at hde; split at hde
    · injection hde with heq; cases heq; have hold := hblks bi hbi
      refine ⟨hbase, hlim, ?_, ?_⟩
      · intro i hi; dsimp only at hi ⊢; rw [List.length_set] at hi
        by_cases heqi : i = bi
        · subst heqi; rw [List.getElem_set_self]; exact ⟨hold.1, hold.2.1, Nat.zero_le _, hold.2.2.2⟩
        · rw [List.getElem_set_ne (Ne.symm heqi)]; exact hblks i hi
      · intro i j hi hj hne; dsimp only at hi hj ⊢; rw [List.length_set] at hi hj
        rw [capSlice_set_preserves a.blocks bi hbi 0 false i hi,
            capSlice_set_preserves a.blocks bi hbi 0 false j hj]
        exact hdisj i j hi hj hne
    · cases hde
  · cases hde

theorem wf_distinct_blocks_inBounds_and_disjoint {a : PgArena} (hwf : a.WellFormed)
    {i j : Nat} (hi : i < a.blocks.length) (hj : j < a.blocks.length) (hne : i ≠ j) :
    (a.blocks[i]).reqSlice.inBounds a.memSize ∧
    (a.blocks[j]).reqSlice.inBounds a.memSize ∧
    (a.blocks[i]).reqSlice.disjoint (a.blocks[j]).reqSlice := by
  rcases hwf with ⟨_, hlim, hblks, hdisj⟩
  have hbi := hblks i hi; have hbj := hblks j hj
  exact ⟨by unfold PgBlock.reqSlice Slice.inBounds; dsimp only; omega,
         by unfold PgBlock.reqSlice Slice.inBounds; dsimp only; omega,
         Slice.shrink_disjoint (hdisj i j hi hj hne) hbi.2.2.1 hbj.2.2.1⟩

/-! ## 5. Stateless Output Region & End-to-End Browser Playground ABI Safety -/

def pgDisjointOutPtr (inPtr outLen : Nat) : Option Nat :=
  let need := pgAlign8 outLen
  let cand := if inPtr ≥ PG_OUT_BASE then PG_HEAP_BASE else PG_OUT_BASE
  if cand + need ≤ PG_HEAP_LIMIT then some cand else none

theorem pgDisjointOutPtr_lower_input_safe {inPtr inLen outLen outPtr : Nat}
    (hinLt : inPtr < PG_OUT_BASE) (hinHi : inPtr + inLen ≤ PG_OUT_BASE)
    (hout : pgDisjointOutPtr inPtr outLen = some outPtr) :
    (Slice.mk outPtr outLen).inHeap PG_HEAP_BASE PG_HEAP_LIMIT ∧
    (Slice.mk inPtr inLen).disjoint (Slice.mk outPtr outLen) := by
  unfold pgDisjointOutPtr at hout
  have hnotge : ¬ (inPtr ≥ PG_OUT_BASE) := by omega
  simp only [hnotge, ↓reduceIte] at hout
  split at hout
  · rename_i hfit; injection hout with hptr; subst hptr
    have hge := pgAlign8_ge outLen
    exact ⟨⟨by unfold PG_HEAP_BASE PG_OUT_BASE; dsimp only; omega, by dsimp only; omega⟩,
           Or.inl hinHi⟩
  · cases hout

theorem playground_invoke_disjoint_rw_safe
    {a a1 a2 : PgArena} {inPtr outPtr : Nat} {inPayload outPayload : List UInt8}
    {mem0 : LinMem} (hwf0 : a.WellFormed)
    (hallocIn : arenaBumpAlloc a inPayload.length = some (a1, inPtr))
    (hallocOut : arenaBumpAlloc a1 outPayload.length = some (a2, outPtr)) :
    ∃ mem1 mem2,
      checkedWrite a.memSize mem0 inPtr inPayload = some mem1 ∧
      checkedWrite a.memSize mem1 outPtr outPayload = some mem2 ∧
      checkedRead a.memSize mem2 outPtr outPayload.length = some outPayload ∧
      checkedRead a.memSize mem2 inPtr inPayload.length = some inPayload := by
  have ⟨hwf1, hinHeap, _⟩ := arenaBumpAlloc_preserves_wf hwf0 hallocIn
  have ⟨_, houtHeap, houtDisj⟩ := arenaBumpAlloc_preserves_wf hwf1 hallocOut
  unfold arenaBumpAlloc at hallocIn; dsimp only at hallocIn
  split at hallocIn
  · injection hallocIn with heq; cases heq
    have hlenA1 : a.blocks.length <
        (a.blocks ++ [PgBlock.mk a.nextPtr (pgAlign8 inPayload.length) inPayload.length true]).length := by simp
    have hdisjCap := houtDisj a.blocks.length hlenA1
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton] at hdisjCap
    have hdisj : (Slice.mk a.nextPtr inPayload.length).disjoint (Slice.mk outPtr outPayload.length) :=
      Slice.disjoint_symm.mp (Slice.shrink_disjoint hdisjCap (Nat.le_refl _) (pgAlign8_ge inPayload.length))
    have hinB : a.nextPtr + inPayload.length ≤ a.memSize := hinHeap.2
    have houtB : outPtr + outPayload.length ≤ a.memSize := houtHeap.2
    refine ⟨writeBytes mem0 a.nextPtr inPayload,
            writeBytes (writeBytes mem0 a.nextPtr inPayload) outPtr outPayload,
            by simp [checkedWrite, hinB], by simp [checkedWrite, houtB],
            by simp [checkedRead, houtB, readBytes_writeBytes_same],
            by simp [checkedRead, hinB,
                 readBytes_writeBytes_disjoint _ a.nextPtr inPayload.length outPtr outPayload hdisj,
                 readBytes_writeBytes_same]⟩
  · cases hallocIn

/-! ## 6. Negative-Control Counterexample Theorems -/

/-- Counterexample 1: An out-of-bounds slice fails `inBounds` and `checkedRead` returns `none`. -/
theorem neg_control_oob_slice_fails_bounds (mem : LinMem) :
    ¬ (Slice.mk (PG_HEAP_LIMIT - 4) 8).inBounds PG_HEAP_LIMIT ∧
    checkedRead PG_HEAP_LIMIT mem (PG_HEAP_LIMIT - 4) 8 = none := by
  refine ⟨by unfold Slice.inBounds PG_HEAP_LIMIT; dsimp only; omega, ?_⟩
  have hnot : ¬ ((PG_HEAP_LIMIT - 4) + 8 ≤ PG_HEAP_LIMIT) := by unfold PG_HEAP_LIMIT; omega
  simp [checkedRead, hnot]

/-- Counterexample 2: Without disjointness, writing to an overlapping slice corrupts reads. -/
theorem neg_control_overlapping_write_corrupts_read :
    let mem0 : LinMem := fun _ => 0
    let wSlice : Slice := ⟨100, 4⟩
    let rSlice : Slice := ⟨102, 4⟩
    let payload : List UInt8 := [1, 2, 3, 4]
    ¬ wSlice.disjoint rSlice ∧
    readBytes (writeBytes mem0 wSlice.ptr payload) rSlice.ptr rSlice.len ≠
      readBytes mem0 rSlice.ptr rSlice.len := by
  refine ⟨by unfold Slice.disjoint; dsimp only; omega, by decide⟩

/-- Counterexample 3: Without `ptr < 2^32`, packed `(ptr << 32) | len` loses the high bit. -/
theorem neg_control_u32_overflow_breaks_unpack :
    unpackPtr (packPtrLen (U32_LIMIT + PG_HEAP_BASE) 16) ≠ U32_LIMIT + PG_HEAP_BASE := by
  unfold unpackPtr packPtrLen U32_LIMIT PG_HEAP_BASE; decide

end ZedWasmLinmemSliceBounds
