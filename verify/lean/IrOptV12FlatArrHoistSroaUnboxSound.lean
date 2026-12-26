/-
  IrOptV12FlatArrHoistSroaUnboxSound.lean
  Soundness of V12 Flat-Array Pointer Hoist & Non-Escaping SROA Unboxing.

  Zero-trust Lean 4.36 formalization (pure Lean 4 core + Init, zero external imports):
    1. Flat-array memory model, `checkedRead`, and `hoistedRawLoad` (`0 <= i < len`).
    2. Counted-loop pointer hoist equivalence, affine indices, splitting, disjoint map loops.
    3. RC-tracked heap (`rcAlloc`, `rcDup`, `rcDrop`, `liveBoxCount`, `ZeroLeak`).
    4. Non-escaping box IR & SROA unboxing bisimulation (value + 0-leak RC preservation).
    5. Combined V12 loop kernel soundness & pass-ordering confluence.
    6. Negative-control counterexamples proving necessity of all soundness preconditions.
-/

namespace ZedVerify.IrOptV12FlatArrHoistSroaUnboxSound

/-! ## 1. Linear Memory Model & Flat-Array Pointer-Hoist Semantics -/

abbrev Word := Int
abbrev Mem := Nat → Word
def memWrite (m : Mem) (addr : Nat) (v : Word) : Mem := fun a => if a == addr then v else m a
theorem memWrite_self (m : Mem) (addr : Nat) (v : Word) :
    memWrite m addr v addr = v := by
  simp [memWrite]
theorem memWrite_other (m : Mem) (addr a : Nat) (v : Word) (hne : a ≠ addr) :
    memWrite m addr v a = m a := by
  have hbeq : (a == addr) = false := beq_false_of_ne hne
  simp [memWrite, hbeq]

/-- Flat-array runtime header mirroring V12 `S1Arr` flat-buffer metadata. -/
structure FlatArrHeader where
  basePtr : Nat
  len : Nat
  elemStride : Nat
  rc : Int
  isFlat : Bool
  deriving Repr, DecidableEq

/-- Memory validity invariant tying a flat-array header to its logical element list. -/
structure FlatArrValid (m : Mem) (arr : FlatArrHeader) (elems : List Word) : Prop where
  flat : arr.isFlat = true
  stridePos : arr.elemStride > 0
  lenEq : arr.len = elems.length
  elemsMatch : ∀ (i : Nat) (hi : i < elems.length),
    m (arr.basePtr + i * arr.elemStride) = elems[i]

/-- Hoisted base pointer extracted once in the loop preheader. -/
def hoistedBasePtr (arr : FlatArrHeader) : Nat := arr.basePtr

/-- Bounds-checked flat-array read: checks flat tag and `0 <= i < len`. -/
def checkedRead (m : Mem) (arr : FlatArrHeader) (i : Int) : Option Word :=
  if arr.isFlat && decide (0 ≤ i) && decide (i < (arr.len : Int)) then
    some (m (arr.basePtr + i.toNat * arr.elemStride))
  else
    none

/-- Hoisted base-pointer indexed load with no per-iteration header/bounds check. -/
def hoistedRawLoad (m : Mem) (basePtr : Nat) (stride : Nat) (i : Int) : Word :=
  m (basePtr + i.toNat * stride)

/-- Address `w` is disjoint from the array's backing buffer `[basePtr, basePtr + len * stride)`. -/
def AddrDisjointFromArr (arr : FlatArrHeader) (w : Nat) : Prop :=
  w < arr.basePtr ∨ arr.basePtr + arr.len * arr.elemStride ≤ w

/-- Theorem 1: For any flat array and `0 <= i < arr.len`, a hoisted base-pointer
    indexed load equals the bounds-checked read. -/
theorem hoisted_load_eq_checked_read
    (m : Mem) (arr : FlatArrHeader) (i : Int)
    (hflat : arr.isFlat = true) (hlo : 0 ≤ i) (hhi : i < (arr.len : Int)) :
    some (hoistedRawLoad m (hoistedBasePtr arr) arr.elemStride i) =
      checkedRead m arr i := by
  simp [hoistedRawLoad, hoistedBasePtr, checkedRead, hflat, hlo, hhi]

/-- Theorem 2: Under `FlatArrValid`, a hoisted load at `0 <= i < len` returns `elems[i.toNat]`. -/
theorem hoisted_load_eq_list_get
    (m : Mem) (arr : FlatArrHeader) (elems : List Word) (i : Int)
    (hval : FlatArrValid m arr elems) (hlo : 0 ≤ i) (hhi : i < (arr.len : Int)) :
    hoistedRawLoad m (hoistedBasePtr arr) arr.elemStride i =
      elems[i.toNat]'(by have := hval.lenEq; omega) := by
  have hlt : i.toNat < elems.length := by have := hval.lenEq; omega
  simpa [hoistedRawLoad, hoistedBasePtr] using hval.elemsMatch i.toNat hlt

/-- Theorem 3: Under `FlatArrValid`, `checkedRead` at `0 <= i < len` returns `some elems[i.toNat]`. -/
theorem checked_read_eq_list_get
    (m : Mem) (arr : FlatArrHeader) (elems : List Word) (i : Int)
    (hval : FlatArrValid m arr elems) (hlo : 0 ≤ i) (hhi : i < (arr.len : Int)) :
    checkedRead m arr i = some (elems[i.toNat]'(by have := hval.lenEq; omega)) := by
  rw [← hoisted_load_eq_checked_read m arr i hval.flat hlo hhi]
  rw [hoisted_load_eq_list_get m arr elems i hval hlo hhi]

/-- Theorem 4: Negative indices are always rejected by `checkedRead`. -/
theorem checked_read_oob_neg (m : Mem) (arr : FlatArrHeader) (i : Int) (hneg : i < 0) :
    checkedRead m arr i = none := by
  have hnot : ¬ (0 ≤ i) := by omega
  simp [checkedRead, hnot]

/-- Theorem 5: Indices `>= arr.len` are always rejected by `checkedRead`. -/
theorem checked_read_oob_ge_len (m : Mem) (arr : FlatArrHeader) (i : Int)
    (hge : (arr.len : Int) ≤ i) : checkedRead m arr i = none := by
  have hnot : ¬ (i < (arr.len : Int)) := by omega
  simp [checkedRead, hnot]

/-- Theorem 6: Positive stride guarantees distinct indices map to distinct addresses. -/
theorem hoisted_addr_injective (basePtr stride i j : Nat) (hstride : stride > 0)
    (heq : basePtr + i * stride = basePtr + j * stride) : i = j :=
  Nat.eq_of_mul_eq_mul_right hstride (Nat.add_left_cancel heq)
theorem inbounds_addr_range (arr : FlatArrHeader) (i : Nat)
    (hstride : arr.elemStride > 0) (hi : i < arr.len) :
    arr.basePtr ≤ arr.basePtr + i * arr.elemStride ∧
    arr.basePtr + i * arr.elemStride < arr.basePtr + arr.len * arr.elemStride := by
  refine ⟨by omega, ?_⟩
  have hmul : i * arr.elemStride < arr.len * arr.elemStride :=
    Nat.mul_lt_mul_of_pos_right hi hstride
  omega

/-- Theorem 7: Writing to any address disjoint from `arr` preserves `FlatArrValid`. -/
theorem hoisted_load_disjoint_write_invariant
    (m : Mem) (arr : FlatArrHeader) (elems : List Word) (w : Nat) (v : Word)
    (hval : FlatArrValid m arr elems) (hdisj : AddrDisjointFromArr arr w) :
    FlatArrValid (memWrite m w v) arr elems := by
  refine ⟨hval.flat, hval.stridePos, hval.lenEq, ?_⟩
  intro i hi
  have hlt : i < arr.len := by rw [hval.lenEq]; exact hi
  have ⟨hge, hltEnd⟩ := inbounds_addr_range arr i hval.stridePos hlt
  have hne : arr.basePtr + i * arr.elemStride ≠ w := by
    cases hdisj with
    | inl h => omega
    | inr h => omega
  rw [memWrite_other m w (arr.basePtr + i * arr.elemStride) v hne]
  exact hval.elemsMatch i hi

/-- Theorem 8: In-place write at `k < elems.length` updates `FlatArrValid` to `elems.set k v`. -/
theorem hoisted_in_place_write_updates_valid
    (m : Mem) (arr : FlatArrHeader) (elems : List Word) (k : Nat) (v : Word)
    (hval : FlatArrValid m arr elems) (hk : k < elems.length) :
    FlatArrValid (memWrite m (arr.basePtr + k * arr.elemStride) v) arr (elems.set k v) := by
  refine ⟨hval.flat, hval.stridePos, by simp [hval.lenEq], ?_⟩
  intro i hi
  have hiOrig : i < elems.length := by simpa using hi
  by_cases hik : i = k
  · subst hik
    rw [memWrite_self]
    simp
  · have hneAddr : arr.basePtr + i * arr.elemStride ≠ arr.basePtr + k * arr.elemStride := by
      intro heq
      exact hik (hoisted_addr_injective arr.basePtr arr.elemStride i k hval.stridePos heq)
    rw [memWrite_other _ _ _ _ hneAddr]
    rw [List.getElem_set_ne (Ne.symm hik)]
    exact hval.elemsMatch i hiOrig

/-! ## 2. Counted-Loop Base-Pointer Hoisting & Multi-Iteration Equivalence -/

def evalCheckedLoopAux (m : Mem) (arr : FlatArrHeader)
    (step : Word → Word → Word) : Nat → Nat → Word → Option Word
  | _, 0, acc => some acc
  | i, n + 1, acc =>
    match checkedRead m arr (i : Int) with
    | none => none
    | some v => evalCheckedLoopAux m arr step (i + 1) n (step acc v)

def evalCheckedLoop (m : Mem) (arr : FlatArrHeader)
    (step : Word → Word → Word) (lo hi : Nat) (acc : Word) : Option Word :=
  evalCheckedLoopAux m arr step lo (hi - lo) acc

def evalHoistedLoopAux (m : Mem) (basePtr stride : Nat)
    (step : Word → Word → Word) : Nat → Nat → Word → Word
  | _, 0, acc => acc
  | i, n + 1, acc =>
    let v := hoistedRawLoad m basePtr stride (i : Int)
    evalHoistedLoopAux m basePtr stride step (i + 1) n (step acc v)

def evalHoistedLoop (m : Mem) (basePtr stride : Nat)
    (step : Word → Word → Word) (lo hi : Nat) (acc : Word) : Word :=
  evalHoistedLoopAux m basePtr stride step lo (hi - lo) acc

theorem hoisted_loop_aux_eq_checked_loop_aux
    (m : Mem) (arr : FlatArrHeader) (step : Word → Word → Word)
    (hflat : arr.isFlat = true) :
    ∀ (n i : Nat) (acc : Word), i + n ≤ arr.len →
      some (evalHoistedLoopAux m (hoistedBasePtr arr) arr.elemStride step i n acc) =
        evalCheckedLoopAux m arr step i n acc
  | 0, _, _, _ => by simp [evalHoistedLoopAux, evalCheckedLoopAux]
  | n + 1, i, acc, hbound => by
    have hread : checkedRead m arr (i : Int) =
        some (hoistedRawLoad m (hoistedBasePtr arr) arr.elemStride (i : Int)) :=
      (hoisted_load_eq_checked_read m arr (i : Int) hflat (Int.natCast_nonneg i) (by omega)).symm
    simp only [evalHoistedLoopAux, evalCheckedLoopAux, hread]
    exact hoisted_loop_aux_eq_checked_loop_aux m arr step hflat n (i + 1)
      (step acc (hoistedRawLoad m (hoistedBasePtr arr) arr.elemStride (i : Int))) (by omega)

/-- Theorem 9: Full counted-loop pointer hoisting soundness for `lo <= hi <= arr.len`. -/
theorem hoisted_loop_eq_checked_loop
    (m : Mem) (arr : FlatArrHeader) (step : Word → Word → Word)
    (lo hi : Nat) (acc : Word)
    (hflat : arr.isFlat = true) (hlo : lo ≤ hi) (hhi : hi ≤ arr.len) :
    some (evalHoistedLoop m (hoistedBasePtr arr) arr.elemStride step lo hi acc) =
      evalCheckedLoop m arr step lo hi acc := by
  unfold evalHoistedLoop evalCheckedLoop
  exact hoisted_loop_aux_eq_checked_loop_aux m arr step hflat (hi - lo) lo acc (by omega)

/-- Theorem 10: Affine index hoisting soundness for `a * i + b < arr.len`. -/
theorem hoisted_affine_index_eq_checked_read
    (m : Mem) (arr : FlatArrHeader) (a b i : Nat)
    (hflat : arr.isFlat = true) (hbound : a * i + b < arr.len) :
    some (hoistedRawLoad m (hoistedBasePtr arr) arr.elemStride ((a * i + b : Nat) : Int)) =
      checkedRead m arr ((a * i + b : Nat) : Int) :=
  hoisted_load_eq_checked_read m arr ((a * i + b : Nat) : Int) hflat
    (Int.natCast_nonneg _) (by omega)

/-- Theorem 11: Unit-stride specialization (`elemStride = 1`) simplifies to `m (basePtr + i)`. -/
theorem hoisted_load_stride_one_specialize
    (m : Mem) (arr : FlatArrHeader) (i : Nat)
    (hflat : arr.isFlat = true) (hstride : arr.elemStride = 1) (hi : i < arr.len) :
    checkedRead m arr (i : Int) = some (m (arr.basePtr + i)) := by
  have h := (hoisted_load_eq_checked_read m arr (i : Int) hflat (Int.natCast_nonneg i) (by omega)).symm
  simpa [hoistedRawLoad, hoistedBasePtr, hstride] using h
theorem hoisted_loop_aux_add
    (m : Mem) (basePtr stride : Nat) (step : Word → Word → Word) :
    ∀ (n1 n2 i : Nat) (acc : Word),
      evalHoistedLoopAux m basePtr stride step i (n1 + n2) acc =
        evalHoistedLoopAux m basePtr stride step (i + n1) n2
          (evalHoistedLoopAux m basePtr stride step i n1 acc)
  | 0, n2, i, acc => by simp [evalHoistedLoopAux]
  | n1 + 1, n2, i, acc => by
    have hsucc : n1 + 1 + n2 = (n1 + n2) + 1 := by omega
    rw [hsucc]
    simp only [evalHoistedLoopAux]
    have hih := hoisted_loop_aux_add m basePtr stride step n1 n2 (i + 1)
      (step acc (hoistedRawLoad m basePtr stride (i : Int)))
    have hidx : i + 1 + n1 = i + (n1 + 1) := by omega
    rw [hidx] at hih
    exact hih

/-- Theorem 12: Loop splitting / concatenation law for hoisted loops (`lo <= mid <= hi`). -/
theorem hoisted_loop_split_concat
    (m : Mem) (basePtr stride : Nat) (step : Word → Word → Word)
    (lo mid hi : Nat) (acc : Word) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    evalHoistedLoop m basePtr stride step lo hi acc =
      evalHoistedLoop m basePtr stride step mid hi
        (evalHoistedLoop m basePtr stride step lo mid acc) := by
  unfold evalHoistedLoop
  have hlen : hi - lo = (mid - lo) + (hi - mid) := by omega
  rw [hlen, hoisted_loop_aux_add]
  have hmid : lo + (mid - lo) = mid := by omega
  rw [hmid]

def ArraysDisjoint (a b : FlatArrHeader) : Prop := a.basePtr + a.len * a.elemStride ≤ b.basePtr ∨
  b.basePtr + b.len * b.elemStride ≤ a.basePtr

def evalHoistedMapLoop (m : Mem) (src dst : FlatArrHeader) (f : Word → Word) :
    Nat → Nat → Mem
  | _, 0 => m
  | i, n + 1 =>
    let v := hoistedRawLoad m src.basePtr src.elemStride (i : Int)
    let m' := memWrite m (dst.basePtr + i * dst.elemStride) (f v)
    evalHoistedMapLoop m' src dst f (i + 1) n

/-- Theorem 13: A hoisted map loop writing into a disjoint `dst` array preserves
    `FlatArrValid` on `src` across all iterations. -/
theorem hoisted_map_loop_preserves_src_valid
    (src dst : FlatArrHeader) (elems : List Word) (f : Word → Word)
    (hdstStride : dst.elemStride > 0) (hdisj : ArraysDisjoint src dst) :
    ∀ (n i : Nat) (m : Mem), i + n ≤ dst.len →
      FlatArrValid m src elems →
      FlatArrValid (evalHoistedMapLoop m src dst f i n) src elems
  | 0, _, m, _, hval => hval
  | n + 1, i, m, hbound, hval => by
    simp only [evalHoistedMapLoop]
    have ⟨hge, hlt⟩ := inbounds_addr_range dst i hdstStride (by omega)
    have hdisjW : AddrDisjointFromArr src (dst.basePtr + i * dst.elemStride) := by
      cases hdisj with
      | inl h => exact Or.inr (by omega)
      | inr h => exact Or.inl (by omega)
    have hval' := hoisted_load_disjoint_write_invariant m src elems
      (dst.basePtr + i * dst.elemStride)
      (f (hoistedRawLoad m src.basePtr src.elemStride (i : Int))) hval hdisjW
    exact hoisted_map_loop_preserves_src_valid src dst elems f hdstStride hdisj
      n (i + 1) _ (by omega) hval'

/-! ## 3. RC-Tracked Heap Model & Zero-Leak Invariants -/

structure BoxObj where
  rc : Int
  fields : List Word
  deriving Repr, DecidableEq

/-- 1-indexed RC heap (`addr = 0` is null; `addr = k + 1` lives at `h[k]?`). -/
abbrev RcHeap := List (Option BoxObj)
def rcGet (h : RcHeap) (p : Nat) : Option BoxObj :=
  if p == 0 then none else (h[p - 1]?).join

def rcSet (h : RcHeap) (p : Nat) (v : Option BoxObj) : RcHeap :=
  if p == 0 then h else h.set (p - 1) v

def rcAlloc (h : RcHeap) (fields : List Word) : RcHeap × Nat := (h ++ [some ⟨1, fields⟩], h.length + 1)
def rcDup (h : RcHeap) (p : Nat) : Option RcHeap :=
  match rcGet h p with
  | some obj => if obj.rc > 0 then some (rcSet h p (some { obj with rc := obj.rc + 1 })) else none
  | none => none

def rcDrop (h : RcHeap) (p : Nat) : Option RcHeap :=
  match rcGet h p with
  | some obj =>
    if obj.rc == 1 then some (rcSet h p none)
    else if obj.rc > 1 then some (rcSet h p (some { obj with rc := obj.rc - 1 }))
    else none
  | none => none

def isLiveSlot : Option BoxObj → Bool
  | some obj => decide (obj.rc > 0)
  | none => false

def liveBoxCount (h : RcHeap) : Nat := h.countP isLiveSlot

/-- Zero-leak RC invariant: net live object count is unchanged. -/
def ZeroLeak (hBefore hAfter : RcHeap) : Prop := liveBoxCount hAfter = liveBoxCount hBefore
theorem rcSet_append_last (h : RcHeap) (x y : Option BoxObj) :
    rcSet (h ++ [x]) (h.length + 1) y = h ++ [y] := by
  have hne : (h.length + 1 == 0) = false := beq_false_of_ne (by omega)
  simp [rcSet, hne, List.set_append_right]

/-- Theorem 14: Freshly allocated box is immediately readable with `rc = 1`. -/
theorem rcGet_alloc_self (h : RcHeap) (fields : List Word) :
    rcGet (rcAlloc h fields).1 (rcAlloc h fields).2 = some ⟨1, fields⟩ := by
  simp [rcGet, rcAlloc]

/-- Theorem 15: Fresh allocation preserves every pre-existing heap slot `q <= h.length`. -/
theorem rcGet_alloc_other (h : RcHeap) (fields : List Word) (q : Nat) (hq : q ≤ h.length) :
    rcGet (rcAlloc h fields).1 q = rcGet h q := by
  by_cases hq0 : q = 0
  · subst hq0; simp [rcGet]
  · have hqne : (q == 0) = false := beq_false_of_ne hq0
    have hlt : q - 1 < h.length := by omega
    simp [rcGet, rcAlloc, hqne, List.getElem?_append_left hlt]

/-- Theorem 16: Allocating a fresh box increases `liveBoxCount` by exactly 1. -/
theorem liveBoxCount_alloc (h : RcHeap) (fields : List Word) :
    liveBoxCount (rcAlloc h fields).1 = liveBoxCount h + 1 := by
  simp [rcAlloc, liveBoxCount, isLiveSlot]

/-- Theorem 17: Dropping a unique (`rc = 1`) box at the fresh tail slot frees it
    and restores `liveBoxCount` to `liveBoxCount h`. -/
theorem liveBoxCount_drop_unique_tail (h : RcHeap) (fields : List Word) :
    rcDrop (h ++ [some ⟨1, fields⟩]) (h.length + 1) = some (h ++ [none]) ∧
    liveBoxCount (h ++ [none]) = liveBoxCount h := by
  have hget : rcGet (h ++ [some ⟨1, fields⟩]) (h.length + 1) = some ⟨1, fields⟩ := by
    simp [rcGet]
  exact ⟨by simp [rcDrop, hget, rcSet_append_last], by simp [liveBoxCount, isLiveSlot]⟩

/-- Theorem 18: Duplicating a live (`rc > 0`) box at the tail preserves `liveBoxCount`. -/
theorem liveBoxCount_dup_tail (h : RcHeap) (rc : Int) (fields : List Word) (hrc : rc > 0) :
    rcDup (h ++ [some ⟨rc, fields⟩]) (h.length + 1) = some (h ++ [some ⟨rc + 1, fields⟩]) ∧
    liveBoxCount (h ++ [some ⟨rc + 1, fields⟩]) = liveBoxCount (h ++ [some ⟨rc, fields⟩]) := by
  have hget : rcGet (h ++ [some ⟨rc, fields⟩]) (h.length + 1) = some ⟨rc, fields⟩ := by
    simp [rcGet]
  have hrc1 : rc + 1 > 0 := by omega
  exact ⟨by simp [rcDup, hget, hrc, rcSet_append_last],
         by simp [liveBoxCount, isLiveSlot, hrc, hrc1]⟩

/-- Theorem 19: Perceus `rcDup` followed immediately by `rcDrop` on a live tail box
    is an exact identity on the heap. -/
theorem rcDrop_after_rcDup_tail_cancels (h : RcHeap) (rc : Int) (fields : List Word)
    (hrc : rc > 0) :
    (rcDup (h ++ [some ⟨rc, fields⟩]) (h.length + 1) >>= fun h' =>
      rcDrop h' (h.length + 1)) = some (h ++ [some ⟨rc, fields⟩]) := by
  rw [(liveBoxCount_dup_tail h rc fields hrc).1]
  have hget : rcGet (h ++ [some ⟨rc + 1, fields⟩]) (h.length + 1) = some ⟨rc + 1, fields⟩ := by
    simp [rcGet]
  have hne1 : (rc + 1 == 1) = false := beq_false_of_ne (by omega)
  have hgt1 : rc + 1 > 1 := by omega
  have hsub : rc + 1 - 1 = rc := by omega
  change rcDrop (h ++ [some ⟨rc + 1, fields⟩]) (h.length + 1) = some (h ++ [some ⟨rc, fields⟩])
  simp [rcDrop, hget, hne1, hgt1, hsub, rcSet_append_last]

/-- Theorem 20: Allocating a box and dropping it immediately satisfies `ZeroLeak`
    and preserves all pre-existing heap slots. -/
theorem rcDrop_after_rcAlloc_zero_leak (h : RcHeap) (fields : List Word) :
    ∃ h', rcDrop (rcAlloc h fields).1 (rcAlloc h fields).2 = some h' ∧
      ZeroLeak h h' ∧
      ∀ q, q ≤ h.length → rcGet h' q = rcGet h q := by
  refine ⟨h ++ [none], (liveBoxCount_drop_unique_tail h fields).1,
          (liveBoxCount_drop_unique_tail h fields).2, ?_⟩
  intro q hq
  by_cases hq0 : q = 0
  · subst hq0; simp [rcGet]
  · have hqne : (q == 0) = false := beq_false_of_ne hq0
    have hlt : q - 1 < h.length := by omega
    simp [rcGet, hqne, List.getElem?_append_left hlt]

/-! ## 4. Non-Escaping Box IR & SROA Unboxing Soundness -/

abbrev Reg := Nat
abbrev RegEnv := Reg → Word
def regSet (env : RegEnv) (r : Reg) (v : Word) : RegEnv := fun x => if x == r then v else env x

inductive SExpr where
  | lit (v : Word)
  | reg (r : Reg)
  | add (a b : SExpr)
  | sub (a b : SExpr)
  | mul (a b : SExpr)
  deriving Repr, DecidableEq

def evalSExpr (env : RegEnv) : SExpr → Word
  | .lit v => v
  | .reg r => env r
  | .add a b => evalSExpr env a + evalSExpr env b
  | .sub a b => evalSExpr env a - evalSExpr env b
  | .mul a b => evalSExpr env a * evalSExpr env b

/-- Statement operating on scalar registers and a single non-escaping local box. -/
inductive BoxStmt where
  | setReg (dst : Reg) (e : SExpr)
  | getField (dst : Reg) (fieldIdx : Nat)
  | setField (fieldIdx : Nat) (e : SExpr)
  | dupBox
  | dropBox
  deriving Repr, DecidableEq

/-- Static RC balance discipline: every box access occurs while `rc >= 1`, ending at `endRc`. -/
def validRcTrace : Int → List BoxStmt → Int → Prop
  | rc, [], endRc => rc = endRc
  | rc, .setReg _ _ :: rest, endRc => validRcTrace rc rest endRc
  | rc, .getField _ _ :: rest, endRc => rc ≥ 1 ∧ validRcTrace rc rest endRc
  | rc, .setField _ _ :: rest, endRc => rc ≥ 1 ∧ validRcTrace rc rest endRc
  | rc, .dupBox :: rest, endRc => rc ≥ 1 ∧ validRcTrace (rc + 1) rest endRc
  | rc, .dropBox :: rest, endRc => rc ≥ 1 ∧ validRcTrace (rc - 1) rest endRc

/-- Non-escaping local box program: starts at `rc = 1` and ends at `rc = 0`. -/
def NonEscapingBoxProg (stmts : List BoxStmt) : Prop := validRcTrace 1 stmts 0
def stepBoxed (p : Nat) (h : RcHeap) (env : RegEnv) : BoxStmt → Option (RcHeap × RegEnv)
  | .setReg dst e => some (h, regSet env dst (evalSExpr env e))
  | .getField dst idx =>
    match rcGet h p with
    | some obj => if obj.rc ≥ 1 then (obj.fields[idx]?).map (fun v => (h, regSet env dst v)) else none
    | none => none
  | .setField idx e =>
    match rcGet h p with
    | some obj =>
      if obj.rc ≥ 1 then
        if idx < obj.fields.length then
          some (rcSet h p (some { obj with fields := obj.fields.set idx (evalSExpr env e) }), env)
        else none
      else none
    | none => none
  | .dupBox => (rcDup h p).map (fun h' => (h', env))
  | .dropBox => (rcDrop h p).map (fun h' => (h', env))

def evalBoxedStmts (p : Nat) : RcHeap → RegEnv → List BoxStmt → Option (RcHeap × RegEnv)
  | h, env, [] => some (h, env)
  | h, env, s :: rest =>
    match stepBoxed p h env s with
    | none => none
    | some (h', env') => evalBoxedStmts p h' env' rest

def evalBoxed (h : RcHeap) (env : RegEnv) (initFields : List Word)
    (stmts : List BoxStmt) (retExpr : SExpr) : Option (Word × RcHeap) :=
  let (h1, p) := rcAlloc h initFields
  (evalBoxedStmts p h1 env stmts).map (fun (h2, env2) => (evalSExpr env2 retExpr, h2))

/-- SROA scalarized step: box fields live purely in scalar `fields`, eliminating RC ops. -/
def stepScalarized (fields : List Word) (env : RegEnv) : BoxStmt → Option (List Word × RegEnv)
  | .setReg dst e => some (fields, regSet env dst (evalSExpr env e))
  | .getField dst idx => (fields[idx]?).map (fun v => (fields, regSet env dst v))
  | .setField idx e => if idx < fields.length then some (fields.set idx (evalSExpr env e), env) else none
  | .dupBox => some (fields, env)
  | .dropBox => some (fields, env)

def evalScalarizedStmts : List Word → RegEnv → List BoxStmt → Option (List Word × RegEnv)
  | fields, env, [] => some (fields, env)
  | fields, env, s :: rest =>
    (stepScalarized fields env s).bind (fun (fields', env') => evalScalarizedStmts fields' env' rest)

def evalScalarized (h : RcHeap) (env : RegEnv) (initFields : List Word)
    (stmts : List BoxStmt) (retExpr : SExpr) : Option (Word × RcHeap) :=
  (evalScalarizedStmts initFields env stmts).map (fun (_, env2) => (evalSExpr env2 retExpr, h))

def boxSlot (rc : Int) (fields : List Word) : Option BoxObj :=
  if rc ≥ 1 then some ⟨rc, fields⟩ else none

def stmtRcNext (rc : Int) : BoxStmt → Int
  | .dupBox => rc + 1
  | .dropBox => rc - 1
  | _ => rc

def stmtLiveGuard (rc : Int) : BoxStmt → Prop
  | .setReg _ _ => True
  | _ => rc ≥ 1

/-- Theorem 21: Single-step SROA bisimulation between scalarized and boxed execution. -/
theorem sroa_step_simulates_boxed
    (h0 : RcHeap) (rc : Int) (fields fields' : List Word) (env env' : RegEnv) (s : BoxStmt)
    (hstep : stepScalarized fields env s = some (fields', env'))
    (hlive : stmtLiveGuard rc s) :
    stepBoxed (h0.length + 1) (h0 ++ [boxSlot rc fields]) env s =
      some (h0 ++ [boxSlot (stmtRcNext rc s) fields'], env') := by
  cases s with
  | setReg dst e =>
    simp [stepScalarized] at hstep; rcases hstep with ⟨rfl, rfl⟩
    simp [stepBoxed, stmtRcNext]
  | getField dst idx =>
    have hrc : rc ≥ 1 := hlive
    simp [stepScalarized] at hstep
    cases hget : fields[idx]? with
    | none => simp [hget] at hstep
    | some v =>
      simp [hget] at hstep; rcases hstep with ⟨rfl, rfl⟩
      have hrcGet : rcGet (h0 ++ [boxSlot rc fields]) (h0.length + 1) = some ⟨rc, fields⟩ := by
        simp [rcGet, boxSlot, hrc]
      simp [stepBoxed, stmtRcNext, hrcGet, hrc, hget]
  | setField idx e =>
    have hrc : rc ≥ 1 := hlive
    simp [stepScalarized] at hstep; rcases hstep with ⟨hlt, rfl, rfl⟩
    have hrcGet : rcGet (h0 ++ [boxSlot rc fields]) (h0.length + 1) = some ⟨rc, fields⟩ := by
      simp [rcGet, boxSlot, hrc]
    simp only [stepBoxed, stmtRcNext, hrcGet, hrc, hlt, ite_true, rcSet_append_last]
    simp [boxSlot, hrc]
  | dupBox =>
    have hrc : rc ≥ 1 := hlive
    simp [stepScalarized] at hstep; rcases hstep with ⟨rfl, rfl⟩
    have hdup := (liveBoxCount_dup_tail h0 rc fields (by omega)).1
    have hrc1 : rc + 1 ≥ 1 := by omega
    simp [stepBoxed, stmtRcNext, boxSlot, hrc, hrc1, hdup]
  | dropBox =>
    have hrc : rc ≥ 1 := hlive
    simp [stepScalarized] at hstep; rcases hstep with ⟨rfl, rfl⟩
    have hrcGet : rcGet (h0 ++ [boxSlot rc fields]) (h0.length + 1) = some ⟨rc, fields⟩ := by
      simp [rcGet, boxSlot, hrc]
    by_cases h1 : rc = 1
    · subst h1
      simp only [stepBoxed, stmtRcNext, rcDrop, hrcGet, beq_self_eq_true, ite_true, rcSet_append_last]
      simp [boxSlot]
    · have hgt1 : rc > 1 := by omega
      have hne1 : (rc == 1) = false := beq_false_of_ne h1
      have hge1 : rc - 1 ≥ 1 := by omega
      simp only [stepBoxed, stmtRcNext, rcDrop, hrcGet, hne1, hgt1, ite_true, rcSet_append_last]
      simp [boxSlot, hge1]

/-- Theorem 22: Multi-step SROA bisimulation over arbitrary statement lists. -/
theorem sroa_stmts_simulates_boxed (h0 : RcHeap) :
    ∀ (stmts : List BoxStmt) (rc endRc : Int) (fields fields' : List Word) (env env' : RegEnv),
      validRcTrace rc stmts endRc →
      evalScalarizedStmts fields env stmts = some (fields', env') →
      evalBoxedStmts (h0.length + 1) (h0 ++ [boxSlot rc fields]) env stmts =
        some (h0 ++ [boxSlot endRc fields'], env')
  | [], rc, endRc, fields, fields', env, env', htrace, hscal => by
    simp [validRcTrace] at htrace; simp [evalScalarizedStmts] at hscal
    rcases hscal with ⟨rfl, rfl⟩; subst htrace; simp [evalBoxedStmts]
  | s :: rest, rc, endRc, fields, fields', env, env', htrace, hscal => by
    simp only [evalScalarizedStmts] at hscal
    cases hstep : stepScalarized fields env s with
    | none => simp [hstep] at hscal
    | some p =>
      rcases p with ⟨fieldsMid, envMid⟩
      simp only [hstep] at hscal
      have hlive_rest : stmtLiveGuard rc s ∧ validRcTrace (stmtRcNext rc s) rest endRc := by
        cases s <;> simpa [stmtLiveGuard, stmtRcNext, validRcTrace] using htrace
      have hsim := sroa_step_simulates_boxed h0 rc fields fieldsMid env envMid s hstep hlive_rest.1
      simp only [evalBoxedStmts, hsim]
      exact sroa_stmts_simulates_boxed h0 rest (stmtRcNext rc s) endRc fieldsMid fields' envMid env'
        hlive_rest.2 hscal

theorem sroa_eval_boxed_tail
    (h : RcHeap) (env : RegEnv) (initFields : List Word) (stmts : List BoxStmt) (retExpr : SExpr) (retVal : Word)
    (hnoesc : NonEscapingBoxProg stmts)
    (hscal : evalScalarized h env initFields stmts retExpr = some (retVal, h)) :
    evalBoxed h env initFields stmts retExpr = some (retVal, h ++ [none]) := by
  unfold evalScalarized at hscal
  cases hev : evalScalarizedStmts initFields env stmts with
  | none => simp [hev] at hscal
  | some p =>
    rcases p with ⟨fields', env'⟩
    simp [hev] at hscal
    have hsim := sroa_stmts_simulates_boxed h stmts 1 0 initFields fields' env env' hnoesc hev
    have hslot1 : boxSlot 1 initFields = some ⟨1, initFields⟩ := by simp [boxSlot]
    have hslot0 : boxSlot 0 fields' = none := by simp [boxSlot]
    rw [hslot1, hslot0] at hsim
    simp [evalBoxed, rcAlloc, hsim, hscal]

/-- Theorem 23: Non-escaping box scalarization preserves the exact return value. -/
theorem sroa_preserves_return_value
    (h : RcHeap) (env : RegEnv) (initFields : List Word) (stmts : List BoxStmt) (retExpr : SExpr) (retVal : Word)
    (hnoesc : NonEscapingBoxProg stmts)
    (hscal : evalScalarized h env initFields stmts retExpr = some (retVal, h)) :
    ∃ hBoxed, evalBoxed h env initFields stmts retExpr = some (retVal, hBoxed) :=
  ⟨h ++ [none], sroa_eval_boxed_tail h env initFields stmts retExpr retVal hnoesc hscal⟩

/-- Theorem 24: Non-escaping box scalarization preserves 0-leak RC (`ZeroLeak`). -/
theorem sroa_preserves_zero_leak_rc
    (h : RcHeap) (env : RegEnv) (initFields : List Word) (stmts : List BoxStmt) (retExpr : SExpr) (retVal : Word)
    (hnoesc : NonEscapingBoxProg stmts)
    (hscal : evalScalarized h env initFields stmts retExpr = some (retVal, h)) :
    ∃ hBoxed,
      evalBoxed h env initFields stmts retExpr = some (retVal, hBoxed) ∧
      ZeroLeak h hBoxed ∧ ZeroLeak h h :=
  ⟨h ++ [none], sroa_eval_boxed_tail h env initFields stmts retExpr retVal hnoesc hscal,
   by simp [ZeroLeak, liveBoxCount, isLiveSlot], rfl⟩

/-- Theorem 25: Non-escaping boxed execution preserves every pre-existing heap slot. -/
theorem sroa_preserves_existing_heap_slots
    (h : RcHeap) (env : RegEnv) (initFields : List Word) (stmts : List BoxStmt) (retExpr : SExpr) (retVal : Word)
    (hnoesc : NonEscapingBoxProg stmts)
    (hscal : evalScalarized h env initFields stmts retExpr = some (retVal, h)) :
    ∃ hBoxed,
      evalBoxed h env initFields stmts retExpr = some (retVal, hBoxed) ∧
      ∀ q, q ≤ h.length → rcGet hBoxed q = rcGet h q := by
  refine ⟨h ++ [none], sroa_eval_boxed_tail h env initFields stmts retExpr retVal hnoesc hscal, ?_⟩
  intro q hq
  by_cases hq0 : q = 0
  · subst hq0; simp [rcGet]
  · have hqne : (q == 0) = false := beq_false_of_ne hq0
    have hlt : q - 1 < h.length := by omega
    simp [rcGet, hqne, List.getElem?_append_left hlt]

/-- Theorem 26: Updating two distinct fields of a scalarized box commutes. -/
theorem sroa_distinct_field_updates_commute
    (fields : List Word) (env : RegEnv) (i j : Nat) (e1 e2 : SExpr)
    (hne : i ≠ j) (hi : i < fields.length) (hj : j < fields.length) :
    evalScalarizedStmts fields env [.setField i e1, .setField j e2] =
      evalScalarizedStmts fields env [.setField j e2, .setField i e1] := by
  have hj' : j < (fields.set i (evalSExpr env e1)).length := by simp [hj]
  have hi' : i < (fields.set j (evalSExpr env e2)).length := by simp [hi]
  simp only [evalScalarizedStmts, stepScalarized, hi, hj, hj', hi', ite_true, Option.bind_some]
  congr 1; congr 1
  exact List.set_comm (evalSExpr env e1) (evalSExpr env e2) hne

/-- Theorem 27: Overwriting the same field twice allows dead-store elision. -/
theorem sroa_dead_field_store_elision
    (fields : List Word) (env : RegEnv) (i : Nat) (e1 e2 : SExpr) (hi : i < fields.length) :
    evalScalarizedStmts fields env [.setField i e1, .setField i e2] =
      evalScalarizedStmts fields env [.setField i e2] := by
  have hi' : i < (fields.set i (evalSExpr env e1)).length := by simp [hi]
  simp only [evalScalarizedStmts, stepScalarized, hi, hi', ite_true, Option.bind_some]
  congr 1; congr 1
  exact List.set_set _

/-! ## 5. Combined V12 Pass: Flat-Array Pointer Hoist + Non-Escaping SROA Loop Kernel -/

def iterKernelStmts (elem : Word) : List BoxStmt := [ .getField 0 0, .getField 1 1
  , .setField 0 (.add (.reg 0) (.lit elem))
  , .setField 1 (.add (.reg 1) (.lit 1))
  , .getField 2 0, .getField 3 1, .dropBox ]

/-- Unoptimized iteration: bounds-checked read + heap-allocated 2-field accumulator box. -/
def unoptIterKernel (m : Mem) (arr : FlatArrHeader) (i : Nat)
    (sumAcc cntAcc : Word) (h : RcHeap) : Option (Word × Word × RcHeap) :=
  match checkedRead m arr (i : Int) with
  | none => none
  | some elem =>
    let (h1, p) := rcAlloc h [sumAcc, cntAcc]
    match evalBoxedStmts p h1 (fun _ => 0) (iterKernelStmts elem) with
    | none => none
    | some (h2, env2) => some (env2 2, env2 3, h2)

/-- V12 optimized iteration: hoisted base-pointer load + SROA unboxed scalar registers. -/
def v12OptIterKernel (m : Mem) (basePtr stride : Nat) (i : Nat)
    (sumAcc cntAcc : Word) (h : RcHeap) : Word × Word × RcHeap :=
  let elem := hoistedRawLoad m basePtr stride (i : Int)
  (sumAcc + elem, cntAcc + 1, h)

theorem iter_kernel_non_escaping (elem : Word) :
    NonEscapingBoxProg (iterKernelStmts elem) := by
  simp [NonEscapingBoxProg, iterKernelStmts, validRcTrace]

/-- Theorem 28: Single-iteration V12 combined soundness (hoist + SROA unbox + 0-leak RC). -/
theorem v12_combined_iteration_sound
    (m : Mem) (arr : FlatArrHeader) (i : Nat) (sumAcc cntAcc : Word) (h : RcHeap)
    (hflat : arr.isFlat = true) (hi : i < arr.len) :
    ∃ hBoxed,
      unoptIterKernel m arr i sumAcc cntAcc h =
        some ((v12OptIterKernel m (hoistedBasePtr arr) arr.elemStride i sumAcc cntAcc h).1,
              (v12OptIterKernel m (hoistedBasePtr arr) arr.elemStride i sumAcc cntAcc h).2.1,
              hBoxed) ∧
      ZeroLeak h hBoxed := by
  have hread : checkedRead m arr (i : Int) =
      some (hoistedRawLoad m (hoistedBasePtr arr) arr.elemStride (i : Int)) :=
    (hoisted_load_eq_checked_read m arr (i : Int) hflat (Int.natCast_nonneg i) (by omega)).symm
  let elem := hoistedRawLoad m (hoistedBasePtr arr) arr.elemStride (i : Int)
  have hscal : evalScalarizedStmts [sumAcc, cntAcc] (fun _ => 0) (iterKernelStmts elem) =
      some ([sumAcc + elem, cntAcc + 1],
            regSet (regSet (regSet (regSet (fun _ => 0) 0 sumAcc) 1 cntAcc) 2 (sumAcc + elem))
              3 (cntAcc + 1)) := by
    simp [iterKernelStmts, evalScalarizedStmts, stepScalarized, evalSExpr, regSet]
  have hsim := sroa_stmts_simulates_boxed h (iterKernelStmts elem) 1 0 [sumAcc, cntAcc]
    [sumAcc + elem, cntAcc + 1] (fun _ => 0) _ (iter_kernel_non_escaping elem) hscal
  have hslot1 : boxSlot 1 [sumAcc, cntAcc] = some ⟨1, [sumAcc, cntAcc]⟩ := by simp [boxSlot]
  have hslot0 : boxSlot 0 [sumAcc + elem, cntAcc + 1] = none := by simp [boxSlot]
  rw [hslot1, hslot0] at hsim
  refine ⟨h ++ [none], ?_, by simp [ZeroLeak, liveBoxCount, isLiveSlot]⟩
  simp [unoptIterKernel, v12OptIterKernel, hread, rcAlloc, elem, hsim, regSet]
def unoptLoopKernel (m : Mem) (arr : FlatArrHeader) :
    Nat → Nat → Word → Word → RcHeap → Option (Word × Word × RcHeap)
  | _, 0, s, c, h => some (s, c, h)
  | i, n + 1, s, c, h =>
    match unoptIterKernel m arr i s c h with
    | none => none
    | some (s', c', h') => unoptLoopKernel m arr (i + 1) n s' c' h'

def v12OptLoopKernel (m : Mem) (basePtr stride : Nat) :
    Nat → Nat → Word → Word → RcHeap → Word × Word × RcHeap
  | _, 0, s, c, h => (s, c, h)
  | i, n + 1, s, c, h =>
    let (s', c', h') := v12OptIterKernel m basePtr stride i s c h
    v12OptLoopKernel m basePtr stride (i + 1) n s' c' h'

theorem v12OptLoopKernel_heap_indep (m : Mem) (basePtr stride : Nat) :
    ∀ (n i : Nat) (s c : Word) (h1 h2 : RcHeap),
      (v12OptLoopKernel m basePtr stride i n s c h1).1 =
        (v12OptLoopKernel m basePtr stride i n s c h2).1 ∧
      (v12OptLoopKernel m basePtr stride i n s c h1).2.1 =
        (v12OptLoopKernel m basePtr stride i n s c h2).2.1 ∧
      (v12OptLoopKernel m basePtr stride i n s c h1).2.2 = h1
  | 0, _, _, _, _, _ => ⟨rfl, rfl, rfl⟩
  | n + 1, i, s, c, h1, h2 => by
    simp only [v12OptLoopKernel, v12OptIterKernel]
    exact v12OptLoopKernel_heap_indep m basePtr stride n (i + 1) _ _ h1 h2

/-- Theorem 29: Full multi-iteration V12 combined loop soundness — preserves exact
    return values `(sum, count)` and `ZeroLeak` RC across all `n` iterations, while
    leaving the heap untouched in the optimized kernel. -/
theorem v12_combined_loop_preserves_result_and_zero_leak
    (m : Mem) (arr : FlatArrHeader) (hflat : arr.isFlat = true) :
    ∀ (n i : Nat) (s c : Word) (h : RcHeap), i + n ≤ arr.len →
      ∃ hBoxed,
        unoptLoopKernel m arr i n s c h =
          some ((v12OptLoopKernel m (hoistedBasePtr arr) arr.elemStride i n s c h).1,
                (v12OptLoopKernel m (hoistedBasePtr arr) arr.elemStride i n s c h).2.1,
                hBoxed) ∧
        ZeroLeak h hBoxed ∧
        (v12OptLoopKernel m (hoistedBasePtr arr) arr.elemStride i n s c h).2.2 = h
  | 0, _, _, _, h, _ => ⟨h, rfl, rfl, rfl⟩
  | n + 1, i, s, c, h, hbound => by
    obtain ⟨h1, hiter, hzl1⟩ := v12_combined_iteration_sound m arr i s c h hflat (by omega)
    simp only [v12OptIterKernel] at hiter
    obtain ⟨h2, hrest, hzl2, _⟩ :=
      v12_combined_loop_preserves_result_and_zero_leak m arr hflat n (i + 1)
        (s + hoistedRawLoad m (hoistedBasePtr arr) arr.elemStride (i : Int))
        (c + 1) h1 (by omega)
    have ⟨hEq1, hEq2, _⟩ := v12OptLoopKernel_heap_indep m (hoistedBasePtr arr) arr.elemStride
      n (i + 1) (s + hoistedRawLoad m (hoistedBasePtr arr) arr.elemStride (i : Int)) (c + 1) h1 h
    have ⟨_, _, hHeap⟩ := v12OptLoopKernel_heap_indep m (hoistedBasePtr arr) arr.elemStride
      (n + 1) i s c h h
    refine ⟨h2, ?_, Eq.trans hzl2 hzl1, hHeap⟩
    simp only [unoptLoopKernel, hiter, v12OptLoopKernel, v12OptIterKernel]
    rw [hrest, hEq1, hEq2]

def hoistOnlyIterKernel (m : Mem) (basePtr stride : Nat) (i : Nat)
    (sumAcc cntAcc : Word) (h : RcHeap) : Option (Word × Word × RcHeap) :=
  let elem := hoistedRawLoad m basePtr stride (i : Int)
  let (h1, p) := rcAlloc h [sumAcc, cntAcc]
  match evalBoxedStmts p h1 (fun _ => 0) (iterKernelStmts elem) with
  | none => none
  | some (h2, env2) => some (env2 2, env2 3, h2)

def sroaOnlyIterKernel (m : Mem) (arr : FlatArrHeader) (i : Nat)
    (sumAcc cntAcc : Word) (h : RcHeap) : Option (Word × Word × RcHeap) :=
  match checkedRead m arr (i : Int) with
  | none => none
  | some elem => some (sumAcc + elem, cntAcc + 1, h)

/-- Theorem 30: Pass-ordering confluence — Hoist-then-SROA and SROA-then-Hoist agree. -/
theorem v12_pass_composition_order_independent
    (m : Mem) (arr : FlatArrHeader) (i : Nat) (sumAcc cntAcc : Word) (h : RcHeap)
    (hflat : arr.isFlat = true) (hi : i < arr.len) :
    sroaOnlyIterKernel m arr i sumAcc cntAcc h =
      some (v12OptIterKernel m (hoistedBasePtr arr) arr.elemStride i sumAcc cntAcc h) ∧
    hoistOnlyIterKernel m (hoistedBasePtr arr) arr.elemStride i sumAcc cntAcc h =
      unoptIterKernel m arr i sumAcc cntAcc h := by
  have hread : checkedRead m arr (i : Int) =
      some (hoistedRawLoad m (hoistedBasePtr arr) arr.elemStride (i : Int)) :=
    (hoisted_load_eq_checked_read m arr (i : Int) hflat (Int.natCast_nonneg i) (by omega)).symm
  exact ⟨by simp [sroaOnlyIterKernel, v12OptIterKernel, hread],
         by simp [hoistOnlyIterKernel, unoptIterKernel, hread]⟩

/-! ## 6. Negative-Control Counterexamples (Necessity of Preconditions) -/

/-- Theorem 31 (Negative Control): Without `i < arr.len`, hoisted raw load diverges from `checkedRead`. -/
theorem neg_control_oob_hoist_unsound :
    ∃ (m : Mem) (arr : FlatArrHeader) (i : Int),
      arr.isFlat = true ∧ 0 ≤ i ∧ ¬ (i < (arr.len : Int)) ∧
      some (hoistedRawLoad m (hoistedBasePtr arr) arr.elemStride i) ≠ checkedRead m arr i := by
  refine ⟨fun _ => 42, ⟨100, 4, 1, 1, true⟩, 4, rfl, by decide, by decide, ?_⟩
  simp [hoistedRawLoad, checkedRead]

/-- Theorem 32 (Negative Control): Without `0 <= i`, hoisted raw load diverges from `checkedRead`. -/
theorem neg_control_neg_index_hoist_unsound :
    ∃ (m : Mem) (arr : FlatArrHeader) (i : Int),
      arr.isFlat = true ∧ i < 0 ∧
      some (hoistedRawLoad m (hoistedBasePtr arr) arr.elemStride i) ≠ checkedRead m arr i := by
  refine ⟨fun _ => 7, ⟨100, 4, 1, 1, true⟩, -1, rfl, by decide, ?_⟩
  simp [hoistedRawLoad, checkedRead]

/-- Theorem 33 (Negative Control): Without `arr.isFlat = true`, `checkedRead` rejects access. -/
theorem neg_control_non_flat_meta_unsound :
    ∃ (m : Mem) (arr : FlatArrHeader) (i : Int),
      arr.isFlat = false ∧ 0 ≤ i ∧ i < (arr.len : Int) ∧
      some (hoistedRawLoad m (hoistedBasePtr arr) arr.elemStride i) ≠ checkedRead m arr i := by
  refine ⟨fun _ => 99, ⟨100, 4, 1, 1, false⟩, 0, rfl, by decide, by decide, ?_⟩
  simp [hoistedRawLoad, checkedRead]

/-- Theorem 34 (Negative Control): An aliasing write to `arr.basePtr` invalidates `FlatArrValid`. -/
theorem neg_control_aliasing_write_invalidates_hoist :
    ∃ (m : Mem) (arr : FlatArrHeader) (elems : List Word),
      FlatArrValid m arr elems ∧
      ¬ FlatArrValid (memWrite m arr.basePtr 999) arr elems := by
  refine ⟨fun _ => 10, ⟨100, 1, 1, 1, true⟩, [10], ?_, ?_⟩
  · refine ⟨rfl, by decide, rfl, ?_⟩
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; rfl
  · intro hval
    have h0 := hval.elemsMatch 0 (by simp)
    simp [memWrite] at h0

/-- Theorem 35 (Negative Control): An escaping / undropped box violates `ZeroLeak`. -/
theorem neg_control_escaping_box_leaks_rc :
    ∃ (h hBoxed : RcHeap) (retVal : Word),
      evalBoxed h (fun _ => 0) [5] [.getField 0 0] (.reg 0) = some (retVal, hBoxed) ∧
      ¬ ZeroLeak h hBoxed := by
  refine ⟨[], [some ⟨1, [5]⟩], 5, ?_, ?_⟩
  · simp [evalBoxed, rcAlloc, evalBoxedStmts, stepBoxed, rcGet, evalSExpr, regSet]
  · simp [ZeroLeak, liveBoxCount, isLiveSlot]

/-- Theorem 36 (Negative Control): Use-after-free (`dropBox` before `getField`) traps in
    boxed execution while naive scalarization succeeds. -/
theorem neg_control_use_after_free_breaks_sroa :
    ∃ (h : RcHeap) (env : RegEnv) (init : List Word) (stmts : List BoxStmt) (ret : SExpr),
      evalBoxed h env init stmts ret = none ∧
      evalScalarized h env init stmts ret ≠ none := by
  refine ⟨[], fun _ => 0, [13], [.dropBox, .getField 0 0], .reg 0, ?_, ?_⟩
  · simp [evalBoxed, rcAlloc, evalBoxedStmts, stepBoxed, rcDrop, rcGet, rcSet]
  · simp [evalScalarized, evalScalarizedStmts, stepScalarized, evalSExpr, regSet]

end ZedVerify.IrOptV12FlatArrHoistSroaUnboxSound
