/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof (#346):
  `v22` Zero-Alias Unique Struct-Field Array Stealing (`s1_box_take_field`)

  Mirrors:
    - `zed/selfhost/stage1_driver/ir_opt_v11_unique_field_arr_steal.zed`
    - `zed/selfhost/stage1_driver/rt_shim.c` (`s1_box_take_field`, `s1_box_set`)
  Standalone (zero imports beyond Lean 4 `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/V22UniqueFieldArrStealSound.lean
-/

namespace ZedVerify.V22UniqueFieldArrStealSound

/-! ## 1. Perceus Heap & Linear Ownership Runtime Semantics -/

/-- Heap cell: RC-tracked struct box (`0` = null/stolen field), RC-tracked array
    (tracking flat vs COW `wtrie` demotion), or `.freed` slot. -/
inductive Obj where
  | boxObj (rc : Nat) (fields : List Nat)
  | arrObj (rc : Nat) (elems : List Int) (isWtrie : Bool)
  | freed
  deriving Repr, DecidableEq

/-- 1-indexed heap (`ptr = 0` is NULL sentinel; `ptr = k + 1` indexes `h[k]`). -/
abbrev Heap := List Obj

def isLiveObj : Obj → Bool
  | .boxObj rc _ => decide (rc > 0)
  | .arrObj rc _ _ => decide (rc > 0)
  | .freed => false

/-- Number of live heap allocations (exact Perceus `live == 0` exit invariant). -/
def liveCount (h : Heap) : Nat :=
  (h.filter isLiveObj).length

def getObj (h : Heap) (p : Nat) : Option Obj :=
  if p == 0 then none else h[p - 1]?

def setObj (h : Heap) (p : Nat) (o : Obj) : Heap :=
  if p == 0 then h else h.set (p - 1) o

/-- Allocates a new object and returns `(heap', ptr)` with `ptr ≥ 1`. -/
def allocObj (h : Heap) (o : Obj) : Heap × Nat :=
  (h ++ [o], h.length + 1)

/-- `s1_rc_dup(p)`: fails (`none`) on UAF (`freed` or `rc = 0`); null (`0`) is a no-op. -/
def rcDup (h : Heap) (p : Nat) : Option Heap :=
  if p == 0 then some h
  else
    match getObj h p with
    | some (.boxObj rc fs) =>
        if rc > 0 then some (setObj h p (.boxObj (rc + 1) fs)) else none
    | some (.arrObj rc es wt) =>
        if rc > 0 then some (setObj h p (.arrObj (rc + 1) es wt)) else none
    | _ => none

/-- Drops a list of child pointers (fuel-bounded). -/
def dropFields (dropFn : Heap → Nat → Option Heap) (h : Heap) : List Nat → Option Heap
  | [] => some h
  | p :: ps => do
      let h1 ← dropFn h p
      dropFields dropFn h1 ps

/-- `s1_rc_drop(p)`: fails (`none`) on double-free / UAF (`freed` or `rc = 0`);
    when `rc = 1`, marks `.freed` and recursively drops non-null child fields. -/
def rcDropFuel : Nat → Heap → Nat → Option Heap
  | 0, h, p => if p == 0 then some h else none
  | fuel + 1, h, p =>
      if p == 0 then some h
      else
        match getObj h p with
        | some (.boxObj rc fs) =>
            if rc == 0 then none
            else if rc == 1 then
              dropFields (rcDropFuel fuel) (setObj h p .freed) fs
            else
              some (setObj h p (.boxObj (rc - 1) fs))
        | some (.arrObj rc es wt) =>
            if rc == 0 then none
            else if rc == 1 then
              some (setObj h p .freed)
            else
              some (setObj h p (.arrObj (rc - 1) es wt))
        | _ => none

def rcDrop (h : Heap) (p : Nat) : Option Heap := rcDropFuel 4 h p

/-- `load_i64(st, off)`: reads field pointer `fields[off]` (fails on UAF or OOB). -/
def boxLoad (h : Heap) (st off : Nat) : Option Nat :=
  match getObj h st with
  | some (.boxObj rc fs) => if rc > 0 then fs[off]? else none
  | _ => none

/-- Exact `s1_box_take_field(st, off)` from `rt_shim.c`:
    - When `st.rc == 1`: steals ownership by writing `0` (null) to `st[off]` (NO `rcDup`!).
    - When `st.rc > 1`: preserves `st[off]` untouched and calls `rcDup` (COW isolation!). -/
def boxTakeField (h : Heap) (st off : Nat) : Option (Heap × Nat) :=
  match getObj h st with
  | some (.boxObj rc fs) =>
      if rc == 0 then none
      else
        match fs[off]? with
        | none => none
        | some val =>
            if rc == 1 then
              some (setObj h st (.boxObj 1 (fs.set off 0)), val)
            else do
              let h1 ← rcDup h val
              some (h1, val)
  | _ => none

/-- Exact `s1_arr_set(arr, idx, newVal)`:
    - `rc == 1`: in-place flat update (`isWtrie` preserved, NO `wtrie` demotion, NO alloc!).
    - `rc > 1`: COW copy (allocates fresh array with `isWtrie = true`, drops old ref). -/
def arrSet (h : Heap) (arr idx : Nat) (newVal : Int) : Option (Heap × Nat) :=
  match getObj h arr with
  | some (.arrObj rc es wt) =>
      if rc == 0 || idx ≥ es.length then none
      else if rc == 1 then
        some (setObj h arr (.arrObj 1 (es.set idx newVal) wt), arr)
      else
        let h1 := setObj h arr (.arrObj (rc - 1) es wt)
        some (allocObj h1 (.arrObj 1 (es.set idx newVal) true))
  | _ => none

/-- Helper: `rcDup`s all fields except index `skipIdx`. -/
def dupOtherFields (h : Heap) (skipIdx : Nat) : List Nat → Nat → Option Heap
  | [], _ => some h
  | p :: ps, cur => do
      let h1 ← if cur == skipIdx then some h else rcDup h p
      dupOtherFields h1 skipIdx ps (cur + 1)

/-- Exact `s1_box_set(st, off, newVal)` (`st` OWNED, `newVal` OWNED):
    - `rc == 1`: drops old `st[off]` (no-op if stolen `0`!) and overwrites `st[off] := newVal` in-place.
    - `rc > 1`: allocates fresh box with `st[off] := newVal`, `rcDup`s sibling fields, drops `st`. -/
def boxSet (h : Heap) (st off newVal : Nat) : Option (Heap × Nat) :=
  match getObj h st with
  | some (.boxObj rc fs) =>
      if rc == 0 || off ≥ fs.length then none
      else if rc == 1 then
        match fs[off]? with
        | none => none
        | some oldVal => do
            let h1 ← rcDrop h oldVal
            some (setObj h1 st (.boxObj 1 (fs.set off newVal)), st)
      else do
        let h1 ← dupOtherFields h off fs 0
        let h2 := setObj h1 st (.boxObj (rc - 1) fs)
        some (allocObj h2 (.boxObj 1 (fs.set off newVal)))
  | _ => none

/-! ## 2. Original (`load + rc_dup`) vs Stolen (`s1_box_take_field`) Pipelines -/

/-- Original pipeline before `v11_unique_field_arr_steal`: `load + dup + arr_set + box_set`. -/
def runOriginal (h : Heap) (st off idx : Nat) (newVal : Int) : Option (Heap × Nat) := do
  let v ← boxLoad h st off
  let h1 ← rcDup h v
  let (h2, v') ← arrSet h1 v idx newVal
  boxSet h2 st off v'

/-- Optimized pipeline using `s1_box_take_field`: `take_field + arr_set + box_set`. -/
def runStolen (h : Heap) (st off idx : Nat) (newVal : Int) : Option (Heap × Nat) := do
  let (h1, v) ← boxTakeField h st off
  let (h2, v') ← arrSet h1 v idx newVal
  boxSet h2 st off v'

/-- Reads the array elements stored at field `off` of box `st` in heap `h`. -/
def observeBoxArr (h : Heap) (st off : Nat) : Option (List Int) := do
  let arr ← boxLoad h st off
  match getObj h arr with
  | some (.arrObj rc es _) => if rc > 0 then some es else none
  | _ => none

/-- Returns whether the array stored at field `off` of box `st` is flat (`isWtrie = false`). -/
def isFlatBoxArr (h : Heap) (st off : Nat) : Bool :=
  match boxLoad h st off with
  | some arr =>
      match getObj h arr with
      | some (.arrObj rc _ wt) => decide (rc > 0) && !wt
      | _ => false
  | none => false

/-- Canonical zero-alias 2-object initial heap:
    - ptr 1: flat array `.arrObj 1 elems false` (uniquely held by box field 0)
    - ptr 2: struct box `.boxObj boxRc [1, 0]` (with `boxRc = 1` unique OR `boxRc = k + 2` shared) -/
def initHeap (boxRc : Nat) (elems : List Int) : Heap :=
  [.arrObj 1 elems false, .boxObj boxRc [1, 0]]

/-! ## 3. Case 1 (`st.RC == 1`): Exact Equivalence, Flat In-Place Update, Zero Leak/UAF/DF -/

/-- **Unique-Owner (`st.RC == 1`) Main Soundness Theorem**:
    1. Both original and stolen pipelines succeed (zero UAF, zero double-free).
    2. **Exact functional equivalence**: both produce identical array elements `elems.set idx newVal`.
    3. **No `wtrie` demotion / zero allocation**: the stolen pipeline updates `arr` in-place
       with `isWtrie = false` and `hStolen.length = 2`, whereas the original demotes to `wtrie`!
    4. **Exact Perceus RC balance**: dropping the returned box exits with `liveCount == 0`
       (zero leak, zero double-free)! -/
theorem unique_rc1_steal_sound (elems : List Int) (idx : Nat) (newVal : Int)
    (hidx : idx < elems.length) :
    let h0 := initHeap 1 elems
    ∃ hOrig stOrig hStolen stStolen hOrigEnd hStolenEnd,
      runOriginal h0 2 0 idx newVal = some (hOrig, stOrig) ∧
      runStolen h0 2 0 idx newVal = some (hStolen, stStolen) ∧
      observeBoxArr hOrig stOrig 0 = some (elems.set idx newVal) ∧
      observeBoxArr hStolen stStolen 0 = some (elems.set idx newVal) ∧
      isFlatBoxArr hStolen stStolen 0 = true ∧
      isFlatBoxArr hOrig stOrig 0 = false ∧
      hStolen.length = h0.length ∧
      rcDrop hOrig stOrig = some hOrigEnd ∧
      rcDrop hStolen stStolen = some hStolenEnd ∧
      liveCount hOrigEnd = 0 ∧
      liveCount hStolenEnd = 0 := by
  have hnotge : ¬ (idx ≥ elems.length) := Nat.not_le.mpr hidx
  refine ⟨[.freed, .boxObj 1 [3, 0], .arrObj 1 (elems.set idx newVal) true], 2,
          [.arrObj 1 (elems.set idx newVal) false, .boxObj 1 [1, 0]], 2,
          [.freed, .freed, .freed], [.freed, .freed], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [initHeap, runOriginal, boxLoad, getObj, rcDup, setObj, arrSet, hnotge,
          allocObj, boxSet, rcDrop, rcDropFuel]
  · simp [initHeap, runStolen, boxTakeField, getObj, setObj, arrSet, hnotge,
          boxSet, rcDrop, rcDropFuel]
  · simp [observeBoxArr, boxLoad, getObj]
  · simp [observeBoxArr, boxLoad, getObj]
  · simp [isFlatBoxArr, boxLoad, getObj]
  · simp [isFlatBoxArr, boxLoad, getObj]
  · simp [initHeap]
  · simp [rcDrop, rcDropFuel, getObj, setObj, dropFields]
  · simp [rcDrop, rcDropFuel, getObj, setObj, dropFields]
  · simp [liveCount, isLiveObj]
  · simp [liveCount, isLiveObj]

/-! ## 4. Case 2 (`st.RC > 1`): Exact Equivalence, COW Isolation, Exact Perceus Balance -/

/-- **Shared-Owner (`st.RC = k + 2 > 1`) Main Soundness Theorem**:
    1. `runStolen` produces the **EXACT same heap and result pointer** as `runOriginal`
       (`s1_box_take_field` falls back to `rcDup` without zeroing `st[off]`).
    2. **COW isolation**: the original shared handle `ptr 2` still observes the unmodified
       original `elems`, while the updated handle `stStolen` observes `elems.set idx newVal`!
    3. **Exact Perceus RC balance**: when `st.RC == 2`, dropping both handles exits with
       `liveCount == 0` (zero leak, zero UAF, zero double-free)! -/
theorem shared_rc_gt1_steal_cow_sound (k : Nat) (elems : List Int) (idx : Nat) (newVal : Int)
    (hidx : idx < elems.length) :
    let h0 := initHeap (k + 2) elems
    runStolen h0 2 0 idx newVal = runOriginal h0 2 0 idx newVal ∧
    ∃ hOut stNew,
      runStolen h0 2 0 idx newVal = some (hOut, stNew) ∧
      observeBoxArr hOut 2 0 = some elems ∧
      observeBoxArr hOut stNew 0 = some (elems.set idx newVal) := by
  have hnotge : ¬ (idx ≥ elems.length) := Nat.not_le.mpr hidx
  have heq : runStolen (initHeap (k + 2) elems) 2 0 idx newVal =
      runOriginal (initHeap (k + 2) elems) 2 0 idx newVal := by
    simp [initHeap, runStolen, runOriginal, boxTakeField, boxLoad, getObj, rcDup, setObj,
          arrSet, hnotge, allocObj, boxSet, dupOtherFields]
  refine ⟨heq,
    [.arrObj 1 elems false, .boxObj (k + 1) [1, 0], .arrObj 1 (elems.set idx newVal) true,
     .boxObj 1 [3, 0]], 4, ?_, ?_, ?_⟩
  · simp [initHeap, runStolen, boxTakeField, getObj, rcDup, setObj, arrSet, hnotge,
          allocObj, boxSet, dupOtherFields]
  · simp [observeBoxArr, boxLoad, getObj]
  · simp [observeBoxArr, boxLoad, getObj]

/-- Shared `st.RC == 2` full cleanup: dropping both the new box and the preserved shared box
    reaches `liveCount == 0` with zero UAF and zero double-free. -/
theorem shared_rc2_steal_zero_leak (elems : List Int) (idx : Nat) (newVal : Int)
    (hidx : idx < elems.length) :
    let h0 := initHeap 2 elems
    ∃ hOut stNew hMid hEnd,
      runStolen h0 2 0 idx newVal = some (hOut, stNew) ∧
      rcDrop hOut stNew = some hMid ∧
      rcDrop hMid 2 = some hEnd ∧
      liveCount hEnd = 0 := by
  have hnotge : ¬ (idx ≥ elems.length) := Nat.not_le.mpr hidx
  refine ⟨[.arrObj 1 elems false, .boxObj 1 [1, 0], .arrObj 1 (elems.set idx newVal) true,
           .boxObj 1 [3, 0]], 4,
          [.arrObj 1 elems false, .boxObj 1 [1, 0], .freed, .freed],
          [.freed, .freed, .freed, .freed], ?_, ?_, ?_, ?_⟩
  · simp [initHeap, runStolen, boxTakeField, getObj, rcDup, setObj, arrSet, hnotge,
          allocObj, boxSet, dupOtherFields]
  · simp [rcDrop, rcDropFuel, getObj, setObj, dropFields]
  · simp [rcDrop, rcDropFuel, getObj, setObj, dropFields]
  · simp [liveCount, isLiveObj]

/-! ## 5. Post-Steal Use Verifier (`post_steal_ok`) & Mechanized Counterexample -/

/-- Post-steal operations touching the stolen box `st` (mirroring `scan_post_blk`). -/
inductive PostOp where
  | readField (f : Nat)
  | writeField (f : Nat)
  | boxSetField (f : Nat)
  | takeOtherField (f : Nat)
  | dropBox
  | escapeBox
  deriving Repr, DecidableEq

/-- Exact forward scanner matching `scan_post_blk` / `post_steal_ok` in
    `ir_opt_v11_unique_field_arr_steal.zed`: rejects ANY read of `st[stolenOff]` before
    `boxSetField stolenOff` or `dropBox`, and rejects escaping `st` while `stolenOff` is null. -/
def postStealOk (stolenOff : Nat) : List PostOp → Bool
  | [] => false
  | op :: rest =>
      match op with
      | .dropBox => true
      | .boxSetField f => if f == stolenOff then true else postStealOk stolenOff rest
      | .readField f => if f == stolenOff then false else postStealOk stolenOff rest
      | .writeField f => if f == stolenOff then false else postStealOk stolenOff rest
      | .takeOtherField f => if f == stolenOff then false else postStealOk stolenOff rest
      | .escapeBox => false

/-- **Post-Steal Read Rejection Theorem**: Any sequence that reads `st[stolenOff]` before
    `boxSetField stolenOff` or `dropBox` is strictly rejected by `postStealOk`. -/
theorem postStealOk_rejects_read_before_restore (stolenOff : Nat) (pre suf : List PostOp)
    (hpre : ∀ op ∈ pre, op ≠ .dropBox ∧ op ≠ .boxSetField stolenOff) :
    postStealOk stolenOff (pre ++ .readField stolenOff :: suf) = false := by
  induction pre with
  | nil => simp [postStealOk]
  | cons op ops ih =>
      have ⟨hnd, hns⟩ := hpre op (List.mem_cons_self ..)
      have ih' := ih (fun x hx => hpre x (List.mem_cons_of_mem _ hx))
      simp only [List.cons_append, postStealOk]
      cases op with
      | dropBox => exact absurd rfl hnd
      | escapeBox => rfl
      | boxSetField f =>
          have hne : (f == stolenOff) = false := beq_false_of_ne (fun h => hns (congrArg _ h))
          simp [hne, ih']
      | readField f | writeField f | takeOtherField f =>
          by_cases hf : f == stolenOff
          · simp [hf]
          · simp [hf, ih']

/-- **Mechanized Counterexample**: Reading `st[off]` after `s1_box_take_field` (when `st.rc == 1`)
    returns `0` (null pointer corruption!) instead of the live array pointer `1`, proving why
    `postStealOk` MUST reject every post-steal read of `st[off]`. -/
theorem counterexample_post_steal_read_corrupts_null :
    let h0 := initHeap 1 [10, 20]
    (do let _ ← boxLoad h0 2 0; let h1 ← rcDup h0 1; boxLoad h1 2 0) = some 1 ∧
    (do let (h1, _) ← boxTakeField h0 2 0; boxLoad h1 2 0) = some 0 ∧
    postStealOk 0 [.readField 0, .boxSetField 0] = false ∧
    postStealOk 0 [.readField 1, .boxSetField 0] = true := by
  decide

/-- `@cryptosafe` functions are skipped verbatim (identity). -/
def applyStealPass (isCryptoSafe : Bool) (stolenOff : Nat) (ops : List PostOp) : Bool :=
  !isCryptoSafe && postStealOk stolenOff ops

theorem cryptosafe_skipped (stolenOff : Nat) (ops : List PostOp) :
    applyStealPass true stolenOff ops = false := rfl

end ZedVerify.V22UniqueFieldArrStealSound

#print axioms ZedVerify.V22UniqueFieldArrStealSound.unique_rc1_steal_sound
#print axioms ZedVerify.V22UniqueFieldArrStealSound.shared_rc_gt1_steal_cow_sound
#print axioms ZedVerify.V22UniqueFieldArrStealSound.shared_rc2_steal_zero_leak
#print axioms ZedVerify.V22UniqueFieldArrStealSound.postStealOk_rejects_read_before_restore
#print axioms ZedVerify.V22UniqueFieldArrStealSound.counterexample_post_steal_read_corrupts_null
#print axioms ZedVerify.V22UniqueFieldArrStealSound.cryptosafe_skipped
