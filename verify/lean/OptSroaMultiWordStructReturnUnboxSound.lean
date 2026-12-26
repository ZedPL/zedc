/-
  Wave 68b — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/OptSroaMultiWordStructReturnUnboxSound.lean

  Scalar Replacement of Aggregates (SROA) Multi-Word Struct Return & Loop-Carried
  Unboxing Soundness without Perceus RC Leaks:
    1. Exact ABI eligibility gate (`2 ≤ fieldCount ≤ 4`, non-escaping, no finalizer)
    2. Exact Perceus child RC cancellation algebra (aliased child handles & field overwrites)
    3. Lockstep bisimulation across callee returns, n-iteration loop-carried state & drops
    4. Exact observable trace & child RC heap equivalence with boxed Perceus baseline
    5. Zero Perceus RC leaks (`childRc = h0`, `totalRc = 0` from a clean heap)
    6. Zero wrapper allocs & zero wrapper RC traffic vs. `iters + 1` boxed allocations
    7. Positive witnesses (2-, 3-, 4-field structs) + 3 fail-closed negative controls

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/OptSroaMultiWordStructReturnUnboxSound.lean
-/

namespace ZedVerify.OptSroaMultiWordStructReturnUnboxSound
/-! ## Section 1: Core Data Model, 2-4 Field Multi-Word Structs & Eligibility -/

abbrev ObjId := Nat
abbrev BoxId := Nat
abbrev RcHeap := List Nat
inductive Word where | imm (v : Nat) | ref (id : ObjId) deriving DecidableEq, Repr
inductive Arity where | two | three | four deriving DecidableEq, Repr
inductive MultiWord where
  | w2 (f0 f1 : Word) | w3 (f0 f1 f2 : Word) | w4 (f0 f1 f2 f3 : Word)
  deriving DecidableEq, Repr
def Arity.toNat : Arity → Nat | .two => 2 | .three => 3 | .four => 4
def MultiWord.arity : MultiWord → Arity | .w2 _ _ => .two | .w3 _ _ _ => .three | .w4 _ _ _ _ => .four
def MultiWord.toList : MultiWord → List Word
  | .w2 a b => [a, b] | .w3 a b c => [a, b, c] | .w4 a b c d => [a, b, c, d]
def MultiWord.get : MultiWord → Nat → Word
  | .w2 a _, 0 => a | .w2 _ b, 1 => b
  | .w3 a _ _, 0 => a | .w3 _ b _, 1 => b | .w3 _ _ c, 2 => c
  | .w4 a _ _ _, 0 => a | .w4 _ b _ _, 1 => b | .w4 _ _ c _, 2 => c | .w4 _ _ _ d, 3 => d
  | _, _ => .imm 0
def MultiWord.set : MultiWord → Nat → Word → MultiWord
  | .w2 _ b, 0, v => .w2 v b | .w2 a _, 1, v => .w2 a v
  | .w3 _ b c, 0, v => .w3 v b c | .w3 a _ c, 1, v => .w3 a v c | .w3 a b _, 2, v => .w3 a b v
  | .w4 _ b c d, 0, v => .w4 v b c d | .w4 a _ c d, 1, v => .w4 a v c d
  | .w4 a b _ d, 2, v => .w4 a b v d | .w4 a b c _, 3, v => .w4 a b c v
  | mw, _, _ => mw
def Word.obsVal : Word → Nat | .imm v => v | .ref id => id
def Word.isRef : Word → Nat | .imm _ => 0 | .ref _ => 1
def Word.valid (bound : Nat) : Word → Prop | .imm _ => True | .ref id => id < bound
def MultiWord.refCount (mw : MultiWord) : Nat := mw.toList.foldl (fun acc w => acc + w.isRef) 0
def MultiWord.refsValid (bound : Nat) (mw : MultiWord) : Prop := ∀ w, w ∈ mw.toList → w.valid bound
structure SroaMeta where
  fieldCount   : Nat
  escapes      : Bool
  hasFinalizer : Bool
  deriving DecidableEq, Repr
def sroaEligible (m : SroaMeta) : Bool :=
  decide (2 ≤ m.fieldCount) && decide (m.fieldCount ≤ 4) && !m.escapes && !m.hasFinalizer
theorem sroaEligible_iff (m : SroaMeta) :
    sroaEligible m = true ↔
      2 ≤ m.fieldCount ∧ m.fieldCount ≤ 4 ∧ m.escapes = false ∧ m.hasFinalizer = false := by
  unfold sroaEligible; cases he : m.escapes <;> cases hf : m.hasFinalizer <;> simp
theorem multiWord_arity_bounds (mw : MultiWord) : 2 ≤ mw.arity.toNat ∧ mw.arity.toNat ≤ 4 := by
  cases mw <;> simp [MultiWord.arity, Arity.toNat]
theorem multiWord_toList_length (mw : MultiWord) : mw.toList.length = mw.arity.toNat := by
  cases mw <;> rfl
theorem multiWord_toList_set (mw : MultiWord) (idx : Nat) (v : Word) :
    (mw.set idx v).toList = mw.toList.set idx v := by
  cases mw with
  | w2 _ _ => match idx with | 0 | 1 | _ + 2 => rfl
  | w3 _ _ _ => match idx with | 0 | 1 | 2 | _ + 3 => rfl
  | w4 _ _ _ _ => match idx with | 0 | 1 | 2 | 3 | _ + 4 => rfl
theorem multiWord_get_eq_getElem (mw : MultiWord) (idx : Nat) (h : idx < mw.toList.length) :
    mw.get idx = mw.toList[idx] := by
  cases mw with
  | w2 _ _ => match idx, h with | 0, _ | 1, _ => rfl | _ + 2, hlt => simp [MultiWord.toList] at hlt; omega
  | w3 _ _ _ => match idx, h with | 0, _ | 1, _ | 2, _ => rfl | _ + 3, hlt => simp [MultiWord.toList] at hlt; omega
  | w4 _ _ _ _ => match idx, h with | 0, _ | 1, _ | 2, _ | 3, _ => rfl | _ + 4, hlt => simp [MultiWord.toList] at hlt; omega
/-! ## Section 2: Perceus Child RC Heap & Exact Cancellation Algebra -/
def zeroHeap (n : Nat) : RcHeap := List.replicate n 0
def rcInc : RcHeap → ObjId → RcHeap
  | [], _ => [] | x :: xs, 0 => (x + 1) :: xs | x :: xs, k + 1 => x :: rcInc xs k
def rcDec : RcHeap → ObjId → RcHeap
  | [], _ => [] | x :: xs, 0 => (x - 1) :: xs | x :: xs, k + 1 => x :: rcDec xs k
def totalRc : RcHeap → Nat | [] => 0 | x :: xs => x + totalRc xs
def retainWord (h : RcHeap) : Word → RcHeap | .imm _ => h | .ref id => rcInc h id
def dropWord (h : RcHeap) : Word → RcHeap | .imm _ => h | .ref id => rcDec h id
def retainWords (h : RcHeap) : List Word → RcHeap | [] => h | w :: ws => retainWords (retainWord h w) ws
def dropWords (h : RcHeap) : List Word → RcHeap | [] => h | w :: ws => dropWords (dropWord h w) ws
def retainMultiWord (h : RcHeap) (mw : MultiWord) : RcHeap := retainWords h mw.toList
def dropMultiWord (h : RcHeap) (mw : MultiWord) : RcHeap := dropWords h mw.toList
theorem rcInc_length (h : RcHeap) (i : ObjId) : (rcInc h i).length = h.length := by
  induction h generalizing i with
  | nil => rfl | cons _ _ ih => cases i with | zero => rfl | succ k => simp [rcInc, ih]
theorem retainWord_length (h : RcHeap) (w : Word) : (retainWord h w).length = h.length := by
  cases w with | imm _ => rfl | ref id => exact rcInc_length h id
theorem retainWords_length (h : RcHeap) (ws : List Word) : (retainWords h ws).length = h.length := by
  induction ws generalizing h with
  | nil => rfl | cons w ws ih => simp [retainWords, ih, retainWord_length]
theorem rcInc_comm (h : RcHeap) (i j : ObjId) : rcInc (rcInc h i) j = rcInc (rcInc h j) i := by
  induction h generalizing i j with
  | nil => rfl
  | cons _ _ ih =>
    cases i with | zero => cases j with | zero => rfl | succ _ => rfl
                 | succ i' => cases j with | zero => rfl | succ j' => simp [rcInc, ih]
theorem rcDec_rcInc (h : RcHeap) (i : ObjId) (hi : i < h.length) : rcDec (rcInc h i) i = h := by
  induction h generalizing i with
  | nil => cases hi
  | cons _ _ ih => cases i with | zero => simp [rcInc, rcDec] | succ k => simp [rcInc, rcDec, ih k (Nat.lt_of_succ_lt_succ hi)]
theorem retainWord_comm (h : RcHeap) (w1 w2 : Word) :
    retainWord (retainWord h w1) w2 = retainWord (retainWord h w2) w1 := by
  cases w1 <;> cases w2 <;> simp [retainWord, rcInc_comm]
theorem dropWord_retainWord (h : RcHeap) (w : Word) (hw : w.valid h.length) :
    dropWord (retainWord h w) w = h := by
  cases w with | imm _ => rfl | ref id => exact rcDec_rcInc h id hw
theorem retainWords_retainWord_comm (h : RcHeap) (w : Word) (ws : List Word) :
    retainWords (retainWord h w) ws = retainWord (retainWords h ws) w := by
  induction ws generalizing h with
  | nil => rfl | cons u _ ih => simp only [retainWords]; rw [retainWord_comm h w u, ih (retainWord h u)]
theorem retainWords_comm (h : RcHeap) (ws1 ws2 : List Word) :
    retainWords (retainWords h ws1) ws2 = retainWords (retainWords h ws2) ws1 := by
  induction ws1 generalizing h with
  | nil => rfl | cons w _ ih => simp only [retainWords]; rw [ih (retainWord h w), retainWords_retainWord_comm]
theorem dropWords_retainWords (h : RcHeap) (ws : List Word)
    (hvalid : ∀ w, w ∈ ws → w.valid h.length) : dropWords (retainWords h ws) ws = h := by
  induction ws generalizing h with
  | nil => rfl
  | cons w ws ih =>
    have hw : w.valid h.length := hvalid w (List.mem_cons_self ..)
    have hws : ∀ u, u ∈ ws → u.valid h.length := fun u hu => hvalid u (List.mem_cons_of_mem w hu)
    simp only [retainWords, dropWords]; rw [retainWords_retainWord_comm]
    have hw' : w.valid (retainWords h ws).length := by rw [retainWords_length]; exact hw
    rw [dropWord_retainWord (retainWords h ws) w hw']; exact ih h hws
theorem retainMultiWord_comm (h : RcHeap) (mw1 mw2 : MultiWord) :
    retainMultiWord (retainMultiWord h mw1) mw2 = retainMultiWord (retainMultiWord h mw2) mw1 :=
  retainWords_comm h mw1.toList mw2.toList
theorem dropMultiWord_retainMultiWord (h : RcHeap) (mw : MultiWord)
    (hvalid : mw.refsValid h.length) : dropMultiWord (retainMultiWord h mw) mw = h :=
  dropWords_retainWords h mw.toList hvalid
theorem updateWord_retainWords (h : RcHeap) (ws : List Word) (idx : Nat) (v : Word)
    (hidx : idx < ws.length) (hvalid : ∀ w, w ∈ ws → w.valid h.length) :
    dropWord (retainWord (retainWords h ws) v) ws[idx] = retainWords h (ws.set idx v) := by
  induction ws generalizing h idx with
  | nil => cases hidx
  | cons w ws ih =>
    cases idx with
    | zero =>
      have hw : w.valid h.length := hvalid w (List.mem_cons_self ..)
      simp only [retainWords, List.getElem_cons_zero, List.set_cons_zero]
      rw [retainWords_retainWord_comm h w ws, retainWord_comm (retainWords h ws) w v]
      have hw' : w.valid (retainWord (retainWords h ws) v).length := by rw [retainWord_length, retainWords_length]; exact hw
      rw [dropWord_retainWord _ w hw', ← retainWords_retainWord_comm h v ws]
    | succ k =>
      have hws : ∀ u, u ∈ ws → u.valid (retainWord h w).length := fun u hu => by rw [retainWord_length]; exact hvalid u (List.mem_cons_of_mem w hu)
      simp only [retainWords, List.getElem_cons_succ, List.set_cons_succ]
      exact ih (retainWord h w) k (Nat.lt_of_succ_lt_succ hidx) hws
theorem updateWord_retainMultiWord (h : RcHeap) (mw : MultiWord) (idx : Nat) (v : Word)
    (hidx : idx < mw.arity.toNat) (hvalid : mw.refsValid h.length) :
    dropWord (retainWord (retainMultiWord h mw) v) (mw.get idx) = retainMultiWord h (mw.set idx v) := by
  have hlt : idx < mw.toList.length := by rw [multiWord_toList_length]; exact hidx
  rw [multiWord_get_eq_getElem mw idx hlt]; unfold retainMultiWord; rw [multiWord_toList_set]
  exact updateWord_retainWords h mw.toList idx v hlt hvalid
theorem totalRc_zeroHeap (n : Nat) : totalRc (zeroHeap n) = 0 := by
  induction n with | zero => rfl | succ _ ih => simpa [zeroHeap, List.replicate_succ, totalRc] using ih
/-! ## Section 3: Boxed Perceus Baseline vs. Unboxed Multi-Word SROA Semantics -/
structure BoxEntry where
  payload : MultiWord
  rc      : Nat
  alive   : Bool
  deriving DecidableEq, Repr
structure RcStats where
  wrapperAllocs : Nat
  wrapperRcIncs : Nat
  wrapperRcDecs : Nat
  childRcIncs   : Nat
  childRcDecs   : Nat
  deriving DecidableEq, Repr
structure BoxedState where
  boxes   : List BoxEntry
  childRc : RcHeap
  trace   : List Nat
  stats   : RcStats
  deriving DecidableEq, Repr
structure UnboxedState where
  childRc : RcHeap
  trace   : List Nat
  stats   : RcStats
  deriving DecidableEq, Repr
structure StructLoopProg where
  abi        : SroaMeta
  initVal    : MultiWord
  callee     : MultiWord → MultiWord
  observeIdx : Nat
  updateIdx  : Nat
  updateVal  : Word
  iters      : Nat
def RcStats.empty : RcStats := ⟨0, 0, 0, 0, 0⟩
def liveBoxes : List BoxEntry → Nat | [] => 0 | b :: bs => (if b.alive then 1 else 0) + liveBoxes bs
def allocBoxed (st : BoxedState) (mw : MultiWord) : BoxId × BoxedState :=
  (st.boxes.length, ⟨st.boxes ++ [⟨mw, 1, true⟩], retainMultiWord st.childRc mw, st.trace,
    ⟨st.stats.wrapperAllocs + 1, st.stats.wrapperRcIncs + 1, st.stats.wrapperRcDecs,
     st.stats.childRcIncs + mw.refCount, st.stats.childRcDecs⟩⟩)
def updateBoxedField (st : BoxedState) (bid : BoxId) (idx : Nat) (v : Word) : BoxedState :=
  match st.boxes[bid]? with
  | some b => let oldW := b.payload.get idx
    ⟨st.boxes.set bid ⟨b.payload.set idx v, b.rc, b.alive⟩, dropWord (retainWord st.childRc v) oldW, st.trace,
     ⟨st.stats.wrapperAllocs, st.stats.wrapperRcIncs, st.stats.wrapperRcDecs,
      st.stats.childRcIncs + v.isRef, st.stats.childRcDecs + oldW.isRef⟩⟩
  | none => st
def dropBoxed (st : BoxedState) (bid : BoxId) : BoxedState :=
  match st.boxes[bid]? with
  | some b => if b.rc - 1 == 0 then
      ⟨st.boxes.set bid ⟨b.payload, 0, false⟩, dropMultiWord st.childRc b.payload, st.trace,
       ⟨st.stats.wrapperAllocs, st.stats.wrapperRcIncs, st.stats.wrapperRcDecs + 1,
        st.stats.childRcIncs, st.stats.childRcDecs + b.payload.refCount⟩⟩
    else ⟨st.boxes.set bid ⟨b.payload, b.rc - 1, b.alive⟩, st.childRc, st.trace,
       ⟨st.stats.wrapperAllocs, st.stats.wrapperRcIncs, st.stats.wrapperRcDecs + 1, st.stats.childRcIncs, st.stats.childRcDecs⟩⟩
  | none => st
def readBoxed (st : BoxedState) (bid : BoxId) (idx : Nat) : BoxedState :=
  match st.boxes[bid]? with | some b => ⟨st.boxes, st.childRc, st.trace ++ [(b.payload.get idx).obsVal], st.stats⟩ | none => st
def loopStepBoxed (p : StructLoopProg) (bid : BoxId) (st : BoxedState) : BoxId × BoxedState :=
  let st1 := readBoxed st bid p.observeIdx
  let nextMw := match st1.boxes[bid]? with | some b => p.callee b.payload | none => p.initVal
  let (nextBid, st2) := allocBoxed st1 nextMw
  (nextBid, dropBoxed (updateBoxedField st2 nextBid p.updateIdx p.updateVal) bid)
def runLoopBoxed (p : StructLoopProg) : Nat → BoxId → BoxedState → BoxId × BoxedState
  | 0, bid, st => (bid, st) | n + 1, bid, st => let (bid', st') := loopStepBoxed p bid st; runLoopBoxed p n bid' st'
def execProgramBoxed (p : StructLoopProg) (h0 : RcHeap) : BoxedState :=
  let (bid0, st0) := allocBoxed ⟨[], h0, [], RcStats.empty⟩ p.initVal
  let (bidN, stN) := runLoopBoxed p p.iters bid0 st0
  dropBoxed (readBoxed stN bidN p.observeIdx) bidN
def returnUnboxed (st : UnboxedState) (mw : MultiWord) : MultiWord × UnboxedState :=
  (mw, ⟨retainMultiWord st.childRc mw, st.trace,
    ⟨st.stats.wrapperAllocs, st.stats.wrapperRcIncs, st.stats.wrapperRcDecs, st.stats.childRcIncs + mw.refCount, st.stats.childRcDecs⟩⟩)
def readUnboxed (st : UnboxedState) (mw : MultiWord) (idx : Nat) : UnboxedState :=
  ⟨st.childRc, st.trace ++ [(mw.get idx).obsVal], st.stats⟩
def updateUnboxedField (st : UnboxedState) (mw : MultiWord) (idx : Nat) (v : Word) : MultiWord × UnboxedState :=
  let oldW := mw.get idx
  (mw.set idx v, ⟨dropWord (retainWord st.childRc v) oldW, st.trace,
    ⟨st.stats.wrapperAllocs, st.stats.wrapperRcIncs, st.stats.wrapperRcDecs, st.stats.childRcIncs + v.isRef, st.stats.childRcDecs + oldW.isRef⟩⟩)
def dropUnboxed (st : UnboxedState) (mw : MultiWord) : UnboxedState :=
  ⟨dropMultiWord st.childRc mw, st.trace,
   ⟨st.stats.wrapperAllocs, st.stats.wrapperRcIncs, st.stats.wrapperRcDecs, st.stats.childRcIncs, st.stats.childRcDecs + mw.refCount⟩⟩
def loopStepUnboxed (p : StructLoopProg) (mw : MultiWord) (st : UnboxedState) : MultiWord × UnboxedState :=
  let (nextMw, st2) := returnUnboxed (readUnboxed st mw p.observeIdx) (p.callee mw)
  let (updMw, st3) := updateUnboxedField st2 nextMw p.updateIdx p.updateVal
  (updMw, dropUnboxed st3 mw)
def runLoopUnboxed (p : StructLoopProg) : Nat → MultiWord → UnboxedState → MultiWord × UnboxedState
  | 0, mw, st => (mw, st) | n + 1, mw, st => let (mw', st') := loopStepUnboxed p mw st; runLoopUnboxed p n mw' st'
def execProgramUnboxed (p : StructLoopProg) (h0 : RcHeap) : UnboxedState :=
  let (mw0, st0) := returnUnboxed ⟨h0, [], RcStats.empty⟩ p.initVal
  let (mwN, stN) := runLoopUnboxed p p.iters mw0 st0
  dropUnboxed (readUnboxed stN mwN p.observeIdx) mwN
/-! ## Section 4: Bisimulation Invariant & Inductive Loop-Carried Proofs -/
def allDead (bs : List BoxEntry) : Prop := ∀ b, b ∈ bs → b.alive = false
theorem liveBoxes_eq_zero_of_allDead (bs : List BoxEntry) (h : allDead bs) : liveBoxes bs = 0 := by
  induction bs with
  | nil => rfl | cons b _ ih => simp [liveBoxes, h b (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem b hx))]
theorem allDead_set_dead (bs : List BoxEntry) (bid : BoxId) (e : BoxEntry) (he : e.alive = false)
    (hothers : ∀ j, j ≠ bid → (bs[j]?.map (·.alive)).getD false = false) : allDead (bs.set bid e) := by
  intro b hb; rw [List.mem_iff_getElem?] at hb; obtain ⟨j, hj⟩ := hb
  have hjlt : j < bs.length := by simpa [List.length_set] using (List.getElem?_eq_some_iff.mp hj).1
  by_cases hjb : j = bid
  · subst hjb; rw [List.getElem?_set_self hjlt] at hj; injection hj with hEq; subst hEq; exact he
  · rw [List.getElem?_set_ne (Ne.symm hjb)] at hj; have h0 := hothers j hjb; rw [hj] at h0; simpa using h0
structure StateRel (stB : BoxedState) (bid : BoxId) (stU : UnboxedState) (mw : MultiWord) (h0 : RcHeap) : Prop where
  bidLt      : bid < stB.boxes.length
  boxAt      : stB.boxes[bid]? = some ⟨mw, 1, true⟩
  othersDead : ∀ j, j ≠ bid → (stB.boxes[j]?.map (·.alive)).getD false = false
  rcEq       : stU.childRc = stB.childRc
  rcExact    : stB.childRc = retainMultiWord h0 mw
  traceEq    : stU.trace = stB.trace
  zeroAllocs : stU.stats.wrapperAllocs = 0
  zeroIncs   : stU.stats.wrapperRcIncs = 0
  zeroDecs   : stU.stats.wrapperRcDecs = 0
  childIncEq : stU.stats.childRcIncs = stB.stats.childRcIncs
  childDecEq : stU.stats.childRcDecs = stB.stats.childRcDecs
  mwValid    : mw.refsValid h0.length
structure ProgWellFormed (p : StructLoopProg) (h0 : RcHeap) : Prop where
  initValid   : p.initVal.refsValid h0.length
  calleeValid : ∀ mw, mw.refsValid h0.length → (p.callee mw).refsValid h0.length
  calleeArity : ∀ mw, p.updateIdx < (p.callee mw).arity.toNat
  updValid    : p.updateVal.valid h0.length
theorem refsValid_set (mw : MultiWord) (idx : Nat) (v : Word) (bound : Nat)
    (hmw : mw.refsValid bound) (hv : v.valid bound) : (mw.set idx v).refsValid bound := by
  intro w hw; rw [multiWord_toList_set, List.mem_iff_getElem?] at hw; obtain ⟨j, hj⟩ := hw
  have hjlt : j < mw.toList.length := by simpa [List.length_set] using (List.getElem?_eq_some_iff.mp hj).1
  by_cases hji : j = idx
  · subst hji; rw [List.getElem?_set_self hjlt] at hj; injection hj with hEq; subst hEq; exact hv
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hj; exact hmw w (List.mem_iff_getElem?.mpr ⟨j, hj⟩)
theorem init_bisim (p : StructLoopProg) (h0 : RcHeap) (hwf : ProgWellFormed p h0) :
    let rB := allocBoxed ⟨[], h0, [], RcStats.empty⟩ p.initVal
    let rU := returnUnboxed ⟨h0, [], RcStats.empty⟩ p.initVal
    StateRel rB.2 rB.1 rU.2 rU.1 h0 ∧ rB.2.stats.wrapperAllocs = 1 := by
  dsimp only [allocBoxed, returnUnboxed]
  exact ⟨{ bidLt := by simp, boxAt := by simp
           othersDead := fun j hj => by cases j with | zero => exact False.elim (hj rfl) | succ _ => simp
           rcEq := rfl, rcExact := rfl, traceEq := rfl, zeroAllocs := rfl, zeroIncs := rfl
           zeroDecs := rfl, childIncEq := rfl, childDecEq := rfl, mwValid := hwf.initValid }, rfl⟩
theorem loopStep_bisim (p : StructLoopProg) (h0 : RcHeap) (hwf : ProgWellFormed p h0)
    (stB : BoxedState) (bid : BoxId) (stU : UnboxedState) (mw : MultiWord)
    (hrel : StateRel stB bid stU mw h0) :
    let rB := loopStepBoxed p bid stB
    let rU := loopStepUnboxed p mw stU
    StateRel rB.2 rB.1 rU.2 rU.1 h0 ∧ rB.2.stats.wrapperAllocs = stB.stats.wrapperAllocs + 1 := by
  dsimp only [loopStepBoxed, loopStepUnboxed, readBoxed, readUnboxed]; simp only [hrel.boxAt]
  dsimp only [allocBoxed, returnUnboxed, updateBoxedField, updateUnboxedField, dropBoxed, dropUnboxed]
  let newE : BoxEntry := ⟨p.callee mw, 1, true⟩
  let updE : BoxEntry := ⟨(p.callee mw).set p.updateIdx p.updateVal, 1, true⟩
  have hnewAt : (stB.boxes ++ [newE])[stB.boxes.length]? = some newE := by simp
  rw [hnewAt]
  have hbidNe : bid ≠ stB.boxes.length := Nat.ne_of_lt hrel.bidLt
  have holdAt : ((stB.boxes ++ [newE]).set stB.boxes.length updE)[bid]? = some ⟨mw, 1, true⟩ := by
    rw [List.getElem?_set_ne (Ne.symm hbidNe), List.getElem?_append_left hrel.bidLt]; exact hrel.boxAt
  rw [holdAt]; simp only [Nat.sub_self, beq_self_eq_true, ↓reduceIte]
  have hcalValid : (p.callee mw).refsValid h0.length := hwf.calleeValid mw hrel.mwValid
  have hrcStep : dropMultiWord (dropWord (retainWord (retainMultiWord stB.childRc (p.callee mw)) p.updateVal)
      ((p.callee mw).get p.updateIdx)) mw = retainMultiWord h0 ((p.callee mw).set p.updateIdx p.updateVal) := by
    rw [hrel.rcExact]
    have hcalV : (p.callee mw).refsValid (retainMultiWord h0 mw).length := by rw [retainMultiWord, retainWords_length]; exact hcalValid
    rw [updateWord_retainMultiWord _ _ _ _ (hwf.calleeArity mw) hcalV, retainMultiWord_comm h0 mw _]
    have hmwV : mw.refsValid (retainMultiWord h0 ((p.callee mw).set p.updateIdx p.updateVal)).length := by
      rw [retainMultiWord, retainWords_length]; exact hrel.mwValid
    exact dropMultiWord_retainMultiWord _ mw hmwV
  exact ⟨{
    bidLt := by simp
    boxAt := by rw [List.getElem?_set_ne hbidNe, List.getElem?_set_self (by simp)]
    othersDead := fun j hj => by
      by_cases hjb : j = bid
      · subst hjb; rw [List.getElem?_set_self (by simp; exact Nat.lt_succ_of_lt hrel.bidLt)]; rfl
      · rw [List.getElem?_set_ne (Ne.symm hjb), List.getElem?_set_ne (Ne.symm hj)]
        by_cases hjlt : j < stB.boxes.length
        · rw [List.getElem?_append_left hjlt]; exact hrel.othersDead j hjb
        · rw [List.getElem?_eq_none (by simp; exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hjlt) (Ne.symm hj)))]; rfl
    rcEq := by rw [hrel.rcEq], rcExact := hrcStep, traceEq := by rw [hrel.traceEq]
    zeroAllocs := hrel.zeroAllocs, zeroIncs := hrel.zeroIncs, zeroDecs := hrel.zeroDecs
    childIncEq := by simp [hrel.childIncEq], childDecEq := by simp [hrel.childDecEq, newE]
    mwValid := refsValid_set _ _ _ _ hcalValid hwf.updValid }, trivial⟩
theorem runLoop_bisim (p : StructLoopProg) (h0 : RcHeap) (hwf : ProgWellFormed p h0) :
    ∀ (n : Nat) (stB : BoxedState) (bid : BoxId) (stU : UnboxedState) (mw : MultiWord),
      StateRel stB bid stU mw h0 →
      let rB := runLoopBoxed p n bid stB
      let rU := runLoopUnboxed p n mw stU
      StateRel rB.2 rB.1 rU.2 rU.1 h0 ∧ rB.2.stats.wrapperAllocs = stB.stats.wrapperAllocs + n := by
  intro n; induction n with
  | zero => intro _ _ _ _ hrel; exact ⟨hrel, by simp [runLoopBoxed]⟩
  | succ k ih =>
    intro stB bid stU mw hrel; dsimp only [runLoopBoxed, runLoopUnboxed]
    have hstep := loopStep_bisim p h0 hwf stB bid stU mw hrel
    have hrest := ih (loopStepBoxed p bid stB).2 (loopStepBoxed p bid stB).1
      (loopStepUnboxed p mw stU).2 (loopStepUnboxed p mw stU).1 hstep.1
    exact ⟨hrest.1, by rw [hrest.2, hstep.2]; omega⟩
/-! ## Section 5: Master End-to-End Soundness Theorems -/

/-- Master Theorem: Unboxing eligible 2-4 field structs across function returns and
    arbitrary n-iteration loop-carried state preserves exact observable traces and
    Perceus child RC heaps, eliminates all wrapper allocations and wrapper RC traffic,
    and guarantees zero Perceus RC leaks (`childRc = h0`, `liveBoxes = 0`). -/
theorem optSroa_multiWord_structReturn_unbox_sound (p : StructLoopProg) (h0 : RcHeap)
    (_helig : sroaEligible p.abi = true) (hwf : ProgWellFormed p h0) :
    let resB := execProgramBoxed p h0
    let resU := execProgramUnboxed p h0
    resU.trace = resB.trace ∧ resU.childRc = resB.childRc ∧ resU.childRc = h0 ∧
    resU.stats.wrapperAllocs = 0 ∧ resU.stats.wrapperRcIncs = 0 ∧ resU.stats.wrapperRcDecs = 0 ∧
    resU.stats.childRcIncs = resB.stats.childRcIncs ∧ resU.stats.childRcDecs = resB.stats.childRcDecs ∧
    resB.stats.wrapperAllocs = p.iters + 1 ∧ liveBoxes resB.boxes = 0 := by
  dsimp only [execProgramBoxed, execProgramUnboxed]
  have hinit := init_bisim p h0 hwf
  have hloop := runLoop_bisim p h0 hwf p.iters _ _ _ _ hinit.1
  have hrel := hloop.1
  have hallocs : (runLoopBoxed p p.iters (allocBoxed ⟨[], h0, [], RcStats.empty⟩ p.initVal).1
      (allocBoxed ⟨[], h0, [], RcStats.empty⟩ p.initVal).2).2.stats.wrapperAllocs = p.iters + 1 := by
    have h2 := hloop.2; have h1 := hinit.2; omega
  dsimp only [readBoxed, readUnboxed, dropBoxed, dropUnboxed]
  simp only [hrel.boxAt, Nat.sub_self, beq_self_eq_true, ↓reduceIte]
  have hfinalRc : dropMultiWord
      (runLoopBoxed p p.iters (allocBoxed ⟨[], h0, [], RcStats.empty⟩ p.initVal).1
        (allocBoxed ⟨[], h0, [], RcStats.empty⟩ p.initVal).2).2.childRc
      (runLoopUnboxed p p.iters (returnUnboxed ⟨h0, [], RcStats.empty⟩ p.initVal).1
        (returnUnboxed ⟨h0, [], RcStats.empty⟩ p.initVal).2).1 = h0 := by
    rw [hrel.rcExact]; exact dropMultiWord_retainMultiWord h0 _ hrel.mwValid
  exact ⟨by simp [hrel.traceEq], by rw [hrel.rcEq], by rw [hrel.rcEq, hfinalRc],
         hrel.zeroAllocs, hrel.zeroIncs, hrel.zeroDecs, hrel.childIncEq,
         by simp [hrel.childDecEq], hallocs,
         liveBoxes_eq_zero_of_allDead _ (allDead_set_dead _ _ _ rfl hrel.othersDead)⟩
theorem optSroa_zero_perceus_child_rc_leaks (p : StructLoopProg) (k : Nat)
    (helig : sroaEligible p.abi = true) (hwf : ProgWellFormed p (zeroHeap k)) :
    totalRc (execProgramUnboxed p (zeroHeap k)).childRc = 0 := by
  rw [(optSroa_multiWord_structReturn_unbox_sound p (zeroHeap k) helig hwf).2.2.1]; exact totalRc_zeroHeap k
/-! ## Section 6: Positive Witnesses (2-, 3-, 4-Field) & Fail-Closed Negative Controls -/
def prog2Field : StructLoopProg :=
  ⟨⟨2, false, false⟩, .w2 (.imm 10) (.ref 0), fun | .w2 (.imm a) r => .w2 (.imm (a + 5)) r | mw => mw, 0, 1, .ref 1, 4⟩
theorem positive_witness_2field :
    sroaEligible prog2Field.abi = true ∧ (execProgramUnboxed prog2Field (zeroHeap 2)).trace = [10, 15, 20, 25, 30] ∧
    (execProgramUnboxed prog2Field (zeroHeap 2)).trace = (execProgramBoxed prog2Field (zeroHeap 2)).trace ∧
    totalRc (execProgramUnboxed prog2Field (zeroHeap 2)).childRc = 0 ∧
    (execProgramUnboxed prog2Field (zeroHeap 2)).stats.wrapperAllocs = 0 ∧
    (execProgramBoxed prog2Field (zeroHeap 2)).stats.wrapperAllocs = 5 := by decide
def prog3FieldAliased : StructLoopProg :=
  ⟨⟨3, false, false⟩, .w3 (.imm 1) (.ref 0) (.ref 0), fun | .w3 (.imm a) r1 r2 => .w3 (.imm (a * 2)) r2 r1 | mw => mw, 0, 2, .ref 1, 3⟩
theorem positive_witness_3field_aliased :
    sroaEligible prog3FieldAliased.abi = true ∧ (execProgramUnboxed prog3FieldAliased (zeroHeap 2)).trace = [1, 2, 4, 8] ∧
    (execProgramUnboxed prog3FieldAliased (zeroHeap 2)).childRc = [0, 0] ∧
    (execProgramUnboxed prog3FieldAliased (zeroHeap 2)).stats.wrapperAllocs = 0 ∧
    liveBoxes (execProgramBoxed prog3FieldAliased (zeroHeap 2)).boxes = 0 := by decide
def prog4Field : StructLoopProg :=
  ⟨⟨4, false, false⟩, .w4 (.imm 3) (.ref 0) (.imm 7) (.ref 2),
   fun | .w4 (.imm a) r1 (.imm c) r2 => .w4 (.imm (a + c)) r2 (.imm (c + 1)) r1 | mw => mw, 0, 1, .ref 1, 3⟩
theorem positive_witness_4field :
    sroaEligible prog4Field.abi = true ∧ (execProgramUnboxed prog4Field (zeroHeap 3)).trace = [3, 10, 18, 27] ∧
    totalRc (execProgramUnboxed prog4Field (zeroHeap 3)).childRc = 0 ∧
    (execProgramUnboxed prog4Field (zeroHeap 3)).stats.wrapperAllocs = 0 ∧
    (execProgramBoxed prog4Field (zeroHeap 3)).stats.wrapperAllocs = 4 := by decide
theorem negControl1_five_field_rejected : sroaEligible ⟨5, false, false⟩ = false := by decide
theorem negControl2_escaping_struct_rejected : sroaEligible ⟨3, true, false⟩ = false := by decide
def execLeakyUnboxed (p : StructLoopProg) (h0 : RcHeap) : UnboxedState :=
  let (mw0, st0) := returnUnboxed ⟨h0, [], RcStats.empty⟩ p.initVal
  let (nextMw, st2) := returnUnboxed (readUnboxed st0 mw0 p.observeIdx) (p.callee mw0)
  (updateUnboxedField st2 nextMw p.updateIdx p.updateVal).2
theorem negControl3_naive_unbox_leaks_perceus_rc :
    totalRc (execLeakyUnboxed prog2Field (zeroHeap 2)).childRc > 0 ∧
    totalRc (execProgramUnboxed prog2Field (zeroHeap 2)).childRc = 0 := by decide
/-! ## Section 7: Zero-Trust Kernel Axiom Audit (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.OptSroaMultiWordStructReturnUnboxSound.sroaEligible_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms sroaEligible_iff
/-- info: 'ZedVerify.OptSroaMultiWordStructReturnUnboxSound.dropMultiWord_retainMultiWord' depends on axioms: [propext] -/
#guard_msgs in #print axioms dropMultiWord_retainMultiWord
/-- info: 'ZedVerify.OptSroaMultiWordStructReturnUnboxSound.updateWord_retainMultiWord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms updateWord_retainMultiWord
/-- info: 'ZedVerify.OptSroaMultiWordStructReturnUnboxSound.runLoop_bisim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms runLoop_bisim
/-- info: 'ZedVerify.OptSroaMultiWordStructReturnUnboxSound.optSroa_multiWord_structReturn_unbox_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms optSroa_multiWord_structReturn_unbox_sound
/-- info: 'ZedVerify.OptSroaMultiWordStructReturnUnboxSound.optSroa_zero_perceus_child_rc_leaks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms optSroa_zero_perceus_child_rc_leaks

end ZedVerify.OptSroaMultiWordStructReturnUnboxSound
