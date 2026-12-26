/-
  Wave 68 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/BeyondPerceusDominatedZeroCopySliceSound.lean

  Beyond-Perceus Dominated-Lifetime Zero-Copy Slice Soundness:
  Proves soundness of zero-copy borrowed slices (`BorrowedSlice { ptr, len }`)
  whose every use is dominated by the root parent buffer's last use (`dropParent`):
    1. Zero slice heap allocations (`sliceHeapAllocs = 0`)
    2. Zero slice RC traffic (`sliceRcIncs = 0` and `sliceRcDecs = 0`)
    3. Compositional bounds safety across arbitrary nested `subSlice` chains
    4. Liveness safety: zero use-after-free (`err .useAfterFree` unreachable)
    5. Exact semantic equivalence (outcome + read trace) with an owned-copy baseline
    6. Positive witness + 3 fail-closed negative controls (escaping UAF, OOB root
       slice, and sub-slice overrun beyond immediate slice bounds)

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/BeyondPerceusDominatedZeroCopySliceSound.lean
-/

namespace ZedVerify.BeyondPerceusDominatedZeroCopySliceSound

/-! ## Section 1: Core Data Model, Slices, Stats, and IR Instructions -/

abbrev BufId := Nat
abbrev SliceId := Nat
abbrev Val := Nat

/-- Runtime zero-copy slice representation: raw pointer + length (no RC header). -/
structure BorrowedSlice where
  ptr : Nat
  len : Nat
  deriving DecidableEq, Repr
/-- Heap-allocated parent buffer with base address, payload, RC, and liveness. -/
structure ParentBuf where
  baseAddr : Nat
  payload  : List Val
  rc       : Nat
  alive    : Bool
  deriving DecidableEq, Repr
inductive ErrCode where
  | dupParent | unknownParent | deadParent | invalidSlice | oobSlice | oobRead | useAfterFree
  deriving DecidableEq, Repr
inductive Outcome where | ok | err (e : ErrCode) deriving DecidableEq, Repr
structure SliceStats where
  sliceHeapAllocs : Nat
  sliceRcIncs     : Nat
  sliceRcDecs     : Nat
  deriving DecidableEq, Repr
structure ExecResult where
  outcome : Outcome
  trace   : List Val
  stats   : SliceStats
  deriving DecidableEq, Repr
inductive Instr where
  | allocParent (bid : BufId) (data : List Val)
  | mkSlice     (sid : SliceId) (parent : BufId) (off len : Nat)
  | subSlice    (sid : SliceId) (src : SliceId) (off len : Nat)
  | readSlice   (sid : SliceId) (idx : Nat)
  | dropParent  (bid : BufId)
  | dropSlice   (sid : SliceId)
  deriving DecidableEq, Repr
def fnUpdate {α : Type} (m : Nat → α) (k : Nat) (v : α) : Nat → α := fun x => if x = k then v else m x

/-! ## Section 2: Compositional List-Slice Algebra (Zero Imports) -/

theorem length_take_drop (xs : List Val) (off len : Nat) (h : off + len ≤ xs.length) :
    ((xs.drop off).take len).length = len := by rw [List.length_take, List.length_drop]; omega

theorem getElem?_take_drop (xs : List Val) (off len idx : Nat) (hidx : idx < len) :
    ((xs.drop off).take len)[idx]? = xs[off + idx]? := by rw [List.getElem?_take_of_lt hidx, List.getElem?_drop]

theorem drop_take_drop_take (xs : List Val) (off1 len1 off2 len2 : Nat) (h : off2 + len2 ≤ len1) :
    (((xs.drop off1).take len1).drop off2).take len2 = (xs.drop (off1 + off2)).take len2 := by
  apply List.ext_getElem?; intro i
  by_cases hi : i < len2
  · have h1 : off2 + i < len1 := by omega
    rw [List.getElem?_take_of_lt hi, List.getElem?_drop, List.getElem?_take_of_lt h1,
        List.getElem?_drop, List.getElem?_take_of_lt hi, List.getElem?_drop, Nat.add_assoc]
  · have hge1 : ((((xs.drop off1).take len1).drop off2).take len2).length ≤ i := by rw [List.length_take]; omega
    have hge2 : ((xs.drop (off1 + off2)).take len2).length ≤ i := by rw [List.length_take]; omega
    rw [List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]

/-! ## Section 3: Owned-Copy Baseline & Zero-Copy Borrowed-Slice Semantics -/

structure ExecState (σSlice : Type) where
  parents  : BufId → Option ParentBuf
  slices   : SliceId → Option σSlice
  nextAddr : Nat
  revTrace : List Val
  stats    : SliceStats
def ExecState.init {σSlice : Type} : ExecState σSlice :=
  { parents := fun _ => none, slices := fun _ => none, nextAddr := 1024
    revTrace := [], stats := { sliceHeapAllocs := 0, sliceRcIncs := 0, sliceRcDecs := 0 } }
inductive StepRes (σ : Type) where | cont (st : σ) | fail (e : ErrCode) (st : σ)
abbrev OwnedState := ExecState (List Val)
/-- Runtime entry pairing `BorrowedSlice { ptr, len }` with ghost provenance `(parent, off)`. -/
structure BorrowedEntry where
  slice  : BorrowedSlice
  parent : BufId
  off    : Nat
  deriving DecidableEq, Repr
abbrev ZeroCopyState := ExecState BorrowedEntry
def stepAllocParent {σ : Type} (st : ExecState σ) (bid : BufId) (data : List Val) : StepRes (ExecState σ) :=
  match st.parents bid with
  | some _ => .fail .dupParent st
  | none => .cont { st with
      parents := fnUpdate st.parents bid (some { baseAddr := st.nextAddr, payload := data, rc := 1, alive := true })
      nextAddr := st.nextAddr + data.length }
def stepDropParent {σ : Type} (st : ExecState σ) (bid : BufId) : StepRes (ExecState σ) :=
  match st.parents bid with
  | none => .fail .unknownParent st
  | some pbuf => if !pbuf.alive then .fail .deadParent st
    else .cont { st with parents := fnUpdate st.parents bid (some { pbuf with rc := 0, alive := false }) }
def stepOwned (st : OwnedState) : Instr → StepRes OwnedState
  | .allocParent bid data => stepAllocParent st bid data
  | .dropParent bid       => stepDropParent st bid
  | .mkSlice sid bid off len => match st.parents bid with
    | none => .fail .unknownParent st
    | some pbuf => if !pbuf.alive then .fail .deadParent st
      else if off + len ≤ pbuf.payload.length then .cont { st with
        slices := fnUpdate st.slices sid (some ((pbuf.payload.drop off).take len))
        stats := { st.stats with sliceHeapAllocs := st.stats.sliceHeapAllocs + 1, sliceRcIncs := st.stats.sliceRcIncs + 1 } }
      else .fail .oobSlice st
  | .subSlice sid src off len => match st.slices src with
    | none => .fail .invalidSlice st
    | some sdata => if off + len ≤ sdata.length then .cont { st with
        slices := fnUpdate st.slices sid (some ((sdata.drop off).take len))
        stats := { st.stats with sliceHeapAllocs := st.stats.sliceHeapAllocs + 1, sliceRcIncs := st.stats.sliceRcIncs + 1 } }
      else .fail .oobSlice st
  | .readSlice sid idx => match st.slices sid with
    | none => .fail .invalidSlice st
    | some sdata => match sdata[idx]? with
      | none => .fail .oobRead st | some v => .cont { st with revTrace := v :: st.revTrace }
  | .dropSlice sid => match st.slices sid with
    | none => .fail .invalidSlice st
    | some _ => .cont { st with slices := fnUpdate st.slices sid none, stats := { st.stats with sliceRcDecs := st.stats.sliceRcDecs + 1 } }

def stepZeroCopy (st : ZeroCopyState) : Instr → StepRes ZeroCopyState
  | .allocParent bid data => stepAllocParent st bid data
  | .dropParent bid       => stepDropParent st bid
  | .mkSlice sid bid off len => match st.parents bid with
    | none => .fail .unknownParent st
    | some pbuf => if !pbuf.alive then .fail .deadParent st
      else if off + len ≤ pbuf.payload.length then
        .cont { st with slices := fnUpdate st.slices sid (some { slice := { ptr := pbuf.baseAddr + off, len := len }, parent := bid, off := off }) }
      else .fail .oobSlice st
  | .subSlice sid src off len => match st.slices src with
    | none => .fail .invalidSlice st
    | some srcEntry => match st.parents srcEntry.parent with
      | none => .fail .useAfterFree st
      | some pbuf => if !pbuf.alive then .fail .useAfterFree st
        else if off + len ≤ srcEntry.slice.len then
          .cont { st with slices := fnUpdate st.slices sid (some { slice := { ptr := srcEntry.slice.ptr + off, len := len }, parent := srcEntry.parent, off := srcEntry.off + off }) }
        else .fail .oobSlice st
  | .readSlice sid idx => match st.slices sid with
    | none => .fail .invalidSlice st
    | some entry => match st.parents entry.parent with
      | none => .fail .useAfterFree st
      | some pbuf => if !pbuf.alive then .fail .useAfterFree st
        else if idx < entry.slice.len then match pbuf.payload[(entry.slice.ptr - pbuf.baseAddr) + idx]? with
          | none => .fail .oobRead st | some v => .cont { st with revTrace := v :: st.revTrace }
        else .fail .oobRead st
  | .dropSlice sid => match st.slices sid with
    | none => .fail .invalidSlice st
    | some _ => .cont { st with slices := fnUpdate st.slices sid none }

def runExec {σ : Type} (step : ExecState σ → Instr → StepRes (ExecState σ)) (st : ExecState σ) : List Instr → ExecResult
  | [] => { outcome := .ok, trace := st.revTrace.reverse, stats := st.stats }
  | ins :: rest => match step st ins with
    | .cont st'   => runExec step st' rest
    | .fail e st' => { outcome := .err e, trace := st'.revTrace.reverse, stats := st'.stats }

def execOwned (prog : List Instr) : ExecResult := runExec stepOwned ExecState.init prog
def execZeroCopy (prog : List Instr) : ExecResult := runExec stepZeroCopy ExecState.init prog

/-! ## Section 4: Executable Dominated-Lifetime Static Verifier -/

inductive ParentLifecycle where | unalloc | live | dropped deriving DecidableEq, Repr
structure DomEnv where
  parentState : BufId → ParentLifecycle
  sliceRoot   : SliceId → Option BufId
def DomEnv.init : DomEnv := { parentState := fun _ => .unalloc, sliceRoot := fun _ => none }
def checkInstrDom (env : DomEnv) : Instr → Option DomEnv
  | .allocParent bid _ => match env.parentState bid with
    | .unalloc => some { env with parentState := fnUpdate env.parentState bid .live } | _ => none
  | .mkSlice sid bid _ _ => match env.parentState bid with
    | .live => some { env with sliceRoot := fnUpdate env.sliceRoot sid (some bid) } | _ => none
  | .subSlice sid src _ _ => match env.sliceRoot src with
    | some rootBid => match env.parentState rootBid with
      | .live => some { env with sliceRoot := fnUpdate env.sliceRoot sid (some rootBid) } | _ => none
    | none => none
  | .readSlice sid _ => match env.sliceRoot sid with
    | some rootBid => match env.parentState rootBid with | .live => some env | _ => none
    | none => none
  | .dropParent bid => match env.parentState bid with
    | .live => some { env with parentState := fnUpdate env.parentState bid .dropped } | _ => none
  | .dropSlice sid => match env.sliceRoot sid with
    | some _ => some { env with sliceRoot := fnUpdate env.sliceRoot sid none } | none => none
def checkDominatedFrom (env : DomEnv) : List Instr → Bool
  | [] => true
  | ins :: rest => match checkInstrDom env ins with | none => false | some env' => checkDominatedFrom env' rest
def checkDominated (prog : List Instr) : Bool := checkDominatedFrom DomEnv.init prog

/-! ## Section 5: Zero Heap Allocation & Zero RC Traffic Theorems -/

def stepStats {σ : Type} : StepRes (ExecState σ) → SliceStats
  | .cont st' => st'.stats | .fail _ st' => st'.stats
theorem stepZeroCopy_preserves_stats (st : ZeroCopyState) (ins : Instr) :
    stepStats (stepZeroCopy st ins) = st.stats := by
  cases ins <;> simp only [stepZeroCopy, stepAllocParent, stepDropParent]
  all_goals repeat (first | rfl | split | simp only [stepStats])

theorem runZeroCopy_preserves_stats (prog : List Instr) (st : ZeroCopyState) :
    (runExec stepZeroCopy st prog).stats = st.stats := by
  induction prog generalizing st with
  | nil => rfl
  | cons ins rest ih =>
      simp only [runExec]; have h := stepZeroCopy_preserves_stats st ins
      cases hstep : stepZeroCopy st ins with
      | cont st' => rw [hstep] at h; rw [ih st']; exact h
      | fail e st' => rw [hstep] at h; exact h
/-- Theorem 1: Zero-copy execution performs 0 slice heap allocations on every program. -/
theorem zeroCopy_zero_slice_allocs (prog : List Instr) : (execZeroCopy prog).stats.sliceHeapAllocs = 0 := by
  unfold execZeroCopy; rw [runZeroCopy_preserves_stats]; rfl
/-- Theorem 2: Zero-copy execution performs 0 slice RC increments and 0 RC decrements. -/
theorem zeroCopy_zero_rc_traffic (prog : List Instr) :
    (execZeroCopy prog).stats.sliceRcIncs = 0 ∧ (execZeroCopy prog).stats.sliceRcDecs = 0 := by
  unfold execZeroCopy; rw [runZeroCopy_preserves_stats]; exact ⟨rfl, rfl⟩
/-! ## Section 6: Bounds Safety, Liveness Safety & Full Semantic Equivalence -/

def EntryBoundsValid (parents : BufId → Option ParentBuf) (e : BorrowedEntry) : Prop :=
  ∃ pbuf, parents e.parent = some pbuf ∧ e.slice.ptr = pbuf.baseAddr + e.off ∧ e.off + e.slice.len ≤ pbuf.payload.length

/-- Theorem 3: Any bounds-valid `BorrowedSlice` guarantees in-range physical addresses and indexing. -/
theorem borrowedSlice_bounds_safe {parents : BufId → Option ParentBuf} {e : BorrowedEntry}
    (hv : EntryBoundsValid parents e) {idx : Nat} (hidx : idx < e.slice.len) :
    ∃ pbuf, parents e.parent = some pbuf ∧ pbuf.baseAddr ≤ e.slice.ptr + idx ∧
      e.slice.ptr + idx < pbuf.baseAddr + pbuf.payload.length ∧
      (e.slice.ptr - pbuf.baseAddr) + idx = e.off + idx ∧ e.off + idx < pbuf.payload.length := by
  rcases hv with ⟨pbuf, hp, hptr, hlen⟩; refine ⟨pbuf, hp, ?_, ?_, ?_, ?_⟩ <;> omega

structure StateRel (env : DomEnv) (stO : OwnedState) (stZ : ZeroCopyState) : Prop where
  parentsEq  : stZ.parents = stO.parents
  nextAddrEq : stZ.nextAddr = stO.nextAddr
  traceEq    : stZ.revTrace = stO.revTrace
  parentSync : ∀ bid, match env.parentState bid with
    | .unalloc => stZ.parents bid = none
    | .live    => ∃ pbuf, stZ.parents bid = some pbuf ∧ pbuf.alive = true ∧ pbuf.rc = 1
    | .dropped => ∃ pbuf, stZ.parents bid = some pbuf ∧ pbuf.alive = false ∧ pbuf.rc = 0
  sliceSync  : ∀ sid, match env.sliceRoot sid with
    | none => stO.slices sid = none ∧ stZ.slices sid = none
    | some rootBid => ∃ data entry pbuf,
        stO.slices sid = some data ∧ stZ.slices sid = some entry ∧ entry.parent = rootBid ∧
        stZ.parents rootBid = some pbuf ∧ entry.slice.ptr = pbuf.baseAddr + entry.off ∧
        entry.off + entry.slice.len ≤ pbuf.payload.length ∧ data = (pbuf.payload.drop entry.off).take entry.slice.len

theorem stateRel_init : StateRel DomEnv.init ExecState.init ExecState.init where
  parentsEq := rfl; nextAddrEq := rfl; traceEq := rfl; parentSync := fun _ => rfl; sliceSync := fun _ => ⟨rfl, rfl⟩
private theorem sim_cont {env' : DomEnv} {stO' : OwnedState} {stZ' : ZeroCopyState} (h : StateRel env' stO' stZ') :
    (∀ e s, StepRes.cont stZ' = .fail e s →
      e ≠ .useAfterFree ∧ ∃ sO, StepRes.cont stO' = .fail e sO ∧ s.revTrace = sO.revTrace) ∧
    (∀ s, StepRes.cont stZ' = .cont s → ∃ sO, StepRes.cont stO' = .cont sO ∧ StateRel env' sO s) :=
  ⟨(fun _ _ hc => by cases hc), (fun _ hc => by injection hc with hs; subst hs; exact ⟨stO', rfl, h⟩)⟩
private theorem sim_fail {e : ErrCode} {env' : DomEnv} {stO : OwnedState} {stZ : ZeroCopyState}
    (hne : e ≠ .useAfterFree) (htr : stZ.revTrace = stO.revTrace) :
    (∀ e' s, StepRes.fail e stZ = .fail e' s →
      e' ≠ .useAfterFree ∧ ∃ sO, StepRes.fail e stO = .fail e' sO ∧ s.revTrace = sO.revTrace) ∧
    (∀ s, StepRes.fail e stZ = .cont s → ∃ sO, StepRes.fail e stO = .cont sO ∧ StateRel env' sO s) :=
  ⟨(fun _ _ hf => by injection hf with he hs; subst he hs; exact ⟨hne, stO, rfl, htr⟩), (fun _ hf => by cases hf)⟩
theorem step_sim {env env' : DomEnv} {stO : OwnedState} {stZ : ZeroCopyState} {ins : Instr}
    (hrel : StateRel env stO stZ) (hdom : checkInstrDom env ins = some env') :
    (∀ e stZ', stepZeroCopy stZ ins = .fail e stZ' →
        e ≠ .useAfterFree ∧ ∃ stO', stepOwned stO ins = .fail e stO' ∧ stZ'.revTrace = stO'.revTrace) ∧
    (∀ stZ', stepZeroCopy stZ ins = .cont stZ' →
        ∃ stO', stepOwned stO ins = .cont stO' ∧ StateRel env' stO' stZ') := by
  cases ins with
  | allocParent bid data =>
      simp only [checkInstrDom] at hdom; have hps := hrel.parentSync bid
      cases hlife : env.parentState bid <;> rw [hlife] at hdom hps <;> cases hdom
      have hpo : stO.parents bid = none := by rw [← hrel.parentsEq]; exact hps
      simp only [stepZeroCopy, stepOwned, stepAllocParent, hps, hpo]
      refine sim_cont ⟨by rw [hrel.parentsEq, hrel.nextAddrEq], by simp [hrel.nextAddrEq], hrel.traceEq, ?_, ?_⟩
      · intro b; by_cases hb : b = bid
        · subst hb; simp only [fnUpdate, ↓reduceIte]; exact ⟨_, rfl, rfl, rfl⟩
        · simp only [fnUpdate, hb, ↓reduceIte]; exact hrel.parentSync b
      · intro sid; have hs := hrel.sliceSync sid; cases hsr : env.sliceRoot sid <;> rw [hsr] at hs
        · exact hs
        · rename_i rootBid; rcases hs with ⟨d, e, p, ho, hz, hpar, hp, hptr, hlen, hdata⟩
          have hne : rootBid ≠ bid := fun heq => by rw [heq, hps] at hp; cases hp
          exact ⟨d, e, p, ho, hz, hpar, by simp [fnUpdate, hne, hp], hptr, hlen, hdata⟩
  | mkSlice sid bid off len =>
      simp only [checkInstrDom] at hdom; have hps := hrel.parentSync bid
      cases hlife : env.parentState bid <;> rw [hlife] at hdom hps <;> cases hdom
      rcases hps with ⟨pbuf, hpz, halive, _⟩; have hpo : stO.parents bid = some pbuf := by rw [← hrel.parentsEq]; exact hpz
      simp only [stepZeroCopy, stepOwned, hpz, hpo, halive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hbound : off + len ≤ pbuf.payload.length
      · simp only [hbound, ↓reduceIte]
        refine sim_cont ⟨hrel.parentsEq, hrel.nextAddrEq, hrel.traceEq, hrel.parentSync, fun s => ?_⟩
        by_cases hs : s = sid
        · subst hs; simp only [fnUpdate, ↓reduceIte]; exact ⟨_, _, pbuf, rfl, rfl, rfl, hpz, rfl, hbound, rfl⟩
        · simp only [fnUpdate, hs, ↓reduceIte]; exact hrel.sliceSync s
      · simp only [hbound, ↓reduceIte]; exact sim_fail (by decide) hrel.traceEq
  | subSlice sid src off len =>
      simp only [checkInstrDom] at hdom; have hss := hrel.sliceSync src
      cases hsr : env.sliceRoot src <;> rw [hsr] at hdom hss <;> try cases hdom
      rename_i rootBid; simp only [] at hdom hss; have hps := hrel.parentSync rootBid
      cases hlife : env.parentState rootBid <;> rw [hlife] at hdom hps <;> cases hdom
      rcases hss with ⟨sdata, srcEntry, pbuf, ho, hz, hpar, hpz, hptr, hlen, hdata⟩
      rcases hps with ⟨pbuf', hpz', halive', _⟩; have hpEq : pbuf = pbuf' := by rw [hpz] at hpz'; injection hpz'
      subst hpEq
      have hsdataLen : sdata.length = srcEntry.slice.len := by rw [hdata]; exact length_take_drop pbuf.payload srcEntry.off srcEntry.slice.len hlen
      have hpzPar : stZ.parents srcEntry.parent = some pbuf := by rw [hpar]; exact hpz
      simp only [stepZeroCopy, stepOwned, hz, ho, hpzPar, halive', hsdataLen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hbound : off + len ≤ srcEntry.slice.len
      · simp only [hbound, ↓reduceIte]
        refine sim_cont ⟨hrel.parentsEq, hrel.nextAddrEq, hrel.traceEq, hrel.parentSync, fun s => ?_⟩
        by_cases hs : s = sid
        · subst hs; simp only [fnUpdate, ↓reduceIte]
          refine ⟨_, _, pbuf, rfl, rfl, hpar, hpz, by simp [hptr, Nat.add_assoc], by dsimp only; omega, ?_⟩
          rw [hdata]; exact drop_take_drop_take pbuf.payload srcEntry.off srcEntry.slice.len off len hbound
        · simp only [fnUpdate, hs, ↓reduceIte]; exact hrel.sliceSync s
      · simp only [hbound, ↓reduceIte]; exact sim_fail (by decide) hrel.traceEq
  | readSlice sid idx =>
      simp only [checkInstrDom] at hdom; have hss := hrel.sliceSync sid
      cases hsr : env.sliceRoot sid <;> rw [hsr] at hdom hss <;> try cases hdom
      rename_i rootBid; simp only [] at hdom hss; have hps := hrel.parentSync rootBid
      cases hlife : env.parentState rootBid <;> rw [hlife] at hdom hps <;> cases hdom
      rcases hss with ⟨sdata, entry, pbuf, ho, hz, hpar, hpz, hptr, hlen, hdata⟩
      rcases hps with ⟨pbuf', hpz', halive', _⟩; have hpEq : pbuf = pbuf' := by rw [hpz] at hpz'; injection hpz'
      subst hpEq; have hpzPar : stZ.parents entry.parent = some pbuf := by rw [hpar]; exact hpz
      simp only [stepZeroCopy, stepOwned, hz, ho, hpzPar, halive', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hidx : idx < entry.slice.len
      · have hphys : entry.slice.ptr - pbuf.baseAddr + idx = entry.off + idx := by omega
        have hget : sdata[idx]? = pbuf.payload[entry.off + idx]? := by rw [hdata]; exact getElem?_take_drop pbuf.payload entry.off entry.slice.len idx hidx
        simp only [hidx, ↓reduceIte, hphys, hget]
        cases pbuf.payload[entry.off + idx]? with
        | none   => exact sim_fail (by decide) hrel.traceEq
        | some v => exact sim_cont ⟨hrel.parentsEq, hrel.nextAddrEq, by simp [hrel.traceEq], hrel.parentSync, hrel.sliceSync⟩
      · have hnone : sdata[idx]? = none := List.getElem?_eq_none (by rw [hdata, length_take_drop pbuf.payload entry.off entry.slice.len hlen]; omega)
        simp only [hidx, ↓reduceIte, hnone]; exact sim_fail (by decide) hrel.traceEq
  | dropParent bid =>
      simp only [checkInstrDom] at hdom; have hps := hrel.parentSync bid
      cases hlife : env.parentState bid <;> rw [hlife] at hdom hps <;> cases hdom
      rcases hps with ⟨pbuf, hpz, halive, _⟩; have hpo : stO.parents bid = some pbuf := by rw [← hrel.parentsEq]; exact hpz
      simp only [stepZeroCopy, stepOwned, stepDropParent, hpz, hpo, halive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine sim_cont ⟨by rw [hrel.parentsEq], hrel.nextAddrEq, hrel.traceEq, ?_, ?_⟩
      · intro b; by_cases hb : b = bid
        · subst hb; simp only [fnUpdate, ↓reduceIte]; exact ⟨_, rfl, rfl, rfl⟩
        · simp only [fnUpdate, hb, ↓reduceIte]; exact hrel.parentSync b
      · intro sid; have hs := hrel.sliceSync sid; cases hsr : env.sliceRoot sid <;> rw [hsr] at hs
        · exact hs
        · rename_i rootBid; rcases hs with ⟨d, e, p, ho, hz, hpar, hp, hptr, hlen, hdata⟩
          by_cases hb : rootBid = bid
          · subst hb; have hpEq : pbuf = p := by rw [hpz] at hp; injection hp
            subst hpEq; exact ⟨d, e, { pbuf with rc := 0, alive := false }, ho, hz, hpar, by simp [fnUpdate], hptr, hlen, hdata⟩
          · exact ⟨d, e, p, ho, hz, hpar, by simp [fnUpdate, hb, hp], hptr, hlen, hdata⟩
  | dropSlice sid =>
      simp only [checkInstrDom] at hdom; have hss := hrel.sliceSync sid
      cases hsr : env.sliceRoot sid <;> rw [hsr] at hdom hss <;> cases hdom
      rcases hss with ⟨_, _, _, ho, hz, _, _, _, _, _⟩; simp only [stepZeroCopy, stepOwned, hz, ho]
      refine sim_cont ⟨hrel.parentsEq, hrel.nextAddrEq, hrel.traceEq, hrel.parentSync, fun s => ?_⟩
      by_cases hs : s = sid
      · subst hs; simp [fnUpdate]
      · simp only [fnUpdate, hs, ↓reduceIte]; exact hrel.sliceSync s

theorem run_sim (prog : List Instr) {env : DomEnv} {stO : OwnedState} {stZ : ZeroCopyState}
    (hrel : StateRel env stO stZ) (hdom : checkDominatedFrom env prog = true) :
    (runExec stepZeroCopy stZ prog).outcome = (runExec stepOwned stO prog).outcome ∧
    (runExec stepZeroCopy stZ prog).trace = (runExec stepOwned stO prog).trace ∧
    (runExec stepZeroCopy stZ prog).outcome ≠ .err .useAfterFree := by
  induction prog generalizing env stO stZ with
  | nil => simp [runExec, hrel.traceEq]
  | cons ins rest ih =>
      simp only [checkDominatedFrom] at hdom
      cases hchk : checkInstrDom env ins with
      | none => rw [hchk] at hdom; cases hdom
      | some env' =>
          rw [hchk] at hdom; obtain ⟨hfail, hcont⟩ := step_sim hrel hchk; simp only [runExec]
          cases hstep : stepZeroCopy stZ ins with
          | fail e stZ' =>
              obtain ⟨hne, stO', ho, htr⟩ := hfail e stZ' hstep
              rw [ho]; exact ⟨rfl, by simp [htr], fun huaf => by injection huaf with he; exact hne he⟩
          | cont stZ' => obtain ⟨stO', ho, hrel'⟩ := hcont stZ' hstep; rw [ho]; exact ih hrel' hdom

/-- Theorem 4 (Liveness Safety): Dominated zero-copy slicing never suffers use-after-free. -/
theorem dominated_zeroCopy_no_uaf (prog : List Instr) (hdom : checkDominated prog = true) :
    (execZeroCopy prog).outcome ≠ .err .useAfterFree := (run_sim prog stateRel_init hdom).2.2

/-- Theorem 5 (Master End-to-End Soundness Theorem):
    Under `checkDominated prog = true`, zero-copy `BorrowedSlice { ptr, len }` execution
    matches the allocating/RC-managed baseline on outcome and read trace, never triggers
    use-after-free, performs 0 slice heap allocations, and emits 0 RC traffic. -/
theorem beyondPerceus_dominated_zeroCopy_slice_sound (prog : List Instr)
    (hdom : checkDominated prog = true) :
    (execZeroCopy prog).outcome = (execOwned prog).outcome ∧
    (execZeroCopy prog).trace = (execOwned prog).trace ∧
    (execZeroCopy prog).outcome ≠ .err .useAfterFree ∧
    (execZeroCopy prog).stats.sliceHeapAllocs = 0 ∧
    (execZeroCopy prog).stats.sliceRcIncs = 0 ∧
    (execZeroCopy prog).stats.sliceRcDecs = 0 := by
  obtain ⟨hout, htr, huaf⟩ := run_sim prog stateRel_init hdom
  obtain ⟨hinc, hdec⟩ := zeroCopy_zero_rc_traffic prog
  exact ⟨hout, htr, huaf, zeroCopy_zero_slice_allocs prog, hinc, hdec⟩

/-! ## Section 7: Positive Witness & Fail-Closed Negative Controls -/

def progPositiveNested : List Instr :=
  [ .allocParent 0 [10, 20, 30, 40, 50, 60], .mkSlice 1 0 1 4, .subSlice 2 1 1 2
  , .readSlice 1 0, .readSlice 2 1, .dropSlice 2, .dropSlice 1, .dropParent 0 ]

theorem positive_nested_dominated_and_zero_cost :
    checkDominated progPositiveNested = true ∧
    execZeroCopy progPositiveNested =
      { outcome := .ok, trace := [20, 40], stats := { sliceHeapAllocs := 0, sliceRcIncs := 0, sliceRcDecs := 0 } } ∧
    execOwned progPositiveNested =
      { outcome := .ok, trace := [20, 40], stats := { sliceHeapAllocs := 2, sliceRcIncs := 2, sliceRcDecs := 2 } } := by decide

/-- Negative Control 1: Escaping slice read after `dropParent` is rejected and triggers UAF. -/
def progNegEscapingUaf : List Instr :=
  [ .allocParent 0 [10, 20, 30], .mkSlice 1 0 0 2, .dropParent 0, .readSlice 1 0 ]

theorem negControl1_escaping_slice_uaf :
    checkDominated progNegEscapingUaf = false ∧ (execOwned progNegEscapingUaf).outcome = .ok ∧
    (execZeroCopy progNegEscapingUaf).outcome = .err .useAfterFree := by decide

/-- Negative Control 2: Out-of-bounds root slice (`off + len > parent.length`) fails closed. -/
def progNegOobRootSlice : List Instr := [ .allocParent 0 [10, 20, 30], .mkSlice 1 0 2 5 ]

theorem negControl2_oob_root_slice_fails_closed :
    (execZeroCopy progNegOobRootSlice).outcome = .err .oobSlice ∧
    (execOwned progNegOobRootSlice).outcome = .err .oobSlice := by decide

/-- Negative Control 3: Sub-slice overrun beyond immediate slice bounds fails closed. -/
def progNegSubSliceOverrun : List Instr :=
  [ .allocParent 0 [10, 20, 30, 40, 50, 60], .mkSlice 1 0 1 2, .subSlice 2 1 1 2 ]

theorem negControl3_subslice_overrun_fails_closed :
    checkDominated progNegSubSliceOverrun = true ∧
    (execZeroCopy progNegSubSliceOverrun).outcome = .err .oobSlice ∧
    (execOwned progNegSubSliceOverrun).outcome = .err .oobSlice := by decide

end ZedVerify.BeyondPerceusDominatedZeroCopySliceSound
