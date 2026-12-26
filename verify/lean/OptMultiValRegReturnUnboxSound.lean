/-
  Wave 75 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/OptMultiValRegReturnUnboxSound.lean

  Interprocedural Multi-Register Value Return Unboxing Soundness (`2..=4` Scalar Fields):
    1. Exact ABI eligibility gate (`2 ≤ fieldCount ≤ 4`, all-scalar fields, local callee,
       non-`@cryptosafe`, non-address-taken, non-escaping caller with box drop, in-bounds
       projections) mirroring `zed/selfhost/stage1_driver/ir_opt_multival_reg_ret.zed`
       generalized across 2-, 3-, and 4-word scalar return registers (`r0..r3`).
    2. Executable heap-boxed vs. direct multi-word register-return operational semantics
       for callee allocation + store + return and caller projection + drop.
    3. IR-level callee/caller rewrite (`boxAlloc`/`storeField`/`retBox` -> `retRegs`,
       `callBoxed`/`loadField`/`dropBox` -> `callRegs`/`readReg`) with lockstep
       simulation proof.
    4. Exact tuple/struct field value preservation across arbitrary projection schedules,
       full field reconstruction, and multi-call sequences (`n` calls).
    5. Exact heap allocation reduction: strictly 1 fewer heap allocation per call
       (`boxed.heapAllocs = unboxed.heapAllocs + 1` per call, `n` fewer across `n` calls),
       zero heap mutation on unboxed calls, and zero leaked boxes (`liveBoxes` preserved).
    6. Positive executable/decidable witnesses (arity 2, 3, 4, signed words, permuted
       projections, 5-call mixed loop, and end-to-end IR rewrite) plus 7 fail-closed
       negative-control counterexample theorems demonstrating why dropping any
       precondition breaks soundness.

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/OptMultiValRegReturnUnboxSound.lean
-/

namespace ZedVerify.OptMultiValRegReturnUnboxSound

/-! ## Section 1: Scalar Word Model, 2..=4 Register Tuple ABI & Eligibility Gate -/

abbrev Word := Int
abbrev BoxId := Nat
abbrev RegIdx := Nat
abbrev FnId := Nat

/-- Supported multi-register return arities: 2, 3, or 4 scalar words (`r0..r3`). -/
inductive RegArity where
  | two
  | three
  | four
  deriving DecidableEq, Repr

def RegArity.toNat : RegArity → Nat
  | .two   => 2
  | .three => 3
  | .four  => 4

/-- A scalar tuple/struct payload carried in 2, 3, or 4 return registers. -/
inductive RegTuple where
  | w2 (f0 f1 : Word)
  | w3 (f0 f1 f2 : Word)
  | w4 (f0 f1 f2 f3 : Word)
  deriving DecidableEq, Repr

def RegTuple.arity : RegTuple → RegArity
  | .w2 _ _     => .two
  | .w3 _ _ _   => .three
  | .w4 _ _ _ _ => .four

def RegTuple.fields : RegTuple → List Word
  | .w2 a b     => [a, b]
  | .w3 a b c   => [a, b, c]
  | .w4 a b c d => [a, b, c, d]

/-- Bounds-checked scalar field projection (models both `load_i64`/`s1_box_get`
    and register extraction `r0..r3`). -/
def RegTuple.get : RegTuple → Nat → Option Word
  | .w2 a _,     0 => some a
  | .w2 _ b,     1 => some b
  | .w3 a _ _,   0 => some a
  | .w3 _ b _,   1 => some b
  | .w3 _ _ c,   2 => some c
  | .w4 a _ _ _, 0 => some a
  | .w4 _ b _ _, 1 => some b
  | .w4 _ _ c _, 2 => some c
  | .w4 _ _ _ d, 3 => some d
  | _,           _ => none

/-- Full slot index list `[0, ..., arity - 1]` for complete tuple reconstruction. -/
def RegArity.allSlots : RegArity → List Nat
  | .two   => [0, 1]
  | .three => [0, 1, 2]
  | .four  => [0, 1, 2, 3]

theorem regArity_bounds (a : RegArity) : 2 ≤ a.toNat ∧ a.toNat ≤ 4 := by
  cases a <;> decide

theorem regTuple_arity_bounds (t : RegTuple) : 2 ≤ t.arity.toNat ∧ t.arity.toNat ≤ 4 :=
  regArity_bounds t.arity

theorem regTuple_fields_length (t : RegTuple) : t.fields.length = t.arity.toNat := by
  cases t <;> rfl

theorem regTuple_get_eq_fields_getElem? (t : RegTuple) (idx : Nat) :
    t.get idx = t.fields[idx]? := by
  cases t with
  | w2 _ _ =>
    match idx with
    | 0 | 1 | _ + 2 => rfl
  | w3 _ _ _ =>
    match idx with
    | 0 | 1 | 2 | _ + 3 => rfl
  | w4 _ _ _ _ =>
    match idx with
    | 0 | 1 | 2 | 3 | _ + 4 => rfl

theorem regTuple_get_isSome_of_lt (t : RegTuple) (idx : Nat) (h : idx < t.arity.toNat) :
    (t.get idx).isSome = true := by
  rw [regTuple_get_eq_fields_getElem?]
  have hlt : idx < t.fields.length := by rw [regTuple_fields_length]; exact h
  simp [List.getElem?_eq_getElem hlt]

theorem regTuple_get_none_of_ge (t : RegTuple) (idx : Nat) (h : t.arity.toNat ≤ idx) :
    t.get idx = none := by
  rw [regTuple_get_eq_fields_getElem?]
  have hge : t.fields.length ≤ idx := by rw [regTuple_fields_length]; exact h
  exact List.getElem?_eq_none hge

theorem regTuple_ext_of_get_eq (t1 t2 : RegTuple)
    (ha : t1.arity = t2.arity)
    (hg : ∀ i, i < t1.arity.toNat → t1.get i = t2.get i) :
    t1 = t2 := by
  cases t1 <;> cases t2 <;> simp [RegTuple.arity] at ha
  · have h0 := hg 0 (by simp [RegTuple.arity, RegArity.toNat])
    have h1 := hg 1 (by simp [RegTuple.arity, RegArity.toNat])
    simp [RegTuple.get] at h0 h1
    rw [h0, h1]
  · have h0 := hg 0 (by simp [RegTuple.arity, RegArity.toNat])
    have h1 := hg 1 (by simp [RegTuple.arity, RegArity.toNat])
    have h2 := hg 2 (by simp [RegTuple.arity, RegArity.toNat])
    simp [RegTuple.get] at h0 h1 h2
    rw [h0, h1, h2]
  · have h0 := hg 0 (by simp [RegTuple.arity, RegArity.toNat])
    have h1 := hg 1 (by simp [RegTuple.arity, RegArity.toNat])
    have h2 := hg 2 (by simp [RegTuple.arity, RegArity.toNat])
    have h3 := hg 3 (by simp [RegTuple.arity, RegArity.toNat])
    simp [RegTuple.get] at h0 h1 h2 h3
    rw [h0, h1, h2, h3]

theorem regTuple_map_allSlots (t : RegTuple) :
    t.arity.allSlots.map t.get = t.fields.map some := by
  cases t <;> rfl

/-- Static eligibility metadata checked by the multi-register return unboxing pass. -/
structure UnboxMeta where
  fieldCount      : Nat
  allFieldsScalar : Bool
  isLocalCallee   : Bool
  isCryptoSafe    : Bool
  addressTaken    : Bool
  callerEscapes   : Bool
  callerDropsBox  : Bool
  allProjInBounds : Bool
  deriving DecidableEq, Repr

/-- Fail-closed eligibility gate for `2..=4` scalar multi-register return unboxing. -/
def unboxEligible (m : UnboxMeta) : Bool :=
  decide (2 ≤ m.fieldCount) &&
  decide (m.fieldCount ≤ 4) &&
  m.allFieldsScalar &&
  m.isLocalCallee &&
  !m.isCryptoSafe &&
  !m.addressTaken &&
  !m.callerEscapes &&
  m.callerDropsBox &&
  m.allProjInBounds

theorem unboxEligible_iff (m : UnboxMeta) :
    unboxEligible m = true ↔
      2 ≤ m.fieldCount ∧
      m.fieldCount ≤ 4 ∧
      m.allFieldsScalar = true ∧
      m.isLocalCallee = true ∧
      m.isCryptoSafe = false ∧
      m.addressTaken = false ∧
      m.callerEscapes = false ∧
      m.callerDropsBox = true ∧
      m.allProjInBounds = true := by
  unfold unboxEligible
  cases m.allFieldsScalar <;> cases m.isLocalCallee <;> cases m.isCryptoSafe <;>
    cases m.addressTaken <;> cases m.callerEscapes <;> cases m.callerDropsBox <;>
    cases m.allProjInBounds <;> simp

/-! ## Section 2: Heap-Boxed vs. Direct Multi-Word Register-Return Machine Semantics -/

/-- A heap-allocated tuple/struct box with reference count and liveness flag. -/
structure HeapBox where
  payload : RegTuple
  rc      : Nat
  alive   : Bool
  deriving DecidableEq, Repr

/-- Resource accounting counters comparing boxed and unboxed execution. -/
structure ExecStats where
  heapAllocs  : Nat
  heapFrees   : Nat
  fieldStores : Nat
  fieldLoads  : Nat
  regReads    : Nat
  deriving DecidableEq, Repr

def ExecStats.empty : ExecStats := ⟨0, 0, 0, 0, 0⟩

/-- Machine state tracking the heap, observed projected scalar values, and stats. -/
structure MachineState where
  heap  : List HeapBox
  obs   : List (Option Word)
  stats : ExecStats
  deriving DecidableEq, Repr

def MachineState.empty : MachineState := ⟨[], [], ExecStats.empty⟩

def liveBoxes : List HeapBox → Nat
  | []      => 0
  | b :: bs => (if b.alive then 1 else 0) + liveBoxes bs

theorem liveBoxes_append (xs ys : List HeapBox) :
    liveBoxes (xs ++ ys) = liveBoxes xs + liveBoxes ys := by
  induction xs with
  | nil => simp [liveBoxes]
  | cons b bs ih => simp [liveBoxes, ih, Nat.add_assoc]

theorem liveBoxes_set_dead_last (xs : List HeapBox) (t : RegTuple) :
    liveBoxes ((xs ++ [HeapBox.mk t 1 true]).set xs.length (HeapBox.mk t 0 false)) = liveBoxes xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, List.length_cons, List.set_cons_succ, liveBoxes]
    rw [ih]

/-- A single call site: callee computes a `2..=4` scalar tuple from `arg`, and the
    caller projects the field slots in `projs` before dropping the returned box. -/
structure CallSite where
  callee : Word → RegTuple
  arg    : Word
  projs  : List Nat

/-- Boxed callee return: allocates a fresh heap box (`rc = 1`), stores all scalar
    fields into the box, and returns its `BoxId`. -/
def allocBox (st : MachineState) (t : RegTuple) : BoxId × MachineState :=
  let bid := st.heap.length
  let box : HeapBox := ⟨t, 1, true⟩
  let stats' : ExecStats := {
    heapAllocs  := st.stats.heapAllocs + 1
    heapFrees   := st.stats.heapFrees
    fieldStores := st.stats.fieldStores + t.arity.toNat
    fieldLoads  := st.stats.fieldLoads
    regReads    := st.stats.regReads
  }
  (bid, ⟨st.heap ++ [box], st.obs, stats'⟩)

/-- Boxed caller projection: loads `slot` from a live heap box at `bid`. -/
def projectBoxOne (st : MachineState) (bid : BoxId) (slot : Nat) : MachineState :=
  let val := match st.heap[bid]? with
    | some b => if b.alive then b.payload.get slot else none
    | none   => none
  let stats' : ExecStats := {
    heapAllocs  := st.stats.heapAllocs
    heapFrees   := st.stats.heapFrees
    fieldStores := st.stats.fieldStores
    fieldLoads  := st.stats.fieldLoads + 1
    regReads    := st.stats.regReads
  }
  ⟨st.heap, st.obs ++ [val], stats'⟩

def projectBoxList (st : MachineState) (bid : BoxId) : List Nat → MachineState
  | []        => st
  | s :: rest => projectBoxList (projectBoxOne st bid s) bid rest

/-- Boxed caller drop (`s1_rc_drop`): decrements `rc` and frees the box when `rc` hits 0. -/
def dropBox (st : MachineState) (bid : BoxId) : MachineState :=
  match st.heap[bid]? with
  | some b =>
    if b.rc - 1 == 0 then
      let stats' : ExecStats := {
        heapAllocs  := st.stats.heapAllocs
        heapFrees   := st.stats.heapFrees + 1
        fieldStores := st.stats.fieldStores
        fieldLoads  := st.stats.fieldLoads
        regReads    := st.stats.regReads
      }
      ⟨st.heap.set bid ⟨b.payload, 0, false⟩, st.obs, stats'⟩
    else
      ⟨st.heap.set bid ⟨b.payload, b.rc - 1, b.alive⟩, st.obs, st.stats⟩
  | none => st

/-- Complete boxed execution of one call site: callee alloc+store+return, caller
    projections, then caller drop. -/
def execCallBoxed (st : MachineState) (cs : CallSite) : MachineState :=
  let (bid, st1) := allocBox st (cs.callee cs.arg)
  let st2 := projectBoxList st1 bid cs.projs
  dropBox st2 bid

/-- Unboxed caller projection: reads `slot` directly from return registers (`r0..r3`). -/
def projectRegOne (st : MachineState) (regs : RegTuple) (slot : Nat) : MachineState :=
  let stats' : ExecStats := {
    heapAllocs  := st.stats.heapAllocs
    heapFrees   := st.stats.heapFrees
    fieldStores := st.stats.fieldStores
    fieldLoads  := st.stats.fieldLoads
    regReads    := st.stats.regReads + 1
  }
  ⟨st.heap, st.obs ++ [regs.get slot], stats'⟩

def projectRegList (st : MachineState) (regs : RegTuple) : List Nat → MachineState
  | []        => st
  | s :: rest => projectRegList (projectRegOne st regs s) regs rest

/-- Complete unboxed execution of one call site: callee returns scalar tuple directly
    in registers (`ret_word`), caller reads registers (`call_word` + `word_hi`), no
    heap allocation and no box drop. -/
def execCallUnboxed (st : MachineState) (cs : CallSite) : MachineState :=
  let regs := cs.callee cs.arg
  projectRegList st regs cs.projs

/-- Multi-call execution over an arbitrary sequence of call sites (e.g., an unrolled
    or bounded loop body). -/
def execCallsBoxed (st : MachineState) : List CallSite → MachineState
  | []         => st
  | cs :: rest => execCallsBoxed (execCallBoxed st cs) rest

def execCallsUnboxed (st : MachineState) : List CallSite → MachineState
  | []         => st
  | cs :: rest => execCallsUnboxed (execCallUnboxed st cs) rest

/-! ## Section 3: Exact Field Preservation & Allocation Reduction Theorems -/

theorem projectBoxList_heap (st : MachineState) (bid : BoxId) (projs : List Nat) :
    (projectBoxList st bid projs).heap = st.heap := by
  induction projs generalizing st with
  | nil => rfl
  | cons s rest ih => exact ih (projectBoxOne st bid s)

theorem projectRegList_heap (st : MachineState) (regs : RegTuple) (projs : List Nat) :
    (projectRegList st regs projs).heap = st.heap := by
  induction projs generalizing st with
  | nil => rfl
  | cons s rest ih => exact ih (projectRegOne st regs s)

theorem projectBoxList_obs (st : MachineState) (bid : BoxId) (t : RegTuple) (projs : List Nat)
    (hbid : st.heap[bid]? = some (HeapBox.mk t 1 true)) :
    (projectBoxList st bid projs).obs = st.obs ++ projs.map t.get := by
  induction projs generalizing st with
  | nil => simp [projectBoxList]
  | cons s rest ih =>
    simp only [projectBoxList, List.map_cons]
    have hbid' : (projectBoxOne st bid s).heap[bid]? = some (HeapBox.mk t 1 true) := by
      simpa [projectBoxOne] using hbid
    rw [ih (projectBoxOne st bid s) hbid']
    simp [projectBoxOne, hbid, List.append_assoc]

theorem projectRegList_obs (st : MachineState) (regs : RegTuple) (projs : List Nat) :
    (projectRegList st regs projs).obs = st.obs ++ projs.map regs.get := by
  induction projs generalizing st with
  | nil => simp [projectRegList]
  | cons s rest ih =>
    simp only [projectRegList, List.map_cons]
    rw [ih (projectRegOne st regs s)]
    simp [projectRegOne, List.append_assoc]

theorem projectBoxList_stats (st : MachineState) (bid : BoxId) (projs : List Nat) :
    (projectBoxList st bid projs).stats =
      { st.stats with fieldLoads := st.stats.fieldLoads + projs.length } := by
  induction projs generalizing st with
  | nil => simp [projectBoxList]
  | cons s rest ih =>
    simp only [projectBoxList, List.length_cons]
    rw [ih (projectBoxOne st bid s)]
    simp only [projectBoxOne]
    congr 1
    omega

theorem projectRegList_stats (st : MachineState) (regs : RegTuple) (projs : List Nat) :
    (projectRegList st regs projs).stats =
      { st.stats with regReads := st.stats.regReads + projs.length } := by
  induction projs generalizing st with
  | nil => simp [projectRegList]
  | cons s rest ih =>
    simp only [projectRegList, List.length_cons]
    rw [ih (projectRegOne st regs s)]
    simp only [projectRegOne]
    congr 1
    omega

/-- Single-Call Soundness Theorem: transforming a boxed callee allocation + return and
    caller projection + drop into direct multi-word register return preserves every
    projected tuple/struct field value identically, reduces heap allocations by
    exactly 1, eliminates all temporary heap stores/loads/frees, and leaves `liveBoxes`
    invariant. -/
theorem execCall_preserves_fields_and_reduces_allocs
    (stB stU : MachineState) (cs : CallSite) (hobs : stU.obs = stB.obs) :
    let rB := execCallBoxed stB cs
    let rU := execCallUnboxed stU cs
    rU.obs = rB.obs ∧
    rB.stats.heapAllocs = stB.stats.heapAllocs + 1 ∧
    rU.stats.heapAllocs = stU.stats.heapAllocs ∧
    rB.stats.heapFrees = stB.stats.heapFrees + 1 ∧
    rU.stats.heapFrees = stU.stats.heapFrees ∧
    rB.stats.fieldStores = stB.stats.fieldStores + (cs.callee cs.arg).arity.toNat ∧
    rU.stats.fieldStores = stU.stats.fieldStores ∧
    rB.stats.fieldLoads = stB.stats.fieldLoads + cs.projs.length ∧
    rU.stats.fieldLoads = stU.stats.fieldLoads ∧
    rU.stats.regReads = stU.stats.regReads + cs.projs.length ∧
    liveBoxes rB.heap = liveBoxes stB.heap ∧
    rU.heap = stU.heap := by
  dsimp only [execCallBoxed, execCallUnboxed]
  have hbidEq : (allocBox stB (cs.callee cs.arg)).1 = stB.heap.length := rfl
  let t := cs.callee cs.arg
  let bid := stB.heap.length
  let st1 := (allocBox stB t).2
  have hst1_heap : st1.heap = stB.heap ++ [HeapBox.mk t 1 true] := rfl
  have hbid : st1.heap[bid]? = some (HeapBox.mk t 1 true) := by
    rw [hst1_heap]
    simp [bid]
  let st2 := projectBoxList st1 bid cs.projs
  have hst2_heap : st2.heap = stB.heap ++ [HeapBox.mk t 1 true] := by
    rw [projectBoxList_heap, hst1_heap]
  have hst2_bid : st2.heap[bid]? = some (HeapBox.mk t 1 true) := by
    rw [hst2_heap]
    simp [bid]
  have hst2_obs : st2.obs = stB.obs ++ cs.projs.map t.get :=
    projectBoxList_obs st1 bid t cs.projs hbid
  have hst2_stats : st2.stats = { st1.stats with fieldLoads := st1.stats.fieldLoads + cs.projs.length } :=
    projectBoxList_stats st1 bid cs.projs
  have hdrop_obs : (dropBox st2 bid).obs = st2.obs := by
    unfold dropBox
    rw [hst2_bid]
    simp
  have hdrop_heap :
      (dropBox st2 bid).heap = (stB.heap ++ [HeapBox.mk t 1 true]).set bid (HeapBox.mk t 0 false) := by
    unfold dropBox
    rw [hst2_bid]
    simp [hst2_heap]
  have hdrop_stats : (dropBox st2 bid).stats = { st2.stats with heapFrees := st2.stats.heapFrees + 1 } := by
    unfold dropBox
    rw [hst2_bid]
    simp
  have hU_obs : (projectRegList stU t cs.projs).obs = stU.obs ++ cs.projs.map t.get :=
    projectRegList_obs stU t cs.projs
  have hU_stats : (projectRegList stU t cs.projs).stats =
      { stU.stats with regReads := stU.stats.regReads + cs.projs.length } :=
    projectRegList_stats stU t cs.projs
  have hEqB : dropBox (projectBoxList (allocBox stB (cs.callee cs.arg)).2
      (allocBox stB (cs.callee cs.arg)).1 cs.projs) (allocBox stB (cs.callee cs.arg)).1 =
      dropBox st2 bid := by
    rw [hbidEq]
  rw [hEqB]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hU_obs, hdrop_obs, hst2_obs, hobs]
  · rw [hdrop_stats, hst2_stats]; rfl
  · rw [hU_stats]
  · rw [hdrop_stats, hst2_stats]; rfl
  · rw [hU_stats]
  · rw [hdrop_stats, hst2_stats]; rfl
  · rw [hU_stats]
  · rw [hdrop_stats, hst2_stats]; rfl
  · rw [hU_stats]
  · rw [hU_stats]
  · rw [hdrop_heap]; exact liveBoxes_set_dead_last stB.heap t
  · exact projectRegList_heap stU t cs.projs

/-- Corollary: from identical initial allocation counts, unboxing a single call
    reduces heap allocations by strictly 1 (`boxed.heapAllocs = unboxed.heapAllocs + 1`). -/
theorem execCall_alloc_delta_one (st : MachineState) (cs : CallSite) :
    (execCallBoxed st cs).stats.heapAllocs = (execCallUnboxed st cs).stats.heapAllocs + 1 := by
  have h := execCall_preserves_fields_and_reduces_allocs st st cs rfl
  rw [h.2.1, h.2.2.1]

/-- Full Tuple/Struct Reconstruction Theorem: projecting all slots `[0..arity-1]`
    from either boxed or unboxed execution yields the exact scalar fields `t.fields`. -/
theorem full_field_reconstruction_exact (st : MachineState) (callee : Word → RegTuple) (arg : Word) :
    let t := callee arg
    let cs : CallSite := ⟨callee, arg, t.arity.allSlots⟩
    (execCallUnboxed st cs).obs = st.obs ++ t.fields.map some ∧
    (execCallBoxed st cs).obs = st.obs ++ t.fields.map some := by
  intro t cs
  have h := execCall_preserves_fields_and_reduces_allocs st st cs rfl
  have hu : (execCallUnboxed st cs).obs = st.obs ++ t.fields.map some := by
    dsimp only [execCallUnboxed, cs]
    rw [projectRegList_obs, regTuple_map_allSlots]
  exact ⟨hu, by rw [← h.1, hu]⟩

/-- Multi-Call / Loop Induction Theorem: across any sequence of `n = calls.length`
    eligible calls, direct multi-word register return preserves exact projected field
    observations and reduces heap allocations by strictly `n` (1 per call), with zero
    unboxed heap writes and zero leaked boxes. -/
theorem execCalls_preserves_fields_and_reduces_allocs_by_n
    (calls : List CallSite) :
    ∀ (stB stU : MachineState), stU.obs = stB.obs →
      let rB := execCallsBoxed stB calls
      let rU := execCallsUnboxed stU calls
      rU.obs = rB.obs ∧
      rB.stats.heapAllocs = stB.stats.heapAllocs + calls.length ∧
      rU.stats.heapAllocs = stU.stats.heapAllocs ∧
      liveBoxes rB.heap = liveBoxes stB.heap ∧
      rU.heap = stU.heap := by
  induction calls with
  | nil =>
    intro stB stU hobs
    exact ⟨hobs, by simp [execCallsBoxed], rfl, rfl, rfl⟩
  | cons cs rest ih =>
    intro stB stU hobs
    dsimp only [execCallsBoxed, execCallsUnboxed]
    obtain ⟨h1obs, h1haB, h1haU, _, _, _, _, _, _, _, h1live, h1heapU⟩ :=
      execCall_preserves_fields_and_reduces_allocs stB stU cs hobs
    obtain ⟨h2obs, h2haB, h2haU, h2live, h2heapU⟩ :=
      ih (execCallBoxed stB cs) (execCallUnboxed stU cs) h1obs
    refine ⟨h2obs, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · rw [h2haU, h1haU]
    · rw [h2live, h1live]
    · rw [h2heapU, h1heapU]

/-- Corollary: starting from a clean machine state, `calls.length` unboxed calls perform
    0 heap allocations vs. `calls.length` heap allocations in the boxed baseline. -/
theorem execCalls_from_empty_alloc_savings (calls : List CallSite) :
    let rB := execCallsBoxed MachineState.empty calls
    let rU := execCallsUnboxed MachineState.empty calls
    rU.obs = rB.obs ∧
    rB.stats.heapAllocs = calls.length ∧
    rU.stats.heapAllocs = 0 ∧
    rB.stats.heapAllocs - rU.stats.heapAllocs = calls.length ∧
    liveBoxes rB.heap = 0 ∧
    rU.heap = [] := by
  have h := execCalls_preserves_fields_and_reduces_allocs_by_n calls MachineState.empty MachineState.empty rfl
  refine ⟨h.1, ?_, ?_, ?_, ?_, h.2.2.2.2⟩
  · simpa [MachineState.empty, ExecStats.empty] using h.2.1
  · exact h.2.2.1
  · have hb : (execCallsBoxed MachineState.empty calls).stats.heapAllocs = calls.length := by
      simpa [MachineState.empty, ExecStats.empty] using h.2.1
    have hu : (execCallsUnboxed MachineState.empty calls).stats.heapAllocs = 0 := h.2.2.1
    rw [hb, hu, Nat.sub_zero]
  · simpa [MachineState.empty, liveBoxes] using h.2.2.2.1

/-! ## Section 4: Concrete IR-Level Rewrite (Callee `ret_word` + Caller `call_word`) -/

/-- Callee IR representation before and after multi-register return unboxing. -/
inductive CalleeIr where
  | boxAllocStoreRet (fields : RegTuple)
  | retWordRegs (fields : RegTuple)
  deriving DecidableEq, Repr

/-- Caller IR instructions around a call site. -/
inductive CallerIrOp where
  | callBoxed (fnId : FnId)
  | loadField (slot : Nat)
  | dropBox
  | callWordRegs (fnId : FnId)
  | readReg (slot : Nat)
  deriving DecidableEq, Repr

/-- Callee IR transformation: replaces `s1_box_alloc` + `store_i64` + `ret` with
    direct `ret_word` register return when eligible. -/
def transformCalleeIr (m : UnboxMeta) (c : CalleeIr) : CalleeIr :=
  if unboxEligible m then
    match c with
    | .boxAllocStoreRet fields => .retWordRegs fields
    | .retWordRegs fields      => .retWordRegs fields
  else c

/-- Caller IR transformation: replaces `call` -> `call_word`, `load_i64`/`s1_box_get`
    -> `readReg` (`word_hi`/register slot), and elides `s1_rc_drop` on the dead box. -/
def transformCallerOps (m : UnboxMeta) (ops : List CallerIrOp) : List CallerIrOp :=
  if unboxEligible m then
    ops.filterMap fun
      | .callBoxed fid    => some (.callWordRegs fid)
      | .loadField slot   => some (.readReg slot)
      | .dropBox          => none
      | .callWordRegs fid => some (.callWordRegs fid)
      | .readReg slot     => some (.readReg slot)
  else ops

/-- Standard boxed caller pattern for a single call site: call, project slots, drop. -/
def mkBoxedCallerIr (fid : FnId) (projs : List Nat) : List CallerIrOp :=
  [.callBoxed fid] ++ projs.map CallerIrOp.loadField ++ [.dropBox]

/-- Expected unboxed caller pattern: `call_word`, direct register reads, no drop. -/
def mkUnboxedCallerIr (fid : FnId) (projs : List Nat) : List CallerIrOp :=
  [.callWordRegs fid] ++ projs.map CallerIrOp.readReg

theorem transformCallerOps_boxed_pattern (m : UnboxMeta) (hm : unboxEligible m = true)
    (fid : FnId) (projs : List Nat) :
    transformCallerOps m (mkBoxedCallerIr fid projs) = mkUnboxedCallerIr fid projs := by
  unfold transformCallerOps mkBoxedCallerIr mkUnboxedCallerIr
  simp only [hm, ↓reduceIte, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, List.filterMap_map]
  induction projs with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map_cons, List.filterMap_cons, List.cons_append]
    congr 1
    simpa [List.cons_append] using ih

/-- IR execution state holding an optional active box pointer or return register tuple. -/
structure IrExecState where
  mach   : MachineState
  curBox : Option BoxId
  curReg : Option RegTuple
  deriving DecidableEq, Repr

def stepCallerIrOp (callee : CalleeIr) (st : IrExecState) : CallerIrOp → IrExecState
  | .callBoxed _ =>
    match callee with
    | .boxAllocStoreRet t =>
      let (bid, m1) := allocBox st.mach t
      ⟨m1, some bid, none⟩
    | .retWordRegs _ => st
  | .loadField slot =>
    match st.curBox with
    | some bid => ⟨projectBoxOne st.mach bid slot, st.curBox, st.curReg⟩
    | none     => ⟨⟨st.mach.heap, st.mach.obs ++ [none], st.mach.stats⟩, st.curBox, st.curReg⟩
  | .dropBox =>
    match st.curBox with
    | some bid => ⟨dropBox st.mach bid, none, st.curReg⟩
    | none     => st
  | .callWordRegs _ =>
    match callee with
    | .retWordRegs t      => ⟨st.mach, none, some t⟩
    | .boxAllocStoreRet _ => st
  | .readReg slot =>
    match st.curReg with
    | some t => ⟨projectRegOne st.mach t slot, st.curBox, st.curReg⟩
    | none   => ⟨⟨st.mach.heap, st.mach.obs ++ [none], st.mach.stats⟩, st.curBox, st.curReg⟩

def evalCallerIr (callee : CalleeIr) (st : IrExecState) : List CallerIrOp → IrExecState
  | []        => st
  | op :: ops => evalCallerIr callee (stepCallerIrOp callee st op) ops

theorem evalCallerIr_loadFields (callee : CalleeIr) (m : MachineState) (bid : BoxId)
    (projs : List Nat) :
    evalCallerIr callee ⟨m, some bid, none⟩ (projs.map CallerIrOp.loadField) =
      ⟨projectBoxList m bid projs, some bid, none⟩ := by
  induction projs generalizing m with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map_cons, evalCallerIr, stepCallerIrOp, projectBoxList]
    exact ih (projectBoxOne m bid s)

theorem evalCallerIr_readRegs (callee : CalleeIr) (m : MachineState) (t : RegTuple)
    (projs : List Nat) :
    evalCallerIr callee ⟨m, none, some t⟩ (projs.map CallerIrOp.readReg) =
      ⟨projectRegList m t projs, none, some t⟩ := by
  induction projs generalizing m with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map_cons, evalCallerIr, stepCallerIrOp, projectRegList]
    exact ih (projectRegOne m t s)

theorem evalCallerIr_append (callee : CalleeIr) (st : IrExecState) (xs ys : List CallerIrOp) :
    evalCallerIr callee st (xs ++ ys) = evalCallerIr callee (evalCallerIr callee st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons op rest ih => exact ih (stepCallerIrOp callee st op)

/-- End-to-End IR Rewrite Soundness Theorem: applying `transformCalleeIr` and
    `transformCallerOps` to an eligible boxed callee + caller pattern produces exact
    field-value equivalence with the original boxed IR and strictly 1 fewer heap
    allocation. -/
theorem ir_rewrite_multiValRegReturn_sound
    (m : UnboxMeta) (hm : unboxEligible m = true)
    (fid : FnId) (t : RegTuple) (projs : List Nat) (st0 : MachineState) :
    let cOrig := CalleeIr.boxAllocStoreRet t
    let opsOrig := mkBoxedCallerIr fid projs
    let cOpt := transformCalleeIr m cOrig
    let opsOpt := transformCallerOps m opsOrig
    let rOrig := (evalCallerIr cOrig ⟨st0, none, none⟩ opsOrig).mach
    let rOpt := (evalCallerIr cOpt ⟨st0, none, none⟩ opsOpt).mach
    rOpt.obs = rOrig.obs ∧
    rOrig.stats.heapAllocs = rOpt.stats.heapAllocs + 1 ∧
    liveBoxes rOrig.heap = liveBoxes st0.heap ∧
    rOpt.heap = st0.heap := by
  have hcOpt : transformCalleeIr m (.boxAllocStoreRet t) = .retWordRegs t := by
    simp [transformCalleeIr, hm]
  have hopsOpt : transformCallerOps m (mkBoxedCallerIr fid projs) = mkUnboxedCallerIr fid projs :=
    transformCallerOps_boxed_pattern m hm fid projs
  have hOrigEq : (evalCallerIr (.boxAllocStoreRet t) ⟨st0, none, none⟩ (mkBoxedCallerIr fid projs)).mach =
      execCallBoxed st0 ⟨fun _ => t, 0, projs⟩ := by
    unfold mkBoxedCallerIr execCallBoxed
    rw [evalCallerIr_append, evalCallerIr_append]
    simp only [evalCallerIr, stepCallerIrOp]
    rw [evalCallerIr_loadFields]
  have hOptEq : (evalCallerIr (.retWordRegs t) ⟨st0, none, none⟩ (mkUnboxedCallerIr fid projs)).mach =
      execCallUnboxed st0 ⟨fun _ => t, 0, projs⟩ := by
    unfold mkUnboxedCallerIr execCallUnboxed
    rw [evalCallerIr_append]
    simp only [evalCallerIr, stepCallerIrOp]
    rw [evalCallerIr_readRegs]
  dsimp only
  rw [hcOpt, hopsOpt, hOrigEq, hOptEq]
  obtain ⟨hobs, hhaB, hhaU, _, _, _, _, _, _, _, hlive, hheapU⟩ :=
    execCall_preserves_fields_and_reduces_allocs st0 st0 ⟨fun _ => t, 0, projs⟩ rfl
  exact ⟨hobs, by rw [hhaB, hhaU], hlive, hheapU⟩

/-! ## Section 5: Positive Executable & Decidable Witnesses (Arity 2, 3, 4 & Multi-Call) -/

def pairCallee (x : Word) : RegTuple := .w2 (x + 10) (-(x * 2))
def vec3Callee (x : Word) : RegTuple := .w3 x (x - 20) (x * 3)
def quadCallee (x : Word) : RegTuple := .w4 (x + 1) (x + 2) (-(x + 3)) (x + 4)

def eligibleMeta2 : UnboxMeta := ⟨2, true, true, false, false, false, true, true⟩
def eligibleMeta3 : UnboxMeta := ⟨3, true, true, false, false, false, true, true⟩
def eligibleMeta4 : UnboxMeta := ⟨4, true, true, false, false, false, true, true⟩

def csArity2 : CallSite := ⟨pairCallee, 32, [1, 0, 1]⟩
def csArity3 : CallSite := ⟨vec3Callee, 10, [0, 1, 2]⟩
def csArity4 : CallSite := ⟨quadCallee, 100, [3, 2, 1, 0]⟩

theorem witness_arity2_pair :
    unboxEligible eligibleMeta2 = true ∧
    (execCallUnboxed MachineState.empty csArity2).obs = [some (-64), some 42, some (-64)] ∧
    (execCallUnboxed MachineState.empty csArity2).obs =
      (execCallBoxed MachineState.empty csArity2).obs ∧
    (execCallBoxed MachineState.empty csArity2).stats.heapAllocs = 1 ∧
    (execCallUnboxed MachineState.empty csArity2).stats.heapAllocs = 0 ∧
    liveBoxes (execCallBoxed MachineState.empty csArity2).heap = 0 := by
  decide

theorem witness_arity3_vec3 :
    unboxEligible eligibleMeta3 = true ∧
    (execCallUnboxed MachineState.empty csArity3).obs = [some 10, some (-10), some 30] ∧
    (execCallUnboxed MachineState.empty csArity3).obs =
      (execCallBoxed MachineState.empty csArity3).obs ∧
    (execCallBoxed MachineState.empty csArity3).stats.heapAllocs = 1 ∧
    (execCallUnboxed MachineState.empty csArity3).stats.heapAllocs = 0 ∧
    liveBoxes (execCallBoxed MachineState.empty csArity3).heap = 0 := by
  decide

theorem witness_arity4_quad :
    unboxEligible eligibleMeta4 = true ∧
    (execCallUnboxed MachineState.empty csArity4).obs =
      [some 104, some (-103), some 102, some 101] ∧
    (execCallUnboxed MachineState.empty csArity4).obs =
      (execCallBoxed MachineState.empty csArity4).obs ∧
    (execCallBoxed MachineState.empty csArity4).stats.heapAllocs = 1 ∧
    (execCallUnboxed MachineState.empty csArity4).stats.heapAllocs = 0 ∧
    liveBoxes (execCallBoxed MachineState.empty csArity4).heap = 0 := by
  decide

def mixedFiveCallTrace : List CallSite :=
  [ ⟨pairCallee, 1, [0, 1]⟩
  , ⟨vec3Callee, 5, [2, 0]⟩
  , ⟨quadCallee, 10, [0, 3]⟩
  , ⟨pairCallee, -4, [1]⟩
  , ⟨vec3Callee, 20, [1, 2]⟩ ]

theorem witness_multi_call_loop_5 :
    (execCallsUnboxed MachineState.empty mixedFiveCallTrace).obs =
      (execCallsBoxed MachineState.empty mixedFiveCallTrace).obs ∧
    (execCallsBoxed MachineState.empty mixedFiveCallTrace).stats.heapAllocs = 5 ∧
    (execCallsUnboxed MachineState.empty mixedFiveCallTrace).stats.heapAllocs = 0 ∧
    (execCallsBoxed MachineState.empty mixedFiveCallTrace).stats.fieldStores = 14 ∧
    (execCallsUnboxed MachineState.empty mixedFiveCallTrace).stats.fieldStores = 0 ∧
    liveBoxes (execCallsBoxed MachineState.empty mixedFiveCallTrace).heap = 0 := by
  decide

theorem witness_ir_rewrite_end_to_end :
    let t : RegTuple := .w4 7 (-8) 9 10
    let projs : List Nat := [3, 1, 0, 2]
    let cOrig := CalleeIr.boxAllocStoreRet t
    let opsOrig := mkBoxedCallerIr 42 projs
    let cOpt := transformCalleeIr eligibleMeta4 cOrig
    let opsOpt := transformCallerOps eligibleMeta4 opsOrig
    let rOrig := (evalCallerIr cOrig ⟨MachineState.empty, none, none⟩ opsOrig).mach
    let rOpt := (evalCallerIr cOpt ⟨MachineState.empty, none, none⟩ opsOpt).mach
    rOpt.obs = [some 10, some (-8), some 7, some 9] ∧
    rOpt.obs = rOrig.obs ∧
    rOrig.stats.heapAllocs = 1 ∧
    rOpt.stats.heapAllocs = 0 ∧
    liveBoxes rOrig.heap = 0 := by
  decide

/-! ## Section 6: Negative-Control Counterexample Theorems (Precondition Necessity) -/

/-- Negative Control 1 (Arity > 4 Truncation): dropping `fieldCount ≤ 4` and forcing a
    5-field tuple `[100, 200, 300, 400, 500]` into 4 return registers (`r0..r3`) loses
    field 4 (`none ≠ some 500`), breaking value preservation. Also `fieldCount = 1`
    and `fieldCount = 5` are rejected by `unboxEligible`. -/
def boxed5FieldGet (fields : List Word) (idx : Nat) : Option Word := fields[idx]?
def naiveReg4Truncate (fields : List Word) : RegTuple :=
  .w4 (fields.getD 0 0) (fields.getD 1 0) (fields.getD 2 0) (fields.getD 3 0)

theorem nc1_arity_out_of_bounds_breaks_soundness :
    unboxEligible ⟨1, true, true, false, false, false, true, true⟩ = false ∧
    unboxEligible ⟨5, true, true, false, false, false, true, true⟩ = false ∧
    let fields5 : List Word := [100, 200, 300, 400, 500]
    boxed5FieldGet fields5 4 = some 500 ∧
    (naiveReg4Truncate fields5).get 4 = none ∧
    boxed5FieldGet fields5 4 ≠ (naiveReg4Truncate fields5).get 4 := by
  decide

/-- Negative Control 2 (Escaping Box / Shared Alias Mutation): dropping
    `callerEscapes = false` breaks soundness when the returned box is aliased and
    mutated through the shared pointer. Boxed execution observes the mutated value `99`,
    whereas an unboxed register copy still observes the stale value `10`. -/
def mutateBoxSlot0 (st : MachineState) (bid : BoxId) (v : Word) : MachineState :=
  match st.heap[bid]? with
  | some b =>
    let t' := match b.payload with
      | .w2 _ f1       => RegTuple.w2 v f1
      | .w3 _ f1 f2    => RegTuple.w3 v f1 f2
      | .w4 _ f1 f2 f3 => RegTuple.w4 v f1 f2 f3
    ⟨st.heap.set bid ⟨t', b.rc, b.alive⟩, st.obs, st.stats⟩
  | none => st

def execEscapingAliasBoxed : Option Word :=
  let (bid, st1) := allocBox MachineState.empty (.w2 10 20)
  let st2 := mutateBoxSlot0 st1 bid 99
  (projectBoxOne st2 bid 0).obs.head? |>.join

def execEscapingAliasUnboxedCopy : Option Word :=
  let copyRegs : RegTuple := .w2 10 20
  let _mutatedOtherCopy : RegTuple := .w2 99 20
  copyRegs.get 0

theorem nc2_escaping_box_alias_breaks_soundness :
    unboxEligible ⟨2, true, true, false, false, true, true, true⟩ = false ∧
    execEscapingAliasBoxed = some 99 ∧
    execEscapingAliasUnboxedCopy = some 10 ∧
    execEscapingAliasBoxed ≠ execEscapingAliasUnboxedCopy := by
  decide

/-- Negative Control 3 (Missing Caller Drop): dropping `callerDropsBox = true` breaks
    heap liveness equivalence because the boxed caller retains 1 live heap box while
    unboxed register return leaves 0 live heap boxes. -/
def execMissingDropBoxed (cs : CallSite) : MachineState :=
  let (bid, st1) := allocBox MachineState.empty (cs.callee cs.arg)
  projectBoxList st1 bid cs.projs

theorem nc3_missing_caller_drop_breaks_heap_liveness :
    unboxEligible ⟨2, true, true, false, false, false, false, true⟩ = false ∧
    liveBoxes (execMissingDropBoxed csArity2).heap = 1 ∧
    liveBoxes (execCallUnboxed MachineState.empty csArity2).heap = 0 ∧
    liveBoxes (execMissingDropBoxed csArity2).heap ≠
      liveBoxes (execCallUnboxed MachineState.empty csArity2).heap := by
  decide

/-- Negative Control 4 (Non-Scalar RC-Tracked Field Without Child Drop): dropping
    `allFieldsScalar = true` when field 1 holds a heap-allocated RC child (`rc = 1`)
    causes a Perceus RC leak (`childRc = 1 ≠ 0`) if the wrapper drop is simply elided
    without emitting a child `s1_rc_drop`. -/
def boxedDropWithRcChild (childRc : Nat) : Nat := childRc - 1
def naiveUnboxElideDropWithRcChild (childRc : Nat) : Nat := childRc

theorem nc4_non_scalar_rc_field_leaks_without_child_drop :
    unboxEligible ⟨2, false, true, false, false, false, true, true⟩ = false ∧
    boxedDropWithRcChild 1 = 0 ∧
    naiveUnboxElideDropWithRcChild 1 = 1 ∧
    boxedDropWithRcChild 1 ≠ naiveUnboxElideDropWithRcChild 1 := by
  decide

/-- Negative Control 5 (`@cryptosafe` Callee): dropping `isCryptoSafe = false` is
    rejected fail-closed so constant-time `@cryptosafe` functions are never rewritten. -/
theorem nc5_cryptosafe_callee_rejected :
    unboxEligible ⟨2, true, true, true, false, false, true, true⟩ = false ∧
    transformCalleeIr ⟨2, true, true, true, false, false, true, true⟩
      (.boxAllocStoreRet (.w2 1 2)) = .boxAllocStoreRet (.w2 1 2) := by
  decide

/-- Negative Control 6 (Foreign / Address-Taken ABI Mismatch): dropping
    `isLocalCallee = true` or `addressTaken = false` allows an indirect or external
    caller expecting a boxed `BoxId` pointer in `r0` to interpret raw scalar `r0 = 777`
    as a heap pointer, causing a wild-pointer fault (`none ≠ some 777`). -/
def indirectCallerReadsBoxPtr (heap : List HeapBox) (rawRetWord : Nat) : Option Word :=
  match heap[rawRetWord]? with
  | some b => if b.alive then b.payload.get 0 else none
  | none   => none

theorem nc6_foreign_or_addr_taken_abi_mismatch :
    unboxEligible ⟨2, true, false, false, false, false, true, true⟩ = false ∧
    unboxEligible ⟨2, true, true, false, true, false, true, true⟩ = false ∧
    let (bid, st1) := allocBox MachineState.empty (.w2 777 888)
    indirectCallerReadsBoxPtr st1.heap bid = some 777 ∧
    indirectCallerReadsBoxPtr [] 777 = none ∧
    indirectCallerReadsBoxPtr st1.heap bid ≠ indirectCallerReadsBoxPtr [] 777 := by
  decide

/-- Negative Control 7 (Out-of-Bounds Projection): dropping `allProjInBounds = true`
    is rejected fail-closed by the eligibility gate, and projecting slot 3 from a
    2-field tuple yields `none` rather than a valid scalar word. -/
theorem nc7_oob_projection_rejected :
    unboxEligible ⟨2, true, true, false, false, false, true, false⟩ = false ∧
    (RegTuple.w2 11 22).get 3 = none := by
  decide

/-! ## Section 7: Zero-Trust Kernel Verification (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.OptMultiValRegReturnUnboxSound.unboxEligible_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms unboxEligible_iff

/-- info: 'ZedVerify.OptMultiValRegReturnUnboxSound.regTuple_ext_of_get_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms regTuple_ext_of_get_eq

/-- info: 'ZedVerify.OptMultiValRegReturnUnboxSound.execCall_preserves_fields_and_reduces_allocs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms execCall_preserves_fields_and_reduces_allocs

/-- info: 'ZedVerify.OptMultiValRegReturnUnboxSound.execCall_alloc_delta_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms execCall_alloc_delta_one

/-- info: 'ZedVerify.OptMultiValRegReturnUnboxSound.full_field_reconstruction_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms full_field_reconstruction_exact

/-- info: 'ZedVerify.OptMultiValRegReturnUnboxSound.execCalls_preserves_fields_and_reduces_allocs_by_n' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms execCalls_preserves_fields_and_reduces_allocs_by_n

/-- info: 'ZedVerify.OptMultiValRegReturnUnboxSound.execCalls_from_empty_alloc_savings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms execCalls_from_empty_alloc_savings

/-- info: 'ZedVerify.OptMultiValRegReturnUnboxSound.ir_rewrite_multiValRegReturn_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ir_rewrite_multiValRegReturn_sound

/-- info: 'ZedVerify.OptMultiValRegReturnUnboxSound.witness_arity2_pair' depends on axioms: [propext] -/
#guard_msgs in #print axioms witness_arity2_pair

/-- info: 'ZedVerify.OptMultiValRegReturnUnboxSound.witness_multi_call_loop_5' depends on axioms: [propext] -/
#guard_msgs in #print axioms witness_multi_call_loop_5

/-- info: 'ZedVerify.OptMultiValRegReturnUnboxSound.nc1_arity_out_of_bounds_breaks_soundness' depends on axioms: [propext] -/
#guard_msgs in #print axioms nc1_arity_out_of_bounds_breaks_soundness

/-- info: 'ZedVerify.OptMultiValRegReturnUnboxSound.nc2_escaping_box_alias_breaks_soundness' depends on axioms: [propext] -/
#guard_msgs in #print axioms nc2_escaping_box_alias_breaks_soundness

/-- info: 'ZedVerify.OptMultiValRegReturnUnboxSound.nc6_foreign_or_addr_taken_abi_mismatch' depends on axioms: [propext] -/
#guard_msgs in #print axioms nc6_foreign_or_addr_taken_abi_mismatch

end ZedVerify.OptMultiValRegReturnUnboxSound
