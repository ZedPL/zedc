/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Multi-Block Diamond (Pure & Mixed PHI-SROA) and Loop-Carried Scalar Replacement
  of Aggregates (SROA) for Non-Escaping Records/Tuples with Exact Perceus
  Refcount Conservation and Zero-Leak Guarantees (`w21_lean_multiblocksroatuplesound`)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/MultiBlockSroaTupleSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/ir_opt_escape_sroa.zed
        (`optimize_escape_sroa_fn`, `run_sroa_step`, `compact_sroa`)
    - zed/selfhost/stage1_driver/ir_opt_sroa_phi_analyze.zed
        (`PhiEdge`, `PhiPlan`, `sroa_slot_is_im`, `scan_local_edge`,
         `collect_phi_edges`, `scan_phi_merge`, `sroa_analyze_phi_merge`)
    - zed/selfhost/stage1_driver/ir_opt_sroa_ext.zed
        (`emit_phi_edge`, `plan_phi_vreg_map`, `emit_phi_jmp`,
         `rewrite_phi_sroa`, `sroa_run_phi_step`)
    - zed/selfhost/stage1_driver/ir_opt_sroa_rc.zed
        (`sroa_is_non_bi`, `check_slot_steal`, `verify_drops`, `sroa_finish_rc`)
    - zed/selfhost/opt/loop_record_sroa.zed
        (`SroaRepr`, `sroa_repr_conflict`, `plan_direct_record_sroa`,
         `plan_gamma_record_sroa`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  100% kernel-checked formal proofs with zero unproven holes, zero custom
  assumptions, zero compiler-trust bypasses, and total termination, covering:

    Part 1 — Tuple Layouts, Values & Concrete Perceus RC Heap with Exact Accounting
    Part 2 — Multi-Block CFG SSA IR with Block Parameters & Operational Semantics
    Part 3 — Heap & Value Bisimulation (`HeapSim`) with Eliminated Aggregate Tracking
    Part 4 — Multi-Block Diamond Pure & Mixed PHI-SROA Soundness & Zero-Leak Proofs
    Part 5 — Loop-Carried Tuple/Record SROA & Arbitrary-Iteration Induction Proofs
    Part 6 — Negative-Control Counterexample Theorems (`¬ ...`) for Every Guard
    Part 7 — Kernel-Checked Executable Witnesses (`decide`) & Zero-Trust Axiom Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/MultiBlockSroaTupleSound.lean
-/

namespace ZedVerify.MultiBlockSroaTupleSound

/-! ============================================================================
    Part 1: Tuple Layouts, Values & Concrete Perceus RC Heap with Exact Accounting
    ============================================================================ -/

/-- Register identifier (0-indexed). -/
abbrev Reg := Nat

/-- Basic block identifier (0-indexed). -/
abbrev BlockId := Nat

/-- Tuple / record slot index (0-indexed). -/
abbrev SlotIdx := Nat

/-- Heap object address (0-indexed into the Perceus heap cell array). -/
abbrev Addr := Nat

/-- Maximum number of scalarizable fields per tuple/record (`PK[#max_slots] = 16`). -/
def MAX_TUPLE_SLOTS : Nat := 16

/-- Word size in bytes (`PK[#wb] = 8`). -/
def WORD_BYTES : Nat := 8

/-- Safe unboxed integer bound for `sroa_is_non_bi` (`2^60`). -/
def SAFE_SMALL_INT : Int := 1152921504606846976

/-- Scalar storage type of a tuple slot (`TY[#i64]` vs `TY[#f64]`). -/
inductive SlotTy where
  | tyI64
  | tyF64
  deriving DecidableEq, Repr

/-- Perceus ownership classification of a tuple slot.
    - `plain`: unboxed scalar (`i64` / `f64` / proven non-BigInt)
    - `rcPtr`: heap-allocated RC object managed by `s1_rc_dup` / `s1_rc_drop`
    - `intBig`: potentially heap-allocated BigInt managed by `s1_int_dup` / `s1_int_drop` -/
inductive SlotRcKind where
  | plain
  | rcPtr
  | intBig
  deriving DecidableEq, Repr

/-- Returns `true` iff bit `k` is set in bitmask `mask`. -/
def maskBit (mask : Nat) (k : SlotIdx) : Bool :=
  ((mask >>> k) &&& 1) != 0

/-- Layout metadata for a tuple/record allocation (`nw`, `pm`, `im`). -/
structure TupleLayout where
  numSlots : Nat
  ptrMask : Nat
  intMask : Nat
  slotTys : List SlotTy
  deriving DecidableEq, Repr

/-- Well-formedness of a tuple layout:
    - `1 ≤ numSlots ≤ MAX_TUPLE_SLOTS`
    - `slotTys.length = numSlots`
    - `ptrMask` and `intMask` are disjoint on all valid slots
    - `rcPtr` and `intBig` slots always have type `tyI64` -/
def TupleLayout.wf (l : TupleLayout) : Prop :=
  0 < l.numSlots ∧
  l.numSlots ≤ MAX_TUPLE_SLOTS ∧
  l.slotTys.length = l.numSlots ∧
  (∀ k, k < l.numSlots → ¬ (maskBit l.ptrMask k = true ∧ maskBit l.intMask k = true)) ∧
  (∀ k, k < l.numSlots → (maskBit l.ptrMask k = true ∨ maskBit l.intMask k = true) →
    l.slotTys[k]? = some .tyI64)

/-- Computes the Perceus RC kind of slot `k` in layout `l`. -/
def TupleLayout.slotKind (l : TupleLayout) (k : SlotIdx) : SlotRcKind :=
  if k < l.numSlots then
    if maskBit l.ptrMask k then .rcPtr
    else if maskBit l.intMask k then .intBig
    else .plain
  else .plain

theorem TupleLayout.slotKind_out_of_bounds (l : TupleLayout) (k : SlotIdx)
    (hk : ¬ k < l.numSlots) :
    l.slotKind k = .plain := by
  unfold TupleLayout.slotKind
  simp [hk]

theorem TupleLayout.slotKind_rcPtr_iff (l : TupleLayout) (k : SlotIdx) :
    l.slotKind k = .rcPtr ↔ k < l.numSlots ∧ maskBit l.ptrMask k = true := by
  unfold TupleLayout.slotKind
  by_cases hk : k < l.numSlots
  · by_cases hp : maskBit l.ptrMask k = true
    · simp [hk, hp]
    · by_cases hi : maskBit l.intMask k = true <;> simp [hk, hp, hi]
  · simp [hk]

theorem TupleLayout.slotKind_intBig_iff (l : TupleLayout) (k : SlotIdx) (hwf : l.wf) :
    l.slotKind k = .intBig ↔ k < l.numSlots ∧ maskBit l.intMask k = true := by
  unfold TupleLayout.slotKind
  by_cases hk : k < l.numSlots
  · by_cases hp : maskBit l.ptrMask k = true
    · have hni : maskBit l.intMask k ≠ true := fun hi => hwf.2.2.2.1 k hk ⟨hp, hi⟩
      simp [hk, hp, hni]
    · by_cases hi : maskBit l.intMask k = true <;> simp [hk, hp, hi]
  · simp [hk]

theorem TupleLayout.slotKind_plain_of_unmarked (l : TupleLayout) (k : SlotIdx)
    (hp : maskBit l.ptrMask k = false) (hi : maskBit l.intMask k = false) :
    l.slotKind k = .plain := by
  unfold TupleLayout.slotKind
  by_cases hk : k < l.numSlots <;> simp [hk, hp, hi]

theorem TupleLayout.slotKind_owned_tyI64 (l : TupleLayout) (k : SlotIdx) (hwf : l.wf)
    (hown : l.slotKind k ≠ .plain) :
    l.slotTys[k]? = some .tyI64 := by
  unfold TupleLayout.slotKind at hown
  by_cases hk : k < l.numSlots
  · by_cases hp : maskBit l.ptrMask k = true
    · exact hwf.2.2.2.2 k hk (Or.inl hp)
    · by_cases hi : maskBit l.intMask k = true
      · exact hwf.2.2.2.2 k hk (Or.inr hi)
      · simp [hk, hp, hi] at hown
  · simp [hk] at hown

/-- Runtime values in the Low-ZIR / Perceus abstract machine. -/
inductive Val where
  | vInt (n : Int)
  | vFloat (bits : Nat)
  | vPtr (a : Addr)
  | vBigInt (a : Addr)
  deriving DecidableEq, Repr

/-- Extracts the heap address of a pointer or heap-allocated BigInt value. -/
def Val.addr? : Val → Option Addr
  | .vPtr a => some a
  | .vBigInt a => some a
  | _ => none

/-- Returns `true` iff the value is a heap-managed RC reference matching `kind`. -/
def Val.matchesRcKind : SlotRcKind → Val → Bool
  | .plain, .vInt _ => true
  | .plain, .vFloat _ => true
  | .rcPtr, .vPtr _ => true
  | .intBig, .vBigInt _ => true
  | .intBig, .vInt n => decide (-SAFE_SMALL_INT < n ∧ n < SAFE_SMALL_INT)
  | _, _ => false

/-- Maps heap addresses inside a value through `f`. -/
def Val.mapAddr (f : Addr → Addr) : Val → Val
  | .vInt n => .vInt n
  | .vFloat bits => .vFloat bits
  | .vPtr a => .vPtr (f a)
  | .vBigInt a => .vBigInt (f a)

theorem Val.mapAddr_id (v : Val) : v.mapAddr id = v := by
  cases v <;> rfl

theorem Val.mapAddr_comp (f g : Addr → Addr) (v : Val) :
    (v.mapAddr g).mapAddr f = v.mapAddr (f ∘ g) := by
  cases v <;> rfl

/-- Heap object payload stored inside a Perceus heap cell. -/
inductive HeapPayload where
  | leaf (tag : Int)
  | bigInt (n : Int)
  | tuple (layout : TupleLayout) (slots : List Val)
  deriving DecidableEq, Repr

/-- Maps heap addresses inside a payload through `f`. -/
def HeapPayload.mapAddr (f : Addr → Addr) : HeapPayload → HeapPayload
  | .leaf tag => .leaf tag
  | .bigInt n => .bigInt n
  | .tuple l slots => .tuple l (slots.map (Val.mapAddr f))

/-- A single Perceus heap cell with exact dup/drop accounting. -/
structure HeapCell where
  rc : Nat
  live : Bool
  dups : Nat
  drops : Nat
  payload : HeapPayload
  deriving DecidableEq, Repr

/-- Exact Perceus reference-count accounting invariant for a single heap cell:
    - `rc + drops = 1 + dups` (conservation law: initial ref + dups = live refs + drops)
    - `live = decide (rc > 0)` (liveness matches positive refcount) -/
def HeapCell.balanced (c : HeapCell) : Prop :=
  c.rc + c.drops = 1 + c.dups ∧ c.live = decide (0 < c.rc)

theorem HeapCell.balanced_fresh (p : HeapPayload) :
    HeapCell.balanced { rc := 1, live := true, dups := 0, drops := 0, payload := p } := by
  constructor <;> simp

theorem HeapCell.balanced_live_iff {c : HeapCell} (hb : c.balanced) :
    c.live = true ↔ 0 < c.rc := by
  rw [hb.2]
  simp

theorem HeapCell.balanced_dead_iff {c : HeapCell} (hb : c.balanced) :
    c.live = false ↔ c.rc = 0 := by
  rw [hb.2]
  simp

/-- Perceus reference-counted heap store. -/
structure RcHeap where
  cells : List HeapCell
  deriving DecidableEq, Repr

/-- Empty Perceus heap. -/
def RcHeap.empty : RcHeap := { cells := [] }

/-- Look up cell at address `a`. -/
def RcHeap.get? (h : RcHeap) (a : Addr) : Option HeapCell :=
  h.cells[a]?

/-- Replace cell at address `a` with `c`. -/
def RcHeap.set (h : RcHeap) (a : Addr) (c : HeapCell) : RcHeap :=
  { cells := h.cells.set a c }

/-- Allocate a fresh cell with `rc = 1, live = true, dups = 0, drops = 0`. -/
def RcHeap.alloc (h : RcHeap) (p : HeapPayload) : RcHeap × Addr :=
  let a := h.cells.length
  let cell : HeapCell := { rc := 1, live := true, dups := 0, drops := 0, payload := p }
  ({ cells := h.cells ++ [cell] }, a)

/-- Every cell in the heap satisfies the exact Perceus accounting invariant. -/
def RcHeap.balanced (h : RcHeap) : Prop :=
  ∀ a c, h.get? a = some c → c.balanced

/-- Number of currently live heap objects (`live = true`). -/
def RcHeap.liveCount (h : RcHeap) : Nat :=
  (h.cells.filter (fun c => c.live)).length

theorem RcHeap.empty_balanced : RcHeap.empty.balanced := by
  intro a c hc
  simp [RcHeap.empty, RcHeap.get?] at hc

theorem RcHeap.empty_liveCount : RcHeap.empty.liveCount = 0 := rfl

theorem RcHeap.get?_set_self (h : RcHeap) (a : Addr) (c : HeapCell) (ha : a < h.cells.length) :
    (h.set a c).get? a = some c := by
  simp [RcHeap.set, RcHeap.get?, ha]

theorem RcHeap.get?_set_ne (h : RcHeap) (a b : Addr) (c : HeapCell) (hne : b ≠ a) :
    (h.set a c).get? b = h.get? b := by
  simp [RcHeap.set, RcHeap.get?, List.getElem?_set_ne (Ne.symm hne)]

theorem RcHeap.set_length (h : RcHeap) (a : Addr) (c : HeapCell) :
    (h.set a c).cells.length = h.cells.length := by
  simp [RcHeap.set]

theorem RcHeap.set_balanced (h : RcHeap) (a : Addr) (c : HeapCell)
    (hb : h.balanced) (hc : c.balanced) :
    (h.set a c).balanced := by
  intro b c' hget
  by_cases hba : b = a
  · subst hba
    by_cases ha : b < h.cells.length
    · rw [RcHeap.get?_set_self h b c ha] at hget
      cases hget
      exact hc
    · simp [RcHeap.set, RcHeap.get?] at hget
      have hlen : ¬ b < (h.cells.set b c).length := by simp [ha]
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hlen)] at hget
      cases hget
  · rw [RcHeap.get?_set_ne h a b c hba] at hget
    exact hb b c' hget

theorem RcHeap.alloc_get?_new (h : RcHeap) (p : HeapPayload) :
    (h.alloc p).1.get? (h.alloc p).2 =
      some { rc := 1, live := true, dups := 0, drops := 0, payload := p } := by
  simp [RcHeap.alloc, RcHeap.get?]

theorem RcHeap.alloc_get?_old (h : RcHeap) (p : HeapPayload) (a : Addr)
    (ha : a < h.cells.length) :
    (h.alloc p).1.get? a = h.get? a := by
  simp [RcHeap.alloc, RcHeap.get?, List.getElem?_append_left ha]

theorem RcHeap.alloc_balanced (h : RcHeap) (p : HeapPayload) (hb : h.balanced) :
    (h.alloc p).1.balanced := by
  intro a c hget
  simp only [RcHeap.alloc, RcHeap.get?] at hget
  by_cases ha : a < h.cells.length
  · rw [List.getElem?_append_left ha] at hget
    exact hb a c hget
  · rw [List.getElem?_append_right (Nat.le_of_not_lt ha)] at hget
    have hidx : a - h.cells.length = 0 := by
      cases hsub : a - h.cells.length with
      | zero => rfl
      | succ k =>
        rw [hsub] at hget
        simp at hget
    rw [hidx] at hget
    simp at hget
    subst hget
    exact HeapCell.balanced_fresh p

theorem RcHeap.alloc_liveCount (h : RcHeap) (p : HeapPayload) :
    (h.alloc p).1.liveCount = h.liveCount + 1 := by
  simp [RcHeap.alloc, RcHeap.liveCount, List.filter_append]

/-- Helper lemma: updating a single cell at index `a` updates `liveCount` according to liveness delta. -/
theorem list_filter_length_set {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (i : Nat) (x : α) (old : α),
      xs[i]? = some old →
      ((xs.set i x).filter p).length + (if p old then 1 else 0) =
        (xs.filter p).length + (if p x then 1 else 0)
  | [], _, _, _, h => by simp at h
  | y :: ys, 0, x, old, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.set_cons_zero, List.filter_cons]
    cases p x <;> cases p y <;> simp <;> omega
  | y :: ys, i + 1, x, old, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := list_filter_length_set p ys i x old h
    simp only [List.set_cons_succ, List.filter_cons]
    cases p y <;> simp <;> omega

theorem RcHeap.set_liveCount (h : RcHeap) (a : Addr) (old c : HeapCell)
    (hold : h.get? a = some old) :
    (h.set a c).liveCount + (if old.live then 1 else 0) =
      h.liveCount + (if c.live then 1 else 0) := by
  exact list_filter_length_set (fun cell => cell.live) h.cells a c old hold

/-- Default zero-initialized slot list for a freshly allocated tuple. -/
def TupleLayout.initSlots (l : TupleLayout) : List Val :=
  l.slotTys.map (fun ty => match ty with | .tyI64 => .vInt 0 | .tyF64 => .vFloat 0)

theorem TupleLayout.initSlots_length (l : TupleLayout) :
    l.initSlots.length = l.slotTys.length := by
  simp [TupleLayout.initSlots]

/-- Allocate a fresh leaf object. -/
def allocLeaf (h : RcHeap) (tag : Int) : RcHeap × Val :=
  let (h', a) := h.alloc (.leaf tag)
  (h', .vPtr a)

/-- Allocate a fresh heap-allocated BigInt object. -/
def allocBigInt (h : RcHeap) (n : Int) : RcHeap × Val :=
  let (h', a) := h.alloc (.bigInt n)
  (h', .vBigInt a)

/-- Allocate a fresh non-escaping tuple/record object with zeroed slots. -/
def allocTuple (h : RcHeap) (l : TupleLayout) : RcHeap × Val :=
  let (h', a) := h.alloc (.tuple l l.initSlots)
  (h', .vPtr a)

/-- Store `v` into slot `slot` of a live uniquely-owned (`rc = 1`) tuple at `tupVal`. -/
def storeSlot (h : RcHeap) (tupVal : Val) (slot : SlotIdx) (v : Val) : Option RcHeap :=
  match tupVal with
  | .vPtr a =>
    match h.get? a with
    | some cell =>
      if cell.live && cell.rc == 1 then
        match cell.payload with
        | .tuple l slots =>
          if slot < l.numSlots && slot < slots.length then
            some (h.set a { cell with payload := .tuple l (slots.set slot v) })
          else none
        | _ => none
      else none
    | none => none
  | _ => none

/-- Load slot `slot` from a live tuple at `tupVal`. -/
def loadSlot (h : RcHeap) (tupVal : Val) (slot : SlotIdx) : Option Val :=
  match tupVal with
  | .vPtr a =>
    match h.get? a with
    | some cell =>
      if cell.live then
        match cell.payload with
        | .tuple l slots =>
          if slot < l.numSlots then slots[slot]? else none
        | _ => none
      else none
    | none => none
  | _ => none

/-- Increment refcount on a live cell at address `a`. -/
def rcDupAddr (h : RcHeap) (a : Addr) : Option RcHeap :=
  match h.get? a with
  | some cell =>
    if cell.live then
      some (h.set a { cell with rc := cell.rc + 1, live := true, dups := cell.dups + 1 })
    else none
  | none => none

/-- Perceus `s1_rc_dup` / `s1_int_dup` on a runtime value.
    - `.plain`: no-op
    - `.rcPtr`: requires `.vPtr a`, increments `rc`
    - `.intBig`: on `.vBigInt a` increments `rc`; on unboxed `.vInt` no-op -/
def rcDupVal (h : RcHeap) (kind : SlotRcKind) (v : Val) : Option RcHeap :=
  match kind, v with
  | .plain, _ => some h
  | .rcPtr, .vPtr a => rcDupAddr h a
  | .intBig, .vBigInt a => rcDupAddr h a
  | .intBig, .vInt _ => some h
  | _, _ => none

/-- Decrement refcount on a live leaf/BigInt cell at address `a` (non-recursive). -/
def rcDropSimpleAddr (h : RcHeap) (a : Addr) : Option RcHeap :=
  match h.get? a with
  | some cell =>
    if cell.live && 0 < cell.rc then
      let rc' := cell.rc - 1
      some (h.set a { cell with rc := rc', live := decide (0 < rc'), drops := cell.drops + 1 })
    else none
  | none => none

/-- Drops owned slots of a tuple whose refcount just reached 0, indexed from `k`. -/
def dropTupleSlots (l : TupleLayout) : List Val → SlotIdx → RcHeap → Option RcHeap
  | [], _, h => some h
  | v :: vs, k, h =>
    let hNext? :=
      match l.slotKind k, v with
      | .plain, _ => some h
      | .rcPtr, .vPtr a => rcDropSimpleAddr h a
      | .intBig, .vBigInt a => rcDropSimpleAddr h a
      | .intBig, .vInt _ => some h
      | _, _ => none
    match hNext? with
    | some h1 => dropTupleSlots l vs (k + 1) h1
    | none => none

/-- Perceus `s1_rc_drop` / `s1_int_drop` on a runtime value.
    When a `.tuple` cell reaches `rc = 0`, all of its `.rcPtr` and `.intBig` owned slots
    are dropped recursively via `dropTupleSlots`. -/
def rcDropVal (h : RcHeap) (kind : SlotRcKind) (v : Val) : Option RcHeap :=
  match kind, v with
  | .plain, _ => some h
  | .intBig, .vInt _ => some h
  | .intBig, .vBigInt a => rcDropSimpleAddr h a
  | .rcPtr, .vPtr a =>
    match h.get? a with
    | some cell =>
      if cell.live && 0 < cell.rc then
        let rc' := cell.rc - 1
        let h1 := h.set a { cell with rc := rc', live := decide (0 < rc'), drops := cell.drops + 1 }
        if rc' == 0 then
          match cell.payload with
          | .tuple l slots => dropTupleSlots l slots 0 h1
          | _ => some h1
        else some h1
      else none
    | none => none
  | _, _ => none

/-! ### Part 1B: Perceus Accounting Preservation & Cancellation Lemmas -/

theorem storeSlot_balanced {h h' : RcHeap} {tupVal v : Val} {slot : SlotIdx}
    (hb : h.balanced) (hs : storeSlot h tupVal slot v = some h') :
    h'.balanced := by
  unfold storeSlot at hs
  cases tupVal with
  | vPtr a =>
    simp only at hs
    cases hget : h.get? a with
    | none => simp [hget] at hs
    | some cell =>
      simp only [hget] at hs
      by_cases hlive : (cell.live && (cell.rc == 1)) = true
      · simp only [hlive, ↓reduceIte] at hs
        cases hpay : cell.payload with
        | leaf _ => simp [hpay] at hs
        | bigInt _ => simp [hpay] at hs
        | tuple l slots =>
          simp only [hpay] at hs
          by_cases hlt : (decide (slot < l.numSlots) && decide (slot < slots.length)) = true
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at hs
            subst hs
            have hcell := hb a cell hget
            exact RcHeap.set_balanced h a _ hb hcell
          · simp [hlt] at hs
      · simp [hlive] at hs
  | _ => simp at hs

theorem rcDupAddr_balanced {h h' : RcHeap} {a : Addr}
    (hb : h.balanced) (hd : rcDupAddr h a = some h') :
    h'.balanced := by
  unfold rcDupAddr at hd
  cases hget : h.get? a with
  | none => simp [hget] at hd
  | some cell =>
    simp only [hget] at hd
    by_cases hlive : cell.live = true
    · simp only [hlive, ↓reduceIte, Option.some.injEq] at hd
      subst hd
      have hcell := hb a cell hget
      apply RcHeap.set_balanced h a _ hb
      constructor
      · dsimp only
        have h1 := hcell.1
        omega
      · simp
    · simp [hlive] at hd

theorem rcDupVal_balanced {h h' : RcHeap} {kind : SlotRcKind} {v : Val}
    (hb : h.balanced) (hd : rcDupVal h kind v = some h') :
    h'.balanced := by
  unfold rcDupVal at hd
  cases kind <;> cases v <;> simp only at hd
  all_goals
    try (cases hd; exact hb)
    try (exact rcDupAddr_balanced hb hd)
    try (simp at hd)

theorem rcDropSimpleAddr_balanced {h h' : RcHeap} {a : Addr}
    (hb : h.balanced) (hd : rcDropSimpleAddr h a = some h') :
    h'.balanced := by
  unfold rcDropSimpleAddr at hd
  cases hget : h.get? a with
  | none => simp [hget] at hd
  | some cell =>
    simp only [hget] at hd
    by_cases hcond : (cell.live && decide (0 < cell.rc)) = true
    · simp only [hcond, ↓reduceIte, Option.some.injEq] at hd
      subst hd
      have hcell := hb a cell hget
      have hpos : 0 < cell.rc := by
        simp at hcond
        exact hcond.2
      apply RcHeap.set_balanced h a _ hb
      constructor
      · dsimp only
        have h1 := hcell.1
        omega
      · rfl
    · simp [hcond] at hd

theorem dropTupleSlots_balanced {l : TupleLayout} :
    ∀ (vs : List Val) (k : SlotIdx) {h h' : RcHeap},
      h.balanced → dropTupleSlots l vs k h = some h' → h'.balanced
  | [], _, _, _, hb, hd => by
    simp [dropTupleSlots] at hd
    subst hd
    exact hb
  | v :: vs, k, h, h', hb, hd => by
    unfold dropTupleSlots at hd
    cases hkind : l.slotKind k <;> cases v <;> simp only [hkind] at hd
    all_goals
      try (exact dropTupleSlots_balanced vs (k + 1) hb hd)
      try (simp at hd)
    case rcPtr.vPtr a =>
      cases hstep : rcDropSimpleAddr h a with
      | none => simp [hstep] at hd
      | some h1 =>
        simp only [hstep] at hd
        exact dropTupleSlots_balanced vs (k + 1) (rcDropSimpleAddr_balanced hb hstep) hd
    case intBig.vBigInt a =>
      cases hstep : rcDropSimpleAddr h a with
      | none => simp [hstep] at hd
      | some h1 =>
        simp only [hstep] at hd
        exact dropTupleSlots_balanced vs (k + 1) (rcDropSimpleAddr_balanced hb hstep) hd

theorem rcDropVal_balanced {h h' : RcHeap} {kind : SlotRcKind} {v : Val}
    (hb : h.balanced) (hd : rcDropVal h kind v = some h') :
    h'.balanced := by
  unfold rcDropVal at hd
  cases kind <;> cases v <;> simp only at hd
  all_goals
    try (cases hd; exact hb)
    try (exact rcDropSimpleAddr_balanced hb hd)
    try (cases hd)
  case rcPtr.vPtr a =>
    cases hget : h.get? a with
    | none => simp [hget] at hd
    | some cell =>
      simp only [hget] at hd
      by_cases hcond : (cell.live && decide (0 < cell.rc)) = true
      · simp only [hcond, ↓reduceIte] at hd
        have hcell := hb a cell hget
        have hpos : 0 < cell.rc := by simp at hcond; exact hcond.2
        have hb1 : (h.set a { cell with
            rc := cell.rc - 1,
            live := decide (0 < cell.rc - 1),
            drops := cell.drops + 1 }).balanced := by
          apply RcHeap.set_balanced h a _ hb
          constructor
          · dsimp only; have h1 := hcell.1; omega
          · rfl
        by_cases hzero : (cell.rc - 1 == 0) = true
        · simp only [hzero, ↓reduceIte] at hd
          cases hpay : cell.payload with
          | leaf tag =>
            rw [hpay] at hd hb1
            simp only [Option.some.injEq] at hd
            subst hd; exact hb1
          | bigInt n =>
            rw [hpay] at hd hb1
            simp only [Option.some.injEq] at hd
            subst hd; exact hb1
          | tuple l slots =>
            rw [hpay] at hd hb1
            exact dropTupleSlots_balanced slots 0 hb1 hd
        · simp only [hzero, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hd
          subst hd
          exact hb1
      · simp [hcond] at hd

/-- Dup followed by drop on a live simple cell restores exact `rc`, `live`, `payload`, and `liveCount`. -/
theorem rcDup_rcDropSimple_rc_eq {h h1 h2 : RcHeap} {a : Addr} {cell : HeapCell}
    (hget : h.get? a = some cell)
    (hlive : cell.live = true)
    (hpos : 0 < cell.rc)
    (hdup : rcDupAddr h a = some h1)
    (hdrop : rcDropSimpleAddr h1 a = some h2) :
    (∀ b, b ≠ a → h2.get? b = h.get? b) ∧
    h2.get? a = some { cell with dups := cell.dups + 1, drops := cell.drops + 1 } ∧
    h2.liveCount = h.liveCount := by
  have ha : a < h.cells.length := by
    unfold RcHeap.get? at hget
    exact (List.getElem?_eq_some_iff.mp hget).1
  unfold rcDupAddr at hdup
  simp only [hget, hlive] at hdup
  simp only [↓reduceIte, Option.some.injEq] at hdup
  subst hdup
  have hget1 : (h.set a { cell with rc := cell.rc + 1, live := true, dups := cell.dups + 1 }).get? a =
      some { cell with rc := cell.rc + 1, live := true, dups := cell.dups + 1 } :=
    RcHeap.get?_set_self h a _ ha
  unfold rcDropSimpleAddr at hdrop
  rw [hget1] at hdrop
  have hpos1 : 0 < cell.rc + 1 := Nat.succ_pos _
  simp only [hpos1, decide_true, Bool.and_self, ↓reduceIte, Nat.add_sub_cancel, Option.some.injEq] at hdrop
  subst hdrop
  have hlive' : decide (0 < cell.rc) = cell.live := by
    simp [hpos, hlive]
  have hlen1 : a < (h.set a { cell with rc := cell.rc + 1, live := true, dups := cell.dups + 1 }).cells.length := by
    rw [RcHeap.set_length]; exact ha
  refine ⟨?_, ?_, ?_⟩
  · intro b hne
    rw [RcHeap.get?_set_ne _ a b _ hne, RcHeap.get?_set_ne h a b _ hne]
  · rw [RcHeap.get?_set_self _ a _ hlen1]
    simp [hlive']
  · have hlc1 := RcHeap.set_liveCount h a cell
      { cell with rc := cell.rc + 1, live := true, dups := cell.dups + 1 } hget
    have hlc2 := RcHeap.set_liveCount
      (h.set a { cell with rc := cell.rc + 1, live := true, dups := cell.dups + 1 })
      a
      { cell with rc := cell.rc + 1, live := true, dups := cell.dups + 1 }
      { cell with rc := cell.rc, live := decide (0 < cell.rc), dups := cell.dups + 1, drops := cell.drops + 1 }
      hget1
    simp only [hlive, decide_eq_true hpos, ↓reduceIte] at hlc1 hlc2 ⊢
    omega

/-! ============================================================================
    Part 2: Multi-Block CFG SSA IR with Block Parameters & Operational Semantics
    ============================================================================ -/

/-- Low-ZIR instruction set for multi-block records/tuples, arithmetic, and Perceus RC. -/
inductive Instr where
  | constI64 (dst : Reg) (n : Int)
  | constF64 (dst : Reg) (bits : Nat)
  | addI64 (dst a b : Reg)
  | subI64 (dst a b : Reg)
  | cmpLt (dst a b : Reg)
  | copyReg (dst src : Reg)
  | allocLeaf (dst : Reg) (tag : Int)
  | allocBigInt (dst : Reg) (n : Int)
  | tupleAlloc (dst : Reg) (layout : TupleLayout)
  | tupleStore (tup : Reg) (slot : SlotIdx) (val : Reg)
  | tupleLoad (dst : Reg) (tup : Reg) (slot : SlotIdx)
  | rcDup (r : Reg) (kind : SlotRcKind)
  | rcDrop (r : Reg) (kind : SlotRcKind)
  | escapeUse (r : Reg)
  deriving DecidableEq, Repr

/-- Parallel edge argument passing `(dst, src)` for target block's `block_param`. -/
structure PhiArg where
  dst : Reg
  src : Reg
  deriving DecidableEq, Repr

/-- Basic block terminator. -/
inductive Term where
  | ret (r : Reg)
  | jmp (target : BlockId) (args : List PhiArg)
  | br (cond : Reg) (thenBlk : BlockId) (thenArgs : List PhiArg)
       (elseBlk : BlockId) (elseArgs : List PhiArg)
  deriving DecidableEq, Repr

/-- Basic block in a Low-ZIR CFG function. -/
structure BasicBlock where
  params : List Reg
  instrs : List Instr
  term : Term
  deriving DecidableEq, Repr

/-- Multi-block CFG function with `@cryptosafe` flag. -/
structure CfgFunc where
  blocks : List BasicBlock
  entry : BlockId
  cryptosafe : Bool
  deriving DecidableEq, Repr

/-- Total register file mapping register IDs to runtime values. -/
abbrev RegFile := Reg → Val

/-- Empty register file initialized to `0`. -/
def RegFile.empty : RegFile := fun _ => .vInt 0

/-- Update register `r` to `v`. -/
def RegFile.set (env : RegFile) (r : Reg) (v : Val) : RegFile :=
  fun x => if x == r then v else env x

theorem RegFile.set_self (env : RegFile) (r : Reg) (v : Val) :
    (env.set r v) r = v := by
  simp [RegFile.set]

theorem RegFile.set_ne (env : RegFile) (r x : Reg) (v : Val) (hne : x ≠ r) :
    (env.set r v) x = env x := by
  simp [RegFile.set, hne]

/-- Parallel phi-argument assignment: evaluates all `src` registers in `srcEnv`
    before writing to `dst` registers, matching SSA block-parameter semantics. -/
def applyPhiArgs (srcEnv : RegFile) : List PhiArg → RegFile → RegFile
  | [], dstEnv => dstEnv
  | arg :: rest, dstEnv =>
    applyPhiArgs srcEnv rest (dstEnv.set arg.dst (srcEnv arg.src))

theorem applyPhiArgs_not_mem (srcEnv dstEnv : RegFile) :
    ∀ (args : List PhiArg) (r : Reg),
      (∀ a ∈ args, a.dst ≠ r) →
      applyPhiArgs srcEnv args dstEnv r = dstEnv r
  | [], _, _ => rfl
  | arg :: rest, r, hnot => by
    unfold applyPhiArgs
    have h1 : r ≠ arg.dst := Ne.symm (hnot arg (List.mem_cons_self))
    have hrest : ∀ a ∈ rest, a.dst ≠ r := fun a ha => hnot a (List.mem_cons_of_mem _ ha)
    rw [applyPhiArgs_not_mem srcEnv (dstEnv.set arg.dst (srcEnv arg.src)) rest r hrest]
    exact RegFile.set_ne dstEnv arg.dst r (srcEnv arg.src) h1

/-- Execution state threaded through instructions and basic blocks. -/
structure ExecState where
  heap : RcHeap
  regs : RegFile
  obs : List Int
  rcOps : Nat
  allocs : Nat

/-- Final execution outcome of a CFG function. -/
inductive ExecResult where
  | returned (val : Val) (heap : RcHeap) (obs : List Int) (rcOps : Nat) (allocs : Nat)
  | stuck
  | outOfFuel
  deriving DecidableEq, Repr

/-- Single-instruction operational semantics. -/
def stepInstr (st : ExecState) : Instr → Option ExecState
  | .constI64 dst n =>
    some { st with regs := st.regs.set dst (.vInt n) }
  | .constF64 dst bits =>
    some { st with regs := st.regs.set dst (.vFloat bits) }
  | .addI64 dst a b =>
    match st.regs a, st.regs b with
    | .vInt x, .vInt y => some { st with regs := st.regs.set dst (.vInt (x + y)) }
    | _, _ => none
  | .subI64 dst a b =>
    match st.regs a, st.regs b with
    | .vInt x, .vInt y => some { st with regs := st.regs.set dst (.vInt (x - y)) }
    | _, _ => none
  | .cmpLt dst a b =>
    match st.regs a, st.regs b with
    | .vInt x, .vInt y =>
      some { st with regs := st.regs.set dst (.vInt (if x < y then 1 else 0)) }
    | _, _ => none
  | .copyReg dst src =>
    some { st with regs := st.regs.set dst (st.regs src) }
  | .allocLeaf dst tag =>
    let (h', v) := allocLeaf st.heap tag
    some { st with heap := h', regs := st.regs.set dst v, allocs := st.allocs + 1 }
  | .allocBigInt dst n =>
    let (h', v) := allocBigInt st.heap n
    some { st with heap := h', regs := st.regs.set dst v, allocs := st.allocs + 1 }
  | .tupleAlloc dst layout =>
    let (h', v) := allocTuple st.heap layout
    some { st with heap := h', regs := st.regs.set dst v, allocs := st.allocs + 1 }
  | .tupleStore tup slot val =>
    match storeSlot st.heap (st.regs tup) slot (st.regs val) with
    | some h' => some { st with heap := h' }
    | none => none
  | .tupleLoad dst tup slot =>
    match loadSlot st.heap (st.regs tup) slot with
    | some v => some { st with regs := st.regs.set dst v }
    | none => none
  | .rcDup r kind =>
    match rcDupVal st.heap kind (st.regs r) with
    | some h' => some { st with heap := h', rcOps := st.rcOps + 1 }
    | none => none
  | .rcDrop r kind =>
    match rcDropVal st.heap kind (st.regs r) with
    | some h' => some { st with heap := h', rcOps := st.rcOps + 1 }
    | none => none
  | .escapeUse r =>
    match st.regs r with
    | .vInt n => some { st with obs := st.obs ++ [n] }
    | .vFloat bits => some { st with obs := st.obs ++ [Int.ofNat bits] }
    | .vPtr a =>
      match st.heap.get? a with
      | some cell =>
        if cell.live then
          match cell.payload with
          | .leaf tag => some { st with obs := st.obs ++ [tag] }
          | .bigInt n => some { st with obs := st.obs ++ [n] }
          | .tuple l _ => some { st with obs := st.obs ++ [Int.ofNat l.numSlots] }
        else none
      | none => none
    | .vBigInt a =>
      match st.heap.get? a with
      | some cell =>
        if cell.live then
          match cell.payload with
          | .bigInt n => some { st with obs := st.obs ++ [n] }
          | _ => none
        else none
      | none => none

/-- Execute a list of instructions sequentially. -/
def execInstrs (st : ExecState) : List Instr → Option ExecState
  | [] => some st
  | i :: is =>
    match stepInstr st i with
    | some st1 => execInstrs st1 is
    | none => none

theorem execInstrs_append (st : ExecState) (is1 is2 : List Instr) :
    execInstrs st (is1 ++ is2) =
      match execInstrs st is1 with
      | some st1 => execInstrs st1 is2
      | none => none := by
  induction is1 generalizing st with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, execInstrs]
    cases hstep : stepInstr st i with
    | none => rfl
    | some st1 => exact ih st1

/-- Fuel-indexed multi-block CFG operational semantics. -/
def execCfg (fn : CfgFunc) : Nat → BlockId → ExecState → ExecResult
  | 0, _, _ => .outOfFuel
  | fuel + 1, blkId, st =>
    match fn.blocks[blkId]? with
    | none => .stuck
    | some blk =>
      match execInstrs st blk.instrs with
      | none => .stuck
      | some st1 =>
        match blk.term with
        | .ret r => .returned (st1.regs r) st1.heap st1.obs st1.rcOps st1.allocs
        | .jmp tgt args =>
          let regs' := applyPhiArgs st1.regs args st1.regs
          execCfg fn fuel tgt { st1 with regs := regs' }
        | .br cond tBlk tArgs eBlk eArgs =>
          match st1.regs cond with
          | .vInt c =>
            if c != 0 then
              let regs' := applyPhiArgs st1.regs tArgs st1.regs
              execCfg fn fuel tBlk { st1 with regs := regs' }
            else
              let regs' := applyPhiArgs st1.regs eArgs st1.regs
              execCfg fn fuel eBlk { st1 with regs := regs' }
          | _ => .stuck

/-! ### Part 2B: Operational Preservation & Fuel Monotonicity Lemmas -/

theorem stepInstr_preserves_balanced {st st' : ExecState} {i : Instr}
    (hb : st.heap.balanced) (hs : stepInstr st i = some st') :
    st'.heap.balanced := by
  cases i <;> simp only [stepInstr] at hs
  all_goals
    try (cases hs; exact hb)
  case addI64 dst a b =>
    cases ha : st.regs a <;> cases hbr : st.regs b <;> simp [ha, hbr] at hs
    subst hs; exact hb
  case subI64 dst a b =>
    cases ha : st.regs a <;> cases hbr : st.regs b <;> simp [ha, hbr] at hs
    subst hs; exact hb
  case cmpLt dst a b =>
    cases ha : st.regs a <;> cases hbr : st.regs b <;> simp [ha, hbr] at hs
    subst hs; exact hb
  case allocLeaf dst tag =>
    cases hs; exact RcHeap.alloc_balanced st.heap (.leaf tag) hb
  case allocBigInt dst n =>
    cases hs; exact RcHeap.alloc_balanced st.heap (.bigInt n) hb
  case tupleAlloc dst layout =>
    cases hs; exact RcHeap.alloc_balanced st.heap (.tuple layout layout.initSlots) hb
  case tupleStore tup slot val =>
    cases hst : storeSlot st.heap (st.regs tup) slot (st.regs val) with
    | none => simp [hst] at hs
    | some h' =>
      simp only [hst, Option.some.injEq] at hs
      subst hs
      exact storeSlot_balanced hb hst
  case tupleLoad dst tup slot =>
    cases hld : loadSlot st.heap (st.regs tup) slot with
    | none => simp [hld] at hs
    | some v =>
      simp only [hld, Option.some.injEq] at hs
      subst hs
      exact hb
  case rcDup r kind =>
    cases hdp : rcDupVal st.heap kind (st.regs r) with
    | none => simp [hdp] at hs
    | some h' =>
      simp only [hdp, Option.some.injEq] at hs
      subst hs
      exact rcDupVal_balanced hb hdp
  case rcDrop r kind =>
    cases hdr : rcDropVal st.heap kind (st.regs r) with
    | none => simp [hdr] at hs
    | some h' =>
      simp only [hdr, Option.some.injEq] at hs
      subst hs
      exact rcDropVal_balanced hb hdr
  case escapeUse r =>
    cases hr : st.regs r with
    | vInt n => simp [hr] at hs; subst hs; exact hb
    | vFloat bits => simp [hr] at hs; subst hs; exact hb
    | vPtr a =>
      simp only [hr] at hs
      cases hget : st.heap.get? a with
      | none => simp [hget] at hs
      | some cell =>
        simp only [hget] at hs
        by_cases hlive : cell.live = true
        · simp only [hlive, ↓reduceIte] at hs
          cases hpay : cell.payload <;> simp [hpay] at hs <;> subst hs <;> exact hb
        · simp [hlive] at hs
    | vBigInt a =>
      simp only [hr] at hs
      cases hget : st.heap.get? a with
      | none => simp [hget] at hs
      | some cell =>
        simp only [hget] at hs
        by_cases hlive : cell.live = true
        · simp only [hlive, ↓reduceIte] at hs
          cases hpay : cell.payload <;> simp [hpay] at hs
          subst hs; exact hb
        · simp [hlive] at hs

theorem execInstrs_preserves_balanced {st st' : ExecState} {is : List Instr}
    (hb : st.heap.balanced) (he : execInstrs st is = some st') :
    st'.heap.balanced := by
  induction is generalizing st with
  | nil =>
    simp [execInstrs] at he
    subst he
    exact hb
  | cons i rest ih =>
    unfold execInstrs at he
    cases hstep : stepInstr st i with
    | none => simp [hstep] at he
    | some st1 =>
      simp only [hstep] at he
      exact ih (stepInstr_preserves_balanced hb hstep) he

theorem execCfg_preserves_balanced (fn : CfgFunc) :
    ∀ (fuel : Nat) (blkId : BlockId) (st : ExecState)
      (v : Val) (h' : RcHeap) (obs : List Int) (rcOps allocs : Nat),
      st.heap.balanced →
      execCfg fn fuel blkId st = .returned v h' obs rcOps allocs →
      h'.balanced
  | 0, _, _, _, _, _, _, _, _, he => by simp [execCfg] at he
  | fuel + 1, blkId, st, v, h', obs, rcOps, allocs, hb, he => by
    unfold execCfg at he
    cases hblk : fn.blocks[blkId]? with
    | none => simp [hblk] at he
    | some blk =>
      simp only [hblk] at he
      cases hins : execInstrs st blk.instrs with
      | none => simp [hins] at he
      | some st1 =>
        simp only [hins] at he
        have hb1 := execInstrs_preserves_balanced hb hins
        cases hterm : blk.term with
        | ret r =>
          simp only [hterm, ExecResult.returned.injEq] at he
          rcases he with ⟨_, rfl, _, _, _⟩
          exact hb1
        | jmp tgt args =>
          simp only [hterm] at he
          exact execCfg_preserves_balanced fn fuel tgt
            { st1 with regs := applyPhiArgs st1.regs args st1.regs } v h' obs rcOps allocs hb1 he
        | br cond tBlk tArgs eBlk eArgs =>
          simp only [hterm] at he
          cases hc : st1.regs cond with
          | vInt c =>
            simp only [hc] at he
            by_cases hnz : (c != 0) = true
            · simp only [hnz, ↓reduceIte] at he
              exact execCfg_preserves_balanced fn fuel tBlk
                { st1 with regs := applyPhiArgs st1.regs tArgs st1.regs } v h' obs rcOps allocs hb1 he
            · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at he
              exact execCfg_preserves_balanced fn fuel eBlk
                { st1 with regs := applyPhiArgs st1.regs eArgs st1.regs } v h' obs rcOps allocs hb1 he
          | _ => simp [hc] at he

theorem execCfg_fuel_mono (fn : CfgFunc) :
    ∀ (fuel fuel' : Nat) (blkId : BlockId) (st : ExecState)
      (v : Val) (h' : RcHeap) (obs : List Int) (rcOps allocs : Nat),
      fuel ≤ fuel' →
      execCfg fn fuel blkId st = .returned v h' obs rcOps allocs →
      execCfg fn fuel' blkId st = .returned v h' obs rcOps allocs
  | 0, _, _, _, _, _, _, _, _, _, he => by simp [execCfg] at he
  | fuel + 1, 0, _, _, _, _, _, _, _, hle, _ => by omega
  | fuel + 1, fuel' + 1, blkId, st, v, h', obs, rcOps, allocs, hle, he => by
    have hle' : fuel ≤ fuel' := Nat.le_of_succ_le_succ hle
    unfold execCfg at he ⊢
    cases hblk : fn.blocks[blkId]? with
    | none => simp [hblk] at he
    | some blk =>
      simp only [hblk] at he ⊢
      cases hins : execInstrs st blk.instrs with
      | none => simp [hins] at he
      | some st1 =>
        simp only [hins] at he ⊢
        cases hterm : blk.term with
        | ret r =>
          simp only [hterm] at he ⊢
          exact he
        | jmp tgt args =>
          simp only [hterm] at he ⊢
          exact execCfg_fuel_mono fn fuel fuel' tgt _ v h' obs rcOps allocs hle' he
        | br cond tBlk tArgs eBlk eArgs =>
          simp only [hterm] at he ⊢
          cases hc : st1.regs cond with
          | vInt c =>
            simp only [hc] at he ⊢
            by_cases hnz : (c != 0) = true
            · simp only [hnz, ↓reduceIte] at he ⊢
              exact execCfg_fuel_mono fn fuel fuel' tBlk _ v h' obs rcOps allocs hle' he
            · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at he ⊢
              exact execCfg_fuel_mono fn fuel fuel' eBlk _ v h' obs rcOps allocs hle' he
          | _ => simp [hc] at he


/-! ============================================================================
    Part 3: Heap & Value Bisimulation (`HeapSim`) with Eliminated Aggregate Tracking
    ============================================================================ -/

/-- Address correspondence between an unoptimized heap `h1` and an SROA-transformed
    heap `h2`. Eliminated non-escaping tuple addresses in `h1` satisfy `elim a = true`;
    all other addresses correspond bijectively via `fwd` and `bwd`. -/
structure AddrCorr where
  elim : Addr → Bool
  fwd  : Addr → Addr
  bwd  : Addr → Addr

/-- Identity address correspondence (no eliminated addresses). -/
def AddrCorr.id : AddrCorr :=
  { elim := fun _ => false, fwd := fun a => a, bwd := fun b => b }

/-- Extend `corr` when both `h1` and `h2` allocate a non-eliminated cell at `a1` and `a2`. -/
def AddrCorr.extendPair (corr : AddrCorr) (a1 a2 : Addr) : AddrCorr :=
  { elim := fun a => if a == a1 then false else corr.elim a
  , fwd  := fun a => if a == a1 then a2 else corr.fwd a
  , bwd  := fun b => if b == a2 then a1 else corr.bwd b }

/-- Extend `corr` when only `h1` allocates an eliminated SROA tuple cell at `a1`. -/
def AddrCorr.extendElim (corr : AddrCorr) (a1 : Addr) : AddrCorr :=
  { elim := fun a => if a == a1 then true else corr.elim a
  , fwd  := corr.fwd
  , bwd  := corr.bwd }

/-- Observable cell equivalence modulo address correspondence `fwd`:
    identical refcount, identical liveness, and mapped payload (while allowing
    elided balanced dup/drop pairs). -/
def CellObsEq (fwd : Addr → Addr) (c1 c2 : HeapCell) : Prop :=
  c1.rc = c2.rc ∧ c1.live = c2.live ∧ c1.payload.mapAddr fwd = c2.payload

/-- Observable value equivalence modulo `fwd`. -/
def ValSim (fwd : Addr → Addr) (v1 v2 : Val) : Prop :=
  v1.mapAddr fwd = v2

/-- All heap addresses inside `v` are strictly bounded by `bound` and non-eliminated. -/
def ValWellScoped (corr : AddrCorr) (bound : Nat) : Val → Prop
  | .vInt _ => True
  | .vFloat _ => True
  | .vPtr a => a < bound ∧ corr.elim a = false
  | .vBigInt a => a < bound ∧ corr.elim a = false

/-- All heap addresses inside a payload are bounded by `bound` and non-eliminated. -/
def PayloadWellScoped (corr : AddrCorr) (bound : Nat) : HeapPayload → Prop
  | .leaf _ => True
  | .bigInt _ => True
  | .tuple _ slots => ∀ v ∈ slots, ValWellScoped corr bound v

/-- Quiescent heap bisimulation: every eliminated tuple in `h1` is already dead
    (`rc = 0, live = false`), every non-eliminated cell in `h1` matches its unique
    counterpart in `h2` (`CellObsEq`), both heaps are Perceus-balanced, and they
    have the exact same `liveCount` (zero Perceus refcount leaks). -/
structure HeapSim (corr : AddrCorr) (h1 h2 : RcHeap) : Prop where
  bal1 : h1.balanced
  bal2 : h2.balanced
  liveCount_eq : h1.liveCount = h2.liveCount
  fwd_ok : ∀ a c1, h1.get? a = some c1 →
    if corr.elim a then
      c1.rc = 0 ∧ c1.live = false
    else
      corr.fwd a < h2.cells.length ∧
      corr.bwd (corr.fwd a) = a ∧
      PayloadWellScoped corr h1.cells.length c1.payload ∧
      ∃ c2, h2.get? (corr.fwd a) = some c2 ∧ CellObsEq corr.fwd c1 c2
  bwd_ok : ∀ b, b < h2.cells.length →
    corr.bwd b < h1.cells.length ∧
    corr.elim (corr.bwd b) = false ∧
    corr.fwd (corr.bwd b) = b

/-- Active-tuple heap bisimulation: identical to `HeapSim`, except a single
    currently live eliminated tuple at address `bp` in `h1` has `rc = 1, live = true`,
    `payload = .tuple layout slots`, and `h1.liveCount = h2.liveCount + 1`. -/
structure HeapSimActive (corr : AddrCorr) (bp : Addr) (layout : TupleLayout)
    (slots : List Val) (h1 h2 : RcHeap) : Prop where
  bal1 : h1.balanced
  bal2 : h2.balanced
  bp_elim : corr.elim bp = true
  bp_cell : ∃ cbp, h1.get? bp = some cbp ∧
    cbp.rc = 1 ∧ cbp.live = true ∧ cbp.payload = .tuple layout slots
  liveCount_rel : h1.liveCount = h2.liveCount + 1
  fwd_ok : ∀ a c1, h1.get? a = some c1 → a ≠ bp →
    if corr.elim a then
      c1.rc = 0 ∧ c1.live = false
    else
      corr.fwd a < h2.cells.length ∧
      corr.bwd (corr.fwd a) = a ∧
      PayloadWellScoped corr h1.cells.length c1.payload ∧
      ∃ c2, h2.get? (corr.fwd a) = some c2 ∧ CellObsEq corr.fwd c1 c2
  bwd_ok : ∀ b, b < h2.cells.length →
    corr.bwd b < h1.cells.length ∧
    corr.elim (corr.bwd b) = false ∧
    corr.fwd (corr.bwd b) = b

theorem ValWellScoped.mono_extendElim {corr : AddrCorr} {bound : Nat} {v : Val}
    (hws : ValWellScoped corr bound v) :
    ValWellScoped (corr.extendElim bound) (bound + 1) v := by
  cases v with
  | vInt _ => trivial
  | vFloat _ => trivial
  | vPtr a =>
    rcases hws with ⟨hlt, hel⟩
    have hne : a ≠ bound := Nat.ne_of_lt hlt
    exact ⟨Nat.lt_succ_of_lt hlt, by simp [AddrCorr.extendElim, hne, hel]⟩
  | vBigInt a =>
    rcases hws with ⟨hlt, hel⟩
    have hne : a ≠ bound := Nat.ne_of_lt hlt
    exact ⟨Nat.lt_succ_of_lt hlt, by simp [AddrCorr.extendElim, hne, hel]⟩

theorem PayloadWellScoped.mono_extendElim {corr : AddrCorr} {bound : Nat} {p : HeapPayload}
    (hws : PayloadWellScoped corr bound p) :
    PayloadWellScoped (corr.extendElim bound) (bound + 1) p := by
  cases p with
  | leaf _ => trivial
  | bigInt _ => trivial
  | tuple l slots =>
    intro v hv
    exact (hws v hv).mono_extendElim

theorem ValWellScoped.mapAddr_extendPair {corr : AddrCorr} {a1 a2 : Addr} {v : Val}
    (hws : ValWellScoped corr a1 v) :
    v.mapAddr (corr.extendPair a1 a2).fwd = v.mapAddr corr.fwd := by
  cases v with
  | vInt _ => rfl
  | vFloat _ => rfl
  | vPtr a =>
    have hne : a ≠ a1 := Nat.ne_of_lt hws.1
    simp [Val.mapAddr, AddrCorr.extendPair, hne]
  | vBigInt a =>
    have hne : a ≠ a1 := Nat.ne_of_lt hws.1
    simp [Val.mapAddr, AddrCorr.extendPair, hne]

theorem PayloadWellScoped.mapAddr_extendPair {corr : AddrCorr} {a1 a2 : Addr} {p : HeapPayload}
    (hws : PayloadWellScoped corr a1 p) :
    p.mapAddr (corr.extendPair a1 a2).fwd = p.mapAddr corr.fwd := by
  cases p with
  | leaf _ => rfl
  | bigInt _ => rfl
  | tuple l slots =>
    simp only [HeapPayload.mapAddr, HeapPayload.tuple.injEq, true_and]
    apply List.map_congr_left
    intro v hv
    exact (hws v hv).mapAddr_extendPair

theorem ValWellScoped.mono_extendPair {corr : AddrCorr} {a1 a2 : Addr} {v : Val}
    (hws : ValWellScoped corr a1 v) :
    ValWellScoped (corr.extendPair a1 a2) (a1 + 1) v := by
  cases v with
  | vInt _ => trivial
  | vFloat _ => trivial
  | vPtr a =>
    have hne : a ≠ a1 := Nat.ne_of_lt hws.1
    exact ⟨Nat.lt_succ_of_lt hws.1, by simp [AddrCorr.extendPair, hne, hws.2]⟩
  | vBigInt a =>
    have hne : a ≠ a1 := Nat.ne_of_lt hws.1
    exact ⟨Nat.lt_succ_of_lt hws.1, by simp [AddrCorr.extendPair, hne, hws.2]⟩

theorem PayloadWellScoped.mono_extendPair {corr : AddrCorr} {a1 a2 : Addr} {p : HeapPayload}
    (hws : PayloadWellScoped corr a1 p) :
    PayloadWellScoped (corr.extendPair a1 a2) (a1 + 1) p := by
  cases p with
  | leaf _ => trivial
  | bigInt _ => trivial
  | tuple l slots =>
    intro v hv
    exact (hws v hv).mono_extendPair

/-- Reflexivity of `HeapSim` for any balanced, well-scoped heap. -/
theorem HeapSim.refl (h : RcHeap) (hb : h.balanced)
    (hws : ∀ a c, h.get? a = some c → PayloadWellScoped AddrCorr.id h.cells.length c.payload) :
    HeapSim AddrCorr.id h h := by
  refine ⟨hb, hb, rfl, ?_, ?_⟩
  · intro a c hget
    simp only [AddrCorr.id, Bool.false_eq_true, ↓reduceIte]
    have ha : a < h.cells.length := (List.getElem?_eq_some_iff.mp hget).1
    refine ⟨ha, trivial, hws a c hget, c, hget, rfl, rfl, ?_⟩
    cases c.payload with
    | leaf _ => rfl
    | bigInt _ => rfl
    | tuple l slots =>
      simp only [HeapPayload.mapAddr, HeapPayload.tuple.injEq, true_and]
      have hid : Val.mapAddr (fun a => a) = id := by
        funext v; exact Val.mapAddr_id v
      rw [hid, List.map_id]
  · intro b hb'
    exact ⟨hb', rfl, rfl⟩

/-- Lockstep allocation of a leaf or BigInt preserves `HeapSim`. -/
theorem HeapSim.alloc_simple {corr : AddrCorr} {h1 h2 : RcHeap} {p : HeapPayload}
    (hsim : HeapSim corr h1 h2)
    (hp_simple : p.mapAddr corr.fwd = p ∧ PayloadWellScoped corr h1.cells.length p) :
    let r1 := h1.alloc p
    let r2 := h2.alloc p
    HeapSim (corr.extendPair r1.2 r2.2) r1.1 r2.1 := by
  dsimp only
  let a1 := h1.cells.length
  let a2 := h2.cells.length
  let corr' := corr.extendPair a1 a2
  change HeapSim corr' (h1.alloc p).1 (h2.alloc p).1
  refine ⟨RcHeap.alloc_balanced h1 p hsim.bal1,
          RcHeap.alloc_balanced h2 p hsim.bal2,
          ?_, ?_, ?_⟩
  · rw [RcHeap.alloc_liveCount, RcHeap.alloc_liveCount, hsim.liveCount_eq]
  · intro a c1 hget
    by_cases ha : a < a1
    · have hget_old : h1.get? a = some c1 := by
        rw [RcHeap.alloc_get?_old h1 p a ha] at hget; exact hget
      have hne1 : a ≠ a1 := Nat.ne_of_lt ha
      have helim : corr'.elim a = corr.elim a := by simp [corr', AddrCorr.extendPair, hne1]
      rw [helim]
      have hf := hsim.fwd_ok a c1 hget_old
      cases he : corr.elim a
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at hf ⊢
        rcases hf with ⟨hlt2, hbwd, hws, c2, hget2, hrc, hlive, hpay⟩
        have hne2 : corr.fwd a ≠ a2 := Nat.ne_of_lt hlt2
        have hfwd : corr'.fwd a = corr.fwd a := by simp [corr', AddrCorr.extendPair, hne1]
        have hbwd' : corr'.bwd (corr'.fwd a) = a := by
          rw [hfwd]; simp [corr', AddrCorr.extendPair, hne2, hbwd]
        refine ⟨?_, hbwd', ?_, c2, ?_, hrc, hlive, ?_⟩
        · rw [hfwd]; simp only [RcHeap.alloc, List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt hlt2
        · simp only [RcHeap.alloc, List.length_append, List.length_singleton]
          exact hws.mono_extendPair
        · rw [hfwd, RcHeap.alloc_get?_old h2 p (corr.fwd a) hlt2]; exact hget2
        · rw [show corr'.fwd = (corr.extendPair a1 a2).fwd from rfl]
          rw [hws.mapAddr_extendPair]; exact hpay
      · simp only [he, ↓reduceIte] at hf ⊢
        exact hf
    · have hlen : a < a1 + 1 := by
        have := (List.getElem?_eq_some_iff.mp hget).1
        simp [RcHeap.alloc] at this
        exact this
      have heq : a = a1 := Nat.eq_of_le_of_lt_succ (Nat.le_of_not_lt ha) hlen
      subst heq
      have hnew := RcHeap.alloc_get?_new h1 p
      dsimp only [RcHeap.alloc] at hnew hget
      rw [hnew] at hget
      cases hget
      simp only [corr', AddrCorr.extendPair, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
      refine ⟨?_, ?_, ?_,
              { rc := 1, live := true, dups := 0, drops := 0, payload := p },
              ?_, rfl, rfl, ?_⟩
      · simp [RcHeap.alloc, a2]
      · simp
      · simp only [RcHeap.alloc, List.length_append, List.length_singleton]
        exact hp_simple.2.mono_extendPair
      · exact RcHeap.alloc_get?_new h2 p
      · dsimp only
        have hmap := hp_simple.2.mapAddr_extendPair (a2 := a2)
        dsimp only [AddrCorr.extendPair] at hmap
        rw [hmap, hp_simple.1]
  · intro b hb
    simp only [RcHeap.alloc, List.length_append, List.length_singleton] at hb ⊢
    by_cases hlt : b < a2
    · have hne2 : b ≠ a2 := Nat.ne_of_lt hlt
      have hb' := hsim.bwd_ok b hlt
      have hne1 : corr.bwd b ≠ a1 := Nat.ne_of_lt hb'.1
      refine ⟨?_, ?_, ?_⟩
      · simp [corr', AddrCorr.extendPair, hne2]; exact Nat.lt_succ_of_lt hb'.1
      · simp [corr', AddrCorr.extendPair, hne2, hne1, hb'.2.1]
      · simp [corr', AddrCorr.extendPair, hne2, hne1, hb'.2.2]
    · have heq : b = a2 := by
        have hlt' : ¬ b < h2.cells.length := hlt
        dsimp only [a2]
        omega
      subst heq
      simp [corr', AddrCorr.extendPair, a1]

/-- Allocating a non-escaping SROA tuple in `h1` (while doing nothing in `h2`)
    transitions from quiescent `HeapSim` to `HeapSimActive`. -/
theorem HeapSim.alloc_elim_tuple {corr : AddrCorr} {h1 h2 : RcHeap}
    (hsim : HeapSim corr h1 h2) (layout : TupleLayout) :
    let r1 := h1.alloc (.tuple layout layout.initSlots)
    HeapSimActive (corr.extendElim r1.2) r1.2 layout layout.initSlots r1.1 h2 := by
  dsimp only
  let bp := h1.cells.length
  let corr' := corr.extendElim bp
  change HeapSimActive corr' bp layout layout.initSlots (h1.alloc (.tuple layout layout.initSlots)).1 h2
  refine ⟨RcHeap.alloc_balanced h1 _ hsim.bal1,
          hsim.bal2,
          by simp [corr', AddrCorr.extendElim],
          ⟨{ rc := 1, live := true, dups := 0, drops := 0,
             payload := .tuple layout layout.initSlots },
           RcHeap.alloc_get?_new h1 _, rfl, rfl, rfl⟩,
          ?_, ?_, ?_⟩
  · rw [RcHeap.alloc_liveCount, hsim.liveCount_eq]
  · intro a c1 hget hne
    have hlt : a < bp := by
      have hlen : a < h1.cells.length + 1 := by
        have h := (List.getElem?_eq_some_iff.mp hget).1
        simp [RcHeap.alloc] at h
        exact h
      exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlen) hne
    have hget_old : h1.get? a = some c1 := by
      rw [RcHeap.alloc_get?_old h1 _ a hlt] at hget; exact hget
    have helim : corr'.elim a = corr.elim a := by simp [corr', AddrCorr.extendElim, hne]
    rw [helim]
    have hf := hsim.fwd_ok a c1 hget_old
    cases he : corr.elim a
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at hf ⊢
      rcases hf with ⟨hlt2, hbwd, hws, c2, hget2, hobs⟩
      refine ⟨hlt2, hbwd, ?_, c2, hget2, hobs⟩
      simp only [RcHeap.alloc, List.length_append, List.length_singleton]
      exact hws.mono_extendElim
    · simp only [he, ↓reduceIte] at hf ⊢
      exact hf
  · intro b hb
    have hb' := hsim.bwd_ok b hb
    have hne : corr.bwd b ≠ bp := Nat.ne_of_lt hb'.1
    refine ⟨?_, ?_, hb'.2.2⟩
    · simp only [RcHeap.alloc, List.length_append, List.length_singleton]
      exact Nat.lt_succ_of_lt hb'.1
    · simp [corr', AddrCorr.extendElim, hne, hb'.2.1]

/-- Storing into the active eliminated tuple at `bp` in `h1` preserves `HeapSimActive`
    with updated slot list `slots.set slot v`. -/
theorem HeapSimActive.store_elim_tuple {corr : AddrCorr} {bp : Addr} {layout : TupleLayout}
    {slots : List Val} {h1 h2 : RcHeap} {slot : SlotIdx} {v : Val}
    (hact : HeapSimActive corr bp layout slots h1 h2)
    (hslot1 : slot < layout.numSlots) (hslot2 : slot < slots.length) :
    ∃ h1', storeSlot h1 (.vPtr bp) slot v = some h1' ∧
      HeapSimActive corr bp layout (slots.set slot v) h1' h2 := by
  rcases hact.bp_cell with ⟨cbp, hget, hrc, hlive, hpay⟩
  have hbp_lt : bp < h1.cells.length := (List.getElem?_eq_some_iff.mp hget).1
  let cbp' : HeapCell := { cbp with payload := .tuple layout (slots.set slot v) }
  let h1' := h1.set bp cbp'
  have hstore : storeSlot h1 (.vPtr bp) slot v = some h1' := by
    unfold storeSlot
    simp [hget, hlive, hrc, hpay, hslot1, hslot2, h1', cbp']
  refine ⟨h1', hstore, ?_⟩
  refine ⟨storeSlot_balanced hact.bal1 hstore, hact.bal2, hact.bp_elim,
          ⟨cbp', RcHeap.get?_set_self h1 bp cbp' hbp_lt, hrc, hlive, rfl⟩,
          ?_, ?_, ?_⟩
  · have hlc := RcHeap.set_liveCount h1 bp cbp cbp' hget
    have hlive' : cbp'.live = true := hlive
    have hrel := hact.liveCount_rel
    simp only [hlive, hlive', ↓reduceIte] at hlc
    change h1'.liveCount = h2.liveCount + 1
    dsimp only [h1']
    omega
  · intro a c1 hget1 hne
    rw [RcHeap.get?_set_ne h1 bp a cbp' hne] at hget1
    have hf := hact.fwd_ok a c1 hget1 hne
    cases he : corr.elim a
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at hf ⊢
      rcases hf with ⟨hlt2, hbwd, hws, c2, hget2, hobs⟩
      refine ⟨hlt2, hbwd, ?_, c2, hget2, hobs⟩
      rw [RcHeap.set_length]; exact hws
    · simp only [he, ↓reduceIte] at hf ⊢
      exact hf
  · intro b hb
    have hb' := hact.bwd_ok b hb
    rw [RcHeap.set_length]
    exact hb'

/-- Loading slot `slot` from the active eliminated tuple at `bp` returns `slots[slot]?`. -/
theorem HeapSimActive.load_elim_tuple {corr : AddrCorr} {bp : Addr} {layout : TupleLayout}
    {slots : List Val} {h1 h2 : RcHeap} {slot : SlotIdx}
    (hact : HeapSimActive corr bp layout slots h1 h2)
    (hslot : slot < layout.numSlots) :
    loadSlot h1 (.vPtr bp) slot = slots[slot]? := by
  rcases hact.bp_cell with ⟨cbp, hget, _, hlive, hpay⟩
  unfold loadSlot
  simp [hget, hlive, hpay, hslot]

/-- Dropping the active eliminated tuple cell itself (decrementing its `rc` from `1` to `0`
    before dropping its slots) transitions `HeapSimActive` to quiescent `HeapSim`! -/
theorem HeapSimActive.kill_bp_cell {corr : AddrCorr} {bp : Addr} {layout : TupleLayout}
    {slots : List Val} {h1 h2 : RcHeap}
    (hact : HeapSimActive corr bp layout slots h1 h2) :
    ∃ cbp, h1.get? bp = some cbp ∧
      cbp.rc = 1 ∧ cbp.live = true ∧ cbp.payload = .tuple layout slots ∧
      HeapSim corr
        (h1.set bp { cbp with rc := 0, live := false, drops := cbp.drops + 1 }) h2 := by
  rcases hact.bp_cell with ⟨cbp, hget, hrc, hlive, hpay⟩
  have hbp_lt : bp < h1.cells.length := (List.getElem?_eq_some_iff.mp hget).1
  let cbp0 : HeapCell := { cbp with rc := 0, live := false, drops := cbp.drops + 1 }
  have hbal_cbp : cbp0.balanced := by
    have hcb := hact.bal1 bp cbp hget
    constructor
    · dsimp only [cbp0]; have h1 := hcb.1; omega
    · rfl
  refine ⟨cbp, hget, hrc, hlive, hpay, ?_⟩
  refine ⟨RcHeap.set_balanced h1 bp cbp0 hact.bal1 hbal_cbp, hact.bal2, ?_, ?_, ?_⟩
  · have hlc := RcHeap.set_liveCount h1 bp cbp cbp0 hget
    simp only [hlive, cbp0, Bool.false_eq_true, ↓reduceIte] at hlc
    have := hact.liveCount_rel
    omega
  · intro a c1 hget1
    by_cases ha : a = bp
    · subst ha
      rw [RcHeap.get?_set_self h1 a cbp0 hbp_lt] at hget1
      cases hget1
      simp [hact.bp_elim, cbp0]
    · rw [RcHeap.get?_set_ne h1 bp a cbp0 ha] at hget1
      have hf := hact.fwd_ok a c1 hget1 ha
      cases he : corr.elim a
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at hf ⊢
        rcases hf with ⟨hlt2, hbwd, hws, c2, hget2, hobs⟩
        refine ⟨hlt2, hbwd, ?_, c2, hget2, hobs⟩
        rw [RcHeap.set_length]; exact hws
      · simp only [he, ↓reduceIte] at hf ⊢
        exact hf
  · intro b hb
    have hb' := hact.bwd_ok b hb
    rw [RcHeap.set_length]
    exact hb'

/-- Lockstep `rcDupAddr` on corresponding live non-eliminated addresses preserves `HeapSim`. -/
theorem HeapSim.rcDupAddr_lockstep {corr : AddrCorr} {h1 h2 h1' : RcHeap} {a : Addr}
    (hsim : HeapSim corr h1 h2)
    (hnel : corr.elim a = false)
    (hdup1 : rcDupAddr h1 a = some h1') :
    ∃ h2', rcDupAddr h2 (corr.fwd a) = some h2' ∧ HeapSim corr h1' h2' := by
  unfold rcDupAddr at hdup1
  cases hget1 : h1.get? a with
  | none => simp [hget1] at hdup1
  | some c1 =>
    simp only [hget1] at hdup1
    by_cases hlive1 : c1.live = true
    · simp only [hlive1, ↓reduceIte, Option.some.injEq] at hdup1
      subst hdup1
      have ha1 : a < h1.cells.length := (List.getElem?_eq_some_iff.mp hget1).1
      have hf := hsim.fwd_ok a c1 hget1
      simp only [hnel, Bool.false_eq_true, ↓reduceIte] at hf
      rcases hf with ⟨hlt2, hbwd, hws, c2, hget2, hrc, hlive2, hpay⟩
      have hlive2' : c2.live = true := hlive2 ▸ hlive1
      let c1' : HeapCell := { c1 with rc := c1.rc + 1, live := true, dups := c1.dups + 1 }
      let c2' : HeapCell := { c2 with rc := c2.rc + 1, live := true, dups := c2.dups + 1 }
      have hdup2 : rcDupAddr h2 (corr.fwd a) = some (h2.set (corr.fwd a) c2') := by
        unfold rcDupAddr
        simp [hget2, hlive2', c2']
      refine ⟨h2.set (corr.fwd a) c2', hdup2, ?_⟩
      refine ⟨rcDupAddr_balanced (a := a) hsim.bal1 (by unfold rcDupAddr; simp [hget1, hlive1]),
              rcDupAddr_balanced hsim.bal2 hdup2,
              ?_, ?_, ?_⟩
      · have hlc1 := RcHeap.set_liveCount h1 a c1 c1' hget1
        have hlc2 := RcHeap.set_liveCount h2 (corr.fwd a) c2 c2' hget2
        simp only [hlive1, hlive2', c1', c2', ↓reduceIte] at hlc1 hlc2
        have heq_lc := hsim.liveCount_eq
        dsimp only [c1', c2'] at hlc1 hlc2 ⊢
        omega
      · intro x cx hgetx
        by_cases hxa : x = a
        · subst hxa
          rw [RcHeap.get?_set_self h1 x c1' ha1] at hgetx
          cases hgetx
          simp only [hnel, Bool.false_eq_true, ↓reduceIte]
          refine ⟨by rw [RcHeap.set_length]; exact hlt2, hbwd,
                  by rw [RcHeap.set_length]; exact hws,
                  c2', RcHeap.get?_set_self h2 (corr.fwd x) c2' hlt2,
                  by simp [c1', c2', hrc], rfl, hpay⟩
        · rw [RcHeap.get?_set_ne h1 a x c1' hxa] at hgetx
          have hfx := hsim.fwd_ok x cx hgetx
          cases hex : corr.elim x
          · simp only [hex, Bool.false_eq_true, ↓reduceIte] at hfx ⊢
            rcases hfx with ⟨hlt2x, hbwdx, hwsx, c2x, hget2x, hobsx⟩
            have hne2 : corr.fwd x ≠ corr.fwd a := by
              intro heq
              have := congrArg corr.bwd heq
              rw [hbwdx, hbwd] at this
              exact hxa this
            refine ⟨by rw [RcHeap.set_length]; exact hlt2x, hbwdx,
                    by rw [RcHeap.set_length]; exact hwsx,
                    c2x, by rw [RcHeap.get?_set_ne h2 (corr.fwd a) (corr.fwd x) c2' hne2]; exact hget2x,
                    hobsx⟩
          · simp only [hex, ↓reduceIte] at hfx ⊢
            exact hfx
      · intro b hb
        rw [RcHeap.set_length] at hb ⊢
        exact hsim.bwd_ok b hb
    · simp [hlive1] at hdup1

/-- Lockstep `rcDropSimpleAddr` on corresponding live non-eliminated addresses preserves `HeapSim`. -/
theorem HeapSim.rcDropSimpleAddr_lockstep {corr : AddrCorr} {h1 h2 h1' : RcHeap} {a : Addr}
    (hsim : HeapSim corr h1 h2)
    (hnel : corr.elim a = false)
    (hdrop1 : rcDropSimpleAddr h1 a = some h1') :
    ∃ h2', rcDropSimpleAddr h2 (corr.fwd a) = some h2' ∧ HeapSim corr h1' h2' := by
  unfold rcDropSimpleAddr at hdrop1
  cases hget1 : h1.get? a with
  | none => simp [hget1] at hdrop1
  | some c1 =>
    simp only [hget1] at hdrop1
    by_cases hcond : (c1.live && decide (0 < c1.rc)) = true
    · simp only [hcond, ↓reduceIte, Option.some.injEq] at hdrop1
      subst hdrop1
      have ha1 : a < h1.cells.length := (List.getElem?_eq_some_iff.mp hget1).1
      have hf := hsim.fwd_ok a c1 hget1
      simp only [hnel, Bool.false_eq_true, ↓reduceIte] at hf
      rcases hf with ⟨hlt2, hbwd, hws, c2, hget2, hrc, hlive2, hpay⟩
      have hcond2 : (c2.live && decide (0 < c2.rc)) = true := by
        rw [← hlive2, ← hrc]; exact hcond
      let c1' : HeapCell :=
        { c1 with rc := c1.rc - 1, live := decide (0 < c1.rc - 1), drops := c1.drops + 1 }
      let c2' : HeapCell :=
        { c2 with rc := c2.rc - 1, live := decide (0 < c2.rc - 1), drops := c2.drops + 1 }
      have hdrop2 : rcDropSimpleAddr h2 (corr.fwd a) = some (h2.set (corr.fwd a) c2') := by
        unfold rcDropSimpleAddr
        simp [hget2, hcond2, c2']
      refine ⟨h2.set (corr.fwd a) c2', hdrop2, ?_⟩
      refine ⟨rcDropSimpleAddr_balanced (a := a) hsim.bal1
                (by unfold rcDropSimpleAddr; simp [hget1, hcond]),
              rcDropSimpleAddr_balanced hsim.bal2 hdrop2,
              ?_, ?_, ?_⟩
      · have hlc1 := RcHeap.set_liveCount h1 a c1 c1' hget1
        have hlc2 := RcHeap.set_liveCount h2 (corr.fwd a) c2 c2' hget2
        have hl1 : c1'.live = c2'.live := by simp [c1', c2', hrc]
        rw [← hlive2, ← hl1] at hlc2
        have heq_lc := hsim.liveCount_eq
        dsimp only [c1', c2'] at hlc1 hlc2 ⊢
        omega
      · intro x cx hgetx
        by_cases hxa : x = a
        · subst hxa
          rw [RcHeap.get?_set_self h1 x c1' ha1] at hgetx
          cases hgetx
          simp only [hnel, Bool.false_eq_true, ↓reduceIte]
          refine ⟨by rw [RcHeap.set_length]; exact hlt2, hbwd,
                  by rw [RcHeap.set_length]; exact hws,
                  c2', RcHeap.get?_set_self h2 (corr.fwd x) c2' hlt2,
                  by simp [c1', c2', hrc], by simp [c1', c2', hrc], hpay⟩
        · rw [RcHeap.get?_set_ne h1 a x c1' hxa] at hgetx
          have hfx := hsim.fwd_ok x cx hgetx
          cases hex : corr.elim x
          · simp only [hex, Bool.false_eq_true, ↓reduceIte] at hfx ⊢
            rcases hfx with ⟨hlt2x, hbwdx, hwsx, c2x, hget2x, hobsx⟩
            have hne2 : corr.fwd x ≠ corr.fwd a := by
              intro heq
              have := congrArg corr.bwd heq
              rw [hbwdx, hbwd] at this
              exact hxa this
            refine ⟨by rw [RcHeap.set_length]; exact hlt2x, hbwdx,
                    by rw [RcHeap.set_length]; exact hwsx,
                    c2x, by rw [RcHeap.get?_set_ne h2 (corr.fwd a) (corr.fwd x) c2' hne2]; exact hget2x,
                    hobsx⟩
          · simp only [hex, ↓reduceIte] at hfx ⊢
            exact hfx
      · intro b hb
        rw [RcHeap.set_length] at hb ⊢
        exact hsim.bwd_ok b hb
    · simp [hcond] at hdrop1

/-- A cancelled `rcDupAddr` + `rcDropSimpleAddr` on a live cell in `h1` (while `h2` does
    nothing — i.e., stolen-dup SROA elision!) preserves `HeapSim` identically! -/
theorem HeapSim.cancel_dup_drop_left {corr : AddrCorr} {h1 h1a h1b h2 : RcHeap} {a : Addr}
    (hsim : HeapSim corr h1 h2)
    (hnel : corr.elim a = false)
    (hdup : rcDupAddr h1 a = some h1a)
    (hdrop : rcDropSimpleAddr h1a a = some h1b) :
    HeapSim corr h1b h2 := by
  have hget1_some : ∃ c1, h1.get? a = some c1 ∧ c1.live = true ∧ 0 < c1.rc := by
    unfold rcDupAddr at hdup
    cases hget1 : h1.get? a with
    | none => simp [hget1] at hdup
    | some c1 =>
      simp only [hget1] at hdup
      by_cases hlive : c1.live = true
      · have hpos := (HeapCell.balanced_live_iff (hsim.bal1 a c1 hget1)).mp hlive
        exact ⟨c1, rfl, hlive, hpos⟩
      · simp [hlive] at hdup
  rcases hget1_some with ⟨c1, hget1, hlive1, hpos1⟩
  have hcancel := rcDup_rcDropSimple_rc_eq hget1 hlive1 hpos1 hdup hdrop
  rcases hcancel with ⟨hother, hself, hlc⟩
  have hlen_eq : h1b.cells.length = h1.cells.length := by
    unfold rcDupAddr at hdup
    simp only [hget1, hlive1, ↓reduceIte, Option.some.injEq] at hdup
    subst hdup
    unfold rcDropSimpleAddr at hdrop
    have ha1 : a < h1.cells.length := (List.getElem?_eq_some_iff.mp hget1).1
    rw [RcHeap.get?_set_self h1 a _ ha1] at hdrop
    have hpos1' : 0 < c1.rc + 1 := Nat.succ_pos _
    simp only [hpos1', decide_true, Bool.and_self, ↓reduceIte, Option.some.injEq] at hdrop
    subst hdrop
    simp [RcHeap.set_length]
  refine ⟨rcDropSimpleAddr_balanced (rcDupAddr_balanced hsim.bal1 hdup) hdrop,
          hsim.bal2,
          by rw [hlc, hsim.liveCount_eq],
          ?_, ?_⟩
  · intro x cx hgetx
    by_cases hxa : x = a
    · subst hxa
      rw [hself] at hgetx
      cases hgetx
      have hf := hsim.fwd_ok x c1 hget1
      simp only [hnel, Bool.false_eq_true, ↓reduceIte] at hf ⊢
      rcases hf with ⟨hlt2, hbwd, hws, c2, hget2, hrc, hlive2, hpay⟩
      exact ⟨hlt2, hbwd, by rw [hlen_eq]; exact hws, c2, hget2, hrc, hlive2, hpay⟩
    · rw [hother x hxa] at hgetx
      have hfx := hsim.fwd_ok x cx hgetx
      cases hex : corr.elim x
      · simp only [hex, Bool.false_eq_true, ↓reduceIte] at hfx ⊢
        rcases hfx with ⟨hlt2x, hbwdx, hwsx, c2x, hget2x, hobsx⟩
        exact ⟨hlt2x, hbwdx, by rw [hlen_eq]; exact hwsx, c2x, hget2x, hobsx⟩
      · simp only [hex, ↓reduceIte] at hfx ⊢
        exact hfx
  · intro b hb
    rw [hlen_eq]
    exact hsim.bwd_ok b hb


/-! ============================================================================
    Part 4: Multi-Block Diamond Pure & Mixed PHI-SROA Soundness & Zero-Leak Proofs
    ============================================================================ -/

/-- Drops a single slot value according to `kind` (mirrors one step of `dropTupleSlots`). -/
def dropOneSlotVal (kind : SlotRcKind) (v : Val) (h : RcHeap) : Option RcHeap :=
  match kind, v with
  | .plain, _ => some h
  | .rcPtr, .vPtr a => rcDropSimpleAddr h a
  | .intBig, .vBigInt a => rcDropSimpleAddr h a
  | .intBig, .vInt _ => some h
  | _, _ => none

/-- Dups a single slot value according to `kind`. -/
def dupOneSlotVal (kind : SlotRcKind) (v : Val) (h : RcHeap) : Option RcHeap :=
  rcDupVal h kind v

/-- Sequentially drops only the unused (`used k = false`) owned slots of `slots`.
    Models the local-edge drops in `emit_phi_edge` (`ir_opt_sroa_ext.zed:30-49`). -/
def dropUnusedSlots (l : TupleLayout) (used : SlotIdx → Bool) :
    List Val → SlotIdx → RcHeap → Option RcHeap
  | [], _, h => some h
  | v :: vs, k, h =>
    if used k then
      dropUnusedSlots l used vs (k + 1) h
    else
      match dropOneSlotVal (l.slotKind k) v h with
      | some h1 => dropUnusedSlots l used vs (k + 1) h1
      | none => none

/-- Sequentially dups only the used (`used k = true`) owned slots of `slots`.
    Models merge-block `s1_rc_dup` / `s1_int_dup` before `s1_rc_drop phi`. -/
def dupUsedSlots (l : TupleLayout) (used : SlotIdx → Bool) :
    List Val → SlotIdx → RcHeap → Option RcHeap
  | [], _, h => some h
  | v :: vs, k, h =>
    if used k then
      match dupOneSlotVal (l.slotKind k) v h with
      | some h1 => dupUsedSlots l used vs (k + 1) h1
      | none => none
    else
      dupUsedSlots l used vs (k + 1) h

/-- Pairwise distinctness of heap addresses across a slot list (mirrors the `dup_sl`
    aliasing guard in `check_slot_steal`, `ir_opt_sroa_rc.zed:130-135`). -/
def SlotsAddrDisjoint : List Val → Prop
  | [] => True
  | v :: vs =>
    (∀ u ∈ vs, ∀ a b, v.addr? = some a → u.addr? = some b → a ≠ b) ∧
    SlotsAddrDisjoint vs

theorem rcDupAddr_length {h h' : RcHeap} {a : Addr} (hd : rcDupAddr h a = some h') :
    h'.cells.length = h.cells.length := by
  unfold rcDupAddr at hd
  cases hget : h.get? a with
  | none => simp [hget] at hd
  | some c =>
    simp only [hget] at hd
    by_cases hl : c.live = true
    · simp only [hl, ↓reduceIte, Option.some.injEq] at hd
      subst hd; exact RcHeap.set_length h a _
    · simp [hl] at hd

theorem rcDropSimpleAddr_length {h h' : RcHeap} {a : Addr} (hd : rcDropSimpleAddr h a = some h') :
    h'.cells.length = h.cells.length := by
  unfold rcDropSimpleAddr at hd
  cases hget : h.get? a with
  | none => simp [hget] at hd
  | some c =>
    simp only [hget] at hd
    by_cases hl : (c.live && decide (0 < c.rc)) = true
    · simp only [hl, ↓reduceIte, Option.some.injEq] at hd
      subst hd; exact RcHeap.set_length h a _
    · simp [hl] at hd

theorem dupOneSlotVal_length {h h' : RcHeap} {kind : SlotRcKind} {v : Val}
    (hd : dupOneSlotVal kind v h = some h') :
    h'.cells.length = h.cells.length := by
  unfold dupOneSlotVal rcDupVal at hd
  cases kind <;> cases v <;> simp only at hd
  all_goals
    try (cases hd; rfl)
    try (exact rcDupAddr_length hd)
    try (cases hd)

theorem dropOneSlotVal_length {h h' : RcHeap} {kind : SlotRcKind} {v : Val}
    (hd : dropOneSlotVal kind v h = some h') :
    h'.cells.length = h.cells.length := by
  unfold dropOneSlotVal at hd
  cases kind <;> cases v <;> simp only at hd
  all_goals
    try (cases hd; rfl)
    try (exact rcDropSimpleAddr_length hd)
    try (cases hd)

/-- One-slot cancellation: if `v` is non-eliminated and `dupOneSlotVal` followed by
    `dropOneSlotVal` succeeds on `h1`, then `HeapSim corr h1 h2` is preserved with
    ZERO operations on `h2`. -/
theorem HeapSim.cancel_one_slot_left {corr : AddrCorr} {h1 h1a h1b h2 : RcHeap}
    {kind : SlotRcKind} {v : Val}
    (hsim : HeapSim corr h1 h2)
    (hws : ValWellScoped corr h1.cells.length v)
    (hdup : dupOneSlotVal kind v h1 = some h1a)
    (hdrop : dropOneSlotVal kind v h1a = some h1b) :
    HeapSim corr h1b h2 := by
  unfold dupOneSlotVal rcDupVal at hdup
  unfold dropOneSlotVal at hdrop
  cases kind <;> cases v <;> simp only at hdup hdrop
  all_goals
    try (cases hdup; cases hdrop; exact hsim)
    try (cases hdup)
  case rcPtr.vPtr a =>
    exact hsim.cancel_dup_drop_left hws.2 hdup hdrop
  case intBig.vBigInt a =>
    exact hsim.cancel_dup_drop_left hws.2 hdup hdrop

/-- One-slot lockstep drop: dropping an unused slot on `h1` and its mapped value on `h2`
    preserves `HeapSim corr`. -/
theorem HeapSim.drop_one_slot_lockstep {corr : AddrCorr} {h1 h1' h2 : RcHeap}
    {kind : SlotRcKind} {v : Val}
    (hsim : HeapSim corr h1 h2)
    (hws : ValWellScoped corr h1.cells.length v)
    (hdrop1 : dropOneSlotVal kind v h1 = some h1') :
    ∃ h2', dropOneSlotVal kind (v.mapAddr corr.fwd) h2 = some h2' ∧
      HeapSim corr h1' h2' := by
  unfold dropOneSlotVal at hdrop1 ⊢
  cases kind <;> cases v <;> simp only [Val.mapAddr] at hdrop1 ⊢
  all_goals
    try (cases hdrop1; exact ⟨h2, rfl, hsim⟩)
    try (cases hdrop1)
  case rcPtr.vPtr a =>
    exact hsim.rcDropSimpleAddr_lockstep hws.2 hdrop1
  case intBig.vBigInt a =>
    exact hsim.rcDropSimpleAddr_lockstep hws.2 hdrop1

/-- Commutation: `rcDupAddr` on `a` followed by `rcDropSimpleAddr` on `b` (`a ≠ b`)
    commutes to `rcDropSimpleAddr` on `b` followed by `rcDupAddr` on `a`. -/
theorem rcDupAddr_rcDropSimpleAddr_comm {h h1 h2 : RcHeap} {a b : Addr}
    (hne : a ≠ b)
    (hdup : rcDupAddr h a = some h1)
    (hdrop : rcDropSimpleAddr h1 b = some h2) :
    ∃ h1', rcDropSimpleAddr h b = some h1' ∧ rcDupAddr h1' a = some h2 := by
  unfold rcDupAddr at hdup
  cases hga : h.get? a with
  | none => simp [hga] at hdup
  | some ca =>
    simp only [hga] at hdup
    by_cases hla : ca.live = true
    · simp only [hla, ↓reduceIte, Option.some.injEq] at hdup
      subst hdup
      let ca' : HeapCell := { ca with rc := ca.rc + 1, live := true, dups := ca.dups + 1 }
      unfold rcDropSimpleAddr at hdrop
      rw [RcHeap.get?_set_ne h a b ca' (Ne.symm hne)] at hdrop
      cases hgb : h.get? b with
      | none => simp [hgb] at hdrop
      | some cb =>
        simp only [hgb] at hdrop
        by_cases hcb : (cb.live && decide (0 < cb.rc)) = true
        · simp only [hcb, ↓reduceIte, Option.some.injEq] at hdrop
          subst hdrop
          let cb' : HeapCell :=
            { cb with rc := cb.rc - 1, live := decide (0 < cb.rc - 1), drops := cb.drops + 1 }
          refine ⟨h.set b cb', ?_, ?_⟩
          · unfold rcDropSimpleAddr; simp [hgb, hcb, cb']
          · unfold rcDupAddr
            rw [RcHeap.get?_set_ne h b a cb' hne]
            simp only [hga, hla, ↓reduceIte, Option.some.injEq]
            cases h with
            | mk cells =>
              simp only [RcHeap.set, RcHeap.mk.injEq]
              exact List.set_comm cb' ca' (Ne.symm hne)
        · simp [hcb] at hdrop
    · simp [hla] at hdup

/-- Backward commutation: `rcDropSimpleAddr` on `b` commutes backward past `dupUsedSlots`
    when no slot in `vs` aliases address `b`. -/
theorem dupUsedSlots_rcDropSimpleAddr_comm_back {l : TupleLayout} {used : SlotIdx → Bool} :
    ∀ (vs : List Val) (k : SlotIdx) {h h1 h2 : RcHeap} {b : Addr},
      (∀ u ∈ vs, u.addr? ≠ some b) →
      dupUsedSlots l used vs k h = some h1 →
      rcDropSimpleAddr h1 b = some h2 →
      ∃ h1', rcDropSimpleAddr h b = some h1' ∧ dupUsedSlots l used vs k h1' = some h2
  | [], _, h, h1, h2, _, _, hdups, hdrop => by
    simp only [dupUsedSlots, Option.some.injEq] at hdups
    subst hdups
    exact ⟨h2, hdrop, rfl⟩
  | v :: vs, k, h, h1, h2, b, hdisj, hdups, hdrop => by
    have hv_ne : v.addr? ≠ some b := hdisj v List.mem_cons_self
    have hvs_ne : ∀ u ∈ vs, u.addr? ≠ some b := fun u hu => hdisj u (List.mem_cons_of_mem _ hu)
    unfold dupUsedSlots at hdups ⊢
    by_cases hu : used k = true
    · simp only [hu, ↓reduceIte] at hdups ⊢
      cases hdup1 : dupOneSlotVal (l.slotKind k) v h with
      | none => simp [hdup1] at hdups
      | some ha =>
        simp only [hdup1] at hdups
        rcases dupUsedSlots_rcDropSimpleAddr_comm_back vs (k + 1) hvs_ne hdups hdrop with
          ⟨ha', hdrop_a, hdups_a⟩
        -- Commute `hdup1` and `hdrop_a`
        have hcomm : ∃ hb0, rcDropSimpleAddr h b = some hb0 ∧
            dupOneSlotVal (l.slotKind k) v hb0 = some ha' := by
          unfold dupOneSlotVal rcDupVal at hdup1 ⊢
          cases hkind : l.slotKind k <;> cases v <;> simp only [hkind] at hdup1 ⊢
          all_goals
            try (cases hdup1; exact ⟨ha', hdrop_a, rfl⟩)
            try (cases hdup1)
          case rcPtr.vPtr a =>
            have hne : a ≠ b := fun heq => hv_ne (by subst heq; rfl)
            exact rcDupAddr_rcDropSimpleAddr_comm hne hdup1 hdrop_a
          case intBig.vBigInt a =>
            have hne : a ≠ b := fun heq => hv_ne (by subst heq; rfl)
            exact rcDupAddr_rcDropSimpleAddr_comm hne hdup1 hdrop_a
        rcases hcomm with ⟨hb0, hdrop0, hdup0⟩
        exact ⟨hb0, hdrop0, by rw [hdup0]; exact hdups_a⟩
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hdups ⊢
      exact dupUsedSlots_rcDropSimpleAddr_comm_back vs (k + 1) hvs_ne hdups hdrop

/-- Backward commutation of `dropOneSlotVal` past `dupUsedSlots` for disjoint slots. -/
theorem dupUsedSlots_dropOneSlotVal_comm_back {l : TupleLayout} {used : SlotIdx → Bool}
    {vs : List Val} {k : SlotIdx} {h h1 h2 : RcHeap} {kind : SlotRcKind} {v : Val}
    (hdisj : ∀ u ∈ vs, ∀ a b, v.addr? = some a → u.addr? = some b → a ≠ b)
    (hdups : dupUsedSlots l used vs k h = some h1)
    (hdrop : dropOneSlotVal kind v h1 = some h2) :
    ∃ h1', dropOneSlotVal kind v h = some h1' ∧ dupUsedSlots l used vs k h1' = some h2 := by
  unfold dropOneSlotVal at hdrop ⊢
  cases kind <;> cases v <;> simp only at hdrop ⊢
  all_goals
    try (cases hdrop; exact ⟨h, rfl, hdups⟩)
    try (cases hdrop)
  case rcPtr.vPtr b =>
    have hvs_ne : ∀ u ∈ vs, u.addr? ≠ some b := by
      intro u hu heq; exact hdisj u hu b b rfl heq rfl
    exact dupUsedSlots_rcDropSimpleAddr_comm_back vs k hvs_ne hdups hdrop
  case intBig.vBigInt b =>
    have hvs_ne : ∀ u ∈ vs, u.addr? ≠ some b := by
      intro u hu heq; exact hdisj u hu b b rfl heq rfl
    exact dupUsedSlots_rcDropSimpleAddr_comm_back vs k hvs_ne hdups hdrop

/-- Core Multi-Slot Perceus Cancellation Theorem:
    Starting from `HeapSim corr h1 h2`, running `dupUsedSlots` then `dropTupleSlots` on `h1`
    (the unoptimized merge block) matches running `dropUnusedSlots` on `h2` (the SROA local
    edge) with exact `HeapSim corr h1' h2'` and ZERO Perceus refcount leaks! -/
theorem dropTupleSlots_matches_sroa_local {l : TupleLayout} {used : SlotIdx → Bool}
    {corr : AddrCorr} :
    ∀ (vs : List Val) (k : SlotIdx) {h1 h1m h1' h2 : RcHeap},
      HeapSim corr h1 h2 →
      (∀ v ∈ vs, ValWellScoped corr h1.cells.length v) →
      SlotsAddrDisjoint vs →
      dupUsedSlots l used vs k h1 = some h1m →
      dropTupleSlots l vs k h1m = some h1' →
      ∃ h2', dropUnusedSlots l used (vs.map (Val.mapAddr corr.fwd)) k h2 = some h2' ∧
        HeapSim corr h1' h2'
  | [], _, h1, h1m, h1', h2, hsim, _, _, hdups, hdrops => by
    simp only [dupUsedSlots, Option.some.injEq] at hdups
    subst hdups
    simp only [dropTupleSlots, Option.some.injEq] at hdrops
    subst hdrops
    exact ⟨h2, rfl, hsim⟩
  | v :: vs, k, h1, h1m, h1', h2, hsim, hws, hdisj, hdups, hdrops => by
    have hws_v : ValWellScoped corr h1.cells.length v := hws v List.mem_cons_self
    have hws_vs : ∀ u ∈ vs, ValWellScoped corr h1.cells.length u :=
      fun u hu => hws u (List.mem_cons_of_mem _ hu)
    rcases hdisj with ⟨hdisj_v, hdisj_vs⟩
    unfold dupUsedSlots at hdups
    unfold dropTupleSlots at hdrops
    simp only [List.map_cons]
    unfold dropUnusedSlots
    -- Extract the head drop step from `hdrops`
    have hhead_drop : ∃ h1b, dropOneSlotVal (l.slotKind k) v h1m = some h1b ∧
        dropTupleSlots l vs (k + 1) h1b = some h1' := by
      unfold dropOneSlotVal
      cases hkind : l.slotKind k <;> cases v <;> simp only [hkind] at hdrops ⊢
      all_goals
        try (exact ⟨h1m, rfl, hdrops⟩)
        try (cases hdrops)
      case rcPtr.vPtr a =>
        cases hs : rcDropSimpleAddr h1m a with
        | none => simp [hs] at hdrops
        | some h1b => simp only [hs] at hdrops; exact ⟨h1b, rfl, hdrops⟩
      case intBig.vBigInt a =>
        cases hs : rcDropSimpleAddr h1m a with
        | none => simp [hs] at hdrops
        | some h1b => simp only [hs] at hdrops; exact ⟨h1b, rfl, hdrops⟩
    rcases hhead_drop with ⟨h1b, hdrop_v, hdrops_tail⟩
    by_cases hu : used k = true
    · simp only [hu, ↓reduceIte] at hdups ⊢
      cases hdup1 : dupOneSlotVal (l.slotKind k) v h1 with
      | none => simp [hdup1] at hdups
      | some h1a =>
        simp only [hdup1] at hdups
        rcases dupUsedSlots_dropOneSlotVal_comm_back hdisj_v hdups hdrop_v with
          ⟨h1_mid, hdrop_a, hdups_mid⟩
        have hsim_mid : HeapSim corr h1_mid h2 :=
          hsim.cancel_one_slot_left hws_v hdup1 hdrop_a
        have hlen_mid : h1_mid.cells.length = h1.cells.length := by
          rw [dropOneSlotVal_length hdrop_a, dupOneSlotVal_length hdup1]
        have hws_vs' : ∀ u ∈ vs, ValWellScoped corr h1_mid.cells.length u := by
          rw [hlen_mid]; exact hws_vs
        exact dropTupleSlots_matches_sroa_local vs (k + 1) hsim_mid hws_vs' hdisj_vs
          hdups_mid hdrops_tail
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hdups ⊢
      rcases dupUsedSlots_dropOneSlotVal_comm_back hdisj_v hdups hdrop_v with
        ⟨h1_mid, hdrop_1, hdups_mid⟩
      rcases hsim.drop_one_slot_lockstep hws_v hdrop_1 with ⟨h2_mid, hdrop_2, hsim_mid⟩
      rw [hdrop_2]
      have hlen_mid : h1_mid.cells.length = h1.cells.length := dropOneSlotVal_length hdrop_1
      have hws_vs' : ∀ u ∈ vs, ValWellScoped corr h1_mid.cells.length u := by
        rw [hlen_mid]; exact hws_vs
      exact dropTupleSlots_matches_sroa_local vs (k + 1) hsim_mid hws_vs' hdisj_vs
        hdups_mid hdrops_tail

/-! ### Part 4B: Multi-Block Pure Diamond PHI-SROA CFG & Soundness Theorem -/

/-- Specification of a 2-slot multi-block diamond PHI-SROA candidate
    (mirrors `ir_opt_sroa_phi_analyze.zed` / `ir_opt_sroa_ext.zed`):
    - Block 0 (entry): branches on `rCond` to Block 1 (left) or Block 2 (right).
    - Block 1 (left): allocates local 2-slot tuple `rTupL`, stores `(rL0, rL1)`, jumps to Block 3 (`rPhi := rTupL`).
    - Block 2 (right): allocates local 2-slot tuple `rTupR`, stores `(rR0, rR1)`, jumps to Block 3 (`rPhi := rTupR`).
    - Block 3 (merge): loads slot 0 into `rOut0` (used), optionally loads slot 1 into `rOut1` if `useSlot1 = true`,
      dups loaded owned slots, drops `rPhi`, and returns `rOut0`. -/
structure DiamondPureSpec where
  layout    : TupleLayout
  useSlot1  : Bool
  cryptosafe : Bool
  rCond     : Reg
  rL0       : Reg
  rL1       : Reg
  rR0       : Reg
  rR1       : Reg
  rTupL     : Reg
  rTupR     : Reg
  rPhi      : Reg
  rOut0     : Reg
  rOut1     : Reg
  deriving DecidableEq, Repr

/-- Register-hygiene and layout guard for pure 2-slot diamond PHI-SROA. -/
def DiamondPureSpec.guard (sp : DiamondPureSpec) : Prop :=
  sp.cryptosafe = false ∧
  sp.layout.wf ∧
  sp.layout.numSlots = 2 ∧
  sp.rTupL ≠ sp.rL0 ∧ sp.rTupL ≠ sp.rL1 ∧
  sp.rTupR ≠ sp.rR0 ∧ sp.rTupR ≠ sp.rR1 ∧
  sp.rOut0 ≠ sp.rPhi ∧ sp.rOut1 ≠ sp.rPhi ∧ sp.rOut0 ≠ sp.rOut1

/-- Helper: emits `rcDup` only if `kind ≠ .plain`. -/
def optDupInstr (r : Reg) (kind : SlotRcKind) : List Instr :=
  match kind with
  | .plain => []
  | _ => [.rcDup r kind]

/-- Helper: emits `rcDrop` only if `kind ≠ .plain`. -/
def optDropInstr (r : Reg) (kind : SlotRcKind) : List Instr :=
  match kind with
  | .plain => []
  | _ => [.rcDrop r kind]

/-- Unoptimized 4-block diamond CFG (allocates tuple in both branches, merges via `rPhi`). -/
def buildDiamondPureOrig (sp : DiamondPureSpec) : CfgFunc :=
  let bEntry : BasicBlock :=
    { params := [], instrs := [], term := .br sp.rCond 1 [] 2 [] }
  let bLeft : BasicBlock :=
    { params := []
    , instrs := [.tupleAlloc sp.rTupL sp.layout,
                 .tupleStore sp.rTupL 0 sp.rL0,
                 .tupleStore sp.rTupL 1 sp.rL1]
    , term := .jmp 3 [{ dst := sp.rPhi, src := sp.rTupL }] }
  let bRight : BasicBlock :=
    { params := []
    , instrs := [.tupleAlloc sp.rTupR sp.layout,
                 .tupleStore sp.rTupR 0 sp.rR0,
                 .tupleStore sp.rTupR 1 sp.rR1]
    , term := .jmp 3 [{ dst := sp.rPhi, src := sp.rTupR }] }
  let mergeLoad1 : List Instr :=
    if sp.useSlot1 then
      [.tupleLoad sp.rOut1 sp.rPhi 1] ++ optDupInstr sp.rOut1 (sp.layout.slotKind 1)
    else []
  let bMerge : BasicBlock :=
    { params := [sp.rPhi]
    , instrs := [.tupleLoad sp.rOut0 sp.rPhi 0] ++
                optDupInstr sp.rOut0 (sp.layout.slotKind 0) ++
                mergeLoad1 ++
                [.rcDrop sp.rPhi .rcPtr]
    , term := .ret sp.rOut0 }
  { blocks := [bEntry, bLeft, bRight, bMerge], entry := 0, cryptosafe := sp.cryptosafe }

/-- SROA-transformed 4-block diamond CFG:
    - Respects `@cryptosafe` gate (`if sp.cryptosafe then buildDiamondPureOrig sp`).
    - Eliminates both branch `tupleAlloc` + `tupleStore`s, merge `tupleLoad`s,
      merge stolen `rcDup`s, and merge `rcDrop rPhi`.
    - Emits `rcDrop` on unused slot 1 along each local branch edge if `useSlot1 = false`. -/
def buildDiamondPureSroa (sp : DiamondPureSpec) : CfgFunc :=
  if sp.cryptosafe then buildDiamondPureOrig sp
  else
    let bEntry : BasicBlock :=
      { params := [], instrs := [], term := .br sp.rCond 1 [] 2 [] }
    let edgeDropL : List Instr :=
      if sp.useSlot1 then [] else optDropInstr sp.rL1 (sp.layout.slotKind 1)
    let edgeDropR : List Instr :=
      if sp.useSlot1 then [] else optDropInstr sp.rR1 (sp.layout.slotKind 1)
    let phiArgsL : List PhiArg :=
      if sp.useSlot1 then [{ dst := sp.rOut0, src := sp.rL0 }, { dst := sp.rOut1, src := sp.rL1 }]
      else [{ dst := sp.rOut0, src := sp.rL0 }]
    let phiArgsR : List PhiArg :=
      if sp.useSlot1 then [{ dst := sp.rOut0, src := sp.rR0 }, { dst := sp.rOut1, src := sp.rR1 }]
      else [{ dst := sp.rOut0, src := sp.rR0 }]
    let bLeft : BasicBlock :=
      { params := [], instrs := edgeDropL, term := .jmp 3 phiArgsL }
    let bRight : BasicBlock :=
      { params := [], instrs := edgeDropR, term := .jmp 3 phiArgsR }
    let bMerge : BasicBlock :=
      { params := if sp.useSlot1 then [sp.rOut0, sp.rOut1] else [sp.rOut0]
      , instrs := []
      , term := .ret sp.rOut0 }
    { blocks := [bEntry, bLeft, bRight, bMerge], entry := 0, cryptosafe := false }

/-- Helper lemma: executing `optDupInstr` matches `dupOneSlotVal`. -/
theorem execInstrs_optDupInstr (st : ExecState) (r : Reg) (kind : SlotRcKind) :
    execInstrs st (optDupInstr r kind) =
      match dupOneSlotVal kind (st.regs r) st.heap with
      | some h' => some { st with heap := h', rcOps := st.rcOps + (if kind == .plain then 0 else 1) }
      | none => none := by
  cases kind with
  | plain => simp [optDupInstr, execInstrs, dupOneSlotVal, rcDupVal]
  | rcPtr =>
    simp only [optDupInstr, execInstrs, stepInstr, dupOneSlotVal]
    cases rcDupVal st.heap .rcPtr (st.regs r) <;> simp
  | intBig =>
    simp only [optDupInstr, execInstrs, stepInstr, dupOneSlotVal]
    cases rcDupVal st.heap .intBig (st.regs r) <;> simp

/-- Helper lemma: executing `optDropInstr` on a non-tuple leaf/BigInt/plain value matches `dropOneSlotVal`. -/
theorem execInstrs_optDropInstr_simple (st : ExecState) (r : Reg) (kind : SlotRcKind)
    (hnonTup : ∀ a c, st.regs r = .vPtr a → st.heap.get? a = some c →
      ∀ l slots, c.payload ≠ .tuple l slots) :
    execInstrs st (optDropInstr r kind) =
      match dropOneSlotVal kind (st.regs r) st.heap with
      | some h' => some { st with heap := h', rcOps := st.rcOps + (if kind == .plain then 0 else 1) }
      | none => none := by
  cases kind with
  | plain =>
    simp [optDropInstr, execInstrs, dropOneSlotVal]
  | intBig =>
    simp only [optDropInstr, execInstrs, stepInstr, dropOneSlotVal, rcDropVal]
    cases hv : st.regs r <;> simp only
    all_goals try rfl
    case vBigInt a => cases rcDropSimpleAddr st.heap a <;> simp
  | rcPtr =>
    simp only [optDropInstr, execInstrs, stepInstr, dropOneSlotVal, rcDropVal]
    cases hv : st.regs r <;> simp only
    all_goals try rfl
    case vPtr a =>
      unfold rcDropSimpleAddr
      cases hget : st.heap.get? a with
      | none => rfl
      | some cell =>
        simp only
        by_cases hcond : (cell.live && decide (0 < cell.rc)) = true
        · simp only [hcond, ↓reduceIte]
          by_cases hzero : (cell.rc - 1 == 0) = true
          · simp only [hzero, ↓reduceIte]
            cases hpay : cell.payload with
            | leaf _ => rfl
            | bigInt _ => rfl
            | tuple l slots =>
              exact absurd hpay (hnonTup a cell hv hget l slots)
          · simp only [hzero, Bool.false_eq_true, ↓reduceIte]; rfl
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]

/-- Helper: executing one local branch + merge of `buildDiamondPureOrig` vs `buildDiamondPureSroa`
    for arbitrary 2-slot values `(v0, v1)` preserves `HeapSim`, exact observable return value,
    zero Perceus refcount leaks, and strict allocation/RC savings. -/
theorem diamond_pure_branch_sound
    (layout : TupleLayout) (useSlot1 : Bool)
    (rTup rPhi rOut0 rOut1 rS0 rS1 : Reg)
    (hlayout : layout.wf ∧ layout.numSlots = 2)
    (hregs : rTup ≠ rS0 ∧ rTup ≠ rS1 ∧ rOut0 ≠ rPhi ∧ rOut1 ≠ rPhi ∧ rOut0 ≠ rOut1)
    (h : RcHeap) (env : RegFile) (obs : List Int) (rc0 alloc0 : Nat)
    (hb : h.balanced)
    (hws_h : ∀ a c, h.get? a = some c → PayloadWellScoped AddrCorr.id h.cells.length c.payload)
    (hws0 : ValWellScoped AddrCorr.id h.cells.length (env rS0))
    (hws1 : ValWellScoped AddrCorr.id h.cells.length (env rS1))
    (hdisj : SlotsAddrDisjoint [env rS0, env rS1])
    (hnonTup1 : ∀ a c, env rS1 = .vPtr a → h.get? a = some c →
      ∀ l slots, c.payload ≠ .tuple l slots)
    (v1 : Val) (h1 : RcHeap) (obs1 : List Int) (rc1 alloc1 : Nat)
    (horig :
      let st0 : ExecState := { heap := h, regs := env, obs := obs, rcOps := rc0, allocs := alloc0 }
      let bBranch : BasicBlock :=
        { params := []
        , instrs := [.tupleAlloc rTup layout, .tupleStore rTup 0 rS0, .tupleStore rTup 1 rS1]
        , term := .jmp 1 [{ dst := rPhi, src := rTup }] }
      let mergeLoad1 : List Instr :=
        if useSlot1 then [.tupleLoad rOut1 rPhi 1] ++ optDupInstr rOut1 (layout.slotKind 1) else []
      let bMerge : BasicBlock :=
        { params := [rPhi]
        , instrs := [.tupleLoad rOut0 rPhi 0] ++ optDupInstr rOut0 (layout.slotKind 0) ++
                    mergeLoad1 ++ [.rcDrop rPhi .rcPtr]
        , term := .ret rOut0 }
      execCfg { blocks := [bBranch, bMerge], entry := 0, cryptosafe := false } 3 0 st0 =
        .returned v1 h1 obs1 rc1 alloc1) :
    ∃ (corr : AddrCorr) (v2 : Val) (h2 : RcHeap) (rc2 alloc2 : Nat),
      let st0 : ExecState := { heap := h, regs := env, obs := obs, rcOps := rc0, allocs := alloc0 }
      let edgeDrop : List Instr := if useSlot1 then [] else optDropInstr rS1 (layout.slotKind 1)
      let phiArgs : List PhiArg :=
        if useSlot1 then [{ dst := rOut0, src := rS0 }, { dst := rOut1, src := rS1 }]
        else [{ dst := rOut0, src := rS0 }]
      let bBranch' : BasicBlock := { params := [], instrs := edgeDrop, term := .jmp 1 phiArgs }
      let bMerge' : BasicBlock :=
        { params := if useSlot1 then [rOut0, rOut1] else [rOut0], instrs := [], term := .ret rOut0 }
      execCfg { blocks := [bBranch', bMerge'], entry := 0, cryptosafe := false } 3 0 st0 =
        .returned v2 h2 obs1 rc2 alloc2 ∧
      HeapSim corr h1 h2 ∧
      ValSim corr.fwd v1 v2 ∧
      h1.balanced ∧ h2.balanced ∧
      h1.liveCount = h2.liveCount ∧
      alloc2 + 1 = alloc1 ∧
      rc2 ≤ rc1 := by
  have hsim0 : HeapSim AddrCorr.id h h := HeapSim.refl h hb hws_h
  let bp := h.cells.length
  let corr := AddrCorr.id.extendElim bp
  let hA := (h.alloc (.tuple layout layout.initSlots)).1
  have hact0 : HeapSimActive corr bp layout layout.initSlots hA h :=
    hsim0.alloc_elim_tuple layout
  have hnw2 : layout.numSlots = 2 := hlayout.2
  have hinit_len : layout.initSlots.length = 2 := by
    rw [TupleLayout.initSlots_length, hlayout.1.2.2.1, hnw2]
  have hst0_res := hact0.store_elim_tuple (slot := 0) (v := env rS0)
    (by rw [hnw2]; decide) (by rw [hinit_len]; decide)
  rcases hst0_res with ⟨hB, hstore0, hactB⟩
  have hst1_res := hactB.store_elim_tuple (slot := 1) (v := env rS1)
    (by rw [hnw2]; decide) (by simp [hinit_len])
  rcases hst1_res with ⟨hC, hstore1, hactC⟩
  have hslots_eq : (layout.initSlots.set 0 (env rS0)).set 1 (env rS1) = [env rS0, env rS1] := by
    cases hinit : layout.initSlots with
    | nil => simp [hinit] at hinit_len
    | cons x0 xs =>
      cases xs with
      | nil => simp [hinit] at hinit_len
      | cons x1 xs' =>
        cases xs' with
        | nil => rfl
        | cons _ _ => simp [hinit] at hinit_len
  rw [hslots_eq] at hactC
  -- Evaluate original branch block
  have hload0 : loadSlot hC (.vPtr bp) 0 = some (env rS0) := by
    rw [hactC.load_elim_tuple (by rw [hnw2]; decide)]; rfl
  have hload1 : loadSlot hC (.vPtr bp) 1 = some (env rS1) := by
    rw [hactC.load_elim_tuple (by rw [hnw2]; decide)]; rfl
  -- Unfold original execution step by step
  dsimp only [execCfg, execInstrs, stepInstr, allocTuple, List.getElem?_cons_zero,
    List.getElem?_cons_succ] at horig
  have hbp_eq : (h.alloc (.tuple layout layout.initSlots)).2 = bp := rfl
  have hA_eq : (h.alloc (.tuple layout layout.initSlots)).1 = hA := rfl
  rw [hbp_eq, hA_eq, RegFile.set_self, RegFile.set_ne env rTup rS0 _ (Ne.symm hregs.1), hstore0] at horig
  dsimp only at horig
  rw [RegFile.set_self, RegFile.set_ne env rTup rS1 _ (Ne.symm hregs.2.1), hstore1] at horig
  dsimp only [applyPhiArgs] at horig
  rw [RegFile.set_self] at horig
  -- Merge block in original
  rw [execInstrs_append, execInstrs_append, execInstrs_append] at horig
  dsimp only [execInstrs, stepInstr] at horig
  rw [RegFile.set_self, hload0] at horig
  dsimp only at horig
  rw [execInstrs_optDupInstr] at horig
  dsimp only at horig
  rw [RegFile.set_self] at horig
  cases hdup0 : dupOneSlotVal (layout.slotKind 0) (env rS0) hC with
  | none => simp [hdup0] at horig
  | some hD =>
    simp only [hdup0] at horig
    -- Compute `hE` after optional load1 + dup1
    have hkill := hactC.kill_bp_cell
    rcases hkill with ⟨cbp, hget_bp, hrc_bp, hlive_bp, hpay_bp, hsimC0⟩
    -- Notice `dupOneSlotVal` on `env rS0` does not touch `bp` (since `env rS0` is well-scoped < bp)
    have hws0' : ValWellScoped corr hC.cells.length (env rS0) := by
      have hlenC : hC.cells.length = bp + 1 := by
        unfold storeSlot at hstore0 hstore1
        have hlenA : hA.cells.length = bp + 1 := by simp [hA, RcHeap.alloc, bp]
        have hlenB : hB.cells.length = hA.cells.length := by
          rcases hact0.bp_cell with ⟨c0, hg0, hr0, hl0, hp0⟩
          simp [hg0, hl0, hr0, hp0, hlayout.2, hinit_len] at hstore0
          subst hstore0; exact RcHeap.set_length _ _ _
        have hlenCB : hC.cells.length = hB.cells.length := by
          rcases hactB.bp_cell with ⟨c1, hg1, hr1, hl1, hp1⟩
          simp [hg1, hl1, hr1, hp1, hlayout.2, hinit_len] at hstore1
          subst hstore1; exact RcHeap.set_length _ _ _
        omega
      rw [hlenC]; exact hws0.mono_extendElim
    have hws1' : ValWellScoped corr hC.cells.length (env rS1) := by
      have hlenC : hC.cells.length = bp + 1 := by
        have hlenA : hA.cells.length = bp + 1 := by simp [hA, RcHeap.alloc, bp]
        have hlenB : hB.cells.length = hA.cells.length := by
          rcases hact0.bp_cell with ⟨c0, hg0, hr0, hl0, hp0⟩
          unfold storeSlot at hstore0
          simp [hg0, hl0, hr0, hp0, hlayout.2, hinit_len] at hstore0
          subst hstore0; exact RcHeap.set_length _ _ _
        have hlenCB : hC.cells.length = hB.cells.length := by
          rcases hactB.bp_cell with ⟨c1, hg1, hr1, hl1, hp1⟩
          unfold storeSlot at hstore1
          simp [hg1, hl1, hr1, hp1, hlayout.2, hinit_len] at hstore1
          subst hstore1; exact RcHeap.set_length _ _ _
        omega
      rw [hlenC]; exact hws1.mono_extendElim
    -- Helper: `dupOneSlotVal` on a non-`bp` address commutes with killing `bp`!
    have hdup0_kill : ∃ hD0,
        dupOneSlotVal (layout.slotKind 0) (env rS0)
          (hC.set bp { cbp with rc := 0, live := false, drops := cbp.drops + 1 }) = some hD0 ∧
        hD.get? bp = some cbp ∧
        hD.set bp { cbp with rc := 0, live := false, drops := cbp.drops + 1 } = hD0 := by
      unfold dupOneSlotVal rcDupVal at hdup0 ⊢
      cases hk0 : layout.slotKind 0 <;> cases hv0 : env rS0 <;> simp only [hk0, hv0] at hdup0 ⊢
      all_goals
        try (cases hdup0; exact ⟨_, rfl, hget_bp, rfl⟩)
        try (cases hdup0)
      case rcPtr.vPtr a =>
        rw [hv0] at hws0
        have hne : a ≠ bp := Nat.ne_of_lt hws0.1
        unfold rcDupAddr at hdup0 ⊢
        rw [RcHeap.get?_set_ne hC bp a _ hne]
        cases hga : hC.get? a with
        | none => simp [hga] at hdup0
        | some ca =>
          simp only [hga] at hdup0
          by_cases hla : ca.live = true
          · simp only [hla, ↓reduceIte, Option.some.injEq] at hdup0
            subst hdup0
            refine ⟨(hC.set bp { cbp with rc := 0, live := false, drops := cbp.drops + 1 }).set a
              { ca with rc := ca.rc + 1, live := true, dups := ca.dups + 1 }, by simp [hla], ?_, ?_⟩
            · rw [RcHeap.get?_set_ne hC a bp _ (Ne.symm hne)]; exact hget_bp
            · cases hC with
              | mk cells =>
                simp only [RcHeap.set, RcHeap.mk.injEq]
                exact List.set_comm _ _ hne
          · simp [hla] at hdup0
      case intBig.vBigInt a =>
        rw [hv0] at hws0
        have hne : a ≠ bp := Nat.ne_of_lt hws0.1
        unfold rcDupAddr at hdup0 ⊢
        rw [RcHeap.get?_set_ne hC bp a _ hne]
        cases hga : hC.get? a with
        | none => simp [hga] at hdup0
        | some ca =>
          simp only [hga] at hdup0
          by_cases hla : ca.live = true
          · simp only [hla, ↓reduceIte, Option.some.injEq] at hdup0
            subst hdup0
            refine ⟨(hC.set bp { cbp with rc := 0, live := false, drops := cbp.drops + 1 }).set a
              { ca with rc := ca.rc + 1, live := true, dups := ca.dups + 1 }, by simp [hla], ?_, ?_⟩
            · rw [RcHeap.get?_set_ne hC a bp _ (Ne.symm hne)]; exact hget_bp
            · cases hC with
              | mk cells =>
                simp only [RcHeap.set, RcHeap.mk.injEq]
                exact List.set_comm _ _ hne
          · simp [hla] at hdup0
    rcases hdup0_kill with ⟨hD0, hdup0_on_C0, hD_get_bp, hD_kill_eq⟩
    cases useSlot1 with
    | false =>
      -- `useSlot1 = false`: merge block directly drops `rPhi` (at `bp`) and returns `rOut0`!
      simp only [Bool.false_eq_true, ↓reduceIte, execInstrs] at horig
      rw [RegFile.set_ne _ rOut0 rPhi _ (Ne.symm hregs.2.2.1), RegFile.set_self] at horig
      unfold rcDropVal at horig
      simp only [hD_get_bp, hlive_bp, hrc_bp, Nat.zero_lt_one, decide_true, Bool.and_self,
        ↓reduceIte, Nat.sub_self, beq_self_eq_true, Nat.lt_irrefl, decide_false] at horig
      rw [hD_kill_eq, hpay_bp] at horig
      cases hdrop_slots : dropTupleSlots layout [env rS0, env rS1] 0 hD0 with
      | none => simp [hdrop_slots] at horig
      | some hFin =>
        simp only [hdrop_slots, ExecResult.returned.injEq] at horig
        rcases horig with ⟨hv1, rfl, hobs1, hrc1, halloc1⟩
        rw [RegFile.set_self] at hv1
        subst hv1
        -- Apply `dropTupleSlots_matches_sroa_local` with `used := fun k => k == 0`!
        let used : SlotIdx → Bool := fun k => k == 0
        have hdups_seq : dupUsedSlots layout used [env rS0, env rS1] 0
            (hC.set bp { cbp with rc := 0, live := false, drops := cbp.drops + 1 }) = some hD0 := by
          simp [dupUsedSlots, used, hdup0_on_C0]
        have hws_list : ∀ v ∈ [env rS0, env rS1],
            ValWellScoped corr (hC.set bp { cbp with rc := 0, live := false, drops := cbp.drops + 1 }).cells.length v := by
          rw [RcHeap.set_length]
          intro v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact hws0'
          · exact hws1'
        rcases dropTupleSlots_matches_sroa_local [env rS0, env rS1] 0 hsimC0 hws_list hdisj
            hdups_seq hdrop_slots with ⟨h2, hdrop_unused, hsimFin⟩
        have hmap0 : (env rS0).mapAddr corr.fwd = env rS0 := by
          cases env rS0 <;> rfl
        have hmap1 : (env rS1).mapAddr corr.fwd = env rS1 := by
          cases env rS1 <;> rfl
        simp only [List.map_cons, List.map_nil, hmap0, hmap1, dropUnusedSlots, used,
          beq_self_eq_true, ↓reduceIte] at hdrop_unused
        have hdrop_s1 : dropOneSlotVal (layout.slotKind 1) (env rS1) h = some h2 := by
          have h1ne0 : (0 + 1 == 0) = false := rfl
          simp only [h1ne0, Bool.false_eq_true, ↓reduceIte] at hdrop_unused
          cases hd1 : dropOneSlotVal (layout.slotKind 1) (env rS1) h with
          | none => simp [hd1] at hdrop_unused
          | some h2' =>
            simp only [hd1, Option.some.injEq] at hdrop_unused
            subst hdrop_unused; rfl
        refine ⟨corr, env rS0, h2, rc0 + (if layout.slotKind 1 == .plain then 0 else 1), alloc0, ?_,
                hsimFin, hmap0, hsimFin.bal1, hsimFin.bal2, hsimFin.liveCount_eq, ?_, ?_⟩
        · dsimp only [execCfg, List.getElem?_cons_zero, List.getElem?_cons_succ]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [execInstrs_optDropInstr_simple _ rS1 (layout.slotKind 1) hnonTup1]
          dsimp only
          rw [hdrop_s1]
          simp only [applyPhiArgs, execInstrs, RegFile.set_self, hobs1]
        · omega
        · rw [← hrc1]
          cases layout.slotKind 0 <;> cases layout.slotKind 1 <;> simp <;> omega
    | true =>
      -- `useSlot1 = true`: merge block loads & dups both slot 0 and slot 1, then drops `rPhi`!
      simp only [↓reduceIte] at horig
      rw [execInstrs_append] at horig
      dsimp only [execInstrs, stepInstr] at horig
      rw [RegFile.set_ne _ rOut0 rPhi _ (Ne.symm hregs.2.2.1), RegFile.set_self] at horig
      have hD_load1 : loadSlot hD (.vPtr bp) 1 = some (env rS1) := by
        unfold loadSlot
        simp [hD_get_bp, hlive_bp, hpay_bp, hlayout.2]
      rw [hD_load1] at horig
      dsimp only at horig
      rw [execInstrs_optDupInstr] at horig
      dsimp only at horig
      rw [RegFile.set_self] at horig
      cases hdup1 : dupOneSlotVal (layout.slotKind 1) (env rS1) hD with
      | none => simp [hdup1] at horig
      | some hE =>
        simp only [hdup1] at horig
        -- Commute `hdup1` with killing `bp`
        have hdup1_kill : ∃ hE0,
            dupOneSlotVal (layout.slotKind 1) (env rS1) hD0 = some hE0 ∧
            hE.get? bp = some cbp ∧
            hE.set bp { cbp with rc := 0, live := false, drops := cbp.drops + 1 } = hE0 := by
          rw [← hD_kill_eq]
          unfold dupOneSlotVal rcDupVal at hdup1 ⊢
          cases hk1 : layout.slotKind 1 <;> cases hv1 : env rS1 <;> simp only [hk1, hv1] at hdup1 ⊢
          all_goals
            try (cases hdup1; exact ⟨_, rfl, hD_get_bp, rfl⟩)
            try (cases hdup1)
          case rcPtr.vPtr a =>
            rw [hv1] at hws1
            have hne : a ≠ bp := Nat.ne_of_lt hws1.1
            unfold rcDupAddr at hdup1 ⊢
            rw [RcHeap.get?_set_ne hD bp a _ hne]
            cases hga : hD.get? a with
            | none => simp [hga] at hdup1
            | some ca =>
              simp only [hga] at hdup1
              by_cases hla : ca.live = true
              · simp only [hla, ↓reduceIte, Option.some.injEq] at hdup1
                subst hdup1
                refine ⟨(hD.set bp { cbp with rc := 0, live := false, drops := cbp.drops + 1 }).set a
                  { ca with rc := ca.rc + 1, live := true, dups := ca.dups + 1 }, by simp [hla], ?_, ?_⟩
                · rw [RcHeap.get?_set_ne hD a bp _ (Ne.symm hne)]; exact hD_get_bp
                · cases hD with
                  | mk cells =>
                    simp only [RcHeap.set, RcHeap.mk.injEq]
                    exact List.set_comm _ _ hne
              · simp [hla] at hdup1
          case intBig.vBigInt a =>
            rw [hv1] at hws1
            have hne : a ≠ bp := Nat.ne_of_lt hws1.1
            unfold rcDupAddr at hdup1 ⊢
            rw [RcHeap.get?_set_ne hD bp a _ hne]
            cases hga : hD.get? a with
            | none => simp [hga] at hdup1
            | some ca =>
              simp only [hga] at hdup1
              by_cases hla : ca.live = true
              · simp only [hla, ↓reduceIte, Option.some.injEq] at hdup1
                subst hdup1
                refine ⟨(hD.set bp { cbp with rc := 0, live := false, drops := cbp.drops + 1 }).set a
                  { ca with rc := ca.rc + 1, live := true, dups := ca.dups + 1 }, by simp [hla], ?_, ?_⟩
                · rw [RcHeap.get?_set_ne hD a bp _ (Ne.symm hne)]; exact hD_get_bp
                · cases hD with
                  | mk cells =>
                    simp only [RcHeap.set, RcHeap.mk.injEq]
                    exact List.set_comm _ _ hne
              · simp [hla] at hdup1
        rcases hdup1_kill with ⟨hE0, hdup1_on_D0, hE_get_bp, hE_kill_eq⟩
        rw [RegFile.set_ne _ rOut1 rPhi _ (Ne.symm hregs.2.2.2.1),
            RegFile.set_ne _ rOut0 rPhi _ (Ne.symm hregs.2.2.1),
            RegFile.set_self] at horig
        unfold rcDropVal at horig
        simp only [hE_get_bp, hlive_bp, hrc_bp, Nat.zero_lt_one, decide_true, Bool.and_self,
          ↓reduceIte, Nat.sub_self, beq_self_eq_true, Nat.lt_irrefl, decide_false] at horig
        rw [hE_kill_eq, hpay_bp] at horig
        cases hdrop_slots : dropTupleSlots layout [env rS0, env rS1] 0 hE0 with
        | none => simp [hdrop_slots] at horig
        | some hFin =>
          simp only [hdrop_slots, ExecResult.returned.injEq] at horig
          rcases horig with ⟨hv1, rfl, hobs1, hrc1, halloc1⟩
          rw [RegFile.set_ne _ rOut1 rOut0 _ hregs.2.2.2.2, RegFile.set_self] at hv1
          subst hv1
          let used : SlotIdx → Bool := fun _ => true
          have hdups_seq : dupUsedSlots layout used [env rS0, env rS1] 0
              (hC.set bp { cbp with rc := 0, live := false, drops := cbp.drops + 1 }) = some hE0 := by
            simp [dupUsedSlots, used, hdup0_on_C0, hdup1_on_D0]
          have hws_list : ∀ v ∈ [env rS0, env rS1],
              ValWellScoped corr (hC.set bp { cbp with rc := 0, live := false, drops := cbp.drops + 1 }).cells.length v := by
            rw [RcHeap.set_length]
            intro v hv
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact hws0'
            · exact hws1'
          rcases dropTupleSlots_matches_sroa_local [env rS0, env rS1] 0 hsimC0 hws_list hdisj
              hdups_seq hdrop_slots with ⟨h2, hdrop_unused, hsimFin⟩
          simp only [List.map_cons, List.map_nil, dropUnusedSlots, used, ↓reduceIte,
            Option.some.injEq] at hdrop_unused
          subst hdrop_unused
          have hmap0 : (env rS0).mapAddr corr.fwd = env rS0 := by
            cases env rS0 <;> rfl
          refine ⟨corr, env rS0, h, rc0, alloc0, ?_,
                  hsimFin, hmap0, hsimFin.bal1, hsimFin.bal2, hsimFin.liveCount_eq, ?_, ?_⟩
          · dsimp only [execCfg, List.getElem?_cons_zero, List.getElem?_cons_succ]
            simp only [↓reduceIte, execInstrs, applyPhiArgs]
            rw [RegFile.set_ne _ rOut1 rOut0 _ hregs.2.2.2.2, RegFile.set_self, hobs1]
          · omega
          · rw [← hrc1]; omega

/-- Main Multi-Block Pure Diamond PHI-SROA Soundness & Zero-Leak Theorem:
    Across BOTH branch directions (`cond ≠ 0` and `cond = 0`), replacing a non-escaping
    2-slot tuple merge `rPhi` with scalar block parameters preserves:
      1. Identical observable return values (`ValSim corr.fwd v1 v2`) and traces (`obs1`),
      2. Exact Perceus refcount conservation (`h1.balanced ∧ h2.balanced`) and `HeapSim`,
      3. Zero Perceus refcount leaks (`h1.liveCount = h2.liveCount`),
      4. Strict heap allocation savings (`alloc2 + 1 = alloc1`) and RC savings (`rc2 ≤ rc1`). -/
theorem diamond_pure_sroa_sound (sp : DiamondPureSpec)
    (hguard : sp.guard)
    (h : RcHeap) (env : RegFile) (obs : List Int) (rc0 alloc0 : Nat)
    (hb : h.balanced)
    (hws_h : ∀ a c, h.get? a = some c → PayloadWellScoped AddrCorr.id h.cells.length c.payload)
    (hwsL0 : ValWellScoped AddrCorr.id h.cells.length (env sp.rL0))
    (hwsL1 : ValWellScoped AddrCorr.id h.cells.length (env sp.rL1))
    (hwsR0 : ValWellScoped AddrCorr.id h.cells.length (env sp.rR0))
    (hwsR1 : ValWellScoped AddrCorr.id h.cells.length (env sp.rR1))
    (hdisjL : SlotsAddrDisjoint [env sp.rL0, env sp.rL1])
    (hdisjR : SlotsAddrDisjoint [env sp.rR0, env sp.rR1])
    (hnonTupL1 : ∀ a c, env sp.rL1 = .vPtr a → h.get? a = some c →
      ∀ l slots, c.payload ≠ .tuple l slots)
    (hnonTupR1 : ∀ a c, env sp.rR1 = .vPtr a → h.get? a = some c →
      ∀ l slots, c.payload ≠ .tuple l slots)
    (v1 : Val) (h1 : RcHeap) (obs1 : List Int) (rc1 alloc1 : Nat)
    (horig :
      execCfg (buildDiamondPureOrig sp) 4 0
        { heap := h, regs := env, obs := obs, rcOps := rc0, allocs := alloc0 } =
      .returned v1 h1 obs1 rc1 alloc1) :
    ∃ (corr : AddrCorr) (v2 : Val) (h2 : RcHeap) (rc2 alloc2 : Nat),
      execCfg (buildDiamondPureSroa sp) 4 0
        { heap := h, regs := env, obs := obs, rcOps := rc0, allocs := alloc0 } =
        .returned v2 h2 obs1 rc2 alloc2 ∧
      HeapSim corr h1 h2 ∧
      ValSim corr.fwd v1 v2 ∧
      h1.balanced ∧ h2.balanced ∧
      h1.liveCount = h2.liveCount ∧
      alloc2 + 1 = alloc1 ∧
      rc2 ≤ rc1 := by
  rcases hguard with ⟨hcry, hwf, hnw, hTL0, hTL1, hTR0, hTR1, hO0P, hO1P, hO01⟩
  unfold buildDiamondPureOrig at horig
  unfold buildDiamondPureSroa
  simp only [hcry, Bool.false_eq_true, ↓reduceIte]
  dsimp only [execCfg, execInstrs, List.getElem?_cons_zero] at horig ⊢
  cases hc : env sp.rCond with
  | vInt c =>
    simp only [hc] at horig ⊢
    by_cases hnz : (c != 0) = true
    · simp only [hnz, ↓reduceIte, applyPhiArgs] at horig ⊢
      -- Left branch executes block 1 -> block 3, identical to 2-block CFG in `diamond_pure_branch_sound`
      have hres := diamond_pure_branch_sound sp.layout sp.useSlot1
        sp.rTupL sp.rPhi sp.rOut0 sp.rOut1 sp.rL0 sp.rL1
        ⟨hwf, hnw⟩ ⟨hTL0, hTL1, hO0P, hO1P, hO01⟩
        h env obs rc0 alloc0 hb hws_h hwsL0 hwsL1 hdisjL hnonTupL1
        v1 h1 obs1 rc1 alloc1 (by simpa [execCfg] using horig)
      rcases hres with ⟨corr, v2, h2, rc2, alloc2, hopt, hrest⟩
      exact ⟨corr, v2, h2, rc2, alloc2, by simpa [execCfg] using hopt, hrest⟩
    · simp only [hnz, Bool.false_eq_true, ↓reduceIte, applyPhiArgs] at horig ⊢
      -- Right branch executes block 2 -> block 3
      have hres := diamond_pure_branch_sound sp.layout sp.useSlot1
        sp.rTupR sp.rPhi sp.rOut0 sp.rOut1 sp.rR0 sp.rR1
        ⟨hwf, hnw⟩ ⟨hTR0, hTR1, hO0P, hO1P, hO01⟩
        h env obs rc0 alloc0 hb hws_h hwsR0 hwsR1 hdisjR hnonTupR1
        v1 h1 obs1 rc1 alloc1 (by simpa [execCfg] using horig)
      rcases hres with ⟨corr, v2, h2, rc2, alloc2, hopt, hrest⟩
      exact ⟨corr, v2, h2, rc2, alloc2, by simpa [execCfg] using hopt, hrest⟩
  | _ => simp [hc] at horig

/-! ### Part 4C: Multi-Block Mixed Diamond PHI-SROA (Local + Non-Local Incoming Edges) -/

/-- Specification of a mixed multi-block diamond PHI-SROA candidate
    (mirrors `ir_opt_sroa_phi_analyze.zed:189-200` and `emit_phi_edge` `else` branch in
    `ir_opt_sroa_ext.zed:51-81`):
    - Left edge (`isLoc = true`): allocates a local 2-slot tuple.
    - Right edge (`isLoc = false`): passes an existing single-use tuple `rExtTup` from heap. -/
structure DiamondMixedSpec where
  layout     : TupleLayout
  useSlot1   : Bool
  cryptosafe : Bool
  rCond      : Reg
  rL0        : Reg
  rL1        : Reg
  rTupL      : Reg
  rExtTup    : Reg
  rPhi       : Reg
  rOut0      : Reg
  rOut1      : Reg
  deriving DecidableEq, Repr

/-- Guard for mixed diamond PHI-SROA. -/
def DiamondMixedSpec.guard (sp : DiamondMixedSpec) : Prop :=
  sp.cryptosafe = false ∧
  sp.layout.wf ∧
  sp.layout.numSlots = 2 ∧
  sp.rTupL ≠ sp.rL0 ∧ sp.rTupL ≠ sp.rL1 ∧
  sp.rOut0 ≠ sp.rPhi ∧ sp.rOut1 ≠ sp.rPhi ∧ sp.rOut0 ≠ sp.rOut1 ∧
  sp.rOut0 ≠ sp.rExtTup ∧ sp.rOut1 ≠ sp.rExtTup

/-- Unoptimized mixed diamond CFG. -/
def buildDiamondMixedOrig (sp : DiamondMixedSpec) : CfgFunc :=
  let bEntry : BasicBlock :=
    { params := [], instrs := [], term := .br sp.rCond 1 [] 2 [] }
  let bLeft : BasicBlock :=
    { params := []
    , instrs := [.tupleAlloc sp.rTupL sp.layout,
                 .tupleStore sp.rTupL 0 sp.rL0,
                 .tupleStore sp.rTupL 1 sp.rL1]
    , term := .jmp 3 [{ dst := sp.rPhi, src := sp.rTupL }] }
  let bRight : BasicBlock :=
    { params := []
    , instrs := []
    , term := .jmp 3 [{ dst := sp.rPhi, src := sp.rExtTup }] }
  let mergeLoad1 : List Instr :=
    if sp.useSlot1 then
      [.tupleLoad sp.rOut1 sp.rPhi 1] ++ optDupInstr sp.rOut1 (sp.layout.slotKind 1)
    else []
  let bMerge : BasicBlock :=
    { params := [sp.rPhi]
    , instrs := [.tupleLoad sp.rOut0 sp.rPhi 0] ++
                optDupInstr sp.rOut0 (sp.layout.slotKind 0) ++
                mergeLoad1 ++
                [.rcDrop sp.rPhi .rcPtr]
    , term := .ret sp.rOut0 }
  { blocks := [bEntry, bLeft, bRight, bMerge], entry := 0, cryptosafe := sp.cryptosafe }

/-- SROA-transformed mixed diamond CFG:
    - Local edge (block 1): zero tuple alloc, emits edge drop on unused slot 1.
    - Non-local edge (block 2): loads live slots from `rExtTup`, dups owned live slots,
      drops `rExtTup`, and forwards scalar values to merge block 3. -/
def buildDiamondMixedSroa (sp : DiamondMixedSpec) : CfgFunc :=
  if sp.cryptosafe then buildDiamondMixedOrig sp
  else
    let bEntry : BasicBlock :=
      { params := [], instrs := [], term := .br sp.rCond 1 [] 2 [] }
    let edgeDropL : List Instr :=
      if sp.useSlot1 then [] else optDropInstr sp.rL1 (sp.layout.slotKind 1)
    let phiArgsL : List PhiArg :=
      if sp.useSlot1 then [{ dst := sp.rOut0, src := sp.rL0 }, { dst := sp.rOut1, src := sp.rL1 }]
      else [{ dst := sp.rOut0, src := sp.rL0 }]
    let bLeft : BasicBlock :=
      { params := [], instrs := edgeDropL, term := .jmp 3 phiArgsL }
    let rightLoad1 : List Instr :=
      if sp.useSlot1 then
        [.tupleLoad sp.rOut1 sp.rExtTup 1] ++ optDupInstr sp.rOut1 (sp.layout.slotKind 1)
      else []
    let phiArgsR : List PhiArg :=
      if sp.useSlot1 then [{ dst := sp.rOut0, src := sp.rOut0 }, { dst := sp.rOut1, src := sp.rOut1 }]
      else [{ dst := sp.rOut0, src := sp.rOut0 }]
    let bRight : BasicBlock :=
      { params := []
      , instrs := [.tupleLoad sp.rOut0 sp.rExtTup 0] ++
                  optDupInstr sp.rOut0 (sp.layout.slotKind 0) ++
                  rightLoad1 ++
                  [.rcDrop sp.rExtTup .rcPtr]
      , term := .jmp 3 phiArgsR }
    let bMerge : BasicBlock :=
      { params := if sp.useSlot1 then [sp.rOut0, sp.rOut1] else [sp.rOut0]
      , instrs := []
      , term := .ret sp.rOut0 }
    { blocks := [bEntry, bLeft, bRight, bMerge], entry := 0, cryptosafe := false }

/-- Main Multi-Block Mixed Diamond PHI-SROA Soundness & Zero-Leak Theorem:
    - On the local branch (`cond ≠ 0`): eliminates 1 tuple allocation and achieves exact
      `HeapSim`, `ValSim`, and `h1.liveCount = h2.liveCount`.
    - On the non-local branch (`cond = 0`): hoists loads/dups/drop onto the incoming edge,
      achieving BIT-IDENTICAL final heap (`h2 = h1`), return value (`v2 = v1`), `rcOps`,
      and `allocs`! -/
theorem diamond_mixed_sroa_sound (sp : DiamondMixedSpec)
    (hguard : sp.guard)
    (h : RcHeap) (env : RegFile) (obs : List Int) (rc0 alloc0 : Nat)
    (hb : h.balanced)
    (hws_h : ∀ a c, h.get? a = some c → PayloadWellScoped AddrCorr.id h.cells.length c.payload)
    (hwsL0 : ValWellScoped AddrCorr.id h.cells.length (env sp.rL0))
    (hwsL1 : ValWellScoped AddrCorr.id h.cells.length (env sp.rL1))
    (hdisjL : SlotsAddrDisjoint [env sp.rL0, env sp.rL1])
    (hnonTupL1 : ∀ a c, env sp.rL1 = .vPtr a → h.get? a = some c →
      ∀ l slots, c.payload ≠ .tuple l slots)
    (v1 : Val) (h1 : RcHeap) (obs1 : List Int) (rc1 alloc1 : Nat)
    (horig :
      execCfg (buildDiamondMixedOrig sp) 4 0
        { heap := h, regs := env, obs := obs, rcOps := rc0, allocs := alloc0 } =
      .returned v1 h1 obs1 rc1 alloc1) :
    ∃ (corr : AddrCorr) (v2 : Val) (h2 : RcHeap) (rc2 alloc2 : Nat),
      execCfg (buildDiamondMixedSroa sp) 4 0
        { heap := h, regs := env, obs := obs, rcOps := rc0, allocs := alloc0 } =
        .returned v2 h2 obs1 rc2 alloc2 ∧
      HeapSim corr h1 h2 ∧
      ValSim corr.fwd v1 v2 ∧
      h1.balanced ∧ h2.balanced ∧
      h1.liveCount = h2.liveCount ∧
      alloc2 ≤ alloc1 ∧
      rc2 ≤ rc1 := by
  rcases hguard with ⟨hcry, hwf, hnw, hTL0, hTL1, hO0P, hO1P, hO01, hO0E, hO1E⟩
  unfold buildDiamondMixedOrig at horig
  unfold buildDiamondMixedSroa
  simp only [hcry, Bool.false_eq_true, ↓reduceIte]
  dsimp only [execCfg, execInstrs, List.getElem?_cons_zero] at horig ⊢
  cases hc : env sp.rCond with
  | vInt c =>
    simp only [hc] at horig ⊢
    by_cases hnz : (c != 0) = true
    · simp only [hnz, ↓reduceIte, applyPhiArgs] at horig ⊢
      have hres := diamond_pure_branch_sound sp.layout sp.useSlot1
        sp.rTupL sp.rPhi sp.rOut0 sp.rOut1 sp.rL0 sp.rL1
        ⟨hwf, hnw⟩ ⟨hTL0, hTL1, hO0P, hO1P, hO01⟩
        h env obs rc0 alloc0 hb hws_h hwsL0 hwsL1 hdisjL hnonTupL1
        v1 h1 obs1 rc1 alloc1 (by simpa [execCfg] using horig)
      rcases hres with ⟨corr, v2, h2, rc2, alloc2, hopt, hsim, hvsim, hb1, hb2, hlc, hal, hrc⟩
      exact ⟨corr, v2, h2, rc2, alloc2, by simpa [execCfg] using hopt, hsim, hvsim, hb1, hb2, hlc,
             by omega, hrc⟩
    · -- Non-local branch (`cond = 0`): bit-identical heap & return value!
      simp only [hnz, Bool.false_eq_true, ↓reduceIte, applyPhiArgs] at horig ⊢
      dsimp only [execCfg, execInstrs, List.getElem?_cons_succ, List.getElem?_cons_zero] at horig ⊢
      rw [execInstrs_append, execInstrs_append, execInstrs_append] at horig ⊢
      dsimp only [execInstrs, stepInstr, applyPhiArgs] at horig ⊢
      rw [RegFile.set_self] at horig
      cases hld0 : loadSlot h (env sp.rExtTup) 0 with
      | none => simp [hld0] at horig
      | some val0 =>
        simp only [hld0] at horig ⊢
        rw [execInstrs_optDupInstr] at horig ⊢
        dsimp only at horig ⊢
        rw [RegFile.set_self] at horig ⊢
        cases hdup0 : dupOneSlotVal (sp.layout.slotKind 0) val0 h with
        | none => simp [hdup0] at horig
        | some hD =>
          simp only [hdup0] at horig ⊢
          cases huse : sp.useSlot1 with
          | false =>
            simp only [huse, Bool.false_eq_true, ↓reduceIte, execInstrs] at horig ⊢
            rw [RegFile.set_ne _ sp.rOut0 sp.rPhi _ (Ne.symm hO0P), RegFile.set_self] at horig
            rw [RegFile.set_ne _ sp.rOut0 sp.rExtTup _ (Ne.symm hO0E)]
            cases hdrop : rcDropVal hD .rcPtr (env sp.rExtTup) with
            | none => simp [hdrop] at horig
            | some hFin =>
              simp only [hdrop, ExecResult.returned.injEq] at horig
              simp only [applyPhiArgs, RegFile.set_self]
              rcases horig with ⟨hv1, rfl, rfl, rfl, rfl⟩
              rw [RegFile.set_self] at hv1
              subst hv1
              have hbD := by
                have hd : rcDupVal h (sp.layout.slotKind 0) val0 = some hD := hdup0
                exact rcDupVal_balanced hb hd
              have hbFin := rcDropVal_balanced hbD hdrop
              have hwsFin : ∀ a c, hFin.get? a = some c →
                  PayloadWellScoped AddrCorr.id hFin.cells.length c.payload := by
                -- `rcDupVal` and `rcDropVal` never allocate new cells or alter payloads
                intro a c hget
                -- Note: both `rcDupVal` and `rcDropVal` only modify `rc`/`live`/`dups`/`drops`
                -- so every cell's payload in `hFin` equals its original payload in `h`!
                have hlen_eq : hFin.cells.length = h.cells.length := by
                  have hlenD : hD.cells.length = h.cells.length := dupOneSlotVal_length hdup0
                  -- prove `rcDropVal` preserves length
                  unfold rcDropVal at hdrop
                  cases he : env sp.rExtTup <;> simp only [he] at hdrop
                  all_goals try (cases hdrop)
                  case vPtr addr =>
                    cases hga : hD.get? addr with
                    | none => simp [hga] at hdrop
                    | some ca =>
                      simp only [hga] at hdrop
                      by_cases hcond : (ca.live && decide (0 < ca.rc)) = true
                      · simp only [hcond, ↓reduceIte] at hdrop
                        by_cases hz : (ca.rc - 1 == 0) = true
                        · simp only [hz, ↓reduceIte] at hdrop
                          cases hpay : ca.payload with
                          | leaf _ => simp [hpay] at hdrop; subst hdrop; rw [RcHeap.set_length, hlenD]
                          | bigInt _ => simp [hpay] at hdrop; subst hdrop; rw [RcHeap.set_length, hlenD]
                          | tuple l slots =>
                            rw [hpay] at hdrop
                            have hdt_len : ∀ (vs : List Val) (k : SlotIdx) (hx hy : RcHeap),
                                dropTupleSlots l vs k hx = some hy → hy.cells.length = hx.cells.length := by
                              intro vs
                              induction vs with
                              | nil => intro k hx hy hdt; simp [dropTupleSlots] at hdt; subst hdt; rfl
                              | cons u us ih =>
                                intro k hx hy hdt
                                unfold dropTupleSlots at hdt
                                cases hk : l.slotKind k <;> cases u <;> simp only [hk] at hdt
                                all_goals
                                  try (exact ih (k + 1) hx hy hdt)
                                  try (cases hdt)
                                case rcPtr.vPtr ad =>
                                  cases hs : rcDropSimpleAddr hx ad with
                                  | none => simp [hs] at hdt
                                  | some hx1 =>
                                    simp only [hs] at hdt
                                    rw [ih (k + 1) hx1 hy hdt, rcDropSimpleAddr_length hs]
                                case intBig.vBigInt ad =>
                                  cases hs : rcDropSimpleAddr hx ad with
                                  | none => simp [hs] at hdt
                                  | some hx1 =>
                                    simp only [hs] at hdt
                                    rw [ih (k + 1) hx1 hy hdt, rcDropSimpleAddr_length hs]
                            rw [hdt_len slots 0 _ hFin hdrop, RcHeap.set_length, hlenD]
                        · simp only [hz, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdrop
                          subst hdrop; rw [RcHeap.set_length, hlenD]
                      · simp [hcond] at hdrop
                -- Payload preservation across `rcDupVal` + `rcDropVal`
                have hpay_same : ∃ c0, h.get? a = some c0 ∧ c.payload = c0.payload := by
                  -- helper for rcDupAddr / rcDropSimpleAddr / dropTupleSlots / rcDropVal
                  have hpay_dup : ∀ (hx hy : RcHeap) (ad : Addr), rcDupAddr hx ad = some hy →
                      ∀ x cx, hy.get? x = some cx → ∃ cx0, hx.get? x = some cx0 ∧ cx.payload = cx0.payload := by
                    intro hx hy ad hd x cx hgx
                    unfold rcDupAddr at hd
                    cases hga : hx.get? ad with
                    | none => simp [hga] at hd
                    | some ca =>
                      simp only [hga] at hd
                      by_cases hl : ca.live = true
                      · simp only [hl, ↓reduceIte, Option.some.injEq] at hd
                        subst hd
                        by_cases hxa : x = ad
                        · subst hxa
                          have ha_lt : x < hx.cells.length := (List.getElem?_eq_some_iff.mp hga).1
                          rw [RcHeap.get?_set_self hx x _ ha_lt] at hgx
                          cases hgx; exact ⟨ca, hga, rfl⟩
                        · rw [RcHeap.get?_set_ne hx ad x _ hxa] at hgx
                          exact ⟨cx, hgx, rfl⟩
                      · simp [hl] at hd
                  have hpay_drops : ∀ (hx hy : RcHeap) (ad : Addr), rcDropSimpleAddr hx ad = some hy →
                      ∀ x cx, hy.get? x = some cx → ∃ cx0, hx.get? x = some cx0 ∧ cx.payload = cx0.payload := by
                    intro hx hy ad hd x cx hgx
                    unfold rcDropSimpleAddr at hd
                    cases hga : hx.get? ad with
                    | none => simp [hga] at hd
                    | some ca =>
                      simp only [hga] at hd
                      by_cases hl : (ca.live && decide (0 < ca.rc)) = true
                      · simp only [hl, ↓reduceIte, Option.some.injEq] at hd
                        subst hd
                        by_cases hxa : x = ad
                        · subst hxa
                          have ha_lt : x < hx.cells.length := (List.getElem?_eq_some_iff.mp hga).1
                          rw [RcHeap.get?_set_self hx x _ ha_lt] at hgx
                          cases hgx; exact ⟨ca, hga, rfl⟩
                        · rw [RcHeap.get?_set_ne hx ad x _ hxa] at hgx
                          exact ⟨cx, hgx, rfl⟩
                      · simp [hl] at hd
                  have hpay_dt : ∀ (l : TupleLayout) (vs : List Val) (k : SlotIdx) (hx hy : RcHeap),
                      dropTupleSlots l vs k hx = some hy →
                      ∀ x cx, hy.get? x = some cx → ∃ cx0, hx.get? x = some cx0 ∧ cx.payload = cx0.payload := by
                    intro l vs
                    induction vs with
                    | nil => intro k hx hy hdt x cx hgx; simp [dropTupleSlots] at hdt; subst hdt; exact ⟨cx, hgx, rfl⟩
                    | cons u us ih =>
                      intro k hx hy hdt x cx hgx
                      unfold dropTupleSlots at hdt
                      cases hk : l.slotKind k <;> cases u <;> simp only [hk] at hdt
                      all_goals
                        try (exact ih (k + 1) hx hy hdt x cx hgx)
                        try (cases hdt)
                      case rcPtr.vPtr ad =>
                        cases hs : rcDropSimpleAddr hx ad with
                        | none => simp [hs] at hdt
                        | some hx1 =>
                          simp only [hs] at hdt
                          rcases ih (k + 1) hx1 hy hdt x cx hgx with ⟨cx1, hgx1, hp1⟩
                          rcases hpay_drops hx hx1 ad hs x cx1 hgx1 with ⟨cx0, hgx0, hp0⟩
                          exact ⟨cx0, hgx0, hp1.trans hp0⟩
                      case intBig.vBigInt ad =>
                        cases hs : rcDropSimpleAddr hx ad with
                        | none => simp [hs] at hdt
                        | some hx1 =>
                          simp only [hs] at hdt
                          rcases ih (k + 1) hx1 hy hdt x cx hgx with ⟨cx1, hgx1, hp1⟩
                          rcases hpay_drops hx hx1 ad hs x cx1 hgx1 with ⟨cx0, hgx0, hp0⟩
                          exact ⟨cx0, hgx0, hp1.trans hp0⟩
                  have hpay_D : ∃ cD, hD.get? a = some cD ∧ c.payload = cD.payload := by
                    unfold rcDropVal at hdrop
                    cases he : env sp.rExtTup <;> simp only [he] at hdrop
                    all_goals try (cases hdrop)
                    case vPtr addr =>
                      cases hga : hD.get? addr with
                      | none => simp [hga] at hdrop
                      | some ca =>
                        simp only [hga] at hdrop
                        by_cases hcond : (ca.live && decide (0 < ca.rc)) = true
                        · simp only [hcond, ↓reduceIte] at hdrop
                          let hD1 := hD.set addr { ca with rc := ca.rc - 1, live := decide (0 < ca.rc - 1), drops := ca.drops + 1 }
                          have hpay_D1 : ∀ x cx, hD1.get? x = some cx → ∃ cx0, hD.get? x = some cx0 ∧ cx.payload = cx0.payload := by
                            intro x cx hgx
                            by_cases hxa : x = addr
                            · subst hxa
                              have ha_lt : x < hD.cells.length := (List.getElem?_eq_some_iff.mp hga).1
                              rw [RcHeap.get?_set_self hD x _ ha_lt] at hgx
                              cases hgx; exact ⟨ca, hga, rfl⟩
                            · rw [RcHeap.get?_set_ne hD addr x _ hxa] at hgx
                              exact ⟨cx, hgx, rfl⟩
                          by_cases hz : (ca.rc - 1 == 0) = true
                          · simp only [hz, ↓reduceIte] at hdrop
                            dsimp only [hD1] at hpay_D1
                            cases hpay : ca.payload with
                            | leaf _ =>
                              rw [hpay] at hdrop hpay_D1
                              simp only [Option.some.injEq] at hdrop
                              subst hdrop; exact hpay_D1 a c hget
                            | bigInt _ =>
                              rw [hpay] at hdrop hpay_D1
                              simp only [Option.some.injEq] at hdrop
                              subst hdrop; exact hpay_D1 a c hget
                            | tuple l slots =>
                              rw [hpay] at hdrop hpay_D1
                              simp only at hdrop
                              rcases hpay_dt l slots 0 _ hFin hdrop a c hget with ⟨c1, hg1, hp1⟩
                              rcases hpay_D1 a c1 hg1 with ⟨c0, hg0, hp0⟩
                              exact ⟨c0, hg0, hp1.trans hp0⟩
                          · simp only [hz, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdrop
                            subst hdrop; exact hpay_D1 a c hget
                        · simp [hcond] at hdrop
                  rcases hpay_D with ⟨cD, hgD, hpD⟩
                  unfold dupOneSlotVal rcDupVal at hdup0
                  cases hk0 : sp.layout.slotKind 0 <;> cases hv0 : val0 <;> simp only [hk0, hv0] at hdup0
                  all_goals
                    try (cases hdup0; exact ⟨cD, hgD, hpD⟩)
                    try (cases hdup0)
                  case rcPtr.vPtr ad =>
                    rcases hpay_dup h hD ad hdup0 a cD hgD with ⟨c0, hg0, hp0⟩
                    exact ⟨c0, hg0, hpD.trans hp0⟩
                  case intBig.vBigInt ad =>
                    rcases hpay_dup h hD ad hdup0 a cD hgD with ⟨c0, hg0, hp0⟩
                    exact ⟨c0, hg0, hpD.trans hp0⟩
                rcases hpay_same with ⟨c0, hget0, hpay_eq⟩
                rw [hlen_eq, hpay_eq]
                exact hws_h a c0 hget0
              refine ⟨AddrCorr.id, val0, hFin,
                      rc0 + (if sp.layout.slotKind 0 == .plain then 0 else 1) + 1, alloc0,
                      rfl, HeapSim.refl hFin hbFin hwsFin, Val.mapAddr_id val0,
                      hbFin, hbFin, rfl, Nat.le_refl _, Nat.le_refl _⟩
          | true =>
            simp only [huse, ↓reduceIte] at horig ⊢
            rw [execInstrs_append] at horig ⊢
            dsimp only [execInstrs, stepInstr] at horig ⊢
            rw [RegFile.set_ne _ sp.rOut0 sp.rPhi _ (Ne.symm hO0P), RegFile.set_self] at horig
            rw [RegFile.set_ne _ sp.rOut0 sp.rExtTup _ (Ne.symm hO0E)]
            cases hld1 : loadSlot hD (env sp.rExtTup) 1 with
            | none => simp [hld1] at horig
            | some val1 =>
              simp only [hld1] at horig ⊢
              rw [execInstrs_optDupInstr] at horig ⊢
              dsimp only at horig ⊢
              rw [RegFile.set_self] at horig ⊢
              cases hdup1 : dupOneSlotVal (sp.layout.slotKind 1) val1 hD with
              | none => simp [hdup1] at horig
              | some hE =>
                simp only [hdup1] at horig ⊢
                rw [RegFile.set_ne _ sp.rOut1 sp.rPhi _ (Ne.symm hO1P),
                    RegFile.set_ne _ sp.rOut0 sp.rPhi _ (Ne.symm hO0P),
                    RegFile.set_self] at horig
                rw [RegFile.set_ne _ sp.rOut1 sp.rExtTup _ (Ne.symm hO1E),
                    RegFile.set_ne _ sp.rOut0 sp.rExtTup _ (Ne.symm hO0E)]
                cases hdrop : rcDropVal hE .rcPtr (env sp.rExtTup) with
                | none => simp [hdrop] at horig
                | some hFin =>
                  simp only [hdrop, ExecResult.returned.injEq] at horig
                  simp only [applyPhiArgs]
                  rcases horig with ⟨hv1, rfl, rfl, rfl, rfl⟩
                  rw [RegFile.set_ne _ sp.rOut1 sp.rOut0 _ hO01, RegFile.set_self] at hv1
                  subst hv1
                  have hbD := rcDupVal_balanced hb (by exact hdup0)
                  have hbE := rcDupVal_balanced hbD (by exact hdup1)
                  have hbFin := rcDropVal_balanced hbE hdrop
                  -- Length & payload preservation across `dup0`, `dup1`, `rcDropVal`
                  have hwsFin : ∀ a c, hFin.get? a = some c →
                      PayloadWellScoped AddrCorr.id hFin.cells.length c.payload := by
                    intro a c hget
                    have hlenD : hD.cells.length = h.cells.length := dupOneSlotVal_length hdup0
                    have hlenE : hE.cells.length = hD.cells.length := dupOneSlotVal_length hdup1
                    have hdt_len : ∀ (l : TupleLayout) (vs : List Val) (k : SlotIdx) (hx hy : RcHeap),
                        dropTupleSlots l vs k hx = some hy → hy.cells.length = hx.cells.length := by
                      intro l vs
                      induction vs with
                      | nil => intro k hx hy hdt; simp [dropTupleSlots] at hdt; subst hdt; rfl
                      | cons u us ih =>
                        intro k hx hy hdt
                        unfold dropTupleSlots at hdt
                        cases hk : l.slotKind k <;> cases u <;> simp only [hk] at hdt
                        all_goals
                          try (exact ih (k + 1) hx hy hdt)
                          try (cases hdt)
                        case rcPtr.vPtr ad =>
                          cases hs : rcDropSimpleAddr hx ad with
                          | none => simp [hs] at hdt
                          | some hx1 =>
                            simp only [hs] at hdt
                            rw [ih (k + 1) hx1 hy hdt, rcDropSimpleAddr_length hs]
                        case intBig.vBigInt ad =>
                          cases hs : rcDropSimpleAddr hx ad with
                          | none => simp [hs] at hdt
                          | some hx1 =>
                            simp only [hs] at hdt
                            rw [ih (k + 1) hx1 hy hdt, rcDropSimpleAddr_length hs]
                    have hlen_eq : hFin.cells.length = h.cells.length := by
                      unfold rcDropVal at hdrop
                      cases he : env sp.rExtTup <;> simp only [he] at hdrop
                      all_goals try (cases hdrop)
                      case vPtr addr =>
                        cases hga : hE.get? addr with
                        | none => simp [hga] at hdrop
                        | some ca =>
                          simp only [hga] at hdrop
                          by_cases hcond : (ca.live && decide (0 < ca.rc)) = true
                          · simp only [hcond, ↓reduceIte] at hdrop
                            by_cases hz : (ca.rc - 1 == 0) = true
                            · simp only [hz, ↓reduceIte] at hdrop
                              cases hpay : ca.payload with
                              | leaf _ => simp [hpay] at hdrop; subst hdrop; rw [RcHeap.set_length, hlenE, hlenD]
                              | bigInt _ => simp [hpay] at hdrop; subst hdrop; rw [RcHeap.set_length, hlenE, hlenD]
                              | tuple l slots =>
                                rw [hpay] at hdrop
                                rw [hdt_len l slots 0 _ hFin hdrop, RcHeap.set_length, hlenE, hlenD]
                            · simp only [hz, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdrop
                              subst hdrop; rw [RcHeap.set_length, hlenE, hlenD]
                          · simp [hcond] at hdrop
                    have hpay_dup : ∀ (hx hy : RcHeap) (ad : Addr), rcDupAddr hx ad = some hy →
                        ∀ x cx, hy.get? x = some cx → ∃ cx0, hx.get? x = some cx0 ∧ cx.payload = cx0.payload := by
                      intro hx hy ad hd x cx hgx
                      unfold rcDupAddr at hd
                      cases hga : hx.get? ad with
                      | none => simp [hga] at hd
                      | some ca =>
                        simp only [hga] at hd
                        by_cases hl : ca.live = true
                        · simp only [hl, ↓reduceIte, Option.some.injEq] at hd
                          subst hd
                          by_cases hxa : x = ad
                          · subst hxa
                            have ha_lt : x < hx.cells.length := (List.getElem?_eq_some_iff.mp hga).1
                            rw [RcHeap.get?_set_self hx x _ ha_lt] at hgx
                            cases hgx; exact ⟨ca, hga, rfl⟩
                          · rw [RcHeap.get?_set_ne hx ad x _ hxa] at hgx
                            exact ⟨cx, hgx, rfl⟩
                        · simp [hl] at hd
                    have hpay_dupv : ∀ (hx hy : RcHeap) (k : SlotRcKind) (v : Val),
                        dupOneSlotVal k v hx = some hy →
                        ∀ x cx, hy.get? x = some cx → ∃ cx0, hx.get? x = some cx0 ∧ cx.payload = cx0.payload := by
                      intro hx hy k v hd x cx hgx
                      unfold dupOneSlotVal rcDupVal at hd
                      cases k <;> cases v <;> simp only at hd
                      all_goals
                        try (cases hd; exact ⟨cx, hgx, rfl⟩)
                        try (cases hd)
                      case rcPtr.vPtr ad => exact hpay_dup hx hy ad hd x cx hgx
                      case intBig.vBigInt ad => exact hpay_dup hx hy ad hd x cx hgx
                    have hpay_drops : ∀ (hx hy : RcHeap) (ad : Addr), rcDropSimpleAddr hx ad = some hy →
                        ∀ x cx, hy.get? x = some cx → ∃ cx0, hx.get? x = some cx0 ∧ cx.payload = cx0.payload := by
                      intro hx hy ad hd x cx hgx
                      unfold rcDropSimpleAddr at hd
                      cases hga : hx.get? ad with
                      | none => simp [hga] at hd
                      | some ca =>
                        simp only [hga] at hd
                        by_cases hl : (ca.live && decide (0 < ca.rc)) = true
                        · simp only [hl, ↓reduceIte, Option.some.injEq] at hd
                          subst hd
                          by_cases hxa : x = ad
                          · subst hxa
                            have ha_lt : x < hx.cells.length := (List.getElem?_eq_some_iff.mp hga).1
                            rw [RcHeap.get?_set_self hx x _ ha_lt] at hgx
                            cases hgx; exact ⟨ca, hga, rfl⟩
                          · rw [RcHeap.get?_set_ne hx ad x _ hxa] at hgx
                            exact ⟨cx, hgx, rfl⟩
                        · simp [hl] at hd
                    have hpay_dt : ∀ (l : TupleLayout) (vs : List Val) (k : SlotIdx) (hx hy : RcHeap),
                        dropTupleSlots l vs k hx = some hy →
                        ∀ x cx, hy.get? x = some cx → ∃ cx0, hx.get? x = some cx0 ∧ cx.payload = cx0.payload := by
                      intro l vs
                      induction vs with
                      | nil => intro k hx hy hdt x cx hgx; simp [dropTupleSlots] at hdt; subst hdt; exact ⟨cx, hgx, rfl⟩
                      | cons u us ih =>
                        intro k hx hy hdt x cx hgx
                        unfold dropTupleSlots at hdt
                        cases hk : l.slotKind k <;> cases u <;> simp only [hk] at hdt
                        all_goals
                          try (exact ih (k + 1) hx hy hdt x cx hgx)
                          try (cases hdt)
                        case rcPtr.vPtr ad =>
                          cases hs : rcDropSimpleAddr hx ad with
                          | none => simp [hs] at hdt
                          | some hx1 =>
                            simp only [hs] at hdt
                            rcases ih (k + 1) hx1 hy hdt x cx hgx with ⟨cx1, hgx1, hp1⟩
                            rcases hpay_drops hx hx1 ad hs x cx1 hgx1 with ⟨cx0, hgx0, hp0⟩
                            exact ⟨cx0, hgx0, hp1.trans hp0⟩
                        case intBig.vBigInt ad =>
                          cases hs : rcDropSimpleAddr hx ad with
                          | none => simp [hs] at hdt
                          | some hx1 =>
                            simp only [hs] at hdt
                            rcases ih (k + 1) hx1 hy hdt x cx hgx with ⟨cx1, hgx1, hp1⟩
                            rcases hpay_drops hx hx1 ad hs x cx1 hgx1 with ⟨cx0, hgx0, hp0⟩
                            exact ⟨cx0, hgx0, hp1.trans hp0⟩
                    have hpay_E : ∃ cE, hE.get? a = some cE ∧ c.payload = cE.payload := by
                      unfold rcDropVal at hdrop
                      cases he : env sp.rExtTup <;> simp only [he] at hdrop
                      all_goals try (cases hdrop)
                      case vPtr addr =>
                        cases hga : hE.get? addr with
                        | none => simp [hga] at hdrop
                        | some ca =>
                          simp only [hga] at hdrop
                          by_cases hcond : (ca.live && decide (0 < ca.rc)) = true
                          · simp only [hcond, ↓reduceIte] at hdrop
                            let hE1 := hE.set addr { ca with rc := ca.rc - 1, live := decide (0 < ca.rc - 1), drops := ca.drops + 1 }
                            have hpay_E1 : ∀ x cx, hE1.get? x = some cx → ∃ cx0, hE.get? x = some cx0 ∧ cx.payload = cx0.payload := by
                              intro x cx hgx
                              by_cases hxa : x = addr
                              · subst hxa
                                have ha_lt : x < hE.cells.length := (List.getElem?_eq_some_iff.mp hga).1
                                rw [RcHeap.get?_set_self hE x _ ha_lt] at hgx
                                cases hgx; exact ⟨ca, hga, rfl⟩
                              · rw [RcHeap.get?_set_ne hE addr x _ hxa] at hgx
                                exact ⟨cx, hgx, rfl⟩
                            by_cases hz : (ca.rc - 1 == 0) = true
                            · simp only [hz, ↓reduceIte] at hdrop
                              dsimp only [hE1] at hpay_E1
                              cases hpay : ca.payload with
                              | leaf _ =>
                                rw [hpay] at hdrop hpay_E1
                                simp only [Option.some.injEq] at hdrop
                                subst hdrop; exact hpay_E1 a c hget
                              | bigInt _ =>
                                rw [hpay] at hdrop hpay_E1
                                simp only [Option.some.injEq] at hdrop
                                subst hdrop; exact hpay_E1 a c hget
                              | tuple l slots =>
                                rw [hpay] at hdrop hpay_E1
                                simp only at hdrop
                                rcases hpay_dt l slots 0 _ hFin hdrop a c hget with ⟨c1, hg1, hp1⟩
                                rcases hpay_E1 a c1 hg1 with ⟨c0, hg0, hp0⟩
                                exact ⟨c0, hg0, hp1.trans hp0⟩
                            · simp only [hz, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdrop
                              subst hdrop; exact hpay_E1 a c hget
                          · simp [hcond] at hdrop
                    rcases hpay_E with ⟨cE, hgE, hpE⟩
                    rcases hpay_dupv hD hE (sp.layout.slotKind 1) val1 hdup1 a cE hgE with ⟨cD, hgD, hpD⟩
                    rcases hpay_dupv h hD (sp.layout.slotKind 0) val0 hdup0 a cD hgD with ⟨c0, hg0, hp0⟩
                    rw [hlen_eq, hpE, hpD, hp0]
                    exact hws_h a c0 hg0
                  refine ⟨AddrCorr.id, val0, hFin,
                          rc0 + (if sp.layout.slotKind 0 == .plain then 0 else 1) +
                            (if sp.layout.slotKind 1 == .plain then 0 else 1) + 1, alloc0,
                          ?_, HeapSim.refl hFin hbFin hwsFin, Val.mapAddr_id val0,
                          hbFin, hbFin, rfl, Nat.le_refl _, Nat.le_refl _⟩
                  rw [RegFile.set_ne _ sp.rOut1 sp.rOut0 _ hO01, RegFile.set_self,
                      RegFile.set_ne _ sp.rOut1 sp.rOut0 _ hO01, RegFile.set_self]
  | _ => simp [hc] at horig


/-! ============================================================================
    Part 5: Loop-Carried Tuple/Record SROA & Arbitrary-Iteration Induction Proofs
    ============================================================================ -/

/-- Canonical 2-slot loop-carried tuple layout: slot 0 = plain `i64` accumulator,
    slot 1 = owned `rcPtr` leaf object (replaced on every iteration). -/
def loopPairLayout : TupleLayout :=
  { numSlots := 2, ptrMask := 2, intMask := 0, slotTys := [.tyI64, .tyI64] }

theorem loopPairLayout_wf : loopPairLayout.wf := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro k hk
    have : k = 0 ∨ k = 1 := by simp [loopPairLayout] at hk; omega
    rcases this with rfl | rfl <;> decide
  · intro k hk hmask
    have : k = 0 ∨ k = 1 := by simp [loopPairLayout] at hk; omega
    rcases this with rfl | rfl <;> simp [loopPairLayout, maskBit] at hmask ⊢

theorem loopPairLayout_slotKind_0 : loopPairLayout.slotKind 0 = .plain := rfl
theorem loopPairLayout_slotKind_1 : loopPairLayout.slotKind 1 = .rcPtr := rfl
theorem loopPairLayout_initSlots : loopPairLayout.initSlots = [.vInt 0, .vInt 0] := rfl

/-- Fixed register layout for the 4-block loop-carried tuple CFG
    (distinct non-aliasing SSA registers mirroring `ir_opt_escape_sroa.zed` / `loop_record_sroa.zed`). -/
structure LoopTupleSpec where
  cryptosafe : Bool
  stepVal    : Int
  leafTag    : Int
  deriving DecidableEq, Repr

/-- Register assignments (all pairwise distinct). -/
abbrev LREG_IDX      : Reg := 0
abbrev LREG_LIMIT    : Reg := 1
abbrev LREG_ACC0     : Reg := 2
abbrev LREG_REF0     : Reg := 3
abbrev LREG_PHI_TUP  : Reg := 4
abbrev LREG_PHI_ACC  : Reg := 5
abbrev LREG_PHI_REF  : Reg := 6
abbrev LREG_COND     : Reg := 7
abbrev LREG_STEP     : Reg := 8
abbrev LREG_ONE      : Reg := 9
abbrev LREG_NEXT_ACC : Reg := 10
abbrev LREG_NEXT_IDX : Reg := 11
abbrev LREG_NEXT_REF : Reg := 12
abbrev LREG_NEXT_TUP : Reg := 13
abbrev LREG_OUT      : Reg := 14

/-- Unoptimized 4-block loop CFG carrying a non-escaping 2-slot `(acc, leafRef)` tuple
    across the loop backedge:
    - Block 0 (preheader): allocates initial tuple `(rAcc0, rRef0)`, jumps to header (Block 1).
    - Block 1 (header): `rIdx < rLimit` → Block 2 (body), else Block 3 (exit).
    - Block 2 (body): loads `acc`, computes `acc + step`, `idx + 1`, allocates fresh leaf,
      allocates next tuple, drops old tuple (recursively dropping old leaf), loops to Block 1.
    - Block 3 (exit): loads final `acc`, drops final tuple (recursively dropping final leaf), returns. -/
def buildLoopTupleOrig (sp : LoopTupleSpec) : CfgFunc :=
  let bPre : BasicBlock :=
    { params := []
    , instrs := [.tupleAlloc LREG_NEXT_TUP loopPairLayout,
                 .tupleStore LREG_NEXT_TUP 0 LREG_ACC0,
                 .tupleStore LREG_NEXT_TUP 1 LREG_REF0]
    , term := .jmp 1 [{ dst := LREG_PHI_TUP, src := LREG_NEXT_TUP }] }
  let bHdr : BasicBlock :=
    { params := [LREG_IDX, LREG_PHI_TUP]
    , instrs := [.cmpLt LREG_COND LREG_IDX LREG_LIMIT]
    , term := .br LREG_COND 2 [] 3 [] }
  let bBody : BasicBlock :=
    { params := []
    , instrs := [.tupleLoad LREG_PHI_ACC LREG_PHI_TUP 0,
                 .constI64 LREG_STEP sp.stepVal,
                 .addI64 LREG_NEXT_ACC LREG_PHI_ACC LREG_STEP,
                 .constI64 LREG_ONE 1,
                 .addI64 LREG_NEXT_IDX LREG_IDX LREG_ONE,
                 .allocLeaf LREG_NEXT_REF sp.leafTag,
                 .tupleAlloc LREG_NEXT_TUP loopPairLayout,
                 .tupleStore LREG_NEXT_TUP 0 LREG_NEXT_ACC,
                 .tupleStore LREG_NEXT_TUP 1 LREG_NEXT_REF,
                 .rcDrop LREG_PHI_TUP .rcPtr]
    , term := .jmp 1 [{ dst := LREG_IDX, src := LREG_NEXT_IDX },
                      { dst := LREG_PHI_TUP, src := LREG_NEXT_TUP }] }
  let bExit : BasicBlock :=
    { params := []
    , instrs := [.tupleLoad LREG_OUT LREG_PHI_TUP 0,
                 .rcDrop LREG_PHI_TUP .rcPtr]
    , term := .ret LREG_OUT }
  { blocks := [bPre, bHdr, bBody, bExit], entry := 0, cryptosafe := sp.cryptosafe }

/-- SROA-transformed 4-block loop CFG:
    - Respects `@cryptosafe` gate.
    - Eliminates preheader tuple allocation, per-iteration tuple allocation, and all tuple loads/stores.
    - Carries `(LREG_PHI_ACC, LREG_PHI_REF)` directly as scalar block parameters and emits
      explicit `rcDrop LREG_PHI_REF .rcPtr` on overwrite (body) and on loop exit. -/
def buildLoopTupleSroa (sp : LoopTupleSpec) : CfgFunc :=
  if sp.cryptosafe then buildLoopTupleOrig sp
  else
    let bPre : BasicBlock :=
      { params := []
      , instrs := []
      , term := .jmp 1 [{ dst := LREG_PHI_ACC, src := LREG_ACC0 },
                        { dst := LREG_PHI_REF, src := LREG_REF0 }] }
    let bHdr : BasicBlock :=
      { params := [LREG_IDX, LREG_PHI_ACC, LREG_PHI_REF]
      , instrs := [.cmpLt LREG_COND LREG_IDX LREG_LIMIT]
      , term := .br LREG_COND 2 [] 3 [] }
    let bBody : BasicBlock :=
      { params := []
      , instrs := [.constI64 LREG_STEP sp.stepVal,
                   .addI64 LREG_NEXT_ACC LREG_PHI_ACC LREG_STEP,
                   .constI64 LREG_ONE 1,
                   .addI64 LREG_NEXT_IDX LREG_IDX LREG_ONE,
                   .allocLeaf LREG_NEXT_REF sp.leafTag,
                   .rcDrop LREG_PHI_REF .rcPtr]
      , term := .jmp 1 [{ dst := LREG_IDX, src := LREG_NEXT_IDX },
                        { dst := LREG_PHI_ACC, src := LREG_NEXT_ACC },
                        { dst := LREG_PHI_REF, src := LREG_NEXT_REF }] }
    let bExit : BasicBlock :=
      { params := []
      , instrs := [.rcDrop LREG_PHI_REF .rcPtr]
      , term := .ret LREG_PHI_ACC }
    { blocks := [bPre, bHdr, bBody, bExit], entry := 0, cryptosafe := false }

/-- Inductive loop-header invariant relating the original and SROA executions at block 1:
    - `hOrig` has an active eliminated tuple at `bp` holding `[.vInt acc, .vPtr leafA1]`,
    - `hOpt` matches `hOrig` via `HeapSimActive corr bp loopPairLayout [.vInt acc, .vPtr leafA1]`,
    - `leafA1` is a live leaf cell in `hOrig` with `corr.elim leafA1 = false`,
    - `env1` holds `LREG_PHI_TUP = .vPtr bp`, `LREG_IDX = .vInt idx`, `LREG_LIMIT = .vInt limit`,
    - `env2` holds `LREG_PHI_ACC = .vInt acc`, `LREG_PHI_REF = .vPtr (corr.fwd leafA1)`,
      `LREG_IDX = .vInt idx`, `LREG_LIMIT = .vInt limit`. -/
structure LoopHeaderRel (corr : AddrCorr) (bp leafA1 : Addr)
    (idx limit acc : Int) (st1 st2 : ExecState) : Prop where
  hact       : HeapSimActive corr bp loopPairLayout [.vInt acc, .vPtr leafA1] st1.heap st2.heap
  leaf_lt    : leafA1 < st1.heap.cells.length
  leaf_nel   : corr.elim leafA1 = false
  leaf_live  : ∃ cLeaf tag, st1.heap.get? leafA1 = some cLeaf ∧
               cLeaf.live = true ∧ 0 < cLeaf.rc ∧ cLeaf.payload = .leaf tag
  idx1       : st1.regs LREG_IDX = .vInt idx
  idx2       : st2.regs LREG_IDX = .vInt idx
  lim1       : st1.regs LREG_LIMIT = .vInt limit
  lim2       : st2.regs LREG_LIMIT = .vInt limit
  tup1       : st1.regs LREG_PHI_TUP = .vPtr bp
  acc2       : st2.regs LREG_PHI_ACC = .vInt acc
  ref2       : st2.regs LREG_PHI_REF = .vPtr (corr.fwd leafA1)
  obs_eq     : st1.obs = st2.obs

/-- Helper: `allocLeaf` in `HeapSimActive` preserves `HeapSimActive` and extends `corr` with the
    new leaf address pair! -/
theorem HeapSimActive.alloc_leaf_pair {corr : AddrCorr} {bp : Addr} {layout : TupleLayout}
    {slots : List Val} {h1 h2 : RcHeap} (tag : Int)
    (hact : HeapSimActive corr bp layout slots h1 h2) :
    let r1 := h1.alloc (.leaf tag)
    let r2 := h2.alloc (.leaf tag)
    HeapSimActive (corr.extendPair r1.2 r2.2) bp layout slots r1.1 r2.1 := by
  dsimp only
  let a1 := h1.cells.length
  let a2 := h2.cells.length
  let corr' := corr.extendPair a1 a2
  change HeapSimActive corr' bp layout slots (h1.alloc (.leaf tag)).1 (h2.alloc (.leaf tag)).1
  rcases hact.bp_cell with ⟨cbp, hget_bp, hrc_bp, hlive_bp, hpay_bp⟩
  have hbp_lt : bp < a1 := (List.getElem?_eq_some_iff.mp hget_bp).1
  have hbp_ne : bp ≠ a1 := Nat.ne_of_lt hbp_lt
  refine ⟨RcHeap.alloc_balanced h1 _ hact.bal1,
          RcHeap.alloc_balanced h2 _ hact.bal2,
          by simp [corr', AddrCorr.extendPair, hbp_ne, hact.bp_elim],
          ⟨cbp, by rw [RcHeap.alloc_get?_old h1 _ bp hbp_lt]; exact hget_bp, hrc_bp, hlive_bp, hpay_bp⟩,
          by rw [RcHeap.alloc_liveCount, RcHeap.alloc_liveCount, hact.liveCount_rel],
          ?_, ?_⟩
  · intro a c1 hget hne_bp
    by_cases ha : a < a1
    · have hget_old : h1.get? a = some c1 := by
        rw [RcHeap.alloc_get?_old h1 _ a ha] at hget; exact hget
      have hne1 : a ≠ a1 := Nat.ne_of_lt ha
      have helim : corr'.elim a = corr.elim a := by simp [corr', AddrCorr.extendPair, hne1]
      rw [helim]
      have hf := hact.fwd_ok a c1 hget_old hne_bp
      cases he : corr.elim a
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at hf ⊢
        rcases hf with ⟨hlt2, hbwd, hws, c2, hget2, hrc, hlive, hpay⟩
        have hne2 : corr.fwd a ≠ a2 := Nat.ne_of_lt hlt2
        have hfwd : corr'.fwd a = corr.fwd a := by simp [corr', AddrCorr.extendPair, hne1]
        have hbwd' : corr'.bwd (corr'.fwd a) = a := by
          rw [hfwd]; simp [corr', AddrCorr.extendPair, hne2, hbwd]
        refine ⟨?_, hbwd', ?_, c2, ?_, hrc, hlive, ?_⟩
        · rw [hfwd]; simp only [RcHeap.alloc, List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt hlt2
        · simp only [RcHeap.alloc, List.length_append, List.length_singleton]
          exact hws.mono_extendPair
        · rw [hfwd, RcHeap.alloc_get?_old h2 _ (corr.fwd a) hlt2]; exact hget2
        · rw [show corr'.fwd = (corr.extendPair a1 a2).fwd from rfl]
          rw [hws.mapAddr_extendPair]; exact hpay
      · simp only [he, ↓reduceIte] at hf ⊢
        exact hf
    · have hlen : a < a1 + 1 := by
        have h := (List.getElem?_eq_some_iff.mp hget).1
        simp [RcHeap.alloc] at h; exact h
      have heq : a = a1 := Nat.eq_of_le_of_lt_succ (Nat.le_of_not_lt ha) hlen
      subst heq
      have hnew := RcHeap.alloc_get?_new h1 (.leaf tag)
      dsimp only [RcHeap.alloc] at hnew hget
      rw [hnew] at hget
      cases hget
      simp only [corr', AddrCorr.extendPair, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
      refine ⟨by simp [RcHeap.alloc, a2], by simp, trivial,
              { rc := 1, live := true, dups := 0, drops := 0, payload := .leaf tag },
              RcHeap.alloc_get?_new h2 (.leaf tag), rfl, rfl, rfl⟩
  · intro b hb
    simp only [RcHeap.alloc, List.length_append, List.length_singleton] at hb ⊢
    by_cases hlt : b < a2
    · have hne2 : b ≠ a2 := Nat.ne_of_lt hlt
      have hb' := hact.bwd_ok b hlt
      have hne1 : corr.bwd b ≠ a1 := Nat.ne_of_lt hb'.1
      refine ⟨?_, ?_, ?_⟩
      · simp [corr', AddrCorr.extendPair, hne2]; exact Nat.lt_succ_of_lt hb'.1
      · simp [corr', AddrCorr.extendPair, hne2, hne1, hb'.2.1]
      · simp [corr', AddrCorr.extendPair, hne2, hne1, hb'.2.2]
    · have heq : b = a2 := Nat.eq_of_le_of_lt_succ (Nat.le_of_not_lt hlt) hb
      subst heq
      simp [corr', AddrCorr.extendPair, a1]

/-- Loop Induction Theorem (arbitrary `n : Nat` remaining iterations):
    Starting from any `LoopHeaderRel` at Block 1 with `limit - idx = n`, executing
    `buildLoopTupleOrig sp` and `buildLoopTupleSroa sp` with fuel `2 * n + 2` BOTH terminate
    and produce:
      1. Identical observable return value `.vInt (acc + Int.ofNat n * sp.stepVal)`,
      2. Identical observable trace `obs`,
      3. Quiescent `HeapSim corr' h1' h2'` (both Perceus-balanced, ZERO leaks: `h1'.liveCount = h2'.liveCount`),
      4. Exact allocation savings `alloc2' + (n + 1) = alloc1'` (when `alloc2 + 1 = alloc1` at entry)
         and identical RC count `rc2' = rc1'`. -/
theorem loop_sroa_iter_sound (sp : LoopTupleSpec) (hcry : sp.cryptosafe = false) :
    ∀ (n : Nat) (corr : AddrCorr) (bp leafA1 : Addr) (idx limit acc : Int)
      (st1 st2 : ExecState),
      limit - idx = Int.ofNat n →
      LoopHeaderRel corr bp leafA1 idx limit acc st1 st2 →
      ∃ (corr' : AddrCorr) (h1' h2' : RcHeap),
        execCfg (buildLoopTupleOrig sp) (2 * n + 2) 1 st1 =
          .returned (.vInt (acc + Int.ofNat n * sp.stepVal)) h1' st1.obs
            (st1.rcOps + n + 1) (st1.allocs + 2 * n) ∧
        execCfg (buildLoopTupleSroa sp) (2 * n + 2) 1 st2 =
          .returned (.vInt (acc + Int.ofNat n * sp.stepVal)) h2' st2.obs
            (st2.rcOps + n + 1) (st2.allocs + n) ∧
        HeapSim corr' h1' h2' ∧
        h1'.liveCount = h2'.liveCount
  | 0, corr, bp, leafA1, idx, limit, acc, st1, st2, hdiff, hrel => by
    -- Base case `n = 0`: `idx ≥ limit`, header branches directly to exit (Block 3).
    have hnotlt : ¬ (idx < limit) := by change limit - idx = 0 at hdiff; omega
    have hload0 : loadSlot st1.heap (.vPtr bp) 0 = some (.vInt acc) := by
      rw [hrel.hact.load_elim_tuple (by decide)]; rfl
    rcases hrel.hact.kill_bp_cell with ⟨cbp, hget_bp, hrc_bp, hlive_bp, hpay_bp, hsim0⟩
    rcases hrel.leaf_live with ⟨cLeaf, tag, hget_leaf, hlive_leaf, hpos_leaf, hpay_leaf⟩
    have hleaf_ne_bp : leafA1 ≠ bp := by
      intro heq; subst heq; have hnel := hrel.leaf_nel; rw [hrel.hact.bp_elim] at hnel; cases hnel
    -- Dropping `leafA1` in `h1_0` and `corr.fwd leafA1` in `st2.heap`
    let h1_0 := st1.heap.set bp { cbp with rc := 0, live := false, drops := cbp.drops + 1 }
    have hget_leaf0 : h1_0.get? leafA1 = some cLeaf := by
      dsimp only [h1_0]
      rw [RcHeap.get?_set_ne st1.heap bp leafA1 _ hleaf_ne_bp]
      exact hget_leaf
    let cLeaf0' : HeapCell := { cLeaf with rc := cLeaf.rc - 1, live := decide (0 < cLeaf.rc - 1), drops := cLeaf.drops + 1 }
    have hdrop_leaf1 : rcDropSimpleAddr h1_0 leafA1 = some (h1_0.set leafA1 cLeaf0') := by
      unfold rcDropSimpleAddr
      simp [hget_leaf0, hlive_leaf, hpos_leaf, cLeaf0']
    rcases hsim0.rcDropSimpleAddr_lockstep hrel.leaf_nel hdrop_leaf1 with
      ⟨h2', hdrop_leaf2, hsimFin⟩
    -- Show `rcDropVal st2.heap .rcPtr (.vPtr (corr.fwd leafA1)) = some h2'`
    have hdrop2_val : rcDropVal st2.heap .rcPtr (.vPtr (corr.fwd leafA1)) = some h2' := by
      have hf := hsim0.fwd_ok leafA1 cLeaf hget_leaf0
      simp only [hrel.leaf_nel, Bool.false_eq_true, ↓reduceIte] at hf
      rcases hf with ⟨_, _, _, c2, hget2, hrc2, hlive2, hpay2⟩
      have hpay2_leaf : c2.payload = .leaf tag := by
        rw [← hpay2, hpay_leaf]; rfl
      unfold rcDropVal
      unfold rcDropSimpleAddr at hdrop_leaf2
      simp only [hget2] at hdrop_leaf2 ⊢
      have hcond2 : (c2.live && decide (0 < c2.rc)) = true := by
        rw [← hlive2, ← hrc2]; simp [hlive_leaf, hpos_leaf]
      simp only [hcond2, ↓reduceIte] at hdrop_leaf2 ⊢
      by_cases hz : (c2.rc - 1 == 0) = true
      · simp only [hz, ↓reduceIte]; rw [hpay2_leaf] at hdrop_leaf2 ⊢; exact hdrop_leaf2
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]; exact hdrop_leaf2
    -- Evaluate original and SROA CFGs
    refine ⟨corr, _, h2', ?_, ?_, hsimFin, hsimFin.liveCount_eq⟩
    · unfold buildLoopTupleOrig
      dsimp only [execCfg, execInstrs, stepInstr, List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [hrel.idx1, hrel.lim1]
      simp only [hnotlt, ↓reduceIte, RegFile.set_self, bne_self_eq_false, Bool.false_eq_true,
        applyPhiArgs]
      rw [RegFile.set_ne _ LREG_COND LREG_PHI_TUP _ (by decide), hrel.tup1, hload0]
      dsimp only
      rw [RegFile.set_ne _ LREG_OUT LREG_PHI_TUP _ (by decide),
          RegFile.set_ne _ LREG_COND LREG_PHI_TUP _ (by decide), hrel.tup1]
      unfold rcDropVal
      simp only [hget_bp, hlive_bp, hrc_bp, Nat.zero_lt_one, decide_true, Bool.and_self,
        ↓reduceIte, Nat.sub_self, beq_self_eq_true, Nat.lt_irrefl, decide_false]
      have h1_0_eq : st1.heap.set bp { cbp with rc := 0, live := false, drops := cbp.drops + 1 } = h1_0 := rfl
      rw [h1_0_eq, hpay_bp]
      simp only [dropTupleSlots, Nat.zero_add, loopPairLayout_slotKind_0, loopPairLayout_slotKind_1]
      rw [hdrop_leaf1]
      simp only [RegFile.set_self, Nat.add_zero, Nat.mul_zero]; congr 2; change acc = acc + 0 * sp.stepVal; omega
    · unfold buildLoopTupleSroa
      simp only [hcry, Bool.false_eq_true, ↓reduceIte]
      dsimp only [execCfg, execInstrs, stepInstr, List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [hrel.idx2, hrel.lim2]
      simp only [hnotlt, ↓reduceIte, RegFile.set_self, bne_self_eq_false, Bool.false_eq_true,
        applyPhiArgs]
      rw [RegFile.set_ne _ LREG_COND LREG_PHI_REF _ (by decide), hrel.ref2, hdrop2_val]
      simp only [RegFile.set_ne _ LREG_COND LREG_PHI_ACC _ (by decide), hrel.acc2, Nat.add_zero]; congr 2; change acc = acc + 0 * sp.stepVal; omega
  | n + 1, corr, bp, leafA1, idx, limit, acc, st1, st2, hdiff, hrel => by
    -- Inductive step `n + 1`: `idx < limit`, execute 1 iteration of Body (Block 2) and apply IH!
    have hlt : idx < limit := by change limit - idx = (n : Int) + 1 at hdiff; omega
    have hload0 : loadSlot st1.heap (.vPtr bp) 0 = some (.vInt acc) := by
      rw [hrel.hact.load_elim_tuple (by decide)]; rfl
    rcases hrel.leaf_live with ⟨cLeaf, tag, hget_leaf, hlive_leaf, hpos_leaf, hpay_leaf⟩
    have hleaf_ne_bp : leafA1 ≠ bp := by
      intro heq; subst heq; have hnel := hrel.leaf_nel; rw [hrel.hact.bp_elim] at hnel; cases hnel
    -- Step 1: Lockstep `allocLeaf` of next leaf at `(newLeaf1, newLeaf2)`
    let newLeaf1 := st1.heap.cells.length
    let newLeaf2 := st2.heap.cells.length
    let h1A := (st1.heap.alloc (.leaf sp.leafTag)).1
    let h2A := (st2.heap.alloc (.leaf sp.leafTag)).1
    let corrA := corr.extendPair newLeaf1 newLeaf2
    have hactA : HeapSimActive corrA bp loopPairLayout [.vInt acc, .vPtr leafA1] h1A h2A :=
      hrel.hact.alloc_leaf_pair sp.leafTag
    -- Step 2: `h1A` allocates next tuple at `bpNext = h1A.cells.length`, stores `(acc + step, newLeaf1)`,
    -- then drops old tuple `bp` (recursively dropping `leafA1`), while `h2A` drops `corr.fwd leafA1`!
    let bpNext := h1A.cells.length
    let h1B := (h1A.alloc (.tuple loopPairLayout loopPairLayout.initSlots)).1
    have hbpNext_lt : bpNext < h1B.cells.length := by simp [h1B, RcHeap.alloc, bpNext]
    let cellT0 : HeapCell := { rc := 1, live := true, dups := 0, drops := 0, payload := .tuple loopPairLayout [.vInt (acc + sp.stepVal), .vInt 0] }
    have hstore0_res : storeSlot h1B (.vPtr bpNext) 0 (.vInt (acc + sp.stepVal)) = some (h1B.set bpNext cellT0) := by
      unfold storeSlot
      dsimp only
      have hnew : h1B.get? bpNext = some { rc := 1, live := true, dups := 0, drops := 0, payload := .tuple loopPairLayout loopPairLayout.initSlots } :=
        RcHeap.alloc_get?_new h1A (.tuple loopPairLayout loopPairLayout.initSlots)
      rw [hnew]
      rfl
    let h1C := h1B.set bpNext cellT0
    let cellT1 : HeapCell := { rc := 1, live := true, dups := 0, drops := 0, payload := .tuple loopPairLayout [.vInt (acc + sp.stepVal), .vPtr newLeaf1] }
    have hstore1_res : storeSlot h1C (.vPtr bpNext) 1 (.vPtr newLeaf1) = some (h1C.set bpNext cellT1) := by
      unfold storeSlot
      dsimp only
      have hg := RcHeap.get?_set_self h1B bpNext cellT0 hbpNext_lt
      simp only [h1C] at hg ⊢
      rw [hg]
      rfl
    let h1D := h1C.set bpNext cellT1
    -- Now kill old `bp` in `h1D` and drop `leafA1` in `h1D`, matching drop of `corr.fwd leafA1` in `h2A`!
    rcases hactA.kill_bp_cell with ⟨cbp, hget_bpA, hrc_bp, hlive_bp, hpay_bp, hsimA0⟩
    have hbp_lt_A : bp < bpNext := (List.getElem?_eq_some_iff.mp hget_bpA).1
    have hbp_ne_next : bp ≠ bpNext := Nat.ne_of_lt hbp_lt_A
    have hleaf_lt_A : leafA1 < bpNext := by
      have hlenA : h1A.cells.length = st1.heap.cells.length + 1 := by simp [h1A, RcHeap.alloc]
      exact Nat.lt_trans hrel.leaf_lt (by dsimp only [bpNext]; omega)
    have hleaf_ne_next : leafA1 ≠ bpNext := Nat.ne_of_lt hleaf_lt_A
    have hleaf_ne_new : leafA1 ≠ newLeaf1 := Nat.ne_of_lt hrel.leaf_lt
    have hget_bpD : h1D.get? bp = some cbp := by
      dsimp only [h1D, h1C, h1B]
      rw [RcHeap.get?_set_ne _ bpNext bp _ hbp_ne_next,
          RcHeap.get?_set_ne _ bpNext bp _ hbp_ne_next,
          RcHeap.alloc_get?_old h1A _ bp hbp_lt_A]
      exact hget_bpA
    let h1E0 := h1D.set bp { cbp with rc := 0, live := false, drops := cbp.drops + 1 }
    have hget_leafE0 : h1E0.get? leafA1 = some cLeaf := by
      dsimp only [h1E0, h1D, h1C, h1B, h1A]
      rw [RcHeap.get?_set_ne _ bp leafA1 _ hleaf_ne_bp,
          RcHeap.get?_set_ne _ bpNext leafA1 _ hleaf_ne_next,
          RcHeap.get?_set_ne _ bpNext leafA1 _ hleaf_ne_next,
          RcHeap.alloc_get?_old _ _ leafA1 hleaf_lt_A,
          RcHeap.alloc_get?_old _ _ leafA1 hrel.leaf_lt]
      exact hget_leaf
    let cLeaf' : HeapCell :=
      { cLeaf with rc := cLeaf.rc - 1, live := decide (0 < cLeaf.rc - 1), drops := cLeaf.drops + 1 }
    have hdrop_leafE0 : rcDropSimpleAddr h1E0 leafA1 = some (h1E0.set leafA1 cLeaf') := by
      unfold rcDropSimpleAddr
      simp [hget_leafE0, hlive_leaf, hpos_leaf, cLeaf']
    let h1Next := h1E0.set leafA1 cLeaf'
    -- Meanwhile on `h2A`, drop `corr.fwd leafA1` (which equals `corrA.fwd leafA1`)
    have hcorrA_leaf_nel : corrA.elim leafA1 = false := by
      simp [corrA, AddrCorr.extendPair, hleaf_ne_new, hrel.leaf_nel]
    have hcorrA_leaf_fwd : corrA.fwd leafA1 = corr.fwd leafA1 := by
      simp [corrA, AddrCorr.extendPair, hleaf_ne_new]
    let h1A0 := h1A.set bp { cbp with rc := 0, live := false, drops := cbp.drops + 1 }
    have hget_leafA0 : h1A0.get? leafA1 = some cLeaf := by
      dsimp only [h1A0, h1A]
      rw [RcHeap.get?_set_ne _ bp leafA1 _ hleaf_ne_bp,
          RcHeap.alloc_get?_old _ _ leafA1 hrel.leaf_lt]
      exact hget_leaf
    have hdrop_leafA0 : rcDropSimpleAddr h1A0 leafA1 = some (h1A0.set leafA1 cLeaf') := by
      unfold rcDropSimpleAddr
      simp [hget_leafA0, hlive_leaf, hpos_leaf, cLeaf']
    rcases hsimA0.rcDropSimpleAddr_lockstep hcorrA_leaf_nel hdrop_leafA0 with
      ⟨h2Next, hdrop_leaf2A, hsimAfterDrop⟩
    -- Prove `rcDropVal h2A .rcPtr (.vPtr (corr.fwd leafA1)) = some h2Next`
    have hdrop2A_val : rcDropVal h2A .rcPtr (.vPtr (corr.fwd leafA1)) = some h2Next := by
      rw [← hcorrA_leaf_fwd]
      have hf := hsimA0.fwd_ok leafA1 cLeaf hget_leafA0
      simp only [hcorrA_leaf_nel, Bool.false_eq_true, ↓reduceIte] at hf
      rcases hf with ⟨_, _, _, c2, hget2, hrc2, hlive2, hpay2⟩
      have hpay2_leaf : c2.payload = .leaf tag := by rw [← hpay2, hpay_leaf]; rfl
      unfold rcDropVal
      unfold rcDropSimpleAddr at hdrop_leaf2A
      simp only [hget2] at hdrop_leaf2A ⊢
      have hcond2 : (c2.live && decide (0 < c2.rc)) = true := by
        rw [← hlive2, ← hrc2]; simp [hlive_leaf, hpos_leaf]
      simp only [hcond2, ↓reduceIte] at hdrop_leaf2A ⊢
      by_cases hz : (c2.rc - 1 == 0) = true
      · simp only [hz, ↓reduceIte]; rw [hpay2_leaf] at hdrop_leaf2A ⊢; exact hdrop_leaf2A
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]; exact hdrop_leaf2A
    -- Relate `h1Next` to `(h1A0.set leafA1 cLeaf')` extended by the new active tuple at `bpNext`!
    -- Notice `h1Next` has the exact same cells as `((h1A0.set leafA1 cLeaf').alloc (.tuple ...))`!
    have h1Next_eq : h1Next =
        { cells := (h1A0.set leafA1 cLeaf').cells ++
            [{ rc := 1, live := true, dups := 0, drops := 0,
               payload := .tuple loopPairLayout [.vInt (acc + sp.stepVal), .vPtr newLeaf1] }] } := by
      have hset_last : ∀ (xs : List HeapCell) (x y : HeapCell),
          (xs ++ [x]).set xs.length y = xs ++ [y] := by
        intro xs x y
        induction xs with
        | nil => rfl
        | cons hd tl ih => simp [ih]
      have hset_left : ∀ (xs : List HeapCell) (x : HeapCell) (i : Nat) (v : HeapCell),
          i < xs.length → (xs ++ [x]).set i v = (xs.set i v) ++ [x] := by
        intro xs x i v hi
        induction xs generalizing i with
        | nil => simp at hi
        | cons hd tl ih =>
          cases i with
          | zero => rfl
          | succ k => simp [ih k (Nat.lt_of_succ_lt_succ hi)]
      let cs := h1A.cells
      let cInit : HeapCell := { rc := 1, live := true, dups := 0, drops := 0, payload := .tuple loopPairLayout loopPairLayout.initSlots }
      let cDead : HeapCell := { cbp with rc := 0, live := false, drops := cbp.drops + 1 }
      have hcells : ((((cs ++ [cInit]).set cs.length cellT0).set cs.length cellT1).set bp cDead).set leafA1 cLeaf' =
          ((cs.set bp cDead).set leafA1 cLeaf') ++ [cellT1] := by
        rw [hset_last cs cInit cellT0, hset_last cs cellT0 cellT1]
        have hbp_lt' : bp < cs.length := hbp_lt_A
        have hleaf_lt' : leafA1 < (cs.set bp cDead).length := by
          rw [List.length_set]; exact hleaf_lt_A
        rw [hset_left cs cellT1 bp cDead hbp_lt', hset_left (cs.set bp cDead) cellT1 leafA1 cLeaf' hleaf_lt']
      exact congrArg RcHeap.mk hcells
    -- Establish `HeapSimActive (corrA.extendElim bpNext) bpNext loopPairLayout [.vInt (acc + sp.stepVal), .vPtr newLeaf1] h1Next h2Next`!
    let corrNext := corrA.extendElim bpNext
    have hactNext_raw := hsimAfterDrop.alloc_elim_tuple loopPairLayout
    have hlen_drop : (h1A0.set leafA1 cLeaf').cells.length = bpNext := by
      simp [h1A0, bpNext, RcHeap.set_length]
    have hactNext : HeapSimActive corrNext bpNext loopPairLayout
        [.vInt (acc + sp.stepVal), .vPtr newLeaf1] h1Next h2Next := by
      have hst0 := hactNext_raw.store_elim_tuple (slot := 0) (v := .vInt (acc + sp.stepVal))
        (by decide) (by decide)
      rcases hst0 with ⟨hT1, hsT1, hactT1⟩
      have hst1 := hactT1.store_elim_tuple (slot := 1) (v := .vPtr newLeaf1)
        (by decide) (by simp [loopPairLayout, TupleLayout.initSlots])
      rcases hst1 with ⟨hT2, hsT2, hactT2⟩
      have hT2_eq : hT2 = h1Next := by
        rw [h1Next_eq]
        unfold storeSlot at hsT1 hsT2
        dsimp only at hsT1 hsT2
        have hsT1_eq : hT1 = ((h1A0.set leafA1 cLeaf').alloc (.tuple loopPairLayout loopPairLayout.initSlots)).1.set
            (h1A0.set leafA1 cLeaf').cells.length cellT0 := by
          have hg0 := RcHeap.alloc_get?_new (h1A0.set leafA1 cLeaf') (.tuple loopPairLayout loopPairLayout.initSlots)
          rw [hg0] at hsT1
          simp [loopPairLayout, TupleLayout.initSlots] at hsT1
          exact hsT1.symm
        subst hsT1_eq
        have hlt_a : (h1A0.set leafA1 cLeaf').cells.length <
            ((h1A0.set leafA1 cLeaf').alloc (.tuple loopPairLayout loopPairLayout.initSlots)).1.cells.length := by
          simp [RcHeap.alloc]
        have hsnd : ((h1A0.set leafA1 cLeaf').alloc (.tuple loopPairLayout loopPairLayout.initSlots)).2 =
            (h1A0.set leafA1 cLeaf').cells.length := rfl
        rw [hsnd] at hsT2
        have hg1 := RcHeap.get?_set_self _ (h1A0.set leafA1 cLeaf').cells.length cellT0 hlt_a
        rw [hg1] at hsT2
        simp [cellT0, loopPairLayout] at hsT2
        subst hsT2
        cases h1A0.set leafA1 cLeaf' with
        | mk cs =>
          have hset_last : ∀ (xs : List HeapCell) (x y : HeapCell),
              (xs ++ [x]).set xs.length y = xs ++ [y] := by
            intro xs x y
            induction xs with
            | nil => rfl
            | cons hd tl ih => simp [ih]
          simp only [RcHeap.alloc, RcHeap.set, RcHeap.mk.injEq]
          rw [hset_last cs _ _, hset_last cs _ _]
          rfl
      have hbp_eq : ((h1A0.set leafA1 cLeaf').alloc (.tuple loopPairLayout loopPairLayout.initSlots)).2 = bpNext := by
        simpa [RcHeap.alloc] using hlen_drop
      rw [← hT2_eq]
      have hactT2' : HeapSimActive (corrA.extendElim bpNext) bpNext loopPairLayout
          ((loopPairLayout.initSlots.set 0 (.vInt (acc + sp.stepVal))).set 1 (.vPtr newLeaf1)) hT2 h2Next := by
        rwa [hbp_eq] at hactT2
      exact hactT2'
    -- Build next-iteration `ExecState`s and apply IH on `n`!
    let env1Body : RegFile :=
      (((((((st1.regs.set LREG_COND (.vInt 1)).set LREG_PHI_ACC (.vInt acc)).set LREG_STEP (.vInt sp.stepVal)).set
        LREG_NEXT_ACC (.vInt (acc + sp.stepVal))).set LREG_ONE (.vInt 1)).set LREG_NEXT_IDX (.vInt (idx + 1))).set
        LREG_NEXT_REF (.vPtr newLeaf1)).set LREG_NEXT_TUP (.vPtr bpNext)
    let env2Body : RegFile :=
      (((((st2.regs.set LREG_COND (.vInt 1)).set LREG_STEP (.vInt sp.stepVal)).set
        LREG_NEXT_ACC (.vInt (acc + sp.stepVal))).set LREG_ONE (.vInt 1)).set LREG_NEXT_IDX (.vInt (idx + 1))).set
        LREG_NEXT_REF (.vPtr newLeaf2)
    let st1Next : ExecState :=
      { heap := h1Next
      , regs := applyPhiArgs env1Body
          [{ dst := LREG_IDX, src := LREG_NEXT_IDX }, { dst := LREG_PHI_TUP, src := LREG_NEXT_TUP }]
          env1Body
      , obs := st1.obs, rcOps := st1.rcOps + 1, allocs := st1.allocs + 2 }
    let st2Next : ExecState :=
      { heap := h2Next
      , regs := applyPhiArgs env2Body
          [{ dst := LREG_IDX, src := LREG_NEXT_IDX },
           { dst := LREG_PHI_ACC, src := LREG_NEXT_ACC },
           { dst := LREG_PHI_REF, src := LREG_NEXT_REF }]
          env2Body
      , obs := st2.obs, rcOps := st2.rcOps + 1, allocs := st2.allocs + 1 }
    have hrelNext : LoopHeaderRel corrNext bpNext newLeaf1 (idx + 1) limit (acc + sp.stepVal) st1Next st2Next := by
      have hnew_lt_bpNext : newLeaf1 < bpNext := by simp [bpNext, h1A, RcHeap.alloc, newLeaf1]
      have hnew_ne_bpNext : newLeaf1 ≠ bpNext := Nat.ne_of_lt hnew_lt_bpNext
      have hnew_ne_bp : newLeaf1 ≠ bp := by
        have hbp_lt0 : bp < st1.heap.cells.length := by
          rcases hrel.hact.bp_cell with ⟨c0, hg0, _⟩
          exact (List.getElem?_eq_some_iff.mp hg0).1
        exact Nat.ne_of_gt hbp_lt0
      have hnew_ne_leaf : newLeaf1 ≠ leafA1 := Nat.ne_of_gt hrel.leaf_lt
      refine ⟨hactNext, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrel.obs_eq⟩
      · change newLeaf1 < h1Next.cells.length
        rw [h1Next_eq]
        have hlen : (h1A0.set leafA1 cLeaf').cells.length = st1.heap.cells.length + 1 := by
          simp [h1A0, h1A, RcHeap.set_length, RcHeap.alloc]
        simp only [List.length_append, List.length_singleton, hlen, newLeaf1]
        omega
      · simp [corrNext, corrA, AddrCorr.extendElim, AddrCorr.extendPair, hnew_ne_bpNext]
      · refine ⟨{ rc := 1, live := true, dups := 0, drops := 0, payload := .leaf sp.leafTag },
                sp.leafTag, ?_, rfl, Nat.zero_lt_one, rfl⟩
        change h1Next.get? newLeaf1 = _
        rw [h1Next_eq]
        dsimp only [RcHeap.get?]
        rw [List.getElem?_append_left (by rw [RcHeap.set_length, RcHeap.set_length]; exact hnew_lt_bpNext)]
        change (h1A0.set leafA1 cLeaf').get? newLeaf1 = _
        rw [RcHeap.get?_set_ne h1A0 leafA1 newLeaf1 _ hnew_ne_leaf]
        dsimp only [h1A0]
        rw [RcHeap.get?_set_ne h1A bp newLeaf1 _ hnew_ne_bp]
        exact RcHeap.alloc_get?_new st1.heap (.leaf sp.leafTag)
      · rfl
      · rfl
      · dsimp only [st1Next, env1Body, applyPhiArgs, RegFile.set]; exact hrel.lim1
      · dsimp only [st2Next, env2Body, applyPhiArgs, RegFile.set]; exact hrel.lim2
      · rfl
      · rfl
      · dsimp only [st2Next, env2Body, applyPhiArgs, RegFile.set]
        simp [corrNext, corrA, AddrCorr.extendElim, AddrCorr.extendPair]
    -- Apply IH on `n`!
    rcases loop_sroa_iter_sound sp hcry n corrNext bpNext newLeaf1 (idx + 1) limit (acc + sp.stepVal)
        st1Next st2Next (by change limit - idx = (n : Int) + 1 at hdiff; change limit - (idx + 1) = (n : Int); omega) hrelNext with ⟨corrFin, h1Fin, h2Fin, horig_ih, hopt_ih, hsimFin, hlcFin⟩
    have hacc_arith : acc + sp.stepVal + Int.ofNat n * sp.stepVal =
        acc + Int.ofNat (n + 1) * sp.stepVal := by
      have hnat : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
      rw [hnat, Int.add_mul, Int.one_mul]
      omega
    rw [hacc_arith] at horig_ih hopt_ih
    refine ⟨corrFin, h1Fin, h2Fin, ?_, ?_, hsimFin, hlcFin⟩
    · -- Unfold 2 fuel steps of `buildLoopTupleOrig` (Block 1 -> Block 2 -> Block 1)
      have hfuel : 2 * (n + 1) + 2 = (2 * n + 2) + 1 + 1 := by omega
      rw [hfuel]
      -- Execute Body instructions cleanly via `horig_ih`
      have hbody1 : execCfg (buildLoopTupleOrig sp) ((2 * n + 2) + 1 + 1) 1 st1 =
          execCfg (buildLoopTupleOrig sp) (2 * n + 2) 1 st1Next := by
        unfold buildLoopTupleOrig
        dsimp only [execCfg, execInstrs, stepInstr, allocLeaf, allocTuple,
          List.getElem?_cons_zero, List.getElem?_cons_succ]
        rw [hrel.idx1, hrel.lim1]
        simp only [hlt, ↓reduceIte, RegFile.set_self, applyPhiArgs]
        rw [RegFile.set_ne _ LREG_COND LREG_PHI_TUP _ (by decide), hrel.tup1, hload0]
        dsimp only
        rw [RegFile.set_ne _ LREG_STEP LREG_PHI_ACC _ (by decide), RegFile.set_self]
        dsimp only
        rw [RegFile.set_ne _ LREG_ONE LREG_IDX _ (by decide),
            RegFile.set_ne _ LREG_NEXT_ACC LREG_IDX _ (by decide),
            RegFile.set_ne _ LREG_STEP LREG_IDX _ (by decide),
            RegFile.set_ne _ LREG_PHI_ACC LREG_IDX _ (by decide),
            RegFile.set_ne _ LREG_COND LREG_IDX _ (by decide),
            hrel.idx1]
        dsimp only
        have hA_eq : (st1.heap.alloc (.leaf sp.leafTag)).1 = h1A := rfl
        have hNL_eq : (st1.heap.alloc (.leaf sp.leafTag)).2 = newLeaf1 := rfl
        have hB_eq : (h1A.alloc (.tuple loopPairLayout loopPairLayout.initSlots)).1 = h1B := rfl
        have hBPN_eq : (h1A.alloc (.tuple loopPairLayout loopPairLayout.initSlots)).2 = bpNext := rfl
        rw [hA_eq, hNL_eq, hB_eq, hBPN_eq]
        rw [RegFile.set_ne _ LREG_NEXT_TUP LREG_NEXT_ACC _ (by decide),
            RegFile.set_ne _ LREG_NEXT_REF LREG_NEXT_ACC _ (by decide),
            RegFile.set_ne _ LREG_NEXT_IDX LREG_NEXT_ACC _ (by decide),
            RegFile.set_ne _ LREG_ONE LREG_NEXT_ACC _ (by decide),
            RegFile.set_self, hstore0_res]
        dsimp only
        rw [RegFile.set_self,
            RegFile.set_ne _ LREG_NEXT_TUP LREG_NEXT_REF _ (by decide),
            RegFile.set_self, hstore1_res]
        dsimp only
        rw [RegFile.set_ne _ LREG_NEXT_TUP LREG_PHI_TUP _ (by decide),
            RegFile.set_ne _ LREG_NEXT_REF LREG_PHI_TUP _ (by decide),
            RegFile.set_ne _ LREG_NEXT_IDX LREG_PHI_TUP _ (by decide),
            RegFile.set_ne _ LREG_ONE LREG_PHI_TUP _ (by decide),
            RegFile.set_ne _ LREG_NEXT_ACC LREG_PHI_TUP _ (by decide),
            RegFile.set_ne _ LREG_STEP LREG_PHI_TUP _ (by decide),
            RegFile.set_ne _ LREG_PHI_ACC LREG_PHI_TUP _ (by decide),
            RegFile.set_ne _ LREG_COND LREG_PHI_TUP _ (by decide),
            hrel.tup1]
        have hD_eq : h1C.set bpNext cellT1 = h1D := rfl
        rw [hD_eq]
        unfold rcDropVal
        simp only [hget_bpD, hlive_bp, hrc_bp, Nat.zero_lt_one, decide_true, Bool.and_self,
          ↓reduceIte, Nat.sub_self, beq_self_eq_true, Nat.lt_irrefl, decide_false]
        have h1E0_eq : h1D.set bp { cbp with rc := 0, live := false, drops := cbp.drops + 1 } = h1E0 := rfl
        rw [h1E0_eq, hpay_bp]
        simp only [dropTupleSlots, Nat.zero_add, loopPairLayout_slotKind_0, loopPairLayout_slotKind_1]
        rw [hdrop_leafE0]
        rfl
      rw [← hfuel] at hbody1 ⊢
      rw [hbody1, horig_ih]
      simp only [st1Next, ExecResult.returned.injEq, true_and]
      exact ⟨by omega, by omega⟩
    · -- Unfold 2 fuel steps of `buildLoopTupleSroa` (Block 1 -> Block 2 -> Block 1)
      have hfuel : 2 * (n + 1) + 2 = (2 * n + 2) + 1 + 1 := by omega
      have hbody2 : execCfg (buildLoopTupleSroa sp) ((2 * n + 2) + 1 + 1) 1 st2 =
          execCfg (buildLoopTupleSroa sp) (2 * n + 2) 1 st2Next := by
        unfold buildLoopTupleSroa
        simp only [hcry, Bool.false_eq_true, ↓reduceIte]
        dsimp only [execCfg, execInstrs, stepInstr, allocLeaf,
          List.getElem?_cons_zero, List.getElem?_cons_succ]
        rw [hrel.idx2, hrel.lim2]
        simp only [hlt, ↓reduceIte, RegFile.set_self, applyPhiArgs]
        rw [RegFile.set_ne _ LREG_STEP LREG_PHI_ACC _ (by decide),
            RegFile.set_ne _ LREG_COND LREG_PHI_ACC _ (by decide),
            hrel.acc2]
        dsimp only
        rw [RegFile.set_ne _ LREG_ONE LREG_IDX _ (by decide),
            RegFile.set_ne _ LREG_NEXT_ACC LREG_IDX _ (by decide),
            RegFile.set_ne _ LREG_STEP LREG_IDX _ (by decide),
            RegFile.set_ne _ LREG_COND LREG_IDX _ (by decide),
            hrel.idx2]
        dsimp only
        have hA2_eq : (st2.heap.alloc (.leaf sp.leafTag)).1 = h2A := rfl
        have hNL2_eq : (st2.heap.alloc (.leaf sp.leafTag)).2 = newLeaf2 := rfl
        rw [hA2_eq, hNL2_eq]
        rw [RegFile.set_ne _ LREG_NEXT_REF LREG_PHI_REF _ (by decide),
            RegFile.set_ne _ LREG_NEXT_IDX LREG_PHI_REF _ (by decide),
            RegFile.set_ne _ LREG_ONE LREG_PHI_REF _ (by decide),
            RegFile.set_ne _ LREG_NEXT_ACC LREG_PHI_REF _ (by decide),
            RegFile.set_ne _ LREG_STEP LREG_PHI_REF _ (by decide),
            RegFile.set_ne _ LREG_COND LREG_PHI_REF _ (by decide),
            hrel.ref2, hdrop2A_val]
        rfl
      rw [hfuel, hbody2, hopt_ih]
      simp only [st2Next, ExecResult.returned.injEq, true_and]
      exact ⟨by omega, by omega⟩

/-- End-to-End Loop-Carried Tuple SROA Soundness & Zero-Leak Theorem (from Preheader Block 0,
    for ANY `n : Nat` iterations):
    Proves that eliminating the loop-carried non-escaping tuple across preheader, header,
    body backedge, and exit preserves:
      1. Exact observable return value `.vInt (acc0 + Int.ofNat n * sp.stepVal)`,
      2. Exact Perceus refcount balance (`h1'.balanced ∧ h2'.balanced`),
      3. Zero Perceus refcount leaks (`h1'.liveCount = h2'.liveCount`),
      4. Exact `n + 1` heap tuple allocations eliminated (`alloc2' + (n + 1) = alloc1'`). -/
theorem loop_sroa_sound_any_iters (sp : LoopTupleSpec) (hcry : sp.cryptosafe = false)
    (n : Nat) (idx0 limit acc0 : Int) (hdiff : limit - idx0 = Int.ofNat n)
    (h : RcHeap) (env : RegFile) (obs : List Int) (rc0 alloc0 : Nat)
    (leaf0 : Addr) (cLeaf0 : HeapCell) (tag0 : Int)
    (hb : h.balanced)
    (hws_h : ∀ a c, h.get? a = some c → PayloadWellScoped AddrCorr.id h.cells.length c.payload)
    (hget_leaf0 : h.get? leaf0 = some cLeaf0)
    (hlive_leaf0 : cLeaf0.live = true)
    (hpos_leaf0 : 0 < cLeaf0.rc)
    (hpay_leaf0 : cLeaf0.payload = .leaf tag0)
    (hidx0 : env LREG_IDX = .vInt idx0)
    (hlim0 : env LREG_LIMIT = .vInt limit)
    (hacc0 : env LREG_ACC0 = .vInt acc0)
    (href0 : env LREG_REF0 = .vPtr leaf0) :
    let st0 : ExecState := { heap := h, regs := env, obs := obs, rcOps := rc0, allocs := alloc0 }
    ∃ (corr' : AddrCorr) (h1' h2' : RcHeap),
      execCfg (buildLoopTupleOrig sp) (2 * n + 3) 0 st0 =
        .returned (.vInt (acc0 + Int.ofNat n * sp.stepVal)) h1' obs
          (rc0 + n + 1) (alloc0 + 2 * n + 1) ∧
      execCfg (buildLoopTupleSroa sp) (2 * n + 3) 0 st0 =
        .returned (.vInt (acc0 + Int.ofNat n * sp.stepVal)) h2' obs
          (rc0 + n + 1) (alloc0 + n) ∧
      HeapSim corr' h1' h2' ∧
      h1'.balanced ∧ h2'.balanced ∧
      h1'.liveCount = h2'.liveCount := by
  dsimp only
  have hsim0 : HeapSim AddrCorr.id h h := HeapSim.refl h hb hws_h
  let bp0 := h.cells.length
  let corr0 := AddrCorr.id.extendElim bp0
  let hA := (h.alloc (.tuple loopPairLayout loopPairLayout.initSlots)).1
  have hact0 : HeapSimActive corr0 bp0 loopPairLayout loopPairLayout.initSlots hA h :=
    hsim0.alloc_elim_tuple loopPairLayout
  rcases hact0.store_elim_tuple (slot := 0) (v := .vInt acc0) (by decide) (by decide) with
    ⟨hB, hstore0, hactB⟩
  rcases hactB.store_elim_tuple (slot := 1) (v := .vPtr leaf0) (by decide) (by simp [loopPairLayout, TupleLayout.initSlots]) with
    ⟨hC, hstore1, hactC⟩
  have hactC' : HeapSimActive corr0 bp0 loopPairLayout [.vInt acc0, .vPtr leaf0] hC h := hactC
  have hleaf0_lt : leaf0 < h.cells.length := (List.getElem?_eq_some_iff.mp hget_leaf0).1
  have hleaf0_ne_bp0 : leaf0 ≠ bp0 := Nat.ne_of_lt hleaf0_lt
  have hget_leafC : hC.get? leaf0 = some cLeaf0 := by
    let cellInit0 : HeapCell := { rc := 1, live := true, dups := 0, drops := 0, payload := .tuple loopPairLayout [.vInt acc0, .vInt 0] }
    have hst0_eq : hB = hA.set bp0 cellInit0 := by
      unfold storeSlot at hstore0
      dsimp only at hstore0
      have hg : hA.get? bp0 = some { rc := 1, live := true, dups := 0, drops := 0, payload := .tuple loopPairLayout loopPairLayout.initSlots } :=
        RcHeap.alloc_get?_new h (.tuple loopPairLayout loopPairLayout.initSlots)
      rw [hg] at hstore0
      simp [loopPairLayout, TupleLayout.initSlots] at hstore0
      exact hstore0.symm
    let cellInit1 : HeapCell := { rc := 1, live := true, dups := 0, drops := 0, payload := .tuple loopPairLayout [.vInt acc0, .vPtr leaf0] }
    have hst1_eq : hC = (hA.set bp0 cellInit0).set bp0 cellInit1 := by
      unfold storeSlot at hstore1
      dsimp only at hstore1
      rw [hst0_eq] at hstore1
      have hlt_bp : bp0 < hA.cells.length := by simp [hA, RcHeap.alloc, bp0]
      rw [RcHeap.get?_set_self hA bp0 cellInit0 hlt_bp] at hstore1
      simp [cellInit0, loopPairLayout] at hstore1
      exact hstore1.symm
    rw [hst1_eq, RcHeap.get?_set_ne (hA.set bp0 cellInit0) bp0 leaf0 cellInit1 hleaf0_ne_bp0,
        RcHeap.get?_set_ne hA bp0 leaf0 cellInit0 hleaf0_ne_bp0,
        RcHeap.alloc_get?_old h _ leaf0 hleaf0_lt]
    exact hget_leaf0
  have hlenC : hC.cells.length = bp0 + 1 := by
    rcases hactC'.bp_cell with ⟨c0, hg0, _⟩
    have hst0_len : hB.cells.length = hA.cells.length := by
      unfold storeSlot at hstore0; dsimp only at hstore0
      have hg : hA.get? bp0 = some { rc := 1, live := true, dups := 0, drops := 0, payload := .tuple loopPairLayout loopPairLayout.initSlots } :=
        RcHeap.alloc_get?_new h (.tuple loopPairLayout loopPairLayout.initSlots)
      rw [hg] at hstore0
      simp [loopPairLayout, TupleLayout.initSlots] at hstore0
      rw [← hstore0]; exact RcHeap.set_length _ _ _
    have hst1_len : hC.cells.length = hB.cells.length := by
      rcases hactB.bp_cell with ⟨cB, hgB, hrB, hlB, hpB⟩
      unfold storeSlot at hstore1; dsimp only at hstore1
      rw [hgB] at hstore1
      simp [hlB, hrB, hpB, loopPairLayout, TupleLayout.initSlots] at hstore1
      rw [← hstore1]; exact RcHeap.set_length _ _ _
    rw [hst1_len, hst0_len]; simp [hA, RcHeap.alloc, bp0]
  let st1_hdr : ExecState :=
    { heap := hC
    , regs := applyPhiArgs (env.set LREG_NEXT_TUP (.vPtr bp0))
        [{ dst := LREG_PHI_TUP, src := LREG_NEXT_TUP }] (env.set LREG_NEXT_TUP (.vPtr bp0))
    , obs := obs, rcOps := rc0, allocs := alloc0 + 1 }
  let st2_hdr : ExecState :=
    { heap := h
    , regs := applyPhiArgs env
        [{ dst := LREG_PHI_ACC, src := LREG_ACC0 }, { dst := LREG_PHI_REF, src := LREG_REF0 }] env
    , obs := obs, rcOps := rc0, allocs := alloc0 }
  have hrel0 : LoopHeaderRel corr0 bp0 leaf0 idx0 limit acc0 st1_hdr st2_hdr := by
    refine ⟨hactC', by rw [hlenC]; exact Nat.lt_succ_of_lt hleaf0_lt,
            by simp [corr0, AddrCorr.extendElim, AddrCorr.id, hleaf0_ne_bp0],
            ⟨cLeaf0, tag0, hget_leafC, hlive_leaf0, hpos_leaf0, hpay_leaf0⟩,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · dsimp only [st1_hdr, applyPhiArgs, RegFile.set]; exact hidx0
    · dsimp only [st2_hdr, applyPhiArgs, RegFile.set]; exact hidx0
    · dsimp only [st1_hdr, applyPhiArgs, RegFile.set]; exact hlim0
    · dsimp only [st2_hdr, applyPhiArgs, RegFile.set]; exact hlim0
    · rfl
    · dsimp only [st2_hdr, applyPhiArgs, RegFile.set]; exact hacc0
    · dsimp only [st2_hdr, applyPhiArgs, RegFile.set]
      rw [href0]; simp [corr0, AddrCorr.extendElim, AddrCorr.id]
  rcases loop_sroa_iter_sound sp hcry n corr0 bp0 leaf0 idx0 limit acc0 st1_hdr st2_hdr hdiff hrel0 with
    ⟨corrFin, h1Fin, h2Fin, horig_hdr, hopt_hdr, hsimFin, hlcFin⟩
  refine ⟨corrFin, h1Fin, h2Fin, ?_, ?_, hsimFin, hsimFin.bal1, hsimFin.bal2, hlcFin⟩
  · have hpre1 : execCfg (buildLoopTupleOrig sp) (2 * n + 3) 0
        { heap := h, regs := env, obs := obs, rcOps := rc0, allocs := alloc0 } =
        execCfg (buildLoopTupleOrig sp) (2 * n + 2) 1 st1_hdr := by
      unfold buildLoopTupleOrig
      dsimp only [execCfg, execInstrs, stepInstr, allocTuple, List.getElem?_cons_zero]
      have hA_eq : (h.alloc (.tuple loopPairLayout loopPairLayout.initSlots)).1 = hA := rfl
      have hbp_eq : (h.alloc (.tuple loopPairLayout loopPairLayout.initSlots)).2 = bp0 := rfl
      rw [hA_eq, hbp_eq, RegFile.set_self,
          RegFile.set_ne env LREG_NEXT_TUP LREG_ACC0 _ (by decide), hacc0, hstore0]
      dsimp only
      rw [RegFile.set_self,
          RegFile.set_ne env LREG_NEXT_TUP LREG_REF0 _ (by decide), href0, hstore1]
    rw [hpre1, horig_hdr]
    have hmath : alloc0 + 1 + 2 * n = alloc0 + 2 * n + 1 := by omega
    simp only [st1_hdr, hmath]
  · have hpre2 : execCfg (buildLoopTupleSroa sp) (2 * n + 3) 0
        { heap := h, regs := env, obs := obs, rcOps := rc0, allocs := alloc0 } =
        execCfg (buildLoopTupleSroa sp) (2 * n + 2) 1 st2_hdr := by
      unfold buildLoopTupleSroa
      simp only [hcry, Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [hpre2, hopt_hdr]

/-! ============================================================================
    PART 6: NEGATIVE-CONTROL COUNTEREXAMPLE THEOREMS (GUARD NECESSITY)
    ============================================================================

    Every soundness theorem in Parts 4–5 relies on explicit compiler guards from
    `ir_opt_escape_sroa.zed`, `ir_opt_sroa_phi_analyze.zed`, `ir_opt_sroa_ext.zed`,
    `ir_opt_sroa_rc.zed`, and `loop_record_sroa.zed`.

    Below we prove 9 concrete, kernel-checked negative-control counterexample
    theorems demonstrating that dropping ANY of these guards causes an observable
    semantic divergence, a Perceus memory leak (`liveCount` mismatch), or a
    use-after-free crash (`.stuck`).
-/

/-- Helper: concrete initial empty register file (`fun _ => .vInt 0`). -/
def emptyRegFile : RegFile := fun _ => .vInt 0

/-- Helper: extract the final `liveCount` from an `ExecResult`, or `none` if stuck/OOF. -/
def ExecResult.liveCount? : ExecResult → Option Nat
  | .returned _ h _ _ _ => some h.liveCount
  | _ => none

/-- Helper: extract the final return value from an `ExecResult`. -/
def ExecResult.retVal? : ExecResult → Option Val
  | .returned v _ _ _ _ => some v
  | _ => none

/-- Helper: extract the final observable trace `obs` from an `ExecResult`. -/
def ExecResult.obs? : ExecResult → Option (List Int)
  | .returned _ _ obs _ _ => some obs
  | _ => none

/-! ### Negative Control 1: Escaping tuple breaks SROA (`ir_opt_escape_sroa.zed`) -/

/-- Original 1-block CFG: allocates a 1-slot tuple, passes its pointer to `escapeUse`
    (which observes tuple arity `1` in `obs`), then drops it and returns `7`. -/
def negCtrlEscapeOrig : CfgFunc :=
  let layout : TupleLayout := { numSlots := 1, ptrMask := 0, intMask := 0, slotTys := [.tyI64] }
  { blocks :=
      [{ params := []
       , instrs := [.constI64 0 7,
                    .tupleAlloc 1 layout,
                    .tupleStore 1 0 0,
                    .escapeUse 1,
                    .rcDrop 1 .rcPtr]
       , term := .ret 0 }]
  , entry := 0, cryptosafe := false }

/-- Buggy SROA that ignores `escapeUse` and replaces the tuple pointer with scalar `7`
    (recording `obs = [7]` instead of `[1]`). -/
def negCtrlEscapeBuggySroa : CfgFunc :=
  { blocks :=
      [{ params := []
       , instrs := [.constI64 0 7,
                    .escapeUse 0]
       , term := .ret 0 }]
  , entry := 0, cryptosafe := false }

/-- Guard necessity (Escape Analysis): eliminating a tuple that has an `escapeUse`
    alters the observable trace (`obs = [1]` vs `obs = [7]`), proving the non-escape
    guard in `ir_opt_escape_sroa.zed` is strictly necessary. -/
theorem neg_ctrl_escape_breaks_sroa :
    let st0 : ExecState := { heap := RcHeap.empty, regs := emptyRegFile, obs := [], rcOps := 0, allocs := 0 }
    (execCfg negCtrlEscapeOrig 4 0 st0).obs? = some [1] ∧
    (execCfg negCtrlEscapeBuggySroa 4 0 st0).obs? = some [7] ∧
    execCfg negCtrlEscapeOrig 4 0 st0 ≠ execCfg negCtrlEscapeBuggySroa 4 0 st0 := by
  decide

/-! ### Negative Control 2: Non-local shared tuple (`rc = 2`) without dup causes UAF
    (`ir_opt_sroa_phi_analyze.zed` `collect_phi_edges` / `emit_phi_edge`) -/

/-- Heap with a leaf at addr 0 (`rc = 1`) owned by a shared tuple at addr 1 (`rc = 2`). -/
def sharedTupleHeap : RcHeap :=
  { cells :=
      [{ rc := 1, live := true, dups := 0, drops := 0, payload := .leaf 55 },
       { rc := 2, live := true, dups := 1, drops := 0,
         payload := .tuple loopPairLayout [.vInt 10, .vPtr 0] }] }

/-- Original CFG: receives shared tuple in reg 0 (and an external alias in reg 1),
    loads slot 1, dups slot 1, drops reg 0 (`rc: 2 -> 1`), then drops the loaded slot
    (`leaf.rc: 2 -> 1`) and finally drops the external alias reg 1 (`tuple.rc: 1 -> 0`,
    `leaf.rc: 1 -> 0`). Finishes cleanly with `liveCount = 0`. -/
def negCtrlSharedOrig : CfgFunc :=
  { blocks :=
      [{ params := []
       , instrs := [.tupleLoad 2 0 1,
                    .rcDup 2 .rcPtr,
                    .rcDrop 0 .rcPtr,
                    .rcDrop 2 .rcPtr,
                    .rcDrop 1 .rcPtr,
                    .constI64 3 10]
       , term := .ret 3 }]
  , entry := 0, cryptosafe := false }

/-- Buggy non-local SROA that steals slot 1 WITHOUT emitting `rcDup` (falsely assuming
    unique ownership `rc == 1`): dropping the stolen slot kills `leaf` (`rc: 1 -> 0`)
    while the external alias `reg 1` still points to the tuple, causing a use-after-free
    (`.stuck`) when the external alias drops! -/
def negCtrlSharedBuggySroa : CfgFunc :=
  { blocks :=
      [{ params := []
       , instrs := [.tupleLoad 2 0 1,
                    .rcDrop 0 .rcPtr,
                    .rcDrop 2 .rcPtr,
                    .rcDrop 1 .rcPtr,
                    .constI64 3 10]
       , term := .ret 3 }]
  , entry := 0, cryptosafe := false }

/-- Guard necessity (Non-local dup / single-use): stealing an owned slot from a shared
    non-local tuple (`rc = 2`) without emitting `rcDup` causes a use-after-free crash
    (`.stuck`), while the original succeeds with `liveCount = 0`. -/
theorem neg_ctrl_aliased_rc_gt_one_leaks :
    let env := (emptyRegFile.set 0 (.vPtr 1)).set 1 (.vPtr 1)
    let st0 : ExecState := { heap := sharedTupleHeap, regs := env, obs := [], rcOps := 0, allocs := 0 }
    execCfg negCtrlSharedOrig 4 0 st0 ≠ execCfg negCtrlSharedBuggySroa 4 0 st0 ∧
    (execCfg negCtrlSharedOrig 4 0 st0).liveCount? = some 0 ∧
    execCfg negCtrlSharedBuggySroa 4 0 st0 = .stuck := by
  decide

/-! ### Negative Control 3: Omitting local-edge drop of unused owned slot leaks
    (`ir_opt_sroa_ext.zed` `emit_phi_edge`) -/

/-- Concrete `DiamondPureSpec` with 2-slot `(i64, rcPtr)` layout and `useSlot1 = false`. -/
def samplePureSpec (useSlot1 : Bool) : DiamondPureSpec :=
  { layout     := loopPairLayout
  , useSlot1   := useSlot1
  , cryptosafe := false
  , rCond      := 0
  , rL0        := 1
  , rL1        := 2
  , rR0        := 3
  , rR1        := 4
  , rTupL      := 5
  , rTupR      := 6
  , rPhi       := 7
  , rOut0      := 8
  , rOut1      := 9 }

/-- Buggy Pure Diamond SROA that omits `rcDrop` on the unused owned slot 1 (`rL1` / `rR1`)
    on both local predecessor edges (`useSlot1 = false`). -/
def negCtrlOmitUnusedDropBuggy (sp : DiamondPureSpec) : CfgFunc :=
  { blocks :=
      [{ params := [], instrs := [], term := .br sp.rCond 1 [] 2 [] },
       { params := []
       , instrs := []
       , term := .jmp 3 [{ dst := sp.rOut0, src := sp.rL0 }] },
       { params := []
       , instrs := []
       , term := .jmp 3 [{ dst := sp.rOut0, src := sp.rR0 }] },
       { params := [sp.rOut0], instrs := [], term := .ret sp.rOut0 }]
  , entry := 0, cryptosafe := false }

/-- Guard necessity (Unused owned-slot drop on local edge): omitting `rcDrop` for an
    unused `.rcPtr` slot on a local PHI-SROA edge leaks 1 live heap cell
    (`buggy.liveCount = 1` vs `orig.liveCount = 0`). -/
theorem neg_ctrl_omitted_unused_slot_drop_leaks :
    let sp := samplePureSpec false
    let h0 : RcHeap := { cells := [{ rc := 1, live := true, dups := 0, drops := 0, payload := .leaf 100 }] }
    let env := (((emptyRegFile.set sp.rCond (.vInt 1)).set sp.rL0 (.vInt 11)).set
                  sp.rL1 (.vPtr 0)).set sp.rR0 (.vInt 22)
    let st0 : ExecState := { heap := h0, regs := env, obs := [], rcOps := 0, allocs := 0 }
    (execCfg (buildDiamondPureOrig sp) 8 0 st0).liveCount? = some 0 ∧
    (execCfg (negCtrlOmitUnusedDropBuggy sp) 8 0 st0).liveCount? = some 1 ∧
    (execCfg (buildDiamondPureOrig sp) 8 0 st0).liveCount? ≠
      (execCfg (negCtrlOmitUnusedDropBuggy sp) 8 0 st0).liveCount? := by
  decide

/-! ### Negative Control 4: Mismatched `ptrMask` across PHI edges corrupts RC or leaks
    (`ir_opt_sroa_phi_analyze.zed` `collect_phi_edges` uniformity check) -/

/-- Original diamond where Branch 1 allocates a tuple with `ptrMask = 2` (slot 1 is an
    owned leaf) while Branch 2 allocates a tuple with `ptrMask = 0` (slot 1 is plain `i64`).
    Because each heap tuple carries its own `TupleLayout`, the original drops cleanly on
    BOTH branches (`liveCount = 0`). -/
def negCtrlMismatchMaskOrig : CfgFunc :=
  let layoutPtr : TupleLayout := { numSlots := 2, ptrMask := 2, intMask := 0, slotTys := [.tyI64, .tyI64] }
  let layoutRaw : TupleLayout := { numSlots := 2, ptrMask := 0, intMask := 0, slotTys := [.tyI64, .tyI64] }
  { blocks :=
      [{ params := [], instrs := [], term := .br 0 1 [] 2 [] },
       { params := []
       , instrs := [.constI64 1 10, .allocLeaf 2 99,
                    .tupleAlloc 5 layoutPtr,
                    .tupleStore 5 0 1, .tupleStore 5 1 2]
       , term := .jmp 3 [{ dst := 7, src := 5 }] },
       { params := []
       , instrs := [.constI64 3 20, .constI64 4 42,
                    .tupleAlloc 6 layoutRaw,
                    .tupleStore 6 0 3, .tupleStore 6 1 4]
       , term := .jmp 3 [{ dst := 7, src := 6 }] },
       { params := [7]
       , instrs := [.tupleLoad 8 7 0, .rcDrop 7 .rcPtr]
       , term := .ret 8 }]
  , entry := 0, cryptosafe := false }

/-- Buggy SROA merging the mismatched branches under `ptrMask = 2` (emits `rcDrop .rcPtr`
    in the merge block): crashes (`.stuck`) when Branch 2 supplies plain integer `42`. -/
def negCtrlMismatchMaskAssumePtr : CfgFunc :=
  { blocks :=
      [{ params := [], instrs := [], term := .br 0 1 [] 2 [] },
       { params := []
       , instrs := [.constI64 1 10, .allocLeaf 2 99]
       , term := .jmp 3 [{ dst := 8, src := 1 }, { dst := 9, src := 2 }] },
       { params := []
       , instrs := [.constI64 3 20, .constI64 4 42]
       , term := .jmp 3 [{ dst := 8, src := 3 }, { dst := 9, src := 4 }] },
       { params := [8, 9]
       , instrs := [.rcDrop 9 .rcPtr]
       , term := .ret 8 }]
  , entry := 0, cryptosafe := false }

/-- Buggy SROA merging the mismatched branches under `ptrMask = 0` (omits `rcDrop`):
    leaks 1 live leaf cell when Branch 1 is taken. -/
def negCtrlMismatchMaskAssumeRaw : CfgFunc :=
  { blocks :=
      [{ params := [], instrs := [], term := .br 0 1 [] 2 [] },
       { params := []
       , instrs := [.constI64 1 10, .allocLeaf 2 99]
       , term := .jmp 3 [{ dst := 8, src := 1 }, { dst := 9, src := 2 }] },
       { params := []
       , instrs := [.constI64 3 20, .constI64 4 42]
       , term := .jmp 3 [{ dst := 8, src := 3 }, { dst := 9, src := 4 }] },
       { params := [8, 9], instrs := [], term := .ret 8 }]
  , entry := 0, cryptosafe := false }

/-- Guard necessity (Uniform `ptrMask` across PHI edges): merging branches with different
    `ptrMask`s fails under EVERY uniform SROA choice — assuming `.rcPtr` crashes (`.stuck`)
    on the plain-int branch, while assuming `.plain` leaks (`liveCount = 1`) on the RC branch. -/
theorem neg_ctrl_mismatched_ptrMask_corrupts_rc :
    let stT : ExecState := { heap := RcHeap.empty, regs := emptyRegFile.set 0 (.vInt 1), obs := [], rcOps := 0, allocs := 0 }
    let stF : ExecState := { heap := RcHeap.empty, regs := emptyRegFile.set 0 (.vInt 0), obs := [], rcOps := 0, allocs := 0 }
    -- Original succeeds with 0 leaks on BOTH branches:
    (execCfg negCtrlMismatchMaskOrig 8 0 stT).liveCount? = some 0 ∧
    (execCfg negCtrlMismatchMaskOrig 8 0 stF).liveCount? = some 0 ∧
    -- Assuming ptrMask = 2 crashes on the false branch:
    execCfg negCtrlMismatchMaskAssumePtr 8 0 stF = .stuck ∧
    -- Assuming ptrMask = 0 leaks on the true branch:
    (execCfg negCtrlMismatchMaskAssumeRaw 8 0 stT).liveCount? = some 1 := by
  decide

/-! ### Negative Control 5: Aliased slots (`dup_sl`) in slot-stealing corrupts RC
    (`ir_opt_sroa_rc.zed` `check_slot_steal`) -/

/-- Layout where BOTH slot 0 and slot 1 are owned RC pointers (`ptrMask = 3`). -/
def dualRcLayout : TupleLayout :=
  { numSlots := 2, ptrMask := 3, intMask := 0, slotTys := [.tyI64, .tyI64] }

/-- Original CFG: allocates a leaf `p`, dups `p` (`rc = 2`), stores `p` into BOTH slot 0
    and slot 1 of a `dualRcLayout` tuple, then drops the tuple (which drops BOTH slots,
    bringing `p.rc` from `2 -> 1 -> 0`, `liveCount = 0`). -/
def negCtrlAliasedSlotsOrig : CfgFunc :=
  { blocks :=
      [{ params := []
       , instrs := [.allocLeaf 0 77,
                    .rcDup 0 .rcPtr,
                    .tupleAlloc 1 dualRcLayout,
                    .tupleStore 1 0 0,
                    .tupleStore 1 1 0,
                    .rcDrop 1 .rcPtr,
                    .constI64 2 1]
       , term := .ret 2 }]
  , entry := 0, cryptosafe := false }

/-- Buggy SROA that deduplicates the aliased slot register `0` and only emits ONE `rcDrop`
    instead of one per owned slot, leaking the leaf (`p.rc = 1`, `liveCount = 1`). -/
def negCtrlAliasedSlotsBuggy : CfgFunc :=
  { blocks :=
      [{ params := []
       , instrs := [.allocLeaf 0 77,
                    .rcDup 0 .rcPtr,
                    .rcDrop 0 .rcPtr,
                    .constI64 2 1]
       , term := .ret 2 }]
  , entry := 0, cryptosafe := false }

/-- Guard necessity (Aliased slots `dup_sl` check): when two owned slots alias the same
    RC register, collapsing them to a single drop leaks the object (`liveCount = 1` vs `0`). -/
theorem neg_ctrl_aliased_slots_steal_corrupts_rc :
    let st0 : ExecState := { heap := RcHeap.empty, regs := emptyRegFile, obs := [], rcOps := 0, allocs := 0 }
    (execCfg negCtrlAliasedSlotsOrig 4 0 st0).liveCount? = some 0 ∧
    (execCfg negCtrlAliasedSlotsBuggy 4 0 st0).liveCount? = some 1 ∧
    (execCfg negCtrlAliasedSlotsOrig 4 0 st0).liveCount? ≠
      (execCfg negCtrlAliasedSlotsBuggy 4 0 st0).liveCount? := by
  decide

/-! ### Negative Control 6: Post-drop use of PHI is unsound to optimize
    (`ir_opt_sroa_phi_analyze.zed` `scan_phi_merge` no-use-after-drop check) -/

/-- Original CFG: drops the tuple first, then attempts `tupleLoad` from the dead pointer.
    Semantics cleanly traps with `.stuck` (use-after-free). -/
def negCtrlPostDropOrig : CfgFunc :=
  let layout : TupleLayout := { numSlots := 1, ptrMask := 0, intMask := 0, slotTys := [.tyI64] }
  { blocks :=
      [{ params := []
       , instrs := [.constI64 0 77,
                    .tupleAlloc 1 layout,
                    .tupleStore 1 0 0,
                    .rcDrop 1 .rcPtr,
                    .tupleLoad 2 1 0]
       , term := .ret 2 }]
  , entry := 0, cryptosafe := false }

/-- Buggy SROA that ignores the post-drop ordering and replaces `tupleLoad 2 1 0` with
    the scalar register `0`, silently returning `.vInt 77` instead of trapping! -/
def negCtrlPostDropBuggy : CfgFunc :=
  { blocks :=
      [{ params := []
       , instrs := [.constI64 0 77]
       , term := .ret 0 }]
  , entry := 0, cryptosafe := false }

/-- Guard necessity (No post-drop uses): optimizing a tuple that is read after `rcDrop`
    turns a `.stuck` (use-after-free) program into one returning `.vInt 77`. -/
theorem neg_ctrl_post_drop_use_unsound :
    let st0 : ExecState := { heap := RcHeap.empty, regs := emptyRegFile, obs := [], rcOps := 0, allocs := 0 }
    execCfg negCtrlPostDropOrig 4 0 st0 = .stuck ∧
    (execCfg negCtrlPostDropBuggy 4 0 st0).retVal? = some (.vInt 77) ∧
    execCfg negCtrlPostDropOrig 4 0 st0 ≠ execCfg negCtrlPostDropBuggy 4 0 st0 := by
  decide

/-! ### Negative Control 7: Loop body overwrite without `rcDrop` leaks `n` objects
    (`loop_record_sroa.zed`) -/

/-- Buggy Loop-Carried SROA that omits `Instr.rcDrop LREG_PHI_REF .rcPtr` in the loop
    body (Block 2) before the backedge overwrites `LREG_PHI_REF` with `LREG_NEXT_REF`. -/
def buildLoopTupleBuggyNoDrop (sp : LoopTupleSpec) : CfgFunc :=
  { blocks :=
      [{ params := [], instrs := []
       , term := .jmp 1 [{ dst := LREG_PHI_ACC, src := LREG_ACC0 },
                         { dst := LREG_PHI_REF, src := LREG_REF0 }] },
       { params := [LREG_IDX, LREG_PHI_ACC, LREG_PHI_REF]
       , instrs := [.cmpLt LREG_COND LREG_IDX LREG_LIMIT]
       , term := .br LREG_COND 2 [] 3 [] },
       { params := []
       , instrs := [.constI64 LREG_STEP sp.stepVal,
                    .addI64 LREG_NEXT_ACC LREG_PHI_ACC LREG_STEP,
                    .constI64 LREG_ONE 1,
                    .addI64 LREG_NEXT_IDX LREG_IDX LREG_ONE,
                    .allocLeaf LREG_NEXT_REF sp.leafTag]
       , term := .jmp 1 [{ dst := LREG_IDX, src := LREG_NEXT_IDX },
                         { dst := LREG_PHI_ACC, src := LREG_NEXT_ACC },
                         { dst := LREG_PHI_REF, src := LREG_NEXT_REF }] },
       { params := []
       , instrs := [.rcDrop LREG_PHI_REF .rcPtr]
       , term := .ret LREG_PHI_ACC }]
  , entry := 0, cryptosafe := false }

/-- Guard necessity (Loop-carried RC slot drop on overwrite): across 3 loop iterations,
    omitting the per-iteration `rcDrop` on the scalarized RC field leaks 3 heap objects
    (`buggy.liveCount = 3` vs `orig.liveCount = 0`). -/
theorem neg_ctrl_loop_overwrite_without_drop_leaks :
    let sp : LoopTupleSpec := { stepVal := 5, leafTag := 7, cryptosafe := false }
    let h0 : RcHeap := { cells := [{ rc := 1, live := true, dups := 0, drops := 0, payload := .leaf 1 }] }
    let env := (((emptyRegFile.set LREG_IDX (.vInt 0)).set LREG_LIMIT (.vInt 3)).set
                  LREG_ACC0 (.vInt 10)).set LREG_REF0 (.vPtr 0)
    let st0 : ExecState := { heap := h0, regs := env, obs := [], rcOps := 0, allocs := 0 }
    (execCfg (buildLoopTupleOrig sp) 12 0 st0).liveCount? = some 0 ∧
    (execCfg (buildLoopTupleBuggyNoDrop sp) 12 0 st0).liveCount? = some 3 ∧
    (execCfg (buildLoopTupleOrig sp) 12 0 st0).liveCount? ≠
      (execCfg (buildLoopTupleBuggyNoDrop sp) 12 0 st0).liveCount? := by
  decide

/-! ### Negative Control 8: Unproven BigInt slot (`intMask`) omitted drop leaks
    (`ir_opt_sroa_phi_analyze.zed` `sroa_slot_is_im` / `ir_opt_sroa_rc.zed` `sroa_is_non_bi`) -/

/-- Layout with slot 0 marked in `intMask` (`intMask = 1`, `ptrMask = 0`), representing
    a Zed `int` that may be heap-boxed as a BigInt (`|v| ≥ 2^60`). -/
def bigIntTupleLayout : TupleLayout :=
  { numSlots := 1, ptrMask := 0, intMask := 1, slotTys := [.tyI64] }

/-- Original CFG: allocates a heap BigInt exceeding `2^60`, stores it into slot 0 of a
    `bigIntTupleLayout` tuple, then drops the tuple (which invokes `rcDropVal .intBig`
    and frees the BigInt cell, leaving `liveCount = 0`). -/
def negCtrlBigIntOrig : CfgFunc :=
  { blocks :=
      [{ params := []
       , instrs := [.allocBigInt 0 (SAFE_SMALL_INT + 99),
                    .tupleAlloc 1 bigIntTupleLayout,
                    .tupleStore 1 0 0,
                    .rcDrop 1 .rcPtr,
                    .constI64 2 0]
       , term := .ret 2 }]
  , entry := 0, cryptosafe := false }

/-- Buggy SROA that skips `s1_int_drop` without proving `sroa_is_non_bi`: leaks the
    heap-allocated BigInt cell (`liveCount = 1`). -/
def negCtrlBigIntBuggy : CfgFunc :=
  { blocks :=
      [{ params := []
       , instrs := [.allocBigInt 0 (SAFE_SMALL_INT + 99),
                    .constI64 2 0]
       , term := .ret 2 }]
  , entry := 0, cryptosafe := false }

/-- Guard necessity (BigInt `intMask` / `sroa_is_non_bi` guard): omitting `s1_int_drop`
    on a heap-boxed BigInt slot leaks 1 live heap cell (`liveCount = 1` vs `0`). -/
theorem neg_ctrl_unproven_bigint_omitted_drop_leaks :
    let st0 : ExecState := { heap := RcHeap.empty, regs := emptyRegFile, obs := [], rcOps := 0, allocs := 0 }
    (execCfg negCtrlBigIntOrig 4 0 st0).liveCount? = some 0 ∧
    (execCfg negCtrlBigIntBuggy 4 0 st0).liveCount? = some 1 ∧
    (execCfg negCtrlBigIntOrig 4 0 st0).liveCount? ≠
      (execCfg negCtrlBigIntBuggy 4 0 st0).liveCount? := by
  decide

/-! ### Negative Control 9: `@cryptosafe` functions MUST skip all SROA passes
    (`ir_opt_escape_sroa.zed` & `loop_record_sroa.zed`) -/

/-- Guard necessity (`@cryptosafe` gate): whenever `cryptosafe = true`, all three
    multi-block SROA transformations (Pure Diamond, Mixed Diamond, Loop-Carried)
    leave the CFG bit-for-bit identical so secret-dependent allocation/RC timing
    structure is never altered. -/
theorem neg_ctrl_cryptosafe_must_skip :
    (∀ sp : DiamondPureSpec, sp.cryptosafe = true →
      buildDiamondPureSroa sp = buildDiamondPureOrig sp) ∧
    (∀ sp : DiamondMixedSpec, sp.cryptosafe = true →
      buildDiamondMixedSroa sp = buildDiamondMixedOrig sp) ∧
    (∀ sp : LoopTupleSpec, sp.cryptosafe = true →
      buildLoopTupleSroa sp = buildLoopTupleOrig sp) := by
  refine ⟨?_, ?_, ?_⟩
  · intro sp h; unfold buildDiamondPureSroa; simp [h]
  · intro sp h; unfold buildDiamondMixedSroa; simp [h]
  · intro sp h; unfold buildLoopTupleSroa; simp [h]

/-! ============================================================================
    PART 7: KERNEL-CHECKED EXECUTABLE WITNESSES & ZERO-TRUST AXIOM AUDIT
    ============================================================================ -/

/-- Concrete `DiamondMixedSpec` with 2-slot `(i64, rcPtr)` layout. -/
def sampleMixedSpec (useSlot1 : Bool) : DiamondMixedSpec :=
  { layout     := loopPairLayout
  , useSlot1   := useSlot1
  , cryptosafe := false
  , rCond      := 0
  , rL0        := 1
  , rL1        := 2
  , rTupL      := 3
  , rExtTup    := 4
  , rPhi       := 5
  , rOut0      := 6
  , rOut1      := 7 }

/-- Executable witness 1: Pure Diamond PHI-SROA across BOTH branches (`cond = 1` and
    `cond = 0`) and BOTH `useSlot1 = false` and `useSlot1 = true`, confirming identical
    return values and identical live counts (zero Perceus leaks). -/
theorem witness_diamond_pure_all_cases :
    let spUnused := samplePureSpec false
    let spUsed   := samplePureSpec true
    let h0 : RcHeap :=
      { cells :=
          [{ rc := 1, live := true, dups := 0, drops := 0, payload := .leaf 10 },
           { rc := 1, live := true, dups := 0, drops := 0, payload := .leaf 20 }] }
    let baseEnv := ((((emptyRegFile.set spUnused.rL0 (.vInt 101)).set spUnused.rL1 (.vPtr 0)).set
                      spUnused.rR0 (.vInt 202)).set spUnused.rR1 (.vPtr 1))
    let stT : ExecState := { heap := h0, regs := baseEnv.set spUnused.rCond (.vInt 1), obs := [], rcOps := 0, allocs := 0 }
    let stF : ExecState := { heap := h0, regs := baseEnv.set spUnused.rCond (.vInt 0), obs := [], rcOps := 0, allocs := 0 }
    -- Unused slot 1, true branch (leaf 0 dropped, leaf 1 untouched -> liveCount = 1):
    (execCfg (buildDiamondPureOrig spUnused) 8 0 stT).retVal? = some (.vInt 101) ∧
    (execCfg (buildDiamondPureSroa spUnused) 8 0 stT).retVal? = some (.vInt 101) ∧
    (execCfg (buildDiamondPureOrig spUnused) 8 0 stT).liveCount? = some 1 ∧
    (execCfg (buildDiamondPureSroa spUnused) 8 0 stT).liveCount? = some 1 ∧
    -- Unused slot 1, false branch (leaf 1 dropped, leaf 0 untouched -> liveCount = 1):
    (execCfg (buildDiamondPureOrig spUnused) 8 0 stF).retVal? = some (.vInt 202) ∧
    (execCfg (buildDiamondPureSroa spUnused) 8 0 stF).retVal? = some (.vInt 202) ∧
    (execCfg (buildDiamondPureOrig spUnused) 8 0 stF).liveCount? = some 1 ∧
    (execCfg (buildDiamondPureSroa spUnused) 8 0 stF).liveCount? = some 1 ∧
    -- Used slot 1, true branch (both leaves stay live -> liveCount = 2):
    (execCfg (buildDiamondPureOrig spUsed) 8 0 stT).liveCount? = some 2 ∧
    (execCfg (buildDiamondPureSroa spUsed) 8 0 stT).liveCount? = some 2 ∧
    -- Used slot 1, false branch (both leaves stay live -> liveCount = 2):
    (execCfg (buildDiamondPureOrig spUsed) 8 0 stF).liveCount? = some 2 ∧
    (execCfg (buildDiamondPureSroa spUsed) 8 0 stF).liveCount? = some 2 := by
  decide

/-- Executable witness 2: Mixed Diamond PHI-SROA (local branch vs non-local pre-existing
    heap tuple branch), confirming identical return values and zero leaks on BOTH edges. -/
theorem witness_diamond_mixed_both_branches :
    let sp := sampleMixedSpec false
    let h0 : RcHeap :=
      { cells :=
          [{ rc := 1, live := true, dups := 0, drops := 0, payload := .leaf 50 },
           { rc := 1, live := true, dups := 0, drops := 0, payload := .leaf 60 },
           { rc := 1, live := true, dups := 0, drops := 0,
             payload := .tuple loopPairLayout [.vInt 44, .vPtr 1] }] }
    let baseEnv := (((emptyRegFile.set sp.rL0 (.vInt 33)).set sp.rL1 (.vPtr 0)).set
                     sp.rExtTup (.vPtr 2))
    let stT : ExecState := { heap := h0, regs := baseEnv.set sp.rCond (.vInt 1), obs := [], rcOps := 0, allocs := 0 }
    let stF : ExecState := { heap := h0, regs := baseEnv.set sp.rCond (.vInt 0), obs := [], rcOps := 0, allocs := 0 }
    -- Local branch (leaf 0 dropped; external leaf 1 + tuple 2 untouched -> liveCount = 2):
    (execCfg (buildDiamondMixedOrig sp) 8 0 stT).retVal? = some (.vInt 33) ∧
    (execCfg (buildDiamondMixedSroa sp) 8 0 stT).retVal? = some (.vInt 33) ∧
    (execCfg (buildDiamondMixedOrig sp) 8 0 stT).liveCount? = some 2 ∧
    (execCfg (buildDiamondMixedSroa sp) 8 0 stT).liveCount? = some 2 ∧
    -- Non-local branch (external tuple 2 + leaf 1 dropped; leaf 0 untouched -> liveCount = 1):
    (execCfg (buildDiamondMixedOrig sp) 8 0 stF).retVal? = some (.vInt 44) ∧
    (execCfg (buildDiamondMixedSroa sp) 8 0 stF).retVal? = some (.vInt 44) ∧
    (execCfg (buildDiamondMixedOrig sp) 8 0 stF).liveCount? = some 1 ∧
    (execCfg (buildDiamondMixedSroa sp) 8 0 stF).liveCount? = some 1 := by
  decide

/-- Executable witness 3: Loop-Carried Tuple SROA for `n = 0`, `n = 1`, and `n = 5`
    iterations, confirming identical return values (`acc0 + n * stepVal`) and zero leaks
    (`liveCount = 0`). -/
theorem witness_loop_sroa_0_1_5_iters :
    let sp : LoopTupleSpec := { stepVal := 7, leafTag := 9, cryptosafe := false }
    let h0 : RcHeap := { cells := [{ rc := 1, live := true, dups := 0, drops := 0, payload := .leaf 1 }] }
    let mkSt (lim : Int) : ExecState :=
      let env := (((emptyRegFile.set LREG_IDX (.vInt 0)).set LREG_LIMIT (.vInt lim)).set
                    LREG_ACC0 (.vInt 10)).set LREG_REF0 (.vPtr 0)
      { heap := h0, regs := env, obs := [], rcOps := 0, allocs := 0 }
    -- n = 0 iterations: returns 10, liveCount = 0
    (execCfg (buildLoopTupleOrig sp) 4 0 (mkSt 0)).retVal? = some (.vInt 10) ∧
    (execCfg (buildLoopTupleSroa sp) 4 0 (mkSt 0)).retVal? = some (.vInt 10) ∧
    (execCfg (buildLoopTupleOrig sp) 4 0 (mkSt 0)).liveCount? = some 0 ∧
    (execCfg (buildLoopTupleSroa sp) 4 0 (mkSt 0)).liveCount? = some 0 ∧
    -- n = 1 iteration: returns 17, liveCount = 0
    (execCfg (buildLoopTupleOrig sp) 8 0 (mkSt 1)).retVal? = some (.vInt 17) ∧
    (execCfg (buildLoopTupleSroa sp) 8 0 (mkSt 1)).retVal? = some (.vInt 17) ∧
    (execCfg (buildLoopTupleOrig sp) 8 0 (mkSt 1)).liveCount? = some 0 ∧
    (execCfg (buildLoopTupleSroa sp) 8 0 (mkSt 1)).liveCount? = some 0 ∧
    -- n = 5 iterations: returns 45, liveCount = 0
    (execCfg (buildLoopTupleOrig sp) 16 0 (mkSt 5)).retVal? = some (.vInt 45) ∧
    (execCfg (buildLoopTupleSroa sp) 16 0 (mkSt 5)).retVal? = some (.vInt 45) ∧
    (execCfg (buildLoopTupleOrig sp) 16 0 (mkSt 5)).liveCount? = some 0 ∧
    (execCfg (buildLoopTupleSroa sp) 16 0 (mkSt 5)).liveCount? = some 0 := by
  decide

end ZedVerify.MultiBlockSroaTupleSound

/--
info: 'ZedVerify.MultiBlockSroaTupleSound.execCfg_preserves_balanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockSroaTupleSound.execCfg_preserves_balanced

/--
info: 'ZedVerify.MultiBlockSroaTupleSound.execCfg_fuel_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockSroaTupleSound.execCfg_fuel_mono

/--
info: 'ZedVerify.MultiBlockSroaTupleSound.diamond_pure_sroa_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockSroaTupleSound.diamond_pure_sroa_sound

/--
info: 'ZedVerify.MultiBlockSroaTupleSound.diamond_mixed_sroa_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockSroaTupleSound.diamond_mixed_sroa_sound

/--
info: 'ZedVerify.MultiBlockSroaTupleSound.loop_sroa_iter_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockSroaTupleSound.loop_sroa_iter_sound

/--
info: 'ZedVerify.MultiBlockSroaTupleSound.loop_sroa_sound_any_iters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockSroaTupleSound.loop_sroa_sound_any_iters

/--
info: 'ZedVerify.MultiBlockSroaTupleSound.neg_ctrl_escape_breaks_sroa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockSroaTupleSound.neg_ctrl_escape_breaks_sroa

/--
info: 'ZedVerify.MultiBlockSroaTupleSound.neg_ctrl_aliased_rc_gt_one_leaks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockSroaTupleSound.neg_ctrl_aliased_rc_gt_one_leaks

/--
info: 'ZedVerify.MultiBlockSroaTupleSound.neg_ctrl_omitted_unused_slot_drop_leaks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockSroaTupleSound.neg_ctrl_omitted_unused_slot_drop_leaks

/--
info: 'ZedVerify.MultiBlockSroaTupleSound.neg_ctrl_mismatched_ptrMask_corrupts_rc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockSroaTupleSound.neg_ctrl_mismatched_ptrMask_corrupts_rc

/--
info: 'ZedVerify.MultiBlockSroaTupleSound.neg_ctrl_aliased_slots_steal_corrupts_rc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockSroaTupleSound.neg_ctrl_aliased_slots_steal_corrupts_rc

/--
info: 'ZedVerify.MultiBlockSroaTupleSound.neg_ctrl_post_drop_use_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockSroaTupleSound.neg_ctrl_post_drop_use_unsound

/--
info: 'ZedVerify.MultiBlockSroaTupleSound.neg_ctrl_loop_overwrite_without_drop_leaks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockSroaTupleSound.neg_ctrl_loop_overwrite_without_drop_leaks

/--
info: 'ZedVerify.MultiBlockSroaTupleSound.neg_ctrl_unproven_bigint_omitted_drop_leaks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockSroaTupleSound.neg_ctrl_unproven_bigint_omitted_drop_leaks

/--
info: 'ZedVerify.MultiBlockSroaTupleSound.neg_ctrl_cryptosafe_must_skip' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockSroaTupleSound.neg_ctrl_cryptosafe_must_skip

/--
info: 'ZedVerify.MultiBlockSroaTupleSound.witness_diamond_pure_all_cases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockSroaTupleSound.witness_diamond_pure_all_cases

/--
info: 'ZedVerify.MultiBlockSroaTupleSound.witness_diamond_mixed_both_branches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockSroaTupleSound.witness_diamond_mixed_both_branches

/--
info: 'ZedVerify.MultiBlockSroaTupleSound.witness_loop_sroa_0_1_5_iters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockSroaTupleSound.witness_loop_sroa_0_1_5_iters
