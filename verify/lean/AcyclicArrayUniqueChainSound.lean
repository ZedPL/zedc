/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Acyclic Chained `s1_arr_set` / `s1_arr_get_checked` Uniqueness-Check &
  Header-Load Hoisting (`ir_opt_arr_uniq.zed`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/AcyclicArrayUniqueChainSound.lean
  Mirrors:
    - `zed/selfhost/stage1_driver/ir_opt_arr_uniq.zed`
      (`OFF`, `FLG`, `SNT`, `ArrUniqStats`, `emit_pre`, `build_rew_tbl`,
       `emit_jmp_paired`, `emit_blk`, `rewrite_plan`, `optimize_arr_uniq_fn`)
    - `zed/selfhost/stage1_driver/ir_opt_arr_uniq_helpers.zed`
      (`AuSite`, `AuPlan`, `au_loop_ok`, `m_guard`,
       `match_site_at`, `safe_loop`, `prop_lin_bps`, `build_plan_for_bp`,
       `au_find_plan`; former helper match_set_tail was removed in later refactoring)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Flat-Array Runtime Heap, Header Layout, Flags & RC Memory Model
      - Exact header offsets (`OFF_RC = -16`, `OFF_META = -8`, `OFF_LEN = 0`,
        `OFF_DATA = 16`) and flat/RC-element flag bitmasks (`FLG_FLAT = 16384`,
        `FLG_MASK = 16392`, `FLG_RC1 = 1`)
      - `ArrayObj`, `Heap`, `HeapWF`, `lookup`, `updateObj`, `allocObj`,
        `setElemInPlace`, `cowCloneAndSet`, `incRc`, `decRc`
      - `UniqueFlatWitness` & `FlatNonRcWitness` predicates and header-invariance laws
      - Bitwise proof that `(hdrMeta &&& 16392) == 16384` implies `(hdrMeta &&& 16384) != 0`

    Part 2 — Runtime Operational Semantics of Checked vs. Hoisted
             `s1_arr_set` and `s1_arr_get_checked` & Preheader Witness Soundness
      - `evalArrSetChecked`, `evalArrSetHoisted`, `evalArrGetChecked`, `evalArrGetHoisted`
      - `preheaderCheck` mirroring `emit_pre` (`p != 0`, flat non-RC `hdrMeta`, `rc == 1`,
        hoisted `len` & `data_p` loads)
      - Exact equivalence between `preheaderCheck` and `UniqueFlatWitness`
      - Single-site fast-path & slow-path equivalence and `UniqueFlatWitness` preservation

    Part 3 — Acyclic SSA Chain IR, Lineage Closure & `safe_loop` Aliasing-Freedom Analysis
      - `ExtCallKind`, `ChainInstr`, `ChainProg`, `HoistStats`
      - Acyclic SSA well-formedness (`AcyclicChainWF`), register-def freshness,
        and topological def-before-use invariants
      - Lineage propagation (`computeLineage`) and aliasing-freedom checker (`safeChain`)
        mirroring `safe_loop` in `ir_opt_arr_uniq_helpers.zed` (forbidding `s1_rc_dup`,
        `store_i64`/`store_f64` on lineage, unknown mutating calls, non-zero-slot
        lineage args, and escaping pure operations)
      - `@cryptosafe` skip guard preserving constant-time execution verbatim

    Part 4 — Machine State, Small-Step & Big-Step Semantics, Preservation & Progress
      - `MachineState`, `stepInstr`, `execChain`, `NoExternalAlias`, `ChainInv`
      - Preservation of `HeapWF`, `UniqueFlatWitness`, `NoExternalAlias`, and `ChainInv`
        across every safe instruction and across arbitrary acyclic chains
      - Zero intervening `s1_rc_dup` / unknown mutation theorem (`safeChain_no_aliasing_rc_dup`)
      - Progress theorem (`safeChain_progress`) and loop-carried iteration preservation

    Part 5 — Hoisting Transformation (`hoistAcyclicChain`) & End-to-End Soundness
      - `hoistInstr`, `hoistChainBody`, `hoistAcyclicChain`, `computeHoistStats`
      - Fail-closed identity on `@cryptosafe`, ill-formed, or rejected chains
      - Exact check/header-load reduction accounting (`3 * sets + 2 * gets`,
        `4 * sets + 3 * gets`)
      - Single-step bisimulation (both `uniqFlag = true` fast path and `uniqFlag = false`
        slow-path fallback) and multi-step induction (`hoistChain_bisim`)
      - Master theorem `acyclic_array_unique_chain_hoist_sound` and multi-iteration
        loop-carried soundness (`loop_carried_unique_chain_hoist_sound`)

    Part 6 — Explicit Negative-Control Counterexample Theorems (`¬ ...`)
      - 8 constructive counterexamples proving strict necessity of:
        (1) forbidding intervening `s1_rc_dup` on lineage array,
        (2) forbidding unknown mutating external calls on lineage array,
        (3) forbidding `store_i64` escape of lineage pointer,
        (4) checking flat non-RC `hdrMeta` mask (`16392 == 16384`),
        (5) checking non-null pointer (`p != 0`),
        (6) clearing `uniqFlag` to `false` on slow-path merge edge,
        (7) skipping `@cryptosafe` functions verbatim,
        (8) restricting read-only call lineage arguments to slot 0

    Part 7 — Kernel-Checked Executable Witnesses (`rfl` / `decide`) &
             Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/AcyclicArrayUniqueChainSound.lean
-/

namespace ZedVerify.AcyclicArrayUniqueChainSound

/-! ============================================================================
    Part 1: Flat-Array Runtime Heap, Header Layout, Flags & RC Memory Model
    ============================================================================ -/

/-- Heap pointer address (`0` is reserved for `NULL_PTR`). -/
abbrev Addr := Nat

/-- 64-bit integer value stored in flat arrays and SSA registers. -/
abbrev Val := Int

/-- SSA virtual register identifier. -/
abbrev Reg := Nat

/-- Reserved null pointer constant (`arr == 0`). -/
def NULL_PTR : Addr := 0

/-- Header byte offset for reference count (`OFF[#rc] = -16`). -/
def OFF_RC : Int := -16

/-- Header byte offset for array metadata word (`OFF[#hdrMeta] = -8`). -/
def OFF_META : Int := -8

/-- Header byte offset for array length (`OFF[#len] = 0`). -/
def OFF_LEN : Int := 0

/-- Header byte offset for flat backing buffer pointer (`OFF[#data] = 16`). -/
def OFF_DATA : Int := 16

/-- Metadata flag bit for flat (contiguous) storage (`FLG[#flat] = 16384 = 0x4000`). -/
def FLG_FLAT : Nat := 16384

/-- Metadata mask covering flat bit (`0x4000`) and RC-element bit (`0x0008`):
    `FLG[#mask] = 16392 = 0x4008`. -/
def FLG_MASK : Nat := 16392

/-- Reference count value witnessing unique ownership (`FLG[#rc1] = 1`). -/
def FLG_RC1 : Nat := 1

/-- Check whether metadata encodes a flat, non-RC-element array
    (`(hdrMeta &&& 16392) == 16384`, mirroring `m_guard` mode 0 & `emit_pre`). -/
def isFlatNonRc (hdrMeta : Nat) : Bool :=
  (hdrMeta &&& FLG_MASK) == FLG_FLAT

/-- Check whether metadata encodes any flat array
    (`(hdrMeta &&& 16384) != 0`, mirroring `m_guard` mode 2 for `s1_arr_get_checked`). -/
def isFlat (hdrMeta : Nat) : Bool :=
  (hdrMeta &&& FLG_FLAT) != 0

/-- Bitwise implication: every flat non-RC array is a flat array. -/
theorem isFlat_of_isFlatNonRc (hdrMeta : Nat) (h : isFlatNonRc hdrMeta = true) :
    isFlat hdrMeta = true := by
  simp only [isFlatNonRc, FLG_MASK, FLG_FLAT, beq_iff_eq] at h
  simp only [isFlat, FLG_FLAT, bne_iff_ne, ne_eq]
  intro hZero
  have hTest1 : (hdrMeta &&& 16392).testBit 14 = (16384 : Nat).testBit 14 :=
    congrArg (fun x => x.testBit 14) h
  rw [Nat.testBit_and] at hTest1
  have h16392 : (16392 : Nat).testBit 14 = true := by decide
  have h16384 : (16384 : Nat).testBit 14 = true := by decide
  rw [h16392, h16384, Bool.and_true] at hTest1
  have hTest2 : (hdrMeta &&& 16384).testBit 14 = (0 : Nat).testBit 14 :=
    congrArg (fun x => x.testBit 14) hZero
  rw [Nat.testBit_and, h16384, Bool.and_true, hTest1] at hTest2
  have hZeroBit : (0 : Nat).testBit 14 = false := by decide
  rw [hZeroBit] at hTest2
  cases hTest2

/-- Witness that `FLG_FLAT` satisfies `isFlatNonRc`. -/
theorem isFlatNonRc_flat : isFlatNonRc FLG_FLAT = true := by decide

/-- Witness that `FLG_MASK` (flat + RC-element bit set) fails `isFlatNonRc`
    while still passing `isFlat`. -/
theorem isFlatNonRc_mask_false : isFlatNonRc FLG_MASK = false := by decide

theorem isFlat_mask_true : isFlat FLG_MASK = true := by decide

/-- Runtime heap representation of a reference-counted Zed array object. -/
structure ArrayObj where
  rc      : Nat
  hdrMeta    : Nat
  len     : Nat
  dataPtr : Addr
  elems   : List Val
  deriving DecidableEq, Repr

/-- Decidable check that an array object has unique ownership (`rc == 1`). -/
def ArrayObj.isUnique (obj : ArrayObj) : Bool :=
  obj.rc == FLG_RC1

/-- Decidable check that an array object is eligible for fast-path in-place set:
    flat non-RC metadata and `rc == 1`. -/
def ArrayObj.isUniqueFlatNonRc (obj : ArrayObj) : Bool :=
  isFlatNonRc obj.hdrMeta && obj.isUnique

/-- Pure functional list element update at index `i`. -/
def listSet (xs : List Val) (i : Nat) (v : Val) : List Val :=
  match xs, i with
  | [], _ => []
  | _ :: tl, 0 => v :: tl
  | hd :: tl, n + 1 => hd :: listSet tl n v

theorem listSet_length (xs : List Val) (i : Nat) (v : Val) :
    (listSet xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => simp [listSet]
  | cons hd tl ih =>
    cases i with
    | zero => simp [listSet]
    | succ n => simp [listSet, ih]

/-- Pure functional list lookup returning `Option Val`. -/
def listGet? (xs : List Val) (i : Nat) : Option Val :=
  match xs, i with
  | [], _ => none
  | hd :: _, 0 => some hd
  | _ :: tl, n + 1 => listGet? tl n

theorem listGet?_eq_some_of_lt (xs : List Val) (i : Nat) (h : i < xs.length) :
    ∃ v, listGet? xs i = some v := by
  induction xs generalizing i with
  | nil => simp at h
  | cons hd tl ih =>
    cases i with
    | zero => exact ⟨hd, rfl⟩
    | succ n =>
      simp only [List.length_cons] at h
      exact ih n (Nat.lt_of_succ_lt_succ h)

theorem listGet?_listSet_eq (xs : List Val) (i : Nat) (v : Val) (h : i < xs.length) :
    listGet? (listSet xs i v) i = some v := by
  induction xs generalizing i with
  | nil => simp at h
  | cons hd tl ih =>
    cases i with
    | zero => rfl
    | succ n =>
      simp only [List.length_cons] at h
      exact ih n (Nat.lt_of_succ_lt_succ h)

theorem listGet?_listSet_ne (xs : List Val) (i j : Nat) (v : Val) (hne : i ≠ j) :
    listGet? (listSet xs i v) j = listGet? xs j := by
  induction xs generalizing i j with
  | nil => simp [listSet, listGet?]
  | cons hd tl ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ m => rfl
    | succ n =>
      cases j with
      | zero => rfl
      | succ m =>
        have hne' : n ≠ m := fun h => hne (congrArg Nat.succ h)
        exact ih n m hne'

/-- Finite association-list heap plus monotonic allocation counter and backing-buffer counter. -/
structure Heap where
  entries  : List (Addr × ArrayObj)
  nextAddr : Addr
  nextBuf  : Addr
  deriving DecidableEq, Repr

/-- Lookup an array object by heap address. -/
def Heap.lookup (h : Heap) (p : Addr) : Option ArrayObj :=
  match h.entries.find? (fun kv => kv.1 == p) with
  | some (_, obj) => some obj
  | none => none

/-- Update or insert an array object at address `p`. -/
def Heap.updateObj (h : Heap) (p : Addr) (obj : ArrayObj) : Heap :=
  { h with entries := (p, obj) :: h.entries.filter (fun kv => kv.1 != p) }

/-- Allocate a fresh array object at `h.nextAddr` with backing buffer `h.nextBuf`. -/
def Heap.allocObj (h : Heap) (rc hdrMeta len : Nat) (elems : List Val) : Heap × Addr :=
  let p := h.nextAddr
  let dp := h.nextBuf
  let obj : ArrayObj := { rc := rc, hdrMeta := hdrMeta, len := len, dataPtr := dp, elems := elems }
  let h' : Heap := {
    entries := (p, obj) :: h.entries
    nextAddr := p + 1
    nextBuf := dp + 1
  }
  (h', p)

/-- Helper lemma: lookup on `cons`. -/
theorem lookup_cons_eq (p : Addr) (obj : ArrayObj) (rest : List (Addr × ArrayObj)) (na nb : Addr) :
    Heap.lookup { entries := (p, obj) :: rest, nextAddr := na, nextBuf := nb } p = some obj := by
  simp [Heap.lookup]

theorem lookup_cons_ne (p q : Addr) (obj : ArrayObj) (rest : List (Addr × ArrayObj))
    (na nb : Addr) (hne : q ≠ p) :
    Heap.lookup { entries := (p, obj) :: rest, nextAddr := na, nextBuf := nb } q =
    Heap.lookup { entries := rest, nextAddr := na, nextBuf := nb } q := by
  have hbf : (p == q) = false := by
    cases h : (p == q) with
    | false => rfl
    | true => exact False.elim (hne (beq_iff_eq.mp h).symm)
  simp [Heap.lookup, List.find?, hbf]

/-- Helper lemma: `find?` commutes with filtering out a different key `p ≠ q`. -/
theorem find?_filter_ne (entries : List (Addr × ArrayObj)) (p q : Addr) (hne : q ≠ p) :
    (entries.filter (fun kv => kv.1 != p)).find? (fun kv => kv.1 == q) =
    entries.find? (fun kv => kv.1 == q) := by
  induction entries with
  | nil => rfl
  | cons kv tl ih =>
    cases hEqP : (kv.1 == p) with
    | true =>
      have hKvP : kv.1 = p := beq_iff_eq.mp hEqP
      have hNotQ : (kv.1 == q) = false := by
        cases hQ : (kv.1 == q) with
        | false => rfl
        | true => exact False.elim (hne ((beq_iff_eq.mp hQ).symm.trans hKvP))
      have hNeP : (kv.1 != p) = false := by simp [bne, hEqP]
      simp [List.filter, hNeP, List.find?, hNotQ, ih]
    | false =>
      have hNeP : (kv.1 != p) = true := by simp [bne, hEqP]
      simp only [List.filter, hNeP]
      cases hQ : (kv.1 == q) with
      | true => simp [List.find?, hQ]
      | false => simp [List.find?, hQ, ih]

theorem Heap.lookup_updateObj_eq (h : Heap) (p : Addr) (obj : ArrayObj) :
    (h.updateObj p obj).lookup p = some obj := by
  simp [Heap.updateObj, Heap.lookup]

theorem Heap.lookup_updateObj_ne (h : Heap) (p q : Addr) (obj : ArrayObj) (hne : q ≠ p) :
    (h.updateObj p obj).lookup q = h.lookup q := by
  have hbf : (p == q) = false := by
    cases hEq : (p == q) with
    | false => rfl
    | true => exact False.elim (hne (beq_iff_eq.mp hEq).symm)
  simp only [Heap.updateObj, Heap.lookup, List.find?, hbf]
  rw [find?_filter_ne h.entries p q hne]

theorem Heap.lookup_allocObj_new (h : Heap) (rc hdrMeta len : Nat) (elems : List Val) :
    let res := h.allocObj rc hdrMeta len elems
    res.1.lookup res.2 = some { rc := rc, hdrMeta := hdrMeta, len := len, dataPtr := h.nextBuf, elems := elems } := by
  simp [Heap.allocObj, Heap.lookup]

theorem Heap.lookup_allocObj_old (h : Heap) (rc hdrMeta len : Nat) (elems : List Val)
    (q : Addr) (hne : q ≠ h.nextAddr) :
    (h.allocObj rc hdrMeta len elems).1.lookup q = h.lookup q := by
  exact lookup_cons_ne h.nextAddr q _ h.entries (h.nextAddr + 1) (h.nextBuf + 1) hne

/-- Heap well-formedness invariant. -/
structure HeapWF (h : Heap) : Prop where
  null_unallocated : h.lookup NULL_PTR = none
  nextAddr_pos     : 0 < h.nextAddr
  nextBuf_pos      : 0 < h.nextBuf
  elems_len_eq     : ∀ p obj, h.lookup p = some obj → obj.elems.length = obj.len
  dataPtr_nonzero  : ∀ p obj, h.lookup p = some obj → obj.dataPtr ≠ NULL_PTR
  fresh_above      : ∀ p, h.nextAddr ≤ p → h.lookup p = none

theorem HeapWF.updateObj_preserves {h : Heap} (hwf : HeapWF h) {p : Addr} {obj : ArrayObj}
    (hpNe : p ≠ NULL_PTR) (hpLt : p < h.nextAddr)
    (hLen : obj.elems.length = obj.len) (hDp : obj.dataPtr ≠ NULL_PTR) :
    HeapWF (h.updateObj p obj) where
  null_unallocated := by
    rw [Heap.lookup_updateObj_ne h p NULL_PTR obj (Ne.symm hpNe)]
    exact hwf.null_unallocated
  nextAddr_pos := hwf.nextAddr_pos
  nextBuf_pos := hwf.nextBuf_pos
  elems_len_eq := by
    intro q o hq
    by_cases hqp : q = p
    · subst hqp
      rw [Heap.lookup_updateObj_eq] at hq
      cases hq
      exact hLen
    · rw [Heap.lookup_updateObj_ne h p q obj hqp] at hq
      exact hwf.elems_len_eq q o hq
  dataPtr_nonzero := by
    intro q o hq
    by_cases hqp : q = p
    · subst hqp
      rw [Heap.lookup_updateObj_eq] at hq
      cases hq
      exact hDp
    · rw [Heap.lookup_updateObj_ne h p q obj hqp] at hq
      exact hwf.dataPtr_nonzero q o hq
  fresh_above := by
    intro q hq
    have hne : q ≠ p := Nat.ne_of_gt (Nat.lt_of_lt_of_le hpLt hq)
    rw [Heap.lookup_updateObj_ne h p q obj hne]
    exact hwf.fresh_above q hq

theorem HeapWF.allocObj_preserves {h : Heap} (hwf : HeapWF h)
    {rc hdrMeta len : Nat} {elems : List Val} (hLen : elems.length = len) :
    HeapWF (h.allocObj rc hdrMeta len elems).1 where
  null_unallocated := by
    have hne : NULL_PTR ≠ h.nextAddr := Nat.ne_of_lt hwf.nextAddr_pos
    rw [Heap.lookup_allocObj_old h rc hdrMeta len elems NULL_PTR hne]
    exact hwf.null_unallocated
  nextAddr_pos := Nat.lt_trans hwf.nextAddr_pos (Nat.lt_succ_self _)
  nextBuf_pos := Nat.lt_trans hwf.nextBuf_pos (Nat.lt_succ_self _)
  elems_len_eq := by
    intro q o hq
    by_cases hqp : q = h.nextAddr
    · subst hqp
      have hNew := Heap.lookup_allocObj_new h rc hdrMeta len elems
      simp only [Heap.allocObj] at hNew hq
      rw [hNew] at hq
      cases hq
      exact hLen
    · rw [Heap.lookup_allocObj_old h rc hdrMeta len elems q hqp] at hq
      exact hwf.elems_len_eq q o hq
  dataPtr_nonzero := by
    intro q o hq
    by_cases hqp : q = h.nextAddr
    · subst hqp
      have hNew := Heap.lookup_allocObj_new h rc hdrMeta len elems
      simp only [Heap.allocObj] at hNew hq
      rw [hNew] at hq
      cases hq
      exact Nat.ne_of_gt hwf.nextBuf_pos
    · rw [Heap.lookup_allocObj_old h rc hdrMeta len elems q hqp] at hq
      exact hwf.dataPtr_nonzero q o hq
  fresh_above := by
    intro q hq
    simp only [Heap.allocObj] at hq
    have hne : q ≠ h.nextAddr := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hq)
    rw [Heap.lookup_allocObj_old h rc hdrMeta len elems q hne]
    exact hwf.fresh_above q (Nat.le_of_succ_le hq)

theorem HeapWF.lookup_some_lt_nextAddr {h : Heap} (hwf : HeapWF h) {p : Addr} {obj : ArrayObj}
    (hl : h.lookup p = some obj) : p < h.nextAddr := by
  by_cases hlt : p < h.nextAddr
  · exact hlt
  · have hge : h.nextAddr ≤ p := Nat.le_of_not_lt hlt
    have hNone := hwf.fresh_above p hge
    rw [hNone] at hl
    cases hl

theorem HeapWF.lookup_some_ne_null {h : Heap} (hwf : HeapWF h) {p : Addr} {obj : ArrayObj}
    (hl : h.lookup p = some obj) : p ≠ NULL_PTR := by
  intro hEq
  subst hEq
  rw [hwf.null_unallocated] at hl
  cases hl

/-- In-place element mutation on a flat array object (preserves `rc`, `hdrMeta`, `len`, `dataPtr`). -/
def Heap.setElemInPlace (h : Heap) (p : Addr) (idx : Nat) (v : Val) : Heap :=
  match h.lookup p with
  | none => h
  | some obj => h.updateObj p { obj with elems := listSet obj.elems idx v }

/-- Reference-count increment (`s1_rc_dup`): increments `rc` by 1, creating an alias. -/
def Heap.incRc (h : Heap) (p : Addr) : Heap :=
  match h.lookup p with
  | none => h
  | some obj => h.updateObj p { obj with rc := obj.rc + 1 }

/-- Reference-count decrement (`s1_rc_drop`): decrements `rc` by 1 (saturating at 0). -/
def Heap.decRc (h : Heap) (p : Addr) : Heap :=
  match h.lookup p with
  | none => h
  | some obj => h.updateObj p { obj with rc := obj.rc - 1 }

/-- Copy-on-write clone-and-set used by `s1_arr_set_checked_rc` when `rc > 1`:
    decrements the original array's `rc` and allocates a fresh unique array with updated element. -/
def Heap.cowCloneAndSet (h : Heap) (p : Addr) (idx : Nat) (v : Val) : Heap × Addr :=
  match h.lookup p with
  | none => (h, NULL_PTR)
  | some obj =>
    let h1 := h.updateObj p { obj with rc := obj.rc - 1 }
    h1.allocObj FLG_RC1 obj.hdrMeta obj.len (listSet obj.elems idx v)

theorem Heap.setElemInPlace_lookup_eq (h : Heap) (p : Addr) (idx : Nat) (v : Val)
    (obj : ArrayObj) (hl : h.lookup p = some obj) :
    (h.setElemInPlace p idx v).lookup p = some { obj with elems := listSet obj.elems idx v } := by
  simp [Heap.setElemInPlace, hl, Heap.lookup_updateObj_eq]

theorem Heap.setElemInPlace_lookup_ne (h : Heap) (p q : Addr) (idx : Nat) (v : Val)
    (hne : q ≠ p) :
    (h.setElemInPlace p idx v).lookup q = h.lookup q := by
  unfold Heap.setElemInPlace
  cases h.lookup p with
  | none => rfl
  | some obj => exact Heap.lookup_updateObj_ne h p q _ hne

theorem HeapWF.setElemInPlace_preserves {h : Heap} (hwf : HeapWF h) (p : Addr) (idx : Nat) (v : Val) :
    HeapWF (h.setElemInPlace p idx v) := by
  unfold Heap.setElemInPlace
  cases hl : h.lookup p with
  | none => exact hwf
  | some obj =>
    apply hwf.updateObj_preserves
    · exact hwf.lookup_some_ne_null hl
    · exact hwf.lookup_some_lt_nextAddr hl
    · rw [listSet_length]
      exact hwf.elems_len_eq p obj hl
    · exact hwf.dataPtr_nonzero p obj hl

theorem HeapWF.incRc_preserves {h : Heap} (hwf : HeapWF h) (p : Addr) :
    HeapWF (h.incRc p) := by
  unfold Heap.incRc
  cases hl : h.lookup p with
  | none => exact hwf
  | some obj =>
    apply hwf.updateObj_preserves
    · exact hwf.lookup_some_ne_null hl
    · exact hwf.lookup_some_lt_nextAddr hl
    · exact hwf.elems_len_eq p obj hl
    · exact hwf.dataPtr_nonzero p obj hl

theorem HeapWF.decRc_preserves {h : Heap} (hwf : HeapWF h) (p : Addr) :
    HeapWF (h.decRc p) := by
  unfold Heap.decRc
  cases hl : h.lookup p with
  | none => exact hwf
  | some obj =>
    apply hwf.updateObj_preserves
    · exact hwf.lookup_some_ne_null hl
    · exact hwf.lookup_some_lt_nextAddr hl
    · exact hwf.elems_len_eq p obj hl
    · exact hwf.dataPtr_nonzero p obj hl

theorem HeapWF.cowCloneAndSet_preserves {h : Heap} (hwf : HeapWF h) (p : Addr) (idx : Nat) (v : Val) :
    HeapWF (h.cowCloneAndSet p idx v).1 := by
  unfold Heap.cowCloneAndSet
  cases hl : h.lookup p with
  | none => exact hwf
  | some obj =>
    have hwf1 : HeapWF (h.updateObj p { obj with rc := obj.rc - 1 }) := by
      apply hwf.updateObj_preserves
      · exact hwf.lookup_some_ne_null hl
      · exact hwf.lookup_some_lt_nextAddr hl
      · exact hwf.elems_len_eq p obj hl
      · exact hwf.dataPtr_nonzero p obj hl
    apply hwf1.allocObj_preserves
    rw [listSet_length]
    exact hwf.elems_len_eq p obj hl

/-- Semantic uniqueness & flat non-RC header witness for array `p` in heap `h`:
    `p ≠ 0`, `hdrMeta` is flat non-RC, `rc = 1`, `len = l0`, and `dataPtr = d0`. -/
def UniqueFlatWitness (h : Heap) (p : Addr) (l0 : Nat) (d0 : Addr) : Prop :=
  p ≠ NULL_PTR ∧
  ∃ obj, h.lookup p = some obj ∧
    isFlatNonRc obj.hdrMeta = true ∧
    obj.rc = FLG_RC1 ∧
    obj.len = l0 ∧
    obj.dataPtr = d0

/-- Semantic flat-read header witness for array `p` in heap `h` (`s1_arr_get_checked`). -/
def FlatReadWitness (h : Heap) (p : Addr) (l0 : Nat) (d0 : Addr) : Prop :=
  p ≠ NULL_PTR ∧
  ∃ obj, h.lookup p = some obj ∧
    isFlat obj.hdrMeta = true ∧
    obj.len = l0 ∧
    obj.dataPtr = d0

theorem UniqueFlatWitness.toFlatRead {h : Heap} {p : Addr} {l0 : Nat} {d0 : Addr}
    (hw : UniqueFlatWitness h p l0 d0) : FlatReadWitness h p l0 d0 := by
  rcases hw with ⟨hp, obj, hl, hFlat, _, hLen, hDp⟩
  exact ⟨hp, obj, hl, isFlat_of_isFlatNonRc obj.hdrMeta hFlat, hLen, hDp⟩

/-- Crucial header-invariance law: in-place element write preserves `UniqueFlatWitness`
    for `p` with the exact same `(l0, d0)`. -/
theorem UniqueFlatWitness.preserves_setElemInPlace {h : Heap} {p : Addr} {l0 : Nat} {d0 : Addr}
    (hw : UniqueFlatWitness h p l0 d0) (idx : Nat) (v : Val) :
    UniqueFlatWitness (h.setElemInPlace p idx v) p l0 d0 := by
  rcases hw with ⟨hp, obj, hl, hFlat, hRc, hLen, hDp⟩
  refine ⟨hp, { obj with elems := listSet obj.elems idx v }, ?_, hFlat, hRc, hLen, hDp⟩
  exact Heap.setElemInPlace_lookup_eq h p idx v obj hl

/-- Modifying a disjoint heap address `q ≠ p` preserves `UniqueFlatWitness` for `p`. -/
theorem UniqueFlatWitness.preserves_updateObj_ne {h : Heap} {p q : Addr} {l0 : Nat} {d0 : Addr}
    (hw : UniqueFlatWitness h p l0 d0) (obj' : ArrayObj) (hne : p ≠ q) :
    UniqueFlatWitness (h.updateObj q obj') p l0 d0 := by
  rcases hw with ⟨hp, obj, hl, hFlat, hRc, hLen, hDp⟩
  refine ⟨hp, obj, ?_, hFlat, hRc, hLen, hDp⟩
  rw [Heap.lookup_updateObj_ne h q p obj' hne]
  exact hl

/-- Allocating a fresh object preserves `UniqueFlatWitness` for any existing address `p`. -/
theorem UniqueFlatWitness.preserves_allocObj {h : Heap} (hwf : HeapWF h)
    {p : Addr} {l0 : Nat} {d0 : Addr}
    (hw : UniqueFlatWitness h p l0 d0) (rc hdrMeta len : Nat) (elems : List Val) :
    UniqueFlatWitness (h.allocObj rc hdrMeta len elems).1 p l0 d0 := by
  rcases hw with ⟨hp, obj, hl, hFlat, hRc, hLen, hDp⟩
  have hlt : p < h.nextAddr := hwf.lookup_some_lt_nextAddr hl
  have hne : p ≠ h.nextAddr := Nat.ne_of_lt hlt
  refine ⟨hp, obj, ?_, hFlat, hRc, hLen, hDp⟩
  rw [Heap.lookup_allocObj_old h rc hdrMeta len elems p hne]
  exact hl


/-! ============================================================================
    Part 2: Runtime Semantics of Checked vs. Hoisted `s1_arr_set` /
            `s1_arr_get_checked` & Preheader Witness Soundness
    ============================================================================ -/

/-- Outcome of executing an array element write (`s1_arr_set`). -/
inductive SetOutcome where
  | ok (h' : Heap) (resPtr : Addr) (tookSlow : Bool) : SetOutcome
  | trap : SetOutcome
  deriving DecidableEq, Repr

/-- Outcome of executing an array element read (`s1_arr_get_checked`). -/
inductive GetOutcome where
  | ok (v : Val) (tookSlow : Bool) : GetOutcome
  | trap : GetOutcome
  deriving DecidableEq, Repr

/-- Slow-path runtime helper `s1_arr_set_checked_rc(p, idx, v)`:
    handles null/OOB traps, unique in-place writes, and shared (`rc > 1`) COW clones. -/
def evalArrSetSlowPath (h : Heap) (p : Addr) (idx : Nat) (v : Val) : SetOutcome :=
  if p == NULL_PTR then .trap
  else
    match h.lookup p with
    | none => .trap
    | some obj =>
      if idx < obj.len then
        if obj.rc == FLG_RC1 then
          .ok (h.setElemInPlace p idx v) p true
        else
          let (h', p') := h.cowCloneAndSet p idx v
          .ok h' p' true
      else
        .trap

/-- Full checked `s1_arr_set` operational semantics (mirroring `emit_fast_flat_arr_set`):
    checks `p != 0`, `isFlatNonRc(hdrMeta)`, `rc == 1`, and `idx < len` before fast-path
    in-place write; otherwise falls back to `s1_arr_set_checked_rc`. -/
def evalArrSetChecked (h : Heap) (p : Addr) (idx : Nat) (v : Val) : SetOutcome :=
  if p != NULL_PTR then
    match h.lookup p with
    | none => evalArrSetSlowPath h p idx v
    | some obj =>
      if isFlatNonRc obj.hdrMeta && obj.isUnique then
        if idx < obj.len then
          .ok (h.setElemInPlace p idx v) p false
        else
          evalArrSetSlowPath h p idx v
      else
        evalArrSetSlowPath h p idx v
  else
    evalArrSetSlowPath h p idx v

/-- Hoisted `s1_arr_set` operational semantics (mirroring `rewrite_plan` in `ir_opt_arr_uniq.zed`):
    when `uniqFlag = true`, skips `p != 0`, `hdrMeta` check, `rc == 1` check, and `len`/`data_p`
    header reloads, using hoisted `hoistedLen` directly; when `uniqFlag = false` or
    `idx ≥ hoistedLen`, branches to `s1_arr_set_checked_rc`. -/
def evalArrSetHoisted (h : Heap) (p : Addr) (hoistedLen : Nat) (_hoistedDp : Addr)
    (uniqFlag : Bool) (idx : Nat) (v : Val) : SetOutcome :=
  if uniqFlag then
    if idx < hoistedLen then
      .ok (h.setElemInPlace p idx v) p false
    else
      evalArrSetSlowPath h p idx v
  else
    evalArrSetSlowPath h p idx v

/-- Observable equivalence of `SetOutcome` (ignoring internal fast/slow path tag,
    comparing only observable heap state, returned pointer, and trap status). -/
def SetOutcome.obsEq : SetOutcome → SetOutcome → Prop
  | .ok h1 p1 _, .ok h2 p2 _ => h1 = h2 ∧ p1 = p2
  | .trap, .trap => True
  | _, _ => False

theorem SetOutcome.obsEq_refl (o : SetOutcome) : SetOutcome.obsEq o o := by
  cases o with
  | ok h p s => exact ⟨rfl, rfl⟩
  | trap => trivial

/-- Slow-path runtime helper `s1_arr_get_checked(p, idx)`. -/
def evalArrGetSlowPath (h : Heap) (p : Addr) (idx : Nat) : GetOutcome :=
  if p == NULL_PTR then .trap
  else
    match h.lookup p with
    | none => .trap
    | some obj =>
      match listGet? obj.elems idx with
      | some v => .ok v true
      | none => .trap

/-- Full checked `s1_arr_get_checked` operational semantics (mirroring `emit_fast_flat_arr_get_*`). -/
def evalArrGetChecked (h : Heap) (p : Addr) (idx : Nat) : GetOutcome :=
  if p != NULL_PTR then
    match h.lookup p with
    | none => evalArrGetSlowPath h p idx
    | some obj =>
      if isFlat obj.hdrMeta then
        if idx < obj.len then
          match listGet? obj.elems idx with
          | some v => .ok v false
          | none => evalArrGetSlowPath h p idx
        else
          evalArrGetSlowPath h p idx
      else
        evalArrGetSlowPath h p idx
  else
    evalArrGetSlowPath h p idx

/-- Hoisted `s1_arr_get_checked` operational semantics:
    when `uniqFlag = true`, skips `p != 0`, `hdrMeta` check, and header loads;
    when `uniqFlag = false`, branches directly to slow path `s1_arr_get_checked`. -/
def evalArrGetHoisted (h : Heap) (p : Addr) (hoistedLen : Nat) (_hoistedDp : Addr)
    (uniqFlag : Bool) (idx : Nat) : GetOutcome :=
  if uniqFlag then
    if idx < hoistedLen then
      match h.lookup p with
      | some obj =>
        match listGet? obj.elems idx with
        | some v => .ok v false
        | none => evalArrGetSlowPath h p idx
      | none => evalArrGetSlowPath h p idx
    else
      evalArrGetSlowPath h p idx
  else
    evalArrGetSlowPath h p idx

/-- Observable equivalence of `GetOutcome` (ignoring internal fast/slow path tag). -/
def GetOutcome.obsEq : GetOutcome → GetOutcome → Prop
  | .ok v1 _, .ok v2 _ => v1 = v2
  | .trap, .trap => True
  | _, _ => False

theorem GetOutcome.obsEq_refl (o : GetOutcome) : GetOutcome.obsEq o o := by
  cases o with
  | ok v s => rfl
  | trap => trivial

/-- Preheader witness computation mirroring `emit_pre` in `ir_opt_arr_uniq.zed`:
    checks `p != 0`, `(hdrMeta & 16392) == 16384`, `rc == 1`, and if all hold loads `(len, data_p)`. -/
structure PreheaderWitness where
  uniqFlag : Bool
  len      : Nat
  dataPtr  : Addr
  deriving DecidableEq, Repr

def preheaderCheck (h : Heap) (p : Addr) : PreheaderWitness :=
  if p != NULL_PTR then
    match h.lookup p with
    | none => { uniqFlag := false, len := 0, dataPtr := 0 }
    | some obj =>
      if isFlatNonRc obj.hdrMeta && obj.isUnique then
        { uniqFlag := true, len := obj.len, dataPtr := obj.dataPtr }
      else
        { uniqFlag := false, len := 0, dataPtr := 0 }
  else
    { uniqFlag := false, len := 0, dataPtr := 0 }

/-- Exact soundness & completeness of `preheaderCheck` (`emit_pre`):
    `uniqFlag = true` iff `UniqueFlatWitness h p l0 d0` holds. -/
theorem preheaderCheck_true_iff (h : Heap) (p : Addr) (l0 : Nat) (d0 : Addr) :
    preheaderCheck h p = { uniqFlag := true, len := l0, dataPtr := d0 } ↔
    UniqueFlatWitness h p l0 d0 := by
  constructor
  · intro hPre
    unfold preheaderCheck at hPre
    cases hp : (p != NULL_PTR) with
    | false =>
      rw [hp] at hPre
      simp at hPre
    | true =>
      rw [hp] at hPre
      cases hl : h.lookup p with
      | none =>
        rw [hl] at hPre
        simp at hPre
      | some obj =>
        simp only [hl, ↓reduceIte] at hPre
        cases hCond : (isFlatNonRc obj.hdrMeta && obj.isUnique) with
        | false =>
          rw [hCond] at hPre
          simp at hPre
        | true =>
          rw [hCond] at hPre
          simp only [↓reduceIte, PreheaderWitness.mk.injEq, true_and] at hPre
          rcases hPre with ⟨hLen, hDp⟩
          have hBoth := Bool.and_eq_true_iff.mp hCond
          have hRc : obj.rc = FLG_RC1 := beq_iff_eq.mp hBoth.2
          have hpNe : p ≠ NULL_PTR := bne_iff_ne.mp hp
          exact ⟨hpNe, obj, hl, hBoth.1, hRc, hLen, hDp⟩
  · intro hw
    rcases hw with ⟨hpNe, obj, hl, hFlat, hRc, hLen, hDp⟩
    have hp : (p != NULL_PTR) = true := bne_iff_ne.mpr hpNe
    have hUniq : obj.isUnique = true := beq_iff_eq.mpr hRc
    unfold preheaderCheck
    rw [hp, hl]
    simp [hFlat, hUniq, hLen, hDp]

/-- Single-site fast-path equivalence for `s1_arr_set`:
    under `UniqueFlatWitness h p l0 d0`, hoisted set equals checked set identically
    (including fast/slow path tag!). -/
theorem evalArrSetHoisted_eq_checked_of_witness {h : Heap} {p : Addr} {l0 : Nat} {d0 : Addr}
    (hw : UniqueFlatWitness h p l0 d0) (idx : Nat) (v : Val) :
    evalArrSetHoisted h p l0 d0 true idx v = evalArrSetChecked h p idx v := by
  rcases hw with ⟨hpNe, obj, hl, hFlat, hRc, hLen, _⟩
  have hp : (p != NULL_PTR) = true := bne_iff_ne.mpr hpNe
  have hUniq : obj.isUnique = true := beq_iff_eq.mpr hRc
  unfold evalArrSetHoisted evalArrSetChecked
  rw [hp, hl]
  simp [hFlat, hUniq, hLen]

/-- Single-site slow-path fallback equivalence for `s1_arr_set`:
    when `uniqFlag = false`, hoisted set is observably equivalent to checked set
    for EVERY heap and pointer (even if the array happened to be unique, because
    `evalArrSetSlowPath` performs the exact same in-place write when `rc == 1`!). -/
theorem evalArrSetHoisted_obsEq_checked_of_false (h : Heap) (p : Addr) (l0 : Nat) (d0 : Addr)
    (idx : Nat) (v : Val) :
    SetOutcome.obsEq (evalArrSetHoisted h p l0 d0 false idx v) (evalArrSetChecked h p idx v) := by
  unfold evalArrSetHoisted evalArrSetChecked
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hp : (p != NULL_PTR) with
  | false =>
    simp [SetOutcome.obsEq_refl]
  | true =>
    simp only [↓reduceIte]
    cases hl : h.lookup p with
    | none => exact SetOutcome.obsEq_refl _
    | some obj =>
      cases hCond : (isFlatNonRc obj.hdrMeta && obj.isUnique) with
      | false =>
        simp only [hCond, Bool.false_eq_true, ↓reduceIte]
        exact SetOutcome.obsEq_refl _
      | true =>
        simp only [hCond, ↓reduceIte]
        by_cases hIdx : idx < obj.len
        · simp only [hIdx, ↓reduceIte]
          have hBoth := Bool.and_eq_true_iff.mp hCond
          have hRc : (obj.rc == FLG_RC1) = true := hBoth.2
          have hpEq : (p == NULL_PTR) = false := by
            have hne : p ≠ NULL_PTR := bne_iff_ne.mp hp
            cases h0 : (p == NULL_PTR) with
            | false => rfl
            | true => exact False.elim (hne (beq_iff_eq.mp h0))
          unfold evalArrSetSlowPath
          rw [hpEq]
          simp [hl, hIdx, hRc, SetOutcome.obsEq]
        · simp only [hIdx, ↓reduceIte]
          exact SetOutcome.obsEq_refl _

/-- Single-site fast-path equivalence for `s1_arr_get_checked`:
    under `UniqueFlatWitness h p l0 d0`, hoisted get equals checked get identically! -/
theorem evalArrGetHoisted_eq_checked_of_witness {h : Heap} {p : Addr} {l0 : Nat} {d0 : Addr}
    (hw : UniqueFlatWitness h p l0 d0) (idx : Nat) :
    evalArrGetHoisted h p l0 d0 true idx = evalArrGetChecked h p idx := by
  rcases hw with ⟨hpNe, obj, hl, hFlat, _, hLen, _⟩
  have hp : (p != NULL_PTR) = true := bne_iff_ne.mpr hpNe
  have hFl : isFlat obj.hdrMeta = true := isFlat_of_isFlatNonRc obj.hdrMeta hFlat
  unfold evalArrGetHoisted evalArrGetChecked
  rw [hp, hl]
  simp [hFl, hLen]

/-- Single-site slow-path fallback equivalence for `s1_arr_get_checked`:
    when `uniqFlag = false`, hoisted get is observably equivalent to checked get
    for EVERY well-formed heap and pointer! -/
theorem evalArrGetHoisted_obsEq_checked_of_false (h : Heap) (p : Addr) (l0 : Nat) (d0 : Addr)
    (idx : Nat) :
    GetOutcome.obsEq (evalArrGetHoisted h p l0 d0 false idx) (evalArrGetChecked h p idx) := by
  unfold evalArrGetHoisted evalArrGetChecked
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hp : (p != NULL_PTR) with
  | false => exact GetOutcome.obsEq_refl _
  | true =>
    simp only [↓reduceIte]
    cases hl : h.lookup p with
    | none => exact GetOutcome.obsEq_refl _
    | some obj =>
      cases hFl : isFlat obj.hdrMeta with
      | false =>
        simp only [hFl, Bool.false_eq_true, ↓reduceIte]
        exact GetOutcome.obsEq_refl _
      | true =>
        simp only [hFl, ↓reduceIte]
        by_cases hIdx : idx < obj.len
        · simp only [hIdx, ↓reduceIte]
          cases hg : listGet? obj.elems idx with
          | none =>
            exact GetOutcome.obsEq_refl _
          | some v =>
            have hpEq : (p == NULL_PTR) = false := by
              have hne : p ≠ NULL_PTR := bne_iff_ne.mp hp
              cases h0 : (p == NULL_PTR) with
              | false => rfl
              | true => exact False.elim (hne (beq_iff_eq.mp h0))
            unfold evalArrGetSlowPath
            rw [hpEq]
            simp [hl, hg, GetOutcome.obsEq]
        · simp only [hIdx, ↓reduceIte]
          exact GetOutcome.obsEq_refl _

/-- `evalArrSetSlowPath` preserves `HeapWF`. -/
theorem evalArrSetSlowPath_preserves_wf {h h' : Heap} {p p' : Addr} {idx : Nat} {v : Val} {s : Bool}
    (hwf : HeapWF h) (hEval : evalArrSetSlowPath h p idx v = .ok h' p' s) :
    HeapWF h' := by
  unfold evalArrSetSlowPath at hEval
  cases hp : (p == NULL_PTR) with
  | true =>
    rw [hp] at hEval
    simp at hEval
  | false =>
    rw [hp] at hEval
    simp only [Bool.false_eq_true, ↓reduceIte] at hEval
    cases hl : h.lookup p with
    | none =>
      rw [hl] at hEval
      cases hEval
    | some obj =>
      rw [hl] at hEval
      by_cases hIdx : idx < obj.len
      · simp only [hIdx, ↓reduceIte] at hEval
        cases hRc : (obj.rc == FLG_RC1) with
        | true =>
          rw [hRc] at hEval
          simp only [↓reduceIte, SetOutcome.ok.injEq] at hEval
          rcases hEval with ⟨rfl, _, _⟩
          exact hwf.setElemInPlace_preserves p idx v
        | false =>
          rw [hRc] at hEval
          simp only [Bool.false_eq_true, ↓reduceIte] at hEval
          cases hCow : h.cowCloneAndSet p idx v with
          | mk hc pc =>
            rw [hCow] at hEval
            simp only [SetOutcome.ok.injEq] at hEval
            rcases hEval with ⟨rfl, _, _⟩
            have := hwf.cowCloneAndSet_preserves p idx v
            rw [hCow] at this
            exact this
      · simp only [hIdx, ↓reduceIte] at hEval
        cases hEval

/-- `evalArrSetChecked` preserves `HeapWF`. -/
theorem evalArrSetChecked_preserves_wf {h h' : Heap} {p p' : Addr} {idx : Nat} {v : Val} {s : Bool}
    (hwf : HeapWF h) (hEval : evalArrSetChecked h p idx v = .ok h' p' s) :
    HeapWF h' := by
  unfold evalArrSetChecked at hEval
  cases hp : (p != NULL_PTR) with
  | false =>
    rw [hp] at hEval
    simp only [Bool.false_eq_true, ↓reduceIte] at hEval
    exact evalArrSetSlowPath_preserves_wf hwf hEval
  | true =>
    rw [hp] at hEval
    simp only [↓reduceIte] at hEval
    cases hl : h.lookup p with
    | none =>
      rw [hl] at hEval
      exact evalArrSetSlowPath_preserves_wf hwf hEval
    | some obj =>
      simp only [hl] at hEval
      cases hCond : (isFlatNonRc obj.hdrMeta && obj.isUnique) with
      | false =>
        rw [hCond] at hEval
        simp only [Bool.false_eq_true, ↓reduceIte] at hEval
        exact evalArrSetSlowPath_preserves_wf hwf hEval
      | true =>
        rw [hCond] at hEval
        simp only [↓reduceIte] at hEval
        by_cases hIdx : idx < obj.len
        · simp only [hIdx, ↓reduceIte, SetOutcome.ok.injEq] at hEval
          rcases hEval with ⟨rfl, _, _⟩
          exact hwf.setElemInPlace_preserves p idx v
        · simp only [hIdx, ↓reduceIte] at hEval
          exact evalArrSetSlowPath_preserves_wf hwf hEval


/-! ============================================================================
    Part 3: Acyclic SSA Chain IR, Lineage Closure & `safe_loop` Aliasing-Freedom
    ============================================================================ -/

/-- Classification of external calls mirroring `safe_loop` in `ir_opt_arr_uniq_helpers.zed`. -/
inductive ExtCallKind where
  | arrGetChecked    -- `s1_arr_get_checked` (read-only on arg 0)
  | arrGetUnchecked  -- `s1_arr_get_unchecked` (read-only on arg 0)
  | arrLen           -- `s1_arr_len` (read-only on arg 0)
  | rcDup            -- `s1_rc_dup` (aliasing RC increment!)
  | rcDrop           -- `s1_rc_drop` (RC decrement!)
  | unknownMut       -- unknown external call (may alias, resize, or mutate heap)
  | pureScalar       -- pure scalar helper touching no array pointers
  deriving DecidableEq, Repr

/-- Decidable check for whitelisted read-only array runtime calls (mirroring `ro` in `safe_loop`). -/
def ExtCallKind.isReadOnlyArr : ExtCallKind → Bool
  | .arrGetChecked => true
  | .arrGetUnchecked => true
  | .arrLen => true
  | _ => false

/-- Pure scalar unary/binary operations modeled in acyclic SSA chains. -/
inductive PureOpKind where
  | constVal (c : Val)
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

/-- Acyclic SSA chain instruction covering checked/hoisted array ops, RC ops,
    memory stores, external calls, pure scalar ops, and SSA copies/phis. -/
inductive ChainInstr where
  | arrSetChecked (dst : Reg) (arr : Reg) (idx : Reg) (val : Reg)
  | arrSetHoisted (dst : Reg) (arr : Reg) (lenReg : Reg) (dpReg : Reg)
                  (uniqReg : Reg) (idx : Reg) (val : Reg)
  | arrGetChecked (dst : Reg) (arr : Reg) (idx : Reg)
  | arrGetHoisted (dst : Reg) (arr : Reg) (lenReg : Reg) (dpReg : Reg)
                  (uniqReg : Reg) (idx : Reg)
  | rcDup         (arr : Reg)
  | storeMem      (base : Reg) (val : Reg)
  | extCall       (dst : Reg) (kind : ExtCallKind) (args : List Reg)
  | pureOp        (dst : Reg) (op : PureOpKind) (a0 a1 : Reg)
  | copyReg       (dst : Reg) (src : Reg)
  deriving DecidableEq, Repr

/-- Optional destination register defined by a `ChainInstr`. -/
def ChainInstr.defReg? : ChainInstr → Option Reg
  | .arrSetChecked d _ _ _ => some d
  | .arrSetHoisted d _ _ _ _ _ _ => some d
  | .arrGetChecked d _ _ => some d
  | .arrGetHoisted d _ _ _ _ _ => some d
  | .rcDup _ => none
  | .storeMem _ _ => none
  | .extCall d _ _ => some d
  | .pureOp d _ _ _ => some d
  | .copyReg d _ => some d

/-- Registers read (used) by a `ChainInstr`. -/
def ChainInstr.useRegs : ChainInstr → List Reg
  | .arrSetChecked _ a i v => [a, i, v]
  | .arrSetHoisted _ a l d u i v => [a, l, d, u, i, v]
  | .arrGetChecked _ a i => [a, i]
  | .arrGetHoisted _ a l d u i => [a, l, d, u, i]
  | .rcDup a => [a]
  | .storeMem b v => [b, v]
  | .extCall _ _ args => args
  | .pureOp _ (.constVal _) _ _ => []
  | .pureOp _ _ a0 a1 => [a0, a1]
  | .copyReg _ s => [s]

/-- Decidable register membership test in a finite register set. -/
def memReg (r : Reg) (rs : List Reg) : Bool :=
  rs.any (fun x => x == r)

theorem memReg_eq_true_iff (r : Reg) (rs : List Reg) :
    memReg r rs = true ↔ r ∈ rs := by
  induction rs with
  | nil => simp [memReg]
  | cons x xs ih =>
    simp only [memReg, List.any_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · intro h
      cases h with
      | inl heq => exact Or.inl heq.symm
      | inr htl => exact Or.inr (ih.mp htl)
    · intro h
      cases h with
      | inl heq => exact Or.inl heq.symm
      | inr htl => exact Or.inr (ih.mpr htl)

theorem memReg_eq_false_iff (r : Reg) (rs : List Reg) :
    memReg r rs = false ↔ r ∉ rs := by
  constructor
  · intro h hMem
    have hT := (memReg_eq_true_iff r rs).mpr hMem
    rw [h] at hT
    cases hT
  · intro hNot
    cases hEq : memReg r rs with
    | false => rfl
    | true => exact False.elim (hNot ((memReg_eq_true_iff r rs).mp hEq))

/-- Acyclic SSA well-formedness check for a list of instructions given already-defined
    registers `defined`:
    - every used register is already in `defined` (topological / acyclic def-before-use),
    - every defined register is fresh (`∉ defined`, strict SSA single assignment). -/
def acyclicInstrsWF (defined : List Reg) : List ChainInstr → Bool
  | [] => true
  | ins :: rest =>
    let usesOk := ins.useRegs.all (fun r => memReg r defined)
    match ins.defReg? with
    | none => usesOk && acyclicInstrsWF defined rest
    | some d => usesOk && !memReg d defined && acyclicInstrsWF (d :: defined) rest

/-- An acyclic function body targeted by array uniqueness-check & header-load hoisting. -/
structure ChainProg where
  initArr    : Reg        -- initial array SSA register (preheader value)
  paramRegs  : List Reg   -- other live input registers (indices, values, etc.)
  body       : List ChainInstr
  outReg     : Reg        -- final observable result register (e.g., latch backedge or return)
  cryptosafe : Bool       -- `@cryptosafe` attribute (must skip verbatim when `true`)
  deriving DecidableEq, Repr

/-- Full acyclic SSA well-formedness of a `ChainProg`:
    `initArr` is disjoint from `paramRegs`, the body is strictly acyclic SSA,
    and `outReg` is defined by the end of the body. -/
def definedAfterBody (init : List Reg) : List ChainInstr → List Reg
  | [] => init
  | ins :: rest =>
    match ins.defReg? with
    | none => definedAfterBody init rest
    | some d => definedAfterBody (d :: init) rest

def ChainProg.wf (prog : ChainProg) : Bool :=
  !memReg prog.initArr prog.paramRegs &&
  acyclicInstrsWF (prog.initArr :: prog.paramRegs) prog.body &&
  memReg prog.outReg (definedAfterBody (prog.initArr :: prog.paramRegs) prog.body)

/-- Compute the array lineage set `lin` along an acyclic chain starting from `[initArr]`,
    mirroring `pl.lin` propagation in `build_plan_for_bp` and `prop_lin_bps`. -/
def computeLineageStep (lin : List Reg) : ChainInstr → List Reg
  | .arrSetChecked d a _ _ => if memReg a lin then d :: lin else lin
  | .arrSetHoisted d a _ _ _ _ _ => if memReg a lin then d :: lin else lin
  | .copyReg d s => if memReg s lin then d :: lin else lin
  | _ => lin

def computeLineage (lin : List Reg) : List ChainInstr → List Reg
  | [] => lin
  | ins :: rest => computeLineage (computeLineageStep lin ins) rest

theorem memReg_computeLineageStep_mono (lin : List Reg) (ins : ChainInstr) (r : Reg)
    (h : memReg r lin = true) :
    memReg r (computeLineageStep lin ins) = true := by
  cases ins <;> simp only [computeLineageStep]
  · split
    · simp only [memReg, List.any_cons, Bool.or_eq_true]
      exact Or.inr h
    · exact h
  · split
    · simp only [memReg, List.any_cons, Bool.or_eq_true]
      exact Or.inr h
    · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · split
    · simp only [memReg, List.any_cons, Bool.or_eq_true]
      exact Or.inr h
    · exact h

theorem memReg_computeLineage_mono (lin : List Reg) (body : List ChainInstr) (r : Reg)
    (h : memReg r lin = true) :
    memReg r (computeLineage lin body) = true := by
  induction body generalizing lin with
  | nil => exact h
  | cons ins rest ih =>
    exact ih (computeLineageStep lin ins) (memReg_computeLineageStep_mono lin ins r h)

/-- Helper: check that no register in `args` at position `≥ startIdx` belongs to `lin`
    (unless `allowPos0 = true` and position is `0`). -/
def callArgsSafe (lin : List Reg) (allowPos0 : Bool) : Nat → List Reg → Bool
  | _, [] => true
  | pos, a :: rest =>
    let argOk := !memReg a lin || (allowPos0 && pos == 0)
    argOk && callArgsSafe lin allowPos0 (pos + 1) rest

/-- Single-instruction safety predicate mirroring `safe_loop` in `ir_opt_arr_uniq_helpers.zed`:
    - `arrSetChecked d a i v`: index `i` and value `v` must NOT be in `lin` (preventing
      self-storing the array pointer into itself or using pointer as index).
    - `arrGetChecked d a i`: index `i` must NOT be in `lin`.
    - `rcDup a`: FORBIDDEN if `a ∈ lin` (`s1_rc_dup` creates an alias!).
    - `storeMem b v`: FORBIDDEN if `b ∈ lin` or `v ∈ lin` (mirrors `IR[#store_i64]` guard).
    - `extCall d kind args`:
      - read-only array calls (`s1_arr_get_checked`, `s1_arr_get_unchecked`, `s1_arr_len`):
        lineage allowed ONLY at arg slot 0 (`callArgsSafe lin true 0 args`).
      - `rcDup`, `rcDrop`, `unknownMut`: FORBIDDEN if ANY arg is in `lin`
        (and `unknownMut` is conservatively forbidden on the chain altogether unless
        proven disjoint — here we forbid `unknownMut` whenever it can mutate heap,
        or forbid any `unknownMut` instruction in the safe region!).
      - `pureScalar`: FORBIDDEN if any arg is in `lin`.
    - `pureOp d op a0 a1`: FORBIDDEN if any source is in `lin` (no pointer arithmetic/escape).
    - `copyReg d s`: if `s ∈ lin`, then `d ∈ lin` (lineage closure). -/
def safeInstr (lin : List Reg) : ChainInstr → Bool
  | .arrSetChecked d a i v =>
    !memReg i lin && !memReg v lin && (memReg a lin == memReg d lin)
  | .arrSetHoisted d a l dp u i v =>
    !memReg l lin && !memReg dp lin && !memReg u lin && !memReg i lin && !memReg v lin &&
    (memReg a lin == memReg d lin)
  | .arrGetChecked d _ i =>
    !memReg i lin && !memReg d lin
  | .arrGetHoisted d _ l dp u i =>
    !memReg l lin && !memReg dp lin && !memReg u lin && !memReg i lin && !memReg d lin
  | .rcDup a =>
    !memReg a lin
  | .storeMem b v =>
    !memReg b lin && !memReg v lin
  | .extCall d kind args =>
    match kind with
    | .arrGetChecked | .arrGetUnchecked | .arrLen =>
      !memReg d lin && callArgsSafe lin true 0 args
    | .pureScalar =>
      !memReg d lin && callArgsSafe lin false 0 args
    | .rcDup | .rcDrop =>
      !memReg d lin && callArgsSafe lin false 0 args
    | .unknownMut =>
      false
  | .pureOp d (.constVal _) _ _ =>
    !memReg d lin
  | .pureOp d _ a0 a1 =>
    !memReg d lin && !memReg a0 lin && !memReg a1 lin
  | .copyReg d s =>
    memReg s lin == memReg d lin

/-- Chain-level safety check: every instruction in `body` satisfies `safeInstr lin`. -/
def safeChain (lin : List Reg) (body : List ChainInstr) : Bool :=
  body.all (safeInstr lin)

/-- Count hoistable `arrSetChecked` sites touching lineage `lin`. -/
def countHoistableSets (lin : List Reg) : List ChainInstr → Nat
  | [] => 0
  | .arrSetChecked _ a _ _ :: rest =>
    (if memReg a lin then 1 else 0) + countHoistableSets lin rest
  | _ :: rest => countHoistableSets lin rest

/-- Count hoistable `arrGetChecked` sites touching lineage `lin`. -/
def countHoistableGets (lin : List Reg) : List ChainInstr → Nat
  | [] => 0
  | .arrGetChecked _ a _ :: rest =>
    (if memReg a lin then 1 else 0) + countHoistableGets lin rest
  | _ :: rest => countHoistableGets lin rest

/-- Hoisting statistics mirroring `ArrUniqStats` in `ir_opt_arr_uniq.zed`:
    each hoisted set eliminates 3 checks (`nz`, `fl`, `uq`) and 4 header loads
    (`hdrMeta`, `rc`, `len`, `data_p`); each hoisted get eliminates 2 checks (`nz`, `fl`)
    and 3 header loads (`hdrMeta`, `len`, `data_p`). -/
structure HoistStats where
  chainsHoisted       : Nat
  uniqChecksHoisted   : Nat
  hdrLoadsHoisted     : Nat
  fnsSkippedCryptosafe : Nat
  deriving DecidableEq, Repr

def computeHoistStats (lin : List Reg) (body : List ChainInstr) : HoistStats :=
  let sc := countHoistableSets lin body
  let gc := countHoistableGets lin body
  { chainsHoisted := if sc + gc > 0 then 1 else 0
    uniqChecksHoisted := sc * 3 + gc * 2
    hdrLoadsHoisted := sc * 4 + gc * 3
    fnsSkippedCryptosafe := 0 }



/-! ============================================================================
    Part 4: Machine State, Operational Semantics, Preservation & Progress
    ============================================================================ -/

/-- Register file mapping virtual SSA registers to 64-bit integer values. -/
abbrev RegEnv := Reg → Val

/-- Functional update of a single register in `RegEnv`. -/
def RegEnv.set (env : RegEnv) (r : Reg) (v : Val) : RegEnv :=
  fun x => if x == r then v else env x

theorem RegEnv.set_eq (env : RegEnv) (r : Reg) (v : Val) :
    (env.set r v) r = v := by
  simp [RegEnv.set]

theorem RegEnv.set_ne (env : RegEnv) (r x : Reg) (v : Val) (hne : x ≠ r) :
    (env.set r v) x = env x := by
  have hbf : (x == r) = false := by
    cases h : (x == r) with
    | false => rfl
    | true => exact False.elim (hne (beq_iff_eq.mp h))
  simp [RegEnv.set, hbf]

/-- Paired uniqueness-flag environment (`ubp` registers in `ir_opt_arr_uniq.zed`). -/
abbrev UniqEnv := Reg → Bool

def UniqEnv.set (uenv : UniqEnv) (r : Reg) (b : Bool) : UniqEnv :=
  fun x => if x == r then b else uenv x

theorem UniqEnv.set_eq (uenv : UniqEnv) (r : Reg) (b : Bool) :
    (uenv.set r b) r = b := by
  simp [UniqEnv.set]

theorem UniqEnv.set_ne (uenv : UniqEnv) (r x : Reg) (b : Bool) (hne : x ≠ r) :
    (uenv.set r b) x = uenv x := by
  have hbf : (x == r) = false := by
    cases h : (x == r) with
    | false => rfl
    | true => exact False.elim (hne (beq_iff_eq.mp h))
  simp [UniqEnv.set, hbf]

/-- Scalar/non-array heap memory store for `storeMem` instructions. -/
abbrev MemStore := Addr → Val

/-- Convert a 64-bit integer register value to a heap address (`< 0` maps to `NULL_PTR`). -/
def valToAddr (v : Val) : Addr :=
  if v < 0 then NULL_PTR else v.toNat

/-- Convert a heap address to a 64-bit integer register value. -/
def addrToVal (p : Addr) : Val :=
  Int.ofNat p

theorem valToAddr_addrToVal (p : Addr) : valToAddr (addrToVal p) = p := by
  unfold valToAddr addrToVal
  have hNotNeg : ¬ ((p : Int) < 0) := Int.not_lt.mpr (Int.natCast_nonneg p)
  simp only [Int.ofNat_eq_natCast, hNotNeg, ↓reduceIte, Int.toNat_natCast]

/-- Convert a 64-bit integer index register to an optional non-negative array index. -/
def valToIdx (v : Val) : Option Nat :=
  if v < 0 then none else some v.toNat

/-- Full machine execution state for acyclic array chains. -/
structure MachineState where
  heap    : Heap
  regs    : RegEnv
  mem     : MemStore
  uniq    : UniqEnv
  trapped : Bool

/-- Evaluate a pure scalar operation. -/
def evalPureOp (op : PureOpKind) (v0 v1 : Val) : Val :=
  match op with
  | .constVal c => c
  | .add => v0 + v1
  | .sub => v0 - v1
  | .mul => v0 * v1

/-- Sum of argument values for `pureScalar` external helper calls. -/
def sumArgVals (regs : RegEnv) : List Reg → Val
  | [] => 0
  | r :: rs => regs r + sumArgVals regs rs

/-- Evaluate an external call instruction (`ExtCallKind`). -/
def stepExtCall (st : MachineState) (dst : Reg) (kind : ExtCallKind) (args : List Reg) : MachineState :=
  match kind with
  | .arrGetChecked | .arrGetUnchecked =>
    match args with
    | a :: i :: _ =>
      let p := valToAddr (st.regs a)
      match valToIdx (st.regs i) with
      | none => { st with trapped := true }
      | some idx =>
        match evalArrGetChecked st.heap p idx with
        | .trap => { st with trapped := true }
        | .ok v _ => { st with regs := st.regs.set dst v }
    | _ => { st with trapped := true }
  | .arrLen =>
    match args with
    | a :: _ =>
      let p := valToAddr (st.regs a)
      match st.heap.lookup p with
      | none => { st with trapped := true }
      | some obj => { st with regs := st.regs.set dst (Int.ofNat obj.len) }
    | [] => { st with trapped := true }
  | .rcDup =>
    match args with
    | a :: _ =>
      let p := valToAddr (st.regs a)
      { st with heap := st.heap.incRc p, regs := st.regs.set dst 0 }
    | [] => { st with regs := st.regs.set dst 0 }
  | .rcDrop =>
    match args with
    | a :: _ =>
      let p := valToAddr (st.regs a)
      { st with heap := st.heap.decRc p, regs := st.regs.set dst 0 }
    | [] => { st with regs := st.regs.set dst 0 }
  | .unknownMut =>
    -- Adversarial/unknown mutating external call: may increment RC (aliasing) on arg 0.
    match args with
    | a :: _ =>
      let p := valToAddr (st.regs a)
      { st with heap := st.heap.incRc p, regs := st.regs.set dst 0 }
    | [] => { st with regs := st.regs.set dst 0 }
  | .pureScalar =>
    { st with regs := st.regs.set dst (sumArgVals st.regs args) }

/-- Small-step operational semantics for one `ChainInstr`. -/
def stepInstr (st : MachineState) (ins : ChainInstr) : MachineState :=
  if st.trapped then st
  else
    match ins with
    | .arrSetChecked dst arr idxReg valReg =>
      let p := valToAddr (st.regs arr)
      let v := st.regs valReg
      match valToIdx (st.regs idxReg) with
      | none => { st with trapped := true }
      | some idx =>
        match evalArrSetChecked st.heap p idx v with
        | .trap => { st with trapped := true }
        | .ok h' p' _ =>
          { st with heap := h', regs := st.regs.set dst (addrToVal p') }
    | .arrSetHoisted dst arr lenReg dpReg uniqReg idxReg valReg =>
      let p := valToAddr (st.regs arr)
      let l0 := valToAddr (st.regs lenReg)
      let d0 := valToAddr (st.regs dpReg)
      let u := st.uniq uniqReg
      let v := st.regs valReg
      match valToIdx (st.regs idxReg) with
      | none => { st with trapped := true }
      | some idx =>
        match evalArrSetHoisted st.heap p l0 d0 u idx v with
        | .trap => { st with trapped := true }
        | .ok h' p' tookSlow =>
          let u' := if tookSlow then false else u
          { st with
            heap := h'
            regs := st.regs.set dst (addrToVal p')
            uniq := st.uniq.set uniqReg u' }
    | .arrGetChecked dst arr idxReg =>
      let p := valToAddr (st.regs arr)
      match valToIdx (st.regs idxReg) with
      | none => { st with trapped := true }
      | some idx =>
        match evalArrGetChecked st.heap p idx with
        | .trap => { st with trapped := true }
        | .ok v _ => { st with regs := st.regs.set dst v }
    | .arrGetHoisted dst arr lenReg dpReg uniqReg idxReg =>
      let p := valToAddr (st.regs arr)
      let l0 := valToAddr (st.regs lenReg)
      let d0 := valToAddr (st.regs dpReg)
      let u := st.uniq uniqReg
      match valToIdx (st.regs idxReg) with
      | none => { st with trapped := true }
      | some idx =>
        match evalArrGetHoisted st.heap p l0 d0 u idx with
        | .trap => { st with trapped := true }
        | .ok v _ => { st with regs := st.regs.set dst v }
    | .rcDup arr =>
      let p := valToAddr (st.regs arr)
      { st with heap := st.heap.incRc p }
    | .storeMem base val =>
      let b := valToAddr (st.regs base)
      let v := st.regs val
      { st with mem := fun a => if a == b then v else st.mem a }
    | .extCall dst kind args =>
      stepExtCall st dst kind args
    | .pureOp dst op a0 a1 =>
      let v := evalPureOp op (st.regs a0) (st.regs a1)
      { st with regs := st.regs.set dst v }
    | .copyReg dst src =>
      { st with regs := st.regs.set dst (st.regs src) }

/-- Big-step execution of a list of instructions. -/
def execChain (st : MachineState) : List ChainInstr → MachineState
  | [] => st
  | ins :: rest => execChain (stepInstr st ins) rest

theorem execChain_nil (st : MachineState) : execChain st [] = st := rfl

theorem execChain_cons (st : MachineState) (ins : ChainInstr) (rest : List ChainInstr) :
    execChain st (ins :: rest) = execChain (stepInstr st ins) rest := rfl

theorem execChain_append (st : MachineState) (xs ys : List ChainInstr) :
    execChain st (xs ++ ys) = execChain (execChain st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => exact ih (stepInstr st x)

/-- Sticky trap preservation across any chain. -/
theorem execChain_trapped (st : MachineState) (body : List ChainInstr) (ht : st.trapped = true) :
    execChain st body = st := by
  induction body with
  | nil => rfl
  | cons ins rest ih =>
    simp only [execChain_cons, stepInstr, ht, ↓reduceIte]
    exact ih

/-- `stepExtCall` preserves `HeapWF`. -/
theorem stepExtCall_preserves_wf {st : MachineState} (hwf : HeapWF st.heap)
    (dst : Reg) (kind : ExtCallKind) (args : List Reg) :
    HeapWF (stepExtCall st dst kind args).heap := by
  cases kind with
  | arrGetChecked =>
    cases args with
    | nil => exact hwf
    | cons a tl =>
      cases tl with
      | nil => exact hwf
      | cons i _ =>
        simp only [stepExtCall]
        cases valToIdx (st.regs i) with
        | none => exact hwf
        | some idx =>
          dsimp only
          cases evalArrGetChecked st.heap (valToAddr (st.regs a)) idx <;> exact hwf
  | arrGetUnchecked =>
    cases args with
    | nil => exact hwf
    | cons a tl =>
      cases tl with
      | nil => exact hwf
      | cons i _ =>
        simp only [stepExtCall]
        cases valToIdx (st.regs i) with
        | none => exact hwf
        | some idx =>
          dsimp only
          cases evalArrGetChecked st.heap (valToAddr (st.regs a)) idx <;> exact hwf
  | arrLen =>
    cases args with
    | nil => exact hwf
    | cons a _ =>
      simp only [stepExtCall]
      cases st.heap.lookup (valToAddr (st.regs a)) <;> exact hwf
  | rcDup =>
    cases args with
    | nil => exact hwf
    | cons a _ => exact hwf.incRc_preserves (valToAddr (st.regs a))
  | rcDrop =>
    cases args with
    | nil => exact hwf
    | cons a _ => exact hwf.decRc_preserves (valToAddr (st.regs a))
  | unknownMut =>
    cases args with
    | nil => exact hwf
    | cons a _ => exact hwf.incRc_preserves (valToAddr (st.regs a))
  | pureScalar => exact hwf

/-- `evalArrSetHoisted` preserves `HeapWF`. -/
theorem evalArrSetHoisted_preserves_wf {h h' : Heap} {p p' : Addr} {l0 : Nat} {d0 : Addr}
    {u : Bool} {idx : Nat} {v : Val} {s : Bool}
    (hwf : HeapWF h) (hEval : evalArrSetHoisted h p l0 d0 u idx v = .ok h' p' s) :
    HeapWF h' := by
  unfold evalArrSetHoisted at hEval
  cases u with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hEval
    exact evalArrSetSlowPath_preserves_wf hwf hEval
  | true =>
    simp only [↓reduceIte] at hEval
    by_cases hIdx : idx < l0
    · simp only [hIdx, ↓reduceIte, SetOutcome.ok.injEq] at hEval
      rcases hEval with ⟨rfl, _, _⟩
      exact hwf.setElemInPlace_preserves p idx v
    · simp only [hIdx, ↓reduceIte] at hEval
      exact evalArrSetSlowPath_preserves_wf hwf hEval

/-- Every single-step instruction preserves `HeapWF`. -/
theorem stepInstr_preserves_heapWF {st : MachineState} (hwf : HeapWF st.heap) (ins : ChainInstr) :
    HeapWF (stepInstr st ins).heap := by
  cases ht : st.trapped with
  | true => simp only [stepInstr, ht, ↓reduceIte]; exact hwf
  | false =>
    cases ins with
    | arrSetChecked dst arr idxReg valReg =>
      simp only [stepInstr, ht, Bool.false_eq_true, ↓reduceIte]
      cases valToIdx (st.regs idxReg) with
      | none => exact hwf
      | some idx =>
        dsimp only
        cases hEv : evalArrSetChecked st.heap (valToAddr (st.regs arr)) idx (st.regs valReg) with
        | trap => exact hwf
        | ok h' p' s => exact evalArrSetChecked_preserves_wf hwf hEv
    | arrSetHoisted dst arr lenReg dpReg uniqReg idxReg valReg =>
      simp only [stepInstr, ht, Bool.false_eq_true, ↓reduceIte]
      cases valToIdx (st.regs idxReg) with
      | none => exact hwf
      | some idx =>
        dsimp only
        cases hEv : evalArrSetHoisted st.heap (valToAddr (st.regs arr))
            (valToAddr (st.regs lenReg)) (valToAddr (st.regs dpReg))
            (st.uniq uniqReg) idx (st.regs valReg) with
        | trap => exact hwf
        | ok h' p' s => exact evalArrSetHoisted_preserves_wf hwf hEv
    | arrGetChecked dst arr idxReg =>
      simp only [stepInstr, ht, Bool.false_eq_true, ↓reduceIte]
      cases valToIdx (st.regs idxReg) with
      | none => exact hwf
      | some idx =>
        dsimp only
        cases evalArrGetChecked st.heap (valToAddr (st.regs arr)) idx <;> exact hwf
    | arrGetHoisted dst arr lenReg dpReg uniqReg idxReg =>
      simp only [stepInstr, ht, Bool.false_eq_true, ↓reduceIte]
      cases valToIdx (st.regs idxReg) with
      | none => exact hwf
      | some idx =>
        dsimp only
        cases evalArrGetHoisted st.heap (valToAddr (st.regs arr))
            (valToAddr (st.regs lenReg)) (valToAddr (st.regs dpReg))
            (st.uniq uniqReg) idx <;> exact hwf
    | rcDup arr =>
      simp only [stepInstr, ht, Bool.false_eq_true, ↓reduceIte]
      exact hwf.incRc_preserves (valToAddr (st.regs arr))
    | storeMem _ _ =>
      simp only [stepInstr, ht, Bool.false_eq_true, ↓reduceIte]
      exact hwf
    | extCall dst kind args =>
      simp only [stepInstr, ht, Bool.false_eq_true, ↓reduceIte]
      exact stepExtCall_preserves_wf hwf dst kind args
    | pureOp _ _ _ _ =>
      simp only [stepInstr, ht, Bool.false_eq_true, ↓reduceIte]
      exact hwf
    | copyReg _ _ =>
      simp only [stepInstr, ht, Bool.false_eq_true, ↓reduceIte]
      exact hwf

/-- Big-step execution preserves `HeapWF`. -/
theorem execChain_preserves_heapWF {st : MachineState} (hwf : HeapWF st.heap)
    (body : List ChainInstr) :
    HeapWF (execChain st body).heap := by
  induction body generalizing st with
  | nil => exact hwf
  | cons ins rest ih =>
    exact ih (stepInstr_preserves_heapWF hwf ins)

/-- Non-aliasing precondition on a single instruction: any heap-mutating operand
    NOT in the tracked lineage `lin` does not point to `p0` (guaranteed by `rc(p0) = 1`
    in Perceus linear ownership). -/
def NonLinDisjoint (lin : List Reg) (p0 : Addr) (st : MachineState) : ChainInstr → Prop
  | .arrSetChecked _ a _ _ => memReg a lin = false → valToAddr (st.regs a) ≠ p0
  | .arrSetHoisted _ a _ _ _ _ _ => memReg a lin = false → valToAddr (st.regs a) ≠ p0
  | .rcDup a => memReg a lin = false → valToAddr (st.regs a) ≠ p0
  | .extCall _ .rcDup (a :: _) => memReg a lin = false → valToAddr (st.regs a) ≠ p0
  | .extCall _ .rcDrop (a :: _) => memReg a lin = false → valToAddr (st.regs a) ≠ p0
  | _ => True

/-- Non-aliasing precondition lifted across an entire acyclic chain execution:
    at every step along `body`, the current instruction satisfies `NonLinDisjoint`. -/
def ChainNonLinDisjoint (lin : List Reg) (p0 : Addr) : MachineState → List ChainInstr → Prop
  | _, [] => True
  | st, ins :: rest =>
    NonLinDisjoint lin p0 st ins ∧ ChainNonLinDisjoint lin p0 (stepInstr st ins) rest

/-- Lineage pointer agreement (when execution has not trapped):
    every defined register in `lin` currently holds `addrToVal p0`. -/
def LineageHoldsPtr (lin : List Reg) (defined : List Reg) (p0 : Addr) (st : MachineState) : Prop :=
  st.trapped = false → ∀ r, memReg r lin = true → memReg r defined = true → st.regs r = addrToVal p0

theorem LineageHoldsPtr.of_trapped {lin defined : List Reg} {p0 : Addr} {st : MachineState}
    (ht : st.trapped = true) : LineageHoldsPtr lin defined p0 st := by
  intro hf
  rw [ht] at hf
  cases hf

/-- Updating a non-lineage register `d ∉ lin` preserves `LineageHoldsPtr` when adding `d` to `defined`. -/
theorem LineageHoldsPtr.set_non_lin {lin defined : List Reg} {p0 : Addr} {st : MachineState}
    {d : Reg} {v : Val} {h' : Heap} {u' : UniqEnv} {t' : Bool}
    (hLin : LineageHoldsPtr lin defined p0 st)
    (ht : st.trapped = false)
    (hdNotLin : memReg d lin = false) :
    LineageHoldsPtr lin (d :: defined) p0 { st with heap := h', regs := st.regs.set d v, uniq := u', trapped := t' } := by
  intro _ r hr hMem
  have hne : r ≠ d := by
    intro hEq
    subst hEq
    rw [hdNotLin] at hr
    cases hr
  have hMemDef : memReg r defined = true := by
    simp only [memReg, List.any_cons, Bool.or_eq_true, beq_iff_eq] at hMem
    cases hMem with
    | inl hEq => exact False.elim (hne hEq.symm)
    | inr hTail => exact hTail
  dsimp only
  rw [RegEnv.set_ne st.regs d r v hne]
  exact hLin ht r hr hMemDef

/-- Updating a lineage register `d ∈ lin` with `addrToVal p0` preserves `LineageHoldsPtr`. -/
theorem LineageHoldsPtr.set_lin_ptr {lin defined : List Reg} {p0 : Addr} {st : MachineState}
    {d : Reg} {h' : Heap} {u' : UniqEnv} {t' : Bool}
    (hLin : LineageHoldsPtr lin defined p0 st)
    (ht : st.trapped = false) :
    LineageHoldsPtr lin (d :: defined) p0
      { st with heap := h', regs := st.regs.set d (addrToVal p0), uniq := u', trapped := t' } := by
  intro _ r hr hMem
  by_cases hrd : r = d
  · subst hrd
    exact RegEnv.set_eq st.regs r (addrToVal p0)
  · have hMemDef : memReg r defined = true := by
      simp only [memReg, List.any_cons, Bool.or_eq_true, beq_iff_eq] at hMem
      cases hMem with
      | inl hEq => exact False.elim (hrd hEq.symm)
      | inr hTail => exact hTail
    dsimp only
    rw [RegEnv.set_ne st.regs d r (addrToVal p0) hrd]
    exact hLin ht r hr hMemDef

/-- Helper: `evalArrSetSlowPath` on a disjoint address `q ≠ p0` preserves `UniqueFlatWitness` for `p0`. -/
theorem UniqueFlatWitness.preserves_evalArrSetSlowPath_ne {h h' : Heap} {p0 q p' : Addr}
    {l0 : Nat} {d0 : Addr} {idx : Nat} {v : Val} {s : Bool}
    (hwf : HeapWF h) (hw : UniqueFlatWitness h p0 l0 d0) (hne : q ≠ p0)
    (hEval : evalArrSetSlowPath h q idx v = .ok h' p' s) :
    UniqueFlatWitness h' p0 l0 d0 := by
  unfold evalArrSetSlowPath at hEval
  cases hq0 : (q == NULL_PTR) with
  | true =>
    rw [hq0] at hEval
    simp at hEval
  | false =>
    rw [hq0] at hEval
    simp only [Bool.false_eq_true, ↓reduceIte] at hEval
    cases hl : h.lookup q with
    | none =>
      rw [hl] at hEval
      cases hEval
    | some obj =>
      rw [hl] at hEval
      by_cases hIdx : idx < obj.len
      · simp only [hIdx, ↓reduceIte] at hEval
        cases hRc : (obj.rc == FLG_RC1) with
        | true =>
          rw [hRc] at hEval
          simp only [↓reduceIte, SetOutcome.ok.injEq] at hEval
          rcases hEval with ⟨rfl, _, _⟩
          rcases hw with ⟨hp0, obj0, hl0, hFl0, hRc0, hLen0, hDp0⟩
          refine ⟨hp0, obj0, ?_, hFl0, hRc0, hLen0, hDp0⟩
          rw [Heap.setElemInPlace_lookup_ne h q p0 idx v (Ne.symm hne)]
          exact hl0
        | false =>
          rw [hRc] at hEval
          simp only [Bool.false_eq_true, ↓reduceIte] at hEval
          cases hCow : h.cowCloneAndSet q idx v with
          | mk hc pc =>
            rw [hCow] at hEval
            simp only [SetOutcome.ok.injEq] at hEval
            rcases hEval with ⟨rfl, _, _⟩
            unfold Heap.cowCloneAndSet at hCow
            simp only [hl] at hCow
            have hwf1 : HeapWF (h.updateObj q { obj with rc := obj.rc - 1 }) := by
              apply hwf.updateObj_preserves
              · exact hwf.lookup_some_ne_null hl
              · exact hwf.lookup_some_lt_nextAddr hl
              · exact hwf.elems_len_eq q obj hl
              · exact hwf.dataPtr_nonzero q obj hl
            have hw1 : UniqueFlatWitness (h.updateObj q { obj with rc := obj.rc - 1 }) p0 l0 d0 :=
              hw.preserves_updateObj_ne _ (Ne.symm hne)
            have hw2 := hw1.preserves_allocObj hwf1 FLG_RC1 obj.hdrMeta obj.len (listSet obj.elems idx v)
            rw [hCow] at hw2
            exact hw2
      · simp only [hIdx, ↓reduceIte] at hEval
        cases hEval

/-- Helper: `evalArrSetChecked` on a disjoint address `q ≠ p0` preserves `UniqueFlatWitness` for `p0`. -/
theorem UniqueFlatWitness.preserves_evalArrSetChecked_ne {h h' : Heap} {p0 q p' : Addr}
    {l0 : Nat} {d0 : Addr} {idx : Nat} {v : Val} {s : Bool}
    (hwf : HeapWF h) (hw : UniqueFlatWitness h p0 l0 d0) (hne : q ≠ p0)
    (hEval : evalArrSetChecked h q idx v = .ok h' p' s) :
    UniqueFlatWitness h' p0 l0 d0 := by
  unfold evalArrSetChecked at hEval
  cases hq0 : (q != NULL_PTR) with
  | false =>
    rw [hq0] at hEval
    simp only [Bool.false_eq_true, ↓reduceIte] at hEval
    exact hw.preserves_evalArrSetSlowPath_ne hwf hne hEval
  | true =>
    rw [hq0] at hEval
    simp only [↓reduceIte] at hEval
    cases hl : h.lookup q with
    | none =>
      rw [hl] at hEval
      exact hw.preserves_evalArrSetSlowPath_ne hwf hne hEval
    | some obj =>
      simp only [hl] at hEval
      cases hCond : (isFlatNonRc obj.hdrMeta && obj.isUnique) with
      | false =>
        rw [hCond] at hEval
        simp only [Bool.false_eq_true, ↓reduceIte] at hEval
        exact hw.preserves_evalArrSetSlowPath_ne hwf hne hEval
      | true =>
        rw [hCond] at hEval
        simp only [↓reduceIte] at hEval
        by_cases hIdx : idx < obj.len
        · simp only [hIdx, ↓reduceIte, SetOutcome.ok.injEq] at hEval
          rcases hEval with ⟨rfl, _, _⟩
          rcases hw with ⟨hp0, obj0, hl0, hFl0, hRc0, hLen0, hDp0⟩
          refine ⟨hp0, obj0, ?_, hFl0, hRc0, hLen0, hDp0⟩
          rw [Heap.setElemInPlace_lookup_ne h q p0 idx v (Ne.symm hne)]
          exact hl0
        · simp only [hIdx, ↓reduceIte] at hEval
          exact hw.preserves_evalArrSetSlowPath_ne hwf hne hEval

/-- Helper: `evalArrSetChecked` on `p0` under `UniqueFlatWitness` either traps (OOB)
    or mutates in-place returning `p0` and preserving `UniqueFlatWitness`. -/
theorem evalArrSetChecked_of_uniqueWitness {h h' : Heap} {p0 p' : Addr}
    {l0 : Nat} {d0 : Addr} {idx : Nat} {v : Val} {s : Bool}
    (hw : UniqueFlatWitness h p0 l0 d0)
    (hEval : evalArrSetChecked h p0 idx v = .ok h' p' s) :
    h' = h.setElemInPlace p0 idx v ∧ p' = p0 ∧ s = false ∧ UniqueFlatWitness h' p0 l0 d0 := by
  rcases hw with ⟨hpNe, obj, hl, hFlat, hRc, hLen, hDp⟩
  have hp : (p0 != NULL_PTR) = true := bne_iff_ne.mpr hpNe
  have hUniq : obj.isUnique = true := beq_iff_eq.mpr hRc
  have hwFull : UniqueFlatWitness h p0 l0 d0 := ⟨hpNe, obj, hl, hFlat, hRc, hLen, hDp⟩
  unfold evalArrSetChecked at hEval
  rw [hp] at hEval
  simp only [↓reduceIte, hl, hFlat, hUniq, Bool.and_self] at hEval
  by_cases hIdx : idx < obj.len
  · simp only [hIdx, ↓reduceIte, SetOutcome.ok.injEq] at hEval
    rcases hEval with ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, hwFull.preserves_setElemInPlace idx v⟩
  · simp only [hIdx, ↓reduceIte] at hEval
    unfold evalArrSetSlowPath at hEval
    have hpEq : (p0 == NULL_PTR) = false := by
      cases h0 : (p0 == NULL_PTR) with
      | false => rfl
      | true => exact False.elim (hpNe (beq_iff_eq.mp h0))
    rw [hpEq] at hEval
    simp only [Bool.false_eq_true, ↓reduceIte, hl, hIdx] at hEval
    cases hEval

/-- Helper: `incRc` on a disjoint address `q ≠ p0` preserves `UniqueFlatWitness` for `p0`. -/
theorem UniqueFlatWitness.preserves_incRc_ne {h : Heap} {p0 q : Addr} {l0 : Nat} {d0 : Addr}
    (hw : UniqueFlatWitness h p0 l0 d0) (hne : q ≠ p0) :
    UniqueFlatWitness (h.incRc q) p0 l0 d0 := by
  unfold Heap.incRc
  cases h.lookup q with
  | none => exact hw
  | some obj => exact hw.preserves_updateObj_ne _ (Ne.symm hne)

/-- Helper: `decRc` on a disjoint address `q ≠ p0` preserves `UniqueFlatWitness` for `p0`. -/
theorem UniqueFlatWitness.preserves_decRc_ne {h : Heap} {p0 q : Addr} {l0 : Nat} {d0 : Addr}
    (hw : UniqueFlatWitness h p0 l0 d0) (hne : q ≠ p0) :
    UniqueFlatWitness (h.decRc q) p0 l0 d0 := by
  unfold Heap.decRc
  cases h.lookup q with
  | none => exact hw
  | some obj => exact hw.preserves_updateObj_ne _ (Ne.symm hne)

/-- Predicate asserting an instruction contains no already-hoisted sites (i.e., belongs to
    the source IR before `hoistAcyclicChain`). -/
def isSourceInstr : ChainInstr → Bool
  | .arrSetHoisted _ _ _ _ _ _ _ => false
  | .arrGetHoisted _ _ _ _ _ _ => false
  | _ => true

def isSourceChain (body : List ChainInstr) : Bool :=
  body.all isSourceInstr

/-- Single-step preservation theorem for source instructions:
    executing any safe source instruction preserves `UniqueFlatWitness st.heap p0 l0 d0`
    AND `LineageHoldsPtr`! This formally proves that after an initial uniqueness witness,
    NO aliasing `s1_rc_dup` or unknown mutating call can invalidate `rc == 1`, `meta`,
    `len`, or `dataPtr` along a safe acyclic chain. -/
theorem safeSourceInstr_preserves_uniqueWitness_and_lineage
    {lin defined : List Reg} {p0 : Addr} {l0 : Nat} {d0 : Addr}
    {st : MachineState} {ins : ChainInstr}
    (hwf : HeapWF st.heap)
    (hw : UniqueFlatWitness st.heap p0 l0 d0)
    (hLin : LineageHoldsPtr lin defined p0 st)
    (hSrc : isSourceInstr ins = true)
    (hSafe : safeInstr lin ins = true)
    (hUses : ins.useRegs.all (fun r => memReg r defined) = true)
    (hDisj : NonLinDisjoint lin p0 st ins) :
    let st' := stepInstr st ins
    let defined' := match ins.defReg? with | none => defined | some d => d :: defined
    UniqueFlatWitness st'.heap p0 l0 d0 ∧ LineageHoldsPtr lin defined' p0 st' := by
  cases ht : st.trapped with
  | true =>
    simp only [stepInstr, ht, ↓reduceIte]
    exact ⟨hw, LineageHoldsPtr.of_trapped ht⟩
  | false =>
    cases ins with
    | arrSetHoisted _ _ _ _ _ _ _ =>
      simp [isSourceInstr] at hSrc
    | arrGetHoisted _ _ _ _ _ _ =>
      simp [isSourceInstr] at hSrc
    | arrSetChecked dst arr idxReg valReg =>
      simp only [stepInstr, ht, Bool.false_eq_true, ↓reduceIte, ChainInstr.defReg?]
      simp only [safeInstr, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hSafe
      rcases hSafe with ⟨⟨_, _⟩, hLinEq⟩
      simp only [ChainInstr.useRegs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hUses
      rcases hUses with ⟨hArrDef, _, _⟩
      cases hIdx : valToIdx (st.regs idxReg) with
      | none =>
        exact ⟨hw, LineageHoldsPtr.of_trapped rfl⟩
      | some idx =>
        dsimp only
        cases hEv : evalArrSetChecked st.heap (valToAddr (st.regs arr)) idx (st.regs valReg) with
        | trap =>
          exact ⟨hw, LineageHoldsPtr.of_trapped rfl⟩
        | ok h' p' s =>
          cases hArrLin : memReg arr lin with
          | true =>
            have hArrVal : st.regs arr = addrToVal p0 := hLin ht arr hArrLin hArrDef
            have hAddr : valToAddr (st.regs arr) = p0 := by
              rw [hArrVal, valToAddr_addrToVal]
            rw [hAddr] at hEv
            rcases evalArrSetChecked_of_uniqueWitness hw hEv with ⟨_, rfl, _, hw'⟩
            exact ⟨hw', LineageHoldsPtr.set_lin_ptr hLin ht⟩
          | false =>
            have hDstNotLin : memReg dst lin = false := by
              rw [hArrLin] at hLinEq
              exact hLinEq.symm
            have hNe : valToAddr (st.regs arr) ≠ p0 := hDisj hArrLin
            have hw' := hw.preserves_evalArrSetChecked_ne hwf hNe hEv
            exact ⟨hw', LineageHoldsPtr.set_non_lin hLin ht hDstNotLin⟩
    | arrGetChecked dst arr idxReg =>
      simp only [stepInstr, ht, Bool.false_eq_true, ↓reduceIte, ChainInstr.defReg?]
      simp only [safeInstr, Bool.and_eq_true, Bool.not_eq_true'] at hSafe
      rcases hSafe with ⟨_, hDstNotLin⟩
      cases valToIdx (st.regs idxReg) with
      | none => exact ⟨hw, LineageHoldsPtr.of_trapped rfl⟩
      | some idx =>
        dsimp only
        cases evalArrGetChecked st.heap (valToAddr (st.regs arr)) idx with
        | trap => exact ⟨hw, LineageHoldsPtr.of_trapped rfl⟩
        | ok v _ => exact ⟨hw, LineageHoldsPtr.set_non_lin hLin ht hDstNotLin⟩
    | rcDup arr =>
      simp only [stepInstr, ht, Bool.false_eq_true, ↓reduceIte, ChainInstr.defReg?]
      simp only [safeInstr, Bool.not_eq_true'] at hSafe
      have hNe : valToAddr (st.regs arr) ≠ p0 := hDisj hSafe
      refine ⟨hw.preserves_incRc_ne hNe, ?_⟩
      intro _ r hr hMem
      exact hLin ht r hr hMem
    | storeMem base val =>
      simp only [stepInstr, ht, Bool.false_eq_true, ↓reduceIte, ChainInstr.defReg?]
      refine ⟨hw, ?_⟩
      intro _ r hr hMem
      exact hLin ht r hr hMem
    | extCall dst kind args =>
      simp only [stepInstr, ht, Bool.false_eq_true, ↓reduceIte, ChainInstr.defReg?]
      cases kind with
      | unknownMut =>
        simp [safeInstr] at hSafe
      | pureScalar =>
        simp only [safeInstr, Bool.and_eq_true, Bool.not_eq_true'] at hSafe
        simp only [stepExtCall]
        exact ⟨hw, LineageHoldsPtr.set_non_lin hLin ht hSafe.1⟩
      | arrGetChecked =>
        simp only [safeInstr, Bool.and_eq_true, Bool.not_eq_true'] at hSafe
        simp only [stepExtCall]
        cases args with
        | nil => exact ⟨hw, LineageHoldsPtr.of_trapped rfl⟩
        | cons a tl =>
          cases tl with
          | nil => exact ⟨hw, LineageHoldsPtr.of_trapped rfl⟩
          | cons i _ =>
            dsimp only
            cases valToIdx (st.regs i) with
            | none => exact ⟨hw, LineageHoldsPtr.of_trapped rfl⟩
            | some idx =>
              dsimp only
              cases evalArrGetChecked st.heap (valToAddr (st.regs a)) idx with
              | trap => exact ⟨hw, LineageHoldsPtr.of_trapped rfl⟩
              | ok v _ => exact ⟨hw, LineageHoldsPtr.set_non_lin hLin ht hSafe.1⟩
      | arrGetUnchecked =>
        simp only [safeInstr, Bool.and_eq_true, Bool.not_eq_true'] at hSafe
        simp only [stepExtCall]
        cases args with
        | nil => exact ⟨hw, LineageHoldsPtr.of_trapped rfl⟩
        | cons a tl =>
          cases tl with
          | nil => exact ⟨hw, LineageHoldsPtr.of_trapped rfl⟩
          | cons i _ =>
            dsimp only
            cases valToIdx (st.regs i) with
            | none => exact ⟨hw, LineageHoldsPtr.of_trapped rfl⟩
            | some idx =>
              dsimp only
              cases evalArrGetChecked st.heap (valToAddr (st.regs a)) idx with
              | trap => exact ⟨hw, LineageHoldsPtr.of_trapped rfl⟩
              | ok v _ => exact ⟨hw, LineageHoldsPtr.set_non_lin hLin ht hSafe.1⟩
      | arrLen =>
        simp only [safeInstr, Bool.and_eq_true, Bool.not_eq_true'] at hSafe
        simp only [stepExtCall]
        cases args with
        | nil => exact ⟨hw, LineageHoldsPtr.of_trapped rfl⟩
        | cons a _ =>
          dsimp only
          cases st.heap.lookup (valToAddr (st.regs a)) with
          | none => exact ⟨hw, LineageHoldsPtr.of_trapped rfl⟩
          | some obj => exact ⟨hw, LineageHoldsPtr.set_non_lin hLin ht hSafe.1⟩
      | rcDup =>
        simp only [safeInstr, Bool.and_eq_true, Bool.not_eq_true'] at hSafe
        simp only [stepExtCall]
        cases args with
        | nil => exact ⟨hw, LineageHoldsPtr.set_non_lin hLin ht hSafe.1⟩
        | cons a rest =>
          simp only [callArgsSafe, Bool.false_and, Bool.or_false, Bool.and_eq_true, Bool.not_eq_true'] at hSafe
          have hNe : valToAddr (st.regs a) ≠ p0 := hDisj hSafe.2.1
          exact ⟨hw.preserves_incRc_ne hNe, LineageHoldsPtr.set_non_lin hLin ht hSafe.1⟩
      | rcDrop =>
        simp only [safeInstr, Bool.and_eq_true, Bool.not_eq_true'] at hSafe
        simp only [stepExtCall]
        cases args with
        | nil => exact ⟨hw, LineageHoldsPtr.set_non_lin hLin ht hSafe.1⟩
        | cons a rest =>
          simp only [callArgsSafe, Bool.false_and, Bool.or_false, Bool.and_eq_true, Bool.not_eq_true'] at hSafe
          have hNe : valToAddr (st.regs a) ≠ p0 := hDisj hSafe.2.1
          exact ⟨hw.preserves_decRc_ne hNe, LineageHoldsPtr.set_non_lin hLin ht hSafe.1⟩
    | pureOp dst op a0 a1 =>
      simp only [stepInstr, ht, Bool.false_eq_true, ↓reduceIte, ChainInstr.defReg?]
      cases op with
      | constVal c =>
        simp only [safeInstr, Bool.not_eq_true'] at hSafe
        exact ⟨hw, LineageHoldsPtr.set_non_lin hLin ht hSafe⟩
      | add =>
        simp only [safeInstr, Bool.and_eq_true, Bool.not_eq_true'] at hSafe
        exact ⟨hw, LineageHoldsPtr.set_non_lin hLin ht hSafe.1.1⟩
      | sub =>
        simp only [safeInstr, Bool.and_eq_true, Bool.not_eq_true'] at hSafe
        exact ⟨hw, LineageHoldsPtr.set_non_lin hLin ht hSafe.1.1⟩
      | mul =>
        simp only [safeInstr, Bool.and_eq_true, Bool.not_eq_true'] at hSafe
        exact ⟨hw, LineageHoldsPtr.set_non_lin hLin ht hSafe.1.1⟩
    | copyReg dst src =>
      simp only [stepInstr, ht, Bool.false_eq_true, ↓reduceIte, ChainInstr.defReg?]
      simp only [safeInstr, beq_iff_eq] at hSafe
      simp only [ChainInstr.useRegs, List.all_cons, List.all_nil, Bool.and_true] at hUses
      cases hSrcLin : memReg src lin with
      | true =>
        have hSrcVal : st.regs src = addrToVal p0 := hLin ht src hSrcLin hUses
        rw [hSrcVal]
        exact ⟨hw, LineageHoldsPtr.set_lin_ptr hLin ht⟩
      | false =>
        have hDstNotLin : memReg dst lin = false := by
          rw [hSrcLin] at hSafe
          exact hSafe.symm
        exact ⟨hw, LineageHoldsPtr.set_non_lin hLin ht hDstNotLin⟩

/-- Multi-step chain invariant preservation theorem (`safeChain_no_aliasing_rc_dup`):
    Across an entire safe acyclic source chain starting from an initial `UniqueFlatWitness`,
    `rc(p0)` remains `1`, `meta(p0)` remains flat non-RC, `len(p0) = l0`, `dataPtr(p0) = d0`,
    and every defined lineage register continues to point to `p0`. -/
theorem safeChain_preserves_uniqueWitness
    {lin defined : List Reg} {p0 : Addr} {l0 : Nat} {d0 : Addr}
    {st : MachineState} {body : List ChainInstr}
    (hwf : HeapWF st.heap)
    (hw : UniqueFlatWitness st.heap p0 l0 d0)
    (hLin : LineageHoldsPtr lin defined p0 st)
    (hSrc : isSourceChain body = true)
    (hSafe : safeChain lin body = true)
    (hWfBody : acyclicInstrsWF defined body = true)
    (hDisj : ChainNonLinDisjoint lin p0 st body) :
    UniqueFlatWitness (execChain st body).heap p0 l0 d0 ∧
    LineageHoldsPtr lin (definedAfterBody defined body) p0 (execChain st body) := by
  induction body generalizing defined st with
  | nil =>
    exact ⟨hw, hLin⟩
  | cons ins rest ih =>
    simp only [isSourceChain, List.all_cons, Bool.and_eq_true] at hSrc
    simp only [safeChain, List.all_cons, Bool.and_eq_true] at hSafe
    simp only [ChainNonLinDisjoint] at hDisj
    simp only [acyclicInstrsWF] at hWfBody
    cases hdef : ins.defReg? with
    | none =>
      rw [hdef] at hWfBody
      simp only [Bool.and_eq_true] at hWfBody
      have hStep := safeSourceInstr_preserves_uniqueWitness_and_lineage
        hwf hw hLin hSrc.1 hSafe.1 hWfBody.1 hDisj.1
      rw [hdef] at hStep
      simp only [execChain_cons, definedAfterBody, hdef]
      exact ih (stepInstr_preserves_heapWF hwf ins) hStep.1 hStep.2 hSrc.2 hSafe.2 hWfBody.2 hDisj.2
    | some d =>
      rw [hdef] at hWfBody
      simp only [Bool.and_eq_true] at hWfBody
      have hStep := safeSourceInstr_preserves_uniqueWitness_and_lineage
        hwf hw hLin hSrc.1 hSafe.1 hWfBody.1.1 hDisj.1
      rw [hdef] at hStep
      simp only [execChain_cons, definedAfterBody, hdef]
      exact ih (stepInstr_preserves_heapWF hwf ins) hStep.1 hStep.2 hSrc.2 hSafe.2 hWfBody.2 hDisj.2

/-- Progress lemma for in-bounds hoisted `s1_arr_set` under `UniqueFlatWitness`:
    never traps, always takes the fast path (`tookSlow = false`), mutates in-place
    at `p0`, and preserves `UniqueFlatWitness`. -/
theorem arrSetHoisted_progress_in_bounds {h : Heap} {p0 : Addr} {l0 : Nat} {d0 : Addr}
    {idx : Nat} {v : Val}
    (hw : UniqueFlatWitness h p0 l0 d0) (hIdx : idx < l0) :
    evalArrSetHoisted h p0 l0 d0 true idx v = .ok (h.setElemInPlace p0 idx v) p0 false ∧
    UniqueFlatWitness (h.setElemInPlace p0 idx v) p0 l0 d0 := by
  refine ⟨?_, hw.preserves_setElemInPlace idx v⟩
  unfold evalArrSetHoisted
  simp [hIdx]

/-- Progress lemma for in-bounds hoisted `s1_arr_get_checked` under `UniqueFlatWitness`:
    never traps, always takes the fast path (`tookSlow = false`), and returns the exact
    stored element `obj.elems[idx]`. -/
theorem arrGetHoisted_progress_in_bounds {h : Heap} {p0 : Addr} {l0 : Nat} {d0 : Addr}
    {idx : Nat}
    (hwf : HeapWF h) (hw : UniqueFlatWitness h p0 l0 d0) (hIdx : idx < l0) :
    ∃ v, evalArrGetHoisted h p0 l0 d0 true idx = .ok v false := by
  rcases hw with ⟨_, obj, hl, _, _, hLen, _⟩
  have hElemLen : obj.elems.length = l0 := by
    rw [hwf.elems_len_eq p0 obj hl, hLen]
  have hLt : idx < obj.elems.length := by rw [hElemLen]; exact hIdx
  rcases listGet?_eq_some_of_lt obj.elems idx hLt with ⟨v, hv⟩
  refine ⟨v, ?_⟩
  unfold evalArrGetHoisted
  simp [hIdx, hl, hv]


/-! ============================================================================
    Part 5: Hoisting Transformation (`hoistAcyclicChain`), Bisimulation &
            Master Soundness Theorems
    ============================================================================ -/

/-- Maximum register ID appearing in a list of registers. -/
def maxRegList : List Reg → Reg
  | [] => 0
  | r :: rs => Nat.max r (maxRegList rs)

theorem le_maxRegList_of_mem {r : Reg} {rs : List Reg} (h : r ∈ rs) :
    r ≤ maxRegList rs := by
  induction rs with
  | nil => cases h
  | cons x xs ih =>
    simp only [maxRegList]
    cases List.mem_cons.mp h with
    | inl hEq =>
      subst hEq
      exact Nat.le_max_left r (maxRegList xs)
    | inr hTl =>
      exact Nat.le_trans (ih hTl) (Nat.le_max_right x (maxRegList xs))

/-- Maximum register ID appearing anywhere in an instruction (defs and uses). -/
def maxRegInstr (ins : ChainInstr) : Reg :=
  let u := maxRegList ins.useRegs
  match ins.defReg? with
  | none => u
  | some d => Nat.max d u

/-- Maximum register ID appearing anywhere in a body. -/
def maxRegBody : List ChainInstr → Reg
  | [] => 0
  | ins :: rest => Nat.max (maxRegInstr ins) (maxRegBody rest)

/-- Maximum register ID appearing anywhere in a `ChainProg`. -/
def maxRegProg (prog : ChainProg) : Reg :=
  Nat.max prog.initArr (Nat.max prog.outReg (Nat.max (maxRegList prog.paramRegs) (maxRegBody prog.body)))

/-- Rewrite one source instruction using hoisted `(lenReg, dpReg, uniqReg)` registers
    whenever the array operand belongs to tracked lineage `lin`. -/
def hoistInstr (lin : List Reg) (lenReg dpReg uniqReg : Reg) : ChainInstr → ChainInstr
  | .arrSetChecked d a i v =>
    if memReg a lin then .arrSetHoisted d a lenReg dpReg uniqReg i v
    else .arrSetChecked d a i v
  | .arrGetChecked d a i =>
    if memReg a lin then .arrGetHoisted d a lenReg dpReg uniqReg i
    else .arrGetChecked d a i
  | ins => ins

/-- Rewrite an entire acyclic chain body. -/
def hoistBody (lin : List Reg) (lenReg dpReg uniqReg : Reg) (body : List ChainInstr) : List ChainInstr :=
  body.map (hoistInstr lin lenReg dpReg uniqReg)

/-- Output of the `hoistAcyclicChain` optimization pass (mirroring `optimize_arr_uniq_fn`). -/
structure HoistedProg where
  orig    : ChainProg
  hoisted : Bool
  lin     : List Reg
  lenReg  : Reg
  dpReg   : Reg
  uniqReg : Reg
  body    : List ChainInstr
  stats   : HoistStats
  deriving DecidableEq, Repr

/-- Top-level acyclic array uniqueness-check & header-load hoisting pass:
    - Skips `@cryptosafe` functions verbatim (`fnsSkippedCryptosafe = 1`),
    - Fails closed (identity) if the chain is not well-formed acyclic source SSA,
    - Fails closed (identity) if `safeChain lin prog.body` rejects any instruction
      (e.g., intervening `s1_rc_dup`, `storeMem` on lineage, or `unknownMut`),
    - Otherwise allocates fresh `(lenReg, dpReg, uniqReg)` above `maxRegProg prog`,
      rewrites all in-lineage `arrSetChecked` and `arrGetChecked` sites, and records
      exact `HoistStats`. -/
def hoistAcyclicChain (prog : ChainProg) : HoistedProg :=
  if prog.cryptosafe then
    { orig := prog, hoisted := false, lin := [], lenReg := 0, dpReg := 0, uniqReg := 0
      body := prog.body
      stats := { chainsHoisted := 0, uniqChecksHoisted := 0, hdrLoadsHoisted := 0, fnsSkippedCryptosafe := 1 } }
  else
    let lin := computeLineage [prog.initArr] prog.body
    let stats := computeHoistStats lin prog.body
    if prog.wf && isSourceChain prog.body && safeChain lin prog.body && (stats.chainsHoisted > 0) then
      let m := maxRegProg prog
      let lReg := m + 1
      let dReg := m + 2
      let uReg := m + 3
      { orig := prog, hoisted := true, lin := lin, lenReg := lReg, dpReg := dReg, uniqReg := uReg
        body := hoistBody lin lReg dReg uReg prog.body
        stats := stats }
    else
      { orig := prog, hoisted := false, lin := lin, lenReg := 0, dpReg := 0, uniqReg := 0
        body := prog.body
        stats := { chainsHoisted := 0, uniqChecksHoisted := 0, hdrLoadsHoisted := 0, fnsSkippedCryptosafe := 0 } }

/-- Execute a `HoistedProg` starting from machine state `st`:
    if `hp.hoisted = true`, runs `preheaderCheck` (`emit_pre`) once before the body;
    otherwise runs the original body directly. -/
def execHoistedProg (st : MachineState) (hp : HoistedProg) : MachineState :=
  if hp.hoisted then
    let pw := preheaderCheck st.heap (valToAddr (st.regs hp.orig.initArr))
    let st0 : MachineState := {
      st with
      regs := (st.regs.set hp.lenReg (addrToVal pw.len)).set hp.dpReg (addrToVal pw.dataPtr)
      uniq := st.uniq.set hp.uniqReg pw.uniqFlag
    }
    execChain st0 hp.body
  else
    execChain st hp.orig.body

/-- `@cryptosafe` functions are skipped verbatim with `fnsSkippedCryptosafe = 1`. -/
theorem hoistAcyclicChain_cryptosafe_skip (prog : ChainProg) (hc : prog.cryptosafe = true) :
    (hoistAcyclicChain prog).hoisted = false ∧
    (hoistAcyclicChain prog).body = prog.body ∧
    (hoistAcyclicChain prog).stats.fnsSkippedCryptosafe = 1 := by
  unfold hoistAcyclicChain
  simp [hc]

/-- Bisimulation relation between original execution state `st1` and hoisted execution state `st2`
    parametrized by register bound `maxR`, fresh hoisted registers `(lenReg, dpReg, uniqReg)`,
    lineage `lin`, currently defined registers `defined`, and initial pointer `(p0, l0, d0)`. -/
structure BisimRel (maxR lenReg dpReg uniqReg : Reg) (lin defined : List Reg)
    (p0 : Addr) (l0 : Nat) (d0 : Addr) (st1 st2 : MachineState) : Prop where
  heap_eq    : st1.heap = st2.heap
  mem_eq     : st1.mem = st2.mem
  trapped_eq : st1.trapped = st2.trapped
  regs_agree : ∀ r, r ≤ maxR → st1.regs r = st2.regs r
  lenReg_eq  : st2.regs lenReg = addrToVal l0
  dpReg_eq   : st2.regs dpReg = addrToVal d0
  uniq_sound : st2.uniq uniqReg = true →
    UniqueFlatWitness st1.heap p0 l0 d0 ∧ LineageHoldsPtr lin defined p0 st1

/-- Helper: `sumArgVals` agrees when all registers in `args` are `≤ maxR`. -/
theorem sumArgVals_congr {r1 r2 : RegEnv} {maxR : Reg} {args : List Reg}
    (hAgree : ∀ r, r ≤ maxR → r1 r = r2 r)
    (hBound : maxRegList args ≤ maxR) :
    sumArgVals r1 args = sumArgVals r2 args := by
  induction args with
  | nil => rfl
  | cons a tl ih =>
    simp only [maxRegList] at hBound
    have ha : a ≤ maxR := Nat.le_trans (Nat.le_max_left a (maxRegList tl)) hBound
    have htl : maxRegList tl ≤ maxR := Nat.le_trans (Nat.le_max_right a (maxRegList tl)) hBound
    simp only [sumArgVals, hAgree a ha, ih htl]

/-- Helper: `stepExtCall` preserves `BisimRel` on safe source calls. -/
theorem stepExtCall_bisim
    {maxR lenReg dpReg uniqReg : Reg} {lin defined : List Reg}
    {p0 : Addr} {l0 : Nat} {d0 : Addr}
    {st1 st2 : MachineState} {dst : Reg} {kind : ExtCallKind} {args : List Reg}
    (hLenGt : maxR < lenReg) (hDpGt : maxR < dpReg)
    (hBound : maxRegInstr (.extCall dst kind args) ≤ maxR)
    (hwf : HeapWF st1.heap)
    (hBisim : BisimRel maxR lenReg dpReg uniqReg lin defined p0 l0 d0 st1 st2)
    (ht1 : st1.trapped = false)
    (hSafe : safeInstr lin (.extCall dst kind args) = true)
    (hDisj : NonLinDisjoint lin p0 st1 (.extCall dst kind args)) :
    BisimRel maxR lenReg dpReg uniqReg lin (dst :: defined) p0 l0 d0
      (stepExtCall st1 dst kind args) (stepExtCall st2 dst kind args) := by
  have hDstLe : dst ≤ maxR := by
    simp only [maxRegInstr, ChainInstr.defReg?] at hBound
    exact Nat.le_trans (Nat.le_max_left dst _) hBound
  have hArgsLe : maxRegList args ≤ maxR := by
    simp only [maxRegInstr, ChainInstr.defReg?, ChainInstr.useRegs] at hBound
    exact Nat.le_trans (Nat.le_max_right dst _) hBound
  have hDstNeLen : lenReg ≠ dst := Nat.ne_of_gt (Nat.le_trans hDstLe (Nat.le_of_lt hLenGt) |> fun _ => Nat.lt_of_le_of_lt hDstLe hLenGt)
  have hDstNeDp : dpReg ≠ dst := Nat.ne_of_gt (Nat.lt_of_le_of_lt hDstLe hDpGt)
  have hRegSet : ∀ (v : Val) (r : Reg), r ≤ maxR → (st1.regs.set dst v) r = (st2.regs.set dst v) r := by
    intro v r hr
    by_cases hrd : r = dst
    · subst hrd; simp [RegEnv.set_eq]
    · rw [RegEnv.set_ne st1.regs dst r v hrd, RegEnv.set_ne st2.regs dst r v hrd]
      exact hBisim.regs_agree r hr
  cases kind with
  | unknownMut =>
    simp [safeInstr] at hSafe
  | pureScalar =>
    simp only [safeInstr, Bool.and_eq_true, Bool.not_eq_true'] at hSafe
    simp only [stepExtCall]
    have hSum := sumArgVals_congr hBisim.regs_agree hArgsLe
    refine {
      heap_eq := hBisim.heap_eq
      mem_eq := hBisim.mem_eq
      trapped_eq := hBisim.trapped_eq
      regs_agree := by rw [hSum]; exact hRegSet _
      lenReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst lenReg _ hDstNeLen]; exact hBisim.lenReg_eq
      dpReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst dpReg _ hDstNeDp]; exact hBisim.dpReg_eq
      uniq_sound := fun hu =>
        let ⟨hw, hLin⟩ := hBisim.uniq_sound hu
        ⟨hw, LineageHoldsPtr.set_non_lin hLin ht1 hSafe.1⟩
    }
  | arrLen =>
    simp only [safeInstr, Bool.and_eq_true, Bool.not_eq_true'] at hSafe
    simp only [stepExtCall]
    cases args with
    | nil =>
      refine {
        heap_eq := hBisim.heap_eq, mem_eq := hBisim.mem_eq, trapped_eq := rfl
        regs_agree := hBisim.regs_agree, lenReg_eq := hBisim.lenReg_eq, dpReg_eq := hBisim.dpReg_eq
        uniq_sound := fun hu => ⟨(hBisim.uniq_sound hu).1, LineageHoldsPtr.of_trapped rfl⟩
      }
    | cons a tl =>
      dsimp only
      have haLe : a ≤ maxR := Nat.le_trans (le_maxRegList_of_mem (List.mem_cons_self ..)) hArgsLe
      rw [← hBisim.heap_eq, ← hBisim.regs_agree a haLe]
      cases st1.heap.lookup (valToAddr (st1.regs a)) with
      | none =>
        dsimp only
        refine {
          heap_eq := rfl, mem_eq := hBisim.mem_eq, trapped_eq := rfl
          regs_agree := hBisim.regs_agree, lenReg_eq := hBisim.lenReg_eq, dpReg_eq := hBisim.dpReg_eq
          uniq_sound := fun hu => ⟨(hBisim.uniq_sound hu).1, LineageHoldsPtr.of_trapped rfl⟩
        }
      | some obj =>
        dsimp only
        refine {
          heap_eq := rfl, mem_eq := hBisim.mem_eq, trapped_eq := hBisim.trapped_eq
          regs_agree := hRegSet _
          lenReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst lenReg _ hDstNeLen]; exact hBisim.lenReg_eq
          dpReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst dpReg _ hDstNeDp]; exact hBisim.dpReg_eq
          uniq_sound := fun hu =>
            let ⟨hw, hLin⟩ := hBisim.uniq_sound hu
            ⟨hw, LineageHoldsPtr.set_non_lin hLin ht1 hSafe.1⟩
        }
  | arrGetChecked =>
    simp only [safeInstr, Bool.and_eq_true, Bool.not_eq_true'] at hSafe
    simp only [stepExtCall]
    cases args with
    | nil =>
      refine {
        heap_eq := hBisim.heap_eq, mem_eq := hBisim.mem_eq, trapped_eq := rfl
        regs_agree := hBisim.regs_agree, lenReg_eq := hBisim.lenReg_eq, dpReg_eq := hBisim.dpReg_eq
        uniq_sound := fun hu => ⟨(hBisim.uniq_sound hu).1, LineageHoldsPtr.of_trapped rfl⟩
      }
    | cons a tl =>
      cases tl with
      | nil =>
        refine {
          heap_eq := hBisim.heap_eq, mem_eq := hBisim.mem_eq, trapped_eq := rfl
          regs_agree := hBisim.regs_agree, lenReg_eq := hBisim.lenReg_eq, dpReg_eq := hBisim.dpReg_eq
          uniq_sound := fun hu => ⟨(hBisim.uniq_sound hu).1, LineageHoldsPtr.of_trapped rfl⟩
        }
      | cons i tl2 =>
        dsimp only
        have haLe : a ≤ maxR := Nat.le_trans (le_maxRegList_of_mem (List.mem_cons_self ..)) hArgsLe
        have hiLe : i ≤ maxR := Nat.le_trans (le_maxRegList_of_mem (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hArgsLe
        rw [← hBisim.heap_eq, ← hBisim.regs_agree a haLe, ← hBisim.regs_agree i hiLe]
        cases valToIdx (st1.regs i) with
        | none =>
          dsimp only
          refine {
            heap_eq := rfl, mem_eq := hBisim.mem_eq, trapped_eq := rfl
            regs_agree := hBisim.regs_agree, lenReg_eq := hBisim.lenReg_eq, dpReg_eq := hBisim.dpReg_eq
            uniq_sound := fun hu => ⟨(hBisim.uniq_sound hu).1, LineageHoldsPtr.of_trapped rfl⟩
          }
        | some idx =>
          dsimp only
          cases evalArrGetChecked st1.heap (valToAddr (st1.regs a)) idx with
          | trap =>
            refine {
              heap_eq := rfl, mem_eq := hBisim.mem_eq, trapped_eq := rfl
              regs_agree := hBisim.regs_agree, lenReg_eq := hBisim.lenReg_eq, dpReg_eq := hBisim.dpReg_eq
              uniq_sound := fun hu => ⟨(hBisim.uniq_sound hu).1, LineageHoldsPtr.of_trapped rfl⟩
            }
          | ok v _ =>
            dsimp only
            refine {
              heap_eq := rfl, mem_eq := hBisim.mem_eq, trapped_eq := hBisim.trapped_eq
              regs_agree := hRegSet _
              lenReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst lenReg _ hDstNeLen]; exact hBisim.lenReg_eq
              dpReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst dpReg _ hDstNeDp]; exact hBisim.dpReg_eq
              uniq_sound := fun hu =>
                let ⟨hw, hLin⟩ := hBisim.uniq_sound hu
                ⟨hw, LineageHoldsPtr.set_non_lin hLin ht1 hSafe.1⟩
            }
  | arrGetUnchecked =>
    simp only [safeInstr, Bool.and_eq_true, Bool.not_eq_true'] at hSafe
    simp only [stepExtCall]
    cases args with
    | nil =>
      refine {
        heap_eq := hBisim.heap_eq, mem_eq := hBisim.mem_eq, trapped_eq := rfl
        regs_agree := hBisim.regs_agree, lenReg_eq := hBisim.lenReg_eq, dpReg_eq := hBisim.dpReg_eq
        uniq_sound := fun hu => ⟨(hBisim.uniq_sound hu).1, LineageHoldsPtr.of_trapped rfl⟩
      }
    | cons a tl =>
      cases tl with
      | nil =>
        refine {
          heap_eq := hBisim.heap_eq, mem_eq := hBisim.mem_eq, trapped_eq := rfl
          regs_agree := hBisim.regs_agree, lenReg_eq := hBisim.lenReg_eq, dpReg_eq := hBisim.dpReg_eq
          uniq_sound := fun hu => ⟨(hBisim.uniq_sound hu).1, LineageHoldsPtr.of_trapped rfl⟩
        }
      | cons i tl2 =>
        dsimp only
        have haLe : a ≤ maxR := Nat.le_trans (le_maxRegList_of_mem (List.mem_cons_self ..)) hArgsLe
        have hiLe : i ≤ maxR := Nat.le_trans (le_maxRegList_of_mem (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hArgsLe
        rw [← hBisim.heap_eq, ← hBisim.regs_agree a haLe, ← hBisim.regs_agree i hiLe]
        cases valToIdx (st1.regs i) with
        | none =>
          dsimp only
          refine {
            heap_eq := rfl, mem_eq := hBisim.mem_eq, trapped_eq := rfl
            regs_agree := hBisim.regs_agree, lenReg_eq := hBisim.lenReg_eq, dpReg_eq := hBisim.dpReg_eq
            uniq_sound := fun hu => ⟨(hBisim.uniq_sound hu).1, LineageHoldsPtr.of_trapped rfl⟩
          }
        | some idx =>
          dsimp only
          cases evalArrGetChecked st1.heap (valToAddr (st1.regs a)) idx with
          | trap =>
            refine {
              heap_eq := rfl, mem_eq := hBisim.mem_eq, trapped_eq := rfl
              regs_agree := hBisim.regs_agree, lenReg_eq := hBisim.lenReg_eq, dpReg_eq := hBisim.dpReg_eq
              uniq_sound := fun hu => ⟨(hBisim.uniq_sound hu).1, LineageHoldsPtr.of_trapped rfl⟩
            }
          | ok v _ =>
            dsimp only
            refine {
              heap_eq := rfl, mem_eq := hBisim.mem_eq, trapped_eq := hBisim.trapped_eq
              regs_agree := hRegSet _
              lenReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst lenReg _ hDstNeLen]; exact hBisim.lenReg_eq
              dpReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst dpReg _ hDstNeDp]; exact hBisim.dpReg_eq
              uniq_sound := fun hu =>
                let ⟨hw, hLin⟩ := hBisim.uniq_sound hu
                ⟨hw, LineageHoldsPtr.set_non_lin hLin ht1 hSafe.1⟩
            }
  | rcDup =>
    simp only [safeInstr, Bool.and_eq_true, Bool.not_eq_true'] at hSafe
    simp only [stepExtCall]
    cases args with
    | nil =>
      dsimp only
      refine {
        heap_eq := hBisim.heap_eq, mem_eq := hBisim.mem_eq, trapped_eq := hBisim.trapped_eq
        regs_agree := hRegSet _
        lenReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst lenReg _ hDstNeLen]; exact hBisim.lenReg_eq
        dpReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst dpReg _ hDstNeDp]; exact hBisim.dpReg_eq
        uniq_sound := fun hu =>
          let ⟨hw, hLin⟩ := hBisim.uniq_sound hu
          ⟨hw, LineageHoldsPtr.set_non_lin hLin ht1 hSafe.1⟩
      }
    | cons a tl =>
      dsimp only
      simp only [callArgsSafe, Bool.false_and, Bool.or_false, Bool.and_eq_true, Bool.not_eq_true'] at hSafe
      have haLe : a ≤ maxR := Nat.le_trans (le_maxRegList_of_mem (List.mem_cons_self ..)) hArgsLe
      have hNe : valToAddr (st1.regs a) ≠ p0 := hDisj hSafe.2.1
      have _ := hwf
      refine {
        heap_eq := by rw [hBisim.heap_eq, hBisim.regs_agree a haLe]
        mem_eq := hBisim.mem_eq, trapped_eq := hBisim.trapped_eq
        regs_agree := hRegSet _
        lenReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst lenReg _ hDstNeLen]; exact hBisim.lenReg_eq
        dpReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst dpReg _ hDstNeDp]; exact hBisim.dpReg_eq
        uniq_sound := fun hu =>
          let ⟨hw, hLin⟩ := hBisim.uniq_sound hu
          ⟨hw.preserves_incRc_ne hNe, LineageHoldsPtr.set_non_lin hLin ht1 hSafe.1⟩
      }
  | rcDrop =>
    simp only [safeInstr, Bool.and_eq_true, Bool.not_eq_true'] at hSafe
    simp only [stepExtCall]
    cases args with
    | nil =>
      dsimp only
      refine {
        heap_eq := hBisim.heap_eq, mem_eq := hBisim.mem_eq, trapped_eq := hBisim.trapped_eq
        regs_agree := hRegSet _
        lenReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst lenReg _ hDstNeLen]; exact hBisim.lenReg_eq
        dpReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst dpReg _ hDstNeDp]; exact hBisim.dpReg_eq
        uniq_sound := fun hu =>
          let ⟨hw, hLin⟩ := hBisim.uniq_sound hu
          ⟨hw, LineageHoldsPtr.set_non_lin hLin ht1 hSafe.1⟩
      }
    | cons a tl =>
      dsimp only
      simp only [callArgsSafe, Bool.false_and, Bool.or_false, Bool.and_eq_true, Bool.not_eq_true'] at hSafe
      have haLe : a ≤ maxR := Nat.le_trans (le_maxRegList_of_mem (List.mem_cons_self ..)) hArgsLe
      have hNe : valToAddr (st1.regs a) ≠ p0 := hDisj hSafe.2.1
      have _ := hwf
      refine {
        heap_eq := by rw [hBisim.heap_eq, hBisim.regs_agree a haLe]
        mem_eq := hBisim.mem_eq, trapped_eq := hBisim.trapped_eq
        regs_agree := hRegSet _
        lenReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst lenReg _ hDstNeLen]; exact hBisim.lenReg_eq
        dpReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst dpReg _ hDstNeDp]; exact hBisim.dpReg_eq
        uniq_sound := fun hu =>
          let ⟨hw, hLin⟩ := hBisim.uniq_sound hu
          ⟨hw.preserves_decRc_ne hNe, LineageHoldsPtr.set_non_lin hLin ht1 hSafe.1⟩
      }

/-- Single-step bisimulation theorem: for ANY safe source instruction `ins`,
    stepping `st1` by `ins` and `st2` by `hoistInstr lin lenReg dpReg uniqReg ins`
    preserves `BisimRel` in BOTH the `uniqFlag = true` fast path AND the
    `uniqFlag = false` slow-path fallback! -/
theorem hoistInstr_bisim
    {maxR lenReg dpReg uniqReg : Reg} {lin defined : List Reg}
    {p0 : Addr} {l0 : Nat} {d0 : Addr}
    {st1 st2 : MachineState} {ins : ChainInstr}
    (hLenGt : maxR < lenReg) (hDpGt : maxR < dpReg)
    (hBound : maxRegInstr ins ≤ maxR)
    (hwf : HeapWF st1.heap)
    (hBisim : BisimRel maxR lenReg dpReg uniqReg lin defined p0 l0 d0 st1 st2)
    (hSrc : isSourceInstr ins = true)
    (hSafe : safeInstr lin ins = true)
    (hUses : ins.useRegs.all (fun r => memReg r defined) = true)
    (hDisj : NonLinDisjoint lin p0 st1 ins) :
    let defined' := match ins.defReg? with | none => defined | some d => d :: defined
    BisimRel maxR lenReg dpReg uniqReg lin defined' p0 l0 d0
      (stepInstr st1 ins) (stepInstr st2 (hoistInstr lin lenReg dpReg uniqReg ins)) := by
  cases ht1 : st1.trapped with
  | true =>
    have ht2 : st2.trapped = true := by rw [← hBisim.trapped_eq]; exact ht1
    simp only [stepInstr, ht1, ht2, ↓reduceIte]
    refine {
      heap_eq := hBisim.heap_eq
      mem_eq := hBisim.mem_eq
      trapped_eq := hBisim.trapped_eq
      regs_agree := hBisim.regs_agree
      lenReg_eq := hBisim.lenReg_eq
      dpReg_eq := hBisim.dpReg_eq
      uniq_sound := fun hu => ⟨(hBisim.uniq_sound hu).1, LineageHoldsPtr.of_trapped ht1⟩
    }
  | false =>
    have ht2 : st2.trapped = false := by rw [← hBisim.trapped_eq]; exact ht1
    cases ins with
    | arrSetHoisted _ _ _ _ _ _ _ => simp [isSourceInstr] at hSrc
    | arrGetHoisted _ _ _ _ _ _ => simp [isSourceInstr] at hSrc
    | arrSetChecked dst arr idxReg valReg =>
      simp only [ChainInstr.defReg?, hoistInstr]
      simp only [safeInstr, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hSafe
      rcases hSafe with ⟨⟨_, _⟩, hLinEq⟩
      simp only [ChainInstr.useRegs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hUses
      rcases hUses with ⟨hArrDef, _, _⟩
      have hDstLe : dst ≤ maxR := by
        simp only [maxRegInstr, ChainInstr.defReg?] at hBound
        exact Nat.le_trans (Nat.le_max_left dst _) hBound
      have hUseLe : maxRegList [arr, idxReg, valReg] ≤ maxR := by
        simp only [maxRegInstr, ChainInstr.defReg?, ChainInstr.useRegs] at hBound
        exact Nat.le_trans (Nat.le_max_right dst _) hBound
      have hArrLe : arr ≤ maxR := Nat.le_trans (le_maxRegList_of_mem (List.mem_cons_self ..)) hUseLe
      have hIdxLe : idxReg ≤ maxR := Nat.le_trans (le_maxRegList_of_mem (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hUseLe
      have hValLe : valReg ≤ maxR := Nat.le_trans (le_maxRegList_of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) hUseLe
      have hDstNeLen : lenReg ≠ dst := Nat.ne_of_gt (Nat.lt_of_le_of_lt hDstLe hLenGt)
      have hDstNeDp : dpReg ≠ dst := Nat.ne_of_gt (Nat.lt_of_le_of_lt hDstLe hDpGt)
      cases hArrLin : memReg arr lin with
      | true =>
        simp only [↓reduceIte, stepInstr, ht1, ht2, Bool.false_eq_true]
        rw [← hBisim.heap_eq, ← hBisim.regs_agree arr hArrLe,
            ← hBisim.regs_agree idxReg hIdxLe, ← hBisim.regs_agree valReg hValLe,
            hBisim.lenReg_eq, hBisim.dpReg_eq, valToAddr_addrToVal, valToAddr_addrToVal]
        cases valToIdx (st1.regs idxReg) with
        | none =>
          dsimp only
          refine {
            heap_eq := rfl, mem_eq := hBisim.mem_eq, trapped_eq := rfl
            regs_agree := hBisim.regs_agree, lenReg_eq := hBisim.lenReg_eq, dpReg_eq := hBisim.dpReg_eq
            uniq_sound := fun hu => ⟨(hBisim.uniq_sound hu).1, LineageHoldsPtr.of_trapped rfl⟩
          }
        | some idx =>
          dsimp only
          cases hu : st2.uniq uniqReg with
          | true =>
            rcases hBisim.uniq_sound hu with ⟨hw, hLin⟩
            have hArrVal : st1.regs arr = addrToVal p0 := hLin ht1 arr hArrLin hArrDef
            have hAddr : valToAddr (st1.regs arr) = p0 := by rw [hArrVal, valToAddr_addrToVal]
            rw [hAddr, evalArrSetHoisted_eq_checked_of_witness hw idx (st1.regs valReg)]
            cases hEv : evalArrSetChecked st1.heap p0 idx (st1.regs valReg) with
            | trap =>
              dsimp only
              refine {
                heap_eq := rfl, mem_eq := hBisim.mem_eq, trapped_eq := rfl
                regs_agree := hBisim.regs_agree, lenReg_eq := hBisim.lenReg_eq, dpReg_eq := hBisim.dpReg_eq
                uniq_sound := fun hu' => ⟨(hBisim.uniq_sound hu').1, LineageHoldsPtr.of_trapped rfl⟩
              }
            | ok h' p' tookSlow =>
              dsimp only
              rcases evalArrSetChecked_of_uniqueWitness hw hEv with ⟨_, rfl, rfl, hw'⟩
              refine {
                heap_eq := rfl, mem_eq := hBisim.mem_eq, trapped_eq := rfl
                regs_agree := fun r hr => by
                  by_cases hrd : r = dst
                  · subst hrd; simp [RegEnv.set_eq]
                  · dsimp only; rw [RegEnv.set_ne st1.regs dst r _ hrd, RegEnv.set_ne st2.regs dst r _ hrd]
                    exact hBisim.regs_agree r hr
                lenReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst lenReg _ hDstNeLen]; exact hBisim.lenReg_eq
                dpReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst dpReg _ hDstNeDp]; exact hBisim.dpReg_eq
                uniq_sound := fun _ => ⟨hw', LineageHoldsPtr.set_lin_ptr hLin ht1⟩
              }
          | false =>
            have hObs := evalArrSetHoisted_obsEq_checked_of_false
              st1.heap (valToAddr (st1.regs arr)) l0 d0 idx (st1.regs valReg)
            cases hEv1 : evalArrSetChecked st1.heap (valToAddr (st1.regs arr)) idx (st1.regs valReg) with
            | trap =>
              cases hEv2 : evalArrSetHoisted st1.heap (valToAddr (st1.regs arr)) l0 d0 false idx (st1.regs valReg) with
              | ok _ _ _ => rw [hEv2, hEv1] at hObs; cases hObs
              | trap =>
                dsimp only
                refine {
                  heap_eq := rfl, mem_eq := hBisim.mem_eq, trapped_eq := rfl
                  regs_agree := hBisim.regs_agree, lenReg_eq := hBisim.lenReg_eq, dpReg_eq := hBisim.dpReg_eq
                  uniq_sound := fun hu' => by rw [hu] at hu'; cases hu'
                }
            | ok h1 p1 s1 =>
              cases hEv2 : evalArrSetHoisted st1.heap (valToAddr (st1.regs arr)) l0 d0 false idx (st1.regs valReg) with
              | trap => rw [hEv2, hEv1] at hObs; cases hObs
              | ok h2 p2 s2 =>
                rw [hEv2, hEv1] at hObs
                rcases hObs with ⟨rfl, rfl⟩
                dsimp only
                refine {
                  heap_eq := rfl, mem_eq := hBisim.mem_eq, trapped_eq := rfl
                  regs_agree := fun r hr => by
                    by_cases hrd : r = dst
                    · subst hrd; simp [RegEnv.set_eq]
                    · dsimp only; rw [RegEnv.set_ne st1.regs dst r _ hrd, RegEnv.set_ne st2.regs dst r _ hrd]
                      exact hBisim.regs_agree r hr
                  lenReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst lenReg _ hDstNeLen]; exact hBisim.lenReg_eq
                  dpReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst dpReg _ hDstNeDp]; exact hBisim.dpReg_eq
                  uniq_sound := fun hu' => by
                    simp only [UniqEnv.set_eq] at hu'
                    cases s2 <;> simp at hu'
                }
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, stepInstr, ht1, ht2]
        rw [← hBisim.heap_eq, ← hBisim.regs_agree arr hArrLe,
            ← hBisim.regs_agree idxReg hIdxLe, ← hBisim.regs_agree valReg hValLe]
        have hDstNotLin : memReg dst lin = false := by rw [hArrLin] at hLinEq; exact hLinEq.symm
        have hNe : valToAddr (st1.regs arr) ≠ p0 := hDisj hArrLin
        cases valToIdx (st1.regs idxReg) with
        | none =>
          dsimp only
          refine {
            heap_eq := rfl, mem_eq := hBisim.mem_eq, trapped_eq := rfl
            regs_agree := hBisim.regs_agree, lenReg_eq := hBisim.lenReg_eq, dpReg_eq := hBisim.dpReg_eq
            uniq_sound := fun hu => ⟨(hBisim.uniq_sound hu).1, LineageHoldsPtr.of_trapped rfl⟩
          }
        | some idx =>
          dsimp only
          cases hEv : evalArrSetChecked st1.heap (valToAddr (st1.regs arr)) idx (st1.regs valReg) with
          | trap =>
            dsimp only
            refine {
              heap_eq := rfl, mem_eq := hBisim.mem_eq, trapped_eq := rfl
              regs_agree := hBisim.regs_agree, lenReg_eq := hBisim.lenReg_eq, dpReg_eq := hBisim.dpReg_eq
              uniq_sound := fun hu => ⟨(hBisim.uniq_sound hu).1, LineageHoldsPtr.of_trapped rfl⟩
            }
          | ok h' p' s =>
            dsimp only
            refine {
              heap_eq := rfl, mem_eq := hBisim.mem_eq, trapped_eq := rfl
              regs_agree := fun r hr => by
                by_cases hrd : r = dst
                · subst hrd; simp [RegEnv.set_eq]
                · dsimp only; rw [RegEnv.set_ne st1.regs dst r _ hrd, RegEnv.set_ne st2.regs dst r _ hrd]
                  exact hBisim.regs_agree r hr
              lenReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst lenReg _ hDstNeLen]; exact hBisim.lenReg_eq
              dpReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst dpReg _ hDstNeDp]; exact hBisim.dpReg_eq
              uniq_sound := fun hu =>
                let ⟨hw, hLin⟩ := hBisim.uniq_sound hu
                ⟨hw.preserves_evalArrSetChecked_ne hwf hNe hEv,
                 LineageHoldsPtr.set_non_lin hLin ht1 hDstNotLin⟩
            }
    | arrGetChecked dst arr idxReg =>
      simp only [ChainInstr.defReg?, hoistInstr]
      simp only [safeInstr, Bool.and_eq_true, Bool.not_eq_true'] at hSafe
      rcases hSafe with ⟨_, hDstNotLin⟩
      simp only [ChainInstr.useRegs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hUses
      rcases hUses with ⟨hArrDef, _⟩
      have hDstLe : dst ≤ maxR := by
        simp only [maxRegInstr, ChainInstr.defReg?] at hBound
        exact Nat.le_trans (Nat.le_max_left dst _) hBound
      have hUseLe : maxRegList [arr, idxReg] ≤ maxR := by
        simp only [maxRegInstr, ChainInstr.defReg?, ChainInstr.useRegs] at hBound
        exact Nat.le_trans (Nat.le_max_right dst _) hBound
      have hArrLe : arr ≤ maxR := Nat.le_trans (le_maxRegList_of_mem (List.mem_cons_self ..)) hUseLe
      have hIdxLe : idxReg ≤ maxR := Nat.le_trans (le_maxRegList_of_mem (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hUseLe
      have hDstNeLen : lenReg ≠ dst := Nat.ne_of_gt (Nat.lt_of_le_of_lt hDstLe hLenGt)
      have hDstNeDp : dpReg ≠ dst := Nat.ne_of_gt (Nat.lt_of_le_of_lt hDstLe hDpGt)
      cases hArrLin : memReg arr lin with
      | true =>
        simp only [↓reduceIte, stepInstr, ht1, ht2, Bool.false_eq_true]
        rw [← hBisim.heap_eq, ← hBisim.regs_agree arr hArrLe, ← hBisim.regs_agree idxReg hIdxLe,
            hBisim.lenReg_eq, hBisim.dpReg_eq, valToAddr_addrToVal, valToAddr_addrToVal]
        cases valToIdx (st1.regs idxReg) with
        | none =>
          dsimp only
          refine {
            heap_eq := rfl, mem_eq := hBisim.mem_eq, trapped_eq := rfl
            regs_agree := hBisim.regs_agree, lenReg_eq := hBisim.lenReg_eq, dpReg_eq := hBisim.dpReg_eq
            uniq_sound := fun hu => ⟨(hBisim.uniq_sound hu).1, LineageHoldsPtr.of_trapped rfl⟩
          }
        | some idx =>
          dsimp only
          cases hu : st2.uniq uniqReg with
          | true =>
            rcases hBisim.uniq_sound hu with ⟨hw, hLin⟩
            have hArrVal : st1.regs arr = addrToVal p0 := hLin ht1 arr hArrLin hArrDef
            have hAddr : valToAddr (st1.regs arr) = p0 := by rw [hArrVal, valToAddr_addrToVal]
            rw [hAddr, evalArrGetHoisted_eq_checked_of_witness hw idx]
            cases evalArrGetChecked st1.heap p0 idx with
            | trap =>
              dsimp only
              refine {
                heap_eq := rfl, mem_eq := hBisim.mem_eq, trapped_eq := rfl
                regs_agree := hBisim.regs_agree, lenReg_eq := hBisim.lenReg_eq, dpReg_eq := hBisim.dpReg_eq
                uniq_sound := fun hu' => ⟨(hBisim.uniq_sound hu').1, LineageHoldsPtr.of_trapped rfl⟩
              }
            | ok v _ =>
              dsimp only
              refine {
                heap_eq := rfl, mem_eq := hBisim.mem_eq, trapped_eq := rfl
                regs_agree := fun r hr => by
                  by_cases hrd : r = dst
                  · subst hrd; simp [RegEnv.set_eq]
                  · dsimp only; rw [RegEnv.set_ne st1.regs dst r _ hrd, RegEnv.set_ne st2.regs dst r _ hrd]
                    exact hBisim.regs_agree r hr
                lenReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst lenReg _ hDstNeLen]; exact hBisim.lenReg_eq
                dpReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst dpReg _ hDstNeDp]; exact hBisim.dpReg_eq
                uniq_sound := fun _ => ⟨hw, LineageHoldsPtr.set_non_lin hLin ht1 hDstNotLin⟩
              }
          | false =>
            have hObs := evalArrGetHoisted_obsEq_checked_of_false
              st1.heap (valToAddr (st1.regs arr)) l0 d0 idx
            cases hEv1 : evalArrGetChecked st1.heap (valToAddr (st1.regs arr)) idx with
            | trap =>
              cases hEv2 : evalArrGetHoisted st1.heap (valToAddr (st1.regs arr)) l0 d0 false idx with
              | ok _ _ => rw [hEv2, hEv1] at hObs; cases hObs
              | trap =>
                dsimp only
                refine {
                  heap_eq := rfl, mem_eq := hBisim.mem_eq, trapped_eq := rfl
                  regs_agree := hBisim.regs_agree, lenReg_eq := hBisim.lenReg_eq, dpReg_eq := hBisim.dpReg_eq
                  uniq_sound := fun hu' => by rw [hu] at hu'; cases hu'
                }
            | ok v1 s1 =>
              cases hEv2 : evalArrGetHoisted st1.heap (valToAddr (st1.regs arr)) l0 d0 false idx with
              | trap => rw [hEv2, hEv1] at hObs; cases hObs
              | ok v2 s2 =>
                rw [hEv2, hEv1] at hObs
                simp only [GetOutcome.obsEq] at hObs
                subst hObs
                dsimp only
                refine {
                  heap_eq := rfl, mem_eq := hBisim.mem_eq, trapped_eq := rfl
                  regs_agree := fun r hr => by
                    by_cases hrd : r = dst
                    · subst hrd; simp [RegEnv.set_eq]
                    · dsimp only; rw [RegEnv.set_ne st1.regs dst r _ hrd, RegEnv.set_ne st2.regs dst r _ hrd]
                      exact hBisim.regs_agree r hr
                  lenReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst lenReg _ hDstNeLen]; exact hBisim.lenReg_eq
                  dpReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst dpReg _ hDstNeDp]; exact hBisim.dpReg_eq
                  uniq_sound := fun hu' => by rw [hu] at hu'; cases hu'
                }
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, stepInstr, ht1, ht2]
        rw [← hBisim.heap_eq, ← hBisim.regs_agree arr hArrLe, ← hBisim.regs_agree idxReg hIdxLe]
        cases valToIdx (st1.regs idxReg) with
        | none =>
          dsimp only
          refine {
            heap_eq := rfl, mem_eq := hBisim.mem_eq, trapped_eq := rfl
            regs_agree := hBisim.regs_agree, lenReg_eq := hBisim.lenReg_eq, dpReg_eq := hBisim.dpReg_eq
            uniq_sound := fun hu => ⟨(hBisim.uniq_sound hu).1, LineageHoldsPtr.of_trapped rfl⟩
          }
        | some idx =>
          dsimp only
          cases evalArrGetChecked st1.heap (valToAddr (st1.regs arr)) idx with
          | trap =>
            dsimp only
            refine {
              heap_eq := rfl, mem_eq := hBisim.mem_eq, trapped_eq := rfl
              regs_agree := hBisim.regs_agree, lenReg_eq := hBisim.lenReg_eq, dpReg_eq := hBisim.dpReg_eq
              uniq_sound := fun hu => ⟨(hBisim.uniq_sound hu).1, LineageHoldsPtr.of_trapped rfl⟩
            }
          | ok v _ =>
            dsimp only
            refine {
              heap_eq := rfl, mem_eq := hBisim.mem_eq, trapped_eq := rfl
              regs_agree := fun r hr => by
                by_cases hrd : r = dst
                · subst hrd; simp [RegEnv.set_eq]
                · dsimp only; rw [RegEnv.set_ne st1.regs dst r _ hrd, RegEnv.set_ne st2.regs dst r _ hrd]
                  exact hBisim.regs_agree r hr
              lenReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst lenReg _ hDstNeLen]; exact hBisim.lenReg_eq
              dpReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst dpReg _ hDstNeDp]; exact hBisim.dpReg_eq
              uniq_sound := fun hu =>
                let ⟨hw, hLin⟩ := hBisim.uniq_sound hu
                ⟨hw, LineageHoldsPtr.set_non_lin hLin ht1 hDstNotLin⟩
            }
    | rcDup arr =>
      simp only [ChainInstr.defReg?, hoistInstr, stepInstr, ht1, ht2, Bool.false_eq_true, ↓reduceIte]
      simp only [safeInstr, Bool.not_eq_true'] at hSafe
      have hArrLe : arr ≤ maxR := by
        simp only [maxRegInstr, ChainInstr.defReg?, ChainInstr.useRegs, maxRegList] at hBound
        exact Nat.le_trans (Nat.le_max_left arr 0) hBound
      have hNe : valToAddr (st1.regs arr) ≠ p0 := hDisj hSafe
      refine {
        heap_eq := by rw [hBisim.heap_eq, hBisim.regs_agree arr hArrLe]
        mem_eq := hBisim.mem_eq, trapped_eq := rfl
        regs_agree := hBisim.regs_agree, lenReg_eq := hBisim.lenReg_eq, dpReg_eq := hBisim.dpReg_eq
        uniq_sound := fun hu =>
          let ⟨hw, hLin⟩ := hBisim.uniq_sound hu
          ⟨hw.preserves_incRc_ne hNe, fun _ r hr hd => hLin ht1 r hr hd⟩
      }
    | storeMem base val =>
      simp only [ChainInstr.defReg?, hoistInstr, stepInstr, ht1, ht2, Bool.false_eq_true, ↓reduceIte]
      have hUseLe : maxRegList [base, val] ≤ maxR := by
        simp only [maxRegInstr, ChainInstr.defReg?, ChainInstr.useRegs] at hBound
        exact hBound
      have hBaseLe : base ≤ maxR := Nat.le_trans (le_maxRegList_of_mem (List.mem_cons_self ..)) hUseLe
      have hValLe : val ≤ maxR := Nat.le_trans (le_maxRegList_of_mem (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hUseLe
      refine {
        heap_eq := hBisim.heap_eq
        mem_eq := by rw [hBisim.mem_eq, hBisim.regs_agree base hBaseLe, hBisim.regs_agree val hValLe]
        trapped_eq := rfl
        regs_agree := hBisim.regs_agree, lenReg_eq := hBisim.lenReg_eq, dpReg_eq := hBisim.dpReg_eq
        uniq_sound := fun hu =>
          let ⟨hw, hLin⟩ := hBisim.uniq_sound hu
          ⟨hw, fun _ r hr hd => hLin ht1 r hr hd⟩
      }
    | extCall dst kind args =>
      simp only [ChainInstr.defReg?, hoistInstr, stepInstr, ht1, ht2, Bool.false_eq_true, ↓reduceIte]
      exact stepExtCall_bisim hLenGt hDpGt hBound hwf hBisim ht1 hSafe hDisj
    | pureOp dst op a0 a1 =>
      simp only [ChainInstr.defReg?, hoistInstr, stepInstr, ht1, ht2, Bool.false_eq_true, ↓reduceIte]
      have hDstLe : dst ≤ maxR := by
        simp only [maxRegInstr, ChainInstr.defReg?] at hBound
        exact Nat.le_trans (Nat.le_max_left dst _) hBound
      have hDstNeLen : lenReg ≠ dst := Nat.ne_of_gt (Nat.lt_of_le_of_lt hDstLe hLenGt)
      have hDstNeDp : dpReg ≠ dst := Nat.ne_of_gt (Nat.lt_of_le_of_lt hDstLe hDpGt)
      cases op with
      | constVal c =>
        simp only [safeInstr, Bool.not_eq_true'] at hSafe
        refine {
          heap_eq := hBisim.heap_eq, mem_eq := hBisim.mem_eq, trapped_eq := rfl
          regs_agree := fun r hr => by
            dsimp only
            by_cases hrd : r = dst
            · subst hrd; simp [RegEnv.set_eq, evalPureOp]
            · rw [RegEnv.set_ne st1.regs dst r _ hrd, RegEnv.set_ne st2.regs dst r _ hrd]
              exact hBisim.regs_agree r hr
          lenReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst lenReg _ hDstNeLen]; exact hBisim.lenReg_eq
          dpReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst dpReg _ hDstNeDp]; exact hBisim.dpReg_eq
          uniq_sound := fun hu =>
            let ⟨hw, hLin⟩ := hBisim.uniq_sound hu
            ⟨hw, LineageHoldsPtr.set_non_lin hLin ht1 hSafe⟩
        }
      | add =>
        simp only [safeInstr, Bool.and_eq_true, Bool.not_eq_true'] at hSafe
        have hUseLe : maxRegList [a0, a1] ≤ maxR := by
          simp only [maxRegInstr, ChainInstr.defReg?, ChainInstr.useRegs] at hBound
          exact Nat.le_trans (Nat.le_max_right dst _) hBound
        have ha0Le : a0 ≤ maxR := Nat.le_trans (le_maxRegList_of_mem (List.mem_cons_self ..)) hUseLe
        have ha1Le : a1 ≤ maxR := Nat.le_trans (le_maxRegList_of_mem (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hUseLe
        refine {
          heap_eq := hBisim.heap_eq, mem_eq := hBisim.mem_eq, trapped_eq := rfl
          regs_agree := fun r hr => by
            dsimp only
            by_cases hrd : r = dst
            · subst hrd; simp [RegEnv.set_eq, evalPureOp, hBisim.regs_agree a0 ha0Le, hBisim.regs_agree a1 ha1Le]
            · rw [RegEnv.set_ne st1.regs dst r _ hrd, RegEnv.set_ne st2.regs dst r _ hrd]
              exact hBisim.regs_agree r hr
          lenReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst lenReg _ hDstNeLen]; exact hBisim.lenReg_eq
          dpReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst dpReg _ hDstNeDp]; exact hBisim.dpReg_eq
          uniq_sound := fun hu =>
            let ⟨hw, hLin⟩ := hBisim.uniq_sound hu
            ⟨hw, LineageHoldsPtr.set_non_lin hLin ht1 hSafe.1.1⟩
        }
      | sub =>
        simp only [safeInstr, Bool.and_eq_true, Bool.not_eq_true'] at hSafe
        have hUseLe : maxRegList [a0, a1] ≤ maxR := by
          simp only [maxRegInstr, ChainInstr.defReg?, ChainInstr.useRegs] at hBound
          exact Nat.le_trans (Nat.le_max_right dst _) hBound
        have ha0Le : a0 ≤ maxR := Nat.le_trans (le_maxRegList_of_mem (List.mem_cons_self ..)) hUseLe
        have ha1Le : a1 ≤ maxR := Nat.le_trans (le_maxRegList_of_mem (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hUseLe
        refine {
          heap_eq := hBisim.heap_eq, mem_eq := hBisim.mem_eq, trapped_eq := rfl
          regs_agree := fun r hr => by
            dsimp only
            by_cases hrd : r = dst
            · subst hrd; simp [RegEnv.set_eq, evalPureOp, hBisim.regs_agree a0 ha0Le, hBisim.regs_agree a1 ha1Le]
            · rw [RegEnv.set_ne st1.regs dst r _ hrd, RegEnv.set_ne st2.regs dst r _ hrd]
              exact hBisim.regs_agree r hr
          lenReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst lenReg _ hDstNeLen]; exact hBisim.lenReg_eq
          dpReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst dpReg _ hDstNeDp]; exact hBisim.dpReg_eq
          uniq_sound := fun hu =>
            let ⟨hw, hLin⟩ := hBisim.uniq_sound hu
            ⟨hw, LineageHoldsPtr.set_non_lin hLin ht1 hSafe.1.1⟩
        }
      | mul =>
        simp only [safeInstr, Bool.and_eq_true, Bool.not_eq_true'] at hSafe
        have hUseLe : maxRegList [a0, a1] ≤ maxR := by
          simp only [maxRegInstr, ChainInstr.defReg?, ChainInstr.useRegs] at hBound
          exact Nat.le_trans (Nat.le_max_right dst _) hBound
        have ha0Le : a0 ≤ maxR := Nat.le_trans (le_maxRegList_of_mem (List.mem_cons_self ..)) hUseLe
        have ha1Le : a1 ≤ maxR := Nat.le_trans (le_maxRegList_of_mem (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hUseLe
        refine {
          heap_eq := hBisim.heap_eq, mem_eq := hBisim.mem_eq, trapped_eq := rfl
          regs_agree := fun r hr => by
            dsimp only
            by_cases hrd : r = dst
            · subst hrd; simp [RegEnv.set_eq, evalPureOp, hBisim.regs_agree a0 ha0Le, hBisim.regs_agree a1 ha1Le]
            · rw [RegEnv.set_ne st1.regs dst r _ hrd, RegEnv.set_ne st2.regs dst r _ hrd]
              exact hBisim.regs_agree r hr
          lenReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst lenReg _ hDstNeLen]; exact hBisim.lenReg_eq
          dpReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst dpReg _ hDstNeDp]; exact hBisim.dpReg_eq
          uniq_sound := fun hu =>
            let ⟨hw, hLin⟩ := hBisim.uniq_sound hu
            ⟨hw, LineageHoldsPtr.set_non_lin hLin ht1 hSafe.1.1⟩
        }
    | copyReg dst src =>
      simp only [ChainInstr.defReg?, hoistInstr, stepInstr, ht1, ht2, Bool.false_eq_true, ↓reduceIte]
      simp only [safeInstr, beq_iff_eq] at hSafe
      simp only [ChainInstr.useRegs, List.all_cons, List.all_nil, Bool.and_true] at hUses
      have hDstLe : dst ≤ maxR := by
        simp only [maxRegInstr, ChainInstr.defReg?] at hBound
        exact Nat.le_trans (Nat.le_max_left dst _) hBound
      have hSrcLe : src ≤ maxR := by
        simp only [maxRegInstr, ChainInstr.defReg?, ChainInstr.useRegs, maxRegList] at hBound
        exact Nat.le_trans (Nat.le_max_left src 0) (Nat.le_trans (Nat.le_max_right dst _) hBound)
      have hDstNeLen : lenReg ≠ dst := Nat.ne_of_gt (Nat.lt_of_le_of_lt hDstLe hLenGt)
      have hDstNeDp : dpReg ≠ dst := Nat.ne_of_gt (Nat.lt_of_le_of_lt hDstLe hDpGt)
      refine {
        heap_eq := hBisim.heap_eq, mem_eq := hBisim.mem_eq, trapped_eq := rfl
        regs_agree := fun r hr => by
          dsimp only
          by_cases hrd : r = dst
          · subst hrd; simp [RegEnv.set_eq, hBisim.regs_agree src hSrcLe]
          · rw [RegEnv.set_ne st1.regs dst r _ hrd, RegEnv.set_ne st2.regs dst r _ hrd]
            exact hBisim.regs_agree r hr
        lenReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst lenReg _ hDstNeLen]; exact hBisim.lenReg_eq
        dpReg_eq := by dsimp only; rw [RegEnv.set_ne st2.regs dst dpReg _ hDstNeDp]; exact hBisim.dpReg_eq
        uniq_sound := fun hu =>
          let ⟨hw, hLin⟩ := hBisim.uniq_sound hu
          ⟨hw, by
            cases hSrcLin : memReg src lin with
            | true =>
              have hSrcVal : st1.regs src = addrToVal p0 := hLin ht1 src hSrcLin hUses
              rw [hSrcVal]
              exact LineageHoldsPtr.set_lin_ptr hLin ht1
            | false =>
              have hDstNotLin : memReg dst lin = false := by rw [hSrcLin] at hSafe; exact hSafe.symm
              exact LineageHoldsPtr.set_non_lin hLin ht1 hDstNotLin⟩
      }

/-- Multi-step bisimulation over an arbitrary acyclic chain `body`. -/
theorem hoistBody_bisim
    {maxR lenReg dpReg uniqReg : Reg} {lin defined : List Reg}
    {p0 : Addr} {l0 : Nat} {d0 : Addr}
    {st1 st2 : MachineState} {body : List ChainInstr}
    (hLenGt : maxR < lenReg) (hDpGt : maxR < dpReg)
    (hBound : maxRegBody body ≤ maxR)
    (hwf : HeapWF st1.heap)
    (hBisim : BisimRel maxR lenReg dpReg uniqReg lin defined p0 l0 d0 st1 st2)
    (hSrc : isSourceChain body = true)
    (hSafe : safeChain lin body = true)
    (hWfBody : acyclicInstrsWF defined body = true)
    (hDisj : ChainNonLinDisjoint lin p0 st1 body) :
    BisimRel maxR lenReg dpReg uniqReg lin (definedAfterBody defined body) p0 l0 d0
      (execChain st1 body) (execChain st2 (hoistBody lin lenReg dpReg uniqReg body)) := by
  induction body generalizing defined st1 st2 with
  | nil =>
    exact hBisim
  | cons ins rest ih =>
    simp only [maxRegBody] at hBound
    have hInsBound : maxRegInstr ins ≤ maxR := Nat.le_trans (Nat.le_max_left _ _) hBound
    have hRestBound : maxRegBody rest ≤ maxR := Nat.le_trans (Nat.le_max_right _ _) hBound
    simp only [isSourceChain, List.all_cons, Bool.and_eq_true] at hSrc
    simp only [safeChain, List.all_cons, Bool.and_eq_true] at hSafe
    simp only [ChainNonLinDisjoint] at hDisj
    simp only [acyclicInstrsWF] at hWfBody
    simp only [hoistBody, List.map_cons, execChain_cons, definedAfterBody]
    cases hdef : ins.defReg? with
    | none =>
      rw [hdef] at hWfBody
      simp only [Bool.and_eq_true] at hWfBody
      have hStep := hoistInstr_bisim hLenGt hDpGt hInsBound hwf hBisim hSrc.1 hSafe.1 hWfBody.1 hDisj.1
      rw [hdef] at hStep
      exact ih hRestBound (stepInstr_preserves_heapWF hwf ins) hStep hSrc.2 hSafe.2 hWfBody.2 hDisj.2
    | some d =>
      rw [hdef] at hWfBody
      simp only [Bool.and_eq_true] at hWfBody
      have hStep := hoistInstr_bisim hLenGt hDpGt hInsBound hwf hBisim hSrc.1 hSafe.1 hWfBody.1.1 hDisj.1
      rw [hdef] at hStep
      exact ih hRestBound (stepInstr_preserves_heapWF hwf ins) hStep hSrc.2 hSafe.2 hWfBody.2 hDisj.2

/-- Every register added by `computeLineage` beyond `lin0` is a fresh SSA def
    not already in `defined` (when `acyclicInstrsWF defined body = true`). -/
theorem computeLineage_only_adds_fresh (defined : List Reg) (body : List ChainInstr)
    (hWf : acyclicInstrsWF defined body = true) :
    ∀ lin0 r, memReg r (computeLineage lin0 body) = true →
      memReg r lin0 = true ∨ memReg r defined = false := by
  induction body generalizing defined with
  | nil =>
    intro lin0 r hr
    exact Or.inl hr
  | cons ins rest ih =>
    intro lin0 r hr
    simp only [computeLineage] at hr
    simp only [acyclicInstrsWF] at hWf
    cases hdef : ins.defReg? with
    | none =>
      rw [hdef] at hWf
      simp only [Bool.and_eq_true] at hWf
      have hStepEq : computeLineageStep lin0 ins = lin0 := by
        cases ins <;> simp [ChainInstr.defReg?] at hdef <;> rfl
      rw [hStepEq] at hr
      exact ih defined hWf.2 lin0 r hr
    | some d =>
      rw [hdef] at hWf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hWf
      have hdNotDef : memReg d defined = false := hWf.1.2
      have hRec := ih (d :: defined) hWf.2 (computeLineageStep lin0 ins) r hr
      cases hRec with
      | inl hInStep =>
        have hStepSub : memReg r lin0 = true ∨ r = d := by
          cases ins <;> simp [ChainInstr.defReg?] at hdef <;> subst hdef <;>
            simp only [computeLineageStep] at hInStep
          · split at hInStep
            · simp only [memReg, List.any_cons, Bool.or_eq_true, beq_iff_eq] at hInStep
              cases hInStep with
              | inl hEq => exact Or.inr hEq.symm
              | inr hTl => exact Or.inl hTl
            · exact Or.inl hInStep
          · split at hInStep
            · simp only [memReg, List.any_cons, Bool.or_eq_true, beq_iff_eq] at hInStep
              cases hInStep with
              | inl hEq => exact Or.inr hEq.symm
              | inr hTl => exact Or.inl hTl
            · exact Or.inl hInStep
          · exact Or.inl hInStep
          · exact Or.inl hInStep
          · exact Or.inl hInStep
          · exact Or.inl hInStep
          · split at hInStep
            · simp only [memReg, List.any_cons, Bool.or_eq_true, beq_iff_eq] at hInStep
              cases hInStep with
              | inl hEq => exact Or.inr hEq.symm
              | inr hTl => exact Or.inl hTl
            · exact Or.inl hInStep
        cases hStepSub with
        | inl hIn0 => exact Or.inl hIn0
        | inr hEqD => subst hEqD; exact Or.inr hdNotDef
      | inr hNotInCons =>
        simp only [memReg, List.any_cons, Bool.or_eq_false_iff] at hNotInCons
        exact Or.inr hNotInCons.2

/-- Master End-to-End Soundness Theorem (`acyclic_array_unique_chain_hoist_sound`):
    For ANY `ChainProg` `prog` and ANY well-formed initial `MachineState` `st` whose
    non-lineage heap operations are disjoint from the initial array pointer `p0`:
    executing `hoistAcyclicChain prog` produces the EXACT SAME final heap, EXACT SAME
    memory store, EXACT SAME trap status, and EXACT SAME observable output register
    value `outReg` as executing the original unoptimized `prog`! -/
theorem acyclic_array_unique_chain_hoist_sound
    (prog : ChainProg) (st : MachineState)
    (hwf : HeapWF st.heap)
    (hInitNonNeg : 0 ≤ st.regs prog.initArr)
    (hDisj : ChainNonLinDisjoint (computeLineage [prog.initArr] prog.body)
      (valToAddr (st.regs prog.initArr)) st prog.body) :
    let hp := hoistAcyclicChain prog
    let stOrig := execChain st prog.body
    let stOpt  := execHoistedProg st hp
    stOrig.heap = stOpt.heap ∧
    stOrig.mem = stOpt.mem ∧
    stOrig.trapped = stOpt.trapped ∧
    stOrig.regs prog.outReg = stOpt.regs prog.outReg := by
  unfold hoistAcyclicChain execHoistedProg
  cases hCrypto : prog.cryptosafe with
  | true =>
    simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    let lin := computeLineage [prog.initArr] prog.body
    let stats := computeHoistStats lin prog.body
    cases hGate : (prog.wf && isSourceChain prog.body && safeChain lin prog.body && decide (stats.chainsHoisted > 0)) with
    | false =>
      simp
    | true =>
      simp only [↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hGate
      rcases hGate with ⟨⟨⟨hProgWf, hSrc⟩, hSafe⟩, _⟩
      simp only [ChainProg.wf, Bool.and_eq_true, Bool.not_eq_true'] at hProgWf
      rcases hProgWf with ⟨⟨_, hWfBody⟩, _⟩
      let maxR := maxRegProg prog
      let lReg := maxR + 1
      let dReg := maxR + 2
      let uReg := maxR + 3
      let p0 := valToAddr (st.regs prog.initArr)
      let pw := preheaderCheck st.heap p0
      let st0 : MachineState := {
        st with
        regs := (st.regs.set lReg (addrToVal pw.len)).set dReg (addrToVal pw.dataPtr)
        uniq := st.uniq.set uReg pw.uniqFlag
      }
      have hLenGt : maxR < lReg := Nat.lt_succ_self maxR
      have hDpGt : maxR < dReg := Nat.lt_trans (Nat.lt_succ_self maxR) (Nat.lt_succ_self _)
      have hBodyBound : maxRegBody prog.body ≤ maxR := by
        simp only [maxR, maxRegProg]
        exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      have hOutLe : prog.outReg ≤ maxR := by
        simp only [maxR, maxRegProg]
        exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hAddrRound : st.regs prog.initArr = addrToVal p0 := by
        simp only [p0, valToAddr, addrToVal]
        have hNotNeg : ¬ (st.regs prog.initArr < 0) := Int.not_lt.mpr hInitNonNeg
        simp only [hNotNeg, ↓reduceIte]
        simp only [Int.ofNat_eq_natCast]; exact (Int.toNat_of_nonneg hInitNonNeg).symm
      have hBisim0 : BisimRel maxR lReg dReg uReg lin (prog.initArr :: prog.paramRegs)
          p0 pw.len pw.dataPtr st st0 := by
        refine {
          heap_eq := rfl
          mem_eq := rfl
          trapped_eq := rfl
          regs_agree := fun r hr => by
            have hneD : r ≠ dReg := Nat.ne_of_lt (Nat.lt_of_le_of_lt hr hDpGt)
            have hneL : r ≠ lReg := Nat.ne_of_lt (Nat.lt_of_le_of_lt hr hLenGt)
            simp only [st0]
            rw [RegEnv.set_ne _ dReg r _ hneD, RegEnv.set_ne _ lReg r _ hneL]
          lenReg_eq := by
            have hne : lReg ≠ dReg := by
              simp only [lReg, dReg]
              exact Nat.ne_of_lt (Nat.lt_succ_self (maxR + 1))
            simp only [st0]
            rw [RegEnv.set_ne _ dReg lReg _ hne, RegEnv.set_eq]
          dpReg_eq := by
            simp only [st0]
            exact RegEnv.set_eq _ dReg _
          uniq_sound := fun hu => by
            simp only [st0, UniqEnv.set_eq] at hu
            have hPreEq : preheaderCheck st.heap p0 = { uniqFlag := true, len := pw.len, dataPtr := pw.dataPtr } := by
              cases hpw : preheaderCheck st.heap p0 with
              | mk uf ln dp =>
                simp only [pw, hpw] at hu ⊢
                subst hu
                rfl
            have hw : UniqueFlatWitness st.heap p0 pw.len pw.dataPtr :=
              (preheaderCheck_true_iff st.heap p0 pw.len pw.dataPtr).mp hPreEq
            refine ⟨hw, ?_⟩
            intro _ r hr hDef
            have hFresh := computeLineage_only_adds_fresh (prog.initArr :: prog.paramRegs) prog.body hWfBody [prog.initArr] r hr
            cases hFresh with
            | inl hInInit =>
              simp only [memReg, List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq] at hInInit
              subst hInInit
              exact hAddrRound
            | inr hNotDef =>
              rw [hNotDef] at hDef
              cases hDef
        }
      have hFinal := hoistBody_bisim hLenGt hDpGt hBodyBound hwf hBisim0 hSrc hSafe hWfBody hDisj
      exact ⟨hFinal.heap_eq, hFinal.mem_eq, hFinal.trapped_eq, hFinal.regs_agree prog.outReg hOutLe⟩

/-- Loop-carried iteration model (`iterateChain`): executes an acyclic loop body `k` times,
    threading `outReg` back into `initArr` on each backedge (mirroring `au_find_plan` and
    `emit_jmp_paired` in `ir_opt_arr_uniq.zed`). -/
def iterateBody (initArr outReg : Reg) (body : List ChainInstr) : Nat → MachineState → MachineState
  | 0, st => st
  | k + 1, st =>
    let st1 := execChain st body
    let stBack : MachineState := { st1 with regs := st1.regs.set initArr (st1.regs outReg) }
    iterateBody initArr outReg body k stBack

/-- Multi-iteration preservation theorem: if a safe acyclic loop body preserves
    `UniqueFlatWitness` on one iteration and its latch backedge `outReg` is in `lin`,
    then `UniqueFlatWitness` is preserved across `k` arbitrary iterations! -/
theorem loop_carried_preserves_uniqueWitness
    (prog : ChainProg) (lin : List Reg)
    (hLinDef : lin = computeLineage [prog.initArr] prog.body)
    (hWf : prog.wf = true)
    (hSrc : isSourceChain prog.body = true)
    (hSafe : safeChain lin prog.body = true)
    (hOutLin : memReg prog.outReg lin = true)
    (p0 : Addr) (l0 : Nat) (d0 : Addr) :
    ∀ (k : Nat) (st : MachineState),
      HeapWF st.heap →
      UniqueFlatWitness st.heap p0 l0 d0 →
      (st.trapped = false → st.regs prog.initArr = addrToVal p0) →
      (∀ m st', m < k → st' = iterateBody prog.initArr prog.outReg prog.body m st →
        ChainNonLinDisjoint lin p0 st' prog.body) →
      UniqueFlatWitness (iterateBody prog.initArr prog.outReg prog.body k st).heap p0 l0 d0 := by
  intro k
  induction k with
  | zero =>
    intro st _ hw _ _
    exact hw
  | succ m ih =>
    intro st hwf hw hInit hAllDisj
    simp only [iterateBody]
    have hDisj0 : ChainNonLinDisjoint lin p0 st prog.body := hAllDisj 0 st (Nat.zero_lt_succ m) rfl
    simp only [ChainProg.wf, Bool.and_eq_true, Bool.not_eq_true'] at hWf
    rcases hWf with ⟨⟨_, hWfBody⟩, hOutDef⟩
    have hLin0 : LineageHoldsPtr lin (prog.initArr :: prog.paramRegs) p0 st := by
      intro ht r hr hDef
      rw [hLinDef] at hr
      have hFresh := computeLineage_only_adds_fresh (prog.initArr :: prog.paramRegs) prog.body hWfBody [prog.initArr] r hr
      cases hFresh with
      | inl hInInit =>
        simp only [memReg, List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq] at hInInit
        subst hInInit
        exact hInit ht
      | inr hNotDef =>
        rw [hNotDef] at hDef
        cases hDef
    have hStep := safeChain_preserves_uniqueWitness hwf hw hLin0 hSrc hSafe hWfBody hDisj0
    have hwf1 : HeapWF (execChain st prog.body).heap := execChain_preserves_heapWF hwf prog.body
    let st1 := execChain st prog.body
    let stBack : MachineState := { st1 with regs := st1.regs.set prog.initArr (st1.regs prog.outReg) }
    have hInitBack : stBack.trapped = false → stBack.regs prog.initArr = addrToVal p0 := by
      intro ht1
      simp only [stBack, RegEnv.set_eq]
      exact hStep.2 ht1 prog.outReg hOutLin hOutDef
    have hAllDisj' : ∀ j st', j < m → st' = iterateBody prog.initArr prog.outReg prog.body j stBack →
        ChainNonLinDisjoint lin p0 st' prog.body := by
      intro j st' hj hEq
      exact hAllDisj (j + 1) st' (Nat.succ_lt_succ hj) (by simp only [iterateBody]; exact hEq)
    exact ih stBack hwf1 hStep.1 hInitBack hAllDisj'


/-!
===============================================================================
PART 6: NEGATIVE-CONTROL COUNTEREXAMPLE THEOREMS
===============================================================================
Each theorem below is an explicit, kernel-checked negative control proving that
dropping or weakening any individual safety guard in `ir_opt_arr_uniq.zed`
breaks soundness or fails to match the compiler's contract:
  1. Intervening `s1_rc_dup` breaks uniqueness and causes COW vs in-place divergence.
  2. Intervening `unknownMut` external call breaks uniqueness and causes divergence.
  3. Escaping the lineage pointer via `storeMem` (as base or value) is rejected.
  4. Omitting the RC-element bit in the flat non-RC flag mask (`16392` vs `16384`)
     causes fast-path vs slow-path divergence on `hdrMeta = 16392`.
  5. Omitting the null-pointer check (`p != 0`) is unsound on null `p = 0`.
  6. Retaining a stale `uniqFlag = true` after a slow-path COW reallocation or
     with mismatched hoisted header metadata causes trap/value divergence.
  7. `@cryptosafe` functions MUST NOT be hoisted (`fnsSkippedCryptosafe = 1`).
  8. Passing a lineage register in a non-zero argument slot of a read-only call
     (`s1_arr_get_checked`) is rejected by `safeChain`.
-/

/-- Helper: build a concrete register environment from a finite association list (default `0`). -/
def mkRegEnv (pairs : List (Reg × Val)) : RegEnv :=
  fun r =>
    match pairs.find? (fun kv => kv.1 == r) with
    | some (_, v) => v
    | none => 0

/-- Helper: empty memory store returning `0` everywhere. -/
def emptyMemStore : MemStore := fun _ => 0

/-- Helper: empty uniqueness-flag environment returning `false` everywhere. -/
def emptyUniqEnv : UniqEnv := fun _ => false

/-- Concrete initial heap containing a single unique flat non-RC array at address `1`
    with `rc = 1`, `hdrMeta = FLG_FLAT (16384)`, `len = 2`, `dataPtr = 100`, `elems = [10, 20]`. -/
def sampleUniqueHeap : Heap := {
  entries  := [(1, { rc := 1, hdrMeta := FLG_FLAT, len := 2, dataPtr := 100, elems := [10, 20] })]
  nextAddr := 2
  nextBuf  := 200
}

/-- Concrete initial heap containing a shared (`rc = 2`) flat non-RC array at address `1`. -/
def sampleSharedHeap : Heap := {
  entries  := [(1, { rc := 2, hdrMeta := FLG_FLAT, len := 2, dataPtr := 100, elems := [10, 20] })]
  nextAddr := 2
  nextBuf  := 200
}

/-- Concrete initial heap containing a unique (`rc = 1`) array with the RC-element flag bit set
    (`hdrMeta = FLG_MASK = 16392 = 0x4008`). -/
def sampleRcElemHeap : Heap := {
  entries  := [(1, { rc := 1, hdrMeta := FLG_MASK, len := 2, dataPtr := 100, elems := [10, 20] })]
  nextAddr := 2
  nextBuf  := 200
}

/-- Helper: construct an unguarded (forced) `HoistedProg` that bypasses `safeChain` —
    used strictly in negative-control theorems to prove unsoundness when safety checks are dropped. -/
def forceUnguardedHoist (prog : ChainProg) : HoistedProg :=
  let lin := computeLineage [prog.initArr] prog.body
  let maxR := maxRegProg prog
  let lReg := maxR + 1
  let dReg := maxR + 2
  let uReg := maxR + 3
  {
    orig    := prog
    hoisted := true
    lin     := lin
    lenReg  := lReg
    dpReg   := dReg
    uniqReg := uReg
    body    := hoistBody lin lReg dReg uReg prog.body
    stats   := computeHoistStats lin prog.body
  }

/-- Program with an intervening `s1_rc_dup` between two chained `arrSetChecked` calls:
      r0 = initArr (= 1), r1 = idx (= 0), r2 = val1 (= 100), r5 = val2 (= 999)
      r3 = arrSetChecked r0 r1 r2
      rcDup r3                      <-- aliases r3!
      r4 = arrSetChecked r3 r1 r5   <-- MUST COW-clone, NOT mutate in-place!
-/
def progWithRcDup : ChainProg := {
  initArr    := 0
  paramRegs  := [1, 2, 5]
  body       := [
    .arrSetChecked 3 0 1 2,
    .rcDup 3,
    .arrSetChecked 4 3 1 5
  ]
  outReg     := 4
  cryptosafe := false
}

/-- Initial state for `progWithRcDup` and `progWithUnknownMut`. -/
def stUniqueInit : MachineState := {
  heap    := sampleUniqueHeap
  regs    := mkRegEnv [(0, 1), (1, 0), (2, 100), (5, 999)]
  mem     := emptyMemStore
  uniq    := emptyUniqEnv
  trapped := false
}

/-- Negative Control 1: Intervening `s1_rc_dup` breaks uniqueness.
    (a) `safeChain` rejects `progWithRcDup` and `hoistAcyclicChain` refuses to hoist it.
    (b) Forcing hoisting without the `safeChain` check causes semantic divergence:
        the original program COW-clones to fresh address `2` (preserving `[100, 20]` at address `1`
        for the aliased reference), whereas the unsafely hoisted program mutates address `1` in-place
        (returning `1 ≠ 2` and clobbering address `1` to `[999, 20]`). -/
theorem neg_ctrl_rc_dup_breaks_uniqueness_and_hoist_soundness :
    safeChain (computeLineage [progWithRcDup.initArr] progWithRcDup.body) progWithRcDup.body = false ∧
    (hoistAcyclicChain progWithRcDup).hoisted = false ∧
    let stOrig := execChain stUniqueInit progWithRcDup.body
    let stBad  := execHoistedProg stUniqueInit (forceUnguardedHoist progWithRcDup)
    stOrig.regs progWithRcDup.outReg ≠ stBad.regs progWithRcDup.outReg ∧
    stOrig.heap.lookup 1 ≠ stBad.heap.lookup 1 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro hEq
    have hVal : (execChain stUniqueInit progWithRcDup.body).regs progWithRcDup.outReg = 2 ∧
                (execHoistedProg stUniqueInit (forceUnguardedHoist progWithRcDup)).regs progWithRcDup.outReg = 1 := by
      decide
    rw [hVal.1, hVal.2] at hEq
    exact absurd hEq (by decide)
  · intro hEq
    have hHeap : (execChain stUniqueInit progWithRcDup.body).heap.lookup 1 =
                   some { rc := 1, hdrMeta := FLG_FLAT, len := 2, dataPtr := 100, elems := [100, 20] } ∧
                 (execHoistedProg stUniqueInit (forceUnguardedHoist progWithRcDup)).heap.lookup 1 =
                   some { rc := 2, hdrMeta := FLG_FLAT, len := 2, dataPtr := 100, elems := [999, 20] } := by
      decide
    rw [hHeap.1, hHeap.2] at hEq
    exact absurd hEq (by decide)

/-- Program with an intervening unknown mutating external call (`unknownMut`) on the lineage array. -/
def progWithUnknownMut : ChainProg := {
  initArr    := 0
  paramRegs  := [1, 2, 5]
  body       := [
    .arrSetChecked 3 0 1 2,
    .extCall 6 .unknownMut [3],
    .arrSetChecked 4 3 1 5
  ]
  outReg     := 4
  cryptosafe := false
}

/-- Negative Control 2: Intervening unknown mutating external call breaks uniqueness.
    (a) `safeChain` rejects `progWithUnknownMut` and `hoistAcyclicChain` refuses to hoist it.
    (b) Forcing hoisting without `safeChain` causes both output-register and heap divergence. -/
theorem neg_ctrl_unknown_mutating_call_breaks_hoist_soundness :
    safeChain (computeLineage [progWithUnknownMut.initArr] progWithUnknownMut.body) progWithUnknownMut.body = false ∧
    (hoistAcyclicChain progWithUnknownMut).hoisted = false ∧
    let stOrig := execChain stUniqueInit progWithUnknownMut.body
    let stBad  := execHoistedProg stUniqueInit (forceUnguardedHoist progWithUnknownMut)
    stOrig.regs progWithUnknownMut.outReg ≠ stBad.regs progWithUnknownMut.outReg ∧
    stOrig.heap.lookup 1 ≠ stBad.heap.lookup 1 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro hEq
    have hVal : (execChain stUniqueInit progWithUnknownMut.body).regs progWithUnknownMut.outReg = 2 ∧
                (execHoistedProg stUniqueInit (forceUnguardedHoist progWithUnknownMut)).regs progWithUnknownMut.outReg = 1 := by
      decide
    rw [hVal.1, hVal.2] at hEq
    exact absurd hEq (by decide)
  · intro hEq
    have hHeap : (execChain stUniqueInit progWithUnknownMut.body).heap.lookup 1 =
                   some { rc := 1, hdrMeta := FLG_FLAT, len := 2, dataPtr := 100, elems := [100, 20] } ∧
                 (execHoistedProg stUniqueInit (forceUnguardedHoist progWithUnknownMut)).heap.lookup 1 =
                   some { rc := 2, hdrMeta := FLG_FLAT, len := 2, dataPtr := 100, elems := [999, 20] } := by
      decide
    rw [hHeap.1, hHeap.2] at hEq
    exact absurd hEq (by decide)

/-- Program that escapes the lineage pointer by storing it to memory as the stored value. -/
def progWithStoreValEscape : ChainProg := {
  initArr    := 0
  paramRegs  := [1, 2]
  body       := [
    .arrSetChecked 3 0 1 2,
    .storeMem 1 3
  ]
  outReg     := 3
  cryptosafe := false
}

/-- Program that uses the lineage pointer as a raw memory store base. -/
def progWithStoreBaseEscape : ChainProg := {
  initArr    := 0
  paramRegs  := [1, 2]
  body       := [
    .arrSetChecked 3 0 1 2,
    .storeMem 3 2
  ]
  outReg     := 3
  cryptosafe := false
}

/-- Negative Control 3: `storeMem` referencing a lineage register (as either value or base)
    is rejected by `safeChain`, and `hoistAcyclicChain` refuses to hoist. -/
theorem neg_ctrl_store_mem_escape_rejected_by_safeChain :
    safeChain (computeLineage [progWithStoreValEscape.initArr] progWithStoreValEscape.body) progWithStoreValEscape.body = false ∧
    (hoistAcyclicChain progWithStoreValEscape).hoisted = false ∧
    safeChain (computeLineage [progWithStoreBaseEscape.initArr] progWithStoreBaseEscape.body) progWithStoreBaseEscape.body = false ∧
    (hoistAcyclicChain progWithStoreBaseEscape).hoisted = false := by
  decide

/-- Negative Control 4: Omitting the RC-element bit (`0x0008`) from the flat non-RC preheader check
    (`(meta & 16392) == 16384`) is unsound.
    On `sampleRcElemHeap` (`rc = 1`, `hdrMeta = 16392`), the real `preheaderCheck` returns
    `uniqFlag = false`, whereas an unsound fast-path call (`evalArrSetHoisted` with `uniqFlag = true`)
    mutates in-place (`p' = 1`, `tookSlow = false`) while `evalArrSetChecked` takes the slow path
    (`p' = 2`, `tookSlow = true`) — proving `evalArrSetChecked ≠ evalArrSetHoisted`! -/
theorem neg_ctrl_missing_flat_non_rc_flag_check :
    (preheaderCheck sampleRcElemHeap 1).uniqFlag = false ∧
    evalArrSetChecked sampleRcElemHeap 1 0 77 ≠
      evalArrSetHoisted sampleRcElemHeap 1 2 100 true 0 77 := by
  decide

/-- Negative Control 5: Omitting the null-pointer check (`p != 0`) is unsound.
    Even on an ill-formed heap with a dummy entry at address `0`, `preheaderCheck` returns
    `uniqFlag = false`. Moreover, on any well-formed heap `HeapWF h`, both `evalArrSetChecked h 0`
    and `evalArrGetChecked h 0` trap, so hoisting without `p != 0` cannot establish a witness. -/
theorem neg_ctrl_missing_null_check :
    (∀ h : Heap, (preheaderCheck h 0).uniqFlag = false) ∧
    (∀ h : Heap, HeapWF h → ∀ idx v,
      evalArrSetChecked h 0 idx v = .trap ∧ evalArrGetChecked h 0 idx = .trap) := by
  constructor
  · intro h
    simp [preheaderCheck, NULL_PTR]
  · intro h hwf idx v
    have _ := hwf.null_unallocated
    constructor
    · simp [evalArrSetChecked, evalArrSetSlowPath, NULL_PTR]
    · simp [evalArrGetChecked, evalArrGetSlowPath, NULL_PTR]

/-- Negative Control 6: Stale `uniqFlag = true` on a shared (`rc = 2`) array (e.g. if
    `emit_jmp_paired` forgets to clear `uniqFlag := false` on a slow-path or non-lineage merge
    edge) causes `arrSetHoisted` to mutate address `1` in-place (returning `1` and clobbering
    the shared array to `[777, 20]`), whereas `arrSetChecked` COW-clones to address `2`
    (leaving `[10, 20]` intact at address `1`). -/
theorem neg_ctrl_stale_uniq_flag_after_slow_path :
    let stStale : MachineState := {
      heap    := sampleSharedHeap
      regs    := mkRegEnv [(0, 1), (1, 0), (2, 777), (10, 2), (11, 100)]
      mem     := emptyMemStore
      uniq    := UniqEnv.set emptyUniqEnv 12 true
      trapped := false
    }
    let stOrig := stepInstr stStale (.arrSetChecked 3 0 1 2)
    let stBad  := stepInstr stStale (.arrSetHoisted 3 0 10 11 12 1 2)
    stOrig.regs 3 = 2 ∧
    stBad.regs 3 = 1 ∧
    stOrig.heap.lookup 1 ≠ stBad.heap.lookup 1 := by
  decide

/-- Valid 3-site mixed chain (`arrSetChecked` -> `arrGetChecked` -> `arrSetChecked`) marked `@cryptosafe`. -/
def progCryptosafe : ChainProg := {
  initArr    := 0
  paramRegs  := [1, 2, 5]
  body       := [
    .arrSetChecked 3 0 1 2,
    .arrGetChecked 4 3 1,
    .arrSetChecked 6 3 5 4
  ]
  outReg     := 6
  cryptosafe := true
}

/-- Negative Control 7: `@cryptosafe` functions MUST NOT be hoisted.
    `hoistAcyclicChain` returns `hoisted = false`, preserves `body` verbatim, and records
    `fnsSkippedCryptosafe = 1` (mirroring `optimize_arr_uniq_fn` line 240 in `ir_opt_arr_uniq.zed`). -/
theorem neg_ctrl_cryptosafe_must_not_hoist :
    (hoistAcyclicChain progCryptosafe).hoisted = false ∧
    (hoistAcyclicChain progCryptosafe).body = progCryptosafe.body ∧
    (hoistAcyclicChain progCryptosafe).stats = {
      chainsHoisted        := 0
      uniqChecksHoisted    := 0
      hdrLoadsHoisted      := 0
      fnsSkippedCryptosafe := 1
    } := by
  decide

/-- Program passing a lineage register at argument slot 1 (instead of slot 0) of `s1_arr_get_checked`. -/
def progRoCallWrongSlot : ChainProg := {
  initArr    := 0
  paramRegs  := [1, 2, 5]
  body       := [
    .arrSetChecked 3 0 1 2,
    .extCall 4 .arrGetChecked [5, 3]
  ]
  outReg     := 3
  cryptosafe := false
}

/-- Negative Control 8: Passing a lineage register in a non-zero argument slot of a whitelisted
    read-only call (`s1_arr_get_checked`) is rejected by `safeChain` (mirroring `a == 0` in
    `safe_loop` in `ir_opt_arr_uniq.zed`). -/
theorem neg_ctrl_ro_call_lineage_in_non_zero_slot_rejected :
    safeChain (computeLineage [progRoCallWrongSlot.initArr] progRoCallWrongSlot.body) progRoCallWrongSlot.body = false ∧
    (hoistAcyclicChain progRoCallWrongSlot).hoisted = false := by
  decide

/-!
===============================================================================
PART 7: KERNEL-CHECKED EXECUTABLE WITNESSES & ZERO-TRUST AUDITS
===============================================================================
-/

/-- Valid 3-site mixed chain (`arrSetChecked` -> `arrGetChecked` -> `arrSetChecked`):
      r0 = initArr (= 1), r1 = idx0 (= 0), r2 = val (= 100), r5 = idx1 (= 1)
      r3 = arrSetChecked r0 r1 r2   -- a[0] := 100 (site 1: set)
      r4 = arrGetChecked r3 r1      -- r4   := a[0] (= 100) (site 2: get)
      r6 = arrSetChecked r3 r5 r4   -- a[1] := r4 (= 100) (site 3: set)
      outReg = r6
    Expected stats: `chainsHoisted = 1`, `uniqChecksHoisted = 2*3 + 1*2 = 8`,
    `hdrLoadsHoisted = 2*4 + 1*3 = 11`, `fnsSkippedCryptosafe = 0`. -/
def sampleMixedChain : ChainProg := {
  initArr    := 0
  paramRegs  := [1, 2, 5]
  body       := [
    .arrSetChecked 3 0 1 2,
    .arrGetChecked 4 3 1,
    .arrSetChecked 6 3 5 4
  ]
  outReg     := 6
  cryptosafe := false
}

/-- Initial state for `sampleMixedChain` on a unique flat non-RC array (`rc = 1`). -/
def stMixedUnique : MachineState := {
  heap    := sampleUniqueHeap
  regs    := mkRegEnv [(0, 1), (1, 0), (2, 100), (5, 1)]
  mem     := emptyMemStore
  uniq    := emptyUniqEnv
  trapped := false
}

/-- Initial state for `sampleMixedChain` on a shared flat non-RC array (`rc = 2`). -/
def stMixedShared : MachineState := {
  heap    := sampleSharedHeap
  regs    := mkRegEnv [(0, 1), (1, 0), (2, 100), (5, 1)]
  mem     := emptyMemStore
  uniq    := emptyUniqEnv
  trapped := false
}

/-- Witness 1 (Fast Path — Unique Flat Non-RC Array):
    `hoistAcyclicChain` hoists all 3 sites (`uniqChecksHoisted = 8`, `hdrLoadsHoisted = 11`),
    and original vs hoisted execution produce the exact same heap (`[100, 100]` in-place at addr 1),
    exact same output register (`1`), and zero traps. -/
theorem witness_mixed_chain_unique_fast_path :
    let hp := hoistAcyclicChain sampleMixedChain
    hp.hoisted = true ∧
    hp.stats = {
      chainsHoisted        := 1
      uniqChecksHoisted    := 8
      hdrLoadsHoisted      := 11
      fnsSkippedCryptosafe := 0
    } ∧
    let stOrig := execChain stMixedUnique sampleMixedChain.body
    let stOpt  := execHoistedProg stMixedUnique hp
    stOrig.heap = stOpt.heap ∧
    stOrig.trapped = false ∧
    stOpt.trapped = false ∧
    stOrig.regs sampleMixedChain.outReg = 1 ∧
    stOpt.regs sampleMixedChain.outReg = 1 ∧
    stOpt.heap.lookup 1 = some { rc := 1, hdrMeta := FLG_FLAT, len := 2, dataPtr := 100, elems := [100, 100] } := by
  decide

/-- Witness 2 (Slow Path Fallback — Shared Array `rc = 2`):
    `preheaderCheck` returns `uniqFlag = false`, so the hoisted chain takes the slow path
    (COW-cloning to address `2`, then mutating the freshly unique clone in-place to `[100, 100]`)
    and matches the original execution bit-for-bit while leaving the shared array at address `1`
    untouched (`[10, 20]`). -/
theorem witness_mixed_chain_shared_slow_path :
    (preheaderCheck sampleSharedHeap 1).uniqFlag = false ∧
    let hp := hoistAcyclicChain sampleMixedChain
    let stOrig := execChain stMixedShared sampleMixedChain.body
    let stOpt  := execHoistedProg stMixedShared hp
    stOrig.heap = stOpt.heap ∧
    stOrig.trapped = false ∧
    stOpt.trapped = false ∧
    stOrig.regs sampleMixedChain.outReg = stOpt.regs sampleMixedChain.outReg ∧
    stOpt.heap.lookup 1 = some { rc := 1, hdrMeta := FLG_FLAT, len := 2, dataPtr := 100, elems := [10, 20] } := by
  decide

/-- Witness 3 (Fail-Closed Rejection on `rcDup`):
    `hoistAcyclicChain` refuses to hoist `progWithRcDup` and records zero hoisted chains. -/
theorem witness_rc_dup_fail_closed :
    let hp := hoistAcyclicChain progWithRcDup
    hp.hoisted = false ∧
    hp.stats.chainsHoisted = 0 ∧
    hp.body = progWithRcDup.body := by
  decide

end ZedVerify.AcyclicArrayUniqueChainSound

/-!
===============================================================================
ZERO-TRUST KERNEL AUDITS (`#guard_msgs in #print axioms`)
===============================================================================
-/

/-- info: 'ZedVerify.AcyclicArrayUniqueChainSound.preheaderCheck_true_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.AcyclicArrayUniqueChainSound.preheaderCheck_true_iff

/-- info: 'ZedVerify.AcyclicArrayUniqueChainSound.safeChain_preserves_uniqueWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.AcyclicArrayUniqueChainSound.safeChain_preserves_uniqueWitness

/-- info: 'ZedVerify.AcyclicArrayUniqueChainSound.hoistBody_bisim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.AcyclicArrayUniqueChainSound.hoistBody_bisim

/-- info: 'ZedVerify.AcyclicArrayUniqueChainSound.acyclic_array_unique_chain_hoist_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.AcyclicArrayUniqueChainSound.acyclic_array_unique_chain_hoist_sound

/-- info: 'ZedVerify.AcyclicArrayUniqueChainSound.loop_carried_preserves_uniqueWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.AcyclicArrayUniqueChainSound.loop_carried_preserves_uniqueWitness

/-- info: 'ZedVerify.AcyclicArrayUniqueChainSound.neg_ctrl_rc_dup_breaks_uniqueness_and_hoist_soundness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.AcyclicArrayUniqueChainSound.neg_ctrl_rc_dup_breaks_uniqueness_and_hoist_soundness

/-- info: 'ZedVerify.AcyclicArrayUniqueChainSound.neg_ctrl_unknown_mutating_call_breaks_hoist_soundness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.AcyclicArrayUniqueChainSound.neg_ctrl_unknown_mutating_call_breaks_hoist_soundness

/-- info: 'ZedVerify.AcyclicArrayUniqueChainSound.witness_mixed_chain_unique_fast_path' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.AcyclicArrayUniqueChainSound.witness_mixed_chain_unique_fast_path
