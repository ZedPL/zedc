/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Closure Devirtualization Through Known-Target PHIs and Single-Def Local Slots
  (Indirect Closure Call Replacement Preserving Call Semantics & Capture Environments)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/DevirtClosurePhiSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/ir_opt_devirt.zed
        (`resolve_target`, `resolve_block_param`, `resolve_slot0_load`,
         `resolve_slot0_preds`, `scan_range_for_slot0`, `base_is_non_escaping`,
         `classify_non_escaping_alloc`, `is_clobber_for_base`, `devirt_run`,
         `DevirtStats`, `@cryptosafe` verbatim skip, `ir_validate` fail-closed gate)
    - zed/selfhost/stage1_driver/lower_closure.zed
        (`s1_box_pair`, `s1_box_pair_rc`, `s1_box_alloc`, slot-0 code pointer and
         slot-1 captured environment layout)

  Standalone (`Init` only), kernel-checked (`--trust=0 -DwarningAsError=true`)
  formal verification covering:

    Part 1 — Values, Closure Boxes, Capture Environments & Byte-Offset Memory Model
      - `Val`, `PairRcMode`, `AllocKind`, `CaptureEnv`, `BoxObj`, `Heap`
      - Exact 8-byte slot-0 overlap predicate (`overlapSlot0 : Int → Bool`) mirroring
        `off > -8 && off < 8` in `is_clobber_for_base`
      - Byte-offset `storeBox` preserving `slot0` on non-overlapping writes (e.g.
        offset 8 capture-env writes) and preserving `slot1` on offset-0 code writes
      - Full heap frame and Perceus RC lemmas (`allocPair`, `allocBox`, `allocEnv`,
        `storeBoxAt`, `wipeBox`, `rcDupBox`, `rcDropBox`)

    Part 2 — Low-ZIR SSA CFG with Local Slots, Block-Param PHIs & Operational Semantics
      - 18-instruction `Instr` set (`symAddrPc32`, `symAddrAbs64`, `select`,
        `storeLocal`, `loadLocal`, `allocEnv`, `boxPair`, `boxAlloc`, `storeBox`,
        `loadBoxSlot0`, `loadBoxSlot1`, `wipeBox`, `rcDup`, `rcDrop`,
        `callIndirect`, `callDirect`, `constInt`, `constBool`)
      - 5-terminator `Term` set (`ret`, `jmp` with parallel PHI moves, `brIf`,
        `tailCallIndirect`, `tailCallDirect`)
      - Observable `CallEvent` recording target symbol, environment argument,
        argument list, tail flag, and live `CaptureEnv` snapshot at call entry
      - Fuel-indexed big-step CFG evaluator (`execFunc`) with determinism and
        direct-vs-indirect call equivalence lemmas

    Part 3 — Known-Target Lattice, Non-Escape Clobber Analysis, PHI & Single-Def Slots
      - Flat `KnownSym` lattice (`bot`, `known f`, `top`) with full semilattice laws
      - Exact `isClobberForBase` mirror and `isClobberForBase_sound` theorem
      - Uniform `IR_BLOCK_PARAM` PHI resolution (`resolvePhiUniform`) with self-edge
        (`src == bp`) skipping and soundness theorem
      - Single-def local slot analysis (`countSlotStores`, `isSingleDefSlot`,
        `singleDefSlot_agrees`)

    Part 4 — Abstract Domain, Transfer Functions & CFG Invariant Preservation
      - `AbsState` tracking `regSym`, `regBox`, `slotSym`, and `nonEsc`
      - `AbsState.concretizes` relational invariant with non-escaping box isolation
      - `transferInstr` and `stepInstr_preserves_concretizes` across all 18 instructions
      - `applyPhiMoves_preserves_concretizes` and `execFunc_preserves_cert` across
        arbitrary conditional joins and loop back-edges

    Part 5 — Devirtualization Pass, `ir_validate` Gate, `@cryptosafe` & Soundness
      - `DevirtStats` accounting with monoid laws and exact site conservation
      - `devirtInstr`, `devirtTerm`, `devirtBlock`, `devirtFunc`
      - Master Theorem `devirtFunc_sound`: exact bit-for-bit equality of execution
        outcomes, return values, capture environments, heap state, and call traces
      - Corollaries for capture-env preservation, `@cryptosafe` verbatim skip,
        `ir_validate` fail-closed behavior, and pass idempotence

    Part 6 — Negative-Control Counterexample Theorems (`¬ ...`)
      - 9 executable counterexamples proving each guard and side-condition is
        strictly necessary

    Part 7 — Kernel-Checked Positive Witnesses (`by decide`) & Kernel Trust Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/DevirtClosurePhiSound.lean
-/

namespace ZedVerify.DevirtClosurePhiSound

/-! ============================================================================
    Part 1: Values, Closure Boxes, Capture Environments & Byte-Offset Memory Model
    ============================================================================ -/

/-- Global function symbol identifier (`IR_SYM_ADDR_PC32` / `IR_SYM_ADDR_ABS64`). -/
abbrev SymId := Nat

/-- SSA virtual register identifier. -/
abbrev VReg := Nat

/-- Local stack/frame slot identifier (for single-def local closure slots). -/
abbrev SlotId := Nat

/-- Basic block identifier within a CFG function. -/
abbrev BlockId := Nat

/-- Heap address for closure boxes and capture environments. -/
abbrev Addr := Nat

/-- Runtime values in the Low-ZIR closure devirtualization model. -/
inductive Val where
  | vInt  (n : Int)
  | vBool (b : Bool)
  | vSym  (f : SymId)
  | vPtr  (a : Addr)
  | vEnv  (e : Addr)
  | vNull
  deriving DecidableEq, Repr

/-- Extracts the capture-environment address when a value is an env pointer. -/
def Val.asEnv? : Val → Option Addr
  | .vEnv e => some e
  | _       => none

/-- Extracts the symbol ID when a value is a code pointer. -/
def Val.asSym? : Val → Option SymId
  | .vSym f => some f
  | _       => none

/-- Extracts the heap address when a value is a pointer. -/
def Val.asPtr? : Val → Option Addr
  | .vPtr a => some a
  | _       => none

/-- Pair RC ownership mode for `s1_box_pair` / `s1_box_pair_rc`. -/
inductive PairRcMode where
  | none   -- `s1_box_pair(cp, ep)`
  | first  -- slot 0 RC-managed
  | second -- `s1_box_pair_rc(cp, ep, 2)` (slot 1 capture env RC-managed)
  | both   -- both slots RC-managed
  deriving DecidableEq, Repr

/-- Classification of closure box allocation sites (mirrors `classify_non_escaping_alloc`). -/
inductive AllocKind where
  | escaping -- `0`: escaping or unknown allocation
  | boxAlloc -- `1`: non-escaping `s1_box_alloc`
  | boxPair  -- `2`: non-escaping `s1_box_pair` / `s1_box_pair_rc`
  deriving DecidableEq, Repr

/-- Encodes `AllocKind` to the integer code used in `ir_opt_devirt.zed`. -/
def AllocKind.toCode : AllocKind → Nat
  | .escaping => 0
  | .boxAlloc => 1
  | .boxPair  => 2

/-- Returns `true` iff the allocation is proven non-escaping (`alloc_kind != 0`). -/
def AllocKind.isNonEscaping : AllocKind → Bool
  | .escaping => false
  | .boxAlloc => true
  | .boxPair  => true

theorem AllocKind.isNonEscaping_iff_code_ne_zero (k : AllocKind) :
    k.isNonEscaping = true ↔ k.toCode ≠ 0 := by
  cases k <;> simp [AllocKind.isNonEscaping, AllocKind.toCode]

/-- Word size in bytes (`DV_K[#word_bytes] = 8`). -/
def wordBytes : Int := 8

/-- Returns `true` iff an 8-byte write at byte offset `off` overlaps slot 0 (`[0..7]`).
    Exact mirror of `off > 0 - DV_K[#word_bytes] && off < DV_K[#word_bytes]` in
    `ir_opt_devirt.zed` (`is_clobber_for_base`). -/
def overlapSlot0 (off : Int) : Bool :=
  decide (off > -wordBytes ∧ off < wordBytes)

theorem overlapSlot0_iff (off : Int) :
    overlapSlot0 off = true ↔ (-7 ≤ off ∧ off ≤ 7) := by
  unfold overlapSlot0 wordBytes
  simp only [decide_eq_true_eq]
  omega

theorem overlapSlot0_false_iff (off : Int) :
    overlapSlot0 off = false ↔ (off ≤ -8 ∨ off ≥ 8) := by
  unfold overlapSlot0 wordBytes
  simp only [decide_eq_false_iff_not]
  omega

theorem overlapSlot0_zero : overlapSlot0 0 = true := by decide

theorem overlapSlot0_eight : overlapSlot0 8 = false := by decide

theorem overlapSlot0_neg_eight : overlapSlot0 (-8) = false := by decide

theorem overlapSlot0_four : overlapSlot0 4 = true := by decide

theorem overlapSlot0_neg_four : overlapSlot0 (-4) = true := by decide

/-- Capture environment heap object holding captured variables and Perceus RC. -/
structure CaptureEnv where
  fields : List Val
  rc     : Nat
  deriving DecidableEq, Repr

/-- Closure box heap object: slot 0 (`[0..7]`) holds code pointer `cp`,
    slot 1 (`[8..15]`) holds capture environment `ep`, plus Perceus RC metadata
    and wipe status (`IR_WIPE`). -/
structure BoxObj where
  slot0  : Val
  slot1  : Val
  rc     : Nat
  rcMode : PairRcMode
  wiped  : Bool
  deriving DecidableEq, Repr

/-- Writes an 8-byte value `v` to a `BoxObj` at byte offset `off`.
    - At `off = 0`, sets `slot0 := v` and preserves `slot1`.
    - At any other overlapping offset (`-7 ≤ off ≤ 7`, `off ≠ 0`), sub-word
      corruption invalidates `slot0 := .vNull`.
    - At `off = 8`, sets `slot1 := v` and preserves `slot0`.
    - At any other non-overlapping offset, preserves both `slot0` and `slot1`. -/
def BoxObj.storeAt (obj : BoxObj) (off : Int) (v : Val) : BoxObj :=
  if off == 0 then
    { obj with slot0 := v, wiped := false }
  else if overlapSlot0 off then
    { obj with slot0 := .vNull }
  else if off == 8 then
    { obj with slot1 := v }
  else
    obj

theorem BoxObj.storeAt_zero_slot0 (obj : BoxObj) (v : Val) :
    (obj.storeAt 0 v).slot0 = v := by
  simp [BoxObj.storeAt]

theorem BoxObj.storeAt_zero_slot1 (obj : BoxObj) (v : Val) :
    (obj.storeAt 0 v).slot1 = obj.slot1 := by
  simp [BoxObj.storeAt]

theorem BoxObj.storeAt_zero_not_wiped (obj : BoxObj) (v : Val) :
    (obj.storeAt 0 v).wiped = false := by
  simp [BoxObj.storeAt]

theorem BoxObj.storeAt_eight_slot0 (obj : BoxObj) (v : Val) :
    (obj.storeAt 8 v).slot0 = obj.slot0 := by
  simp [BoxObj.storeAt, overlapSlot0_eight]

theorem BoxObj.storeAt_eight_slot1 (obj : BoxObj) (v : Val) :
    (obj.storeAt 8 v).slot1 = v := by
  simp [BoxObj.storeAt, overlapSlot0_eight]

theorem BoxObj.storeAt_non_overlap_preserves_slot0 (obj : BoxObj) (off : Int) (v : Val)
    (hno : overlapSlot0 off = false) :
    (obj.storeAt off v).slot0 = obj.slot0 := by
  have hne : (off == 0) = false := by
    have h := (overlapSlot0_false_iff off).mp hno
    simp only [beq_eq_false_iff_ne]
    omega
  unfold BoxObj.storeAt
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hno]
  split <;> rfl

theorem BoxObj.storeAt_non_overlap_preserves_wiped (obj : BoxObj) (off : Int) (v : Val)
    (hno : overlapSlot0 off = false) :
    (obj.storeAt off v).wiped = obj.wiped := by
  have hne : (off == 0) = false := by
    have h := (overlapSlot0_false_iff off).mp hno
    simp only [beq_eq_false_iff_ne]
    omega
  unfold BoxObj.storeAt
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hno]
  split <;> rfl

theorem BoxObj.storeAt_partial_overlap_clobbers_slot0 (obj : BoxObj) (off : Int) (v : Val)
    (hne : off ≠ 0) (hov : overlapSlot0 off = true) :
    (obj.storeAt off v).slot0 = .vNull := by
  have hbeq : (off == 0) = false := by simp [hne]
  simp [BoxObj.storeAt, hbeq, hov]

theorem BoxObj.storeAt_preserves_rc (obj : BoxObj) (off : Int) (v : Val) :
    (obj.storeAt off v).rc = obj.rc := by
  unfold BoxObj.storeAt
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- Heap store separating closure boxes (`boxes`) and capture environments (`envs`). -/
structure Heap where
  boxes : List BoxObj
  envs  : List CaptureEnv
  deriving DecidableEq, Repr

/-- Empty initial heap. -/
def Heap.empty : Heap := { boxes := [], envs := [] }

/-- Reads closure box at address `a`. -/
def Heap.getBox? (h : Heap) (a : Addr) : Option BoxObj :=
  h.boxes[a]?

/-- Reads capture environment at address `e`. -/
def Heap.getEnv? (h : Heap) (e : Addr) : Option CaptureEnv :=
  h.envs[e]?

/-- Allocates a new capture environment with `rc = 1`, returning `(addr, newHeap)`. -/
def Heap.allocEnv (h : Heap) (fields : List Val) : Addr × Heap :=
  (h.envs.length, { h with envs := h.envs ++ [{ fields := fields, rc := 1 }] })

/-- Allocates a new closure pair box (`s1_box_pair` / `s1_box_pair_rc`) with `rc = 1`. -/
def Heap.allocPair (h : Heap) (cp ep : Val) (mode : PairRcMode) : Addr × Heap :=
  (h.boxes.length, { h with boxes := h.boxes ++ [{ slot0 := cp, slot1 := ep, rc := 1, rcMode := mode, wiped := false }] })

/-- Allocates an uninitialized closure box (`s1_box_alloc`) with `rc = 1`. -/
def Heap.allocBox (h : Heap) : Addr × Heap :=
  (h.boxes.length, { h with boxes := h.boxes ++ [{ slot0 := .vNull, slot1 := .vNull, rc := 1, rcMode := .none, wiped := false }] })

/-- Loads slot 0 (code pointer) from live, non-wiped box at `a`. -/
def Heap.loadBoxSlot0 (h : Heap) (a : Addr) : Option Val :=
  match h.boxes[a]? with
  | some obj => if obj.rc > 0 && !obj.wiped then some obj.slot0 else none
  | none     => none

/-- Loads slot 1 (capture environment) from live, non-wiped box at `a`. -/
def Heap.loadBoxSlot1 (h : Heap) (a : Addr) : Option Val :=
  match h.boxes[a]? with
  | some obj => if obj.rc > 0 && !obj.wiped then some obj.slot1 else none
  | none     => none

/-- Stores `v` at byte offset `off` inside live box `a`. -/
def Heap.storeBoxAt (h : Heap) (a : Addr) (off : Int) (v : Val) : Option Heap :=
  match h.boxes[a]? with
  | some obj =>
      if obj.rc > 0 then
        some { h with boxes := h.boxes.set a (obj.storeAt off v) }
      else
        none
  | none => none

/-- Wipes box `a` (`IR_WIPE`), clearing both slots and setting `wiped := true`. -/
def Heap.wipeBox (h : Heap) (a : Addr) : Option Heap :=
  match h.boxes[a]? with
  | some obj =>
      if obj.rc > 0 then
        some { h with boxes := h.boxes.set a { obj with slot0 := .vNull, slot1 := .vNull, wiped := true } }
      else
        none
  | none => none

/-- Increments Perceus reference count of box `a` (`s1_rc_dup`). -/
def Heap.rcDupBox (h : Heap) (a : Addr) : Option Heap :=
  match h.boxes[a]? with
  | some obj =>
      if obj.rc > 0 then
        some { h with boxes := h.boxes.set a { obj with rc := obj.rc + 1 } }
      else
        none
  | none => none

/-- Decrements Perceus reference count of capture environment `e`. -/
def Heap.rcDropEnv (h : Heap) (e : Addr) : Heap :=
  match h.envs[e]? with
  | some env =>
      if env.rc > 0 then
        { h with envs := h.envs.set e { env with rc := env.rc - 1 } }
      else
        h
  | none => h

/-- Decrements Perceus reference count of box `a` (`s1_rc_drop`), cascading a drop
    to the captured environment in `slot1` when `rc = 1` and `rcMode` is `.second` or `.both`. -/
def Heap.rcDropBox (h : Heap) (a : Addr) : Option Heap :=
  match h.boxes[a]? with
  | some obj =>
      if obj.rc > 0 then
        let h1 : Heap := { h with boxes := h.boxes.set a { obj with rc := obj.rc - 1 } }
        if obj.rc == 1 then
          match obj.rcMode, obj.slot1 with
          | .second, .vEnv e => some (h1.rcDropEnv e)
          | .both,   .vEnv e => some (h1.rcDropEnv e)
          | _,       _       => some h1
        else
          some h1
      else
        none
  | none => none

-- Heap Frame & Algebraic Lemmas

theorem Heap.allocEnv_preserves_boxes (h : Heap) (fields : List Val) :
    (h.allocEnv fields).2.boxes = h.boxes := rfl

theorem Heap.allocEnv_getEnv_new (h : Heap) (fields : List Val) :
    (h.allocEnv fields).2.getEnv? (h.allocEnv fields).1 = some { fields := fields, rc := 1 } := by
  simp [Heap.allocEnv, Heap.getEnv?]

theorem Heap.allocEnv_getEnv_old (h : Heap) (fields : List Val) (e : Addr)
    (hlt : e < h.envs.length) :
    (h.allocEnv fields).2.getEnv? e = h.getEnv? e := by
  simp [Heap.allocEnv, Heap.getEnv?, List.getElem?_append_left hlt]

theorem Heap.allocPair_preserves_envs (h : Heap) (cp ep : Val) (mode : PairRcMode) :
    (h.allocPair cp ep mode).2.envs = h.envs := rfl

theorem Heap.allocPair_getBox_new (h : Heap) (cp ep : Val) (mode : PairRcMode) :
    (h.allocPair cp ep mode).2.getBox? (h.allocPair cp ep mode).1 =
      some { slot0 := cp, slot1 := ep, rc := 1, rcMode := mode, wiped := false } := by
  simp [Heap.allocPair, Heap.getBox?]

theorem Heap.allocPair_loadSlot0_new (h : Heap) (cp ep : Val) (mode : PairRcMode) :
    (h.allocPair cp ep mode).2.loadBoxSlot0 (h.allocPair cp ep mode).1 = some cp := by
  simp [Heap.allocPair, Heap.loadBoxSlot0]

theorem Heap.allocPair_loadSlot1_new (h : Heap) (cp ep : Val) (mode : PairRcMode) :
    (h.allocPair cp ep mode).2.loadBoxSlot1 (h.allocPair cp ep mode).1 = some ep := by
  simp [Heap.allocPair, Heap.loadBoxSlot1]

theorem Heap.allocPair_preserves_old_box (h : Heap) (cp ep : Val) (mode : PairRcMode)
    (a : Addr) (hlt : a < h.boxes.length) :
    (h.allocPair cp ep mode).2.getBox? a = h.getBox? a := by
  simp [Heap.allocPair, Heap.getBox?, List.getElem?_append_left hlt]

theorem Heap.allocPair_preserves_old_loadSlot0 (h : Heap) (cp ep : Val) (mode : PairRcMode)
    (a : Addr) (hlt : a < h.boxes.length) :
    (h.allocPair cp ep mode).2.loadBoxSlot0 a = h.loadBoxSlot0 a := by
  unfold Heap.loadBoxSlot0
  have hget := Heap.allocPair_preserves_old_box h cp ep mode a hlt
  unfold Heap.getBox? at hget
  rw [hget]

theorem Heap.allocBox_preserves_envs (h : Heap) :
    (h.allocBox).2.envs = h.envs := rfl

theorem Heap.allocBox_preserves_old_box (h : Heap) (a : Addr) (hlt : a < h.boxes.length) :
    (h.allocBox).2.getBox? a = h.getBox? a := by
  simp [Heap.allocBox, Heap.getBox?, List.getElem?_append_left hlt]

theorem Heap.allocBox_preserves_old_loadSlot0 (h : Heap) (a : Addr) (hlt : a < h.boxes.length) :
    (h.allocBox).2.loadBoxSlot0 a = h.loadBoxSlot0 a := by
  unfold Heap.loadBoxSlot0
  have hget := Heap.allocBox_preserves_old_box h a hlt
  unfold Heap.getBox? at hget
  rw [hget]

theorem Heap.storeBoxAt_preserves_envs (h h' : Heap) (a : Addr) (off : Int) (v : Val)
    (hres : h.storeBoxAt a off v = some h') :
    h'.envs = h.envs := by
  unfold Heap.storeBoxAt at hres
  cases hget : h.boxes[a]? with
  | none => simp [hget] at hres
  | some obj =>
      simp only [hget] at hres
      split at hres
      · cases hres; rfl
      · simp at hres

theorem Heap.storeBoxAt_preserves_boxes_len (h h' : Heap) (a : Addr) (off : Int) (v : Val)
    (hres : h.storeBoxAt a off v = some h') :
    h'.boxes.length = h.boxes.length := by
  unfold Heap.storeBoxAt at hres
  cases hget : h.boxes[a]? with
  | none => simp [hget] at hres
  | some obj =>
      simp only [hget] at hres
      split at hres
      · cases hres; simp
      · simp at hres

theorem Heap.storeBoxAt_other_box (h h' : Heap) (a a' : Addr) (off : Int) (v : Val)
    (hne : a' ≠ a) (hres : h.storeBoxAt a off v = some h') :
    h'.getBox? a' = h.getBox? a' := by
  unfold Heap.storeBoxAt at hres
  cases hget : h.boxes[a]? with
  | none => simp [hget] at hres
  | some obj =>
      simp only [hget] at hres
      split at hres
      · cases hres
        simp [Heap.getBox?, List.getElem?_set_ne (Ne.symm hne)]
      · simp at hres

theorem Heap.storeBoxAt_other_loadSlot0 (h h' : Heap) (a a' : Addr) (off : Int) (v : Val)
    (hne : a' ≠ a) (hres : h.storeBoxAt a off v = some h') :
    h'.loadBoxSlot0 a' = h.loadBoxSlot0 a' := by
  unfold Heap.loadBoxSlot0
  have hget := Heap.storeBoxAt_other_box h h' a a' off v hne hres
  unfold Heap.getBox? at hget
  rw [hget]

theorem Heap.storeBoxAt_zero_sets_slot0 (h h' : Heap) (a : Addr) (v : Val)
    (hres : h.storeBoxAt a 0 v = some h') :
    h'.loadBoxSlot0 a = some v := by
  unfold Heap.storeBoxAt at hres
  cases hget : h.boxes[a]? with
  | none => simp [hget] at hres
  | some obj =>
      have hlt : a < h.boxes.length := (List.getElem?_eq_some_iff.mp hget).1
      simp only [hget] at hres
      split at hres
      · rename_i hrc
        cases hres
        simp [Heap.loadBoxSlot0, List.getElem?_set_self hlt, BoxObj.storeAt, hrc]
      · simp at hres

theorem Heap.storeBoxAt_non_overlap_preserves_slot0 (h h' : Heap) (a : Addr) (off : Int) (v : Val)
    (hno : overlapSlot0 off = false) (hres : h.storeBoxAt a off v = some h') :
    h'.loadBoxSlot0 a = h.loadBoxSlot0 a := by
  unfold Heap.storeBoxAt at hres
  cases hget : h.boxes[a]? with
  | none => simp [hget] at hres
  | some obj =>
      have hlt : a < h.boxes.length := (List.getElem?_eq_some_iff.mp hget).1
      simp only [hget] at hres
      split at hres
      · rename_i hrc
        cases hres
        unfold Heap.loadBoxSlot0
        rw [List.getElem?_set_self hlt, hget]
        simp [BoxObj.storeAt_non_overlap_preserves_slot0 obj off v hno,
              BoxObj.storeAt_non_overlap_preserves_wiped obj off v hno,
              BoxObj.storeAt_preserves_rc obj off v]
      · simp at hres

theorem Heap.wipeBox_other_loadSlot0 (h h' : Heap) (a a' : Addr)
    (hne : a' ≠ a) (hres : h.wipeBox a = some h') :
    h'.loadBoxSlot0 a' = h.loadBoxSlot0 a' := by
  unfold Heap.wipeBox at hres
  cases hget : h.boxes[a]? with
  | none => simp [hget] at hres
  | some obj =>
      simp only [hget] at hres
      split at hres
      · cases hres
        unfold Heap.loadBoxSlot0
        rw [List.getElem?_set_ne (Ne.symm hne)]
      · simp at hres

theorem Heap.wipeBox_same_loadSlot0_none (h h' : Heap) (a : Addr)
    (hres : h.wipeBox a = some h') :
    h'.loadBoxSlot0 a = none := by
  unfold Heap.wipeBox at hres
  cases hget : h.boxes[a]? with
  | none => simp [hget] at hres
  | some obj =>
      have hlt : a < h.boxes.length := (List.getElem?_eq_some_iff.mp hget).1
      simp only [hget] at hres
      split at hres
      · cases hres
        simp [Heap.loadBoxSlot0, List.getElem?_set_self hlt]
      · simp at hres

theorem Heap.rcDupBox_preserves_loadSlot0 (h h' : Heap) (a a' : Addr)
    (hres : h.rcDupBox a = some h') :
    h'.loadBoxSlot0 a' = h.loadBoxSlot0 a' := by
  unfold Heap.rcDupBox at hres
  cases hget : h.boxes[a]? with
  | none => simp [hget] at hres
  | some obj =>
      have hlt : a < h.boxes.length := (List.getElem?_eq_some_iff.mp hget).1
      simp only [hget] at hres
      split at hres
      · rename_i hrc
        cases hres
        unfold Heap.loadBoxSlot0
        by_cases heq : a' = a
        · subst heq
          rw [List.getElem?_set_self hlt, hget]
          simp [hrc]
        · rw [List.getElem?_set_ne (Ne.symm heq)]
      · simp at hres

theorem Heap.rcDupBox_preserves_envs (h h' : Heap) (a : Addr)
    (hres : h.rcDupBox a = some h') :
    h'.envs = h.envs := by
  unfold Heap.rcDupBox at hres
  cases hget : h.boxes[a]? with
  | none => simp [hget] at hres
  | some obj =>
      simp only [hget] at hres
      split at hres
      · cases hres; rfl
      · simp at hres

theorem Heap.rcDropEnv_preserves_boxes (h : Heap) (e : Addr) :
    (h.rcDropEnv e).boxes = h.boxes := by
  unfold Heap.rcDropEnv
  cases h.envs[e]? with
  | none => rfl
  | some env =>
      dsimp only
      split <;> rfl

theorem Heap.rcDropBox_other_loadSlot0 (h h' : Heap) (a a' : Addr)
    (hne : a' ≠ a) (hres : h.rcDropBox a = some h') :
    h'.loadBoxSlot0 a' = h.loadBoxSlot0 a' := by
  unfold Heap.rcDropBox at hres
  cases hget : h.boxes[a]? with
  | none => simp [hget] at hres
  | some obj =>
      simp only [hget] at hres
      split at hres
      · split at hres
        · cases hmode : obj.rcMode <;> cases hslot : obj.slot1 <;>
            simp [hmode, hslot] at hres <;>
            (cases hres; unfold Heap.loadBoxSlot0;
             try rw [Heap.rcDropEnv_preserves_boxes];
             simp [List.getElem?_set_ne (Ne.symm hne)])
        · cases hres
          unfold Heap.loadBoxSlot0
          rw [List.getElem?_set_ne (Ne.symm hne)]
      · simp at hres

theorem Heap.rcDropBox_preserves_loadSlot0_gt_one (h h' : Heap) (a : Addr)
    (obj : BoxObj) (hget : h.boxes[a]? = some obj) (hgt : obj.rc > 1)
    (hres : h.rcDropBox a = some h') :
    h'.loadBoxSlot0 a = h.loadBoxSlot0 a := by
  have hlt : a < h.boxes.length := (List.getElem?_eq_some_iff.mp hget).1
  have hne1 : (obj.rc == 1) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  have hpos : obj.rc > 0 := by omega
  have hpos' : obj.rc - 1 > 0 := by omega
  unfold Heap.rcDropBox at hres
  simp only [hget, hpos, ↓reduceIte, hne1, Bool.false_eq_true] at hres
  cases hres
  unfold Heap.loadBoxSlot0
  rw [List.getElem?_set_self hlt, hget]
  simp [hpos, hpos']

/-! ============================================================================
    Part 2: Low-ZIR SSA CFG with Local Slots, Block-Param PHIs & Semantics
    ============================================================================ -/

/-- Register file mapping SSA virtual registers to runtime values. -/
abbrev RegFile := List Val

/-- Local stack/frame slot file mapping local slot IDs to runtime values. -/
abbrev SlotFile := List Val

/-- Reads register `r`, defaulting to `.vNull`. -/
def RegFile.get (rf : RegFile) (r : VReg) : Val :=
  rf.getD r .vNull

/-- Writes `v` to register `r`, zero-extending with `.vNull` if needed. -/
def RegFile.set (rf : RegFile) (r : VReg) (v : Val) : RegFile :=
  if r < rf.length then
    List.set rf r v
  else
    rf ++ List.replicate (r - rf.length) .vNull ++ [v]

theorem RegFile.get_set_same (rf : RegFile) (r : VReg) (v : Val) :
    RegFile.get (RegFile.set rf r v) r = v := by
  unfold RegFile.set
  split
  · rename_i hlt
    simp [RegFile.get, List.getD_eq_getElem?_getD, hlt]
  · rename_i hge
    have hle : rf.length ≤ r := Nat.le_of_not_lt hge
    have hlen : (rf ++ List.replicate (r - rf.length) Val.vNull).length = r := by
      simp [List.length_append, List.length_replicate]
      omega
    simp only [RegFile.get, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), hlen]
    simp

theorem RegFile.get_set_other (rf : RegFile) (r r' : VReg) (v : Val) (hne : r' ≠ r) :
    RegFile.get (RegFile.set rf r v) r' = RegFile.get rf r' := by
  unfold RegFile.set
  split
  · simp [RegFile.get, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]
  · rename_i hge
    have hle : rf.length ≤ r := Nat.le_of_not_lt hge
    have hlen : (rf ++ List.replicate (r - rf.length) Val.vNull).length = r := by
      simp [List.length_append, List.length_replicate]
      exact Nat.add_sub_of_le hle
    simp only [RegFile.get, List.getD_eq_getElem?_getD]
    by_cases hlt1 : r' < rf.length
    · have hlt2 : r' < (rf ++ List.replicate (r - rf.length) Val.vNull).length := by
        rw [hlen]; exact Nat.lt_of_lt_of_le hlt1 hle
      rw [List.getElem?_append_left hlt2, List.getElem?_append_left hlt1]
    · have hge1 : rf.length ≤ r' := Nat.le_of_not_lt hlt1
      rw [List.getElem?_eq_none hge1]
      by_cases hlt2 : r' < r
      · have hlt2' : r' < (rf ++ List.replicate (r - rf.length) Val.vNull).length := by
          rw [hlen]; exact hlt2
        rw [List.getElem?_append_left hlt2']
        rw [List.getElem?_append_right hge1]
        have hlt3 : r' - rf.length < r - rf.length := Nat.sub_lt_sub_right hge1 hlt2
        simp [hlt3]
      · have hge_r : r ≤ r' := Nat.le_of_not_lt hlt2
        have hgt : r < r' := Nat.lt_of_le_of_ne hge_r (Ne.symm hne)
        have hge2 : (rf ++ List.replicate (r - rf.length) Val.vNull).length ≤ r' := by
          rw [hlen]; exact hge_r
        rw [List.getElem?_append_right hge2, hlen]
        have hge3 : ([v] : List Val).length ≤ r' - r := by
          simp only [List.length_singleton]
          exact Nat.sub_pos_of_lt hgt
        rw [List.getElem?_eq_none hge3]

/-- Reads local slot `s`, defaulting to `.vNull`. -/
def SlotFile.get (sf : SlotFile) (s : SlotId) : Val :=
  sf.getD s .vNull

/-- Writes `v` to local slot `s`, extending with `.vNull` if needed. -/
def SlotFile.set (sf : SlotFile) (s : SlotId) (v : Val) : SlotFile :=
  if s < sf.length then
    List.set sf s v
  else
    sf ++ List.replicate (s - sf.length) .vNull ++ [v]

theorem SlotFile.get_set_same (sf : SlotFile) (s : SlotId) (v : Val) :
    SlotFile.get (SlotFile.set sf s v) s = v :=
  RegFile.get_set_same sf s v

theorem SlotFile.get_set_other (sf : SlotFile) (s s' : SlotId) (v : Val) (hne : s' ≠ s) :
    SlotFile.get (SlotFile.set sf s v) s' = SlotFile.get sf s' :=
  RegFile.get_set_other sf s s' v hne

/-- Observable call event recorded on every direct or indirect call and tail-call.
    Explicitly snapshots the capture environment (`envSnapshot`) when `envArg` is
    a heap pointer, proving capture-environment preservation is observable. -/
structure CallEvent where
  target      : SymId
  envArg      : Val
  args        : List Val
  isTail      : Bool
  envSnapshot : Option CaptureEnv
  deriving DecidableEq, Repr

/-- Execution state of a Low-ZIR function. -/
structure State where
  regs  : RegFile
  slots : SlotFile
  heap  : Heap
  trace : List CallEvent
  deriving DecidableEq, Repr

/-- Runtime trap reasons for fail-closed operational semantics. -/
inductive TrapReason where
  | badCallTarget
  | badBoxPtr
  | wipedOrDeadBox
  | badCond
  | badBlock
  | outOfFuel
  deriving DecidableEq, Repr

/-- Outcome of executing a Low-ZIR function. -/
inductive ExecResult where
  | ok   (retVal : Val) (finalState : State)
  | trap (reason : TrapReason)
  deriving DecidableEq, Repr

/-- Low-ZIR instructions modeled for closure devirtualization through PHIs and local slots. -/
inductive Instr where
  | constInt     (dst : VReg) (n : Int)
  | constBool    (dst : VReg) (b : Bool)
  | symAddrPc32  (dst : VReg) (sym : SymId)
  | symAddrAbs64 (dst : VReg) (sym : SymId)
  | select       (dst cond tVal fVal : VReg)
  | storeLocal   (slot : SlotId) (val : VReg)
  | loadLocal    (dst : VReg) (slot : SlotId)
  | allocEnv     (dst : VReg) (captures : List VReg)
  | boxPair      (dst cp ep : VReg) (mode : PairRcMode)
  | boxAlloc     (dst : VReg)
  | storeBox     (base val : VReg) (off : Int)
  | loadBoxSlot0 (dst base : VReg)
  | loadBoxSlot1 (dst base : VReg)
  | wipeBox      (base : VReg)
  | rcDup        (base : VReg)
  | rcDrop       (base : VReg)
  | callIndirect (dst fnReg envReg : VReg) (args : List VReg)
  | callDirect   (dst : VReg) (sym : SymId) (envReg : VReg) (args : List VReg)
  deriving DecidableEq, Repr

/-- Block terminators including `IR_JMP` parallel PHI moves and indirect/direct tail calls. -/
inductive Term where
  | ret              (val : VReg)
  | jmp              (target : BlockId) (phiMoves : List (VReg × VReg))
  | brIf             (cond : VReg) (thenBlk elseBlk : BlockId)
  | tailCallIndirect (fnReg envReg : VReg) (args : List VReg)
  | tailCallDirect   (sym : SymId) (envReg : VReg) (args : List VReg)
  deriving DecidableEq, Repr

/-- Basic block in a Low-ZIR CFG. -/
structure BasicBlock where
  params : List VReg
  body   : List Instr
  term   : Term
  deriving DecidableEq, Repr

/-- Low-ZIR function with `@cryptosafe` flag and CFG basic blocks. -/
structure CfgFunc where
  cryptosafe : Bool
  entry      : BlockId
  blocks     : List BasicBlock
  deriving DecidableEq, Repr

/-- Abstract callee semantics table: maps `(sym, envArg, args, heap)` to `(retVal, newHeap)`. -/
abbrev CalleeTable := SymId → Val → List Val → Heap → Val × Heap

/-- Snapshot of capture environment if `envArg` is a heap pointer. -/
def snapshotEnv (h : Heap) (envArg : Val) : Option CaptureEnv :=
  match envArg with
  | .vEnv e => h.getEnv? e
  | _       => none

/-- Parallel-copy PHI semantics for `IR_JMP`: reads every `src` from the pre-jump
    register file `origRf`, then writes `(dst, origRf.get src)` into `accRf`. -/
def applyPhiMovesAux (origRf : RegFile) : List (VReg × VReg) → RegFile → RegFile
  | [], accRf => accRf
  | (dst, src) :: rest, accRf =>
      applyPhiMovesAux origRf rest (RegFile.set accRf dst (RegFile.get origRf src))

def applyPhiMoves (rf : RegFile) (moves : List (VReg × VReg)) : RegFile :=
  applyPhiMovesAux rf moves rf

theorem applyPhiMovesAux_get_not_mem (origRf accRf : RegFile)
    (moves : List (VReg × VReg)) (r : VReg)
    (hnot : ∀ p ∈ moves, p.1 ≠ r) :
    RegFile.get (applyPhiMovesAux origRf moves accRf) r = RegFile.get accRf r := by
  induction moves generalizing accRf with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨dst, src⟩
      have hne : dst ≠ r := hnot (dst, src) (List.Mem.head tl)
      have htl : ∀ p ∈ tl, p.1 ≠ r := fun p hp => hnot p (List.Mem.tail _ hp)
      simp only [applyPhiMovesAux]
      rw [ih _ htl]
      exact RegFile.get_set_other accRf dst r (RegFile.get origRf src) (Ne.symm hne)

theorem applyPhiMoves_get_not_mem (rf : RegFile) (moves : List (VReg × VReg)) (r : VReg)
    (hnot : ∀ p ∈ moves, p.1 ≠ r) :
    RegFile.get (applyPhiMoves rf moves) r = RegFile.get rf r :=
  applyPhiMovesAux_get_not_mem rf rf moves r hnot

/-- Single-instruction operational semantics. -/
def stepInstr (ct : CalleeTable) (st : State) : Instr → Except TrapReason State
  | .constInt dst n =>
      .ok { st with regs := RegFile.set st.regs dst (.vInt n) }
  | .constBool dst b =>
      .ok { st with regs := RegFile.set st.regs dst (.vBool b) }
  | .symAddrPc32 dst sym =>
      .ok { st with regs := RegFile.set st.regs dst (.vSym sym) }
  | .symAddrAbs64 dst sym =>
      .ok { st with regs := RegFile.set st.regs dst (.vSym sym) }
  | .select dst cond tVal fVal =>
      match RegFile.get st.regs cond with
      | .vBool true  => .ok { st with regs := RegFile.set st.regs dst (RegFile.get st.regs tVal) }
      | .vBool false => .ok { st with regs := RegFile.set st.regs dst (RegFile.get st.regs fVal) }
      | _            => .error .badCond
  | .storeLocal slot val =>
      .ok { st with slots := SlotFile.set st.slots slot (RegFile.get st.regs val) }
  | .loadLocal dst slot =>
      .ok { st with regs := RegFile.set st.regs dst (SlotFile.get st.slots slot) }
  | .allocEnv dst captures =>
      let capVals := captures.map (RegFile.get st.regs)
      let (addr, h') := st.heap.allocEnv capVals
      .ok { st with regs := RegFile.set st.regs dst (.vEnv addr), heap := h' }
  | .boxPair dst cp ep mode =>
      let (addr, h') := st.heap.allocPair (RegFile.get st.regs cp) (RegFile.get st.regs ep) mode
      .ok { st with regs := RegFile.set st.regs dst (.vPtr addr), heap := h' }
  | .boxAlloc dst =>
      let (addr, h') := st.heap.allocBox
      .ok { st with regs := RegFile.set st.regs dst (.vPtr addr), heap := h' }
  | .storeBox base val off =>
      match RegFile.get st.regs base with
      | .vPtr a =>
          match st.heap.storeBoxAt a off (RegFile.get st.regs val) with
          | some h' => .ok { st with heap := h' }
          | none    => .error .wipedOrDeadBox
      | _ => .error .badBoxPtr
  | .loadBoxSlot0 dst base =>
      match RegFile.get st.regs base with
      | .vPtr a =>
          match st.heap.loadBoxSlot0 a with
          | some v => .ok { st with regs := RegFile.set st.regs dst v }
          | none   => .error .wipedOrDeadBox
      | _ => .error .badBoxPtr
  | .loadBoxSlot1 dst base =>
      match RegFile.get st.regs base with
      | .vPtr a =>
          match st.heap.loadBoxSlot1 a with
          | some v => .ok { st with regs := RegFile.set st.regs dst v }
          | none   => .error .wipedOrDeadBox
      | _ => .error .badBoxPtr
  | .wipeBox base =>
      match RegFile.get st.regs base with
      | .vPtr a =>
          match st.heap.wipeBox a with
          | some h' => .ok { st with heap := h' }
          | none    => .error .wipedOrDeadBox
      | _ => .error .badBoxPtr
  | .rcDup base =>
      match RegFile.get st.regs base with
      | .vPtr a =>
          match st.heap.rcDupBox a with
          | some h' => .ok { st with heap := h' }
          | none    => .error .wipedOrDeadBox
      | _ => .error .badBoxPtr
  | .rcDrop base =>
      match RegFile.get st.regs base with
      | .vPtr a =>
          match st.heap.rcDropBox a with
          | some h' => .ok { st with heap := h' }
          | none    => .error .wipedOrDeadBox
      | _ => .error .badBoxPtr
  | .callIndirect dst fnReg envReg args =>
      match RegFile.get st.regs fnReg with
      | .vSym sym =>
          let envVal := RegFile.get st.regs envReg
          let argVals := args.map (RegFile.get st.regs)
          let ev : CallEvent := {
            target      := sym,
            envArg      := envVal,
            args        := argVals,
            isTail      := false,
            envSnapshot := snapshotEnv st.heap envVal
          }
          let (retV, h') := ct sym envVal argVals st.heap
          .ok { st with
                regs  := RegFile.set st.regs dst retV,
                heap  := h',
                trace := st.trace ++ [ev] }
      | _ => .error .badCallTarget
  | .callDirect dst sym envReg args =>
      let envVal := RegFile.get st.regs envReg
      let argVals := args.map (RegFile.get st.regs)
      let ev : CallEvent := {
        target      := sym,
        envArg      := envVal,
        args        := argVals,
        isTail      := false,
        envSnapshot := snapshotEnv st.heap envVal
      }
      let (retV, h') := ct sym envVal argVals st.heap
      .ok { st with
            regs  := RegFile.set st.regs dst retV,
            heap  := h',
            trace := st.trace ++ [ev] }

/-- Executes a sequence of instructions in a basic block. -/
def execInstrs (ct : CalleeTable) (st : State) : List Instr → Except TrapReason State
  | [] => .ok st
  | ins :: rest =>
      match stepInstr ct st ins with
      | .ok st'  => execInstrs ct st' rest
      | .error e => .error e

/-- Terminator step result: either returns a final outcome or branches to a next block. -/
inductive TermStep where
  | done (res : ExecResult)
  | next (blk : BlockId) (st : State)
  deriving DecidableEq, Repr

/-- Evaluates a basic block terminator. -/
def stepTerm (ct : CalleeTable) (st : State) : Term → TermStep
  | .ret val =>
      .done (.ok (RegFile.get st.regs val) st)
  | .jmp target phiMoves =>
      .next target { st with regs := applyPhiMoves st.regs phiMoves }
  | .brIf cond thenBlk elseBlk =>
      match RegFile.get st.regs cond with
      | .vBool true  => .next thenBlk st
      | .vBool false => .next elseBlk st
      | _            => .done (.trap .badCond)
  | .tailCallIndirect fnReg envReg args =>
      match RegFile.get st.regs fnReg with
      | .vSym sym =>
          let envVal := RegFile.get st.regs envReg
          let argVals := args.map (RegFile.get st.regs)
          let ev : CallEvent := {
            target      := sym,
            envArg      := envVal,
            args        := argVals,
            isTail      := true,
            envSnapshot := snapshotEnv st.heap envVal
          }
          let (retV, h') := ct sym envVal argVals st.heap
          .done (.ok retV { st with heap := h', trace := st.trace ++ [ev] })
      | _ => .done (.trap .badCallTarget)
  | .tailCallDirect sym envReg args =>
      let envVal := RegFile.get st.regs envReg
      let argVals := args.map (RegFile.get st.regs)
      let ev : CallEvent := {
        target      := sym,
        envArg      := envVal,
        args        := argVals,
        isTail      := true,
        envSnapshot := snapshotEnv st.heap envVal
      }
      let (retV, h') := ct sym envVal argVals st.heap
      .done (.ok retV { st with heap := h', trace := st.trace ++ [ev] })

/-- Fuel-indexed big-step CFG execution starting at block `curBlk`. -/
def execCfg (ct : CalleeTable) (fn : CfgFunc) : Nat → BlockId → State → ExecResult
  | 0, _, _ => .trap .outOfFuel
  | fuel + 1, curBlk, st =>
      match fn.blocks[curBlk]? with
      | none => .trap .badBlock
      | some blk =>
          match execInstrs ct st blk.body with
          | .error e => .trap e
          | .ok st1 =>
              match stepTerm ct st1 blk.term with
              | .done res       => res
              | .next nxt st2   => execCfg ct fn fuel nxt st2

/-- Runs `fn` from its entry block with the given fuel and initial state. -/
def execFunc (ct : CalleeTable) (fn : CfgFunc) (fuel : Nat) (st : State) : ExecResult :=
  execCfg ct fn fuel fn.entry st

-- Fundamental Direct-vs-Indirect Call Equivalence Lemmas

theorem stepInstr_callIndirect_eq_callDirect (ct : CalleeTable) (st : State)
    (dst fnReg envReg : VReg) (args : List VReg) (sym : SymId)
    (hfn : RegFile.get st.regs fnReg = .vSym sym) :
    stepInstr ct st (.callIndirect dst fnReg envReg args) =
      stepInstr ct st (.callDirect dst sym envReg args) := by
  simp [stepInstr, hfn]

theorem stepTerm_tailCallIndirect_eq_tailCallDirect (ct : CalleeTable) (st : State)
    (fnReg envReg : VReg) (args : List VReg) (sym : SymId)
    (hfn : RegFile.get st.regs fnReg = .vSym sym) :
    stepTerm ct st (.tailCallIndirect fnReg envReg args) =
      stepTerm ct st (.tailCallDirect sym envReg args) := by
  simp [stepTerm, hfn]

theorem stepInstr_callDirect_records_exact_env (ct : CalleeTable) (st : State)
    (dst : VReg) (sym : SymId) (envReg : VReg) (args : List VReg)
    (e : Addr) (env : CaptureEnv)
    (henvReg : RegFile.get st.regs envReg = .vEnv e)
    (henv : st.heap.getEnv? e = some env) :
    ∃ st', stepInstr ct st (.callDirect dst sym envReg args) = .ok st' ∧
      st'.trace = st.trace ++ [{
        target      := sym,
        envArg      := .vEnv e,
        args        := args.map (RegFile.get st.regs),
        isTail      := false,
        envSnapshot := some env
      }] := by
  refine ⟨_, rfl, ?_⟩
  simp [snapshotEnv, henvReg, henv]

/-! ============================================================================
    Part 3: Known-Target Lattice, Non-Escape Clobber Analysis, PHIs & Local Slots
    ============================================================================ -/

/-- Flat semilattice of statically known function-pointer targets. -/
inductive KnownSym where
  | bot
  | known (sym : SymId)
  | top
  deriving DecidableEq, Repr

/-- Lattice join on `KnownSym`: two `known` targets merge iff they are equal. -/
def KnownSym.join : KnownSym → KnownSym → KnownSym
  | .bot, x => x
  | x, .bot => x
  | .known f1, .known f2 => if f1 == f2 then .known f1 else .top
  | .top, _ => .top
  | _, .top => .top

/-- Lattice order on `KnownSym` (`a ⊑ b`). -/
def KnownSym.le : KnownSym → KnownSym → Bool
  | .bot, _ => true
  | .known f1, .known f2 => f1 == f2
  | .known _, .top => true
  | .top, .top => true
  | _, _ => false

theorem KnownSym.join_comm (a b : KnownSym) : a.join b = b.join a := by
  cases a <;> cases b <;> simp [KnownSym.join]
  rename_i f1 f2
  by_cases h : f1 = f2
  · subst h; simp
  · have h2 : f2 ≠ f1 := Ne.symm h
    simp [h, h2]

theorem KnownSym.join_idem (a : KnownSym) : a.join a = a := by
  cases a <;> simp [KnownSym.join]

theorem KnownSym.join_bot_left (a : KnownSym) : KnownSym.bot.join a = a := by
  cases a <;> rfl

theorem KnownSym.join_bot_right (a : KnownSym) : a.join .bot = a := by
  cases a <;> rfl

theorem KnownSym.join_top_left (a : KnownSym) : KnownSym.top.join a = .top := by
  cases a <;> rfl

theorem KnownSym.join_top_right (a : KnownSym) : a.join .top = .top := by
  cases a <;> rfl

theorem KnownSym.join_assoc (a b c : KnownSym) : (a.join b).join c = a.join (b.join c) := by
  cases a with
  | bot => simp [KnownSym.join_bot_left]
  | top => simp [KnownSym.join_top_left]
  | known f1 =>
      cases b with
      | bot => simp [KnownSym.join_bot_right, KnownSym.join_bot_left]
      | top => simp [KnownSym.join_top_right, KnownSym.join_top_left]
      | known f2 =>
          cases c with
          | bot => simp [KnownSym.join_bot_right]
          | top => simp [KnownSym.join_top_right]
          | known f3 =>
              by_cases h12 : f1 = f2
              · subst h12
                by_cases h23 : f1 = f3
                · subst h23; simp [KnownSym.join]
                · simp [KnownSym.join, h23]
              · by_cases h23 : f2 = f3
                · subst h23; simp [KnownSym.join, h12]
                · simp [KnownSym.join, h12, h23]

theorem KnownSym.le_refl (a : KnownSym) : a.le a = true := by
  cases a <;> simp [KnownSym.le]

theorem KnownSym.le_trans (a b c : KnownSym)
    (hab : a.le b = true) (hbc : b.le c = true) : a.le c = true := by
  cases a <;> cases b <;> cases c <;> simp [KnownSym.le] at hab hbc ⊢
  · exact hab.trans hbc

theorem KnownSym.le_antisymm (a b : KnownSym)
    (hab : a.le b = true) (hba : b.le a = true) : a = b := by
  cases a <;> cases b <;> simp [KnownSym.le] at hab hba ⊢
  exact hab

theorem KnownSym.le_join_left (a b : KnownSym) : a.le (a.join b) = true := by
  cases a <;> cases b <;> simp [KnownSym.join, KnownSym.le]
  rename_i f1 f2
  by_cases h : f1 = f2 <;> simp [h]

theorem KnownSym.le_join_right (a b : KnownSym) : b.le (a.join b) = true := by
  rw [KnownSym.join_comm]
  exact KnownSym.le_join_left b a

theorem KnownSym.join_lub (a b c : KnownSym)
    (hac : a.le c = true) (hbc : b.le c = true) : (a.join b).le c = true := by
  cases a <;> cases b <;> cases c <;> simp [KnownSym.join, KnownSym.le] at hac hbc ⊢
  · exact hbc
  · exact hac
  · subst hac; subst hbc; simp
  · rename_i f1 f2
    by_cases h : f1 = f2 <;> simp [h]

/-- Concretization of `KnownSym` for a runtime `Val`:
    - `.bot` is unreachable (false).
    - `.known f` requires `v = .vSym f`.
    - `.top` accepts any runtime value. -/
def KnownSym.meetsVal : KnownSym → Val → Prop
  | .bot,     _ => False
  | .known f, v => v = .vSym f
  | .top,     _ => True

theorem KnownSym.meetsVal_mono {k1 k2 : KnownSym} {v : Val}
    (hle : k1.le k2 = true) (hm : k1.meetsVal v) : k2.meetsVal v := by
  cases k1 <;> cases k2 <;> simp [KnownSym.le, KnownSym.meetsVal] at hle hm ⊢
  subst hle; exact hm

theorem KnownSym.meetsVal_join_left {k1 k2 : KnownSym} {v : Val}
    (hm : k1.meetsVal v) : (k1.join k2).meetsVal v :=
  KnownSym.meetsVal_mono (KnownSym.le_join_left k1 k2) hm

theorem KnownSym.meetsVal_join_right {k1 k2 : KnownSym} {v : Val}
    (hm : k2.meetsVal v) : (k1.join k2).meetsVal v :=
  KnownSym.meetsVal_mono (KnownSym.le_join_right k1 k2) hm

/-- Concretization of `KnownSym` for a closure box handle in register `v` under `h`:
    - `.bot` is unreachable (false).
    - `.known f` requires `v = .vPtr a` and `h.loadBoxSlot0 a = some (.vSym f)`.
    - `.top` accepts any runtime value. -/
def KnownSym.meetsBoxSlot0 (k : KnownSym) (h : Heap) (v : Val) : Prop :=
  match k with
  | .bot     => False
  | .known f => ∃ a, v = .vPtr a ∧ h.loadBoxSlot0 a = some (.vSym f)
  | .top     => True

theorem KnownSym.meetsBoxSlot0_mono {k1 k2 : KnownSym} {h : Heap} {v : Val}
    (hle : k1.le k2 = true) (hm : k1.meetsBoxSlot0 h v) : k2.meetsBoxSlot0 h v := by
  cases k1 <;> cases k2 <;> simp [KnownSym.le, KnownSym.meetsBoxSlot0] at hle hm ⊢
  subst hle; exact hm

/-- Exact mirror of `is_clobber_for_base` in `ir_opt_devirt.zed` (lines 136–145):
    Returns `true` iff `ins` could overwrite bytes `[base + 0 .. base + 7]`. -/
def isClobberForBase (ins : Instr) (base : VReg) (nonEsc : Bool) : Bool :=
  match ins with
  | .storeBox stBase _ off =>
      if stBase == base then overlapSlot0 off else !nonEsc
  | .wipeBox wBase =>
      (wBase == base) || !nonEsc
  | .callIndirect .. => !nonEsc
  | .callDirect ..   => !nonEsc
  | _                => false

/-- A callee table respects non-escaping boxes if calls never alter `loadBoxSlot0`
    at any address `a` that is not reachable from the callee's arguments (`envArg`, `args`)
    or escaping heap references (modeled directly by a non-escaping address predicate). -/
def CalleePreservesAddr (ct : CalleeTable) (a : Addr) : Prop :=
  ∀ sym envArg args h,
    (ct sym envArg args h).2.loadBoxSlot0 a = h.loadBoxSlot0 a

/-- Soundness of `isClobberForBase`: for any non-clobbering instruction `ins`
    (other than a `rcDrop` that drops `rc` from `1` to `0`, which frees the box),
    if `base` holds `.vPtr a` (and for `nonEsc = true`, no other register aliases `a`
    and `ct` preserves `a`), then `loadBoxSlot0 a` is preserved verbatim. -/
theorem isClobberForBase_sound_storeBox (ct : CalleeTable) (st st' : State)
    (base stBase val : VReg) (off : Int) (nonEsc : Bool) (a : Addr)
    (hbase : RegFile.get st.regs base = .vPtr a)
    (hnoClobber : isClobberForBase (.storeBox stBase val off) base nonEsc = false)
    (hnoAlias : stBase ≠ base → nonEsc = true → RegFile.get st.regs stBase ≠ .vPtr a)
    (hstep : stepInstr ct st (.storeBox stBase val off) = .ok st') :
    st'.heap.loadBoxSlot0 a = st.heap.loadBoxSlot0 a := by
  simp only [stepInstr] at hstep
  cases hst : RegFile.get st.regs stBase with
  | vPtr a' =>
      simp only [hst] at hstep
      cases hwr : st.heap.storeBoxAt a' off (RegFile.get st.regs val) with
      | none => simp [hwr] at hstep
      | some h' =>
          simp only [hwr, Except.ok.injEq] at hstep
          subst hstep
          simp only [isClobberForBase] at hnoClobber
          by_cases heq : stBase = base
          · subst heq
            simp only [beq_self_eq_true, ↓reduceIte] at hnoClobber
            rw [hbase] at hst
            cases hst
            exact Heap.storeBoxAt_non_overlap_preserves_slot0 st.heap h' a off _ hnoClobber hwr
          · have hbeq : (stBase == base) = false := by simp [heq]
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_false'] at hnoClobber
            have hnePtr := hnoAlias heq hnoClobber
            have hneAddr : a ≠ a' := by
              intro ha; subst ha; exact hnePtr hst
            exact Heap.storeBoxAt_other_loadSlot0 st.heap h' a' a off _ hneAddr hwr
  | vInt _ | vBool _ | vSym _ | vEnv _ | vNull => simp [hst] at hstep

/-- Uniform `IR_BLOCK_PARAM` PHI resolution mirroring `resolve_block_param` in
    `ir_opt_devirt.zed` (lines 266–298).
    Skips self-edges (`src == bp`), requires at least one non-self incoming edge,
    and succeeds with `some sym` iff all non-self incoming edges resolve to `known sym`. -/
def resolvePhiUniformAux (bp : VReg) :
    List (VReg × KnownSym) → Option SymId → Nat → Option SymId
  | [], curSym, edges =>
      if edges > 0 then curSym else none
  | (src, k) :: rest, curSym, edges =>
      if src == bp then
        resolvePhiUniformAux bp rest curSym edges
      else
        match k with
        | .known s =>
            match curSym with
            | none => resolvePhiUniformAux bp rest (some s) (edges + 1)
            | some c =>
                if c == s then
                  resolvePhiUniformAux bp rest (some c) (edges + 1)
                else
                  none
        | _ => none

def resolvePhiUniform (bp : VReg) (incoming : List (VReg × KnownSym)) : Option SymId :=
  resolvePhiUniformAux bp incoming none 0

theorem resolvePhiUniformAux_some_acc (bp : VReg) (incoming : List (VReg × KnownSym))
    (c s : SymId) (edges : Nat)
    (hres : resolvePhiUniformAux bp incoming (some c) edges = some s) :
    c = s := by
  induction incoming generalizing edges with
  | nil =>
      simp only [resolvePhiUniformAux] at hres
      split at hres
      · cases hres; rfl
      · cases hres
  | cons hd tl ih =>
      rcases hd with ⟨src, k⟩
      simp only [resolvePhiUniformAux] at hres
      split at hres
      · exact ih edges hres
      · cases k with
        | bot => cases hres
        | top => cases hres
        | known s' =>
            simp only at hres
            split at hres
            · exact ih (edges + 1) hres
            · cases hres

theorem resolvePhiUniformAux_all_match (bp : VReg) (incoming : List (VReg × KnownSym))
    (curSym : Option SymId) (edges : Nat) (s : SymId)
    (hres : resolvePhiUniformAux bp incoming curSym edges = some s) :
    ∀ p ∈ incoming, p.1 ≠ bp → p.2 = .known s := by
  induction incoming generalizing curSym edges with
  | nil =>
      intro p hp; cases hp
  | cons hd tl ih =>
      rcases hd with ⟨src, k⟩
      intro p hp hne
      simp only [resolvePhiUniformAux] at hres
      split at hres
      · rename_i hself
        have hsrcEq : src = bp := by simpa using hself
        cases hp with
        | head => exact absurd hsrcEq hne
        | tail _ hmem => exact ih curSym edges hres p hmem hne
      · cases k with
        | bot => cases hres
        | top => cases hres
        | known s' =>
            cases curSym with
            | none =>
                have hsEq : s' = s := resolvePhiUniformAux_some_acc bp tl s' s (edges + 1) hres
                cases hp with
                | head => simp [hsEq]
                | tail _ hmem => exact ih (some s') (edges + 1) hres p hmem hne
            | some c =>
                simp only at hres
                split at hres
                · rename_i hcs
                  have hcsEq : c = s' := by simpa using hcs
                  have hcsRes : c = s := resolvePhiUniformAux_some_acc bp tl c s (edges + 1) hres
                  cases hp with
                  | head => simp [← hcsEq, hcsRes]
                  | tail _ hmem => exact ih (some c) (edges + 1) hres p hmem hne
                · cases hres

/-- Master soundness lemma for `resolvePhiUniform`: every non-self incoming edge
    carries `KnownSym.known s`. -/
theorem resolvePhiUniform_all_match (bp : VReg) (incoming : List (VReg × KnownSym)) (s : SymId)
    (hres : resolvePhiUniform bp incoming = some s) :
    ∀ p ∈ incoming, p.1 ≠ bp → p.2 = .known s :=
  resolvePhiUniformAux_all_match bp incoming none 0 s hres

/-- Counts the number of `storeLocal s _` instructions targeting slot `s` in a list of instructions. -/
def countSlotStoresInInstrs (s : SlotId) : List Instr → Nat
  | [] => 0
  | .storeLocal s' _ :: rest =>
      (if s' == s then 1 else 0) + countSlotStoresInInstrs s rest
  | _ :: rest => countSlotStoresInInstrs s rest

/-- Counts the number of `storeLocal s _` instructions across all basic blocks of `fn`. -/
def countSlotStoresInFunc (fn : CfgFunc) (s : SlotId) : Nat :=
  fn.blocks.foldl (fun acc blk => acc + countSlotStoresInInstrs s blk.body) 0

/-- A local slot `s` is single-def in `fn` iff at most one `storeLocal s _` instruction exists. -/
def isSingleDefSlot (fn : CfgFunc) (s : SlotId) : Bool :=
  countSlotStoresInFunc fn s <= 1

theorem countSlotStoresInInstrs_zero_no_store (s : SlotId) (insList : List Instr)
    (hzero : countSlotStoresInInstrs s insList = 0) :
    ∀ ins ∈ insList, ∀ v, ins ≠ .storeLocal s v := by
  induction insList with
  | nil => intro _ hp; cases hp
  | cons hd tl ih =>
      intro ins hp v
      cases hd with
      | storeLocal s' v' =>
          simp only [countSlotStoresInInstrs] at hzero
          have hne : s' ≠ s := by
            intro heq; subst heq; simp at hzero
          have htl : countSlotStoresInInstrs s tl = 0 := by
            have hbeq : (s' == s) = false := by simp [hne]
            simp [hbeq] at hzero
            exact hzero
          cases hp with
          | head => intro h; cases h; exact hne rfl
          | tail _ hmem => exact ih htl ins hmem v
      | constInt _ _ | constBool _ _ | symAddrPc32 _ _ | symAddrAbs64 _ _
      | select _ _ _ _ | loadLocal _ _ | allocEnv _ _ | boxPair _ _ _ _
      | boxAlloc _ | storeBox _ _ _ | loadBoxSlot0 _ _ | loadBoxSlot1 _ _
      | wipeBox _ | rcDup _ | rcDrop _ | callIndirect _ _ _ _ | callDirect _ _ _ _ =>
          simp only [countSlotStoresInInstrs] at hzero
          cases hp with
          | head => intro h; cases h
          | tail _ hmem => exact ih hzero ins hmem v

/-- If a block body has zero `storeLocal s _` instructions, executing the block body
    preserves `st.slots.get s` verbatim. -/
theorem execInstrs_no_storeLocal_preserves_slot (ct : CalleeTable) (s : SlotId)
    (insList : List Instr) (st st' : State)
    (hzero : countSlotStoresInInstrs s insList = 0)
    (hexec : execInstrs ct st insList = .ok st') :
    SlotFile.get st'.slots s = SlotFile.get st.slots s := by
  induction insList generalizing st with
  | nil =>
      simp [execInstrs] at hexec
      subst hexec; rfl
  | cons hd tl ih =>
      simp only [execInstrs] at hexec
      cases hstep : stepInstr ct st hd with
      | error e => simp [hstep] at hexec
      | ok st1 =>
          simp only [hstep] at hexec
          have hhdNe : ∀ v, hd ≠ .storeLocal s v :=
            countSlotStoresInInstrs_zero_no_store s (hd :: tl) hzero hd (List.Mem.head tl)
          have htlZero : countSlotStoresInInstrs s tl = 0 := by
            cases hd with
            | storeLocal s' v' =>
                simp only [countSlotStoresInInstrs] at hzero
                have hne : s' ≠ s := fun heq => hhdNe v' (by rw [heq])
                have hbeq : (s' == s) = false := by simp [hne]
                simp [hbeq] at hzero
                exact hzero
            | constInt _ _ | constBool _ _ | symAddrPc32 _ _ | symAddrAbs64 _ _
            | select _ _ _ _ | loadLocal _ _ | allocEnv _ _ | boxPair _ _ _ _
            | boxAlloc _ | storeBox _ _ _ | loadBoxSlot0 _ _ | loadBoxSlot1 _ _
            | wipeBox _ | rcDup _ | rcDrop _ | callIndirect _ _ _ _ | callDirect _ _ _ _ =>
                simpa [countSlotStoresInInstrs] using hzero
          have hstepSlot : SlotFile.get st1.slots s = SlotFile.get st.slots s := by
            cases hd with
            | storeLocal s' v' =>
                simp only [stepInstr, Except.ok.injEq] at hstep
                subst hstep
                have hne : s ≠ s' := fun heq => hhdNe v' (by rw [heq])
                exact SlotFile.get_set_other st.slots s' s _ hne
            | constInt _ _ | constBool _ _ | symAddrPc32 _ _ | symAddrAbs64 _ _
            | loadLocal _ _ | allocEnv _ _ | boxPair _ _ _ _ | boxAlloc _ | callDirect _ _ _ _ =>
                simp only [stepInstr, Except.ok.injEq] at hstep
                subst hstep; rfl
            | select _ cond _ _ =>
                simp only [stepInstr] at hstep
                cases h1 : RegFile.get st.regs cond <;> simp [h1] at hstep
                rename_i b; cases b <;> (simp at hstep; subst hstep; rfl)
            | storeBox base v' off =>
                simp only [stepInstr] at hstep
                cases h1 : RegFile.get st.regs base <;> simp [h1] at hstep
                rename_i a; cases h2 : st.heap.storeBoxAt a off (RegFile.get st.regs v') <;> simp [h2] at hstep
                subst hstep; rfl
            | loadBoxSlot0 _ base =>
                simp only [stepInstr] at hstep
                cases h1 : RegFile.get st.regs base <;> simp [h1] at hstep
                rename_i a; cases h2 : st.heap.loadBoxSlot0 a <;> simp [h2] at hstep
                subst hstep; rfl
            | loadBoxSlot1 _ base =>
                simp only [stepInstr] at hstep
                cases h1 : RegFile.get st.regs base <;> simp [h1] at hstep
                rename_i a; cases h2 : st.heap.loadBoxSlot1 a <;> simp [h2] at hstep
                subst hstep; rfl
            | wipeBox base =>
                simp only [stepInstr] at hstep
                cases h1 : RegFile.get st.regs base <;> simp [h1] at hstep
                rename_i a; cases h2 : st.heap.wipeBox a <;> simp [h2] at hstep
                subst hstep; rfl
            | rcDup base =>
                simp only [stepInstr] at hstep
                cases h1 : RegFile.get st.regs base <;> simp [h1] at hstep
                rename_i a; cases h2 : st.heap.rcDupBox a <;> simp [h2] at hstep
                subst hstep; rfl
            | rcDrop base =>
                simp only [stepInstr] at hstep
                cases h1 : RegFile.get st.regs base <;> simp [h1] at hstep
                rename_i a; cases h2 : st.heap.rcDropBox a <;> simp [h2] at hstep
                subst hstep; rfl
            | callIndirect _ fnReg _ _ =>
                simp only [stepInstr] at hstep
                cases h1 : RegFile.get st.regs fnReg <;> simp [h1] at hstep
                subst hstep; rfl
          rw [ih st1 htlZero hexec, hstepSlot]

/-! ============================================================================
    Part 4: Abstract Domain, Transfer Functions & CFG Invariant Preservation
    ============================================================================ -/

/-- Heap-closure invariant: every box pointer `.vPtr a` residing in registers,
    local slots, or closure-box fields refers to an allocated box (`a < h.boxes.length`). -/
structure HeapClosed (st : State) : Prop where
  regsClosed  : ∀ r a, RegFile.get st.regs r = .vPtr a → a < st.heap.boxes.length
  slotsClosed : ∀ s a, SlotFile.get st.slots s = .vPtr a → a < st.heap.boxes.length
  boxesClosed : ∀ (b : Addr) (obj : BoxObj), st.heap.boxes[b]? = some obj →
      (∀ a, obj.slot0 = .vPtr a → a < st.heap.boxes.length) ∧
      (∀ a, obj.slot1 = .vPtr a → a < st.heap.boxes.length)

/-- Predicate asserting that box address `a` is unescaped in `st` and owned exclusively
    by register `r`: no other register, local slot, or heap box holds `.vPtr a`. -/
structure NonEscOwned (st : State) (r : VReg) (a : Addr) : Prop where
  regIsPtr  : RegFile.get st.regs r = .vPtr a
  inBounds  : a < st.heap.boxes.length
  noRegAlias : ∀ r', r' ≠ r → RegFile.get st.regs r' ≠ .vPtr a
  noSlotRef : ∀ s, SlotFile.get st.slots s ≠ .vPtr a
  noBoxRef  : ∀ (b : Addr) (obj : BoxObj), st.heap.boxes[b]? = some obj →
      obj.slot0 ≠ .vPtr a ∧ obj.slot1 ≠ .vPtr a

/-- Memory-safety contract on external/indirect/direct callees:
    1. Callees never shrink `heap.boxes` and preserve `HeapClosed` for `.vPtr` values.
    2. Callees cannot observe, forge, store, or mutate a box address `a` that is not
       passed in `envArg`/`args` and not reachable from any heap box slot. -/
structure CalleeContract (ct : CalleeTable) : Prop where
  boxesMono : ∀ sym envArg args h,
      h.boxes.length ≤ (ct sym envArg args h).2.boxes.length
  retClosed : ∀ sym envArg args h,
      (∀ a, envArg = .vPtr a → a < h.boxes.length) →
      (∀ v ∈ args, ∀ a, v = .vPtr a → a < h.boxes.length) →
      (∀ (b : Addr) (obj : BoxObj), h.boxes[b]? = some obj →
        (∀ a, obj.slot0 = .vPtr a → a < h.boxes.length) ∧
        (∀ a, obj.slot1 = .vPtr a → a < h.boxes.length)) →
      (∀ a, (ct sym envArg args h).1 = .vPtr a → a < (ct sym envArg args h).2.boxes.length) ∧
      (∀ (b : Addr) (obj : BoxObj), (ct sym envArg args h).2.boxes[b]? = some obj →
        (∀ a, obj.slot0 = .vPtr a → a < (ct sym envArg args h).2.boxes.length) ∧
        (∀ a, obj.slot1 = .vPtr a → a < (ct sym envArg args h).2.boxes.length))
  nonEscIsolated : ∀ sym envArg args h a,
      a < h.boxes.length →
      envArg ≠ .vPtr a →
      (∀ v ∈ args, v ≠ .vPtr a) →
      (∀ (b : Addr) (obj : BoxObj), h.boxes[b]? = some obj → obj.slot0 ≠ .vPtr a ∧ obj.slot1 ≠ .vPtr a) →
      (ct sym envArg args h).2.getBox? a = h.getBox? a ∧
      (ct sym envArg args h).1 ≠ .vPtr a ∧
      (∀ (b : Addr) (obj : BoxObj), (ct sym envArg args h).2.boxes[b]? = some obj →
        obj.slot0 ≠ .vPtr a ∧ obj.slot1 ≠ .vPtr a)

/-- Abstract state tracked at every Low-ZIR program point:
    - `regSym`: known code pointer in each virtual register.
    - `regBox`: known slot-0 code pointer for a closure box handle in each register.
    - `slotSym`: known code pointer in each local slot (for single-def local slots).
    - `nonEsc`: whether a register holds an unescaped closure box allocation. -/
structure AbsState where
  regSym  : VReg → KnownSym
  regBox  : VReg → KnownSym
  slotSym : SlotId → KnownSym
  nonEsc  : VReg → Bool

/-- Top (completely unknown) abstract state. -/
def AbsState.top : AbsState :=
  { regSym  := fun _ => .top
    regBox  := fun _ => .top
    slotSym := fun _ => .top
    nonEsc  := fun _ => false }

/-- Pointwise abstract order `a ⊑ b`: every fact asserted by `b` is entailed by `a`. -/
structure AbsState.le (a b : AbsState) : Prop where
  regSymLe  : ∀ r, (a.regSym r).le (b.regSym r) = true
  regBoxLe  : ∀ r, (a.regBox r).le (b.regBox r) = true
  slotSymLe : ∀ s, (a.slotSym s).le (b.slotSym s) = true
  nonEscLe  : ∀ r, b.nonEsc r = true → a.nonEsc r = true

theorem AbsState.le_refl (a : AbsState) : AbsState.le a a where
  regSymLe  := fun r => KnownSym.le_refl (a.regSym r)
  regBoxLe  := fun r => KnownSym.le_refl (a.regBox r)
  slotSymLe := fun s => KnownSym.le_refl (a.slotSym s)
  nonEscLe  := fun _ h => h

theorem AbsState.le_trans {a b c : AbsState} (hab : AbsState.le a b) (hbc : AbsState.le b c) :
    AbsState.le a c where
  regSymLe  := fun r => KnownSym.le_trans _ _ _ (hab.regSymLe r) (hbc.regSymLe r)
  regBoxLe  := fun r => KnownSym.le_trans _ _ _ (hab.regBoxLe r) (hbc.regBoxLe r)
  slotSymLe := fun s => KnownSym.le_trans _ _ _ (hab.slotSymLe s) (hbc.slotSymLe s)
  nonEscLe  := fun r h => hab.nonEscLe r (hbc.nonEscLe r h)

/-- Relational concretization `abs.concretizes st`: concrete state `st` is heap-closed
    and satisfies every known-target, closure-box slot-0, local-slot, and non-escape
    fact recorded in `abs`. -/
structure AbsState.concretizes (abs : AbsState) (st : State) : Prop where
  closed   : HeapClosed st
  regSymOk : ∀ r, (abs.regSym r).meetsVal (RegFile.get st.regs r)
  regBoxOk : ∀ r, (abs.regBox r).meetsBoxSlot0 st.heap (RegFile.get st.regs r)
  slotOk   : ∀ s, (abs.slotSym s).meetsVal (SlotFile.get st.slots s)
  nonEscOk : ∀ r, abs.nonEsc r = true → ∃ a, NonEscOwned st r a

theorem AbsState.concretizes_mono {a b : AbsState} {st : State}
    (hle : AbsState.le a b) (hc : a.concretizes st) : b.concretizes st where
  closed   := hc.closed
  regSymOk := fun r => KnownSym.meetsVal_mono (hle.regSymLe r) (hc.regSymOk r)
  regBoxOk := fun r => KnownSym.meetsBoxSlot0_mono (hle.regBoxLe r) (hc.regBoxOk r)
  slotOk   := fun s => KnownSym.meetsVal_mono (hle.slotSymLe s) (hc.slotOk s)
  nonEscOk := fun r h => hc.nonEscOk r (hle.nonEscLe r h)

/-- Helper: updates a single function point. -/
def updFn {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β :=
  fun x => if x = k then v else f x

/-- Abstract transfer function for a single Low-ZIR instruction, mirroring
    `resolve_target`, `resolve_slot0_load`, `classify_non_escaping_alloc`,
    `base_is_non_escaping`, and `is_clobber_for_base` in `ir_opt_devirt.zed`. -/
def transferInstr (abs : AbsState) : Instr → AbsState
  | .constInt dst _ =>
      { abs with
        regSym := updFn abs.regSym dst .top
        regBox := updFn abs.regBox dst .top
        nonEsc := updFn abs.nonEsc dst false }
  | .constBool dst _ =>
      { abs with
        regSym := updFn abs.regSym dst .top
        regBox := updFn abs.regBox dst .top
        nonEsc := updFn abs.nonEsc dst false }
  | .symAddrPc32 dst sym =>
      { abs with
        regSym := updFn abs.regSym dst (.known sym)
        regBox := updFn abs.regBox dst .top
        nonEsc := updFn abs.nonEsc dst false }
  | .symAddrAbs64 dst sym =>
      { abs with
        regSym := updFn abs.regSym dst (.known sym)
        regBox := updFn abs.regBox dst .top
        nonEsc := updFn abs.nonEsc dst false }
  | .select dst _ tVal fVal =>
      { abs with
        regSym := updFn abs.regSym dst ((abs.regSym tVal).join (abs.regSym fVal))
        regBox := updFn abs.regBox dst ((abs.regBox tVal).join (abs.regBox fVal))
        nonEsc := fun r => if r = dst || r = tVal || r = fVal then false else abs.nonEsc r }
  | .storeLocal slot val =>
      { abs with
        slotSym := updFn abs.slotSym slot (abs.regSym val)
        nonEsc  := fun r => if r = val then false else abs.nonEsc r }
  | .loadLocal dst slot =>
      { abs with
        regSym := updFn abs.regSym dst (abs.slotSym slot)
        regBox := updFn abs.regBox dst .top
        nonEsc := updFn abs.nonEsc dst false }
  | .allocEnv dst _ =>
      { abs with
        regSym := updFn abs.regSym dst .top
        regBox := updFn abs.regBox dst .top
        nonEsc := updFn abs.nonEsc dst false }
  | .boxPair dst cp ep _ =>
      { abs with
        regSym := updFn abs.regSym dst .top
        regBox := updFn abs.regBox dst (abs.regSym cp)
        nonEsc := fun r =>
          if r = dst then true
          else if r = cp || r = ep then false
          else abs.nonEsc r }
  | .boxAlloc dst =>
      { abs with
        regSym := updFn abs.regSym dst .top
        regBox := updFn abs.regBox dst .top
        nonEsc := updFn abs.nonEsc dst true }
  | .storeBox base val off =>
      let newRegBox : VReg → KnownSym := fun r =>
        if r = base then
          if off == 0 then abs.regSym val
          else if overlapSlot0 off then .top
          else abs.regBox r
        else if abs.nonEsc r then
          abs.regBox r
        else if !abs.nonEsc base && overlapSlot0 off then
          .top
        else if !abs.nonEsc base then
          abs.regBox r
        else
          abs.regBox r
      let newNonEsc : VReg → Bool := fun r =>
        if r = val then false else abs.nonEsc r
      { abs with regBox := newRegBox, nonEsc := newNonEsc }
  | .loadBoxSlot0 dst base =>
      { abs with
        regSym := updFn abs.regSym dst (abs.regBox base)
        regBox := updFn abs.regBox dst .top
        nonEsc := updFn abs.nonEsc dst false }
  | .loadBoxSlot1 dst _ =>
      { abs with
        regSym := updFn abs.regSym dst .top
        regBox := updFn abs.regBox dst .top
        nonEsc := updFn abs.nonEsc dst false }
  | .wipeBox base =>
      let newRegBox : VReg → KnownSym := fun r =>
        if r = base then .top
        else if abs.nonEsc r then abs.regBox r
        else if abs.nonEsc base then abs.regBox r
        else .top
      { abs with regBox := newRegBox }
  | .rcDup _ =>
      abs
  | .rcDrop base =>
      let newRegBox : VReg → KnownSym := fun r =>
        if r = base then .top
        else if abs.nonEsc r then abs.regBox r
        else if abs.nonEsc base then abs.regBox r
        else .top
      let newNonEsc : VReg → Bool := fun r =>
        if r = base then false else abs.nonEsc r
      { abs with regBox := newRegBox, nonEsc := newNonEsc }
  | .callIndirect dst fnReg envReg args =>
      let escapes (r : VReg) : Bool :=
        r == dst || r == fnReg || r == envReg || args.contains r
      { abs with
        regSym := updFn abs.regSym dst .top
        regBox := fun r =>
          if escapes r then .top
          else if abs.nonEsc r then abs.regBox r
          else .top
        nonEsc := fun r =>
          if escapes r then false else abs.nonEsc r }
  | .callDirect dst _ envReg args =>
      let escapes (r : VReg) : Bool :=
        r == dst || r == envReg || args.contains r
      { abs with
        regSym := updFn abs.regSym dst .top
        regBox := fun r =>
          if escapes r then .top
          else if abs.nonEsc r then abs.regBox r
          else .top
        nonEsc := fun r =>
          if escapes r then false else abs.nonEsc r }

/-- Executes `transferInstr` sequentially across a basic block's instruction list. -/
def transferInstrs (abs : AbsState) : List Instr → AbsState
  | [] => abs
  | ins :: rest => transferInstrs (transferInstr abs ins) rest

-- Helper lemmas for `stepInstr_preserves_concretizes`

private theorem list_contains_eq_false_not_mem {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (x : α) (h : xs.contains x = false) : x ∉ xs := by
  intro hmem
  have htrue : xs.contains x = true := List.elem_eq_true_of_mem hmem
  rw [htrue] at h
  cases h

private theorem heapClosed_reg_set {st : State} (hc : HeapClosed st) (dst : VReg) (v : Val)
    (hv : ∀ a, v = .vPtr a → a < st.heap.boxes.length) :
    HeapClosed { st with regs := RegFile.set st.regs dst v } where
  regsClosed := by
    intro r a hr
    by_cases heq : r = dst
    · subst heq; rw [RegFile.get_set_same] at hr; exact hv a hr
    · rw [RegFile.get_set_other _ _ _ _ heq] at hr; exact hc.regsClosed r a hr
  slotsClosed := hc.slotsClosed
  boxesClosed := hc.boxesClosed



private theorem heap_rcDropBox_boxes (h h' : Heap) (a : Addr)
    (hdrop : h.rcDropBox a = some h') :
    ∃ obj, h.boxes[a]? = some obj ∧
      h'.boxes = h.boxes.set a { obj with rc := obj.rc - 1 } := by
  unfold Heap.rcDropBox at hdrop
  cases hget : h.boxes[a]? with
  | none => simp [hget] at hdrop
  | some obj =>
      simp only [hget] at hdrop
      split at hdrop
      · split at hdrop
        · cases hmode : obj.rcMode <;> cases hslot : obj.slot1 <;>
            simp [hmode, hslot] at hdrop <;>
            (cases hdrop; refine ⟨obj, rfl, ?_⟩;
             try rw [Heap.rcDropEnv_preserves_boxes];
             simp [hmode, hslot])
        · cases hdrop; exact ⟨obj, rfl, rfl⟩
      · simp at hdrop

private theorem heap_loadBoxSlot0_some_box (h : Heap) (a : Addr) (v : Val)
    (hld : h.loadBoxSlot0 a = some v) :
    ∃ obj, h.boxes[a]? = some obj ∧ obj.slot0 = v := by
  unfold Heap.loadBoxSlot0 at hld
  cases hget : h.boxes[a]? with
  | none => simp [hget] at hld
  | some obj =>
      simp only [hget] at hld
      split at hld
      · cases hld; exact ⟨obj, rfl, rfl⟩
      · cases hld

private theorem heap_loadBoxSlot1_some_box (h : Heap) (a : Addr) (v : Val)
    (hld : h.loadBoxSlot1 a = some v) :
    ∃ obj, h.boxes[a]? = some obj ∧ obj.slot1 = v := by
  unfold Heap.loadBoxSlot1 at hld
  cases hget : h.boxes[a]? with
  | none => simp [hget] at hld
  | some obj =>
      simp only [hget] at hld
      split at hld
      · cases hld; exact ⟨obj, rfl, rfl⟩
      · cases hld

private theorem nonEscOwned_reg_set_nonptr {st : State} {r : VReg} {a : Addr}
    (hne : NonEscOwned st r a) (dst : VReg) (v : Val) (hrd : r ≠ dst) (hv : v ≠ .vPtr a) :
    NonEscOwned { st with regs := RegFile.set st.regs dst v } r a where
  regIsPtr := by
    rw [RegFile.get_set_other _ _ _ _ hrd]
    exact hne.regIsPtr
  inBounds := hne.inBounds
  noRegAlias := by
    intro r' hr'
    by_cases h : r' = dst
    · subst h; rw [RegFile.get_set_same]; exact hv
    · rw [RegFile.get_set_other _ _ _ _ h]; exact hne.noRegAlias r' hr'
  noSlotRef := hne.noSlotRef
  noBoxRef := hne.noBoxRef

/-- Core Preservation Theorem: every single one of the 18 Low-ZIR instructions preserves
    `AbsState.concretizes` under `transferInstr` whenever `ct` satisfies `CalleeContract`. -/
theorem stepInstr_preserves_concretizes (ct : CalleeTable) (hct : CalleeContract ct)
    (abs : AbsState) (st st' : State) (ins : Instr)
    (hconc : abs.concretizes st)
    (hstep : stepInstr ct st ins = .ok st') :
    (transferInstr abs ins).concretizes st' := by
  cases ins with
  | constInt dst n =>
      simp only [stepInstr, Except.ok.injEq] at hstep; subst hstep
      refine ⟨heapClosed_reg_set hconc.closed dst (.vInt n) (by intro _ h; cases h), ?_, ?_, hconc.slotOk, ?_⟩
      · intro r; simp only [transferInstr, updFn]; split
        · trivial
        · rename_i hne; rw [RegFile.get_set_other _ _ _ _ hne]; exact hconc.regSymOk r
      · intro r; simp only [transferInstr, updFn]; split
        · trivial
        · rename_i hne; rw [RegFile.get_set_other _ _ _ _ hne]; exact hconc.regBoxOk r
      · intro r hr; simp only [transferInstr, updFn] at hr
        split at hr
        · cases hr
        · rename_i hne
          rcases hconc.nonEscOk r hr with ⟨a, ha⟩
          exact ⟨a, nonEscOwned_reg_set_nonptr ha dst (.vInt n) hne (by intro h; cases h)⟩
  | constBool dst b =>
      simp only [stepInstr, Except.ok.injEq] at hstep; subst hstep
      refine ⟨heapClosed_reg_set hconc.closed dst (.vBool b) (by intro _ h; cases h), ?_, ?_, hconc.slotOk, ?_⟩
      · intro r; simp only [transferInstr, updFn]; split
        · trivial
        · rename_i hne; rw [RegFile.get_set_other _ _ _ _ hne]; exact hconc.regSymOk r
      · intro r; simp only [transferInstr, updFn]; split
        · trivial
        · rename_i hne; rw [RegFile.get_set_other _ _ _ _ hne]; exact hconc.regBoxOk r
      · intro r hr; simp only [transferInstr, updFn] at hr
        split at hr
        · cases hr
        · rename_i hne
          rcases hconc.nonEscOk r hr with ⟨a, ha⟩
          exact ⟨a, nonEscOwned_reg_set_nonptr ha dst (.vBool b) hne (by intro h; cases h)⟩
  | symAddrPc32 dst sym =>
      simp only [stepInstr, Except.ok.injEq] at hstep; subst hstep
      refine ⟨heapClosed_reg_set hconc.closed dst (.vSym sym) (by intro _ h; cases h), ?_, ?_, hconc.slotOk, ?_⟩
      · intro r; simp only [transferInstr, updFn]; split
        · rename_i heq; subst heq; simp [KnownSym.meetsVal, RegFile.get_set_same]
        · rename_i hne; rw [RegFile.get_set_other _ _ _ _ hne]; exact hconc.regSymOk r
      · intro r; simp only [transferInstr, updFn]; split
        · trivial
        · rename_i hne; rw [RegFile.get_set_other _ _ _ _ hne]; exact hconc.regBoxOk r
      · intro r hr; simp only [transferInstr, updFn] at hr
        split at hr
        · cases hr
        · rename_i hne
          rcases hconc.nonEscOk r hr with ⟨a, ha⟩
          exact ⟨a, nonEscOwned_reg_set_nonptr ha dst (.vSym sym) hne (by intro h; cases h)⟩
  | symAddrAbs64 dst sym =>
      simp only [stepInstr, Except.ok.injEq] at hstep; subst hstep
      refine ⟨heapClosed_reg_set hconc.closed dst (.vSym sym) (by intro _ h; cases h), ?_, ?_, hconc.slotOk, ?_⟩
      · intro r; simp only [transferInstr, updFn]; split
        · rename_i heq; subst heq; simp [KnownSym.meetsVal, RegFile.get_set_same]
        · rename_i hne; rw [RegFile.get_set_other _ _ _ _ hne]; exact hconc.regSymOk r
      · intro r; simp only [transferInstr, updFn]; split
        · trivial
        · rename_i hne; rw [RegFile.get_set_other _ _ _ _ hne]; exact hconc.regBoxOk r
      · intro r hr; simp only [transferInstr, updFn] at hr
        split at hr
        · cases hr
        · rename_i hne
          rcases hconc.nonEscOk r hr with ⟨a, ha⟩
          exact ⟨a, nonEscOwned_reg_set_nonptr ha dst (.vSym sym) hne (by intro h; cases h)⟩
  | select dst cond tVal fVal =>
      simp only [stepInstr] at hstep
      cases hcond : RegFile.get st.regs cond with
      | vBool b =>
          simp only [hcond] at hstep
          cases b with
          | true =>
              simp only [Except.ok.injEq] at hstep; subst hstep
              refine ⟨heapClosed_reg_set hconc.closed dst (RegFile.get st.regs tVal) (hconc.closed.regsClosed tVal), ?_, ?_, hconc.slotOk, ?_⟩
              · intro r; simp only [transferInstr, updFn]; split
                · rename_i heq; subst heq; rw [RegFile.get_set_same]
                  exact KnownSym.meetsVal_join_left (hconc.regSymOk tVal)
                · rename_i hne; rw [RegFile.get_set_other _ _ _ _ hne]; exact hconc.regSymOk r
              · intro r; simp only [transferInstr, updFn]; split
                · rename_i heq; subst heq; rw [RegFile.get_set_same]
                  exact KnownSym.meetsBoxSlot0_mono (KnownSym.le_join_left _ _) (hconc.regBoxOk tVal)
                · rename_i hne; rw [RegFile.get_set_other _ _ _ _ hne]; exact hconc.regBoxOk r
              · intro r hr; simp only [transferInstr] at hr
                split at hr
                · cases hr
                · rename_i hnot
                  have hndst : r ≠ dst := fun h => hnot (by simp [h])
                  have hnt : tVal ≠ r := fun h => hnot (by simp [h])
                  rcases hconc.nonEscOk r hr with ⟨a, ha⟩
                  exact ⟨a, nonEscOwned_reg_set_nonptr ha dst _ hndst (ha.noRegAlias tVal hnt)⟩
          | false =>
              simp only [Except.ok.injEq] at hstep; subst hstep
              refine ⟨heapClosed_reg_set hconc.closed dst (RegFile.get st.regs fVal) (hconc.closed.regsClosed fVal), ?_, ?_, hconc.slotOk, ?_⟩
              · intro r; simp only [transferInstr, updFn]; split
                · rename_i heq; subst heq; rw [RegFile.get_set_same]
                  exact KnownSym.meetsVal_join_right (hconc.regSymOk fVal)
                · rename_i hne; rw [RegFile.get_set_other _ _ _ _ hne]; exact hconc.regSymOk r
              · intro r; simp only [transferInstr, updFn]; split
                · rename_i heq; subst heq; rw [RegFile.get_set_same]
                  exact KnownSym.meetsBoxSlot0_mono (KnownSym.le_join_right _ _) (hconc.regBoxOk fVal)
                · rename_i hne; rw [RegFile.get_set_other _ _ _ _ hne]; exact hconc.regBoxOk r
              · intro r hr; simp only [transferInstr] at hr
                split at hr
                · cases hr
                · rename_i hnot
                  have hndst : r ≠ dst := fun h => hnot (by simp [h])
                  have hnf : fVal ≠ r := fun h => hnot (by simp [h])
                  rcases hconc.nonEscOk r hr with ⟨a, ha⟩
                  exact ⟨a, nonEscOwned_reg_set_nonptr ha dst _ hndst (ha.noRegAlias fVal hnf)⟩
      | vInt _ | vSym _ | vPtr _ | vEnv _ | vNull => simp [hcond] at hstep
  | storeLocal slot val =>
      simp only [stepInstr, Except.ok.injEq] at hstep; subst hstep
      refine ⟨?_, hconc.regSymOk, hconc.regBoxOk, ?_, ?_⟩
      · exact {
          regsClosed := hconc.closed.regsClosed
          slotsClosed := fun s a hs => by
            by_cases heq : s = slot
            · subst heq; rw [SlotFile.get_set_same] at hs; exact hconc.closed.regsClosed val a hs
            · rw [SlotFile.get_set_other _ _ _ _ heq] at hs; exact hconc.closed.slotsClosed s a hs
          boxesClosed := hconc.closed.boxesClosed
        }
      · intro s; simp only [transferInstr, updFn]; split
        · rename_i heq; subst heq; rw [SlotFile.get_set_same]; exact hconc.regSymOk val
        · rename_i hne; rw [SlotFile.get_set_other _ _ _ _ hne]; exact hconc.slotOk s
      · intro r hr; simp only [transferInstr] at hr
        split at hr
        · cases hr
        · rename_i hne
          rcases hconc.nonEscOk r hr with ⟨a, ha⟩
          refine ⟨a, {
            regIsPtr := ha.regIsPtr
            inBounds := ha.inBounds
            noRegAlias := ha.noRegAlias
            noSlotRef := fun s => by
              by_cases hs : s = slot
              · subst hs; rw [SlotFile.get_set_same]; exact ha.noRegAlias val (Ne.symm hne)
              · rw [SlotFile.get_set_other _ _ _ _ hs]; exact ha.noSlotRef s
            noBoxRef := ha.noBoxRef
          }⟩
  | loadLocal dst slot =>
      simp only [stepInstr, Except.ok.injEq] at hstep; subst hstep
      refine ⟨heapClosed_reg_set hconc.closed dst (SlotFile.get st.slots slot) (hconc.closed.slotsClosed slot), ?_, ?_, hconc.slotOk, ?_⟩
      · intro r; simp only [transferInstr, updFn]; split
        · rename_i heq; subst heq; rw [RegFile.get_set_same]; exact hconc.slotOk slot
        · rename_i hne; rw [RegFile.get_set_other _ _ _ _ hne]; exact hconc.regSymOk r
      · intro r; simp only [transferInstr, updFn]; split
        · trivial
        · rename_i hne; rw [RegFile.get_set_other _ _ _ _ hne]; exact hconc.regBoxOk r
      · intro r hr; simp only [transferInstr, updFn] at hr
        split at hr
        · cases hr
        · rename_i hne
          rcases hconc.nonEscOk r hr with ⟨a, ha⟩
          exact ⟨a, nonEscOwned_reg_set_nonptr ha dst _ hne (ha.noSlotRef slot)⟩
  | allocEnv dst captures =>
      simp only [stepInstr, Except.ok.injEq] at hstep; subst hstep
      have hboxes : (st.heap.allocEnv (captures.map (RegFile.get st.regs))).2.boxes = st.heap.boxes := rfl
      refine ⟨?_, ?_, ?_, hconc.slotOk, ?_⟩
      · exact {
          regsClosed := fun r a hr => by
            rw [hboxes]
            by_cases heq : r = dst
            · subst heq; rw [RegFile.get_set_same] at hr; cases hr
            · rw [RegFile.get_set_other _ _ _ _ heq] at hr; exact hconc.closed.regsClosed r a hr
          slotsClosed := fun s a hs => by rw [hboxes]; exact hconc.closed.slotsClosed s a hs
          boxesClosed := fun b obj hb => by rw [hboxes] at hb ⊢; exact hconc.closed.boxesClosed b obj hb
        }
      · intro r; simp only [transferInstr, updFn]; split
        · trivial
        · rename_i hne; rw [RegFile.get_set_other _ _ _ _ hne]; exact hconc.regSymOk r
      · intro r; simp only [transferInstr, updFn]; split
        · trivial
        · rename_i hne
          rw [RegFile.get_set_other _ _ _ _ hne]
          have h := hconc.regBoxOk r
          cases hk : abs.regBox r with
          | bot => rw [hk] at h; exact h
          | top => trivial
          | known f =>
              rw [hk] at h
              rcases h with ⟨a, hptr, hld⟩
              exact ⟨a, hptr, by unfold Heap.loadBoxSlot0 at hld ⊢; rw [hboxes]; exact hld⟩
      · intro r hr; simp only [transferInstr, updFn] at hr
        split at hr
        · cases hr
        · rename_i hne
          rcases hconc.nonEscOk r hr with ⟨a, ha⟩
          exact ⟨a, {
            regIsPtr := by rw [RegFile.get_set_other _ _ _ _ hne]; exact ha.regIsPtr
            inBounds := by rw [hboxes]; exact ha.inBounds
            noRegAlias := fun r' hr' => by
              by_cases h : r' = dst
              · subst h; rw [RegFile.get_set_same]; intro hc; cases hc
              · rw [RegFile.get_set_other _ _ _ _ h]; exact ha.noRegAlias r' hr'
            noSlotRef := ha.noSlotRef
            noBoxRef := fun b obj hb => by rw [hboxes] at hb; exact ha.noBoxRef b obj hb
          }⟩
  | boxPair dst cp ep mode =>
      simp only [stepInstr, Except.ok.injEq] at hstep; subst hstep
      have hlenNew : (st.heap.allocPair (RegFile.get st.regs cp) (RegFile.get st.regs ep) mode).2.boxes.length =
          st.heap.boxes.length + 1 := by
        simp [Heap.allocPair]
      refine ⟨?_, ?_, ?_, hconc.slotOk, ?_⟩
      · exact {
          regsClosed := fun r a hr => by
            rw [hlenNew]
            by_cases heq : r = dst
            · subst heq; rw [RegFile.get_set_same] at hr; cases hr; exact Nat.lt_succ_self _
            · rw [RegFile.get_set_other _ _ _ _ heq] at hr
              exact Nat.lt_succ_of_lt (hconc.closed.regsClosed r a hr)
          slotsClosed := fun s a hs => by
            rw [hlenNew]; exact Nat.lt_succ_of_lt (hconc.closed.slotsClosed s a hs)
          boxesClosed := fun b obj hb => by
            rw [hlenNew]
            by_cases hlt : b < st.heap.boxes.length
            · have hget : (st.heap.allocPair (RegFile.get st.regs cp) (RegFile.get st.regs ep) mode).2.boxes[b]? = st.heap.boxes[b]? :=
                Heap.allocPair_preserves_old_box st.heap _ _ mode b hlt
              rw [hget] at hb
              have ⟨h0, h1⟩ := hconc.closed.boxesClosed b obj hb
              exact ⟨fun a ha => Nat.lt_succ_of_lt (h0 a ha), fun a ha => Nat.lt_succ_of_lt (h1 a ha)⟩
            · have hge : st.heap.boxes.length ≤ b := Nat.le_of_not_lt hlt
              by_cases heq : b = st.heap.boxes.length
              · subst heq
                have hget : (st.heap.allocPair (RegFile.get st.regs cp) (RegFile.get st.regs ep) mode).2.boxes[st.heap.boxes.length]? =
                    some { slot0 := RegFile.get st.regs cp, slot1 := RegFile.get st.regs ep,
                           rc := 1, rcMode := mode, wiped := false } :=
                  Heap.allocPair_getBox_new st.heap _ _ mode
                rw [hget] at hb; cases hb
                exact ⟨fun a ha => Nat.lt_succ_of_lt (hconc.closed.regsClosed cp a ha),
                       fun a ha => Nat.lt_succ_of_lt (hconc.closed.regsClosed ep a ha)⟩
              · have hgt : (st.heap.allocPair (RegFile.get st.regs cp) (RegFile.get st.regs ep) mode).2.boxes.length ≤ b := by rw [hlenNew]; exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq))
                rw [List.getElem?_eq_none hgt] at hb; cases hb
        }
      · intro r; simp only [transferInstr, updFn]; split
        · trivial
        · rename_i hne; rw [RegFile.get_set_other _ _ _ _ hne]; exact hconc.regSymOk r
      · intro r; simp only [transferInstr, updFn]; split
        · rename_i heq; subst heq
          rw [RegFile.get_set_same]
          have hcp := hconc.regSymOk cp
          cases hk : abs.regSym cp with
          | bot => rw [hk] at hcp; exact hcp
          | top => trivial
          | known f =>
              rw [hk] at hcp
              simp only [KnownSym.meetsVal] at hcp
              refine ⟨st.heap.boxes.length, rfl, ?_⟩
              rw [← hcp]
              exact Heap.allocPair_loadSlot0_new st.heap _ _ mode
        · rename_i hne
          rw [RegFile.get_set_other _ _ _ _ hne]
          have hrb := hconc.regBoxOk r
          cases hk : abs.regBox r with
          | bot => rw [hk] at hrb; exact hrb
          | top => trivial
          | known f =>
              rw [hk] at hrb
              rcases hrb with ⟨a, hptr, hld⟩
              have hlt : a < st.heap.boxes.length := hconc.closed.regsClosed r a hptr
              refine ⟨a, hptr, ?_⟩
              rw [Heap.allocPair_preserves_old_loadSlot0 st.heap _ _ mode a hlt]
              exact hld
      · intro r hr; simp only [transferInstr] at hr
        split at hr
        · rename_i heq; subst heq
          refine ⟨st.heap.boxes.length, {
            regIsPtr := by rw [RegFile.get_set_same]; rfl
            inBounds := by rw [hlenNew]; exact Nat.lt_succ_self _
            noRegAlias := fun r' hr' => by
              rw [RegFile.get_set_other _ _ _ _ hr']
              intro hptr
              exact Nat.lt_irrefl _ (hconc.closed.regsClosed r' st.heap.boxes.length hptr)
            noSlotRef := fun s hs => by
              exact Nat.lt_irrefl _ (hconc.closed.slotsClosed s st.heap.boxes.length hs)
            noBoxRef := fun b obj hb => by
              by_cases hlt : b < st.heap.boxes.length
              · have hget : (st.heap.allocPair (RegFile.get st.regs cp) (RegFile.get st.regs ep) mode).2.boxes[b]? = st.heap.boxes[b]? :=
                  Heap.allocPair_preserves_old_box st.heap _ _ mode b hlt
                rw [hget] at hb
                have ⟨h0, h1⟩ := hconc.closed.boxesClosed b obj hb
                exact ⟨fun ha => Nat.lt_irrefl _ (h0 _ ha), fun ha => Nat.lt_irrefl _ (h1 _ ha)⟩
              · by_cases heq : b = st.heap.boxes.length
                · subst heq
                  have hget : (st.heap.allocPair (RegFile.get st.regs cp) (RegFile.get st.regs ep) mode).2.boxes[st.heap.boxes.length]? =
                      some { slot0 := RegFile.get st.regs cp, slot1 := RegFile.get st.regs ep,
                             rc := 1, rcMode := mode, wiped := false } :=
                    Heap.allocPair_getBox_new st.heap _ _ mode
                  rw [hget] at hb; cases hb
                  exact ⟨fun ha => Nat.lt_irrefl _ (hconc.closed.regsClosed cp _ ha),
                         fun ha => Nat.lt_irrefl _ (hconc.closed.regsClosed ep _ ha)⟩
                · have hgt : (st.heap.allocPair (RegFile.get st.regs cp) (RegFile.get st.regs ep) mode).2.boxes.length ≤ b := by rw [hlenNew]; exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq))
                  rw [List.getElem?_eq_none hgt] at hb; cases hb
          }⟩
        · rename_i hndst
          split at hr
          · cases hr
          · rename_i hncpep
            have hncp : cp ≠ r := fun h => hncpep (by simp [h])
            have hnep : ep ≠ r := fun h => hncpep (by simp [h])
            rcases hconc.nonEscOk r hr with ⟨a, ha⟩
            refine ⟨a, {
              regIsPtr := by rw [RegFile.get_set_other _ _ _ _ hndst]; exact ha.regIsPtr
              inBounds := by rw [hlenNew]; exact Nat.lt_succ_of_lt ha.inBounds
              noRegAlias := fun r' hr' => by
                by_cases h : r' = dst
                · subst h; rw [RegFile.get_set_same]; intro hc; cases hc; exact Nat.lt_irrefl _ ha.inBounds
                · rw [RegFile.get_set_other _ _ _ _ h]; exact ha.noRegAlias r' hr'
              noSlotRef := ha.noSlotRef
              noBoxRef := fun b obj hb => by
                by_cases hlt : b < st.heap.boxes.length
                · have hget : (st.heap.allocPair (RegFile.get st.regs cp) (RegFile.get st.regs ep) mode).2.boxes[b]? = st.heap.boxes[b]? :=
                    Heap.allocPair_preserves_old_box st.heap _ _ mode b hlt
                  rw [hget] at hb; exact ha.noBoxRef b obj hb
                · by_cases heq : b = st.heap.boxes.length
                  · subst heq
                    have hget : (st.heap.allocPair (RegFile.get st.regs cp) (RegFile.get st.regs ep) mode).2.boxes[st.heap.boxes.length]? =
                        some { slot0 := RegFile.get st.regs cp, slot1 := RegFile.get st.regs ep,
                               rc := 1, rcMode := mode, wiped := false } :=
                      Heap.allocPair_getBox_new st.heap _ _ mode
                    rw [hget] at hb; cases hb
                    exact ⟨ha.noRegAlias cp hncp, ha.noRegAlias ep hnep⟩
                  · have hgt : (st.heap.allocPair (RegFile.get st.regs cp) (RegFile.get st.regs ep) mode).2.boxes.length ≤ b := by rw [hlenNew]; exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq))
                    rw [List.getElem?_eq_none hgt] at hb; cases hb
            }⟩
  | boxAlloc dst =>
      simp only [stepInstr, Except.ok.injEq] at hstep; subst hstep
      have hlenNew : st.heap.allocBox.2.boxes.length = st.heap.boxes.length + 1 := by
        simp [Heap.allocBox]
      refine ⟨?_, ?_, ?_, hconc.slotOk, ?_⟩
      · exact {
          regsClosed := fun r a hr => by
            rw [hlenNew]
            by_cases heq : r = dst
            · subst heq; rw [RegFile.get_set_same] at hr; cases hr; exact Nat.lt_succ_self _
            · rw [RegFile.get_set_other _ _ _ _ heq] at hr
              exact Nat.lt_succ_of_lt (hconc.closed.regsClosed r a hr)
          slotsClosed := fun s a hs => by
            rw [hlenNew]; exact Nat.lt_succ_of_lt (hconc.closed.slotsClosed s a hs)
          boxesClosed := fun b obj hb => by
            rw [hlenNew]
            by_cases hlt : b < st.heap.boxes.length
            · have hget : st.heap.allocBox.2.boxes[b]? = st.heap.boxes[b]? :=
                Heap.allocBox_preserves_old_box st.heap b hlt
              rw [hget] at hb
              have ⟨h0, h1⟩ := hconc.closed.boxesClosed b obj hb
              exact ⟨fun a ha => Nat.lt_succ_of_lt (h0 a ha), fun a ha => Nat.lt_succ_of_lt (h1 a ha)⟩
            · by_cases heq : b = st.heap.boxes.length
              · subst heq
                have hget : st.heap.allocBox.2.boxes[st.heap.boxes.length]? =
                    some { slot0 := .vNull, slot1 := .vNull, rc := 1, rcMode := .none, wiped := false } := by
                  simp [Heap.allocBox]
                rw [hget] at hb; cases hb
                exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
              · have hgt : st.heap.allocBox.2.boxes.length ≤ b := by rw [hlenNew]; exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq))
                rw [List.getElem?_eq_none hgt] at hb; cases hb
        }
      · intro r; simp only [transferInstr, updFn]; split
        · trivial
        · rename_i hne; rw [RegFile.get_set_other _ _ _ _ hne]; exact hconc.regSymOk r
      · intro r; simp only [transferInstr, updFn]; split
        · trivial
        · rename_i hne
          rw [RegFile.get_set_other _ _ _ _ hne]
          have hrb := hconc.regBoxOk r
          cases hk : abs.regBox r with
          | bot => rw [hk] at hrb; exact hrb
          | top => trivial
          | known f =>
              rw [hk] at hrb
              rcases hrb with ⟨a, hptr, hld⟩
              have hlt : a < st.heap.boxes.length := hconc.closed.regsClosed r a hptr
              refine ⟨a, hptr, ?_⟩
              rw [Heap.allocBox_preserves_old_loadSlot0 st.heap a hlt]
              exact hld
      · intro r hr; simp only [transferInstr, updFn] at hr
        split at hr
        · rename_i heq; subst heq
          refine ⟨st.heap.boxes.length, {
            regIsPtr := by rw [RegFile.get_set_same]; rfl
            inBounds := by rw [hlenNew]; exact Nat.lt_succ_self _
            noRegAlias := fun r' hr' => by
              rw [RegFile.get_set_other _ _ _ _ hr']
              intro hptr
              exact Nat.lt_irrefl _ (hconc.closed.regsClosed r' st.heap.boxes.length hptr)
            noSlotRef := fun s hs => by
              exact Nat.lt_irrefl _ (hconc.closed.slotsClosed s st.heap.boxes.length hs)
            noBoxRef := fun b obj hb => by
              by_cases hlt : b < st.heap.boxes.length
              · have hget : st.heap.allocBox.2.boxes[b]? = st.heap.boxes[b]? :=
                  Heap.allocBox_preserves_old_box st.heap b hlt
                rw [hget] at hb
                have ⟨h0, h1⟩ := hconc.closed.boxesClosed b obj hb
                exact ⟨fun ha => Nat.lt_irrefl _ (h0 _ ha), fun ha => Nat.lt_irrefl _ (h1 _ ha)⟩
              · by_cases heq : b = st.heap.boxes.length
                · subst heq
                  have hget : st.heap.allocBox.2.boxes[st.heap.boxes.length]? =
                      some { slot0 := .vNull, slot1 := .vNull, rc := 1, rcMode := .none, wiped := false } := by
                    simp [Heap.allocBox]
                  rw [hget] at hb; cases hb
                  exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
                · have hgt : st.heap.allocBox.2.boxes.length ≤ b := by rw [hlenNew]; exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq))
                  rw [List.getElem?_eq_none hgt] at hb; cases hb
          }⟩
        · rename_i hndst
          rcases hconc.nonEscOk r hr with ⟨a, ha⟩
          refine ⟨a, {
            regIsPtr := by rw [RegFile.get_set_other _ _ _ _ hndst]; exact ha.regIsPtr
            inBounds := by rw [hlenNew]; exact Nat.lt_succ_of_lt ha.inBounds
            noRegAlias := fun r' hr' => by
              by_cases h : r' = dst
              · subst h; rw [RegFile.get_set_same]; intro hc; cases hc; exact Nat.lt_irrefl _ ha.inBounds
              · rw [RegFile.get_set_other _ _ _ _ h]; exact ha.noRegAlias r' hr'
            noSlotRef := ha.noSlotRef
            noBoxRef := fun b obj hb => by
              by_cases hlt : b < st.heap.boxes.length
              · have hget : st.heap.allocBox.2.boxes[b]? = st.heap.boxes[b]? :=
                  Heap.allocBox_preserves_old_box st.heap b hlt
                rw [hget] at hb; exact ha.noBoxRef b obj hb
              · by_cases heq : b = st.heap.boxes.length
                · subst heq
                  have hget : st.heap.allocBox.2.boxes[st.heap.boxes.length]? =
                      some { slot0 := .vNull, slot1 := .vNull, rc := 1, rcMode := .none, wiped := false } := by
                    simp [Heap.allocBox]
                  rw [hget] at hb; cases hb
                  exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
                · have hgt : st.heap.allocBox.2.boxes.length ≤ b := by rw [hlenNew]; exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq))
                  rw [List.getElem?_eq_none hgt] at hb; cases hb
          }⟩
  | storeBox base val off =>
      simp only [stepInstr] at hstep
      cases hbase : RegFile.get st.regs base with
      | vPtr a =>
          simp only [hbase] at hstep
          cases hwr : st.heap.storeBoxAt a off (RegFile.get st.regs val) with
          | none => simp [hwr] at hstep
          | some h' =>
              simp only [hwr, Except.ok.injEq] at hstep; subst hstep
              have hlen : h'.boxes.length = st.heap.boxes.length :=
                Heap.storeBoxAt_preserves_boxes_len st.heap h' a off _ hwr
              refine ⟨?_, hconc.regSymOk, ?_, hconc.slotOk, ?_⟩
              · exact {
                  regsClosed := fun r a' hr => by rw [hlen]; exact hconc.closed.regsClosed r a' hr
                  slotsClosed := fun s a' hs => by rw [hlen]; exact hconc.closed.slotsClosed s a' hs
                  boxesClosed := fun b obj hb => by
                    rw [hlen]
                    by_cases hba : b = a
                    · subst hba
                      unfold Heap.storeBoxAt at hwr
                      cases hget : st.heap.boxes[b]? with
                      | none => simp [hget] at hwr
                      | some oldObj =>
                          simp only [hget] at hwr
                          split at hwr
                          · cases hwr
                            have hlt := (List.getElem?_eq_some_iff.mp hget).1
                            rw [List.getElem?_set_self hlt] at hb; cases hb
                            have ⟨h0, h1⟩ := hconc.closed.boxesClosed b oldObj hget
                            unfold BoxObj.storeAt
                            split
                            · exact ⟨hconc.closed.regsClosed val, h1⟩
                            · split
                              · exact ⟨fun _ hc => (by cases hc), h1⟩
                              · split
                                · exact ⟨h0, hconc.closed.regsClosed val⟩
                                · exact ⟨h0, h1⟩
                          · simp at hwr
                    · have hget := Heap.storeBoxAt_other_box st.heap h' a b off _ hba hwr
                      unfold Heap.getBox? at hget; rw [hget] at hb
                      exact hconc.closed.boxesClosed b obj hb
                }
              · intro r
                simp only [transferInstr]
                by_cases hrb : r = base
                · subst hrb
                  simp only [↓reduceIte]
                  by_cases hoff0 : off = 0
                  · subst hoff0
                    simp only [beq_self_eq_true, ↓reduceIte]
                    have hval := hconc.regSymOk val
                    cases hk : abs.regSym val with
                    | bot => rw [hk] at hval; exact hval
                    | top => trivial
                    | known f =>
                        rw [hk] at hval; simp only [KnownSym.meetsVal] at hval
                        refine ⟨a, hbase, ?_⟩
                        rw [← hval]
                        exact Heap.storeBoxAt_zero_sets_slot0 st.heap h' a _ hwr
                  · have hbeq0 : (off == 0) = false := by simp [hoff0]
                    simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
                    cases hov : overlapSlot0 off with
                    | true => trivial
                    | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        have hold := hconc.regBoxOk r
                        cases hk : abs.regBox r with
                        | bot => rw [hk] at hold; exact hold
                        | top => trivial
                        | known f =>
                            rw [hk] at hold
                            rcases hold with ⟨a', hptr, hld⟩
                            rw [hbase] at hptr; cases hptr
                            refine ⟨a, hbase, ?_⟩
                            rw [Heap.storeBoxAt_non_overlap_preserves_slot0 st.heap h' a off _ hov hwr]
                            exact hld
                · simp only [hrb, ↓reduceIte]
                  cases hner : abs.nonEsc r with
                  | true =>
                      simp only [↓reduceIte]
                      rcases hconc.nonEscOk r hner with ⟨ar, har⟩
                      have hneAddr : ar ≠ a := by
                        intro heq; subst heq; exact har.noRegAlias base (Ne.symm hrb) hbase
                      have hold := hconc.regBoxOk r
                      cases hk : abs.regBox r with
                      | bot => rw [hk] at hold; exact hold
                      | top => trivial
                      | known f =>
                          rw [hk] at hold
                          rcases hold with ⟨a', hptr, hld⟩
                          rw [har.regIsPtr] at hptr; cases hptr
                          refine ⟨ar, har.regIsPtr, ?_⟩
                          rw [Heap.storeBoxAt_other_loadSlot0 st.heap h' a ar off _ hneAddr hwr]
                          exact hld
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      cases hneb : abs.nonEsc base with
                      | true =>
                          simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                          rcases hconc.nonEscOk base hneb with ⟨ab, hab⟩
                          have hregEq : Val.vPtr a = Val.vPtr ab := hbase.symm.trans hab.regIsPtr
                          have habEq : ab = a := by cases hregEq; rfl
                          rw [habEq] at hab
                          have hold := hconc.regBoxOk r
                          cases hk : abs.regBox r with
                          | bot => rw [hk] at hold; exact hold
                          | top => trivial
                          | known f =>
                              rw [hk] at hold
                              rcases hold with ⟨a', hptr, hld⟩
                              have hneAddr : a' ≠ a := by
                                intro heq; subst heq; exact hab.noRegAlias r hrb hptr
                              refine ⟨a', hptr, ?_⟩
                              rw [Heap.storeBoxAt_other_loadSlot0 st.heap h' a a' off _ hneAddr hwr]
                              exact hld
                      | false =>
                          simp only [Bool.not_false, Bool.true_and]
                          cases hov : overlapSlot0 off with
                          | true => trivial
                          | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte]
                              have hold := hconc.regBoxOk r
                              cases hk : abs.regBox r with
                              | bot => rw [hk] at hold; exact hold
                              | top => trivial
                              | known f =>
                                  rw [hk] at hold
                                  rcases hold with ⟨a', hptr, hld⟩
                                  refine ⟨a', hptr, ?_⟩
                                  by_cases hae : a' = a
                                  · subst hae
                                    rw [Heap.storeBoxAt_non_overlap_preserves_slot0 st.heap h' a' off _ hov hwr]
                                    exact hld
                                  · rw [Heap.storeBoxAt_other_loadSlot0 st.heap h' a a' off _ hae hwr]
                                    exact hld
              · intro r hr; simp only [transferInstr] at hr
                split at hr
                · cases hr
                · rename_i hnval
                  rcases hconc.nonEscOk r hr with ⟨ar, har⟩
                  refine ⟨ar, {
                    regIsPtr := har.regIsPtr
                    inBounds := by rw [hlen]; exact har.inBounds
                    noRegAlias := har.noRegAlias
                    noSlotRef := har.noSlotRef
                    noBoxRef := fun b obj hb => by
                      by_cases hba : b = a
                      · subst hba
                        unfold Heap.storeBoxAt at hwr
                        cases hget : st.heap.boxes[b]? with
                        | none => simp [hget] at hwr
                        | some oldObj =>
                            simp only [hget] at hwr
                            split at hwr
                            · cases hwr
                              have hlt := (List.getElem?_eq_some_iff.mp hget).1
                              rw [List.getElem?_set_self hlt] at hb; cases hb
                              have ⟨h0, h1⟩ := har.noBoxRef b oldObj hget
                              have hvalNe : RegFile.get st.regs val ≠ .vPtr ar :=
                                har.noRegAlias val (Ne.symm hnval)
                              unfold BoxObj.storeAt
                              split
                              · exact ⟨hvalNe, h1⟩
                              · split
                                · exact ⟨fun hc => (by cases hc), h1⟩
                                · split
                                  · exact ⟨h0, hvalNe⟩
                                  · exact ⟨h0, h1⟩
                            · simp at hwr
                      · have hget := Heap.storeBoxAt_other_box st.heap h' a b off _ hba hwr
                        unfold Heap.getBox? at hget; rw [hget] at hb
                        exact har.noBoxRef b obj hb
                  }⟩
      | vInt _ | vBool _ | vSym _ | vEnv _ | vNull => simp [hbase] at hstep
  | loadBoxSlot0 dst base =>
      simp only [stepInstr] at hstep
      cases hbase : RegFile.get st.regs base with
      | vPtr a =>
          simp only [hbase] at hstep
          cases hld : st.heap.loadBoxSlot0 a with
          | none => simp [hld] at hstep
          | some v =>
              simp only [hld, Except.ok.injEq] at hstep; subst hstep
              have hvBox : ∃ obj, st.heap.boxes[a]? = some obj ∧ obj.slot0 = v :=
                heap_loadBoxSlot0_some_box st.heap a v hld
              rcases hvBox with ⟨obj, hobj, hvEq⟩
              refine ⟨heapClosed_reg_set hconc.closed dst v (fun a' ha' => (hconc.closed.boxesClosed a obj hobj).1 a' (hvEq.trans ha')), ?_, ?_, hconc.slotOk, ?_⟩
              · intro r; simp only [transferInstr, updFn]; split
                · rename_i heq; subst heq; rw [RegFile.get_set_same]
                  have hrb := hconc.regBoxOk base
                  cases hk : abs.regBox base with
                  | bot => rw [hk] at hrb; exact hrb
                  | top => trivial
                  | known f =>
                      rw [hk] at hrb
                      rcases hrb with ⟨a', hptr, hld'⟩
                      rw [hbase] at hptr; cases hptr
                      rw [hld] at hld'; cases hld'; rfl
                · rename_i hne; rw [RegFile.get_set_other _ _ _ _ hne]; exact hconc.regSymOk r
              · intro r; simp only [transferInstr, updFn]; split
                · trivial
                · rename_i hne; rw [RegFile.get_set_other _ _ _ _ hne]; exact hconc.regBoxOk r
              · intro r hr; simp only [transferInstr, updFn] at hr
                split at hr
                · cases hr
                · rename_i hne
                  rcases hconc.nonEscOk r hr with ⟨ar, har⟩
                  have hvNe : v ≠ .vPtr ar := by rw [← hvEq]; exact (har.noBoxRef a obj hobj).1
                  exact ⟨ar, nonEscOwned_reg_set_nonptr har dst v hne hvNe⟩
      | vInt _ | vBool _ | vSym _ | vEnv _ | vNull => simp [hbase] at hstep
  | loadBoxSlot1 dst base =>
      simp only [stepInstr] at hstep
      cases hbase : RegFile.get st.regs base with
      | vPtr a =>
          simp only [hbase] at hstep
          cases hld : st.heap.loadBoxSlot1 a with
          | none => simp [hld] at hstep
          | some v =>
              simp only [hld, Except.ok.injEq] at hstep; subst hstep
              have hvBox : ∃ obj, st.heap.boxes[a]? = some obj ∧ obj.slot1 = v :=
                heap_loadBoxSlot1_some_box st.heap a v hld
              rcases hvBox with ⟨obj, hobj, hvEq⟩
              refine ⟨heapClosed_reg_set hconc.closed dst v (fun a' ha' => (hconc.closed.boxesClosed a obj hobj).2 a' (hvEq.trans ha')), ?_, ?_, hconc.slotOk, ?_⟩
              · intro r; simp only [transferInstr, updFn]; split
                · trivial
                · rename_i hne; rw [RegFile.get_set_other _ _ _ _ hne]; exact hconc.regSymOk r
              · intro r; simp only [transferInstr, updFn]; split
                · trivial
                · rename_i hne; rw [RegFile.get_set_other _ _ _ _ hne]; exact hconc.regBoxOk r
              · intro r hr; simp only [transferInstr, updFn] at hr
                split at hr
                · cases hr
                · rename_i hne
                  rcases hconc.nonEscOk r hr with ⟨ar, har⟩
                  have hvNe : v ≠ .vPtr ar := by rw [← hvEq]; exact (har.noBoxRef a obj hobj).2
                  exact ⟨ar, nonEscOwned_reg_set_nonptr har dst v hne hvNe⟩
      | vInt _ | vBool _ | vSym _ | vEnv _ | vNull => simp [hbase] at hstep
  | wipeBox base =>
      simp only [stepInstr] at hstep
      cases hbase : RegFile.get st.regs base with
      | vPtr a =>
          simp only [hbase] at hstep
          cases hwp : st.heap.wipeBox a with
          | none => simp [hwp] at hstep
          | some h' =>
              simp only [hwp, Except.ok.injEq] at hstep; subst hstep
              have hlen : h'.boxes.length = st.heap.boxes.length := by
                unfold Heap.wipeBox at hwp
                cases hget : st.heap.boxes[a]? with
                | none => simp [hget] at hwp
                | some obj =>
                    simp only [hget] at hwp
                    split at hwp
                    · cases hwp; simp
                    · simp at hwp
              refine ⟨?_, hconc.regSymOk, ?_, hconc.slotOk, ?_⟩
              · exact {
                  regsClosed := fun r a' hr => by rw [hlen]; exact hconc.closed.regsClosed r a' hr
                  slotsClosed := fun s a' hs => by rw [hlen]; exact hconc.closed.slotsClosed s a' hs
                  boxesClosed := fun b obj hb => by
                    rw [hlen]
                    unfold Heap.wipeBox at hwp
                    cases hget : st.heap.boxes[a]? with
                    | none => simp [hget] at hwp
                    | some oldObj =>
                        simp only [hget] at hwp
                        split at hwp
                        · cases hwp
                          by_cases hba : b = a
                          · subst hba
                            have hlt := (List.getElem?_eq_some_iff.mp hget).1
                            rw [List.getElem?_set_self hlt] at hb; cases hb
                            exact ⟨fun _ hc => (by cases hc), fun _ hc => (by cases hc)⟩
                          · rw [List.getElem?_set_ne (Ne.symm hba)] at hb
                            exact hconc.closed.boxesClosed b obj hb
                        · simp at hwp
                }
              · intro r; simp only [transferInstr]
                by_cases hrb : r = base
                · subst hrb; simp only [↓reduceIte]; trivial
                · simp only [hrb, ↓reduceIte]
                  cases hner : abs.nonEsc r with
                  | true =>
                      simp only [↓reduceIte]
                      rcases hconc.nonEscOk r hner with ⟨ar, har⟩
                      have hneAddr : ar ≠ a := by
                        intro heq; subst heq; exact har.noRegAlias base (Ne.symm hrb) hbase
                      have hold := hconc.regBoxOk r
                      cases hk : abs.regBox r with
                      | bot => rw [hk] at hold; exact hold
                      | top => trivial
                      | known f =>
                          rw [hk] at hold
                          rcases hold with ⟨a', hptr, hld⟩
                          rw [har.regIsPtr] at hptr; cases hptr
                          refine ⟨ar, har.regIsPtr, ?_⟩
                          rw [Heap.wipeBox_other_loadSlot0 st.heap h' a ar hneAddr hwp]
                          exact hld
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      cases hneb : abs.nonEsc base with
                      | true =>
                          simp only [↓reduceIte]
                          rcases hconc.nonEscOk base hneb with ⟨ab, hab⟩
                          have hregEq : Val.vPtr a = Val.vPtr ab := hbase.symm.trans hab.regIsPtr
                          have habEq : ab = a := by cases hregEq; rfl
                          rw [habEq] at hab
                          have hold := hconc.regBoxOk r
                          cases hk : abs.regBox r with
                          | bot => rw [hk] at hold; exact hold
                          | top => trivial
                          | known f =>
                              rw [hk] at hold
                              rcases hold with ⟨a', hptr, hld⟩
                              have hneAddr : a' ≠ a := by
                                intro heq; subst heq; exact hab.noRegAlias r hrb hptr
                              refine ⟨a', hptr, ?_⟩
                              rw [Heap.wipeBox_other_loadSlot0 st.heap h' a a' hneAddr hwp]
                              exact hld
                      | false => trivial
              · intro r hr
                rcases hconc.nonEscOk r hr with ⟨ar, har⟩
                refine ⟨ar, {
                  regIsPtr := har.regIsPtr
                  inBounds := by rw [hlen]; exact har.inBounds
                  noRegAlias := har.noRegAlias
                  noSlotRef := har.noSlotRef
                  noBoxRef := fun b obj hb => by
                    unfold Heap.wipeBox at hwp
                    cases hget : st.heap.boxes[a]? with
                    | none => simp [hget] at hwp
                    | some oldObj =>
                        simp only [hget] at hwp
                        split at hwp
                        · cases hwp
                          by_cases hba : b = a
                          · subst hba
                            have hlt := (List.getElem?_eq_some_iff.mp hget).1
                            rw [List.getElem?_set_self hlt] at hb; cases hb
                            exact ⟨fun hc => (by cases hc), fun hc => (by cases hc)⟩
                          · rw [List.getElem?_set_ne (Ne.symm hba)] at hb
                            exact har.noBoxRef b obj hb
                        · simp at hwp
                }⟩
      | vInt _ | vBool _ | vSym _ | vEnv _ | vNull => simp [hbase] at hstep
  | rcDup base =>
      simp only [stepInstr] at hstep
      cases hbase : RegFile.get st.regs base with
      | vPtr a =>
          simp only [hbase] at hstep
          cases hdup : st.heap.rcDupBox a with
          | none => simp [hdup] at hstep
          | some h' =>
              simp only [hdup, Except.ok.injEq] at hstep; subst hstep
              have hlen : h'.boxes.length = st.heap.boxes.length := by
                unfold Heap.rcDupBox at hdup
                cases hget : st.heap.boxes[a]? with
                | none => simp [hget] at hdup
                | some obj =>
                    simp only [hget] at hdup
                    split at hdup
                    · cases hdup; simp
                    · simp at hdup
              refine ⟨?_, hconc.regSymOk, ?_, hconc.slotOk, ?_⟩
              · exact {
                  regsClosed := fun r a' hr => by rw [hlen]; exact hconc.closed.regsClosed r a' hr
                  slotsClosed := fun s a' hs => by rw [hlen]; exact hconc.closed.slotsClosed s a' hs
                  boxesClosed := fun b obj hb => by
                    rw [hlen]
                    unfold Heap.rcDupBox at hdup
                    cases hget : st.heap.boxes[a]? with
                    | none => simp [hget] at hdup
                    | some oldObj =>
                        simp only [hget] at hdup
                        split at hdup
                        · cases hdup
                          by_cases hba : b = a
                          · subst hba
                            have hlt := (List.getElem?_eq_some_iff.mp hget).1
                            rw [List.getElem?_set_self hlt] at hb; cases hb
                            exact hconc.closed.boxesClosed b oldObj hget
                          · rw [List.getElem?_set_ne (Ne.symm hba)] at hb
                            exact hconc.closed.boxesClosed b obj hb
                        · simp at hdup
                }
              · intro r
                simp only [transferInstr]
                have hold := hconc.regBoxOk r
                cases hk : abs.regBox r with
                | bot => rw [hk] at hold; exact hold
                | top => trivial
                | known f =>
                    rw [hk] at hold
                    rcases hold with ⟨a', hptr, hld⟩
                    refine ⟨a', hptr, ?_⟩
                    rw [Heap.rcDupBox_preserves_loadSlot0 st.heap h' a a' hdup]
                    exact hld
              · intro r hr
                rcases hconc.nonEscOk r hr with ⟨ar, har⟩
                refine ⟨ar, {
                  regIsPtr := har.regIsPtr
                  inBounds := by rw [hlen]; exact har.inBounds
                  noRegAlias := har.noRegAlias
                  noSlotRef := har.noSlotRef
                  noBoxRef := fun b obj hb => by
                    unfold Heap.rcDupBox at hdup
                    cases hget : st.heap.boxes[a]? with
                    | none => simp [hget] at hdup
                    | some oldObj =>
                        simp only [hget] at hdup
                        split at hdup
                        · cases hdup
                          by_cases hba : b = a
                          · subst hba
                            have hlt := (List.getElem?_eq_some_iff.mp hget).1
                            rw [List.getElem?_set_self hlt] at hb; cases hb
                            exact har.noBoxRef b oldObj hget
                          · rw [List.getElem?_set_ne (Ne.symm hba)] at hb
                            exact har.noBoxRef b obj hb
                        · simp at hdup
                }⟩
      | vInt _ | vBool _ | vSym _ | vEnv _ | vNull => simp [hbase] at hstep
  | rcDrop base =>
      simp only [stepInstr] at hstep
      cases hbase : RegFile.get st.regs base with
      | vPtr a =>
          simp only [hbase] at hstep
          cases hdrop : st.heap.rcDropBox a with
          | none => simp [hdrop] at hstep
          | some h' =>
              simp only [hdrop, Except.ok.injEq] at hstep; subst hstep
              have hboxesEq := heap_rcDropBox_boxes st.heap h' a hdrop
              rcases hboxesEq with ⟨oldObj, hgetOld, hboxesSet⟩
              have hlen : h'.boxes.length = st.heap.boxes.length := by
                rw [hboxesSet]; simp
              refine ⟨?_, hconc.regSymOk, ?_, hconc.slotOk, ?_⟩
              · exact {
                  regsClosed := fun r a' hr => by rw [hlen]; exact hconc.closed.regsClosed r a' hr
                  slotsClosed := fun s a' hs => by rw [hlen]; exact hconc.closed.slotsClosed s a' hs
                  boxesClosed := fun b obj hb => by
                    rw [hlen]; rw [hboxesSet] at hb
                    by_cases hba : b = a
                    · subst hba
                      have hlt := (List.getElem?_eq_some_iff.mp hgetOld).1
                      rw [List.getElem?_set_self hlt] at hb; cases hb
                      exact hconc.closed.boxesClosed b oldObj hgetOld
                    · rw [List.getElem?_set_ne (Ne.symm hba)] at hb
                      exact hconc.closed.boxesClosed b obj hb
                }
              · intro r; simp only [transferInstr]
                by_cases hrb : r = base
                · subst hrb; simp only [↓reduceIte]; trivial
                · simp only [hrb, ↓reduceIte]
                  cases hner : abs.nonEsc r with
                  | true =>
                      simp only [↓reduceIte]
                      rcases hconc.nonEscOk r hner with ⟨ar, har⟩
                      have hneAddr : ar ≠ a := by
                        intro heq; subst heq; exact har.noRegAlias base (Ne.symm hrb) hbase
                      have hold := hconc.regBoxOk r
                      cases hk : abs.regBox r with
                      | bot => rw [hk] at hold; exact hold
                      | top => trivial
                      | known f =>
                          rw [hk] at hold
                          rcases hold with ⟨a', hptr, hld⟩
                          rw [har.regIsPtr] at hptr; cases hptr
                          refine ⟨ar, har.regIsPtr, ?_⟩
                          rw [Heap.rcDropBox_other_loadSlot0 st.heap h' a ar hneAddr hdrop]
                          exact hld
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      cases hneb : abs.nonEsc base with
                      | true =>
                          simp only [↓reduceIte]
                          rcases hconc.nonEscOk base hneb with ⟨ab, hab⟩
                          have hregEq : Val.vPtr a = Val.vPtr ab := hbase.symm.trans hab.regIsPtr
                          have habEq : ab = a := by cases hregEq; rfl
                          rw [habEq] at hab
                          have hold := hconc.regBoxOk r
                          cases hk : abs.regBox r with
                          | bot => rw [hk] at hold; exact hold
                          | top => trivial
                          | known f =>
                              rw [hk] at hold
                              rcases hold with ⟨a', hptr, hld⟩
                              have hneAddr : a' ≠ a := by
                                intro heq; subst heq; exact hab.noRegAlias r hrb hptr
                              refine ⟨a', hptr, ?_⟩
                              rw [Heap.rcDropBox_other_loadSlot0 st.heap h' a a' hneAddr hdrop]
                              exact hld
                      | false => trivial
              · intro r hr; simp only [transferInstr] at hr
                split at hr
                · cases hr
                · rcases hconc.nonEscOk r hr with ⟨ar, har⟩
                  refine ⟨ar, {
                    regIsPtr := har.regIsPtr
                    inBounds := by rw [hlen]; exact har.inBounds
                    noRegAlias := har.noRegAlias
                    noSlotRef := har.noSlotRef
                    noBoxRef := fun b obj hb => by
                      rw [hboxesSet] at hb
                      by_cases hba : b = a
                      · subst hba
                        have hlt := (List.getElem?_eq_some_iff.mp hgetOld).1
                        rw [List.getElem?_set_self hlt] at hb; cases hb
                        exact har.noBoxRef b oldObj hgetOld
                      · rw [List.getElem?_set_ne (Ne.symm hba)] at hb
                        exact har.noBoxRef b obj hb
                  }⟩
      | vInt _ | vBool _ | vSym _ | vEnv _ | vNull => simp [hbase] at hstep
  | callIndirect dst fnReg envReg args =>
      simp only [stepInstr] at hstep
      cases hfn : RegFile.get st.regs fnReg with
      | vSym sym =>
          simp only [hfn, Except.ok.injEq] at hstep; subst hstep
          let res := ct sym (RegFile.get st.regs envReg) (args.map (RegFile.get st.regs)) st.heap
          have hmono := hct.boxesMono sym (RegFile.get st.regs envReg) (args.map (RegFile.get st.regs)) st.heap
          have hcl := hct.retClosed sym (RegFile.get st.regs envReg) (args.map (RegFile.get st.regs)) st.heap
            (hconc.closed.regsClosed envReg)
            (fun v hv a ha => by
              rcases List.mem_map.mp hv with ⟨r', _, hr'⟩
              rw [← hr'] at ha; exact hconc.closed.regsClosed r' a ha)
            hconc.closed.boxesClosed
          refine ⟨?_, ?_, ?_, hconc.slotOk, ?_⟩
          · exact {
              regsClosed := fun r a hr => by
                by_cases heq : r = dst
                · subst heq; rw [RegFile.get_set_same] at hr; exact hcl.1 a hr
                · rw [RegFile.get_set_other _ _ _ _ heq] at hr
                  exact Nat.lt_of_lt_of_le (hconc.closed.regsClosed r a hr) hmono
              slotsClosed := fun s a hs =>
                Nat.lt_of_lt_of_le (hconc.closed.slotsClosed s a hs) hmono
              boxesClosed := hcl.2
            }
          · intro r; simp only [transferInstr, updFn]; split
            · trivial
            · rename_i hne; rw [RegFile.get_set_other _ _ _ _ hne]; exact hconc.regSymOk r
          · intro r; simp only [transferInstr]
            split
            · trivial
            · rename_i hnotEsc
              cases hner : abs.nonEsc r with
              | false => trivial
              | true =>
                  simp only [↓reduceIte]
                  have hndst : r ≠ dst := fun h => hnotEsc (by simp [h])
                  have hnenv : envReg ≠ r := fun h => hnotEsc (by simp [h])
                  have hnargs : r ∉ args := by
                    have hfc : args.contains r = false := by
                      cases hc : args.contains r
                      · rfl
                      · exfalso; exact hnotEsc (by simp only [hc, Bool.or_true])
                    exact list_contains_eq_false_not_mem args r hfc
                  rcases hconc.nonEscOk r hner with ⟨ar, har⟩
                  have hiso := hct.nonEscIsolated sym (RegFile.get st.regs envReg)
                    (args.map (RegFile.get st.regs)) st.heap ar har.inBounds
                    (har.noRegAlias envReg hnenv)
                    (fun v hv => by
                      rcases List.mem_map.mp hv with ⟨r', hr', hveq⟩
                      rw [← hveq]
                      exact har.noRegAlias r' (fun heq => hnargs (heq ▸ hr')))
                    har.noBoxRef
                  have hold := hconc.regBoxOk r
                  cases hk : abs.regBox r with
                  | bot => rw [hk] at hold; exact hold
                  | top => trivial
                  | known f =>
                      rw [hk] at hold
                      rcases hold with ⟨a', hptr, hld⟩
                      rw [har.regIsPtr] at hptr; cases hptr
                      refine ⟨ar, by rw [RegFile.get_set_other _ _ _ _ hndst]; exact har.regIsPtr, ?_⟩
                      unfold Heap.loadBoxSlot0
                      have hget := hiso.1
                      unfold Heap.getBox? at hget
                      rw [hget]; exact hld
          · intro r hr; simp only [transferInstr] at hr
            split at hr
            · cases hr
            · rename_i hnotEsc
              have hndst : r ≠ dst := fun h => hnotEsc (by simp [h])
              have hnenv : envReg ≠ r := fun h => hnotEsc (by simp [h])
              have hnargs : r ∉ args := by
                have hfc : args.contains r = false := by
                  cases hc : args.contains r
                  · rfl
                  · exfalso; exact hnotEsc (by simp only [hc, Bool.or_true])
                exact list_contains_eq_false_not_mem args r hfc
              rcases hconc.nonEscOk r hr with ⟨ar, har⟩
              have hiso := hct.nonEscIsolated sym (RegFile.get st.regs envReg)
                (args.map (RegFile.get st.regs)) st.heap ar har.inBounds
                (har.noRegAlias envReg hnenv)
                (fun v hv => by
                  rcases List.mem_map.mp hv with ⟨r', hr', hveq⟩
                  rw [← hveq]
                  exact har.noRegAlias r' (fun heq => hnargs (heq ▸ hr')))
                har.noBoxRef
              refine ⟨ar, {
                regIsPtr := by rw [RegFile.get_set_other _ _ _ _ hndst]; exact har.regIsPtr
                inBounds := Nat.lt_of_lt_of_le har.inBounds hmono
                noRegAlias := fun r' hr' => by
                  by_cases h : r' = dst
                  · subst h; rw [RegFile.get_set_same]; exact hiso.2.1
                  · rw [RegFile.get_set_other _ _ _ _ h]; exact har.noRegAlias r' hr'
                noSlotRef := har.noSlotRef
                noBoxRef := hiso.2.2
              }⟩
      | vInt _ | vBool _ | vPtr _ | vEnv _ | vNull => simp [hfn] at hstep
  | callDirect dst sym envReg args =>
      simp only [stepInstr, Except.ok.injEq] at hstep; subst hstep
      let res := ct sym (RegFile.get st.regs envReg) (args.map (RegFile.get st.regs)) st.heap
      have hmono := hct.boxesMono sym (RegFile.get st.regs envReg) (args.map (RegFile.get st.regs)) st.heap
      have hcl := hct.retClosed sym (RegFile.get st.regs envReg) (args.map (RegFile.get st.regs)) st.heap
        (hconc.closed.regsClosed envReg)
        (fun v hv a ha => by
          rcases List.mem_map.mp hv with ⟨r', _, hr'⟩
          rw [← hr'] at ha; exact hconc.closed.regsClosed r' a ha)
        hconc.closed.boxesClosed
      refine ⟨?_, ?_, ?_, hconc.slotOk, ?_⟩
      · exact {
          regsClosed := fun r a hr => by
            by_cases heq : r = dst
            · subst heq; rw [RegFile.get_set_same] at hr; exact hcl.1 a hr
            · rw [RegFile.get_set_other _ _ _ _ heq] at hr
              exact Nat.lt_of_lt_of_le (hconc.closed.regsClosed r a hr) hmono
          slotsClosed := fun s a hs =>
            Nat.lt_of_lt_of_le (hconc.closed.slotsClosed s a hs) hmono
          boxesClosed := hcl.2
        }
      · intro r; simp only [transferInstr, updFn]; split
        · trivial
        · rename_i hne; rw [RegFile.get_set_other _ _ _ _ hne]; exact hconc.regSymOk r
      · intro r; simp only [transferInstr]
        split
        · trivial
        · rename_i hnotEsc
          cases hner : abs.nonEsc r with
          | false => trivial
          | true =>
              simp only [↓reduceIte]
              have hndst : r ≠ dst := fun h => hnotEsc (by simp [h])
              have hnenv : envReg ≠ r := fun h => hnotEsc (by simp [h])
              have hnargs : r ∉ args := by
                have hfc : args.contains r = false := by
                  cases hc : args.contains r
                  · rfl
                  · exfalso; exact hnotEsc (by simp only [hc, Bool.or_true])
                exact list_contains_eq_false_not_mem args r hfc
              rcases hconc.nonEscOk r hner with ⟨ar, har⟩
              have hiso := hct.nonEscIsolated sym (RegFile.get st.regs envReg)
                (args.map (RegFile.get st.regs)) st.heap ar har.inBounds
                (har.noRegAlias envReg hnenv)
                (fun v hv => by
                  rcases List.mem_map.mp hv with ⟨r', hr', hveq⟩
                  rw [← hveq]
                  exact har.noRegAlias r' (fun heq => hnargs (heq ▸ hr')))
                har.noBoxRef
              have hold := hconc.regBoxOk r
              cases hk : abs.regBox r with
              | bot => rw [hk] at hold; exact hold
              | top => trivial
              | known f =>
                  rw [hk] at hold
                  rcases hold with ⟨a', hptr, hld⟩
                  rw [har.regIsPtr] at hptr; cases hptr
                  refine ⟨ar, by rw [RegFile.get_set_other _ _ _ _ hndst]; exact har.regIsPtr, ?_⟩
                  unfold Heap.loadBoxSlot0
                  have hget := hiso.1
                  unfold Heap.getBox? at hget
                  rw [hget]; exact hld
      · intro r hr; simp only [transferInstr] at hr
        split at hr
        · cases hr
        · rename_i hnotEsc
          have hndst : r ≠ dst := fun h => hnotEsc (by simp [h])
          have hnenv : envReg ≠ r := fun h => hnotEsc (by simp [h])
          have hnargs : r ∉ args := by
            have hfc : args.contains r = false := by
              cases hc : args.contains r
              · rfl
              · exfalso; exact hnotEsc (by simp only [hc, Bool.or_true])
            exact list_contains_eq_false_not_mem args r hfc
          rcases hconc.nonEscOk r hr with ⟨ar, har⟩
          have hiso := hct.nonEscIsolated sym (RegFile.get st.regs envReg)
            (args.map (RegFile.get st.regs)) st.heap ar har.inBounds
            (har.noRegAlias envReg hnenv)
            (fun v hv => by
              rcases List.mem_map.mp hv with ⟨r', hr', hveq⟩
              rw [← hveq]
              exact har.noRegAlias r' (fun heq => hnargs (heq ▸ hr')))
            har.noBoxRef
          refine ⟨ar, {
            regIsPtr := by rw [RegFile.get_set_other _ _ _ _ hndst]; exact har.regIsPtr
            inBounds := Nat.lt_of_lt_of_le har.inBounds hmono
            noRegAlias := fun r' hr' => by
              by_cases h : r' = dst
              · subst h; rw [RegFile.get_set_same]; exact hiso.2.1
              · rw [RegFile.get_set_other _ _ _ _ h]; exact har.noRegAlias r' hr'
            noSlotRef := har.noSlotRef
            noBoxRef := hiso.2.2
          }⟩

/-- Preservation across a full basic block instruction sequence. -/
theorem execInstrs_preserves_concretizes (ct : CalleeTable) (hct : CalleeContract ct)
    (abs : AbsState) (st st' : State) (insList : List Instr)
    (hconc : abs.concretizes st)
    (hexec : execInstrs ct st insList = .ok st') :
    (transferInstrs abs insList).concretizes st' := by
  induction insList generalizing abs st with
  | nil =>
      simp [execInstrs] at hexec; subst hexec; exact hconc
  | cons hd tl ih =>
      simp only [execInstrs] at hexec
      cases hstep : stepInstr ct st hd with
      | error e => simp [hstep] at hexec
      | ok st1 =>
          simp only [hstep] at hexec
          have hc1 := stepInstr_preserves_concretizes ct hct abs st st1 hd hconc hstep
          exact ih (transferInstr abs hd) st1 hc1 hexec

/-- Abstract transfer across `IR_JMP` parallel PHI moves `(dst, src)`:
    - Every `dst` receives the source's `regSym` and `regBox` from the pre-jump `abs`.
    - Any register written by `moves` or copied as a `src` loses `nonEsc` (mirroring
      `bad_phi` in `base_is_non_escaping`, `ir_opt_devirt.zed` line 113). -/
def transferPhiMovesAux (origAbs : AbsState) : List (VReg × VReg) → AbsState → AbsState
  | [], acc => acc
  | (dst, src) :: rest, acc =>
      let acc' : AbsState := {
        acc with
        regSym := updFn acc.regSym dst (origAbs.regSym src)
        regBox := updFn acc.regBox dst (origAbs.regBox src)
        nonEsc := fun r => if r = dst || r = src then false else acc.nonEsc r
      }
      transferPhiMovesAux origAbs rest acc'

def transferPhiMoves (abs : AbsState) (moves : List (VReg × VReg)) : AbsState :=
  transferPhiMovesAux abs moves abs

theorem transferPhiMovesAux_preserves_concretizes (origAbs accAbs : AbsState)
    (origRf accRf : RegFile) (slots : SlotFile) (heap : Heap) (trace : List CallEvent)
    (moves : List (VReg × VReg))
    (horig : origAbs.concretizes { regs := origRf, slots := slots, heap := heap, trace := trace })
    (hacc  : accAbs.concretizes  { regs := accRf,  slots := slots, heap := heap, trace := trace })
    (hnonEscOrig : ∀ r, accAbs.nonEsc r = true →
        ∀ p ∈ moves, p.2 ≠ r → RegFile.get origRf p.2 ≠ RegFile.get accRf r) :
    (transferPhiMovesAux origAbs moves accAbs).concretizes
      { regs := applyPhiMovesAux origRf moves accRf, slots := slots, heap := heap, trace := trace } := by
  induction moves generalizing accAbs accRf with
  | nil => exact hacc
  | cons hd tl ih =>
      rcases hd with ⟨dst, src⟩
      simp only [transferPhiMovesAux, applyPhiMovesAux]
      let accAbs' : AbsState := {
        accAbs with
        regSym := updFn accAbs.regSym dst (origAbs.regSym src)
        regBox := updFn accAbs.regBox dst (origAbs.regBox src)
        nonEsc := fun r => if r = dst || r = src then false else accAbs.nonEsc r
      }
      have hacc' : accAbs'.concretizes
          { regs := RegFile.set accRf dst (RegFile.get origRf src),
            slots := slots, heap := heap, trace := trace } := by
        refine ⟨heapClosed_reg_set hacc.closed dst (RegFile.get origRf src) (horig.closed.regsClosed src), ?_, ?_, hacc.slotOk, ?_⟩
        · intro r; simp only [accAbs', updFn]; split
          · rename_i heq; subst heq; rw [RegFile.get_set_same]; exact horig.regSymOk src
          · rename_i hne; rw [RegFile.get_set_other _ _ _ _ hne]; exact hacc.regSymOk r
        · intro r; simp only [accAbs', updFn]; split
          · rename_i heq; subst heq; rw [RegFile.get_set_same]; exact horig.regBoxOk src
          · rename_i hne; rw [RegFile.get_set_other _ _ _ _ hne]; exact hacc.regBoxOk r
        · intro r hr; simp only [accAbs'] at hr
          split at hr
          · cases hr
          · rename_i hnot
            have hndst : r ≠ dst := fun h => hnot (by simp [h])
            have hnsrc : src ≠ r := fun h => hnot (by simp [h])
            rcases hacc.nonEscOk r hr with ⟨a, ha⟩
            have hneVal : RegFile.get origRf src ≠ .vPtr a := by
              rw [← ha.regIsPtr]
              exact hnonEscOrig r hr (dst, src) (List.Mem.head tl) hnsrc
            exact ⟨a, nonEscOwned_reg_set_nonptr ha dst _ hndst hneVal⟩
      apply ih accAbs' (RegFile.set accRf dst (RegFile.get origRf src)) hacc'
      intro r hr p hp hne
      simp only [accAbs'] at hr
      split at hr
      · cases hr
      · rename_i hnot
        have hndst : r ≠ dst := fun h => hnot (by simp [h])
        rw [RegFile.get_set_other _ _ _ _ hndst]
        exact hnonEscOrig r hr p (List.Mem.tail _ hp) hne

/-- Parallel PHI preservation theorem: `applyPhiMoves` preserves `AbsState.concretizes`
    under `transferPhiMoves`, including self-edges `src == dst`. -/
theorem applyPhiMoves_preserves_concretizes (abs : AbsState) (st : State)
    (moves : List (VReg × VReg))
    (hconc : abs.concretizes st) :
    (transferPhiMoves abs moves).concretizes
      { st with regs := applyPhiMoves st.regs moves } := by
  apply transferPhiMovesAux_preserves_concretizes abs abs st.regs st.regs st.slots st.heap st.trace moves hconc hconc
  intro r hr p _ hne
  rcases hconc.nonEscOk r hr with ⟨a, ha⟩
  rw [ha.regIsPtr]
  exact ha.noRegAlias p.2 hne

/-- A sound CFG devirtualization certificate (`ValidDevirtCert fn`):
    assigns an abstract state `inv b` to every basic block `b` such that
    every outgoing `jmp` (through `transferPhiMoves`) and `brIf` edge entails
    the target block's invariant `inv target`. -/
structure ValidDevirtCert (fn : CfgFunc) where
  inv : BlockId → AbsState
  edgeSound : ∀ (b : BlockId) (blk : BasicBlock),
      fn.blocks[b]? = some blk →
      let outAbs := transferInstrs (inv b) blk.body
      match blk.term with
      | .jmp target moves =>
          AbsState.le (transferPhiMoves outAbs moves) (inv target)
      | .brIf _ thenBlk elseBlk =>
          AbsState.le outAbs (inv thenBlk) ∧ AbsState.le outAbs (inv elseBlk)
      | .ret _ | .tailCallIndirect .. | .tailCallDirect .. => True

/-! ============================================================================
    Part 5: Devirtualization Pass, `ir_validate` Gate, `@cryptosafe` & Soundness
    ============================================================================ -/

/-- Exact mirror of `DevirtStats` in `ir_opt_devirt.zed` (lines 27–34). -/
structure DevirtStats where
  callsDevirt          : Nat
  tailCallsDevirt      : Nat
  viaSymAddr           : Nat
  viaClosureSlot0      : Nat
  callsLeftIndirect    : Nat
  fnsSkippedCryptosafe : Nat
  deriving DecidableEq, Repr

/-- Zeroed `DevirtStats` record (`devirt_stats_zero`). -/
def DevirtStats.zero : DevirtStats :=
  { callsDevirt := 0, tailCallsDevirt := 0, viaSymAddr := 0,
    viaClosureSlot0 := 0, callsLeftIndirect := 0, fnsSkippedCryptosafe := 0 }

/-- Component-wise addition (`add_stats`). -/
def DevirtStats.add (a b : DevirtStats) : DevirtStats :=
  { callsDevirt          := a.callsDevirt + b.callsDevirt
    tailCallsDevirt      := a.tailCallsDevirt + b.tailCallsDevirt
    viaSymAddr           := a.viaSymAddr + b.viaSymAddr
    viaClosureSlot0      := a.viaClosureSlot0 + b.viaClosureSlot0
    callsLeftIndirect    := a.callsLeftIndirect + b.callsLeftIndirect
    fnsSkippedCryptosafe := a.fnsSkippedCryptosafe + b.fnsSkippedCryptosafe }

theorem DevirtStats.add_zero_left (a : DevirtStats) : DevirtStats.add .zero a = a := by
  cases a; simp [DevirtStats.add, DevirtStats.zero]

theorem DevirtStats.add_zero_right (a : DevirtStats) : DevirtStats.add a .zero = a := by
  cases a; simp [DevirtStats.add, DevirtStats.zero]

theorem DevirtStats.add_assoc (a b c : DevirtStats) :
    DevirtStats.add (DevirtStats.add a b) c = DevirtStats.add a (DevirtStats.add b c) := by
  cases a; cases b; cases c; simp [DevirtStats.add, Nat.add_assoc]

/-- Rewrites a single instruction when `callIndirect` has a statically proven target
    `abs.regSym fnReg = .known sym`, preserving `dst`, `envReg`, and `args` verbatim. -/
def devirtInstr (abs : AbsState) (ins : Instr) : Instr × DevirtStats :=
  match ins with
  | .callIndirect dst fnReg envReg args =>
      match abs.regSym fnReg with
      | .known sym =>
          (.callDirect dst sym envReg args,
           { DevirtStats.zero with callsDevirt := 1, viaSymAddr := 1 })
      | _ =>
          (ins, { DevirtStats.zero with callsLeftIndirect := 1 })
  | _ => (ins, DevirtStats.zero)

/-- Rewrites a basic block body while threading `transferInstr`. -/
def devirtInstrs (abs : AbsState) : List Instr → List Instr × AbsState × DevirtStats
  | [] => ([], abs, DevirtStats.zero)
  | ins :: rest =>
      let (ins', st1) := devirtInstr abs ins
      let abs1 := transferInstr abs ins
      let (rest', absEnd, st2) := devirtInstrs abs1 rest
      (ins' :: rest', absEnd, DevirtStats.add st1 st2)

/-- Rewrites a terminator when `tailCallIndirect` has a statically proven target
    `abs.regSym fnReg = .known sym`, preserving `envReg` and `args` verbatim. -/
def devirtTerm (abs : AbsState) (term : Term) : Term × DevirtStats :=
  match term with
  | .tailCallIndirect fnReg envReg args =>
      match abs.regSym fnReg with
      | .known sym =>
          (.tailCallDirect sym envReg args,
           { DevirtStats.zero with tailCallsDevirt := 1, viaSymAddr := 1 })
      | _ =>
          (term, { DevirtStats.zero with callsLeftIndirect := 1 })
  | _ => (term, DevirtStats.zero)

/-- Rewrites a single basic block given its entry abstract state `abs`. -/
def devirtBlock (abs : AbsState) (blk : BasicBlock) : BasicBlock × DevirtStats :=
  let (body', absEnd, st1) := devirtInstrs abs blk.body
  let (term', st2) := devirtTerm absEnd blk.term
  ({ blk with body := body', term := term' }, DevirtStats.add st1 st2)

/-- Structural CFG validator mirroring `ir_validate` (checks entry in bounds and all
    branch/jump targets in bounds). -/
def irValidate (fn : CfgFunc) : Bool :=
  let nb := fn.blocks.length
  (fn.entry < nb) &&
  fn.blocks.all fun blk =>
    match blk.term with
    | .jmp target _ => target < nb
    | .brIf _ t e   => t < nb && e < nb
    | _             => true

/-- Rewrites all blocks in `fn` using `inv : BlockId → AbsState`. -/
def devirtBlocksAux (inv : BlockId → AbsState) :
    Nat → List BasicBlock → List BasicBlock × DevirtStats
  | _, [] => ([], DevirtStats.zero)
  | idx, blk :: rest =>
      let (blk', st1) := devirtBlock (inv idx) blk
      let (rest', st2) := devirtBlocksAux inv (idx + 1) rest
      (blk' :: rest', DevirtStats.add st1 st2)

/-- Full Low-ZIR devirtualization pass mirroring `devirt_run` in `ir_opt_devirt.zed`:
    1. Skips `@cryptosafe` functions verbatim (`fnsSkippedCryptosafe = 1`).
    2. Rewrites proven monomorphic `callIndirect` / `tailCallIndirect` sites.
    3. Fail-closes through `irValidate`: if validation fails, returns `(fn, DevirtStats.zero)`. -/
def devirtFunc (fn : CfgFunc) (inv : BlockId → AbsState) : CfgFunc × DevirtStats :=
  if fn.cryptosafe then
    (fn, { DevirtStats.zero with fnsSkippedCryptosafe := 1 })
  else
    let (blocks', stats) := devirtBlocksAux inv 0 fn.blocks
    let cand : CfgFunc := { fn with blocks := blocks' }
    if irValidate cand then (cand, stats) else (fn, DevirtStats.zero)

-- Helper lemmas for `devirtFunc_sound`

theorem devirtInstrs_snd_eq_transferInstrs (abs : AbsState) (insList : List Instr) :
    (devirtInstrs abs insList).2.1 = transferInstrs abs insList := by
  induction insList generalizing abs with
  | nil => rfl
  | cons hd tl ih =>
      simp only [devirtInstrs, transferInstrs]
      exact ih (transferInstr abs hd)

theorem devirtBlocksAux_getElem? (inv : BlockId → AbsState) (base : Nat)
    (blks : List BasicBlock) (i : Nat) :
    (devirtBlocksAux inv base blks).1[i]? =
      (blks[i]?).map (fun blk => (devirtBlock (inv (base + i)) blk).1) := by
  induction blks generalizing base i with
  | nil => simp [devirtBlocksAux]
  | cons hd tl ih =>
      cases i with
      | zero => simp [devirtBlocksAux]
      | succ n =>
          simp only [devirtBlocksAux, List.getElem?_cons_succ]
          rw [ih (base + 1) n]
          have hadd : base + 1 + n = base + (n + 1) := by omega
          rw [hadd]

/-- Single-instruction exact equivalence: rewriting `ins` under a concretized `abs`
    produces the exact same `stepInstr` result (identical state, heap, capture envs,
    and call trace). -/
theorem devirtInstr_exact_step_equiv (ct : CalleeTable) (abs : AbsState) (st : State)
    (ins : Instr) (hconc : abs.concretizes st) :
    stepInstr ct st (devirtInstr abs ins).1 = stepInstr ct st ins := by
  cases ins with
  | callIndirect dst fnReg envReg args =>
      simp only [devirtInstr]
      cases hk : abs.regSym fnReg with
      | bot => rfl
      | top => rfl
      | known sym =>
          have hsym := hconc.regSymOk fnReg
          rw [hk] at hsym
          simp only [KnownSym.meetsVal] at hsym
          exact (stepInstr_callIndirect_eq_callDirect ct st dst fnReg envReg args sym hsym).symm
  | constInt _ _ | constBool _ _ | symAddrPc32 _ _ | symAddrAbs64 _ _
  | select _ _ _ _ | storeLocal _ _ | loadLocal _ _ | allocEnv _ _
  | boxPair _ _ _ _ | boxAlloc _ | storeBox _ _ _ | loadBoxSlot0 _ _
  | loadBoxSlot1 _ _ | wipeBox _ | rcDup _ | rcDrop _ | callDirect _ _ _ _ =>
      rfl

/-- Basic-block body exact equivalence: `execInstrs` on the devirtualized body is
    bit-for-bit identical to `execInstrs` on the original body. -/
theorem devirtInstrs_exact_equiv (ct : CalleeTable) (hct : CalleeContract ct)
    (abs : AbsState) (st : State) (insList : List Instr)
    (hconc : abs.concretizes st) :
    execInstrs ct st (devirtInstrs abs insList).1 = execInstrs ct st insList := by
  induction insList generalizing abs st with
  | nil => rfl
  | cons hd tl ih =>
      simp only [devirtInstrs, execInstrs]
      rw [devirtInstr_exact_step_equiv ct abs st hd hconc]
      cases hstep : stepInstr ct st hd with
      | error e => rfl
      | ok st1 =>
          have hc1 := stepInstr_preserves_concretizes ct hct abs st st1 hd hconc hstep
          exact ih (transferInstr abs hd) st1 hc1

/-- Terminator exact equivalence: `stepTerm` on the devirtualized terminator is
    bit-for-bit identical to `stepTerm` on the original terminator. -/
theorem devirtTerm_exact_equiv (ct : CalleeTable) (abs : AbsState) (st : State)
    (term : Term) (hconc : abs.concretizes st) :
    stepTerm ct st (devirtTerm abs term).1 = stepTerm ct st term := by
  cases term with
  | tailCallIndirect fnReg envReg args =>
      simp only [devirtTerm]
      cases hk : abs.regSym fnReg with
      | bot => rfl
      | top => rfl
      | known sym =>
          have hsym := hconc.regSymOk fnReg
          rw [hk] at hsym
          simp only [KnownSym.meetsVal] at hsym
          exact (stepTerm_tailCallIndirect_eq_tailCallDirect ct st fnReg envReg args sym hsym).symm
  | ret _ | jmp _ _ | brIf _ _ _ | tailCallDirect _ _ _ =>
      rfl

/-- Multi-step CFG bisimulation across arbitrary branches, PHI joins, and loops. -/
theorem execCfg_devirt_exact_equiv (ct : CalleeTable) (hct : CalleeContract ct)
    (fn : CfgFunc) (cert : ValidDevirtCert fn) (fuel : Nat) (curBlk : BlockId) (st : State)
    (hconc : (cert.inv curBlk).concretizes st) :
    execCfg ct { fn with blocks := (devirtBlocksAux cert.inv 0 fn.blocks).1 } fuel curBlk st =
      execCfg ct fn fuel curBlk st := by
  induction fuel generalizing curBlk st with
  | zero => rfl
  | succ n ih =>
      unfold execCfg
      rw [devirtBlocksAux_getElem? cert.inv 0 fn.blocks curBlk]
      simp only [Nat.zero_add]
      cases hblk : fn.blocks[curBlk]? with
      | none => rfl
      | some blk =>
          simp only [Option.map_some, devirtBlock]
          rw [devirtInstrs_exact_equiv ct hct (cert.inv curBlk) st blk.body hconc]
          cases hbody : execInstrs ct st blk.body with
          | error e => rfl
          | ok st1 =>
              simp only
              have hc1 : (transferInstrs (cert.inv curBlk) blk.body).concretizes st1 :=
                execInstrs_preserves_concretizes ct hct (cert.inv curBlk) st st1 blk.body hconc hbody
              rw [devirtInstrs_snd_eq_transferInstrs]
              rw [devirtTerm_exact_equiv ct (transferInstrs (cert.inv curBlk) blk.body) st1 blk.term hc1]
              have hedge := cert.edgeSound curBlk blk hblk
              cases hterm : blk.term with
              | ret _ => rfl
              | tailCallIndirect fnReg _ _ =>
                  simp only [stepTerm]
                  cases RegFile.get st1.regs fnReg <;> rfl
              | tailCallDirect _ _ _ => rfl
              | jmp target moves =>
                  simp only [hterm] at hedge
                  simp only [stepTerm]
                  have hcPhi := applyPhiMoves_preserves_concretizes _ st1 moves hc1
                  have hcTgt := AbsState.concretizes_mono hedge hcPhi
                  exact ih target _ hcTgt
              | brIf cond thenBlk elseBlk =>
                  simp only [hterm] at hedge
                  simp only [stepTerm]
                  cases RegFile.get st1.regs cond with
                  | vBool b =>
                      cases b with
                      | true  => exact ih thenBlk st1 (AbsState.concretizes_mono hedge.1 hc1)
                      | false => exact ih elseBlk st1 (AbsState.concretizes_mono hedge.2 hc1)
                  | vInt _ | vSym _ | vPtr _ | vEnv _ | vNull => rfl

/-- MASTER SOUNDNESS THEOREM (`devirtFunc_sound`):
    For any Low-ZIR function `fn`, sound CFG certificate `cert`, memory-safe callee table `ct`,
    initial state `st` satisfying `cert.inv fn.entry`, and arbitrary execution fuel `fuel`,
    running the devirtualized function `(devirtFunc fn cert.inv).1` produces the exact same
    `ExecResult` (bit-identical return value, registers, local slots, closure boxes,
    capture environments, and observable call trace) as running `fn`. -/
theorem devirtFunc_sound (ct : CalleeTable) (hct : CalleeContract ct)
    (fn : CfgFunc) (cert : ValidDevirtCert fn) (fuel : Nat) (st : State)
    (hconc : (cert.inv fn.entry).concretizes st) :
    execFunc ct (devirtFunc fn cert.inv).1 fuel st = execFunc ct fn fuel st := by
  unfold devirtFunc execFunc
  split
  · rfl
  · dsimp only
    split
    · exact execCfg_devirt_exact_equiv ct hct fn cert fuel fn.entry st hconc
    · rfl

/-- Corollary 1: `@cryptosafe` functions are preserved bit-for-bit verbatim with
    `fnsSkippedCryptosafe = 1`. -/
theorem devirtFunc_cryptosafe_noop (fn : CfgFunc) (inv : BlockId → AbsState)
    (hcs : fn.cryptosafe = true) :
    devirtFunc fn inv = (fn, { DevirtStats.zero with fnsSkippedCryptosafe := 1 }) := by
  simp [devirtFunc, hcs]

/-- Corollary 2: Fail-closed `irValidate` gate returns `(fn, DevirtStats.zero)` verbatim
    whenever the candidate fails structural validation. -/
theorem devirtFunc_fail_closed_on_invalid (fn : CfgFunc) (inv : BlockId → AbsState)
    (hnotcs : fn.cryptosafe = false)
    (hinvalid : irValidate { fn with blocks := (devirtBlocksAux inv 0 fn.blocks).1 } = false) :
    devirtFunc fn inv = (fn, DevirtStats.zero) := by
  unfold devirtFunc
  rw [hnotcs] at hinvalid ⊢
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hinvalid]
  rfl

/-- Corollary 3: Capture-environment & call-trace preservation — if `fn` terminates
    with `ok retVal finalSt`, then `(devirtFunc fn cert.inv).1` terminates with the exact
    same `retVal`, identical `finalSt.heap.envs`, and identical `CallEvent` trace
    (including every `envArg` and `envSnapshot` at every call site). -/
theorem devirtFunc_preserves_capture_envs_and_trace (ct : CalleeTable) (hct : CalleeContract ct)
    (fn : CfgFunc) (cert : ValidDevirtCert fn) (fuel : Nat) (st : State)
    (hconc : (cert.inv fn.entry).concretizes st)
    (retVal : Val) (finalSt : State)
    (hok : execFunc ct fn fuel st = .ok retVal finalSt) :
    ∃ finalSt',
      execFunc ct (devirtFunc fn cert.inv).1 fuel st = .ok retVal finalSt' ∧
      finalSt'.heap.envs = finalSt.heap.envs ∧
      finalSt'.trace = finalSt.trace := by
  refine ⟨finalSt, ?_, rfl, rfl⟩
  rw [devirtFunc_sound ct hct fn cert fuel st hconc]
  exact hok

/-- Counts total indirect call & tail-call sites in a list of instructions. -/
def countIndirectInInstrs : List Instr → Nat
  | [] => 0
  | .callIndirect .. :: rest => 1 + countIndirectInInstrs rest
  | _ :: rest => countIndirectInInstrs rest

/-- Counts total indirect call & tail-call sites in a basic block. -/
def countIndirectInBlock (blk : BasicBlock) : Nat :=
  countIndirectInInstrs blk.body +
    match blk.term with
    | .tailCallIndirect .. => 1
    | _ => 0

/-- Counts total indirect call & tail-call sites in a list of basic blocks. -/
def countIndirectInBlocks : List BasicBlock → Nat
  | [] => 0
  | blk :: rest => countIndirectInBlock blk + countIndirectInBlocks rest

theorem devirtInstrs_stats_conservation (abs : AbsState) (insList : List Instr) :
    (devirtInstrs abs insList).2.2.callsDevirt + (devirtInstrs abs insList).2.2.callsLeftIndirect =
      countIndirectInInstrs insList ∧
    (devirtInstrs abs insList).2.2.tailCallsDevirt = 0 := by
  induction insList generalizing abs with
  | nil => simp [devirtInstrs, DevirtStats.zero, countIndirectInInstrs]
  | cons hd tl ih =>
      rcases ih (transferInstr abs hd) with ⟨h1, h2⟩
      simp only [devirtInstrs]
      generalize devirtInstrs (transferInstr abs hd) tl = r at h1 h2 ⊢
      rcases r with ⟨_, _, stTail⟩
      simp only [DevirtStats.add] at h1 h2 ⊢
      cases hd with
      | callIndirect dst fnReg envReg args =>
          simp only [devirtInstr, countIndirectInInstrs]
          cases abs.regSym fnReg <;> simp only [DevirtStats.zero] <;> omega
      | constInt _ _ | constBool _ _ | symAddrPc32 _ _ | symAddrAbs64 _ _
      | select _ _ _ _ | storeLocal _ _ | loadLocal _ _ | allocEnv _ _
      | boxPair _ _ _ _ | boxAlloc _ | storeBox _ _ _ | loadBoxSlot0 _ _
      | loadBoxSlot1 _ _ | wipeBox _ | rcDup _ | rcDrop _ | callDirect _ _ _ _ =>
          simp only [devirtInstr, countIndirectInInstrs, DevirtStats.zero]
          omega

theorem devirtBlock_stats_conservation (abs : AbsState) (blk : BasicBlock) :
    (devirtBlock abs blk).2.callsDevirt + (devirtBlock abs blk).2.tailCallsDevirt +
      (devirtBlock abs blk).2.callsLeftIndirect = countIndirectInBlock blk := by
  rcases devirtInstrs_stats_conservation abs blk.body with ⟨h1, h2⟩
  simp only [devirtBlock, countIndirectInBlock]
  generalize devirtInstrs abs blk.body = r at h1 h2 ⊢
  rcases r with ⟨_, absEnd, stBody⟩
  simp only [DevirtStats.add] at h1 h2 ⊢
  cases hterm : blk.term with
  | tailCallIndirect fnReg envReg args =>
      simp only [devirtTerm]
      cases absEnd.regSym fnReg <;> simp only [DevirtStats.zero] <;> omega
  | ret _ | jmp _ _ | brIf _ _ _ | tailCallDirect _ _ _ =>
      simp only [devirtTerm, DevirtStats.zero]; omega

/-- Corollary 4: Exact site-accounting conservation — every indirect call/tail-call
    in a non-`@cryptosafe`, validated function is accounted for as either devirtualized
    (`callsDevirt + tailCallsDevirt`) or left indirect (`callsLeftIndirect`). -/
theorem devirtBlocksAux_stats_conservation (inv : BlockId → AbsState) (base : Nat)
    (blks : List BasicBlock) :
    let st := (devirtBlocksAux inv base blks).2
    st.callsDevirt + st.tailCallsDevirt + st.callsLeftIndirect = countIndirectInBlocks blks := by
  induction blks generalizing base with
  | nil => simp [devirtBlocksAux, DevirtStats.zero, countIndirectInBlocks]
  | cons hd tl ih =>
      have hhd := devirtBlock_stats_conservation (inv base) hd
      have htl := ih (base + 1)
      simp only [devirtBlocksAux, DevirtStats.add, countIndirectInBlocks]
      omega

/-! ============================================================================
    Part 6: Executable Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Helper extracting the first captured integer from a `CaptureEnv` pointer. -/
def readFirstCaptureInt (h : Heap) (envArg : Val) : Int :=
  match envArg with
  | .vEnv e =>
      match h.getEnv? e with
      | some env =>
          match env.fields with
          | .vInt c :: _ => c
          | _            => 0
      | none => 0
  | _ => 0

/-- Helper extracting the first integer argument from `args`. -/
def readFirstArgInt : List Val → Int
  | .vInt x :: _ => x
  | _            => 0

/-- Concrete callee table for executable witnesses and negative controls:
    - `sym 1`: returns `c0 + x` (reads capture env `c0` and arg `x`).
    - `sym 2`: returns `c0 * 10 + x` (distinct function body).
    - `sym 99`: simulates an external call mutating escaping box `0` slot 0 to `.vSym 2`. -/
def testCalleeTable : CalleeTable := fun sym envArg args h =>
  let c0 := readFirstCaptureInt h envArg
  let x  := readFirstArgInt args
  if sym == 1 then
    (.vInt (c0 + x), h)
  else if sym == 2 then
    (.vInt (c0 * 10 + x), h)
  else if sym == 99 then
    match h.storeBoxAt 0 0 (.vSym 2) with
    | some h' => (.vInt 0, h')
    | none    => (.vInt 0, h)
  else
    (.vInt 0, h)

/-- Helper constructing an initial empty state with a given register file. -/
def mkInitState (rf : RegFile) : State :=
  { regs := rf, slots := [], heap := Heap.empty, trace := [] }

-- Negative Control 1: Polymorphic PHI (`sym 1` vs `sym 2`) forced to `sym 1` diverges.

def ncPolyPhiOrig : CfgFunc := {
  cryptosafe := false
  entry := 0
  blocks := [
    -- Block 0: branch on r0 (cond), set r1 = 5 (arg), r2 = 3 (capture), alloc env in r3
    { params := []
      body := [
        .constInt 1 5,
        .constInt 2 3,
        .allocEnv 3 [2]
      ]
      term := .brIf 0 1 2 },
    -- Block 1 (then): r4 = sym 1, jmp Block 3 with phi (r5 := r4)
    { params := []
      body := [.symAddrPc32 4 1]
      term := .jmp 3 [(5, 4)] },
    -- Block 2 (else): r4 = sym 2, jmp Block 3 with phi (r5 := r4)
    { params := []
      body := [.symAddrPc32 4 2]
      term := .jmp 3 [(5, 4)] },
    -- Block 3 (join): indirect call through PHI r5 with env r3 and arg r1
    { params := [5]
      body := [.callIndirect 6 5 3 [1]]
      term := .ret 6 }
  ]
}

def ncPolyPhiForced : CfgFunc := {
  ncPolyPhiOrig with
  blocks := ncPolyPhiOrig.blocks.set 3 {
    params := [5]
    body := [.callDirect 6 1 3 [1]]
    term := .ret 6
  }
}

theorem neg_ctrl_polymorphic_phi_unsound :
    ¬ (execFunc testCalleeTable ncPolyPhiForced 10 (mkInitState [.vBool false]) =
       execFunc testCalleeTable ncPolyPhiOrig   10 (mkInitState [.vBool false])) := by
  decide

-- Negative Control 2: Loop-header PHI rebound on back-edge (`sym 1` -> `sym 2`) diverges.

def ncLoopRebindOrig : CfgFunc := {
  cryptosafe := false
  entry := 0
  blocks := [
    -- Block 0: r0 = true (first iter), r1 = 5 (arg), r2 = 2 (capture), r3 = env, r4 = sym 1, jmp Block 1
    { params := []
      body := [
        .constBool 0 true,
        .constInt 1 5,
        .constInt 2 2,
        .allocEnv 3 [2],
        .symAddrPc32 4 1
      ]
      term := .jmp 1 [(5, 4), (6, 0)] },
    -- Block 1 (loop header): callIndirect r5, then branch on r6 (first iter?)
    { params := [5, 6]
      body := [.callIndirect 7 5 3 [1]]
      term := .brIf 6 2 3 },
    -- Block 2 (back-edge): rebind PHI r5 to sym 2 and r6 to false!
    { params := []
      body := [.symAddrPc32 8 2, .constBool 9 false]
      term := .jmp 1 [(5, 8), (6, 9)] },
    -- Block 3 (exit): return r7
    { params := []
      body := []
      term := .ret 7 }
  ]
}

def ncLoopRebindForced : CfgFunc := {
  ncLoopRebindOrig with
  blocks := ncLoopRebindOrig.blocks.set 1 {
    params := [5, 6]
    body := [.callDirect 7 1 3 [1]]
    term := .brIf 6 2 3
  }
}

theorem neg_ctrl_loop_phi_backedge_rebind_unsound :
    ¬ (execFunc testCalleeTable ncLoopRebindForced 10 (mkInitState []) =
       execFunc testCalleeTable ncLoopRebindOrig   10 (mkInitState [])) := by
  decide

-- Negative Control 3: Multi-def local slot (`storeLocal 0` written twice) diverges.

def ncMultiDefSlotOrig : CfgFunc := {
  cryptosafe := false
  entry := 0
  blocks := [
    { params := []
      body := [
        .constInt 1 5,
        .constInt 2 3,
        .allocEnv 3 [2],
        .symAddrPc32 4 1,
        .storeLocal 0 4,
        .symAddrPc32 5 2,
        .storeLocal 0 5,
        .loadLocal 6 0,
        .callIndirect 7 6 3 [1]
      ]
      term := .ret 7 }
  ]
}

def ncMultiDefSlotForced : CfgFunc := {
  cryptosafe := false
  entry := 0
  blocks := [
    { params := []
      body := [
        .constInt 1 5,
        .constInt 2 3,
        .allocEnv 3 [2],
        .symAddrPc32 4 1,
        .storeLocal 0 4,
        .symAddrPc32 5 2,
        .storeLocal 0 5,
        .loadLocal 6 0,
        .callDirect 7 1 3 [1]
      ]
      term := .ret 7 }
  ]
}

theorem neg_ctrl_multi_def_local_slot_is_not_single_def :
    isSingleDefSlot ncMultiDefSlotOrig 0 = false := by
  decide

theorem neg_ctrl_multi_def_local_slot_unsound :
    ¬ (execFunc testCalleeTable ncMultiDefSlotForced 10 (mkInitState []) =
       execFunc testCalleeTable ncMultiDefSlotOrig   10 (mkInitState [])) := by
  decide

-- Negative Control 4: Overlapping byte-offset store (`off = 4`, inside `(-8, 8)`) clobbers slot 0.

def ncOverlapStoreOrig : CfgFunc := {
  cryptosafe := false
  entry := 0
  blocks := [
    { params := []
      body := [
        .constInt 1 5,
        .constInt 2 3,
        .allocEnv 3 [2],
        .symAddrPc32 4 1,
        .boxPair 5 4 3 .none,
        .storeBox 5 1 4, -- sub-word overlap on bytes [4..11] clobbers slot 0!
        .loadBoxSlot0 6 5,
        .callIndirect 7 6 3 [1]
      ]
      term := .ret 7 }
  ]
}

def ncOverlapStoreForced : CfgFunc := {
  cryptosafe := false
  entry := 0
  blocks := [
    { params := []
      body := [
        .constInt 1 5,
        .constInt 2 3,
        .allocEnv 3 [2],
        .symAddrPc32 4 1,
        .boxPair 5 4 3 .none,
        .storeBox 5 1 4,
        .loadBoxSlot0 6 5,
        .callDirect 7 1 3 [1]
      ]
      term := .ret 7 }
  ]
}

theorem neg_ctrl_overlapping_offset_clobber_unsound :
    ¬ (execFunc testCalleeTable ncOverlapStoreForced 10 (mkInitState []) =
       execFunc testCalleeTable ncOverlapStoreOrig   10 (mkInitState [])) := by
  decide

-- Negative Control 5: Intervening `IR_WIPE` invalidates slot 0.

def ncWipeOrig : CfgFunc := {
  cryptosafe := false
  entry := 0
  blocks := [
    { params := []
      body := [
        .constInt 1 5,
        .constInt 2 3,
        .allocEnv 3 [2],
        .symAddrPc32 4 1,
        .boxPair 5 4 3 .none,
        .wipeBox 5,
        .storeBox 5 1 0, -- overwrites wiped box slot 0 with non-symbol int
        .loadBoxSlot0 6 5,
        .callIndirect 7 6 3 [1]
      ]
      term := .ret 7 }
  ]
}

def ncWipeForced : CfgFunc := {
  cryptosafe := false
  entry := 0
  blocks := [
    { params := []
      body := [
        .constInt 1 5,
        .constInt 2 3,
        .allocEnv 3 [2],
        .symAddrPc32 4 1,
        .boxPair 5 4 3 .none,
        .wipeBox 5,
        .storeBox 5 1 0,
        .loadBoxSlot0 6 5,
        .callDirect 7 1 3 [1]
      ]
      term := .ret 7 }
  ]
}

theorem neg_ctrl_wipe_box_clobber_unsound :
    ¬ (execFunc testCalleeTable ncWipeForced 10 (mkInitState []) =
       execFunc testCalleeTable ncWipeOrig   10 (mkInitState [])) := by
  decide

-- Negative Control 6: Escaping closure box mutated across an intervening call (`sym 99`).

def ncEscapingBoxOrig : CfgFunc := {
  cryptosafe := false
  entry := 0
  blocks := [
    { params := []
      body := [
        .constInt 1 5,
        .constInt 2 3,
        .allocEnv 3 [2],
        .symAddrPc32 4 1,
        .boxPair 5 4 3 .none,
        .callDirect 8 99 3 [5], -- box 5 escapes into call 99 which overwrites slot 0 to sym 2!
        .loadBoxSlot0 6 5,
        .callIndirect 7 6 3 [1]
      ]
      term := .ret 7 }
  ]
}

def ncEscapingBoxForced : CfgFunc := {
  cryptosafe := false
  entry := 0
  blocks := [
    { params := []
      body := [
        .constInt 1 5,
        .constInt 2 3,
        .allocEnv 3 [2],
        .symAddrPc32 4 1,
        .boxPair 5 4 3 .none,
        .callDirect 8 99 3 [5],
        .loadBoxSlot0 6 5,
        .callDirect 7 1 3 [1]
      ]
      term := .ret 7 }
  ]
}

theorem neg_ctrl_escaping_box_call_clobber_unsound :
    ¬ (execFunc testCalleeTable ncEscapingBoxForced 10 (mkInitState []) =
       execFunc testCalleeTable ncEscapingBoxOrig   10 (mkInitState [])) := by
  decide

-- Negative Control 7: Monomorphic code pointer (`sym 1`) with DIFFERENT capture environments
-- (`[10]` vs `[99]`) — substituting the wrong capture environment diverges!

def ncWrongEnvOrig : CfgFunc := {
  cryptosafe := false
  entry := 0
  blocks := [
    -- Block 0: r1 = 5 (arg), r2 = 10, r3 = 99, alloc env1 in r4 and env2 in r5
    { params := []
      body := [
        .constInt 1 5,
        .constInt 2 10,
        .constInt 3 99,
        .allocEnv 4 [2],
        .allocEnv 5 [3],
        .symAddrPc32 6 1
      ]
      term := .brIf 0 1 2 },
    -- Block 1 (then): phi (r7 := r6, r8 := r4)
    { params := []
      body := []
      term := .jmp 3 [(7, 6), (8, 4)] },
    -- Block 2 (else): phi (r7 := r6, r8 := r5)
    { params := []
      body := []
      term := .jmp 3 [(7, 6), (8, 5)] },
    -- Block 3 (join): callIndirect r7 with merged env r8
    { params := [7, 8]
      body := [.callIndirect 9 7 8 [1]]
      term := .ret 9 }
  ]
}

def ncWrongEnvSubst : CfgFunc := {
  ncWrongEnvOrig with
  blocks := ncWrongEnvOrig.blocks.set 3 {
    params := [7, 8]
    body := [.callDirect 9 1 4 [1]] -- BUG: hardcoded env r4 instead of merged env r8!
    term := .ret 9
  }
}

theorem neg_ctrl_wrong_capture_env_substitution_unsound :
    ¬ (execFunc testCalleeTable ncWrongEnvSubst 10 (mkInitState [.vBool false]) =
       execFunc testCalleeTable ncWrongEnvOrig  10 (mkInitState [.vBool false])) := by
  decide

-- Negative Control 8: `IR_SELECT` with mismatched arms (`sym 1` vs `sym 2`) diverges.

def ncSelectMismatchOrig : CfgFunc := {
  cryptosafe := false
  entry := 0
  blocks := [
    { params := []
      body := [
        .constInt 1 5,
        .constInt 2 3,
        .allocEnv 3 [2],
        .symAddrPc32 4 1,
        .symAddrPc32 5 2,
        .select 6 0 4 5,
        .callIndirect 7 6 3 [1]
      ]
      term := .ret 7 }
  ]
}

def ncSelectMismatchForced : CfgFunc := {
  cryptosafe := false
  entry := 0
  blocks := [
    { params := []
      body := [
        .constInt 1 5,
        .constInt 2 3,
        .allocEnv 3 [2],
        .symAddrPc32 4 1,
        .symAddrPc32 5 2,
        .select 6 0 4 5,
        .callDirect 7 1 3 [1]
      ]
      term := .ret 7 }
  ]
}

theorem neg_ctrl_select_mismatched_arms_unsound :
    ¬ (execFunc testCalleeTable ncSelectMismatchForced 10 (mkInitState [.vBool false]) =
       execFunc testCalleeTable ncSelectMismatchOrig   10 (mkInitState [.vBool false])) := by
  decide

-- Negative Control 9: `@cryptosafe` guard is mandatory to prevent rewriting protected code.

def ncCryptosafeFn : CfgFunc := {
  cryptosafe := true
  entry := 0
  blocks := [
    { params := []
      body := [
        .constInt 1 5,
        .constInt 2 3,
        .allocEnv 3 [2],
        .symAddrPc32 4 1,
        .callIndirect 5 4 3 [1]
      ]
      term := .ret 5 }
  ]
}

def ncCryptosafeUnchecked : CfgFunc :=
  { ncCryptosafeFn with blocks := (devirtBlocksAux (fun _ => AbsState.top) 0 ncCryptosafeFn.blocks).1 }

theorem neg_ctrl_cryptosafe_guard_required :
    (devirtFunc ncCryptosafeFn (fun _ => AbsState.top)).1 = ncCryptosafeFn ∧
    ¬ (ncCryptosafeUnchecked = ncCryptosafeFn) := by
  decide

/-! ============================================================================
    Part 7: Kernel-Checked Positive Witnesses (`by decide`) & Trust Audit
    ============================================================================ -/

-- Witness 1: Diamond `IR_BLOCK_PARAM` PHI with monomorphic `sym 1` and DIFFERENT capture envs.

def wDiamondPhiFn : CfgFunc := ncWrongEnvOrig

def wDiamondPhiInv : BlockId → AbsState
  | 0 => AbsState.top
  | 1 => { AbsState.top with regSym := updFn (fun _ => .top) 6 (.known 1) }
  | 2 => { AbsState.top with regSym := updFn (fun _ => .top) 6 (.known 1) }
  | 3 => { AbsState.top with regSym := updFn (fun _ => .top) 7 (.known 1) }
  | _ => AbsState.top

theorem witness_diamond_phi_different_envs_sound :
    let (optFn, stats) := devirtFunc wDiamondPhiFn wDiamondPhiInv
    stats.callsDevirt = 1 ∧
    stats.callsLeftIndirect = 0 ∧
    execFunc testCalleeTable optFn 10 (mkInitState [.vBool true]) =
      execFunc testCalleeTable wDiamondPhiFn 10 (mkInitState [.vBool true]) ∧
    execFunc testCalleeTable optFn 10 (mkInitState [.vBool false]) =
      execFunc testCalleeTable wDiamondPhiFn 10 (mkInitState [.vBool false]) := by
  decide

-- Witness 2: Loop-header PHI with self-edge `(bp, bp)` (`resolvePhiUniform` skips self-edge).

theorem witness_resolvePhiUniform_self_edge :
    resolvePhiUniform 5 [(4, .known 1), (5, .top)] = some 1 := by
  decide

def wLoopSelfEdgeFn : CfgFunc := {
  cryptosafe := false
  entry := 0
  blocks := [
    -- Block 0: r0 = true, r1 = 5, r2 = 10, r3 = env([10]), r4 = sym 1, jmp Block 1
    { params := []
      body := [
        .constBool 0 true,
        .constInt 1 5,
        .constInt 2 10,
        .allocEnv 3 [2],
        .symAddrPc32 4 1
      ]
      term := .jmp 1 [(5, 4), (6, 0)] },
    -- Block 1 (loop header): indirect call r5, branch on r6
    { params := [5, 6]
      body := [.callIndirect 7 5 3 [1]]
      term := .brIf 6 2 3 },
    -- Block 2 (back-edge): self-edge (5, 5), set r8 = false
    { params := []
      body := [.constBool 8 false]
      term := .jmp 1 [(5, 5), (6, 8)] },
    -- Block 3 (exit)
    { params := []
      body := []
      term := .ret 7 }
  ]
}

def wLoopSelfEdgeInv : BlockId → AbsState
  | 0 => AbsState.top
  | 1 => { AbsState.top with regSym := updFn (fun _ => .top) 5 (.known 1) }
  | 2 => { AbsState.top with regSym := updFn (fun _ => .top) 5 (.known 1) }
  | _ => AbsState.top

theorem witness_loop_self_edge_phi_devirt_sound :
    let (optFn, stats) := devirtFunc wLoopSelfEdgeFn wLoopSelfEdgeInv
    stats.callsDevirt = 1 ∧
    stats.callsLeftIndirect = 0 ∧
    execFunc testCalleeTable optFn 12 (mkInitState []) =
      execFunc testCalleeTable wLoopSelfEdgeFn 12 (mkInitState []) := by
  decide

-- Witness 3: Single-def local slot (`storeLocal 0` in block 0, `loadLocal` in block 1).

def wSingleDefSlotFn : CfgFunc := {
  cryptosafe := false
  entry := 0
  blocks := [
    { params := []
      body := [
        .constInt 1 7,
        .constInt 2 20,
        .allocEnv 3 [2],
        .symAddrAbs64 4 1,
        .storeLocal 0 4
      ]
      term := .jmp 1 [] },
    { params := []
      body := [
        .loadLocal 5 0,
        .callIndirect 6 5 3 [1]
      ]
      term := .ret 6 }
  ]
}

def wSingleDefSlotInv : BlockId → AbsState
  | 0 => AbsState.top
  | 1 => { AbsState.top with slotSym := updFn (fun _ => .top) 0 (.known 1) }
  | _ => AbsState.top

theorem witness_single_def_local_slot_devirt_sound :
    let (optFn, stats) := devirtFunc wSingleDefSlotFn wSingleDefSlotInv
    isSingleDefSlot wSingleDefSlotFn 0 = true ∧
    stats.callsDevirt = 1 ∧
    stats.callsLeftIndirect = 0 ∧
    execFunc testCalleeTable optFn 10 (mkInitState []) =
      execFunc testCalleeTable wSingleDefSlotFn 10 (mkInitState []) := by
  decide

-- Witness 4: Non-escaping `boxPair` + non-overlapping slot-1 write (`off = 8`) preserves slot 0
-- while updating the capture environment!

def wBoxPairSlot1WriteFn : CfgFunc := {
  cryptosafe := false
  entry := 0
  blocks := [
    { params := []
      body := [
        .constInt 1 5,
        .constInt 2 10,
        .constInt 3 42,
        .allocEnv 4 [2],
        .allocEnv 5 [3],
        .symAddrPc32 6 1,
        .boxPair 7 6 4 .second,
        .storeBox 7 5 8, -- writes updated capture env [42] at offset 8 (does not overlap slot 0!)
        .loadBoxSlot0 8 7,
        .loadBoxSlot1 9 7,
        .callIndirect 10 8 9 [1],
        .rcDrop 7
      ]
      term := .ret 10 }
  ]
}

theorem witness_box_pair_slot1_write_devirt_sound :
    let (optFn, stats) := devirtFunc wBoxPairSlot1WriteFn (fun _ => AbsState.top)
    stats.callsDevirt = 1 ∧
    stats.callsLeftIndirect = 0 ∧
    execFunc testCalleeTable optFn 10 (mkInitState []) =
      execFunc testCalleeTable wBoxPairSlot1WriteFn 10 (mkInitState []) := by
  decide

-- Witness 5: Uniform `select` feeding `tailCallIndirect` -> `tailCallDirect`.

def wTailCallSelectFn : CfgFunc := {
  cryptosafe := false
  entry := 0
  blocks := [
    { params := []
      body := [
        .constInt 1 5,
        .constInt 2 10,
        .allocEnv 3 [2],
        .symAddrPc32 4 1,
        .symAddrAbs64 5 1,
        .select 6 0 4 5
      ]
      term := .tailCallIndirect 6 3 [1] }
  ]
}

theorem witness_tail_call_select_devirt_sound :
    let (optFn, stats) := devirtFunc wTailCallSelectFn (fun _ => AbsState.top)
    stats.tailCallsDevirt = 1 ∧
    stats.callsLeftIndirect = 0 ∧
    execFunc testCalleeTable optFn 10 (mkInitState [.vBool true]) =
      execFunc testCalleeTable wTailCallSelectFn 10 (mkInitState [.vBool true]) ∧
    execFunc testCalleeTable optFn 10 (mkInitState [.vBool false]) =
      execFunc testCalleeTable wTailCallSelectFn 10 (mkInitState [.vBool false]) := by
  decide

-- Witness 6: `@cryptosafe` function preserved verbatim with `fnsSkippedCryptosafe = 1`.

theorem witness_cryptosafe_preserved_verbatim :
    devirtFunc ncCryptosafeFn (fun _ => AbsState.top) =
      (ncCryptosafeFn, { DevirtStats.zero with fnsSkippedCryptosafe := 1 }) := by
  decide

end ZedVerify.DevirtClosurePhiSound

/-! ============================================================================
    Kernel Trust & Dependency Footprint Verification (`#guard_msgs`)
    ============================================================================ -/

/--
info: 'ZedVerify.DevirtClosurePhiSound.isClobberForBase_sound_storeBox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DevirtClosurePhiSound.isClobberForBase_sound_storeBox

/--
info: 'ZedVerify.DevirtClosurePhiSound.resolvePhiUniform_all_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DevirtClosurePhiSound.resolvePhiUniform_all_match

/--
info: 'ZedVerify.DevirtClosurePhiSound.stepInstr_preserves_concretizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DevirtClosurePhiSound.stepInstr_preserves_concretizes

/--
info: 'ZedVerify.DevirtClosurePhiSound.applyPhiMoves_preserves_concretizes' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DevirtClosurePhiSound.applyPhiMoves_preserves_concretizes

/--
info: 'ZedVerify.DevirtClosurePhiSound.devirtFunc_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DevirtClosurePhiSound.devirtFunc_sound

/--
info: 'ZedVerify.DevirtClosurePhiSound.devirtFunc_preserves_capture_envs_and_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DevirtClosurePhiSound.devirtFunc_preserves_capture_envs_and_trace

/--
info: 'ZedVerify.DevirtClosurePhiSound.devirtBlocksAux_stats_conservation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DevirtClosurePhiSound.devirtBlocksAux_stats_conservation

/--
info: 'ZedVerify.DevirtClosurePhiSound.neg_ctrl_polymorphic_phi_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DevirtClosurePhiSound.neg_ctrl_polymorphic_phi_unsound

/--
info: 'ZedVerify.DevirtClosurePhiSound.neg_ctrl_wrong_capture_env_substitution_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DevirtClosurePhiSound.neg_ctrl_wrong_capture_env_substitution_unsound

/--
info: 'ZedVerify.DevirtClosurePhiSound.witness_diamond_phi_different_envs_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DevirtClosurePhiSound.witness_diamond_phi_different_envs_sound
