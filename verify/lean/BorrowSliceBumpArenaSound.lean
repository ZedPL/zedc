/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Dominated-Lifetime Zero-Copy Borrowed Slices & Whole-Subgraph / Loop-Local
  Bump-Arena Allocation Non-Escape Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/BorrowSliceBumpArenaSound.lean
  Mirrors:
    - `zed/selfhost/stage1_driver/ir_opt_borrow_slice.zed`
        (`KIND`, `REJ`, `USE_K`, `NONNULL_CTORS`, `RO_CALLS`,
         `match_slice_cand`, `classify_call_use`, `classify_uses`,
         `is_safe_live`, `parent_ok`, `emit_view`, `rw_i`, `rewrite_slice`,
         `optimize_borrow_slice_fn`, `optimize_borrow_slice_workspace`)
    - `zed/selfhost/stage1_driver/ir_opt_bump_arena.zed`
        (`IR_BUMP_ARENA_ALLOC`, `IR_BUMP_ARENA_MARK`, `IR_BUMP_ARENA_RESET`,
         `ALLOC_SET`, `PURE_SET`, `LOAD_SET`, `MUT_SET`, `BumpArenaReason`,
         `step_taint`, `propagate_taint`, `box_has_outer_rc`, `check_inst`,
         `leaks_out`, `verify_reg`, `sese_mask`, `analyze_bump_arena_fn`,
         `optimize_bump_arena_fn`, `optimize_bump_arena_workspace`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  total kernel-checked proofs only; zero trust-escape hatches, zero custom
  postulates, zero unverified evaluation shortcuts) covering:

    Part 1 — Core Low-ZIR Types, Slice Clamping Algebra & Buffer-Slice Equivalence
    Part 2 — Perceus Buffer Heap, Borrowed-Slice IR & Operational Semantics
    Part 3 — Dominated-Lifetime Invariants, Zero-Copy View Simulation & Soundness
    Part 4 — Bump-Arena Dual-Store Semantics, Two-Bit `(t, h)` Taint Fixpoint & SESE Verification
    Part 5 — Arena Non-Escape Invariant, RC Elision & Loop-Local Multi-Iteration Soundness
    Part 6 — Combined Pipeline Soundness & 10 Constructive Negative-Control Counterexamples
    Part 7 — Kernel-Checked Executable Positive Witnesses & Zero-Trust Kernel Axiom Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/BorrowSliceBumpArenaSound.lean
-/

namespace ZedVerify.BorrowSliceBumpArenaSound

/-! ============================================================================
    Part 1: Core Low-ZIR Types, Slice Clamping Algebra & Buffer-Slice Equivalence
    ============================================================================ -/

/-- SSA virtual register identifier. -/
abbrev VReg := Nat

/-- Heap allocation address. -/
abbrev Addr := Nat

/-- CFG basic block identifier. -/
abbrev BlockId := Nat

/-- Slice container kind, matching `KIND = { #arr -> 1, #bytes -> 2, #str -> 3 }`. -/
inductive SliceKind where
  | arr   : SliceKind
  | bytes : SliceKind
  | str   : SliceKind
  deriving DecidableEq, Repr

/-- Use classification for a candidate slice, matching `USE_K`. -/
inductive UseKind where
  | none     : UseKind
  | len      : UseKind
  | getUnchk : UseKind
  | getChk   : UseKind
  | rc       : UseKind
  | escape   : UseKind
  deriving DecidableEq, Repr

/-- Rejection verdict for borrowed-slice analysis, matching `REJ`. -/
inductive BorrowReject where
  | ok      : BorrowReject
  | escape  : BorrowReject
  | mutated : BorrowReject
  deriving DecidableEq, Repr

/-- Fail-closed eligibility verdict for bump-arena analysis, matching `BumpArenaReason`. -/
inductive BumpArenaReason where
  | eligible         : BumpArenaReason
  | cryptosafe       : BumpArenaReason
  | invalidIr        : BumpArenaReason
  | noInteriorAllocs : BumpArenaReason
  | nonScalarReturn  : BumpArenaReason
  | escapingReturn   : BumpArenaReason
  | escapingStore    : BumpArenaReason
  | escapingCallOrPort : BumpArenaReason
  | escapingGlobal   : BumpArenaReason
  | impureOrIndirect : BumpArenaReason
  deriving DecidableEq, Repr

/-- `imm` annotation flag marking an interior allocation `IR_CALL` for bump-arena allocation. -/
def IR_BUMP_ARENA_ALLOC : Nat := 6

/-- `imm` annotation flag marking a bump-arena frame mark site. -/
def IR_BUMP_ARENA_MARK : Nat := 7

/-- `imm` annotation flag marking a region exit terminator for O(1) bump-arena bulk reset. -/
def IR_BUMP_ARENA_RESET : Nat := 8

/-! ### 1.1 Exact Slice Clamping Arithmetic (`emit_view` & `rw_i`) -/

/-- Lower-bound clamping from `emit_view`:
    `cl_lo0 = if lo < 0 then 0 else lo`, `cl_lo = if cl_lo0 > plen then plen else cl_lo0`. -/
def clampLo (plen : Int) (lo : Int) : Int :=
  let clLo0 := if lo < 0 then 0 else lo
  if clLo0 > plen then plen else clLo0

/-- Upper-bound clamping from `emit_view`:
    `cl_hi = if hi > plen then plen else hi`. -/
def clampHi (plen : Int) (hi : Int) : Int :=
  if hi > plen then plen else hi

/-- Clamped slice length from `emit_view`:
    `slen = if cl_hi > cl_lo then cl_hi - cl_lo else 0`. -/
def sliceLen (plen lo hi : Int) : Int :=
  let clLo := clampLo plen lo
  let clHi := clampHi plen hi
  if clHi > clLo then clHi - clLo else 0

/-- Unsigned bounds check (`CC[#b]` in `rw_i`): `0 ≤ idx ∧ idx < slen`. -/
def inSliceBounds (idx slen : Int) : Bool :=
  decide (0 ≤ idx ∧ idx < slen)

/-- Adjusted index for `USE_K[#get_unchk]` in `rw_i`:
    arrays use `cl_lo + idx`; bytes/str clamp out-of-bounds indices to `plen`. -/
def adjUnchkIdx (kind : SliceKind) (clLo slen plen idx : Int) : Int :=
  match kind with
  | .arr => clLo + idx
  | .bytes | .str =>
    if inSliceBounds idx slen then clLo + idx else plen

/-- Adjusted index for `USE_K[#get_chk]` in `rw_i`:
    `if 0 ≤ idx < slen then cl_lo + idx else plen`. -/
def adjChkIdx (clLo slen plen idx : Int) : Int :=
  if inSliceBounds idx slen then clLo + idx else plen

theorem clampLo_nonneg (plen lo : Int) (hplen : 0 ≤ plen) :
    0 ≤ clampLo plen lo := by
  unfold clampLo
  dsimp only
  split <;> split <;> omega

theorem clampLo_le_plen (plen lo : Int) :
    clampLo plen lo ≤ plen := by
  unfold clampLo
  dsimp only
  split <;> split <;> omega

theorem clampHi_le_plen (plen hi : Int) :
    clampHi plen hi ≤ plen := by
  unfold clampHi
  split <;> omega

theorem sliceLen_nonneg (plen lo hi : Int) :
    0 ≤ sliceLen plen lo hi := by
  unfold sliceLen
  dsimp only
  split <;> omega

theorem clampLo_add_sliceLen_le_plen (plen lo hi : Int) :
    clampLo plen lo + sliceLen plen lo hi ≤ plen := by
  unfold sliceLen
  dsimp only
  have hlo := clampLo_le_plen plen lo
  have hhi := clampHi_le_plen plen hi
  split <;> omega

theorem sliceLen_eq_zero_of_ge (plen lo hi : Int) (h : clampHi plen hi ≤ clampLo plen lo) :
    sliceLen plen lo hi = 0 := by
  unfold sliceLen
  have hnot : ¬ (clampHi plen hi > clampLo plen lo) := by omega
  simp [hnot]

theorem sliceLen_le_plen (plen lo hi : Int) (hplen : 0 ≤ plen) :
    sliceLen plen lo hi ≤ plen := by
  have h1 := clampLo_nonneg plen lo hplen
  have h2 := clampLo_add_sliceLen_le_plen plen lo hi
  omega

theorem inSliceBounds_true_iff (idx slen : Int) :
    inSliceBounds idx slen = true ↔ (0 ≤ idx ∧ idx < slen) := by
  unfold inSliceBounds
  simp

theorem inSliceBounds_false_iff (idx slen : Int) :
    inSliceBounds idx slen = false ↔ ¬ (0 ≤ idx ∧ idx < slen) := by
  unfold inSliceBounds
  simp

theorem adj_in_parent_bounds (plen lo hi idx : Int) (hplen : 0 ≤ plen)
    (hin : inSliceBounds idx (sliceLen plen lo hi) = true) :
    0 ≤ clampLo plen lo + idx ∧ clampLo plen lo + idx < plen := by
  rw [inSliceBounds_true_iff] at hin
  have hlo := clampLo_nonneg plen lo hplen
  have hsum := clampLo_add_sliceLen_le_plen plen lo hi
  omega

theorem adjChkIdx_in_bounds (plen lo hi idx : Int) (hplen : 0 ≤ plen)
    (hin : inSliceBounds idx (sliceLen plen lo hi) = true) :
    adjChkIdx (clampLo plen lo) (sliceLen plen lo hi) plen idx = clampLo plen lo + idx ∧
    0 ≤ adjChkIdx (clampLo plen lo) (sliceLen plen lo hi) plen idx ∧
    adjChkIdx (clampLo plen lo) (sliceLen plen lo hi) plen idx < plen := by
  unfold adjChkIdx
  simp only [hin, ↓reduceIte]
  have hb := adj_in_parent_bounds plen lo hi idx hplen hin
  exact ⟨trivial, hb.1, hb.2⟩

theorem adjChkIdx_oob_eq_plen (clLo slen plen idx : Int)
    (hoob : inSliceBounds idx slen = false) :
    adjChkIdx clLo slen plen idx = plen := by
  unfold adjChkIdx
  simp [hoob]

theorem adjUnchkIdx_bytes_oob_eq_plen (clLo slen plen idx : Int)
    (hoob : inSliceBounds idx slen = false) :
    adjUnchkIdx .bytes clLo slen plen idx = plen := by
  unfold adjUnchkIdx
  simp [hoob]

theorem adjUnchkIdx_str_oob_eq_plen (clLo slen plen idx : Int)
    (hoob : inSliceBounds idx slen = false) :
    adjUnchkIdx .str clLo slen plen idx = plen := by
  unfold adjUnchkIdx
  simp [hoob]

/-! ### 1.2 Exact Materialized Slice vs. Zero-Copy Borrowed Read Equivalence -/

/-- Materializes the slice of `elems` from `lo` to `hi` using exact `emit_view` clamping. -/
def materializeSlice (elems : List Int) (lo hi : Int) : List Int :=
  let plen : Int := elems.length
  let clLoNat := (clampLo plen lo).toNat
  let slenNat := (sliceLen plen lo hi).toNat
  (elems.drop clLoNat).take slenNat

/-- Signed checked read on a buffer: returns `elems[idx]` if `0 ≤ idx < elems.length`, else `oob`. -/
def bufReadChecked (elems : List Int) (idx oob : Int) : Int :=
  if h : 0 ≤ idx ∧ idx < elems.length then
    elems[idx.toNat]'(by omega)
  else
    oob

/-- Signed unchecked read on a buffer (bytes/str return `0` on OOB; arr returns `0` on OOB). -/
def bufReadUnchecked (elems : List Int) (idx : Int) : Int :=
  bufReadChecked elems idx 0

theorem materializeSlice_length (elems : List Int) (lo hi : Int) :
    ((materializeSlice elems lo hi).length : Int) = sliceLen (elems.length : Int) lo hi := by
  unfold materializeSlice
  have hplen : (0 : Int) ≤ (elems.length : Int) := Int.natCast_nonneg _
  have hlo : 0 ≤ clampLo (elems.length : Int) lo := clampLo_nonneg _ _ hplen
  have hsl : 0 ≤ sliceLen (elems.length : Int) lo hi := sliceLen_nonneg _ _ _
  have hsum : clampLo (elems.length : Int) lo + sliceLen (elems.length : Int) lo hi ≤
      (elems.length : Int) := clampLo_add_sliceLen_le_plen _ _ _
  rw [List.length_take, List.length_drop]
  have hle : (sliceLen (elems.length : Int) lo hi).toNat ≤
      elems.length - (clampLo (elems.length : Int) lo).toNat := by omega
  rw [Nat.min_eq_left hle]
  omega

theorem materializeSlice_getElem (elems : List Int) (lo hi : Int) (k : Nat)
    (hk : k < (materializeSlice elems lo hi).length) :
    (materializeSlice elems lo hi)[k]'hk =
      elems[(clampLo (elems.length : Int) lo).toNat + k]'(by
        have hlen := materializeSlice_length elems lo hi
        have hplen : (0 : Int) ≤ (elems.length : Int) := Int.natCast_nonneg _
        have hlo := clampLo_nonneg (elems.length : Int) lo hplen
        have hsum := clampLo_add_sliceLen_le_plen (elems.length : Int) lo hi
        omega) := by
  simp only [materializeSlice, List.getElem_take, List.getElem_drop]

/-- Master Arithmetic Equivalence 1 (`USE_K[#get_chk]`):
    Checked read on a materialized slice is bit-identical to a checked read on the
    parent buffer using `adjChkIdx`. -/
theorem slice_checked_read_equiv (elems : List Int) (lo hi idx oob : Int) :
    bufReadChecked (materializeSlice elems lo hi) idx oob =
      bufReadChecked elems
        (adjChkIdx (clampLo elems.length lo) (sliceLen elems.length lo hi) elems.length idx)
        oob := by
  have hplen : (0 : Int) ≤ (elems.length : Int) := Int.natCast_nonneg _
  have hlen : ((materializeSlice elems lo hi).length : Int) = sliceLen elems.length lo hi :=
    materializeSlice_length elems lo hi
  by_cases hin : inSliceBounds idx (sliceLen elems.length lo hi) = true
  · have hin' : 0 ≤ idx ∧ idx < sliceLen elems.length lo hi := (inSliceBounds_true_iff _ _).mp hin
    have hadj := adjChkIdx_in_bounds elems.length lo hi idx hplen hin
    rcases hadj with ⟨heq, hge0, hlt⟩
    rw [heq] at hge0 hlt ⊢
    unfold bufReadChecked
    have h1 : 0 ≤ idx ∧ idx < ((materializeSlice elems lo hi).length : Int) := by omega
    have h2 : 0 ≤ clampLo elems.length lo + idx ∧ clampLo elems.length lo + idx < elems.length :=
      ⟨hge0, hlt⟩
    rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
    rw [materializeSlice_getElem]
    congr 1
    have hlo := clampLo_nonneg elems.length lo hplen
    omega
  · have hoob : inSliceBounds idx (sliceLen elems.length lo hi) = false := by
      cases h : inSliceBounds idx (sliceLen elems.length lo hi)
      · rfl
      · exact absurd h hin
    have hnot : ¬ (0 ≤ idx ∧ idx < sliceLen elems.length lo hi) :=
      (inSliceBounds_false_iff _ _).mp hoob
    rw [adjChkIdx_oob_eq_plen _ _ _ _ hoob]
    unfold bufReadChecked
    have h1 : ¬ (0 ≤ idx ∧ idx < ((materializeSlice elems lo hi).length : Int)) := by omega
    have h2 : ¬ (0 ≤ (elems.length : Int) ∧ (elems.length : Int) < (elems.length : Int)) := by omega
    rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]

/-- Master Arithmetic Equivalence 2 (`USE_K[#get_unchk]` for `.bytes` and `.str`):
    Unchecked read on a materialized bytes/str slice is bit-identical to an unchecked read
    on the parent buffer using `adjUnchkIdx` (including out-of-bounds indices!). -/
theorem slice_unchecked_bytes_str_read_equiv (kind : SliceKind) (hkind : kind ≠ .arr)
    (elems : List Int) (lo hi idx : Int) :
    bufReadUnchecked (materializeSlice elems lo hi) idx =
      bufReadUnchecked elems
        (adjUnchkIdx kind (clampLo elems.length lo) (sliceLen elems.length lo hi) elems.length idx) := by
  cases kind with
  | arr => exact absurd rfl hkind
  | bytes =>
    unfold bufReadUnchecked adjUnchkIdx
    exact slice_checked_read_equiv elems lo hi idx 0
  | str =>
    unfold bufReadUnchecked adjUnchkIdx
    exact slice_checked_read_equiv elems lo hi idx 0

/-- Master Arithmetic Equivalence 3 (`USE_K[#get_unchk]` for `.arr` on valid indices):
    In-bounds unchecked read on a materialized array slice is bit-identical to an unchecked
    read on the parent array at `clLo + idx`. -/
theorem slice_unchecked_arr_read_equiv (elems : List Int) (lo hi idx : Int)
    (hin : 0 ≤ idx ∧ idx < sliceLen elems.length lo hi) :
    bufReadUnchecked (materializeSlice elems lo hi) idx =
      bufReadUnchecked elems (adjUnchkIdx .arr (clampLo elems.length lo)
        (sliceLen elems.length lo hi) elems.length idx) := by
  have htrue : inSliceBounds idx (sliceLen elems.length lo hi) = true :=
    (inSliceBounds_true_iff _ _).mpr hin
  have hchk := slice_checked_read_equiv elems lo hi idx 0
  unfold adjChkIdx at hchk
  simp only [htrue, ↓reduceIte] at hchk
  unfold bufReadUnchecked adjUnchkIdx
  exact hchk

/-! ============================================================================
    Part 2: Perceus Buffer Heap, Borrowed-Slice IR & Operational Semantics
    ============================================================================ -/

/-- Runtime values in the borrowed-slice Low-ZIR semantics. -/
inductive SliceVal where
  | i64    (n : Int)  : SliceVal
  | bufPtr (a : Addr) : SliceVal
  | nullPtr           : SliceVal
  deriving DecidableEq, Repr

/-- Extracts integer payload from a `SliceVal` (defaulting to `0`). -/
def SliceVal.asInt : SliceVal → Int
  | .i64 n => n
  | _      => 0

@[simp] theorem SliceVal.asInt_i64 (n : Int) : (SliceVal.i64 n).asInt = n := rfl

/-- Extracts buffer address if present. -/
def SliceVal.asAddr? : SliceVal → Option Addr
  | .bufPtr a => some a
  | _         => none

/-- Perceus-managed immutable/mutable buffer object on the heap. -/
structure BufObj where
  kind  : SliceKind
  elems : List Int
  rc    : Nat
  live  : Bool
  deriving DecidableEq, Repr

/-- Perceus buffer heap with monotonic address allocator. -/
structure SliceHeap where
  cells    : Addr → Option BufObj
  nextAddr : Addr

/-- Updates a single cell in `SliceHeap`. -/
def SliceHeap.set (h : SliceHeap) (a : Addr) (obj : Option BufObj) : SliceHeap :=
  { h with cells := fun b => if b = a then obj else h.cells b }

/-- Allocates a fresh buffer object at `h.nextAddr` with `rc = 1, live = true`. -/
def SliceHeap.alloc (h : SliceHeap) (kind : SliceKind) (elems : List Int) : SliceHeap × Addr :=
  let a := h.nextAddr
  let obj : BufObj := { kind := kind, elems := elems, rc := 1, live := true }
  ({ cells := fun b => if b = a then some obj else h.cells b, nextAddr := a + 1 }, a)

/-- Fault codes for borrowed-slice operational semantics. -/
inductive SliceFault where
  | none           : SliceFault
  | useAfterFree   : SliceFault
  | nullDeref      : SliceFault
  | kindMismatch   : SliceFault
  | doubleFree     : SliceFault
  deriving DecidableEq, Repr

/-- Low-ZIR instruction set for borrowed-slice analysis and rewriting. -/
inductive SliceInstr where
  | constI64    (dst : VReg) (imm : Int) : SliceInstr
  | addI64      (dst a b : VReg) : SliceInstr
  | subI64      (dst a b : VReg) : SliceInstr
  | cmpLt       (dst a b : VReg) : SliceInstr
  | cmpGt       (dst a b : VReg) : SliceInstr
  | cmpUlt      (dst a b : VReg) : SliceInstr
  | selectI64   (dst c t f : VReg) : SliceInstr
  | allocBuf    (dst : VReg) (kind : SliceKind) (elems : List Int) : SliceInstr
  | makeSlice   (dst parent lo hi : VReg) (kind : SliceKind) (secret : Bool) : SliceInstr
  | bufLen      (dst buf : VReg) (kind : SliceKind) : SliceInstr
  | bufGetUnchk (dst buf idx : VReg) (kind : SliceKind) : SliceInstr
  | bufGetChk   (dst buf idx oob : VReg) (kind : SliceKind) : SliceInstr
  | bufMutSet   (buf idx val : VReg) : SliceInstr
  | roCall      (dst arg : VReg) : SliceInstr
  | rcDup       (arg : VReg) : SliceInstr
  | rcDrop      (arg : VReg) : SliceInstr
  | storeMem    (base val : VReg) : SliceInstr
  | unknownCall (dst arg : VReg) : SliceInstr
  | wipe        (arg : VReg) : SliceInstr
  deriving DecidableEq, Repr

/-- Execution state for borrowed-slice Low-ZIR. -/
structure SliceState where
  regs       : VReg → SliceVal
  heap       : SliceHeap
  fault      : SliceFault
  rcOps      : Nat
  allocCount : Nat

/-- Updates register `r` in a register file. -/
def regSet (regs : VReg → SliceVal) (r : VReg) (v : SliceVal) : VReg → SliceVal :=
  fun x => if x = r then v else regs x

theorem regSet_same (regs : VReg → SliceVal) (r : VReg) (v : SliceVal) :
    regSet regs r v r = v := by
  simp [regSet]

theorem regSet_other (regs : VReg → SliceVal) (r x : VReg) (v : SliceVal) (h : x ≠ r) :
    regSet regs r v x = regs x := by
  simp [regSet, h]

/-- Helper for updating a list element at a signed index (no-op if out of bounds). -/
def listSetInt (xs : List Int) (idx val : Int) : List Int :=
  if 0 ≤ idx ∧ idx < xs.length then
    xs.set idx.toNat val
  else
    xs

/-- Single-step operational semantics for `SliceInstr`. -/
def stepSliceInstr (s : SliceState) (ins : SliceInstr) : SliceState :=
  if s.fault ≠ .none then s
  else
    match ins with
    | .constI64 dst imm =>
      { s with regs := regSet s.regs dst (.i64 imm) }
    | .addI64 dst a b =>
      { s with regs := regSet s.regs dst (.i64 ((s.regs a).asInt + (s.regs b).asInt)) }
    | .subI64 dst a b =>
      { s with regs := regSet s.regs dst (.i64 ((s.regs a).asInt - (s.regs b).asInt)) }
    | .cmpLt dst a b =>
      let res : Int := if (s.regs a).asInt < (s.regs b).asInt then 1 else 0
      { s with regs := regSet s.regs dst (.i64 res) }
    | .cmpGt dst a b =>
      let res : Int := if (s.regs a).asInt > (s.regs b).asInt then 1 else 0
      { s with regs := regSet s.regs dst (.i64 res) }
    | .cmpUlt dst a b =>
      let av := (s.regs a).asInt
      let bv := (s.regs b).asInt
      let res : Int := if 0 ≤ av ∧ av < bv then 1 else 0
      { s with regs := regSet s.regs dst (.i64 res) }
    | .selectI64 dst c t f =>
      let v := if (s.regs c).asInt ≠ 0 then s.regs t else s.regs f
      { s with regs := regSet s.regs dst v }
    | .allocBuf dst kind elems =>
      let (h', a) := s.heap.alloc kind elems
      { s with
        regs := regSet s.regs dst (.bufPtr a)
        heap := h'
        allocCount := s.allocCount + 1 }
    | .makeSlice dst parent lo hi kind _secret =>
      match s.regs parent with
      | .bufPtr pa =>
        match s.heap.cells pa with
        | some obj =>
          if !obj.live || obj.rc = 0 then { s with fault := .useAfterFree }
          else if obj.kind ≠ kind then { s with fault := .kindMismatch }
          else
            let sliced := materializeSlice obj.elems (s.regs lo).asInt (s.regs hi).asInt
            let (h', sa) := s.heap.alloc kind sliced
            { s with
              regs := regSet s.regs dst (.bufPtr sa)
              heap := h'
              allocCount := s.allocCount + 1 }
        | none => { s with fault := .useAfterFree }
      | _ => { s with fault := .nullDeref }
    | .bufLen dst buf kind =>
      match s.regs buf with
      | .bufPtr a =>
        match s.heap.cells a with
        | some obj =>
          if !obj.live || obj.rc = 0 then { s with fault := .useAfterFree }
          else if obj.kind ≠ kind then { s with fault := .kindMismatch }
          else { s with regs := regSet s.regs dst (.i64 obj.elems.length) }
        | none => { s with fault := .useAfterFree }
      | _ => { s with fault := .nullDeref }
    | .bufGetUnchk dst buf idx kind =>
      match s.regs buf with
      | .bufPtr a =>
        match s.heap.cells a with
        | some obj =>
          if !obj.live || obj.rc = 0 then { s with fault := .useAfterFree }
          else if obj.kind ≠ kind then { s with fault := .kindMismatch }
          else
            let v := bufReadUnchecked obj.elems (s.regs idx).asInt
            { s with regs := regSet s.regs dst (.i64 v) }
        | none => { s with fault := .useAfterFree }
      | _ => { s with fault := .nullDeref }
    | .bufGetChk dst buf idx oob kind =>
      match s.regs buf with
      | .bufPtr a =>
        match s.heap.cells a with
        | some obj =>
          if !obj.live || obj.rc = 0 then { s with fault := .useAfterFree }
          else if obj.kind ≠ kind then { s with fault := .kindMismatch }
          else
            let v := bufReadChecked obj.elems (s.regs idx).asInt (s.regs oob).asInt
            { s with regs := regSet s.regs dst (.i64 v) }
        | none => { s with fault := .useAfterFree }
      | _ => { s with fault := .nullDeref }
    | .bufMutSet buf idx val =>
      match s.regs buf with
      | .bufPtr a =>
        match s.heap.cells a with
        | some obj =>
          if !obj.live || obj.rc = 0 then { s with fault := .useAfterFree }
          else
            let elems' := listSetInt obj.elems (s.regs idx).asInt (s.regs val).asInt
            let obj' := { obj with elems := elems' }
            { s with heap := s.heap.set a (some obj') }
        | none => { s with fault := .useAfterFree }
      | _ => { s with fault := .nullDeref }
    | .roCall dst arg =>
      match s.regs arg with
      | .bufPtr a =>
        match s.heap.cells a with
        | some obj =>
          if !obj.live || obj.rc = 0 then { s with fault := .useAfterFree }
          else { s with regs := regSet s.regs dst (.i64 obj.elems.length) }
        | none => { s with fault := .useAfterFree }
      | .i64 n => { s with regs := regSet s.regs dst (.i64 n) }
      | .nullPtr => { s with regs := regSet s.regs dst (.i64 0) }
    | .rcDup arg =>
      match s.regs arg with
      | .bufPtr a =>
        match s.heap.cells a with
        | some obj =>
          if !obj.live || obj.rc = 0 then { s with fault := .useAfterFree }
          else
            let obj' := { obj with rc := obj.rc + 1 }
            { s with heap := s.heap.set a (some obj'), rcOps := s.rcOps + 1 }
        | none => { s with fault := .useAfterFree }
      | _ => { s with rcOps := s.rcOps + 1 }
    | .rcDrop arg =>
      match s.regs arg with
      | .bufPtr a =>
        match s.heap.cells a with
        | some obj =>
          if !obj.live || obj.rc = 0 then { s with fault := .doubleFree }
          else if obj.rc = 1 then
            let obj' := { obj with rc := 0, live := false }
            { s with heap := s.heap.set a (some obj'), rcOps := s.rcOps + 1 }
          else
            let obj' := { obj with rc := obj.rc - 1 }
            { s with heap := s.heap.set a (some obj'), rcOps := s.rcOps + 1 }
        | none => { s with fault := .doubleFree }
      | _ => { s with rcOps := s.rcOps + 1 }
    | .storeMem base val =>
      match s.regs base with
      | .bufPtr a =>
        match s.heap.cells a with
        | some obj =>
          if !obj.live || obj.rc = 0 then { s with fault := .useAfterFree }
          else
            let obj' := { obj with elems := (s.regs val).asInt :: obj.elems }
            { s with heap := s.heap.set a (some obj') }
        | none => { s with fault := .useAfterFree }
      | _ => { s with fault := .nullDeref }
    | .unknownCall dst _arg =>
      { s with regs := regSet s.regs dst (.i64 0) }
    | .wipe arg =>
      match s.regs arg with
      | .bufPtr a =>
        match s.heap.cells a with
        | some obj =>
          if !obj.live || obj.rc = 0 then { s with fault := .useAfterFree }
          else
            let obj' := { obj with elems := List.replicate obj.elems.length 0 }
            { s with heap := s.heap.set a (some obj') }
        | none => { s with fault := .useAfterFree }
      | _ => s

/-- Executes a list of `SliceInstr` sequentially. -/
def execSliceBody (s : SliceState) : List SliceInstr → SliceState
  | [] => s
  | ins :: rest => execSliceBody (stepSliceInstr s ins) rest

theorem execSliceBody_nil (s : SliceState) : execSliceBody s [] = s := rfl

theorem execSliceBody_cons (s : SliceState) (ins : SliceInstr) (rest : List SliceInstr) :
    execSliceBody s (ins :: rest) = execSliceBody (stepSliceInstr s ins) rest := rfl

theorem execSliceBody_append (s : SliceState) (xs ys : List SliceInstr) :
    execSliceBody s (xs ++ ys) = execSliceBody (execSliceBody s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons ins rest ih => simp [execSliceBody, ih]

theorem stepSliceInstr_fault_sticky (s : SliceState) (ins : SliceInstr) (hf : s.fault ≠ .none) :
    stepSliceInstr s ins = s := by
  unfold stepSliceInstr
  simp [hf]

theorem execSliceBody_fault_sticky (s : SliceState) (body : List SliceInstr) (hf : s.fault ≠ .none) :
    execSliceBody s body = s := by
  induction body generalizing s with
  | nil => rfl
  | cons ins rest ih =>
    rw [execSliceBody_cons, stepSliceInstr_fault_sticky s ins hf, ih s hf]

/-! ============================================================================
    Part 3: Dominated-Lifetime Invariants, Zero-Copy View Simulation & Soundness
    ============================================================================ -/

/-- Classifies how an instruction uses `sliceReg`, mirroring `classify_uses` and
    `classify_call_use` in `ir_opt_borrow_slice.zed`. -/
def classifyUse (sliceReg : VReg) (ins : SliceInstr) : UseKind :=
  match ins with
  | .constI64 _ _ => .none
  | .addI64 _ a b | .subI64 _ a b | .cmpLt _ a b | .cmpGt _ a b | .cmpUlt _ a b =>
    if a = sliceReg || b = sliceReg then .escape else .none
  | .selectI64 _ c t f =>
    if c = sliceReg || t = sliceReg || f = sliceReg then .escape else .none
  | .allocBuf _ _ _ => .none
  | .makeSlice _ p lo hi _ _ =>
    if p = sliceReg || lo = sliceReg || hi = sliceReg then .escape else .none
  | .bufLen _ buf _ =>
    if buf = sliceReg then .len else .none
  | .bufGetUnchk _ buf idx _ =>
    if idx = sliceReg then .escape else if buf = sliceReg then .getUnchk else .none
  | .bufGetChk _ buf idx oob _ =>
    if idx = sliceReg || oob = sliceReg then .escape else if buf = sliceReg then .getChk else .none
  | .bufMutSet buf idx val =>
    if buf = sliceReg || idx = sliceReg || val = sliceReg then .escape else .none
  | .roCall _ arg =>
    if arg = sliceReg then .escape else .none
  | .rcDup arg | .rcDrop arg =>
    if arg = sliceReg then .rc else .none
  | .storeMem base val =>
    if base = sliceReg || val = sliceReg then .escape else .none
  | .unknownCall _ arg =>
    if arg = sliceReg then .escape else .none
  | .wipe arg =>
    if arg = sliceReg then .escape else .none

/-- Returns `true` iff `ins` is safe to execute while the borrowed slice `sliceReg` is live,
    mirroring `is_safe_live` in `ir_opt_borrow_slice.zed` (zero stores, zero mutations,
    zero unknown calls, zero wipes, and zero non-self drops). -/
def isSafeLive (sliceReg : VReg) (ins : SliceInstr) : Bool :=
  match ins with
  | .bufMutSet _ _ _ => false
  | .storeMem _ _ => false
  | .unknownCall _ _ => false
  | .wipe _ => false
  | .allocBuf _ _ _ => false
  | .makeSlice _ _ _ _ _ _ => false
  | .rcDrop arg => decide (arg = sliceReg)
  | _ => true

/-- Returns the destination register written by `ins`, if any. -/
def instrDst? : SliceInstr → Option VReg
  | .constI64 dst _ => some dst
  | .addI64 dst _ _ => some dst
  | .subI64 dst _ _ => some dst
  | .cmpLt dst _ _ => some dst
  | .cmpGt dst _ _ => some dst
  | .cmpUlt dst _ _ => some dst
  | .selectI64 dst _ _ _ => some dst
  | .allocBuf dst _ _ => some dst
  | .makeSlice dst _ _ _ _ _ => some dst
  | .bufLen dst _ _ => some dst
  | .bufGetUnchk dst _ _ _ => some dst
  | .bufGetChk dst _ _ _ _ => some dst
  | .roCall dst _ => some dst
  | .unknownCall dst _ => some dst
  | .bufMutSet _ _ _ | .rcDup _ | .rcDrop _ | .storeMem _ _ | .wipe _ => none

/-- Predicate asserting all registers referenced or written by `ins` are strictly below `base`
    (disjoint from the scratch registers `base .. base + 6`) and `ins` never overwrites
    `parentReg` or `sliceReg`. -/
def instrWellScoped (base parentReg sliceReg : VReg) (ins : SliceInstr) : Prop :=
  (match instrDst? ins with
   | some d => d < base ∧ d ≠ parentReg ∧ d ≠ sliceReg
   | none => True) ∧
  (match ins with
   | .constI64 _ _ => True
   | .addI64 _ a b | .subI64 _ a b | .cmpLt _ a b | .cmpGt _ a b | .cmpUlt _ a b =>
     a < base ∧ b < base
   | .selectI64 _ c t f => c < base ∧ t < base ∧ f < base
   | .allocBuf _ _ _ => True
   | .makeSlice _ p lo hi _ _ => p < base ∧ lo < base ∧ hi < base
   | .bufLen _ buf _ => buf < base
   | .bufGetUnchk _ buf idx _ => buf < base ∧ idx < base
   | .bufGetChk _ buf idx oob _ => buf < base ∧ idx < base ∧ oob < base
   | .bufMutSet buf idx val => buf < base ∧ idx < base ∧ val < base
   | .roCall _ arg => arg < base
   | .rcDup arg | .rcDrop arg => arg < base
   | .storeMem b v => b < base ∧ v < base
   | .unknownCall _ arg => arg < base
   | .wipe arg => arg < base)

/-- Exact 11-instruction `emit_view` sequence from `ir_opt_borrow_slice.zed` (lines 326–343).
    Scratch layout at `base`:
    - `base + 0`: `plen`
    - `base + 1`: `z0` (`0`)
    - `base + 2`: `cl_lo`
    - `base + 3`: `slen`
    - `base + 4`, `base + 5`, `base + 6`: temporaries. -/
def emitViewInstrs (base parent lo hi : VReg) (kind : SliceKind) : List SliceInstr :=
  [ .bufLen base parent kind
  , .constI64 (base + 1) 0
  , .cmpLt (base + 4) lo (base + 1)
  , .selectI64 (base + 5) (base + 4) (base + 1) lo
  , .cmpGt (base + 4) (base + 5) base
  , .selectI64 (base + 2) (base + 4) base (base + 5)
  , .cmpGt (base + 4) hi base
  , .selectI64 (base + 6) (base + 4) base hi
  , .cmpGt (base + 4) (base + 6) (base + 2)
  , .subI64 (base + 5) (base + 6) (base + 2)
  , .selectI64 (base + 3) (base + 4) (base + 5) (base + 1)
  ]

/-- Rewrites one instruction in the slice live window, mirroring `rw_i` (lines 345–377). -/
def rewriteSliceInstr (base parentReg sliceReg : VReg) (kind : SliceKind)
    (ins : SliceInstr) : List SliceInstr :=
  match classifyUse sliceReg ins with
  | .rc => []
  | .len =>
    match ins with
    | .bufLen dst _ _ => [.addI64 dst (base + 3) (base + 1)]
    | _ => [ins]
  | .getUnchk =>
    match ins with
    | .bufGetUnchk dst _ idx _ =>
      match kind with
      | .arr =>
        [ .addI64 (base + 5) (base + 2) idx
        , .bufGetUnchk dst parentReg (base + 5) .arr ]
      | .bytes | .str =>
        [ .cmpUlt (base + 4) idx (base + 3)
        , .addI64 (base + 5) (base + 2) idx
        , .selectI64 (base + 5) (base + 4) (base + 5) base
        , .bufGetUnchk dst parentReg (base + 5) kind ]
    | _ => [ins]
  | .getChk =>
    match ins with
    | .bufGetChk dst _ idx oob _ =>
      [ .cmpUlt (base + 4) idx (base + 3)
      , .addI64 (base + 5) (base + 2) idx
      , .selectI64 (base + 5) (base + 4) (base + 5) base
      , .bufGetChk dst parentReg (base + 5) oob kind ]
    | _ => [ins]
  | .none | .escape => [ins]

/-- Rewrites a whole live-window body by mapping `rewriteSliceInstr` and flattening. -/
def rewriteSliceBody (base parentReg sliceReg : VReg) (kind : SliceKind)
    (body : List SliceInstr) : List SliceInstr :=
  body.flatMap (rewriteSliceInstr base parentReg sliceReg kind)

theorem rewriteSliceBody_nil (base parentReg sliceReg : VReg) (kind : SliceKind) :
    rewriteSliceBody base parentReg sliceReg kind [] = [] := rfl

theorem rewriteSliceBody_cons (base parentReg sliceReg : VReg) (kind : SliceKind)
    (ins : SliceInstr) (rest : List SliceInstr) :
    rewriteSliceBody base parentReg sliceReg kind (ins :: rest) =
      rewriteSliceInstr base parentReg sliceReg kind ins ++
        rewriteSliceBody base parentReg sliceReg kind rest := rfl

/-- Helper: single-step evaluation of `constI64`. -/
theorem step_constI64_ok (s : SliceState) (dst : VReg) (imm : Int) (hf : s.fault = .none) :
    stepSliceInstr s (.constI64 dst imm) = { s with regs := regSet s.regs dst (.i64 imm) } := by
  simp [stepSliceInstr, hf]

/-- Helper: single-step evaluation of `subI64`. -/
theorem step_subI64_ok (s : SliceState) (dst a b : VReg) (hf : s.fault = .none) :
    stepSliceInstr s (.subI64 dst a b) =
      { s with regs := regSet s.regs dst (.i64 ((s.regs a).asInt - (s.regs b).asInt)) } := by
  simp [stepSliceInstr, hf]

/-- Helper: single-step evaluation of `cmpLt`. -/
theorem step_cmpLt_ok (s : SliceState) (dst a b : VReg) (hf : s.fault = .none) :
    stepSliceInstr s (.cmpLt dst a b) =
      { s with regs := regSet s.regs dst (.i64 (if (s.regs a).asInt < (s.regs b).asInt then 1 else 0)) } := by
  simp [stepSliceInstr, hf]

/-- Helper: single-step evaluation of `cmpGt`. -/
theorem step_cmpGt_ok (s : SliceState) (dst a b : VReg) (hf : s.fault = .none) :
    stepSliceInstr s (.cmpGt dst a b) =
      { s with regs := regSet s.regs dst (.i64 (if (s.regs a).asInt > (s.regs b).asInt then 1 else 0)) } := by
  simp [stepSliceInstr, hf]

/-- Helper: single-step evaluation of `selectI64`. -/
theorem step_selectI64_ok (s : SliceState) (dst c t f : VReg) (hf : s.fault = .none) :
    stepSliceInstr s (.selectI64 dst c t f) =
      { s with regs := regSet s.regs dst (if (s.regs c).asInt ≠ 0 then s.regs t else s.regs f) } := by
  simp [stepSliceInstr, hf]

/-- Exact specification of `emitViewInstrs`: computes `(plen, 0, clampLo, sliceLen)` into
    `base .. base + 3` with zero heap mutations, zero allocations, and zero RC ops. -/
theorem emitViewInstrs_spec (s : SliceState) (base parent lo hi : VReg)
    (kind : SliceKind) (pa : Addr) (obj : BufObj)
    (hf : s.fault = .none)
    (_hp : parent < base) (hlo : lo < base) (hhi : hi < base)
    (hregP : s.regs parent = .bufPtr pa)
    (hloInt : ∃ n, s.regs lo = .i64 n)
    (hhiInt : ∃ m, s.regs hi = .i64 m)
    (hcell : s.heap.cells pa = some obj)
    (hlive : obj.live = true) (hrc : obj.rc > 0) (hkind : obj.kind = kind) :
    let s' := execSliceBody s (emitViewInstrs base parent lo hi kind)
    s'.fault = .none ∧
    s'.heap = s.heap ∧
    s'.allocCount = s.allocCount ∧
    s'.rcOps = s.rcOps ∧
    s'.regs base = .i64 obj.elems.length ∧
    s'.regs (base + 1) = .i64 0 ∧
    s'.regs (base + 2) = .i64 (clampLo obj.elems.length (s.regs lo).asInt) ∧
    s'.regs (base + 3) = .i64 (sliceLen obj.elems.length (s.regs lo).asInt (s.regs hi).asInt) ∧
    (∀ r, r < base → s'.regs r = s.regs r) := by
  rcases hloInt with ⟨n, hn⟩
  rcases hhiInt with ⟨m, hm⟩
  have hrcne : obj.rc ≠ 0 := Nat.ne_of_gt hrc
  unfold emitViewInstrs
  -- Step 1: bufLen base parent kind
  have hs1 : stepSliceInstr s (.bufLen base parent kind) =
      { s with regs := regSet s.regs base (.i64 obj.elems.length) } := by
    simp [stepSliceInstr, hf, hregP, hcell, hlive, hrcne, hkind]
  simp only [execSliceBody_cons, execSliceBody_nil, hs1]
  -- Step 2..11 via single-step lemmas
  simp only [step_constI64_ok, step_cmpLt_ok, step_selectI64_ok,
    step_cmpGt_ok, step_subI64_ok, hf]
  have hlo0 : lo ≠ base := by dsimp [VReg] at *; omega
  have hlo1 : lo ≠ base + 1 := by dsimp [VReg] at *; omega
  have hlo4 : lo ≠ base + 4 := by dsimp [VReg] at *; omega
  have hhi0 : hi ≠ base := by dsimp [VReg] at *; omega
  have hhi1 : hi ≠ base + 1 := by dsimp [VReg] at *; omega
  have hhi2 : hi ≠ base + 2 := by dsimp [VReg] at *; omega
  have hhi4 : hi ≠ base + 4 := by dsimp [VReg] at *; omega
  have hhi5 : hi ≠ base + 5 := by dsimp [VReg] at *; omega
  have h01 : base ≠ base + 1 := by dsimp [VReg] at *; omega
  have h02 : base ≠ base + 2 := by dsimp [VReg] at *; omega
  have h03 : base ≠ base + 3 := by dsimp [VReg] at *; omega
  have h04 : base ≠ base + 4 := by dsimp [VReg] at *; omega
  have h05 : base ≠ base + 5 := by dsimp [VReg] at *; omega
  have h06 : base ≠ base + 6 := by dsimp [VReg] at *; omega
  have h12 : base + 1 ≠ base + 2 := by dsimp [VReg] at *; omega
  have h13 : base + 1 ≠ base + 3 := by dsimp [VReg] at *; omega
  have h14 : base + 1 ≠ base + 4 := by dsimp [VReg] at *; omega
  have h15 : base + 1 ≠ base + 5 := by dsimp [VReg] at *; omega
  have h16 : base + 1 ≠ base + 6 := by dsimp [VReg] at *; omega
  have h23 : base + 2 ≠ base + 3 := by dsimp [VReg] at *; omega
  have h24 : base + 2 ≠ base + 4 := by dsimp [VReg] at *; omega
  have h25 : base + 2 ≠ base + 5 := by dsimp [VReg] at *; omega
  have h26 : base + 2 ≠ base + 6 := by dsimp [VReg] at *; omega
  have h45 : base + 4 ≠ base + 5 := by dsimp [VReg] at *; omega
  have h46 : base + 4 ≠ base + 6 := by dsimp [VReg] at *; omega
  have h56 : base + 5 ≠ base + 6 := by dsimp [VReg] at *; omega
  have h34 : base + 3 ≠ base + 4 := by dsimp [VReg] at *; omega
  have h35 : base + 3 ≠ base + 5 := by dsimp [VReg] at *; omega
  have h36 : base + 3 ≠ base + 6 := by dsimp [VReg] at *; omega

  -- Now simplify register reads cleanly
  have hclLo0 :
      (if (if n < 0 then (1 : Int) else 0) ≠ 0 then SliceVal.i64 0 else SliceVal.i64 n) =
        SliceVal.i64 (if n < 0 then 0 else n) := by
    by_cases h : n < 0 <;> simp [h]
  have hclLo :
      (if (if (if n < 0 then 0 else n) > (obj.elems.length : Int) then (1 : Int) else 0) ≠ 0
       then SliceVal.i64 obj.elems.length else SliceVal.i64 (if n < 0 then 0 else n)) =
        SliceVal.i64 (clampLo obj.elems.length n) := by
    unfold clampLo
    by_cases h : (if n < 0 then 0 else n) > (obj.elems.length : Int) <;> simp [h]
  have hclHi :
      (if (if m > (obj.elems.length : Int) then (1 : Int) else 0) ≠ 0
       then SliceVal.i64 obj.elems.length else SliceVal.i64 m) =
        SliceVal.i64 (clampHi obj.elems.length m) := by
    unfold clampHi
    by_cases h : m > (obj.elems.length : Int) <;> simp [h]
  have hslen :
      (if (if clampHi obj.elems.length m > clampLo obj.elems.length n then (1 : Int) else 0) ≠ 0
       then SliceVal.i64 (clampHi obj.elems.length m - clampLo obj.elems.length n)
       else SliceVal.i64 0) =
        SliceVal.i64 (sliceLen obj.elems.length n m) := by
    unfold sliceLen
    by_cases h : clampHi obj.elems.length m > clampLo obj.elems.length n <;> simp [h]
  refine ⟨trivial, trivial, trivial, trivial, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [regSet, h01, h02, h03, h04, h05, h06, ↓reduceIte]
  · simp only [regSet, h12, h13, h14, h15, h16, ↓reduceIte]
  · simp only [regSet, h01, h04, h05, h14, h23, h24, h25, h26, h45.symm,
      hlo0, hlo1, hlo4, hn, ↓reduceIte, SliceVal.asInt, hclLo0, hclLo]
  · simp only [regSet, h01, h02, h04, h05, h12, h14, h15, h16, h24, h26,
      h45, h45.symm, h46.symm,
      hlo0, hlo1, hlo4, hhi0, hhi1, hhi2, hhi4, hhi5,
      hn, hm, ↓reduceIte, SliceVal.asInt, hclLo0, hclLo, hclHi, hslen]
  · intro r hr
    have hr0 : r ≠ base := by dsimp [VReg] at *; omega
    have hr1 : r ≠ base + 1 := by dsimp [VReg] at *; omega
    have hr2 : r ≠ base + 2 := by dsimp [VReg] at *; omega
    have hr3 : r ≠ base + 3 := by dsimp [VReg] at *; omega
    have hr4 : r ≠ base + 4 := by dsimp [VReg] at *; omega
    have hr5 : r ≠ base + 5 := by dsimp [VReg] at *; omega
    have hr6 : r ≠ base + 6 := by dsimp [VReg] at *; omega
    simp [regSet, hr0, hr1, hr2, hr3, hr4, hr5, hr6]

/-- Simulation relation between unoptimized execution (with materialized heap slice at
    `sliceAddr`) and zero-copy borrowed-slice execution (with view registers `base .. base + 3`
    and zero slice allocation). -/
structure SliceViewSim (base parentReg sliceReg : VReg) (sliceAddr parentAddr : Addr)
    (kind : SliceKind) (parentElems : List Int) (loVal hiVal : Int)
    (sOrig sOpt : SliceState) : Prop where
  faultOrig   : sOrig.fault = .none
  faultOpt    : sOpt.fault = .none
  parentLt    : parentReg < base
  regSlice    : sOrig.regs sliceReg = .bufPtr sliceAddr
  regParentO  : sOrig.regs parentReg = .bufPtr parentAddr
  regParentB  : sOpt.regs parentReg = .bufPtr parentAddr
  addrNe      : parentAddr ≠ sliceAddr
  regsAgree   : ∀ r, r < base → r ≠ sliceReg → sOrig.regs r = sOpt.regs r
  viewPlen    : sOpt.regs base = .i64 parentElems.length
  viewZero    : sOpt.regs (base + 1) = .i64 0
  viewClLo    : sOpt.regs (base + 2) = .i64 (clampLo parentElems.length loVal)
  viewSlen    : sOpt.regs (base + 3) = .i64 (sliceLen parentElems.length loVal hiVal)
  parentLiveO : ∃ rcP, rcP > 0 ∧
      sOrig.heap.cells parentAddr = some { kind := kind, elems := parentElems, rc := rcP, live := true }
  sliceObj    : ∃ rcS liveS,
      sOrig.heap.cells sliceAddr =
        some { kind := kind, elems := materializeSlice parentElems loVal hiVal, rc := rcS, live := liveS }
  sliceAbsent : sOpt.heap.cells sliceAddr = none
  heapAgree   : ∀ a, a ≠ sliceAddr → sOrig.heap.cells a = sOpt.heap.cells a
  allocSaved  : sOrig.allocCount = sOpt.allocCount + 1
  rcSaved     : sOpt.rcOps ≤ sOrig.rcOps

/-- Entry theorem: executing `makeSlice` in `sOrig` vs `emitViewInstrs` in `sOpt`
    establishes `SliceViewSim` with 1 fewer heap allocation. -/
theorem makeSlice_vs_emitView_establishes_sim (s : SliceState)
    (base parentReg sliceReg loReg hiReg : VReg) (parentAddr : Addr)
    (kind : SliceKind) (secret : Bool) (obj : BufObj)
    (hf : s.fault = .none)
    (hp : parentReg < base) (hlo : loReg < base) (hhi : hiReg < base)
    (hnePS : parentReg ≠ sliceReg)
    (hregP : s.regs parentReg = .bufPtr parentAddr)
    (hloInt : ∃ n, s.regs loReg = .i64 n)
    (hhiInt : ∃ m, s.regs hiReg = .i64 m)
    (hcellP : s.heap.cells parentAddr = some obj)
    (hlive : obj.live = true) (hrc : obj.rc > 0) (hkind : obj.kind = kind)
    (hfresh : s.heap.cells s.heap.nextAddr = none)
    (hpaNe : parentAddr ≠ s.heap.nextAddr) :
    SliceViewSim base parentReg sliceReg s.heap.nextAddr parentAddr kind
      obj.elems (s.regs loReg).asInt (s.regs hiReg).asInt
      (stepSliceInstr s (.makeSlice sliceReg parentReg loReg hiReg kind secret))
      (execSliceBody s (emitViewInstrs base parentReg loReg hiReg kind)) := by
  have hev := emitViewInstrs_spec s base parentReg loReg hiReg kind parentAddr obj
    hf hp hlo hhi hregP hloInt hhiInt hcellP hlive hrc hkind
  rcases hev with ⟨hfB, hheapB, hallocB, hrcB, hplen, hzero, hcllo, hslen, hregsB⟩
  have hrcne : obj.rc ≠ 0 := Nat.ne_of_gt hrc
  have hstep : stepSliceInstr s (.makeSlice sliceReg parentReg loReg hiReg kind secret) =
      { s with
        regs := regSet s.regs sliceReg (.bufPtr s.heap.nextAddr)
        heap := (s.heap.alloc kind (materializeSlice obj.elems (s.regs loReg).asInt (s.regs hiReg).asInt)).1
        allocCount := s.allocCount + 1 } := by
    simp [stepSliceInstr, SliceHeap.alloc, hf, hregP, hcellP, hlive, hrcne, hkind]
  refine
    { faultOrig := by rw [hstep]; exact hf
      faultOpt := hfB
      parentLt := hp
      regSlice := by rw [hstep]; simp [regSet]
      regParentO := by rw [hstep]; simp [regSet, hnePS, hregP]
      regParentB := by rw [hregsB parentReg hp]; exact hregP
      addrNe := hpaNe
      regsAgree := by
        intro r hr hrne
        rw [hstep, hregsB r hr]
        simp [regSet, hrne]
      viewPlen := hplen
      viewZero := hzero
      viewClLo := hcllo
      viewSlen := hslen
      parentLiveO := by
        refine ⟨obj.rc, hrc, ?_⟩
        rw [hstep]
        simp [SliceHeap.alloc, hpaNe, hcellP]
        cases obj; simp_all
      sliceObj := by
        refine ⟨1, true, ?_⟩
        rw [hstep]
        simp [SliceHeap.alloc]
      sliceAbsent := by rw [hheapB]; exact hfresh
      heapAgree := by
        intro a hane
        rw [hstep, hheapB]
        simp [SliceHeap.alloc, hane]
      allocSaved := by rw [hstep, hallocB]
      rcSaved := by rw [hstep, hrcB]; exact Nat.le_refl _ }

/-- Helper: `bufLen` on `sliceReg` simulates `addI64 dst (base + 3) (base + 1)`. -/
theorem step_bufLen_borrow_sim {base parentReg sliceReg dst : VReg}
    {sliceAddr parentAddr : Addr} {kind : SliceKind} {parentElems : List Int}
    {loVal hiVal : Int} {sOrig sOpt : SliceState}
    (hsim : SliceViewSim base parentReg sliceReg sliceAddr parentAddr kind parentElems loVal hiVal sOrig sOpt)
    (hdst : dst < base ∧ dst ≠ parentReg ∧ dst ≠ sliceReg)
    (hsliceLive : ∃ rcS, rcS > 0 ∧
      sOrig.heap.cells sliceAddr =
        some { kind := kind, elems := materializeSlice parentElems loVal hiVal, rc := rcS, live := true }) :
    SliceViewSim base parentReg sliceReg sliceAddr parentAddr kind parentElems loVal hiVal
      (stepSliceInstr sOrig (.bufLen dst sliceReg kind))
      (execSliceBody sOpt (rewriteSliceInstr base parentReg sliceReg kind (.bufLen dst sliceReg kind))) := by
  rcases hsliceLive with ⟨rcS, hrcS, hcellS⟩
  have hrcSne : rcS ≠ 0 := Nat.ne_of_gt hrcS
  have hlen := materializeSlice_length parentElems loVal hiVal
  have hrw : rewriteSliceInstr base parentReg sliceReg kind (.bufLen dst sliceReg kind) =
      [.addI64 dst (base + 3) (base + 1)] := by
    simp [rewriteSliceInstr, classifyUse]
  rw [hrw]
  have hstepO : stepSliceInstr sOrig (.bufLen dst sliceReg kind) =
      { sOrig with regs := regSet sOrig.regs dst (.i64 (sliceLen parentElems.length loVal hiVal)) } := by
    simp [stepSliceInstr, hsim.faultOrig, hsim.regSlice, hcellS, hrcSne, hlen]
  have hstepB : execSliceBody sOpt [.addI64 dst (base + 3) (base + 1)] =
      { sOpt with regs := regSet sOpt.regs dst (.i64 (sliceLen parentElems.length loVal hiVal)) } := by
    simp [execSliceBody, stepSliceInstr, hsim.faultOpt, hsim.viewSlen, hsim.viewZero, SliceVal.asInt]
  have hd0 : base ≠ dst := by dsimp [VReg] at *; omega
  have hd1 : base + 1 ≠ dst := by dsimp [VReg] at *; omega
  have hd2 : base + 2 ≠ dst := by dsimp [VReg] at *; omega
  have hd3 : base + 3 ≠ dst := by dsimp [VReg] at *; omega
  refine
    { faultOrig := by rw [hstepO]; exact hsim.faultOrig
      faultOpt := by rw [hstepB]; exact hsim.faultOpt
      parentLt := hsim.parentLt
      regSlice := by rw [hstepO]; simp [regSet, hdst.2.2.symm, hsim.regSlice]
      regParentO := by rw [hstepO]; simp [regSet, hdst.2.1.symm, hsim.regParentO]
      regParentB := by rw [hstepB]; simp [regSet, hdst.2.1.symm, hsim.regParentB]
      addrNe := hsim.addrNe
      regsAgree := by
        intro r hr hrne
        rw [hstepO, hstepB]
        by_cases h : r = dst
        · simp [regSet, h]
        · simp [regSet, h, hsim.regsAgree r hr hrne]
      viewPlen := by rw [hstepB]; simp [regSet, hd0, hsim.viewPlen]
      viewZero := by rw [hstepB]; simp [regSet, hd1, hsim.viewZero]
      viewClLo := by rw [hstepB]; simp [regSet, hd2, hsim.viewClLo]
      viewSlen := by rw [hstepB]; simp [regSet, hd3, hsim.viewSlen]
      parentLiveO := by rw [hstepO]; exact hsim.parentLiveO
      sliceObj := by rw [hstepO]; exact hsim.sliceObj
      sliceAbsent := by rw [hstepB]; exact hsim.sliceAbsent
      heapAgree := by rw [hstepO, hstepB]; exact hsim.heapAgree
      allocSaved := by rw [hstepO, hstepB]; exact hsim.allocSaved
      rcSaved := by rw [hstepO, hstepB]; exact hsim.rcSaved }

/-- Helper: `bufGetChk` on `sliceReg` simulates the 4-instruction clamped read on `parentReg`. -/
theorem step_bufGetChk_borrow_sim {base parentReg sliceReg dst idx oob : VReg}
    {sliceAddr parentAddr : Addr} {kind : SliceKind} {parentElems : List Int}
    {loVal hiVal : Int} {sOrig sOpt : SliceState}
    (hsim : SliceViewSim base parentReg sliceReg sliceAddr parentAddr kind parentElems loVal hiVal sOrig sOpt)
    (hdst : dst < base ∧ dst ≠ parentReg ∧ dst ≠ sliceReg)
    (hidx : idx < base ∧ idx ≠ sliceReg)
    (hoob : oob < base ∧ oob ≠ sliceReg)
    (hsliceLive : ∃ rcS, rcS > 0 ∧
      sOrig.heap.cells sliceAddr =
        some { kind := kind, elems := materializeSlice parentElems loVal hiVal, rc := rcS, live := true }) :
    SliceViewSim base parentReg sliceReg sliceAddr parentAddr kind parentElems loVal hiVal
      (stepSliceInstr sOrig (.bufGetChk dst sliceReg idx oob kind))
      (execSliceBody sOpt (rewriteSliceInstr base parentReg sliceReg kind (.bufGetChk dst sliceReg idx oob kind))) := by
  rcases hsliceLive with ⟨rcS, hrcS, hcellS⟩
  rcases hsim.parentLiveO with ⟨rcP, hrcP, hcellPO⟩
  have hcellPB : sOpt.heap.cells parentAddr =
      some { kind := kind, elems := parentElems, rc := rcP, live := true } := by
    rw [← hsim.heapAgree parentAddr hsim.addrNe]; exact hcellPO
  have hrcSne : rcS ≠ 0 := Nat.ne_of_gt hrcS
  have hrcPne : rcP ≠ 0 := Nat.ne_of_gt hrcP
  have hidxEq : sOrig.regs idx = sOpt.regs idx := hsim.regsAgree idx hidx.1 hidx.2
  have hoobEq : sOrig.regs oob = sOpt.regs oob := hsim.regsAgree oob hoob.1 hoob.2
  have hrw : rewriteSliceInstr base parentReg sliceReg kind (.bufGetChk dst sliceReg idx oob kind) =
      [ .cmpUlt (base + 4) idx (base + 3)
      , .addI64 (base + 5) (base + 2) idx
      , .selectI64 (base + 5) (base + 4) (base + 5) base
      , .bufGetChk dst parentReg (base + 5) oob kind ] := by
    simp [rewriteSliceInstr, classifyUse, hidx.2, hoob.2]
  rw [hrw]
  have hstepO : stepSliceInstr sOrig (.bufGetChk dst sliceReg idx oob kind) =
      { sOrig with
        regs := regSet sOrig.regs dst
          (.i64 (bufReadChecked (materializeSlice parentElems loVal hiVal)
            (sOpt.regs idx).asInt (sOpt.regs oob).asInt)) } := by
    simp [stepSliceInstr, hsim.faultOrig, hsim.regSlice, hcellS, hrcSne, hidxEq, hoobEq]
  have hparLt := hsim.parentLt
  have h04 : base ≠ base + 4 := by dsimp [VReg] at *; omega
  have h05 : base ≠ base + 5 := by dsimp [VReg] at *; omega
  have h24 : base + 2 ≠ base + 4 := by dsimp [VReg] at *; omega
  have h45 : base + 4 ≠ base + 5 := by dsimp [VReg] at *; omega
  have hp4 : parentReg ≠ base + 4 := by dsimp [VReg] at *; omega
  have hp5 : parentReg ≠ base + 5 := by dsimp [VReg] at *; omega
  have hi4 : idx ≠ base + 4 := by dsimp [VReg] at *; omega
  have ho4 : oob ≠ base + 4 := by dsimp [VReg] at *; omega
  have ho5 : oob ≠ base + 5 := by dsimp [VReg] at *; omega
  have hequiv := slice_checked_read_equiv parentElems loVal hiVal
    (sOpt.regs idx).asInt (sOpt.regs oob).asInt
  have hadjEq :
      (if (if 0 ≤ (sOpt.regs idx).asInt ∧
              (sOpt.regs idx).asInt < sliceLen parentElems.length loVal hiVal
           then (1 : Int) else 0) ≠ 0
       then SliceVal.i64 (clampLo parentElems.length loVal + (sOpt.regs idx).asInt)
       else SliceVal.i64 parentElems.length).asInt =
      adjChkIdx (clampLo parentElems.length loVal) (sliceLen parentElems.length loVal hiVal)
        parentElems.length (sOpt.regs idx).asInt := by
    unfold adjChkIdx inSliceBounds
    by_cases hc : 0 ≤ (sOpt.regs idx).asInt ∧
        (sOpt.regs idx).asInt < sliceLen parentElems.length loVal hiVal
    · dsimp only [SliceVal.asInt] at hc ⊢
      simp [hc]
    · dsimp only [SliceVal.asInt] at hc ⊢
      simp [hc]
  have hstepB :
      execSliceBody sOpt
        [ .cmpUlt (base + 4) idx (base + 3)
        , .addI64 (base + 5) (base + 2) idx
        , .selectI64 (base + 5) (base + 4) (base + 5) base
        , .bufGetChk dst parentReg (base + 5) oob kind ] =
      { sOpt with
        regs := regSet
          (regSet (regSet (regSet sOpt.regs (base + 4)
            (.i64 (if 0 ≤ (sOpt.regs idx).asInt ∧
                      (sOpt.regs idx).asInt < sliceLen parentElems.length loVal hiVal
                   then 1 else 0)))
            (base + 5) (.i64 (clampLo parentElems.length loVal + (sOpt.regs idx).asInt)))
            (base + 5)
            (if (if 0 ≤ (sOpt.regs idx).asInt ∧
                    (sOpt.regs idx).asInt < sliceLen parentElems.length loVal hiVal
                 then (1 : Int) else 0) ≠ 0
             then .i64 (clampLo parentElems.length loVal + (sOpt.regs idx).asInt)
             else .i64 parentElems.length))
          dst (.i64 (bufReadChecked (materializeSlice parentElems loVal hiVal)
            (sOpt.regs idx).asInt (sOpt.regs oob).asInt)) } := by
    simp only [execSliceBody, stepSliceInstr, hsim.faultOpt, ne_eq, not_true_eq_false, ↓reduceIte,
      hsim.viewSlen, hsim.viewClLo, hsim.viewPlen, hsim.regParentB, hcellPB, hrcPne,
      Bool.not_true, Bool.false_or, decide_false, Bool.false_eq_true, regSet,
      h04, h05, h24, h45, hp4, hp5, hi4, ho4, ho5, SliceVal.asInt_i64]
    rw [hadjEq, ← hequiv]
  have hd0 : base ≠ dst := by dsimp [VReg] at *; omega
  have hd1 : base + 1 ≠ dst := by dsimp [VReg] at *; omega
  have hd2 : base + 2 ≠ dst := by dsimp [VReg] at *; omega
  have hd3 : base + 3 ≠ dst := by dsimp [VReg] at *; omega
  have h14 : base + 1 ≠ base + 4 := by dsimp [VReg] at *; omega
  have h15 : base + 1 ≠ base + 5 := by dsimp [VReg] at *; omega
  have h25 : base + 2 ≠ base + 5 := by dsimp [VReg] at *; omega
  have h34 : base + 3 ≠ base + 4 := by dsimp [VReg] at *; omega
  have h35 : base + 3 ≠ base + 5 := by dsimp [VReg] at *; omega
  refine
    { faultOrig := by rw [hstepO]; exact hsim.faultOrig
      faultOpt := by rw [hstepB]; exact hsim.faultOpt
      parentLt := hsim.parentLt
      regSlice := by rw [hstepO]; simp [regSet, hdst.2.2.symm, hsim.regSlice]
      regParentO := by rw [hstepO]; simp [regSet, hdst.2.1.symm, hsim.regParentO]
      regParentB := by rw [hstepB]; simp [regSet, hdst.2.1.symm, hp4, hp5, hsim.regParentB]
      addrNe := hsim.addrNe
      regsAgree := by
        intro r hr hrne
        have hr4 : r ≠ base + 4 := by dsimp [VReg] at *; omega
        have hr5 : r ≠ base + 5 := by dsimp [VReg] at *; omega
        rw [hstepO, hstepB]
        by_cases h : r = dst
        · simp [regSet, h]
        · simp [regSet, h, hr4, hr5, hsim.regsAgree r hr hrne]
      viewPlen := by rw [hstepB]; simp [regSet, hd0, hsim.viewPlen]
      viewZero := by rw [hstepB]; simp [regSet, hd1, hsim.viewZero]
      viewClLo := by rw [hstepB]; simp [regSet, hd2, hsim.viewClLo]
      viewSlen := by rw [hstepB]; simp [regSet, hd3, hsim.viewSlen]
      parentLiveO := by rw [hstepO]; exact hsim.parentLiveO
      sliceObj := by rw [hstepO]; exact hsim.sliceObj
      sliceAbsent := by rw [hstepB]; exact hsim.sliceAbsent
      heapAgree := by rw [hstepO, hstepB]; exact hsim.heapAgree
      allocSaved := by rw [hstepO, hstepB]; exact hsim.allocSaved
      rcSaved := by rw [hstepO, hstepB]; exact hsim.rcSaved }

/-- Helper: `bufGetUnchk` on `sliceReg` for `.bytes`/`.str` simulates the 4-instruction
    clamped unchecked read on `parentReg` (exact match even on OOB indices). -/
theorem step_bufGetUnchk_bytes_str_borrow_sim {base parentReg sliceReg dst idx : VReg}
    {sliceAddr parentAddr : Addr} {kind : SliceKind} {parentElems : List Int}
    {loVal hiVal : Int} {sOrig sOpt : SliceState}
    (hkind : kind ≠ .arr)
    (hsim : SliceViewSim base parentReg sliceReg sliceAddr parentAddr kind parentElems loVal hiVal sOrig sOpt)
    (hdst : dst < base ∧ dst ≠ parentReg ∧ dst ≠ sliceReg)
    (hidx : idx < base ∧ idx ≠ sliceReg)
    (hsliceLive : ∃ rcS, rcS > 0 ∧
      sOrig.heap.cells sliceAddr =
        some { kind := kind, elems := materializeSlice parentElems loVal hiVal, rc := rcS, live := true }) :
    SliceViewSim base parentReg sliceReg sliceAddr parentAddr kind parentElems loVal hiVal
      (stepSliceInstr sOrig (.bufGetUnchk dst sliceReg idx kind))
      (execSliceBody sOpt (rewriteSliceInstr base parentReg sliceReg kind (.bufGetUnchk dst sliceReg idx kind))) := by
  rcases hsliceLive with ⟨rcS, hrcS, hcellS⟩
  rcases hsim.parentLiveO with ⟨rcP, hrcP, hcellPO⟩
  have hcellPB : sOpt.heap.cells parentAddr =
      some { kind := kind, elems := parentElems, rc := rcP, live := true } := by
    rw [← hsim.heapAgree parentAddr hsim.addrNe]; exact hcellPO
  have hrcSne : rcS ≠ 0 := Nat.ne_of_gt hrcS
  have hrcPne : rcP ≠ 0 := Nat.ne_of_gt hrcP
  have hidxEq : sOrig.regs idx = sOpt.regs idx := hsim.regsAgree idx hidx.1 hidx.2
  have hrw : rewriteSliceInstr base parentReg sliceReg kind (.bufGetUnchk dst sliceReg idx kind) =
      [ .cmpUlt (base + 4) idx (base + 3)
      , .addI64 (base + 5) (base + 2) idx
      , .selectI64 (base + 5) (base + 4) (base + 5) base
      , .bufGetUnchk dst parentReg (base + 5) kind ] := by
    cases kind with
    | arr => exact absurd rfl hkind
    | bytes => simp [rewriteSliceInstr, classifyUse, hidx.2]
    | str => simp [rewriteSliceInstr, classifyUse, hidx.2]
  rw [hrw]
  have hstepO : stepSliceInstr sOrig (.bufGetUnchk dst sliceReg idx kind) =
      { sOrig with
        regs := regSet sOrig.regs dst
          (.i64 (bufReadUnchecked (materializeSlice parentElems loVal hiVal) (sOpt.regs idx).asInt)) } := by
    simp [stepSliceInstr, hsim.faultOrig, hsim.regSlice, hcellS, hrcSne, hidxEq]
  have hparLt := hsim.parentLt
  have h04 : base ≠ base + 4 := by dsimp [VReg] at *; omega
  have h05 : base ≠ base + 5 := by dsimp [VReg] at *; omega
  have h24 : base + 2 ≠ base + 4 := by dsimp [VReg] at *; omega
  have h45 : base + 4 ≠ base + 5 := by dsimp [VReg] at *; omega
  have hp4 : parentReg ≠ base + 4 := by dsimp [VReg] at *; omega
  have hp5 : parentReg ≠ base + 5 := by dsimp [VReg] at *; omega
  have hi4 : idx ≠ base + 4 := by dsimp [VReg] at *; omega
  have hequiv := slice_unchecked_bytes_str_read_equiv kind hkind parentElems loVal hiVal (sOpt.regs idx).asInt
  have hadjEq :
      (if (if 0 ≤ (sOpt.regs idx).asInt ∧
              (sOpt.regs idx).asInt < sliceLen parentElems.length loVal hiVal
           then (1 : Int) else 0) ≠ 0
       then SliceVal.i64 (clampLo parentElems.length loVal + (sOpt.regs idx).asInt)
       else SliceVal.i64 parentElems.length).asInt =
      adjUnchkIdx kind (clampLo parentElems.length loVal) (sliceLen parentElems.length loVal hiVal)
        parentElems.length (sOpt.regs idx).asInt := by
    cases kind with
    | arr => exact absurd rfl hkind
    | bytes =>
      unfold adjUnchkIdx inSliceBounds
      by_cases hc : 0 ≤ (sOpt.regs idx).asInt ∧
          (sOpt.regs idx).asInt < sliceLen parentElems.length loVal hiVal
      · dsimp only [SliceVal.asInt] at hc ⊢
        simp [hc]
      · dsimp only [SliceVal.asInt] at hc ⊢
        simp [hc]
    | str =>
      unfold adjUnchkIdx inSliceBounds
      by_cases hc : 0 ≤ (sOpt.regs idx).asInt ∧
          (sOpt.regs idx).asInt < sliceLen parentElems.length loVal hiVal
      · dsimp only [SliceVal.asInt] at hc ⊢
        simp [hc]
      · dsimp only [SliceVal.asInt] at hc ⊢
        simp [hc]
  have hstepB :
      execSliceBody sOpt
        [ .cmpUlt (base + 4) idx (base + 3)
        , .addI64 (base + 5) (base + 2) idx
        , .selectI64 (base + 5) (base + 4) (base + 5) base
        , .bufGetUnchk dst parentReg (base + 5) kind ] =
      { sOpt with
        regs := regSet
          (regSet (regSet (regSet sOpt.regs (base + 4)
            (.i64 (if 0 ≤ (sOpt.regs idx).asInt ∧
                      (sOpt.regs idx).asInt < sliceLen parentElems.length loVal hiVal
                   then 1 else 0)))
            (base + 5) (.i64 (clampLo parentElems.length loVal + (sOpt.regs idx).asInt)))
            (base + 5)
            (if (if 0 ≤ (sOpt.regs idx).asInt ∧
                    (sOpt.regs idx).asInt < sliceLen parentElems.length loVal hiVal
                 then (1 : Int) else 0) ≠ 0
             then .i64 (clampLo parentElems.length loVal + (sOpt.regs idx).asInt)
             else .i64 parentElems.length))
          dst (.i64 (bufReadUnchecked (materializeSlice parentElems loVal hiVal) (sOpt.regs idx).asInt)) } := by
    simp only [execSliceBody, stepSliceInstr, hsim.faultOpt, ne_eq, not_true_eq_false, ↓reduceIte,
      hsim.viewSlen, hsim.viewClLo, hsim.viewPlen, hsim.regParentB, hcellPB, hrcPne,
      Bool.not_true, Bool.false_or, decide_false, Bool.false_eq_true, regSet,
      h04, h05, h24, h45, hp4, hp5, hi4, SliceVal.asInt_i64]
    rw [hadjEq, ← hequiv]
  have hd0 : base ≠ dst := by dsimp [VReg] at *; omega
  have hd1 : base + 1 ≠ dst := by dsimp [VReg] at *; omega
  have hd2 : base + 2 ≠ dst := by dsimp [VReg] at *; omega
  have hd3 : base + 3 ≠ dst := by dsimp [VReg] at *; omega
  have h14 : base + 1 ≠ base + 4 := by dsimp [VReg] at *; omega
  have h15 : base + 1 ≠ base + 5 := by dsimp [VReg] at *; omega
  have h25 : base + 2 ≠ base + 5 := by dsimp [VReg] at *; omega
  have h34 : base + 3 ≠ base + 4 := by dsimp [VReg] at *; omega
  have h35 : base + 3 ≠ base + 5 := by dsimp [VReg] at *; omega
  refine
    { faultOrig := by rw [hstepO]; exact hsim.faultOrig
      faultOpt := by rw [hstepB]; exact hsim.faultOpt
      parentLt := hsim.parentLt
      regSlice := by rw [hstepO]; simp [regSet, hdst.2.2.symm, hsim.regSlice]
      regParentO := by rw [hstepO]; simp [regSet, hdst.2.1.symm, hsim.regParentO]
      regParentB := by rw [hstepB]; simp [regSet, hdst.2.1.symm, hp4, hp5, hsim.regParentB]
      addrNe := hsim.addrNe
      regsAgree := by
        intro r hr hrne
        have hr4 : r ≠ base + 4 := by dsimp [VReg] at *; omega
        have hr5 : r ≠ base + 5 := by dsimp [VReg] at *; omega
        rw [hstepO, hstepB]
        by_cases h : r = dst
        · simp [regSet, h]
        · simp [regSet, h, hr4, hr5, hsim.regsAgree r hr hrne]
      viewPlen := by rw [hstepB]; simp [regSet, hd0, hsim.viewPlen]
      viewZero := by rw [hstepB]; simp [regSet, hd1, hsim.viewZero]
      viewClLo := by rw [hstepB]; simp [regSet, hd2, hsim.viewClLo]
      viewSlen := by rw [hstepB]; simp [regSet, hd3, hsim.viewSlen]
      parentLiveO := by rw [hstepO]; exact hsim.parentLiveO
      sliceObj := by rw [hstepO]; exact hsim.sliceObj
      sliceAbsent := by rw [hstepB]; exact hsim.sliceAbsent
      heapAgree := by rw [hstepO, hstepB]; exact hsim.heapAgree
      allocSaved := by rw [hstepO, hstepB]; exact hsim.allocSaved
      rcSaved := by rw [hstepO, hstepB]; exact hsim.rcSaved }

/-- Helper: `bufGetUnchk` on `sliceReg` for `.arr` (with in-bounds index) simulates
    `addI64 (base + 5) (base + 2) idx; bufGetUnchk dst parentReg (base + 5) .arr`. -/
theorem step_bufGetUnchk_arr_borrow_sim {base parentReg sliceReg dst idx : VReg}
    {sliceAddr parentAddr : Addr} {parentElems : List Int}
    {loVal hiVal : Int} {sOrig sOpt : SliceState}
    (hsim : SliceViewSim base parentReg sliceReg sliceAddr parentAddr .arr parentElems loVal hiVal sOrig sOpt)
    (hdst : dst < base ∧ dst ≠ parentReg ∧ dst ≠ sliceReg)
    (hidx : idx < base ∧ idx ≠ sliceReg)
    (hinB : 0 ≤ (sOpt.regs idx).asInt ∧ (sOpt.regs idx).asInt < sliceLen parentElems.length loVal hiVal)
    (hsliceLive : ∃ rcS, rcS > 0 ∧
      sOrig.heap.cells sliceAddr =
        some { kind := .arr, elems := materializeSlice parentElems loVal hiVal, rc := rcS, live := true }) :
    SliceViewSim base parentReg sliceReg sliceAddr parentAddr .arr parentElems loVal hiVal
      (stepSliceInstr sOrig (.bufGetUnchk dst sliceReg idx .arr))
      (execSliceBody sOpt (rewriteSliceInstr base parentReg sliceReg .arr (.bufGetUnchk dst sliceReg idx .arr))) := by
  rcases hsliceLive with ⟨rcS, hrcS, hcellS⟩
  rcases hsim.parentLiveO with ⟨rcP, hrcP, hcellPO⟩
  have hcellPB : sOpt.heap.cells parentAddr =
      some { kind := .arr, elems := parentElems, rc := rcP, live := true } := by
    rw [← hsim.heapAgree parentAddr hsim.addrNe]; exact hcellPO
  have hrcSne : rcS ≠ 0 := Nat.ne_of_gt hrcS
  have hrcPne : rcP ≠ 0 := Nat.ne_of_gt hrcP
  have hidxEq : sOrig.regs idx = sOpt.regs idx := hsim.regsAgree idx hidx.1 hidx.2
  have hrw : rewriteSliceInstr base parentReg sliceReg .arr (.bufGetUnchk dst sliceReg idx .arr) =
      [ .addI64 (base + 5) (base + 2) idx
      , .bufGetUnchk dst parentReg (base + 5) .arr ] := by
    simp [rewriteSliceInstr, classifyUse, hidx.2]
  rw [hrw]
  have hstepO : stepSliceInstr sOrig (.bufGetUnchk dst sliceReg idx .arr) =
      { sOrig with
        regs := regSet sOrig.regs dst
          (.i64 (bufReadUnchecked (materializeSlice parentElems loVal hiVal) (sOpt.regs idx).asInt)) } := by
    simp [stepSliceInstr, hsim.faultOrig, hsim.regSlice, hcellS, hrcSne, hidxEq]
  have hparLt := hsim.parentLt
  have hp5 : parentReg ≠ base + 5 := by dsimp [VReg] at *; omega
  have hequiv := slice_unchecked_arr_read_equiv parentElems loVal hiVal (sOpt.regs idx).asInt hinB
  dsimp only [adjUnchkIdx] at hequiv
  have hstepB :
      execSliceBody sOpt
        [ .addI64 (base + 5) (base + 2) idx
        , .bufGetUnchk dst parentReg (base + 5) .arr ] =
      { sOpt with
        regs := regSet
          (regSet sOpt.regs (base + 5) (.i64 (clampLo parentElems.length loVal + (sOpt.regs idx).asInt)))
          dst (.i64 (bufReadUnchecked (materializeSlice parentElems loVal hiVal) (sOpt.regs idx).asInt)) } := by
    simp only [execSliceBody, stepSliceInstr, hsim.faultOpt, ne_eq, not_true_eq_false, ↓reduceIte,
      hsim.viewClLo, hsim.regParentB, hcellPB, hrcPne, Bool.not_true, Bool.false_or,
      decide_false, Bool.false_eq_true, regSet, hp5, SliceVal.asInt_i64]
    rw [← hequiv]
  have hd0 : base ≠ dst := by dsimp [VReg] at *; omega
  have hd1 : base + 1 ≠ dst := by dsimp [VReg] at *; omega
  have hd2 : base + 2 ≠ dst := by dsimp [VReg] at *; omega
  have hd3 : base + 3 ≠ dst := by dsimp [VReg] at *; omega
  have h05 : base ≠ base + 5 := by dsimp [VReg] at *; omega
  have h15 : base + 1 ≠ base + 5 := by dsimp [VReg] at *; omega
  have h25 : base + 2 ≠ base + 5 := by dsimp [VReg] at *; omega
  have h35 : base + 3 ≠ base + 5 := by dsimp [VReg] at *; omega
  refine
    { faultOrig := by rw [hstepO]; exact hsim.faultOrig
      faultOpt := by rw [hstepB]; exact hsim.faultOpt
      parentLt := hsim.parentLt
      regSlice := by rw [hstepO]; simp [regSet, hdst.2.2.symm, hsim.regSlice]
      regParentO := by rw [hstepO]; simp [regSet, hdst.2.1.symm, hsim.regParentO]
      regParentB := by rw [hstepB]; simp [regSet, hdst.2.1.symm, hp5, hsim.regParentB]
      addrNe := hsim.addrNe
      regsAgree := by
        intro r hr hrne
        have hr5 : r ≠ base + 5 := by dsimp [VReg] at *; omega
        rw [hstepO, hstepB]
        by_cases h : r = dst
        · simp [regSet, h]
        · simp [regSet, h, hr5, hsim.regsAgree r hr hrne]
      viewPlen := by rw [hstepB]; simp [regSet, hd0, hsim.viewPlen]
      viewZero := by rw [hstepB]; simp [regSet, hd1, hsim.viewZero]
      viewClLo := by rw [hstepB]; simp [regSet, hd2, hsim.viewClLo]
      viewSlen := by rw [hstepB]; simp [regSet, hd3, hsim.viewSlen]
      parentLiveO := by rw [hstepO]; exact hsim.parentLiveO
      sliceObj := by rw [hstepO]; exact hsim.sliceObj
      sliceAbsent := by rw [hstepB]; exact hsim.sliceAbsent
      heapAgree := by rw [hstepO, hstepB]; exact hsim.heapAgree
      allocSaved := by rw [hstepO, hstepB]; exact hsim.allocSaved
      rcSaved := by rw [hstepO, hstepB]; exact hsim.rcSaved }

/-- Helper: `rcDup sliceReg` is elided (`[]`), preserving `SliceViewSim` and saving 1 RC op. -/
theorem step_rcDup_slice_elide_sim {base parentReg sliceReg : VReg}
    {sliceAddr parentAddr : Addr} {kind : SliceKind} {parentElems : List Int}
    {loVal hiVal : Int} {sOrig sOpt : SliceState}
    (hsim : SliceViewSim base parentReg sliceReg sliceAddr parentAddr kind parentElems loVal hiVal sOrig sOpt)
    (hsliceLive : ∃ rcS, rcS > 0 ∧
      sOrig.heap.cells sliceAddr =
        some { kind := kind, elems := materializeSlice parentElems loVal hiVal, rc := rcS, live := true }) :
    SliceViewSim base parentReg sliceReg sliceAddr parentAddr kind parentElems loVal hiVal
      (stepSliceInstr sOrig (.rcDup sliceReg))
      (execSliceBody sOpt (rewriteSliceInstr base parentReg sliceReg kind (.rcDup sliceReg))) ∧
    (execSliceBody sOpt (rewriteSliceInstr base parentReg sliceReg kind (.rcDup sliceReg))).rcOps + 1 ≤
      (stepSliceInstr sOrig (.rcDup sliceReg)).rcOps := by
  rcases hsliceLive with ⟨rcS, hrcS, hcellS⟩
  have hrcSne : rcS ≠ 0 := Nat.ne_of_gt hrcS
  have hrw : rewriteSliceInstr base parentReg sliceReg kind (.rcDup sliceReg) = [] := by
    simp [rewriteSliceInstr, classifyUse]
  rw [hrw, execSliceBody_nil]
  have hstepO : stepSliceInstr sOrig (.rcDup sliceReg) =
      { sOrig with
        heap := sOrig.heap.set sliceAddr
          (some { kind := kind, elems := materializeSlice parentElems loVal hiVal, rc := rcS + 1, live := true })
        rcOps := sOrig.rcOps + 1 } := by
    simp [stepSliceInstr, hsim.faultOrig, hsim.regSlice, hcellS, hrcSne]
  constructor
  · refine
      { faultOrig := by rw [hstepO]; exact hsim.faultOrig
        faultOpt := hsim.faultOpt
        parentLt := hsim.parentLt
        regSlice := by rw [hstepO]; exact hsim.regSlice
        regParentO := by rw [hstepO]; exact hsim.regParentO
        regParentB := hsim.regParentB
        addrNe := hsim.addrNe
        regsAgree := by rw [hstepO]; exact hsim.regsAgree
        viewPlen := hsim.viewPlen
        viewZero := hsim.viewZero
        viewClLo := hsim.viewClLo
        viewSlen := hsim.viewSlen
        parentLiveO := by
          rcases hsim.parentLiveO with ⟨rcP, hrcP, hcellP⟩
          refine ⟨rcP, hrcP, ?_⟩
          rw [hstepO]
          simp [SliceHeap.set, hsim.addrNe, hcellP]
        sliceObj := by
          refine ⟨rcS + 1, true, ?_⟩
          rw [hstepO]
          simp [SliceHeap.set]
        sliceAbsent := hsim.sliceAbsent
        heapAgree := by
          intro a hane
          rw [hstepO]
          simp [SliceHeap.set, hane, hsim.heapAgree a hane]
        allocSaved := by rw [hstepO]; exact hsim.allocSaved
        rcSaved := by rw [hstepO]; exact Nat.le_trans hsim.rcSaved (Nat.le_succ _) }
  · rw [hstepO]; exact Nat.lt_succ_of_le hsim.rcSaved

/-- Helper: `rcDrop sliceReg` is elided (`[]`), preserving `SliceViewSim` and saving 1 RC op. -/
theorem step_rcDrop_slice_elide_sim {base parentReg sliceReg : VReg}
    {sliceAddr parentAddr : Addr} {kind : SliceKind} {parentElems : List Int}
    {loVal hiVal : Int} {sOrig sOpt : SliceState}
    (hsim : SliceViewSim base parentReg sliceReg sliceAddr parentAddr kind parentElems loVal hiVal sOrig sOpt)
    (hsliceLive : ∃ rcS, rcS > 0 ∧
      sOrig.heap.cells sliceAddr =
        some { kind := kind, elems := materializeSlice parentElems loVal hiVal, rc := rcS, live := true }) :
    SliceViewSim base parentReg sliceReg sliceAddr parentAddr kind parentElems loVal hiVal
      (stepSliceInstr sOrig (.rcDrop sliceReg))
      (execSliceBody sOpt (rewriteSliceInstr base parentReg sliceReg kind (.rcDrop sliceReg))) ∧
    (execSliceBody sOpt (rewriteSliceInstr base parentReg sliceReg kind (.rcDrop sliceReg))).rcOps + 1 ≤
      (stepSliceInstr sOrig (.rcDrop sliceReg)).rcOps := by
  rcases hsliceLive with ⟨rcS, hrcS, hcellS⟩
  have hrcSne : rcS ≠ 0 := Nat.ne_of_gt hrcS
  have hrw : rewriteSliceInstr base parentReg sliceReg kind (.rcDrop sliceReg) = [] := by
    simp [rewriteSliceInstr, classifyUse]
  rw [hrw, execSliceBody_nil]
  by_cases hrc1 : rcS = 1
  · have hstepO : stepSliceInstr sOrig (.rcDrop sliceReg) =
        { sOrig with
          heap := sOrig.heap.set sliceAddr
            (some { kind := kind, elems := materializeSlice parentElems loVal hiVal, rc := 0, live := false })
          rcOps := sOrig.rcOps + 1 } := by
      simp [stepSliceInstr, hsim.faultOrig, hsim.regSlice, hcellS, hrc1]
    constructor
    · refine
        { faultOrig := by rw [hstepO]; exact hsim.faultOrig
          faultOpt := hsim.faultOpt
          parentLt := hsim.parentLt
          regSlice := by rw [hstepO]; exact hsim.regSlice
          regParentO := by rw [hstepO]; exact hsim.regParentO
          regParentB := hsim.regParentB
          addrNe := hsim.addrNe
          regsAgree := by rw [hstepO]; exact hsim.regsAgree
          viewPlen := hsim.viewPlen
          viewZero := hsim.viewZero
          viewClLo := hsim.viewClLo
          viewSlen := hsim.viewSlen
          parentLiveO := by
            rcases hsim.parentLiveO with ⟨rcP, hrcP, hcellP⟩
            refine ⟨rcP, hrcP, ?_⟩
            rw [hstepO]; simp [SliceHeap.set, hsim.addrNe, hcellP]
          sliceObj := by
            refine ⟨0, false, ?_⟩
            rw [hstepO]; simp [SliceHeap.set]
          sliceAbsent := hsim.sliceAbsent
          heapAgree := by
            intro a hane
            rw [hstepO]; simp [SliceHeap.set, hane, hsim.heapAgree a hane]
          allocSaved := by rw [hstepO]; exact hsim.allocSaved
          rcSaved := by rw [hstepO]; exact Nat.le_trans hsim.rcSaved (Nat.le_succ _) }
    · rw [hstepO]; exact Nat.lt_succ_of_le hsim.rcSaved
  · have hstepO : stepSliceInstr sOrig (.rcDrop sliceReg) =
        { sOrig with
          heap := sOrig.heap.set sliceAddr
            (some { kind := kind, elems := materializeSlice parentElems loVal hiVal, rc := rcS - 1, live := true })
          rcOps := sOrig.rcOps + 1 } := by
      simp [stepSliceInstr, hsim.faultOrig, hsim.regSlice, hcellS, hrcSne, hrc1]
    constructor
    · refine
        { faultOrig := by rw [hstepO]; exact hsim.faultOrig
          faultOpt := hsim.faultOpt
          parentLt := hsim.parentLt
          regSlice := by rw [hstepO]; exact hsim.regSlice
          regParentO := by rw [hstepO]; exact hsim.regParentO
          regParentB := hsim.regParentB
          addrNe := hsim.addrNe
          regsAgree := by rw [hstepO]; exact hsim.regsAgree
          viewPlen := hsim.viewPlen
          viewZero := hsim.viewZero
          viewClLo := hsim.viewClLo
          viewSlen := hsim.viewSlen
          parentLiveO := by
            rcases hsim.parentLiveO with ⟨rcP, hrcP, hcellP⟩
            refine ⟨rcP, hrcP, ?_⟩
            rw [hstepO]; simp [SliceHeap.set, hsim.addrNe, hcellP]
          sliceObj := by
            refine ⟨rcS - 1, true, ?_⟩
            rw [hstepO]; simp [SliceHeap.set]
          sliceAbsent := hsim.sliceAbsent
          heapAgree := by
            intro a hane
            rw [hstepO]; simp [SliceHeap.set, hane, hsim.heapAgree a hane]
          allocSaved := by rw [hstepO]; exact hsim.allocSaved
          rcSaved := by rw [hstepO]; exact Nat.le_trans hsim.rcSaved (Nat.le_succ _) }
    · rw [hstepO]; exact Nat.lt_succ_of_le hsim.rcSaved

/-- Helper: any `isSafeLive` instruction not touching `sliceReg` (i.e., `classifyUse = .none`)
    and not aliasing `sliceAddr` preserves `SliceViewSim` (assuming original step does not fault). -/
theorem step_safeLive_other_borrow_sim {base parentReg sliceReg : VReg}
    {sliceAddr parentAddr : Addr} {kind : SliceKind} {parentElems : List Int}
    {loVal hiVal : Int} {sOrig sOpt : SliceState} {ins : SliceInstr}
    (hsim : SliceViewSim base parentReg sliceReg sliceAddr parentAddr kind parentElems loVal hiVal sOrig sOpt)
    (hsafe : isSafeLive sliceReg ins = true)
    (huse : classifyUse sliceReg ins = .none)
    (hscope : instrWellScoped base parentReg sliceReg ins)
    (hnoAlias : ∀ r, r < base → r ≠ sliceReg → sOrig.regs r ≠ .bufPtr sliceAddr)
    (hnofaultO : (stepSliceInstr sOrig ins).fault = .none) :
    SliceViewSim base parentReg sliceReg sliceAddr parentAddr kind parentElems loVal hiVal
      (stepSliceInstr sOrig ins)
      (execSliceBody sOpt (rewriteSliceInstr base parentReg sliceReg kind ins)) := by
  have hrw : rewriteSliceInstr base parentReg sliceReg kind ins = [ins] := by
    simp [rewriteSliceInstr, huse]
  rw [hrw, execSliceBody_cons, execSliceBody_nil]
  cases ins with
  | bufMutSet _ _ _ | storeMem _ _ | unknownCall _ _ | wipe _ | allocBuf _ _ _ | makeSlice _ _ _ _ _ _ =>
    simp [isSafeLive] at hsafe
  | rcDrop arg =>
    simp [isSafeLive] at hsafe
    simp [classifyUse, hsafe] at huse
  | constI64 dst imm =>
    rcases hscope with ⟨⟨hdlt, hdp, hds⟩, _⟩
    have hd0 : base ≠ dst := by dsimp [VReg] at *; omega
    have hd1 : base + 1 ≠ dst := by dsimp [VReg] at *; omega
    have hd2 : base + 2 ≠ dst := by dsimp [VReg] at *; omega
    have hd3 : base + 3 ≠ dst := by dsimp [VReg] at *; omega
    refine
      { faultOrig := hnofaultO
        faultOpt := by simp [stepSliceInstr, hsim.faultOpt]
        parentLt := hsim.parentLt
        regSlice := by simp [stepSliceInstr, hsim.faultOrig, regSet, hds.symm, hsim.regSlice]
        regParentO := by simp [stepSliceInstr, hsim.faultOrig, regSet, hdp.symm, hsim.regParentO]
        regParentB := by simp [stepSliceInstr, hsim.faultOpt, regSet, hdp.symm, hsim.regParentB]
        addrNe := hsim.addrNe
        regsAgree := by
          intro r hr hrne
          simp only [stepSliceInstr, hsim.faultOrig, hsim.faultOpt, ne_eq, not_true_eq_false, ↓reduceIte]
          by_cases h : r = dst
          · simp [regSet, h]
          · simp [regSet, h, hsim.regsAgree r hr hrne]
        viewPlen := by simp [stepSliceInstr, hsim.faultOpt, regSet, hd0, hsim.viewPlen]
        viewZero := by simp [stepSliceInstr, hsim.faultOpt, regSet, hd1, hsim.viewZero]
        viewClLo := by simp [stepSliceInstr, hsim.faultOpt, regSet, hd2, hsim.viewClLo]
        viewSlen := by simp [stepSliceInstr, hsim.faultOpt, regSet, hd3, hsim.viewSlen]
        parentLiveO := by simp [stepSliceInstr, hsim.faultOrig]; exact hsim.parentLiveO
        sliceObj := by simp only [stepSliceInstr, hsim.faultOrig, ne_eq, not_true_eq_false, ↓reduceIte]; exact hsim.sliceObj
        sliceAbsent := by simp [stepSliceInstr, hsim.faultOpt]; exact hsim.sliceAbsent
        heapAgree := by simp [stepSliceInstr, hsim.faultOrig, hsim.faultOpt]; exact hsim.heapAgree
        allocSaved := by simp [stepSliceInstr, hsim.faultOrig, hsim.faultOpt]; exact hsim.allocSaved
        rcSaved := by simp [stepSliceInstr, hsim.faultOrig, hsim.faultOpt]; exact hsim.rcSaved }
  | addI64 dst a b | subI64 dst a b | cmpLt dst a b | cmpGt dst a b | cmpUlt dst a b =>
    rcases hscope with ⟨⟨hdlt, hdp, hds⟩, ha, hb⟩
    have hane : a ≠ sliceReg := by intro h; simp [classifyUse, h] at huse
    have hbne : b ≠ sliceReg := by intro h; simp [classifyUse, h] at huse
    have haEq := hsim.regsAgree a ha hane
    have hbEq := hsim.regsAgree b hb hbne
    have hd0 : base ≠ dst := by dsimp [VReg] at *; omega
    have hd1 : base + 1 ≠ dst := by dsimp [VReg] at *; omega
    have hd2 : base + 2 ≠ dst := by dsimp [VReg] at *; omega
    have hd3 : base + 3 ≠ dst := by dsimp [VReg] at *; omega
    refine
      { faultOrig := hnofaultO
        faultOpt := by simp [stepSliceInstr, hsim.faultOpt]
        parentLt := hsim.parentLt
        regSlice := by simp [stepSliceInstr, hsim.faultOrig, regSet, hds.symm, hsim.regSlice]
        regParentO := by simp [stepSliceInstr, hsim.faultOrig, regSet, hdp.symm, hsim.regParentO]
        regParentB := by simp [stepSliceInstr, hsim.faultOpt, regSet, hdp.symm, hsim.regParentB]
        addrNe := hsim.addrNe
        regsAgree := by
          intro r hr hrne
          simp only [stepSliceInstr, hsim.faultOrig, hsim.faultOpt, ne_eq, not_true_eq_false, ↓reduceIte]
          by_cases h : r = dst
          · simp [regSet, h, haEq, hbEq]
          · simp [regSet, h, hsim.regsAgree r hr hrne]
        viewPlen := by simp [stepSliceInstr, hsim.faultOpt, regSet, hd0, hsim.viewPlen]
        viewZero := by simp [stepSliceInstr, hsim.faultOpt, regSet, hd1, hsim.viewZero]
        viewClLo := by simp [stepSliceInstr, hsim.faultOpt, regSet, hd2, hsim.viewClLo]
        viewSlen := by simp [stepSliceInstr, hsim.faultOpt, regSet, hd3, hsim.viewSlen]
        parentLiveO := by simp [stepSliceInstr, hsim.faultOrig]; exact hsim.parentLiveO
        sliceObj := by simp only [stepSliceInstr, hsim.faultOrig, ne_eq, not_true_eq_false, ↓reduceIte]; exact hsim.sliceObj
        sliceAbsent := by simp [stepSliceInstr, hsim.faultOpt]; exact hsim.sliceAbsent
        heapAgree := by simp [stepSliceInstr, hsim.faultOrig, hsim.faultOpt]; exact hsim.heapAgree
        allocSaved := by simp [stepSliceInstr, hsim.faultOrig, hsim.faultOpt]; exact hsim.allocSaved
        rcSaved := by simp [stepSliceInstr, hsim.faultOrig, hsim.faultOpt]; exact hsim.rcSaved }
  | selectI64 dst c t f =>
    rcases hscope with ⟨⟨hdlt, hdp, hds⟩, hc, ht, hf⟩
    have hcne : c ≠ sliceReg := by intro h; simp [classifyUse, h] at huse
    have htne : t ≠ sliceReg := by intro h; simp [classifyUse, h] at huse
    have hfne : f ≠ sliceReg := by intro h; simp [classifyUse, h] at huse
    have hcEq := hsim.regsAgree c hc hcne
    have htEq := hsim.regsAgree t ht htne
    have hfEq := hsim.regsAgree f hf hfne
    have hd0 : base ≠ dst := by dsimp [VReg] at *; omega
    have hd1 : base + 1 ≠ dst := by dsimp [VReg] at *; omega
    have hd2 : base + 2 ≠ dst := by dsimp [VReg] at *; omega
    have hd3 : base + 3 ≠ dst := by dsimp [VReg] at *; omega
    refine
      { faultOrig := hnofaultO
        faultOpt := by simp [stepSliceInstr, hsim.faultOpt]
        parentLt := hsim.parentLt
        regSlice := by simp [stepSliceInstr, hsim.faultOrig, regSet, hds.symm, hsim.regSlice]
        regParentO := by simp [stepSliceInstr, hsim.faultOrig, regSet, hdp.symm, hsim.regParentO]
        regParentB := by simp [stepSliceInstr, hsim.faultOpt, regSet, hdp.symm, hsim.regParentB]
        addrNe := hsim.addrNe
        regsAgree := by
          intro r hr hrne
          simp only [stepSliceInstr, hsim.faultOrig, hsim.faultOpt, ne_eq, not_true_eq_false, ↓reduceIte]
          by_cases h : r = dst
          · simp [regSet, h, hcEq, htEq, hfEq]
          · simp [regSet, h, hsim.regsAgree r hr hrne]
        viewPlen := by simp [stepSliceInstr, hsim.faultOpt, regSet, hd0, hsim.viewPlen]
        viewZero := by simp [stepSliceInstr, hsim.faultOpt, regSet, hd1, hsim.viewZero]
        viewClLo := by simp [stepSliceInstr, hsim.faultOpt, regSet, hd2, hsim.viewClLo]
        viewSlen := by simp [stepSliceInstr, hsim.faultOpt, regSet, hd3, hsim.viewSlen]
        parentLiveO := by simp [stepSliceInstr, hsim.faultOrig]; exact hsim.parentLiveO
        sliceObj := by simp only [stepSliceInstr, hsim.faultOrig, ne_eq, not_true_eq_false, ↓reduceIte]; exact hsim.sliceObj
        sliceAbsent := by simp [stepSliceInstr, hsim.faultOpt]; exact hsim.sliceAbsent
        heapAgree := by simp [stepSliceInstr, hsim.faultOrig, hsim.faultOpt]; exact hsim.heapAgree
        allocSaved := by simp [stepSliceInstr, hsim.faultOrig, hsim.faultOpt]; exact hsim.allocSaved
        rcSaved := by simp [stepSliceInstr, hsim.faultOrig, hsim.faultOpt]; exact hsim.rcSaved }
  | bufLen dst buf k =>
    rcases hscope with ⟨⟨hdlt, hdp, hds⟩, hbuf⟩
    have hbne : buf ≠ sliceReg := by intro h; simp [classifyUse, h] at huse
    have hbEq := hsim.regsAgree buf hbuf hbne
    have hnoA := hnoAlias buf hbuf hbne
    have hd0 : base ≠ dst := by dsimp [VReg] at *; omega
    have hd1 : base + 1 ≠ dst := by dsimp [VReg] at *; omega
    have hd2 : base + 2 ≠ dst := by dsimp [VReg] at *; omega
    have hd3 : base + 3 ≠ dst := by dsimp [VReg] at *; omega
    cases hrb : sOrig.regs buf with
    | i64 _ | nullPtr =>
      simp [stepSliceInstr, hsim.faultOrig, hrb] at hnofaultO
    | bufPtr a =>
      have hane : a ≠ sliceAddr := by intro heq; rw [heq] at hrb; exact hnoA hrb
      have hcellEq : sOrig.heap.cells a = sOpt.heap.cells a := hsim.heapAgree a hane
      cases hc : sOrig.heap.cells a with
      | none => simp [stepSliceInstr, hsim.faultOrig, hrb, hc] at hnofaultO
      | some obj =>
        by_cases hbad : (!obj.live || obj.rc = 0) = true
        · simp [stepSliceInstr, hsim.faultOrig, hrb, hc, hbad] at hnofaultO
        · by_cases hkm : obj.kind ≠ k
          · simp [stepSliceInstr, hsim.faultOrig, hrb, hc, hbad, hkm] at hnofaultO
          · have hstO : stepSliceInstr sOrig (.bufLen dst buf k) =
                { sOrig with regs := regSet sOrig.regs dst (.i64 obj.elems.length) } := by
              simp [stepSliceInstr, hsim.faultOrig, hrb, hc, hbad, hkm]
            have hstB : stepSliceInstr sOpt (.bufLen dst buf k) =
                { sOpt with regs := regSet sOpt.regs dst (.i64 obj.elems.length) } := by
              simp [stepSliceInstr, hsim.faultOpt, ← hbEq, hrb, ← hcellEq, hc, hbad, hkm]
            refine
              { faultOrig := hnofaultO
                faultOpt := by rw [hstB]; exact hsim.faultOpt
                parentLt := hsim.parentLt
                regSlice := by rw [hstO]; simp [regSet, hds.symm, hsim.regSlice]
                regParentO := by rw [hstO]; simp [regSet, hdp.symm, hsim.regParentO]
                regParentB := by rw [hstB]; simp [regSet, hdp.symm, hsim.regParentB]
                addrNe := hsim.addrNe
                regsAgree := by
                  intro r hr hrne; rw [hstO, hstB]
                  by_cases h : r = dst
                  · simp [regSet, h]
                  · simp [regSet, h, hsim.regsAgree r hr hrne]
                viewPlen := by rw [hstB]; simp [regSet, hd0, hsim.viewPlen]
                viewZero := by rw [hstB]; simp [regSet, hd1, hsim.viewZero]
                viewClLo := by rw [hstB]; simp [regSet, hd2, hsim.viewClLo]
                viewSlen := by rw [hstB]; simp [regSet, hd3, hsim.viewSlen]
                parentLiveO := by rw [hstO]; exact hsim.parentLiveO
                sliceObj := by rw [hstO]; exact hsim.sliceObj
                sliceAbsent := by rw [hstB]; exact hsim.sliceAbsent
                heapAgree := by rw [hstO, hstB]; exact hsim.heapAgree
                allocSaved := by rw [hstO, hstB]; exact hsim.allocSaved
                rcSaved := by rw [hstO, hstB]; exact hsim.rcSaved }
  | bufGetUnchk dst buf idx k =>
    rcases hscope with ⟨⟨hdlt, hdp, hds⟩, hbuf, hidx⟩
    have hbne : buf ≠ sliceReg := by
      intro h; by_cases hi : idx = sliceReg <;> simp [classifyUse, h, hi] at huse
    have hine : idx ≠ sliceReg := by intro h; simp [classifyUse, h] at huse
    have hbEq := hsim.regsAgree buf hbuf hbne
    have hiEq := hsim.regsAgree idx hidx hine
    have hnoA := hnoAlias buf hbuf hbne
    have hd0 : base ≠ dst := by dsimp [VReg] at *; omega
    have hd1 : base + 1 ≠ dst := by dsimp [VReg] at *; omega
    have hd2 : base + 2 ≠ dst := by dsimp [VReg] at *; omega
    have hd3 : base + 3 ≠ dst := by dsimp [VReg] at *; omega
    cases hrb : sOrig.regs buf with
    | i64 _ | nullPtr => simp [stepSliceInstr, hsim.faultOrig, hrb] at hnofaultO
    | bufPtr a =>
      have hane : a ≠ sliceAddr := by intro heq; rw [heq] at hrb; exact hnoA hrb
      have hcellEq : sOrig.heap.cells a = sOpt.heap.cells a := hsim.heapAgree a hane
      cases hc : sOrig.heap.cells a with
      | none => simp [stepSliceInstr, hsim.faultOrig, hrb, hc] at hnofaultO
      | some obj =>
        by_cases hbad : (!obj.live || obj.rc = 0) = true
        · simp [stepSliceInstr, hsim.faultOrig, hrb, hc, hbad] at hnofaultO
        · by_cases hkm : obj.kind ≠ k
          · simp [stepSliceInstr, hsim.faultOrig, hrb, hc, hbad, hkm] at hnofaultO
          · have hstO : stepSliceInstr sOrig (.bufGetUnchk dst buf idx k) =
                { sOrig with regs := regSet sOrig.regs dst (.i64 (bufReadUnchecked obj.elems (sOrig.regs idx).asInt)) } := by
              simp [stepSliceInstr, hsim.faultOrig, hrb, hc, hbad, hkm]
            have hstB : stepSliceInstr sOpt (.bufGetUnchk dst buf idx k) =
                { sOpt with regs := regSet sOpt.regs dst (.i64 (bufReadUnchecked obj.elems (sOrig.regs idx).asInt)) } := by
              simp [stepSliceInstr, hsim.faultOpt, ← hbEq, hrb, ← hcellEq, hc, hbad, hkm, ← hiEq]
            refine
              { faultOrig := hnofaultO
                faultOpt := by rw [hstB]; exact hsim.faultOpt
                parentLt := hsim.parentLt
                regSlice := by rw [hstO]; simp [regSet, hds.symm, hsim.regSlice]
                regParentO := by rw [hstO]; simp [regSet, hdp.symm, hsim.regParentO]
                regParentB := by rw [hstB]; simp [regSet, hdp.symm, hsim.regParentB]
                addrNe := hsim.addrNe
                regsAgree := by
                  intro r hr hrne; rw [hstO, hstB]
                  by_cases h : r = dst
                  · simp [regSet, h]
                  · simp [regSet, h, hsim.regsAgree r hr hrne]
                viewPlen := by rw [hstB]; simp [regSet, hd0, hsim.viewPlen]
                viewZero := by rw [hstB]; simp [regSet, hd1, hsim.viewZero]
                viewClLo := by rw [hstB]; simp [regSet, hd2, hsim.viewClLo]
                viewSlen := by rw [hstB]; simp [regSet, hd3, hsim.viewSlen]
                parentLiveO := by rw [hstO]; exact hsim.parentLiveO
                sliceObj := by rw [hstO]; exact hsim.sliceObj
                sliceAbsent := by rw [hstB]; exact hsim.sliceAbsent
                heapAgree := by rw [hstO, hstB]; exact hsim.heapAgree
                allocSaved := by rw [hstO, hstB]; exact hsim.allocSaved
                rcSaved := by rw [hstO, hstB]; exact hsim.rcSaved }
  | bufGetChk dst buf idx oob k =>
    rcases hscope with ⟨⟨hdlt, hdp, hds⟩, hbuf, hidx, hoob⟩
    have hbne : buf ≠ sliceReg := by
      intro h; by_cases hi : idx = sliceReg <;> by_cases ho : oob = sliceReg <;>
        simp [classifyUse, h, hi, ho] at huse
    have hine : idx ≠ sliceReg := by
      intro h; by_cases ho : oob = sliceReg <;> simp [classifyUse, h, ho] at huse
    have hone : oob ≠ sliceReg := by
      intro h; by_cases hi : idx = sliceReg <;> simp [classifyUse, h, hi] at huse
    have hbEq := hsim.regsAgree buf hbuf hbne
    have hiEq := hsim.regsAgree idx hidx hine
    have hoEq := hsim.regsAgree oob hoob hone
    have hnoA := hnoAlias buf hbuf hbne
    have hd0 : base ≠ dst := by dsimp [VReg] at *; omega
    have hd1 : base + 1 ≠ dst := by dsimp [VReg] at *; omega
    have hd2 : base + 2 ≠ dst := by dsimp [VReg] at *; omega
    have hd3 : base + 3 ≠ dst := by dsimp [VReg] at *; omega
    cases hrb : sOrig.regs buf with
    | i64 _ | nullPtr => simp [stepSliceInstr, hsim.faultOrig, hrb] at hnofaultO
    | bufPtr a =>
      have hane : a ≠ sliceAddr := by intro heq; rw [heq] at hrb; exact hnoA hrb
      have hcellEq : sOrig.heap.cells a = sOpt.heap.cells a := hsim.heapAgree a hane
      cases hc : sOrig.heap.cells a with
      | none => simp [stepSliceInstr, hsim.faultOrig, hrb, hc] at hnofaultO
      | some obj =>
        by_cases hbad : (!obj.live || obj.rc = 0) = true
        · simp [stepSliceInstr, hsim.faultOrig, hrb, hc, hbad] at hnofaultO
        · by_cases hkm : obj.kind ≠ k
          · simp [stepSliceInstr, hsim.faultOrig, hrb, hc, hbad, hkm] at hnofaultO
          · have hstO : stepSliceInstr sOrig (.bufGetChk dst buf idx oob k) =
                { sOrig with regs := regSet sOrig.regs dst (.i64 (bufReadChecked obj.elems (sOrig.regs idx).asInt (sOrig.regs oob).asInt)) } := by
              simp [stepSliceInstr, hsim.faultOrig, hrb, hc, hbad, hkm]
            have hstB : stepSliceInstr sOpt (.bufGetChk dst buf idx oob k) =
                { sOpt with regs := regSet sOpt.regs dst (.i64 (bufReadChecked obj.elems (sOrig.regs idx).asInt (sOrig.regs oob).asInt)) } := by
              simp [stepSliceInstr, hsim.faultOpt, ← hbEq, hrb, ← hcellEq, hc, hbad, hkm, ← hiEq, ← hoEq]
            refine
              { faultOrig := hnofaultO
                faultOpt := by rw [hstB]; exact hsim.faultOpt
                parentLt := hsim.parentLt
                regSlice := by rw [hstO]; simp [regSet, hds.symm, hsim.regSlice]
                regParentO := by rw [hstO]; simp [regSet, hdp.symm, hsim.regParentO]
                regParentB := by rw [hstB]; simp [regSet, hdp.symm, hsim.regParentB]
                addrNe := hsim.addrNe
                regsAgree := by
                  intro r hr hrne; rw [hstO, hstB]
                  by_cases h : r = dst
                  · simp [regSet, h]
                  · simp [regSet, h, hsim.regsAgree r hr hrne]
                viewPlen := by rw [hstB]; simp [regSet, hd0, hsim.viewPlen]
                viewZero := by rw [hstB]; simp [regSet, hd1, hsim.viewZero]
                viewClLo := by rw [hstB]; simp [regSet, hd2, hsim.viewClLo]
                viewSlen := by rw [hstB]; simp [regSet, hd3, hsim.viewSlen]
                parentLiveO := by rw [hstO]; exact hsim.parentLiveO
                sliceObj := by rw [hstO]; exact hsim.sliceObj
                sliceAbsent := by rw [hstB]; exact hsim.sliceAbsent
                heapAgree := by rw [hstO, hstB]; exact hsim.heapAgree
                allocSaved := by rw [hstO, hstB]; exact hsim.allocSaved
                rcSaved := by rw [hstO, hstB]; exact hsim.rcSaved }
  | roCall dst arg =>
    rcases hscope with ⟨⟨hdlt, hdp, hds⟩, harg⟩
    have hane : arg ≠ sliceReg := by intro h; simp [classifyUse, h] at huse
    have haEq := hsim.regsAgree arg harg hane
    have hnoA := hnoAlias arg harg hane
    have hd0 : base ≠ dst := by dsimp [VReg] at *; omega
    have hd1 : base + 1 ≠ dst := by dsimp [VReg] at *; omega
    have hd2 : base + 2 ≠ dst := by dsimp [VReg] at *; omega
    have hd3 : base + 3 ≠ dst := by dsimp [VReg] at *; omega
    cases hra : sOrig.regs arg with
    | i64 n =>
      have hstO : stepSliceInstr sOrig (.roCall dst arg) =
          { sOrig with regs := regSet sOrig.regs dst (.i64 n) } := by
        simp [stepSliceInstr, hsim.faultOrig, hra]
      have hstB : stepSliceInstr sOpt (.roCall dst arg) =
          { sOpt with regs := regSet sOpt.regs dst (.i64 n) } := by
        simp [stepSliceInstr, hsim.faultOpt, ← haEq, hra]
      refine
        { faultOrig := hnofaultO, faultOpt := by rw [hstB]; exact hsim.faultOpt
          parentLt := hsim.parentLt
          regSlice := by rw [hstO]; simp [regSet, hds.symm, hsim.regSlice]
          regParentO := by rw [hstO]; simp [regSet, hdp.symm, hsim.regParentO]
          regParentB := by rw [hstB]; simp [regSet, hdp.symm, hsim.regParentB]
          addrNe := hsim.addrNe
          regsAgree := by
            intro r hr hrne; rw [hstO, hstB]
            by_cases h : r = dst
            · simp [regSet, h]
            · simp [regSet, h, hsim.regsAgree r hr hrne]
          viewPlen := by rw [hstB]; simp [regSet, hd0, hsim.viewPlen]
          viewZero := by rw [hstB]; simp [regSet, hd1, hsim.viewZero]
          viewClLo := by rw [hstB]; simp [regSet, hd2, hsim.viewClLo]
          viewSlen := by rw [hstB]; simp [regSet, hd3, hsim.viewSlen]
          parentLiveO := by rw [hstO]; exact hsim.parentLiveO
          sliceObj := by rw [hstO]; exact hsim.sliceObj
          sliceAbsent := by rw [hstB]; exact hsim.sliceAbsent
          heapAgree := by rw [hstO, hstB]; exact hsim.heapAgree
          allocSaved := by rw [hstO, hstB]; exact hsim.allocSaved
          rcSaved := by rw [hstO, hstB]; exact hsim.rcSaved }
    | nullPtr =>
      have hstO : stepSliceInstr sOrig (.roCall dst arg) =
          { sOrig with regs := regSet sOrig.regs dst (.i64 0) } := by
        simp [stepSliceInstr, hsim.faultOrig, hra]
      have hstB : stepSliceInstr sOpt (.roCall dst arg) =
          { sOpt with regs := regSet sOpt.regs dst (.i64 0) } := by
        simp [stepSliceInstr, hsim.faultOpt, ← haEq, hra]
      refine
        { faultOrig := hnofaultO, faultOpt := by rw [hstB]; exact hsim.faultOpt
          parentLt := hsim.parentLt
          regSlice := by rw [hstO]; simp [regSet, hds.symm, hsim.regSlice]
          regParentO := by rw [hstO]; simp [regSet, hdp.symm, hsim.regParentO]
          regParentB := by rw [hstB]; simp [regSet, hdp.symm, hsim.regParentB]
          addrNe := hsim.addrNe
          regsAgree := by
            intro r hr hrne; rw [hstO, hstB]
            by_cases h : r = dst
            · simp [regSet, h]
            · simp [regSet, h, hsim.regsAgree r hr hrne]
          viewPlen := by rw [hstB]; simp [regSet, hd0, hsim.viewPlen]
          viewZero := by rw [hstB]; simp [regSet, hd1, hsim.viewZero]
          viewClLo := by rw [hstB]; simp [regSet, hd2, hsim.viewClLo]
          viewSlen := by rw [hstB]; simp [regSet, hd3, hsim.viewSlen]
          parentLiveO := by rw [hstO]; exact hsim.parentLiveO
          sliceObj := by rw [hstO]; exact hsim.sliceObj
          sliceAbsent := by rw [hstB]; exact hsim.sliceAbsent
          heapAgree := by rw [hstO, hstB]; exact hsim.heapAgree
          allocSaved := by rw [hstO, hstB]; exact hsim.allocSaved
          rcSaved := by rw [hstO, hstB]; exact hsim.rcSaved }
    | bufPtr a =>
      have haNeS : a ≠ sliceAddr := by intro heq; rw [heq] at hra; exact hnoA hra
      have hcellEq := hsim.heapAgree a haNeS
      cases hc : sOrig.heap.cells a with
      | none => simp [stepSliceInstr, hsim.faultOrig, hra, hc] at hnofaultO
      | some obj =>
        by_cases hbad : (!obj.live || obj.rc = 0) = true
        · simp [stepSliceInstr, hsim.faultOrig, hra, hc, hbad] at hnofaultO
        · have hstO : stepSliceInstr sOrig (.roCall dst arg) =
              { sOrig with regs := regSet sOrig.regs dst (.i64 obj.elems.length) } := by
            simp [stepSliceInstr, hsim.faultOrig, hra, hc, hbad]
          have hstB : stepSliceInstr sOpt (.roCall dst arg) =
              { sOpt with regs := regSet sOpt.regs dst (.i64 obj.elems.length) } := by
            simp [stepSliceInstr, hsim.faultOpt, ← haEq, hra, ← hcellEq, hc, hbad]
          refine
            { faultOrig := hnofaultO, faultOpt := by rw [hstB]; exact hsim.faultOpt
              parentLt := hsim.parentLt
              regSlice := by rw [hstO]; simp [regSet, hds.symm, hsim.regSlice]
              regParentO := by rw [hstO]; simp [regSet, hdp.symm, hsim.regParentO]
              regParentB := by rw [hstB]; simp [regSet, hdp.symm, hsim.regParentB]
              addrNe := hsim.addrNe
              regsAgree := by
                intro r hr hrne; rw [hstO, hstB]
                by_cases h : r = dst
                · simp [regSet, h]
                · simp [regSet, h, hsim.regsAgree r hr hrne]
              viewPlen := by rw [hstB]; simp [regSet, hd0, hsim.viewPlen]
              viewZero := by rw [hstB]; simp [regSet, hd1, hsim.viewZero]
              viewClLo := by rw [hstB]; simp [regSet, hd2, hsim.viewClLo]
              viewSlen := by rw [hstB]; simp [regSet, hd3, hsim.viewSlen]
              parentLiveO := by rw [hstO]; exact hsim.parentLiveO
              sliceObj := by rw [hstO]; exact hsim.sliceObj
              sliceAbsent := by rw [hstB]; exact hsim.sliceAbsent
              heapAgree := by rw [hstO, hstB]; exact hsim.heapAgree
              allocSaved := by rw [hstO, hstB]; exact hsim.allocSaved
              rcSaved := by rw [hstO, hstB]; exact hsim.rcSaved }
  | rcDup arg =>
    rcases hscope with ⟨_, harg⟩
    have hane : arg ≠ sliceReg := by intro h; simp [classifyUse, h] at huse
    have haEq := hsim.regsAgree arg harg hane
    have hnoA := hnoAlias arg harg hane
    cases hra : sOrig.regs arg with
    | i64 _ | nullPtr =>
      have hstO : stepSliceInstr sOrig (.rcDup arg) = { sOrig with rcOps := sOrig.rcOps + 1 } := by
        simp [stepSliceInstr, hsim.faultOrig, hra]
      have hstB : stepSliceInstr sOpt (.rcDup arg) = { sOpt with rcOps := sOpt.rcOps + 1 } := by
        simp [stepSliceInstr, hsim.faultOpt, ← haEq, hra]
      refine
        { faultOrig := hnofaultO, faultOpt := by rw [hstB]; exact hsim.faultOpt
          parentLt := hsim.parentLt
          regSlice := by rw [hstO]; exact hsim.regSlice
          regParentO := by rw [hstO]; exact hsim.regParentO
          regParentB := by rw [hstB]; exact hsim.regParentB
          addrNe := hsim.addrNe
          regsAgree := by rw [hstO, hstB]; exact hsim.regsAgree
          viewPlen := by rw [hstB]; exact hsim.viewPlen
          viewZero := by rw [hstB]; exact hsim.viewZero
          viewClLo := by rw [hstB]; exact hsim.viewClLo
          viewSlen := by rw [hstB]; exact hsim.viewSlen
          parentLiveO := by rw [hstO]; exact hsim.parentLiveO
          sliceObj := by rw [hstO]; exact hsim.sliceObj
          sliceAbsent := by rw [hstB]; exact hsim.sliceAbsent
          heapAgree := by rw [hstO, hstB]; exact hsim.heapAgree
          allocSaved := by rw [hstO, hstB]; exact hsim.allocSaved
          rcSaved := by rw [hstO, hstB]; exact Nat.succ_le_succ hsim.rcSaved }
    | bufPtr a =>
      have haNeS : a ≠ sliceAddr := by intro heq; rw [heq] at hra; exact hnoA hra
      have hcellEq := hsim.heapAgree a haNeS
      cases hc : sOrig.heap.cells a with
      | none => simp [stepSliceInstr, hsim.faultOrig, hra, hc] at hnofaultO
      | some obj =>
        by_cases hbad : (!obj.live || obj.rc = 0) = true
        · simp [stepSliceInstr, hsim.faultOrig, hra, hc, hbad] at hnofaultO
        · have hstO : stepSliceInstr sOrig (.rcDup arg) =
              { sOrig with heap := sOrig.heap.set a (some { obj with rc := obj.rc + 1 }), rcOps := sOrig.rcOps + 1 } := by
            simp [stepSliceInstr, hsim.faultOrig, hra, hc, hbad]
          have hstB : stepSliceInstr sOpt (.rcDup arg) =
              { sOpt with heap := sOpt.heap.set a (some { obj with rc := obj.rc + 1 }), rcOps := sOpt.rcOps + 1 } := by
            simp [stepSliceInstr, hsim.faultOpt, ← haEq, hra, ← hcellEq, hc, hbad]
          refine
            { faultOrig := hnofaultO, faultOpt := by rw [hstB]; exact hsim.faultOpt
              parentLt := hsim.parentLt
              regSlice := by rw [hstO]; exact hsim.regSlice
              regParentO := by rw [hstO]; exact hsim.regParentO
              regParentB := by rw [hstB]; exact hsim.regParentB
              addrNe := hsim.addrNe
              regsAgree := by rw [hstO, hstB]; exact hsim.regsAgree
              viewPlen := by rw [hstB]; exact hsim.viewPlen
              viewZero := by rw [hstB]; exact hsim.viewZero
              viewClLo := by rw [hstB]; exact hsim.viewClLo
              viewSlen := by rw [hstB]; exact hsim.viewSlen
              parentLiveO := by
                rcases hsim.parentLiveO with ⟨rcP, hrcP, hcellP⟩
                rw [hstO]
                by_cases hpa : parentAddr = a
                · subst hpa
                  rw [hc] at hcellP
                  have hobj : obj = { kind := kind, elems := parentElems, rc := rcP, live := true } :=
                    Option.some.inj hcellP
                  refine ⟨rcP + 1, by dsimp [VReg] at *; omega, ?_⟩
                  simp [SliceHeap.set, hobj]
                · refine ⟨rcP, hrcP, ?_⟩
                  simp [SliceHeap.set, hpa, hcellP]
              sliceObj := by
                rcases hsim.sliceObj with ⟨rcS, liveS, hcellS⟩
                refine ⟨rcS, liveS, ?_⟩
                rw [hstO]; simp [SliceHeap.set, haNeS.symm, hcellS]
              sliceAbsent := by rw [hstB]; simp [SliceHeap.set, haNeS.symm, hsim.sliceAbsent]
              heapAgree := by
                intro b hbne
                rw [hstO, hstB]
                by_cases hba : b = a
                · simp [SliceHeap.set, hba]
                · simp [SliceHeap.set, hba, hsim.heapAgree b hbne]
              allocSaved := by rw [hstO, hstB]; exact hsim.allocSaved
              rcSaved := by rw [hstO, hstB]; exact Nat.succ_le_succ hsim.rcSaved }

/-- Multi-step Borrowed-Slice Simulation Theorem:
    Over an arbitrary live-window body `body` where every instruction is `isSafeLive`,
    non-escaping (`classifyUse ≠ .escape`), well-scoped, and (for array `bufGetUnchk`)
    uses in-bounds indices, `rewriteSliceBody` preserves `SliceViewSim` at every step. -/
theorem execSliceBody_borrow_sim {base parentReg sliceReg : VReg}
    {sliceAddr parentAddr : Addr} {kind : SliceKind} {parentElems : List Int}
    {loVal hiVal : Int} (body : List SliceInstr) :
    ∀ sOrig sOpt,
      SliceViewSim base parentReg sliceReg sliceAddr parentAddr kind parentElems loVal hiVal sOrig sOpt →
      (∀ ins ∈ body, isSafeLive sliceReg ins = true ∧
                     classifyUse sliceReg ins ≠ .escape ∧
                     instrWellScoped base parentReg sliceReg ins) →
      (∀ r, r < base → r ≠ sliceReg → sOrig.regs r ≠ .bufPtr sliceAddr) →
      (execSliceBody sOrig body).fault = .none →
      (∀ pre dst idx suf, body = pre ++ [.bufGetUnchk dst sliceReg idx .arr] ++ suf →
        let sMid := execSliceBody sOrig pre
        0 ≤ (sMid.regs idx).asInt ∧ (sMid.regs idx).asInt < sliceLen parentElems.length loVal hiVal) →
      SliceViewSim base parentReg sliceReg sliceAddr parentAddr kind parentElems loVal hiVal
        (execSliceBody sOrig body)
        (execSliceBody sOpt (rewriteSliceBody base parentReg sliceReg kind body)) := by
  induction body with
  | nil =>
    intro sOrig sOpt hsim _ _ _ _
    exact hsim
  | cons ins rest ih =>
    intro sOrig sOpt hsim hall hnoAlias hnf harrB
    rw [execSliceBody_cons, rewriteSliceBody_cons, execSliceBody_append]
    have hins := hall ins (by simp)
    rcases hins with ⟨hsafe, hnoEsc, hscope⟩
    have hnfStep : (stepSliceInstr sOrig ins).fault = .none := by
      cases hst : (stepSliceInstr sOrig ins).fault with
      | none => rfl
      | useAfterFree | nullDeref | kindMismatch | doubleFree =>
        have hbad : (stepSliceInstr sOrig ins).fault ≠ .none := by rw [hst]; decide
        have hstick := execSliceBody_fault_sticky (stepSliceInstr sOrig ins) rest hbad
        rw [execSliceBody_cons, hstick] at hnf
        exact absurd hnf hbad
    have hsimNext : SliceViewSim base parentReg sliceReg sliceAddr parentAddr kind parentElems loVal hiVal
        (stepSliceInstr sOrig ins)
        (execSliceBody sOpt (rewriteSliceInstr base parentReg sliceReg kind ins)) := by
      cases hcu : classifyUse sliceReg ins with
      | escape => exact absurd hcu hnoEsc
      | none =>
        exact step_safeLive_other_borrow_sim hsim hsafe hcu hscope hnoAlias hnfStep
      | len =>
        cases ins with
        | bufLen dst buf k =>
          have hbuf : buf = sliceReg := by
            by_cases h : buf = sliceReg
            · exact h
            · simp [classifyUse, h] at hcu
          subst hbuf
          rcases hsim.sliceObj with ⟨rcS, liveS, hcellS⟩
          have hliveS : liveS = true ∧ rcS > 0 ∧ k = kind := by
            by_cases hbad : (!liveS || rcS = 0) = true
            · simp [stepSliceInstr, hsim.faultOrig, hsim.regSlice, hcellS, hbad] at hnfStep
            · by_cases hkm : kind ≠ k
              · simp [stepSliceInstr, hsim.faultOrig, hsim.regSlice, hcellS, hbad, hkm] at hnfStep
              · have hl : liveS = true := by cases liveS <;> simp at hbad ⊢
                have hr : rcS > 0 := by cases rcS <;> simp at hbad ⊢
                have hk : k = kind := by
                  cases k <;> cases kind <;> simp_all
                exact ⟨hl, hr, hk⟩
          rcases hliveS with ⟨hlT, hrPos, hkEq⟩
          subst hkEq; subst hlT
          exact step_bufLen_borrow_sim hsim hscope.1 ⟨rcS, hrPos, hcellS⟩
        | _ => simp only [classifyUse] at hcu; first | contradiction | (split at hcu <;> first | contradiction | (split at hcu <;> first | contradiction | (split at hcu <;> contradiction)))
      | getChk =>
        cases ins with
        | bufGetChk dst buf idx oob k =>
          have hparts : buf = sliceReg ∧ idx ≠ sliceReg ∧ oob ≠ sliceReg := by
            by_cases hi : idx = sliceReg
            · simp [classifyUse, hi] at hcu
            · by_cases ho : oob = sliceReg
              · simp [classifyUse, hi, ho] at hcu
              · by_cases hb : buf = sliceReg
                · exact ⟨hb, hi, ho⟩
                · simp [classifyUse, hi, ho, hb] at hcu
          rcases hparts with ⟨hbEq, hine, hone⟩
          subst hbEq
          rcases hsim.sliceObj with ⟨rcS, liveS, hcellS⟩
          have hliveS : liveS = true ∧ rcS > 0 ∧ k = kind := by
            by_cases hbad : (!liveS || rcS = 0) = true
            · simp [stepSliceInstr, hsim.faultOrig, hsim.regSlice, hcellS, hbad] at hnfStep
            · by_cases hkm : kind ≠ k
              · simp [stepSliceInstr, hsim.faultOrig, hsim.regSlice, hcellS, hbad, hkm] at hnfStep
              · have hl : liveS = true := by cases liveS <;> simp at hbad ⊢
                have hr : rcS > 0 := by cases rcS <;> simp at hbad ⊢
                have hk : k = kind := by cases k <;> cases kind <;> simp_all
                exact ⟨hl, hr, hk⟩
          rcases hliveS with ⟨hlT, hrPos, hkEq⟩
          subst hkEq; subst hlT
          exact step_bufGetChk_borrow_sim hsim hscope.1 ⟨hscope.2.2.1, hine⟩ ⟨hscope.2.2.2, hone⟩
            ⟨rcS, hrPos, hcellS⟩
        | _ => simp only [classifyUse] at hcu; first | contradiction | (split at hcu <;> first | contradiction | (split at hcu <;> first | contradiction | (split at hcu <;> contradiction)))
      | getUnchk =>
        cases ins with
        | bufGetUnchk dst buf idx k =>
          have hparts : buf = sliceReg ∧ idx ≠ sliceReg := by
            by_cases hi : idx = sliceReg
            · simp [classifyUse, hi] at hcu
            · by_cases hb : buf = sliceReg
              · exact ⟨hb, hi⟩
              · simp [classifyUse, hi, hb] at hcu
          rcases hparts with ⟨hbEq, hine⟩
          subst hbEq
          rcases hsim.sliceObj with ⟨rcS, liveS, hcellS⟩
          have hliveS : liveS = true ∧ rcS > 0 ∧ k = kind := by
            by_cases hbad : (!liveS || rcS = 0) = true
            · simp [stepSliceInstr, hsim.faultOrig, hsim.regSlice, hcellS, hbad] at hnfStep
            · by_cases hkm : kind ≠ k
              · simp [stepSliceInstr, hsim.faultOrig, hsim.regSlice, hcellS, hbad, hkm] at hnfStep
              · have hl : liveS = true := by cases liveS <;> simp at hbad ⊢
                have hr : rcS > 0 := by cases rcS <;> simp at hbad ⊢
                have hk : k = kind := by cases k <;> cases kind <;> simp_all
                exact ⟨hl, hr, hk⟩
          rcases hliveS with ⟨hlT, hrPos, hkEq⟩
          subst hkEq; subst hlT
          cases k with
          | arr =>
            have hinO := harrB [] dst idx rest rfl
            simp only [execSliceBody_nil] at hinO
            have hidxEq := hsim.regsAgree idx hscope.2.2 hine
            rw [hidxEq] at hinO
            exact step_bufGetUnchk_arr_borrow_sim hsim hscope.1 ⟨hscope.2.2, hine⟩ hinO
              ⟨rcS, hrPos, hcellS⟩
          | bytes =>
            exact step_bufGetUnchk_bytes_str_borrow_sim (by decide) hsim hscope.1
              ⟨hscope.2.2, hine⟩ ⟨rcS, hrPos, hcellS⟩
          | str =>
            exact step_bufGetUnchk_bytes_str_borrow_sim (by decide) hsim hscope.1
              ⟨hscope.2.2, hine⟩ ⟨rcS, hrPos, hcellS⟩
        | _ => simp only [classifyUse] at hcu; first | contradiction | (split at hcu <;> first | contradiction | (split at hcu <;> first | contradiction | (split at hcu <;> contradiction)))
      | rc =>
        cases ins with
        | rcDup arg =>
          have harg : arg = sliceReg := by
            by_cases h : arg = sliceReg
            · exact h
            · simp [classifyUse, h] at hcu
          subst harg
          rcases hsim.sliceObj with ⟨rcS, liveS, hcellS⟩
          have hliveS : liveS = true ∧ rcS > 0 := by
            by_cases hbad : (!liveS || rcS = 0) = true
            · simp [stepSliceInstr, hsim.faultOrig, hsim.regSlice, hcellS, hbad] at hnfStep
            · exact ⟨by cases liveS <;> simp at hbad ⊢, by cases rcS <;> simp at hbad ⊢⟩
          rcases hliveS with ⟨hlT, hrPos⟩
          subst hlT
          exact (step_rcDup_slice_elide_sim hsim ⟨rcS, hrPos, hcellS⟩).1
        | rcDrop arg =>
          have harg : arg = sliceReg := by
            by_cases h : arg = sliceReg
            · exact h
            · simp [classifyUse, h] at hcu
          subst harg
          rcases hsim.sliceObj with ⟨rcS, liveS, hcellS⟩
          have hliveS : liveS = true ∧ rcS > 0 := by
            by_cases hbad : (!liveS || rcS = 0) = true
            · simp [stepSliceInstr, hsim.faultOrig, hsim.regSlice, hcellS, hbad] at hnfStep
            · exact ⟨by cases liveS <;> simp at hbad ⊢, by cases rcS <;> simp at hbad ⊢⟩
          rcases hliveS with ⟨hlT, hrPos⟩
          subst hlT
          exact (step_rcDrop_slice_elide_sim hsim ⟨rcS, hrPos, hcellS⟩).1
        | _ => simp only [classifyUse] at hcu; first | contradiction | (split at hcu <;> first | contradiction | (split at hcu <;> first | contradiction | (split at hcu <;> contradiction)))
    -- Maintain non-aliasing of `sliceAddr` in all registers `< base`, `≠ sliceReg`
    have hnoAliasNext : ∀ r, r < base → r ≠ sliceReg →
        (stepSliceInstr sOrig ins).regs r ≠ .bufPtr sliceAddr := by
      intro r hr hrne
      cases ins with
      | constI64 dst imm =>
        simp only [stepSliceInstr, hsim.faultOrig, ne_eq, not_true_eq_false, ↓reduceIte]
        by_cases h : r = dst
        · simp [regSet, h]
        · simp [regSet, h, hnoAlias r hr hrne]
      | addI64 dst _ _ | subI64 dst _ _ | cmpLt dst _ _ | cmpGt dst _ _ | cmpUlt dst _ _ =>
        simp only [stepSliceInstr, hsim.faultOrig, ne_eq, not_true_eq_false, ↓reduceIte]
        by_cases h : r = dst
        · simp [regSet, h]
        · simp [regSet, h, hnoAlias r hr hrne]
      | selectI64 dst c t f =>
        have htne : t ≠ sliceReg := by
          intro heq; by_cases hc : c = sliceReg <;> by_cases hf : f = sliceReg <;>
            simp [classifyUse, heq, hc, hf] at hnoEsc
        have hfne : f ≠ sliceReg := by
          intro heq; by_cases hc : c = sliceReg <;> by_cases ht : t = sliceReg <;>
            simp [classifyUse, heq, hc, ht] at hnoEsc
        simp only [stepSliceInstr, hsim.faultOrig, ne_eq, not_true_eq_false, ↓reduceIte]
        by_cases h : r = dst
        · simp only [regSet, h, ↓reduceIte]
          split
          · exact hnoAlias t hscope.2.2.1 htne
          · exact hnoAlias f hscope.2.2.2 hfne
        · simp [regSet, h, hnoAlias r hr hrne]
      | bufLen dst buf k | bufGetUnchk dst buf _ k | bufGetChk dst buf _ _ k =>
        simp only [stepSliceInstr, hsim.faultOrig, ne_eq, not_true_eq_false, ↓reduceIte]
        split
        · split
          · split
            · exact hnoAlias r hr hrne
            · split
              · exact hnoAlias r hr hrne
              · by_cases h : r = dst
                · simp [regSet, h]
                · simp [regSet, h, hnoAlias r hr hrne]
          · exact hnoAlias r hr hrne
        · exact hnoAlias r hr hrne
      | roCall dst arg =>
        simp only [stepSliceInstr, hsim.faultOrig, ne_eq, not_true_eq_false, ↓reduceIte]
        split
        · split
          · split
            · exact hnoAlias r hr hrne
            · by_cases h : r = dst
              · simp [regSet, h]
              · simp [regSet, h, hnoAlias r hr hrne]
          · exact hnoAlias r hr hrne
        · by_cases h : r = dst
          · simp [regSet, h]
          · simp [regSet, h, hnoAlias r hr hrne]
        · by_cases h : r = dst
          · simp [regSet, h]
          · simp [regSet, h, hnoAlias r hr hrne]
      | rcDup arg =>
        simp only [stepSliceInstr, hsim.faultOrig, ne_eq, not_true_eq_false, ↓reduceIte]
        split
        · split
          · split <;> exact hnoAlias r hr hrne
          · exact hnoAlias r hr hrne
        · exact hnoAlias r hr hrne
      | rcDrop arg =>
        simp only [stepSliceInstr, hsim.faultOrig, ne_eq, not_true_eq_false, ↓reduceIte]
        split
        · split
          · split
            · exact hnoAlias r hr hrne
            · split <;> exact hnoAlias r hr hrne
          · exact hnoAlias r hr hrne
        · exact hnoAlias r hr hrne
      | bufMutSet _ _ _ | storeMem _ _ | unknownCall _ _ | wipe _ | allocBuf _ _ _ | makeSlice _ _ _ _ _ _ =>
        simp [isSafeLive] at hsafe
    exact ih (stepSliceInstr sOrig ins)
      (execSliceBody sOpt (rewriteSliceInstr base parentReg sliceReg kind ins))
      hsimNext
      (fun x hx => hall x (by simp [hx]))
      hnoAliasNext
      hnf
      (fun pre dst idx suf heq => harrB (ins :: pre) dst idx suf (by simp [heq]))

/-- Executable pass wrapper mirroring `optimize_borrow_slice_fn`:
    skips `@cryptosafe` functions and `secret = true` slices verbatim. -/
def optimizeBorrowSliceWindow (cryptosafe secret : Bool) (base parentReg sliceReg loReg hiReg : VReg)
    (kind : SliceKind) (body : List SliceInstr) : List SliceInstr :=
  if cryptosafe || secret then
    .makeSlice sliceReg parentReg loReg hiReg kind secret :: body
  else if body.all (fun ins => isSafeLive sliceReg ins && decide (classifyUse sliceReg ins ≠ .escape)) then
    emitViewInstrs base parentReg loReg hiReg kind ++ rewriteSliceBody base parentReg sliceReg kind body
  else
    .makeSlice sliceReg parentReg loReg hiReg kind secret :: body

theorem optimizeBorrowSliceWindow_cryptosafe_id (secret : Bool)
    (base parentReg sliceReg loReg hiReg : VReg) (kind : SliceKind) (body : List SliceInstr) :
    optimizeBorrowSliceWindow true secret base parentReg sliceReg loReg hiReg kind body =
      .makeSlice sliceReg parentReg loReg hiReg kind secret :: body := rfl

theorem optimizeBorrowSliceWindow_secret_id (cryptosafe : Bool)
    (base parentReg sliceReg loReg hiReg : VReg) (kind : SliceKind) (body : List SliceInstr) :
    optimizeBorrowSliceWindow cryptosafe true base parentReg sliceReg loReg hiReg kind body =
      .makeSlice sliceReg parentReg loReg hiReg kind true :: body := by
  unfold optimizeBorrowSliceWindow
  cases cryptosafe <;> rfl

/-- Master Borrowed-Slice Soundness Theorem (`borrow_slice_window_sound`):
    Executing an eligible dominated-lifetime borrowed-slice window rewritten by
    `optimizeBorrowSliceWindow` produces bit-identical values for every non-slice
    user register (`r < base, r ≠ sliceReg`), bit-identical heap state for every
    non-slice address, zero faults, zero allocation for the slice (`allocCount` reduced
    by 1), and `≤` RC operations. -/
theorem borrow_slice_window_sound (s : SliceState)
    (base parentReg sliceReg loReg hiReg retReg : VReg) (parentAddr : Addr)
    (kind : SliceKind) (obj : BufObj) (body : List SliceInstr)
    (hf : s.fault = .none)
    (hp : parentReg < base) (hlo : loReg < base) (hhi : hiReg < base)
    (hret : retReg < base ∧ retReg ≠ sliceReg)
    (hnePS : parentReg ≠ sliceReg)
    (hregP : s.regs parentReg = .bufPtr parentAddr)
    (hloInt : ∃ n, s.regs loReg = .i64 n)
    (hhiInt : ∃ m, s.regs hiReg = .i64 m)
    (hcellP : s.heap.cells parentAddr = some obj)
    (hlive : obj.live = true) (hrc : obj.rc > 0) (hkind : obj.kind = kind)
    (hfresh : s.heap.cells s.heap.nextAddr = none)
    (hpaNe : parentAddr ≠ s.heap.nextAddr)
    (hnoAliasInit : ∀ r, r < base → r ≠ sliceReg → s.regs r ≠ .bufPtr s.heap.nextAddr)
    (hall : ∀ ins ∈ body, isSafeLive sliceReg ins = true ∧
                          classifyUse sliceReg ins ≠ .escape ∧
                          instrWellScoped base parentReg sliceReg ins)
    (hnf : (execSliceBody s (.makeSlice sliceReg parentReg loReg hiReg kind false :: body)).fault = .none)
    (harrB : ∀ pre dst idx suf, body = pre ++ [.bufGetUnchk dst sliceReg idx .arr] ++ suf →
      let sMid := execSliceBody (stepSliceInstr s (.makeSlice sliceReg parentReg loReg hiReg kind false)) pre
      0 ≤ (sMid.regs idx).asInt ∧ (sMid.regs idx).asInt < sliceLen obj.elems.length (s.regs loReg).asInt (s.regs hiReg).asInt) :
    let origProg := .makeSlice sliceReg parentReg loReg hiReg kind false :: body
    let optProg  := optimizeBorrowSliceWindow false false base parentReg sliceReg loReg hiReg kind body
    let sOrig := execSliceBody s origProg
    let sOpt  := execSliceBody s optProg
    sOpt.fault = .none ∧
    sOrig.regs retReg = sOpt.regs retReg ∧
    (∀ a, a ≠ s.heap.nextAddr → sOrig.heap.cells a = sOpt.heap.cells a) ∧
    sOrig.allocCount = sOpt.allocCount + 1 ∧
    sOpt.rcOps ≤ sOrig.rcOps := by
  have hallBool : body.all (fun ins => isSafeLive sliceReg ins && decide (classifyUse sliceReg ins ≠ .escape)) = true := by
    rw [List.all_eq_true]
    intro ins hins
    have h := hall ins hins
    simp [h.1, h.2.1]
  have hoptEq : optimizeBorrowSliceWindow false false base parentReg sliceReg loReg hiReg kind body =
      emitViewInstrs base parentReg loReg hiReg kind ++ rewriteSliceBody base parentReg sliceReg kind body := by
    unfold optimizeBorrowSliceWindow
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, hallBool]
  have hsim0 := makeSlice_vs_emitView_establishes_sim s base parentReg sliceReg loReg hiReg
    parentAddr kind false obj hf hp hlo hhi hnePS hregP hloInt hhiInt hcellP hlive hrc hkind hfresh hpaNe
  have hnoAlias0 : ∀ r, r < base → r ≠ sliceReg →
      (stepSliceInstr s (.makeSlice sliceReg parentReg loReg hiReg kind false)).regs r ≠ .bufPtr s.heap.nextAddr := by
    intro r hr hrne
    have hrcne : obj.rc ≠ 0 := Nat.ne_of_gt hrc
    simp [stepSliceInstr, hf, hregP, hcellP, hlive, hrcne, hkind, regSet, hrne, hnoAliasInit r hr hrne]
  have hsimFin := execSliceBody_borrow_sim body
    (stepSliceInstr s (.makeSlice sliceReg parentReg loReg hiReg kind false))
    (execSliceBody s (emitViewInstrs base parentReg loReg hiReg kind))
    hsim0 hall hnoAlias0 hnf harrB
  simp only [hoptEq, execSliceBody_cons, execSliceBody_append]
  exact ⟨hsimFin.faultOpt, hsimFin.regsAgree retReg hret.1 hret.2, hsimFin.heapAgree,
         hsimFin.allocSaved, hsimFin.rcSaved⟩


-- ============================================================================
-- PART 4: Bump-Arena Dual-Store Semantics, Two-Bit (t, h) Taint Fixpoint,
--         box_has_outer_rc Guard, and SESE Region Verification
--         (matching zed/selfhost/stage1_driver/ir_opt_bump_arena.zed)
-- ============================================================================

/-- Allocation location: either the global Perceus heap or the loop-local bump arena. -/
inductive Loc where
  | heap (a : Addr)
  | arena (slot : Nat)
  deriving DecidableEq, Repr

/-- Runtime values in the dual-store bump-arena machine. -/
inductive BaVal where
  | i64 (n : Int)
  | ptr (loc : Loc)
  | nullPtr
  deriving DecidableEq, Repr

def BaVal.asInt : BaVal → Int
  | .i64 n => n
  | _      => 0

def BaVal.isScalar : BaVal → Bool
  | .i64 _ => true
  | _      => false

def BaVal.isArenaPtr : BaVal → Bool
  | .ptr (.arena _) => true
  | _               => false

/-- Heap or arena object: a sequence of word fields, an optional outer RC tag
    (modeling `s1_box_alloc` / `s1_box_alloc_rc` RC payload metadata), a Perceus
    reference count, and a liveness flag. -/
structure BaObj where
  fields     : List BaVal
  outerRcTag : Int  := 0
  rc         : Nat  := 1
  live       : Bool := true
  deriving DecidableEq, Repr

/-- Global Perceus heap for non-arena objects. -/
structure GlobalHeap where
  nextAddr : Addr
  cells    : Addr → Option BaObj

def GlobalHeap.empty : GlobalHeap :=
  { nextAddr := 0, cells := fun _ => none }

def GlobalHeap.set (h : GlobalHeap) (a : Addr) (v : Option BaObj) : GlobalHeap :=
  { h with cells := fun x => if x = a then v else h.cells x }

def GlobalHeap.alloc (h : GlobalHeap) (obj : BaObj) : Addr × GlobalHeap :=
  (h.nextAddr, { nextAddr := h.nextAddr + 1,
                 cells := fun x => if x = h.nextAddr then some obj else h.cells x })

/-- Bump arena: append-only contiguous slot array with O(1) mark and O(1) reset. -/
structure BumpArena where
  slots : List BaObj
  deriving DecidableEq, Repr

def BumpArena.empty : BumpArena := { slots := [] }

def BumpArena.mark (a : BumpArena) : Nat := a.slots.length

def BumpArena.get? (a : BumpArena) (slot : Nat) : Option BaObj :=
  a.slots[slot]?

def BumpArena.alloc (a : BumpArena) (obj : BaObj) : Nat × BumpArena :=
  (a.slots.length, { slots := a.slots ++ [obj] })

def BumpArena.setSlot (a : BumpArena) (slot : Nat) (obj : BaObj) : BumpArena :=
  { slots := a.slots.set slot obj }

def BumpArena.reset (a : BumpArena) (m : Nat) : BumpArena :=
  { slots := a.slots.take m }

/-- Count of objects dropped by `reset m` that carry a non-zero `outerRcTag`
    (models the outer-RC leak that `box_has_outer_rc` prevents). -/
def countOuterRcLeaks (dropped : List BaObj) : Nat :=
  dropped.foldl (fun acc o => if o.outerRcTag ≠ 0 then acc + 1 else acc) 0

theorem countOuterRcLeaks_zero_of_all_zero (objs : List BaObj)
    (h : ∀ o ∈ objs, o.outerRcTag = 0) :
    countOuterRcLeaks objs = 0 := by
  have aux : ∀ (l : List BaObj) (acc : Nat), (∀ o ∈ l, o.outerRcTag = 0) →
      l.foldl (fun a o => if o.outerRcTag ≠ 0 then a + 1 else a) acc = acc := by
    intro l
    induction l with
    | nil => intro acc _; rfl
    | cons x xs ih =>
      intro acc hx
      simp only [List.foldl_cons]
      have hx0 : x.outerRcTag = 0 := hx x (by simp)
      simp only [hx0, ne_eq, not_true_eq_false, ↓reduceIte]
      exact ih acc (fun o ho => hx o (by simp [ho]))
  exact aux objs 0 h

/-- Fault outcomes in the bump-arena machine. -/
inductive BaFault where
  | none
  | nullDeref
  | useAfterFree
  | doubleFree
  | danglingArena
  | oob
  deriving DecidableEq, Repr

/-- Core IR instructions modeled for `ir_opt_bump_arena.zed`. -/
inductive BaInstr where
  | constI64     (dst : VReg) (imm : Int)
  | addI64       (dst a b : VReg)
  | selectVal    (dst cond tVal fVal : VReg)
  | allocBox     (dst : VReg) (rcTag : Int) (initVal : VReg) (inArena : Bool)
  | allocPair    (dst : VReg) (v0 v1 : VReg) (inArena : Bool)
  | loadField    (dst base : VReg) (idx : Nat)
  | storeField   (base : VReg) (idx : Nat) (val : VReg)
  | pushElem     (base : VReg) (val : VReg)
  | rcDup        (arg : VReg)
  | rcDrop       (arg : VReg)
  | globalLoad   (dst : VReg)
  | externalCall (dst arg : VReg)
  | wipe         (arg : VReg)
  | arenaMark    (dst : VReg)
  | arenaReset   (markReg : VReg)
  deriving DecidableEq, Repr

/-- Dual-store machine state. -/
structure BaState where
  regs         : VReg → BaVal
  heap         : GlobalHeap
  arena        : BumpArena
  fault        : BaFault := .none
  rcOps        : Nat     := 0
  heapAllocs   : Nat     := 0
  arenaAllocs  : Nat     := 0
  outerRcLeaks : Nat     := 0

def baRegSet (regs : VReg → BaVal) (r : VReg) (v : BaVal) : VReg → BaVal :=
  fun x => if x = r then v else regs x

/-- Single-step operational semantics of `BaInstr`. -/
def stepBaInstr (s : BaState) (ins : BaInstr) : BaState :=
  if s.fault ≠ .none then s
  else
    match ins with
    | .constI64 dst imm =>
      { s with regs := baRegSet s.regs dst (.i64 imm) }
    | .addI64 dst a b =>
      { s with regs := baRegSet s.regs dst (.i64 ((s.regs a).asInt + (s.regs b).asInt)) }
    | .selectVal dst cond tVal fVal =>
      let v := if (s.regs cond).asInt ≠ 0 then s.regs tVal else s.regs fVal
      { s with regs := baRegSet s.regs dst v }
    | .allocBox dst rcTag initVal inArena =>
      let obj : BaObj := { fields := [s.regs initVal], outerRcTag := rcTag, rc := 1, live := true }
      if inArena then
        let (slot, a') := s.arena.alloc obj
        { s with regs := baRegSet s.regs dst (.ptr (.arena slot)),
                 arena := a', arenaAllocs := s.arenaAllocs + 1 }
      else
        let (addr, h') := s.heap.alloc obj
        { s with regs := baRegSet s.regs dst (.ptr (.heap addr)),
                 heap := h', heapAllocs := s.heapAllocs + 1 }
    | .allocPair dst v0 v1 inArena =>
      let obj : BaObj := { fields := [s.regs v0, s.regs v1], outerRcTag := 0, rc := 1, live := true }
      if inArena then
        let (slot, a') := s.arena.alloc obj
        { s with regs := baRegSet s.regs dst (.ptr (.arena slot)),
                 arena := a', arenaAllocs := s.arenaAllocs + 1 }
      else
        let (addr, h') := s.heap.alloc obj
        { s with regs := baRegSet s.regs dst (.ptr (.heap addr)),
                 heap := h', heapAllocs := s.heapAllocs + 1 }
    | .loadField dst base idx =>
      match s.regs base with
      | .ptr (.heap a) =>
        match s.heap.cells a with
        | some obj =>
          if !obj.live || obj.rc == 0 then { s with fault := .useAfterFree }
          else
            match obj.fields[idx]? with
            | some v => { s with regs := baRegSet s.regs dst v }
            | none   => { s with fault := .oob }
        | none => { s with fault := .useAfterFree }
      | .ptr (.arena slot) =>
        match s.arena.get? slot with
        | some obj =>
          match obj.fields[idx]? with
          | some v => { s with regs := baRegSet s.regs dst v }
          | none   => { s with fault := .oob }
        | none => { s with fault := .danglingArena }
      | _ => { s with fault := .nullDeref }
    | .storeField base idx val =>
      match s.regs base with
      | .ptr (.heap a) =>
        match s.heap.cells a with
        | some obj =>
          if !obj.live || obj.rc == 0 then { s with fault := .useAfterFree }
          else if idx < obj.fields.length then
            let obj' := { obj with fields := obj.fields.set idx (s.regs val) }
            { s with heap := s.heap.set a (some obj') }
          else { s with fault := .oob }
        | none => { s with fault := .useAfterFree }
      | .ptr (.arena slot) =>
        match s.arena.get? slot with
        | some obj =>
          if idx < obj.fields.length then
            let obj' := { obj with fields := obj.fields.set idx (s.regs val) }
            { s with arena := s.arena.setSlot slot obj' }
          else { s with fault := .oob }
        | none => { s with fault := .danglingArena }
      | _ => { s with fault := .nullDeref }
    | .pushElem base val =>
      match s.regs base with
      | .ptr (.heap a) =>
        match s.heap.cells a with
        | some obj =>
          if !obj.live || obj.rc == 0 then { s with fault := .useAfterFree }
          else
            let obj' := { obj with fields := obj.fields ++ [s.regs val] }
            { s with heap := s.heap.set a (some obj') }
        | none => { s with fault := .useAfterFree }
      | .ptr (.arena slot) =>
        match s.arena.get? slot with
        | some obj =>
          let obj' := { obj with fields := obj.fields ++ [s.regs val] }
          { s with arena := s.arena.setSlot slot obj' }
        | none => { s with fault := .danglingArena }
      | _ => { s with fault := .nullDeref }
    | .rcDup arg =>
      match s.regs arg with
      | .ptr (.heap a) =>
        match s.heap.cells a with
        | some obj =>
          if !obj.live || obj.rc == 0 then { s with fault := .useAfterFree }
          else { s with heap := s.heap.set a (some { obj with rc := obj.rc + 1 }),
                        rcOps := s.rcOps + 1 }
        | none => { s with fault := .useAfterFree }
      | .ptr (.arena slot) =>
        match s.arena.get? slot with
        | some _ => { s with rcOps := s.rcOps + 1 }
        | none   => { s with fault := .danglingArena }
      | _ => { s with rcOps := s.rcOps + 1 }
    | .rcDrop arg =>
      match s.regs arg with
      | .ptr (.heap a) =>
        match s.heap.cells a with
        | some obj =>
          if !obj.live || obj.rc == 0 then { s with fault := .doubleFree }
          else if obj.rc == 1 then
            { s with heap := s.heap.set a (some { obj with rc := 0, live := false }),
                     rcOps := s.rcOps + 1 }
          else
            { s with heap := s.heap.set a (some { obj with rc := obj.rc - 1 }),
                     rcOps := s.rcOps + 1 }
        | none => { s with fault := .doubleFree }
      | .ptr (.arena slot) =>
        match s.arena.get? slot with
        | some _ => { s with rcOps := s.rcOps + 1 }
        | none   => { s with fault := .danglingArena }
      | _ => { s with rcOps := s.rcOps + 1 }
    | .globalLoad dst =>
      { s with regs := baRegSet s.regs dst (.i64 0) }
    | .externalCall dst arg =>
      match s.regs arg with
      | .ptr (.arena _) => { s with fault := .danglingArena }
      | v               => { s with regs := baRegSet s.regs dst v }
    | .wipe arg =>
      { s with regs := baRegSet s.regs arg (.i64 0) }
    | .arenaMark dst =>
      { s with regs := baRegSet s.regs dst (.i64 s.arena.mark) }
    | .arenaReset markReg =>
      let m := (s.regs markReg).asInt.toNat
      let dropped := s.arena.slots.drop m
      { s with arena := s.arena.reset m,
               outerRcLeaks := s.outerRcLeaks + countOuterRcLeaks dropped }

/-- Multi-step execution of a bump-arena instruction sequence. -/
def execBaBody (s : BaState) : List BaInstr → BaState
  | []        => s
  | i :: rest => execBaBody (stepBaInstr s i) rest

theorem execBaBody_nil (s : BaState) : execBaBody s [] = s := rfl

theorem execBaBody_cons (s : BaState) (i : BaInstr) (rest : List BaInstr) :
    execBaBody s (i :: rest) = execBaBody (stepBaInstr s i) rest := rfl

theorem execBaBody_append (s : BaState) (xs ys : List BaInstr) :
    execBaBody s (xs ++ ys) = execBaBody (execBaBody s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [execBaBody_cons, ih]

theorem stepBaInstr_fault_sticky (s : BaState) (i : BaInstr) (hf : s.fault ≠ .none) :
    stepBaInstr s i = s := by
  simp [stepBaInstr, hf]

theorem execBaBody_fault_sticky (s : BaState) (body : List BaInstr) (hf : s.fault ≠ .none) :
    execBaBody s body = s := by
  induction body with
  | nil => rfl
  | cons x xs ih => rw [execBaBody_cons, stepBaInstr_fault_sticky s x hf, ih]

theorem execBaBody_noFault_head (s : BaState) (i : BaInstr) (rest : List BaInstr)
    (hnf : (execBaBody s (i :: rest)).fault = .none) :
    (stepBaInstr s i).fault = .none := by
  by_cases h : (stepBaInstr s i).fault = .none
  · exact h
  · rw [execBaBody_cons, execBaBody_fault_sticky _ _ h] at hnf
    exact absurd hnf h

-- ----------------------------------------------------------------------------
-- 4.1 Two-Bit Monotone Taint Analysis (`t` and `h`) matching `propagate_taint`
-- ----------------------------------------------------------------------------

/-- Two-bit taint map matching `ir_opt_bump_arena.zed`:
    - `t[v] = true`: register `v` may hold a bump-arena pointer.
    - `h[v] = true`: container at `v` may hold a bump-arena pointer in its payload. -/
structure TaintState where
  t : VReg → Bool
  h : VReg → Bool

def TaintState.bot : TaintState :=
  { t := fun _ => false, h := fun _ => false }

def TaintState.setT (ts : TaintState) (r : VReg) (b : Bool) : TaintState :=
  { ts with t := fun x => if x = r then b else ts.t x }

def TaintState.setH (ts : TaintState) (r : VReg) (b : Bool) : TaintState :=
  { ts with h := fun x => if x = r then b else ts.h x }

/-- Pointwise lattice ordering on `TaintState` (`false ≤ true`). -/
def TaintLe (a b : TaintState) : Prop :=
  (∀ r, a.t r = true → b.t r = true) ∧ (∀ r, a.h r = true → b.h r = true)

theorem TaintLe.refl (a : TaintState) : TaintLe a a :=
  ⟨fun _ h => h, fun _ h => h⟩

theorem TaintLe.trans {a b c : TaintState} (hab : TaintLe a b) (hbc : TaintLe b c) :
    TaintLe a c :=
  ⟨fun r h => hbc.1 r (hab.1 r h), fun r h => hbc.2 r (hab.2 r h)⟩

/-- One-instruction monotone taint transfer matching `step_taint` in `ir_opt_bump_arena.zed`.
    Note: `markAllocs = true` treats all `allocBox`/`allocPair` in the region as arena-tainted
    (matching the pass's pre-rewrite analysis where candidate allocations in `ALLOC_SET` seed `t`). -/
def stepTaintInstr (ts : TaintState) (ins : BaInstr) : TaintState :=
  match ins with
  | .allocBox dst _ initVal _ =>
    let ts1 := ts.setT dst true
    let hasInner := ts.t initVal || ts.h initVal
    ts1.setH dst (ts.h dst || hasInner)
  | .allocPair dst v0 v1 _ =>
    let ts1 := ts.setT dst true
    let hasInner := ts.t v0 || ts.h v0 || ts.t v1 || ts.h v1
    ts1.setH dst (ts.h dst || hasInner)
  | .selectVal dst _ tVal fVal =>
    let nt := ts.t dst || ts.t tVal || ts.t fVal
    let nh := ts.h dst || ts.h tVal || ts.h fVal
    { t := fun x => if x = dst then nt else ts.t x
      h := fun x => if x = dst then nh else ts.h x }
  | .loadField dst base _ =>
    let nt := ts.t dst || ts.h base
    let nh := ts.h dst || ts.h base
    { t := fun x => if x = dst then nt else ts.t x
      h := fun x => if x = dst then nh else ts.h x }
  | .storeField base _ val =>
    if ts.t val || ts.h val then ts.setH base true else ts
  | .pushElem base val =>
    if ts.t val || ts.h val then ts.setH base true else ts
  | .constI64 _ _ | .addI64 _ _ _ | .rcDup _ | .rcDrop _
  | .globalLoad _ | .externalCall _ _ | .wipe _
  | .arenaMark _ | .arenaReset _ => ts

def stepTaintBody (ts : TaintState) : List BaInstr → TaintState
  | []        => ts
  | i :: rest => stepTaintBody (stepTaintInstr ts i) rest

/-- Bounded fixpoint iteration matching `propagate_taint` (fixed-point loop over the region). -/
def propagateTaint (fuel : Nat) (body : List BaInstr) (ts : TaintState) : TaintState :=
  match fuel with
  | 0 => ts
  | k + 1 => propagateTaint k body (stepTaintBody ts body)

/-- Every `stepTaintInstr` is inflationary (`ts ≤ stepTaintInstr ts ins`). -/
theorem stepTaintInstr_infl (ts : TaintState) (ins : BaInstr) :
    TaintLe ts (stepTaintInstr ts ins) := by
  cases ins with
  | allocBox dst _ initVal _ =>
    constructor
    · intro r hr; simp only [stepTaintInstr, TaintState.setT, TaintState.setH]; split <;> simp [hr]
    · intro r hr; simp only [stepTaintInstr, TaintState.setT, TaintState.setH]; split
      · next heq => subst heq; simp [hr]
      · exact hr
  | allocPair dst v0 v1 _ =>
    constructor
    · intro r hr; simp only [stepTaintInstr, TaintState.setT, TaintState.setH]; split <;> simp [hr]
    · intro r hr; simp only [stepTaintInstr, TaintState.setT, TaintState.setH]; split
      · next heq => subst heq; simp [hr]
      · exact hr
  | selectVal dst _ tVal fVal =>
    constructor
    · intro r hr; simp only [stepTaintInstr]; split
      · next heq => subst heq; simp [hr]
      · exact hr
    · intro r hr; simp only [stepTaintInstr]; split
      · next heq => subst heq; simp [hr]
      · exact hr
  | loadField dst base _ =>
    constructor
    · intro r hr; simp only [stepTaintInstr]; split
      · next heq => subst heq; simp [hr]
      · exact hr
    · intro r hr; simp only [stepTaintInstr]; split
      · next heq => subst heq; simp [hr]
      · exact hr
  | storeField base _ val =>
    constructor
    · intro r hr; simp only [stepTaintInstr]; split <;> exact hr
    · intro r hr; simp only [stepTaintInstr]; split
      · simp only [TaintState.setH]; split <;> simp [hr]
      · exact hr
  | pushElem base val =>
    constructor
    · intro r hr; simp only [stepTaintInstr]; split <;> exact hr
    · intro r hr; simp only [stepTaintInstr]; split
      · simp only [TaintState.setH]; split <;> simp [hr]
      · exact hr
  | constI64 _ _ | addI64 _ _ _ | rcDup _ | rcDrop _
  | globalLoad _ | externalCall _ _ | wipe _
  | arenaMark _ | arenaReset _ =>
    exact TaintLe.refl ts

/-- `stepTaintInstr` is monotone in `TaintLe`. -/
theorem stepTaintInstr_monotone {a b : TaintState} (hab : TaintLe a b) (ins : BaInstr) :
    TaintLe (stepTaintInstr a ins) (stepTaintInstr b ins) := by
  cases ins with
  | allocBox dst _ initVal _ =>
    constructor
    · intro r hr
      simp only [stepTaintInstr, TaintState.setT, TaintState.setH] at hr ⊢
      split at hr
      · next heq => simp [heq]
      · next hne => simp [hne, hab.1 r hr]
    · intro r hr
      simp only [stepTaintInstr, TaintState.setT, TaintState.setH] at hr ⊢
      split at hr
      · next heq =>
        simp only [heq, ↓reduceIte, Bool.or_eq_true] at hr ⊢
        rcases hr with h1 | (h2 | h3)
        · left; exact hab.2 dst h1
        · right; left; exact hab.1 initVal h2
        · right; right; exact hab.2 initVal h3
      · next hne => simp [hne, hab.2 r hr]
  | allocPair dst v0 v1 _ =>
    constructor
    · intro r hr
      simp only [stepTaintInstr, TaintState.setT, TaintState.setH] at hr ⊢
      split at hr
      · next heq => simp [heq]
      · next hne => simp [hne, hab.1 r hr]
    · intro r hr
      simp only [stepTaintInstr, TaintState.setT, TaintState.setH] at hr ⊢
      split at hr
      · next heq =>
        simp only [heq, ↓reduceIte, Bool.or_eq_true] at hr ⊢
        rcases hr with h1 | (((h2 | h3) | h4) | h5)
        · left; exact hab.2 dst h1
        · right; left; left; left; exact hab.1 v0 h2
        · right; left; left; right; exact hab.2 v0 h3
        · right; left; right; exact hab.1 v1 h4
        · right; right; exact hab.2 v1 h5
      · next hne => simp [hne, hab.2 r hr]
  | selectVal dst _ tVal fVal =>
    constructor
    · intro r hr
      simp only [stepTaintInstr] at hr ⊢
      split at hr
      · next heq =>
        simp only [heq, ↓reduceIte, Bool.or_eq_true] at hr ⊢
        rcases hr with (h1 | h2) | h3
        · left; left; exact hab.1 dst h1
        · left; right; exact hab.1 tVal h2
        · right; exact hab.1 fVal h3
      · next hne => simp [hne, hab.1 r hr]
    · intro r hr
      simp only [stepTaintInstr] at hr ⊢
      split at hr
      · next heq =>
        simp only [heq, ↓reduceIte, Bool.or_eq_true] at hr ⊢
        rcases hr with (h1 | h2) | h3
        · left; left; exact hab.2 dst h1
        · left; right; exact hab.2 tVal h2
        · right; exact hab.2 fVal h3
      · next hne => simp [hne, hab.2 r hr]
  | loadField dst base _ =>
    constructor
    · intro r hr
      simp only [stepTaintInstr] at hr ⊢
      split at hr
      · next heq =>
        simp only [heq, ↓reduceIte, Bool.or_eq_true] at hr ⊢
        rcases hr with h1 | h2
        · left; exact hab.1 dst h1
        · right; exact hab.2 base h2
      · next hne => simp [hne, hab.1 r hr]
    · intro r hr
      simp only [stepTaintInstr] at hr ⊢
      split at hr
      · next heq =>
        simp only [heq, ↓reduceIte, Bool.or_eq_true] at hr ⊢
        rcases hr with h1 | h2
        · left; exact hab.2 dst h1
        · right; exact hab.2 base h2
      · next hne => simp [hne, hab.2 r hr]
  | storeField base _ val =>
    constructor
    · intro r hr
      simp only [stepTaintInstr] at hr ⊢
      split at hr <;> split <;> exact hab.1 r hr
    · intro r hr
      simp only [stepTaintInstr] at hr ⊢
      split at hr
      · next hcond =>
        have hcondB : (b.t val || b.h val) = true := by
          simp only [Bool.or_eq_true] at hcond ⊢
          rcases hcond with h1 | h2
          · left; exact hab.1 val h1
          · right; exact hab.2 val h2
        simp only [hcondB, ↓reduceIte, TaintState.setH] at hr ⊢
        split at hr
        · next heq => simp [heq]
        · next hne => simp [hne, hab.2 r hr]
      · split
        · simp only [TaintState.setH]; split
          · rfl
          · exact hab.2 r hr
        · exact hab.2 r hr
  | pushElem base val =>
    constructor
    · intro r hr
      simp only [stepTaintInstr] at hr ⊢
      split at hr <;> split <;> exact hab.1 r hr
    · intro r hr
      simp only [stepTaintInstr] at hr ⊢
      split at hr
      · next hcond =>
        have hcondB : (b.t val || b.h val) = true := by
          simp only [Bool.or_eq_true] at hcond ⊢
          rcases hcond with h1 | h2
          · left; exact hab.1 val h1
          · right; exact hab.2 val h2
        simp only [hcondB, ↓reduceIte, TaintState.setH] at hr ⊢
        split at hr
        · next heq => simp [heq]
        · next hne => simp [hne, hab.2 r hr]
      · split
        · simp only [TaintState.setH]; split
          · rfl
          · exact hab.2 r hr
        · exact hab.2 r hr
  | constI64 _ _ | addI64 _ _ _ | rcDup _ | rcDrop _
  | globalLoad _ | externalCall _ _ | wipe _
  | arenaMark _ | arenaReset _ => exact hab

/-- `stepTaintBody` is inflationary and monotone. -/
theorem stepTaintBody_infl (ts : TaintState) (body : List BaInstr) :
    TaintLe ts (stepTaintBody ts body) := by
  induction body generalizing ts with
  | nil => exact TaintLe.refl ts
  | cons i rest ih =>
    exact TaintLe.trans (stepTaintInstr_infl ts i) (ih (stepTaintInstr ts i))

theorem stepTaintBody_monotone {a b : TaintState} (hab : TaintLe a b) (body : List BaInstr) :
    TaintLe (stepTaintBody a body) (stepTaintBody b body) := by
  induction body generalizing a b with
  | nil => exact hab
  | cons i rest ih => exact ih (stepTaintInstr_monotone hab i)

/-- A taint map `ts` is a post-fixpoint (sound invariant) for `body` when every
    instruction in `body` preserves `ts` (`stepTaintInstr ts ins ≤ ts`). -/
def TaintPostFixpoint (ts : TaintState) (body : List BaInstr) : Prop :=
  ∀ ins ∈ body, TaintLe (stepTaintInstr ts ins) ts

/-- If `stepTaintBody ts body ≤ ts` (the `propagate_taint` fixpoint termination condition),
    then `ts` is a `TaintPostFixpoint` for every individual instruction in `body`. -/
theorem taintPostFixpoint_of_body_le {ts : TaintState} {body : List BaInstr}
    (hle : TaintLe (stepTaintBody ts body) ts) :
    TaintPostFixpoint ts body := by
  intro ins hins
  have aux : ∀ (pre suf : List BaInstr) (t0 : TaintState),
      TaintLe (stepTaintBody t0 (pre ++ [ins] ++ suf)) ts →
      TaintLe ts t0 →
      TaintLe (stepTaintInstr ts ins) ts := by
    intro pre suf t0 htot hts0
    have hpre : TaintLe t0 (stepTaintBody t0 pre) := stepTaintBody_infl t0 pre
    have hts1 : TaintLe ts (stepTaintBody t0 pre) := TaintLe.trans hts0 hpre
    have hmid : TaintLe (stepTaintInstr ts ins) (stepTaintInstr (stepTaintBody t0 pre) ins) :=
      stepTaintInstr_monotone hts1 ins
    have hsplit : stepTaintBody t0 (pre ++ [ins] ++ suf) =
        stepTaintBody (stepTaintInstr (stepTaintBody t0 pre) ins) suf := by
      have app : ∀ l1 l2 t, stepTaintBody t (l1 ++ l2) = stepTaintBody (stepTaintBody t l1) l2 := by
        intro l1 l2
        induction l1 with
        | nil => intro t; rfl
        | cons x xs ih => intro t; simp [stepTaintBody, ih]
      simp [app, stepTaintBody]
    rw [hsplit] at htot
    have hsuf : TaintLe (stepTaintInstr (stepTaintBody t0 pre) ins)
        (stepTaintBody (stepTaintInstr (stepTaintBody t0 pre) ins) suf) :=
      stepTaintBody_infl _ suf
    exact TaintLe.trans hmid (TaintLe.trans hsuf htot)
  rcases List.append_of_mem hins with ⟨pre, suf, rfl⟩
  exact aux pre suf ts (by simpa [List.append_assoc] using hle) (TaintLe.refl ts)

-- ----------------------------------------------------------------------------
-- 4.2 Eligibility Checker (`box_has_outer_rc`, `check_inst`, SESE Region)
-- ----------------------------------------------------------------------------

/-- Mirrors `box_has_outer_rc` in `ir_opt_bump_arena.zed`:
    rejects `s1_box_alloc` / `s1_box_alloc_rc` if its outer RC tag is non-zero. -/
def boxHasOuterRc : BaInstr → Bool
  | .allocBox _ rcTag _ _ => rcTag != 0
  | _                     => false

/-- Mirrors `check_inst` in `ir_opt_bump_arena.zed`:
    returns `.eligible` iff the instruction is safe inside a bump-arena region
    under taint state `ts` and `cryptosafe` flag. -/
def checkBaInstr (cryptosafe : Bool) (ts : TaintState) (ins : BaInstr) : BumpArenaReason :=
  if cryptosafe then .cryptosafe
  else
    match ins with
    | .wipe _ => .cryptosafe
    | .globalLoad _ => .escapingGlobal
    | .externalCall _ _ => .escapingCallOrPort
    | .allocBox _ rcTag _ _ =>
      if rcTag != 0 then .escapingStore else .eligible
    | .storeField base _ val =>
      if (ts.t val || ts.h val) && !ts.t base then .escapingStore else .eligible
    | .pushElem base val =>
      if (ts.t val || ts.h val) && !ts.t base then .escapingStore else .eligible
    | .constI64 _ _ | .addI64 _ _ _ | .selectVal _ _ _ _
    | .allocPair _ _ _ _ | .loadField _ _ _ | .rcDup _ | .rcDrop _
    | .arenaMark _ | .arenaReset _ => .eligible

/-- Check an entire region body + exit register (`retReg`) for bump-arena eligibility. -/
def checkBaRegion (cryptosafe : Bool) (ts : TaintState) (body : List BaInstr)
    (retReg : VReg) : BumpArenaReason :=
  if cryptosafe then .cryptosafe
  else if ts.t retReg || ts.h retReg then .escapingReturn
  else
    match body.find? (fun i => checkBaInstr false ts i != .eligible) with
    | some bad => checkBaInstr false ts bad
    | none     => .eligible

/-- Single-Entry Single-Exit (SESE) region specification matching `sese_mask` in
    `ir_opt_bump_arena.zed`:
    - `eb` dominates every block in `interior`,
    - no external block has an edge into `interior \ {eb}`,
    - no block in `interior \ {xb}` has an edge out of `interior`. -/
structure SeseRegionSpec where
  entry    : BlockId
  exit     : BlockId
  interior : List BlockId
  succs    : BlockId → List BlockId
  dom      : BlockId → BlockId → Bool
  entryIn  : entry ∈ interior
  exitIn   : exit ∈ interior
  domAll   : ∀ b ∈ interior, dom entry b = true
  singleEntry : ∀ u v, u ∉ interior → v ∈ interior → v ∈ succs u → v = entry
  singleExit  : ∀ u v, u ∈ interior → v ∉ interior → v ∈ succs u → u = exit

/-- Rewrite a single instruction for bump-arena lowering (matching `ir_opt_bump_arena.zed`):
    - lowers `allocBox`/`allocPair` from heap (`inArena = false`) to bump arena (`inArena = true`),
    - elides `rcDup`/`rcDrop` on arena-tainted registers (`ts.t arg = true`, matching `rc_elide_idxs`). -/
def rewriteBaInstr (ts : TaintState) (ins : BaInstr) : List BaInstr :=
  match ins with
  | .allocBox dst rcTag initVal _ => [.allocBox dst rcTag initVal true]
  | .allocPair dst v0 v1 _        => [.allocPair dst v0 v1 true]
  | .rcDup arg                    => if ts.t arg then [] else [.rcDup arg]
  | .rcDrop arg                   => if ts.t arg then [] else [.rcDrop arg]
  | other                         => [other]

def rewriteBaBody (ts : TaintState) (body : List BaInstr) : List BaInstr :=
  body.flatMap (rewriteBaInstr ts)

/-- Wrap an eligible region body with `IR_BUMP_ARENA_MARK` and `IR_BUMP_ARENA_RESET`
    (no-op when `cryptosafe = true` or `checkBaRegion ≠ .eligible`). -/
def optimizeBumpArenaRegion (cryptosafe : Bool) (ts : TaintState) (markReg : VReg)
    (retReg : VReg) (body : List BaInstr) : List BaInstr :=
  if checkBaRegion cryptosafe ts body retReg == .eligible then
    [.arenaMark markReg] ++ rewriteBaBody ts body ++ [.arenaReset markReg]
  else
    body

theorem optimizeBumpArenaRegion_cryptosafe_id (ts : TaintState) (markReg retReg : VReg)
    (body : List BaInstr) :
    optimizeBumpArenaRegion true ts markReg retReg body = body := by
  simp [optimizeBumpArenaRegion, checkBaRegion]


-- ============================================================================
-- PART 5: BUMP-ARENA REGION & LOOP-LOCAL SIMULATION SOUNDNESS
-- ============================================================================

/-- Value-level predicate: true iff `v` is a bump-arena pointer allocated at or above `mark`. -/
def isRegionArenaPtr (mark : Nat) : BaVal → Bool
  | .ptr (.arena slot) => decide (mark ≤ slot)
  | _                  => false

/-- Container-level predicate: true iff some field holds a region-arena pointer (`≥ mark`). -/
def hasRegionArenaPtr (mark : Nat) (fs : List BaVal) : Bool :=
  fs.any (isRegionArenaPtr mark)

theorem hasRegionArenaPtr_of_mem {mark : Nat} {fs : List BaVal} {v : BaVal}
    (hmem : v ∈ fs) (hptr : isRegionArenaPtr mark v = true) :
    hasRegionArenaPtr mark fs = true := by
  simp only [hasRegionArenaPtr, List.any_eq_true]
  exact ⟨v, hmem, hptr⟩

theorem isRegionArenaPtr_false_of_has_false {mark : Nat} {fs : List BaVal}
    (h : hasRegionArenaPtr mark fs = false) {v : BaVal} (hmem : v ∈ fs) :
    isRegionArenaPtr mark v = false := by
  by_cases hp : isRegionArenaPtr mark v = true
  · have h1 := hasRegionArenaPtr_of_mem hmem hp
    rw [h] at h1
    exact absurd h1 (by decide)
  · cases hv : isRegionArenaPtr mark v with
    | false => rfl
    | true  => exact absurd hv hp

/-- Heap address upper-bound predicate on values. -/
def ValAddrLt (bound : Addr) : BaVal → Prop
  | .ptr (.heap a) => a < bound
  | _              => True

theorem valAddrLt_mono {b1 b2 : Addr} {v : BaVal} (hle : b1 ≤ b2) (h : ValAddrLt b1 v) :
    ValAddrLt b2 v := by
  cases v with
  | i64 _ => trivial
  | nullPtr => trivial
  | ptr loc =>
    cases loc with
    | heap a => dsimp [ValAddrLt, Addr] at h hle ⊢; omega
    | arena _ => trivial

/-- Value-level heap-to-arena simulation relation parameterized by allocation map `rho`.
    Heap addresses in `dom(rho)` map to their migrated bump-arena slot; all other values
    (integers, unmigrated global heap pointers, pre-existing arena pointers) match identically. -/
def valSim (rho : Addr → Option Nat) (vOrig vOpt : BaVal) : Prop :=
  match vOrig with
  | .ptr (.heap a) =>
    match rho a with
    | some slot => vOpt = .ptr (.arena slot)
    | none      => vOpt = .ptr (.heap a)
  | other => vOpt = other

theorem valSim_asInt {rho : Addr → Option Nat} {v1 v2 : BaVal} (h : valSim rho v1 v2) :
    v1.asInt = v2.asInt := by
  cases v1 with
  | i64 n => simp [valSim] at h; subst h; rfl
  | nullPtr => simp [valSim] at h; subst h; rfl
  | ptr loc =>
    cases loc with
    | heap a =>
      simp only [valSim] at h
      cases hrho : rho a with
      | none => rw [hrho] at h; subst h; rfl
      | some sl => rw [hrho] at h; subst h; rfl
    | arena sl => simp [valSim] at h; subst h; rfl

theorem valSim_eq_of_not_region {mark : Nat} {rho : Addr → Option Nat} {v1 v2 : BaVal}
    (hrhoBound : ∀ a sl, rho a = some sl → mark ≤ sl)
    (hsim : valSim rho v1 v2) (hnot : isRegionArenaPtr mark v2 = false) :
    v2 = v1 := by
  cases v1 with
  | i64 _ => simpa [valSim] using hsim
  | nullPtr => simpa [valSim] using hsim
  | ptr loc =>
    cases loc with
    | heap a =>
      simp only [valSim] at hsim
      cases hrho : rho a with
      | none => rw [hrho] at hsim; exact hsim
      | some sl =>
        rw [hrho] at hsim
        subst hsim
        have hle : mark ≤ sl := hrhoBound a sl hrho
        simp [isRegionArenaPtr, hle] at hnot
    | arena _ => simpa [valSim] using hsim

theorem valSim_rho_none_of_not_region {mark : Nat} {rho : Addr → Option Nat} {v1 v2 : BaVal}
    (hrhoBound : ∀ a sl, rho a = some sl → mark ≤ sl)
    (hsim : valSim rho v1 v2) (hnot : isRegionArenaPtr mark v2 = false)
    {a : Addr} (hv : v1 = .ptr (.heap a)) :
    rho a = none := by
  rw [hv] at hsim; simp only [valSim] at hsim
  cases hrho : rho a with
  | none => rfl
  | some sl =>
    rw [hrho] at hsim; subst hsim
    have hle : mark ≤ sl := hrhoBound a sl hrho
    simp [isRegionArenaPtr, hle] at hnot

def rhoExtend (rho : Addr → Option Nat) (a : Addr) (slot : Nat) : Addr → Option Nat :=
  fun x => if x = a then some slot else rho x

theorem valSim_extend {rho : Addr → Option Nat} {a : Addr} {slot : Nat} {v1 v2 : BaVal}
    (hsim : valSim rho v1 v2) (hne : v1 ≠ .ptr (.heap a)) :
    valSim (rhoExtend rho a slot) v1 v2 := by
  cases v1 with
  | i64 _ => simpa [valSim] using hsim
  | nullPtr => simpa [valSim] using hsim
  | ptr loc =>
    cases loc with
    | heap a1 =>
      have hne' : a1 ≠ a := fun h => hne (by rw [h])
      simp only [valSim, rhoExtend, hne', ↓reduceIte] at hsim ⊢
      exact hsim
    | arena _ => simpa [valSim] using hsim

theorem valSim_extend_of_lt {rho : Addr → Option Nat} {bound : Addr} {slot : Nat} {v1 v2 : BaVal}
    (hsim : valSim rho v1 v2) (hlt : ValAddrLt bound v1) :
    valSim (rhoExtend rho bound slot) v1 v2 := by
  apply valSim_extend hsim
  intro heq
  subst heq
  dsimp [ValAddrLt, Addr] at hlt
  omega

/-- Field-list simulation relation matching `valSim` pointwise. -/
def FieldsSim (rho : Addr → Option Nat) (fs1 fs2 : List BaVal) : Prop :=
  fs1.length = fs2.length ∧
  ∀ (i : Nat) (v1 v2 : BaVal), fs1[i]? = some v1 → fs2[i]? = some v2 → valSim rho v1 v2

theorem fieldsSim_getElem?_some {rho : Addr → Option Nat} {fs1 fs2 : List BaVal}
    (hfs : FieldsSim rho fs1 fs2) {i : Nat} {v1 : BaVal} (h1 : fs1[i]? = some v1) :
    ∃ v2, fs2[i]? = some v2 ∧ valSim rho v1 v2 := by
  have hlt1 : i < fs1.length := by
    by_cases h : i < fs1.length
    · exact h
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at h1; cases h1
  have hlt2 : i < fs2.length := hfs.1 ▸ hlt1
  refine ⟨fs2[i]'hlt2, List.getElem?_eq_getElem hlt2, ?_⟩
  exact hfs.2 i v1 (fs2[i]'hlt2) h1 (List.getElem?_eq_getElem hlt2)

theorem fieldsSim_set {rho : Addr → Option Nat} {fs1 fs2 : List BaVal}
    (hfs : FieldsSim rho fs1 fs2) {idx : Nat} {v1 v2 : BaVal} (hv : valSim rho v1 v2) :
    FieldsSim rho (fs1.set idx v1) (fs2.set idx v2) := by
  constructor
  · simp [hfs.1]
  · intro i x1 x2 hx1 hx2
    by_cases heq : i = idx
    · subst heq
      have hlt1 : i < fs1.length := by
        by_cases h : i < fs1.length
        · exact h
        · have : (fs1.set i v1)[i]? = none := List.getElem?_eq_none (by simp; omega)
          rw [this] at hx1; cases hx1
      have hlt2 : i < fs2.length := hfs.1 ▸ hlt1
      rw [List.getElem?_set_self hlt1] at hx1
      rw [List.getElem?_set_self hlt2] at hx2
      injection hx1 with h1; injection hx2 with h2
      subst h1; subst h2
      exact hv
    · rw [List.getElem?_set_ne (Ne.symm heq)] at hx1 hx2
      exact hfs.2 i x1 x2 hx1 hx2

theorem fieldsSim_append_one {rho : Addr → Option Nat} {fs1 fs2 : List BaVal}
    (hfs : FieldsSim rho fs1 fs2) {v1 v2 : BaVal} (hv : valSim rho v1 v2) :
    FieldsSim rho (fs1 ++ [v1]) (fs2 ++ [v2]) := by
  constructor
  · simp [hfs.1]
  · intro i x1 x2 hx1 hx2
    by_cases hlt : i < fs1.length
    · have hlt2 : i < fs2.length := hfs.1 ▸ hlt
      rw [List.getElem?_append_left hlt] at hx1
      rw [List.getElem?_append_left hlt2] at hx2
      exact hfs.2 i x1 x2 hx1 hx2
    · have hge : fs1.length ≤ i := Nat.le_of_not_lt hlt
      have hge2 : fs2.length ≤ i := hfs.1 ▸ hge
      rw [List.getElem?_append_right hge] at hx1
      rw [List.getElem?_append_right hge2] at hx2
      have hsub : i - fs1.length = 0 := by
        by_cases hz : i - fs1.length = 0
        · exact hz
        · rw [List.getElem?_eq_none (by simp; omega)] at hx1; cases hx1
      have hsub2 : i - fs2.length = 0 := by rw [← hfs.1]; exact hsub
      rw [hsub] at hx1; rw [hsub2] at hx2
      simp at hx1 hx2
      subst hx1; subst hx2
      exact hv

theorem fieldsSim_extend_of_lt {rho : Addr → Option Nat} {bound : Addr} {slot : Nat}
    {fs1 fs2 : List BaVal} (hfs : FieldsSim rho fs1 fs2)
    (hlt : ∀ v ∈ fs1, ValAddrLt bound v) :
    FieldsSim (rhoExtend rho bound slot) fs1 fs2 := by
  constructor
  · exact hfs.1
  · intro i v1 v2 h1 h2
    exact valSim_extend_of_lt (hfs.2 i v1 v2 h1 h2) (hlt v1 (List.mem_of_getElem? h1))

/-- List helper: any element of `l.set i x` was either already in `l` or equals `x`. -/
theorem list_mem_of_mem_set {α : Type} {l : List α} {i : Nat} {x y : α}
    (h : y ∈ l.set i x) : y ∈ l ∨ y = x := by
  induction l generalizing i with
  | nil => simp at h
  | cons hd tl ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at h
      rcases h with rfl | htl
      · exact Or.inr rfl
      · exact Or.inl (List.mem_cons_of_mem hd htl)
    | succ i' =>
      simp only [List.set_cons_succ, List.mem_cons] at h
      rcases h with rfl | htl
      · exact Or.inl (List.mem_cons_self ..)
      · rcases ih htl with hm | rfl
        · exact Or.inl (List.mem_cons_of_mem hd hm)
        · exact Or.inr rfl

/-- List helper: modifying a slot at `i ≥ m` does not affect the prefix `take m`. -/
theorem list_take_set_of_le {α : Type} (l : List α) (m i : Nat) (x : α) (hle : m ≤ i) :
    (l.set i x).take m = l.take m := by
  induction l generalizing m i with
  | nil => simp
  | cons hd tl ih =>
    cases m with
    | zero => simp
    | succ m' =>
      cases i with
      | zero => omega
      | succ i' =>
        simp only [List.set_cons_succ, List.take_succ_cons]
        congr 1
        exact ih m' i' (by omega)

/-- List helper: modifying a slot at `i < m` commutes with `take m`. -/
theorem list_take_set_of_lt {α : Type} (l : List α) (m i : Nat) (x : α) (hlt : i < m) :
    (l.set i x).take m = (l.take m).set i x := by
  induction l generalizing m i with
  | nil => simp
  | cons hd tl ih =>
    cases m with
    | zero => omega
    | succ m' =>
      cases i with
      | zero => simp
      | succ i' =>
        simp only [List.set_cons_succ, List.take_succ_cons]
        congr 1
        exact ih m' i' (by omega)

/-- List helper: appending an element past `m` preserves `take m`. -/
theorem list_take_append_of_le {α : Type} (l : List α) (m : Nat) (x : α) (hle : m ≤ l.length) :
    (l ++ [x]).take m = l.take m := by
  rw [List.take_append_of_le_length hle]

/-- Well-scopedness of an original region instruction relative to the synthesized `markReg`:
    the original region neither reads nor writes `markReg`, contains no pre-existing
    `arenaMark`/`arenaReset`, and allocates only on the global heap (`inArena = false`). -/
def baInstrWellScoped (markReg : VReg) : BaInstr → Prop
  | .constI64 dst _             => dst ≠ markReg
  | .addI64 dst a b             => dst ≠ markReg ∧ a ≠ markReg ∧ b ≠ markReg
  | .selectVal dst c t f        => dst ≠ markReg ∧ c ≠ markReg ∧ t ≠ markReg ∧ f ≠ markReg
  | .allocBox dst _ init inA    => dst ≠ markReg ∧ init ≠ markReg ∧ inA = false
  | .allocPair dst v0 v1 inA    => dst ≠ markReg ∧ v0 ≠ markReg ∧ v1 ≠ markReg ∧ inA = false
  | .loadField dst base _       => dst ≠ markReg ∧ base ≠ markReg
  | .storeField base _ val      => base ≠ markReg ∧ val ≠ markReg
  | .pushElem base val          => base ≠ markReg ∧ val ≠ markReg
  | .rcDup arg                  => arg ≠ markReg
  | .rcDrop arg                 => arg ≠ markReg
  | .globalLoad _               => False
  | .externalCall _ _           => False
  | .wipe _                     => False
  | .arenaMark _                => False
  | .arenaReset _               => False

/-- Dynamic taint precision predicate for a single step:
    captures the SSA non-aliasing / non-mixing discipline enforced by `ir_opt_bump_arena.zed`:
    1. Tainted registers (`ts.t r = true`) never hold an unmigrated global heap pointer or a
       pre-existing arena pointer (`< mark`), so RC elision and arena-store checks never touch
       live global heap cells.
    2. When an arena container is mutated with a region-arena pointer, any register aliasing
       that same arena slot has `ts.h r = true` (guaranteed by `propagate_taint` fixpoint over
       SSA `selectVal`/`loadField` alias edges). -/
def StepTaintClean (mark : Nat) (ts : TaintState) (rho : Addr → Option Nat)
    (sOrig sOpt : BaState) (ins : BaInstr) : Prop :=
  match ins with
  | .selectVal dst cond tVal fVal =>
    ts.t dst = true →
    let v := if (sOrig.regs cond).asInt ≠ 0 then sOrig.regs tVal else sOrig.regs fVal
    (∀ a, v = .ptr (.heap a) → rho a ≠ none) ∧ (∀ sl, v = .ptr (.arena sl) → False)
  | .loadField dst base idx =>
    ts.t dst = true →
    match sOrig.regs base with
    | .ptr (.heap a) =>
      match sOrig.heap.cells a with
      | some obj =>
        match obj.fields[idx]? with
        | some v => (∀ a', v = .ptr (.heap a') → rho a' ≠ none) ∧ (∀ sl, v = .ptr (.arena sl) → False)
        | none => True
      | none => True
    | .ptr (.arena sl) =>
      match sOrig.arena.get? sl with
      | some obj =>
        match obj.fields[idx]? with
        | some v => (∀ a', v = .ptr (.heap a') → rho a' ≠ none) ∧ (∀ sl', v = .ptr (.arena sl') → False)
        | none => True
      | none => True
    | _ => True
  | .storeField base _ val =>
    match sOpt.regs base with
    | .ptr (.arena slot) =>
      mark ≤ slot → isRegionArenaPtr mark (sOpt.regs val) = true →
      ∀ r, sOpt.regs r = .ptr (.arena slot) → ts.h r = true
    | _ => True
  | .pushElem base val =>
    match sOpt.regs base with
    | .ptr (.arena slot) =>
      mark ≤ slot → isRegionArenaPtr mark (sOpt.regs val) = true →
      ∀ r, sOpt.regs r = .ptr (.arena slot) → ts.h r = true
    | _ => True
  | _ => True

/-- Next allocation map after stepping `ins`. -/
def nextRho (rho : Addr → Option Nat) (sOrig sOpt : BaState) : BaInstr → (Addr → Option Nat)
  | .allocBox _ _ _ _  => rhoExtend rho sOrig.heap.nextAddr sOpt.arena.slots.length
  | .allocPair _ _ _ _ => rhoExtend rho sOrig.heap.nextAddr sOpt.arena.slots.length
  | _                  => rho

/-- Multi-step lift of `StepTaintClean` along an execution trace. -/
def BodyTaintClean (mark : Nat) (ts : TaintState) :
    List BaInstr → BaState → BaState → (Addr → Option Nat) → Prop
  | [], _, _, _ => True
  | ins :: rest, sOrig, sOpt, rho =>
    StepTaintClean mark ts rho sOrig sOpt ins ∧
    BodyTaintClean mark ts rest
      (stepBaInstr sOrig ins)
      (execBaBody sOpt (rewriteBaInstr ts ins))
      (nextRho rho sOrig sOpt ins)

/-- Core simulation invariant relating an original Perceus heap state `sOrig` and a
    bump-arena-lowered state `sOpt` inside a SESE region marked at `mark` in `markReg`. -/
structure ArenaSim (mark : Nat) (markReg : VReg) (ts : TaintState)
    (rho : Addr → Option Nat) (sOrig sOpt : BaState) : Prop where
  faultOrig      : sOrig.fault = .none
  faultOpt       : sOpt.fault = .none
  markVal        : sOpt.regs markReg = .i64 mark
  markEq         : mark = sOrig.arena.slots.length
  arenaLe        : mark ≤ sOpt.arena.slots.length
  arenaPrefix    : sOpt.arena.slots.take mark = sOrig.arena.slots
  outerRcZero    : ∀ slot obj, mark ≤ slot → sOpt.arena.get? slot = some obj → obj.outerRcTag = 0
  leaksEq        : sOpt.outerRcLeaks = sOrig.outerRcLeaks
  rhoBound       : ∀ a slot, rho a = some slot →
                     a < sOrig.heap.nextAddr ∧ mark ≤ slot ∧ slot < sOpt.arena.slots.length
  rhoInj         : ∀ a1 a2 slot, rho a1 = some slot → rho a2 = some slot → a1 = a2
  boundedReg     : ∀ r, ValAddrLt sOrig.heap.nextAddr (sOrig.regs r)
  boundedHeap    : ∀ a obj, sOrig.heap.cells a = some obj →
                     a < sOrig.heap.nextAddr ∧ ∀ v ∈ obj.fields, ValAddrLt sOrig.heap.nextAddr v
  boundedArena   : ∀ slot obj, sOrig.arena.get? slot = some obj →
                     ∀ v ∈ obj.fields, ValAddrLt sOrig.heap.nextAddr v
  preArenaNoRho  : ∀ slot obj, sOrig.arena.get? slot = some obj →
                     ∀ v ∈ obj.fields, ∀ a, v = .ptr (.heap a) → rho a = none
  preArenaNoReg  : ∀ slot obj, sOrig.arena.get? slot = some obj →
                     ∀ v ∈ obj.fields, isRegionArenaPtr mark v = false
  regsSim        : ∀ r, r ≠ markReg → valSim rho (sOrig.regs r) (sOpt.regs r)
  tSound         : ∀ r, isRegionArenaPtr mark (sOpt.regs r) = true → ts.t r = true
  tNoOuter       : ∀ r, r ≠ markReg → ts.t r = true →
                     (∀ a, sOrig.regs r = .ptr (.heap a) → rho a ≠ none) ∧
                     (∀ sl, sOrig.regs r = .ptr (.arena sl) → False)
  hSound         : ∀ r slot obj, r ≠ markReg → sOpt.regs r = .ptr (.arena slot) → mark ≤ slot →
                     sOpt.arena.get? slot = some obj → hasRegionArenaPtr mark obj.fields = true →
                     ts.h r = true
  heapPreserved  : ∀ a, rho a = none → sOrig.heap.cells a = sOpt.heap.cells a
  heapNoRho      : ∀ a obj, rho a = none → sOrig.heap.cells a = some obj →
                     ∀ v ∈ obj.fields, ∀ a', v = .ptr (.heap a') → rho a' = none
  heapNoRegion   : ∀ a obj, rho a = none → sOpt.heap.cells a = some obj →
                     ∀ v ∈ obj.fields, isRegionArenaPtr mark v = false
  arenaCellSim   : ∀ a slot, rho a = some slot →
                     ∃ objOrig objOpt,
                       sOrig.heap.cells a = some objOrig ∧
                       sOpt.arena.get? slot = some objOpt ∧
                       FieldsSim rho objOrig.fields objOpt.fields
  rcSaved        : sOpt.rcOps ≤ sOrig.rcOps
  heapAllocSaved : sOpt.heapAllocs ≤ sOrig.heapAllocs

/-- Executing `IR_BUMP_ARENA_MARK markReg` at region entry establishes `ArenaSim`
    with the empty allocation map `rho = fun _ => none`. -/
theorem arenaMark_establishes_sim
    (s : BaState) (markReg : VReg) (ts : TaintState)
    (hf : s.fault = .none)
    (hBReg : ∀ r, ValAddrLt s.heap.nextAddr (s.regs r))
    (hBHeap : ∀ a obj, s.heap.cells a = some obj →
      a < s.heap.nextAddr ∧ ∀ v ∈ obj.fields, ValAddrLt s.heap.nextAddr v)
    (hBArena : ∀ slot obj, s.arena.get? slot = some obj →
      ∀ v ∈ obj.fields, ValAddrLt s.heap.nextAddr v)
    (hNoRegReg : ∀ r, r ≠ markReg → isRegionArenaPtr s.arena.slots.length (s.regs r) = false)
    (hNoRegHeap : ∀ a obj, s.heap.cells a = some obj →
      ∀ v ∈ obj.fields, isRegionArenaPtr s.arena.slots.length v = false)
    (hNoRegArena : ∀ slot obj, s.arena.get? slot = some obj →
      ∀ v ∈ obj.fields, isRegionArenaPtr s.arena.slots.length v = false)
    (hTNoOuter : ∀ r, r ≠ markReg → ts.t r = true →
      (∀ a, s.regs r = .ptr (.heap a) → False) ∧ (∀ sl, s.regs r = .ptr (.arena sl) → False)) :
    ArenaSim s.arena.slots.length markReg ts (fun _ => none) s
      (stepBaInstr s (.arenaMark markReg)) := by
  have hstep : stepBaInstr s (.arenaMark markReg) =
      { s with regs := baRegSet s.regs markReg (.i64 s.arena.mark) } := by
    simp [stepBaInstr, hf]
  rw [hstep]
  refine
    { faultOrig := hf
      faultOpt := hf
      markVal := by simp [baRegSet, BumpArena.mark]
      markEq := rfl
      arenaLe := Nat.le_refl _
      arenaPrefix := by simp
      outerRcZero := fun slot obj hge hget => by
        simp only [BumpArena.get?] at hget
        have hlt : slot < s.arena.slots.length := by
          by_cases h : slot < s.arena.slots.length
          · exact h
          · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget; cases hget
        omega
      leaksEq := rfl
      rhoBound := fun _ _ h => by cases h
      rhoInj := fun _ _ _ h _ => by cases h
      boundedReg := hBReg
      boundedHeap := hBHeap
      boundedArena := hBArena
      preArenaNoRho := fun _ _ _ _ _ _ _ => rfl
      preArenaNoReg := hNoRegArena
      regsSim := fun r hne => by
        simp only [baRegSet, hne, ↓reduceIte]
        cases s.regs r with
        | i64 _ => rfl
        | nullPtr => rfl
        | ptr loc => cases loc <;> rfl
      tSound := fun r hptr => by
        by_cases heq : r = markReg
        · subst heq; simp [baRegSet, isRegionArenaPtr] at hptr
        · simp only [baRegSet, heq, ↓reduceIte] at hptr
          have hno := hNoRegReg r heq
          rw [hno] at hptr; cases hptr
      tNoOuter := fun r hne ht => by
        have h := hTNoOuter r hne ht
        exact ⟨fun a ha => False.elim (h.1 a ha), h.2⟩
      hSound := fun r slot obj _ _ hge hget _ => by
        simp only [BumpArena.get?] at hget
        have hlt : slot < s.arena.slots.length := by
          by_cases h : slot < s.arena.slots.length
          · exact h
          · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget; cases hget
        omega
      heapPreserved := fun _ _ => rfl
      heapNoRho := fun _ _ _ _ _ _ _ _ => rfl
      heapNoRegion := fun a obj _ hcell v hv => hNoRegHeap a obj hcell v hv
      arenaCellSim := fun _ _ h => by cases h
      rcSaved := Nat.le_refl _
      heapAllocSaved := Nat.le_refl _ }

/-- Single-step forward simulation for every eligible bump-arena instruction. -/
theorem stepBaInstr_arena_sim
    {mark : Nat} {markReg : VReg} {ts : TaintState} {rho : Addr → Option Nat}
    {sOrig sOpt : BaState} {ins : BaInstr}
    (hSim : ArenaSim mark markReg ts rho sOrig sOpt)
    (hFix : TaintLe (stepTaintInstr ts ins) ts)
    (hChk : checkBaInstr false ts ins = .eligible)
    (hWs  : baInstrWellScoped markReg ins)
    (hCln : StepTaintClean mark ts rho sOrig sOpt ins)
    (hNf  : (stepBaInstr sOrig ins).fault = .none) :
    ArenaSim mark markReg ts (nextRho rho sOrig sOpt ins)
      (stepBaInstr sOrig ins)
      (execBaBody sOpt (rewriteBaInstr ts ins)) := by
  cases ins with
  | constI64 dst imm =>
    have hdstNe : dst ≠ markReg := hWs
    have hOrig : stepBaInstr sOrig (.constI64 dst imm) =
        { sOrig with regs := baRegSet sOrig.regs dst (.i64 imm) } := by
      simp [stepBaInstr, hSim.faultOrig]
    have hOpt : execBaBody sOpt (rewriteBaInstr ts (.constI64 dst imm)) =
        { sOpt with regs := baRegSet sOpt.regs dst (.i64 imm) } := by
      simp [rewriteBaInstr, execBaBody, stepBaInstr, hSim.faultOpt]
    rw [hOrig, hOpt]
    refine
      { hSim with
        markVal := by simp [baRegSet, Ne.symm hdstNe, hSim.markVal]
        boundedReg := fun r => by
          by_cases h : r = dst
          · subst h; simp [baRegSet, ValAddrLt]
          · simp [baRegSet, h]; exact hSim.boundedReg r
        regsSim := fun r hne => by
          by_cases h : r = dst
          · subst h; simp [baRegSet, valSim]
          · simp [baRegSet, h]; exact hSim.regsSim r hne
        tSound := fun r hptr => by
          by_cases h : r = dst
          · subst h; simp [baRegSet, isRegionArenaPtr] at hptr
          · simp [baRegSet, h] at hptr; exact hSim.tSound r hptr
        tNoOuter := fun r hne ht => by
          by_cases h : r = dst
          · subst h; simp [baRegSet]
          · simp [baRegSet, h]; exact hSim.tNoOuter r hne ht
        hSound := fun r sl obj hne hr hge hget hhas => by
          by_cases h : r = dst
          · subst h; simp [baRegSet] at hr
          · simp [baRegSet, h] at hr; exact hSim.hSound r sl obj hne hr hge hget hhas }
  | addI64 dst a b =>
    rcases hWs with ⟨hdstNe, haNe, hbNe⟩
    have haInt : (sOrig.regs a).asInt = (sOpt.regs a).asInt := valSim_asInt (hSim.regsSim a haNe)
    have hbInt : (sOrig.regs b).asInt = (sOpt.regs b).asInt := valSim_asInt (hSim.regsSim b hbNe)
    have hOrig : stepBaInstr sOrig (.addI64 dst a b) =
        { sOrig with regs := baRegSet sOrig.regs dst (.i64 ((sOrig.regs a).asInt + (sOrig.regs b).asInt)) } := by
      simp [stepBaInstr, hSim.faultOrig]
    have hOpt : execBaBody sOpt (rewriteBaInstr ts (.addI64 dst a b)) =
        { sOpt with regs := baRegSet sOpt.regs dst (.i64 ((sOrig.regs a).asInt + (sOrig.regs b).asInt)) } := by
      simp [rewriteBaInstr, execBaBody, stepBaInstr, hSim.faultOpt, haInt, hbInt]
    rw [hOrig, hOpt]
    refine
      { hSim with
        markVal := by simp [baRegSet, Ne.symm hdstNe, hSim.markVal]
        boundedReg := fun r => by
          by_cases h : r = dst
          · subst h; simp [baRegSet, ValAddrLt]
          · simp [baRegSet, h]; exact hSim.boundedReg r
        regsSim := fun r hne => by
          by_cases h : r = dst
          · subst h; simp [baRegSet, valSim]
          · simp [baRegSet, h]; exact hSim.regsSim r hne
        tSound := fun r hptr => by
          by_cases h : r = dst
          · subst h; simp [baRegSet, isRegionArenaPtr] at hptr
          · simp [baRegSet, h] at hptr; exact hSim.tSound r hptr
        tNoOuter := fun r hne ht => by
          by_cases h : r = dst
          · subst h; simp [baRegSet]
          · simp [baRegSet, h]; exact hSim.tNoOuter r hne ht
        hSound := fun r sl obj hne hr hge hget hhas => by
          by_cases h : r = dst
          · subst h; simp [baRegSet] at hr
          · simp [baRegSet, h] at hr; exact hSim.hSound r sl obj hne hr hge hget hhas }
  | selectVal dst cond tVal fVal =>
    rcases hWs with ⟨hdstNe, hcNe, htNe, hfNe⟩
    have hcInt : (sOrig.regs cond).asInt = (sOpt.regs cond).asInt :=
      valSim_asInt (hSim.regsSim cond hcNe)
    have hOrig : stepBaInstr sOrig (.selectVal dst cond tVal fVal) =
        { sOrig with regs := baRegSet sOrig.regs dst (if (sOrig.regs cond).asInt ≠ 0 then sOrig.regs tVal else sOrig.regs fVal) } := by
      simp [stepBaInstr, hSim.faultOrig]
    have hOpt : execBaBody sOpt (rewriteBaInstr ts (.selectVal dst cond tVal fVal)) =
        { sOpt with regs := baRegSet sOpt.regs dst (if (sOrig.regs cond).asInt ≠ 0 then sOpt.regs tVal else sOpt.regs fVal) } := by
      simp [rewriteBaInstr, execBaBody, stepBaInstr, hSim.faultOpt, hcInt]
    rw [hOrig, hOpt]
    have hTSel : ∀ b, ts.t b = true → (b = tVal ∨ b = fVal) → ts.t dst = true := by
      intro b hb hmem
      apply hFix.1 dst
      simp only [stepTaintInstr, ↓reduceIte]
      rcases hmem with rfl | rfl <;> simp [hb]
    have hHSel : ∀ b, ts.h b = true → (b = tVal ∨ b = fVal) → ts.h dst = true := by
      intro b hb hmem
      apply hFix.2 dst
      simp only [stepTaintInstr, ↓reduceIte]
      rcases hmem with rfl | rfl <;> simp [hb]
    refine
      { hSim with
        markVal := by simp [baRegSet, Ne.symm hdstNe, hSim.markVal]
        boundedReg := fun r => by
          by_cases h : r = dst
          · subst h; simp only [baRegSet, ↓reduceIte]
            split
            · exact hSim.boundedReg tVal
            · exact hSim.boundedReg fVal
          · simp [baRegSet, h]; exact hSim.boundedReg r
        regsSim := fun r hne => by
          by_cases h : r = dst
          · subst h; simp only [baRegSet, ↓reduceIte]
            split
            · exact hSim.regsSim tVal htNe
            · exact hSim.regsSim fVal hfNe
          · simp [baRegSet, h]; exact hSim.regsSim r hne
        tSound := fun r hptr => by
          by_cases h : r = dst
          · subst h; simp only [baRegSet, ↓reduceIte] at hptr
            split at hptr
            · exact hTSel tVal (hSim.tSound tVal hptr) (Or.inl rfl)
            · exact hTSel fVal (hSim.tSound fVal hptr) (Or.inr rfl)
          · simp [baRegSet, h] at hptr; exact hSim.tSound r hptr
        tNoOuter := fun r hne ht => by
          by_cases h : r = dst
          · subst h; simp only [baRegSet, ↓reduceIte]; exact hCln ht
          · simp [baRegSet, h]; exact hSim.tNoOuter r hne ht
        hSound := fun r sl obj hne hr hge hget hhas => by
          by_cases h : r = dst
          · subst h; simp only [baRegSet, ↓reduceIte] at hr
            split at hr
            · exact hHSel tVal (hSim.hSound tVal sl obj htNe hr hge hget hhas) (Or.inl rfl)
            · exact hHSel fVal (hSim.hSound fVal sl obj hfNe hr hge hget hhas) (Or.inr rfl)
          · simp [baRegSet, h] at hr; exact hSim.hSound r sl obj hne hr hge hget hhas }
  | allocBox dst rcTag initVal inArena =>
    rcases hWs with ⟨hdstNe, hinitNe, hinA⟩
    subst hinA
    have hRcZero : rcTag = 0 := by
      simp only [checkBaInstr] at hChk
      by_cases hnz : rcTag != 0
      · simp [hnz] at hChk
      · simp at hnz; exact hnz
    let newAddr := sOrig.heap.nextAddr
    let newSlot := sOpt.arena.slots.length
    let rho' := rhoExtend rho newAddr newSlot
    change ArenaSim mark markReg ts rho' _ _
    have hOrig : stepBaInstr sOrig (.allocBox dst rcTag initVal false) =
        let obj : BaObj := { fields := [sOrig.regs initVal], outerRcTag := rcTag, rc := 1, live := true }
        let (addr, h') := sOrig.heap.alloc obj
        { sOrig with regs := baRegSet sOrig.regs dst (.ptr (.heap addr)),
                     heap := h', heapAllocs := sOrig.heapAllocs + 1 } := by
      simp [stepBaInstr, hSim.faultOrig]
    have hOpt : execBaBody sOpt (rewriteBaInstr ts (.allocBox dst rcTag initVal false)) =
        let obj : BaObj := { fields := [sOpt.regs initVal], outerRcTag := rcTag, rc := 1, live := true }
        let (slot, a') := sOpt.arena.alloc obj
        { sOpt with regs := baRegSet sOpt.regs dst (.ptr (.arena slot)),
                    arena := a', arenaAllocs := sOpt.arenaAllocs + 1 } := by
      simp [rewriteBaInstr, execBaBody, stepBaInstr, hSim.faultOpt]
    rw [hOrig, hOpt]
    simp only [GlobalHeap.alloc, BumpArena.alloc]
    have hTDst : ts.t dst = true := by
      apply hFix.1 dst
      simp [stepTaintInstr, TaintState.setT, TaintState.setH]
    have hHDstOfInit : isRegionArenaPtr mark (sOpt.regs initVal) = true → ts.h dst = true := by
      intro hptr
      have htInit : ts.t initVal = true := hSim.tSound initVal hptr
      apply hFix.2 dst
      simp [stepTaintInstr, TaintState.setT, TaintState.setH, htInit]
    refine
      { faultOrig := hSim.faultOrig
        faultOpt := hSim.faultOpt
        markVal := by simp [baRegSet, Ne.symm hdstNe, hSim.markVal]
        markEq := hSim.markEq
        arenaLe := by simp; have := hSim.arenaLe; omega
        arenaPrefix := by
          exact (list_take_append_of_le sOpt.arena.slots mark
            { fields := [sOpt.regs initVal], outerRcTag := rcTag, rc := 1, live := true } hSim.arenaLe).trans hSim.arenaPrefix
        outerRcZero := fun slot obj hge hget => by
          simp only [BumpArena.get?] at hget
          by_cases hlt : slot < sOpt.arena.slots.length
          · rw [List.getElem?_append_left hlt] at hget
            exact hSim.outerRcZero slot obj hge hget
          · have hge' : sOpt.arena.slots.length ≤ slot := Nat.le_of_not_lt hlt
            rw [List.getElem?_append_right hge'] at hget
            have hsub : slot - sOpt.arena.slots.length = 0 := by
              by_cases hz : slot - sOpt.arena.slots.length = 0
              · exact hz
              · rw [List.getElem?_eq_none (by simp; omega)] at hget; cases hget
            rw [hsub] at hget; simp at hget; subst hget; exact hRcZero
        leaksEq := hSim.leaksEq
        rhoBound := fun a slot hrho => by
          simp only [rho', rhoExtend] at hrho
          split at hrho
          · next heq =>
            injection hrho with hslot; subst heq; subst hslot
            refine ⟨by dsimp [newAddr, Addr]; omega, hSim.arenaLe, by simp [newSlot]⟩
          · next hne =>
            have hb := hSim.rhoBound a slot hrho
            refine ⟨by dsimp [Addr] at *; omega, hb.2.1, by simp; omega⟩
        rhoInj := fun a1 a2 slot h1 h2 => by
          simp only [rho', rhoExtend] at h1 h2
          split at h1 <;> split at h2
          · next e1 e2 => rw [e1, e2]
          · next e1 ne2 =>
            injection h1 with hs; subst hs
            have := (hSim.rhoBound a2 newSlot h2).2.2; omega
          · next ne1 e2 =>
            injection h2 with hs; subst hs
            have := (hSim.rhoBound a1 newSlot h1).2.2; omega
          · exact hSim.rhoInj a1 a2 slot h1 h2
        boundedReg := fun r => by
          by_cases h : r = dst
          · subst h; simp only [baRegSet, ↓reduceIte, ValAddrLt]; dsimp [Addr]; omega
          · simp only [baRegSet, h, ↓reduceIte]
            exact valAddrLt_mono (by dsimp [Addr]; omega) (hSim.boundedReg r)
        boundedHeap := fun a obj hcell => by
          by_cases h : a = sOrig.heap.nextAddr
          · subst h; simp only [↓reduceIte] at hcell; injection hcell with hobj; subst hobj
            refine ⟨by dsimp [Addr]; omega, ?_⟩
            intro v hv; simp at hv; subst hv
            exact valAddrLt_mono (by dsimp [Addr]; omega) (hSim.boundedReg initVal)
          · simp only [h, ↓reduceIte] at hcell
            have hb := hSim.boundedHeap a obj hcell
            exact ⟨by dsimp [Addr] at *; omega,
              fun v hv => valAddrLt_mono (by dsimp [Addr]; omega) (hb.2 v hv)⟩
        boundedArena := fun sl obj hget v hv =>
          valAddrLt_mono (by dsimp [Addr]; omega) (hSim.boundedArena sl obj hget v hv)
        preArenaNoRho := fun sl obj hget v hv a hva => by
          have hlt := hSim.boundedArena sl obj hget v hv
          rw [hva] at hlt
          have hne : a ≠ newAddr := by dsimp [ValAddrLt, newAddr, Addr] at hlt ⊢; omega
          simp only [rho', rhoExtend, hne, ↓reduceIte]
          exact hSim.preArenaNoRho sl obj hget v hv a hva
        preArenaNoReg := hSim.preArenaNoReg
        regsSim := fun r hne => by
          by_cases h : r = dst
          · subst h; simp [baRegSet, valSim, rho', rhoExtend, newAddr, newSlot]
          · simp only [baRegSet, h, ↓reduceIte]
            exact valSim_extend_of_lt (hSim.regsSim r hne) (hSim.boundedReg r)
        tSound := fun r hptr => by
          by_cases h : r = dst
          · subst h; exact hTDst
          · simp only [baRegSet, h, ↓reduceIte] at hptr
            exact hSim.tSound r hptr
        tNoOuter := fun r hne ht => by
          by_cases h : r = dst
          · subst h; simp only [baRegSet, ↓reduceIte]
            refine ⟨fun a ha => ?_, fun sl hsl => by cases hsl⟩
            injection ha with ha'; injection ha' with ha''
            subst ha''; simp [rho', rhoExtend, newAddr]
          · simp only [baRegSet, h, ↓reduceIte]
            have ho := hSim.tNoOuter r hne ht
            refine ⟨fun a ha => ?_, ho.2⟩
            have hlt := hSim.boundedReg r; rw [ha] at hlt
            have hne' : a ≠ newAddr := by dsimp [ValAddrLt, newAddr, Addr] at hlt ⊢; omega
            simp only [rho', rhoExtend, hne', ↓reduceIte]
            exact ho.1 a ha
        hSound := fun r sl obj hne hr hge hget hhas => by
          by_cases h : r = dst
          · subst h
            simp only [baRegSet, ↓reduceIte] at hr
            injection hr with hr'; injection hr' with hsl
            subst hsl
            simp only [BumpArena.get?, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero] at hget
            injection hget with hobj; subst hobj
            simp only [hasRegionArenaPtr, List.any_cons, List.any_nil, Bool.or_false] at hhas
            exact hHDstOfInit hhas
          · simp only [baRegSet, h, ↓reduceIte] at hr
            by_cases hlt : sl < sOpt.arena.slots.length
            · simp only [BumpArena.get?, List.getElem?_append_left hlt] at hget
              exact hSim.hSound r sl obj hne hr hge hget hhas
            · have hreg := hSim.regsSim r hne
              cases hv : sOrig.regs r with
              | i64 _ => rw [hv] at hreg; simp [valSim] at hreg; rw [hreg] at hr; cases hr
              | nullPtr => rw [hv] at hreg; simp [valSim] at hreg; rw [hreg] at hr; cases hr
              | ptr loc =>
                cases loc with
                | heap a =>
                  rw [hv] at hreg; simp only [valSim] at hreg
                  cases hrho : rho a with
                  | none => rw [hrho] at hreg; rw [hreg] at hr; cases hr
                  | some sl0 =>
                    rw [hrho] at hreg; rw [hreg] at hr
                    injection hr with hr'; injection hr' with hsl; subst hsl
                    have := (hSim.rhoBound a sl0 hrho).2.2; omega
                | arena sl0 =>
                  rw [hv] at hreg; simp only [valSim] at hreg; rw [hreg] at hr
                  injection hr with hr'; injection hr' with hsl; subst hsl
                  have hnot := hSim.tSound r (by rw [hreg]; simp [isRegionArenaPtr, hge])
                  exact False.elim ((hSim.tNoOuter r hne hnot).2 sl0 hv)
        heapPreserved := fun a hrho' => by
          have hne : a ≠ newAddr := by
            intro heq; subst heq; simp [rho', rhoExtend] at hrho'
          simp only [rho', rhoExtend, hne, ↓reduceIte] at hrho'
          have hne' : a ≠ sOrig.heap.nextAddr := hne
          simp only [hne', ↓reduceIte]
          exact hSim.heapPreserved a hrho'
        heapNoRho := fun a obj hrho' hcell v hv a' hva' => by
          have hne : a ≠ newAddr := by
            intro heq; subst heq; simp [rho', rhoExtend] at hrho'
          simp only [rho', rhoExtend, hne, ↓reduceIte] at hrho'
          have hne0 : a ≠ sOrig.heap.nextAddr := hne
          simp only [hne0, ↓reduceIte] at hcell
          have hlt' := (hSim.boundedHeap a obj hcell).2 v hv
          rw [hva'] at hlt'
          have hne' : a' ≠ newAddr := by dsimp [ValAddrLt, newAddr, Addr] at hlt' ⊢; omega
          simp only [rho', rhoExtend, hne', ↓reduceIte]
          exact hSim.heapNoRho a obj hrho' hcell v hv a' hva'
        heapNoRegion := fun a obj hrho' hcell v hv => by
          have hne : a ≠ newAddr := by
            intro heq; subst heq; simp [rho', rhoExtend] at hrho'
          simp only [rho', rhoExtend, hne, ↓reduceIte] at hrho'
          exact hSim.heapNoRegion a obj hrho' hcell v hv
        arenaCellSim := fun a sl hrho' => by
          by_cases h : a = newAddr
          · subst h
            simp only [rho', rhoExtend, ↓reduceIte] at hrho'
            injection hrho' with hsl; subst hsl
            refine ⟨{ fields := [sOrig.regs initVal], outerRcTag := rcTag, rc := 1, live := true },
                    { fields := [sOpt.regs initVal], outerRcTag := rcTag, rc := 1, live := true },
                    by simp [newAddr],
                    by simp [BumpArena.get?, newSlot], ?_⟩
            constructor
            · rfl
            · intro i v1 v2 h1 h2
              cases i with
              | zero =>
                simp at h1 h2; subst h1; subst h2
                exact valSim_extend_of_lt (hSim.regsSim initVal hinitNe) (hSim.boundedReg initVal)
              | succ _ => simp at h1
          · simp only [rho', rhoExtend, h, ↓reduceIte] at hrho'
            rcases hSim.arenaCellSim a sl hrho' with ⟨o1, o2, h1, h2, hfs⟩
            have hltSl : sl < sOpt.arena.slots.length := (hSim.rhoBound a sl hrho').2.2
            have hb1 := (hSim.boundedHeap a o1 h1).2
            have h' : a ≠ sOrig.heap.nextAddr := h
            refine ⟨o1, o2, by simp [h', h1],
              by simp only [BumpArena.get?, List.getElem?_append_left hltSl]; exact h2,
              fieldsSim_extend_of_lt hfs hb1⟩
        rcSaved := hSim.rcSaved
        heapAllocSaved := Nat.le_trans hSim.heapAllocSaved (Nat.le_succ _) }
  | allocPair dst v0 v1 inArena =>
    rcases hWs with ⟨hdstNe, hv0Ne, hv1Ne, hinA⟩
    subst hinA
    let newAddr := sOrig.heap.nextAddr
    let newSlot := sOpt.arena.slots.length
    let rho' := rhoExtend rho newAddr newSlot
    change ArenaSim mark markReg ts rho' _ _
    have hOrig : stepBaInstr sOrig (.allocPair dst v0 v1 false) =
        let obj : BaObj := { fields := [sOrig.regs v0, sOrig.regs v1], outerRcTag := 0, rc := 1, live := true }
        let (addr, h') := sOrig.heap.alloc obj
        { sOrig with regs := baRegSet sOrig.regs dst (.ptr (.heap addr)),
                     heap := h', heapAllocs := sOrig.heapAllocs + 1 } := by
      simp [stepBaInstr, hSim.faultOrig]
    have hOpt : execBaBody sOpt (rewriteBaInstr ts (.allocPair dst v0 v1 false)) =
        let obj : BaObj := { fields := [sOpt.regs v0, sOpt.regs v1], outerRcTag := 0, rc := 1, live := true }
        let (slot, a') := sOpt.arena.alloc obj
        { sOpt with regs := baRegSet sOpt.regs dst (.ptr (.arena slot)),
                    arena := a', arenaAllocs := sOpt.arenaAllocs + 1 } := by
      simp [rewriteBaInstr, execBaBody, stepBaInstr, hSim.faultOpt]
    rw [hOrig, hOpt]
    simp only [GlobalHeap.alloc, BumpArena.alloc]
    have hTDst : ts.t dst = true := by
      apply hFix.1 dst
      simp [stepTaintInstr, TaintState.setT, TaintState.setH]
    have hHDstOfPair : (isRegionArenaPtr mark (sOpt.regs v0) = true ∨
                        isRegionArenaPtr mark (sOpt.regs v1) = true) → ts.h dst = true := by
      intro hor
      apply hFix.2 dst
      simp only [stepTaintInstr, TaintState.setT, TaintState.setH, ↓reduceIte]
      rcases hor with hp0 | hp1
      · have h0 := hSim.tSound v0 hp0; simp [h0]
      · have h1 := hSim.tSound v1 hp1; simp [h1]
    refine
      { faultOrig := hSim.faultOrig
        faultOpt := hSim.faultOpt
        markVal := by simp [baRegSet, Ne.symm hdstNe, hSim.markVal]
        markEq := hSim.markEq
        arenaLe := by simp; have := hSim.arenaLe; omega
        arenaPrefix := by
          exact (list_take_append_of_le sOpt.arena.slots mark
            { fields := [sOpt.regs v0, sOpt.regs v1], outerRcTag := 0, rc := 1, live := true } hSim.arenaLe).trans hSim.arenaPrefix
        outerRcZero := fun slot obj hge hget => by
          simp only [BumpArena.get?] at hget
          by_cases hlt : slot < sOpt.arena.slots.length
          · rw [List.getElem?_append_left hlt] at hget
            exact hSim.outerRcZero slot obj hge hget
          · have hge' : sOpt.arena.slots.length ≤ slot := Nat.le_of_not_lt hlt
            rw [List.getElem?_append_right hge'] at hget
            have hsub : slot - sOpt.arena.slots.length = 0 := by
              by_cases hz : slot - sOpt.arena.slots.length = 0
              · exact hz
              · rw [List.getElem?_eq_none (by simp; omega)] at hget; cases hget
            rw [hsub] at hget; simp at hget; subst hget; rfl
        leaksEq := hSim.leaksEq
        rhoBound := fun a slot hrho => by
          simp only [rho', rhoExtend] at hrho
          split at hrho
          · next heq =>
            injection hrho with hslot; subst heq; subst hslot
            refine ⟨by dsimp [newAddr, Addr]; omega, hSim.arenaLe, by simp [newSlot]⟩
          · next hne =>
            have hb := hSim.rhoBound a slot hrho
            refine ⟨by dsimp [Addr] at *; omega, hb.2.1, by simp; omega⟩
        rhoInj := fun a1 a2 slot h1 h2 => by
          simp only [rho', rhoExtend] at h1 h2
          split at h1 <;> split at h2
          · next e1 e2 => rw [e1, e2]
          · next e1 ne2 =>
            injection h1 with hs; subst hs
            have := (hSim.rhoBound a2 newSlot h2).2.2; omega
          · next ne1 e2 =>
            injection h2 with hs; subst hs
            have := (hSim.rhoBound a1 newSlot h1).2.2; omega
          · exact hSim.rhoInj a1 a2 slot h1 h2
        boundedReg := fun r => by
          by_cases h : r = dst
          · subst h; simp only [baRegSet, ↓reduceIte, ValAddrLt]; dsimp [Addr]; omega
          · simp only [baRegSet, h, ↓reduceIte]
            exact valAddrLt_mono (by dsimp [Addr]; omega) (hSim.boundedReg r)
        boundedHeap := fun a obj hcell => by
          by_cases h : a = sOrig.heap.nextAddr
          · subst h; simp only [↓reduceIte] at hcell; injection hcell with hobj; subst hobj
            refine ⟨by dsimp [Addr]; omega, ?_⟩
            intro v hv; simp at hv
            rcases hv with rfl | rfl
            · exact valAddrLt_mono (by dsimp [Addr]; omega) (hSim.boundedReg v0)
            · exact valAddrLt_mono (by dsimp [Addr]; omega) (hSim.boundedReg v1)
          · simp only [h, ↓reduceIte] at hcell
            have hb := hSim.boundedHeap a obj hcell
            exact ⟨by dsimp [Addr] at *; omega,
              fun v hv => valAddrLt_mono (by dsimp [Addr]; omega) (hb.2 v hv)⟩
        boundedArena := fun sl obj hget v hv =>
          valAddrLt_mono (by dsimp [Addr]; omega) (hSim.boundedArena sl obj hget v hv)
        preArenaNoRho := fun sl obj hget v hv a hva => by
          have hlt := hSim.boundedArena sl obj hget v hv
          rw [hva] at hlt
          have hne : a ≠ newAddr := by dsimp [ValAddrLt, newAddr, Addr] at hlt ⊢; omega
          simp only [rho', rhoExtend, hne, ↓reduceIte]
          exact hSim.preArenaNoRho sl obj hget v hv a hva
        preArenaNoReg := hSim.preArenaNoReg
        regsSim := fun r hne => by
          by_cases h : r = dst
          · subst h; simp [baRegSet, valSim, rho', rhoExtend, newAddr, newSlot]
          · simp only [baRegSet, h, ↓reduceIte]
            exact valSim_extend_of_lt (hSim.regsSim r hne) (hSim.boundedReg r)
        tSound := fun r hptr => by
          by_cases h : r = dst
          · subst h; exact hTDst
          · simp only [baRegSet, h, ↓reduceIte] at hptr
            exact hSim.tSound r hptr
        tNoOuter := fun r hne ht => by
          by_cases h : r = dst
          · subst h; simp only [baRegSet, ↓reduceIte]
            refine ⟨fun a ha => ?_, fun sl hsl => by cases hsl⟩
            injection ha with ha'; injection ha' with ha''
            subst ha''; simp [rho', rhoExtend, newAddr]
          · simp only [baRegSet, h, ↓reduceIte]
            have ho := hSim.tNoOuter r hne ht
            refine ⟨fun a ha => ?_, ho.2⟩
            have hlt := hSim.boundedReg r; rw [ha] at hlt
            have hne' : a ≠ newAddr := by dsimp [ValAddrLt, newAddr, Addr] at hlt ⊢; omega
            simp only [rho', rhoExtend, hne', ↓reduceIte]
            exact ho.1 a ha
        hSound := fun r sl obj hne hr hge hget hhas => by
          by_cases h : r = dst
          · subst h
            simp only [baRegSet, ↓reduceIte] at hr
            injection hr with hr'; injection hr' with hsl
            subst hsl
            simp only [BumpArena.get?, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero] at hget
            injection hget with hobj; subst hobj
            simp only [hasRegionArenaPtr, List.any_cons, List.any_nil, Bool.or_false,
              Bool.or_eq_true] at hhas
            exact hHDstOfPair hhas
          · simp only [baRegSet, h, ↓reduceIte] at hr
            by_cases hlt : sl < sOpt.arena.slots.length
            · simp only [BumpArena.get?, List.getElem?_append_left hlt] at hget
              exact hSim.hSound r sl obj hne hr hge hget hhas
            · have hreg := hSim.regsSim r hne
              cases hv : sOrig.regs r with
              | i64 _ => rw [hv] at hreg; simp [valSim] at hreg; rw [hreg] at hr; cases hr
              | nullPtr => rw [hv] at hreg; simp [valSim] at hreg; rw [hreg] at hr; cases hr
              | ptr loc =>
                cases loc with
                | heap a =>
                  rw [hv] at hreg; simp only [valSim] at hreg
                  cases hrho : rho a with
                  | none => rw [hrho] at hreg; rw [hreg] at hr; cases hr
                  | some sl0 =>
                    rw [hrho] at hreg; rw [hreg] at hr
                    injection hr with hr'; injection hr' with hsl; subst hsl
                    have := (hSim.rhoBound a sl0 hrho).2.2; omega
                | arena sl0 =>
                  rw [hv] at hreg; simp only [valSim] at hreg; rw [hreg] at hr
                  injection hr with hr'; injection hr' with hsl; subst hsl
                  have hnot := hSim.tSound r (by rw [hreg]; simp [isRegionArenaPtr, hge])
                  exact False.elim ((hSim.tNoOuter r hne hnot).2 sl0 hv)
        heapPreserved := fun a hrho' => by
          have hne : a ≠ newAddr := by
            intro heq; subst heq; simp [rho', rhoExtend] at hrho'
          simp only [rho', rhoExtend, hne, ↓reduceIte] at hrho'
          have hne' : a ≠ sOrig.heap.nextAddr := hne
          simp only [hne', ↓reduceIte]
          exact hSim.heapPreserved a hrho'
        heapNoRho := fun a obj hrho' hcell v hv a' hva' => by
          have hne : a ≠ newAddr := by
            intro heq; subst heq; simp [rho', rhoExtend] at hrho'
          simp only [rho', rhoExtend, hne, ↓reduceIte] at hrho'
          have hne0 : a ≠ sOrig.heap.nextAddr := hne
          simp only [hne0, ↓reduceIte] at hcell
          have hlt' := (hSim.boundedHeap a obj hcell).2 v hv
          rw [hva'] at hlt'
          have hne' : a' ≠ newAddr := by dsimp [ValAddrLt, newAddr, Addr] at hlt' ⊢; omega
          simp only [rho', rhoExtend, hne', ↓reduceIte]
          exact hSim.heapNoRho a obj hrho' hcell v hv a' hva'
        heapNoRegion := fun a obj hrho' hcell v hv => by
          have hne : a ≠ newAddr := by
            intro heq; subst heq; simp [rho', rhoExtend] at hrho'
          simp only [rho', rhoExtend, hne, ↓reduceIte] at hrho'
          exact hSim.heapNoRegion a obj hrho' hcell v hv
        arenaCellSim := fun a sl hrho' => by
          by_cases h : a = newAddr
          · subst h
            simp only [rho', rhoExtend, ↓reduceIte] at hrho'
            injection hrho' with hsl; subst hsl
            refine ⟨{ fields := [sOrig.regs v0, sOrig.regs v1], outerRcTag := 0, rc := 1, live := true },
                    { fields := [sOpt.regs v0, sOpt.regs v1], outerRcTag := 0, rc := 1, live := true },
                    by simp [newAddr],
                    by simp [BumpArena.get?, newSlot], ?_⟩
            constructor
            · rfl
            · intro i x1 x2 h1 h2
              cases i with
              | zero =>
                simp at h1 h2; subst h1; subst h2
                exact valSim_extend_of_lt (hSim.regsSim v0 hv0Ne) (hSim.boundedReg v0)
              | succ i' =>
                cases i' with
                | zero =>
                  simp at h1 h2; subst h1; subst h2
                  exact valSim_extend_of_lt (hSim.regsSim v1 hv1Ne) (hSim.boundedReg v1)
                | succ _ => simp at h1
          · simp only [rho', rhoExtend, h, ↓reduceIte] at hrho'
            rcases hSim.arenaCellSim a sl hrho' with ⟨o1, o2, h1, h2, hfs⟩
            have hltSl : sl < sOpt.arena.slots.length := (hSim.rhoBound a sl hrho').2.2
            have hb1 := (hSim.boundedHeap a o1 h1).2
            have h' : a ≠ sOrig.heap.nextAddr := h
            refine ⟨o1, o2, by simp [h', h1],
              by simp only [BumpArena.get?, List.getElem?_append_left hltSl]; exact h2,
              fieldsSim_extend_of_lt hfs hb1⟩
        rcSaved := hSim.rcSaved
        heapAllocSaved := Nat.le_trans hSim.heapAllocSaved (Nat.le_succ _) }
  | loadField dst base idx =>
    change ArenaSim mark markReg ts rho _ _
    rcases hWs with ⟨hdstNe, hbaseNe⟩
    have hBaseSim := hSim.regsSim base hbaseNe
    have hTDstOfH : ts.h base = true → ts.t dst = true := fun hh => by
      apply hFix.1 dst; simp [stepTaintInstr, hh]
    have hHDstOfH : ts.h base = true → ts.h dst = true := fun hh => by
      apply hFix.2 dst; simp [stepTaintInstr, hh]
    cases hBase : sOrig.regs base with
    | i64 _ => simp [stepBaInstr, hSim.faultOrig, hBase] at hNf
    | nullPtr => simp [stepBaInstr, hSim.faultOrig, hBase] at hNf
    | ptr loc =>
      cases loc with
      | heap a =>
        simp only [stepBaInstr, hSim.faultOrig, hBase] at hNf
        cases hCell : sOrig.heap.cells a with
        | none => simp [hCell] at hNf
        | some objOrig =>
          simp only [hCell] at hNf
          by_cases hDead : !objOrig.live || objOrig.rc == 0
          · simp [hDead] at hNf
          · simp only [hDead, Bool.false_eq_true, ↓reduceIte] at hNf
            cases hIdx : objOrig.fields[idx]? with
            | none => simp [hIdx] at hNf
            | some vOrig =>
              have hOrig : stepBaInstr sOrig (.loadField dst base idx) =
                  { sOrig with regs := baRegSet sOrig.regs dst vOrig } := by
                simp [stepBaInstr, hSim.faultOrig, hBase, hCell, hDead, hIdx]
              have hvOrigLt : ValAddrLt sOrig.heap.nextAddr vOrig :=
                (hSim.boundedHeap a objOrig hCell).2 vOrig (List.mem_of_getElem? hIdx)
              have hClnV : ts.t dst = true →
                  (∀ a', vOrig = .ptr (.heap a') → rho a' ≠ none) ∧
                  (∀ sl, vOrig = .ptr (.arena sl) → False) := by
                intro ht; simpa [StepTaintClean, hBase, hCell, hIdx] using hCln ht
              rw [hBase] at hBaseSim; simp only [valSim] at hBaseSim
              cases hRhoA : rho a with
              | none =>
                rw [hRhoA] at hBaseSim
                have hCellOpt : sOpt.heap.cells a = some objOrig := by
                  rw [← hSim.heapPreserved a hRhoA]; exact hCell
                have hOpt : execBaBody sOpt (rewriteBaInstr ts (.loadField dst base idx)) =
                    { sOpt with regs := baRegSet sOpt.regs dst vOrig } := by
                  simp [rewriteBaInstr, execBaBody, stepBaInstr, hSim.faultOpt, hBaseSim,
                    hCellOpt, hDead, hIdx]
                have hvNotReg : isRegionArenaPtr mark vOrig = false :=
                  hSim.heapNoRegion a objOrig hRhoA hCellOpt vOrig (List.mem_of_getElem? hIdx)
                have hvSim : valSim rho vOrig vOrig := by
                  cases hv : vOrig with
                  | i64 _ => rfl
                  | nullPtr => rfl
                  | ptr loc' =>
                    cases loc' with
                    | arena _ => rfl
                    | heap a' =>
                      have hnone : rho a' = none :=
                        hSim.heapNoRho a objOrig hRhoA hCell vOrig (List.mem_of_getElem? hIdx) a' hv
                      simp [valSim, hnone]
                rw [hOrig, hOpt]
                refine
                  { hSim with
                    markVal := by simp [baRegSet, Ne.symm hdstNe, hSim.markVal]
                    boundedReg := fun r => by
                      by_cases h : r = dst
                      · subst h; simp [baRegSet, hvOrigLt]
                      · simp [baRegSet, h]; exact hSim.boundedReg r
                    regsSim := fun r hne => by
                      by_cases h : r = dst
                      · subst h; simp [baRegSet, hvSim]
                      · simp [baRegSet, h]; exact hSim.regsSim r hne
                    tSound := fun r hptr => by
                      by_cases h : r = dst
                      · subst h; simp [baRegSet, hvNotReg] at hptr
                      · simp [baRegSet, h] at hptr; exact hSim.tSound r hptr
                    tNoOuter := fun r hne ht => by
                      by_cases h : r = dst
                      · subst h; simp only [baRegSet, ↓reduceIte]; exact hClnV ht
                      · simp [baRegSet, h]; exact hSim.tNoOuter r hne ht
                    hSound := fun r sl obj hne hr hge hget hhas => by
                      by_cases h : r = dst
                      · subst h; simp only [baRegSet, ↓reduceIte] at hr
                        rw [hr] at hvNotReg; simp [isRegionArenaPtr, hge] at hvNotReg
                      · simp [baRegSet, h] at hr; exact hSim.hSound r sl obj hne hr hge hget hhas }
              | some slot =>
                rw [hRhoA] at hBaseSim
                rcases hSim.arenaCellSim a slot hRhoA with ⟨o1, objOpt, h1, hGetOpt, hfs⟩
                rw [hCell] at h1; injection h1 with heqO; subst heqO
                rcases fieldsSim_getElem?_some hfs hIdx with ⟨vOpt, hIdxOpt, hvSim⟩
                have hSlotGe : mark ≤ slot := (hSim.rhoBound a slot hRhoA).2.1
                have hOpt : execBaBody sOpt (rewriteBaInstr ts (.loadField dst base idx)) =
                    { sOpt with regs := baRegSet sOpt.regs dst vOpt } := by
                  simp [rewriteBaInstr, execBaBody, stepBaInstr, hSim.faultOpt, hBaseSim,
                    hGetOpt, hIdxOpt]
                rw [hOrig, hOpt]
                refine
                  { hSim with
                    markVal := by simp [baRegSet, Ne.symm hdstNe, hSim.markVal]
                    boundedReg := fun r => by
                      by_cases h : r = dst
                      · subst h; simp [baRegSet, hvOrigLt]
                      · simp [baRegSet, h]; exact hSim.boundedReg r
                    regsSim := fun r hne => by
                      by_cases h : r = dst
                      · subst h; simp [baRegSet, hvSim]
                      · simp [baRegSet, h]; exact hSim.regsSim r hne
                    tSound := fun r hptr => by
                      by_cases h : r = dst
                      · subst h; simp only [baRegSet, ↓reduceIte] at hptr
                        have hhas : hasRegionArenaPtr mark objOpt.fields = true :=
                          hasRegionArenaPtr_of_mem (List.mem_of_getElem? hIdxOpt) hptr
                        exact hTDstOfH (hSim.hSound base slot objOpt hbaseNe hBaseSim hSlotGe hGetOpt hhas)
                      · simp [baRegSet, h] at hptr; exact hSim.tSound r hptr
                    tNoOuter := fun r hne ht => by
                      by_cases h : r = dst
                      · subst h; simp only [baRegSet, ↓reduceIte]; exact hClnV ht
                      · simp [baRegSet, h]; exact hSim.tNoOuter r hne ht
                    hSound := fun r sl obj hne hr hge hget hhas => by
                      by_cases h : r = dst
                      · subst h; simp only [baRegSet, ↓reduceIte] at hr
                        have hptr : isRegionArenaPtr mark vOpt = true := by
                          rw [hr]; simp [isRegionArenaPtr, hge]
                        have hhasBase : hasRegionArenaPtr mark objOpt.fields = true :=
                          hasRegionArenaPtr_of_mem (List.mem_of_getElem? hIdxOpt) hptr
                        exact hHDstOfH (hSim.hSound base slot objOpt hbaseNe hBaseSim hSlotGe hGetOpt hhasBase)
                      · simp [baRegSet, h] at hr; exact hSim.hSound r sl obj hne hr hge hget hhas }
      | arena sl =>
        simp only [stepBaInstr, hSim.faultOrig, hBase] at hNf
        cases hGetOrig : sOrig.arena.get? sl with
        | none => simp [hGetOrig] at hNf
        | some objOrig =>
          simp only [hGetOrig] at hNf
          cases hIdx : objOrig.fields[idx]? with
          | none => simp [hIdx] at hNf
          | some vOrig =>
            have hOrig : stepBaInstr sOrig (.loadField dst base idx) =
                { sOrig with regs := baRegSet sOrig.regs dst vOrig } := by
              simp [stepBaInstr, hSim.faultOrig, hBase, hGetOrig, hIdx]
            have hslLt : sl < mark := by
              rw [hSim.markEq]
              by_cases h : sl < sOrig.arena.slots.length
              · exact h
              · simp only [BumpArena.get?] at hGetOrig
                rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hGetOrig; cases hGetOrig
            have hGetOpt : sOpt.arena.get? sl = some objOrig := by
              simp only [BumpArena.get?] at hGetOrig ⊢
              rw [← hSim.arenaPrefix, List.getElem?_take_of_lt hslLt] at hGetOrig
              exact hGetOrig
            rw [hBase] at hBaseSim; simp only [valSim] at hBaseSim
            have hOpt : execBaBody sOpt (rewriteBaInstr ts (.loadField dst base idx)) =
                { sOpt with regs := baRegSet sOpt.regs dst vOrig } := by
              simp [rewriteBaInstr, execBaBody, stepBaInstr, hSim.faultOpt, hBaseSim,
                hGetOpt, hIdx]
            have hvOrigLt : ValAddrLt sOrig.heap.nextAddr vOrig :=
              hSim.boundedArena sl objOrig hGetOrig vOrig (List.mem_of_getElem? hIdx)
            have hvNotReg : isRegionArenaPtr mark vOrig = false :=
              hSim.preArenaNoReg sl objOrig hGetOrig vOrig (List.mem_of_getElem? hIdx)
            have hvSim : valSim rho vOrig vOrig := by
              cases hv : vOrig with
              | i64 _ => rfl
              | nullPtr => rfl
              | ptr loc' =>
                cases loc' with
                | arena _ => rfl
                | heap a' =>
                  have hnone := hSim.preArenaNoRho sl objOrig hGetOrig vOrig
                    (List.mem_of_getElem? hIdx) a' hv
                  simp [valSim, hnone]
            have hClnV : ts.t dst = true →
                (∀ a', vOrig = .ptr (.heap a') → rho a' ≠ none) ∧
                (∀ sl', vOrig = .ptr (.arena sl') → False) := by
              intro ht; simpa [StepTaintClean, hBase, hGetOrig, hIdx] using hCln ht
            rw [hOrig, hOpt]
            refine
              { hSim with
                markVal := by simp [baRegSet, Ne.symm hdstNe, hSim.markVal]
                boundedReg := fun r => by
                  by_cases h : r = dst
                  · subst h; simp [baRegSet, hvOrigLt]
                  · simp [baRegSet, h]; exact hSim.boundedReg r
                regsSim := fun r hne => by
                  by_cases h : r = dst
                  · subst h; simp [baRegSet, hvSim]
                  · simp [baRegSet, h]; exact hSim.regsSim r hne
                tSound := fun r hptr => by
                  by_cases h : r = dst
                  · subst h; simp [baRegSet, hvNotReg] at hptr
                  · simp [baRegSet, h] at hptr; exact hSim.tSound r hptr
                tNoOuter := fun r hne ht => by
                  by_cases h : r = dst
                  · subst h; simp only [baRegSet, ↓reduceIte]; exact hClnV ht
                  · simp [baRegSet, h]; exact hSim.tNoOuter r hne ht
                hSound := fun r sl' obj hne hr hge hget hhas => by
                  by_cases h : r = dst
                  · subst h; simp only [baRegSet, ↓reduceIte] at hr
                    rw [hr] at hvNotReg; simp [isRegionArenaPtr, hge] at hvNotReg
                  · simp [baRegSet, h] at hr; exact hSim.hSound r sl' obj hne hr hge hget hhas }
  | storeField base idx val =>
    change ArenaSim mark markReg ts rho _ _
    rcases hWs with ⟨hbaseNe, hvalNe⟩
    have hBaseSim := hSim.regsSim base hbaseNe
    have hValSim := hSim.regsSim val hvalNe
    have hRhoGe : ∀ a sl, rho a = some sl → mark ≤ sl := fun a sl h => (hSim.rhoBound a sl h).2.1
    cases hBase : sOrig.regs base with
    | i64 _ => simp [stepBaInstr, hSim.faultOrig, hBase] at hNf
    | nullPtr => simp [stepBaInstr, hSim.faultOrig, hBase] at hNf
    | ptr loc =>
      cases loc with
      | heap a =>
        simp only [stepBaInstr, hSim.faultOrig, hBase] at hNf
        cases hCell : sOrig.heap.cells a with
        | none => simp [hCell] at hNf
        | some objOrig =>
          simp only [hCell] at hNf
          by_cases hDead : !objOrig.live || objOrig.rc == 0
          · simp [hDead] at hNf
          · simp only [hDead, Bool.false_eq_true, ↓reduceIte] at hNf
            by_cases hIdx : idx < objOrig.fields.length
            · have hOrig : stepBaInstr sOrig (.storeField base idx val) =
                  { sOrig with heap := sOrig.heap.set a (some { objOrig with fields := objOrig.fields.set idx (sOrig.regs val) }) } := by
                simp [stepBaInstr, hSim.faultOrig, hBase, hCell, hDead, hIdx]
              rw [hBase] at hBaseSim; simp only [valSim] at hBaseSim
              cases hRhoA : rho a with
              | none =>
                rw [hRhoA] at hBaseSim
                have hBaseTFalse : ts.t base = false := by
                  by_cases ht : ts.t base = true
                  · exact False.elim ((hSim.tNoOuter base hbaseNe ht).1 a hBase hRhoA)
                  · cases hb : ts.t base with
                    | false => rfl
                    | true => exact absurd hb ht
                have hValTFalse : ts.t val = false := by
                  simp only [checkBaInstr, hBaseTFalse, Bool.not_false, Bool.and_true] at hChk
                  cases htv : ts.t val with
                  | false => rfl
                  | true => simp [htv] at hChk
                have hValNotReg : isRegionArenaPtr mark (sOpt.regs val) = false := by
                  cases hp : isRegionArenaPtr mark (sOpt.regs val) with
                  | false => rfl
                  | true =>
                    have ht := hSim.tSound val hp
                    rw [hValTFalse] at ht; cases ht
                have hValEq : sOpt.regs val = sOrig.regs val :=
                  valSim_eq_of_not_region hRhoGe hValSim hValNotReg
                have hValNoRho : ∀ a', sOrig.regs val = .ptr (.heap a') → rho a' = none :=
                  fun a' ha' => valSim_rho_none_of_not_region hRhoGe hValSim hValNotReg ha'
                have hCellOpt : sOpt.heap.cells a = some objOrig := by
                  rw [← hSim.heapPreserved a hRhoA]; exact hCell
                have hOpt : execBaBody sOpt (rewriteBaInstr ts (.storeField base idx val)) =
                    { sOpt with heap := sOpt.heap.set a (some { objOrig with fields := objOrig.fields.set idx (sOrig.regs val) }) } := by
                  simp [rewriteBaInstr, execBaBody, stepBaInstr, hSim.faultOpt, hBaseSim,
                    hCellOpt, hDead, hIdx, hValEq]
                rw [hOrig, hOpt]
                refine
                  { hSim with
                    boundedHeap := fun x o hx => by
                      by_cases hxa : x = a
                      · subst hxa; simp only [GlobalHeap.set, ↓reduceIte] at hx
                        injection hx with ho; subst ho
                        refine ⟨(hSim.boundedHeap x objOrig hCell).1, ?_⟩
                        intro v hv
                        rcases list_mem_of_mem_set hv with hv' | rfl
                        · exact (hSim.boundedHeap x objOrig hCell).2 v hv'
                        · exact hSim.boundedReg val
                      · simp only [GlobalHeap.set, hxa, ↓reduceIte] at hx
                        exact hSim.boundedHeap x o hx
                    heapPreserved := fun x hrx => by
                      by_cases hxa : x = a
                      · subst hxa; simp [GlobalHeap.set]
                      · simp only [GlobalHeap.set, hxa, ↓reduceIte]
                        exact hSim.heapPreserved x hrx
                    heapNoRho := fun x o hrx hx v hv a' hva' => by
                      by_cases hxa : x = a
                      · subst hxa; simp only [GlobalHeap.set, ↓reduceIte] at hx
                        injection hx with ho; subst ho
                        rcases list_mem_of_mem_set hv with hv' | rfl
                        · exact hSim.heapNoRho x objOrig hRhoA hCell v hv' a' hva'
                        · exact hValNoRho a' hva'
                      · simp only [GlobalHeap.set, hxa, ↓reduceIte] at hx
                        exact hSim.heapNoRho x o hrx hx v hv a' hva'
                    heapNoRegion := fun x o hrx hx v hv => by
                      by_cases hxa : x = a
                      · subst hxa; simp only [GlobalHeap.set, ↓reduceIte] at hx
                        injection hx with ho; subst ho
                        rcases list_mem_of_mem_set hv with hv' | rfl
                        · exact hSim.heapNoRegion x objOrig hRhoA hCellOpt v hv'
                        · rw [← hValEq]; exact hValNotReg
                      · simp only [GlobalHeap.set, hxa, ↓reduceIte] at hx
                        exact hSim.heapNoRegion x o hrx hx v hv
                    arenaCellSim := fun x sl hrx => by
                      have hxa : x ≠ a := fun heq => by subst heq; rw [hRhoA] at hrx; cases hrx
                      rcases hSim.arenaCellSim x sl hrx with ⟨o1, o2, h1, h2, hfs⟩
                      exact ⟨o1, o2, by simp [GlobalHeap.set, hxa, h1], h2, hfs⟩ }
              | some slot =>
                rw [hRhoA] at hBaseSim
                rcases hSim.arenaCellSim a slot hRhoA with ⟨o1, objOpt, h1, hGetOpt, hfs⟩
                rw [hCell] at h1; injection h1 with heqO; subst heqO
                have hIdxOpt : idx < objOpt.fields.length := hfs.1 ▸ hIdx
                have hSlotGe : mark ≤ slot := (hSim.rhoBound a slot hRhoA).2.1
                have hSlotLt : slot < sOpt.arena.slots.length := (hSim.rhoBound a slot hRhoA).2.2
                have hOpt : execBaBody sOpt (rewriteBaInstr ts (.storeField base idx val)) =
                    { sOpt with arena := sOpt.arena.setSlot slot { objOpt with fields := objOpt.fields.set idx (sOpt.regs val) } } := by
                  simp [rewriteBaInstr, execBaBody, stepBaInstr, hSim.faultOpt, hBaseSim,
                    hGetOpt, hIdxOpt]
                rw [hOrig, hOpt]
                refine
                  { hSim with
                    arenaLe := by simp [BumpArena.setSlot]; exact hSim.arenaLe
                    arenaPrefix := by
                      simpa [BumpArena.setSlot] using
                        (list_take_set_of_le sOpt.arena.slots mark slot
                          { objOpt with fields := objOpt.fields.set idx (sOpt.regs val) } hSlotGe).trans hSim.arenaPrefix
                    outerRcZero := fun sl obj hge hget => by
                      by_cases hsl : sl = slot
                      · subst hsl; simp only [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_self hSlotLt] at hget
                        injection hget with ho; subst ho
                        exact hSim.outerRcZero sl objOpt hSlotGe hGetOpt
                      · simp only [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_ne (Ne.symm hsl)] at hget
                        exact hSim.outerRcZero sl obj hge hget
                    rhoBound := fun x sl hrx => by
                      have hb := hSim.rhoBound x sl hrx
                      exact ⟨hb.1, hb.2.1, by simp [BumpArena.setSlot]; exact hb.2.2⟩
                    boundedHeap := fun x o hx => by
                      by_cases hxa : x = a
                      · subst hxa; simp only [GlobalHeap.set, ↓reduceIte] at hx
                        injection hx with ho; subst ho
                        refine ⟨(hSim.boundedHeap x objOrig hCell).1, ?_⟩
                        intro v hv
                        rcases list_mem_of_mem_set hv with hv' | rfl
                        · exact (hSim.boundedHeap x objOrig hCell).2 v hv'
                        · exact hSim.boundedReg val
                      · simp only [GlobalHeap.set, hxa, ↓reduceIte] at hx
                        exact hSim.boundedHeap x o hx
                    hSound := fun r sl obj hne hr hge hget hhas => by
                      by_cases hsl : sl = slot
                      · subst hsl
                        simp only [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_self hSlotLt] at hget
                        injection hget with ho; subst ho
                        simp only [hasRegionArenaPtr, List.any_eq_true] at hhas
                        rcases hhas with ⟨v, hv, hptr⟩
                        rcases list_mem_of_mem_set hv with hv' | rfl
                        · exact hSim.hSound r sl objOpt hne hr hge hGetOpt (hasRegionArenaPtr_of_mem hv' hptr)
                        · have hcln' : mark ≤ sl → isRegionArenaPtr mark (sOpt.regs val) = true →
                              ∀ r', sOpt.regs r' = .ptr (.arena sl) → ts.h r' = true := by
                            simpa [StepTaintClean, hBaseSim] using hCln
                          exact hcln' hSlotGe hptr r hr
                      · simp only [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_ne (Ne.symm hsl)] at hget
                        exact hSim.hSound r sl obj hne hr hge hget hhas
                    heapPreserved := fun x hrx => by
                      have hxa : x ≠ a := fun heq => by subst heq; rw [hRhoA] at hrx; cases hrx
                      simp only [GlobalHeap.set, hxa, ↓reduceIte]
                      exact hSim.heapPreserved x hrx
                    heapNoRho := fun x o hrx hx v hv a' hva' => by
                      have hxa : x ≠ a := fun heq => by subst heq; rw [hRhoA] at hrx; cases hrx
                      simp only [GlobalHeap.set, hxa, ↓reduceIte] at hx
                      exact hSim.heapNoRho x o hrx hx v hv a' hva'
                    arenaCellSim := fun x sl hrx => by
                      by_cases hxa : x = a
                      · subst hxa
                        rw [hRhoA] at hrx; injection hrx with hsl; subst hsl
                        refine ⟨{ objOrig with fields := objOrig.fields.set idx (sOrig.regs val) },
                                { objOpt with fields := objOpt.fields.set idx (sOpt.regs val) },
                                by simp [GlobalHeap.set],
                                by simp [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_self hSlotLt],
                                fieldsSim_set hfs hValSim⟩
                      · have hslNe : sl ≠ slot := fun heq => by
                          subst heq; exact hxa (hSim.rhoInj x a sl hrx hRhoA)
                        rcases hSim.arenaCellSim x sl hrx with ⟨o1, o2, h1, h2, hfs'⟩
                        exact ⟨o1, o2, by simp [GlobalHeap.set, hxa, h1],
                          by simp [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_ne (Ne.symm hslNe)]; exact h2,
                          hfs'⟩ }
            · simp [hIdx] at hNf
      | arena sl =>
        simp only [stepBaInstr, hSim.faultOrig, hBase] at hNf
        cases hGetOrig : sOrig.arena.get? sl with
        | none => simp [hGetOrig] at hNf
        | some objOrig =>
          simp only [hGetOrig] at hNf
          by_cases hIdx : idx < objOrig.fields.length
          · have hOrig : stepBaInstr sOrig (.storeField base idx val) =
                { sOrig with arena := sOrig.arena.setSlot sl { objOrig with fields := objOrig.fields.set idx (sOrig.regs val) } } := by
              simp [stepBaInstr, hSim.faultOrig, hBase, hGetOrig, hIdx]
            have hslLt : sl < mark := by
              rw [hSim.markEq]
              by_cases h : sl < sOrig.arena.slots.length
              · exact h
              · simp only [BumpArena.get?] at hGetOrig
                rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hGetOrig; cases hGetOrig
            have hGetOpt : sOpt.arena.get? sl = some objOrig := by
              simp only [BumpArena.get?] at hGetOrig ⊢
              rw [← hSim.arenaPrefix, List.getElem?_take_of_lt hslLt] at hGetOrig
              exact hGetOrig
            have hBaseTFalse : ts.t base = false := by
              by_cases ht : ts.t base = true
              · exact False.elim ((hSim.tNoOuter base hbaseNe ht).2 sl hBase)
              · cases hb : ts.t base with
                | false => rfl
                | true => exact absurd hb ht
            have hValTFalse : ts.t val = false := by
              simp only [checkBaInstr, hBaseTFalse, Bool.not_false, Bool.and_true] at hChk
              cases htv : ts.t val with
              | false => rfl
              | true => simp [htv] at hChk
            have hValNotReg : isRegionArenaPtr mark (sOpt.regs val) = false := by
              cases hp : isRegionArenaPtr mark (sOpt.regs val) with
              | false => rfl
              | true =>
                have ht := hSim.tSound val hp
                rw [hValTFalse] at ht; cases ht
            have hValEq : sOpt.regs val = sOrig.regs val :=
              valSim_eq_of_not_region hRhoGe hValSim hValNotReg
            have hValNoRho : ∀ a', sOrig.regs val = .ptr (.heap a') → rho a' = none :=
              fun a' ha' => valSim_rho_none_of_not_region hRhoGe hValSim hValNotReg ha'
            rw [hBase] at hBaseSim; simp only [valSim] at hBaseSim
            have hOpt : execBaBody sOpt (rewriteBaInstr ts (.storeField base idx val)) =
                { sOpt with arena := sOpt.arena.setSlot sl { objOrig with fields := objOrig.fields.set idx (sOrig.regs val) } } := by
              simp [rewriteBaInstr, execBaBody, stepBaInstr, hSim.faultOpt, hBaseSim,
                hGetOpt, hIdx, hValEq]
            have hSlOrigLt : sl < sOrig.arena.slots.length := hSim.markEq ▸ hslLt
            rw [hOrig, hOpt]
            refine
              { hSim with
                markEq := by simp [BumpArena.setSlot, hSim.markEq]
                arenaLe := by simp [BumpArena.setSlot]; exact hSim.arenaLe
                arenaPrefix := by
                  simp only [BumpArena.setSlot]
                  rw [list_take_set_of_lt sOpt.arena.slots mark sl _ hslLt, hSim.arenaPrefix]
                outerRcZero := fun slot obj hge hget => by
                  have hne : slot ≠ sl := by omega
                  simp only [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_ne (Ne.symm hne)] at hget
                  exact hSim.outerRcZero slot obj hge hget
                rhoBound := fun x slot hrx => by
                  have hb := hSim.rhoBound x slot hrx
                  exact ⟨hb.1, hb.2.1, by simp [BumpArena.setSlot]; exact hb.2.2⟩
                boundedArena := fun slot obj hget v hv => by
                  by_cases heq : slot = sl
                  · subst heq
                    simp only [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_self hSlOrigLt] at hget
                    injection hget with ho; subst ho
                    rcases list_mem_of_mem_set hv with hv' | rfl
                    · exact hSim.boundedArena slot objOrig hGetOrig v hv'
                    · exact hSim.boundedReg val
                  · simp only [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_ne (Ne.symm heq)] at hget
                    exact hSim.boundedArena slot obj hget v hv
                preArenaNoRho := fun slot obj hget v hv a' hva' => by
                  by_cases heq : slot = sl
                  · subst heq
                    simp only [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_self hSlOrigLt] at hget
                    injection hget with ho; subst ho
                    rcases list_mem_of_mem_set hv with hv' | rfl
                    · exact hSim.preArenaNoRho slot objOrig hGetOrig v hv' a' hva'
                    · exact hValNoRho a' hva'
                  · simp only [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_ne (Ne.symm heq)] at hget
                    exact hSim.preArenaNoRho slot obj hget v hv a' hva'
                preArenaNoReg := fun slot obj hget v hv => by
                  by_cases heq : slot = sl
                  · subst heq
                    simp only [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_self hSlOrigLt] at hget
                    injection hget with ho; subst ho
                    rcases list_mem_of_mem_set hv with hv' | rfl
                    · exact hSim.preArenaNoReg slot objOrig hGetOrig v hv'
                    · rw [← hValEq]; exact hValNotReg
                  · simp only [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_ne (Ne.symm heq)] at hget
                    exact hSim.preArenaNoReg slot obj hget v hv
                hSound := fun r slot obj hne hr hge hget hhas => by
                  have hne' : slot ≠ sl := by omega
                  simp only [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_ne (Ne.symm hne')] at hget
                  exact hSim.hSound r slot obj hne hr hge hget hhas
                arenaCellSim := fun x slot hrx => by
                  have hge : mark ≤ slot := (hSim.rhoBound x slot hrx).2.1
                  have hne' : slot ≠ sl := by omega
                  rcases hSim.arenaCellSim x slot hrx with ⟨o1, o2, h1, h2, hfs'⟩
                  exact ⟨o1, o2, h1,
                    by simp [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_ne (Ne.symm hne')]; exact h2,
                    hfs'⟩ }
          · simp [hIdx] at hNf
  | pushElem base val =>
    change ArenaSim mark markReg ts rho _ _
    rcases hWs with ⟨hbaseNe, hvalNe⟩
    have hBaseSim := hSim.regsSim base hbaseNe
    have hValSim := hSim.regsSim val hvalNe
    have hRhoGe : ∀ a sl, rho a = some sl → mark ≤ sl := fun a sl h => (hSim.rhoBound a sl h).2.1
    cases hBase : sOrig.regs base with
    | i64 _ => simp [stepBaInstr, hSim.faultOrig, hBase] at hNf
    | nullPtr => simp [stepBaInstr, hSim.faultOrig, hBase] at hNf
    | ptr loc =>
      cases loc with
      | heap a =>
        simp only [stepBaInstr, hSim.faultOrig, hBase] at hNf
        cases hCell : sOrig.heap.cells a with
        | none => simp [hCell] at hNf
        | some objOrig =>
          simp only [hCell] at hNf
          by_cases hDead : !objOrig.live || objOrig.rc == 0
          · simp [hDead] at hNf
          · have hOrig : stepBaInstr sOrig (.pushElem base val) =
                { sOrig with heap := sOrig.heap.set a (some { objOrig with fields := objOrig.fields ++ [sOrig.regs val] }) } := by
              simp [stepBaInstr, hSim.faultOrig, hBase, hCell, hDead]
            rw [hBase] at hBaseSim; simp only [valSim] at hBaseSim
            cases hRhoA : rho a with
            | none =>
              rw [hRhoA] at hBaseSim
              have hBaseTFalse : ts.t base = false := by
                by_cases ht : ts.t base = true
                · exact False.elim ((hSim.tNoOuter base hbaseNe ht).1 a hBase hRhoA)
                · cases hb : ts.t base with
                  | false => rfl
                  | true => exact absurd hb ht
              have hValTFalse : ts.t val = false := by
                simp only [checkBaInstr, hBaseTFalse, Bool.not_false, Bool.and_true] at hChk
                cases htv : ts.t val with
                | false => rfl
                | true => simp [htv] at hChk
              have hValNotReg : isRegionArenaPtr mark (sOpt.regs val) = false := by
                cases hp : isRegionArenaPtr mark (sOpt.regs val) with
                | false => rfl
                | true =>
                  have ht := hSim.tSound val hp
                  rw [hValTFalse] at ht; cases ht
              have hValEq : sOpt.regs val = sOrig.regs val :=
                valSim_eq_of_not_region hRhoGe hValSim hValNotReg
              have hValNoRho : ∀ a', sOrig.regs val = .ptr (.heap a') → rho a' = none :=
                fun a' ha' => valSim_rho_none_of_not_region hRhoGe hValSim hValNotReg ha'
              have hCellOpt : sOpt.heap.cells a = some objOrig := by
                rw [← hSim.heapPreserved a hRhoA]; exact hCell
              have hOpt : execBaBody sOpt (rewriteBaInstr ts (.pushElem base val)) =
                  { sOpt with heap := sOpt.heap.set a (some { objOrig with fields := objOrig.fields ++ [sOrig.regs val] }) } := by
                simp [rewriteBaInstr, execBaBody, stepBaInstr, hSim.faultOpt, hBaseSim,
                  hCellOpt, hDead, hValEq]
              rw [hOrig, hOpt]
              refine
                { hSim with
                  boundedHeap := fun x o hx => by
                    by_cases hxa : x = a
                    · subst hxa; simp only [GlobalHeap.set, ↓reduceIte] at hx
                      injection hx with ho; subst ho
                      refine ⟨(hSim.boundedHeap x objOrig hCell).1, ?_⟩
                      intro v hv
                      simp only [List.mem_append, List.mem_singleton] at hv
                      rcases hv with hv' | rfl
                      · exact (hSim.boundedHeap x objOrig hCell).2 v hv'
                      · exact hSim.boundedReg val
                    · simp only [GlobalHeap.set, hxa, ↓reduceIte] at hx
                      exact hSim.boundedHeap x o hx
                  heapPreserved := fun x hrx => by
                    by_cases hxa : x = a
                    · subst hxa; simp [GlobalHeap.set]
                    · simp only [GlobalHeap.set, hxa, ↓reduceIte]
                      exact hSim.heapPreserved x hrx
                  heapNoRho := fun x o hrx hx v hv a' hva' => by
                    by_cases hxa : x = a
                    · subst hxa; simp only [GlobalHeap.set, ↓reduceIte] at hx
                      injection hx with ho; subst ho
                      simp only [List.mem_append, List.mem_singleton] at hv
                      rcases hv with hv' | rfl
                      · exact hSim.heapNoRho x objOrig hRhoA hCell v hv' a' hva'
                      · exact hValNoRho a' hva'
                    · simp only [GlobalHeap.set, hxa, ↓reduceIte] at hx
                      exact hSim.heapNoRho x o hrx hx v hv a' hva'
                  heapNoRegion := fun x o hrx hx v hv => by
                    by_cases hxa : x = a
                    · subst hxa; simp only [GlobalHeap.set, ↓reduceIte] at hx
                      injection hx with ho; subst ho
                      simp only [List.mem_append, List.mem_singleton] at hv
                      rcases hv with hv' | rfl
                      · exact hSim.heapNoRegion x objOrig hRhoA hCellOpt v hv'
                      · rw [← hValEq]; exact hValNotReg
                    · simp only [GlobalHeap.set, hxa, ↓reduceIte] at hx
                      exact hSim.heapNoRegion x o hrx hx v hv
                  arenaCellSim := fun x sl hrx => by
                    have hxa : x ≠ a := fun heq => by subst heq; rw [hRhoA] at hrx; cases hrx
                    rcases hSim.arenaCellSim x sl hrx with ⟨o1, o2, h1, h2, hfs⟩
                    exact ⟨o1, o2, by simp [GlobalHeap.set, hxa, h1], h2, hfs⟩ }
            | some slot =>
              rw [hRhoA] at hBaseSim
              rcases hSim.arenaCellSim a slot hRhoA with ⟨o1, objOpt, h1, hGetOpt, hfs⟩
              rw [hCell] at h1; injection h1 with heqO; subst heqO
              have hSlotGe : mark ≤ slot := (hSim.rhoBound a slot hRhoA).2.1
              have hSlotLt : slot < sOpt.arena.slots.length := (hSim.rhoBound a slot hRhoA).2.2
              have hOpt : execBaBody sOpt (rewriteBaInstr ts (.pushElem base val)) =
                  { sOpt with arena := sOpt.arena.setSlot slot { objOpt with fields := objOpt.fields ++ [sOpt.regs val] } } := by
                simp [rewriteBaInstr, execBaBody, stepBaInstr, hSim.faultOpt, hBaseSim, hGetOpt]
              rw [hOrig, hOpt]
              refine
                { hSim with
                  arenaLe := by simp [BumpArena.setSlot]; exact hSim.arenaLe
                  arenaPrefix := by
                    simpa [BumpArena.setSlot] using
                      (list_take_set_of_le sOpt.arena.slots mark slot
                        { objOpt with fields := objOpt.fields ++ [sOpt.regs val] } hSlotGe).trans hSim.arenaPrefix
                  outerRcZero := fun sl obj hge hget => by
                    by_cases hsl : sl = slot
                    · subst hsl; simp only [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_self hSlotLt] at hget
                      injection hget with ho; subst ho
                      exact hSim.outerRcZero sl objOpt hSlotGe hGetOpt
                    · simp only [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_ne (Ne.symm hsl)] at hget
                      exact hSim.outerRcZero sl obj hge hget
                  rhoBound := fun x sl hrx => by
                    have hb := hSim.rhoBound x sl hrx
                    exact ⟨hb.1, hb.2.1, by simp [BumpArena.setSlot]; exact hb.2.2⟩
                  boundedHeap := fun x o hx => by
                    by_cases hxa : x = a
                    · subst hxa; simp only [GlobalHeap.set, ↓reduceIte] at hx
                      injection hx with ho; subst ho
                      refine ⟨(hSim.boundedHeap x objOrig hCell).1, ?_⟩
                      intro v hv
                      simp only [List.mem_append, List.mem_singleton] at hv
                      rcases hv with hv' | rfl
                      · exact (hSim.boundedHeap x objOrig hCell).2 v hv'
                      · exact hSim.boundedReg val
                    · simp only [GlobalHeap.set, hxa, ↓reduceIte] at hx
                      exact hSim.boundedHeap x o hx
                  hSound := fun r sl obj hne hr hge hget hhas => by
                    by_cases hsl : sl = slot
                    · subst hsl
                      simp only [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_self hSlotLt] at hget
                      injection hget with ho; subst ho
                      simp only [hasRegionArenaPtr, List.any_eq_true] at hhas
                      rcases hhas with ⟨v, hv, hptr⟩
                      simp only [List.mem_append, List.mem_singleton] at hv
                      rcases hv with hv' | rfl
                      · exact hSim.hSound r sl objOpt hne hr hge hGetOpt (hasRegionArenaPtr_of_mem hv' hptr)
                      · have hcln' : mark ≤ sl → isRegionArenaPtr mark (sOpt.regs val) = true →
                            ∀ r', sOpt.regs r' = .ptr (.arena sl) → ts.h r' = true := by
                          simpa [StepTaintClean, hBaseSim] using hCln
                        exact hcln' hSlotGe hptr r hr
                    · simp only [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_ne (Ne.symm hsl)] at hget
                      exact hSim.hSound r sl obj hne hr hge hget hhas
                  heapPreserved := fun x hrx => by
                    have hxa : x ≠ a := fun heq => by subst heq; rw [hRhoA] at hrx; cases hrx
                    simp only [GlobalHeap.set, hxa, ↓reduceIte]
                    exact hSim.heapPreserved x hrx
                  heapNoRho := fun x o hrx hx v hv a' hva' => by
                    have hxa : x ≠ a := fun heq => by subst heq; rw [hRhoA] at hrx; cases hrx
                    simp only [GlobalHeap.set, hxa, ↓reduceIte] at hx
                    exact hSim.heapNoRho x o hrx hx v hv a' hva'
                  arenaCellSim := fun x sl hrx => by
                    by_cases hxa : x = a
                    · subst hxa
                      rw [hRhoA] at hrx; injection hrx with hsl; subst hsl
                      refine ⟨{ objOrig with fields := objOrig.fields ++ [sOrig.regs val] },
                              { objOpt with fields := objOpt.fields ++ [sOpt.regs val] },
                              by simp [GlobalHeap.set],
                              by simp [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_self hSlotLt],
                              fieldsSim_append_one hfs hValSim⟩
                    · have hslNe : sl ≠ slot := fun heq => by
                        subst heq; exact hxa (hSim.rhoInj x a sl hrx hRhoA)
                      rcases hSim.arenaCellSim x sl hrx with ⟨o1, o2, h1, h2, hfs'⟩
                      exact ⟨o1, o2, by simp [GlobalHeap.set, hxa, h1],
                        by simp [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_ne (Ne.symm hslNe)]; exact h2,
                        hfs'⟩ }
      | arena sl =>
        simp only [stepBaInstr, hSim.faultOrig, hBase] at hNf
        cases hGetOrig : sOrig.arena.get? sl with
        | none => simp [hGetOrig] at hNf
        | some objOrig =>
          have hOrig : stepBaInstr sOrig (.pushElem base val) =
              { sOrig with arena := sOrig.arena.setSlot sl { objOrig with fields := objOrig.fields ++ [sOrig.regs val] } } := by
            simp [stepBaInstr, hSim.faultOrig, hBase, hGetOrig]
          have hslLt : sl < mark := by
            rw [hSim.markEq]
            by_cases h : sl < sOrig.arena.slots.length
            · exact h
            · simp only [BumpArena.get?] at hGetOrig
              rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hGetOrig; cases hGetOrig
          have hGetOpt : sOpt.arena.get? sl = some objOrig := by
            simp only [BumpArena.get?] at hGetOrig ⊢
            rw [← hSim.arenaPrefix, List.getElem?_take_of_lt hslLt] at hGetOrig
            exact hGetOrig
          have hBaseTFalse : ts.t base = false := by
            by_cases ht : ts.t base = true
            · exact False.elim ((hSim.tNoOuter base hbaseNe ht).2 sl hBase)
            · cases hb : ts.t base with
              | false => rfl
              | true => exact absurd hb ht
          have hValTFalse : ts.t val = false := by
            simp only [checkBaInstr, hBaseTFalse, Bool.not_false, Bool.and_true] at hChk
            cases htv : ts.t val with
            | false => rfl
            | true => simp [htv] at hChk
          have hValNotReg : isRegionArenaPtr mark (sOpt.regs val) = false := by
            cases hp : isRegionArenaPtr mark (sOpt.regs val) with
            | false => rfl
            | true =>
              have ht := hSim.tSound val hp
              rw [hValTFalse] at ht; cases ht
          have hValEq : sOpt.regs val = sOrig.regs val :=
            valSim_eq_of_not_region hRhoGe hValSim hValNotReg
          have hValNoRho : ∀ a', sOrig.regs val = .ptr (.heap a') → rho a' = none :=
            fun a' ha' => valSim_rho_none_of_not_region hRhoGe hValSim hValNotReg ha'
          rw [hBase] at hBaseSim; simp only [valSim] at hBaseSim
          have hOpt : execBaBody sOpt (rewriteBaInstr ts (.pushElem base val)) =
              { sOpt with arena := sOpt.arena.setSlot sl { objOrig with fields := objOrig.fields ++ [sOrig.regs val] } } := by
            simp [rewriteBaInstr, execBaBody, stepBaInstr, hSim.faultOpt, hBaseSim,
              hGetOpt, hValEq]
          have hSlOrigLt : sl < sOrig.arena.slots.length := hSim.markEq ▸ hslLt
          rw [hOrig, hOpt]
          refine
            { hSim with
              markEq := by simp [BumpArena.setSlot, hSim.markEq]
              arenaLe := by simp [BumpArena.setSlot]; exact hSim.arenaLe
              arenaPrefix := by
                simp only [BumpArena.setSlot]
                rw [list_take_set_of_lt sOpt.arena.slots mark sl _ hslLt, hSim.arenaPrefix]
              outerRcZero := fun slot obj hge hget => by
                have hne : slot ≠ sl := by omega
                simp only [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_ne (Ne.symm hne)] at hget
                exact hSim.outerRcZero slot obj hge hget
              rhoBound := fun x slot hrx => by
                have hb := hSim.rhoBound x slot hrx
                exact ⟨hb.1, hb.2.1, by simp [BumpArena.setSlot]; exact hb.2.2⟩
              boundedArena := fun slot obj hget v hv => by
                by_cases heq : slot = sl
                · subst heq
                  simp only [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_self hSlOrigLt] at hget
                  injection hget with ho; subst ho
                  simp only [List.mem_append, List.mem_singleton] at hv
                  rcases hv with hv' | rfl
                  · exact hSim.boundedArena slot objOrig hGetOrig v hv'
                  · exact hSim.boundedReg val
                · simp only [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_ne (Ne.symm heq)] at hget
                  exact hSim.boundedArena slot obj hget v hv
              preArenaNoRho := fun slot obj hget v hv a' hva' => by
                by_cases heq : slot = sl
                · subst heq
                  simp only [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_self hSlOrigLt] at hget
                  injection hget with ho; subst ho
                  simp only [List.mem_append, List.mem_singleton] at hv
                  rcases hv with hv' | rfl
                  · exact hSim.preArenaNoRho slot objOrig hGetOrig v hv' a' hva'
                  · exact hValNoRho a' hva'
                · simp only [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_ne (Ne.symm heq)] at hget
                  exact hSim.preArenaNoRho slot obj hget v hv a' hva'
              preArenaNoReg := fun slot obj hget v hv => by
                by_cases heq : slot = sl
                · subst heq
                  simp only [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_self hSlOrigLt] at hget
                  injection hget with ho; subst ho
                  simp only [List.mem_append, List.mem_singleton] at hv
                  rcases hv with hv' | rfl
                  · exact hSim.preArenaNoReg slot objOrig hGetOrig v hv'
                  · rw [← hValEq]; exact hValNotReg
                · simp only [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_ne (Ne.symm heq)] at hget
                  exact hSim.preArenaNoReg slot obj hget v hv
              hSound := fun r slot obj hne hr hge hget hhas => by
                have hne' : slot ≠ sl := by omega
                simp only [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_ne (Ne.symm hne')] at hget
                exact hSim.hSound r slot obj hne hr hge hget hhas
              arenaCellSim := fun x slot hrx => by
                have hge : mark ≤ slot := (hSim.rhoBound x slot hrx).2.1
                have hne' : slot ≠ sl := by omega
                rcases hSim.arenaCellSim x slot hrx with ⟨o1, o2, h1, h2, hfs'⟩
                exact ⟨o1, o2, h1,
                  by simp [BumpArena.get?, BumpArena.setSlot, List.getElem?_set_ne (Ne.symm hne')]; exact h2,
                  hfs'⟩ }
  | rcDup arg =>
    change ArenaSim mark markReg ts rho _ _
    have hargNe : arg ≠ markReg := hWs
    have hArgSim := hSim.regsSim arg hargNe
    cases hArg : sOrig.regs arg with
    | i64 n =>
      have hOrig : stepBaInstr sOrig (.rcDup arg) = { sOrig with rcOps := sOrig.rcOps + 1 } := by
        simp [stepBaInstr, hSim.faultOrig, hArg]
      rw [hArg] at hArgSim; simp only [valSim] at hArgSim
      cases ht : ts.t arg with
      | true =>
        have hOpt : execBaBody sOpt (rewriteBaInstr ts (.rcDup arg)) = sOpt := by
          simp [rewriteBaInstr, ht, execBaBody]
        rw [hOrig, hOpt]
        exact { hSim with rcSaved := Nat.le_trans hSim.rcSaved (Nat.le_succ _) }
      | false =>
        have hOpt : execBaBody sOpt (rewriteBaInstr ts (.rcDup arg)) = { sOpt with rcOps := sOpt.rcOps + 1 } := by
          simp [rewriteBaInstr, ht, execBaBody, stepBaInstr, hSim.faultOpt, hArgSim]
        rw [hOrig, hOpt]
        exact { hSim with rcSaved := Nat.add_le_add_right hSim.rcSaved 1 }
    | nullPtr =>
      have hOrig : stepBaInstr sOrig (.rcDup arg) = { sOrig with rcOps := sOrig.rcOps + 1 } := by
        simp [stepBaInstr, hSim.faultOrig, hArg]
      rw [hArg] at hArgSim; simp only [valSim] at hArgSim
      cases ht : ts.t arg with
      | true =>
        have hOpt : execBaBody sOpt (rewriteBaInstr ts (.rcDup arg)) = sOpt := by
          simp [rewriteBaInstr, ht, execBaBody]
        rw [hOrig, hOpt]
        exact { hSim with rcSaved := Nat.le_trans hSim.rcSaved (Nat.le_succ _) }
      | false =>
        have hOpt : execBaBody sOpt (rewriteBaInstr ts (.rcDup arg)) = { sOpt with rcOps := sOpt.rcOps + 1 } := by
          simp [rewriteBaInstr, ht, execBaBody, stepBaInstr, hSim.faultOpt, hArgSim]
        rw [hOrig, hOpt]
        exact { hSim with rcSaved := Nat.add_le_add_right hSim.rcSaved 1 }
    | ptr loc =>
      cases loc with
      | heap a =>
        simp only [stepBaInstr, hSim.faultOrig, hArg] at hNf
        cases hCell : sOrig.heap.cells a with
        | none => simp [hCell] at hNf
        | some objOrig =>
          simp only [hCell] at hNf
          by_cases hDead : !objOrig.live || objOrig.rc == 0
          · simp [hDead] at hNf
          · have hOrig : stepBaInstr sOrig (.rcDup arg) =
                { sOrig with heap := sOrig.heap.set a (some { objOrig with rc := objOrig.rc + 1 }),
                             rcOps := sOrig.rcOps + 1 } := by
              simp [stepBaInstr, hSim.faultOrig, hArg, hCell, hDead]
            rw [hArg] at hArgSim; simp only [valSim] at hArgSim
            cases hRhoA : rho a with
            | none =>
              rw [hRhoA] at hArgSim
              have hTFalse : ts.t arg = false := by
                by_cases ht : ts.t arg = true
                · exact False.elim ((hSim.tNoOuter arg hargNe ht).1 a hArg hRhoA)
                · cases hb : ts.t arg with
                  | false => rfl
                  | true => exact absurd hb ht
              have hCellOpt : sOpt.heap.cells a = some objOrig := by
                rw [← hSim.heapPreserved a hRhoA]; exact hCell
              have hOpt : execBaBody sOpt (rewriteBaInstr ts (.rcDup arg)) =
                  { sOpt with heap := sOpt.heap.set a (some { objOrig with rc := objOrig.rc + 1 }),
                              rcOps := sOpt.rcOps + 1 } := by
                simp [rewriteBaInstr, hTFalse, execBaBody, stepBaInstr, hSim.faultOpt,
                  hArgSim, hCellOpt, hDead]
              rw [hOrig, hOpt]
              refine
                { hSim with
                  boundedHeap := fun x o hx => by
                    by_cases hxa : x = a
                    · subst hxa; simp only [GlobalHeap.set, ↓reduceIte] at hx
                      injection hx with ho; subst ho
                      exact hSim.boundedHeap x objOrig hCell
                    · simp only [GlobalHeap.set, hxa, ↓reduceIte] at hx
                      exact hSim.boundedHeap x o hx
                  heapPreserved := fun x hrx => by
                    by_cases hxa : x = a
                    · subst hxa; simp [GlobalHeap.set]
                    · simp only [GlobalHeap.set, hxa, ↓reduceIte]
                      exact hSim.heapPreserved x hrx
                  heapNoRho := fun x o hrx hx v hv a' hva' => by
                    by_cases hxa : x = a
                    · subst hxa; simp only [GlobalHeap.set, ↓reduceIte] at hx
                      injection hx with ho; subst ho
                      exact hSim.heapNoRho x objOrig hRhoA hCell v hv a' hva'
                    · simp only [GlobalHeap.set, hxa, ↓reduceIte] at hx
                      exact hSim.heapNoRho x o hrx hx v hv a' hva'
                  heapNoRegion := fun x o hrx hx v hv => by
                    by_cases hxa : x = a
                    · subst hxa; simp only [GlobalHeap.set, ↓reduceIte] at hx
                      injection hx with ho; subst ho
                      exact hSim.heapNoRegion x objOrig hRhoA hCellOpt v hv
                    · simp only [GlobalHeap.set, hxa, ↓reduceIte] at hx
                      exact hSim.heapNoRegion x o hrx hx v hv
                  arenaCellSim := fun x sl hrx => by
                    have hxa : x ≠ a := fun heq => by subst heq; rw [hRhoA] at hrx; cases hrx
                    rcases hSim.arenaCellSim x sl hrx with ⟨o1, o2, h1, h2, hfs⟩
                    exact ⟨o1, o2, by simp [GlobalHeap.set, hxa, h1], h2, hfs⟩
                  rcSaved := Nat.add_le_add_right hSim.rcSaved 1 }
            | some slot =>
              rw [hRhoA] at hArgSim
              have hSlotGe : mark ≤ slot := (hSim.rhoBound a slot hRhoA).2.1
              have hTTrue : ts.t arg = true :=
                hSim.tSound arg (by rw [hArgSim]; simp [isRegionArenaPtr, hSlotGe])
              have hOpt : execBaBody sOpt (rewriteBaInstr ts (.rcDup arg)) = sOpt := by
                simp [rewriteBaInstr, hTTrue, execBaBody]
              rw [hOrig, hOpt]
              refine
                { hSim with
                  boundedHeap := fun x o hx => by
                    by_cases hxa : x = a
                    · subst hxa; simp only [GlobalHeap.set, ↓reduceIte] at hx
                      injection hx with ho; subst ho
                      exact hSim.boundedHeap x objOrig hCell
                    · simp only [GlobalHeap.set, hxa, ↓reduceIte] at hx
                      exact hSim.boundedHeap x o hx
                  heapPreserved := fun x hrx => by
                    have hxa : x ≠ a := fun heq => by subst heq; rw [hRhoA] at hrx; cases hrx
                    simp only [GlobalHeap.set, hxa, ↓reduceIte]
                    exact hSim.heapPreserved x hrx
                  heapNoRho := fun x o hrx hx v hv a' hva' => by
                    have hxa : x ≠ a := fun heq => by subst heq; rw [hRhoA] at hrx; cases hrx
                    simp only [GlobalHeap.set, hxa, ↓reduceIte] at hx
                    exact hSim.heapNoRho x o hrx hx v hv a' hva'
                  arenaCellSim := fun x sl hrx => by
                    by_cases hxa : x = a
                    · subst hxa
                      rcases hSim.arenaCellSim x sl hrx with ⟨o1, o2, h1, h2, hfs⟩
                      rw [hCell] at h1; injection h1 with heqO; subst heqO
                      exact ⟨{ objOrig with rc := objOrig.rc + 1 }, o2,
                        by simp [GlobalHeap.set], h2, hfs⟩
                    · rcases hSim.arenaCellSim x sl hrx with ⟨o1, o2, h1, h2, hfs⟩
                      exact ⟨o1, o2, by simp [GlobalHeap.set, hxa, h1], h2, hfs⟩
                  rcSaved := Nat.le_trans hSim.rcSaved (Nat.le_succ _) }
      | arena sl =>
        simp only [stepBaInstr, hSim.faultOrig, hArg] at hNf
        cases hGetOrig : sOrig.arena.get? sl with
        | none => simp [hGetOrig] at hNf
        | some objOrig =>
          have hOrig : stepBaInstr sOrig (.rcDup arg) = { sOrig with rcOps := sOrig.rcOps + 1 } := by
            simp [stepBaInstr, hSim.faultOrig, hArg, hGetOrig]
          have hslLt : sl < mark := by
            rw [hSim.markEq]
            by_cases h : sl < sOrig.arena.slots.length
            · exact h
            · simp only [BumpArena.get?] at hGetOrig
              rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hGetOrig; cases hGetOrig
          have hGetOpt : sOpt.arena.get? sl = some objOrig := by
            simp only [BumpArena.get?] at hGetOrig ⊢
            rw [← hSim.arenaPrefix, List.getElem?_take_of_lt hslLt] at hGetOrig
            exact hGetOrig
          rw [hArg] at hArgSim; simp only [valSim] at hArgSim
          cases ht : ts.t arg with
          | true =>
            exact False.elim ((hSim.tNoOuter arg hargNe ht).2 sl hArg)
          | false =>
            have hOpt : execBaBody sOpt (rewriteBaInstr ts (.rcDup arg)) = { sOpt with rcOps := sOpt.rcOps + 1 } := by
              simp [rewriteBaInstr, ht, execBaBody, stepBaInstr, hSim.faultOpt, hArgSim, hGetOpt]
            rw [hOrig, hOpt]
            exact { hSim with rcSaved := Nat.add_le_add_right hSim.rcSaved 1 }
  | rcDrop arg =>
    change ArenaSim mark markReg ts rho _ _
    have hargNe : arg ≠ markReg := hWs
    have hArgSim := hSim.regsSim arg hargNe
    cases hArg : sOrig.regs arg with
    | i64 n =>
      have hOrig : stepBaInstr sOrig (.rcDrop arg) = { sOrig with rcOps := sOrig.rcOps + 1 } := by
        simp [stepBaInstr, hSim.faultOrig, hArg]
      rw [hArg] at hArgSim; simp only [valSim] at hArgSim
      cases ht : ts.t arg with
      | true =>
        have hOpt : execBaBody sOpt (rewriteBaInstr ts (.rcDrop arg)) = sOpt := by
          simp [rewriteBaInstr, ht, execBaBody]
        rw [hOrig, hOpt]
        exact { hSim with rcSaved := Nat.le_trans hSim.rcSaved (Nat.le_succ _) }
      | false =>
        have hOpt : execBaBody sOpt (rewriteBaInstr ts (.rcDrop arg)) = { sOpt with rcOps := sOpt.rcOps + 1 } := by
          simp [rewriteBaInstr, ht, execBaBody, stepBaInstr, hSim.faultOpt, hArgSim]
        rw [hOrig, hOpt]
        exact { hSim with rcSaved := Nat.add_le_add_right hSim.rcSaved 1 }
    | nullPtr =>
      have hOrig : stepBaInstr sOrig (.rcDrop arg) = { sOrig with rcOps := sOrig.rcOps + 1 } := by
        simp [stepBaInstr, hSim.faultOrig, hArg]
      rw [hArg] at hArgSim; simp only [valSim] at hArgSim
      cases ht : ts.t arg with
      | true =>
        have hOpt : execBaBody sOpt (rewriteBaInstr ts (.rcDrop arg)) = sOpt := by
          simp [rewriteBaInstr, ht, execBaBody]
        rw [hOrig, hOpt]
        exact { hSim with rcSaved := Nat.le_trans hSim.rcSaved (Nat.le_succ _) }
      | false =>
        have hOpt : execBaBody sOpt (rewriteBaInstr ts (.rcDrop arg)) = { sOpt with rcOps := sOpt.rcOps + 1 } := by
          simp [rewriteBaInstr, ht, execBaBody, stepBaInstr, hSim.faultOpt, hArgSim]
        rw [hOrig, hOpt]
        exact { hSim with rcSaved := Nat.add_le_add_right hSim.rcSaved 1 }
    | ptr loc =>
      cases loc with
      | heap a =>
        simp only [stepBaInstr, hSim.faultOrig, hArg] at hNf
        cases hCell : sOrig.heap.cells a with
        | none => simp [hCell] at hNf
        | some objOrig =>
          simp only [hCell] at hNf
          by_cases hDead : !objOrig.live || objOrig.rc == 0
          · simp [hDead] at hNf
          · let objNext : BaObj :=
              if objOrig.rc == 1 then { objOrig with rc := 0, live := false }
              else { objOrig with rc := objOrig.rc - 1 }
            have hOrig : stepBaInstr sOrig (.rcDrop arg) =
                { sOrig with heap := sOrig.heap.set a (some objNext),
                             rcOps := sOrig.rcOps + 1 } := by
              by_cases h1 : objOrig.rc == 1
              · simp [stepBaInstr, hSim.faultOrig, hArg, hCell, hDead, objNext, h1]
              · simp [stepBaInstr, hSim.faultOrig, hArg, hCell, hDead, objNext, h1]
            have hNextFields : objNext.fields = objOrig.fields := by
              by_cases h1 : objOrig.rc == 1 <;> simp [objNext, h1]
            rw [hArg] at hArgSim; simp only [valSim] at hArgSim
            cases hRhoA : rho a with
            | none =>
              rw [hRhoA] at hArgSim
              have hTFalse : ts.t arg = false := by
                by_cases ht : ts.t arg = true
                · exact False.elim ((hSim.tNoOuter arg hargNe ht).1 a hArg hRhoA)
                · cases hb : ts.t arg with
                  | false => rfl
                  | true => exact absurd hb ht
              have hCellOpt : sOpt.heap.cells a = some objOrig := by
                rw [← hSim.heapPreserved a hRhoA]; exact hCell
              have hOpt : execBaBody sOpt (rewriteBaInstr ts (.rcDrop arg)) =
                  { sOpt with heap := sOpt.heap.set a (some objNext),
                              rcOps := sOpt.rcOps + 1 } := by
                by_cases h1 : objOrig.rc == 1
                · simp [rewriteBaInstr, hTFalse, execBaBody, stepBaInstr, hSim.faultOpt,
                    hArgSim, hCellOpt, hDead, objNext, h1]
                · simp [rewriteBaInstr, hTFalse, execBaBody, stepBaInstr, hSim.faultOpt,
                    hArgSim, hCellOpt, hDead, objNext, h1]
              rw [hOrig, hOpt]
              refine
                { hSim with
                  boundedHeap := fun x o hx => by
                    by_cases hxa : x = a
                    · subst hxa; simp only [GlobalHeap.set, ↓reduceIte] at hx
                      injection hx with ho; subst ho
                      rw [hNextFields]; exact hSim.boundedHeap x objOrig hCell
                    · simp only [GlobalHeap.set, hxa, ↓reduceIte] at hx
                      exact hSim.boundedHeap x o hx
                  heapPreserved := fun x hrx => by
                    by_cases hxa : x = a
                    · subst hxa; simp [GlobalHeap.set]
                    · simp only [GlobalHeap.set, hxa, ↓reduceIte]
                      exact hSim.heapPreserved x hrx
                  heapNoRho := fun x o hrx hx v hv a' hva' => by
                    by_cases hxa : x = a
                    · subst hxa; simp only [GlobalHeap.set, ↓reduceIte] at hx
                      injection hx with ho; subst ho
                      rw [hNextFields] at hv
                      exact hSim.heapNoRho x objOrig hRhoA hCell v hv a' hva'
                    · simp only [GlobalHeap.set, hxa, ↓reduceIte] at hx
                      exact hSim.heapNoRho x o hrx hx v hv a' hva'
                  heapNoRegion := fun x o hrx hx v hv => by
                    by_cases hxa : x = a
                    · subst hxa; simp only [GlobalHeap.set, ↓reduceIte] at hx
                      injection hx with ho; subst ho
                      rw [hNextFields] at hv
                      exact hSim.heapNoRegion x objOrig hRhoA hCellOpt v hv
                    · simp only [GlobalHeap.set, hxa, ↓reduceIte] at hx
                      exact hSim.heapNoRegion x o hrx hx v hv
                  arenaCellSim := fun x sl hrx => by
                    have hxa : x ≠ a := fun heq => by subst heq; rw [hRhoA] at hrx; cases hrx
                    rcases hSim.arenaCellSim x sl hrx with ⟨o1, o2, h1, h2, hfs⟩
                    exact ⟨o1, o2, by simp [GlobalHeap.set, hxa, h1], h2, hfs⟩
                  rcSaved := Nat.add_le_add_right hSim.rcSaved 1 }
            | some slot =>
              rw [hRhoA] at hArgSim
              have hSlotGe : mark ≤ slot := (hSim.rhoBound a slot hRhoA).2.1
              have hTTrue : ts.t arg = true :=
                hSim.tSound arg (by rw [hArgSim]; simp [isRegionArenaPtr, hSlotGe])
              have hOpt : execBaBody sOpt (rewriteBaInstr ts (.rcDrop arg)) = sOpt := by
                simp [rewriteBaInstr, hTTrue, execBaBody]
              rw [hOrig, hOpt]
              refine
                { hSim with
                  boundedHeap := fun x o hx => by
                    by_cases hxa : x = a
                    · subst hxa; simp only [GlobalHeap.set, ↓reduceIte] at hx
                      injection hx with ho; subst ho
                      rw [hNextFields]; exact hSim.boundedHeap x objOrig hCell
                    · simp only [GlobalHeap.set, hxa, ↓reduceIte] at hx
                      exact hSim.boundedHeap x o hx
                  heapPreserved := fun x hrx => by
                    have hxa : x ≠ a := fun heq => by subst heq; rw [hRhoA] at hrx; cases hrx
                    simp only [GlobalHeap.set, hxa, ↓reduceIte]
                    exact hSim.heapPreserved x hrx
                  heapNoRho := fun x o hrx hx v hv a' hva' => by
                    have hxa : x ≠ a := fun heq => by subst heq; rw [hRhoA] at hrx; cases hrx
                    simp only [GlobalHeap.set, hxa, ↓reduceIte] at hx
                    exact hSim.heapNoRho x o hrx hx v hv a' hva'
                  arenaCellSim := fun x sl hrx => by
                    by_cases hxa : x = a
                    · subst hxa
                      rcases hSim.arenaCellSim x sl hrx with ⟨o1, o2, h1, h2, hfs⟩
                      rw [hCell] at h1; injection h1 with heqO; subst heqO
                      exact ⟨objNext, o2, by simp [GlobalHeap.set], h2, by rw [hNextFields]; exact hfs⟩
                    · rcases hSim.arenaCellSim x sl hrx with ⟨o1, o2, h1, h2, hfs⟩
                      exact ⟨o1, o2, by simp [GlobalHeap.set, hxa, h1], h2, hfs⟩
                  rcSaved := Nat.le_trans hSim.rcSaved (Nat.le_succ _) }
      | arena sl =>
        simp only [stepBaInstr, hSim.faultOrig, hArg] at hNf
        cases hGetOrig : sOrig.arena.get? sl with
        | none => simp [hGetOrig] at hNf
        | some objOrig =>
          have hOrig : stepBaInstr sOrig (.rcDrop arg) = { sOrig with rcOps := sOrig.rcOps + 1 } := by
            simp [stepBaInstr, hSim.faultOrig, hArg, hGetOrig]
          have hslLt : sl < mark := by
            rw [hSim.markEq]
            by_cases h : sl < sOrig.arena.slots.length
            · exact h
            · simp only [BumpArena.get?] at hGetOrig
              rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hGetOrig; cases hGetOrig
          have hGetOpt : sOpt.arena.get? sl = some objOrig := by
            simp only [BumpArena.get?] at hGetOrig ⊢
            rw [← hSim.arenaPrefix, List.getElem?_take_of_lt hslLt] at hGetOrig
            exact hGetOrig
          rw [hArg] at hArgSim; simp only [valSim] at hArgSim
          cases ht : ts.t arg with
          | true =>
            exact False.elim ((hSim.tNoOuter arg hargNe ht).2 sl hArg)
          | false =>
            have hOpt : execBaBody sOpt (rewriteBaInstr ts (.rcDrop arg)) = { sOpt with rcOps := sOpt.rcOps + 1 } := by
              simp [rewriteBaInstr, ht, execBaBody, stepBaInstr, hSim.faultOpt, hArgSim, hGetOpt]
            rw [hOrig, hOpt]
            exact { hSim with rcSaved := Nat.add_le_add_right hSim.rcSaved 1 }
  | globalLoad _ => exact False.elim hWs
  | externalCall _ _ => exact False.elim hWs
  | wipe _ => exact False.elim hWs
  | arenaMark _ => exact False.elim hWs
  | arenaReset _ => exact False.elim hWs

/-- Multi-step bump-arena region simulation over an entire instruction body. -/
theorem execBaBody_arena_sim
    {mark : Nat} {markReg : VReg} {ts : TaintState} {body : List BaInstr}
    {rho : Addr → Option Nat} {sOrig sOpt : BaState}
    (hSim : ArenaSim mark markReg ts rho sOrig sOpt)
    (hFix : TaintPostFixpoint ts body)
    (hChk : ∀ i ∈ body, checkBaInstr false ts i = .eligible)
    (hWs  : ∀ i ∈ body, baInstrWellScoped markReg i)
    (hCln : BodyTaintClean mark ts body sOrig sOpt rho)
    (hNf  : (execBaBody sOrig body).fault = .none) :
    ∃ rho',
      ArenaSim mark markReg ts rho'
        (execBaBody sOrig body)
        (execBaBody sOpt (rewriteBaBody ts body)) := by
  induction body generalizing rho sOrig sOpt with
  | nil => exact ⟨rho, hSim⟩
  | cons ins rest ih =>
    have hNfHead : (stepBaInstr sOrig ins).fault = .none :=
      execBaBody_noFault_head sOrig ins rest hNf
    have hSim1 := stepBaInstr_arena_sim hSim
        (hFix ins (by simp))
        (hChk ins (by simp))
        (hWs ins (by simp))
        hCln.1
        hNfHead
    have hClnRest := hCln.2
    have hExecOpt : execBaBody sOpt (rewriteBaBody ts (ins :: rest)) =
        execBaBody (execBaBody sOpt (rewriteBaInstr ts ins)) (rewriteBaBody ts rest) := by
      simp [rewriteBaBody, execBaBody_append]
    rw [execBaBody_cons, hExecOpt]
    exact ih hSim1
      (fun i hi => hFix i (by simp [hi]))
      (fun i hi => hChk i (by simp [hi]))
      (fun i hi => hWs i (by simp [hi]))
      hClnRest
      (by simpa [execBaBody_cons] using hNf)

/-- Executing `IR_BUMP_ARENA_RESET markReg` at region exit restores the exact pre-region
    arena snapshot, incurs zero outer-RC leaks, preserves the return value `retReg` bit-for-bit,
    preserves every unmigrated global heap cell, and saves both RC ops and heap allocations. -/
theorem arenaReset_preserves_semantics
    {mark : Nat} {markReg retReg : VReg} {ts : TaintState} {rho : Addr → Option Nat}
    {sOrig sOpt : BaState}
    (hSim : ArenaSim mark markReg ts rho sOrig sOpt)
    (hRetNe : retReg ≠ markReg)
    (hRetNotT : ts.t retReg = false) :
    let sOptFinal := stepBaInstr sOpt (.arenaReset markReg)
    sOptFinal.fault = .none ∧
    sOptFinal.arena = sOrig.arena ∧
    sOptFinal.regs retReg = sOrig.regs retReg ∧
    isRegionArenaPtr mark (sOptFinal.regs retReg) = false ∧
    (∀ a, rho a = none → sOptFinal.heap.cells a = sOrig.heap.cells a) ∧
    sOptFinal.outerRcLeaks = sOrig.outerRcLeaks ∧
    sOptFinal.rcOps ≤ sOrig.rcOps ∧
    sOptFinal.heapAllocs ≤ sOrig.heapAllocs := by
  have hStep : stepBaInstr sOpt (.arenaReset markReg) =
      { sOpt with
        arena := sOpt.arena.reset mark
        outerRcLeaks := sOpt.outerRcLeaks + countOuterRcLeaks (sOpt.arena.slots.drop mark) } := by
    simp [stepBaInstr, hSim.faultOpt, hSim.markVal, BaVal.asInt]
  have hDroppedZero : countOuterRcLeaks (sOpt.arena.slots.drop mark) = 0 := by
    apply countOuterRcLeaks_zero_of_all_zero
    intro o ho
    rw [List.mem_iff_getElem?] at ho
    rcases ho with ⟨k, hk⟩
    rw [List.getElem?_drop] at hk
    exact hSim.outerRcZero (mark + k) o (Nat.le_add_right mark k) hk
  have hRetNotReg : isRegionArenaPtr mark (sOpt.regs retReg) = false := by
    cases hp : isRegionArenaPtr mark (sOpt.regs retReg) with
    | false => rfl
    | true =>
      have ht := hSim.tSound retReg hp
      rw [hRetNotT] at ht; cases ht
  have hRetEq : sOpt.regs retReg = sOrig.regs retReg :=
    valSim_eq_of_not_region (fun a sl h => (hSim.rhoBound a sl h).2.1)
      (hSim.regsSim retReg hRetNe) hRetNotReg
  dsimp only
  rw [hStep, hDroppedZero]
  refine ⟨hSim.faultOpt, ?_, hRetEq, hRetNotReg, ?_, ?_, hSim.rcSaved, hSim.heapAllocSaved⟩
  · cases ha : sOrig.arena with
    | mk slots =>
      simp only [BumpArena.reset]
      congr 1
      have hp := hSim.arenaPrefix
      rw [ha] at hp
      exact hp
  · intro a hnone
    exact (hSim.heapPreserved a hnone).symm
  · simp [hSim.leaksEq]

/-- Helper: `checkBaRegion false ts body retReg = .eligible` implies every instruction in `body`
    is `.eligible` and `retReg` is neither `t`-tainted nor `h`-tainted. -/
theorem checkBaRegion_eligible_elim {ts : TaintState} {body : List BaInstr} {retReg : VReg}
    (h : checkBaRegion false ts body retReg = .eligible) :
    ts.t retReg = false ∧ ts.h retReg = false ∧ ∀ i ∈ body, checkBaInstr false ts i = .eligible := by
  simp only [checkBaRegion, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hret : (ts.t retReg || ts.h retReg) = true
  · simp [hret] at h
  · simp only [hret] at h
    have hretF : (ts.t retReg || ts.h retReg) = false := by
      cases hb : (ts.t retReg || ts.h retReg) with
      | false => rfl
      | true => exact absurd hb hret
    have htF : ts.t retReg = false := by
      cases ht : ts.t retReg <;> simp [ht] at hretF ⊢
    have hhF : ts.h retReg = false := by
      cases hh : ts.h retReg <;> simp [hh] at hretF ⊢
    refine ⟨htF, hhF, ?_⟩
    cases hfind : body.find? (fun i => checkBaInstr false ts i != .eligible) with
    | some bad =>
      rw [hfind] at h
      have hbad := List.find?_some hfind
      simp only [bne_iff_ne, ne_eq] at hbad
      exact absurd h hbad
    | none =>
      intro i hi
      have hno := List.find?_eq_none.mp hfind i hi
      by_cases heq : checkBaInstr false ts i = .eligible
      · exact heq
      · simp [heq] at hno

/-- Master Bump-Arena Region Soundness Theorem (`ir_opt_bump_arena.zed`):
    Executing `optimizeBumpArenaRegion false ts markReg retReg body` on an eligible SESE region
    produces:
    1. Zero faults (`fault = .none`),
    2. Bit-identical return value in `retReg` (guaranteed free of region-arena pointers),
    3. Exact arena restoration (`arena = sOrig.arena`, zero leaked arena slots),
    4. Exact preservation of every pre-existing / unmigrated global heap cell,
    5. Zero outer-RC leaks (`outerRcLeaks = sOrig.outerRcLeaks`),
    6. Monotonically fewer or equal RC ops and global heap allocations. -/
theorem bump_arena_region_sound
    (ts : TaintState) (markReg retReg : VReg) (body : List BaInstr) (s0 : BaState)
    (hElig : checkBaRegion false ts body retReg = .eligible)
    (hFix  : TaintPostFixpoint ts body)
    (hRetNe : retReg ≠ markReg)
    (hWs   : ∀ i ∈ body, baInstrWellScoped markReg i)
    (hf0   : s0.fault = .none)
    (hBReg : ∀ r, ValAddrLt s0.heap.nextAddr (s0.regs r))
    (hBHeap : ∀ a obj, s0.heap.cells a = some obj →
      a < s0.heap.nextAddr ∧ ∀ v ∈ obj.fields, ValAddrLt s0.heap.nextAddr v)
    (hBArena : ∀ slot obj, s0.arena.get? slot = some obj →
      ∀ v ∈ obj.fields, ValAddrLt s0.heap.nextAddr v)
    (hNoRegReg : ∀ r, r ≠ markReg → isRegionArenaPtr s0.arena.slots.length (s0.regs r) = false)
    (hNoRegHeap : ∀ a obj, s0.heap.cells a = some obj →
      ∀ v ∈ obj.fields, isRegionArenaPtr s0.arena.slots.length v = false)
    (hNoRegArena : ∀ slot obj, s0.arena.get? slot = some obj →
      ∀ v ∈ obj.fields, isRegionArenaPtr s0.arena.slots.length v = false)
    (hTNoOuter : ∀ r, r ≠ markReg → ts.t r = true →
      (∀ a, s0.regs r = .ptr (.heap a) → False) ∧ (∀ sl, s0.regs r = .ptr (.arena sl) → False))
    (hCln  : BodyTaintClean s0.arena.slots.length ts body s0
               (stepBaInstr s0 (.arenaMark markReg)) (fun _ => none))
    (hNf   : (execBaBody s0 body).fault = .none) :
    let sOrig := execBaBody s0 body
    let sOpt  := execBaBody s0 (optimizeBumpArenaRegion false ts markReg retReg body)
    ∃ rho : Addr → Option Nat,
      sOpt.fault = .none ∧
      sOpt.arena = sOrig.arena ∧
      sOpt.regs retReg = sOrig.regs retReg ∧
      isRegionArenaPtr s0.arena.slots.length (sOpt.regs retReg) = false ∧
      (∀ a, rho a = none → sOpt.heap.cells a = sOrig.heap.cells a) ∧
      sOpt.outerRcLeaks = sOrig.outerRcLeaks ∧
      sOpt.rcOps ≤ sOrig.rcOps ∧
      sOpt.heapAllocs ≤ sOrig.heapAllocs := by
  rcases checkBaRegion_eligible_elim hElig with ⟨hRetNotT, _, hChkAll⟩
  have hSim0 := arenaMark_establishes_sim s0 markReg ts hf0 hBReg hBHeap hBArena
    hNoRegReg hNoRegHeap hNoRegArena hTNoOuter
  rcases execBaBody_arena_sim hSim0 hFix hChkAll hWs hCln hNf with ⟨rho, hSimEnd⟩
  have hOptEq : execBaBody s0 (optimizeBumpArenaRegion false ts markReg retReg body) =
      stepBaInstr (execBaBody (stepBaInstr s0 (.arenaMark markReg)) (rewriteBaBody ts body))
        (.arenaReset markReg) := by
    simp [optimizeBumpArenaRegion, hElig, execBaBody_append, execBaBody_cons, execBaBody_nil]
  refine ⟨rho, ?_⟩
  rw [hOptEq]
  exact arenaReset_preserves_semantics hSimEnd hRetNe hRetNotT

-- ----------------------------------------------------------------------------
-- 5.1 Loop-Local Bump-Arena O(1) Memory Bound over Arbitrary N Iterations
-- ----------------------------------------------------------------------------

/-- A well-scoped unoptimized instruction never grows or shrinks `arena.slots.length`,
    and never increases `outerRcLeaks`. -/
theorem stepBaInstr_orig_arena_len_and_leaks {markReg : VReg} {ins : BaInstr}
    (hWs : baInstrWellScoped markReg ins) (s : BaState) :
    (stepBaInstr s ins).arena.slots.length = s.arena.slots.length ∧
    (stepBaInstr s ins).outerRcLeaks = s.outerRcLeaks := by
  by_cases hf : s.fault ≠ .none
  · rw [stepBaInstr_fault_sticky s ins hf]; exact ⟨rfl, rfl⟩
  · have hf0 : s.fault = .none := by
      cases h : s.fault <;> simp [h] at hf ⊢
    cases ins with
    | constI64 _ _ => simp [stepBaInstr, hf0]
    | addI64 _ _ _ => simp [stepBaInstr, hf0]
    | selectVal _ _ _ _ => simp [stepBaInstr, hf0]
    | allocBox _ _ _ inA =>
      rcases hWs with ⟨_, _, hinA⟩; subst hinA
      simp [stepBaInstr, hf0]
    | allocPair _ _ _ inA =>
      rcases hWs with ⟨_, _, _, hinA⟩; subst hinA
      simp [stepBaInstr, hf0]
    | loadField _ base idx =>
      simp only [stepBaInstr, hf0]
      cases s.regs base with
      | i64 _ => simp
      | nullPtr => simp
      | ptr loc =>
        cases loc with
        | heap a =>
          cases hcell : s.heap.cells a with
          | none => simp [hcell]
          | some o =>
            simp only [hcell]
            by_cases hd : !o.live || o.rc == 0
            · simp [hd]
            · simp only [hd, Bool.false_eq_true, ↓reduceIte]
              cases o.fields[idx]? <;> simp
        | arena sl =>
          cases hget : s.arena.get? sl with
          | none => simp [hget]
          | some o =>
            simp only [hget]
            cases o.fields[idx]? <;> simp
    | storeField base idx _ =>
      simp only [stepBaInstr, hf0]
      cases s.regs base with
      | i64 _ => simp
      | nullPtr => simp
      | ptr loc =>
        cases loc with
        | heap a =>
          cases hcell : s.heap.cells a with
          | none => simp [hcell]
          | some o =>
            simp only [hcell]
            by_cases hd : !o.live || o.rc == 0
            · simp [hd]
            · by_cases hi : idx < o.fields.length <;> simp [hd, hi]
        | arena sl =>
          cases hget : s.arena.get? sl with
          | none => simp [hget]
          | some o =>
            simp only [hget]
            by_cases hi : idx < o.fields.length <;> simp [hi, BumpArena.setSlot]
    | pushElem base _ =>
      simp only [stepBaInstr, hf0]
      cases s.regs base with
      | i64 _ => simp
      | nullPtr => simp
      | ptr loc =>
        cases loc with
        | heap a =>
          cases hcell : s.heap.cells a with
          | none => simp [hcell]
          | some o =>
            simp only [hcell]
            by_cases hd : !o.live || o.rc == 0 <;> simp [hd]
        | arena sl =>
          cases hget : s.arena.get? sl with
          | none => simp [hget]
          | some o => simp [hget, BumpArena.setSlot]
    | rcDup arg =>
      simp only [stepBaInstr, hf0]
      cases s.regs arg with
      | i64 _ => simp
      | nullPtr => simp
      | ptr loc =>
        cases loc with
        | heap a =>
          cases hcell : s.heap.cells a with
          | none => simp [hcell]
          | some o =>
            simp only [hcell]
            by_cases hd : !o.live || o.rc == 0 <;> simp [hd]
        | arena sl =>
          cases hget : s.arena.get? sl <;> simp [hget]
    | rcDrop arg =>
      simp only [stepBaInstr, hf0]
      cases s.regs arg with
      | i64 _ => simp
      | nullPtr => simp
      | ptr loc =>
        cases loc with
        | heap a =>
          cases hcell : s.heap.cells a with
          | none => simp [hcell]
          | some o =>
            simp only [hcell]
            by_cases hd : !o.live || o.rc == 0
            · simp [hd]
            · by_cases h1 : o.rc == 1 <;> simp [hd, h1]
        | arena sl =>
          cases hget : s.arena.get? sl <;> simp [hget]
    | globalLoad _ => exact False.elim hWs
    | externalCall _ _ => exact False.elim hWs
    | wipe _ => exact False.elim hWs
    | arenaMark _ => exact False.elim hWs
    | arenaReset _ => exact False.elim hWs

theorem execBaBody_orig_arena_len_and_leaks {markReg : VReg} {body : List BaInstr}
    (hWs : ∀ i ∈ body, baInstrWellScoped markReg i) (s : BaState) :
    (execBaBody s body).arena.slots.length = s.arena.slots.length ∧
    (execBaBody s body).outerRcLeaks = s.outerRcLeaks := by
  induction body generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons ins rest ih =>
    have h1 := stepBaInstr_orig_arena_len_and_leaks (hWs ins (by simp)) s
    have h2 := ih (fun i hi => hWs i (by simp [hi])) (stepBaInstr s ins)
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- Execute a loop body `n` times starting from state `s`. -/
def execLoopN (body : List BaInstr) : Nat → BaState → BaState
  | 0,     s => s
  | n + 1, s => execLoopN body n (execBaBody s body)

/-- Per-iteration entry preconditions for a loop-local bump-arena region. -/
structure LoopIterReady (ts : TaintState) (markReg : VReg) (body : List BaInstr)
    (s : BaState) : Prop where
  faultNone    : s.fault = .none
  bodyNoFault  : (execBaBody s body).fault = .none
  boundedReg   : ∀ r, ValAddrLt s.heap.nextAddr (s.regs r)
  boundedHeap  : ∀ a obj, s.heap.cells a = some obj →
                   a < s.heap.nextAddr ∧ ∀ v ∈ obj.fields, ValAddrLt s.heap.nextAddr v
  boundedArena : ∀ slot obj, s.arena.get? slot = some obj →
                   ∀ v ∈ obj.fields, ValAddrLt s.heap.nextAddr v
  noRegReg     : ∀ r, r ≠ markReg → isRegionArenaPtr s.arena.slots.length (s.regs r) = false
  noRegHeap    : ∀ a obj, s.heap.cells a = some obj →
                   ∀ v ∈ obj.fields, isRegionArenaPtr s.arena.slots.length v = false
  noRegArena   : ∀ slot obj, s.arena.get? slot = some obj →
                   ∀ v ∈ obj.fields, isRegionArenaPtr s.arena.slots.length v = false
  tNoOuter     : ∀ r, r ≠ markReg → ts.t r = true →
                   (∀ a, s.regs r = .ptr (.heap a) → False) ∧
                   (∀ sl, s.regs r = .ptr (.arena sl) → False)
  bodyClean    : BodyTaintClean s.arena.slots.length ts body s
                   (stepBaInstr s (.arenaMark markReg)) (fun _ => none)

/-- Loop-Local Bump-Arena O(1) Bounded-Memory & Zero-Leak Soundness Theorem:
    For ANY number of iterations `N : Nat`, executing the bump-arena-optimized loop body
    `N` times maintains:
    1. Zero faults (`fault = .none`),
    2. Exact O(1) bounded arena size at every iteration boundary
       (`(execLoopN optBody N s0).arena.slots.length = s0.arena.slots.length`),
    3. Zero accumulated outer-RC leaks across all `N` iterations
       (`(execLoopN optBody N s0).outerRcLeaks = s0.outerRcLeaks`). -/
theorem loop_local_bump_arena_sound
    (ts : TaintState) (markReg retReg : VReg) (body : List BaInstr)
    (hElig  : checkBaRegion false ts body retReg = .eligible)
    (hFix   : TaintPostFixpoint ts body)
    (hRetNe : retReg ≠ markReg)
    (hWs    : ∀ i ∈ body, baInstrWellScoped markReg i)
    (N : Nat) (s0 : BaState)
    (hReady : ∀ k < N,
      LoopIterReady ts markReg body
        (execLoopN (optimizeBumpArenaRegion false ts markReg retReg body) k s0)) :
    let optBody := optimizeBumpArenaRegion false ts markReg retReg body
    let sFinal  := execLoopN optBody N s0
    (N > 0 → sFinal.fault = .none) ∧
    sFinal.arena.slots.length = s0.arena.slots.length ∧
    sFinal.outerRcLeaks = s0.outerRcLeaks := by
  induction N generalizing s0 with
  | zero =>
    exact ⟨fun h => False.elim (Nat.lt_irrefl 0 h), rfl, rfl⟩
  | succ n ih =>
    have h0 : LoopIterReady ts markReg body s0 := hReady 0 (Nat.zero_lt_succ n)
    rcases bump_arena_region_sound ts markReg retReg body s0
      hElig hFix hRetNe hWs
      h0.faultNone h0.boundedReg h0.boundedHeap h0.boundedArena
      h0.noRegReg h0.noRegHeap h0.noRegArena h0.tNoOuter h0.bodyClean h0.bodyNoFault with
      ⟨_, hFault1, hArena1, _, _, _, hLeaks1, _, _⟩
    have hOrig1 := execBaBody_orig_arena_len_and_leaks hWs s0
    have hLen1 : (execBaBody s0 (optimizeBumpArenaRegion false ts markReg retReg body)).arena.slots.length =
        s0.arena.slots.length := by
      rw [hArena1]; exact hOrig1.1
    have hLk1 : (execBaBody s0 (optimizeBumpArenaRegion false ts markReg retReg body)).outerRcLeaks =
        s0.outerRcLeaks := by
      rw [hLeaks1]; exact hOrig1.2
    let s1 := execBaBody s0 (optimizeBumpArenaRegion false ts markReg retReg body)
    have hReadyRest : ∀ k < n,
        LoopIterReady ts markReg body
          (execLoopN (optimizeBumpArenaRegion false ts markReg retReg body) k s1) := by
      intro k hk
      simpa [execLoopN, s1] using hReady (k + 1) (Nat.succ_lt_succ hk)
    rcases ih s1 hReadyRest with ⟨hFRec, hLenRec, hLkRec⟩
    refine ⟨?_, ?_, ?_⟩
    · intro _
      cases n with
      | zero => exact hFault1
      | succ n' => exact hFRec (Nat.zero_lt_succ n')
    · exact hLenRec.trans hLen1
    · exact hLkRec.trans hLk1


-- ============================================================================
-- PART 6: COMBINED PIPELINE SOUNDNESS & 10 CONSTRUCTIVE NEGATIVE CONTROLS
-- ============================================================================

/-- Combined Pipeline Soundness Theorem:
    Applying `optimizeBorrowSliceWindow` to an eligible borrowed-slice window AND
    `optimizeBumpArenaRegion` to an eligible SESE bump-arena region preserves bit-identical
    results on both subsystems, zero faults, zero outer-RC leaks, exact arena restoration,
    and monotonically reduced allocations and Perceus RC operations. -/
theorem borrow_slice_and_bump_arena_pipeline_sound
    -- Borrowed-slice subsystem inputs
    (sS : SliceState) (base parentReg sliceReg loReg hiReg retRegS : VReg)
    (parentAddr : Addr) (kind : SliceKind) (obj : BufObj) (bodyS : List SliceInstr)
    (hfS : sS.fault = .none)
    (hpS : parentReg < base) (hloS : loReg < base) (hhiS : hiReg < base)
    (hretS : retRegS < base ∧ retRegS ≠ sliceReg)
    (hnePS : parentReg ≠ sliceReg)
    (hregP : sS.regs parentReg = .bufPtr parentAddr)
    (hloInt : ∃ n, sS.regs loReg = .i64 n) (hhiInt : ∃ m, sS.regs hiReg = .i64 m)
    (hcellP : sS.heap.cells parentAddr = some obj)
    (hlive : obj.live = true) (hrc : obj.rc > 0) (hkind : obj.kind = kind)
    (hfresh : sS.heap.cells sS.heap.nextAddr = none) (hpaNe : parentAddr ≠ sS.heap.nextAddr)
    (hnoAliasInit : ∀ r, r < base → r ≠ sliceReg → sS.regs r ≠ .bufPtr sS.heap.nextAddr)
    (hallS : ∀ ins ∈ bodyS, isSafeLive sliceReg ins = true ∧
                            classifyUse sliceReg ins ≠ .escape ∧
                            instrWellScoped base parentReg sliceReg ins)
    (hnfS : (execSliceBody sS (.makeSlice sliceReg parentReg loReg hiReg kind false :: bodyS)).fault = .none)
    (harrB : ∀ pre dst idx suf, bodyS = pre ++ [.bufGetUnchk dst sliceReg idx .arr] ++ suf →
      let sMid := execSliceBody (stepSliceInstr sS (.makeSlice sliceReg parentReg loReg hiReg kind false)) pre
      0 ≤ (sMid.regs idx).asInt ∧ (sMid.regs idx).asInt < sliceLen obj.elems.length (sS.regs loReg).asInt (sS.regs hiReg).asInt)
    -- Bump-arena subsystem inputs
    (ts : TaintState) (markReg retRegB : VReg) (bodyB : List BaInstr) (sB : BaState)
    (hEligB : checkBaRegion false ts bodyB retRegB = .eligible)
    (hFixB  : TaintPostFixpoint ts bodyB)
    (hRetNeB : retRegB ≠ markReg)
    (hWsB   : ∀ i ∈ bodyB, baInstrWellScoped markReg i)
    (hfB    : sB.fault = .none)
    (hBReg  : ∀ r, ValAddrLt sB.heap.nextAddr (sB.regs r))
    (hBHeap : ∀ a o, sB.heap.cells a = some o →
      a < sB.heap.nextAddr ∧ ∀ v ∈ o.fields, ValAddrLt sB.heap.nextAddr v)
    (hBArena : ∀ sl o, sB.arena.get? sl = some o →
      ∀ v ∈ o.fields, ValAddrLt sB.heap.nextAddr v)
    (hNoRegReg : ∀ r, r ≠ markReg → isRegionArenaPtr sB.arena.slots.length (sB.regs r) = false)
    (hNoRegHeap : ∀ a o, sB.heap.cells a = some o →
      ∀ v ∈ o.fields, isRegionArenaPtr sB.arena.slots.length v = false)
    (hNoRegArena : ∀ sl o, sB.arena.get? sl = some o →
      ∀ v ∈ o.fields, isRegionArenaPtr sB.arena.slots.length v = false)
    (hTNoOuter : ∀ r, r ≠ markReg → ts.t r = true →
      (∀ a, sB.regs r = .ptr (.heap a) → False) ∧ (∀ sl, sB.regs r = .ptr (.arena sl) → False))
    (hClnB  : BodyTaintClean sB.arena.slots.length ts bodyB sB
                (stepBaInstr sB (.arenaMark markReg)) (fun _ => none))
    (hNfB   : (execBaBody sB bodyB).fault = .none) :
    let sSOrig := execSliceBody sS (.makeSlice sliceReg parentReg loReg hiReg kind false :: bodyS)
    let sSOpt  := execSliceBody sS (optimizeBorrowSliceWindow false false base parentReg sliceReg loReg hiReg kind bodyS)
    let sBOrig := execBaBody sB bodyB
    let sBOpt  := execBaBody sB (optimizeBumpArenaRegion false ts markReg retRegB bodyB)
    (sSOpt.fault = .none ∧
     sSOrig.regs retRegS = sSOpt.regs retRegS ∧
     sSOrig.allocCount = sSOpt.allocCount + 1 ∧
     sSOpt.rcOps ≤ sSOrig.rcOps) ∧
    (sBOpt.fault = .none ∧
     sBOpt.arena = sBOrig.arena ∧
     sBOpt.regs retRegB = sBOrig.regs retRegB ∧
     sBOpt.outerRcLeaks = sBOrig.outerRcLeaks ∧
     sBOpt.rcOps ≤ sBOrig.rcOps ∧
     sBOpt.heapAllocs ≤ sBOrig.heapAllocs) := by
  have hS := borrow_slice_window_sound sS base parentReg sliceReg loReg hiReg retRegS
    parentAddr kind obj bodyS hfS hpS hloS hhiS hretS hnePS hregP hloInt hhiInt
    hcellP hlive hrc hkind hfresh hpaNe hnoAliasInit hallS hnfS harrB
  rcases bump_arena_region_sound ts markReg retRegB bodyB sB hEligB hFixB hRetNeB hWsB
    hfB hBReg hBHeap hBArena hNoRegReg hNoRegHeap hNoRegArena hTNoOuter hClnB hNfB with
    ⟨_, hfOptB, hArB, hRetB, _, _, hLkB, hRcB, hAlB⟩
  exact ⟨⟨hS.1, hS.2.1, hS.2.2.2.1, hS.2.2.2.2⟩,
         ⟨hfOptB, hArB, hRetB, hLkB, hRcB, hAlB⟩⟩

/-- Combined `@cryptosafe` identity theorem: both passes are exact no-ops on `@cryptosafe` functions. -/
theorem pipeline_cryptosafe_preserves_both
    (secret : Bool) (base parentReg sliceReg loReg hiReg : VReg) (kind : SliceKind)
    (bodyS : List SliceInstr) (ts : TaintState) (markReg retReg : VReg) (bodyB : List BaInstr) :
    optimizeBorrowSliceWindow true secret base parentReg sliceReg loReg hiReg kind bodyS =
      .makeSlice sliceReg parentReg loReg hiReg kind secret :: bodyS ∧
    optimizeBumpArenaRegion true ts markReg retReg bodyB = bodyB :=
  ⟨optimizeBorrowSliceWindow_cryptosafe_id secret base parentReg sliceReg loReg hiReg kind bodyS,
   optimizeBumpArenaRegion_cryptosafe_id ts markReg retReg bodyB⟩

-- ----------------------------------------------------------------------------
-- 6.1 Constructive Negative-Control Counterexamples (10 Strict Necessity Proofs)
-- ----------------------------------------------------------------------------

/-- Helper initial state for borrowed-slice negative controls:
    parent buffer at addr 0 = `[10, 20, 30, 40]` (`rc = 1, live = true`),
    `reg 0 = bufPtr 0` (parent), `reg 1 = i64 1` (lo), `reg 2 = i64 3` (hi),
    `reg 3 = i64 0` (slice slot), `reg 4 = i64 0` (idx), `reg 5 = i64 99` (newVal). -/
def ncSliceState (k : SliceKind) : SliceState :=
  { regs := fun r =>
      match r with
      | 0 => .bufPtr 0
      | 1 => .i64 1
      | 2 => .i64 3
      | 4 => .i64 0
      | 5 => .i64 99
      | _ => .i64 0
    heap :=
      { cells := fun a => if a = 0 then some { kind := k, elems := [10, 20, 30, 40], rc := 1, live := true } else none
        nextAddr := 1 }
    fault := .none
    rcOps := 0
    allocCount := 0 }

/-- NEGATIVE CONTROL 1 (Borrowed Slice Return Escape):
    If `sliceReg = 3` escapes (is returned directly), rewriting `makeSlice` to `emitViewInstrs`
    leaves `reg 3 = i64 0` instead of `bufPtr 1`, breaking return-value equivalence.
    Proves the non-escape guard (`classifyUse ≠ .escape` and `retReg ≠ sliceReg`) is strictly necessary. -/
theorem neg_ctrl_borrow_slice_return_escape :
    ¬ (let s0 := ncSliceState .bytes
       let orig := [.makeSlice 3 0 1 2 .bytes false]
       let unguardedOpt := emitViewInstrs 10 0 1 2 .bytes
       (execSliceBody s0 orig).regs 3 = (execSliceBody s0 unguardedOpt).regs 3) := by
  decide

/-- NEGATIVE CONTROL 2 (Borrowed Slice Parent Mutated During Live Range):
    If parent buffer `0` is mutated via `bufMutSet 0 1 5` (setting element `1` from `20` to `99`)
    while the slice `[1..3]` is still read, the original owned copy reads `20` whereas the
    unguarded borrowed view reads `99`. Proves `isSafeLive` parent-immutability is strictly necessary. -/
theorem neg_ctrl_borrow_slice_parent_mutated :
    ¬ (let s0 := ncSliceState .arr
       let s0' := { s0 with regs := regSet s0.regs 4 (.i64 1) }
       -- Mutate parent[1] := 99, then read slice[0] (which maps to parent[1])
       let body2 := [.bufMutSet 0 4 5, .constI64 7 0, .bufGetUnchk 6 3 7 .arr]
       let orig2 := .makeSlice 3 0 1 2 .arr false :: body2
       let opt2  := emitViewInstrs 10 0 1 2 .arr ++ rewriteSliceBody 10 0 3 .arr body2
       (execSliceBody s0' orig2).regs 6 = (execSliceBody s0' opt2).regs 6) := by
  decide

/-- NEGATIVE CONTROL 3 (Borrowed Slice Parent Dropped While View Alive):
    If parent buffer `0` is dropped (`rcDrop 0`) before the slice is read, the original owned
    slice read succeeds (`.none`), whereas the unguarded borrowed view faults with `.useAfterFree`.
    Proves parent-liveness domination (`isSafeLive`) is strictly necessary. -/
theorem neg_ctrl_borrow_slice_parent_dropped :
    ¬ (let s0 := ncSliceState .bytes
       let body := [.rcDrop 0, .bufGetUnchk 6 3 4 .bytes]
       let orig := .makeSlice 3 0 1 2 .bytes false :: body
       let unguardedOpt := emitViewInstrs 10 0 1 2 .bytes ++ rewriteSliceBody 10 0 3 .bytes body
       (execSliceBody s0 orig).fault = (execSliceBody s0 unguardedOpt).fault) := by
  decide

/-- NEGATIVE CONTROL 4 (Borrowed Slice Unchecked Bytes Read Without Clamping):
    If `bufGetUnchk` on `.bytes` is naively lowered to `parent[idx + lo]` without clamping
    against `viewLen`, reading `idx = 2` on slice `[1..3]` (length 2) reads `parent[3] = 40`
    instead of `0` (the out-of-bounds default on the original length-2 slice).
    Proves the `adjUnchkIdx` bounds/clamping guard in `rewriteSliceInstr` is strictly necessary. -/
theorem neg_ctrl_borrow_slice_bytes_unchk_no_clamp :
    ¬ (let s0 := { ncSliceState .bytes with regs := regSet (ncSliceState .bytes).regs 4 (.i64 2) }
       let orig := [.makeSlice 3 0 1 2 .bytes false, .bufGetUnchk 6 3 4 .bytes]
       -- Naive unclamped lowering: adj = idx + lo (reg 1), then bufGetUnchk 6 0 adj .bytes
       let naiveOpt := emitViewInstrs 10 0 1 2 .bytes ++
         [.addI64 14 4 1, .bufGetUnchk 6 0 14 .bytes]
       (execSliceBody s0 orig).regs 6 = (execSliceBody s0 naiveOpt).regs 6) := by
  decide

/-- NEGATIVE CONTROL 5 (Borrowed Slice `@cryptosafe` & `secret` Bypass Enforcement):
    On a `@cryptosafe` function or a `secret = true` slice, `optimizeBorrowSliceWindow`
    MUST leave the original `makeSlice` untouched and MUST NOT emit `emitViewInstrs`. -/
theorem neg_ctrl_borrow_slice_cryptosafe_and_secret_bypass :
    let body := [.bufLen 6 3 .bytes]
    optimizeBorrowSliceWindow true false 10 0 3 1 2 .bytes body ≠
      emitViewInstrs 10 0 1 2 .bytes ++ rewriteSliceBody 10 0 3 .bytes body ∧
    optimizeBorrowSliceWindow false true 10 0 3 1 2 .bytes body ≠
      emitViewInstrs 10 0 1 2 .bytes ++ rewriteSliceBody 10 0 3 .bytes body := by
  decide

/-- Helper empty bump-arena state for negative controls. -/
def ncBaEmptyState : BaState :=
  { regs := fun _ => .i64 0
    heap := GlobalHeap.empty
    arena := BumpArena.empty }

/-- NEGATIVE CONTROL 6 (Bump-Arena Escaping Return Dangling Pointer):
    If an arena-allocated box is returned in `retReg = 1` (violating `checkBaRegion`'s
    `.escapingReturn` guard) and `.arenaReset` runs at region exit, a subsequent `loadField`
    on `retReg` faults with `.danglingArena`, whereas the original heap execution succeeds.
    Proves `.escapingReturn` is strictly necessary. -/
theorem neg_ctrl_bump_arena_escaping_return_dangling :
    ¬ (let body := [.constI64 0 42, .allocBox 1 0 0 false]
       let post := [.loadField 2 1 0]
       let ts := propagateTaint 4 body TaintState.bot
       let unguardedOpt := [.arenaMark 9] ++ rewriteBaBody ts body ++ [.arenaReset 9]
       (execBaBody ncBaEmptyState (body ++ post)).fault =
       (execBaBody ncBaEmptyState (unguardedOpt ++ post)).fault) := by
  decide

/-- NEGATIVE CONTROL 7 (Bump-Arena Escaping Store into Global Heap):
    If an arena-allocated box (`reg 2`) is stored into a pre-existing global heap cell (`reg 0`,
    violating `checkBaInstr`'s `.escapingStore` guard) and `.arenaReset` runs, loading `reg 2`
    back from `reg 0` and dereferencing it faults with `.danglingArena`, whereas the original
    heap execution succeeds. Proves `.escapingStore` is strictly necessary. -/
theorem neg_ctrl_bump_arena_escaping_store_dangling :
    ¬ (let sInit := execBaBody ncBaEmptyState [.constI64 5 7, .allocBox 0 0 5 false]
       let body := [.constI64 1 99, .allocBox 2 0 1 false, .storeField 0 0 2]
       let post := [.loadField 3 0 0, .loadField 4 3 0]
       let ts := propagateTaint 4 body TaintState.bot
       let unguardedOpt := [.arenaMark 9] ++ rewriteBaBody ts body ++ [.arenaReset 9]
       (execBaBody sInit (body ++ post)).fault =
       (execBaBody sInit (unguardedOpt ++ post)).fault) := by
  decide

/-- NEGATIVE CONTROL 8 (Bump-Arena `box_has_outer_rc` Outer-RC Leak):
    If an `allocBox` with non-zero `outerRcTag = 1` (violating `boxHasOuterRc` / `checkBaInstr`)
    is lowered to the bump arena and dropped by `.arenaReset`, `outerRcLeaks` becomes `1`
    instead of `0`. Proves `boxHasOuterRc` is strictly necessary to prevent outer-RC leaks. -/
theorem neg_ctrl_bump_arena_box_outer_rc_leak :
    ¬ (let body := [.constI64 0 42, .allocBox 1 1 0 false, .loadField 2 1 0]
       let ts := propagateTaint 4 body TaintState.bot
       let unguardedOpt := [.arenaMark 9] ++ rewriteBaBody ts body ++ [.arenaReset 9]
       (execBaBody ncBaEmptyState body).outerRcLeaks =
       (execBaBody ncBaEmptyState unguardedOpt).outerRcLeaks) := by
  decide

/-- NEGATIVE CONTROL 9 (Bump-Arena Missing `h` Container-Payload Taint Bit):
    Allocating an inner arena box (`reg 1`), wrapping it in an outer arena pair (`reg 2`),
    extracting it via `loadField 3 2 0`, and returning `reg 3`:
    - Full two-bit `(t, h)` taint marks `h[2] = true` → `t[3] = true`, so `checkBaRegion`
      REJECTS with `.escapingReturn`.
    - If a broken single-bit analysis omits `h` (setting `tsBroken.t 3 = false`), allowing
      the rewrite + `.arenaReset`, dereferencing `reg 3` after reset faults with `.danglingArena`
      while the original heap program succeeds.
    Proves the second taint bit `h` in `ir_opt_bump_arena.zed` is strictly necessary. -/
theorem neg_ctrl_bump_arena_missing_h_bit_escape :
    let body := [.constI64 0 77, .allocBox 1 0 0 false, .allocPair 2 1 0 false, .loadField 3 2 0]
    let tsFull := propagateTaint 6 body TaintState.bot
    checkBaRegion false tsFull body 3 = .escapingReturn ∧
    ¬ (let post := [.loadField 4 3 0]
       let unguardedOpt := [.arenaMark 9] ++ rewriteBaBody tsFull body ++ [.arenaReset 9]
       (execBaBody ncBaEmptyState (body ++ post)).fault =
       (execBaBody ncBaEmptyState (unguardedOpt ++ post)).fault) := by
  decide

/-- NEGATIVE CONTROL 10 (Loop-Local Bump-Arena Cross-Iteration Escape):
    If a loop body allocates a box (`reg 1`) and carries it in `reg 2` across iterations
    (reading `reg 2` on iteration 2 after iteration 1 executed `.arenaReset`), iteration 2
    faults with `.danglingArena` whereas the original heap loop succeeds on both iterations.
    Proves SESE loop-boundary non-escape is strictly necessary for `loop_local_bump_arena_sound`. -/
theorem neg_ctrl_bump_arena_sese_loop_cross_iter_escape :
    ¬ (let iter1 := [.constI64 0 11, .allocBox 1 0 0 false, .selectVal 2 0 1 0]
       let iter2 := [.loadField 3 2 0]
       let ts := propagateTaint 4 iter1 TaintState.bot
       let optIter1 := [.arenaMark 9] ++ rewriteBaBody ts iter1 ++ [.arenaReset 9]
       (execBaBody ncBaEmptyState (iter1 ++ iter2)).fault =
       (execBaBody ncBaEmptyState (optIter1 ++ iter2)).fault) := by
  decide

-- ============================================================================
-- PART 7: EXECUTABLE POSITIVE WITNESSES & ZERO-TRUST KERNEL AXIOM AUDIT
-- ============================================================================

/-- Positive Witness 1: Borrowed `.bytes` slice `[1..4]` on `[10, 20, 30, 40, 50]`
    reading `len` (= 3), `getUnchk 2` (= 40), `getChk 5` (OOB fallback -1), and `rcDrop`.
    Verifies bit-identical outputs, zero faults, `allocCount: 1 → 0`, and `rcOps: 1 → 0`. -/
theorem witness_borrow_slice_bytes_read_and_rc_elim :
    let s0 : SliceState :=
      { regs := fun r =>
          match r with
          | 0 => .bufPtr 0    -- parent
          | 1 => .i64 1       -- lo
          | 2 => .i64 4       -- hi
          | 4 => .i64 2       -- idx1 = 2 (in bounds -> 40)
          | 5 => .i64 5       -- idx2 = 5 (oob -> -1)
          | 6 => .i64 (-1)    -- oob fallback
          | _ => .i64 0
        heap :=
          { cells := fun a => if a = 0 then some { kind := .bytes, elems := [10, 20, 30, 40, 50], rc := 1, live := true } else none
            nextAddr := 1 }
        fault := .none
        rcOps := 0
        allocCount := 0 }
    let body := [.bufLen 7 3 .bytes, .bufGetUnchk 8 3 4 .bytes, .bufGetChk 9 3 5 6 .bytes, .rcDrop 3]
    let sOrig := execSliceBody s0 (.makeSlice 3 0 1 2 .bytes false :: body)
    let sOpt  := execSliceBody s0 (optimizeBorrowSliceWindow false false 20 0 3 1 2 .bytes body)
    sOrig.fault = .none ∧ sOpt.fault = .none ∧
    sOrig.regs 7 = .i64 3 ∧ sOpt.regs 7 = .i64 3 ∧
    sOrig.regs 8 = .i64 40 ∧ sOpt.regs 8 = .i64 40 ∧
    sOrig.regs 9 = .i64 (-1) ∧ sOpt.regs 9 = .i64 (-1) ∧
    sOrig.allocCount = 1 ∧ sOpt.allocCount = 0 ∧
    sOrig.rcOps = 1 ∧ sOpt.rcOps = 0 := by
  decide

/-- Positive Witness 2: Eligible bump-arena region with `allocBox`, `allocPair`, `loadField`,
    `addI64`, `rcDup`, and `rcDrop`. Verifies `checkBaRegion = .eligible`, bit-identical
    scalar return `retReg = 6` (= 30), exact arena reset, zero outer-RC leaks,
    `heapAllocs: 2 → 0`, and `rcOps: 2 → 0`. -/
theorem witness_bump_arena_region_alloc_and_rc_elide :
    let body :=
      [ .constI64 0 10
      , .constI64 1 20
      , .allocBox 2 0 0 false
      , .allocPair 3 0 1 false
      , .rcDup 2
      , .loadField 4 2 0
      , .loadField 5 3 1
      , .addI64 6 4 5
      , .rcDrop 2 ]
    let ts := propagateTaint 6 body TaintState.bot
    let sOrig := execBaBody ncBaEmptyState body
    let sOpt  := execBaBody ncBaEmptyState (optimizeBumpArenaRegion false ts 10 6 body)
    checkBaRegion false ts body 6 = .eligible ∧
    sOrig.fault = .none ∧ sOpt.fault = .none ∧
    sOrig.regs 6 = .i64 30 ∧ sOpt.regs 6 = .i64 30 ∧
    sOpt.arena = BumpArena.empty ∧
    sOpt.outerRcLeaks = 0 ∧
    sOrig.heapAllocs = 2 ∧ sOpt.heapAllocs = 0 ∧
    sOrig.rcOps = 2 ∧ sOpt.rcOps = 0 := by
  decide

/-- Positive Witness 3: 3-iteration loop-local bump-arena execution verifying O(1) bounded
    arena size (`arena.slots.length = 0` after all 3 iterations), zero outer-RC leaks,
    and `heapAllocs: 3 → 0`. -/
theorem witness_loop_local_bump_arena_3_iters :
    let body :=
      [ .constI64 0 7
      , .allocBox 1 0 0 false
      , .loadField 2 1 0
      , .addI64 3 3 2
      , .rcDrop 1 ]
    let ts := propagateTaint 6 body TaintState.bot
    let optBody := optimizeBumpArenaRegion false ts 10 3 body
    let sOrig3 := execLoopN body 3 ncBaEmptyState
    let sOpt3  := execLoopN optBody 3 ncBaEmptyState
    sOrig3.fault = .none ∧ sOpt3.fault = .none ∧
    sOrig3.regs 3 = .i64 21 ∧ sOpt3.regs 3 = .i64 21 ∧
    sOpt3.arena.slots.length = 0 ∧
    sOpt3.outerRcLeaks = 0 ∧
    sOrig3.heapAllocs = 3 ∧ sOpt3.heapAllocs = 0 ∧
    sOrig3.rcOps = 3 ∧ sOpt3.rcOps = 0 := by
  decide

/-- Positive Witness 4: Concrete 3-block SESE region (`entry = 1`, `body = 2`, `exit = 3`)
    satisfying `SeseRegionSpec`. -/
def witnessSeseRegion : SeseRegionSpec where
  entry    := 1
  exit     := 3
  interior := [1, 2, 3]
  succs    := fun b =>
    match b with
    | 0 => [1]
    | 1 => [2]
    | 2 => [3]
    | 3 => [4]
    | _ => []
  dom      := fun u v => u == 1 && (v == 1 || v == 2 || v == 3)
  entryIn  := by decide
  exitIn   := by decide
  domAll   := by decide
  singleEntry := by
    intro u v hu hv hsucc
    cases u with
    | zero => simp at hsucc; exact hsucc
    | succ u1 =>
      cases u1 with
      | zero => exact False.elim (hu (by decide))
      | succ u2 =>
        cases u2 with
        | zero => exact False.elim (hu (by decide))
        | succ u3 =>
          cases u3 with
          | zero => exact False.elim (hu (by decide))
          | succ _ => simp at hsucc
  singleExit := by
    intro u v hu hv hsucc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · simp at hsucc; subst hsucc; exact False.elim (hv (by decide))
    · simp at hsucc; subst hsucc; exact False.elim (hv (by decide))
    · rfl

-- ----------------------------------------------------------------------------
-- 7.1 Zero-Trust Kernel Audit (`#guard_msgs in #print axioms`)
-- ----------------------------------------------------------------------------

/--
info: 'ZedVerify.BorrowSliceBumpArenaSound.borrow_slice_window_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms borrow_slice_window_sound

/-- info: 'ZedVerify.BorrowSliceBumpArenaSound.bump_arena_region_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bump_arena_region_sound

/--
info: 'ZedVerify.BorrowSliceBumpArenaSound.loop_local_bump_arena_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms loop_local_bump_arena_sound

/--
info: 'ZedVerify.BorrowSliceBumpArenaSound.borrow_slice_and_bump_arena_pipeline_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms borrow_slice_and_bump_arena_pipeline_sound

/-- info: 'ZedVerify.BorrowSliceBumpArenaSound.neg_ctrl_borrow_slice_return_escape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms neg_ctrl_borrow_slice_return_escape

/-- info: 'ZedVerify.BorrowSliceBumpArenaSound.neg_ctrl_borrow_slice_parent_mutated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms neg_ctrl_borrow_slice_parent_mutated

/-- info: 'ZedVerify.BorrowSliceBumpArenaSound.neg_ctrl_borrow_slice_parent_dropped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms neg_ctrl_borrow_slice_parent_dropped

/--
info: 'ZedVerify.BorrowSliceBumpArenaSound.neg_ctrl_borrow_slice_bytes_unchk_no_clamp' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms neg_ctrl_borrow_slice_bytes_unchk_no_clamp

/-- info: 'ZedVerify.BorrowSliceBumpArenaSound.neg_ctrl_bump_arena_escaping_return_dangling' depends on axioms: [propext] -/
#guard_msgs in
#print axioms neg_ctrl_bump_arena_escaping_return_dangling

/-- info: 'ZedVerify.BorrowSliceBumpArenaSound.neg_ctrl_bump_arena_escaping_store_dangling' depends on axioms: [propext] -/
#guard_msgs in
#print axioms neg_ctrl_bump_arena_escaping_store_dangling

/-- info: 'ZedVerify.BorrowSliceBumpArenaSound.neg_ctrl_bump_arena_box_outer_rc_leak' depends on axioms: [propext] -/
#guard_msgs in
#print axioms neg_ctrl_bump_arena_box_outer_rc_leak

/--
info: 'ZedVerify.BorrowSliceBumpArenaSound.neg_ctrl_bump_arena_missing_h_bit_escape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neg_ctrl_bump_arena_missing_h_bit_escape

/-- info: 'ZedVerify.BorrowSliceBumpArenaSound.neg_ctrl_bump_arena_sese_loop_cross_iter_escape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms neg_ctrl_bump_arena_sese_loop_cross_iter_escape

/--
info: 'ZedVerify.BorrowSliceBumpArenaSound.witness_borrow_slice_bytes_read_and_rc_elim' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms witness_borrow_slice_bytes_read_and_rc_elim

/--
info: 'ZedVerify.BorrowSliceBumpArenaSound.witness_bump_arena_region_alloc_and_rc_elide' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witness_bump_arena_region_alloc_and_rc_elide

/--
info: 'ZedVerify.BorrowSliceBumpArenaSound.witness_loop_local_bump_arena_3_iters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witness_loop_local_bump_arena_3_iters

end ZedVerify.BorrowSliceBumpArenaSound
