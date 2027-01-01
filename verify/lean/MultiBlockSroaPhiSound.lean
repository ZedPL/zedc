/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Multi-Block & Loop-Carried 2/3-Field Struct/Tuple SROA across Diamond PHIs
  and Single-Latch Loops with Field-Wise Equivalence and Exact Perceus RC Elimination

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/MultiBlockSroaPhiSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/ir_opt_escape_sroa.zed
        (`optimize_escape_sroa_fn`, `run_sroa_step`, `compact_sroa`)
    - zed/selfhost/stage1_driver/ir_opt_escape_sroa_helpers.zed
        (`sroa_match_alloc`, `match_store_use`, `match_rd_or_rc_use`,
         `scan_box_uses_flat`, `sroa_analyze_box`)
    - zed/selfhost/stage1_driver/ir_opt_sroa_phi_analyze.zed
        (`PhiEdge`, `PhiPlan`, `sroa_slot_is_im`, `sroa_scan_local_edge`,
         `collect_phi_edges`, `sroa_match_phi_load`, `find_phi_load_dup`,
         `sroa_analyze_phi_merge`)
    - zed/selfhost/stage1_driver/ir_opt_sroa_ext.zed
        (`emit_phi_edge`, `plan_phi_vreg_map`, `emit_jmp_rewired`,
         `rewrite_phi_sroa`, `sroa_run_phi_step`)
    - zed/selfhost/stage1_driver/ir_opt_sroa_rc.zed
        (`sroa_is_non_bi`, `find_slot_dups`, `check_slot_steal`,
         `sroa_verify_drops`, `compute_eff_im`, `sroa_finish_rc`)
    - zed/selfhost/opt/loop_record_sroa.zed
        (`plan_gamma_record_sroa`, `plan_theta_scalar_struct_sroa`)

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formalization covering:

    Part 1 — 2/3-Field Struct/Tuple Layout, Slot Types, RC Bitmask Algebra & Non-BigInt Proof
    Part 2 — Concrete Perceus RC Heap, Conservation Invariant & Operational Primitives
    Part 3 — Address-Bijection Heap Bisimulation (`AddrBij`, `ValSim`, `HeapSim`) & Commutation
    Part 4 — Multi-Block Diamond CFG Semantics, Pure/Mixed PHI-SROA Analysis & Rewrite
    Part 5 — Diamond PHI-SROA Soundness, Field-Wise Equivalence & Exact RC Elimination
    Part 6 — Single-Latch Loop-Carried 2/3-Field SROA Semantics, Rewrite & Inductive Soundness
    Part 7 — Negative-Control Counterexample Theorems (Necessity of Every Guard)
    Part 8 — Kernel-Checked Executable Positive Witnesses (`by decide`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/MultiBlockSroaPhiSound.lean
-/

namespace ZedVerify.MultiBlockSroaPhiSound

/-! ============================================================================
    Part 1: 2/3-Field Struct/Tuple Layout, Slot Types & RC Bitmask Algebra
    ============================================================================ -/

/-- Word size in bytes (`PK[#wb] = 8` in `ir_opt_sroa_phi_analyze.zed`). -/
def WORD_BYTES : Nat := 8

/-- Maximum slot count supported by Low-ZIR SROA (`PK[#max_slots] = 16`). -/
def MAX_SLOTS : Nat := 16

/-- Safe small-integer threshold (`SR_K[#safe_i] = 2^60` in `ir_opt_sroa_rc.zed`). -/
def SAFE_INT_LIMIT : Int := 1152921504606846976

/-- Concrete heap object address (0-indexed into `Heap.cells`). -/
abbrev Addr := Nat

/-- SSA virtual register identifier. -/
abbrev Reg := Nat

/-- Basic block identifier. -/
abbrev BlockId := Nat

/-- Supported 2-field and 3-field struct/tuple arities for multi-block & loop SROA. -/
inductive Arity where
  | two   : Arity
  | three : Arity
  deriving DecidableEq, Repr

/-- Number of 8-byte words for an `Arity`. -/
def Arity.width : Arity → Nat
  | .two   => 2
  | .three => 3

theorem Arity.width_pos (a : Arity) : 0 < a.width := by
  cases a <;> decide

theorem Arity.width_le_max (a : Arity) : a.width ≤ MAX_SLOTS := by
  cases a <;> decide

/-- Low-ZIR scalar/slot storage type (`TY[#i64]` vs `TY[#f64]`). -/
inductive SlotTy where
  | tyI64 : SlotTy
  | tyF64 : SlotTy
  deriving DecidableEq, Repr

/-- Per-slot Perceus ownership classification. -/
inductive SlotRcKind where
  | rcNone : SlotRcKind  -- Pure unboxed scalar (`i64` non-BigInt or `f64`)
  | rcPtr  : SlotRcKind  -- Owned heap pointer (`s1_rc_dup` / `s1_rc_drop`)
  | rcInt  : SlotRcKind  -- Owned BigInt slot (`s1_int_dup` / `s1_int_drop`)
  deriving DecidableEq, Repr

/-- Dup kind observed in `find_phi_load_dup` (`dk ∈ {0, 1, 2}`). -/
inductive DupKind where
  | dupNone : DupKind    -- `dk = 0`
  | dupPtr  : DupKind    -- `dk = 1` (`s1_rc_dup`)
  | dupInt  : DupKind    -- `dk = 2` (`s1_int_dup`)
  deriving DecidableEq, Repr

/-- Returns `true` iff bit `k` is set in natural number bitmask `m`. -/
def bitSet (m : Nat) (k : Nat) : Bool :=
  ((m >>> k) &&& 1) != 0

/-- 2-field or 3-field fixed-arity container parameterized by element type `α`. -/
inductive FieldVec (α : Type) : Arity → Type where
  | v2 (f0 f1 : α) : FieldVec α .two
  | v3 (f0 f1 f2 : α) : FieldVec α .three
  deriving DecidableEq, Repr

/-- Safe indexed lookup on `FieldVec α a` with default fallback. -/
def FieldVec.getD {α : Type} {a : Arity} (v : FieldVec α a) (k : Nat) (d : α) : α :=
  match v, k with
  | .v2 f0 _ , 0 => f0
  | .v2 _  f1, 1 => f1
  | .v2 _  _ , _ => d
  | .v3 f0 _  _ , 0 => f0
  | .v3 _  f1 _ , 1 => f1
  | .v3 _  _  f2, 2 => f2
  | .v3 _  _  _ , _ => d

/-- Pointwise update on `FieldVec α a`. -/
def FieldVec.set {α : Type} {a : Arity} (v : FieldVec α a) (k : Nat) (x : α) : FieldVec α a :=
  match v, k with
  | .v2 _  f1, 0 => .v2 x f1
  | .v2 f0 _ , 1 => .v2 f0 x
  | .v2 f0 f1, _ => .v2 f0 f1
  | .v3 _  f1 f2, 0 => .v3 x f1 f2
  | .v3 f0 _  f2, 1 => .v3 f0 x f2
  | .v3 f0 f1 _ , 2 => .v3 f0 f1 x
  | .v3 f0 f1 f2, _ => .v3 f0 f1 f2

/-- Pointwise map over a 2-field or 3-field vector. -/
def FieldVec.map {α β : Type} {a : Arity} (f : α → β) : FieldVec α a → FieldVec β a
  | .v2 f0 f1    => .v2 (f f0) (f f1)
  | .v3 f0 f1 f2 => .v3 (f f0) (f f1) (f f2)

/-- Zip two `FieldVec`s of the same arity. -/
def FieldVec.zipWith {α β γ : Type} {a : Arity} (f : α → β → γ) :
    FieldVec α a → FieldVec β a → FieldVec γ a
  | .v2 a0 a1,    .v2 b0 b1    => .v2 (f a0 b0) (f a1 b1)
  | .v3 a0 a1 a2, .v3 b0 b1 b2 => .v3 (f a0 b0) (f a1 b1) (f a2 b2)

/-- Universal predicate over all fields of a `FieldVec`. -/
def FieldVec.all {α : Type} {a : Arity} (p : α → Bool) : FieldVec α a → Bool
  | .v2 f0 f1    => p f0 && p f1
  | .v3 f0 f1 f2 => p f0 && p f1 && p f2

/-- Universal proposition over all fields of a `FieldVec`. -/
def FieldVec.All {α : Type} {a : Arity} (P : α → Prop) : FieldVec α a → Prop
  | .v2 f0 f1    => P f0 ∧ P f1
  | .v3 f0 f1 f2 => P f0 ∧ P f1 ∧ P f2

/-- Pairwise relation over two `FieldVec`s of identical arity. -/
def FieldVec.Rel {α β : Type} {a : Arity} (R : α → β → Prop) :
    FieldVec α a → FieldVec β a → Prop
  | .v2 a0 a1,    .v2 b0 b1    => R a0 b0 ∧ R a1 b1
  | .v3 a0 a1 a2, .v3 b0 b1 b2 => R a0 b0 ∧ R a1 b1 ∧ R a2 b2

/-- Convert `FieldVec` to a list of length `a.width`. -/
def FieldVec.toList {α : Type} {a : Arity} : FieldVec α a → List α
  | .v2 f0 f1    => [f0, f1]
  | .v3 f0 f1 f2 => [f0, f1, f2]

theorem FieldVec.toList_length {α : Type} {a : Arity} (v : FieldVec α a) :
    v.toList.length = a.width := by
  cases v <;> rfl

theorem FieldVec.getD_map {α β : Type} {a : Arity} (f : α → β) (v : FieldVec α a)
    (k : Nat) (d : α) (hk : k < a.width) :
    (v.map f).getD k (f d) = f (v.getD k d) := by
  cases v with
  | v2 f0 f1 =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | k + 2 => simp [Arity.width] at hk; omega
  | v3 f0 f1 f2 =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | k + 3 => simp [Arity.width] at hk; omega

theorem FieldVec.rel_getD {α β : Type} {a : Arity} {R : α → β → Prop}
    {v1 : FieldVec α a} {v2 : FieldVec β a} (hR : FieldVec.Rel R v1 v2)
    (k : Nat) (d1 : α) (d2 : β) (hk : k < a.width) :
    R (v1.getD k d1) (v2.getD k d2) := by
  cases v1 with
  | v2 a0 a1 =>
    cases v2 with
    | v2 b0 b1 =>
      obtain ⟨h0, h1⟩ := hR
      match k with
      | 0 => exact h0
      | 1 => exact h1
      | k + 2 => simp [Arity.width] at hk; omega
  | v3 a0 a1 a2 =>
    cases v2 with
    | v3 b0 b1 b2 =>
      obtain ⟨h0, h1, h2⟩ := hR
      match k with
      | 0 => exact h0
      | 1 => exact h1
      | 2 => exact h2
      | k + 3 => simp [Arity.width] at hk; omega

theorem FieldVec.ext_getD {α : Type} {a : Arity} {v1 v2 : FieldVec α a} (d : α)
    (h : ∀ k, k < a.width → v1.getD k d = v2.getD k d) : v1 = v2 := by
  cases v1 with
  | v2 a0 a1 =>
    cases v2 with
    | v2 b0 b1 =>
      have h0 := h 0 (by decide)
      have h1 := h 1 (by decide)
      simp [FieldVec.getD] at h0 h1
      rw [h0, h1]
  | v3 a0 a1 a2 =>
    cases v2 with
    | v3 b0 b1 b2 =>
      have h0 := h 0 (by decide)
      have h1 := h 1 (by decide)
      have h2 := h 2 (by decide)
      simp [FieldVec.getD] at h0 h1 h2
      rw [h0, h1, h2]

/-- Allocation metadata matching `sroa_match_alloc` in `ir_opt_escape_sroa_helpers.zed`. -/
structure AllocMeta (a : Arity) where
  ptrMask : Nat
  intMask : Nat
  isBa    : Bool
  deriving DecidableEq, Repr

/-- Well-formedness of allocation bitmasks (`s1_box_alloc` / `s1_box_alloc_rc`). -/
def AllocMeta.valid {a : Arity} (m : AllocMeta a) : Prop :=
  (m.ptrMask >>> a.width) = 0 ∧
  (m.intMask >>> a.width) = 0 ∧
  (m.ptrMask &&& m.intMask) = 0

/-- Decidable check for `AllocMeta.valid`. -/
def AllocMeta.validBool {a : Arity} (m : AllocMeta a) : Bool :=
  (m.ptrMask >>> a.width == 0) &&
  (m.intMask >>> a.width == 0) &&
  (m.ptrMask &&& m.intMask == 0)

theorem AllocMeta.validBool_iff {a : Arity} (m : AllocMeta a) :
    m.validBool = true ↔ m.valid := by
  simp only [AllocMeta.validBool, AllocMeta.valid, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- Static non-BigInt producer tag mirroring `sroa_is_non_bi` (`ir_opt_sroa_rc.zed`). -/
inductive NonBiHint where
  | smallConst (imm : Int)
  | cmpOp
  | fcmpOp
  | f2iOp
  | f64ToBitsOp
  | symAddr
  | bitCountOp
  | unknownI64
  | floatVal
  deriving DecidableEq, Repr

/-- Mirrors `sroa_is_non_bi` in `ir_opt_sroa_rc.zed`. -/
def NonBiHint.isNonBi : NonBiHint → Bool
  | .smallConst imm => decide (-SAFE_INT_LIMIT < imm ∧ imm < SAFE_INT_LIMIT)
  | .cmpOp          => true
  | .fcmpOp         => true
  | .f2iOp          => true
  | .f64ToBitsOp    => true
  | .symAddr        => true
  | .bitCountOp     => true
  | .unknownI64     => false
  | .floatVal       => false

/-- Mirrors `sroa_slot_is_im` in `ir_opt_sroa_phi_analyze.zed`. -/
def slotIsIm {a : Arity} (m : AllocMeta a) (hasIdrop : Bool) (ty : SlotTy)
    (hint : NonBiHint) (sl : Nat) : Bool :=
  let isRc := bitSet m.ptrMask sl
  bitSet m.intMask sl ||
    (m.isBa && !isRc && hasIdrop && (ty == .tyI64) && !hint.isNonBi)

/-- Computes the effective `SlotRcKind` for slot `sl` under allocation metadata `m`. -/
def effectiveSlotRcKind {a : Arity} (m : AllocMeta a) (hasIdrop : Bool) (ty : SlotTy)
    (hint : NonBiHint) (sl : Nat) : SlotRcKind :=
  if bitSet m.ptrMask sl then .rcPtr
  else if slotIsIm m hasIdrop ty hint sl then .rcInt
  else .rcNone

/-- Disjointness: if `p &&& q = 0`, no bit `k` is set in both `p` and `q`. -/
theorem bitSet_disjoint_of_and_zero {p q k : Nat} (h : (p &&& q) = 0) :
    ¬ (bitSet p k = true ∧ bitSet q k = true) := by
  intro ⟨hp, hq⟩
  simp only [bitSet, bne_iff_ne, ne_eq] at hp hq
  have hp1 : (p >>> k) % 2 = 1 := by
    rw [Nat.and_one_is_mod] at hp
    have := Nat.mod_lt (p >>> k) (by decide : 0 < 2)
    omega
  have hq1 : (q >>> k) % 2 = 1 := by
    rw [Nat.and_one_is_mod] at hq
    have := Nat.mod_lt (q >>> k) (by decide : 0 < 2)
    omega
  have hbitp : p.testBit k = true := by
    rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
    simp [hp1]
  have hbitq : q.testBit k = true := by
    rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
    simp [hq1]
  have hand : (p &&& q).testBit k = false := by simp [h]
  rw [Nat.testBit_and, hbitp, hbitq] at hand
  cases hand

/-- `effectiveSlotRcKind` is `.rcPtr` iff `bitSet m.ptrMask sl = true`. -/
theorem effectiveSlotRcKind_rcPtr_iff {a : Arity} (m : AllocMeta a) (hasIdrop : Bool)
    (ty : SlotTy) (hint : NonBiHint) (sl : Nat) :
    effectiveSlotRcKind m hasIdrop ty hint sl = .rcPtr ↔ bitSet m.ptrMask sl = true := by
  unfold effectiveSlotRcKind
  cases h : bitSet m.ptrMask sl with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
    cases slotIsIm m hasIdrop ty hint sl <;> decide

/-- Under `m.valid`, if `bitSet m.intMask sl = true`, then `effectiveSlotRcKind = .rcInt`. -/
theorem effectiveSlotRcKind_of_intMask {a : Arity} (m : AllocMeta a) (hv : m.valid)
    (hasIdrop : Bool) (ty : SlotTy) (hint : NonBiHint) (sl : Nat)
    (hi : bitSet m.intMask sl = true) :
    effectiveSlotRcKind m hasIdrop ty hint sl = .rcInt := by
  have hnotp : bitSet m.ptrMask sl = false := by
    cases hp : bitSet m.ptrMask sl with
    | false => rfl
    | true => exact False.elim (bitSet_disjoint_of_and_zero hv.2.2 ⟨hp, hi⟩)
  simp [effectiveSlotRcKind, slotIsIm, hnotp, hi]

/-- Out-of-bounds slots have `ptrMask` and `intMask` bits equal to `false` under `m.valid`. -/
theorem bitSet_false_of_shr_zero {m w k : Nat} (h : m >>> w = 0) (hk : w ≤ k) :
    bitSet m k = false := by
  have hk' : k = w + (k - w) := by omega
  have hshr : m >>> k = 0 := by
    rw [hk', Nat.shiftRight_add, h]
    simp
  simp [bitSet, hshr]

theorem effectiveSlotRcKind_oob_not_ptr {a : Arity} (m : AllocMeta a) (hv : m.valid)
    (sl : Nat) (hsl : a.width ≤ sl) :
    bitSet m.ptrMask sl = false ∧ bitSet m.intMask sl = false :=
  ⟨bitSet_false_of_shr_zero hv.1 hsl, bitSet_false_of_shr_zero hv.2.1 hsl⟩

/-! ============================================================================
    Part 2: Concrete Perceus RC Heap, Conservation Invariant & Operational Primitives
    ============================================================================ -/

/-- Runtime values in the Low-ZIR multi-block / loop SROA machine. -/
inductive Val where
  | vI64    (n : Int)    -- Unboxed small integer (`sroa_is_non_bi` safe)
  | vF64    (bits : Nat) -- Unboxed IEEE-754 f64 bit payload
  | vRcPtr  (a : Addr)   -- Perceus RC heap pointer (`s1_rc_dup` / `s1_rc_drop`)
  | vBigInt (a : Addr)   -- Heap-allocated BigInt pointer (`s1_int_dup` / `s1_int_drop`)
  deriving DecidableEq, Repr

/-- Default zero value (`i64 0`). -/
def Val.zero : Val := .vI64 0

/-- Returns the Low-ZIR `SlotTy` of a runtime value. -/
def Val.slotTy : Val → SlotTy
  | .vI64 _    => .tyI64
  | .vF64 _    => .tyF64
  | .vRcPtr _  => .tyI64
  | .vBigInt _ => .tyI64

/-- True iff `v` is an observable scalar (neither `vRcPtr` nor `vBigInt`). -/
def Val.isScalar : Val → Bool
  | .vI64 _    => true
  | .vF64 _    => true
  | .vRcPtr _  => false
  | .vBigInt _ => false

/-- Pointer-boundedness: any address carried by `v` is `< bound`. -/
def Val.Bounded (bound : Nat) : Val → Prop
  | .vI64 _    => True
  | .vF64 _    => True
  | .vRcPtr a  => a < bound
  | .vBigInt a => a < bound

theorem Val.Bounded.mono {m n : Nat} {v : Val} (h : v.Bounded m) (hle : m ≤ n) :
    v.Bounded n := by
  cases v with
  | vI64 _ => trivial
  | vF64 _ => trivial
  | vRcPtr a => exact Nat.lt_of_lt_of_le h hle
  | vBigInt a => exact Nat.lt_of_lt_of_le h hle

/-- Soundness predicate connecting `NonBiHint` to a runtime `Val`:
    whenever `hint.isNonBi = true`, the runtime value cannot be `.vBigInt`. -/
def Val.matchesNonBi (hint : NonBiHint) (v : Val) : Prop :=
  hint.isNonBi = true → ∀ a, v ≠ .vBigInt a

/-- Soundness predicate connecting `SlotRcKind` and `SlotTy` to a runtime `Val`. -/
def Val.matchesSlot (ty : SlotTy) (rk : SlotRcKind) (v : Val) : Prop :=
  v.slotTy = ty ∧
  match rk with
  | .rcPtr  => ∃ a, v = .vRcPtr a
  | .rcInt  => (∃ a, v = .vBigInt a) ∨ (∃ n, v = .vI64 n)
  | .rcNone => (∃ n, v = .vI64 n) ∨ (∃ b, v = .vF64 b)

/-- Concrete heap object stored in a `HeapCell`. -/
inductive HeapObj where
  | kLeaf   (tag : Nat) (payload : Int)
  | kBigInt (payload : Int)
  | kBox    (a : Arity) (rcKinds : FieldVec SlotRcKind a) (fields : FieldVec Val a)
  deriving DecidableEq, Repr

/-- Pointer-boundedness for `HeapObj`. -/
def HeapObj.Bounded (bound : Nat) : HeapObj → Prop
  | .kLeaf _ _ => True
  | .kBigInt _ => True
  | .kBox _ _ fields => fields.All (Val.Bounded bound)

/-- A single Perceus RC heap cell with exact dup/drop ledger. -/
structure HeapCell where
  obj   : HeapObj
  rc    : Nat
  live  : Bool
  dups  : Nat
  drops : Nat
  deriving DecidableEq, Repr

/-- Exact Perceus reference-count conservation invariant on a single cell. -/
def HeapCell.WF (c : HeapCell) : Prop :=
  c.rc + c.drops = 1 + c.dups ∧ c.live = decide (0 < c.rc)

/-- Net reference-count delta `(dups : Int) - (drops : Int)`. -/
def HeapCell.netRc (c : HeapCell) : Int :=
  (c.dups : Int) - (c.drops : Int)

/-- Under `HeapCell.WF`, `rc = 1 + netRc` in `Int`. -/
theorem HeapCell.rc_eq_one_add_netRc {c : HeapCell} (hwf : c.WF) :
    (c.rc : Int) = 1 + c.netRc := by
  obtain ⟨hbal, _⟩ := hwf
  unfold HeapCell.netRc
  omega

/-- Two well-formed cells with identical `rc` have identical `live` and `netRc`. -/
theorem HeapCell.eq_rc_implies_eq_live_netRc {c1 c2 : HeapCell}
    (h1 : c1.WF) (h2 : c2.WF) (hrc : c1.rc = c2.rc) :
    c1.live = c2.live ∧ c1.netRc = c2.netRc := by
  have hn1 := HeapCell.rc_eq_one_add_netRc h1
  have hn2 := HeapCell.rc_eq_one_add_netRc h2
  constructor
  · rw [h1.2, h2.2, hrc]
  · omega

/-- Freshly allocated cell (`rc = 1, live = true, dups = 0, drops = 0`). -/
def HeapCell.fresh (obj : HeapObj) : HeapCell :=
  { obj := obj, rc := 1, live := true, dups := 0, drops := 0 }

theorem HeapCell.fresh_wf (obj : HeapObj) : (HeapCell.fresh obj).WF := by
  simp [HeapCell.fresh, HeapCell.WF]

/-- Perceus RC heap with total allocation counter and total RC operation counter. -/
structure Heap where
  cells      : List HeapCell
  boxAllocs  : Nat  -- Cumulative `s1_box_alloc` / `s1_box_pair` allocations
  rcOps      : Nat  -- Cumulative `s1_rc_dup` / `s1_rc_drop` / `s1_int_dup` / `s1_int_drop` calls
  deriving DecidableEq, Repr

/-- Empty initial heap. -/
def Heap.empty : Heap :=
  { cells := [], boxAllocs := 0, rcOps := 0 }

/-- All cells in `h` satisfy `HeapCell.WF`. -/
def Heap.WF (h : Heap) : Prop :=
  ∀ (a : Addr) (c : HeapCell), h.cells[a]? = some c → c.WF

/-- Pointer-closed heap: every cell's object only references addresses `< h.cells.length`. -/
def Heap.Closed (h : Heap) : Prop :=
  ∀ (a : Addr) (c : HeapCell), h.cells[a]? = some c → c.obj.Bounded h.cells.length

theorem Heap.WF.of_cells_eq {h1 h2 : Heap} (hwf : h1.WF) (heq : h2.cells = h1.cells) :
    h2.WF := by
  intro a c hc
  rw [heq] at hc
  exact hwf a c hc

theorem Heap.empty_wf : Heap.empty.WF := by
  intro a c hc
  simp [Heap.empty] at hc

theorem Heap.empty_closed : Heap.empty.Closed := by
  intro a c hc
  simp [Heap.empty] at hc

/-- Look up cell at address `a`. -/
def Heap.get? (h : Heap) (a : Addr) : Option HeapCell :=
  h.cells[a]?

theorem list_lt_of_getElem?_eq_some {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : i < xs.length := by
  cases Nat.lt_or_ge i xs.length with
  | inl hlt => exact hlt
  | inr hge =>
    rw [List.getElem?_eq_none hge] at h
    cases h

/-- Functional list update at index `i`. -/
def listSet {α : Type} : List α → Nat → α → List α
  | [],      _,     _ => []
  | _ :: xs, 0,     v => v :: xs
  | x :: xs, i + 1, v => x :: listSet xs i v

theorem listSet_length {α : Type} (xs : List α) (i : Nat) (v : α) :
    (listSet xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp [listSet, ih]

theorem listSet_getElem?_eq {α : Type} (xs : List α) (i : Nat) (v : α) (hi : i < xs.length) :
    (listSet xs i v)[i]? = some v := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [listSet, List.getElem?_cons_succ]
      exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem listSet_getElem?_ne {α : Type} (xs : List α) (i j : Nat) (v : α) (hne : j ≠ i) :
    (listSet xs i v)[j]? = xs[j]? := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j => rfl
    | succ i =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [listSet, List.getElem?_cons_succ]
        exact ih i j (fun h => hne (congrArg Nat.succ h))

theorem list_concat_getElem?_lt {α : Type} (xs : List α) (x : α) (i : Nat) (hi : i < xs.length) :
    (xs ++ [x])[i]? = xs[i]? := by
  rw [List.getElem?_append_left hi]

theorem list_concat_getElem?_eq {α : Type} (xs : List α) (x : α) :
    (xs ++ [x])[xs.length]? = some x := by
  simp

theorem list_concat_getElem?_gt {α : Type} (xs : List α) (x : α) (i : Nat) (hi : xs.length < i) :
    (xs ++ [x])[i]? = none := by
  apply List.getElem?_eq_none
  simp
  omega

/-- Allocate a leaf object (`kLeaf`) on heap `h`, returning `(h', addr)`. -/
def Heap.allocLeaf (h : Heap) (tag : Nat) (payload : Int) : Heap × Addr :=
  let a := h.cells.length
  let h' : Heap := {
    cells := h.cells ++ [HeapCell.fresh (.kLeaf tag payload)],
    boxAllocs := h.boxAllocs,
    rcOps := h.rcOps
  }
  (h', a)

/-- Allocate a heap BigInt (`kBigInt`) on heap `h`, returning `(h', addr)`. -/
def Heap.allocBigInt (h : Heap) (payload : Int) : Heap × Addr :=
  let a := h.cells.length
  let h' : Heap := {
    cells := h.cells ++ [HeapCell.fresh (.kBigInt payload)],
    boxAllocs := h.boxAllocs,
    rcOps := h.rcOps
  }
  (h', a)

/-- Allocate a 2-field or 3-field struct/tuple box (`s1_box_alloc` / `s1_box_pair`). -/
def Heap.allocBox {a : Arity} (h : Heap) (rcKinds : FieldVec SlotRcKind a)
    (fields : FieldVec Val a) : Heap × Addr :=
  let addr := h.cells.length
  let h' : Heap := {
    cells := h.cells ++ [HeapCell.fresh (.kBox a rcKinds fields)],
    boxAllocs := h.boxAllocs + 1,
    rcOps := h.rcOps
  }
  (h', addr)

/-- Load field `k` from a live box at address `addr` (`load_i64` / `load_f64` / `s1_box_get`). -/
def Heap.loadField (h : Heap) (addr : Addr) (k : Nat) : Option Val :=
  match h.get? addr with
  | some c =>
    if c.live then
      match c.obj with
      | .kBox a _ fields =>
        if k < a.width then some (fields.getD k .zero) else none
      | _ => none
    else none
  | none => none

/-- Store field `k` into a live box at address `addr` (`store_i64` / `store_f64`). -/
def Heap.storeField (h : Heap) (addr : Addr) (k : Nat) (v : Val) : Option Heap :=
  match h.get? addr with
  | some c =>
    if c.live then
      match c.obj with
      | .kBox a rcKinds fields =>
        if k < a.width then
          let c' := { c with obj := .kBox a rcKinds (fields.set k v) }
          some { h with cells := listSet h.cells addr c' }
        else none
      | _ => none
    else none
  | none => none

/-- Low-level RC increment on a single live heap address (used by `s1_rc_dup` and `s1_int_dup`). -/
def Heap.incAddr (h : Heap) (addr : Addr) : Heap :=
  match h.get? addr with
  | some c =>
    if c.live then
      let c' := { c with rc := c.rc + 1, live := true, dups := c.dups + 1 }
      { h with cells := listSet h.cells addr c', rcOps := h.rcOps + 1 }
    else
      { h with rcOps := h.rcOps + 1 }
  | none => { h with rcOps := h.rcOps + 1 }

/-- Low-level RC decrement on a single live heap address (non-cascading, leaf/BigInt drop). -/
def Heap.decAddrLeaf (h : Heap) (addr : Addr) : Heap :=
  match h.get? addr with
  | some c =>
    if c.live then
      let rc' := c.rc - 1
      let c' := { c with rc := rc', live := decide (0 < rc'), drops := c.drops + 1 }
      { h with cells := listSet h.cells addr c', rcOps := h.rcOps + 1 }
    else
      { h with rcOps := h.rcOps + 1 }
  | none => { h with rcOps := h.rcOps + 1 }

/-- `s1_rc_dup(v)`: increments RC if `v = .vRcPtr a`, counts 1 RC op. -/
def Heap.rcDupPtr (h : Heap) (v : Val) : Heap :=
  match v with
  | .vRcPtr a => h.incAddr a
  | _         => { h with rcOps := h.rcOps + 1 }

/-- `s1_int_dup(v)`: increments RC if `v = .vBigInt a`; no-op on heap cells for `.vI64` small ints! -/
def Heap.rcDupInt (h : Heap) (v : Val) : Heap :=
  match v with
  | .vBigInt a => h.incAddr a
  | _          => { h with rcOps := h.rcOps + 1 }

/-- `s1_int_drop(v)`: decrements RC if `v = .vBigInt a`; no-op on heap cells for `.vI64` small ints! -/
def Heap.rcDropInt (h : Heap) (v : Val) : Heap :=
  match v with
  | .vBigInt a => h.decAddrLeaf a
  | _          => { h with rcOps := h.rcOps + 1 }

/-- Drops a single child field value according to its `SlotRcKind` (internal box teardown). -/
def Heap.dropChildCell (h : Heap) (rk : SlotRcKind) (v : Val) : Heap :=
  match rk, v with
  | .rcPtr, .vRcPtr a =>
    match h.get? a with
    | some c =>
      if c.live then
        let rc' := c.rc - 1
        let c' := { c with rc := rc', live := decide (0 < rc'), drops := c.drops + 1 }
        { h with cells := listSet h.cells a c' }
      else h
    | none => h
  | .rcInt, .vBigInt a =>
    match h.get? a with
    | some c =>
      if c.live then
        let rc' := c.rc - 1
        let c' := { c with rc := rc', live := decide (0 < rc'), drops := c.drops + 1 }
        { h with cells := listSet h.cells a c' }
      else h
    | none => h
  | _, _ => h

/-- Drops all RC-bearing child slots of a 2-field or 3-field box upon box teardown (`rc: 1 → 0`). -/
def Heap.dropBoxChildren {a : Arity} (h : Heap) (rcKinds : FieldVec SlotRcKind a)
    (fields : FieldVec Val a) : Heap :=
  match rcKinds, fields with
  | .v2 k0 k1, .v2 v0 v1 =>
    let h1 := h.dropChildCell k0 v0
    h1.dropChildCell k1 v1
  | .v3 k0 k1 k2, .v3 v0 v1 v2 =>
    let h1 := h.dropChildCell k0 v0
    let h2 := h1.dropChildCell k1 v1
    h2.dropChildCell k2 v2

/-- `s1_rc_drop(v)`: decrements RC of `.vRcPtr a`; if `a` is a `.kBox` whose `rc` reaches `0`,
    cascades `dropBoxChildren` to every RC-bearing child slot. -/
def Heap.rcDropPtr (h : Heap) (v : Val) : Heap :=
  match v with
  | .vRcPtr a =>
    match h.get? a with
    | some c =>
      if c.live then
        let rc' := c.rc - 1
        let c' := { c with rc := rc', live := decide (0 < rc'), drops := c.drops + 1 }
        let h1 : Heap := { h with cells := listSet h.cells a c', rcOps := h.rcOps + 1 }
        if rc' == 0 then
          match c.obj with
          | .kBox _ rcKinds fields => h1.dropBoxChildren rcKinds fields
          | _ => h1
        else h1
      else
        { h with rcOps := h.rcOps + 1 }
    | none => { h with rcOps := h.rcOps + 1 }
  | _ => { h with rcOps := h.rcOps + 1 }

/-- Explicit IR-level child drop emitted on a predecessor edge or deferred-drop site. -/
def Heap.emitSlotDrop (h : Heap) (rk : SlotRcKind) (v : Val) : Heap :=
  match rk with
  | .rcPtr  => h.rcDropPtr v
  | .rcInt  => h.rcDropInt v
  | .rcNone => h

/-- Explicit IR-level child dup emitted on a mixed predecessor edge or load site. -/
def Heap.emitSlotDup (h : Heap) (dk : DupKind) (v : Val) : Heap :=
  match dk with
  | .dupNone => h
  | .dupPtr  => h.rcDupPtr v
  | .dupInt  => h.rcDupInt v

/-! ### Preservation of `Heap.WF` under every heap primitive -/

theorem Heap.allocLeaf_wf {h : Heap} (hwf : h.WF) (tag : Nat) (payload : Int) :
    (h.allocLeaf tag payload).1.WF := by
  intro a c hc
  unfold Heap.allocLeaf at hc
  simp only at hc
  by_cases hlt : a < h.cells.length
  · rw [list_concat_getElem?_lt _ _ _ hlt] at hc
    exact hwf a c hc
  · by_cases heq : a = h.cells.length
    · subst heq
      rw [list_concat_getElem?_eq] at hc
      injection hc with hc
      subst hc
      exact HeapCell.fresh_wf _
    · have hgt : h.cells.length < a := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
      rw [list_concat_getElem?_gt _ _ _ hgt] at hc
      cases hc

theorem Heap.allocBigInt_wf {h : Heap} (hwf : h.WF) (payload : Int) :
    (h.allocBigInt payload).1.WF := by
  intro a c hc
  unfold Heap.allocBigInt at hc
  simp only at hc
  by_cases hlt : a < h.cells.length
  · rw [list_concat_getElem?_lt _ _ _ hlt] at hc
    exact hwf a c hc
  · by_cases heq : a = h.cells.length
    · subst heq
      rw [list_concat_getElem?_eq] at hc
      injection hc with hc
      subst hc
      exact HeapCell.fresh_wf _
    · have hgt : h.cells.length < a := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
      rw [list_concat_getElem?_gt _ _ _ hgt] at hc
      cases hc

theorem Heap.allocBox_wf {ar : Arity} {h : Heap} (hwf : h.WF)
    (rcKinds : FieldVec SlotRcKind ar) (fields : FieldVec Val ar) :
    (h.allocBox rcKinds fields).1.WF := by
  intro a c hc
  unfold Heap.allocBox at hc
  simp only at hc
  by_cases hlt : a < h.cells.length
  · rw [list_concat_getElem?_lt _ _ _ hlt] at hc
    exact hwf a c hc
  · by_cases heq : a = h.cells.length
    · subst heq
      rw [list_concat_getElem?_eq] at hc
      injection hc with hc
      subst hc
      exact HeapCell.fresh_wf _
    · have hgt : h.cells.length < a := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
      rw [list_concat_getElem?_gt _ _ _ hgt] at hc
      cases hc

theorem Heap.incAddr_wf {h : Heap} (hwf : h.WF) (addr : Addr) :
    (h.incAddr addr).WF := by
  intro a c hc
  unfold Heap.incAddr Heap.get? at hc
  cases hget : h.cells[addr]? with
  | none =>
    simp [hget] at hc
    exact hwf a c hc
  | some c0 =>
    simp only [hget] at hc
    cases hlive : c0.live with
    | false =>
      simp [hlive] at hc
      exact hwf a c hc
    | true =>
      simp only [hlive, ↓reduceIte] at hc
      by_cases ha : a = addr
      · subst ha
        have hlt := list_lt_of_getElem?_eq_some hget
        rw [listSet_getElem?_eq _ _ _ hlt] at hc
        injection hc with hc
        subst hc
        have h0 := hwf a c0 hget
        obtain ⟨hbal, _⟩ := h0
        refine ⟨by simp only []; omega, by simp⟩
      · rw [listSet_getElem?_ne _ _ _ _ ha] at hc
        exact hwf a c hc

theorem Heap.decAddrLeaf_wf {h : Heap} (hwf : h.WF) (addr : Addr) :
    (h.decAddrLeaf addr).WF := by
  intro a c hc
  unfold Heap.decAddrLeaf Heap.get? at hc
  cases hget : h.cells[addr]? with
  | none =>
    simp [hget] at hc
    exact hwf a c hc
  | some c0 =>
    simp only [hget] at hc
    cases hlive : c0.live with
    | false =>
      simp [hlive] at hc
      exact hwf a c hc
    | true =>
      simp only [hlive, ↓reduceIte] at hc
      by_cases ha : a = addr
      · subst ha
        have hlt := list_lt_of_getElem?_eq_some hget
        rw [listSet_getElem?_eq _ _ _ hlt] at hc
        injection hc with hc
        subst hc
        have h0 := hwf a c0 hget
        obtain ⟨hbal, hlv⟩ := h0
        have hpos : 0 < c0.rc := by
          rw [hlive] at hlv
          exact of_decide_eq_true hlv.symm
        refine ⟨by simp only []; omega, rfl⟩
      · rw [listSet_getElem?_ne _ _ _ _ ha] at hc
        exact hwf a c hc

theorem Heap.dropChildCell_cells_rcPtr (h : Heap) (a : Addr) :
    (h.dropChildCell .rcPtr (.vRcPtr a)).cells = (h.decAddrLeaf a).cells := by
  dsimp only [Heap.dropChildCell, Heap.decAddrLeaf]
  cases h.get? a with
  | none => rfl
  | some c => dsimp only []; cases c.live <;> rfl

theorem Heap.dropChildCell_cells_rcInt (h : Heap) (a : Addr) :
    (h.dropChildCell .rcInt (.vBigInt a)).cells = (h.decAddrLeaf a).cells := by
  dsimp only [Heap.dropChildCell, Heap.decAddrLeaf]
  cases h.get? a with
  | none => rfl
  | some c => dsimp only []; cases c.live <;> rfl

theorem Heap.dropChildCell_wf {h : Heap} (hwf : h.WF) (rk : SlotRcKind) (v : Val) :
    (h.dropChildCell rk v).WF := by
  cases rk with
  | rcNone => exact hwf
  | rcPtr =>
    cases v with
    | vI64 _ => exact hwf
    | vF64 _ => exact hwf
    | vBigInt _ => exact hwf
    | vRcPtr a =>
      exact Heap.WF.of_cells_eq (Heap.decAddrLeaf_wf hwf a) (Heap.dropChildCell_cells_rcPtr h a)
  | rcInt =>
    cases v with
    | vI64 _ => exact hwf
    | vF64 _ => exact hwf
    | vRcPtr _ => exact hwf
    | vBigInt a =>
      exact Heap.WF.of_cells_eq (Heap.decAddrLeaf_wf hwf a) (Heap.dropChildCell_cells_rcInt h a)

theorem Heap.dropBoxChildren_wf {ar : Arity} {h : Heap} (hwf : h.WF)
    (rcKinds : FieldVec SlotRcKind ar) (fields : FieldVec Val ar) :
    (h.dropBoxChildren rcKinds fields).WF := by
  cases rcKinds with
  | v2 k0 k1 =>
    cases fields with
    | v2 v0 v1 =>
      exact Heap.dropChildCell_wf (Heap.dropChildCell_wf hwf k0 v0) k1 v1
  | v3 k0 k1 k2 =>
    cases fields with
    | v3 v0 v1 v2 =>
      exact Heap.dropChildCell_wf
        (Heap.dropChildCell_wf (Heap.dropChildCell_wf hwf k0 v0) k1 v1) k2 v2

theorem Heap.rcDupPtr_wf {h : Heap} (hwf : h.WF) (v : Val) : (h.rcDupPtr v).WF := by
  cases v with
  | vI64 _ => exact Heap.WF.of_cells_eq hwf rfl
  | vF64 _ => exact Heap.WF.of_cells_eq hwf rfl
  | vRcPtr a => exact Heap.incAddr_wf hwf a
  | vBigInt _ => exact Heap.WF.of_cells_eq hwf rfl

theorem Heap.rcDupInt_wf {h : Heap} (hwf : h.WF) (v : Val) : (h.rcDupInt v).WF := by
  cases v with
  | vI64 _ => exact Heap.WF.of_cells_eq hwf rfl
  | vF64 _ => exact Heap.WF.of_cells_eq hwf rfl
  | vRcPtr _ => exact Heap.WF.of_cells_eq hwf rfl
  | vBigInt a => exact Heap.incAddr_wf hwf a

theorem Heap.rcDropInt_wf {h : Heap} (hwf : h.WF) (v : Val) : (h.rcDropInt v).WF := by
  cases v with
  | vI64 _ => exact Heap.WF.of_cells_eq hwf rfl
  | vF64 _ => exact Heap.WF.of_cells_eq hwf rfl
  | vRcPtr _ => exact Heap.WF.of_cells_eq hwf rfl
  | vBigInt a => exact Heap.decAddrLeaf_wf hwf a

theorem Heap.rcDropPtr_wf {h : Heap} (hwf : h.WF) (v : Val) : (h.rcDropPtr v).WF := by
  cases v with
  | vI64 _ => exact Heap.WF.of_cells_eq hwf rfl
  | vF64 _ => exact Heap.WF.of_cells_eq hwf rfl
  | vBigInt _ => exact Heap.WF.of_cells_eq hwf rfl
  | vRcPtr addr =>
    dsimp only [Heap.rcDropPtr]
    cases hget : h.get? addr with
    | none => exact Heap.WF.of_cells_eq hwf rfl
    | some c0 =>
      dsimp only []
      cases hlive : c0.live with
      | false => exact Heap.WF.of_cells_eq hwf rfl
      | true =>
        simp only [↓reduceIte]
        have hdec : (h.decAddrLeaf addr).WF := Heap.decAddrLeaf_wf hwf addr
        have h1eq : (Heap.mk (listSet h.cells addr
            { c0 with rc := c0.rc - 1, live := decide (0 < c0.rc - 1), drops := c0.drops + 1 })
            h.boxAllocs (h.rcOps + 1)) = h.decAddrLeaf addr := by
          dsimp only [Heap.decAddrLeaf]
          rw [hget]
          simp [hlive]
        rw [h1eq]
        cases hzero : (c0.rc - 1 == 0) with
        | false => exact hdec
        | true =>
          simp only [↓reduceIte]
          cases c0.obj with
          | kLeaf _ _ => exact hdec
          | kBigInt _ => exact hdec
          | kBox _ rcKinds fields => exact Heap.dropBoxChildren_wf hdec rcKinds fields

/-- Length preservation helpers for heap RC operations. -/
theorem Heap.incAddr_len (h : Heap) (addr : Addr) :
    (h.incAddr addr).cells.length = h.cells.length := by
  dsimp only [Heap.incAddr]
  cases h.get? addr with
  | none => rfl
  | some c =>
    dsimp only []
    cases c.live with
    | false => rfl
    | true => exact listSet_length _ _ _

theorem Heap.decAddrLeaf_len (h : Heap) (addr : Addr) :
    (h.decAddrLeaf addr).cells.length = h.cells.length := by
  dsimp only [Heap.decAddrLeaf]
  cases h.get? addr with
  | none => rfl
  | some c =>
    dsimp only []
    cases c.live with
    | false => rfl
    | true => exact listSet_length _ _ _

theorem Heap.dropChildCell_len (h : Heap) (rk : SlotRcKind) (v : Val) :
    (h.dropChildCell rk v).cells.length = h.cells.length := by
  cases rk with
  | rcNone => rfl
  | rcPtr =>
    cases v with
    | vI64 _ => rfl
    | vF64 _ => rfl
    | vBigInt _ => rfl
    | vRcPtr a =>
      rw [Heap.dropChildCell_cells_rcPtr]
      exact Heap.decAddrLeaf_len h a
  | rcInt =>
    cases v with
    | vI64 _ => rfl
    | vF64 _ => rfl
    | vRcPtr _ => rfl
    | vBigInt a =>
      rw [Heap.dropChildCell_cells_rcInt]
      exact Heap.decAddrLeaf_len h a

theorem Heap.dropBoxChildren_len {ar : Arity} (h : Heap) (rcKinds : FieldVec SlotRcKind ar)
    (fields : FieldVec Val ar) :
    (h.dropBoxChildren rcKinds fields).cells.length = h.cells.length := by
  cases rcKinds with
  | v2 k0 k1 =>
    cases fields with
    | v2 v0 v1 =>
      simp only [Heap.dropBoxChildren, Heap.dropChildCell_len]
  | v3 k0 k1 k2 =>
    cases fields with
    | v3 v0 v1 v2 =>
      simp only [Heap.dropBoxChildren, Heap.dropChildCell_len]

theorem Heap.rcDropPtr_len (h : Heap) (v : Val) :
    (h.rcDropPtr v).cells.length = h.cells.length := by
  cases v with
  | vI64 _ => rfl
  | vF64 _ => rfl
  | vBigInt _ => rfl
  | vRcPtr addr =>
    dsimp only [Heap.rcDropPtr]
    cases hget : h.get? addr with
    | none => rfl
    | some c =>
      dsimp only []
      cases hlive : c.live with
      | false => rfl
      | true =>
        simp only [↓reduceIte]
        split
        · cases c.obj with
          | kLeaf _ _ => exact listSet_length _ _ _
          | kBigInt _ => exact listSet_length _ _ _
          | kBox _ rcKinds fields =>
            rw [Heap.dropBoxChildren_len]
            exact listSet_length _ _ _
        · exact listSet_length _ _ _

/-- Soundness of `sroa_is_non_bi`: `rcDupInt` and `rcDropInt` leave all heap cells untouched
    on any value satisfying `Val.matchesNonBi hint v` with `hint.isNonBi = true`. -/
theorem nonBi_rcDupInt_cells {h : Heap} {hint : NonBiHint} {v : Val}
    (hnb : hint.isNonBi = true) (hm : v.matchesNonBi hint) :
    (h.rcDupInt v).cells = h.cells := by
  cases v with
  | vI64 _ => rfl
  | vF64 _ => rfl
  | vRcPtr _ => rfl
  | vBigInt a => exact False.elim (hm hnb a rfl)

theorem nonBi_rcDropInt_cells {h : Heap} {hint : NonBiHint} {v : Val}
    (hnb : hint.isNonBi = true) (hm : v.matchesNonBi hint) :
    (h.rcDropInt v).cells = h.cells := by
  cases v with
  | vI64 _ => rfl
  | vF64 _ => rfl
  | vRcPtr _ => rfl
  | vBigInt a => exact False.elim (hm hnb a rfl)

/-- Exact dup-then-drop cancellation on a live heap address:
    `rc`, `live`, and `obj` are restored identically, while `dups` and `drops` each increase by 1. -/
theorem Heap.decAddrLeaf_incAddr_cell {h : Heap} {addr : Addr} {c : HeapCell}
    (hwf : h.WF) (hget : h.get? addr = some c) (hlive : c.live = true) :
    ((h.incAddr addr).decAddrLeaf addr).get? addr =
      some { c with dups := c.dups + 1, drops := c.drops + 1 } := by
  have hlt := list_lt_of_getElem?_eq_some hget
  have h0 := hwf addr c hget
  have hpos : 0 < c.rc := by
    have hlv := h0.2
    rw [hlive] at hlv
    exact of_decide_eq_true hlv.symm
  unfold Heap.incAddr Heap.decAddrLeaf Heap.get?
  unfold Heap.get? at hget
  simp only [hget, hlive, ↓reduceIte]
  rw [listSet_getElem?_eq _ _ _ hlt]
  simp only [↓reduceIte]
  have hlt2 : addr < (listSet h.cells addr { c with rc := c.rc + 1, live := true, dups := c.dups + 1 }).length := by
    rw [listSet_length]; exact hlt
  rw [listSet_getElem?_eq _ _ _ hlt2]
  congr 1
  cases c with
  | mk obj rc live dups drops =>
    simp only [HeapCell.mk.injEq, true_and, and_true]
    refine ⟨by omega, ?_⟩
    simp only [Nat.add_sub_cancel]
    exact decide_eq_true hpos

/-- Cancellation leaves all other addresses untouched. -/
theorem Heap.decAddrLeaf_incAddr_other {h : Heap} {addr : Addr} {c : HeapCell}
    (hget : h.get? addr = some c) (hlive : c.live = true) :
    ∀ a, a ≠ addr → ((h.incAddr addr).decAddrLeaf addr).get? a = h.get? a := by
  intro a hne
  have hlt := list_lt_of_getElem?_eq_some hget
  unfold Heap.incAddr Heap.decAddrLeaf Heap.get?
  unfold Heap.get? at hget
  simp only [hget, hlive, ↓reduceIte]
  rw [listSet_getElem?_eq _ _ _ hlt]
  simp only [↓reduceIte]
  rw [listSet_getElem?_ne _ _ _ _ hne]
  rw [listSet_getElem?_ne _ _ _ _ hne]

/-! ============================================================================
    Part 3: Address-Bijection Heap Bisimulation (`AddrBij`, `ValSim`, `HeapSim`)
    ============================================================================ -/

/-- Partial bijection between non-eliminated addresses in the original (boxed) heap
    and all addresses in the SROA-transformed heap. -/
structure AddrBij where
  fwd : Addr → Option Addr
  bwd : Addr → Option Addr
  fwd_bwd : ∀ a b, fwd a = some b → bwd b = some a
  bwd_fwd : ∀ b a, bwd b = some a → fwd a = some b

/-- Identity bijection on `[0, n)`. -/
def AddrBij.id (n : Nat) : AddrBij where
  fwd := fun a => if a < n then some a else none
  bwd := fun b => if b < n then some b else none
  fwd_bwd := by
    intro a b h
    split at h
    · injection h with h; subst h; simp [*]
    · cases h
  bwd_fwd := by
    intro b a h
    split at h
    · injection h with h; subst h; simp [*]
    · cases h

/-- Extend an `AddrBij` with a fresh pair `(a0, b0)` where `fwd a0 = none` and `bwd b0 = none`. -/
def AddrBij.extend (ρ : AddrBij) (a0 b0 : Addr)
    (ha : ρ.fwd a0 = none) (hb : ρ.bwd b0 = none) : AddrBij where
  fwd := fun a => if a = a0 then some b0 else ρ.fwd a
  bwd := fun b => if b = b0 then some a0 else ρ.bwd b
  fwd_bwd := by
    intro a b h
    by_cases ha0 : a = a0
    · subst ha0
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      simp
    · simp only [ha0, ↓reduceIte] at h
      have hb0 : b ≠ b0 := by
        intro heq; subst heq
        have := ρ.fwd_bwd a b h
        rw [hb] at this
        cases this
      simp only [hb0, ↓reduceIte]
      exact ρ.fwd_bwd a b h
  bwd_fwd := by
    intro b a h
    by_cases hb0 : b = b0
    · subst hb0
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      simp
    · simp only [hb0, ↓reduceIte] at h
      have ha0 : a ≠ a0 := by
        intro heq; subst heq
        have := ρ.bwd_fwd b a h
        rw [ha] at this
        cases this
      simp only [ha0, ↓reduceIte]
      exact ρ.bwd_fwd b a h

/-- Value bisimulation under `AddrBij`. Scalars are bit-identical; heap pointers and
    BigInts correspond via `ρ.fwd`. -/
inductive ValSim (ρ : AddrBij) : Val → Val → Prop where
  | vI64 (n : Int) : ValSim ρ (.vI64 n) (.vI64 n)
  | vF64 (bits : Nat) : ValSim ρ (.vF64 bits) (.vF64 bits)
  | vRcPtr {a b : Addr} (h : ρ.fwd a = some b) : ValSim ρ (.vRcPtr a) (.vRcPtr b)
  | vBigInt {a b : Addr} (h : ρ.fwd a = some b) : ValSim ρ (.vBigInt a) (.vBigInt b)

theorem ValSim.refl_of_bounded {n : Nat} {v : Val} (hb : v.Bounded n) :
    ValSim (AddrBij.id n) v v := by
  cases v with
  | vI64 x => exact .vI64 x
  | vF64 b => exact .vF64 b
  | vRcPtr a =>
    have hlt : a < n := hb
    exact .vRcPtr (by simp [AddrBij.id, hlt])
  | vBigInt a =>
    have hlt : a < n := hb
    exact .vBigInt (by simp [AddrBij.id, hlt])

/-- `ValSim` is preserved when extending `ρ` with a fresh pair `(a0, b0)`. -/
theorem ValSim.extend {ρ : AddrBij} {a0 b0 : Addr}
    {ha : ρ.fwd a0 = none} {hb : ρ.bwd b0 = none} {v1 v2 : Val}
    (hv : ValSim ρ v1 v2) : ValSim (ρ.extend a0 b0 ha hb) v1 v2 := by
  cases hv with
  | vI64 n => exact .vI64 n
  | vF64 bits => exact .vF64 bits
  | vRcPtr h =>
    rename_i a b
    have hne : a ≠ a0 := by
      intro heq; subst heq; rw [ha] at h; cases h
    exact .vRcPtr (by simp [AddrBij.extend, hne, h])
  | vBigInt h =>
    rename_i a b
    have hne : a ≠ a0 := by
      intro heq; subst heq; rw [ha] at h; cases h
    exact .vBigInt (by simp [AddrBij.extend, hne, h])

/-- `ValSim` preserves `Val.slotTy`. -/
theorem ValSim.slotTy_eq {ρ : AddrBij} {v1 v2 : Val} (h : ValSim ρ v1 v2) :
    v1.slotTy = v2.slotTy := by
  cases h <;> rfl

/-- `ValSim` preserves `Val.isScalar` and bit-identity of scalars. -/
theorem ValSim.scalar_eq {ρ : AddrBij} {v1 v2 : Val} (h : ValSim ρ v1 v2)
    (hs : v1.isScalar = true) : v1 = v2 := by
  cases h with
  | vI64 _ => rfl
  | vF64 _ => rfl
  | vRcPtr _ => simp [Val.isScalar] at hs
  | vBigInt _ => simp [Val.isScalar] at hs

/-- Object bisimulation under `AddrBij`. -/
inductive ObjSim (ρ : AddrBij) : HeapObj → HeapObj → Prop where
  | kLeaf (tag : Nat) (payload : Int) : ObjSim ρ (.kLeaf tag payload) (.kLeaf tag payload)
  | kBigInt (payload : Int) : ObjSim ρ (.kBigInt payload) (.kBigInt payload)
  | kBox {ar : Arity} (rcKinds : FieldVec SlotRcKind ar)
      {f1 f2 : FieldVec Val ar} (hf : FieldVec.Rel (ValSim ρ) f1 f2) :
      ObjSim ρ (.kBox ar rcKinds f1) (.kBox ar rcKinds f2)

theorem ObjSim.extend {ρ : AddrBij} {a0 b0 : Addr}
    {ha : ρ.fwd a0 = none} {hb : ρ.bwd b0 = none} {o1 o2 : HeapObj}
    (ho : ObjSim ρ o1 o2) : ObjSim (ρ.extend a0 b0 ha hb) o1 o2 := by
  cases ho with
  | kLeaf tag p => exact .kLeaf tag p
  | kBigInt p => exact .kBigInt p
  | kBox rcKinds hf =>
    refine .kBox rcKinds ?_
    cases rcKinds with
    | v2 _ _ =>
      cases ‹FieldVec Val .two› with
      | v2 _ _ =>
        cases ‹FieldVec Val .two› with
        | v2 _ _ => exact ⟨hf.1.extend, hf.2.extend⟩
    | v3 _ _ _ =>
      cases ‹FieldVec Val .three› with
      | v3 _ _ _ =>
        cases ‹FieldVec Val .three› with
        | v3 _ _ _ => exact ⟨hf.1.extend, hf.2.1.extend, hf.2.2.extend⟩

/-- Exact Perceus cell correspondence: identical `rc`, `live`, `netRc`, and bisimilar `obj`.
    When a redundant `dup`/`drop` pair is eliminated via slot stealing, `dups` and `drops`
    both drop by 1 so `rc`, `live`, and `netRc` remain identically equal. -/
structure CellSim (ρ : AddrBij) (c1 c2 : HeapCell) : Prop where
  objSim  : ObjSim ρ c1.obj c2.obj
  rcEq    : c1.rc = c2.rc
  liveEq  : c1.live = c2.live
  netRcEq : c1.netRc = c2.netRc

theorem CellSim.extend {ρ : AddrBij} {a0 b0 : Addr}
    {ha : ρ.fwd a0 = none} {hb : ρ.bwd b0 = none} {c1 c2 : HeapCell}
    (hc : CellSim ρ c1 c2) : CellSim (ρ.extend a0 b0 ha hb) c1 c2 :=
  { objSim := hc.objSim.extend, rcEq := hc.rcEq, liveEq := hc.liveEq, netRcEq := hc.netRcEq }

/-- Full heap bisimulation between original heap `h1` and SROA heap `h2` under `AddrBij` `ρ`. -/
structure HeapSim (ρ : AddrBij) (h1 h2 : Heap) : Prop where
  wf1     : h1.WF
  wf2     : h2.WF
  domFwd  : ∀ a b, ρ.fwd a = some b → a < h1.cells.length ∧ b < h2.cells.length
  covBwd  : ∀ b, b < h2.cells.length → ∃ a, ρ.bwd b = some a
  cellSim : ∀ a b c1 c2, ρ.fwd a = some b → h1.get? a = some c1 → h2.get? b = some c2 →
              CellSim ρ c1 c2

/-- Transport `HeapSim` across heaps with identical `cells` (ignoring metric counters). -/
theorem HeapSim.of_cells_eq {ρ : AddrBij} {h1 h2 h1' h2' : Heap}
    (hs : HeapSim ρ h1 h2) (heq1 : h1'.cells = h1.cells) (heq2 : h2'.cells = h2.cells) :
    HeapSim ρ h1' h2' where
  wf1 := Heap.WF.of_cells_eq hs.wf1 heq1
  wf2 := Heap.WF.of_cells_eq hs.wf2 heq2
  domFwd := fun a b hab => by rw [heq1, heq2]; exact hs.domFwd a b hab
  covBwd := fun b hb => by rw [heq2] at hb; exact hs.covBwd b hb
  cellSim := fun a b c1 c2 hab hc1 hc2 =>
    hs.cellSim a b c1 c2 hab
      (by unfold Heap.get? at hc1 ⊢; rw [← heq1]; exact hc1)
      (by unfold Heap.get? at hc2 ⊢; rw [← heq2]; exact hc2)

/-- Identity heap bisimulation on any well-formed, pointer-closed heap `h`. -/
theorem HeapSim.refl {h : Heap} (hwf : h.WF) (hclosed : h.Closed) :
    HeapSim (AddrBij.id h.cells.length) h h where
  wf1 := hwf
  wf2 := hwf
  domFwd := by
    intro a b hab
    simp only [AddrBij.id] at hab
    split at hab
    · injection hab with hab; subst hab; exact ⟨‹_›, ‹_›⟩
    · cases hab
  covBwd := by
    intro b hb
    exact ⟨b, by simp [AddrBij.id, hb]⟩
  cellSim := by
    intro a b c1 c2 hab h1 h2
    simp only [AddrBij.id] at hab
    split at hab
    · injection hab with hab; subst hab
      rw [h1] at h2; injection h2 with h2; subst h2
      have hbd : c1.obj.Bounded h.cells.length := hclosed a c1 h1
      refine ⟨?_, rfl, rfl, rfl⟩
      cases hobj : c1.obj with
      | kLeaf t p => exact .kLeaf t p
      | kBigInt p => exact .kBigInt p
      | kBox ar rk fv =>
        rw [hobj] at hbd
        refine .kBox rk ?_
        cases fv with
        | v2 f0 f1 =>
          exact ⟨ValSim.refl_of_bounded hbd.1, ValSim.refl_of_bounded hbd.2⟩
        | v3 f0 f1 f2 =>
          exact ⟨ValSim.refl_of_bounded hbd.1,
                 ValSim.refl_of_bounded hbd.2.1,
                 ValSim.refl_of_bounded hbd.2.2⟩
    · cases hab

/-- Freshness lemma: under `HeapSim ρ h1 h2`, `h1.cells.length` is unmapped in `ρ.fwd`
    and `h2.cells.length` is unmapped in `ρ.bwd`. -/
theorem HeapSim.fresh_fwd {ρ : AddrBij} {h1 h2 : Heap} (hs : HeapSim ρ h1 h2) :
    ρ.fwd h1.cells.length = none := by
  cases h : ρ.fwd h1.cells.length with
  | none => rfl
  | some b =>
    have ⟨hlt, _⟩ := hs.domFwd _ _ h
    exact False.elim (Nat.lt_irrefl _ hlt)

theorem HeapSim.fresh_bwd {ρ : AddrBij} {h1 h2 : Heap} (hs : HeapSim ρ h1 h2) :
    ρ.bwd h2.cells.length = none := by
  cases h : ρ.bwd h2.cells.length with
  | none => rfl
  | some a =>
    have hf := ρ.bwd_fwd _ _ h
    have ⟨_, hlt⟩ := hs.domFwd _ _ hf
    exact False.elim (Nat.lt_irrefl _ hlt)

/-- Allocating an eliminated box ONLY on the original heap `h1` preserves `HeapSim ρ`! -/
theorem HeapSim.allocBox_left {ar : Arity} {ρ : AddrBij} {h1 h2 : Heap}
    (hs : HeapSim ρ h1 h2) (rcKinds : FieldVec SlotRcKind ar) (fields : FieldVec Val ar) :
    HeapSim ρ (h1.allocBox rcKinds fields).1 h2 where
  wf1 := Heap.allocBox_wf hs.wf1 rcKinds fields
  wf2 := hs.wf2
  domFwd := by
    intro a b hab
    have ⟨ha, hb⟩ := hs.domFwd a b hab
    refine ⟨?_, hb⟩
    unfold Heap.allocBox
    simp only [List.length_append, List.length_singleton]
    exact Nat.lt_succ_of_lt ha
  covBwd := hs.covBwd
  cellSim := by
    intro a b c1 c2 hab hg1 hg2
    have ⟨ha, _⟩ := hs.domFwd a b hab
    unfold Heap.allocBox Heap.get? at hg1
    simp only at hg1
    rw [list_concat_getElem?_lt _ _ _ ha] at hg1
    exact hs.cellSim a b c1 c2 hab hg1 hg2

/-- Synchronized `allocLeaf` on both heaps extends `ρ` and preserves `HeapSim`. -/
theorem HeapSim.allocLeaf_both {ρ : AddrBij} {h1 h2 : Heap} (hs : HeapSim ρ h1 h2)
    (tag : Nat) (payload : Int) :
    let r1 := h1.allocLeaf tag payload
    let r2 := h2.allocLeaf tag payload
    let ρ' := ρ.extend r1.2 r2.2 hs.fresh_fwd hs.fresh_bwd
    HeapSim ρ' r1.1 r2.1 ∧ ValSim ρ' (.vRcPtr r1.2) (.vRcPtr r2.2) := by
  dsimp only
  refine ⟨?_, .vRcPtr (by simp [AddrBij.extend, Heap.allocLeaf])⟩
  refine {
    wf1 := Heap.allocLeaf_wf hs.wf1 tag payload
    wf2 := Heap.allocLeaf_wf hs.wf2 tag payload
    domFwd := ?_
    covBwd := ?_
    cellSim := ?_
  }
  · intro a b hab
    simp only [AddrBij.extend, Heap.allocLeaf] at hab ⊢
    by_cases ha : a = h1.cells.length
    · subst ha
      simp only [↓reduceIte, Option.some.injEq] at hab
      subst hab
      simp
    · simp only [ha, ↓reduceIte] at hab
      have ⟨h1l, h2l⟩ := hs.domFwd a b hab
      simp only [List.length_append, List.length_singleton]
      exact ⟨Nat.lt_succ_of_lt h1l, Nat.lt_succ_of_lt h2l⟩
  · intro b hb
    simp only [Heap.allocLeaf, List.length_append, List.length_singleton] at hb
    by_cases hbeq : b = h2.cells.length
    · subst hbeq
      exact ⟨h1.cells.length, by simp [AddrBij.extend, Heap.allocLeaf]⟩
    · have hlt : b < h2.cells.length := by omega
      obtain ⟨a, ha⟩ := hs.covBwd b hlt
      exact ⟨a, by simp [AddrBij.extend, Heap.allocLeaf, hbeq, ha]⟩
  · intro a b c1 c2 hab hg1 hg2
    simp only [AddrBij.extend, Heap.allocLeaf] at hab
    by_cases ha : a = h1.cells.length
    · subst ha
      simp only [↓reduceIte, Option.some.injEq] at hab
      subst hab
      unfold Heap.allocLeaf Heap.get? at hg1 hg2
      simp only [list_concat_getElem?_eq, Option.some.injEq] at hg1 hg2
      subst hg1; subst hg2
      exact ⟨.kLeaf tag payload, rfl, rfl, rfl⟩
    · simp only [ha, ↓reduceIte] at hab
      have ⟨h1l, h2l⟩ := hs.domFwd a b hab
      unfold Heap.allocLeaf Heap.get? at hg1 hg2
      simp only at hg1 hg2
      rw [list_concat_getElem?_lt _ _ _ h1l] at hg1
      rw [list_concat_getElem?_lt _ _ _ h2l] at hg2
      exact (hs.cellSim a b c1 c2 hab hg1 hg2).extend

/-- Synchronized `allocBox` on both heaps (e.g. exit rematerialization) extends `ρ` and
    preserves `HeapSim`. -/
theorem HeapSim.allocBox_both {ar : Arity} {ρ : AddrBij} {h1 h2 : Heap} (hs : HeapSim ρ h1 h2)
    (rcKinds : FieldVec SlotRcKind ar) {f1 f2 : FieldVec Val ar}
    (hf : FieldVec.Rel (ValSim ρ) f1 f2) :
    let r1 := h1.allocBox rcKinds f1
    let r2 := h2.allocBox rcKinds f2
    let ρ' := ρ.extend r1.2 r2.2 hs.fresh_fwd hs.fresh_bwd
    HeapSim ρ' r1.1 r2.1 ∧ ValSim ρ' (.vRcPtr r1.2) (.vRcPtr r2.2) := by
  dsimp only
  refine ⟨?_, .vRcPtr (by simp [AddrBij.extend, Heap.allocBox])⟩
  refine {
    wf1 := Heap.allocBox_wf hs.wf1 rcKinds f1
    wf2 := Heap.allocBox_wf hs.wf2 rcKinds f2
    domFwd := ?_
    covBwd := ?_
    cellSim := ?_
  }
  · intro a b hab
    simp only [AddrBij.extend, Heap.allocBox] at hab ⊢
    by_cases ha : a = h1.cells.length
    · subst ha
      simp only [↓reduceIte, Option.some.injEq] at hab
      subst hab
      simp
    · simp only [ha, ↓reduceIte] at hab
      have ⟨h1l, h2l⟩ := hs.domFwd a b hab
      simp only [List.length_append, List.length_singleton]
      exact ⟨Nat.lt_succ_of_lt h1l, Nat.lt_succ_of_lt h2l⟩
  · intro b hb
    simp only [Heap.allocBox, List.length_append, List.length_singleton] at hb
    by_cases hbeq : b = h2.cells.length
    · subst hbeq
      exact ⟨h1.cells.length, by simp [AddrBij.extend, Heap.allocBox]⟩
    · have hlt : b < h2.cells.length := by omega
      obtain ⟨a, ha⟩ := hs.covBwd b hlt
      exact ⟨a, by simp [AddrBij.extend, Heap.allocBox, hbeq, ha]⟩
  · intro a b c1 c2 hab hg1 hg2
    simp only [AddrBij.extend, Heap.allocBox] at hab
    by_cases ha : a = h1.cells.length
    · subst ha
      simp only [↓reduceIte, Option.some.injEq] at hab
      subst hab
      unfold Heap.allocBox Heap.get? at hg1 hg2
      simp only [list_concat_getElem?_eq, Option.some.injEq] at hg1 hg2
      subst hg1; subst hg2
      refine ⟨?_, rfl, rfl, rfl⟩
      refine .kBox rcKinds ?_
      cases f1 with
      | v2 _ _ =>
        cases f2 with
        | v2 _ _ => exact ⟨hf.1.extend, hf.2.extend⟩
      | v3 _ _ _ =>
        cases f2 with
        | v3 _ _ _ => exact ⟨hf.1.extend, hf.2.1.extend, hf.2.2.extend⟩
    · simp only [ha, ↓reduceIte] at hab
      have ⟨h1l, h2l⟩ := hs.domFwd a b hab
      unfold Heap.allocBox Heap.get? at hg1 hg2
      simp only at hg1 hg2
      rw [list_concat_getElem?_lt _ _ _ h1l] at hg1
      rw [list_concat_getElem?_lt _ _ _ h2l] at hg2
      exact (hs.cellSim a b c1 c2 hab hg1 hg2).extend

/-- Commutation of `incAddr` on corresponding addresses `(a0, b0)`. -/
theorem HeapSim.incAddr_both {ρ : AddrBij} {h1 h2 : Heap} (hs : HeapSim ρ h1 h2)
    {a0 b0 : Addr} (hab0 : ρ.fwd a0 = some b0) :
    HeapSim ρ (h1.incAddr a0) (h2.incAddr b0) := by
  have ⟨ha0, hb0⟩ := hs.domFwd a0 b0 hab0
  have hc1 : h1.get? a0 = some h1.cells[a0] := List.getElem?_eq_getElem ha0
  have hc2 : h2.get? b0 = some h2.cells[b0] := List.getElem?_eq_getElem hb0
  have hcs := hs.cellSim a0 b0 _ _ hab0 hc1 hc2
  refine {
    wf1 := Heap.incAddr_wf hs.wf1 a0
    wf2 := Heap.incAddr_wf hs.wf2 b0
    domFwd := by
      intro a b hab
      rw [Heap.incAddr_len, Heap.incAddr_len]
      exact hs.domFwd a b hab
    covBwd := by
      intro b hb
      rw [Heap.incAddr_len] at hb
      exact hs.covBwd b hb
    cellSim := ?_
  }
  intro a b d1 d2 hab hd1 hd2
  unfold Heap.incAddr at hd1 hd2
  rw [hc1] at hd1; rw [hc2] at hd2
  cases hlv : h1.cells[a0].live with
  | false =>
    have hlv2 : h2.cells[b0].live = false := hcs.liveEq.symm.trans hlv
    simp only [hlv, hlv2, Bool.false_eq_true, ↓reduceIte] at hd1 hd2
    exact hs.cellSim a b d1 d2 hab hd1 hd2
  | true =>
    have hlv2 : h2.cells[b0].live = true := hcs.liveEq.symm.trans hlv
    simp only [hlv, hlv2, ↓reduceIte] at hd1 hd2
    unfold Heap.get? at hd1 hd2
    by_cases haeq : a = a0
    · subst haeq
      rw [hab0] at hab; injection hab with hab; subst hab
      rw [listSet_getElem?_eq _ _ _ ha0] at hd1
      rw [listSet_getElem?_eq _ _ _ hb0] at hd2
      injection hd1 with hd1; subst hd1
      injection hd2 with hd2; subst hd2
      refine ⟨hcs.objSim, ?_, rfl, ?_⟩
      · simp [hcs.rcEq]
      · simp only [HeapCell.netRc]
        have := hcs.netRcEq
        unfold HeapCell.netRc at this
        omega
    · have hbeq : b ≠ b0 := by
        intro h; subst h
        have h1' := ρ.fwd_bwd a b hab
        have h2' := ρ.fwd_bwd a0 b hab0
        rw [h1'] at h2'; injection h2' with h2'
        exact haeq h2'
      rw [listSet_getElem?_ne _ _ _ _ haeq] at hd1
      rw [listSet_getElem?_ne _ _ _ _ hbeq] at hd2
      exact hs.cellSim a b d1 d2 hab hd1 hd2

/-- Commutation of `decAddrLeaf` on corresponding addresses `(a0, b0)`. -/
theorem HeapSim.decAddrLeaf_both {ρ : AddrBij} {h1 h2 : Heap} (hs : HeapSim ρ h1 h2)
    {a0 b0 : Addr} (hab0 : ρ.fwd a0 = some b0) :
    HeapSim ρ (h1.decAddrLeaf a0) (h2.decAddrLeaf b0) := by
  have ⟨ha0, hb0⟩ := hs.domFwd a0 b0 hab0
  have hc1 : h1.get? a0 = some h1.cells[a0] := List.getElem?_eq_getElem ha0
  have hc2 : h2.get? b0 = some h2.cells[b0] := List.getElem?_eq_getElem hb0
  have hcs := hs.cellSim a0 b0 _ _ hab0 hc1 hc2
  refine {
    wf1 := Heap.decAddrLeaf_wf hs.wf1 a0
    wf2 := Heap.decAddrLeaf_wf hs.wf2 b0
    domFwd := by
      intro a b hab
      rw [Heap.decAddrLeaf_len, Heap.decAddrLeaf_len]
      exact hs.domFwd a b hab
    covBwd := by
      intro b hb
      rw [Heap.decAddrLeaf_len] at hb
      exact hs.covBwd b hb
    cellSim := ?_
  }
  intro a b d1 d2 hab hd1 hd2
  unfold Heap.decAddrLeaf at hd1 hd2
  rw [hc1] at hd1; rw [hc2] at hd2
  cases hlv : h1.cells[a0].live with
  | false =>
    have hlv2 : h2.cells[b0].live = false := hcs.liveEq.symm.trans hlv
    simp only [hlv, hlv2, Bool.false_eq_true, ↓reduceIte] at hd1 hd2
    exact hs.cellSim a b d1 d2 hab hd1 hd2
  | true =>
    have hlv2 : h2.cells[b0].live = true := hcs.liveEq.symm.trans hlv
    simp only [hlv, hlv2, ↓reduceIte] at hd1 hd2
    unfold Heap.get? at hd1 hd2
    by_cases haeq : a = a0
    · subst haeq
      rw [hab0] at hab; injection hab with hab; subst hab
      rw [listSet_getElem?_eq _ _ _ ha0] at hd1
      rw [listSet_getElem?_eq _ _ _ hb0] at hd2
      injection hd1 with hd1; subst hd1
      injection hd2 with hd2; subst hd2
      refine ⟨hcs.objSim, ?_, ?_, ?_⟩
      · simp [hcs.rcEq]
      · simp [hcs.rcEq]
      · simp only [HeapCell.netRc]
        have := hcs.netRcEq
        unfold HeapCell.netRc at this
        omega
    · have hbeq : b ≠ b0 := by
        intro h; subst h
        have h1' := ρ.fwd_bwd a b hab
        have h2' := ρ.fwd_bwd a0 b hab0
        rw [h1'] at h2'; injection h2' with h2'
        exact haeq h2'
      rw [listSet_getElem?_ne _ _ _ _ haeq] at hd1
      rw [listSet_getElem?_ne _ _ _ _ hbeq] at hd2
      exact hs.cellSim a b d1 d2 hab hd1 hd2

/-- Commutation of `dropChildCell` on corresponding values `v1, v2`. -/
theorem HeapSim.dropChildCell_both {ρ : AddrBij} {h1 h2 : Heap} (hs : HeapSim ρ h1 h2)
    (rk : SlotRcKind) {v1 v2 : Val} (hv : ValSim ρ v1 v2) :
    HeapSim ρ (h1.dropChildCell rk v1) (h2.dropChildCell rk v2) := by
  cases rk with
  | rcNone => exact hs
  | rcPtr =>
    cases hv with
    | vI64 _ => exact hs
    | vF64 _ => exact hs
    | vBigInt _ => exact hs
    | vRcPtr hab0 =>
      rename_i a0 b0
      exact HeapSim.of_cells_eq (hs.decAddrLeaf_both hab0)
        (Heap.dropChildCell_cells_rcPtr h1 a0)
        (Heap.dropChildCell_cells_rcPtr h2 b0)
  | rcInt =>
    cases hv with
    | vI64 _ => exact hs
    | vF64 _ => exact hs
    | vRcPtr _ => exact hs
    | vBigInt hab0 =>
      rename_i a0 b0
      exact HeapSim.of_cells_eq (hs.decAddrLeaf_both hab0)
        (Heap.dropChildCell_cells_rcInt h1 a0)
        (Heap.dropChildCell_cells_rcInt h2 b0)

/-- Commutation of `rcDupPtr` on bisimilar values. -/
theorem HeapSim.rcDupPtr_both {ρ : AddrBij} {h1 h2 : Heap} (hs : HeapSim ρ h1 h2)
    {v1 v2 : Val} (hv : ValSim ρ v1 v2) :
    HeapSim ρ (h1.rcDupPtr v1) (h2.rcDupPtr v2) := by
  cases hv with
  | vI64 _ => exact HeapSim.of_cells_eq hs rfl rfl
  | vF64 _ => exact HeapSim.of_cells_eq hs rfl rfl
  | vBigInt _ => exact HeapSim.of_cells_eq hs rfl rfl
  | vRcPtr hab => exact hs.incAddr_both hab

/-- Commutation of `rcDupInt` on bisimilar values. -/
theorem HeapSim.rcDupInt_both {ρ : AddrBij} {h1 h2 : Heap} (hs : HeapSim ρ h1 h2)
    {v1 v2 : Val} (hv : ValSim ρ v1 v2) :
    HeapSim ρ (h1.rcDupInt v1) (h2.rcDupInt v2) := by
  cases hv with
  | vI64 _ => exact HeapSim.of_cells_eq hs rfl rfl
  | vF64 _ => exact HeapSim.of_cells_eq hs rfl rfl
  | vRcPtr _ => exact HeapSim.of_cells_eq hs rfl rfl
  | vBigInt hab => exact hs.incAddr_both hab

/-- Commutation of `rcDropInt` on bisimilar values. -/
theorem HeapSim.rcDropInt_both {ρ : AddrBij} {h1 h2 : Heap} (hs : HeapSim ρ h1 h2)
    {v1 v2 : Val} (hv : ValSim ρ v1 v2) :
    HeapSim ρ (h1.rcDropInt v1) (h2.rcDropInt v2) := by
  cases hv with
  | vI64 _ => exact HeapSim.of_cells_eq hs rfl rfl
  | vF64 _ => exact HeapSim.of_cells_eq hs rfl rfl
  | vRcPtr _ => exact HeapSim.of_cells_eq hs rfl rfl
  | vBigInt hab => exact hs.decAddrLeaf_both hab

/-- Commutation of `dropBoxChildren` on bisimilar field vectors. -/
theorem HeapSim.dropBoxChildren_both {ar : Arity} {ρ : AddrBij} {h1 h2 : Heap}
    (hs : HeapSim ρ h1 h2) (rcKinds : FieldVec SlotRcKind ar)
    {f1 f2 : FieldVec Val ar} (hf : FieldVec.Rel (ValSim ρ) f1 f2) :
    HeapSim ρ (h1.dropBoxChildren rcKinds f1) (h2.dropBoxChildren rcKinds f2) := by
  cases rcKinds with
  | v2 k0 k1 =>
    cases f1 with
    | v2 a0 a1 =>
      cases f2 with
      | v2 b0 b1 =>
        exact (hs.dropChildCell_both k0 hf.1).dropChildCell_both k1 hf.2
  | v3 k0 k1 k2 =>
    cases f1 with
    | v3 a0 a1 a2 =>
      cases f2 with
      | v3 b0 b1 b2 =>
        exact ((hs.dropChildCell_both k0 hf.1).dropChildCell_both k1 hf.2.1).dropChildCell_both k2 hf.2.2

/-- Commutation of `rcDropPtr` on bisimilar values (including cascading box drops!). -/
theorem HeapSim.rcDropPtr_both {ρ : AddrBij} {h1 h2 : Heap} (hs : HeapSim ρ h1 h2)
    {v1 v2 : Val} (hv : ValSim ρ v1 v2) :
    HeapSim ρ (h1.rcDropPtr v1) (h2.rcDropPtr v2) := by
  cases hv with
  | vI64 _ => exact HeapSim.of_cells_eq hs rfl rfl
  | vF64 _ => exact HeapSim.of_cells_eq hs rfl rfl
  | vBigInt _ => exact HeapSim.of_cells_eq hs rfl rfl
  | vRcPtr hab0 =>
    rename_i a0 b0
    have ⟨ha0, hb0⟩ := hs.domFwd a0 b0 hab0
    have hc1 : h1.get? a0 = some h1.cells[a0] := List.getElem?_eq_getElem ha0
    have hc2 : h2.get? b0 = some h2.cells[b0] := List.getElem?_eq_getElem hb0
    have hcs := hs.cellSim a0 b0 _ _ hab0 hc1 hc2
    have hdec := hs.decAddrLeaf_both hab0
    dsimp only [Heap.rcDropPtr]
    rw [hc1, hc2]
    cases hlv : h1.cells[a0].live with
    | false =>
      have hlv2 : h2.cells[b0].live = false := hcs.liveEq.symm.trans hlv
      simp only [hlv, hlv2, Bool.false_eq_true, ↓reduceIte]
      exact HeapSim.of_cells_eq hs rfl rfl
    | true =>
      have hlv2 : h2.cells[b0].live = true := hcs.liveEq.symm.trans hlv
      simp only [hlv, hlv2, ↓reduceIte]
      have hstep1 : HeapSim ρ (h1.decAddrLeaf a0) (h2.decAddrLeaf b0) := hdec
      have heq1 : (Heap.mk (listSet h1.cells a0 { h1.cells[a0] with
          rc := h1.cells[a0].rc - 1,
          live := decide (0 < h1.cells[a0].rc - 1),
          drops := h1.cells[a0].drops + 1 })
          h1.boxAllocs (h1.rcOps + 1)) = h1.decAddrLeaf a0 := by
        dsimp only [Heap.decAddrLeaf]; rw [hc1]; simp [hlv]
      have heq2 : (Heap.mk (listSet h2.cells b0 { h2.cells[b0] with
          rc := h2.cells[b0].rc - 1,
          live := decide (0 < h2.cells[b0].rc - 1),
          drops := h2.cells[b0].drops + 1 })
          h2.boxAllocs (h2.rcOps + 1)) = h2.decAddrLeaf b0 := by
        dsimp only [Heap.decAddrLeaf]; rw [hc2]; simp [hlv2]
      rw [heq1, heq2, hcs.rcEq]
      cases hzero : (h2.cells[b0].rc - 1 == 0) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hstep1
      | true =>
        simp only [↓reduceIte]
        have hobj := hcs.objSim
        generalize h1.cells[a0].obj = o1 at hobj ⊢
        generalize h2.cells[b0].obj = o2 at hobj ⊢
        cases hobj with
        | kLeaf _ _ => exact hstep1
        | kBigInt _ => exact hstep1
        | kBox rcKinds hf => exact hstep1.dropBoxChildren_both rcKinds hf

/-- Commutation of `loadField` on bisimilar box pointers. -/
theorem HeapSim.loadField_both {ρ : AddrBij} {h1 h2 : Heap} (hs : HeapSim ρ h1 h2)
    {a0 b0 : Addr} (hab0 : ρ.fwd a0 = some b0) (k : Nat) :
    (h1.loadField a0 k = none ∧ h2.loadField b0 k = none) ∨
    (∃ v1 v2, h1.loadField a0 k = some v1 ∧ h2.loadField b0 k = some v2 ∧ ValSim ρ v1 v2) := by
  have ⟨ha0, hb0⟩ := hs.domFwd a0 b0 hab0
  have hc1 : h1.get? a0 = some h1.cells[a0] := List.getElem?_eq_getElem ha0
  have hc2 : h2.get? b0 = some h2.cells[b0] := List.getElem?_eq_getElem hb0
  have hcs := hs.cellSim a0 b0 _ _ hab0 hc1 hc2
  unfold Heap.loadField
  rw [hc1, hc2]
  cases hlv : h1.cells[a0].live with
  | false =>
    have hlv2 : h2.cells[b0].live = false := hcs.liveEq.symm.trans hlv
    simp [hlv, hlv2]
  | true =>
    have hlv2 : h2.cells[b0].live = true := hcs.liveEq.symm.trans hlv
    simp only [hlv, hlv2, ↓reduceIte]
    have hobj := hcs.objSim
    generalize h1.cells[a0].obj = o1 at hobj ⊢
    generalize h2.cells[b0].obj = o2 at hobj ⊢
    cases hobj with
    | kLeaf _ _ => exact Or.inl ⟨rfl, rfl⟩
    | kBigInt _ => exact Or.inl ⟨rfl, rfl⟩
    | kBox _ hf =>
      rename_i ar _ f1 f2
      by_cases hk : k < ar.width
      · simp only [hk, ↓reduceIte]
        exact Or.inr ⟨f1.getD k .zero, f2.getD k .zero, rfl, rfl,
          FieldVec.rel_getD hf k .zero .zero hk⟩
      · simp [hk]

/-- Slot-stealing cancellation lemma on `HeapSim`:
    On the original heap `h1`, performing `incAddr a0` followed by `decAddrLeaf a0`
    on a live address `a0` leaves `HeapSim ρ` invariant with `h2` unchanged! -/
theorem HeapSim.inc_dec_cancel_left {ρ : AddrBij} {h1 h2 : Heap} (hs : HeapSim ρ h1 h2)
    {a0 : Addr} {c0 : HeapCell} (hc0 : h1.get? a0 = some c0) (hlive : c0.live = true) :
    HeapSim ρ ((h1.incAddr a0).decAddrLeaf a0) h2 where
  wf1 := Heap.decAddrLeaf_wf (Heap.incAddr_wf hs.wf1 a0) a0
  wf2 := hs.wf2
  domFwd := by
    intro a b hab
    rw [Heap.decAddrLeaf_len, Heap.incAddr_len]
    exact hs.domFwd a b hab
  covBwd := hs.covBwd
  cellSim := by
    intro a b d1 d2 hab hd1 hd2
    by_cases ha : a = a0
    · subst ha
      have hcan := Heap.decAddrLeaf_incAddr_cell hs.wf1 hc0 hlive
      rw [hcan] at hd1
      injection hd1 with hd1
      subst hd1
      have hcs := hs.cellSim a b c0 d2 hab hc0 hd2
      refine ⟨hcs.objSim, hcs.rcEq, hcs.liveEq, ?_⟩
      simp only [HeapCell.netRc]
      have := hcs.netRcEq
      unfold HeapCell.netRc at this
      omega
    · have hoth := Heap.decAddrLeaf_incAddr_other hc0 hlive a ha
      rw [hoth] at hd1
      exact hs.cellSim a b d1 d2 hab hd1 hd2

/-- Updating an unmapped cell `bp` (`ρ.fwd bp = none`) on `h1` to a well-formed cell
    preserves `HeapSim ρ`. -/
theorem HeapSim.set_unmapped_left {ρ : AddrBij} {h1 h2 : Heap} (hs : HeapSim ρ h1 h2)
    {bp : Addr} {c' : HeapCell} (hunmap : ρ.fwd bp = none) (hc' : c'.WF) (ops : Nat) :
    HeapSim ρ { cells := listSet h1.cells bp c', boxAllocs := h1.boxAllocs, rcOps := ops } h2 where
  wf1 := by
    intro a c hc
    by_cases ha : a = bp
    · subst ha
      by_cases hlt : a < h1.cells.length
      · rw [listSet_getElem?_eq _ _ _ hlt] at hc
        injection hc with hc; subst hc; exact hc'
      · have hge : (listSet h1.cells a c').length ≤ a := by rw [listSet_length]; exact Nat.le_of_not_lt hlt
        rw [List.getElem?_eq_none hge] at hc
        cases hc
    · rw [listSet_getElem?_ne _ _ _ _ ha] at hc
      exact hs.wf1 a c hc
  wf2 := hs.wf2
  domFwd := by
    intro a b hab
    rw [listSet_length]
    exact hs.domFwd a b hab
  covBwd := hs.covBwd
  cellSim := by
    intro a b c1 c2 hab hc1 hc2
    have hne : a ≠ bp := by
      intro heq; subst heq; rw [hunmap] at hab; cases hab
    unfold Heap.get? at hc1
    simp only at hc1
    rw [listSet_getElem?_ne _ _ _ _ hne] at hc1
    exact hs.cellSim a b c1 c2 hab hc1 hc2

/-- Dropping an unmapped (eliminated) box at address `bp` on `h1` (with `rc = 1, live = true`)
    reduces to dropping its children via `dropBoxChildren` on a heap `h1'` that is still
    `HeapSim ρ` to `h2`! -/
theorem HeapSim.rcDropPtr_unmapped_box_left {ar : Arity} {ρ : AddrBij} {h1 h2 : Heap}
    (hs : HeapSim ρ h1 h2) {bp : Addr} {rcKinds : FieldVec SlotRcKind ar}
    {fields : FieldVec Val ar} {c : HeapCell}
    (hunmap : ρ.fwd bp = none)
    (hget : h1.get? bp = some c)
    (hobj : c.obj = .kBox ar rcKinds fields)
    (hrc1 : c.rc = 1)
    (hlive : c.live = true) :
    ∃ h1' : Heap,
      h1.rcDropPtr (.vRcPtr bp) = h1'.dropBoxChildren rcKinds fields ∧
      HeapSim ρ h1' h2 ∧
      h1'.boxAllocs = h1.boxAllocs ∧
      h1'.rcOps = h1.rcOps + 1 := by
  let c' : HeapCell := { c with rc := 0, live := false, drops := c.drops + 1 }
  let h1' : Heap := { cells := listSet h1.cells bp c', boxAllocs := h1.boxAllocs, rcOps := h1.rcOps + 1 }
  have hc'_wf : c'.WF := by
    have h0 := hs.wf1 bp c hget
    obtain ⟨hbal, _⟩ := h0
    refine ⟨by dsimp [c']; omega, rfl⟩
  refine ⟨h1', ?_, hs.set_unmapped_left hunmap hc'_wf (h1.rcOps + 1), rfl, rfl⟩
  dsimp only [Heap.rcDropPtr]
  rw [hget]
  simp only [hlive, ↓reduceIte, hrc1, Nat.sub_self, beq_self_eq_true, hobj, h1', c']
  rfl

/-- Commutation between `dropChildCell` on `h1` and explicit `emitSlotDrop` on `h2`
    when a non-box leaf pointer, BigInt, or scalar field is dropped. -/
theorem HeapSim.dropChildCell_vs_emitSlotDrop {ρ : AddrBij} {h1 h2 : Heap}
    (hs : HeapSim ρ h1 h2) (rk : SlotRcKind) {v1 v2 : Val} (hv : ValSim ρ v1 v2)
    (hnonbox : ∀ a c, v2 = .vRcPtr a → h2.get? a = some c → ∀ ar rks fs, c.obj ≠ .kBox ar rks fs) :
    HeapSim ρ (h1.dropChildCell rk v1) (h2.emitSlotDrop rk v2) := by
  cases rk with
  | rcNone => exact hs
  | rcInt =>
    cases hv with
    | vI64 _ => exact HeapSim.of_cells_eq hs rfl rfl
    | vF64 _ => exact HeapSim.of_cells_eq hs rfl rfl
    | vRcPtr _ => exact HeapSim.of_cells_eq hs rfl rfl
    | vBigInt hab =>
      rename_i a b
      exact HeapSim.of_cells_eq (hs.decAddrLeaf_both hab)
        (Heap.dropChildCell_cells_rcInt h1 a) rfl
  | rcPtr =>
    cases hv with
    | vI64 _ => exact HeapSim.of_cells_eq hs rfl rfl
    | vF64 _ => exact HeapSim.of_cells_eq hs rfl rfl
    | vBigInt _ => exact HeapSim.of_cells_eq hs rfl rfl
    | vRcPtr hab =>
      rename_i a b
      have heq2 : (h2.rcDropPtr (.vRcPtr b)).cells = (h2.decAddrLeaf b).cells := by
        dsimp only [Heap.rcDropPtr, Heap.decAddrLeaf]
        cases hgb : h2.get? b with
        | none => rfl
        | some c =>
          dsimp only []
          cases c.live with
          | false => rfl
          | true =>
            simp only [↓reduceIte]
            split
            · cases hobj : c.obj with
              | kLeaf _ _ => rfl
              | kBigInt _ => rfl
              | kBox ar rks fs => exact False.elim (hnonbox b c rfl hgb ar rks fs hobj)
            · rfl
      exact HeapSim.of_cells_eq (hs.decAddrLeaf_both hab)
        (Heap.dropChildCell_cells_rcPtr h1 a) heq2

/-! ============================================================================
    Part 4: Multi-Block Diamond CFG Semantics, Pure/Mixed PHI-SROA Analysis & Rewrite
    ============================================================================ -/

/-- Pending-RC-delta heap bisimulation generalizing `HeapSim` with an integer
    per-address RC offset `δ : Addr → Int`. When `δ = fun _ => 0`, `HeapSimDelta`
    collapses to exact `HeapSim` (identical `rc`, `live`, and `netRc` on every
    non-eliminated heap cell), while handling arbitrary aliasing between fields
    of 2/3-field structs without combinatorial case splits. -/
structure HeapSimDelta (ρ : AddrBij) (δ : Addr → Int) (h1 h2 : Heap) : Prop where
  wf1     : h1.WF
  wf2     : h2.WF
  domFwd  : ∀ a b, ρ.fwd a = some b → a < h1.cells.length ∧ b < h2.cells.length
  covBwd  : ∀ b, b < h2.cells.length → ∃ a, ρ.bwd b = some a
  cellSim : ∀ a b c1 c2, ρ.fwd a = some b → h1.get? a = some c1 → h2.get? b = some c2 →
              ObjSim ρ c1.obj c2.obj ∧
              (c1.rc : Int) = (c2.rc : Int) + δ a ∧
              c1.netRc = c2.netRc + δ a

/-- Pointwise delta bump at address `a0` by `d : Int`. -/
def deltaAdd (δ : Addr → Int) (a0 : Addr) (d : Int) : Addr → Int :=
  fun a => if a = a0 then δ a + d else δ a

theorem HeapSim.toDelta {ρ : AddrBij} {h1 h2 : Heap} (hs : HeapSim ρ h1 h2) :
    HeapSimDelta ρ (fun _ => 0) h1 h2 where
  wf1 := hs.wf1
  wf2 := hs.wf2
  domFwd := hs.domFwd
  covBwd := hs.covBwd
  cellSim := by
    intro a b c1 c2 hab hc1 hc2
    have hcs := hs.cellSim a b c1 c2 hab hc1 hc2
    exact ⟨hcs.objSim, by simp [hcs.rcEq], by simp [hcs.netRcEq]⟩

theorem HeapSimDelta.toHeapSim {ρ : AddrBij} {δ : Addr → Int} {h1 h2 : Heap}
    (hs : HeapSimDelta ρ δ h1 h2) (hzero : ∀ a, δ a = 0) :
    HeapSim ρ h1 h2 where
  wf1 := hs.wf1
  wf2 := hs.wf2
  domFwd := hs.domFwd
  covBwd := hs.covBwd
  cellSim := by
    intro a b c1 c2 hab hc1 hc2
    obtain ⟨hobj, hrc, hnet⟩ := hs.cellSim a b c1 c2 hab hc1 hc2
    have hz := hzero a
    rw [hz, Int.add_zero] at hrc hnet
    have hrcNat : c1.rc = c2.rc := Int.ofNat.inj hrc
    have hwf1 := hs.wf1 a c1 hc1
    have hwf2 := hs.wf2 b c2 hc2
    exact ⟨hobj, hrcNat, (HeapCell.eq_rc_implies_eq_live_netRc hwf1 hwf2 hrcNat).1, hnet⟩

theorem HeapSimDelta.of_cells_eq {ρ : AddrBij} {δ : Addr → Int} {h1 h2 h1' h2' : Heap}
    (hs : HeapSimDelta ρ δ h1 h2) (heq1 : h1'.cells = h1.cells) (heq2 : h2'.cells = h2.cells) :
    HeapSimDelta ρ δ h1' h2' where
  wf1 := Heap.WF.of_cells_eq hs.wf1 heq1
  wf2 := Heap.WF.of_cells_eq hs.wf2 heq2
  domFwd := fun a b hab => by rw [heq1, heq2]; exact hs.domFwd a b hab
  covBwd := fun b hb => by rw [heq2] at hb; exact hs.covBwd b hb
  cellSim := fun a b c1 c2 hab hc1 hc2 =>
    hs.cellSim a b c1 c2 hab
      (by unfold Heap.get? at hc1 ⊢; rw [← heq1]; exact hc1)
      (by unfold Heap.get? at hc2 ⊢; rw [← heq2]; exact hc2)

theorem HeapSimDelta.congr_delta {ρ : AddrBij} {δ1 δ2 : Addr → Int} {h1 h2 : Heap}
    (hs : HeapSimDelta ρ δ1 h1 h2) (heq : ∀ a, δ1 a = δ2 a) :
    HeapSimDelta ρ δ2 h1 h2 where
  wf1 := hs.wf1
  wf2 := hs.wf2
  domFwd := hs.domFwd
  covBwd := hs.covBwd
  cellSim := fun a b c1 c2 hab hc1 hc2 => by
    have h := hs.cellSim a b c1 c2 hab hc1 hc2
    rw [heq a] at h
    exact h

/-- `incAddr a0` on the left heap `h1` adds `+1` to `δ a0` when `a0` is live in `h1`. -/
theorem HeapSimDelta.incAddr_left {ρ : AddrBij} {δ : Addr → Int} {h1 h2 : Heap}
    (hs : HeapSimDelta ρ δ h1 h2) {a0 : Addr} {c0 : HeapCell}
    (hc0 : h1.get? a0 = some c0) (hlive : c0.live = true) :
    HeapSimDelta ρ (deltaAdd δ a0 1) (h1.incAddr a0) h2 where
  wf1 := Heap.incAddr_wf hs.wf1 a0
  wf2 := hs.wf2
  domFwd := fun a b hab => by rw [Heap.incAddr_len]; exact hs.domFwd a b hab
  covBwd := hs.covBwd
  cellSim := by
    intro a b d1 d2 hab hd1 hd2
    have hlt := list_lt_of_getElem?_eq_some hc0
    dsimp only [Heap.incAddr] at hd1
    rw [hc0] at hd1
    simp only [hlive, ↓reduceIte] at hd1
    unfold Heap.get? at hd1
    dsimp only [] at hd1
    by_cases ha : a = a0
    · subst ha
      rw [listSet_getElem?_eq _ _ _ hlt] at hd1
      injection hd1 with hd1; subst hd1
      obtain ⟨hobj, hrc, hnet⟩ := hs.cellSim a b c0 d2 hab hc0 hd2
      refine ⟨hobj, ?_, ?_⟩
      · simp only [deltaAdd, ↓reduceIte]; omega
      · simp only [deltaAdd, ↓reduceIte, HeapCell.netRc]
        unfold HeapCell.netRc at hnet
        omega
    · rw [listSet_getElem?_ne _ _ _ _ ha] at hd1
      obtain ⟨hobj, hrc, hnet⟩ := hs.cellSim a b d1 d2 hab hd1 hd2
      refine ⟨hobj, ?_, ?_⟩
      · simp only [deltaAdd, ha, ↓reduceIte]; exact hrc
      · simp only [deltaAdd, ha, ↓reduceIte]; exact hnet

/-- `decAddrLeaf a0` on the left heap `h1` adds `-1` to `δ a0` when `a0` is live in `h1`. -/
theorem HeapSimDelta.decAddrLeaf_left {ρ : AddrBij} {δ : Addr → Int} {h1 h2 : Heap}
    (hs : HeapSimDelta ρ δ h1 h2) {a0 : Addr} {c0 : HeapCell}
    (hc0 : h1.get? a0 = some c0) (hlive : c0.live = true) :
    HeapSimDelta ρ (deltaAdd δ a0 (-1)) (h1.decAddrLeaf a0) h2 where
  wf1 := Heap.decAddrLeaf_wf hs.wf1 a0
  wf2 := hs.wf2
  domFwd := fun a b hab => by rw [Heap.decAddrLeaf_len]; exact hs.domFwd a b hab
  covBwd := hs.covBwd
  cellSim := by
    intro a b d1 d2 hab hd1 hd2
    have hlt := list_lt_of_getElem?_eq_some hc0
    have hpos : 0 < c0.rc := by
      have hlv := (hs.wf1 a0 c0 hc0).2
      rw [hlive] at hlv
      exact of_decide_eq_true hlv.symm
    dsimp only [Heap.decAddrLeaf] at hd1
    rw [hc0] at hd1
    simp only [hlive, ↓reduceIte] at hd1
    unfold Heap.get? at hd1
    dsimp only [] at hd1
    by_cases ha : a = a0
    · subst ha
      rw [listSet_getElem?_eq _ _ _ hlt] at hd1
      injection hd1 with hd1; subst hd1
      obtain ⟨hobj, hrc, hnet⟩ := hs.cellSim a b c0 d2 hab hc0 hd2
      refine ⟨hobj, ?_, ?_⟩
      · simp only [deltaAdd, ↓reduceIte]; omega
      · simp only [deltaAdd, ↓reduceIte, HeapCell.netRc]
        unfold HeapCell.netRc at hnet
        omega
    · rw [listSet_getElem?_ne _ _ _ _ ha] at hd1
      obtain ⟨hobj, hrc, hnet⟩ := hs.cellSim a b d1 d2 hab hd1 hd2
      refine ⟨hobj, ?_, ?_⟩
      · simp only [deltaAdd, ha, ↓reduceIte]; exact hrc
      · simp only [deltaAdd, ha, ↓reduceIte]; exact hnet

/-- `decAddrLeaf b0` on the right heap `h2` adds `+1` to `δ a0` when `ρ.fwd a0 = some b0`
    and `b0` is live in `h2`. -/
theorem HeapSimDelta.decAddrLeaf_right {ρ : AddrBij} {δ : Addr → Int} {h1 h2 : Heap}
    (hs : HeapSimDelta ρ δ h1 h2) {a0 b0 : Addr} {c2 : HeapCell}
    (hab0 : ρ.fwd a0 = some b0) (hc2 : h2.get? b0 = some c2) (hlive : c2.live = true) :
    HeapSimDelta ρ (deltaAdd δ a0 1) h1 (h2.decAddrLeaf b0) where
  wf1 := hs.wf1
  wf2 := Heap.decAddrLeaf_wf hs.wf2 b0
  domFwd := fun a b hab => by rw [Heap.decAddrLeaf_len]; exact hs.domFwd a b hab
  covBwd := fun b hb => by rw [Heap.decAddrLeaf_len] at hb; exact hs.covBwd b hb
  cellSim := by
    intro a b d1 d2 hab hd1 hd2
    have hlt := list_lt_of_getElem?_eq_some hc2
    have hpos : 0 < c2.rc := by
      have hlv := (hs.wf2 b0 c2 hc2).2
      rw [hlive] at hlv
      exact of_decide_eq_true hlv.symm
    dsimp only [Heap.decAddrLeaf] at hd2
    rw [hc2] at hd2
    simp only [hlive, ↓reduceIte] at hd2
    unfold Heap.get? at hd2
    dsimp only [] at hd2
    by_cases ha : a = a0
    · subst ha
      rw [hab0] at hab; injection hab with hab; subst hab
      rw [listSet_getElem?_eq _ _ _ hlt] at hd2
      injection hd2 with hd2; subst hd2
      obtain ⟨hobj, hrc, hnet⟩ := hs.cellSim a b0 d1 c2 hab0 hd1 hc2
      refine ⟨hobj, ?_, ?_⟩
      · simp only [deltaAdd, ↓reduceIte]; omega
      · simp only [deltaAdd, ↓reduceIte, HeapCell.netRc]
        unfold HeapCell.netRc at hnet
        omega
    · have hbeq : b ≠ b0 := by
        intro h; subst h
        have h1' := ρ.fwd_bwd a b hab
        have h2' := ρ.fwd_bwd a0 b hab0
        rw [h1'] at h2'; injection h2' with h2'
        exact ha h2'
      rw [listSet_getElem?_ne _ _ _ _ hbeq] at hd2
      obtain ⟨hobj, hrc, hnet⟩ := hs.cellSim a b d1 d2 hab hd1 hd2
      refine ⟨hobj, ?_, ?_⟩
      · simp only [deltaAdd, ha, ↓reduceIte]; exact hrc
      · simp only [deltaAdd, ha, ↓reduceIte]; exact hnet

/-- Simultaneous `decAddrLeaf a0` on `h1` and `decAddrLeaf b0` on `h2` preserves `δ`
    whenever both are live! -/
theorem HeapSimDelta.decAddrLeaf_both_live {ρ : AddrBij} {δ : Addr → Int} {h1 h2 : Heap}
    (hs : HeapSimDelta ρ δ h1 h2) {a0 b0 : Addr} {c1 c2 : HeapCell}
    (hab0 : ρ.fwd a0 = some b0)
    (hc1 : h1.get? a0 = some c1) (hl1 : c1.live = true)
    (hc2 : h2.get? b0 = some c2) (hl2 : c2.live = true) :
    HeapSimDelta ρ δ (h1.decAddrLeaf a0) (h2.decAddrLeaf b0) := by
  have h1' := hs.decAddrLeaf_left hc1 hl1
  have h2' := h1'.decAddrLeaf_right hab0 hc2 hl2
  exact h2'.congr_delta (fun a => by
    unfold deltaAdd
    by_cases ha : a = a0 <;> simp [ha] <;> omega)

/-- Incoming edge into a diamond PHI merge block (`PhiEdge` in `ir_opt_sroa_phi_analyze.zed`). -/
inductive DiamondEdge (ar : Arity) where
  | localEdge (am : AllocMeta ar) (fields : FieldVec Val ar) (hints : FieldVec NonBiHint ar)
  | nonLocalEdge (boxAddr : Addr)
  deriving DecidableEq, Repr

def DiamondEdge.isLocal {ar : Arity} : DiamondEdge ar → Bool
  | .localEdge _ _ _ => true
  | .nonLocalEdge _  => false

/-- Merge-block usage & guard metadata (`PhiPlan` + `scan_phi_merge`). -/
structure DiamondMerge (ar : Arity) where
  used                : FieldVec Bool ar
  tys                 : FieldVec SlotTy ar
  dups                : FieldVec DupKind ar
  hasDrop             : Bool
  phiEscapes          : Bool
  hasPostDropUse      : Bool
  hasInterveningStore : Bool
  isCryptosafe        : Bool
  deriving DecidableEq, Repr

/-- Complete 2/3-field diamond CFG candidate for multi-block pure/mixed PHI-SROA. -/
structure DiamondCfg (ar : Arity) where
  edgeL    : DiamondEdge ar
  edgeR    : DiamondEdge ar
  merge    : DiamondMerge ar
  hasRdrop : Bool
  hasIdrop : Bool
  deriving DecidableEq, Repr

/-- Per-slot static compatibility check mirroring lines 331–360 of `ir_opt_sroa_phi_analyze.zed`. -/
def slotCompat (m : AllocMeta ar) (hasRdrop hasIdrop : Bool)
    (used : Bool) (ty : SlotTy) (dk : DupKind)
    (v : Val) (hint : NonBiHint) (sl : Nat) : Bool :=
  let isRc := bitSet m.ptrMask sl
  let isIm := slotIsIm m hasIdrop ty hint sl
  if used then
    (v.slotTy == ty) &&
    (if isRc then dk == .dupPtr
     else if isIm then dk == .dupInt
     else (dk == .dupNone) || (dk == .dupInt && ty == .tyI64 && hint.isNonBi))
  else if isRc then
    (v.slotTy == .tyI64) && hasRdrop
  else if isIm then
    (v.slotTy == .tyI64) && hasIdrop
  else
    true

/-- Checks all 2 or 3 slots of a local edge against merge-block expectations. -/
def localEdgeSlotsCompat {ar : Arity} (m : AllocMeta ar) (hasRdrop hasIdrop : Bool)
    (merge : DiamondMerge ar) (fields : FieldVec Val ar) (hints : FieldVec NonBiHint ar) : Bool :=
  match ar, m, merge.used, merge.tys, merge.dups, fields, hints with
  | .two, m, .v2 u0 u1, .v2 t0 t1, .v2 d0 d1, .v2 v0 v1, .v2 h0 h1 =>
    slotCompat m hasRdrop hasIdrop u0 t0 d0 v0 h0 0 &&
    slotCompat m hasRdrop hasIdrop u1 t1 d1 v1 h1 1
  | .three, m, .v3 u0 u1 u2, .v3 t0 t1 t2, .v3 d0 d1 d2, .v3 v0 v1 v2, .v3 h0 h1 h2 =>
    slotCompat m hasRdrop hasIdrop u0 t0 d0 v0 h0 0 &&
    slotCompat m hasRdrop hasIdrop u1 t1 d1 v1 h1 1 &&
    slotCompat m hasRdrop hasIdrop u2 t2 d2 v2 h2 2

/-- Computes the `FieldVec SlotRcKind ar` for a local edge allocation. -/
def localEdgeRcKinds {ar : Arity} (m : AllocMeta ar) (hasIdrop : Bool)
    (fields : FieldVec Val ar) (hints : FieldVec NonBiHint ar) : FieldVec SlotRcKind ar :=
  match ar, m, fields, hints with
  | .two, m, .v2 v0 v1, .v2 h0 h1 =>
    .v2 (effectiveSlotRcKind m hasIdrop v0.slotTy h0 0)
        (effectiveSlotRcKind m hasIdrop v1.slotTy h1 1)
  | .three, m, .v3 v0 v1 v2, .v3 h0 h1 h2 =>
    .v3 (effectiveSlotRcKind m hasIdrop v0.slotTy h0 0)
        (effectiveSlotRcKind m hasIdrop v1.slotTy h1 1)
        (effectiveSlotRcKind m hasIdrop v2.slotTy h2 2)

/-- Complete fail-closed static guard mirroring `sroa_analyze_phi_merge` (`ir_opt_sroa_phi_analyze.zed`). -/
def diamondPhiPlanValid {ar : Arity} (cfg : DiamondCfg ar) : Bool :=
  let mg := cfg.merge
  let basicOk :=
    !mg.isCryptosafe &&
    !mg.phiEscapes &&
    mg.hasDrop &&
    !mg.hasPostDropUse &&
    !mg.hasInterveningStore &&
    cfg.hasRdrop &&
    (cfg.edgeL.isLocal || cfg.edgeR.isLocal)
  let edgesOk :=
    match cfg.edgeL, cfg.edgeR with
    | .localEdge mL fL hL, .localEdge mR fR hR =>
      mL.validBool && mR.validBool &&
      (mL.ptrMask == mR.ptrMask) &&
      localEdgeSlotsCompat mL cfg.hasRdrop cfg.hasIdrop mg fL hL &&
      localEdgeSlotsCompat mR cfg.hasRdrop cfg.hasIdrop mg fR hR
    | .localEdge mL fL hL, .nonLocalEdge _ =>
      mL.validBool &&
      localEdgeSlotsCompat mL cfg.hasRdrop cfg.hasIdrop mg fL hL
    | .nonLocalEdge _, .localEdge mR fR hR =>
      mR.validBool &&
      localEdgeSlotsCompat mR cfg.hasRdrop cfg.hasIdrop mg fR hR
    | .nonLocalEdge _, .nonLocalEdge _ => false
  basicOk && edgesOk

/-- Apply merge-block field load + optional dup for a single slot `k` from box `bp`. -/
def evalMergeSlotOrig (h : Heap) (bp : Addr) (used : Bool) (dk : DupKind) (k : Nat) :
    Heap × Option Val :=
  if used then
    match h.loadField bp k with
    | some v => (h.emitSlotDup dk v, some v)
    | none   => (h, none)
  else
    (h, none)

/-- Apply all merge-block loads and dups across a 2-field or 3-field box `bp`. -/
def evalMergeLoadsOrig {ar : Arity} (h : Heap) (bp : Addr)
    (used : FieldVec Bool ar) (dups : FieldVec DupKind ar) :
    Heap × FieldVec (Option Val) ar :=
  match ar, used, dups with
  | .two, .v2 u0 u1, .v2 d0 d1 =>
    let (h1, r0) := evalMergeSlotOrig h bp u0 d0 0
    let (h2, r1) := evalMergeSlotOrig h1 bp u1 d1 1
    (h2, .v2 r0 r1)
  | .three, .v3 u0 u1 u2, .v3 d0 d1 d2 =>
    let (h1, r0) := evalMergeSlotOrig h bp u0 d0 0
    let (h2, r1) := evalMergeSlotOrig h1 bp u1 d1 1
    let (h3, r2) := evalMergeSlotOrig h2 bp u2 d2 2
    (h3, .v3 r0 r1 r2)

/-- Original (unoptimized boxed) operational semantics of a 2/3-field diamond CFG. -/
def evalDiamondOrig {ar : Arity} (cfg : DiamondCfg ar) (cond : Bool) (h0 : Heap) :
    Heap × FieldVec (Option Val) ar :=
  let edge := if cond then cfg.edgeL else cfg.edgeR
  let (h1, bp) :=
    match edge with
    | .localEdge m fields hints =>
      h0.allocBox (localEdgeRcKinds m cfg.hasIdrop fields hints) fields
    | .nonLocalEdge bp => (h0, bp)
  let (h2, res) := evalMergeLoadsOrig h1 bp cfg.merge.used cfg.merge.dups
  let h3 := if cfg.merge.hasDrop then h2.rcDropPtr (.vRcPtr bp) else h2
  (h3, res)

/-- Predecessor-edge drop of unused RC/BigInt fields on a local edge (`emit_phi_edge`). -/
def evalLocalEdgeSroa {ar : Arity} (m : AllocMeta ar) (hasIdrop : Bool)
    (used : FieldVec Bool ar) (fields : FieldVec Val ar) (hints : FieldVec NonBiHint ar)
    (h0 : Heap) : Heap × FieldVec (Option Val) ar :=
  let rks := localEdgeRcKinds m hasIdrop fields hints
  match ar, used, rks, fields with
  | .two, .v2 u0 u1, .v2 k0 k1, .v2 v0 v1 =>
    let h1 := if u0 then h0 else h0.emitSlotDrop k0 v0
    let h2 := if u1 then h1 else h1.emitSlotDrop k1 v1
    (h2, .v2 (if u0 then some v0 else none) (if u1 then some v1 else none))
  | .three, .v3 u0 u1 u2, .v3 k0 k1 k2, .v3 v0 v1 v2 =>
    let h1 := if u0 then h0 else h0.emitSlotDrop k0 v0
    let h2 := if u1 then h1 else h1.emitSlotDrop k1 v1
    let h3 := if u2 then h2 else h2.emitSlotDrop k2 v2
    (h3, .v3 (if u0 then some v0 else none)
             (if u1 then some v1 else none)
             (if u2 then some v2 else none))

/-- SROA-transformed operational semantics (`rewrite_phi_sroa` in `ir_opt_sroa_ext.zed`):
    - If `diamondPhiPlanValid cfg = false`, leaves execution untouched (fail-closed!).
    - On a local edge: eliminates box allocation, eliminates stolen dups and merge `s1_rc_drop`,
      drops unused RC/BigInt fields on the edge, and forwards used fields directly as scalar PHIs.
    - On a mixed non-local edge: hoists loads + dups + `s1_rc_drop(bp)` onto the predecessor edge
      and forwards the loaded values as scalar PHIs. -/
def evalDiamondSroa {ar : Arity} (cfg : DiamondCfg ar) (cond : Bool) (h0 : Heap) :
    Heap × FieldVec (Option Val) ar :=
  if !diamondPhiPlanValid cfg then
    evalDiamondOrig cfg cond h0
  else
    let edge := if cond then cfg.edgeL else cfg.edgeR
    match edge with
    | .localEdge m fields hints =>
      evalLocalEdgeSroa m cfg.hasIdrop cfg.merge.used fields hints h0
    | .nonLocalEdge bp =>
      let (h1, res) := evalMergeLoadsOrig h0 bp cfg.merge.used cfg.merge.dups
      let h2 := h1.rcDropPtr (.vRcPtr bp)
      (h2, res)

/-- Fail-closed `@cryptosafe` preservation theorem: if `cfg.merge.isCryptosafe = true`,
    `diamondPhiPlanValid cfg = false` and `evalDiamondSroa` is definitionally identical
    to `evalDiamondOrig`. -/
theorem cryptosafe_diamond_untouched {ar : Arity} (cfg : DiamondCfg ar)
    (hcs : cfg.merge.isCryptosafe = true) (cond : Bool) (h0 : Heap) :
    diamondPhiPlanValid cfg = false ∧
    evalDiamondSroa cfg cond h0 = evalDiamondOrig cfg cond h0 := by
  have hinv : diamondPhiPlanValid cfg = false := by
    simp [diamondPhiPlanValid, hcs]
  exact ⟨hinv, by simp [evalDiamondSroa, hinv]⟩

/-! ============================================================================
    Part 5: Diamond PHI-SROA Soundness, Field-Wise Equivalence & Exact RC Elimination
    ============================================================================ -/

/-- Well-typedness & liveness invariant for a single field value of a local box edge
    on heap `h`:
    - `v` satisfies `matchesSlot`, `matchesNonBi`, and `Bounded h.cells.length`.
    - Any `.vRcPtr a` or `.vBigInt a` carried by an RC-bearing slot is live in `h`,
      and is a leaf/BigInt (non-box) cell so direct `emitSlotDrop` matches `dropChildCell`. -/
def LocalFieldReady (h : Heap) (rk : SlotRcKind) (hint : NonBiHint) (v : Val) : Prop :=
  v.matchesNonBi hint ∧
  v.Bounded h.cells.length ∧
  match rk with
  | .rcPtr =>
    ∃ a c, v = .vRcPtr a ∧ h.get? a = some c ∧ c.live = true ∧
      ∀ ar rks fs, c.obj ≠ .kBox ar rks fs
  | .rcInt =>
    (∃ a c, v = .vBigInt a ∧ h.get? a = some c ∧ c.live = true) ∨
    (∃ n, v = .vI64 n)
  | .rcNone =>
    (∃ n, v = .vI64 n) ∨ (∃ b, v = .vF64 b)

/-- Liveness preservation: `incAddr` preserves `c.live = true` and `c.obj` for every live cell. -/
theorem Heap.incAddr_preserves_live {h : Heap} {a0 a : Addr} {c : HeapCell}
    (hget : h.get? a = some c) (hlive : c.live = true) :
    ∃ c', (h.incAddr a0).get? a = some c' ∧ c'.live = true ∧ c'.obj = c.obj := by
  dsimp only [Heap.incAddr]
  cases hg0 : h.get? a0 with
  | none => exact ⟨c, hget, hlive, rfl⟩
  | some c0 =>
    dsimp only []
    cases hl0 : c0.live with
    | false => exact ⟨c, hget, hlive, rfl⟩
    | true =>
      simp only [↓reduceIte]
      by_cases ha : a = a0
      · subst ha
        have hlt := list_lt_of_getElem?_eq_some hg0
        rw [hg0] at hget; injection hget with hget; subst hget
        refine ⟨{ c0 with rc := c0.rc + 1, live := true, dups := c0.dups + 1 }, ?_, rfl, rfl⟩
        unfold Heap.get?
        exact listSet_getElem?_eq _ _ _ hlt
      · refine ⟨c, ?_, hlive, rfl⟩
        unfold Heap.get? at hget ⊢
        rw [listSet_getElem?_ne _ _ _ _ ha]
        exact hget

/-- `incAddr` on a non-box address preserves `loadField` on any box at `bp`. -/
theorem Heap.loadField_incAddr_ne {h : Heap} {bp a0 : Addr} (hne : bp ≠ a0) (k : Nat) :
    (h.incAddr a0).loadField bp k = h.loadField bp k := by
  unfold Heap.loadField Heap.incAddr Heap.get?
  cases hg0 : h.cells[a0]? with
  | none => rfl
  | some c0 =>
    dsimp only []
    cases c0.live with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [listSet_getElem?_ne _ _ _ _ hne]

/-- `emitSlotDup` preserves `loadField bp k` whenever `v` does not point to `bp`. -/
theorem Heap.loadField_emitSlotDup_ne {h : Heap} {bp : Addr} (dk : DupKind) (v : Val)
    (hne : ∀ a, (v = .vRcPtr a ∨ v = .vBigInt a) → bp ≠ a) (k : Nat) :
    (h.emitSlotDup dk v).loadField bp k = h.loadField bp k := by
  cases dk with
  | dupNone => rfl
  | dupPtr =>
    cases v with
    | vI64 _ => rfl
    | vF64 _ => rfl
    | vBigInt _ => rfl
    | vRcPtr a => exact Heap.loadField_incAddr_ne (hne a (Or.inl rfl)) k
  | dupInt =>
    cases v with
    | vI64 _ => rfl
    | vF64 _ => rfl
    | vRcPtr _ => rfl
    | vBigInt a => exact Heap.loadField_incAddr_ne (hne a (Or.inr rfl)) k

/-- `emitSlotDup` preserves `h.get? bp` whenever `v` does not point to `bp`. -/
theorem Heap.get?_emitSlotDup_ne {h : Heap} {bp : Addr} (dk : DupKind) (v : Val)
    (hne : ∀ a, (v = .vRcPtr a ∨ v = .vBigInt a) → bp ≠ a) :
    (h.emitSlotDup dk v).get? bp = h.get? bp := by
  cases dk with
  | dupNone => rfl
  | dupPtr =>
    cases v with
    | vI64 _ => rfl
    | vF64 _ => rfl
    | vBigInt _ => rfl
    | vRcPtr a =>
      have hne' := hne a (Or.inl rfl)
      dsimp only [Heap.emitSlotDup, Heap.rcDupPtr, Heap.incAddr]
      cases h.get? a with
      | none => rfl
      | some c =>
        dsimp only []
        cases c.live with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          unfold Heap.get?
          exact listSet_getElem?_ne _ _ _ _ hne'
  | dupInt =>
    cases v with
    | vI64 _ => rfl
    | vF64 _ => rfl
    | vRcPtr _ => rfl
    | vBigInt a =>
      have hne' := hne a (Or.inr rfl)
      dsimp only [Heap.emitSlotDup, Heap.rcDupInt, Heap.incAddr]
      cases h.get? a with
      | none => rfl
      | some c =>
        dsimp only []
        cases c.live with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          unfold Heap.get?
          exact listSet_getElem?_ne _ _ _ _ hne'

/-- Exact RC delta of a single slot's dup on `h1` under `slotCompat`.
    Returns the integer delta `+1` at the slot's address when stolen, or `0` otherwise. -/
def slotDupDelta (used : Bool) (rk : SlotRcKind) (v : Val) : Addr → Int :=
  if used then
    match rk, v with
    | .rcPtr, .vRcPtr a  => fun x => if x = a then 1 else 0
    | .rcInt, .vBigInt a => fun x => if x = a then 1 else 0
    | _, _               => fun _ => 0
  else fun _ => 0

/-- Applying `emitSlotDup` on `h1` for a single compatible slot adds `slotDupDelta` to `δ`. -/
theorem HeapSimDelta.emitSlotDup_compat {ar : Arity} {ρ : AddrBij} {δ : Addr → Int}
    {h1 h2 : Heap} (hs : HeapSimDelta ρ δ h1 h2)
    {m : AllocMeta ar} {hasRdrop hasIdrop : Bool}
    {used : Bool} {ty : SlotTy} {dk : DupKind} {v : Val} {hint : NonBiHint} {sl : Nat}
    (hcompat : slotCompat m hasRdrop hasIdrop used ty dk v hint sl = true)
    (hready : LocalFieldReady h1 (effectiveSlotRcKind m hasIdrop v.slotTy hint sl) hint v) :
    HeapSimDelta ρ (fun x => δ x + slotDupDelta used (effectiveSlotRcKind m hasIdrop v.slotTy hint sl) v x)
      (if used then h1.emitSlotDup dk v else h1) h2 := by
  cases used with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, slotDupDelta, Int.add_zero]
    exact hs
  | true =>
    simp only [↓reduceIte]
    unfold slotCompat at hcompat
    simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hcompat
    obtain ⟨hty, hdk⟩ := hcompat
    unfold effectiveSlotRcKind at hready ⊢
    rw [hty] at hready ⊢
    cases hptr : bitSet m.ptrMask sl with
    | true =>
      simp only [hptr, ↓reduceIte, beq_iff_eq] at hdk hready ⊢
      subst hdk
      obtain ⟨_, _, a, c, hv, hc, hlv, _⟩ := hready
      subst hv
      have hinc := hs.incAddr_left hc hlv
      exact hinc.congr_delta (fun x => by
        simp only [deltaAdd, slotDupDelta]
        by_cases hx : x = a <;> simp [hx])
    | false =>
      simp only [hptr, Bool.false_eq_true, ↓reduceIte] at hdk hready ⊢
      cases him : slotIsIm m hasIdrop ty hint sl with
      | true =>
        simp only [him, ↓reduceIte, beq_iff_eq] at hdk hready ⊢
        subst hdk
        obtain ⟨_, _, hcase⟩ := hready
        cases hcase with
        | inl hbi =>
          obtain ⟨a, c, hv, hc, hlv⟩ := hbi
          subst hv
          have hinc := hs.incAddr_left hc hlv
          exact hinc.congr_delta (fun x => by
            simp only [deltaAdd, slotDupDelta]
            by_cases hx : x = a <;> simp [hx])
        | inr hi64 =>
          obtain ⟨n, hv⟩ := hi64
          subst hv
          have hcells : (h1.emitSlotDup .dupInt (.vI64 n)).cells = h1.cells := rfl
          exact (HeapSimDelta.of_cells_eq hs hcells rfl).congr_delta (fun x => by
            simp only [slotDupDelta, ↓reduceIte]; omega)
      | false =>
        simp only [him, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hdk hready ⊢
        obtain ⟨hnb_v, _, _⟩ := hready
        cases hdk with
        | inl hnone =>
          subst hnone
          exact hs.congr_delta (fun x => by simp [slotDupDelta])
        | inr hbi =>
          obtain ⟨⟨hdk2, _⟩, hnb⟩ := hbi
          subst hdk2
          have hcells := @nonBi_rcDupInt_cells h1 hint v hnb hnb_v
          exact (HeapSimDelta.of_cells_eq hs hcells rfl).congr_delta (fun x => by
            simp only [slotDupDelta, ↓reduceIte]; omega)

/-- Exact RC-op count for `emitSlotDup` on a single slot. -/
def slotDupRcOps (used : Bool) (dk : DupKind) : Nat :=
  if used then
    match dk with
    | .dupNone => 0
    | .dupPtr  => 1
    | .dupInt  => 1
  else 0

theorem Heap.emitSlotDup_rcOps (h : Heap) (used : Bool) (dk : DupKind) (v : Val) :
    (if used then h.emitSlotDup dk v else h).rcOps = h.rcOps + slotDupRcOps used dk := by
  cases used with
  | false => simp [slotDupRcOps]
  | true =>
    simp only [↓reduceIte, slotDupRcOps]
    cases dk with
    | dupNone => simp [Heap.emitSlotDup]
    | dupPtr =>
      cases v with
      | vI64 _ => rfl
      | vF64 _ => rfl
      | vBigInt _ => rfl
      | vRcPtr a =>
        dsimp only [Heap.emitSlotDup, Heap.rcDupPtr, Heap.incAddr]
        cases h.get? a with
        | none => rfl
        | some c => dsimp only []; cases c.live <;> rfl
    | dupInt =>
      cases v with
      | vI64 _ => rfl
      | vF64 _ => rfl
      | vRcPtr _ => rfl
      | vBigInt a =>
        dsimp only [Heap.emitSlotDup, Heap.rcDupInt, Heap.incAddr]
        cases h.get? a with
        | none => rfl
        | some c => dsimp only []; cases c.live <;> rfl

/-- Exact RC-op count for `emitSlotDrop` on an unused slot in SROA. -/
def slotEdgeDropRcOps (used : Bool) (rk : SlotRcKind) : Nat :=
  if used then 0
  else
    match rk with
    | .rcNone => 0
    | .rcPtr  => 1
    | .rcInt  => 1

theorem Heap.emitSlotDrop_rcOps (h : Heap) (rk : SlotRcKind) (v : Val) :
    (h.emitSlotDrop rk v).rcOps = h.rcOps + (match rk with | .rcNone => 0 | _ => 1) := by
  cases rk with
  | rcNone => simp [Heap.emitSlotDrop]
  | rcInt =>
    cases v with
    | vI64 _ => rfl
    | vF64 _ => rfl
    | vRcPtr _ => rfl
    | vBigInt a =>
      dsimp only [Heap.emitSlotDrop, Heap.rcDropInt, Heap.decAddrLeaf]
      cases h.get? a with
      | none => rfl
      | some c => dsimp only []; cases c.live <;> rfl
  | rcPtr =>
    cases v with
    | vI64 _ => rfl
    | vF64 _ => rfl
    | vBigInt _ => rfl
    | vRcPtr a =>
      dsimp only [Heap.emitSlotDrop, Heap.rcDropPtr]
      cases h.get? a with
      | none => rfl
      | some c =>
        dsimp only []
        cases c.live with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          cases (c.rc - 1 == 0) with
          | false => rfl
          | true =>
            simp only [↓reduceIte]
            cases c.obj with
            | kLeaf _ _ => rfl
            | kBigInt _ => rfl
            | kBox _ rks fs =>
              -- `dropBoxChildren` never modifies `rcOps`!
              have hch : ∀ {ar : Arity} (hx : Heap) (rks : FieldVec SlotRcKind ar) (fs : FieldVec Val ar),
                  (hx.dropBoxChildren rks fs).rcOps = hx.rcOps := by
                intro ar hx rks fs
                have h1 : ∀ (hy : Heap) (rk : SlotRcKind) (vx : Val),
                    (hy.dropChildCell rk vx).rcOps = hy.rcOps := by
                  intro hy rk vx
                  cases rk <;> cases vx <;> dsimp only [Heap.dropChildCell]
                  all_goals try rfl
                  all_goals
                    rename_i ax
                    cases hy.get? ax with
                    | none => rfl
                    | some cx => dsimp only []; cases cx.live <;> rfl
                cases rks with
                | v2 k0 k1 =>
                  cases fs with
                  | v2 v0 v1 => dsimp only [Heap.dropBoxChildren]; rw [h1, h1]
                | v3 k0 k1 k2 =>
                  cases fs with
                  | v3 v0 v1 v2 => dsimp only [Heap.dropBoxChildren]; rw [h1, h1, h1]
              exact hch _ rks fs

/-- Helper: `dropChildCell` never modifies `boxAllocs` or `rcOps`. -/
theorem Heap.dropChildCell_metrics (h : Heap) (rk : SlotRcKind) (v : Val) :
    (h.dropChildCell rk v).boxAllocs = h.boxAllocs ∧
    (h.dropChildCell rk v).rcOps = h.rcOps := by
  cases rk <;> cases v <;> dsimp only [Heap.dropChildCell]
  all_goals try exact ⟨rfl, rfl⟩
  all_goals
    rename_i a
    cases h.get? a with
    | none => exact ⟨rfl, rfl⟩
    | some c => dsimp only []; cases c.live <;> exact ⟨rfl, rfl⟩

theorem Heap.dropBoxChildren_metrics {ar : Arity} (h : Heap)
    (rks : FieldVec SlotRcKind ar) (fs : FieldVec Val ar) :
    (h.dropBoxChildren rks fs).boxAllocs = h.boxAllocs ∧
    (h.dropBoxChildren rks fs).rcOps = h.rcOps := by
  cases rks with
  | v2 k0 k1 =>
    cases fs with
    | v2 v0 v1 =>
      dsimp only [Heap.dropBoxChildren]
      have h1 := Heap.dropChildCell_metrics h k0 v0
      have h2 := Heap.dropChildCell_metrics (h.dropChildCell k0 v0) k1 v1
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  | v3 k0 k1 k2 =>
    cases fs with
    | v3 v0 v1 v2 =>
      dsimp only [Heap.dropBoxChildren]
      have h1 := Heap.dropChildCell_metrics h k0 v0
      have h2 := Heap.dropChildCell_metrics (h.dropChildCell k0 v0) k1 v1
      have h3 := Heap.dropChildCell_metrics ((h.dropChildCell k0 v0).dropChildCell k1 v1) k2 v2
      exact ⟨h3.1.trans (h2.1.trans h1.1), h3.2.trans (h2.2.trans h1.2)⟩

theorem Heap.emitSlotDup_boxAllocs (h : Heap) (dk : DupKind) (v : Val) :
    (h.emitSlotDup dk v).boxAllocs = h.boxAllocs := by
  cases dk with
  | dupNone => rfl
  | dupPtr =>
    cases v with
    | vI64 _ => rfl
    | vF64 _ => rfl
    | vBigInt _ => rfl
    | vRcPtr a =>
      dsimp only [Heap.emitSlotDup, Heap.rcDupPtr, Heap.incAddr]
      cases h.get? a with
      | none => rfl
      | some c => dsimp only []; cases c.live <;> rfl
  | dupInt =>
    cases v with
    | vI64 _ => rfl
    | vF64 _ => rfl
    | vRcPtr _ => rfl
    | vBigInt a =>
      dsimp only [Heap.emitSlotDup, Heap.rcDupInt, Heap.incAddr]
      cases h.get? a with
      | none => rfl
      | some c => dsimp only []; cases c.live <;> rfl

theorem Heap.emitSlotDrop_boxAllocs (h : Heap) (rk : SlotRcKind) (v : Val) :
    (h.emitSlotDrop rk v).boxAllocs = h.boxAllocs := by
  cases rk with
  | rcNone => rfl
  | rcInt =>
    cases v with
    | vI64 _ => rfl
    | vF64 _ => rfl
    | vRcPtr _ => rfl
    | vBigInt a =>
      dsimp only [Heap.emitSlotDrop, Heap.rcDropInt, Heap.decAddrLeaf]
      cases h.get? a with
      | none => rfl
      | some c => dsimp only []; cases c.live <;> rfl
  | rcPtr =>
    cases v with
    | vI64 _ => rfl
    | vF64 _ => rfl
    | vBigInt _ => rfl
    | vRcPtr a =>
      dsimp only [Heap.emitSlotDrop, Heap.rcDropPtr]
      cases h.get? a with
      | none => rfl
      | some c =>
        dsimp only []
        cases c.live with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          cases (c.rc - 1 == 0) with
          | false => rfl
          | true =>
            simp only [↓reduceIte]
            cases c.obj with
            | kLeaf _ _ => rfl
            | kBigInt _ => rfl
            | kBox _ rks fs => exact (Heap.dropBoxChildren_metrics _ rks fs).1

/-- Helper: `slotDupDelta` is always `≥ 0`. -/
theorem slotDupDelta_nonneg (used : Bool) (rk : SlotRcKind) (v : Val) (x : Addr) :
    0 ≤ slotDupDelta used rk v x := by
  unfold slotDupDelta
  cases used with
  | false => simp
  | true =>
    cases rk <;> cases v <;> simp only [↓reduceIte]
    all_goals try exact Int.le_refl 0
    all_goals split <;> omega

/-- Single-slot cancellation during box teardown:
    - If `used = true`, `dropChildCell rk v` on `h1` subtracts `slotDupDelta true rk v` from `δ`
      while `h2` does nothing.
    - If `used = false`, `dropChildCell rk v` on `h1` and `emitSlotDrop rk v` on `h2`
      both decrement the same cell (leaving `δ` unchanged!). -/
theorem HeapSimDelta.teardown_slot {ρ : AddrBij} {δ : Addr → Int} {h1 h2 : Heap}
    (hs : HeapSimDelta ρ δ h1 h2)
    (used : Bool) (rk : SlotRcKind) (v1 v2 : Val) (hv : ValSim ρ v1 v2)
    (hlive1 : ∀ a, (rk = .rcPtr ∧ v1 = .vRcPtr a ∨ rk = .rcInt ∧ v1 = .vBigInt a) →
      ∃ c1, h1.get? a = some c1 ∧ c1.live = true)
    (hlive2 : ∀ b, (rk = .rcPtr ∧ v2 = .vRcPtr b ∨ rk = .rcInt ∧ v2 = .vBigInt b) →
      ∃ c2, h2.get? b = some c2 ∧ c2.live = true ∧
        (rk = .rcPtr → ∀ ar rks fs, c2.obj ≠ .kBox ar rks fs)) :
    HeapSimDelta ρ (fun x => δ x - slotDupDelta used rk v1 x)
      (h1.dropChildCell rk v1) (if used then h2 else h2.emitSlotDrop rk v2) := by
  cases used with
  | true =>
    simp only [↓reduceIte]
    cases rk with
    | rcNone =>
      exact hs.congr_delta (fun x => by simp [slotDupDelta])
    | rcPtr =>
      cases hv with
      | vI64 _ => exact hs.congr_delta (fun x => by simp [slotDupDelta])
      | vF64 _ => exact hs.congr_delta (fun x => by simp [slotDupDelta])
      | vBigInt _ => exact hs.congr_delta (fun x => by simp [slotDupDelta])
      | vRcPtr hab =>
        rename_i a b
        obtain ⟨c1, hc1, hlv1⟩ := hlive1 a (Or.inl ⟨rfl, rfl⟩)
        have hdec := hs.decAddrLeaf_left hc1 hlv1
        have htr := HeapSimDelta.of_cells_eq hdec (Heap.dropChildCell_cells_rcPtr h1 a) rfl
        exact htr.congr_delta (fun x => by
          simp only [deltaAdd, slotDupDelta]
          by_cases hx : x = a <;> simp [hx]; omega)
    | rcInt =>
      cases hv with
      | vI64 _ => exact hs.congr_delta (fun x => by simp [slotDupDelta])
      | vF64 _ => exact hs.congr_delta (fun x => by simp [slotDupDelta])
      | vRcPtr _ => exact hs.congr_delta (fun x => by simp [slotDupDelta])
      | vBigInt hab =>
        rename_i a b
        obtain ⟨c1, hc1, hlv1⟩ := hlive1 a (Or.inr ⟨rfl, rfl⟩)
        have hdec := hs.decAddrLeaf_left hc1 hlv1
        have htr := HeapSimDelta.of_cells_eq hdec (Heap.dropChildCell_cells_rcInt h1 a) rfl
        exact htr.congr_delta (fun x => by
          simp only [deltaAdd, slotDupDelta]
          by_cases hx : x = a <;> simp [hx]; omega)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, slotDupDelta, Int.sub_zero]
    cases rk with
    | rcNone => exact hs
    | rcInt =>
      cases hv with
      | vI64 _ => exact HeapSimDelta.of_cells_eq hs rfl rfl
      | vF64 _ => exact HeapSimDelta.of_cells_eq hs rfl rfl
      | vRcPtr _ => exact HeapSimDelta.of_cells_eq hs rfl rfl
      | vBigInt hab =>
        rename_i a b
        obtain ⟨c1, hc1, hlv1⟩ := hlive1 a (Or.inr ⟨rfl, rfl⟩)
        obtain ⟨c2, hc2, hlv2, _⟩ := hlive2 b (Or.inr ⟨rfl, rfl⟩)
        have hboth := hs.decAddrLeaf_both_live hab hc1 hlv1 hc2 hlv2
        exact HeapSimDelta.of_cells_eq hboth (Heap.dropChildCell_cells_rcInt h1 a) rfl
    | rcPtr =>
      cases hv with
      | vI64 _ => exact HeapSimDelta.of_cells_eq hs rfl rfl
      | vF64 _ => exact HeapSimDelta.of_cells_eq hs rfl rfl
      | vBigInt _ => exact HeapSimDelta.of_cells_eq hs rfl rfl
      | vRcPtr hab =>
        rename_i a b
        obtain ⟨c1, hc1, hlv1⟩ := hlive1 a (Or.inl ⟨rfl, rfl⟩)
        obtain ⟨c2, hc2, hlv2, hnb⟩ := hlive2 b (Or.inl ⟨rfl, rfl⟩)
        have hboth := hs.decAddrLeaf_both_live hab hc1 hlv1 hc2 hlv2
        have heq2 : (h2.rcDropPtr (.vRcPtr b)).cells = (h2.decAddrLeaf b).cells := by
          dsimp only [Heap.rcDropPtr, Heap.decAddrLeaf]
          rw [hc2]
          simp only [hlv2, ↓reduceIte]
          split
          · cases hobj : c2.obj with
            | kLeaf _ _ => rfl
            | kBigInt _ => rfl
            | kBox ar rks fs => exact False.elim (hnb rfl ar rks fs hobj)
          · rfl
        exact HeapSimDelta.of_cells_eq hboth (Heap.dropChildCell_cells_rcPtr h1 a) heq2

/-- Helper: under `HeapSimDelta ρ δ h1 h2`, if `ρ.fwd a = some b`, `h2.get? b = some c2`,
    `c2.live = true`, and `0 ≤ δ a`, then `a` is also live in `h1`! -/
theorem HeapSimDelta.live_left_of_live_right {ρ : AddrBij} {δ : Addr → Int} {h1 h2 : Heap}
    (hs : HeapSimDelta ρ δ h1 h2) {a b : Addr} {c2 : HeapCell}
    (hab : ρ.fwd a = some b) (hc2 : h2.get? b = some c2) (hl2 : c2.live = true)
    (hδ : 0 ≤ δ a) :
    ∃ c1, h1.get? a = some c1 ∧ c1.live = true := by
  have ⟨ha, _⟩ := hs.domFwd a b hab
  have hc1 : h1.get? a = some h1.cells[a] := List.getElem?_eq_getElem ha
  obtain ⟨_, hrc, _⟩ := hs.cellSim a b _ _ hab hc1 hc2
  have hwf1 := hs.wf1 a _ hc1
  have hwf2 := hs.wf2 b _ hc2
  have hpos2 : 0 < c2.rc := by
    have hlv := hwf2.2; rw [hl2] at hlv; exact of_decide_eq_true hlv.symm
  have hpos1 : 0 < h1.cells[a].rc := by omega
  refine ⟨h1.cells[a], hc1, ?_⟩
  rw [hwf1.2]
  exact decide_eq_true hpos1

/-- Helper: `emitSlotDrop` on `h2` preserves `obj` and decrements `rc` by at most 1
    for any non-box leaf/BigInt cell. -/
theorem Heap.emitSlotDrop_preserves_cell_rc {h : Heap} (rk : SlotRcKind) (v : Val)
    (a : Addr) (c : HeapCell) (hc : h.get? a = some c)
    (hnonbox : ∀ ax cx, rk = .rcPtr → v = .vRcPtr ax → h.get? ax = some cx →
      ∀ ar rks fs, cx.obj ≠ .kBox ar rks fs) :
    ∃ c', (h.emitSlotDrop rk v).get? a = some c' ∧
      c'.obj = c.obj ∧
      (c'.rc = c.rc ∨ (c'.rc + 1 = c.rc ∧
        ((rk = .rcPtr ∧ v = .vRcPtr a) ∨ (rk = .rcInt ∧ v = .vBigInt a)))) := by
  cases rk with
  | rcNone => exact ⟨c, hc, rfl, Or.inl rfl⟩
  | rcInt =>
    cases v with
    | vI64 _ => exact ⟨c, hc, rfl, Or.inl rfl⟩
    | vF64 _ => exact ⟨c, hc, rfl, Or.inl rfl⟩
    | vRcPtr _ => exact ⟨c, hc, rfl, Or.inl rfl⟩
    | vBigInt ax =>
      dsimp only [Heap.emitSlotDrop, Heap.rcDropInt, Heap.decAddrLeaf]
      cases hgx : h.get? ax with
      | none => exact ⟨c, hc, rfl, Or.inl rfl⟩
      | some cx =>
        dsimp only []
        cases hlvx : cx.live with
        | false => exact ⟨c, hc, rfl, Or.inl rfl⟩
        | true =>
          simp only [↓reduceIte]
          by_cases ha : a = ax
          · subst ha
            rw [hgx] at hc; injection hc with hc; subst hc
            have hlt := list_lt_of_getElem?_eq_some hgx
            refine ⟨{ cx with rc := cx.rc - 1, live := decide (0 < cx.rc - 1), drops := cx.drops + 1 }, ?_, rfl, ?_⟩
            · unfold Heap.get?; exact listSet_getElem?_eq _ _ _ hlt
            · cases hrc0 : cx.rc with
              | zero => exact Or.inl rfl
              | succ m => exact Or.inr ⟨by dsimp only []; omega, by simp⟩
          · refine ⟨c, ?_, rfl, Or.inl rfl⟩
            unfold Heap.get? at hc ⊢
            rw [listSet_getElem?_ne _ _ _ _ ha]
            exact hc
  | rcPtr =>
    cases v with
    | vI64 _ => exact ⟨c, hc, rfl, Or.inl rfl⟩
    | vF64 _ => exact ⟨c, hc, rfl, Or.inl rfl⟩
    | vBigInt _ => exact ⟨c, hc, rfl, Or.inl rfl⟩
    | vRcPtr ax =>
      dsimp only [Heap.emitSlotDrop, Heap.rcDropPtr]
      cases hgx : h.get? ax with
      | none => exact ⟨c, hc, rfl, Or.inl rfl⟩
      | some cx =>
        dsimp only []
        cases hlvx : cx.live with
        | false => exact ⟨c, hc, rfl, Or.inl rfl⟩
        | true =>
          simp only [↓reduceIte]
          have hno_cascade :
              (if (cx.rc - 1 == 0) = true then
                match cx.obj with
                | .kBox _ rks fs =>
                  (Heap.mk (listSet h.cells ax { cx with rc := cx.rc - 1, live := decide (0 < cx.rc - 1), drops := cx.drops + 1 })
                    h.boxAllocs (h.rcOps + 1)).dropBoxChildren rks fs
                | _ => Heap.mk (listSet h.cells ax { cx with rc := cx.rc - 1, live := decide (0 < cx.rc - 1), drops := cx.drops + 1 })
                    h.boxAllocs (h.rcOps + 1)
              else Heap.mk (listSet h.cells ax { cx with rc := cx.rc - 1, live := decide (0 < cx.rc - 1), drops := cx.drops + 1 })
                    h.boxAllocs (h.rcOps + 1)) =
              Heap.mk (listSet h.cells ax { cx with rc := cx.rc - 1, live := decide (0 < cx.rc - 1), drops := cx.drops + 1 })
                h.boxAllocs (h.rcOps + 1) := by
            split
            · cases hobj : cx.obj with
              | kLeaf _ _ => rfl
              | kBigInt _ => rfl
              | kBox ar rks fs => exact False.elim (hnonbox ax cx rfl rfl hgx ar rks fs hobj)
            · rfl
          rw [hno_cascade]
          by_cases ha : a = ax
          · subst ha
            rw [hgx] at hc; injection hc with hc; subst hc
            have hlt := list_lt_of_getElem?_eq_some hgx
            refine ⟨{ cx with rc := cx.rc - 1, live := decide (0 < cx.rc - 1), drops := cx.drops + 1 }, ?_, rfl, ?_⟩
            · unfold Heap.get?; exact listSet_getElem?_eq _ _ _ hlt
            · cases hrc0 : cx.rc with
              | zero => exact Or.inl rfl
              | succ m => exact Or.inr ⟨by dsimp only []; omega, by simp⟩
          · refine ⟨c, ?_, rfl, Or.inl rfl⟩
            unfold Heap.get? at hc ⊢
            rw [listSet_getElem?_ne _ _ _ _ ha]
            exact hc

/-- **Mixed-Edge Diamond PHI-SROA Exact Identity Theorem**:
    When `diamondPhiPlanValid cfg = true` and the taken branch is a non-local edge
    (`.nonLocalEdge bp`), hoisting loads + dups + `s1_rc_drop(bp)` into the predecessor
    produces the EXACT same heap and EXACT same loaded field vector as the original CFG! -/
theorem diamond_phi_sroa_mixed_edge_exact {ar : Arity} (cfg : DiamondCfg ar)
    (hvalid : diamondPhiPlanValid cfg = true) (cond : Bool) (h0 : Heap) (bp : Addr)
    (hedge : (if cond then cfg.edgeL else cfg.edgeR) = .nonLocalEdge bp) :
    evalDiamondSroa cfg cond h0 = evalDiamondOrig cfg cond h0 := by
  have hdrop : cfg.merge.hasDrop = true := by
    unfold diamondPhiPlanValid at hvalid
    simp only [Bool.and_eq_true] at hvalid
    exact hvalid.1.1.1.1.1.2
  unfold evalDiamondSroa evalDiamondOrig
  simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hedge, hdrop]

/-- **2-Field Local-Edge Diamond PHI-SROA Soundness & Exact RC Elimination Theorem**:
    For any valid 2-field diamond CFG whose taken branch is a local edge with ready fields
    (where any aliased RC-bearing fields have initial `rc ≥ 2` so both teardown drops stay live),
    `evalDiamondOrig` and `evalDiamondSroa`:
    1. Produce IDENTICAL loaded field values (`resOrig = resSroa`, field-wise equivalence).
    2. Preserve exact Perceus RC balance (`HeapSim (AddrBij.id h0.cells.length) hOrig hSroa`),
       meaning every surviving heap object has identical `rc`, `live`, and `netRc`!
    3. Strictly eliminate 1 heap box allocation (`hOrig.boxAllocs = hSroa.boxAllocs + 1`).
    4. Satisfy exact RC-op accounting: `hOrig.rcOps = h0.rcOps + 1 + dupOps`, while
       `hSroa.rcOps = h0.rcOps + unusedDropOps`. -/
theorem diamond_phi_sroa_local2_sound (cfg : DiamondCfg .two)
    (hvalid : diamondPhiPlanValid cfg = true)
    (cond : Bool) (h0 : Heap) (hwf0 : h0.WF) (hclosed0 : h0.Closed)
    (m : AllocMeta .two) (v0 v1 : Val) (h0_hint h1_hint : NonBiHint)
    (hedge : (if cond then cfg.edgeL else cfg.edgeR) =
      .localEdge m (.v2 v0 v1) (.v2 h0_hint h1_hint))
    (hr0 : LocalFieldReady h0 (effectiveSlotRcKind m cfg.hasIdrop v0.slotTy h0_hint 0) h0_hint v0)
    (hr1 : LocalFieldReady h0 (effectiveSlotRcKind m cfg.hasIdrop v1.slotTy h1_hint 1) h1_hint v1)
    (hrc1_safe : ∀ a c,
      (effectiveSlotRcKind m cfg.hasIdrop v0.slotTy h0_hint 0 = .rcPtr ∧ v0 = .vRcPtr a ∨
       effectiveSlotRcKind m cfg.hasIdrop v0.slotTy h0_hint 0 = .rcInt ∧ v0 = .vBigInt a) →
      (effectiveSlotRcKind m cfg.hasIdrop v1.slotTy h1_hint 1 = .rcPtr ∧ v1 = .vRcPtr a ∨
       effectiveSlotRcKind m cfg.hasIdrop v1.slotTy h1_hint 1 = .rcInt ∧ v1 = .vBigInt a) →
      h0.get? a = some c → 2 ≤ c.rc) :
    let (hOrig, resOrig) := evalDiamondOrig cfg cond h0
    let (hSroa, resSroa) := evalDiamondSroa cfg cond h0
    resOrig = resSroa ∧
    HeapSim (AddrBij.id h0.cells.length) hOrig hSroa ∧
    hOrig.boxAllocs = hSroa.boxAllocs + 1 ∧
    hOrig.rcOps = h0.rcOps +
      slotDupRcOps (cfg.merge.used.getD 0 false) (cfg.merge.dups.getD 0 .dupNone) +
      slotDupRcOps (cfg.merge.used.getD 1 false) (cfg.merge.dups.getD 1 .dupNone) + 1 ∧
    hSroa.rcOps = h0.rcOps +
      slotEdgeDropRcOps (cfg.merge.used.getD 0 false) (effectiveSlotRcKind m cfg.hasIdrop v0.slotTy h0_hint 0) +
      slotEdgeDropRcOps (cfg.merge.used.getD 1 false) (effectiveSlotRcKind m cfg.hasIdrop v1.slotTy h1_hint 1) := by
  have hdrop : cfg.merge.hasDrop = true := by
    unfold diamondPhiPlanValid at hvalid
    simp only [Bool.and_eq_true] at hvalid
    exact hvalid.1.1.1.1.1.2
  have hcompat : localEdgeSlotsCompat m cfg.hasRdrop cfg.hasIdrop cfg.merge (.v2 v0 v1) (.v2 h0_hint h1_hint) = true := by
    unfold diamondPhiPlanValid at hvalid
    simp only [Bool.and_eq_true] at hvalid
    have hedges := hvalid.2
    cases cond with
    | true =>
      simp only [↓reduceIte] at hedge
      rw [hedge] at hedges
      cases hr : cfg.edgeR with
      | localEdge _ _ _ => rw [hr] at hedges; simp only [Bool.and_eq_true] at hedges; exact hedges.1.2
      | nonLocalEdge _ => rw [hr] at hedges; simp only [Bool.and_eq_true] at hedges; exact hedges.2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hedge
      rw [hedge] at hedges
      cases hl : cfg.edgeL with
      | localEdge _ _ _ => rw [hl] at hedges; simp only [Bool.and_eq_true] at hedges; exact hedges.2
      | nonLocalEdge _ => rw [hl] at hedges; simp only [Bool.and_eq_true] at hedges; exact hedges.2
  cases hm_used : cfg.merge.used with
  | v2 u0 u1 =>
  cases hm_tys : cfg.merge.tys with
  | v2 t0 t1 =>
  cases hm_dups : cfg.merge.dups with
  | v2 d0 d1 =>
  have hcompat' : slotCompat m cfg.hasRdrop cfg.hasIdrop u0 t0 d0 v0 h0_hint 0 = true ∧
                  slotCompat m cfg.hasRdrop cfg.hasIdrop u1 t1 d1 v1 h1_hint 1 = true := by
    unfold localEdgeSlotsCompat at hcompat
    rw [hm_used, hm_tys, hm_dups] at hcompat
    simp only [Bool.and_eq_true] at hcompat
    exact hcompat
  obtain ⟨hc0, hc1⟩ := hcompat'
  let k0 := effectiveSlotRcKind m cfg.hasIdrop v0.slotTy h0_hint 0
  let k1 := effectiveSlotRcKind m cfg.hasIdrop v1.slotTy h1_hint 1
  change LocalFieldReady h0 k0 h0_hint v0 at hr0
  change LocalFieldReady h0 k1 h1_hint v1 at hr1
  let ρ := AddrBij.id h0.cells.length
  let bp := h0.cells.length
  let hAlloc := (h0.allocBox (.v2 k0 k1) (.v2 v0 v1)).1
  have hbp_get : hAlloc.get? bp = some (HeapCell.fresh (.kBox .two (.v2 k0 k1) (.v2 v0 v1))) := by
    unfold hAlloc Heap.allocBox Heap.get?
    exact list_concat_getElem?_eq h0.cells _
  have hbp_ld0 : hAlloc.loadField bp 0 = some v0 := by
    unfold Heap.loadField; rw [hbp_get]; rfl
  have hbp_ld1 : hAlloc.loadField bp 1 = some v1 := by
    unfold Heap.loadField; rw [hbp_get]; rfl
  have hv0_ne_bp : ∀ a, (v0 = .vRcPtr a ∨ v0 = .vBigInt a) → bp ≠ a := by
    intro a hor heq
    have hbd := hr0.2.1
    cases hor with
    | inl h => rw [h] at hbd; exact Nat.ne_of_gt hbd heq
    | inr h => rw [h] at hbd; exact Nat.ne_of_gt hbd heq
  have hv1_ne_bp : ∀ a, (v1 = .vRcPtr a ∨ v1 = .vBigInt a) → bp ≠ a := by
    intro a hor heq
    have hbd := hr1.2.1
    cases hor with
    | inl h => rw [h] at hbd; exact Nat.ne_of_gt hbd heq
    | inr h => rw [h] at hbd; exact Nat.ne_of_gt hbd heq
  dsimp only [evalDiamondOrig, evalDiamondSroa]
  simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hedge, hdrop,
             evalMergeLoadsOrig, hm_used, hm_dups, evalLocalEdgeSroa, localEdgeRcKinds,
             FieldVec.getD]
  let hDup0 := if u0 then hAlloc.emitSlotDup d0 v0 else hAlloc
  have hslot0 : evalMergeSlotOrig hAlloc bp u0 d0 0 = (hDup0, if u0 then some v0 else none) := by
    unfold evalMergeSlotOrig hDup0
    cases u0 with
    | false => rfl
    | true => simp [hbp_ld0]
  have hld1_after0 : hDup0.loadField bp 1 = some v1 := by
    unfold hDup0
    cases u0 with
    | false => exact hbp_ld1
    | true => simp only [↓reduceIte]; rw [Heap.loadField_emitSlotDup_ne d0 v0 hv0_ne_bp 1]; exact hbp_ld1
  let hDup1 := if u1 then hDup0.emitSlotDup d1 v1 else hDup0
  have hslot1 : evalMergeSlotOrig hDup0 bp u1 d1 1 = (hDup1, if u1 then some v1 else none) := by
    unfold evalMergeSlotOrig hDup1
    cases u1 with
    | false => rfl
    | true => simp [hld1_after0]
  have hAlloc_eq : (h0.allocBox (.v2 k0 k1) (.v2 v0 v1)).fst = hAlloc := rfl
  have hbp_eq : (h0.allocBox (.v2 k0 k1) (.v2 v0 v1)).snd = bp := rfl
  rw [hAlloc_eq, hbp_eq, hslot0, hslot1]
  dsimp only []
  have hbp_get1 : hDup1.get? bp = some (HeapCell.fresh (.kBox .two (.v2 k0 k1) (.v2 v0 v1))) := by
    have h0' : hDup0.get? bp = some (HeapCell.fresh (.kBox .two (.v2 k0 k1) (.v2 v0 v1))) := by
      unfold hDup0
      cases u0 with
      | false => exact hbp_get
      | true => simp only [↓reduceIte]; rw [Heap.get?_emitSlotDup_ne d0 v0 hv0_ne_bp]; exact hbp_get
    unfold hDup1
    cases u1 with
    | false => exact h0'
    | true => simp only [↓reduceIte]; rw [Heap.get?_emitSlotDup_ne d1 v1 hv1_ne_bp]; exact h0'
  let cDead : HeapCell := { HeapCell.fresh (.kBox .two (.v2 k0 k1) (.v2 v0 v1)) with
                            rc := 0, live := false, drops := 1 }
  let hBoxDead : Heap := { cells := listSet hDup1.cells bp cDead,
                           boxAllocs := hDup1.boxAllocs, rcOps := hDup1.rcOps + 1 }
  have hrcdrop_eq : hDup1.rcDropPtr (.vRcPtr bp) =
      (hBoxDead.dropChildCell k0 v0).dropChildCell k1 v1 := by
    dsimp only [Heap.rcDropPtr]
    rw [hbp_get1]
    rfl
  rw [hrcdrop_eq]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · -- Exact Perceus RC preservation via `HeapSimDelta`
    have hs0 : HeapSim ρ h0 h0 := HeapSim.refl hwf0 hclosed0
    have hsAlloc : HeapSim ρ hAlloc h0 := hs0.allocBox_left (.v2 k0 k1) (.v2 v0 v1)
    have hAlloc_get_lt : ∀ a, a < h0.cells.length → hAlloc.get? a = h0.get? a := by
      intro a ha; unfold hAlloc Heap.allocBox Heap.get?; exact list_concat_getElem?_lt _ _ _ ha
    have hr0_alloc : LocalFieldReady hAlloc k0 h0_hint v0 := by
      refine ⟨hr0.1, hr0.2.1.mono (by simp [hAlloc, Heap.allocBox]), ?_⟩
      have hbody := hr0.2.2
      cases hk0 : k0 with
      | rcNone => rw [hk0] at hbody; exact hbody
      | rcInt =>
        rw [hk0] at hbody
        cases hbody with
        | inr hi => exact Or.inr hi
        | inl hbi =>
          obtain ⟨a, c, hv, hc, hlv⟩ := hbi
          exact Or.inl ⟨a, c, hv, (hAlloc_get_lt a (list_lt_of_getElem?_eq_some hc)).trans hc, hlv⟩
      | rcPtr =>
        rw [hk0] at hbody
        obtain ⟨a, c, hv, hc, hlv, hnb⟩ := hbody
        exact ⟨a, c, hv, (hAlloc_get_lt a (list_lt_of_getElem?_eq_some hc)).trans hc, hlv, hnb⟩
    have hd0 : HeapSimDelta ρ (fun x => 0 + slotDupDelta u0 k0 v0 x) hDup0 h0 :=
      hsAlloc.toDelta.emitSlotDup_compat hc0 hr0_alloc
    have hr1_dup0 : LocalFieldReady hDup0 k1 h1_hint v1 := by
      have hlen_dup0 : hDup0.cells.length = hAlloc.cells.length := by
        unfold hDup0
        cases u0 with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          cases d0 with
          | dupNone => rfl
          | dupPtr => cases v0 with | vRcPtr _ => exact Heap.incAddr_len _ _ | _ => rfl
          | dupInt => cases v0 with | vBigInt _ => exact Heap.incAddr_len _ _ | _ => rfl
      have hlive_dup0 : ∀ a c, h0.get? a = some c → c.live = true →
          ∃ c', hDup0.get? a = some c' ∧ c'.live = true ∧ c'.obj = c.obj := by
        intro a c hc hlv
        have hca : hAlloc.get? a = some c := (hAlloc_get_lt a (list_lt_of_getElem?_eq_some hc)).trans hc
        unfold hDup0
        cases u0 with
        | false => exact ⟨c, hca, hlv, rfl⟩
        | true =>
          cases d0 with
          | dupNone => exact ⟨c, hca, hlv, rfl⟩
          | dupPtr =>
            cases v0 <;> try exact ⟨c, hca, hlv, rfl⟩
            exact Heap.incAddr_preserves_live hca hlv
          | dupInt =>
            cases v0 <;> try exact ⟨c, hca, hlv, rfl⟩
            exact Heap.incAddr_preserves_live hca hlv
      refine ⟨hr1.1, hr1.2.1.mono (by rw [hlen_dup0]; simp [hAlloc, Heap.allocBox]), ?_⟩
      have hbody := hr1.2.2
      cases hk1 : k1 with
      | rcNone => rw [hk1] at hbody; exact hbody
      | rcInt =>
        rw [hk1] at hbody
        cases hbody with
        | inr hi => exact Or.inr hi
        | inl hbi =>
          obtain ⟨a, c, hv, hc, hlv⟩ := hbi
          obtain ⟨c', hc', hlv', _⟩ := hlive_dup0 a c hc hlv
          exact Or.inl ⟨a, c', hv, hc', hlv'⟩
      | rcPtr =>
        rw [hk1] at hbody
        obtain ⟨a, c, hv, hc, hlv, hnb⟩ := hbody
        obtain ⟨c', hc', hlv', hobj'⟩ := hlive_dup0 a c hc hlv
        exact ⟨a, c', hv, hc', hlv', fun ar rks fs => hobj'.symm ▸ hnb ar rks fs⟩
    have hd1 : HeapSimDelta ρ (fun x => (0 + slotDupDelta u0 k0 v0 x) + slotDupDelta u1 k1 v1 x) hDup1 h0 :=
      hd0.emitSlotDup_compat hc1 hr1_dup0
    have hbp_unmap : ρ.fwd bp = none := by simp [ρ, bp, AddrBij.id]
    have hdead_wf : cDead.WF := by simp [cDead, HeapCell.fresh, HeapCell.WF]
    have hd_dead : HeapSimDelta ρ (fun x => (0 + slotDupDelta u0 k0 v0 x) + slotDupDelta u1 k1 v1 x)
        hBoxDead h0 := by
      refine {
        wf1 := by
          intro a c hc
          by_cases ha : a = bp
          · subst ha
            have hlt := list_lt_of_getElem?_eq_some hbp_get1
            rw [listSet_getElem?_eq _ _ _ hlt] at hc
            injection hc with hc; subst hc; exact hdead_wf
          · rw [listSet_getElem?_ne _ _ _ _ ha] at hc
            exact hd1.wf1 a c hc
        wf2 := hd1.wf2
        domFwd := fun a b hab => by
          dsimp only [hBoxDead]; rw [listSet_length]; exact hd1.domFwd a b hab
        covBwd := hd1.covBwd
        cellSim := by
          intro a b c1 c2 hab hc1' hc2'
          have hne : a ≠ bp := by intro h; subst h; rw [hbp_unmap] at hab; cases hab
          dsimp only [hBoxDead, Heap.get?] at hc1'
          rw [listSet_getElem?_ne _ _ _ _ hne] at hc1'
          exact hd1.cellSim a b c1 c2 hab hc1' hc2'
      }
    have hv0_sim : ValSim ρ v0 v0 := ValSim.refl_of_bounded hr0.2.1
    have hv1_sim : ValSim ρ v1 v1 := ValSim.refl_of_bounded hr1.2.1
    have hlive0_h0 : ∀ b, (k0 = .rcPtr ∧ v0 = .vRcPtr b ∨ k0 = .rcInt ∧ v0 = .vBigInt b) →
        ∃ c2, h0.get? b = some c2 ∧ c2.live = true ∧
          (k0 = .rcPtr → ∀ ar rks fs, c2.obj ≠ .kBox ar rks fs) := by
      intro b hor
      cases hor with
      | inl h =>
        obtain ⟨hk, hv⟩ := h
        have hbody := hr0.2.2; rw [hk] at hbody
        obtain ⟨a', c, hv', hc, hlv, hnb⟩ := hbody
        rw [hv] at hv'; injection hv' with hv'; subst hv'
        exact ⟨c, hc, hlv, fun _ => hnb⟩
      | inr h =>
        obtain ⟨hk, hv⟩ := h
        have hbody := hr0.2.2; rw [hk] at hbody
        cases hbody with
        | inr hi => obtain ⟨n, hn⟩ := hi; rw [hv] at hn; cases hn
        | inl hbi =>
          obtain ⟨a', c, hv', hc, hlv⟩ := hbi
          rw [hv] at hv'; injection hv' with hv'; subst hv'
          exact ⟨c, hc, hlv, fun hcontr => by rw [hk] at hcontr; cases hcontr⟩
    -- Teardown slot 0
    have ht0 := hd_dead.teardown_slot u0 k0 v0 v0 hv0_sim
      (by
        intro a hor
        obtain ⟨c2, hc2, hlv2, _⟩ := hlive0_h0 a hor
        have hlt := list_lt_of_getElem?_eq_some hc2
        have hfwd : ρ.fwd a = some a := by simp [ρ, AddrBij.id, hlt]
        have hnn : 0 ≤ (0 + slotDupDelta u0 k0 v0 a) + slotDupDelta u1 k1 v1 a := by
          have := slotDupDelta_nonneg u0 k0 v0 a
          have := slotDupDelta_nonneg u1 k1 v1 a
          omega
        exact hd_dead.live_left_of_live_right hfwd hc2 hlv2 hnn)
      hlive0_h0
    -- Slot 1 liveness on `hSroa0 := if u0 then h0 else h0.emitSlotDrop k0 v0`
    let hSroa0 := if u0 then h0 else h0.emitSlotDrop k0 v0
    have hlive1_sroa0 : ∀ b, (k1 = .rcPtr ∧ v1 = .vRcPtr b ∨ k1 = .rcInt ∧ v1 = .vBigInt b) →
        ∃ c2, hSroa0.get? b = some c2 ∧ c2.live = true ∧
          (k1 = .rcPtr → ∀ ar rks fs, c2.obj ≠ .kBox ar rks fs) := by
      intro b hor
      have h0_cell : ∃ c0, h0.get? b = some c0 ∧ c0.live = true ∧
          (k1 = .rcPtr → ∀ ar rks fs, c0.obj ≠ .kBox ar rks fs) := by
        cases hor with
        | inl h =>
          obtain ⟨hk, hv⟩ := h
          have hbody := hr1.2.2; rw [hk] at hbody
          obtain ⟨a', c, hv', hc, hlv, hnb⟩ := hbody
          rw [hv] at hv'; injection hv' with hv'; subst hv'
          exact ⟨c, hc, hlv, fun _ => hnb⟩
        | inr h =>
          obtain ⟨hk, hv⟩ := h
          have hbody := hr1.2.2; rw [hk] at hbody
          cases hbody with
          | inr hi => obtain ⟨n, hn⟩ := hi; rw [hv] at hn; cases hn
          | inl hbi =>
            obtain ⟨a', c, hv', hc, hlv⟩ := hbi
            rw [hv] at hv'; injection hv' with hv'; subst hv'
            exact ⟨c, hc, hlv, fun hcontr => by rw [hk] at hcontr; cases hcontr⟩
      obtain ⟨c0, hc0_get, hlv0, hnb0⟩ := h0_cell
      unfold hSroa0
      cases u0 with
      | true => exact ⟨c0, hc0_get, hlv0, hnb0⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnonbox0 : ∀ ax cx, k0 = .rcPtr → v0 = .vRcPtr ax → h0.get? ax = some cx →
            ∀ ar rks fs, cx.obj ≠ .kBox ar rks fs := by
          intro ax cx hk0 hv0 hgx
          obtain ⟨c2, hc2, _, hnb2⟩ := hlive0_h0 ax (Or.inl ⟨hk0, hv0⟩)
          rw [hc2] at hgx; injection hgx with hgx; subst hgx
          exact hnb2 hk0
        obtain ⟨c', hc', hobj', hrc'⟩ :=
          Heap.emitSlotDrop_preserves_cell_rc k0 v0 b c0 hc0_get hnonbox0
        have hwf_s0 : (h0.emitSlotDrop k0 v0).WF := ht0.wf2
        have hwf_c' := hwf_s0 b c' hc'
        have hpos' : 0 < c'.rc := by
          cases hrc' with
          | inl heq =>
            rw [heq]
            have hlv := (hwf0 b c0 hc0_get).2
            rw [hlv0] at hlv
            exact of_decide_eq_true hlv.symm
          | inr hdec =>
            obtain ⟨hrcdec, hor0⟩ := hdec
            have hge2 := hrc1_safe b c0 hor0 hor hc0_get
            omega
        refine ⟨c', hc', ?_, fun hk1 => hobj'.symm ▸ hnb0 hk1⟩
        rw [hwf_c'.2]
        exact decide_eq_true hpos'
    -- Teardown slot 1
    have ht1 := ht0.teardown_slot u1 k1 v1 v1 hv1_sim
      (by
        intro a hor
        obtain ⟨c2, hc2, hlv2, _⟩ := hlive1_sroa0 a hor
        have hlt : a < h0.cells.length := by
          cases hor with
          | inl h => have hbd := hr1.2.1; rw [h.2] at hbd; exact hbd
          | inr h => have hbd := hr1.2.1; rw [h.2] at hbd; exact hbd
        have hfwd : ρ.fwd a = some a := by simp [ρ, AddrBij.id, hlt]
        have hnn : 0 ≤ ((0 + slotDupDelta u0 k0 v0 a) + slotDupDelta u1 k1 v1 a) -
            slotDupDelta u0 k0 v0 a := by
          have := slotDupDelta_nonneg u1 k1 v1 a
          omega
        exact ht0.live_left_of_live_right hfwd hc2 hlv2 hnn)
      hlive1_sroa0
    -- Net delta is identically 0!
    exact ht1.toHeapSim (fun x => by omega)
  · -- Exact box allocation elimination (`+1`!)
    have h1 := (Heap.dropChildCell_metrics (hBoxDead.dropChildCell k0 v0) k1 v1).1
    have h2 := (Heap.dropChildCell_metrics hBoxDead k0 v0).1
    have h3 : hBoxDead.boxAllocs = hDup1.boxAllocs := rfl
    have h4 : hDup1.boxAllocs = hDup0.boxAllocs := by
      unfold hDup1; cases u1 <;> simp [Heap.emitSlotDup_boxAllocs]
    have h5 : hDup0.boxAllocs = hAlloc.boxAllocs := by
      unfold hDup0; cases u0 <;> simp [Heap.emitSlotDup_boxAllocs]
    have h6 : hAlloc.boxAllocs = h0.boxAllocs + 1 := rfl
    have hs1 : (if u0 then h0 else h0.emitSlotDrop k0 v0).boxAllocs = h0.boxAllocs := by
      cases u0 <;> simp [Heap.emitSlotDrop_boxAllocs]
    have hs2 : (if u1 then (if u0 then h0 else h0.emitSlotDrop k0 v0)
                else (if u0 then h0 else h0.emitSlotDrop k0 v0).emitSlotDrop k1 v1).boxAllocs =
               (if u0 then h0 else h0.emitSlotDrop k0 v0).boxAllocs := by
      cases u1 <;> simp [Heap.emitSlotDrop_boxAllocs]
    dsimp only [k0, k1] at h1 h2 hs1 hs2 ⊢; omega
  · -- Exact original RC op count
    have h1 := (Heap.dropChildCell_metrics (hBoxDead.dropChildCell k0 v0) k1 v1).2
    have h2 := (Heap.dropChildCell_metrics hBoxDead k0 v0).2
    have h3 : hBoxDead.rcOps = hDup1.rcOps + 1 := rfl
    have h4 : hDup1.rcOps = hDup0.rcOps + slotDupRcOps u1 d1 := Heap.emitSlotDup_rcOps hDup0 u1 d1 v1
    have h5 : hDup0.rcOps = hAlloc.rcOps + slotDupRcOps u0 d0 := Heap.emitSlotDup_rcOps hAlloc u0 d0 v0
    have h6 : hAlloc.rcOps = h0.rcOps := rfl
    omega
  · -- Exact SROA RC op count
    have hs0 : (if u0 then h0 else h0.emitSlotDrop k0 v0).rcOps =
               h0.rcOps + slotEdgeDropRcOps u0 k0 := by
      cases u0 with
      | true => simp [slotEdgeDropRcOps]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, slotEdgeDropRcOps]
        cases k0 <;> exact Heap.emitSlotDrop_rcOps _ _ _
    have hs1 : (if u1 then (if u0 then h0 else h0.emitSlotDrop k0 v0)
                else (if u0 then h0 else h0.emitSlotDrop k0 v0).emitSlotDrop k1 v1).rcOps =
               (if u0 then h0 else h0.emitSlotDrop k0 v0).rcOps + slotEdgeDropRcOps u1 k1 := by
      cases u1 with
      | true => simp [slotEdgeDropRcOps]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, slotEdgeDropRcOps]
        cases k1 <;> exact Heap.emitSlotDrop_rcOps _ _ _
    dsimp only [k0, k1] at hs0 hs1 ⊢; omega

/-- **3-Field Local-Edge Diamond PHI-SROA Soundness & Exact RC Elimination Theorem**:
    Proves field-wise equivalence, exact Perceus RC preservation (`HeapSim`),
    strict `-1` box allocation savings, and exact RC op accounting for 3-field structs/tuples
    (e.g., `Vec3`, 3-element tuples, 3-field records with mixed scalar/RC/BigInt fields). -/
theorem diamond_phi_sroa_local3_sound (cfg : DiamondCfg .three)
    (hvalid : diamondPhiPlanValid cfg = true)
    (cond : Bool) (h0 : Heap) (hwf0 : h0.WF) (hclosed0 : h0.Closed)
    (m : AllocMeta .three) (v0 v1 v2 : Val) (h0_hint h1_hint h2_hint : NonBiHint)
    (hedge : (if cond then cfg.edgeL else cfg.edgeR) =
      .localEdge m (.v3 v0 v1 v2) (.v3 h0_hint h1_hint h2_hint))
    (hr0 : LocalFieldReady h0 (effectiveSlotRcKind m cfg.hasIdrop v0.slotTy h0_hint 0) h0_hint v0)
    (hr1 : LocalFieldReady h0 (effectiveSlotRcKind m cfg.hasIdrop v1.slotTy h1_hint 1) h1_hint v1)
    (hr2 : LocalFieldReady h0 (effectiveSlotRcKind m cfg.hasIdrop v2.slotTy h2_hint 2) h2_hint v2)
    (hdisj01 : ∀ a, (v0 = .vRcPtr a ∨ v0 = .vBigInt a) → (v1 = .vRcPtr a ∨ v1 = .vBigInt a) → False)
    (hdisj02 : ∀ a, (v0 = .vRcPtr a ∨ v0 = .vBigInt a) → (v2 = .vRcPtr a ∨ v2 = .vBigInt a) → False)
    (hdisj12 : ∀ a, (v1 = .vRcPtr a ∨ v1 = .vBigInt a) → (v2 = .vRcPtr a ∨ v2 = .vBigInt a) → False) :
    let (hOrig, resOrig) := evalDiamondOrig cfg cond h0
    let (hSroa, resSroa) := evalDiamondSroa cfg cond h0
    resOrig = resSroa ∧
    HeapSim (AddrBij.id h0.cells.length) hOrig hSroa ∧
    hOrig.boxAllocs = hSroa.boxAllocs + 1 ∧
    hOrig.rcOps = h0.rcOps +
      slotDupRcOps (cfg.merge.used.getD 0 false) (cfg.merge.dups.getD 0 .dupNone) +
      slotDupRcOps (cfg.merge.used.getD 1 false) (cfg.merge.dups.getD 1 .dupNone) +
      slotDupRcOps (cfg.merge.used.getD 2 false) (cfg.merge.dups.getD 2 .dupNone) + 1 ∧
    hSroa.rcOps = h0.rcOps +
      slotEdgeDropRcOps (cfg.merge.used.getD 0 false) (effectiveSlotRcKind m cfg.hasIdrop v0.slotTy h0_hint 0) +
      slotEdgeDropRcOps (cfg.merge.used.getD 1 false) (effectiveSlotRcKind m cfg.hasIdrop v1.slotTy h1_hint 1) +
      slotEdgeDropRcOps (cfg.merge.used.getD 2 false) (effectiveSlotRcKind m cfg.hasIdrop v2.slotTy h2_hint 2) := by
  have hdrop : cfg.merge.hasDrop = true := by
    unfold diamondPhiPlanValid at hvalid
    simp only [Bool.and_eq_true] at hvalid
    exact hvalid.1.1.1.1.1.2
  have hcompat : localEdgeSlotsCompat m cfg.hasRdrop cfg.hasIdrop cfg.merge
      (.v3 v0 v1 v2) (.v3 h0_hint h1_hint h2_hint) = true := by
    unfold diamondPhiPlanValid at hvalid
    simp only [Bool.and_eq_true] at hvalid
    have hedges := hvalid.2
    cases cond with
    | true =>
      simp only [↓reduceIte] at hedge
      rw [hedge] at hedges
      cases hr : cfg.edgeR with
      | localEdge _ _ _ => rw [hr] at hedges; simp only [Bool.and_eq_true] at hedges; exact hedges.1.2
      | nonLocalEdge _ => rw [hr] at hedges; simp only [Bool.and_eq_true] at hedges; exact hedges.2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hedge
      rw [hedge] at hedges
      cases hl : cfg.edgeL with
      | localEdge _ _ _ => rw [hl] at hedges; simp only [Bool.and_eq_true] at hedges; exact hedges.2
      | nonLocalEdge _ => rw [hl] at hedges; simp only [Bool.and_eq_true] at hedges; exact hedges.2
  cases hm_used : cfg.merge.used with
  | v3 u0 u1 u2 =>
  cases hm_tys : cfg.merge.tys with
  | v3 t0 t1 t2 =>
  cases hm_dups : cfg.merge.dups with
  | v3 d0 d1 d2 =>
  have hcompat' : slotCompat m cfg.hasRdrop cfg.hasIdrop u0 t0 d0 v0 h0_hint 0 = true ∧
                  slotCompat m cfg.hasRdrop cfg.hasIdrop u1 t1 d1 v1 h1_hint 1 = true ∧
                  slotCompat m cfg.hasRdrop cfg.hasIdrop u2 t2 d2 v2 h2_hint 2 = true := by
    unfold localEdgeSlotsCompat at hcompat
    rw [hm_used, hm_tys, hm_dups] at hcompat
    simp only [Bool.and_eq_true] at hcompat
    exact ⟨hcompat.1.1, hcompat.1.2, hcompat.2⟩
  obtain ⟨hc0, hc1, hc2⟩ := hcompat'
  let k0 := effectiveSlotRcKind m cfg.hasIdrop v0.slotTy h0_hint 0
  let k1 := effectiveSlotRcKind m cfg.hasIdrop v1.slotTy h1_hint 1
  let k2 := effectiveSlotRcKind m cfg.hasIdrop v2.slotTy h2_hint 2
  change LocalFieldReady h0 k0 h0_hint v0 at hr0
  change LocalFieldReady h0 k1 h1_hint v1 at hr1
  change LocalFieldReady h0 k2 h2_hint v2 at hr2
  let ρ := AddrBij.id h0.cells.length
  let bp := h0.cells.length
  let hAlloc := (h0.allocBox (.v3 k0 k1 k2) (.v3 v0 v1 v2)).1
  have hbp_get : hAlloc.get? bp = some (HeapCell.fresh (.kBox .three (.v3 k0 k1 k2) (.v3 v0 v1 v2))) := by
    unfold hAlloc Heap.allocBox Heap.get?; exact list_concat_getElem?_eq h0.cells _
  have hbp_ld0 : hAlloc.loadField bp 0 = some v0 := by unfold Heap.loadField; rw [hbp_get]; rfl
  have hbp_ld1 : hAlloc.loadField bp 1 = some v1 := by unfold Heap.loadField; rw [hbp_get]; rfl
  have hbp_ld2 : hAlloc.loadField bp 2 = some v2 := by unfold Heap.loadField; rw [hbp_get]; rfl
  have hne_bp : ∀ (v : Val), v.Bounded h0.cells.length → ∀ a, (v = .vRcPtr a ∨ v = .vBigInt a) → bp ≠ a := by
    intro v hbd a hor heq
    cases hor with
    | inl h => rw [h] at hbd; exact Nat.ne_of_gt hbd heq
    | inr h => rw [h] at hbd; exact Nat.ne_of_gt hbd heq
  have hv0_ne_bp := hne_bp v0 hr0.2.1
  have hv1_ne_bp := hne_bp v1 hr1.2.1
  have hv2_ne_bp := hne_bp v2 hr2.2.1
  dsimp only [evalDiamondOrig, evalDiamondSroa]
  simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hedge, hdrop,
             evalMergeLoadsOrig, hm_used, hm_dups, evalLocalEdgeSroa, localEdgeRcKinds,
             FieldVec.getD]
  let hDup0 := if u0 then hAlloc.emitSlotDup d0 v0 else hAlloc
  let hDup1 := if u1 then hDup0.emitSlotDup d1 v1 else hDup0
  let hDup2 := if u2 then hDup1.emitSlotDup d2 v2 else hDup1
  have hslot0 : evalMergeSlotOrig hAlloc bp u0 d0 0 = (hDup0, if u0 then some v0 else none) := by
    unfold evalMergeSlotOrig hDup0; cases u0 <;> simp [hbp_ld0]
  have hld1_after0 : hDup0.loadField bp 1 = some v1 := by
    unfold hDup0; cases u0 with
    | false => exact hbp_ld1
    | true => simp only [↓reduceIte]; rw [Heap.loadField_emitSlotDup_ne d0 v0 hv0_ne_bp 1]; exact hbp_ld1
  have hslot1 : evalMergeSlotOrig hDup0 bp u1 d1 1 = (hDup1, if u1 then some v1 else none) := by
    unfold evalMergeSlotOrig hDup1; cases u1 <;> simp [hld1_after0]
  have hld2_after1 : hDup1.loadField bp 2 = some v2 := by
    have h20 : hDup0.loadField bp 2 = some v2 := by
      unfold hDup0; cases u0 with
      | false => exact hbp_ld2
      | true => simp only [↓reduceIte]; rw [Heap.loadField_emitSlotDup_ne d0 v0 hv0_ne_bp 2]; exact hbp_ld2
    unfold hDup1; cases u1 with
    | false => exact h20
    | true => simp only [↓reduceIte]; rw [Heap.loadField_emitSlotDup_ne d1 v1 hv1_ne_bp 2]; exact h20
  have hslot2 : evalMergeSlotOrig hDup1 bp u2 d2 2 = (hDup2, if u2 then some v2 else none) := by
    unfold evalMergeSlotOrig hDup2; cases u2 <;> simp [hld2_after1]
  have hAlloc_eq : (h0.allocBox (.v3 k0 k1 k2) (.v3 v0 v1 v2)).fst = hAlloc := rfl
  have hbp_eq : (h0.allocBox (.v3 k0 k1 k2) (.v3 v0 v1 v2)).snd = bp := rfl
  rw [hAlloc_eq, hbp_eq, hslot0, hslot1, hslot2]
  dsimp only []
  have hbp_get2 : hDup2.get? bp = some (HeapCell.fresh (.kBox .three (.v3 k0 k1 k2) (.v3 v0 v1 v2))) := by
    have h0' : hDup0.get? bp = some (HeapCell.fresh (.kBox .three (.v3 k0 k1 k2) (.v3 v0 v1 v2))) := by
      unfold hDup0; cases u0 with
      | false => exact hbp_get
      | true => simp only [↓reduceIte]; rw [Heap.get?_emitSlotDup_ne d0 v0 hv0_ne_bp]; exact hbp_get
    have h1' : hDup1.get? bp = some (HeapCell.fresh (.kBox .three (.v3 k0 k1 k2) (.v3 v0 v1 v2))) := by
      unfold hDup1; cases u1 with
      | false => exact h0'
      | true => simp only [↓reduceIte]; rw [Heap.get?_emitSlotDup_ne d1 v1 hv1_ne_bp]; exact h0'
    unfold hDup2; cases u2 with
    | false => exact h1'
    | true => simp only [↓reduceIte]; rw [Heap.get?_emitSlotDup_ne d2 v2 hv2_ne_bp]; exact h1'
  let cDead : HeapCell := { HeapCell.fresh (.kBox .three (.v3 k0 k1 k2) (.v3 v0 v1 v2)) with
                            rc := 0, live := false, drops := 1 }
  let hBoxDead : Heap := { cells := listSet hDup2.cells bp cDead,
                           boxAllocs := hDup2.boxAllocs, rcOps := hDup2.rcOps + 1 }
  have hrcdrop_eq : hDup2.rcDropPtr (.vRcPtr bp) =
      ((hBoxDead.dropChildCell k0 v0).dropChildCell k1 v1).dropChildCell k2 v2 := by
    dsimp only [Heap.rcDropPtr]; rw [hbp_get2]; rfl
  rw [hrcdrop_eq]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · -- Exact Perceus RC preservation via `HeapSimDelta` across all 3 slots
    have hs0 : HeapSim ρ h0 h0 := HeapSim.refl hwf0 hclosed0
    have hsAlloc : HeapSim ρ hAlloc h0 := hs0.allocBox_left (.v3 k0 k1 k2) (.v3 v0 v1 v2)
    have hAlloc_get_lt : ∀ a, a < h0.cells.length → hAlloc.get? a = h0.get? a := by
      intro a ha; unfold hAlloc Heap.allocBox Heap.get?; exact list_concat_getElem?_lt _ _ _ ha
    have liftReady_alloc : ∀ rk hnt v, LocalFieldReady h0 rk hnt v → LocalFieldReady hAlloc rk hnt v := by
      intro rk hnt v hr
      refine ⟨hr.1, hr.2.1.mono (by simp [hAlloc, Heap.allocBox]), ?_⟩
      have hbody := hr.2.2
      cases rk with
      | rcNone => exact hbody
      | rcInt =>
        cases hbody with
        | inr hi => exact Or.inr hi
        | inl hbi =>
          obtain ⟨a, c, hv, hc, hlv⟩ := hbi
          exact Or.inl ⟨a, c, hv, (hAlloc_get_lt a (list_lt_of_getElem?_eq_some hc)).trans hc, hlv⟩
      | rcPtr =>
        obtain ⟨a, c, hv, hc, hlv, hnb⟩ := hbody
        exact ⟨a, c, hv, (hAlloc_get_lt a (list_lt_of_getElem?_eq_some hc)).trans hc, hlv, hnb⟩
    have liftReady_dup : ∀ (hx : Heap) (u : Bool) (dk : DupKind) (vx : Val) rk hnt v,
        LocalFieldReady hx rk hnt v → LocalFieldReady (if u then hx.emitSlotDup dk vx else hx) rk hnt v := by
      intro hx u dk vx rk hnt v hr
      have hlen : (if u then hx.emitSlotDup dk vx else hx).cells.length = hx.cells.length := by
        cases u with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          cases dk with
          | dupNone => rfl
          | dupPtr => cases vx with | vRcPtr _ => exact Heap.incAddr_len _ _ | _ => rfl
          | dupInt => cases vx with | vBigInt _ => exact Heap.incAddr_len _ _ | _ => rfl
      have hlive : ∀ a c, hx.get? a = some c → c.live = true →
          ∃ c', (if u then hx.emitSlotDup dk vx else hx).get? a = some c' ∧ c'.live = true ∧ c'.obj = c.obj := by
        intro a c hc hlv
        cases u with
        | false => exact ⟨c, hc, hlv, rfl⟩
        | true =>
          simp only [↓reduceIte]
          cases dk with
          | dupNone => exact ⟨c, hc, hlv, rfl⟩
          | dupPtr => cases vx with | vRcPtr _ => exact Heap.incAddr_preserves_live hc hlv | _ => exact ⟨c, hc, hlv, rfl⟩
          | dupInt => cases vx with | vBigInt _ => exact Heap.incAddr_preserves_live hc hlv | _ => exact ⟨c, hc, hlv, rfl⟩
      refine ⟨hr.1, hr.2.1.mono (by rw [hlen]; exact Nat.le_refl _), ?_⟩
      have hbody := hr.2.2
      cases rk with
      | rcNone => exact hbody
      | rcInt =>
        cases hbody with
        | inr hi => exact Or.inr hi
        | inl hbi =>
          obtain ⟨a, c, hv, hc, hlv⟩ := hbi
          obtain ⟨c', hc', hlv', _⟩ := hlive a c hc hlv
          exact Or.inl ⟨a, c', hv, hc', hlv'⟩
      | rcPtr =>
        obtain ⟨a, c, hv, hc, hlv, hnb⟩ := hbody
        obtain ⟨c', hc', hlv', hobj'⟩ := hlive a c hc hlv
        exact ⟨a, c', hv, hc', hlv', fun ar rks fs => hobj'.symm ▸ hnb ar rks fs⟩
    have hd0 := hsAlloc.toDelta.emitSlotDup_compat hc0 (liftReady_alloc _ _ _ hr0)
    have hd1 := hd0.emitSlotDup_compat hc1 (liftReady_dup _ _ _ _ _ _ _ (liftReady_alloc _ _ _ hr1))
    have hd2 := hd1.emitSlotDup_compat hc2
      (liftReady_dup _ _ _ _ _ _ _ (liftReady_dup _ _ _ _ _ _ _ (liftReady_alloc _ _ _ hr2)))
    have hbp_unmap : ρ.fwd bp = none := by simp [ρ, bp, AddrBij.id]
    have hdead_wf : cDead.WF := by simp [cDead, HeapCell.fresh, HeapCell.WF]
    have hd_dead : HeapSimDelta ρ
        (fun x => ((0 + slotDupDelta u0 k0 v0 x) + slotDupDelta u1 k1 v1 x) + slotDupDelta u2 k2 v2 x)
        hBoxDead h0 := by
      refine {
        wf1 := by
          intro a c hc
          by_cases ha : a = bp
          · subst ha
            have hlt := list_lt_of_getElem?_eq_some hbp_get2
            rw [listSet_getElem?_eq _ _ _ hlt] at hc
            injection hc with hc; subst hc; exact hdead_wf
          · rw [listSet_getElem?_ne _ _ _ _ ha] at hc
            exact hd2.wf1 a c hc
        wf2 := hd2.wf2
        domFwd := fun a b hab => by dsimp only [hBoxDead]; rw [listSet_length]; exact hd2.domFwd a b hab
        covBwd := hd2.covBwd
        cellSim := by
          intro a b c1 c2 hab hc1' hc2'
          have hne : a ≠ bp := by intro h; subst h; rw [hbp_unmap] at hab; cases hab
          dsimp only [hBoxDead, Heap.get?] at hc1'
          rw [listSet_getElem?_ne _ _ _ _ hne] at hc1'
          exact hd2.cellSim a b c1 c2 hab hc1' hc2'
      }
    have mkLive0 : ∀ {rk hnt v}, LocalFieldReady h0 rk hnt v →
        ∀ b, (rk = .rcPtr ∧ v = .vRcPtr b ∨ rk = .rcInt ∧ v = .vBigInt b) →
          ∃ c2, h0.get? b = some c2 ∧ c2.live = true ∧
            (rk = .rcPtr → ∀ ar rks fs, c2.obj ≠ .kBox ar rks fs) := by
      intro rk hnt v hr b hor
      cases hor with
      | inl h =>
        obtain ⟨hk, hv⟩ := h; have hbody := hr.2.2; rw [hk] at hbody
        obtain ⟨a', c, hv', hc, hlv, hnb⟩ := hbody
        rw [hv] at hv'; injection hv' with hv'; subst hv'
        exact ⟨c, hc, hlv, fun _ => hnb⟩
      | inr h =>
        obtain ⟨hk, hv⟩ := h; have hbody := hr.2.2; rw [hk] at hbody
        cases hbody with
        | inr hi => obtain ⟨n, hn⟩ := hi; rw [hv] at hn; cases hn
        | inl hbi =>
          obtain ⟨a', c, hv', hc, hlv⟩ := hbi
          rw [hv] at hv'; injection hv' with hv'; subst hv'
          exact ⟨c, hc, hlv, fun hcontr => by rw [hk] at hcontr; cases hcontr⟩
    have hlive0_h0 := mkLive0 hr0
    have hlive1_h0 := mkLive0 hr1
    have hlive2_h0 := mkLive0 hr2
    have stepLive_disj : ∀ (hx : Heap) (u : Bool) (rkx : SlotRcKind) (vx : Val)
        (hnbx : ∀ ax cx, rkx = .rcPtr → vx = .vRcPtr ax → hx.get? ax = some cx →
          ∀ ar rks fs, cx.obj ≠ .kBox ar rks fs)
        (b : Addr) (c : HeapCell) (hc : hx.get? b = some c) (hlv : c.live = true)
        (hneq : ¬ (vx = .vRcPtr b ∨ vx = .vBigInt b)),
        ∃ c', (if u then hx else hx.emitSlotDrop rkx vx).get? b = some c' ∧
          c'.live = true ∧ c'.obj = c.obj := by
      intro hx u rkx vx hnbx b c hc hlv hneq
      cases u with
      | true => exact ⟨c, hc, hlv, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨c', hc', hobj', hrc'⟩ := Heap.emitSlotDrop_preserves_cell_rc rkx vx b c hc hnbx
        cases hrc' with
        | inl heq =>
          -- Since `c'.rc = c.rc` and `c.live = true` (Wait: need WF or direct!)
          -- Actually, when `vx ≠ .vRcPtr b ∧ vx ≠ .vBigInt b`, `emitSlotDrop` doesn't even touch `b`!
          have hsame : (hx.emitSlotDrop rkx vx).get? b = hx.get? b := by
            cases rkx with
            | rcNone => rfl
            | rcInt =>
              cases vx with
              | vI64 _ => rfl
              | vF64 _ => rfl
              | vRcPtr _ => rfl
              | vBigInt ax =>
                have hne : b ≠ ax := fun h => hneq (Or.inr (h ▸ rfl))
                dsimp only [Heap.emitSlotDrop, Heap.rcDropInt, Heap.decAddrLeaf]
                cases hx.get? ax with
                | none => rfl
                | some cx =>
                  dsimp only []
                  cases cx.live with
                  | false => rfl
                  | true => simp only [↓reduceIte]; unfold Heap.get?; exact listSet_getElem?_ne _ _ _ _ hne
            | rcPtr =>
              cases vx with
              | vI64 _ => rfl
              | vF64 _ => rfl
              | vBigInt _ => rfl
              | vRcPtr ax =>
                have hne : b ≠ ax := fun h => hneq (Or.inl (h ▸ rfl))
                dsimp only [Heap.emitSlotDrop, Heap.rcDropPtr]
                cases hgx : hx.get? ax with
                | none => rfl
                | some cx =>
                  dsimp only []
                  cases cx.live with
                  | false => rfl
                  | true =>
                    simp only [↓reduceIte]
                    have hno_c :
                        (if (cx.rc - 1 == 0) = true then
                          match cx.obj with
                          | .kBox _ rks fs =>
                            (Heap.mk (listSet hx.cells ax { cx with rc := cx.rc - 1, live := decide (0 < cx.rc - 1), drops := cx.drops + 1 })
                              hx.boxAllocs (hx.rcOps + 1)).dropBoxChildren rks fs
                          | _ => Heap.mk (listSet hx.cells ax { cx with rc := cx.rc - 1, live := decide (0 < cx.rc - 1), drops := cx.drops + 1 })
                              hx.boxAllocs (hx.rcOps + 1)
                        else Heap.mk (listSet hx.cells ax { cx with rc := cx.rc - 1, live := decide (0 < cx.rc - 1), drops := cx.drops + 1 })
                              hx.boxAllocs (hx.rcOps + 1)) =
                        Heap.mk (listSet hx.cells ax { cx with rc := cx.rc - 1, live := decide (0 < cx.rc - 1), drops := cx.drops + 1 })
                          hx.boxAllocs (hx.rcOps + 1) := by
                      split
                      · cases hobj : cx.obj with
                        | kLeaf _ _ => rfl
                        | kBigInt _ => rfl
                        | kBox ar rks fs => exact False.elim (hnbx ax cx rfl rfl hgx ar rks fs hobj)
                      · rfl
                    rw [hno_c]
                    unfold Heap.get?
                    exact listSet_getElem?_ne _ _ _ _ hne
          exact ⟨c, hsame.trans hc, hlv, rfl⟩
        | inr hbad =>
          obtain ⟨_, horx⟩ := hbad
          cases horx with
          | inl h => exact False.elim (hneq (Or.inl h.2))
          | inr h => exact False.elim (hneq (Or.inr h.2))
    -- Teardown slot 0
    have ht0 := hd_dead.teardown_slot u0 k0 v0 v0 (ValSim.refl_of_bounded hr0.2.1)
      (by
        intro a hor
        obtain ⟨c2, hc2, hlv2, _⟩ := hlive0_h0 a hor
        have hfwd : ρ.fwd a = some a := by simp [ρ, AddrBij.id, list_lt_of_getElem?_eq_some hc2]
        have hnn : 0 ≤ ((0 + slotDupDelta u0 k0 v0 a) + slotDupDelta u1 k1 v1 a) + slotDupDelta u2 k2 v2 a := by
          have := slotDupDelta_nonneg u0 k0 v0 a
          have := slotDupDelta_nonneg u1 k1 v1 a
          have := slotDupDelta_nonneg u2 k2 v2 a
          omega
        exact hd_dead.live_left_of_live_right hfwd hc2 hlv2 hnn)
      hlive0_h0
    have hnb0_h0 : ∀ ax cx, k0 = .rcPtr → v0 = .vRcPtr ax → h0.get? ax = some cx →
        ∀ ar rks fs, cx.obj ≠ .kBox ar rks fs := by
      intro ax cx hk0 hv0 hgx
      obtain ⟨c2, hc2, _, hnb2⟩ := hlive0_h0 ax (Or.inl ⟨hk0, hv0⟩)
      rw [hc2] at hgx; injection hgx with hgx; subst hgx; exact hnb2 hk0
    let hSroa0 := if u0 then h0 else h0.emitSlotDrop k0 v0
    have hlive1_s0 : ∀ b, (k1 = .rcPtr ∧ v1 = .vRcPtr b ∨ k1 = .rcInt ∧ v1 = .vBigInt b) →
        ∃ c2, hSroa0.get? b = some c2 ∧ c2.live = true ∧
          (k1 = .rcPtr → ∀ ar rks fs, c2.obj ≠ .kBox ar rks fs) := by
      intro b hor
      obtain ⟨c0, hc0_g, hlv0, hnb0⟩ := hlive1_h0 b hor
      have hneq : ¬ (v0 = .vRcPtr b ∨ v0 = .vBigInt b) := fun h0v =>
        hdisj01 b h0v (by cases hor with | inl h => exact Or.inl h.2 | inr h => exact Or.inr h.2)
      obtain ⟨c', hc', hlv', hobj'⟩ := stepLive_disj h0 u0 k0 v0 hnb0_h0 b c0 hc0_g hlv0 hneq
      exact ⟨c', hc', hlv', fun hk1 => hobj'.symm ▸ hnb0 hk1⟩
    -- Teardown slot 1
    have ht1 := ht0.teardown_slot u1 k1 v1 v1 (ValSim.refl_of_bounded hr1.2.1)
      (by
        intro a hor
        obtain ⟨c2, hc2, hlv2, _⟩ := hlive1_s0 a hor
        have hlt : a < h0.cells.length := by
          cases hor with
          | inl h => have hbd := hr1.2.1; rw [h.2] at hbd; exact hbd
          | inr h => have hbd := hr1.2.1; rw [h.2] at hbd; exact hbd
        have hfwd : ρ.fwd a = some a := by simp [ρ, AddrBij.id, hlt]
        have hnn : 0 ≤ (((0 + slotDupDelta u0 k0 v0 a) + slotDupDelta u1 k1 v1 a) + slotDupDelta u2 k2 v2 a) -
            slotDupDelta u0 k0 v0 a := by
          have := slotDupDelta_nonneg u1 k1 v1 a
          have := slotDupDelta_nonneg u2 k2 v2 a
          omega
        exact ht0.live_left_of_live_right hfwd hc2 hlv2 hnn)
      hlive1_s0
    have hnb1_s0 : ∀ ax cx, k1 = .rcPtr → v1 = .vRcPtr ax → hSroa0.get? ax = some cx →
        ∀ ar rks fs, cx.obj ≠ .kBox ar rks fs := by
      intro ax cx hk1 hv1 hgx
      obtain ⟨c2, hc2, _, hnb2⟩ := hlive1_s0 ax (Or.inl ⟨hk1, hv1⟩)
      rw [hc2] at hgx; injection hgx with hgx; subst hgx; exact hnb2 hk1
    let hSroa1 := if u1 then hSroa0 else hSroa0.emitSlotDrop k1 v1
    have hlive2_s1 : ∀ b, (k2 = .rcPtr ∧ v2 = .vRcPtr b ∨ k2 = .rcInt ∧ v2 = .vBigInt b) →
        ∃ c2, hSroa1.get? b = some c2 ∧ c2.live = true ∧
          (k2 = .rcPtr → ∀ ar rks fs, c2.obj ≠ .kBox ar rks fs) := by
      intro b hor
      obtain ⟨c0, hc0_g, hlv0, hnb0⟩ := hlive2_h0 b hor
      have hneq0 : ¬ (v0 = .vRcPtr b ∨ v0 = .vBigInt b) := fun h0v =>
        hdisj02 b h0v (by cases hor with | inl h => exact Or.inl h.2 | inr h => exact Or.inr h.2)
      obtain ⟨c1, hc1_g, hlv1, hobj1⟩ := stepLive_disj h0 u0 k0 v0 hnb0_h0 b c0 hc0_g hlv0 hneq0
      have hneq1 : ¬ (v1 = .vRcPtr b ∨ v1 = .vBigInt b) := fun h1v =>
        hdisj12 b h1v (by cases hor with | inl h => exact Or.inl h.2 | inr h => exact Or.inr h.2)
      obtain ⟨c2, hc2_g, hlv2, hobj2⟩ := stepLive_disj hSroa0 u1 k1 v1 hnb1_s0 b c1 hc1_g hlv1 hneq1
      exact ⟨c2, hc2_g, hlv2, fun hk2 => (hobj2.trans hobj1).symm ▸ hnb0 hk2⟩
    -- Teardown slot 2
    have ht2 := ht1.teardown_slot u2 k2 v2 v2 (ValSim.refl_of_bounded hr2.2.1)
      (by
        intro a hor
        obtain ⟨c2, hc2, hlv2, _⟩ := hlive2_s1 a hor
        have hlt : a < h0.cells.length := by
          cases hor with
          | inl h => have hbd := hr2.2.1; rw [h.2] at hbd; exact hbd
          | inr h => have hbd := hr2.2.1; rw [h.2] at hbd; exact hbd
        have hfwd : ρ.fwd a = some a := by simp [ρ, AddrBij.id, hlt]
        have hnn : 0 ≤ ((((0 + slotDupDelta u0 k0 v0 a) + slotDupDelta u1 k1 v1 a) + slotDupDelta u2 k2 v2 a) -
            slotDupDelta u0 k0 v0 a) - slotDupDelta u1 k1 v1 a := by
          have := slotDupDelta_nonneg u2 k2 v2 a
          omega
        exact ht1.live_left_of_live_right hfwd hc2 hlv2 hnn)
      hlive2_s1
    exact ht2.toHeapSim (fun x => by omega)
  · -- Exact box allocation elimination (`+1`!)
    have h1 := (Heap.dropChildCell_metrics ((hBoxDead.dropChildCell k0 v0).dropChildCell k1 v1) k2 v2).1
    have h2 := (Heap.dropChildCell_metrics (hBoxDead.dropChildCell k0 v0) k1 v1).1
    have h3 := (Heap.dropChildCell_metrics hBoxDead k0 v0).1
    have h4 : hBoxDead.boxAllocs = hDup2.boxAllocs := rfl
    have h5 : hDup2.boxAllocs = hDup1.boxAllocs := by unfold hDup2; cases u2 <;> simp [Heap.emitSlotDup_boxAllocs]
    have h6 : hDup1.boxAllocs = hDup0.boxAllocs := by unfold hDup1; cases u1 <;> simp [Heap.emitSlotDup_boxAllocs]
    have h7 : hDup0.boxAllocs = hAlloc.boxAllocs := by unfold hDup0; cases u0 <;> simp [Heap.emitSlotDup_boxAllocs]
    have h8 : hAlloc.boxAllocs = h0.boxAllocs + 1 := rfl
    have hs0 : (if u0 then h0 else h0.emitSlotDrop k0 v0).boxAllocs = h0.boxAllocs := by
      cases u0 <;> simp [Heap.emitSlotDrop_boxAllocs]
    have hs1 : (if u1 then (if u0 then h0 else h0.emitSlotDrop k0 v0)
                else (if u0 then h0 else h0.emitSlotDrop k0 v0).emitSlotDrop k1 v1).boxAllocs =
               (if u0 then h0 else h0.emitSlotDrop k0 v0).boxAllocs := by
      cases u1 <;> simp [Heap.emitSlotDrop_boxAllocs]
    let hS1 := if u1 then (if u0 then h0 else h0.emitSlotDrop k0 v0)
               else (if u0 then h0 else h0.emitSlotDrop k0 v0).emitSlotDrop k1 v1
    have hs2 : (if u2 then hS1 else hS1.emitSlotDrop k2 v2).boxAllocs = hS1.boxAllocs := by
      cases u2 <;> simp [Heap.emitSlotDrop_boxAllocs]
    dsimp only [hS1, k0, k1, k2] at h1 h2 h3 hs0 hs1 hs2 ⊢; omega
  · -- Exact original RC op count
    have h1 := (Heap.dropChildCell_metrics ((hBoxDead.dropChildCell k0 v0).dropChildCell k1 v1) k2 v2).2
    have h2 := (Heap.dropChildCell_metrics (hBoxDead.dropChildCell k0 v0) k1 v1).2
    have h3 := (Heap.dropChildCell_metrics hBoxDead k0 v0).2
    have h4 : hBoxDead.rcOps = hDup2.rcOps + 1 := rfl
    have h5 : hDup2.rcOps = hDup1.rcOps + slotDupRcOps u2 d2 := Heap.emitSlotDup_rcOps hDup1 u2 d2 v2
    have h6 : hDup1.rcOps = hDup0.rcOps + slotDupRcOps u1 d1 := Heap.emitSlotDup_rcOps hDup0 u1 d1 v1
    have h7 : hDup0.rcOps = hAlloc.rcOps + slotDupRcOps u0 d0 := Heap.emitSlotDup_rcOps hAlloc u0 d0 v0
    have h8 : hAlloc.rcOps = h0.rcOps := rfl
    omega
  · -- Exact SROA RC op count
    have hs0 : (if u0 then h0 else h0.emitSlotDrop k0 v0).rcOps =
               h0.rcOps + slotEdgeDropRcOps u0 k0 := by
      cases u0 with
      | true => simp [slotEdgeDropRcOps]
      | false => simp only [Bool.false_eq_true, ↓reduceIte, slotEdgeDropRcOps]; cases k0 <;> exact Heap.emitSlotDrop_rcOps _ _ _
    have hs1 : (if u1 then (if u0 then h0 else h0.emitSlotDrop k0 v0)
                else (if u0 then h0 else h0.emitSlotDrop k0 v0).emitSlotDrop k1 v1).rcOps =
               (if u0 then h0 else h0.emitSlotDrop k0 v0).rcOps + slotEdgeDropRcOps u1 k1 := by
      cases u1 with
      | true => simp [slotEdgeDropRcOps]
      | false => simp only [Bool.false_eq_true, ↓reduceIte, slotEdgeDropRcOps]; cases k1 <;> exact Heap.emitSlotDrop_rcOps _ _ _
    let hS1 := if u1 then (if u0 then h0 else h0.emitSlotDrop k0 v0)
               else (if u0 then h0 else h0.emitSlotDrop k0 v0).emitSlotDrop k1 v1
    have hs2 : (if u2 then hS1 else hS1.emitSlotDrop k2 v2).rcOps =
               hS1.rcOps + slotEdgeDropRcOps u2 k2 := by
      cases u2 with
      | true => simp [slotEdgeDropRcOps]
      | false => simp only [Bool.false_eq_true, ↓reduceIte, slotEdgeDropRcOps]; cases k2 <;> exact Heap.emitSlotDrop_rcOps _ _ _
    dsimp only [hS1, k0, k1, k2] at hs0 hs1 hs2 ⊢; omega


-- ============================================================================
-- PART 6: SINGLE-LATCH LOOP-CARRIED 2/3-FIELD SROA & EXIT REMATERIALIZATION
-- ============================================================================

/-- Constant vector of `SlotRcKind.rcNone` for unboxed-scalar loop records
    (`all_fields_unboxed_scalar` in `loop_record_sroa.zed`). -/
def allNoneRcKinds : (ar : Arity) → FieldVec SlotRcKind ar
  | .two   => .v2 .rcNone .rcNone
  | .three => .v3 .rcNone .rcNone .rcNone

/-- Whether a value is an unboxed scalar (`i64` or `f64`, no heap address). -/
def Val.isUnboxedScalar : Val → Bool
  | .vI64 _ => true
  | .vF64 _ => true
  | _       => false

/-- Whether every field in a `FieldVec Val ar` is an unboxed scalar. -/
def FieldVec.allUnboxedScalar {ar : Arity} (fs : FieldVec Val ar) : Bool :=
  fs.all Val.isUnboxedScalar

theorem FieldVec.allUnboxedScalar_rel {ar : Arity} (ρ : AddrBij) {fs : FieldVec Val ar}
    (h : fs.allUnboxedScalar = true) : FieldVec.Rel (ValSim ρ) fs fs := by
  cases fs with
  | v2 v0 v1 =>
    simp only [FieldVec.allUnboxedScalar, FieldVec.all, Bool.and_eq_true] at h
    refine ⟨?_, ?_⟩
    · cases v0 with
      | vI64 n => exact .vI64 n
      | vF64 b => exact .vF64 b
      | vRcPtr _ => simp [Val.isUnboxedScalar] at h
      | vBigInt _ => simp [Val.isUnboxedScalar] at h
    · cases v1 with
      | vI64 n => exact .vI64 n
      | vF64 b => exact .vF64 b
      | vRcPtr _ => simp [Val.isUnboxedScalar] at h
      | vBigInt _ => simp [Val.isUnboxedScalar] at h
  | v3 v0 v1 v2 =>
    simp only [FieldVec.allUnboxedScalar, FieldVec.all, Bool.and_eq_true] at h
    refine ⟨?_, ?_, ?_⟩
    · cases v0 with
      | vI64 n => exact .vI64 n
      | vF64 b => exact .vF64 b
      | vRcPtr _ => simp [Val.isUnboxedScalar] at h
      | vBigInt _ => simp [Val.isUnboxedScalar] at h
    · cases v1 with
      | vI64 n => exact .vI64 n
      | vF64 b => exact .vF64 b
      | vRcPtr _ => simp [Val.isUnboxedScalar] at h
      | vBigInt _ => simp [Val.isUnboxedScalar] at h
    · cases v2 with
      | vI64 n => exact .vI64 n
      | vF64 b => exact .vF64 b
      | vRcPtr _ => simp [Val.isUnboxedScalar] at h
      | vBigInt _ => simp [Val.isUnboxedScalar] at h

/-- Load all fields of a boxed struct/tuple of arity `ar` from `h` at `bp`. -/
def Heap.loadAllFields (h : Heap) (bp : Addr) : (ar : Arity) → Option (FieldVec Val ar)
  | .two =>
    match h.loadField bp 0, h.loadField bp 1 with
    | some v0, some v1 => some (.v2 v0 v1)
    | _, _ => none
  | .three =>
    match h.loadField bp 0, h.loadField bp 1, h.loadField bp 2 with
    | some v0, some v1, some v2 => some (.v3 v0 v1 v2)
    | _, _, _ => none

theorem Heap.loadAllFields_fresh {h : Heap} {bp : Addr} {ar : Arity}
    {rks : FieldVec SlotRcKind ar} {fs : FieldVec Val ar}
    (hget : h.get? bp = some (HeapCell.fresh (.kBox ar rks fs))) :
    h.loadAllFields bp ar = some fs := by
  cases fs with
  | v2 v0 v1 =>
    unfold Heap.loadAllFields Heap.loadField
    rw [hget]; rfl
  | v3 v0 v1 v2 =>
    unfold Heap.loadAllFields Heap.loadField
    rw [hget]; rfl

/-- Dropping a box whose fields are all `SlotRcKind.rcNone` only marks the box dead
    and increments `rcOps` by 1 without touching any other cell. -/
theorem Heap.rcDropPtr_fresh_allNone {h : Heap} {bp : Addr} {ar : Arity}
    {fs : FieldVec Val ar}
    (hget : h.get? bp = some (HeapCell.fresh (.kBox ar (allNoneRcKinds ar) fs))) :
    h.rcDropPtr (.vRcPtr bp) =
      { cells := listSet h.cells bp
          { HeapCell.fresh (.kBox ar (allNoneRcKinds ar) fs) with
            rc := 0, live := false, drops := 1 },
        boxAllocs := h.boxAllocs,
        rcOps := h.rcOps + 1 } := by
  cases ar with
  | two =>
    cases fs with
    | v2 v0 v1 => dsimp only [Heap.rcDropPtr]; rw [hget]; rfl
  | three =>
    cases fs with
    | v3 v0 v1 v2 => dsimp only [Heap.rcDropPtr]; rw [hget]; rfl

/-- Single-latch loop-carried struct/tuple SROA configuration
    (`plan_theta_scalar_struct_sroa` in `loop_record_sroa.zed`). -/
structure LoopSroaCfg (ar : Arity) where
  isCryptosafe    : Bool
  bodyEscapes     : Bool
  exitEscapes     : Bool
  hasBackedgeDrop : Bool
  hasExitDrop     : Bool
  layoutMatches   : Bool
  initFields      : FieldVec Val ar
  stepFn          : FieldVec Val ar → FieldVec Val ar

/-- Loop SROA legality predicate mirroring `plan_theta_scalar_struct_sroa`. -/
def loopSroaPlanValid {ar : Arity} (cfg : LoopSroaCfg ar) : Bool :=
  !cfg.isCryptosafe &&
  !cfg.bodyEscapes &&
  cfg.hasBackedgeDrop &&
  cfg.layoutMatches &&
  cfg.initFields.allUnboxedScalar &&
  (cfg.exitEscapes || cfg.hasExitDrop)

/-- Original loop body: executes `k` iterations of load-fields -> step -> drop old box -> alloc new box. -/
def evalLoopBodyOrig {ar : Arity} (stepFn : FieldVec Val ar → FieldVec Val ar)
    (hasBackedgeDrop : Bool) : Nat → Heap → Addr → Heap × Addr
  | 0, h, bp => (h, bp)
  | k + 1, h, bp =>
    match h.loadAllFields bp ar with
    | none => (h, bp)
    | some curFs =>
      let nextFs := stepFn curFs
      let h1 := if hasBackedgeDrop then h.rcDropPtr (.vRcPtr bp) else h
      let (h2, bpNext) := h1.allocBox (allNoneRcKinds ar) nextFs
      evalLoopBodyOrig stepFn hasBackedgeDrop k h2 bpNext

/-- Original single-latch loop evaluation (preheader box alloc + `k` iterations + optional exit drop). -/
def evalLoopOrig {ar : Arity} (cfg : LoopSroaCfg ar) (k : Nat) (h0 : Heap) :
    Heap × FieldVec Val ar × Option Addr :=
  let (h1, bp0) := h0.allocBox (allNoneRcKinds ar) cfg.initFields
  let (hLoop, bpFinal) := evalLoopBodyOrig cfg.stepFn cfg.hasBackedgeDrop k h1 bp0
  let fsFinal := match hLoop.loadAllFields bpFinal ar with
                 | some fs => fs
                 | none    => cfg.initFields
  if cfg.exitEscapes then
    (hLoop, fsFinal, some bpFinal)
  else if cfg.hasExitDrop then
    (hLoop.rcDropPtr (.vRcPtr bpFinal), fsFinal, none)
  else
    (hLoop, fsFinal, none)

/-- SROA loop body: pure scalar field recurrence across `k` iterations (0 allocs, 0 RC ops). -/
def evalLoopBodySroa {ar : Arity} (stepFn : FieldVec Val ar → FieldVec Val ar) :
    Nat → FieldVec Val ar → FieldVec Val ar
  | 0, fs => fs
  | k + 1, fs => evalLoopBodySroa stepFn k (stepFn fs)

/-- SROA single-latch loop evaluation (scalar registers + optional exit rematerialization). -/
def evalLoopSroa {ar : Arity} (cfg : LoopSroaCfg ar) (k : Nat) (h0 : Heap) :
    Heap × FieldVec Val ar × Option Addr :=
  if !loopSroaPlanValid cfg then
    evalLoopOrig cfg k h0
  else
    let fsFinal := evalLoopBodySroa cfg.stepFn k cfg.initFields
    if cfg.exitEscapes then
      let (hExit, bpExit) := h0.allocBox (allNoneRcKinds ar) fsFinal
      (hExit, fsFinal, some bpExit)
    else
      (h0, fsFinal, none)

/-- **`@cryptosafe` Loop Preservation Theorem**:
    Inside a `@cryptosafe` function, loop SROA is strictly disabled and leaves the loop untouched. -/
theorem cryptosafe_loop_untouched {ar : Arity} (cfg : LoopSroaCfg ar)
    (hc : cfg.isCryptosafe = true) (k : Nat) (h0 : Heap) :
    evalLoopSroa cfg k h0 = evalLoopOrig cfg k h0 := by
  unfold evalLoopSroa loopSroaPlanValid
  simp [hc]

/-- 1-step loop invariant for `evalLoopBodyOrig` with `hasBackedgeDrop = true`:
    maintains `HeapSim (AddrBij.id h0.cells.length) hOrig h0`, a fresh unmapped
    box at `bp` holding `fs`, and exact `+k` box-alloc and `+k` RC-op increments. -/
theorem loop_body_orig_iter_inv {ar : Arity}
    (stepFn : FieldVec Val ar → FieldVec Val ar)
    (hstep_unboxed : ∀ fs, fs.allUnboxedScalar = true → (stepFn fs).allUnboxedScalar = true)
    (h0 : Heap) :
    ∀ (k : Nat) (h : Heap) (bp : Addr) (fs : FieldVec Val ar),
      fs.allUnboxedScalar = true →
      HeapSim (AddrBij.id h0.cells.length) h h0 →
      h0.cells.length ≤ bp →
      h.get? bp = some (HeapCell.fresh (.kBox ar (allNoneRcKinds ar) fs)) →
      let (hF, bpF) := evalLoopBodyOrig stepFn true k h bp
      let fsF := evalLoopBodySroa stepFn k fs
      HeapSim (AddrBij.id h0.cells.length) hF h0 ∧
      h0.cells.length ≤ bpF ∧
      hF.get? bpF = some (HeapCell.fresh (.kBox ar (allNoneRcKinds ar) fsF)) ∧
      fsF.allUnboxedScalar = true ∧
      hF.boxAllocs = h.boxAllocs + k ∧
      hF.rcOps = h.rcOps + k := by
  intro k
  induction k with
  | zero =>
    intro h bp fs hunb hsim hge hget
    exact ⟨hsim, hge, hget, hunb, rfl, rfl⟩
  | succ k ih =>
    intro h bp fs hunb hsim hge hget
    dsimp only [evalLoopBodyOrig, evalLoopBodySroa]
    rw [Heap.loadAllFields_fresh hget]
    simp only [↓reduceIte]
    have hunb_next : (stepFn fs).allUnboxedScalar = true := hstep_unboxed fs hunb
    let cDead : HeapCell :=
      { HeapCell.fresh (.kBox ar (allNoneRcKinds ar) fs) with
        rc := 0, live := false, drops := 1 }
    have hdrop_eq : h.rcDropPtr (.vRcPtr bp) =
        { cells := listSet h.cells bp cDead,
          boxAllocs := h.boxAllocs,
          rcOps := h.rcOps + 1 } := Heap.rcDropPtr_fresh_allNone hget
    rw [hdrop_eq]
    let h1 : Heap := { cells := listSet h.cells bp cDead,
                       boxAllocs := h.boxAllocs, rcOps := h.rcOps + 1 }
    have hbp_unmapped : (AddrBij.id h0.cells.length).fwd bp = none := by
      unfold AddrBij.id
      have hnotlt : ¬ (bp < h0.cells.length) := Nat.not_lt.mpr hge
      simp [hnotlt]
    have hcDead_wf : cDead.WF := by
      unfold cDead HeapCell.WF HeapCell.fresh; simp
    have hbp_lt : bp < h.cells.length := list_lt_of_getElem?_eq_some hget
    have hsim1 : HeapSim (AddrBij.id h0.cells.length) h1 h0 :=
      hsim.set_unmapped_left hbp_unmapped hcDead_wf (h.rcOps + 1)
    let res := h1.allocBox (allNoneRcKinds ar) (stepFn fs)
    have hsim2 : HeapSim (AddrBij.id h0.cells.length) res.1 h0 :=
      hsim1.allocBox_left (allNoneRcKinds ar) (stepFn fs)
    have hge2 : h0.cells.length ≤ res.2 := by
      have hlen1 : h1.cells.length = h.cells.length := listSet_length h.cells bp cDead
      have hres2 : res.2 = h1.cells.length := rfl
      rw [hres2, hlen1]
      exact Nat.le_of_lt (Nat.lt_of_le_of_lt hge hbp_lt)
    have hget2 : res.1.get? res.2 =
        some (HeapCell.fresh (.kBox ar (allNoneRcKinds ar) (stepFn fs))) := by
      unfold res Heap.allocBox Heap.get?
      exact list_concat_getElem?_eq h1.cells _
    have hih := ih res.1 res.2 (stepFn fs) hunb_next hsim2 hge2 hget2
    refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, ?_, ?_⟩
    · have hba : res.1.boxAllocs = h.boxAllocs + 1 := rfl
      have hih_ba := hih.2.2.2.2.1
      dsimp only [res, h1] at hba hih_ba ⊢
      omega
    · have hrc : res.1.rcOps = h.rcOps + 1 := rfl
      have hih_rc := hih.2.2.2.2.2
      dsimp only [res, h1] at hrc hih_rc ⊢
      omega

/-- **Single-Latch Loop-Carried 2/3-Field SROA Soundness & Exact RC/Allocation Elimination Theorem**
    (Non-escaping exit case: `cfg.exitEscapes = false`):
    For any number of iterations `k : Nat`, proves:
    1. Exact field-wise equality (`fsOrig = fsSroa`),
    2. Exact Perceus RC & heap equivalence (`HeapSim (AddrBij.id h0.cells.length) hOrig hSroa`),
    3. Exact `k + 1` box allocations eliminated (`hOrig.boxAllocs = hSroa.boxAllocs + (k + 1)`),
    4. Exact `k + 1` RC drop operations eliminated (`hOrig.rcOps = hSroa.rcOps + (k + 1)`). -/
theorem loop_sroa_no_escape_sound {ar : Arity} (cfg : LoopSroaCfg ar)
    (hvalid : loopSroaPlanValid cfg = true)
    (hnoesc : cfg.exitEscapes = false)
    (hstep_unboxed : ∀ fs, fs.allUnboxedScalar = true → (cfg.stepFn fs).allUnboxedScalar = true)
    (k : Nat) (h0 : Heap) (hwf0 : h0.WF) (hclosed0 : h0.Closed) :
    let (hO, fsO, pO) := evalLoopOrig cfg k h0
    let (hS, fsS, pS) := evalLoopSroa cfg k h0
    fsO = fsS ∧
    pO = pS ∧
    HeapSim (AddrBij.id h0.cells.length) hO hS ∧
    hO.boxAllocs = hS.boxAllocs + (k + 1) ∧
    hO.rcOps = hS.rcOps + (k + 1) := by
  have hflags : cfg.hasBackedgeDrop = true ∧ cfg.initFields.allUnboxedScalar = true ∧
                cfg.hasExitDrop = true := by
    unfold loopSroaPlanValid at hvalid
    rw [hnoesc] at hvalid
    simp only [Bool.and_eq_true, Bool.false_or] at hvalid
    exact ⟨hvalid.1.1.1.2, hvalid.1.2, hvalid.2⟩
  obtain ⟨hbd, hunb0, hed⟩ := hflags
  dsimp only [evalLoopOrig, evalLoopSroa]
  simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnoesc, hbd, hed]
  let p1 := h0.allocBox (allNoneRcKinds ar) cfg.initFields
  have hs0 : HeapSim (AddrBij.id h0.cells.length) h0 h0 := HeapSim.refl hwf0 hclosed0
  have hs1 : HeapSim (AddrBij.id h0.cells.length) p1.1 h0 :=
    hs0.allocBox_left (allNoneRcKinds ar) cfg.initFields
  have hge1 : h0.cells.length ≤ p1.2 := Nat.le_refl _
  have hget1 : p1.1.get? p1.2 =
      some (HeapCell.fresh (.kBox ar (allNoneRcKinds ar) cfg.initFields)) := by
    unfold p1 Heap.allocBox Heap.get?
    exact list_concat_getElem?_eq h0.cells _
  have hinv := loop_body_orig_iter_inv cfg.stepFn hstep_unboxed h0
                 k p1.1 p1.2 cfg.initFields hunb0 hs1 hge1 hget1
  let loopRes := evalLoopBodyOrig cfg.stepFn true k p1.1 p1.2
  have hsimL : HeapSim (AddrBij.id h0.cells.length) loopRes.1 h0 := hinv.1
  have hgeL  : h0.cells.length ≤ loopRes.2 := hinv.2.1
  have hgetL : loopRes.1.get? loopRes.2 =
      some (HeapCell.fresh (.kBox ar (allNoneRcKinds ar) (evalLoopBodySroa cfg.stepFn k cfg.initFields))) := hinv.2.2.1
  have hbaL  : loopRes.1.boxAllocs = p1.1.boxAllocs + k := hinv.2.2.2.2.1
  have hrcL  : loopRes.1.rcOps = p1.1.rcOps + k := hinv.2.2.2.2.2
  have hld : loopRes.1.loadAllFields loopRes.2 ar =
      some (evalLoopBodySroa cfg.stepFn k cfg.initFields) := Heap.loadAllFields_fresh hgetL
  let cDead : HeapCell :=
    { HeapCell.fresh (.kBox ar (allNoneRcKinds ar) (evalLoopBodySroa cfg.stepFn k cfg.initFields)) with
      rc := 0, live := false, drops := 1 }
  have hdropL : loopRes.1.rcDropPtr (.vRcPtr loopRes.2) =
      { cells := listSet loopRes.1.cells loopRes.2 cDead,
        boxAllocs := loopRes.1.boxAllocs,
        rcOps := loopRes.1.rcOps + 1 } := Heap.rcDropPtr_fresh_allNone hgetL
  have hld' : (evalLoopBodyOrig cfg.stepFn true k (h0.allocBox (allNoneRcKinds ar) cfg.initFields).1
      (h0.allocBox (allNoneRcKinds ar) cfg.initFields).2).1.loadAllFields
      (evalLoopBodyOrig cfg.stepFn true k (h0.allocBox (allNoneRcKinds ar) cfg.initFields).1
      (h0.allocBox (allNoneRcKinds ar) cfg.initFields).2).2 ar =
      some (evalLoopBodySroa cfg.stepFn k cfg.initFields) := hld
  rw [hld']
  refine ⟨rfl, trivial, ?_, ?_, ?_⟩
  · change HeapSim (AddrBij.id h0.cells.length) (loopRes.1.rcDropPtr (.vRcPtr loopRes.2)) h0
    rw [hdropL]
    have hunmap : (AddrBij.id h0.cells.length).fwd loopRes.2 = none := by
      unfold AddrBij.id
      have hnotlt : ¬ (loopRes.2 < h0.cells.length) := Nat.not_lt.mpr hgeL
      simp [hnotlt]
    have hwfD : cDead.WF := by unfold cDead HeapCell.WF HeapCell.fresh; simp
    exact hsimL.set_unmapped_left hunmap hwfD (loopRes.1.rcOps + 1)
  · change (loopRes.1.rcDropPtr (.vRcPtr loopRes.2)).boxAllocs = h0.boxAllocs + (k + 1)
    rw [hdropL]
    have hba1 : p1.1.boxAllocs = h0.boxAllocs + 1 := rfl
    dsimp only []; omega
  · change (loopRes.1.rcDropPtr (.vRcPtr loopRes.2)).rcOps = h0.rcOps + (k + 1)
    rw [hdropL]
    have hrc1 : p1.1.rcOps = h0.rcOps := rfl
    dsimp only []; omega

/-- **Single-Latch Loop-Carried 2/3-Field SROA with Exit Rematerialization Theorem**
    (Escaping exit case: `cfg.exitEscapes = true`, `rematerialize_on_exit` in `loop_record_sroa.zed`):
    For any `k : Nat`, proves:
    1. Exact field-wise equality (`fsOrig = fsSroa`),
    2. Existence of an extended address bijection `ρ'` mapping the escaping original box
       to the single rematerialized SROA box with `HeapSim ρ' hOrig hSroa`,
    3. Exact `k` box allocations eliminated (`k + 1` original vs `1` rematerialized),
    4. Exact `k` backedge RC drops eliminated (`k` original vs `0` SROA). -/
theorem loop_sroa_exit_remat_sound {ar : Arity} (cfg : LoopSroaCfg ar)
    (hvalid : loopSroaPlanValid cfg = true)
    (hesc : cfg.exitEscapes = true)
    (hstep_unboxed : ∀ fs, fs.allUnboxedScalar = true → (cfg.stepFn fs).allUnboxedScalar = true)
    (k : Nat) (h0 : Heap) (hwf0 : h0.WF) (hclosed0 : h0.Closed) :
    let (hO, fsO, pO) := evalLoopOrig cfg k h0
    let (hS, fsS, pS) := evalLoopSroa cfg k h0
    fsO = fsS ∧
    (∃ ρ bpO bpS, pO = some bpO ∧ pS = some bpS ∧
      ρ.fwd bpO = some bpS ∧ HeapSim ρ hO hS) ∧
    hO.boxAllocs = hS.boxAllocs + k ∧
    hO.rcOps = hS.rcOps + k := by
  have hflags : cfg.hasBackedgeDrop = true ∧ cfg.initFields.allUnboxedScalar = true := by
    unfold loopSroaPlanValid at hvalid
    simp only [Bool.and_eq_true] at hvalid
    exact ⟨hvalid.1.1.1.2, hvalid.1.2⟩
  obtain ⟨hbd, hunb0⟩ := hflags
  dsimp only [evalLoopOrig, evalLoopSroa]
  simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hesc, hbd]
  let p1 := h0.allocBox (allNoneRcKinds ar) cfg.initFields
  have hs0 : HeapSim (AddrBij.id h0.cells.length) h0 h0 := HeapSim.refl hwf0 hclosed0
  have hs1 : HeapSim (AddrBij.id h0.cells.length) p1.1 h0 :=
    hs0.allocBox_left (allNoneRcKinds ar) cfg.initFields
  have hge1 : h0.cells.length ≤ p1.2 := Nat.le_refl _
  have hget1 : p1.1.get? p1.2 =
      some (HeapCell.fresh (.kBox ar (allNoneRcKinds ar) cfg.initFields)) := by
    unfold p1 Heap.allocBox Heap.get?
    exact list_concat_getElem?_eq h0.cells _
  have hinv := loop_body_orig_iter_inv cfg.stepFn hstep_unboxed h0
                 k p1.1 p1.2 cfg.initFields hunb0 hs1 hge1 hget1
  let loopRes := evalLoopBodyOrig cfg.stepFn true k p1.1 p1.2
  let fsF := evalLoopBodySroa cfg.stepFn k cfg.initFields
  have hsimL : HeapSim (AddrBij.id h0.cells.length) loopRes.1 h0 := hinv.1
  have hgeL  : h0.cells.length ≤ loopRes.2 := hinv.2.1
  have hgetL : loopRes.1.get? loopRes.2 =
      some (HeapCell.fresh (.kBox ar (allNoneRcKinds ar) fsF)) := hinv.2.2.1
  have hunbL : fsF.allUnboxedScalar = true := hinv.2.2.2.1
  have hbaL  : loopRes.1.boxAllocs = p1.1.boxAllocs + k := hinv.2.2.2.2.1
  have hrcL  : loopRes.1.rcOps = p1.1.rcOps + k := hinv.2.2.2.2.2
  have hld : loopRes.1.loadAllFields loopRes.2 ar = some fsF := Heap.loadAllFields_fresh hgetL
  let sroaExit := h0.allocBox (allNoneRcKinds ar) fsF
  have hld' : (evalLoopBodyOrig cfg.stepFn true k (h0.allocBox (allNoneRcKinds ar) cfg.initFields).1
      (h0.allocBox (allNoneRcKinds ar) cfg.initFields).2).1.loadAllFields
      (evalLoopBodyOrig cfg.stepFn true k (h0.allocBox (allNoneRcKinds ar) cfg.initFields).1
      (h0.allocBox (allNoneRcKinds ar) cfg.initFields).2).2 ar = some fsF := hld
  rw [hld']
  refine ⟨rfl, ?_, ?_, ?_⟩
  · let ρ0 := AddrBij.id h0.cells.length
    have hunmapL : ρ0.fwd loopRes.2 = none := by
      unfold ρ0 AddrBij.id
      have hnotlt : ¬ (loopRes.2 < h0.cells.length) := Nat.not_lt.mpr hgeL
      simp [hnotlt]
    have hunmapR : ρ0.bwd sroaExit.2 = none := by
      unfold ρ0 AddrBij.id sroaExit Heap.allocBox
      simp
    let ρ' := ρ0.extend loopRes.2 sroaExit.2 hunmapL hunmapR
    refine ⟨ρ', loopRes.2, sroaExit.2, rfl, rfl, ?_, ?_⟩
    · simp [ρ', AddrBij.extend]
    · have hwfS : sroaExit.1.WF := Heap.allocBox_wf hwf0 (allNoneRcKinds ar) fsF
      have hltO : loopRes.2 < loopRes.1.cells.length := list_lt_of_getElem?_eq_some hgetL
      have hgetS : sroaExit.1.get? sroaExit.2 =
          some (HeapCell.fresh (.kBox ar (allNoneRcKinds ar) fsF)) := by
        unfold sroaExit Heap.allocBox Heap.get?
        exact list_concat_getElem?_eq h0.cells _
      have hltS : sroaExit.2 < sroaExit.1.cells.length := list_lt_of_getElem?_eq_some hgetS
      refine {
        wf1 := hsimL.wf1
        wf2 := hwfS
        domFwd := ?_
        covBwd := ?_
        cellSim := ?_
      }
      · intro a b hab
        unfold ρ' AddrBij.extend at hab
        by_cases ha : a = loopRes.2
        · subst ha; simp only [↓reduceIte] at hab; injection hab with hb; subst hb
          exact ⟨hltO, hltS⟩
        · simp only [ha, ↓reduceIte] at hab
          have ⟨ha', hb'⟩ := hsimL.domFwd a b hab
          exact ⟨ha', Nat.lt_trans hb' (by unfold Heap.allocBox; simp)⟩
      · intro b hb
        by_cases hbeq : b = sroaExit.2
        · subst hbeq
          exact ⟨loopRes.2, by simp [ρ', AddrBij.extend]⟩
        · have hb_lt : b < h0.cells.length := by
            unfold Heap.allocBox at hb; unfold sroaExit Heap.allocBox at hbeq
            dsimp only [] at hb hbeq
            simp only [List.length_append, List.length_cons, List.length_nil] at hb
            omega
          obtain ⟨a, ha⟩ := hsimL.covBwd b hb_lt
          exact ⟨a, by simp only [ρ', AddrBij.extend, hbeq, ↓reduceIte]; exact ha⟩
      · intro a b c1 c2 hab hc1 hc2
        unfold ρ' AddrBij.extend at hab
        by_cases ha : a = loopRes.2
        · subst ha; simp only [↓reduceIte] at hab; injection hab with hb; subst hb
          rw [hgetL] at hc1; injection hc1 with hc1; subst hc1
          rw [hgetS] at hc2; injection hc2 with hc2; subst hc2
          exact {
            objSim := .kBox (allNoneRcKinds ar) (FieldVec.allUnboxedScalar_rel ρ' hunbL)
            rcEq := rfl
            liveEq := rfl
            netRcEq := rfl
          }
        · simp only [ha, ↓reduceIte] at hab
          have ⟨_, hb_lt⟩ := hsimL.domFwd a b hab
          have hc2' : h0.get? b = some c2 := by
            unfold Heap.allocBox Heap.get? at hc2
            rw [list_concat_getElem?_lt h0.cells _ b hb_lt] at hc2
            exact hc2
          exact (hsimL.cellSim a b c1 c2 hab hc1 hc2').extend
  · change loopRes.1.boxAllocs = sroaExit.1.boxAllocs + k
    have hba1 : p1.1.boxAllocs = h0.boxAllocs + 1 := rfl
    have hbaS : sroaExit.1.boxAllocs = h0.boxAllocs + 1 := rfl
    omega
  · change loopRes.1.rcOps = sroaExit.1.rcOps + k
    have hrc1 : p1.1.rcOps = h0.rcOps := rfl
    have hrcS : sroaExit.1.rcOps = h0.rcOps := rfl
    omega


-- ============================================================================
-- PART 7: NEGATIVE-CONTROL COUNTEREXAMPLE THEOREMS (GUARD NECESSITY PROOFS)
-- ============================================================================

/-- **Negative Control 1 (`ptrMask` mismatch across diamond edges)**:
    If edge L has `ptrMask = 0b01` (slot 0 is RC pointer) and edge R has `ptrMask = 0b00`
    (slot 0 is scalar `i64`), `diamondPhiPlanValid` rejects the merge.
    Moreover, forcing SROA without the `ptrMask` agreement check causes a concrete Perceus RC
    mismatch: the original path drops the child RC pointer to `rc = 0` (`live = false`),
    whereas treating edge L under edge R's `ptrMask = 0` leaves the child leaked at `rc = 1`! -/
theorem neg_ctrl_ptrMask_mismatch_breaks_rc :
    let h0 := (Heap.empty.allocLeaf 1 42).1
    let mL : AllocMeta .two := { ptrMask := 1, intMask := 0, isBa := true }
    let mR : AllocMeta .two := { ptrMask := 0, intMask := 0, isBa := true }
    let mg : DiamondMerge .two := {
      used := .v2 false true,
      tys := .v2 .tyI64 .tyI64,
      dups := .v2 .dupNone .dupNone,
      hasDrop := true,
      hasPostDropUse := false,
      hasInterveningStore := false,
      phiEscapes := false,
      isCryptosafe := false
    }
    let cfg : DiamondCfg .two := {
      edgeL := .localEdge mL (.v2 (.vRcPtr 0) (.vI64 7)) (.v2 .unknownI64 (.smallConst 0)),
      edgeR := .localEdge mR (.v2 (.vI64 9) (.vI64 8)) (.v2 (.smallConst 0) (.smallConst 0)),
      merge := mg,
      hasRdrop := true,
      hasIdrop := true
    }
    diamondPhiPlanValid cfg = false ∧
    (let (hOrig, _) := evalDiamondOrig cfg true h0
     let hBadSroa := h0.emitSlotDrop .rcNone (.vRcPtr 0) -- mistakenly uses mR's ptrMask=0
     (hOrig.get? 0).map (·.rc) ≠ (hBadSroa.get? 0).map (·.rc)) := by
  decide

/-- **Negative Control 2 (Missing unused-field `s1_rc_drop` on local edge leaks child)**:
    When slot 0 holds an owned RC pointer that is unused in the merge block, omitting
    `emitSlotDrop .rcPtr` on the local edge leaves the child cell leaked at `rc = 1`
    instead of `rc = 0` (`live = false`), breaking Perceus RC conservation! -/
theorem neg_ctrl_missing_unused_rc_drop_leaks :
    let h0 := (Heap.empty.allocLeaf 1 99).1
    let m : AllocMeta .two := { ptrMask := 1, intMask := 0, isBa := true }
    let mg : DiamondMerge .two := {
      used := .v2 false true,
      tys := .v2 .tyI64 .tyI64,
      dups := .v2 .dupNone .dupNone,
      hasDrop := true,
      hasPostDropUse := false,
      hasInterveningStore := false,
      phiEscapes := false,
      isCryptosafe := false
    }
    let cfg : DiamondCfg .two := {
      edgeL := .localEdge m (.v2 (.vRcPtr 0) (.vI64 5)) (.v2 .unknownI64 (.smallConst 0)),
      edgeR := .localEdge m (.v2 (.vRcPtr 0) (.vI64 6)) (.v2 .unknownI64 (.smallConst 0)),
      merge := mg,
      hasRdrop := true,
      hasIdrop := true
    }
    let (hOrig, _) := evalDiamondOrig cfg true h0
    let (hSroa, _) := evalDiamondSroa cfg true h0
    -- With the unused drop, SROA matches exact child rc = 0; without it (`h0`), child leaks rc = 1!
    (hOrig.get? 0).map (·.rc) = some 0 ∧
    (hSroa.get? 0).map (·.rc) = some 0 ∧
    (h0.get? 0).map (·.rc) = some 1 ∧
    (hOrig.get? 0).map (·.rc) ≠ (h0.get? 0).map (·.rc) := by
  decide

/-- **Negative Control 3 (BigInt `sroa_is_non_bi` soundness guard)**:
    If a `tyI64` slot on a `box_alloc` edge actually holds a heap-allocated BigInt (`vBigInt 0`)
    with `hint = .unknownI64`, `slotIsIm` MUST classify it as `rcInt` and emit `s1_int_drop` when
    unused. Misclassifying it as non-BigInt (`rcNone`) leaks the BigInt cell (`rc = 1` vs `0`)! -/
theorem neg_ctrl_bigint_nonbi_false_leaks :
    let h0 := (Heap.empty.allocBigInt (2^80)).1
    let m : AllocMeta .two := { ptrMask := 0, intMask := 0, isBa := true }
    let mg : DiamondMerge .two := {
      used := .v2 false true,
      tys := .v2 .tyI64 .tyI64,
      dups := .v2 .dupNone .dupNone,
      hasDrop := true,
      hasPostDropUse := false,
      hasInterveningStore := false,
      phiEscapes := false,
      isCryptosafe := false
    }
    let cfg : DiamondCfg .two := {
      edgeL := .localEdge m (.v2 (.vBigInt 0) (.vI64 1)) (.v2 .unknownI64 (.smallConst 0)),
      edgeR := .localEdge m (.v2 (.vBigInt 0) (.vI64 2)) (.v2 .unknownI64 (.smallConst 0)),
      merge := mg,
      hasRdrop := true,
      hasIdrop := true
    }
    let (hOrig, _) := evalDiamondOrig cfg true h0
    let (hSroa, _) := evalDiamondSroa cfg true h0
    slotIsIm m true .tyI64 .unknownI64 0 = true ∧
    (hOrig.get? 0).map (·.rc) = some 0 ∧
    (hSroa.get? 0).map (·.rc) = some 0 ∧
    (h0.emitSlotDrop .rcNone (.vBigInt 0)).get? 0 ≠ hOrig.get? 0 := by
  decide

/-- **Negative Control 4 (Missing `s1_rc_dup` on used RC field causes use-after-free)**:
    When slot 0 is a used RC pointer (`ptrMask = 1`, `used[0] = true`), `slotCompat` requires
    `dups[0] = .dupPtr`. If `dups[0] = .dupNone`, `diamondPhiPlanValid` rejects the plan;
    in the original CFG, `s1_rc_drop(phi)` frees the child (`live = false`, `rc = 0`),
    whereas SROA forwards it live (`live = true`, `rc = 1`), breaking heap equivalence! -/
theorem neg_ctrl_missing_dup_causes_use_after_free :
    let h0 := (Heap.empty.allocLeaf 2 123).1
    let m : AllocMeta .two := { ptrMask := 1, intMask := 0, isBa := true }
    let mg : DiamondMerge .two := {
      used := .v2 true false,
      tys := .v2 .tyI64 .tyI64,
      dups := .v2 .dupNone .dupNone, -- BUG: missing dupPtr!
      hasDrop := true,
      hasPostDropUse := false,
      hasInterveningStore := false,
      phiEscapes := false,
      isCryptosafe := false
    }
    let cfg : DiamondCfg .two := {
      edgeL := .localEdge m (.v2 (.vRcPtr 0) (.vI64 10)) (.v2 .unknownI64 (.smallConst 0)),
      edgeR := .localEdge m (.v2 (.vRcPtr 0) (.vI64 20)) (.v2 .unknownI64 (.smallConst 0)),
      merge := mg,
      hasRdrop := true,
      hasIdrop := true
    }
    let (hOrig, _) := evalDiamondOrig cfg true h0
    diamondPhiPlanValid cfg = false ∧
    (hOrig.get? 0).map (·.live) = some false ∧
    (h0.get? 0).map (·.live) = some true := by
  decide

/-- **Negative Control 5 (Missing `s1_rc_drop(phi)` in merge block)**:
    When `hasDrop = false`, `diamondPhiPlanValid` strictly rejects the plan.
    Forcing SROA (which drops unused RC slot 1 on the local edge) would free cell 0 (`rc = 0`),
    whereas the original CFG keeps the box and its child live (`rc = 1`). -/
theorem neg_ctrl_missing_merge_drop_rejected :
    let h0 := (Heap.empty.allocLeaf 3 77).1
    let m : AllocMeta .two := { ptrMask := 2, intMask := 0, isBa := true }
    let mg : DiamondMerge .two := {
      used := .v2 true false,
      tys := .v2 .tyI64 .tyI64,
      dups := .v2 .dupNone .dupNone,
      hasDrop := false, -- missing s1_rc_drop(phi)
      hasPostDropUse := false,
      hasInterveningStore := false,
      phiEscapes := false,
      isCryptosafe := false
    }
    let cfg : DiamondCfg .two := {
      edgeL := .localEdge m (.v2 (.vI64 1) (.vRcPtr 0)) (.v2 (.smallConst 0) .unknownI64),
      edgeR := .localEdge m (.v2 (.vI64 2) (.vRcPtr 0)) (.v2 (.smallConst 0) .unknownI64),
      merge := mg,
      hasRdrop := true,
      hasIdrop := true
    }
    let (hOrig, _) := evalDiamondOrig cfg true h0
    let hForcedSroa := h0.emitSlotDrop .rcPtr (.vRcPtr 0)
    diamondPhiPlanValid cfg = false ∧
    (hOrig.get? 0).map (·.rc) = some 1 ∧
    (hForcedSroa.get? 0).map (·.rc) = some 0 := by
  decide

/-- **Negative Control 6 (Escaping PHI rejected)**:
    When `phiEscapes = true` (`rc_is_live_out` or `ext_u` in `sroa_analyze_phi_merge`),
    `diamondPhiPlanValid` returns `false` and `evalDiamondSroa` preserves the original execution. -/
theorem neg_ctrl_escaping_phi_rejected :
    let m : AllocMeta .two := { ptrMask := 0, intMask := 0, isBa := true }
    let mg : DiamondMerge .two := {
      used := .v2 true true,
      tys := .v2 .tyI64 .tyI64,
      dups := .v2 .dupNone .dupNone,
      hasDrop := true,
      hasPostDropUse := false,
      hasInterveningStore := false,
      phiEscapes := true,
      isCryptosafe := false
    }
    let cfg : DiamondCfg .two := {
      edgeL := .localEdge m (.v2 (.vI64 1) (.vI64 2)) (.v2 (.smallConst 0) (.smallConst 0)),
      edgeR := .localEdge m (.v2 (.vI64 3) (.vI64 4)) (.v2 (.smallConst 0) (.smallConst 0)),
      merge := mg,
      hasRdrop := true,
      hasIdrop := true
    }
    diamondPhiPlanValid cfg = false ∧
    evalDiamondSroa cfg true Heap.empty = evalDiamondOrig cfg true Heap.empty := by
  decide

/-- **Negative Control 7 (Use-after-drop in merge block rejected)**:
    When `hasPostDropUse = true`, `diamondPhiPlanValid` returns `false`, and a post-drop
    `loadField` on the dropped box returns `none` (use-after-free), whereas forwarding
    the scalar field would return `some (.vI64 10)` — demonstrating unsoundness without the guard. -/
theorem neg_ctrl_post_drop_use_rejected :
    let (h1, bp) := Heap.empty.allocBox (.v2 .rcNone .rcNone) (.v2 (.vI64 10) (.vI64 20))
    let hDropped := h1.rcDropPtr (.vRcPtr bp)
    let m : AllocMeta .two := { ptrMask := 0, intMask := 0, isBa := true }
    let mg : DiamondMerge .two := {
      used := .v2 true false,
      tys := .v2 .tyI64 .tyI64,
      dups := .v2 .dupNone .dupNone,
      hasDrop := true,
      hasPostDropUse := true,
      hasInterveningStore := false,
      phiEscapes := false,
      isCryptosafe := false
    }
    let cfg : DiamondCfg .two := {
      edgeL := .localEdge m (.v2 (.vI64 10) (.vI64 20)) (.v2 (.smallConst 0) (.smallConst 0)),
      edgeR := .localEdge m (.v2 (.vI64 30) (.vI64 40)) (.v2 (.smallConst 0) (.smallConst 0)),
      merge := mg,
      hasRdrop := true,
      hasIdrop := true
    }
    diamondPhiPlanValid cfg = false ∧
    hDropped.loadField bp 0 = none ∧
    hDropped.loadField bp 0 ≠ some (.vI64 10) := by
  decide

/-- **Negative Control 8 (Intervening mutating store before `s1_rc_drop` breaks field equivalence)**:
    If a `storeField` mutates slot 0 from `10` to `99` before the merge load, forwarding
    the predecessor's pre-store value `10` yields the wrong result (`vI64 10 ≠ vI64 99`),
    and `diamondPhiPlanValid` rejects `hasInterveningStore = true`. -/
theorem neg_ctrl_intervening_store_breaks_equiv :
    let (h1, bp) := Heap.empty.allocBox (.v2 .rcNone .rcNone) (.v2 (.vI64 10) (.vI64 20))
    let hMut := h1.storeField bp 0 (.vI64 99)
    let m : AllocMeta .two := { ptrMask := 0, intMask := 0, isBa := true }
    let mg : DiamondMerge .two := {
      used := .v2 true false,
      tys := .v2 .tyI64 .tyI64,
      dups := .v2 .dupNone .dupNone,
      hasDrop := true,
      hasPostDropUse := false,
      hasInterveningStore := true,
      phiEscapes := false,
      isCryptosafe := false
    }
    let cfg : DiamondCfg .two := {
      edgeL := .localEdge m (.v2 (.vI64 10) (.vI64 20)) (.v2 (.smallConst 0) (.smallConst 0)),
      edgeR := .localEdge m (.v2 (.vI64 30) (.vI64 40)) (.v2 (.smallConst 0) (.smallConst 0)),
      merge := mg,
      hasRdrop := true,
      hasIdrop := true
    }
    diamondPhiPlanValid cfg = false ∧
    hMut.bind (·.loadField bp 0) = some (.vI64 99) ∧
    hMut.bind (·.loadField bp 0) ≠ some (.vI64 10) := by
  decide

/-- **Negative Control 9 (`@cryptosafe` guard blocks both diamond and loop SROA)**:
    Even when every other safety condition holds, `isCryptosafe = true` disables both
    `diamondPhiPlanValid` and `loopSroaPlanValid`. -/
theorem neg_ctrl_cryptosafe_blocks_diamond_and_loop :
    let m : AllocMeta .two := { ptrMask := 0, intMask := 0, isBa := true }
    let dCfg : DiamondCfg .two := {
      edgeL := .localEdge m (.v2 (.vI64 1) (.vI64 2)) (.v2 (.smallConst 0) (.smallConst 0)),
      edgeR := .localEdge m (.v2 (.vI64 3) (.vI64 4)) (.v2 (.smallConst 0) (.smallConst 0)),
      merge := { used := .v2 true true, tys := .v2 .tyI64 .tyI64, dups := .v2 .dupNone .dupNone,
                 hasDrop := true, hasPostDropUse := false, hasInterveningStore := false,
                 phiEscapes := false, isCryptosafe := true },
      hasRdrop := true, hasIdrop := true
    }
    let lCfg : LoopSroaCfg .two := {
      isCryptosafe := true, bodyEscapes := false, exitEscapes := false,
      hasBackedgeDrop := true, hasExitDrop := true, layoutMatches := true,
      initFields := .v2 (.vI64 0) (.vI64 1),
      stepFn := fun fs => match fs with | .v2 (.vI64 a) (.vI64 b) => .v2 (.vI64 (a + 1)) (.vI64 (b + a)) | x => x
    }
    diamondPhiPlanValid dCfg = false ∧ loopSroaPlanValid lCfg = false := by
  decide

/-- **Negative Control 10 (Loop body escape & missing backedge drop)**:
    In a single-latch loop, `bodyEscapes = true` blocks `loopSroaPlanValid`, and
    `hasBackedgeDrop = false` blocks `loopSroaPlanValid` because omitting the backedge drop
    leaves prior iteration boxes leaked alive (`live = true`, `rc = 1`) on the heap! -/
theorem neg_ctrl_loop_escape_and_missing_backedge_drop :
    let step2 : FieldVec Val .two → FieldVec Val .two := fun fs =>
      match fs with
      | .v2 (.vI64 a) (.vI64 b) => .v2 (.vI64 (a + 1)) (.vI64 (b + 2))
      | x => x
    let cfgEsc : LoopSroaCfg .two := {
      isCryptosafe := false, bodyEscapes := true, exitEscapes := false,
      hasBackedgeDrop := true, hasExitDrop := true, layoutMatches := true,
      initFields := .v2 (.vI64 0) (.vI64 0), stepFn := step2
    }
    let cfgNoDrop : LoopSroaCfg .two := {
      isCryptosafe := false, bodyEscapes := false, exitEscapes := false,
      hasBackedgeDrop := false, hasExitDrop := true, layoutMatches := true,
      initFields := .v2 (.vI64 0) (.vI64 0), stepFn := step2
    }
    let (hLeak, _, _) := evalLoopOrig cfgNoDrop 2 Heap.empty
    loopSroaPlanValid cfgEsc = false ∧
    loopSroaPlanValid cfgNoDrop = false ∧
    -- Without backedge drop, iteration-0 box at addr 0 is leaked alive (`live = true`, `rc = 1`)!
    (hLeak.get? 0).map (·.live) = some true ∧
    (hLeak.get? 0).map (·.rc) = some 1 := by
  decide

-- ============================================================================
-- PART 8: KERNEL-CHECKED EXECUTABLE POSITIVE WITNESSES (`by decide`)
-- ============================================================================

/-- **Positive Witness 1 (2-Field Pure Diamond with RC Pointer + Unused RC Field Drop)**:
    Slot 0 is an owned RC pointer (used, `dupPtr`); Slot 1 is an owned RC pointer (unused,
    dropped on local edge). Verifies exact field equality, exact child RCs (`rc[0] = 1`, `rc[1] = 0`),
    `-1` box allocation (`1` vs `0`), and RC op reduction (`2` vs `1`). -/
theorem witness_diamond_2field_rc_unused_drop :
    let (h0a, p0) := Heap.empty.allocLeaf 1 100
    let (h0,  p1) := h0a.allocLeaf 2 200
    let m : AllocMeta .two := { ptrMask := 3, intMask := 0, isBa := true }
    let mg : DiamondMerge .two := {
      used := .v2 true false,
      tys := .v2 .tyI64 .tyI64,
      dups := .v2 .dupPtr .dupNone,
      hasDrop := true, hasPostDropUse := false, hasInterveningStore := false,
      phiEscapes := false, isCryptosafe := false
    }
    let cfg : DiamondCfg .two := {
      edgeL := .localEdge m (.v2 (.vRcPtr p0) (.vRcPtr p1)) (.v2 .unknownI64 .unknownI64),
      edgeR := .localEdge m (.v2 (.vRcPtr p0) (.vRcPtr p1)) (.v2 .unknownI64 .unknownI64),
      merge := mg, hasRdrop := true, hasIdrop := true
    }
    let (hO, fsO) := evalDiamondOrig cfg true h0
    let (hS, fsS) := evalDiamondSroa cfg true h0
    diamondPhiPlanValid cfg = true ∧
    fsO = fsS ∧
    fsS = .v2 (some (.vRcPtr p0)) none ∧
    (hO.get? p0).map (·.rc) = some 1 ∧ (hS.get? p0).map (·.rc) = some 1 ∧
    (hO.get? p1).map (·.rc) = some 0 ∧ (hS.get? p1).map (·.rc) = some 0 ∧
    hO.boxAllocs = hS.boxAllocs + 1 ∧
    hO.rcOps = 2 ∧ hS.rcOps = 1 := by
  decide

/-- **Positive Witness 2 (3-Field Pure Diamond with BigInt Slot-Stealing)**:
    3-field struct `(i64, BigInt, f64)` with all 3 fields used (`dupNone`, `dupInt`, `dupNone`).
    Verifies exact field equality, exact BigInt RC = 1, `-1` box allocation (`1` vs `0`),
    and **100% RC elimination** (`2` original RC ops vs `0` SROA RC ops)! -/
theorem witness_diamond_3field_bigint_steal :
    let (h0, bi) := Heap.empty.allocBigInt (2^90)
    let m : AllocMeta .three := { ptrMask := 0, intMask := 2, isBa := true }
    let mg : DiamondMerge .three := {
      used := .v3 true true true,
      tys := .v3 .tyI64 .tyI64 .tyF64,
      dups := .v3 .dupNone .dupInt .dupNone,
      hasDrop := true, hasPostDropUse := false, hasInterveningStore := false,
      phiEscapes := false, isCryptosafe := false
    }
    let cfg : DiamondCfg .three := {
      edgeL := .localEdge m (.v3 (.vI64 11) (.vBigInt bi) (.vF64 1072693248)) (.v3 (.smallConst 0) .unknownI64 .floatVal),
      edgeR := .localEdge m (.v3 (.vI64 22) (.vBigInt bi) (.vF64 1073741824)) (.v3 (.smallConst 0) .unknownI64 .floatVal),
      merge := mg, hasRdrop := true, hasIdrop := true
    }
    let (hO, fsO) := evalDiamondOrig cfg false h0
    let (hS, fsS) := evalDiamondSroa cfg false h0
    diamondPhiPlanValid cfg = true ∧
    fsO = fsS ∧
    fsS = .v3 (some (.vI64 22)) (some (.vBigInt bi)) (some (.vF64 1073741824)) ∧
    (hO.get? bi).map (·.rc) = some 1 ∧ (hS.get? bi).map (·.rc) = some 1 ∧
    hO.boxAllocs = hS.boxAllocs + 1 ∧
    hO.rcOps = 2 ∧ hS.rcOps = 0 := by
  decide

/-- **Positive Witness 3 (2-Field Mixed Diamond: Local Edge L + Non-Local Pre-Boxed Edge R)**:
    Verifies BOTH `cond = true` (local edge: `-1` box alloc, `-1` RC op) AND `cond = false`
    (non-local hoisted edge: exact heap and field identity `evalDiamondSroa = evalDiamondOrig`)! -/
theorem witness_diamond_2field_mixed_edges :
    let (h0, bpExt) := Heap.empty.allocBox (.v2 .rcNone .rcNone) (.v2 (.vI64 100) (.vI64 200))
    let m : AllocMeta .two := { ptrMask := 0, intMask := 0, isBa := true }
    let mg : DiamondMerge .two := {
      used := .v2 true true,
      tys := .v2 .tyI64 .tyI64,
      dups := .v2 .dupNone .dupNone,
      hasDrop := true, hasPostDropUse := false, hasInterveningStore := false,
      phiEscapes := false, isCryptosafe := false
    }
    let cfg : DiamondCfg .two := {
      edgeL := .localEdge m (.v2 (.vI64 10) (.vI64 20)) (.v2 (.smallConst 0) (.smallConst 0)),
      edgeR := .nonLocalEdge bpExt,
      merge := mg, hasRdrop := true, hasIdrop := true
    }
    let (hOL, fsOL) := evalDiamondOrig cfg true h0
    let (hSL, fsSL) := evalDiamondSroa cfg true h0
    diamondPhiPlanValid cfg = true ∧
    fsOL = fsSL ∧ fsSL = .v2 (some (.vI64 10)) (some (.vI64 20)) ∧
    hOL.boxAllocs = hSL.boxAllocs + 1 ∧ hOL.rcOps = 1 ∧ hSL.rcOps = 0 ∧
    evalDiamondSroa cfg false h0 = evalDiamondOrig cfg false h0 := by
  decide

/-- **Positive Witness 4 (3-Field Single-Latch Scalar Loop, `k = 5` Iterations, Non-Escaping)**:
    Simulates a 3-field `(x, y, z)` accumulator loop over 5 iterations.
    Verifies exact field equality `(5, 10, 15)`, `6` box allocations eliminated (`6` vs `0`),
    and `6` RC drops eliminated (`6` vs `0`)! -/
theorem witness_loop_3field_5iters_no_escape :
    let cfg : LoopSroaCfg .three := {
      isCryptosafe := false, bodyEscapes := false, exitEscapes := false,
      hasBackedgeDrop := true, hasExitDrop := true, layoutMatches := true,
      initFields := .v3 (.vI64 0) (.vI64 0) (.vI64 0),
      stepFn := fun fs =>
        match fs with
        | .v3 (.vI64 x) (.vI64 y) (.vI64 z) => .v3 (.vI64 (x + 1)) (.vI64 (y + 2)) (.vI64 (z + 3))
        | other => other
    }
    let (hO, fsO, pO) := evalLoopOrig cfg 5 Heap.empty
    let (hS, fsS, pS) := evalLoopSroa cfg 5 Heap.empty
    loopSroaPlanValid cfg = true ∧
    fsO = fsS ∧ fsS = .v3 (.vI64 5) (.vI64 10) (.vI64 15) ∧
    pO = none ∧ pS = none ∧
    hO.boxAllocs = 6 ∧ hS.boxAllocs = 0 ∧
    hO.rcOps = 6 ∧ hS.rcOps = 0 := by
  decide

/-- **Positive Witness 5 (2-Field Single-Latch Scalar Loop, `k = 4` Iterations, Exit Rematerialization)**:
    Simulates a 2-field Fibonacci-style `(a, b) -> (b, a + b)` loop over 4 iterations where the
    final struct escapes on exit (`exitEscapes = true`). Verifies exact final fields `(3, 5)`,
    live rematerialized box on exit, `4` box allocations eliminated (`5` vs `1`), and `4` RC ops eliminated (`4` vs `0`)! -/
theorem witness_loop_2field_4iters_exit_remat :
    let cfg : LoopSroaCfg .two := {
      isCryptosafe := false, bodyEscapes := false, exitEscapes := true,
      hasBackedgeDrop := true, hasExitDrop := false, layoutMatches := true,
      initFields := .v2 (.vI64 0) (.vI64 1),
      stepFn := fun fs =>
        match fs with
        | .v2 (.vI64 a) (.vI64 b) => .v2 (.vI64 b) (.vI64 (a + b))
        | other => other
    }
    let (hO, fsO, pO) := evalLoopOrig cfg 4 Heap.empty
    let (hS, fsS, pS) := evalLoopSroa cfg 4 Heap.empty
    loopSroaPlanValid cfg = true ∧
    fsO = fsS ∧ fsS = .v2 (.vI64 3) (.vI64 5) ∧
    pO = some 4 ∧ pS = some 0 ∧
    hS.loadAllFields 0 .two = some (.v2 (.vI64 3) (.vI64 5)) ∧
    hO.boxAllocs = 5 ∧ hS.boxAllocs = 1 ∧
    hO.rcOps = 4 ∧ hS.rcOps = 0 := by
  decide

end ZedVerify.MultiBlockSroaPhiSound
