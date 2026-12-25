/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Perceus Drop-then-Alloc FIP Box Reuse of Matching Word Counts —
  Memory Safety, Field Initialization Preservation, Stolen-Slot Accounting,
  Drop-Before-Alloc Hoisting, and `live == 0` Conservation

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/FipBoxAllocReuseSound.lean
  Mirrors:
    - `zed/selfhost/stage1_driver/ir_opt_fip_reuse.zed`
        (`ReusePair`, `PathDelta`, `FipContractResult`, `alloc_known_size`,
         `check_fip_inplace_contract`, `optimize_fip_reuse_fn`)
    - `zed/selfhost/stage1_driver/ir_opt_fip_ext.zed`
        (`is_safe_mid_call`, `dead_drop_base`, `hoist_in_blk`,
         `fip_reuse_inline_fn`, `fip_rewrite_try_reuse`)
    - `zed/selfhost/stage1_driver/ir_opt_fip_splice.zed`
        (`blk_steals_slot`, `scan_stolen_mask`, `fip_written_mask`,
         `fip_slot_masks`, `emit_fip_drops`, `fip_splice_same_blk`,
         `fip_splice_cross_blk`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Low-ZIR Box-Reuse IR Syntax, Bitmask Algebra, and Typed Box Heap Model
    Part 2 — Field Initialization, Unwritten-Slot Zeroing, and Perceus Child-Drop Semantics
    Part 3 — Low-ZIR Instructions, Operational Semantics, and Heap/State Invariants
    Part 4 — Address Isomorphism & Core Drop-then-Alloc Box Reuse Soundness
             (Unique `rc == 1` Fast Path, Shared `rc > 1` Slow Path, Null Fallback,
              and Static-Unique Reuse)
    Part 5 — Drop-Before-Alloc Hoisting, Safe Mid-Instruction Commutation,
             and Stolen-Slot Zeroing Equivalence
    Part 6 — End-to-End `live == 0` Conservation, Arbitrary-Length Reuse Chains,
             Nested Child-Box Lifecycle, `@inPlace` PathDelta Contract, and
             `@cryptosafe`-Guarded Rewrite Pass Soundness
    Part 7 — Constructive Negative-Control Counterexamples (10 theorems proving
             strict necessity of every precondition and guard)
    Part 8 — Kernel-Checked Executable Positive Witnesses (`by decide`) &
             Zero-Trust Axiom Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/FipBoxAllocReuseSound.lean
-/

namespace ZedVerify.FipBoxAllocReuseSound

/-! ============================================================================
    Part 1: Low-ZIR Box-Reuse IR Syntax, Bitmask Algebra, and Typed Box Heap Model
    ============================================================================ -/

/-- SSA virtual register identifier. -/
abbrev VReg := Nat

/-- Heap box allocation address. -/
abbrev Addr := Nat

/-- Zero-based word/field slot index inside a heap box. -/
abbrev FieldIdx := Nat

/-- Bitmask over box field slots (bit `k` corresponds to slot `k`). -/
abbrev BitMask := Nat

/-- Maximum supported box word count, matching `FIP_K[#max_box_words]`. -/
def maxBoxWords : Nat := 4095

/-- Pure scalar binary arithmetic operators. -/
inductive ArithOp where
  | add : ArithOp
  | sub : ArithOp
  | mul : ArithOp
  deriving DecidableEq, Repr

/-- Evaluates a pure scalar binary arithmetic operator on `Int`. -/
def evalArith (op : ArithOp) (a b : Int) : Int :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b

/-- Runtime tagged value stored in SSA virtual registers and box word slots.
    `.uninit` explicitly models uninitialized memory so field-initialization
    preservation is a first-class, falsifiable semantic property. -/
inductive Val where
  | int     : Int → Val
  | ptr     : Addr → Val
  | nullPtr : Val
  | uninit  : Val
  deriving DecidableEq, Repr

/-- Returns `true` iff a runtime value is initialized (not `.uninit`). -/
def Val.isInit : Val → Bool
  | .uninit => false
  | _       => true

/-- Returns `true` iff a runtime value is a scalar integer. -/
def Val.isScalar : Val → Bool
  | .int _ => true
  | _      => false

/-- Heap-allocated Perceus box object:
    - `rc`: reference count (`rc > 0` for live boxes; freed boxes are removed from heap).
    - `nwords`: allocated word count (`1 ≤ nwords ≤ maxBoxWords`).
    - `ptrMask`: bitmask of RC-managed pointer fields (header word at offset `-8`).
    - `fields`: word payload of exact length `nwords`. -/
structure BoxObj where
  rc      : Nat
  nwords  : Nat
  ptrMask : BitMask
  fields  : List Val
  deriving DecidableEq, Repr

/-- Bitmask query: returns `true` iff bit `k` is set in `m`. -/
def bitTest (m : BitMask) (k : Nat) : Bool :=
  (m / (2 ^ k)) % 2 == 1

/-- Bitmask single-bit singleton `1 <<< k`. -/
def bitSingle (k : Nat) : BitMask :=
  2 ^ k

/-- Bitwise OR on `Nat` bitmasks. -/
def bitOr (a b : BitMask) : BitMask :=
  Nat.lor a b

/-- Bitwise AND on `Nat` bitmasks. -/
def bitAnd (a b : BitMask) : BitMask :=
  Nat.land a b

/-- Full bitmask covering all slots `0 ..< n`. -/
def fullMask (n : Nat) : BitMask :=
  2 ^ n - 1

/-- Slot `k` is an active (un-stolen) RC-managed child pointer slot iff
    bit `k` is set in `ptrMask` and clear in `stolenMask`. -/
def isActiveRcSlot (ptrMask stolenMask : BitMask) (k : Nat) : Bool :=
  bitTest ptrMask k && !bitTest stolenMask k

theorem bitTest_zero (k : Nat) : bitTest 0 k = false := by
  unfold bitTest
  simp

theorem bitTest_one_zero : bitTest 1 0 = true := by
  decide

theorem bitTest_one_succ (k : Nat) : bitTest 1 (k + 1) = false := by
  unfold bitTest
  have hpow : 1 < 2 ^ (k + 1) := by
    induction k with
    | zero => decide
    | succ m ih =>
      have : 2 ^ (m + 2) = 2 ^ (m + 1) * 2 := by rw [Nat.pow_succ]
      omega
  rw [Nat.div_eq_of_lt hpow]
  simp

theorem bitTest_bitSingle_self (k : Nat) : bitTest (bitSingle k) k = true := by
  unfold bitTest bitSingle
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [Nat.div_self hpos]
  simp

theorem bitTest_bitSingle_ne {j k : Nat} (hne : j ≠ k) :
    bitTest (bitSingle j) k = false := by
  unfold bitTest bitSingle
  by_cases hlt : j < k
  · have hpow : 2 ^ j < 2 ^ k := Nat.pow_lt_pow_right (by omega) hlt
    rw [Nat.div_eq_of_lt hpow]
    simp
  · have hgt : k < j := by omega
    have hdiff : j = k + (j - k) := by omega
    have hge1 : 1 ≤ j - k := by omega
    have hsplit : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by
      rw [← Nat.pow_add, ← hdiff]
    rw [hsplit, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
    have hsub : j - k = (j - k - 1) + 1 := by omega
    rw [hsub, Nat.pow_succ]
    simp

theorem bitTest_fullMask_of_lt {n k : Nat} (hlt : k < n) :
    bitTest (fullMask n) k = true := by
  unfold bitTest fullMask
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hsplit : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hge1 : 1 ≤ n - k := by omega
  have hpow2 : 2 ≤ 2 ^ (n - k) := by
    have : n - k = (n - k - 1) + 1 := by omega
    rw [this, Nat.pow_succ]
    have := Nat.two_pow_pos (n - k - 1)
    omega
  have hmul : 2 ^ n - 1 = 2 ^ k * (2 ^ (n - k) - 1) + (2 ^ k - 1) := by
    rw [hsplit]
    have h1 : 2 ^ k * (2 ^ (n - k) - 1) = 2 ^ k * 2 ^ (n - k) - 2 ^ k := Nat.mul_sub_one _ _
    have h2 : 2 ^ k ≤ 2 ^ k * 2 ^ (n - k) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [hmul, Nat.mul_add_div hpow_pos]
  have hrem : (2 ^ k - 1) / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
  rw [hrem, Nat.add_zero]
  have heven : 2 ^ (n - k) % 2 = 0 := by
    have : n - k = (n - k - 1) + 1 := by omega
    rw [this, Nat.pow_succ]
    simp
  have hodd : (2 ^ (n - k) - 1) % 2 = 1 := by omega
  simp [hodd]

theorem bitTest_fullMask_of_ge {n k : Nat} (hge : n ≤ k) :
    bitTest (fullMask n) k = false := by
  unfold bitTest fullMask
  have hle : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge
  have hlt : 2 ^ n - 1 < 2 ^ k := by
    have := Nat.two_pow_pos n
    omega
  rw [Nat.div_eq_of_lt hlt]
  simp

theorem isActiveRcSlot_zero_ptrMask (sm k : Nat) :
    isActiveRcSlot 0 sm k = false := by
  simp [isActiveRcSlot, bitTest_zero]

theorem isActiveRcSlot_zero_stolen (pm k : Nat) :
    isActiveRcSlot pm 0 k = bitTest pm k := by
  simp [isActiveRcSlot, bitTest_zero]

theorem isActiveRcSlot_stolen_true {pm sm k : Nat} (hs : bitTest sm k = true) :
    isActiveRcSlot pm sm k = false := by
  simp [isActiveRcSlot, hs]

/-! ### Association-List Box Heap and Register Environment -/

/-- Concrete, decidable box heap with a monotonic fresh-address watermark `nextAddr`. -/
structure Heap where
  objs     : List (Addr × BoxObj)
  nextAddr : Addr
  deriving DecidableEq, Repr

/-- The empty heap (zero live allocations, watermark at address `1`). -/
def Heap.empty : Heap :=
  { objs := [], nextAddr := 1 }

/-- Looks up a box by address in an association list. -/
def assocLookup {α : Type} : List (Nat × α) → Nat → Option α
  | [], _ => none
  | (k, v) :: rest, target => if k == target then some v else assocLookup rest target

/-- Inserts or updates a key in an association list without duplicating keys. -/
def assocSet {α : Type} : List (Nat × α) → Nat → α → List (Nat × α)
  | [], target, val => [(target, val)]
  | (k, v) :: rest, target, val =>
    if k == target then (target, val) :: rest else (k, v) :: assocSet rest target val

/-- Removes all entries for `target` from an association list. -/
def assocRemove {α : Type} : List (Nat × α) → Nat → List (Nat × α)
  | [], _ => []
  | (k, v) :: rest, target =>
    if k == target then assocRemove rest target else (k, v) :: assocRemove rest target

/-- Predicate stating that all keys in an association list are pairwise distinct. -/
def NoDupKeys {α : Type} : List (Nat × α) → Prop
  | [] => True
  | (k, _) :: rest => assocLookup rest k = none ∧ NoDupKeys rest

theorem assocLookup_nil {α : Type} (k : Nat) :
    assocLookup ([] : List (Nat × α)) k = none := rfl

theorem assocLookup_cons_eq {α : Type} (k : Nat) (v : α) (rest : List (Nat × α)) :
    assocLookup ((k, v) :: rest) k = some v := by
  simp [assocLookup]

theorem assocLookup_cons_ne {α : Type} {k target : Nat} (hne : k ≠ target)
    (v : α) (rest : List (Nat × α)) :
    assocLookup ((k, v) :: rest) target = assocLookup rest target := by
  simp [assocLookup, hne]

theorem assocLookup_set_eq {α : Type} (xs : List (Nat × α)) (k : Nat) (v : α) :
    assocLookup (assocSet xs k v) k = some v := by
  induction xs with
  | nil => simp [assocSet, assocLookup]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h : k' = k
    · subst h; simp [assocSet, assocLookup]
    · simp [assocSet, assocLookup, h, ih]

theorem assocLookup_set_ne {α : Type} (xs : List (Nat × α)) {k target : Nat}
    (hne : k ≠ target) (v : α) :
    assocLookup (assocSet xs k v) target = assocLookup xs target := by
  induction xs with
  | nil => simp [assocSet, assocLookup, hne]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h1 : k' = k
    · subst h1
      simp [assocSet, assocLookup, hne]
    · by_cases h2 : k' = target
      · subst h2
        simp [assocSet, assocLookup, h1]
      · simp [assocSet, assocLookup, h1, h2, ih]

theorem assocLookup_remove_eq {α : Type} (xs : List (Nat × α)) (k : Nat) :
    assocLookup (assocRemove xs k) k = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h : k' = k
    · subst h; simp [assocRemove, ih]
    · simp [assocRemove, assocLookup, h, ih]

theorem assocLookup_remove_ne {α : Type} (xs : List (Nat × α)) {k target : Nat}
    (hne : k ≠ target) :
    assocLookup (assocRemove xs k) target = assocLookup xs target := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h1 : k' = k
    · subst h1
      simp [assocRemove, assocLookup, hne, ih]
    · by_cases h2 : k' = target
      · subst h2
        simp [assocRemove, assocLookup, h1]
      · simp [assocRemove, assocLookup, h1, h2, ih]

theorem noDupKeys_set {α : Type} {xs : List (Nat × α)} (hnd : NoDupKeys xs)
    (k : Nat) (v : α) : NoDupKeys (assocSet xs k v) := by
  induction xs with
  | nil =>
    simp [assocSet, NoDupKeys, assocLookup]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    rcases hnd with ⟨hmiss, htl⟩
    by_cases h : k' = k
    · subst h
      simp [assocSet, NoDupKeys, hmiss, htl]
    · simp [assocSet, h, NoDupKeys]
      exact ⟨by rw [assocLookup_set_ne tl (Ne.symm h)]; exact hmiss, ih htl⟩

theorem noDupKeys_remove {α : Type} {xs : List (Nat × α)} (hnd : NoDupKeys xs)
    (k : Nat) : NoDupKeys (assocRemove xs k) := by
  induction xs with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    rcases hnd with ⟨hmiss, htl⟩
    by_cases h : k' = k
    · subst h
      simp [assocRemove]
      exact ih htl
    · simp [assocRemove, h, NoDupKeys]
      exact ⟨by rw [assocLookup_remove_ne tl (Ne.symm h)]; exact hmiss, ih htl⟩

theorem length_assocSet_of_some {α : Type} {xs : List (Nat × α)} {k : Nat} {old : α}
    (hlook : assocLookup xs k = some old) (v : α) :
    (assocSet xs k v).length = xs.length := by
  induction xs with
  | nil => simp [assocLookup] at hlook
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h : k' = k
    · subst h; simp [assocSet]
    · simp [assocLookup, h] at hlook
      simp [assocSet, h, ih hlook]

theorem length_assocSet_of_none {α : Type} {xs : List (Nat × α)} {k : Nat}
    (hlook : assocLookup xs k = none) (v : α) :
    (assocSet xs k v).length = xs.length + 1 := by
  induction xs with
  | nil => simp [assocSet]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h : k' = k
    · subst h; simp [assocLookup] at hlook
    · simp [assocLookup, h] at hlook
      simp [assocSet, h, ih hlook]

theorem length_assocRemove_of_some {α : Type} {xs : List (Nat × α)} (hnd : NoDupKeys xs)
    {k : Nat} {old : α} (hlook : assocLookup xs k = some old) :
    (assocRemove xs k).length + 1 = xs.length := by
  induction xs with
  | nil => simp [assocLookup] at hlook
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    rcases hnd with ⟨hmiss, htl⟩
    by_cases h : k' = k
    · subst h
      have hrem_id : assocRemove tl k' = tl := by
        clear hlook ih
        induction tl with
        | nil => rfl
        | cons hd2 tl2 ih2 =>
          rcases hd2 with ⟨k2, v2⟩
          by_cases h2 : k2 = k'
          · subst h2; simp [assocLookup] at hmiss
          · simp [assocLookup, h2] at hmiss
            simp [assocRemove, h2, ih2 hmiss htl.2]
      simp [assocRemove, hrem_id]
    · simp [assocLookup, h] at hlook
      simp [assocRemove, h]
      have hlen := ih htl hlook
      omega

theorem length_assocRemove_of_none {α : Type} {xs : List (Nat × α)} {k : Nat}
    (hlook : assocLookup xs k = none) :
    assocRemove xs k = xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h : k' = k
    · subst h; simp [assocLookup] at hlook
    · simp [assocLookup, h] at hlook
      simp [assocRemove, h, ih hlook]

theorem assocLookup_mem {α : Type} {xs : List (Nat × α)} {k : Nat} {v : α}
    (hlook : assocLookup xs k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp [assocLookup] at hlook
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h : k' = k
    · subst h
      simp [assocLookup] at hlook
      subst hlook
      exact List.Mem.head _
    · simp [assocLookup, h] at hlook
      exact List.Mem.tail _ (ih hlook)

theorem mem_assocLookup_of_noDup {α : Type} {xs : List (Nat × α)} (hnd : NoDupKeys xs)
    {k : Nat} {v : α} (hmem : (k, v) ∈ xs) : assocLookup xs k = some v := by
  induction xs with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    rcases hnd with ⟨hmiss, htl⟩
    cases hmem with
    | head => simp [assocLookup]
    | tail _ hmem' =>
      by_cases h : k' = k
      · subst h
        have htl_some := ih htl hmem'
        rw [hmiss] at htl_some
        cases htl_some
      · simp [assocLookup, h]
        exact ih htl hmem'

/-- Heap operations built over `assocLookup`, `assocSet`, and `assocRemove`. -/
def Heap.lookup (h : Heap) (a : Addr) : Option BoxObj :=
  assocLookup h.objs a

def Heap.set (h : Heap) (a : Addr) (b : BoxObj) : Heap :=
  { h with objs := assocSet h.objs a b }

def Heap.remove (h : Heap) (a : Addr) : Heap :=
  { h with objs := assocRemove h.objs a }

/-- Allocates a fresh box at `h.nextAddr`, advancing `nextAddr` by `1`. -/
def Heap.alloc (h : Heap) (b : BoxObj) : Addr × Heap :=
  let a := h.nextAddr
  (a, { objs := assocSet h.objs a b, nextAddr := a + 1 })

/-- Live box count: number of boxes in the heap with positive reference count. -/
def Heap.liveCount (h : Heap) : Nat :=
  (h.objs.filter (fun p => p.2.rc > 0)).length

theorem Heap.lookup_empty (a : Addr) : Heap.empty.lookup a = none := rfl

theorem Heap.liveCount_empty : Heap.empty.liveCount = 0 := rfl

theorem Heap.lookup_set_eq (h : Heap) (a : Addr) (b : BoxObj) :
    (h.set a b).lookup a = some b :=
  assocLookup_set_eq h.objs a b

theorem Heap.lookup_set_ne (h : Heap) {a a' : Addr} (hne : a ≠ a') (b : BoxObj) :
    (h.set a b).lookup a' = h.lookup a' :=
  assocLookup_set_ne h.objs hne b

theorem Heap.lookup_remove_eq (h : Heap) (a : Addr) :
    (h.remove a).lookup a = none :=
  assocLookup_remove_eq h.objs a

theorem Heap.lookup_remove_ne (h : Heap) {a a' : Addr} (hne : a ≠ a') :
    (h.remove a).lookup a' = h.lookup a' :=
  assocLookup_remove_ne h.objs hne

/-- Register environment mapping SSA `VReg`s to runtime `Val`s. -/
abbrev RegEnv := List (VReg × Val)

def RegEnv.empty : RegEnv := []

def RegEnv.get (env : RegEnv) (r : VReg) : Val :=
  match assocLookup env r with
  | some v => v
  | none   => .uninit

def RegEnv.set (env : RegEnv) (r : VReg) (v : Val) : RegEnv :=
  assocSet env r v

theorem RegEnv.get_set_eq (env : RegEnv) (r : VReg) (v : Val) :
    (env.set r v).get r = v := by
  simp [RegEnv.get, RegEnv.set, assocLookup_set_eq]

theorem RegEnv.get_set_ne (env : RegEnv) {r r' : VReg} (hne : r ≠ r') (v : Val) :
    (env.set r v).get r' = env.get r' := by
  simp [RegEnv.get, RegEnv.set, assocLookup_set_ne _ hne]

/-! ============================================================================
    Part 2: Field Initialization, Unwritten-Slot Zeroing, and Perceus Child-Drop
    ============================================================================ -/

/-- Reads word slot `k` from a box's field payload (returns `.uninit` if OOB). -/
def getField (fields : List Val) (k : FieldIdx) : Val :=
  match fields, k with
  | [], _        => .uninit
  | v :: _, 0    => v
  | _ :: tl, k+1 => getField tl k

/-- Writes word slot `k` in a box's field payload (preserves length). -/
def setField (fields : List Val) (k : FieldIdx) (v : Val) : List Val :=
  match fields, k with
  | [], _         => []
  | _ :: tl, 0    => v :: tl
  | hd :: tl, k+1 => hd :: setField tl k v

/-- Creates a fresh zero-initialized field payload of `n` words (`Val.int 0`). -/
def zeroFields (n : Nat) : List Val :=
  List.replicate n (.int 0)

/-- Zeroes every field slot `k` whose bit is NOT set in `writtenMask`, preserving
    slots that will be immediately overwritten by `writtenMask` stores. -/
def zeroUnwrittenAux (fields : List Val) (writtenMask : BitMask) (idx : Nat) : List Val :=
  match fields with
  | [] => []
  | v :: tl =>
    let v' := if bitTest writtenMask idx then v else .int 0
    v' :: zeroUnwrittenAux tl writtenMask (idx + 1)

/-- Entry point for unwritten-slot zeroing starting at slot `0`. -/
def zeroUnwritten (fields : List Val) (writtenMask : BitMask) : List Val :=
  zeroUnwrittenAux fields writtenMask 0

/-- Returns `true` iff every slot in `fields` is initialized (no `.uninit`). -/
def allFieldsInit : List Val → Bool
  | []      => true
  | v :: tl => v.isInit && allFieldsInit tl

/-- Applies a sequence of `(slot, val)` field stores to a field list. -/
def applyFieldStores (fields : List Val) (stores : List (FieldIdx × Val)) : List Val :=
  stores.foldl (fun acc p => setField acc p.1 p.2) fields

theorem zeroFields_length (n : Nat) : (zeroFields n).length = n := by
  simp [zeroFields]

theorem getField_zeroFields {n k : Nat} (hlt : k < n) :
    getField (zeroFields n) k = .int 0 := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [zeroFields, List.replicate_succ, getField]
      exact ih (by omega)

theorem allFieldsInit_zeroFields (n : Nat) : allFieldsInit (zeroFields n) = true := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [zeroFields, List.replicate_succ, allFieldsInit, Val.isInit, Bool.true_and]
    exact ih

theorem setField_length (fields : List Val) (k : FieldIdx) (v : Val) :
    (setField fields k v).length = fields.length := by
  induction fields generalizing k with
  | nil => rfl
  | cons hd tl ih =>
    cases k with
    | zero => rfl
    | succ k' => simp [setField, ih]

theorem getField_setField_eq {fields : List Val} {k : FieldIdx}
    (hlt : k < fields.length) (v : Val) :
    getField (setField fields k v) k = v := by
  induction fields generalizing k with
  | nil => simp at hlt
  | cons hd tl ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [setField, getField]
      exact ih (by simp at hlt; omega)

theorem getField_setField_ne (fields : List Val) {k k' : FieldIdx}
    (hne : k ≠ k') (v : Val) :
    getField (setField fields k v) k' = getField fields k' := by
  induction fields generalizing k k' with
  | nil => rfl
  | cons hd tl ih =>
    cases k with
    | zero =>
      cases k' with
      | zero => exact absurd rfl hne
      | succ j' => rfl
    | succ i' =>
      cases k' with
      | zero => rfl
      | succ j' =>
        simp only [setField, getField]
        exact ih (fun h => hne (congrArg Nat.succ h))

theorem allFieldsInit_iff (fields : List Val) :
    allFieldsInit fields = true ↔ ∀ k, k < fields.length → (getField fields k).isInit = true := by
  induction fields with
  | nil =>
    simp [allFieldsInit]
  | cons hd tl ih =>
    constructor
    · intro h k hk
      simp [allFieldsInit] at h
      cases k with
      | zero => exact h.1
      | succ k' =>
        simp only [getField]
        exact ih.mp h.2 k' (by simp at hk; omega)
    · intro h
      simp [allFieldsInit]
      refine ⟨h 0 (by simp), ih.mpr ?_⟩
      intro k' hk'
      exact h (k' + 1) (by simp; omega)

theorem allFieldsInit_setField {fields : List Val} (hinit : allFieldsInit fields = true)
    (k : FieldIdx) {v : Val} (hv : v.isInit = true) :
    allFieldsInit (setField fields k v) = true := by
  induction fields generalizing k with
  | nil => rfl
  | cons hd tl ih =>
    simp [allFieldsInit] at hinit
    cases k with
    | zero =>
      simp [setField, allFieldsInit, hv, hinit.2]
    | succ k' =>
      simp [setField, allFieldsInit, hinit.1, ih hinit.2]

theorem zeroUnwrittenAux_length (fields : List Val) (wm idx : Nat) :
    (zeroUnwrittenAux fields wm idx).length = fields.length := by
  induction fields generalizing idx with
  | nil => rfl
  | cons hd tl ih =>
    simp [zeroUnwrittenAux, ih]

theorem zeroUnwritten_length (fields : List Val) (wm : BitMask) :
    (zeroUnwritten fields wm).length = fields.length :=
  zeroUnwrittenAux_length fields wm 0

theorem getField_zeroUnwrittenAux {fields : List Val} {wm idx k : Nat}
    (hlt : k < fields.length) :
    getField (zeroUnwrittenAux fields wm idx) k =
      if bitTest wm (idx + k) then getField fields k else .int 0 := by
  induction fields generalizing idx k with
  | nil => simp at hlt
  | cons hd tl ih =>
    cases k with
    | zero =>
      simp [zeroUnwrittenAux, getField]
    | succ k' =>
      simp only [zeroUnwrittenAux, getField]
      have hsub : idx + (k' + 1) = (idx + 1) + k' := by omega
      rw [hsub]
      exact ih (by simp at hlt; omega)

theorem getField_zeroUnwritten {fields : List Val} {wm : BitMask} {k : FieldIdx}
    (hlt : k < fields.length) :
    getField (zeroUnwritten fields wm) k =
      if bitTest wm k then getField fields k else .int 0 := by
  have h := getField_zeroUnwrittenAux (fields := fields) (wm := wm) (idx := 0) hlt
  simpa [zeroUnwritten] using h

theorem getField_zeroUnwritten_unwritten {fields : List Val} {wm : BitMask} {k : FieldIdx}
    (hlt : k < fields.length) (hclear : bitTest wm k = false) :
    getField (zeroUnwritten fields wm) k = .int 0 := by
  rw [getField_zeroUnwritten hlt, hclear]
  rfl

theorem allFieldsInit_zeroUnwrittenAux {fields : List Val}
    (hinit : allFieldsInit fields = true) (wm idx : Nat) :
    allFieldsInit (zeroUnwrittenAux fields wm idx) = true := by
  induction fields generalizing idx with
  | nil => rfl
  | cons hd tl ih =>
    simp [allFieldsInit] at hinit
    simp only [zeroUnwrittenAux, allFieldsInit]
    cases hbt : bitTest wm idx
    · simp [Val.isInit, ih hinit.2]
    · simp [hinit.1, ih hinit.2]

theorem allFieldsInit_zeroUnwritten {fields : List Val}
    (hinit : allFieldsInit fields = true) (wm : BitMask) :
    allFieldsInit (zeroUnwritten fields wm) = true :=
  allFieldsInit_zeroUnwrittenAux hinit wm 0

theorem list_eq_of_getField {xs ys : List Val}
    (hlen : xs.length = ys.length)
    (hget : ∀ k, k < xs.length → getField xs k = getField ys k) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xtl ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ytl =>
      have h0 : x = y := hget 0 (by simp)
      subst h0
      congr 1
      apply ih (by simp at hlen; omega)
      intro k hk
      exact hget (k + 1) (by simp; omega)

/-- Predicate: `stores` overwrites every slot `k < n` whose bit is set in `wm`. -/
def CoversWrittenMask (stores : List (FieldIdx × Val)) (wm : BitMask) (n : Nat) : Prop :=
  ∀ k, k < n → bitTest wm k = true → ∃ v, (k, v) ∈ stores

/-- Predicate: every value written by `stores` is initialized. -/
def StoresInit (stores : List (FieldIdx × Val)) : Prop :=
  ∀ p, p ∈ stores → p.2.isInit = true

theorem applyFieldStores_length (fields : List Val) (stores : List (FieldIdx × Val)) :
    (applyFieldStores fields stores).length = fields.length := by
  induction stores generalizing fields with
  | nil => rfl
  | cons p tl ih =>
    change (applyFieldStores (setField fields p.1 p.2) tl).length = fields.length
    rw [ih, setField_length]

theorem getField_applyFieldStores_of_not_mem (fields : List Val)
    (stores : List (FieldIdx × Val)) (k : FieldIdx)
    (hnot : ∀ v, (k, v) ∉ stores) :
    getField (applyFieldStores fields stores) k = getField fields k := by
  induction stores generalizing fields with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨j, val⟩
    have hne : j ≠ k := by
      intro heq
      subst heq
      exact hnot val (List.Mem.head _)
    have hnot_tl : ∀ v, (k, v) ∉ tl := fun v hm => hnot v (List.Mem.tail _ hm)
    change getField (applyFieldStores (setField fields j val) tl) k = getField fields k
    rw [ih _ hnot_tl, getField_setField_ne _ hne]

theorem getField_applyFieldStores_congr {f1 f2 : List Val}
    (hlen : f1.length = f2.length)
    (stores : List (FieldIdx × Val)) {k : FieldIdx} (hlt : k < f1.length)
    (hcov : (∃ v, (k, v) ∈ stores) ∨ getField f1 k = getField f2 k) :
    getField (applyFieldStores f1 stores) k = getField (applyFieldStores f2 stores) k := by
  induction stores generalizing f1 f2 with
  | nil =>
    rcases hcov with ⟨v, hm⟩ | heq
    · cases hm
    · exact heq
  | cons p tl ih =>
    rcases p with ⟨j, val⟩
    simp only [applyFieldStores, List.foldl_cons]
    apply ih (by rw [setField_length, setField_length, hlen]) (by rw [setField_length]; exact hlt)
    by_cases hjk : j = k
    · subst hjk
      right
      rw [getField_setField_eq hlt, getField_setField_eq (hlen ▸ hlt)]
    · rcases hcov with ⟨v, hm⟩ | heq
      · cases hm with
        | head => exact absurd rfl hjk
        | tail _ hm' => exact Or.inl ⟨v, hm'⟩
      · right
        rw [getField_setField_ne _ hjk, getField_setField_ne _ hjk, heq]

/-- **Core Field-Initialization Equivalence Theorem**:
    Given ANY old box payload `oldFields` of matching word count `n`, zeroing unwritten
    slots (`zeroUnwritten oldFields wm`) followed by applying `stores` that cover `wm`
    produces the **exact same field payload** as fresh `zeroFields n` followed by `stores`! -/
theorem zeroUnwritten_then_stores_eq_fresh {oldFields : List Val} {n : Nat}
    (hlen : oldFields.length = n) (wm : BitMask) (stores : List (FieldIdx × Val))
    (hcov : CoversWrittenMask stores wm n) :
    applyFieldStores (zeroUnwritten oldFields wm) stores =
      applyFieldStores (zeroFields n) stores := by
  apply list_eq_of_getField
  · rw [applyFieldStores_length, applyFieldStores_length, zeroUnwritten_length, zeroFields_length, hlen]
  · intro k hk
    rw [applyFieldStores_length, zeroUnwritten_length, hlen] at hk
    apply getField_applyFieldStores_congr
    · rw [zeroUnwritten_length, zeroFields_length, hlen]
    · rw [zeroUnwritten_length, hlen]; exact hk
    · by_cases hbt : bitTest wm k = true
      · exact Or.inl (hcov k hk hbt)
      · right
        have hfalse : bitTest wm k = false := by
          cases h : bitTest wm k <;> simp_all
        rw [getField_zeroUnwritten_unwritten (hlen ▸ hk) hfalse, getField_zeroFields hk]

/-- **Core Field-Initialization Safety Theorem**:
    If `stores` writes only initialized values and covers `wm`, then after
    `zeroUnwritten oldFields wm` + `stores`, EVERY slot `< n` is initialized —
    even if `oldFields` originally contained `.uninit` in written slots! -/
theorem allFieldsInit_zeroUnwritten_then_stores {oldFields : List Val} {n : Nat}
    (hlen : oldFields.length = n) (wm : BitMask) (stores : List (FieldIdx × Val))
    (hcov : CoversWrittenMask stores wm n) (hsinit : StoresInit stores) :
    allFieldsInit (applyFieldStores (zeroUnwritten oldFields wm) stores) = true := by
  rw [zeroUnwritten_then_stores_eq_fresh hlen wm stores hcov]
  have hbase : allFieldsInit (zeroFields n) = true := allFieldsInit_zeroFields n
  clear hlen hcov oldFields wm
  generalize hf : zeroFields n = fs at hbase
  clear hf
  induction stores generalizing fs with
  | nil => exact hbase
  | cons p tl ih =>
    rcases p with ⟨j, val⟩
    simp only [applyFieldStores, List.foldl_cons]
    apply ih
    · intro q hq; exact hsinit q (List.Mem.tail _ hq)
    · exact allFieldsInit_setField hbase j (hsinit (j, val) (List.Mem.head _))

/-! ============================================================================
    Part 3: Low-ZIR Instructions, Operational Semantics, and Heap Invariants
    ============================================================================ -/

/-- Execution state of the Perceus Low-ZIR box machine:
    - `heap`: live box heap.
    - `env`: SSA virtual register file.
    - `faults`: count of memory-safety or field-init violations (`0` = completely safe).
    - `allocOps`: total heap box allocations performed.
    - `freeOps`: total heap box deallocations performed.
    - `reuseOps`: total in-place FIP box reuses performed. -/
structure MachineState where
  heap     : Heap
  env      : RegEnv
  faults   : Nat
  allocOps : Nat
  freeOps  : Nat
  reuseOps : Nat
  deriving DecidableEq, Repr

/-- Clean initial machine state with empty heap (`liveCount == 0`) and zero faults. -/
def MachineState.init : MachineState :=
  { heap     := Heap.empty
    env      := RegEnv.empty
    faults   := 0
    allocOps := 0
    freeOps  := 0
    reuseOps := 0 }

/-- Structurally recursive child-slot traversal parameterized by `dropAddr`.
    Using pure structural recursion (no well-founded `where` mutual fixpoint) ensures
    both kernel `decide` reduction and clean induction proofs. -/
def dropChildrenWith (dropAddr : Heap → Addr → Heap × Nat × Nat) :
    Heap → List Val → BitMask → BitMask → Nat → Heap × Nat × Nat
  | h, [], _, _, _ => (h, 0, 0)
  | h, v :: tl, pm, sm, idx =>
    let (h1, f1, fr1) :=
      if isActiveRcSlot pm sm idx then
        match v with
        | .ptr c   => dropAddr h c
        | .nullPtr => (h, 0, 0)
        | .int _   => (h, 0, 0)
        | .uninit  => (h, 1, 0)
      else
        (h, 0, 0)
    let (h2, f2, fr2) := dropChildrenWith dropAddr h1 tl pm sm (idx + 1)
    (h2, f1 + f2, fr1 + fr2)

def rcDropAddrAux : Nat → Heap → Addr → Heap × Nat × Nat
  | 0, h, _ => (h, 1, 0) -- fuel exhausted => conservative fault
  | fuel + 1, h, a =>
    match h.lookup a with
    | none => (h, 1, 0) -- use-after-free / double-free fault
    | some box =>
      if box.rc == 0 then
        (h, 1, 0) -- corrupted zero-RC box fault
      else if box.rc > 1 then
        (h.set a { box with rc := box.rc - 1 }, 0, 0)
      else
        -- `box.rc == 1`: drop active RC children, then free `a`
        let hRemoved := h.remove a
        let (hAfterChildren, childFaults, childFrees) :=
          dropChildrenWith (rcDropAddrAux fuel) hRemoved box.fields box.ptrMask 0 0
        (hAfterChildren, childFaults, childFrees + 1)

/-- Fuel-bounded child-slot drop wrapper (structurally recursive in both `fuel` and `fields`). -/
def rcDropAddrAux.dropChildrenAux (fuel : Nat) (h : Heap) (fields : List Val)
    (pm sm idx : Nat) : Heap × Nat × Nat :=
  dropChildrenWith (rcDropAddrAux fuel) h fields pm sm idx

/-- Default recursion fuel sufficient for any finite heap (strictly larger than `h.objs.length`). -/
def dropFuel (h : Heap) : Nat :=
  h.objs.length + 1

/-- Drops all active RC child fields of a box (`ptrMask \ stolenMask`) without freeing
    the outer box itself. Used by both `rcDrop` (followed by free) and `fipReuse`
    (followed by in-place reuse). -/
def dropBoxChildren (h : Heap) (fields : List Val) (ptrMask stolenMask : BitMask) :
    Heap × Nat × Nat :=
  rcDropAddrAux.dropChildrenAux (dropFuel h) h fields ptrMask stolenMask 0

/-- Low-ZIR instructions modeling Perceus box allocation, field access, RC dup/drop,
    in-place FIP box reuse (dynamic `rc == 1` branch and static-unique), and `@cryptosafe` wipe. -/
inductive Instr where
  | constInt       (dst : VReg) (imm : Int)
  | constNull      (dst : VReg)
  | arith          (dst : VReg) (op : ArithOp) (lhs rhs : VReg)
  | boxAlloc       (dst : VReg) (nwords : Nat) (ptrMask : BitMask)
  | boxLoad        (dst : VReg) (base : VReg) (slot : FieldIdx)
  | boxStore       (base : VReg) (slot : FieldIdx) (val : VReg)
  | rcDup          (base : VReg)
  | rcDrop         (base : VReg) (stolenMask : BitMask)
  | fipReuse       (dst : VReg) (base : VReg) (nwords : Nat) (newPtrMask : BitMask)
                   (stolenMask : BitMask) (writtenMask : BitMask)
  | fipStaticReuse (dst : VReg) (base : VReg) (nwords : Nat) (newPtrMask : BitMask)
                   (stolenMask : BitMask) (writtenMask : BitMask)
  | cryptoWipe     (base : VReg)
  deriving DecidableEq, Repr

/-- Executes a single Low-ZIR instruction on `st`. -/
def execInstr (st : MachineState) (ins : Instr) : MachineState :=
  match ins with
  | .constInt dst imm =>
    { st with env := st.env.set dst (.int imm) }
  | .constNull dst =>
    { st with env := st.env.set dst .nullPtr }
  | .arith dst op lhs rhs =>
    match st.env.get lhs, st.env.get rhs with
    | .int a, .int b =>
      { st with env := st.env.set dst (.int (evalArith op a b)) }
    | _, _ =>
      { st with faults := st.faults + 1 }
  | .boxAlloc dst nw pm =>
    if 1 ≤ nw && nw ≤ maxBoxWords then
      let box : BoxObj := { rc := 1, nwords := nw, ptrMask := pm, fields := zeroFields nw }
      let (a, h') := st.heap.alloc box
      { st with
        heap := h'
        env := st.env.set dst (.ptr a)
        allocOps := st.allocOps + 1 }
    else
      { st with faults := st.faults + 1 }
  | .boxLoad dst base slot =>
    match st.env.get base with
    | .ptr a =>
      match st.heap.lookup a with
      | some box =>
        if slot < box.nwords then
          let v := getField box.fields slot
          if v.isInit then
            { st with env := st.env.set dst v }
          else
            { st with faults := st.faults + 1 }
        else
          { st with faults := st.faults + 1 }
      | none =>
        { st with faults := st.faults + 1 }
    | _ =>
      { st with faults := st.faults + 1 }
  | .boxStore base slot valReg =>
    let v := st.env.get valReg
    if !v.isInit then
      { st with faults := st.faults + 1 }
    else
      match st.env.get base with
      | .ptr a =>
        match st.heap.lookup a with
        | some box =>
          if slot < box.nwords then
            let box' := { box with fields := setField box.fields slot v }
            { st with heap := st.heap.set a box' }
          else
            { st with faults := st.faults + 1 }
        | none =>
          { st with faults := st.faults + 1 }
      | _ =>
        { st with faults := st.faults + 1 }
  | .rcDup base =>
    match st.env.get base with
    | .nullPtr => st
    | .int _   => st
    | .ptr a   =>
      match st.heap.lookup a with
      | some box =>
        if box.rc > 0 then
          { st with heap := st.heap.set a { box with rc := box.rc + 1 } }
        else
          { st with faults := st.faults + 1 }
      | none =>
        { st with faults := st.faults + 1 }
    | .uninit  =>
      { st with faults := st.faults + 1 }
  | .rcDrop base stolenMask =>
    match st.env.get base with
    | .nullPtr => st
    | .int _   => st
    | .ptr a   =>
      match st.heap.lookup a with
      | none =>
        { st with faults := st.faults + 1 }
      | some box =>
        if box.rc == 0 then
          { st with faults := st.faults + 1 }
        else if box.rc > 1 then
          { st with heap := st.heap.set a { box with rc := box.rc - 1 } }
        else
          let hRem := st.heap.remove a
          let (hChild, cf, cfr) :=
            rcDropAddrAux.dropChildrenAux (dropFuel hRem) hRem box.fields box.ptrMask stolenMask 0
          { st with
            heap := hChild
            faults := st.faults + cf
            freeOps := st.freeOps + cfr + 1 }
    | .uninit =>
      { st with faults := st.faults + 1 }
  | .fipReuse dst base nw newPm stolenMask writtenMask =>
    if !(1 ≤ nw && nw ≤ maxBoxWords) then
      { st with faults := st.faults + 1 }
    else
      match st.env.get base with
      | .nullPtr =>
        let box : BoxObj := { rc := 1, nwords := nw, ptrMask := newPm, fields := zeroFields nw }
        let (a, h') := st.heap.alloc box
        { st with
          heap := h'
          env := st.env.set dst (.ptr a)
          allocOps := st.allocOps + 1 }
      | .ptr a =>
        match st.heap.lookup a with
        | none =>
          { st with faults := st.faults + 1 }
        | some box =>
          if box.rc == 0 || box.nwords != nw then
            { st with faults := st.faults + 1 }
          else if box.rc == 1 then
            -- Fast path: drop active RC children, reuse address `a` in-place!
            let hRem := st.heap.remove a
            let (hChild, cf, cfr) :=
              rcDropAddrAux.dropChildrenAux (dropFuel hRem) hRem box.fields box.ptrMask stolenMask 0
            let reusedBox : BoxObj :=
              { rc := 1
                nwords := nw
                ptrMask := newPm
                fields := zeroUnwritten box.fields writtenMask }
            { st with
              heap := hChild.set a reusedBox
              env := st.env.set dst (.ptr a)
              faults := st.faults + cf
              freeOps := st.freeOps + cfr
              reuseOps := st.reuseOps + 1 }
          else
            -- Slow path (`box.rc > 1`): decrement `a`, allocate fresh box
            let hDec := st.heap.set a { box with rc := box.rc - 1 }
            let freshBox : BoxObj := { rc := 1, nwords := nw, ptrMask := newPm, fields := zeroFields nw }
            let (aNew, h') := hDec.alloc freshBox
            { st with
              heap := h'
              env := st.env.set dst (.ptr aNew)
              allocOps := st.allocOps + 1 }
      | _ =>
        { st with faults := st.faults + 1 }
  | .fipStaticReuse dst base nw newPm stolenMask writtenMask =>
    if !(1 ≤ nw && nw ≤ maxBoxWords) then
      { st with faults := st.faults + 1 }
    else
      match st.env.get base with
      | .ptr a =>
        match st.heap.lookup a with
        | none =>
          { st with faults := st.faults + 1 }
        | some box =>
          if box.rc != 1 || box.nwords != nw then
            { st with faults := st.faults + 1 }
          else
            let hRem := st.heap.remove a
            let (hChild, cf, cfr) :=
              rcDropAddrAux.dropChildrenAux (dropFuel hRem) hRem box.fields box.ptrMask stolenMask 0
            let reusedBox : BoxObj :=
              { rc := 1
                nwords := nw
                ptrMask := newPm
                fields := zeroUnwritten box.fields writtenMask }
            { st with
              heap := hChild.set a reusedBox
              env := st.env.set dst (.ptr a)
              faults := st.faults + cf
              freeOps := st.freeOps + cfr
              reuseOps := st.reuseOps + 1 }
      | _ =>
        { st with faults := st.faults + 1 }
  | .cryptoWipe base =>
    match st.env.get base with
    | .ptr a =>
      match st.heap.lookup a with
      | some box =>
        let wiped := { box with fields := zeroFields box.nwords }
        { st with heap := st.heap.set a wiped }
      | none =>
        { st with faults := st.faults + 1 }
    | _ =>
      { st with faults := st.faults + 1 }

/-- Executes a list of Low-ZIR instructions left-to-right. -/
def execProg (st : MachineState) (prog : List Instr) : MachineState :=
  prog.foldl execInstr st

theorem execProg_nil (st : MachineState) : execProg st [] = st := rfl

theorem execProg_cons (st : MachineState) (ins : Instr) (rest : List Instr) :
    execProg st (ins :: rest) = execProg (execInstr st ins) rest := rfl

theorem execProg_append (st : MachineState) (p1 p2 : List Instr) :
    execProg st (p1 ++ p2) = execProg (execProg st p1) p2 := by
  simp [execProg, List.foldl_append]

/-! ### Well-Formedness Invariants -/

/-- Well-formedness of a single heap box object. -/
def BoxWF (b : BoxObj) : Prop :=
  b.rc > 0 ∧ 1 ≤ b.nwords ∧ b.nwords ≤ maxBoxWords ∧
  b.fields.length = b.nwords ∧ allFieldsInit b.fields = true

/-- Well-formedness of a heap:
    1. Distinct address keys (`NoDupKeys`).
    2. Every allocated address is strictly below `nextAddr`.
    3. Every allocated box satisfies `BoxWF` (positive RC, valid word count, all fields initialized). -/
def HeapWF (h : Heap) : Prop :=
  NoDupKeys h.objs ∧
  ∀ a b, h.lookup a = some b → a < h.nextAddr ∧ BoxWF b

/-- Machine memory safety: zero faults and a well-formed heap. -/
def StateSafe (st : MachineState) : Prop :=
  st.faults = 0 ∧ HeapWF st.heap

theorem heapWF_empty : HeapWF Heap.empty := by
  refine ⟨trivial, ?_⟩
  intro a b hlook
  simp [Heap.lookup, Heap.empty, assocLookup] at hlook

theorem stateSafe_init : StateSafe MachineState.init :=
  ⟨rfl, heapWF_empty⟩

/-- When `HeapWF h` holds, every entry in `h.objs` has `rc > 0`, so `h.liveCount = h.objs.length`. -/
theorem liveCount_eq_length_of_wf {h : Heap} (hwf : HeapWF h) :
    h.liveCount = h.objs.length := by
  unfold Heap.liveCount
  rcases hwf with ⟨hnd, hall⟩
  suffices hfilt : h.objs.filter (fun p => p.2.rc > 0) = h.objs by
    rw [hfilt]
  have hmem_pos : ∀ p ∈ h.objs, (decide (p.2.rc > 0)) = true := by
    intro p hp
    rcases p with ⟨a, b⟩
    have hlook := mem_assocLookup_of_noDup hnd hp
    have hrc := (hall a b hlook).2.1
    simp [hrc]
  have hgen : ∀ xs : List (Addr × BoxObj),
      (∀ p ∈ xs, (decide (p.2.rc > 0)) = true) →
      xs.filter (fun p => p.2.rc > 0) = xs := by
    intro xs hpos
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.filter, hpos hd (List.Mem.head _)]
      exact congrArg (List.cons hd) (ih (fun p hp => hpos p (List.Mem.tail _ hp)))
  exact hgen h.objs hmem_pos

theorem lookup_nextAddr_none_of_wf {h : Heap} (hwf : HeapWF h) :
    h.lookup h.nextAddr = none := by
  cases hlook : h.lookup h.nextAddr with
  | none => rfl
  | some b =>
    have hlt := (hwf.2 h.nextAddr b hlook).1
    exact absurd hlt (Nat.lt_irrefl _)

theorem heapWF_set_present {h : Heap} (hwf : HeapWF h) {a : Addr} {old b : BoxObj}
    (hlook : h.lookup a = some old) (hbwf : BoxWF b) :
    HeapWF (h.set a b) := by
  rcases hwf with ⟨hnd, hall⟩
  refine ⟨noDupKeys_set hnd a b, ?_⟩
  intro a' b' hlook'
  by_cases hEq : a = a'
  · subst hEq
    rw [Heap.lookup_set_eq] at hlook'
    injection hlook' with hb
    subst hb
    exact ⟨(hall a old hlook).1, hbwf⟩
  · rw [Heap.lookup_set_ne h hEq] at hlook'
    exact hall a' b' hlook'

theorem heapWF_set_lt {h : Heap} (hwf : HeapWF h) {a : Addr}
    (hlt : a < h.nextAddr) {b : BoxObj} (hbwf : BoxWF b) :
    HeapWF (h.set a b) := by
  rcases hwf with ⟨hnd, hall⟩
  refine ⟨noDupKeys_set hnd a b, ?_⟩
  intro a' b' hlook'
  by_cases hEq : a = a'
  · subst hEq
    rw [Heap.lookup_set_eq] at hlook'
    injection hlook' with hb
    subst hb
    exact ⟨hlt, hbwf⟩
  · rw [Heap.lookup_set_ne h hEq] at hlook'
    exact hall a' b' hlook'

theorem heapWF_remove {h : Heap} (hwf : HeapWF h) (a : Addr) :
    HeapWF (h.remove a) := by
  rcases hwf with ⟨hnd, hall⟩
  refine ⟨noDupKeys_remove hnd a, ?_⟩
  intro a' b' hlook'
  by_cases hEq : a = a'
  · subst hEq
    rw [Heap.lookup_remove_eq] at hlook'
    cases hlook'
  · rw [Heap.lookup_remove_ne h hEq] at hlook'
    exact hall a' b' hlook'

theorem heapWF_alloc {h : Heap} (hwf : HeapWF h) {b : BoxObj} (hbwf : BoxWF b) :
    HeapWF (h.alloc b).2 := by
  rcases hwf with ⟨hnd, hall⟩
  refine ⟨noDupKeys_set hnd h.nextAddr b, ?_⟩
  intro a' b' hlook'
  simp only [Heap.alloc, Heap.lookup] at hlook'
  by_cases hEq : h.nextAddr = a'
  · subst hEq
    rw [assocLookup_set_eq] at hlook'
    injection hlook' with hb
    subst hb
    exact ⟨by simp [Heap.alloc], hbwf⟩
  · rw [assocLookup_set_ne h.objs hEq] at hlook'
    have ⟨hlt, hb'⟩ := hall a' b' hlook'
    exact ⟨Nat.lt_succ_of_lt hlt, hb'⟩

theorem liveCount_set_present {h : Heap} (hwf : HeapWF h) {a : Addr} {old b : BoxObj}
    (hlook : h.lookup a = some old) (hbwf : BoxWF b) :
    (h.set a b).liveCount = h.liveCount := by
  rw [liveCount_eq_length_of_wf (heapWF_set_present hwf hlook hbwf),
      liveCount_eq_length_of_wf hwf]
  exact length_assocSet_of_some hlook b

theorem liveCount_set_absent {h : Heap} (hwf : HeapWF h) {a : Addr}
    (hlt : a < h.nextAddr) (hnone : h.lookup a = none) {b : BoxObj} (hbwf : BoxWF b) :
    (h.set a b).liveCount = h.liveCount + 1 := by
  rw [liveCount_eq_length_of_wf (heapWF_set_lt hwf hlt hbwf),
      liveCount_eq_length_of_wf hwf]
  exact length_assocSet_of_none hnone b

theorem liveCount_remove_present {h : Heap} (hwf : HeapWF h) {a : Addr} {old : BoxObj}
    (hlook : h.lookup a = some old) :
    (h.remove a).liveCount + 1 = h.liveCount := by
  rw [liveCount_eq_length_of_wf (heapWF_remove hwf a),
      liveCount_eq_length_of_wf hwf]
  exact length_assocRemove_of_some hwf.1 hlook

theorem liveCount_alloc {h : Heap} (hwf : HeapWF h) {b : BoxObj} (hbwf : BoxWF b) :
    (h.alloc b).2.liveCount = h.liveCount + 1 := by
  rw [liveCount_eq_length_of_wf (heapWF_alloc hwf hbwf),
      liveCount_eq_length_of_wf hwf]
  exact length_assocSet_of_none (lookup_nextAddr_none_of_wf hwf) b

/-! ============================================================================
    Part 4: Child-Drop Conservation, Address Isomorphism, and Core Drop-then-Alloc
            FIP Box Reuse Soundness (Fast Path, Slow Path, Null, Static-Unique)
    ============================================================================ -/

/-- Combined structural invariant preserved by `rcDropAddrAux` and `dropChildrenAux`:
    1. Output heap satisfies `HeapWF`.
    2. `nextAddr` watermark is strictly preserved.
    3. Domain monotonicity: no previously absent address is created.
    4. Exact live-box conservation: `h'.liveCount + frees = h.liveCount`. -/
def DropInv (h h' : Heap) (frees : Nat) : Prop :=
  HeapWF h' ∧
  h'.nextAddr = h.nextAddr ∧
  (∀ x, h.lookup x = none → h'.lookup x = none) ∧
  h'.liveCount + frees = h.liveCount

theorem dropInv_refl {h : Heap} (hwf : HeapWF h) : DropInv h h 0 :=
  ⟨hwf, rfl, fun _ hx => hx, by omega⟩

theorem dropInv_trans {h0 h1 h2 : Heap} {f1 f2 : Nat}
    (h01 : DropInv h0 h1 f1) (h12 : DropInv h1 h2 f2) :
    DropInv h0 h2 (f1 + f2) := by
  rcases h01 with ⟨_, hna1, hdom1, hlc1⟩
  rcases h12 with ⟨hwf2, hna2, hdom2, hlc2⟩
  refine ⟨hwf2, by rw [hna2, hna1], fun x hx => hdom2 x (hdom1 x hx), by omega⟩

/-- Mutual induction proving `DropInv` for both `rcDropAddrAux` and `dropChildrenAux`. -/
theorem rcDropAddrAux_dropInv (fuel : Nat) :
    (∀ (h : Heap) (a : Addr), HeapWF h →
      let r := rcDropAddrAux fuel h a
      DropInv h r.1 r.2.2) ∧
    (∀ (h : Heap) (fields : List Val) (pm sm idx : Nat), HeapWF h →
      let r := rcDropAddrAux.dropChildrenAux fuel h fields pm sm idx
      DropInv h r.1 r.2.2) := by
  induction fuel with
  | zero =>
    constructor
    · intro h a hwf
      simp only [rcDropAddrAux]
      exact dropInv_refl hwf
    · intro h fields pm sm idx hwf
      induction fields generalizing h idx with
      | nil =>
        simp only [rcDropAddrAux.dropChildrenAux, dropChildrenWith]
        exact dropInv_refl hwf
      | cons v tl ih =>
        simp only [rcDropAddrAux.dropChildrenAux, dropChildrenWith]
        have hstep1 :
            DropInv h
              (if isActiveRcSlot pm sm idx then
                match v with
                | .ptr c => rcDropAddrAux 0 h c
                | .nullPtr => (h, 0, 0)
                | .int _ => (h, 0, 0)
                | .uninit => (h, 1, 0)
              else (h, 0, 0)).1
              (if isActiveRcSlot pm sm idx then
                match v with
                | .ptr c => rcDropAddrAux 0 h c
                | .nullPtr => (h, 0, 0)
                | .int _ => (h, 0, 0)
                | .uninit => (h, 1, 0)
              else (h, 0, 0)).2.2 := by
          cases isActiveRcSlot pm sm idx
          · exact dropInv_refl hwf
          · cases v <;> simp only [ite_true, rcDropAddrAux] <;> exact dropInv_refl hwf
        have hstep2 := ih _ (idx + 1) hstep1.1
        exact dropInv_trans hstep1 hstep2
  | succ f ih =>
    rcases ih with ⟨ihAddr, ihKids⟩
    have hAddrSucc : ∀ (h : Heap) (a : Addr), HeapWF h →
        let r := rcDropAddrAux (f + 1) h a
        DropInv h r.1 r.2.2 := by
      intro h a hwf
      simp only [rcDropAddrAux]
      cases hlook : h.lookup a with
      | none => exact dropInv_refl hwf
      | some box =>
        by_cases hrc0 : box.rc == 0
        · simp [hrc0]
          exact dropInv_refl hwf
        · by_cases hrc1 : box.rc > 1
          · simp [hrc0, hrc1]
            have hbwf := (hwf.2 a box hlook).2
            have hbwf' : BoxWF { box with rc := box.rc - 1 } :=
              ⟨by dsimp; omega, hbwf.2.1, hbwf.2.2.1, hbwf.2.2.2.1, hbwf.2.2.2.2⟩
            refine ⟨heapWF_set_present hwf hlook hbwf', rfl, ?_, ?_⟩
            · intro x hx
              by_cases hxa : a = x
              · subst hxa; rw [hlook] at hx; cases hx
              · rw [Heap.lookup_set_ne h hxa]; exact hx
            · rw [liveCount_set_present hwf hlook hbwf']; omega
          · simp [hrc0, hrc1]
            have hremWF : HeapWF (h.remove a) := heapWF_remove hwf a
            have hremInv : DropInv h (h.remove a) 1 := by
              refine ⟨hremWF, rfl, ?_, liveCount_remove_present hwf hlook⟩
              intro x hx
              by_cases hxa : a = x
              · subst hxa; exact Heap.lookup_remove_eq h a
              · rw [Heap.lookup_remove_ne h hxa]; exact hx
            have hkids := ihKids (h.remove a) box.fields box.ptrMask 0 0 hremWF
            change DropInv h (rcDropAddrAux.dropChildrenAux f (h.remove a) box.fields box.ptrMask 0 0).1 ((rcDropAddrAux.dropChildrenAux f (h.remove a) box.fields box.ptrMask 0 0).2.2 + 1)
            have hcomb := dropInv_trans hremInv hkids
            rcases hcomb with ⟨hwf2, hna2, hdom2, hlc2⟩
            exact ⟨hwf2, hna2, hdom2, by rw [Nat.add_comm _ 1]; exact hlc2⟩
    refine ⟨hAddrSucc, ?_⟩
    intro h fields pm sm idx hwf
    induction fields generalizing h idx with
    | nil =>
      simp only [rcDropAddrAux.dropChildrenAux, dropChildrenWith]
      exact dropInv_refl hwf
    | cons v tl ihFields =>
      simp only [rcDropAddrAux.dropChildrenAux, dropChildrenWith]
      have hstep1 :
          DropInv h
            (if isActiveRcSlot pm sm idx then
              match v with
              | .ptr c => rcDropAddrAux (f + 1) h c
              | .nullPtr => (h, 0, 0)
              | .int _ => (h, 0, 0)
              | .uninit => (h, 1, 0)
            else (h, 0, 0)).1
            (if isActiveRcSlot pm sm idx then
              match v with
              | .ptr c => rcDropAddrAux (f + 1) h c
              | .nullPtr => (h, 0, 0)
              | .int _ => (h, 0, 0)
              | .uninit => (h, 1, 0)
            else (h, 0, 0)).2.2 := by
        cases isActiveRcSlot pm sm idx
        · exact dropInv_refl hwf
        · cases v with
          | ptr c => exact hAddrSucc h c hwf
          | nullPtr => exact dropInv_refl hwf
          | int _ => exact dropInv_refl hwf
          | uninit => exact dropInv_refl hwf
      have hstep2 := ihFields _ (idx + 1) hstep1.1
      exact dropInv_trans hstep1 hstep2

theorem dropChildrenAux_dropInv (fuel : Nat) {h : Heap} (hwf : HeapWF h)
    (fields : List Val) (pm sm idx : Nat) :
    let r := rcDropAddrAux.dropChildrenAux fuel h fields pm sm idx
    DropInv h r.1 r.2.2 :=
  (rcDropAddrAux_dropInv fuel).2 h fields pm sm idx hwf

/-- Address transposition swapping `a1 ↔ a2` and fixing every other address. -/
def swapAddr (a1 a2 x : Addr) : Addr :=
  if x == a1 then a2 else if x == a2 then a1 else x

theorem swapAddr_left (a1 a2 : Addr) : swapAddr a1 a2 a1 = a2 := by
  simp [swapAddr]

theorem swapAddr_right (a1 a2 : Addr) : swapAddr a1 a2 a2 = a1 := by
  unfold swapAddr
  by_cases h : a2 = a1
  · subst h; simp
  · simp [h]

theorem swapAddr_other {a1 a2 x : Addr} (h1 : x ≠ a1) (h2 : x ≠ a2) :
    swapAddr a1 a2 x = x := by
  simp [swapAddr, h1, h2]

theorem swapAddr_involutive (a1 a2 x : Addr) :
    swapAddr a1 a2 (swapAddr a1 a2 x) = x := by
  by_cases h1 : x = a1
  · subst h1; rw [swapAddr_left, swapAddr_right]
  · by_cases h2 : x = a2
    · subst h2; rw [swapAddr_right, swapAddr_left]
    · rw [swapAddr_other h1 h2, swapAddr_other h1 h2]

/-- Renames addresses inside a `Val` using a bijection `f`. -/
def renVal (f : Addr → Addr) : Val → Val
  | .ptr a   => .ptr (f a)
  | .int z   => .int z
  | .nullPtr => .nullPtr
  | .uninit  => .uninit

/-- Renames addresses inside a `BoxObj` payload using `f`. -/
def renBox (f : Addr → Addr) (b : BoxObj) : BoxObj :=
  { b with fields := b.fields.map (renVal f) }

/-- Helper: executing a sequence of `boxStore` instructions on a target register `dst`
    whose address is `a` updates only box `a`'s fields via `applyFieldStores` and
    incurs zero faults when all stored values are initialized and slots are in-bounds. -/
def mkStoreProg (dst : VReg) (stores : List (FieldIdx × VReg)) : List Instr :=
  stores.map (fun p => .boxStore dst p.1 p.2)

/-- Resolves register-based store list against a register environment. -/
def resolveStores (env : RegEnv) (stores : List (FieldIdx × VReg)) : List (FieldIdx × Val) :=
  stores.map (fun p => (p.1, env.get p.2))

/-- Executing `mkStoreProg dst stores` on a valid box at `env.get dst = .ptr a`
    updates ONLY box `a`'s fields via `applyFieldStores`, leaving `env`, `faults`,
    `allocOps`, `freeOps`, `reuseOps`, and `liveCount` untouched. -/
theorem execProg_mkStoreProg (st : MachineState) (dst : VReg) (a : Addr) (box : BoxObj)
    (stores : List (FieldIdx × VReg))
    (hget : st.env.get dst = .ptr a)
    (hlook : st.heap.lookup a = some box)
    (hinb : ∀ p ∈ stores, p.1 < box.nwords)
    (hinit : ∀ p ∈ stores, (st.env.get p.2).isInit = true) :
    execProg st (mkStoreProg dst stores) =
      { st with
        heap := st.heap.set a { box with fields := applyFieldStores box.fields (resolveStores st.env stores) } } := by
  induction stores generalizing st box with
  | nil =>
    simp only [mkStoreProg, resolveStores, List.map_nil, execProg_nil, applyFieldStores, List.foldl_nil]
    have hset_id : st.heap.set a box = st.heap := by
      cases st with
      | mk heap env faults allocOps freeOps reuseOps =>
        cases heap with
        | mk objs nextAddr =>
          simp only [Heap.set, Heap.lookup] at hlook ⊢
          congr 1
          clear hget hinb hinit
          induction objs with
          | nil => simp [assocLookup] at hlook
          | cons hd tl ih =>
            rcases hd with ⟨k, v⟩
            by_cases hka : k = a
            · subst hka
              simp [assocLookup] at hlook
              subst hlook
              simp [assocSet]
            · simp [assocLookup, hka] at hlook
              simp [assocSet, hka, ih hlook]
    rw [hset_id]
  | cons hd tl ih =>
    rcases hd with ⟨sl, vr⟩
    simp only [mkStoreProg, List.map_cons, execProg_cons]
    have hsl : sl < box.nwords := hinb (sl, vr) (List.Mem.head _)
    have hvr : (st.env.get vr).isInit = true := hinit (sl, vr) (List.Mem.head _)
    have hstep : execInstr st (.boxStore dst sl vr) =
        { st with heap := st.heap.set a { box with fields := setField box.fields sl (st.env.get vr) } } := by
      simp [execInstr, hvr, hget, hlook, hsl]
    rw [hstep]
    let box1 : BoxObj := { box with fields := setField box.fields sl (st.env.get vr) }
    have hih := ih
      { st with heap := st.heap.set a box1 }
      box1
      hget
      (Heap.lookup_set_eq st.heap a box1)
      (fun p hp => hinb p (List.Mem.tail _ hp))
      (fun p hp => hinit p (List.Mem.tail _ hp))
    change execProg { st with heap := st.heap.set a box1 } (mkStoreProg dst tl) = _
    rw [hih]
    simp only [resolveStores, List.map_cons]
    have hset_idem : (st.heap.set a box1).set a
        { box1 with fields := applyFieldStores box1.fields (tl.map (fun p => (p.1, st.env.get p.2))) } =
        st.heap.set a
          { box with fields := applyFieldStores box.fields ((sl, st.env.get vr) :: tl.map (fun p => (p.1, st.env.get p.2))) } := by
      have hfields : applyFieldStores box1.fields (tl.map (fun p => (p.1, st.env.get p.2))) =
          applyFieldStores box.fields ((sl, st.env.get vr) :: tl.map (fun p => (p.1, st.env.get p.2))) := rfl
      rw [hfields]
      cases st.heap with
      | mk objs nextAddr =>
        simp only [Heap.set]
        congr 1
        clear hget hlook hinb hinit hstep hih hfields
        induction objs with
        | nil => simp [assocSet, box1]
        | cons p rest ih2 =>
          rcases p with ⟨k, v⟩
          by_cases hka : k = a
          · subst hka; simp [assocSet, box1]
          · simp [assocSet, hka, ih2]
    exact congrArg (fun h' => { st with heap := h' }) hset_idem

/-! ### Core Drop-then-Alloc Reuse Soundness Theorems -/

/-- **Theorem 4.1 (Unique Fast-Path Memory Safety & Zero-Allocation)**:
    When `base` points to a uniquely owned (`rc == 1`) box of matching word count `nw`
    (`1 ≤ nw ≤ maxBoxWords`), `fipReuse` preserves `HeapWF`, reuses address `a` in-place
    with `rc == 1`, `nwords == nw`, `ptrMask == newPm`, all fields initialized,
    zero new heap allocations (`allocOps` unchanged), and increments `reuseOps` by `1`. -/
theorem fip_reuse_fast_path_wf
    {st : MachineState} (hwf : HeapWF st.heap)
    {dst base : VReg} {a : Addr} {box : BoxObj}
    {nw : Nat} {newPm sm wm : BitMask}
    (hget : st.env.get base = .ptr a)
    (hlook : st.heap.lookup a = some box)
    (hrc1 : box.rc = 1)
    (hnw_eq : box.nwords = nw)
    (hnw_lo : 1 ≤ nw) (hnw_hi : nw ≤ maxBoxWords) :
    let st' := execInstr st (.fipReuse dst base nw newPm sm wm)
    let hRem := st.heap.remove a
    let rKids := rcDropAddrAux.dropChildrenAux (dropFuel hRem) hRem box.fields box.ptrMask sm 0
    HeapWF st'.heap ∧
    st'.env.get dst = .ptr a ∧
    st'.heap.lookup a = some { rc := 1, nwords := nw, ptrMask := newPm,
                               fields := zeroUnwritten box.fields wm } ∧
    st'.allocOps = st.allocOps ∧
    st'.reuseOps = st.reuseOps + 1 ∧
    st'.faults = st.faults + rKids.2.1 := by
  have hbwf := (hwf.2 a box hlook).2
  have ha_lt : a < st.heap.nextAddr := (hwf.2 a box hlook).1
  have hremWF : HeapWF (st.heap.remove a) := heapWF_remove hwf a
  have hkidsInv := dropChildrenAux_dropInv (dropFuel (st.heap.remove a)) hremWF box.fields box.ptrMask sm 0
  rcases hkidsInv with ⟨hkWF, hkNa, _, _⟩
  have hreusedWF : BoxWF { rc := 1, nwords := nw, ptrMask := newPm,
                           fields := zeroUnwritten box.fields wm } := by
    refine ⟨by dsimp; omega, hnw_lo, hnw_hi, ?_, ?_⟩
    · rw [zeroUnwritten_length, hbwf.2.2.2.1, hnw_eq]
    · exact allFieldsInit_zeroUnwritten hbwf.2.2.2.2 wm
  have hvalid : (1 ≤ nw && nw ≤ maxBoxWords) = true := by
    simp [hnw_lo, hnw_hi]
  have hst' : execInstr st (.fipReuse dst base nw newPm sm wm) =
      let hRem := st.heap.remove a
      let rKids := rcDropAddrAux.dropChildrenAux (dropFuel hRem) hRem box.fields box.ptrMask sm 0
      { st with
        heap := rKids.1.set a { rc := 1, nwords := nw, ptrMask := newPm,
                                fields := zeroUnwritten box.fields wm }
        env := st.env.set dst (.ptr a)
        faults := st.faults + rKids.2.1
        freeOps := st.freeOps + rKids.2.2
        reuseOps := st.reuseOps + 1 } := by
    simp [execInstr, hvalid, hget, hlook, hrc1, hnw_eq]
  rw [hst']
  refine ⟨heapWF_set_lt hkWF (by rw [hkNa]; exact ha_lt) hreusedWF,
          RegEnv.get_set_eq st.env dst (.ptr a),
          Heap.lookup_set_eq _ a _,
          rfl, rfl, rfl⟩

/-- **Theorem 4.2 (Unique Fast-Path Exact `liveCount`, Safety, and Non-Target Heap Equivalence)**:
    On the `rc == 1` fast path with matching word count, comparing:
      - `stOrig  := execProg st [.rcDrop base sm, .boxAlloc dst nw newPm]`
      - `stReuse := execInstr st (.fipReuse dst base nw newPm sm wm)`
    proves:
      1. `stReuse.heap.liveCount = stOrig.heap.liveCount` (exact `live` conservation!),
      2. `stReuse.faults = stOrig.faults` (exact memory safety equivalence!),
      3. `stReuse.allocOps + 1 = stOrig.allocOps` (saves 1 heap allocation),
      4. `stReuse.freeOps + 1 = stOrig.freeOps` (saves 1 heap free),
      5. For every other address `x ≠ a` and `x ≠ st.heap.nextAddr`,
         `stReuse.heap.lookup x = stOrig.heap.lookup x` (all other live objects untouched!). -/
theorem fip_reuse_fast_path_equiv_orig
    {st : MachineState} (hwf : HeapWF st.heap)
    {dst base : VReg} {a : Addr} {box : BoxObj}
    {nw : Nat} {newPm sm wm : BitMask}
    (hget : st.env.get base = .ptr a)
    (hlook : st.heap.lookup a = some box)
    (hrc1 : box.rc = 1)
    (hnw_eq : box.nwords = nw)
    (hnw_lo : 1 ≤ nw) (hnw_hi : nw ≤ maxBoxWords) :
    let stOrig  := execProg st [.rcDrop base sm, .boxAlloc dst nw newPm]
    let stReuse := execInstr st (.fipReuse dst base nw newPm sm wm)
    stReuse.heap.liveCount = stOrig.heap.liveCount ∧
    stReuse.faults = stOrig.faults ∧
    stReuse.allocOps + 1 = stOrig.allocOps ∧
    stReuse.freeOps + 1 = stOrig.freeOps ∧
    (∀ x, x ≠ a → x ≠ st.heap.nextAddr → stReuse.heap.lookup x = stOrig.heap.lookup x) := by
  have hbwf := (hwf.2 a box hlook).2
  have ha_lt : a < st.heap.nextAddr := (hwf.2 a box hlook).1
  have hremWF : HeapWF (st.heap.remove a) := heapWF_remove hwf a
  have hkidsInv := dropChildrenAux_dropInv (dropFuel (st.heap.remove a)) hremWF box.fields box.ptrMask sm 0
  rcases hkidsInv with ⟨hkWF, hkNa, hkDom, hkLc⟩
  have hvalid : (1 ≤ nw && nw ≤ maxBoxWords) = true := by
    simp [hnw_lo, hnw_hi]
  have hreusedWF : BoxWF { rc := 1, nwords := nw, ptrMask := newPm,
                           fields := zeroUnwritten box.fields wm } := by
    refine ⟨by dsimp; omega, hnw_lo, hnw_hi, ?_, ?_⟩
    · rw [zeroUnwritten_length, hbwf.2.2.2.1, hnw_eq]
    · exact allFieldsInit_zeroUnwritten hbwf.2.2.2.2 wm
  have hfreshWF : BoxWF { rc := 1, nwords := nw, ptrMask := newPm,
                          fields := zeroFields nw } :=
    ⟨by dsimp; omega, hnw_lo, hnw_hi, zeroFields_length nw, allFieldsInit_zeroFields nw⟩
  have ha_absent : (rcDropAddrAux.dropChildrenAux (dropFuel (st.heap.remove a))
      (st.heap.remove a) box.fields box.ptrMask sm 0).1.lookup a = none :=
    hkDom a (Heap.lookup_remove_eq st.heap a)
  have hOrig : execProg st [.rcDrop base sm, .boxAlloc dst nw newPm] =
      let hRem := st.heap.remove a
      let rKids := rcDropAddrAux.dropChildrenAux (dropFuel hRem) hRem box.fields box.ptrMask sm 0
      let freshBox : BoxObj := { rc := 1, nwords := nw, ptrMask := newPm, fields := zeroFields nw }
      let (aNew, hAlloc) := rKids.1.alloc freshBox
      { st with
        heap := hAlloc
        env := st.env.set dst (.ptr aNew)
        faults := st.faults + rKids.2.1
        allocOps := st.allocOps + 1
        freeOps := st.freeOps + rKids.2.2 + 1 } := by
    simp [execProg, execInstr, hget, hlook, hrc1, hvalid]
  have hReuse : execInstr st (.fipReuse dst base nw newPm sm wm) =
      let hRem := st.heap.remove a
      let rKids := rcDropAddrAux.dropChildrenAux (dropFuel hRem) hRem box.fields box.ptrMask sm 0
      let reusedBox : BoxObj := { rc := 1, nwords := nw, ptrMask := newPm,
                                  fields := zeroUnwritten box.fields wm }
      { st with
        heap := rKids.1.set a reusedBox
        env := st.env.set dst (.ptr a)
        faults := st.faults + rKids.2.1
        freeOps := st.freeOps + rKids.2.2
        reuseOps := st.reuseOps + 1 } := by
    simp [execInstr, hvalid, hget, hlook, hrc1, hnw_eq]
  rw [hOrig, hReuse]
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · -- liveCount equality: both add 1 to rKids.1.liveCount!
    dsimp only
    rw [liveCount_set_absent hkWF (by rw [hkNa]; exact ha_lt) ha_absent hreusedWF]
    rw [liveCount_alloc hkWF hfreshWF]
  · -- all other live addresses x ≠ a, x ≠ nextAddr match verbatim!
    intro x hxa hxna
    dsimp only [Heap.alloc, Heap.lookup, Heap.set]
    rw [assocLookup_set_ne _ (Ne.symm hxa)]
    have hna_eq : (rcDropAddrAux.dropChildrenAux (dropFuel (st.heap.remove a))
        (st.heap.remove a) box.fields box.ptrMask sm 0).1.nextAddr = st.heap.nextAddr := hkNa
    rw [hna_eq, assocLookup_set_ne _ (Ne.symm hxna)]

/-- **Theorem 4.3 (Unique Fast-Path Field Initialization & Value Equivalence After Stores)**:
    When `fipReuse` (with `writtenMask = wm`) vs `rcDrop ; boxAlloc` is followed by
    a sequence of `boxStore` instructions `mkStoreProg dst stores` covering `wm`
    with initialized values (and in-bounds slots `< nw`):
      1. Both final states have identical `liveCount`, `faults`, and `HeapWF`,
      2. The reused box at `a` has `allFieldsInit = true`,
      3. The reused box's `fields` list at `a` is **bit-for-bit equal** to the freshly
         allocated box's `fields` list at `st.heap.nextAddr`! -/
theorem fip_reuse_fast_path_field_init_equiv
    {st : MachineState} (hwf : HeapWF st.heap)
    {dst base : VReg} {a : Addr} {box : BoxObj}
    {nw : Nat} {newPm sm wm : BitMask}
    {stores : List (FieldIdx × VReg)}
    (hget : st.env.get base = .ptr a)
    (hlook : st.heap.lookup a = some box)
    (hrc1 : box.rc = 1)
    (hnw_eq : box.nwords = nw)
    (hnw_lo : 1 ≤ nw) (hnw_hi : nw ≤ maxBoxWords)
    (hno_dst_val : ∀ p ∈ stores, p.2 ≠ dst)
    (hinb : ∀ p ∈ stores, p.1 < nw)
    (hinit : ∀ p ∈ stores, (st.env.get p.2).isInit = true)
    (hcov : CoversWrittenMask (resolveStores st.env stores) wm nw) :
    let stOrig  := execProg st ([.rcDrop base sm, .boxAlloc dst nw newPm] ++ mkStoreProg dst stores)
    let stReuse := execProg st (.fipReuse dst base nw newPm sm wm :: mkStoreProg dst stores)
    ∃ (bOrig bReuse : BoxObj),
      stOrig.heap.lookup st.heap.nextAddr = some bOrig ∧
      stReuse.heap.lookup a = some bReuse ∧
      allFieldsInit bReuse.fields = true ∧
      bReuse = bOrig ∧
      stReuse.heap.liveCount = stOrig.heap.liveCount ∧
      stReuse.faults = stOrig.faults := by
  have hbwf := (hwf.2 a box hlook).2
  have ha_lt : a < st.heap.nextAddr := (hwf.2 a box hlook).1
  have hremWF : HeapWF (st.heap.remove a) := heapWF_remove hwf a
  have hkidsInv := dropChildrenAux_dropInv (dropFuel (st.heap.remove a)) hremWF box.fields box.ptrMask sm 0
  rcases hkidsInv with ⟨hkWF, hkNa, hkDom, _⟩
  have hvalid : (1 ≤ nw && nw ≤ maxBoxWords) = true := by simp [hnw_lo, hnw_hi]
  let hRem := st.heap.remove a
  let rKids := rcDropAddrAux.dropChildrenAux (dropFuel hRem) hRem box.fields box.ptrMask sm 0
  let freshBox : BoxObj := { rc := 1, nwords := nw, ptrMask := newPm, fields := zeroFields nw }
  let reusedBox : BoxObj := { rc := 1, nwords := nw, ptrMask := newPm,
                              fields := zeroUnwritten box.fields wm }
  have hOrigMid : execProg st [.rcDrop base sm, .boxAlloc dst nw newPm] =
      { st with
        heap := (rKids.1.alloc freshBox).2
        env := st.env.set dst (.ptr rKids.1.nextAddr)
        faults := st.faults + rKids.2.1
        allocOps := st.allocOps + 1
        freeOps := st.freeOps + rKids.2.2 + 1 } := by
    simp [execProg, execInstr, hget, hlook, hrc1, hvalid, hRem, rKids, freshBox, Heap.alloc]
  have hReuseMid : execInstr st (.fipReuse dst base nw newPm sm wm) =
      { st with
        heap := rKids.1.set a reusedBox
        env := st.env.set dst (.ptr a)
        faults := st.faults + rKids.2.1
        freeOps := st.freeOps + rKids.2.2
        reuseOps := st.reuseOps + 1 } := by
    simp [execInstr, hvalid, hget, hlook, hrc1, hnw_eq, hRem, rKids, reusedBox]
  have hres_eq_orig : resolveStores (st.env.set dst (.ptr rKids.1.nextAddr)) stores =
      resolveStores st.env stores := by
    unfold resolveStores
    apply List.map_congr_left
    intro p hp
    simp [RegEnv.get_set_ne st.env (Ne.symm (hno_dst_val p hp))]
  have hres_eq_reuse : resolveStores (st.env.set dst (.ptr a)) stores =
      resolveStores st.env stores := by
    unfold resolveStores
    apply List.map_congr_left
    intro p hp
    simp [RegEnv.get_set_ne st.env (Ne.symm (hno_dst_val p hp))]
  have hinit_orig : ∀ p ∈ stores, ((st.env.set dst (.ptr rKids.1.nextAddr)).get p.2).isInit = true := by
    intro p hp
    rw [RegEnv.get_set_ne st.env (Ne.symm (hno_dst_val p hp))]
    exact hinit p hp
  have hinit_reuse : ∀ p ∈ stores, ((st.env.set dst (.ptr a)).get p.2).isInit = true := by
    intro p hp
    rw [RegEnv.get_set_ne st.env (Ne.symm (hno_dst_val p hp))]
    exact hinit p hp
  have hlook_alloc : (rKids.1.alloc freshBox).2.lookup rKids.1.nextAddr = some freshBox := by
    simp [Heap.alloc, Heap.lookup, assocLookup_set_eq]
  have hOrigFinal := execProg_mkStoreProg
    (execProg st [.rcDrop base sm, .boxAlloc dst nw newPm]) dst rKids.1.nextAddr freshBox stores
    (by rw [hOrigMid]; exact RegEnv.get_set_eq _ _ _)
    (by rw [hOrigMid]; exact hlook_alloc)
    hinb
    (by rw [hOrigMid]; exact hinit_orig)
  have hReuseFinal := execProg_mkStoreProg
    (execInstr st (.fipReuse dst base nw newPm sm wm)) dst a reusedBox stores
    (by rw [hReuseMid]; exact RegEnv.get_set_eq _ _ _)
    (by rw [hReuseMid]; exact Heap.lookup_set_eq _ _ _)
    hinb
    (by rw [hReuseMid]; exact hinit_reuse)
  have hfields_eq :
      applyFieldStores reusedBox.fields (resolveStores st.env stores) =
        applyFieldStores freshBox.fields (resolveStores st.env stores) :=
    zeroUnwritten_then_stores_eq_fresh (by rw [hbwf.2.2.2.1, hnw_eq]) wm (resolveStores st.env stores) hcov
  have hsinit_resolved : StoresInit (resolveStores st.env stores) := by
    intro q hq
    simp only [resolveStores, List.mem_map] at hq
    rcases hq with ⟨p, hp, rfl⟩
    exact hinit p hp
  have hall_init : allFieldsInit (applyFieldStores reusedBox.fields (resolveStores st.env stores)) = true :=
    allFieldsInit_zeroUnwritten_then_stores (by rw [hbwf.2.2.2.1, hnw_eq]) wm
      (resolveStores st.env stores) hcov hsinit_resolved
  let bFinal : BoxObj := { rc := 1, nwords := nw, ptrMask := newPm,
                           fields := applyFieldStores freshBox.fields (resolveStores st.env stores) }
  have hbFinalWF : BoxWF bFinal := by
    refine ⟨by dsimp [bFinal]; omega, hnw_lo, hnw_hi, ?_, ?_⟩
    · rw [applyFieldStores_length, zeroFields_length]
    · dsimp only [bFinal]; rw [← hfields_eq]; exact hall_init
  have hfreshWF : BoxWF freshBox :=
    ⟨by dsimp [freshBox]; omega, hnw_lo, hnw_hi, zeroFields_length nw, allFieldsInit_zeroFields nw⟩
  have hreusedWF : BoxWF reusedBox :=
    ⟨by dsimp [reusedBox]; omega, hnw_lo, hnw_hi, by rw [zeroUnwritten_length, hbwf.2.2.2.1, hnw_eq],
     allFieldsInit_zeroUnwritten hbwf.2.2.2.2 wm⟩
  refine ⟨bFinal, bFinal, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · -- lookup st.heap.nextAddr in stOrig
    rw [execProg_append, hOrigFinal, hOrigMid, hres_eq_orig]
    dsimp only
    have hna : rKids.1.nextAddr = st.heap.nextAddr := hkNa
    rw [← hna]
    exact Heap.lookup_set_eq _ _ _
  · -- lookup a in stReuse
    rw [execProg_cons, hReuseFinal, hReuseMid, hres_eq_reuse]
    dsimp only
    rw [hfields_eq]
    exact Heap.lookup_set_eq _ _ _
  · -- allFieldsInit
    dsimp only [bFinal]
    rw [← hfields_eq]
    exact hall_init
  · -- liveCount equality
    rw [execProg_append, hOrigFinal, hOrigMid, hres_eq_orig,
        execProg_cons, hReuseFinal, hReuseMid, hres_eq_reuse]
    dsimp only
    rw [hfields_eq]
    have hwf1 : HeapWF (rKids.1.set a reusedBox) :=
      heapWF_set_lt hkWF (by rw [hkNa]; exact ha_lt) hreusedWF
    have hwf2 : HeapWF (rKids.1.alloc freshBox).2 :=
      heapWF_alloc hkWF hfreshWF
    have ha_abs : rKids.1.lookup a = none := hkDom a (Heap.lookup_remove_eq st.heap a)
    rw [liveCount_set_present hwf1 (Heap.lookup_set_eq _ _ _) hbFinalWF,
        liveCount_set_absent hkWF (by rw [hkNa]; exact ha_lt) ha_abs hreusedWF,
        liveCount_set_present hwf2 hlook_alloc hbFinalWF,
        liveCount_alloc hkWF hfreshWF]
  · -- faults equality
    rw [execProg_append, hOrigFinal, hOrigMid,
        execProg_cons, hReuseFinal, hReuseMid]

/-- **Theorem 4.4 (Shared Slow-Path Exact Structural Equivalence)**:
    When `base` points to a shared box (`box.rc > 1`) of matching word count `nw`,
    `fipReuse` produces the **bit-for-bit identical `MachineState`** as
    `[.rcDrop base sm, .boxAlloc dst nw newPm]`! -/
theorem fip_reuse_slow_path_exact_equiv
    {st : MachineState} {dst base : VReg} {a : Addr} {box : BoxObj}
    {nw : Nat} {newPm sm wm : BitMask}
    (hget : st.env.get base = .ptr a)
    (hlook : st.heap.lookup a = some box)
    (hrc_gt : box.rc > 1)
    (hnw_eq : box.nwords = nw)
    (hnw_lo : 1 ≤ nw) (hnw_hi : nw ≤ maxBoxWords) :
    execInstr st (.fipReuse dst base nw newPm sm wm) =
      execProg st [.rcDrop base sm, .boxAlloc dst nw newPm] := by
  have hvalid : (1 ≤ nw && nw ≤ maxBoxWords) = true := by simp [hnw_lo, hnw_hi]
  have hrc0 : (box.rc == 0) = false := by
    have : box.rc ≠ 0 := by omega
    simp [this]
  have hrc1 : (box.rc == 1) = false := by
    have : box.rc ≠ 1 := by omega
    simp [this]
  simp [execProg, execInstr, hvalid, hget, hlook, hrc0, hrc1, hrc_gt, hnw_eq]

/-- **Theorem 4.5 (Null-Pointer Fallback Exact Structural Equivalence)**:
    When `base` holds `.nullPtr`, `fipReuse` produces the **bit-for-bit identical
    `MachineState`** as `[.rcDrop base sm, .boxAlloc dst nw newPm]`! -/
theorem fip_reuse_null_path_exact_equiv
    {st : MachineState} {dst base : VReg}
    {nw : Nat} {newPm sm wm : BitMask}
    (hget : st.env.get base = .nullPtr)
    (hnw_lo : 1 ≤ nw) (hnw_hi : nw ≤ maxBoxWords) :
    execInstr st (.fipReuse dst base nw newPm sm wm) =
      execProg st [.rcDrop base sm, .boxAlloc dst nw newPm] := by
  have hvalid : (1 ≤ nw && nw ≤ maxBoxWords) = true := by simp [hnw_lo, hnw_hi]
  simp [execProg, execInstr, hvalid, hget]

/-- **Theorem 4.6 (Static-Unique FIP Reuse Equivalence)**:
    When static alias analysis guarantees `box.rc == 1` and `box.nwords == nw`,
    branchless `fipStaticReuse` produces the exact same `MachineState` as `fipReuse`. -/
theorem fip_static_reuse_eq_fip_reuse
    {st : MachineState} {dst base : VReg} {a : Addr} {box : BoxObj}
    {nw : Nat} {newPm sm wm : BitMask}
    (hget : st.env.get base = .ptr a)
    (hlook : st.heap.lookup a = some box)
    (hrc1 : box.rc = 1)
    (hnw_eq : box.nwords = nw)
    (hnw_lo : 1 ≤ nw) (hnw_hi : nw ≤ maxBoxWords) :
    execInstr st (.fipStaticReuse dst base nw newPm sm wm) =
      execInstr st (.fipReuse dst base nw newPm sm wm) := by
  have hvalid : (1 ≤ nw && nw ≤ maxBoxWords) = true := by simp [hnw_lo, hnw_hi]
  simp [execInstr, hvalid, hget, hlook, hrc1, hnw_eq]

/-- **Theorem 4.7 (Unified Drop-then-Alloc Box Reuse Soundness)**:
    Across ALL valid runtime ownership states (`rc == 1`, `rc > 1`, or `.nullPtr`),
    replacing `[.rcDrop base sm, .boxAlloc dst nw newPm]` with
    `[.fipReuse dst base nw newPm sm wm]` preserves `HeapWF`, exact `faults`,
    exact `liveCount`, and never increases `allocOps`. -/
theorem fip_reuse_unified_soundness
    {st : MachineState} (hwf : HeapWF st.heap)
    {dst base : VReg} {nw : Nat} {newPm sm wm : BitMask}
    (hnw_lo : 1 ≤ nw) (hnw_hi : nw ≤ maxBoxWords)
    (hvalid_base :
      st.env.get base = .nullPtr ∨
      ∃ a box, st.env.get base = .ptr a ∧ st.heap.lookup a = some box ∧ box.nwords = nw) :
    let stOrig  := execProg st [.rcDrop base sm, .boxAlloc dst nw newPm]
    let stReuse := execInstr st (.fipReuse dst base nw newPm sm wm)
    HeapWF stReuse.heap ∧
    stReuse.faults = stOrig.faults ∧
    stReuse.heap.liveCount = stOrig.heap.liveCount ∧
    stReuse.allocOps ≤ stOrig.allocOps := by
  rcases hvalid_base with hnull | ⟨a, box, hget, hlook, hnw_eq⟩
  · have heq := fip_reuse_null_path_exact_equiv (st := st) (dst := dst) (base := base)
      (nw := nw) (newPm := newPm) (sm := sm) (wm := wm) hnull hnw_lo hnw_hi
    have hfreshWF : BoxWF { rc := 1, nwords := nw, ptrMask := newPm, fields := zeroFields nw } :=
      ⟨by dsimp; omega, hnw_lo, hnw_hi, zeroFields_length nw, allFieldsInit_zeroFields nw⟩
    have hwf' : HeapWF (execInstr st (.fipReuse dst base nw newPm sm wm)).heap := by
      have hvalid : (1 ≤ nw && nw ≤ maxBoxWords) = true := by simp [hnw_lo, hnw_hi]
      simp only [execInstr, hvalid, hnull]
      exact heapWF_alloc hwf hfreshWF
    rw [heq] at hwf' ⊢
    exact ⟨hwf', rfl, rfl, Nat.le_refl _⟩
  · have hrc_pos : box.rc > 0 := (hwf.2 a box hlook).2.1
    by_cases hrc1 : box.rc = 1
    · have hwf_res := fip_reuse_fast_path_wf (dst := dst) (newPm := newPm) (sm := sm) (wm := wm) hwf hget hlook hrc1 hnw_eq hnw_lo hnw_hi
      have heq_res := fip_reuse_fast_path_equiv_orig (dst := dst) (newPm := newPm) (sm := sm) (wm := wm) hwf hget hlook hrc1 hnw_eq hnw_lo hnw_hi
      exact ⟨hwf_res.1, heq_res.2.1, heq_res.1, by omega⟩
    · have hrc_gt : box.rc > 1 := by omega
      have heq := fip_reuse_slow_path_exact_equiv (st := st) (dst := dst) (base := base)
        (nw := nw) (newPm := newPm) (sm := sm) (wm := wm) hget hlook hrc_gt hnw_eq hnw_lo hnw_hi
      have hbwf := (hwf.2 a box hlook).2
      have hdecWF : HeapWF (st.heap.set a { box with rc := box.rc - 1 }) :=
        heapWF_set_present hwf hlook
          ⟨by dsimp; omega, hbwf.2.1, hbwf.2.2.1, hbwf.2.2.2.1, hbwf.2.2.2.2⟩
      have hfreshWF : BoxWF { rc := 1, nwords := nw, ptrMask := newPm, fields := zeroFields nw } :=
        ⟨by dsimp; omega, hnw_lo, hnw_hi, zeroFields_length nw, allFieldsInit_zeroFields nw⟩
      have hwf' : HeapWF (execInstr st (.fipReuse dst base nw newPm sm wm)).heap := by
        have hvalid : (1 ≤ nw && nw ≤ maxBoxWords) = true := by simp [hnw_lo, hnw_hi]
        have hrc0 : (box.rc == 0) = false := by
          have : box.rc ≠ 0 := by omega
          simp [this]
        have hrc1b : (box.rc == 1) = false := by simp [hrc1]
        simp only [execInstr, hvalid, hget, hlook, hrc0, hrc1b, hnw_eq, bne_self_eq_false,
          Bool.or_self, Bool.not_true, Bool.false_eq_true, ite_false]
        have hdecWF' : HeapWF (st.heap.set a { rc := box.rc - 1, nwords := nw, ptrMask := box.ptrMask, fields := box.fields }) := by
          rw [← hnw_eq]; exact hdecWF
        exact heapWF_alloc hdecWF' hfreshWF
      rw [heq] at hwf' ⊢
      exact ⟨hwf', rfl, rfl, Nat.le_refl _⟩

/-! ============================================================================
    Part 5: Drop-Before-Alloc Hoisting, Safe Mid-Instruction Commutation,
            and Stolen-Slot Zeroing Equivalence
    ============================================================================ -/

/-- Pure scalar instruction predicate mirroring `is_safe_mid_call` in `ir_opt_fip_ext.zed`:
    an instruction is safe to commute across `rcDrop base` when it neither reads/writes
    the heap nor writes `base` (and is never `cryptoWipe`). -/
def isSafeMidInstr (base : VReg) : Instr → Bool
  | .constInt dst _       => dst != base
  | .constNull dst        => dst != base
  | .arith dst _ _ _      => dst != base
  | _                     => false


theorem execInstr_arith (st : MachineState) (dst : VReg) (op : ArithOp) (lhs rhs : VReg) :
    execInstr st (.arith dst op lhs rhs) =
      match st.env.get lhs, st.env.get rhs with
      | .int a, .int b => { st with env := st.env.set dst (.int (evalArith op a b)) }
      | _, _ => { st with faults := st.faults + 1 } := rfl

theorem execInstr_rcDrop_preserves_env (st : MachineState) (base : VReg) (sm : BitMask) :
    (execInstr st (.rcDrop base sm)).env = st.env := by
  simp only [execInstr]
  cases st.env.get base with
  | nullPtr | int _ | uninit => rfl
  | ptr a =>
    dsimp only
    cases st.heap.lookup a with
    | none => rfl
    | some box =>
      dsimp only
      cases (box.rc == 0) with
      | true => rfl
      | false =>
        by_cases h1 : box.rc > 1 <;> simp [h1]

theorem execInstr_rcDrop_set_env (st : MachineState) (base dst : VReg) (v : Val) (sm : BitMask)
    (hne : dst ≠ base) :
    execInstr { st with env := st.env.set dst v } (.rcDrop base sm) =
      { execInstr st (.rcDrop base sm) with env := st.env.set dst v } := by
  have hget : (st.env.set dst v).get base = st.env.get base :=
    RegEnv.get_set_ne st.env hne v
  simp only [execInstr, hget]
  cases st.env.get base with
  | nullPtr | int _ | uninit => rfl
  | ptr a =>
    dsimp only
    cases st.heap.lookup a with
    | none => rfl
    | some box =>
      dsimp only
      cases (box.rc == 0) with
      | true => rfl
      | false =>
        by_cases h1 : box.rc > 1 <;> simp [h1]

theorem execInstr_rcDrop_add_fault (st : MachineState) (base : VReg) (sm : BitMask) :
    execInstr { st with faults := st.faults + 1 } (.rcDrop base sm) =
      { execInstr st (.rcDrop base sm) with faults := (execInstr st (.rcDrop base sm)).faults + 1 } := by
  simp only [execInstr]
  cases st.env.get base with
  | nullPtr | int _ | uninit => rfl
  | ptr a =>
    dsimp only
    cases st.heap.lookup a with
    | none => rfl
    | some box =>
      dsimp only
      cases (box.rc == 0) with
      | true => rfl
      | false =>
        by_cases h1 : box.rc > 1
        · simp [h1]
        · simp [h1, Nat.add_right_comm]

/-- **Theorem 5.1 (Safe Mid-Instruction Commutes with `rcDrop`)**:
    Any pure scalar instruction `ins` with `isSafeMidInstr base ins = true` commutes
    exactly with `rcDrop base sm`, enabling `hoist_in_blk` to slide `rcDrop` past
    pure address/value computations to reach `boxAlloc`. -/
theorem safe_mid_commutes_with_rcDrop
    (st : MachineState) (base : VReg) (sm : BitMask) (ins : Instr)
    (hsafe : isSafeMidInstr base ins = true) :
    execProg st [ins, .rcDrop base sm] = execProg st [.rcDrop base sm, ins] := by
  have hdrop_env : (execInstr st (.rcDrop base sm)).env = st.env :=
    execInstr_rcDrop_preserves_env st base sm
  cases ins with
  | constInt dst imm =>
    simp [isSafeMidInstr] at hsafe
    simp only [execProg, List.foldl_cons, List.foldl_nil]
    have hL : execInstr st (.constInt dst imm) = { st with env := st.env.set dst (.int imm) } := rfl
    have hR : execInstr (execInstr st (.rcDrop base sm)) (.constInt dst imm) =
        { execInstr st (.rcDrop base sm) with
          env := (execInstr st (.rcDrop base sm)).env.set dst (.int imm) } := rfl
    rw [hL, hR, hdrop_env]
    exact execInstr_rcDrop_set_env st base dst (.int imm) sm hsafe
  | constNull dst =>
    simp [isSafeMidInstr] at hsafe
    simp only [execProg, List.foldl_cons, List.foldl_nil]
    have hL : execInstr st (.constNull dst) = { st with env := st.env.set dst .nullPtr } := rfl
    have hR : execInstr (execInstr st (.rcDrop base sm)) (.constNull dst) =
        { execInstr st (.rcDrop base sm) with
          env := (execInstr st (.rcDrop base sm)).env.set dst .nullPtr } := rfl
    rw [hL, hR, hdrop_env]
    exact execInstr_rcDrop_set_env st base dst .nullPtr sm hsafe
  | arith dst op lhs rhs =>
    simp [isSafeMidInstr] at hsafe
    simp only [execProg, List.foldl_cons, List.foldl_nil]
    have hLhs : (execInstr st (.rcDrop base sm)).env.get lhs = st.env.get lhs := by rw [hdrop_env]
    have hRhs : (execInstr st (.rcDrop base sm)).env.get rhs = st.env.get rhs := by rw [hdrop_env]
    rw [execInstr_arith, execInstr_arith, hLhs, hRhs]
    cases hL : st.env.get lhs with
    | int x =>
      cases hR : st.env.get rhs with
      | int y =>
        rw [hdrop_env]
        exact execInstr_rcDrop_set_env st base dst (.int (evalArith op x y)) sm hsafe
      | ptr _ | nullPtr | uninit =>
        exact execInstr_rcDrop_add_fault st base sm
    | ptr _ | nullPtr | uninit =>
      exact execInstr_rcDrop_add_fault st base sm
  | boxAlloc _ _ _ | boxLoad _ _ _ | boxStore _ _ _ | rcDup _ | rcDrop _ _
  | fipReuse _ _ _ _ _ _ | fipStaticReuse _ _ _ _ _ _ | cryptoWipe _ =>
    simp [isSafeMidInstr] at hsafe

theorem dropChildrenAux_zero_ptrMask (fuel : Nat) (h : Heap) (fs : List Val) (sm idx : Nat) :
    rcDropAddrAux.dropChildrenAux fuel h fs 0 sm idx = (h, 0, 0) := by
  cases fuel with
  | zero =>
    induction fs generalizing idx with
    | nil => rfl
    | cons v tl ih =>
      simp only [rcDropAddrAux.dropChildrenAux, dropChildrenWith, isActiveRcSlot_zero_ptrMask] at ih ⊢
      simp [ih]
  | succ f =>
    induction fs generalizing idx with
    | nil => rfl
    | cons v tl ih =>
      simp only [rcDropAddrAux.dropChildrenAux, dropChildrenWith, isActiveRcSlot_zero_ptrMask] at ih ⊢
      simp [ih]

/-- **Theorem 5.2 (Drop-Before-Alloc Hoisting Soundness for Scalar-Leaf Boxes)**:
    Mirroring `hoist_in_blk` in `ir_opt_fip_ext.zed`: when `boxAlloc dst nw pm` is
    followed by `rcDrop base sm` where `base ≠ dst` and `base` points to a valid
    scalar-leaf box (`box.ptrMask = 0`), hoisting `rcDrop base sm` BEFORE
    `boxAlloc dst nw pm` preserves `HeapWF`, exact `faults`, exact `liveCount`,
    and exact `allocOps`/`freeOps`, exposing the drop-then-alloc FIP reuse pair! -/
theorem hoist_drop_before_alloc_scalar_sound
    {st : MachineState} (hwf : HeapWF st.heap)
    {dst base : VReg} {a : Addr} {box : BoxObj}
    {nw : Nat} {newPm sm : BitMask}
    (hne : dst ≠ base)
    (hget : st.env.get base = .ptr a)
    (hlook : st.heap.lookup a = some box)
    (hpm0 : box.ptrMask = 0)
    (hnw_lo : 1 ≤ nw) (hnw_hi : nw ≤ maxBoxWords) :
    let stOrig  := execProg st [.boxAlloc dst nw newPm, .rcDrop base sm]
    let stHoist := execProg st [.rcDrop base sm, .boxAlloc dst nw newPm]
    HeapWF stHoist.heap ∧
    stHoist.faults = stOrig.faults ∧
    stHoist.heap.liveCount = stOrig.heap.liveCount ∧
    stHoist.allocOps = stOrig.allocOps ∧
    stHoist.freeOps = stOrig.freeOps := by
  have ha_lt : a < st.heap.nextAddr := (hwf.2 a box hlook).1
  have hbwf := (hwf.2 a box hlook).2
  have hvalid : (1 ≤ nw && nw ≤ maxBoxWords) = true := by simp [hnw_lo, hnw_hi]
  have hfreshWF : BoxWF { rc := 1, nwords := nw, ptrMask := newPm, fields := zeroFields nw } :=
    ⟨by dsimp; omega, hnw_lo, hnw_hi, zeroFields_length nw, allFieldsInit_zeroFields nw⟩
  have hrc0 : (box.rc == 0) = false := by
    have : box.rc ≠ 0 := by have := hbwf.1; omega
    simp [this]
  have hget_after :
      (st.env.set dst (.ptr (st.heap.alloc { rc := 1, nwords := nw, ptrMask := newPm, fields := zeroFields nw }).1)).get base = .ptr a := by
    rw [RegEnv.get_set_ne st.env hne]; exact hget
  have hlook_after :
      (st.heap.alloc { rc := 1, nwords := nw, ptrMask := newPm, fields := zeroFields nw }).2.lookup a = some box := by
    simp only [Heap.alloc, Heap.lookup]
    rw [assocLookup_set_ne st.heap.objs (Nat.ne_of_gt ha_lt)]
    exact hlook
  by_cases hrc1 : box.rc > 1
  · have hdecWF : BoxWF { box with rc := box.rc - 1 } :=
      ⟨by dsimp; omega, hbwf.2.1, hbwf.2.2.1, hbwf.2.2.2.1, hbwf.2.2.2.2⟩
    have hwfH : HeapWF (st.heap.set a { box with rc := box.rc - 1 }) :=
      heapWF_set_present hwf hlook hdecWF
    have hwfO : HeapWF (st.heap.alloc { rc := 1, nwords := nw, ptrMask := newPm, fields := zeroFields nw }).2 :=
      heapWF_alloc hwf hfreshWF
    simp only [execProg, List.foldl_cons, List.foldl_nil, execInstr, hvalid, hget, hlook,
      hget_after, hlook_after, hrc0, hrc1, ite_true, ite_false, Bool.false_eq_true]
    refine ⟨heapWF_alloc hwfH hfreshWF, trivial, ?_, trivial, trivial⟩
    rw [liveCount_alloc hwfH hfreshWF, liveCount_set_present hwf hlook hdecWF,
        liveCount_set_present hwfO hlook_after hdecWF, liveCount_alloc hwf hfreshWF]
  · have hremWF : HeapWF (st.heap.remove a) := heapWF_remove hwf a
    have hwfO : HeapWF (st.heap.alloc { rc := 1, nwords := nw, ptrMask := newPm, fields := zeroFields nw }).2 :=
      heapWF_alloc hwf hfreshWF
    simp only [execProg, List.foldl_cons, List.foldl_nil, execInstr, hvalid, hget, hlook,
      hget_after, hlook_after, hrc0, hrc1, hpm0, dropChildrenAux_zero_ptrMask,
      ite_true, ite_false, Bool.false_eq_true]
    refine ⟨heapWF_alloc hremWF hfreshWF, trivial, ?_, trivial, trivial⟩
    have hlc1 := liveCount_remove_present hwf hlook
    have hlc2 := liveCount_remove_present hwfO hlook_after
    have hlcA1 := liveCount_alloc hremWF hfreshWF
    have hlcA2 := liveCount_alloc hwf hfreshWF
    omega

/-- **Theorem 5.3 (Stolen-Slot Zeroing Equivalence)**:
    Mirroring `blk_steals_slot` / `scan_stolen_mask` / `emit_fip_drops` in
    `ir_opt_fip_splice.zed`: if every slot `k` marked in `stolenMask` has already
    been overwritten with `.int 0` (or `.nullPtr`), then `dropChildrenAux` with
    `stolenMask` produces the **exact same `(heap', faults, frees)`** as
    `dropChildrenAux` with `stolenMask = 0` — proving zero double-drops and zero
    leaked children! -/
theorem stolen_slot_zeroed_drop_equiv (fuel : Nat) (h : Heap) (fields : List Val)
    (pm sm idx : Nat)
    (hzero : ∀ k, k < fields.length → bitTest sm (idx + k) = true →
      getField fields k = .int 0 ∨ getField fields k = .nullPtr) :
    rcDropAddrAux.dropChildrenAux fuel h fields pm sm idx =
      rcDropAddrAux.dropChildrenAux fuel h fields pm 0 idx := by
  induction fields generalizing h idx with
  | nil =>
    rfl
  | cons v tl ih =>
    have hstep :
        (if isActiveRcSlot pm sm idx then
          match v with
          | .ptr c => rcDropAddrAux fuel h c
          | .nullPtr => (h, 0, 0)
          | .int _ => (h, 0, 0)
          | .uninit => (h, 1, 0)
        else (h, 0, 0)) =
        (if isActiveRcSlot pm 0 idx then
          match v with
          | .ptr c => rcDropAddrAux fuel h c
          | .nullPtr => (h, 0, 0)
          | .int _ => (h, 0, 0)
          | .uninit => (h, 1, 0)
        else (h, 0, 0)) := by
      by_cases hsm : bitTest sm idx = true
      · have hv0 := hzero 0 (by simp) (by simpa using hsm)
        simp only [getField] at hv0
        rcases hv0 with rfl | rfl
        · simp [isActiveRcSlot, hsm, bitTest_zero]
        · simp [isActiveRcSlot, hsm, bitTest_zero]
      · have hsmf : bitTest sm idx = false := by
          cases hbt : bitTest sm idx <;> simp_all
        simp [isActiveRcSlot, hsmf, bitTest_zero]
    have hzero_tl : ∀ k, k < tl.length → bitTest sm (idx + 1 + k) = true →
        getField tl k = .int 0 ∨ getField tl k = .nullPtr := by
      intro k hk hbt
      have := hzero (k + 1) (by simp; omega) (by
        have hadd : idx + (k + 1) = idx + 1 + k := by omega
        rw [hadd]; exact hbt)
      simpa [getField] using this
    simp only [rcDropAddrAux.dropChildrenAux, dropChildrenWith] at ih ⊢
    rw [hstep]
    rw [ih _ (idx + 1) hzero_tl]

/-! ============================================================================
    Part 6: End-to-End `live == 0` Conservation, Reuse Chains, Nested Child-Box
            Lifecycle, `@inPlace` PathDelta Contract, and `@cryptosafe` Rewriter
    ============================================================================ -/

/-- Empty initial machine state (empty heap, empty registers, zero counters). -/
def MachineState.empty : MachineState :=
  { heap := Heap.empty
    env := RegEnv.empty
    faults := 0
    allocOps := 0
    freeOps := 0
    reuseOps := 0 }

/-- **Theorem 6.1 (Single Scalar Box Lifecycle `live == 0`)**:
    Starting from `MachineState.empty`, allocating a scalar box (`ptrMask = 0`) of
    `1 ≤ nw ≤ maxBoxWords` words, writing any initialized in-bounds fields, and
    dropping it terminates with `HeapWF`, `liveCount = 0`, `faults = 0`,
    `allocOps = 1`, and `freeOps = 1`. -/
theorem alloc_then_drop_live_zero
    (r : VReg) (nw : Nat) (stores : List (FieldIdx × VReg))
    (hnw_lo : 1 ≤ nw) (hnw_hi : nw ≤ maxBoxWords)
    (hinb : ∀ p ∈ stores, p.1 < nw)
    (hinit : ∀ p ∈ stores, ((MachineState.empty.env.set r (.ptr 1)).get p.2).isInit = true) :
    let stEnd := execProg MachineState.empty
      ([.boxAlloc r nw 0] ++ mkStoreProg r stores ++ [.rcDrop r 0])
    HeapWF stEnd.heap ∧
    stEnd.heap.liveCount = 0 ∧
    stEnd.faults = 0 ∧
    stEnd.allocOps = 1 ∧
    stEnd.freeOps = 1 := by
  have hvalid : (1 ≤ nw && nw ≤ maxBoxWords) = true := by simp [hnw_lo, hnw_hi]
  let b0 : BoxObj := { rc := 1, nwords := nw, ptrMask := 0, fields := zeroFields nw }
  have hst1 : execInstr MachineState.empty (.boxAlloc r nw 0) =
      { MachineState.empty with
        heap := (Heap.empty.alloc b0).2
        env := MachineState.empty.env.set r (.ptr 1)
        allocOps := 1 } := by
    simp [execInstr, hvalid, MachineState.empty, Heap.empty, Heap.alloc, b0]
  have hlook1_init : (Heap.empty.alloc b0).2.lookup 1 = some b0 := by
    simp [Heap.empty, Heap.alloc, Heap.lookup, assocSet, assocLookup]
  have hst2 := execProg_mkStoreProg
    (execInstr MachineState.empty (.boxAlloc r nw 0)) r 1 b0 stores
    (by rw [hst1]; exact RegEnv.get_set_eq _ _ _)
    (by rw [hst1]; exact hlook1_init)
    hinb
    (by rw [hst1]; exact hinit)
  let b1 : BoxObj :=
    { b0 with fields := applyFieldStores b0.fields (resolveStores (MachineState.empty.env.set r (.ptr 1)) stores) }
  have hrem_empty : ((Heap.empty.alloc b0).2.set 1 b1).remove 1 = { objs := [], nextAddr := 2 } := by
    simp [Heap.empty, Heap.alloc, Heap.set, Heap.remove, assocSet, assocRemove]
  have hdrop :
      execInstr
        { MachineState.empty with
          heap := (Heap.empty.alloc b0).2.set 1 b1
          env := MachineState.empty.env.set r (.ptr 1)
          allocOps := 1 }
        (.rcDrop r 0) =
      { MachineState.empty with
        heap := { objs := [], nextAddr := 2 }
        env := MachineState.empty.env.set r (.ptr 1)
        allocOps := 1
        freeOps := 1 } := by
    have hgetr : (MachineState.empty.env.set r (.ptr 1)).get r = .ptr 1 :=
      RegEnv.get_set_eq _ _ _
    have hlook1 : ((Heap.empty.alloc b0).2.set 1 b1).lookup 1 = some b1 :=
      Heap.lookup_set_eq _ _ _
    unfold execInstr
    dsimp only
    rw [hgetr]
    dsimp only
    rw [hlook1]
    dsimp only [b1, b0]
    rw [hrem_empty, dropChildrenAux_zero_ptrMask]
    simp [MachineState.empty]
  have hfull :
      execProg MachineState.empty ([.boxAlloc r nw 0] ++ mkStoreProg r stores ++ [.rcDrop r 0]) =
      { MachineState.empty with
        heap := { objs := [], nextAddr := 2 }
        env := MachineState.empty.env.set r (.ptr 1)
        allocOps := 1
        freeOps := 1 } := by
    rw [execProg_append, execProg_append]
    change execInstr (execProg (execInstr MachineState.empty (.boxAlloc r nw 0)) (mkStoreProg r stores)) (.rcDrop r 0) = _
    rw [hst2, hst1]
    exact hdrop
  rw [hfull]
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  exact ⟨trivial, fun a b hl => by simp [Heap.lookup, assocLookup] at hl⟩

/-- Build a chain of `k` consecutive in-place matching-word-count `fipReuse`
    instructions on register `r` with `nw` words, scalar `ptrMask = 0`,
    `stolenMask = 0`, and `writtenMask = wm`. -/
def reuseChainProg (r : VReg) (nw : Nat) (wm : BitMask) : Nat → List Instr
  | 0     => []
  | k + 1 => .fipReuse r r nw 0 0 wm :: reuseChainProg r nw wm k

/-- **Theorem 6.2 (Arbitrary-Length `k`-Step FIP Reuse Chain Invariant)**:
    Starting from any well-formed state where register `r` uniquely owns (`rc == 1`)
    a scalar box (`ptrMask = 0`) of `nw` words at address `a`, executing `k`
    consecutive matching-word-count `fipReuse` steps preserves `HeapWF`, keeps `r`
    pinned to the SAME address `a`, leaves `liveCount`, `faults`, `allocOps`, and
    `freeOps` unchanged, increments `reuseOps` by `k`, and maintains `allFieldsInit`. -/
theorem alloc_reuse_chain_inv
    (r : VReg) (a : Addr) (nw : Nat) (wm : BitMask)
    (hnw_lo : 1 ≤ nw) (hnw_hi : nw ≤ maxBoxWords) :
    ∀ (k : Nat) (st : MachineState) (box : BoxObj),
      HeapWF st.heap →
      st.env.get r = .ptr a →
      st.heap.lookup a = some box →
      box.rc = 1 →
      box.nwords = nw →
      box.ptrMask = 0 →
      let st' := execProg st (reuseChainProg r nw wm k)
      ∃ box',
        HeapWF st'.heap ∧
        st'.env.get r = .ptr a ∧
        st'.heap.lookup a = some box' ∧
        box'.rc = 1 ∧
        box'.nwords = nw ∧
        box'.ptrMask = 0 ∧
        allFieldsInit box'.fields = true ∧
        st'.heap.liveCount = st.heap.liveCount ∧
        st'.faults = st.faults ∧
        st'.allocOps = st.allocOps ∧
        st'.freeOps = st.freeOps ∧
        st'.reuseOps = st.reuseOps + k := by
  intro k
  induction k with
  | zero =>
    intro st box hwf hget hlook hrc1 hnw hpm0
    have hbwf := (hwf.2 a box hlook).2
    exact ⟨box, hwf, hget, hlook, hrc1, hnw, hpm0, hbwf.2.2.2.2, rfl, rfl, rfl, rfl, by simp [reuseChainProg, execProg]⟩
  | succ k ih =>
    intro st box hwf hget hlook hrc1 hnw hpm0
    have hbwf := (hwf.2 a box hlook).2
    have ha_lt : a < st.heap.nextAddr := (hwf.2 a box hlook).1
    have hvalid : (1 ≤ nw && nw ≤ maxBoxWords) = true := by simp [hnw_lo, hnw_hi]
    let box1 : BoxObj := { rc := 1, nwords := nw, ptrMask := 0, fields := zeroUnwritten box.fields wm }
    have hbox1WF : BoxWF box1 := by
      refine ⟨by dsimp [box1]; omega, hnw_lo, hnw_hi, ?_, ?_⟩
      · dsimp [box1]; rw [zeroUnwritten_length, hbwf.2.2.2.1, hnw]
      · dsimp [box1]; exact allFieldsInit_zeroUnwritten hbwf.2.2.2.2 wm
    have hstep : execInstr st (.fipReuse r r nw 0 0 wm) =
        { st with
          heap := (st.heap.remove a).set a box1
          env := st.env.set r (.ptr a)
          reuseOps := st.reuseOps + 1 } := by
      simp [execInstr, hvalid, hget, hlook, hrc1, hnw, hpm0, dropChildrenAux_zero_ptrMask, box1]
    have hremWF : HeapWF (st.heap.remove a) := heapWF_remove hwf a
    have hwf1 : HeapWF ((st.heap.remove a).set a box1) :=
      heapWF_set_lt hremWF ha_lt hbox1WF
    have hlc1 : ((st.heap.remove a).set a box1).liveCount = st.heap.liveCount := by
      rw [liveCount_set_absent hremWF ha_lt (Heap.lookup_remove_eq st.heap a) hbox1WF]
      have hrem_lc := liveCount_remove_present hwf hlook
      omega
    have hnext := ih (execInstr st (.fipReuse r r nw 0 0 wm)) box1
      (by rw [hstep]; exact hwf1)
      (by rw [hstep]; exact RegEnv.get_set_eq _ _ _)
      (by rw [hstep]; exact Heap.lookup_set_eq _ _ _)
      rfl rfl rfl
    rcases hnext with ⟨box', hwf', hget', hlook', hrc', hnw', hpm', hinit', hlc', hfl', hal', hfr', hru'⟩
    refine ⟨box', ?_, ?_, ?_, hrc', hnw', hpm', hinit', ?_, ?_, ?_, ?_, ?_⟩
    · simpa [reuseChainProg, execProg_cons] using hwf'
    · simpa [reuseChainProg, execProg_cons] using hget'
    · simpa [reuseChainProg, execProg_cons] using hlook'
    · simpa [reuseChainProg, execProg_cons, hstep, hlc1] using hlc'
    · simpa [reuseChainProg, execProg_cons, hstep] using hfl'
    · simpa [reuseChainProg, execProg_cons, hstep] using hal'
    · simpa [reuseChainProg, execProg_cons, hstep] using hfr'
    · have hru_eq : (execProg st (reuseChainProg r nw wm (k + 1))).reuseOps =
          (execInstr st (.fipReuse r r nw 0 0 wm)).reuseOps + k := by
        simpa [reuseChainProg, execProg_cons] using hru'
      rw [hstep] at hru_eq
      dsimp only at hru_eq
      omega

/-- **Theorem 6.3 (End-to-End `alloc → k×fipReuse → drop` Preserves `live == 0`)**:
    Starting from an empty heap, allocating ONE box of `nw` words, reusing it in-place
    `k` consecutive times via `fipReuse`, and finally dropping it terminates with:
      - `HeapWF stEnd.heap` (memory safety),
      - `stEnd.heap.liveCount = 0` (`live == 0`!),
      - `stEnd.faults = 0` (zero memory/init/RC faults),
      - `stEnd.allocOps = 1` (O(1) total allocations regardless of `k`!),
      - `stEnd.freeOps = 1`,
      - `stEnd.reuseOps = k`. -/
theorem alloc_reuse_chain_drop_live_zero
    (r : VReg) (nw : Nat) (wm : BitMask) (k : Nat)
    (hnw_lo : 1 ≤ nw) (hnw_hi : nw ≤ maxBoxWords) :
    let stEnd := execProg MachineState.empty
      ([.boxAlloc r nw 0] ++ reuseChainProg r nw wm k ++ [.rcDrop r 0])
    HeapWF stEnd.heap ∧
    stEnd.heap.liveCount = 0 ∧
    stEnd.faults = 0 ∧
    stEnd.allocOps = 1 ∧
    stEnd.freeOps = 1 ∧
    stEnd.reuseOps = k := by
  have hvalid : (1 ≤ nw && nw ≤ maxBoxWords) = true := by simp [hnw_lo, hnw_hi]
  let b0 : BoxObj := { rc := 1, nwords := nw, ptrMask := 0, fields := zeroFields nw }
  have hb0WF : BoxWF b0 :=
    ⟨by dsimp [b0]; omega, hnw_lo, hnw_hi, zeroFields_length nw, allFieldsInit_zeroFields nw⟩
  have hst1 : execInstr MachineState.empty (.boxAlloc r nw 0) =
      { MachineState.empty with
        heap := (Heap.empty.alloc b0).2
        env := MachineState.empty.env.set r (.ptr 1)
        allocOps := 1 } := by
    simp [execInstr, hvalid, MachineState.empty, Heap.empty, Heap.alloc, b0]
  have hwf1 : HeapWF (Heap.empty.alloc b0).2 := heapWF_alloc heapWF_empty hb0WF
  have hlook1 : (Heap.empty.alloc b0).2.lookup 1 = some b0 := by
    simp [Heap.empty, Heap.alloc, Heap.lookup, assocSet, assocLookup]
  have hlc0 : (Heap.empty.alloc b0).2.liveCount = 1 := by
    rw [liveCount_alloc heapWF_empty hb0WF]; rfl
  have hchain := alloc_reuse_chain_inv r 1 nw wm hnw_lo hnw_hi k
    (execInstr MachineState.empty (.boxAlloc r nw 0)) b0
    (by rw [hst1]; exact hwf1)
    (by rw [hst1]; exact RegEnv.get_set_eq _ _ _)
    (by rw [hst1]; exact hlook1)
    rfl rfl rfl
  rcases hchain with ⟨box', hwf', hget', hlook', hrc', hnw', hpm', _, hlc', hfl', hal', hfr', hru'⟩
  have hlc_mid : (execProg (execInstr MachineState.empty (.boxAlloc r nw 0)) (reuseChainProg r nw wm k)).heap.liveCount = 1 := by
    rw [hlc', hst1]; exact hlc0
  have hfl_mid : (execProg (execInstr MachineState.empty (.boxAlloc r nw 0)) (reuseChainProg r nw wm k)).faults = 0 := by
    rw [hfl', hst1]; rfl
  have hal_mid : (execProg (execInstr MachineState.empty (.boxAlloc r nw 0)) (reuseChainProg r nw wm k)).allocOps = 1 := by
    rw [hal', hst1]
  have hfr_mid : (execProg (execInstr MachineState.empty (.boxAlloc r nw 0)) (reuseChainProg r nw wm k)).freeOps = 0 := by
    rw [hfr', hst1]; rfl
  have hru_mid : (execProg (execInstr MachineState.empty (.boxAlloc r nw 0)) (reuseChainProg r nw wm k)).reuseOps = k := by
    rw [hru', hst1]; simp [MachineState.empty]
  let stMid := execProg (execInstr MachineState.empty (.boxAlloc r nw 0)) (reuseChainProg r nw wm k)
  have hstep_drop : execInstr stMid (.rcDrop r 0) =
      { stMid with
        heap := stMid.heap.remove 1
        freeOps := stMid.freeOps + 1 } := by
    unfold execInstr
    dsimp only [stMid]
    rw [hget']
    dsimp only
    rw [hlook']
    simp [hrc', hpm', dropChildrenAux_zero_ptrMask]
  have hrem_lc := liveCount_remove_present hwf' hlook'
  have hfull :
      execProg MachineState.empty ([.boxAlloc r nw 0] ++ reuseChainProg r nw wm k ++ [.rcDrop r 0]) =
        execInstr stMid (.rcDrop r 0) := by
    rw [execProg_append, execProg_append]
    simp only [execProg, List.foldl_cons, List.foldl_nil, stMid]
  rw [hfull, hstep_drop]
  refine ⟨heapWF_remove hwf' 1, by dsimp only [stMid]; omega, hfl_mid, hal_mid, by dsimp only [stMid]; omega, hru_mid⟩

/-- **Theorem 6.4 (Nested Child-Box Ownership Drop + Reuse `live == 0`)**:
    Allocates a scalar child box `c` (2 words), allocates an outer box `p` (2 words,
    `ptrMask = 1` indicating slot 0 owns an RC pointer), stores `c` into `p[0]` and
    `42` into `p[1]`, reuses `p` in-place via `fipReuse` with matching 2 words and
    `newPm = 0` (which recursively drops child `c` and reuses `p`), stores `99` into
    `p[0]` and `100` into `p[1]`, and finally drops `p`.
    Proves `liveCount = 0`, `faults = 0`, `allocOps = 2`, `freeOps = 2`, `reuseOps = 1`. -/
theorem nested_child_box_reuse_live_zero :
    let prog : List Instr := [
      .boxAlloc 0 2 0,          -- child box at addr 0 (live = 1)
      .constInt 1 7,
      .boxStore 0 0 1,          -- child[0] = 7
      .boxAlloc 2 2 1,          -- outer box at addr 1, ptrMask = 1 (slot 0 is RC ptr, live = 2)
      .boxStore 2 0 0,          -- outer[0] = ptr 0 (transfers child ownership)
      .constInt 3 42,
      .boxStore 2 1 3,          -- outer[1] = 42
      .fipReuse 2 2 2 0 0 3,    -- drops child at addr 0, reuses addr 1 in-place! (live = 1, reuse = 1)
      .constInt 4 99,
      .constInt 5 100,
      .boxStore 2 0 4,          -- reused[0] = 99
      .boxStore 2 1 5,          -- reused[1] = 100
      .rcDrop 2 0               -- drops reused box at addr 1 (live = 0)
    ]
    let stEnd := execProg MachineState.empty prog
    stEnd.heap.liveCount = 0 ∧
    stEnd.faults = 0 ∧
    stEnd.allocOps = 2 ∧
    stEnd.freeOps = 2 ∧
    stEnd.reuseOps = 1 := by
  decide

/-! ### `@inPlace` PathDelta Contract (Mirroring `ir_opt_fip_reuse.zed`) -/

/-- Allocation/reuse/drop accounting delta along an execution path, mirroring
    `PathDelta` in `zed/selfhost/stage1_driver/ir_opt_fip_reuse.zed`. -/
structure PathDelta where
  allocs : Nat
  reuses : Nat
  drops  : Nat
  deriving Repr, DecidableEq

/-- Sequential composition of two path deltas. -/
def PathDelta.compose (d1 d2 : PathDelta) : PathDelta :=
  { allocs := d1.allocs + d2.allocs
    reuses := d1.reuses + d2.reuses
    drops  := d1.drops + d2.drops }

/-- Net heap object delta (`allocs - drops`, independent of in-place `reuses`). -/
def PathDelta.netLive (d : PathDelta) : Int :=
  (d.allocs : Int) - (d.drops : Int)

/-- `@inPlace` zero-net-allocation contract predicate (`allocs == drops`). -/
def PathDelta.satisfiesInPlace (d : PathDelta) : Bool :=
  d.allocs == d.drops

/-- Replacing a `(drop, alloc)` pair with an in-place `fipReuse` transforms
    `{ allocs := a + 1, reuses := r, drops := d + 1 }` into
    `{ allocs := a, reuses := r + 1, drops := d }`. -/
def PathDelta.applyReusePair (d : PathDelta) : PathDelta :=
  if d.allocs ≥ 1 && d.drops ≥ 1 then
    { allocs := d.allocs - 1, reuses := d.reuses + 1, drops := d.drops - 1 }
  else d

/-- **Theorem 6.5 (`@inPlace` PathDelta Composition & Reuse Invariance)**:
    1. Composing two `@inPlace`-satisfying paths satisfies `@inPlace`.
    2. Applying a FIP reuse pair preserves exact `netLive` and `satisfiesInPlace`,
       while strictly reducing `allocs` by `1` whenever `allocs ≥ 1 ∧ drops ≥ 1`. -/
theorem pathDelta_compose_inPlace (d1 d2 : PathDelta)
    (h1 : d1.satisfiesInPlace = true) (h2 : d2.satisfiesInPlace = true) :
    (d1.compose d2).satisfiesInPlace = true := by
  simp only [PathDelta.satisfiesInPlace, PathDelta.compose, beq_iff_eq] at h1 h2 ⊢
  omega

theorem pathDelta_applyReusePair_preserves_netLive (d : PathDelta)
    (ha : 1 ≤ d.allocs) (hd : 1 ≤ d.drops) :
    (d.applyReusePair).netLive = d.netLive ∧
    (d.applyReusePair).satisfiesInPlace = d.satisfiesInPlace ∧
    (d.applyReusePair).allocs + 1 = d.allocs := by
  have hcond : (d.allocs ≥ 1 && d.drops ≥ 1) = true := by simp [ha, hd]
  simp only [PathDelta.applyReusePair, hcond, ite_true, PathDelta.netLive,
    PathDelta.satisfiesInPlace]
  refine ⟨by omega, ?_, by omega⟩
  by_cases h : d.allocs = d.drops
  · simp [h]
  · have h1 : (d.allocs == d.drops) = false := beq_false_of_ne h
    have h2 : (d.allocs - 1 == d.drops - 1) = false := beq_false_of_ne (by omega)
    simp [h1, h2]

/-! ### `@cryptosafe`-Guarded Peephole FIP Rewrite Pass -/

/-- Executable peephole pass mirroring `ir_opt_fip_reuse.zed`:
    - If `cryptosafe = true`, returns `prog` completely unchanged (preserving
      constant-time zeroization / `cryptoWipe` isolation!).
    - Otherwise, fuses adjacent `[.rcDrop base sm, .boxAlloc dst nw newPm]` pairs
      with valid word counts (`1 ≤ nw ≤ maxBoxWords`) into
      `[.fipReuse dst base nw newPm sm 0]` (conservative `writtenMask = 0` so all
      unwritten slots are freshly zeroed). -/
def fipRewriteBlock (cryptosafe : Bool) (prog : List Instr) : List Instr :=
  if cryptosafe then prog
  else go prog
where
  go : List Instr → List Instr
  | [] => []
  | .rcDrop base sm :: .boxAlloc dst nw newPm :: rest =>
    if 1 ≤ nw && nw ≤ maxBoxWords then
      .fipReuse dst base nw newPm sm 0 :: go rest
    else
      .rcDrop base sm :: go (.boxAlloc dst nw newPm :: rest)
  | ins :: rest => ins :: go rest

/-- **Theorem 6.6 (`@cryptosafe` Guard Identity)**:
    When `cryptosafe = true`, `fipRewriteBlock` is the exact identity function on
    every instruction stream (no box reuse ever occurs in `@cryptosafe` functions). -/
theorem cryptosafe_guard_identity (prog : List Instr) :
    fipRewriteBlock true prog = prog := rfl

/-- **Theorem 6.7 (Executable Peephole Rewriter Soundness on Drop-then-Alloc Pairs)**:
    For any valid word count `1 ≤ nw ≤ maxBoxWords` and valid base (`nullPtr` or
    live box with `box.nwords = nw`), running `fipRewriteBlock false` on
    `[.rcDrop base sm, .boxAlloc dst nw newPm]` yields a program whose execution
    preserves `HeapWF`, exact `faults`, exact `liveCount`, and `allocOps ≤`. -/
theorem fipRewriteBlock_pair_sound
    {st : MachineState} (hwf : HeapWF st.heap)
    {dst base : VReg} {nw : Nat} {newPm sm : BitMask}
    (hnw_lo : 1 ≤ nw) (hnw_hi : nw ≤ maxBoxWords)
    (hvalid_base :
      st.env.get base = .nullPtr ∨
      ∃ a box, st.env.get base = .ptr a ∧ st.heap.lookup a = some box ∧ box.nwords = nw) :
    let origProg := [.rcDrop base sm, .boxAlloc dst nw newPm]
    let optProg  := fipRewriteBlock false origProg
    let stOrig   := execProg st origProg
    let stOpt    := execProg st optProg
    HeapWF stOpt.heap ∧
    stOpt.faults = stOrig.faults ∧
    stOpt.heap.liveCount = stOrig.heap.liveCount ∧
    stOpt.allocOps ≤ stOrig.allocOps := by
  have hvalid : (1 ≤ nw && nw ≤ maxBoxWords) = true := by simp [hnw_lo, hnw_hi]
  have hopt : fipRewriteBlock false [.rcDrop base sm, .boxAlloc dst nw newPm] =
      [.fipReuse dst base nw newPm sm 0] := by
    simp [fipRewriteBlock, fipRewriteBlock.go, hvalid]
  dsimp only
  rw [hopt]
  simp only [execProg, List.foldl_cons, List.foldl_nil]
  exact fip_reuse_unified_soundness hwf hnw_lo hnw_hi hvalid_base

/-! ============================================================================
    Part 7: 10 Constructive Negative-Control Counterexamples
            (Proving Every Safety Guard Is Strictly Necessary)
    ============================================================================ -/

/-- **Negative Control 1 (Word-Count Mismatch Faults)**:
    Attempting `fipReuse` with `nw = 3` on a 2-word box triggers a memory safety
    fault (`faults = 1`), proving the exact matching-word-count guard is essential. -/
theorem neg_word_count_mismatch_faults :
    (execProg MachineState.empty [
      .boxAlloc 0 2 0,
      .fipReuse 1 0 3 0 0 0
    ]).faults = 1 := by
  decide

/-- **Negative Control 2 (Omitting `zeroUnwritten` Leaks Stale Field Data)**:
    If `writtenMask = 3` claims both slots 0 and 1 will be written, but only slot 0
    is actually stored, the old secret value `999` leaks in slot 1 (unlike fresh
    allocation which leaves slot 1 as `0`), proving `CoversWrittenMask` is essential. -/
theorem neg_omit_zero_unwritten_leaks_stale_field :
    let stSetup := execProg MachineState.empty [
      .boxAlloc 0 2 0,
      .constInt 1 111,
      .constInt 2 999,
      .boxStore 0 0 1,
      .boxStore 0 1 2,
      .constInt 3 777
    ]
    let stBadReuse := execProg stSetup [.fipReuse 0 0 2 0 0 3, .boxStore 0 0 3]
    let stFresh    := execProg stSetup [.rcDrop 0 0, .boxAlloc 0 2 0, .boxStore 0 0 3]
    (stBadReuse.heap.lookup 1).map (fun b => getField b.fields 1) = some (.int 999) ∧
    (stFresh.heap.lookup 2).map (fun b => getField b.fields 1) = some (.int 0) := by
  decide

/-- **Negative Control 3 (Wrong `stolenMask` Leaks Live Child Box)**:
    If `stolenMask = 1` falsely suppresses dropping slot 0 of an outer box that still
    holds a live child pointer, the child box is leaked (`liveCount = 1 ≠ 0` after
    dropping the reused outer box). -/
theorem neg_wrong_stolen_mask_leaks_child :
    (execProg MachineState.empty [
      .boxAlloc 0 2 0,
      .boxAlloc 1 2 1,
      .boxStore 1 0 0,
      .fipReuse 1 1 2 0 1 0,   -- stolenMask = 1 skips dropping child at addr 0!
      .rcDrop 1 0
    ]).heap.liveCount = 1 := by
  decide

/-- **Negative Control 4 (Static-Unique Reuse on Shared `rc == 2` Box Faults)**:
    Executing branchless `fipStaticReuse` when `box.rc = 2` (aliased via `rcDup`)
    triggers a safety fault (`faults = 1`), proving uniqueness verification is essential. -/
theorem neg_static_reuse_on_shared_rc2_faults :
    (execProg MachineState.empty [
      .boxAlloc 0 2 0,
      .rcDup 0,
      .fipStaticReuse 1 0 2 0 0 0
    ]).faults = 1 := by
  decide

/-- **Negative Control 5 (Double-Drop Faults)**:
    Dropping a uniquely owned box twice triggers a use-after-free fault (`faults = 1`). -/
theorem neg_double_drop_faults :
    (execProg MachineState.empty [
      .boxAlloc 0 2 0,
      .rcDrop 0 0,
      .rcDrop 0 0
    ]).faults = 1 := by
  decide

/-- **Negative Control 6 (Storing Uninitialized Register Faults)**:
    Attempting to store `.uninit` (from an unassigned register `v9`) into a live box
    triggers an initialization safety fault (`faults = 1`). -/
theorem neg_store_uninit_faults :
    (execProg MachineState.empty [
      .boxAlloc 0 2 0,
      .boxStore 0 0 9
    ]).faults = 1 := by
  decide

/-- **Negative Control 7 (Dangling Base Reuse Faults)**:
    Attempting `fipReuse` on a register whose box was already freed faults (`faults = 1`). -/
theorem neg_dangling_base_reuse_faults :
    (execProg MachineState.empty [
      .boxAlloc 0 2 0,
      .rcDrop 0 0,
      .fipReuse 1 0 2 0 0 0
    ]).faults = 1 := by
  decide

/-- **Negative Control 8 (Zero-Word Allocation Faults)**:
    Allocating a 0-word box violates `1 ≤ nw` and faults (`faults = 1`). -/
theorem neg_zero_word_alloc_faults :
    (execProg MachineState.empty [.boxAlloc 0 0 0]).faults = 1 := by
  decide

/-- **Negative Control 9 (Oversized `maxBoxWords + 1` Reuse Faults)**:
    Requesting `nw = 4096` (`maxBoxWords + 1`) violates the header word-count bound
    and faults (`faults = 1`). -/
theorem neg_oversized_word_reuse_faults :
    (execProg MachineState.empty [
      .boxAlloc 0 2 0,
      .fipReuse 1 0 4096 0 0 0
    ]).faults = 1 := by
  decide

/-- **Negative Control 10 (`@cryptosafe = true` Blocks FIP Rewrite)**:
    Under `cryptosafe = true`, `fipRewriteBlock` refuses to fuse `[rcDrop, boxAlloc]`
    into `fipReuse`, keeping the original pair intact. -/
theorem neg_cryptosafe_blocks_rewrite :
    fipRewriteBlock true [.rcDrop 0 0, .boxAlloc 1 2 0] =
      [.rcDrop 0 0, .boxAlloc 1 2 0] := by
  decide

/-! ============================================================================
    Part 8: 10 Executable Positive Witnesses (`by decide`, NEVER `native_decide`)
            and Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- **Witness 1**: Unique fast-path reuse of a 2-word box preserves `live == 0`,
    `faults == 0`, `allocOps == 1`, `freeOps == 1`, `reuseOps == 1`, and field values. -/
theorem witness_fast_path_reuse_live_zero :
    let st := execProg MachineState.empty [
      .boxAlloc 0 2 0,
      .constInt 1 10, .constInt 2 20,
      .boxStore 0 0 1, .boxStore 0 1 2,
      .fipReuse 0 0 2 0 0 3,
      .constInt 3 30, .constInt 4 40,
      .boxStore 0 0 3, .boxStore 0 1 4,
      .boxLoad 5 0 0, .boxLoad 6 0 1,
      .rcDrop 0 0
    ]
    st.heap.liveCount = 0 ∧ st.faults = 0 ∧ st.allocOps = 1 ∧ st.freeOps = 1 ∧
    st.reuseOps = 1 ∧ st.env.get 5 = .int 30 ∧ st.env.get 6 = .int 40 := by
  decide

/-- **Witness 2**: Shared slow-path (`rc == 2`) `fipReuse` matches `[rcDrop, boxAlloc]`
    bit-for-bit across heap, env, faults, allocOps, and freeOps. -/
theorem witness_slow_path_rc2_exact_match :
    let st0 := execProg MachineState.empty [.boxAlloc 0 2 0, .rcDup 0]
    execInstr st0 (.fipReuse 1 0 2 0 0 0) =
      execProg st0 [.rcDrop 0 0, .boxAlloc 1 2 0] := by
  decide

/-- **Witness 3**: Nested 2-level child box ownership drop during `fipReuse`
    followed by outer drop terminates cleanly with `liveCount == 0` and `faults == 0`. -/
theorem witness_nested_child_box_reuse_live_zero :
    let st := execProg MachineState.empty [
      .boxAlloc 0 1 0,         -- leaf child at addr 0
      .boxAlloc 1 2 1,         -- middle box at addr 1 (slot 0 -> addr 0)
      .boxStore 1 0 0,
      .boxAlloc 2 2 1,         -- outer box at addr 2 (slot 0 -> addr 1)
      .boxStore 2 0 1,
      .fipReuse 2 2 2 0 0 0,   -- recursively drops addr 1 & addr 0, reuses addr 2!
      .rcDrop 2 0              -- drops addr 2
    ]
    st.heap.liveCount = 0 ∧ st.faults = 0 ∧ st.allocOps = 3 ∧
    st.freeOps = 3 ∧ st.reuseOps = 1 := by
  decide

/-- **Witness 4**: Partial `writtenMask = 1` zeroes unwritten slot 1 and overwrites
    slot 0, matching fresh `[rcDrop, boxAlloc, boxStore]` field-for-field. -/
theorem witness_partial_written_mask_zeroing :
    let st0 := execProg MachineState.empty [
      .boxAlloc 0 3 0,
      .constInt 1 11, .constInt 2 22, .constInt 3 33,
      .boxStore 0 0 1, .boxStore 0 1 2, .boxStore 0 2 3,
      .constInt 4 99
    ]
    let stReuse := execProg st0 [.fipReuse 0 0 3 0 0 1, .boxStore 0 0 4]
    let stOrig  := execProg st0 [.rcDrop 0 0, .boxAlloc 0 3 0, .boxStore 0 0 4]
    (stReuse.heap.lookup 1).map BoxObj.fields = (stOrig.heap.lookup 2).map BoxObj.fields ∧
    stReuse.heap.liveCount = stOrig.heap.liveCount ∧ stReuse.faults = 0 := by
  decide

/-- **Witness 5**: Stolen-slot zeroing (`stolenMask = 1` with slot 0 already moved
    out and zeroed) avoids double-drop while still freeing the stolen child cleanly. -/
theorem witness_stolen_slot_no_double_drop :
    let st := execProg MachineState.empty [
      .boxAlloc 0 2 0,         -- child at addr 0
      .boxAlloc 1 2 1,         -- parent at addr 1, ptrMask = 1
      .boxStore 1 0 0,         -- parent[0] = child
      .boxLoad 2 1 0,          -- steal child into v2
      .constInt 3 0,
      .boxStore 1 0 3,         -- zero stolen slot in parent
      .fipReuse 1 1 2 0 1 0,   -- reuse parent with stolenMask = 1 (child NOT dropped)
      .rcDrop 1 0,             -- drop reused parent
      .rcDrop 2 0              -- drop stolen child (exact 1 drop, 0 faults, live = 0!)
    ]
    st.heap.liveCount = 0 ∧ st.faults = 0 ∧ st.allocOps = 2 ∧
    st.freeOps = 2 ∧ st.reuseOps = 1 := by
  decide

/-- **Witness 6**: 5-step matching-word-count reuse chain executes with `allocOps = 1`,
    `reuseOps = 5`, `freeOps = 1`, `liveCount = 0`, `faults = 0`. -/
theorem witness_five_step_reuse_chain_live_zero :
    let st := execProg MachineState.empty
      ([.boxAlloc 0 4 0] ++ reuseChainProg 0 4 0 5 ++ [.rcDrop 0 0])
    st.heap.liveCount = 0 ∧ st.faults = 0 ∧ st.allocOps = 1 ∧
    st.freeOps = 1 ∧ st.reuseOps = 5 := by
  decide

/-- **Witness 7**: Null-pointer fallback on `fipReuse` matches `[rcDrop, boxAlloc]`
    bit-for-bit. -/
theorem witness_null_base_fallback_exact_match :
    let st0 := execProg MachineState.empty [.constNull 0]
    execInstr st0 (.fipReuse 1 0 2 0 0 0) =
      execProg st0 [.rcDrop 0 0, .boxAlloc 1 2 0] := by
  decide

/-- **Witness 8**: Hoisting `rcDrop` before `boxAlloc` and commuting a safe scalar
    `arith` instruction preserves exact `liveCount = 0` and `faults = 0`. -/
theorem witness_hoisted_drop_before_alloc_live_zero :
    let st0 := execProg MachineState.empty [.boxAlloc 0 2 0, .constInt 2 10, .constInt 3 25]
    let stOrig  := execProg st0 [.boxAlloc 1 2 0, .arith 4 .add 2 3, .rcDrop 0 0, .rcDrop 1 0]
    let stHoist := execProg st0 [.arith 4 .add 2 3, .rcDrop 0 0, .boxAlloc 1 2 0, .rcDrop 1 0]
    stHoist.heap.liveCount = 0 ∧ stOrig.heap.liveCount = 0 ∧
    stHoist.faults = 0 ∧ stHoist.env.get 4 = .int 35 := by
  decide

/-- **Witness 9**: `@inPlace` `PathDelta` accounting across 3 reused pairs verifies
    `satisfiesInPlace = true` and `netLive = 0`. -/
theorem witness_inplace_path_delta_contract :
    let d0 : PathDelta := { allocs := 3, reuses := 0, drops := 3 }
    let d3 := d0.applyReusePair.applyReusePair.applyReusePair
    d3 = { allocs := 0, reuses := 3, drops := 0 } ∧
    d3.satisfiesInPlace = true ∧
    d3.netLive = 0 := by
  decide

/-- **Witness 10**: Executable `fipRewriteBlock false` fuses a drop-then-alloc pair
    and executes cleanly to `liveCount = 0`, `faults = 0`, `reuseOps = 1`. -/
theorem witness_fip_rewrite_block_exec :
    let rawProg : List Instr := [
      .boxAlloc 0 2 0,
      .rcDrop 0 0,
      .boxAlloc 1 2 0,
      .rcDrop 1 0
    ]
    let optProg := fipRewriteBlock false rawProg
    let stRaw := execProg MachineState.empty rawProg
    let stOpt := execProg MachineState.empty optProg
    stOpt.heap.liveCount = 0 ∧ stRaw.heap.liveCount = 0 ∧
    stOpt.faults = 0 ∧ stOpt.allocOps = 1 ∧ stRaw.allocOps = 2 ∧
    stOpt.reuseOps = 1 := by
  decide

end ZedVerify.FipBoxAllocReuseSound

/-! ============================================================================
    Zero-Trust Axiom Audit (Verified by `#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.FipBoxAllocReuseSound.fip_reuse_unified_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FipBoxAllocReuseSound.fip_reuse_unified_soundness

/--
info: 'ZedVerify.FipBoxAllocReuseSound.fip_reuse_fast_path_field_init_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FipBoxAllocReuseSound.fip_reuse_fast_path_field_init_equiv

/--
info: 'ZedVerify.FipBoxAllocReuseSound.alloc_reuse_chain_drop_live_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FipBoxAllocReuseSound.alloc_reuse_chain_drop_live_zero

/--
info: 'ZedVerify.FipBoxAllocReuseSound.hoist_drop_before_alloc_scalar_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FipBoxAllocReuseSound.hoist_drop_before_alloc_scalar_sound

/-- info: 'ZedVerify.FipBoxAllocReuseSound.stolen_slot_zeroed_drop_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FipBoxAllocReuseSound.stolen_slot_zeroed_drop_equiv

/-- info: 'ZedVerify.FipBoxAllocReuseSound.fipRewriteBlock_pair_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.FipBoxAllocReuseSound.fipRewriteBlock_pair_sound

/-- info: 'ZedVerify.FipBoxAllocReuseSound.witness_fast_path_reuse_live_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FipBoxAllocReuseSound.witness_fast_path_reuse_live_zero

/-- info: 'ZedVerify.FipBoxAllocReuseSound.witness_five_step_reuse_chain_live_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.FipBoxAllocReuseSound.witness_five_step_reuse_chain_live_zero
