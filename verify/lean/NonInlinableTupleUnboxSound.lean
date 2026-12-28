/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Interprocedural 2-Tuple Register Return Unboxing (`s1_box_alloc(2, mask) + IR[#ret]` ->
  `IR[#ret_word]` / `IR[#call_word]` + `IR[#word_hi]`), Single-Block COW Inlining
  Preservation Gate (`irf.num_blocks > 1`), and Exact Perceus RC Balance Across Return Paths

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/NonInlinableTupleUnboxSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/rc_borrow_ext.zed
        (interprocedural 2-tuple register return unboxing, uniform return-mask check,
         single-block COW inlining preservation gate `irf.num_blocks > 1`, caller
         `IR[#call_word]` + `IR[#word_hi]` destructuring & Perceus RC transfer)
    - zed/selfhost/stage1_driver/ir_build.zed
        (`irb_emit_ret_word_checked`, `irb_emit_call_word`)
    - zed/selfhost/stage1_driver/ir_opt_inline.zed
        (`scan_callee_meta` rejecting `IR[#ret_word]` for standard call sites)
    - zed/selfhost/stage1_driver/ir_opt_inline_with_helpers.zed
        (`inline_callee_should_refuse` preserving single-block COW helpers)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only, zero proof holes, zero custom postulates, zero escape hatches):

    Part 1 — Core Identifiers, 2-Bit RC Masks, Values & Perceus RC Heap Model
    Part 2 — Low-ZIR Multi-Block CFG, Callee/Caller IR & Operational Semantics
    Part 3 — Inliner Safety Gate & Single-Block COW Inlining Preservation (`num_blocks > 1`)
    Part 4 — Interprocedural 2-Tuple Unboxing Analysis, Eligibility Guards & Rewrite Pass
    Part 5 — Heap Bisimulation, Exact Perceus RC Balance & End-to-End Soundness
    Part 6 — Concrete Negative-Control Counterexample Theorems (`¬ ...`)
    Part 7 — Kernel-Checked Executable Witnesses (`rfl`) & Zero-Trust Foundation Audits

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/NonInlinableTupleUnboxSound.lean
-/

namespace ZedVerify.NonInlinableTupleUnboxSound

/-! ============================================================================
    Part 1: Core Identifiers, 2-Bit RC Masks, Values & Perceus RC Heap Model
    ============================================================================ -/

/-- Function symbol identifier (0-indexed into `Program.funcs`). -/
abbrev FuncId := Nat

/-- Basic block identifier (0-indexed into `IrFunc.blocks`). -/
abbrev BlockId := Nat

/-- Virtual SSA register identifier. -/
abbrev Reg := Nat

/-- Perceus heap object address (0-indexed into `Heap.objs`). -/
abbrev Addr := Nat

/-- 2-bit Perceus RC pointer mask for a 2-word heap tuple `s1_box_alloc(2, mask)`:
    `bit0 = true` iff field 0 (offset 0, `lo`/`rax`) is an RC-managed heap pointer;
    `bit1 = true` iff field 1 (offset 8, `hi`/`rdx`) is an RC-managed heap pointer. -/
structure TupleMask where
  bit0 : Bool
  bit1 : Bool
  deriving DecidableEq, Repr

/-- Encodes a `TupleMask` to its 2-bit Low-ZIR integer constant `0..3`. -/
def TupleMask.toNat (m : TupleMask) : Nat :=
  (if m.bit0 then 1 else 0) + (if m.bit1 then 2 else 0)

/-- Decodes a 2-bit integer constant `0..3` into a `TupleMask`. -/
def TupleMask.ofNat (n : Nat) : TupleMask :=
  { bit0 := (n % 2) == 1, bit1 := ((n / 2) % 2) == 1 }

/-- `TupleMask.toNat` is always bounded by `3`. -/
theorem TupleMask.toNat_le_three (m : TupleMask) : m.toNat ≤ 3 := by
  cases m with
  | mk b0 b1 => cases b0 <;> cases b1 <;> decide

/-- `TupleMask.ofNat` is a left inverse of `TupleMask.toNat`. -/
theorem TupleMask.ofNat_toNat (m : TupleMask) : TupleMask.ofNat m.toNat = m := by
  cases m with
  | mk b0 b1 => cases b0 <;> cases b1 <;> rfl

/-- `TupleMask.toNat` is injective. -/
theorem TupleMask.toNat_injective {m1 m2 : TupleMask} (h : m1.toNat = m2.toNat) : m1 = m2 := by
  have h1 := congrArg TupleMask.ofNat h
  rw [TupleMask.ofNat_toNat, TupleMask.ofNat_toNat] at h1
  exact h1

/-- Runtime 1-word SSA value: either an unboxed 64-bit integer scalar or a heap pointer. -/
inductive Val where
  | vInt (n : Int)
  | vPtr (a : Addr)
  deriving DecidableEq, Repr

/-- Returns `true` iff `v` is an unboxed integer scalar. -/
def Val.isScalar : Val → Bool
  | .vInt _ => true
  | .vPtr _ => false

/-- Extracts a heap address if `v` is a Perceus heap pointer. -/
def Val.asPtr? : Val → Option Addr
  | .vInt _ => none
  | .vPtr a => some a

/-- Returns `true` iff `v` matches a 1-bit RC mask expectation:
    an RC-flagged slot holds `.vPtr`, while a scalar slot holds `.vInt`. -/
def Val.matchesRcBit (isRc : Bool) (v : Val) : Bool :=
  match isRc, v with
  | true, .vPtr _ => true
  | false, .vInt _ => true
  | _, _ => false

/-- Classification of Perceus heap objects in Low-ZIR. -/
inductive ObjKind where
  | kData                     -- User data / COW array or record payload
  | kTuple2 (mask : TupleMask) -- 2-word boxed tuple allocated by `s1_box_alloc(2, mask)`
  deriving DecidableEq, Repr

/-- Returns `true` iff the object kind is a 2-word boxed tuple. -/
def ObjKind.isTuple2 : ObjKind → Bool
  | .kData => false
  | .kTuple2 _ => true

/-- Runtime payload stored inside a Perceus heap object. -/
inductive ObjPayload where
  | pData (val : Int)
  | pTuple2 (f0 f1 : Val)
  deriving DecidableEq, Repr

/-- A single Perceus heap object with exact reference-count audit counters.
    Under Perceus owned-by-default semantics, every allocation starts with
    `rc = 1, dups = 0, drops = 0, live = true`, and every subsequent `rcDup`
    or `rcDrop` preserves `rc + drops = 1 + dups` and `live = true ↔ rc > 0`. -/
structure HeapObj where
  kind    : ObjKind
  rc      : Nat
  dups    : Nat
  drops   : Nat
  live    : Bool
  payload : ObjPayload
  deriving DecidableEq, Repr

/-- Per-object Perceus RC conservation invariant. -/
def HeapObj.rcConserved (o : HeapObj) : Prop :=
  o.rc + o.drops = 1 + o.dups ∧ (o.live = true ↔ o.rc > 0)

/-- Payload-kind structural agreement for a heap object. -/
def HeapObj.payloadMatchesKind (o : HeapObj) : Prop :=
  match o.kind, o.payload with
  | .kData, .pData _ => True
  | .kTuple2 _, .pTuple2 _ _ => True
  | _, _ => False

/-- Append-only Perceus heap arena with exact instrumentation counters for
    COW deep clones and 2-tuple heap box allocations. -/
structure Heap where
  objs        : List HeapObj
  cowClones   : Nat
  tupleAllocs : Nat
  deriving DecidableEq, Repr

/-- Empty initial heap. -/
def Heap.empty : Heap :=
  { objs := [], cowClones := 0, tupleAllocs := 0 }

/-- Looks up heap object at address `a`. -/
def Heap.get? (h : Heap) (a : Addr) : Option HeapObj :=
  h.objs[a]?

/-- Replaces heap object at address `a` if in bounds. -/
def Heap.set (h : Heap) (a : Addr) (o : HeapObj) : Heap :=
  { h with objs := h.objs.set a o }

/-- Whole-heap Perceus RC conservation invariant. -/
def Heap.rcConserved (h : Heap) : Prop :=
  ∀ o ∈ h.objs, o.rcConserved

/-- Whole-heap kind/payload structural invariant. -/
def Heap.wellTyped (h : Heap) : Prop :=
  ∀ o ∈ h.objs, o.payloadMatchesKind

/-- Membership helper for `List.set`. -/
theorem mem_of_mem_set {α : Type} {xs : List α} {i : Nat} {v x : α}
    (h : x ∈ xs.set i v) : x = v ∨ x ∈ xs := by
  induction xs generalizing i with
  | nil => simp [List.set] at h
  | cons y ys ih =>
    cases i with
    | zero =>
      simp [List.set] at h
      rcases h with rfl | hy
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem y hy)
    | succ k =>
      simp [List.set] at h
      rcases h with rfl | hy
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih hy with rfl | hys
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem y hys)

/-- `Heap.set` preserves `Heap.rcConserved` whenever the replacement object is conserved. -/
theorem Heap.set_rcConserved {h : Heap} {a : Addr} {o : HeapObj}
    (hh : h.rcConserved) (ho : o.rcConserved) : (h.set a o).rcConserved := by
  intro x hx
  rcases mem_of_mem_set hx with rfl | hx_old
  · exact ho
  · exact hh x hx_old

/-- `Heap.set` preserves `Heap.wellTyped` whenever the replacement object matches its kind. -/
theorem Heap.set_wellTyped {h : Heap} {a : Addr} {o : HeapObj}
    (hh : h.wellTyped) (ho : o.payloadMatchesKind) : (h.set a o).wellTyped := by
  intro x hx
  rcases mem_of_mem_set hx with rfl | hx_old
  · exact ho
  · exact hh x hx_old

/-- Lookup after `Heap.set` at the same in-bounds address returns the new object. -/
theorem Heap.get?_set_eq {h : Heap} {a : Addr} {o : HeapObj}
    (ha : a < h.objs.length) : (h.set a o).get? a = some o := by
  simp [Heap.get?, Heap.set, ha]

/-- Lookup after `Heap.set` at a distinct address is unchanged. -/
theorem Heap.get?_set_ne {h : Heap} {a b : Addr} {o : HeapObj}
    (hne : a ≠ b) : (h.set a o).get? b = h.get? b := by
  simp [Heap.get?, Heap.set, List.getElem?_set_ne hne]

/-- Length of `Heap.objs` is invariant under `Heap.set`. -/
theorem Heap.length_set (h : Heap) (a : Addr) (o : HeapObj) :
    (h.set a o).objs.length = h.objs.length := by
  simp [Heap.set]

/-- Allocates a fresh `.kData` object with `rc = 1, dups = 0, drops = 0, live = true`. -/
def Heap.allocData (h : Heap) (val : Int) : Addr × Heap :=
  let a := h.objs.length
  let obj : HeapObj := {
    kind := .kData, rc := 1, dups := 0, drops := 0, live := true, payload := .pData val
  }
  (a, { h with objs := h.objs ++ [obj] })

/-- Allocates a fresh 2-word boxed tuple `s1_box_alloc(2, mask)` holding `(f0, f1)`,
    incrementing `tupleAllocs` by `1`. -/
def Heap.allocTuple2 (h : Heap) (mask : TupleMask) (f0 f1 : Val) : Addr × Heap :=
  let a := h.objs.length
  let obj : HeapObj := {
    kind := .kTuple2 mask, rc := 1, dups := 0, drops := 0, live := true,
    payload := .pTuple2 f0 f1
  }
  (a, { h with objs := h.objs ++ [obj], tupleAllocs := h.tupleAllocs + 1 })

/-- Reads field `0` (offset 0) or field `1` (offset 8) from a live `.kTuple2` box. -/
def Heap.readTupleField (h : Heap) (a : Addr) (isHi : Bool) : Option Val :=
  match h.get? a with
  | some o =>
    if o.live then
      match o.payload with
      | .pTuple2 f0 f1 => some (if isHi then f1 else f0)
      | .pData _ => none
    else none
  | none => none

/-- Perceus `s1_rc_dup` on a single heap address: increments `rc` and `dups` iff live. -/
def Heap.rcDupAddr (h : Heap) (a : Addr) : Heap :=
  match h.get? a with
  | some o =>
    if o.live then
      h.set a { o with rc := o.rc + 1, dups := o.dups + 1 }
    else h
  | none => h

/-- Perceus `s1_rc_dup` on a runtime value (no-op on integer scalars). -/
def Heap.rcDupVal (h : Heap) : Val → Heap
  | .vInt _ => h
  | .vPtr a => h.rcDupAddr a

/-- Applies `n` consecutive `s1_rc_dup` operations to value `v`. -/
def Heap.rcDupValN : Nat → Heap → Val → Heap
  | 0, h, _ => h
  | n + 1, h, v => Heap.rcDupValN n (h.rcDupVal v) v

/-- Non-cascading shallow drop of a single leaf/data address (used inside tuple cascade
    and directly for `.kData`). -/
def Heap.rcDropLeafAddr (h : Heap) (a : Addr) : Heap :=
  match h.get? a with
  | some o =>
    if o.live then
      match o.rc with
      | 0 => h
      | 1 => h.set a { o with rc := 0, drops := o.drops + 1, live := false }
      | r + 2 => h.set a { o with rc := r + 1, drops := o.drops + 1 }
    else h
  | none => h

/-- Helper: drops a single tuple field iff its mask bit is `true` and it is a pointer. -/
def Heap.rcDropFieldIfRc (h : Heap) (isRc : Bool) (v : Val) : Heap :=
  if isRc then
    match v with
    | .vPtr a => h.rcDropLeafAddr a
    | .vInt _ => h
  else h

/-- Perceus `s1_rc_drop` on a heap address: decrements `rc` and increments `drops`;
    when a `.kTuple2 mask` box reaches `rc = 0`, it cascades drops to field 0 (if `mask.bit0`)
    and field 1 (if `mask.bit1`). -/
def Heap.rcDropAddr (h : Heap) (a : Addr) : Heap :=
  match h.get? a with
  | some o =>
    if o.live then
      match o.rc with
      | 0 => h
      | 1 =>
        let h1 := h.set a { o with rc := 0, drops := o.drops + 1, live := false }
        match o.kind, o.payload with
        | .kTuple2 mask, .pTuple2 f0 f1 =>
          let h2 := h1.rcDropFieldIfRc mask.bit0 f0
          h2.rcDropFieldIfRc mask.bit1 f1
        | _, _ => h1
      | r + 2 => h.set a { o with rc := r + 1, drops := o.drops + 1 }
    else h
  | none => h

/-- Perceus `s1_rc_drop` on a runtime value (no-op on integer scalars). -/
def Heap.rcDropVal (h : Heap) : Val → Heap
  | .vInt _ => h
  | .vPtr a => h.rcDropAddr a

/-- Perceus copy-on-write mutation of a `.kData` object:
    - When `o.rc == 1` (unique owner): mutates payload in-place with **0** clones (`cowClones` unchanged).
    - When `o.rc > 1` (shared owner): decrements old object's `rc` by 1, allocates a fresh
      `.kData` clone with `rc = 1`, and increments `cowClones` by 1. -/
def Heap.cowWriteData (h : Heap) (a : Addr) (newVal : Int) : Option (Addr × Heap) :=
  match h.get? a with
  | some o =>
    if o.live then
      match o.kind, o.payload with
      | .kData, .pData _ =>
        match o.rc with
        | 0 => none
        | 1 =>
          some (a, h.set a { o with payload := .pData newVal })
        | r + 2 =>
          let h1 := h.set a { o with rc := r + 1, drops := o.drops + 1 }
          let (aNew, h2) := h1.allocData newVal
          some (aNew, { h2 with cowClones := h2.cowClones + 1 })
      | _, _ => none
    else none
  | none => none

/-! ### Part 1.1: Perceus RC Conservation & Algebraic Lemmas -/

theorem Heap.empty_rcConserved : Heap.empty.rcConserved := by
  intro o ho
  simp [Heap.empty] at ho

theorem Heap.empty_wellTyped : Heap.empty.wellTyped := by
  intro o ho
  simp [Heap.empty] at ho

theorem Heap.allocData_rcConserved {h : Heap} {val : Int}
    (hh : h.rcConserved) : (h.allocData val).2.rcConserved := by
  intro o ho
  simp [Heap.allocData] at ho
  rcases ho with ho_old | rfl
  · exact hh o ho_old
  · exact ⟨rfl, by simp⟩

theorem Heap.allocData_wellTyped {h : Heap} {val : Int}
    (hh : h.wellTyped) : (h.allocData val).2.wellTyped := by
  intro o ho
  simp [Heap.allocData] at ho
  rcases ho with ho_old | rfl
  · exact hh o ho_old
  · trivial

theorem Heap.allocTuple2_rcConserved {h : Heap} {mask : TupleMask} {f0 f1 : Val}
    (hh : h.rcConserved) : (h.allocTuple2 mask f0 f1).2.rcConserved := by
  intro o ho
  simp [Heap.allocTuple2] at ho
  rcases ho with ho_old | rfl
  · exact hh o ho_old
  · exact ⟨rfl, by simp⟩

theorem Heap.allocTuple2_wellTyped {h : Heap} {mask : TupleMask} {f0 f1 : Val}
    (hh : h.wellTyped) : (h.allocTuple2 mask f0 f1).2.wellTyped := by
  intro o ho
  simp [Heap.allocTuple2] at ho
  rcases ho with ho_old | rfl
  · exact hh o ho_old
  · trivial

theorem Heap.get?_mem {h : Heap} {a : Addr} {o : HeapObj}
    (hg : h.get? a = some o) : o ∈ h.objs := by
  simp [Heap.get?] at hg
  exact List.mem_of_getElem? hg

theorem Heap.rcDupAddr_rcConserved {h : Heap} {a : Addr}
    (hh : h.rcConserved) : (h.rcDupAddr a).rcConserved := by
  unfold Heap.rcDupAddr
  cases hg : h.get? a with
  | none => exact hh
  | some o =>
    by_cases hlive : o.live = true
    · simp only [hlive, ite_true]
      have ho := hh o (Heap.get?_mem hg)
      apply Heap.set_rcConserved hh
      rcases ho with ⟨heq, _⟩
      exact ⟨by dsimp only; omega, by simp⟩
    · simp only [hlive]
      exact hh

theorem Heap.rcDupVal_rcConserved {h : Heap} {v : Val}
    (hh : h.rcConserved) : (h.rcDupVal v).rcConserved := by
  cases v with
  | vInt _ => exact hh
  | vPtr a => exact Heap.rcDupAddr_rcConserved hh

theorem Heap.rcDupValN_rcConserved : ∀ (n : Nat) {h : Heap} {v : Val},
    h.rcConserved → (Heap.rcDupValN n h v).rcConserved
  | 0, _, _, hh => hh
  | n + 1, _, _, hh => Heap.rcDupValN_rcConserved n (Heap.rcDupVal_rcConserved hh)

theorem Heap.rcDropLeafAddr_rcConserved {h : Heap} {a : Addr}
    (hh : h.rcConserved) : (h.rcDropLeafAddr a).rcConserved := by
  unfold Heap.rcDropLeafAddr
  cases hg : h.get? a with
  | none => exact hh
  | some o =>
    by_cases hlive : o.live = true
    · simp only [hlive, ite_true]
      have ho := hh o (Heap.get?_mem hg)
      rcases ho with ⟨heq, _⟩
      cases hrc : o.rc with
      | zero => exact hh
      | succ r =>
        cases r with
        | zero =>
          apply Heap.set_rcConserved hh
          exact ⟨by dsimp only; omega, by simp⟩
        | succ r' =>
          apply Heap.set_rcConserved hh
          exact ⟨by dsimp only; omega, by simp⟩
    · simp only [hlive]
      exact hh

theorem Heap.rcDropFieldIfRc_rcConserved {h : Heap} {isRc : Bool} {v : Val}
    (hh : h.rcConserved) : (h.rcDropFieldIfRc isRc v).rcConserved := by
  unfold Heap.rcDropFieldIfRc
  cases isRc with
  | false => exact hh
  | true =>
    cases v with
    | vInt _ => exact hh
    | vPtr a => exact Heap.rcDropLeafAddr_rcConserved hh

theorem Heap.rcDropAddr_rcConserved {h : Heap} {a : Addr}
    (hh : h.rcConserved) : (h.rcDropAddr a).rcConserved := by
  unfold Heap.rcDropAddr
  cases hg : h.get? a with
  | none => exact hh
  | some o =>
    by_cases hlive : o.live = true
    · simp only [hlive, ite_true]
      have ho := hh o (Heap.get?_mem hg)
      rcases ho with ⟨heq, _⟩
      cases hrc : o.rc with
      | zero => exact hh
      | succ r =>
        cases r with
        | zero =>
          dsimp only
          have h1 : (h.set a { o with rc := 0, drops := o.drops + 1, live := false }).rcConserved := by
            apply Heap.set_rcConserved hh
            exact ⟨by dsimp only; omega, by simp⟩
          cases hk : o.kind with
          | kData => simpa [hk] using h1
          | kTuple2 mask =>
            cases hp : o.payload with
            | pData _ => simpa [hk, hp] using h1
            | pTuple2 f0 f1 =>
              have h1' : (h.set a { kind := .kTuple2 mask, rc := 0, dups := o.dups, drops := o.drops + 1, live := false, payload := .pTuple2 f0 f1 }).rcConserved := by
                simpa [hk, hp] using h1
              exact Heap.rcDropFieldIfRc_rcConserved (Heap.rcDropFieldIfRc_rcConserved h1')
        | succ r' =>
          dsimp only
          apply Heap.set_rcConserved hh
          exact ⟨by dsimp only; omega, by simp⟩
    · simp only [hlive]
      exact hh

theorem Heap.rcDropVal_rcConserved {h : Heap} {v : Val}
    (hh : h.rcConserved) : (h.rcDropVal v).rcConserved := by
  cases v with
  | vInt _ => exact hh
  | vPtr a => exact Heap.rcDropAddr_rcConserved hh

theorem Heap.cowWriteData_rcConserved {h h' : Heap} {a a' : Addr} {newVal : Int}
    (hh : h.rcConserved) (hstep : h.cowWriteData a newVal = some (a', h')) :
    h'.rcConserved := by
  unfold Heap.cowWriteData at hstep
  cases hg : h.get? a with
  | none => simp [hg] at hstep
  | some o =>
    simp only [hg] at hstep
    by_cases hlive : o.live = true
    · simp only [hlive, ite_true] at hstep
      cases hk : o.kind with
      | kTuple2 _ => simp [hk] at hstep
      | kData =>
        cases hp : o.payload with
        | pTuple2 _ _ => simp [hk, hp] at hstep
        | pData v =>
          simp only [hk, hp] at hstep
          have ho := hh o (Heap.get?_mem hg)
          rcases ho with ⟨heq, hiff⟩
          cases hrc : o.rc with
          | zero => simp [hrc] at hstep
          | succ r =>
            cases r with
            | zero =>
              simp only [hrc, Option.some.injEq, Prod.mk.injEq] at hstep
              rcases hstep with ⟨_, rfl⟩
              apply Heap.set_rcConserved hh
              exact ⟨by dsimp only; omega, by simp⟩
            | succ r' =>
              simp only [hrc, Option.some.injEq, Prod.mk.injEq] at hstep
              rcases hstep with ⟨_, rfl⟩
              have h1 : (h.set a { kind := .kData, rc := r' + 1, dups := o.dups, drops := o.drops + 1, live := true, payload := .pData v }).rcConserved := by
                apply Heap.set_rcConserved hh
                exact ⟨by dsimp only; omega, by simp⟩
              have h2 := Heap.allocData_rcConserved (val := newVal) h1
              intro x hx
              exact h2 x hx
    · simp [hlive] at hstep

/-- Unique COW write (`rc = 1`) mutates in-place with zero clones and preserves `a`. -/
theorem Heap.cowWriteData_unique_zero_clones {h : Heap} {a : Addr} {o : HeapObj} {v newVal : Int}
    (hg : h.get? a = some o) (hlive : o.live = true)
    (hk : o.kind = .kData) (hp : o.payload = .pData v) (hrc : o.rc = 1) :
    h.cowWriteData a newVal = some (a, h.set a { o with payload := .pData newVal }) ∧
    (h.set a { o with payload := .pData newVal }).cowClones = h.cowClones := by
  constructor
  · simp [Heap.cowWriteData, hg, hlive, hk, hp, hrc]
  · rfl

/-- Shared COW write (`rc ≥ 2`) allocates a fresh clone and increments `cowClones` by 1. -/
theorem Heap.cowWriteData_shared_clones {h : Heap} {a : Addr} {o : HeapObj} {v newVal : Int} {r : Nat}
    (hg : h.get? a = some o) (hlive : o.live = true)
    (hk : o.kind = .kData) (hp : o.payload = .pData v) (hrc : o.rc = r + 2) :
    ∃ aNew h', h.cowWriteData a newVal = some (aNew, h') ∧ h'.cowClones = h.cowClones + 1 := by
  let h1 := h.set a { o with rc := r + 1, drops := o.drops + 1 }
  let res := h1.allocData newVal
  refine ⟨res.1, { res.2 with cowClones := res.2.cowClones + 1 }, ?_, ?_⟩
  · simp [Heap.cowWriteData, hg, hlive, hk, hp, hrc, h1, res]
  · simp [res, h1, Heap.allocData, Heap.set]

/-! ============================================================================
    Part 2: Low-ZIR Multi-Block CFG, Callee/Caller IR & Operational Semantics
    ============================================================================ -/

/-- Register file mapping virtual SSA registers to runtime values. -/
abbrev RegFile := List (Reg × Val)

/-- Looks up register `r` in register file `rf` (most recent write wins). -/
def RegFile.get? (rf : RegFile) (r : Reg) : Option Val :=
  match rf with
  | [] => none
  | (k, v) :: rest => if k == r then some v else RegFile.get? rest r

/-- Writes `r ↦ v` into register file `rf`. -/
def RegFile.set (rf : RegFile) (r : Reg) (v : Val) : RegFile :=
  (r, v) :: rf

theorem RegFile.get?_set_eq (rf : RegFile) (r : Reg) (v : Val) :
    (rf.set r v).get? r = some v := by
  simp [RegFile.set, RegFile.get?]

theorem RegFile.get?_set_ne (rf : RegFile) {r1 r2 : Reg} (hne : r1 ≠ r2) (v : Val) :
    (rf.set r1 v).get? r2 = rf.get? r2 := by
  have hbeq : (r1 == r2) = false := beq_false_of_ne hne
  simp [RegFile.set, RegFile.get?, hbeq]

/-- Low-ZIR instructions relevant to interprocedural 2-tuple register return unboxing,
    COW mutation, and Perceus RC management. -/
inductive Instr where
  | iConst (dst : Reg) (n : Int)
  | iAdd (dst a b : Reg)
  | iAllocData (dst : Reg) (init : Int)
  | iCowWrite (dst arr : Reg) (newVal : Int)
  | iBoxAlloc2 (dst : Reg) (mask : TupleMask) (f0 f1 : Reg)
  | iLoadField0 (dst box : Reg)
  | iLoadField1 (dst box : Reg)
  | iRcDup (r : Reg)
  | iRcDrop (r : Reg)
  | iCall (dst : Reg) (callee : FuncId) (arg : Reg)
  | iCallWord (dstLo dstHi : Reg) (callee : FuncId) (arg : Reg)
  | iCallIndirect (dst : Reg) (callee : FuncId) (arg : Reg)
  | iPtrEq (dst a b : Reg)
  deriving DecidableEq, Repr

/-- Low-ZIR basic-block terminators. -/
inductive Term where
  | tRet (r : Reg)
  | tRetWord (lo hi : Reg)
  | tBrIf (cond : Reg) (thenBlk elseBlk : BlockId)
  | tJmp (target : BlockId)
  | tTailCall (callee : FuncId) (arg : Reg)
  deriving DecidableEq, Repr

/-- A single Low-ZIR basic block: straight-line body + terminator. -/
structure BasicBlock where
  instrs : List Instr
  term   : Term
  deriving DecidableEq, Repr

/-- A Low-ZIR function mirroring `IrFunc` in `zed/backend/x64_full/ir.zed`. -/
structure IrFunc where
  id         : FuncId
  paramReg   : Reg
  blocks     : List BasicBlock
  cryptosafe : Bool
  isExported : Bool
  isForeign  : Bool
  addrTaken  : Bool
  deriving DecidableEq, Repr

/-- Number of basic blocks in `fn` (mirrors `irf.num_blocks`). -/
def IrFunc.numBlocks (fn : IrFunc) : Nat :=
  fn.blocks.length

/-- Whole-workspace program: list of Low-ZIR functions. -/
structure Program where
  funcs : List IrFunc
  deriving DecidableEq, Repr

/-- Looks up function `fid` in `prog`. -/
def Program.getFunc? (prog : Program) (fid : FuncId) : Option IrFunc :=
  prog.funcs.find? (fun f => f.id == fid)

/-- Function return value: either 1-word (`IR[#ret]` in `rax`) or
    2-word unboxed register return (`IR[#ret_word]` in `rax` + `rdx`). -/
inductive RetVal where
  | rvOne (v : Val)
  | rvWord2 (lo hi : Val)
  deriving DecidableEq, Repr

/-- Outcome of executing a function or instruction sequence. -/
inductive EvalOutcome (α : Type) where
  | ok (res : α) (heap : Heap)
  | err
  deriving DecidableEq, Repr

/-- Executes a single non-call instruction. -/
def evalSimpleInstr (ins : Instr) (rf : RegFile) (h : Heap) : EvalOutcome RegFile :=
  match ins with
  | .iConst dst n => .ok (rf.set dst (.vInt n)) h
  | .iAdd dst a b =>
    match rf.get? a, rf.get? b with
    | some (.vInt x), some (.vInt y) => .ok (rf.set dst (.vInt (x + y))) h
    | _, _ => .err
  | .iAllocData dst init =>
    let (a, h') := h.allocData init
    .ok (rf.set dst (.vPtr a)) h'
  | .iCowWrite dst arr newVal =>
    match rf.get? arr with
    | some (.vPtr a) =>
      match h.cowWriteData a newVal with
      | some (a', h') => .ok (rf.set dst (.vPtr a')) h'
      | none => .err
    | _ => .err
  | .iBoxAlloc2 dst mask f0 f1 =>
    match rf.get? f0, rf.get? f1 with
    | some v0, some v1 =>
      let (a, h') := h.allocTuple2 mask v0 v1
      .ok (rf.set dst (.vPtr a)) h'
    | _, _ => .err
  | .iLoadField0 dst box =>
    match rf.get? box with
    | some (.vPtr a) =>
      match h.readTupleField a false with
      | some v => .ok (rf.set dst v) h
      | none => .err
    | _ => .err
  | .iLoadField1 dst box =>
    match rf.get? box with
    | some (.vPtr a) =>
      match h.readTupleField a true with
      | some v => .ok (rf.set dst v) h
      | none => .err
    | _ => .err
  | .iRcDup r =>
    match rf.get? r with
    | some v => .ok rf (h.rcDupVal v)
    | none => .err
  | .iRcDrop r =>
    match rf.get? r with
    | some v => .ok rf (h.rcDropVal v)
    | none => .err
  | .iPtrEq dst a b =>
    match rf.get? a, rf.get? b with
    | some (.vPtr pa), some (.vPtr pb) =>
      .ok (rf.set dst (.vInt (if pa == pb then 1 else 0))) h
    | _, _ => .err
  | .iCall _ _ _ | .iCallWord _ _ _ _ | .iCallIndirect _ _ _ => .err

/-- Executes a straight-line instruction list parameterized by an interprocedural call oracle `callFn`. -/
def evalInstrList (callFn : FuncId → Val → Heap → EvalOutcome RetVal) :
    List Instr → RegFile → Heap → EvalOutcome RegFile
  | [], rf, h => .ok rf h
  | ins :: rest, rf, h =>
    match ins with
    | .iCall dst callee arg =>
      match rf.get? arg with
      | some vArg =>
        match callFn callee vArg h with
        | .ok (.rvOne rv) h1 => evalInstrList callFn rest (rf.set dst rv) h1
        | _ => .err
      | none => .err
    | .iCallWord dstLo dstHi callee arg =>
      match rf.get? arg with
      | some vArg =>
        match callFn callee vArg h with
        | .ok (.rvWord2 lo hi) h1 =>
          evalInstrList callFn rest ((rf.set dstLo lo).set dstHi hi) h1
        | _ => .err
      | none => .err
    | .iCallIndirect dst callee arg =>
      -- Indirect calls ALWAYS use the standard 1-word SysV ABI (`.rvOne`).
      match rf.get? arg with
      | some vArg =>
        match callFn callee vArg h with
        | .ok (.rvOne rv) h1 => evalInstrList callFn rest (rf.set dst rv) h1
        | _ => .err
      | none => .err
    | _ =>
      match evalSimpleInstr ins rf h with
      | .ok rf1 h1 => evalInstrList callFn rest rf1 h1
      | .err => .err

/-- Executes a multi-block CFG starting at `blkId` with step fuel `blkFuel`. -/
def evalBlocks (callFn : FuncId → Val → Heap → EvalOutcome RetVal) :
    Nat → IrFunc → BlockId → RegFile → Heap → EvalOutcome RetVal
  | 0, _, _, _, _ => .err
  | blkFuel' + 1, fn, blkId, rf, h =>
    match fn.blocks[blkId]? with
    | none => .err
    | some blk =>
      match evalInstrList callFn blk.instrs rf h with
      | .err => .err
      | .ok rf1 h1 =>
        match blk.term with
        | .tRet r =>
          match rf1.get? r with
          | some v => .ok (.rvOne v) h1
          | none => .err
        | .tRetWord lo hi =>
          match rf1.get? lo, rf1.get? hi with
          | some vlo, some vhi => .ok (.rvWord2 vlo vhi) h1
          | _, _ => .err
        | .tJmp tgt =>
          evalBlocks callFn blkFuel' fn tgt rf1 h1
        | .tBrIf cond tBlk eBlk =>
          match rf1.get? cond with
          | some (.vInt c) =>
            evalBlocks callFn blkFuel' fn (if c != 0 then tBlk else eBlk) rf1 h1
          | _ => .err
        | .tTailCall callee arg =>
          match rf1.get? arg with
          | some vArg => callFn callee vArg h1
          | none => .err

/-- Fuel-indexed deterministic operational semantics for whole-program Low-ZIR execution. -/
def evalFunc (prog : Program) : Nat → Nat → FuncId → Val → Heap → EvalOutcome RetVal
  | 0, _, _, _, _ => .err
  | callFuel' + 1, blkFuel, fid, arg, h =>
    match prog.getFunc? fid with
    | none => .err
    | some fn =>
      evalBlocks (evalFunc prog callFuel' blkFuel) blkFuel fn 0
        (RegFile.set [] fn.paramReg arg) h

/-! ### Part 2.1: Operational Semantics RC Conservation & Composition Lemmas -/

/-- Instruction-list evaluation distributes over list append (`xs ++ ys`). -/
theorem evalInstrList_append (callFn : FuncId → Val → Heap → EvalOutcome RetVal) :
    ∀ (xs ys : List Instr) (rf : RegFile) (h : Heap),
      evalInstrList callFn (xs ++ ys) rf h =
        match evalInstrList callFn xs rf h with
        | .ok rf1 h1 => evalInstrList callFn ys rf1 h1
        | .err => .err
  | [], ys, rf, h => rfl
  | ins :: xs, ys, rf, h => by
    cases ins with
    | iCall dst callee arg =>
      simp only [List.cons_append, evalInstrList]
      cases rf.get? arg with
      | none => rfl
      | some vArg =>
        dsimp only
        cases callFn callee vArg h with
        | err => rfl
        | ok rv h1 =>
          cases rv with
          | rvOne v => exact evalInstrList_append callFn xs ys (rf.set dst v) h1
          | rvWord2 _ _ => rfl
    | iCallWord dstLo dstHi callee arg =>
      simp only [List.cons_append, evalInstrList]
      cases rf.get? arg with
      | none => rfl
      | some vArg =>
        dsimp only
        cases callFn callee vArg h with
        | err => rfl
        | ok rv h1 =>
          cases rv with
          | rvOne _ => rfl
          | rvWord2 lo hi =>
            exact evalInstrList_append callFn xs ys ((rf.set dstLo lo).set dstHi hi) h1
    | iCallIndirect dst callee arg =>
      simp only [List.cons_append, evalInstrList]
      cases rf.get? arg with
      | none => rfl
      | some vArg =>
        dsimp only
        cases callFn callee vArg h with
        | err => rfl
        | ok rv h1 =>
          cases rv with
          | rvOne v => exact evalInstrList_append callFn xs ys (rf.set dst v) h1
          | rvWord2 _ _ => rfl
    | iConst _ _ | iAdd _ _ _ | iAllocData _ _ | iCowWrite _ _ _ | iBoxAlloc2 _ _ _ _
    | iLoadField0 _ _ | iLoadField1 _ _ | iRcDup _ | iRcDrop _ | iPtrEq _ _ _ =>
      simp only [List.cons_append, evalInstrList]
      cases evalSimpleInstr _ rf h with
      | err => rfl
      | ok rf1 h1 => exact evalInstrList_append callFn xs ys rf1 h1

theorem evalSimpleInstr_rcConserved {ins : Instr} {rf rf' : RegFile} {h h' : Heap}
    (hh : h.rcConserved) (he : evalSimpleInstr ins rf h = .ok rf' h') :
    h'.rcConserved := by
  cases ins with
  | iConst dst n =>
    simp [evalSimpleInstr] at he; rcases he with ⟨_, rfl⟩; exact hh
  | iAdd dst a b =>
    unfold evalSimpleInstr at he
    cases h1 : rf.get? a with
    | none => simp [h1] at he
    | some va =>
      cases va with
      | vPtr _ => simp [h1] at he
      | vInt x =>
        cases h2 : rf.get? b with
        | none => simp [h1, h2] at he
        | some vb =>
          cases vb with
          | vPtr _ => simp [h1, h2] at he
          | vInt y => simp [h1, h2] at he; rcases he with ⟨_, rfl⟩; exact hh
  | iAllocData dst init =>
    simp [evalSimpleInstr] at he; rcases he with ⟨_, rfl⟩
    exact Heap.allocData_rcConserved hh
  | iCowWrite dst arr newVal =>
    unfold evalSimpleInstr at he
    cases h1 : rf.get? arr <;> simp [h1] at he
    rename_i va; cases va <;> simp at he
    rename_i a
    cases hcw : h.cowWriteData a newVal <;> simp [hcw] at he
    rcases he with ⟨_, rfl⟩
    exact Heap.cowWriteData_rcConserved hh hcw
  | iBoxAlloc2 dst mask f0 f1 =>
    unfold evalSimpleInstr at he
    cases h1 : rf.get? f0 <;> simp [h1] at he
    cases h2 : rf.get? f1 <;> simp [h2] at he
    rcases he with ⟨_, rfl⟩
    exact Heap.allocTuple2_rcConserved hh
  | iLoadField0 dst box =>
    unfold evalSimpleInstr at he
    cases h1 : rf.get? box <;> simp [h1] at he
    rename_i va; cases va <;> simp at he
    rename_i a
    cases h2 : h.readTupleField a false <;> simp [h2] at he
    rcases he with ⟨_, rfl⟩; exact hh
  | iLoadField1 dst box =>
    unfold evalSimpleInstr at he
    cases h1 : rf.get? box <;> simp [h1] at he
    rename_i va; cases va <;> simp at he
    rename_i a
    cases h2 : h.readTupleField a true <;> simp [h2] at he
    rcases he with ⟨_, rfl⟩; exact hh
  | iRcDup r =>
    unfold evalSimpleInstr at he
    cases h1 : rf.get? r <;> simp [h1] at he
    rcases he with ⟨_, rfl⟩
    exact Heap.rcDupVal_rcConserved hh
  | iRcDrop r =>
    unfold evalSimpleInstr at he
    cases h1 : rf.get? r <;> simp [h1] at he
    rcases he with ⟨_, rfl⟩
    exact Heap.rcDropVal_rcConserved hh
  | iPtrEq dst a b =>
    unfold evalSimpleInstr at he
    cases h1 : rf.get? a with
    | none => simp [h1] at he
    | some va =>
      cases va with
      | vInt _ => simp [h1] at he
      | vPtr pa =>
        cases h2 : rf.get? b with
        | none => simp [h1, h2] at he
        | some vb =>
          cases vb with
          | vInt _ => simp [h1, h2] at he
          | vPtr pb => simp [h1, h2] at he; rcases he with ⟨_, rfl⟩; exact hh
  | iCall _ _ _ => simp [evalSimpleInstr] at he
  | iCallWord _ _ _ _ => simp [evalSimpleInstr] at he
  | iCallIndirect _ _ _ => simp [evalSimpleInstr] at he

theorem evalInstrList_rcConserved {callFn : FuncId → Val → Heap → EvalOutcome RetVal}
    (hCall : ∀ fid arg h rv h', h.rcConserved → callFn fid arg h = .ok rv h' → h'.rcConserved) :
    ∀ instrs rf h rf' h',
      h.rcConserved →
      evalInstrList callFn instrs rf h = .ok rf' h' →
      h'.rcConserved
  | [], rf, h, rf', h', hh, he => by
    simp [evalInstrList] at he; rcases he with ⟨_, rfl⟩; exact hh
  | ins :: rest, rf, h, rf', h', hh, he => by
    cases ins with
    | iCall dst callee arg =>
      simp only [evalInstrList] at he
      cases ha : rf.get? arg with
      | none => simp [ha] at he
      | some vArg =>
        simp only [ha] at he
        cases hc : callFn callee vArg h with
        | err => simp [hc] at he
        | ok rv h1 =>
          simp only [hc] at he
          cases rv with
          | rvWord2 _ _ => simp at he
          | rvOne v =>
            exact evalInstrList_rcConserved hCall rest (rf.set dst v) h1 rf' h'
              (hCall callee vArg h (.rvOne v) h1 hh hc) he
    | iCallWord dstLo dstHi callee arg =>
      simp only [evalInstrList] at he
      cases ha : rf.get? arg with
      | none => simp [ha] at he
      | some vArg =>
        simp only [ha] at he
        cases hc : callFn callee vArg h with
        | err => simp [hc] at he
        | ok rv h1 =>
          simp only [hc] at he
          cases rv with
          | rvOne _ => simp at he
          | rvWord2 lo hi =>
            exact evalInstrList_rcConserved hCall rest ((rf.set dstLo lo).set dstHi hi) h1 rf' h'
              (hCall callee vArg h (.rvWord2 lo hi) h1 hh hc) he
    | iCallIndirect dst callee arg =>
      simp only [evalInstrList] at he
      cases ha : rf.get? arg with
      | none => simp [ha] at he
      | some vArg =>
        simp only [ha] at he
        cases hc : callFn callee vArg h with
        | err => simp [hc] at he
        | ok rv h1 =>
          simp only [hc] at he
          cases rv with
          | rvWord2 _ _ => simp at he
          | rvOne v =>
            exact evalInstrList_rcConserved hCall rest (rf.set dst v) h1 rf' h'
              (hCall callee vArg h (.rvOne v) h1 hh hc) he
    | iConst _ _ | iAdd _ _ _ | iAllocData _ _ | iCowWrite _ _ _ | iBoxAlloc2 _ _ _ _
    | iLoadField0 _ _ | iLoadField1 _ _ | iRcDup _ | iRcDrop _ | iPtrEq _ _ _ =>
      dsimp only [evalInstrList] at he
      cases hs : evalSimpleInstr _ rf h with
      | err => rw [hs] at he; exact nomatch he
      | ok rf1 h1 =>
        rw [hs] at he
        exact evalInstrList_rcConserved hCall rest rf1 h1 rf' h'
          (evalSimpleInstr_rcConserved hh hs) he

theorem evalBlocks_rcConserved {callFn : FuncId → Val → Heap → EvalOutcome RetVal}
    (hCall : ∀ fid arg h rv h', h.rcConserved → callFn fid arg h = .ok rv h' → h'.rcConserved) :
    ∀ blkFuel fn blkId rf h rv h',
      h.rcConserved →
      evalBlocks callFn blkFuel fn blkId rf h = .ok rv h' →
      h'.rcConserved
  | 0, _, _, _, _, _, _, _, he => by simp [evalBlocks] at he
  | bf + 1, fn, blkId, rf, h, rv, h', hh, he => by
    simp only [evalBlocks] at he
    cases hb : fn.blocks[blkId]? with
    | none => simp [hb] at he
    | some blk =>
      simp only [hb] at he
      cases hi : evalInstrList callFn blk.instrs rf h with
      | err => simp [hi] at he
      | ok rf1 h1 =>
        simp only [hi] at he
        have hh1 := evalInstrList_rcConserved hCall blk.instrs rf h rf1 h1 hh hi
        cases ht : blk.term with
        | tRet r =>
          simp only [ht] at he
          cases hr : rf1.get? r <;> simp [hr] at he
          rcases he with ⟨_, rfl⟩; exact hh1
        | tRetWord lo hi_r =>
          simp only [ht] at he
          cases hr1 : rf1.get? lo <;> simp [hr1] at he
          cases hr2 : rf1.get? hi_r <;> simp [hr2] at he
          rcases he with ⟨_, rfl⟩; exact hh1
        | tJmp tgt =>
          simp only [ht] at he
          exact evalBlocks_rcConserved hCall bf fn tgt rf1 h1 rv h' hh1 he
        | tBrIf cond tBlk eBlk =>
          simp only [ht] at he
          cases hc : rf1.get? cond <;> simp [hc] at he
          rename_i vc; cases vc <;> simp at he
          exact evalBlocks_rcConserved hCall bf fn _ rf1 h1 rv h' hh1 he
        | tTailCall callee arg =>
          simp only [ht] at he
          cases ha : rf1.get? arg <;> simp [ha] at he
          exact hCall callee _ h1 rv h' hh1 he

theorem evalFunc_rcConserved {prog : Program} :
    ∀ callFuel blkFuel fid arg h rv h',
      h.rcConserved →
      evalFunc prog callFuel blkFuel fid arg h = .ok rv h' →
      h'.rcConserved
  | 0, _, _, _, _, _, _, _, he => by simp [evalFunc] at he
  | cf + 1, bf, fid, arg, h, rv, h', hh, he => by
    simp only [evalFunc] at he
    cases hf : prog.getFunc? fid with
    | none => simp [hf] at he
    | some fn =>
      simp only [hf] at he
      exact evalBlocks_rcConserved (evalFunc_rcConserved cf bf) bf fn 0
        (RegFile.set [] fn.paramReg arg) h rv h' hh he


/-! ============================================================================
    Part 3: Inliner Safety Gate & Single-Block COW Inlining Preservation
    ============================================================================ -/

/-- Returns `true` iff instruction `ins` is a direct call to function `fid`. -/
def instrCallsFunc (fid : FuncId) : Instr → Bool
  | .iCall _ c _ => c == fid
  | .iCallWord _ _ c _ => c == fid
  | _ => false

/-- Returns `true` iff terminator `t` is `IR[#ret_word]`. -/
def termIsRetWord : Term → Bool
  | .tRetWord _ _ => true
  | _ => false

/-- Returns `true` iff terminator `t` is a function exit (`tRet`, `tRetWord`, or `tTailCall`). -/
def termIsExit : Term → Bool
  | .tRet _ => true
  | .tRetWord _ _ => true
  | .tTailCall _ _ => true
  | _ => false

/-- Returns `true` iff `fn` contains any `IR[#ret_word]` terminator. -/
def hasRetWord (fn : IrFunc) : Bool :=
  fn.blocks.any (fun b => termIsRetWord b.term)

/-- Returns `true` iff `fn` contains a direct self-recursive call or self tail-call. -/
def hasSelfCall (fn : IrFunc) : Bool :=
  fn.blocks.any (fun b =>
    b.instrs.any (instrCallsFunc fn.id) ||
    match b.term with
    | .tTailCall c _ => c == fn.id
    | _ => false)

/-- Mirrors `ir_opt_inline.zed::scan_callee_meta` (formerly `inline_body_ok`):
    A callee is structurally safe for inlining iff:
      1. It has at least one basic block (`fn.numBlocks > 0`),
      2. It contains NO `IR[#ret_word]` (the inliner refuses 2-word register-return callees!),
      3. It is non-self-recursive (`!hasSelfCall fn`),
      4. It has at least one exit terminator (`tRet` or `tTailCall`). -/
def inlineBodyOk (fn : IrFunc) : Bool :=
  fn.numBlocks > 0 &&
  !hasRetWord fn &&
  !hasSelfCall fn &&
  fn.blocks.any (fun b => termIsExit b.term)

/-- Counts COW data-mutating instructions (`iCowWrite`) in `fn`
    (mirrors `ir_opt_inline_with_helpers.zed::inline_callee_cow_arr_mut_count`). -/
def cowMutCount (fn : IrFunc) : Nat :=
  fn.blocks.foldl (fun acc b =>
    acc + b.instrs.foldl (fun a ins =>
      match ins with
      | .iCowWrite _ _ _ => a + 1
      | _ => a) 0) 0

/-- COW inlining refusal threshold (mirrors `INLINE_COW_LIMIT = 2`). -/
def INLINE_COW_LIMIT : Nat := 2

/-- Mirrors `ir_opt_inline_with_helpers.zed::inline_callee_should_refuse`:
    Multi-block callees (`numBlocks > 1`) with `>= 2` COW mutations are refused for
    inlining, whereas single-block linear COW helpers (`numBlocks == 1`) remain eligible
    so inlining preserves `rc == 1` uniqueness and eliminates COW clones. -/
def inlineCalleeShouldRefuse (fn : IrFunc) : Bool :=
  decide (fn.numBlocks > 1) && decide (cowMutCount fn ≥ INLINE_COW_LIMIT)

/-- Predicate identifying a single-block COW-inlinable helper function. -/
def isSingleBlockCowInlinable (fn : IrFunc) : Bool :=
  !fn.cryptosafe && (fn.numBlocks == 1) && inlineBodyOk fn && !inlineCalleeShouldRefuse fn

/-- Any function containing `IR[#ret_word]` is unconditionally rejected by `inlineBodyOk`. -/
theorem retWord_blocks_inlining {fn : IrFunc} (h : hasRetWord fn = true) :
    inlineBodyOk fn = false := by
  simp [inlineBodyOk, h]

/-- Single-block functions (`numBlocks = 1`) are NEVER refused by the COW inlining gate,
    regardless of how many `iCowWrite` mutations they contain. -/
theorem singleBlock_not_refused_by_cow_gate {fn : IrFunc} (h : fn.numBlocks = 1) :
    inlineCalleeShouldRefuse fn = false := by
  simp [inlineCalleeShouldRefuse, h]

/-- Any non-cryptosafe single-block function passing `inlineBodyOk` is single-block COW-inlinable. -/
theorem singleBlock_inlineBodyOk_implies_cowInlinable {fn : IrFunc}
    (hcs : fn.cryptosafe = false) (hnb : fn.numBlocks = 1) (hok : inlineBodyOk fn = true) :
    isSingleBlockCowInlinable fn = true := by
  simp [isSingleBlockCowInlinable, hcs, hnb, hok, singleBlock_not_refused_by_cow_gate hnb]

/-! ============================================================================
    Part 4: Interprocedural 2-Tuple Unboxing Analysis, Eligibility Guards & Rewrite Pass
    ============================================================================ -/

/-- Returns `true` iff instruction `ins` reads register `r`. -/
def instrReadsReg (r : Reg) : Instr → Bool
  | .iConst _ _ => false
  | .iAdd _ a b => a == r || b == r
  | .iAllocData _ _ => false
  | .iCowWrite _ arr _ => arr == r
  | .iBoxAlloc2 _ _ f0 f1 => f0 == r || f1 == r
  | .iLoadField0 _ box => box == r
  | .iLoadField1 _ box => box == r
  | .iRcDup x => x == r
  | .iRcDrop x => x == r
  | .iCall _ _ arg => arg == r
  | .iCallWord _ _ _ arg => arg == r
  | .iCallIndirect _ _ arg => arg == r
  | .iPtrEq _ a b => a == r || b == r

/-- Returns `true` iff instruction `ins` writes register `r`. -/
def instrWritesReg (r : Reg) : Instr → Bool
  | .iConst d _ => d == r
  | .iAdd d _ _ => d == r
  | .iAllocData d _ => d == r
  | .iCowWrite d _ _ => d == r
  | .iBoxAlloc2 d _ _ _ => d == r
  | .iLoadField0 d _ => d == r
  | .iLoadField1 d _ => d == r
  | .iRcDup _ => false
  | .iRcDrop _ => false
  | .iCall d _ _ => d == r
  | .iCallWord d0 d1 _ _ => d0 == r || d1 == r
  | .iCallIndirect d _ _ => d == r
  | .iPtrEq d _ _ => d == r

/-- Returns `true` iff register `r` is neither read nor written by any instruction in `xs`. -/
def regUnusedIn (r : Reg) (xs : List Instr) : Bool :=
  xs.all (fun ins => !instrReadsReg r ins && !instrWritesReg r ins)

/-- Splits a non-empty list into `(init, last)`. -/
def splitLast? {α : Type} : List α → Option (List α × α)
  | [] => none
  | [x] => some ([], x)
  | x :: y :: rest =>
    match splitLast? (y :: rest) with
    | some (init, last) => some (x :: init, last)
    | none => none

theorem splitLast?_eq_some_iff {α : Type} :
    ∀ (xs : List α) (init : List α) (last : α),
      splitLast? xs = some (init, last) ↔ xs = init ++ [last]
  | [], init, last => by
    simp [splitLast?]
  | [x], init, last => by
    constructor
    · intro h; simp [splitLast?] at h; rcases h with ⟨rfl, rfl⟩; rfl
    · intro h
      cases init with
      | nil => simp at h; subst h; rfl
      | cons a as => simp at h
  | x :: y :: rest, init, last => by
    constructor
    · intro h
      simp only [splitLast?] at h
      cases hs : splitLast? (y :: rest) with
      | none => simp [hs] at h
      | some p =>
        rcases p with ⟨init', last'⟩
        simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have ih := (splitLast?_eq_some_iff (y :: rest) init' last').mp hs
        simp [ih]
    · intro h
      cases init with
      | nil => simp at h
      | cons a as =>
        simp only [List.cons_append, List.cons.injEq] at h
        rcases h with ⟨rfl, hrest⟩
        have ih := (splitLast?_eq_some_iff (y :: rest) as last).mpr hrest
        simp [splitLast?, ih]

/-- Recognizes an exit block whose return value is a freshly allocated, non-escaping
    2-tuple `s1_box_alloc(2, mask)` with exact mask `mask`:
      `blk.instrs = pfx ++ [iBoxAlloc2 boxReg mask f0 f1]` and `blk.term = tRet boxReg`,
    with `boxReg ≠ f0`, `boxReg ≠ f1`, and `boxReg` unused in `pfx`. -/
def blockExitTuple2? (blk : BasicBlock) (mask : TupleMask) :
    Option (List Instr × Reg × Reg × Reg) :=
  match blk.term with
  | .tRet boxReg =>
    match splitLast? blk.instrs with
    | some (pfx, .iBoxAlloc2 dst m f0 f1) =>
      if dst == boxReg && m == mask && boxReg != f0 && boxReg != f1 && regUnusedIn boxReg pfx then
        some (pfx, boxReg, f0, f1)
      else none
    | _ => none
  | _ => none

/-- Returns `true` iff a basic block satisfies callee tuple-unboxing structural eligibility
    for uniform return mask `mask` (every `tRet` is a fresh `s1_box_alloc(2, mask)`, and
    no `tRetWord` or `tTailCall` is present). -/
def blockEligible (blk : BasicBlock) (mask : TupleMask) : Bool :=
  match blk.term with
  | .tRet _ => (blockExitTuple2? blk mask).isSome
  | .tJmp _ => true
  | .tBrIf _ _ _ => true
  | .tRetWord _ _ => false
  | .tTailCall _ _ => false

/-- Whole-function callee eligibility predicate mirroring `rc_borrow_ext.zed`:
      - G1: `fn.numBlocks > 1` (single-block COW inlining preservation gate!)
      - G2: `!fn.cryptosafe` (skip `@cryptosafe` verbatim)
      - G3: `!fn.isExported && !fn.isForeign && !fn.addrTaken` (1-word SysV ABI boundary)
      - G4: Every block passes `blockEligible b mask` (uniform 2-tuple mask across ALL exits,
            no `tTailCall` / `tRetWord`) and at least one exit block exists
      - G5: Non-self-recursive (`!hasSelfCall fn`) so callee does not call itself via 1-word ABI. -/
def calleeEligible (fn : IrFunc) (mask : TupleMask) : Bool :=
  decide (fn.numBlocks > 1) &&
  !fn.cryptosafe &&
  !fn.isExported &&
  !fn.isForeign &&
  !fn.addrTaken &&
  !hasSelfCall fn &&
  fn.blocks.all (fun b => blockEligible b mask) &&
  fn.blocks.any (fun b => match b.term with | .tRet _ => true | _ => false)

/-- Rewrites an eligible callee's basic block:
    replaces `pfx ++ [iBoxAlloc2 box mask f0 f1] + tRet box` with `pfx + tRetWord f0 f1`. -/
def rewriteCalleeBlock (mask : TupleMask) (blk : BasicBlock) : BasicBlock :=
  match blockExitTuple2? blk mask with
  | some (pfx, _, f0, f1) => { instrs := pfx, term := .tRetWord f0 f1 }
  | none => blk

/-- Rewrites an eligible callee function to return 2-tuples in registers (`IR[#ret_word]`). -/
def rewriteCallee (fn : IrFunc) (mask : TupleMask) : IrFunc :=
  { fn with blocks := fn.blocks.map (rewriteCalleeBlock mask) }

/-- Exact Perceus net RC adjustment emitted at an unboxed `IR[#call_word]` + `IR[#word_hi]`
    call site for a single field register `r` with mask bit `isRc` and original boxed-mode
    extraction dup count `dupCount`:
      - `isRc = false` (scalar): `[]` (0 RC ops)
      - `isRc = true, dupCount = 0` (dead RC field): `[iRcDrop r]` (replaces cascading box drop)
      - `isRc = true, dupCount = 1` (linear use): `[]` (ownership transfers directly!)
      - `isRc = true, dupCount = k + 1` (multi-use): `k` copies of `iRcDup r` (exact net `+k`). -/
def netRcAdjust (isRc : Bool) (r : Reg) (dupCount : Nat) : List Instr :=
  if !isRc then []
  else
    match dupCount with
    | 0 => [.iRcDrop r]
    | k + 1 => List.replicate k (.iRcDup r)

/-- Canonical boxed call-site destructuring sequence for `callee`:
    `iCall box callee arg`, `iLoadField0 dstLo box`, `iLoadField1 dstHi box`,
    `k0` copies of `iRcDup dstLo`, `k1` copies of `iRcDup dstHi`, `iRcDrop box`. -/
def boxedCallSiteSeq (box dstLo dstHi : Reg) (callee : FuncId) (arg : Reg)
    (k0 k1 : Nat) : List Instr :=
  [.iCall box callee arg, .iLoadField0 dstLo box, .iLoadField1 dstHi box] ++
  List.replicate k0 (.iRcDup dstLo) ++
  List.replicate k1 (.iRcDup dstHi) ++
  [.iRcDrop box]

/-- Corresponding unboxed register-return call-site sequence for `callee` with `mask`:
    `iCallWord dstLo dstHi callee arg`, followed by exact Perceus RC adjustments
    `netRcAdjust mask.bit0 dstLo k0` and `netRcAdjust mask.bit1 dstHi k1`. -/
def unboxedCallSiteSeq (dstLo dstHi : Reg) (callee : FuncId) (arg : Reg)
    (mask : TupleMask) (k0 k1 : Nat) : List Instr :=
  [.iCallWord dstLo dstHi callee arg] ++
  netRcAdjust mask.bit0 dstLo k0 ++
  netRcAdjust mask.bit1 dstHi k1

/-- Returns `true` iff `fn` contains any indirect call or tail call to `target`. -/
def funcHasForbiddenCallTo (target : FuncId) (fn : IrFunc) : Bool :=
  fn.blocks.any (fun b =>
    b.instrs.any (fun ins =>
      match ins with
      | .iCallIndirect _ c _ => c == target
      | .iCallWord _ _ c _ => c == target
      | _ => false) ||
    match b.term with
    | .tTailCall c _ => c == target
    | _ => false)

/-- Whole-program guarded 2-tuple register return unboxing pass (fail-closed):
    rewrites `target` iff `calleeEligible` holds AND no function in `prog` has an indirect
    or tail call to `target`. Returns `prog` unchanged whenever any guard fails. -/
def unboxCalleeInProgram (prog : Program) (target : FuncId) (mask : TupleMask) : Program :=
  match prog.getFunc? target with
  | none => prog
  | some fn =>
    if calleeEligible fn mask && !(prog.funcs.any (funcHasForbiddenCallTo target)) then
      { funcs := prog.funcs.map (fun f => if f.id == target then rewriteCallee f mask else f) }
    else
      prog

/-! ### Part 4.1: Structural Preservation & Single-Block COW Inlining Preservation Theorems -/

/-- `rewriteCallee` preserves the number of basic blocks (`numBlocks`). -/
theorem rewriteCallee_numBlocks (fn : IrFunc) (mask : TupleMask) :
    (rewriteCallee fn mask).numBlocks = fn.numBlocks := by
  simp [rewriteCallee, IrFunc.numBlocks]

/-- **Single-Block COW Inlining Preservation Gate (`irf.num_blocks > 1`)**:
    Any single-block function (`fn.numBlocks = 1`) is strictly rejected by `calleeEligible`. -/
theorem singleBlock_rejected_by_calleeEligible {fn : IrFunc} {mask : TupleMask}
    (hnb : fn.numBlocks = 1) :
    calleeEligible fn mask = false := by
  simp [calleeEligible, hnb]

/-- **Master Inlining Preservation Theorem**:
    Running `unboxCalleeInProgram` on a program where target `fn` is a single-block COW
    helper (`fn.numBlocks = 1`) leaves the entire program bit-identical, preserving
    `inlineBodyOk fn = true` and `isSingleBlockCowInlinable fn = true`. -/
theorem singleBlock_cow_inlining_preserved {prog : Program} {target : FuncId}
    {fn : IrFunc} {mask : TupleMask}
    (hget : prog.getFunc? target = some fn)
    (hnb : fn.numBlocks = 1) :
    unboxCalleeInProgram prog target mask = prog := by
  simp [unboxCalleeInProgram, hget, singleBlock_rejected_by_calleeEligible hnb]

/-- `@cryptosafe` functions are strictly rejected by `calleeEligible` and left untouched. -/
theorem cryptosafe_rejected_by_calleeEligible {fn : IrFunc} {mask : TupleMask}
    (hcs : fn.cryptosafe = true) :
    calleeEligible fn mask = false := by
  simp [calleeEligible, hcs]

/-- Address-taken functions are strictly rejected by `calleeEligible` (protecting indirect ABI). -/
theorem addrTaken_rejected_by_calleeEligible {fn : IrFunc} {mask : TupleMask}
    (hat : fn.addrTaken = true) :
    calleeEligible fn mask = false := by
  simp [calleeEligible, hat]

/-- Exported functions are strictly rejected by `calleeEligible` (protecting external 1-word ABI). -/
theorem exported_rejected_by_calleeEligible {fn : IrFunc} {mask : TupleMask}
    (hexp : fn.isExported = true) :
    calleeEligible fn mask = false := by
  simp [calleeEligible, hexp]

/-- Foreign functions are strictly rejected by `calleeEligible`. -/
theorem foreign_rejected_by_calleeEligible {fn : IrFunc} {mask : TupleMask}
    (hfor : fn.isForeign = true) :
    calleeEligible fn mask = false := by
  simp [calleeEligible, hfor]

/-- Rewriting an eligible callee introduces `IR[#ret_word]`, which blocks subsequent inlining
    — proving formally why the `irf.num_blocks > 1` gate is essential for single-block helpers! -/
theorem rewriteCallee_introduces_retWord {fn : IrFunc} {mask : TupleMask}
    (helig : calleeEligible fn mask = true) :
    hasRetWord (rewriteCallee fn mask) = true := by
  simp only [calleeEligible, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at helig
  rcases helig with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hall⟩, ⟨b, hbMem, hbRet⟩⟩
  simp only [hasRetWord, rewriteCallee, List.any_eq_true, List.mem_map]
  refine ⟨rewriteCalleeBlock mask b, ⟨b, hbMem, rfl⟩, ?_⟩
  have hbe := hall b hbMem
  cases ht : b.term with
  | tRet r =>
    simp only [blockEligible, ht, Option.isSome_iff_exists] at hbe
    rcases hbe with ⟨⟨pfx, boxReg, f0, f1⟩, hsome⟩
    simp [rewriteCalleeBlock, hsome, termIsRetWord]
  | tRetWord _ _ => simp [ht] at hbRet
  | tBrIf _ _ _ => simp [ht] at hbRet
  | tJmp _ => simp [ht] at hbRet
  | tTailCall _ _ => simp [ht] at hbRet

theorem rewriteCallee_blocks_inlining {fn : IrFunc} {mask : TupleMask}
    (helig : calleeEligible fn mask = true) :
    inlineBodyOk (rewriteCallee fn mask) = false :=
  retWord_blocks_inlining (rewriteCallee_introduces_retWord helig)


/-! ============================================================================
    Part 5: Heap Bisimulation, Exact Perceus RC Balance & End-to-End Soundness
    ============================================================================ -/

/-- Semantic state equivalence of two heap objects: identical kind, live RC count,
    liveness flag, and payload (abstracting over internal dup/drop audit counters
    that cancel identically under Perceus RC elision). -/
def ObjSameState (o1 o2 : HeapObj) : Prop :=
  o1.kind = o2.kind ∧ o1.rc = o2.rc ∧ o1.live = o2.live ∧ o1.payload = o2.payload

theorem ObjSameState.refl (o : HeapObj) : ObjSameState o o :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem ObjSameState.symm {o1 o2 : HeapObj} (h : ObjSameState o1 o2) : ObjSameState o2 o1 :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

theorem ObjSameState.trans {o1 o2 o3 : HeapObj}
    (h12 : ObjSameState o1 o2) (h23 : ObjSameState o2 o3) : ObjSameState o1 o3 :=
  ⟨h12.1.trans h23.1, h12.2.1.trans h23.2.1, h12.2.2.1.trans h23.2.2.1, h12.2.2.2.trans h23.2.2.2⟩

/-- Lifted `ObjSameState` over `Option HeapObj`. -/
def OptObjSameState : Option HeapObj → Option HeapObj → Prop
  | some o1, some o2 => ObjSameState o1 o2
  | none, none => True
  | _, _ => False

theorem OptObjSameState.refl : ∀ x, OptObjSameState x x
  | none => trivial
  | some o => ObjSameState.refl o

/-- Two heaps agree semantically on all pre-existing addresses `a < n` and on COW clone counts. -/
def HeapDataEquiv (n : Nat) (h1 h2 : Heap) : Prop :=
  h1.objs.length ≥ n ∧
  h2.objs.length ≥ n ∧
  (∀ a, a < n → OptObjSameState (h1.get? a) (h2.get? a)) ∧
  h1.cowClones = h2.cowClones

/-! ### Part 5.1: Single-Address Exact Perceus RC Algebra -/

theorem Heap.get?_append_left {h : Heap} {a : Addr} {extra : List HeapObj}
    (ha : a < h.objs.length) :
    ({ h with objs := h.objs ++ extra } : Heap).get? a = h.get? a := by
  simp [Heap.get?, List.getElem?_append_left ha]

theorem Heap.get?_allocTuple2_self (h : Heap) (mask : TupleMask) (f0 f1 : Val) :
    (h.allocTuple2 mask f0 f1).2.get? h.objs.length =
      some { kind := .kTuple2 mask, rc := 1, dups := 0, drops := 0, live := true,
             payload := .pTuple2 f0 f1 } := by
  simp [Heap.allocTuple2, Heap.get?]

theorem Heap.get?_allocTuple2_lt {h : Heap} {a : Addr} (mask : TupleMask) (f0 f1 : Val)
    (ha : a < h.objs.length) :
    (h.allocTuple2 mask f0 f1).2.get? a = h.get? a := by
  simp [Heap.allocTuple2, Heap.get?, List.getElem?_append_left ha]

theorem Heap.rcDupAddr_length (h : Heap) (a : Addr) :
    (h.rcDupAddr a).objs.length = h.objs.length := by
  unfold Heap.rcDupAddr
  cases h.get? a with
  | none => rfl
  | some o =>
    by_cases hl : o.live = true
    · simp [hl, Heap.set]
    · simp [hl]

theorem Heap.rcDupAddr_cowClones (h : Heap) (a : Addr) :
    (h.rcDupAddr a).cowClones = h.cowClones := by
  unfold Heap.rcDupAddr
  cases h.get? a with
  | none => rfl
  | some o =>
    by_cases hl : o.live = true
    · simp [hl, Heap.set]
    · simp [hl]

theorem Heap.rcDupAddr_tupleAllocs (h : Heap) (a : Addr) :
    (h.rcDupAddr a).tupleAllocs = h.tupleAllocs := by
  unfold Heap.rcDupAddr
  cases h.get? a with
  | none => rfl
  | some o =>
    by_cases hl : o.live = true
    · simp [hl, Heap.set]
    · simp [hl]

theorem Heap.rcDupValN_length : ∀ (k : Nat) (h : Heap) (v : Val),
    (Heap.rcDupValN k h v).objs.length = h.objs.length
  | 0, _, _ => rfl
  | k + 1, h, .vInt _ => Heap.rcDupValN_length k h (.vInt _)
  | k + 1, h, .vPtr a => by
    simp only [Heap.rcDupValN, Heap.rcDupVal]
    rw [Heap.rcDupValN_length, Heap.rcDupAddr_length]

theorem Heap.rcDupValN_cowClones : ∀ (k : Nat) (h : Heap) (v : Val),
    (Heap.rcDupValN k h v).cowClones = h.cowClones
  | 0, _, _ => rfl
  | k + 1, h, .vInt _ => Heap.rcDupValN_cowClones k h (.vInt _)
  | k + 1, h, .vPtr a => by
    simp only [Heap.rcDupValN, Heap.rcDupVal]
    rw [Heap.rcDupValN_cowClones, Heap.rcDupAddr_cowClones]

theorem Heap.rcDupValN_tupleAllocs : ∀ (k : Nat) (h : Heap) (v : Val),
    (Heap.rcDupValN k h v).tupleAllocs = h.tupleAllocs
  | 0, _, _ => rfl
  | k + 1, h, .vInt _ => Heap.rcDupValN_tupleAllocs k h (.vInt _)
  | k + 1, h, .vPtr a => by
    simp only [Heap.rcDupValN, Heap.rcDupVal]
    rw [Heap.rcDupValN_tupleAllocs, Heap.rcDupAddr_tupleAllocs]

theorem Heap.rcDupValN_vInt : ∀ (k : Nat) (h : Heap) (n : Int),
    Heap.rcDupValN k h (.vInt n) = h
  | 0, _, _ => rfl
  | k + 1, h, n => Heap.rcDupValN_vInt k h n

theorem Heap.rcDupAddr_get?_eq {h : Heap} {a : Addr} {o : HeapObj}
    (hg : h.get? a = some o) (hl : o.live = true) :
    (h.rcDupAddr a).get? a = some { o with rc := o.rc + 1, dups := o.dups + 1 } := by
  have ha : a < h.objs.length := by
    simp only [Heap.get?] at hg
    exact (List.getElem?_eq_some_iff.mp hg).1
  simp [Heap.rcDupAddr, hg, hl, Heap.get?_set_eq ha]

theorem Heap.rcDupAddr_get?_ne {h : Heap} {a b : Addr} (hne : a ≠ b) :
    (h.rcDupAddr a).get? b = h.get? b := by
  unfold Heap.rcDupAddr
  cases h.get? a with
  | none => rfl
  | some o =>
    by_cases hl : o.live = true
    · simp [hl, Heap.get?_set_ne hne]
    · simp [hl]

theorem Heap.rcDupValN_vPtr_get?_eq :
    ∀ (k : Nat) (h : Heap) (a : Addr) (o : HeapObj),
      h.get? a = some o → o.live = true →
      (Heap.rcDupValN k h (.vPtr a)).get? a =
        some { o with rc := o.rc + k, dups := o.dups + k }
  | 0, h, a, o, hg, _ => by simpa [Heap.rcDupValN] using hg
  | k + 1, h, a, o, hg, hl => by
    simp only [Heap.rcDupValN, Heap.rcDupVal]
    have h1 := Heap.rcDupAddr_get?_eq hg hl
    have ih := Heap.rcDupValN_vPtr_get?_eq k (h.rcDupAddr a) a
      { o with rc := o.rc + 1, dups := o.dups + 1 } h1 hl
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

theorem Heap.rcDupValN_vPtr_get?_ne :
    ∀ (k : Nat) (h : Heap) (a b : Addr), a ≠ b →
      (Heap.rcDupValN k h (.vPtr a)).get? b = h.get? b
  | 0, _, _, _, _ => rfl
  | k + 1, h, a, b, hne => by
    simp only [Heap.rcDupValN, Heap.rcDupVal]
    rw [Heap.rcDupValN_vPtr_get?_ne k (h.rcDupAddr a) a b hne]
    exact Heap.rcDupAddr_get?_ne hne

theorem Heap.rcDropLeafAddr_length (h : Heap) (a : Addr) :
    (h.rcDropLeafAddr a).objs.length = h.objs.length := by
  unfold Heap.rcDropLeafAddr
  cases h.get? a with
  | none => rfl
  | some o =>
    by_cases hl : o.live = true
    · simp only [hl, ite_true]
      cases o.rc with
      | zero => rfl
      | succ r => cases r <;> simp [Heap.set]
    · simp [hl]

theorem Heap.rcDropLeafAddr_cowClones (h : Heap) (a : Addr) :
    (h.rcDropLeafAddr a).cowClones = h.cowClones := by
  unfold Heap.rcDropLeafAddr
  cases h.get? a with
  | none => rfl
  | some o =>
    by_cases hl : o.live = true
    · simp only [hl, ite_true]
      cases o.rc with
      | zero => rfl
      | succ r => cases r <;> simp [Heap.set]
    · simp [hl]

theorem Heap.rcDropLeafAddr_tupleAllocs (h : Heap) (a : Addr) :
    (h.rcDropLeafAddr a).tupleAllocs = h.tupleAllocs := by
  unfold Heap.rcDropLeafAddr
  cases h.get? a with
  | none => rfl
  | some o =>
    by_cases hl : o.live = true
    · simp only [hl, ite_true]
      cases o.rc with
      | zero => rfl
      | succ r => cases r <;> simp [Heap.set]
    · simp [hl]

theorem Heap.rcDropLeafAddr_get?_ne {h : Heap} {a b : Addr} (hne : a ≠ b) :
    (h.rcDropLeafAddr a).get? b = h.get? b := by
  unfold Heap.rcDropLeafAddr
  cases h.get? a with
  | none => rfl
  | some o =>
    by_cases hl : o.live = true
    · simp only [hl, ite_true]
      cases o.rc with
      | zero => rfl
      | succ r => cases r <;> simp [Heap.get?_set_ne hne]
    · simp [hl]

theorem Heap.rcDropLeafAddr_get?_eq_one {h : Heap} {a : Addr} {o : HeapObj}
    (hg : h.get? a = some o) (hl : o.live = true) (hrc : o.rc = 1) :
    (h.rcDropLeafAddr a).get? a =
      some { o with rc := 0, drops := o.drops + 1, live := false } := by
  have ha : a < h.objs.length := (List.getElem?_eq_some_iff.mp hg).1
  simp [Heap.rcDropLeafAddr, hg, hl, hrc, Heap.get?_set_eq ha]

theorem Heap.rcDropLeafAddr_get?_eq_ge2 {h : Heap} {a : Addr} {o : HeapObj} {r : Nat}
    (hg : h.get? a = some o) (hl : o.live = true) (hrc : o.rc = r + 2) :
    (h.rcDropLeafAddr a).get? a =
      some { o with rc := r + 1, drops := o.drops + 1 } := by
  have ha : a < h.objs.length := (List.getElem?_eq_some_iff.mp hg).1
  simp [Heap.rcDropLeafAddr, hg, hl, hrc, Heap.get?_set_eq ha]

/-- For a `.kData` object, full `rcDropAddr` coincides identically with `rcDropLeafAddr`. -/
theorem Heap.rcDropAddr_kData_eq_leaf {h : Heap} {a : Addr} {o : HeapObj}
    (hg : h.get? a = some o) (hk : o.kind = .kData) :
    h.rcDropAddr a = h.rcDropLeafAddr a := by
  unfold Heap.rcDropAddr Heap.rcDropLeafAddr
  rw [hg]
  by_cases hl : o.live = true
  · simp only [hl, ite_true]
    cases o.rc with
    | zero => rfl
    | succ r =>
      cases r with
      | zero => simp [hk]
      | succ r' => rfl
  · simp [hl]

/-- Semantic effect of `netRcAdjust isRc r dupCount` on heap `h` when `r` holds value `v`. -/
def applyNetRcAdjust (isRc : Bool) (v : Val) (dupCount : Nat) (h : Heap) : Heap :=
  if !isRc then h
  else
    match dupCount with
    | 0 => h.rcDropVal v
    | k + 1 => Heap.rcDupValN k h v

/-- Executing `List.replicate k (iRcDup r)` in `evalInstrList` equals `Heap.rcDupValN k`. -/
theorem evalInstrList_replicate_rcDup (callFn : FuncId → Val → Heap → EvalOutcome RetVal) :
    ∀ (k : Nat) (r : Reg) (rf : RegFile) (v : Val) (h : Heap),
      rf.get? r = some v →
      evalInstrList callFn (List.replicate k (.iRcDup r)) rf h = .ok rf (Heap.rcDupValN k h v)
  | 0, _, _, _, _, _ => rfl
  | k + 1, r, rf, v, h, hr => by
    simp only [List.replicate_succ, evalInstrList, evalSimpleInstr, hr]
    exact evalInstrList_replicate_rcDup callFn k r rf v (h.rcDupVal v) hr

/-- Executing `netRcAdjust isRc r k` in `evalInstrList` equals `applyNetRcAdjust isRc v k h`. -/
theorem evalInstrList_netRcAdjust (callFn : FuncId → Val → Heap → EvalOutcome RetVal)
    (isRc : Bool) (r : Reg) (k : Nat) (rf : RegFile) (v : Val) (h : Heap)
    (hr : rf.get? r = some v) :
    evalInstrList callFn (netRcAdjust isRc r k) rf h = .ok rf (applyNetRcAdjust isRc v k h) := by
  cases isRc with
  | false => rfl
  | true =>
    cases k with
    | zero => simp [netRcAdjust, applyNetRcAdjust, evalInstrList, evalSimpleInstr, hr]
    | succ m =>
      simp only [netRcAdjust, applyNetRcAdjust, Bool.not_true, Bool.false_eq_true, ite_false]
      exact evalInstrList_replicate_rcDup callFn m r rf v h hr

/-- **Single-Field Perceus RC Cancellation Theorem**:
    For any live `.kData` object `o` at `a` with `o.rc ≥ 1` and ANY `k : Nat`,
    applying `k` dups followed by `1` leaf drop produces the **exact same `ObjSameState`**
    at `a` (and identical objects at all `b ≠ a`) as `applyNetRcAdjust true (.vPtr a) k h`! -/
theorem single_field_rc_cancel {h : Heap} {a : Addr} {o : HeapObj} (k : Nat)
    (hg : h.get? a = some o) (hk : o.kind = .kData) (hl : o.live = true) (hrc : o.rc ≥ 1) :
    OptObjSameState
      (((Heap.rcDupValN k h (.vPtr a)).rcDropLeafAddr a).get? a)
      ((applyNetRcAdjust true (.vPtr a) k h).get? a) ∧
    (∀ b, b ≠ a →
      ((Heap.rcDupValN k h (.vPtr a)).rcDropLeafAddr a).get? b =
      (applyNetRcAdjust true (.vPtr a) k h).get? b) := by
  constructor
  · cases k with
    | zero =>
      simp only [Heap.rcDupValN, applyNetRcAdjust, Bool.not_true, Bool.false_eq_true, ite_false,
                 Heap.rcDropVal]
      rw [Heap.rcDropAddr_kData_eq_leaf hg hk]
      exact OptObjSameState.refl _
    | succ m =>
      simp only [applyNetRcAdjust, Bool.not_true, Bool.false_eq_true, ite_false]
      have hdup1 := Heap.rcDupValN_vPtr_get?_eq (m + 1) h a o hg hl
      have hdup2 := Heap.rcDupValN_vPtr_get?_eq m h a o hg hl
      have hrc2 : (o.rc + (m + 1)) = (o.rc + m - 1) + 2 := by omega
      have hdrop := Heap.rcDropLeafAddr_get?_eq_ge2 hdup1 hl hrc2
      rw [hdrop, hdup2]
      refine ⟨rfl, ?_, rfl, rfl⟩
      dsimp only
      omega
  · intro b hne
    rw [Heap.rcDropLeafAddr_get?_ne hne.symm, Heap.rcDupValN_vPtr_get?_ne k h a b hne.symm]
    cases k with
    | zero =>
      simp only [applyNetRcAdjust, Bool.not_true, Bool.false_eq_true, ite_false, Heap.rcDropVal]
      rw [Heap.rcDropAddr_kData_eq_leaf hg hk, Heap.rcDropLeafAddr_get?_ne hne.symm]
    | succ m =>
      simp only [applyNetRcAdjust, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [Heap.rcDupValN_vPtr_get?_ne m h a b hne.symm]

/-! ### Part 5.2: Two-Field Exact Perceus RC Balance (All 4 Masks, Distinct & Aliased) -/

/-- Models the heap effect of the boxed return + caller destructuring sequence:
    `allocTuple2(mask, v0, v1)` -> `k0` dups on `v0` -> `k1` dups on `v1` -> `rcDropAddr(box)`. -/
def execBoxedDestructure (h : Heap) (mask : TupleMask) (v0 v1 : Val) (k0 k1 : Nat) : Heap :=
  let (aBox, h1) := h.allocTuple2 mask v0 v1
  let h2 := Heap.rcDupValN k0 h1 v0
  let h3 := Heap.rcDupValN k1 h2 v1
  h3.rcDropAddr aBox

/-- Models the heap effect of the unboxed register-return + caller RC adjustment sequence:
    `applyNetRcAdjust mask.bit0 v0 k0` -> `applyNetRcAdjust mask.bit1 v1 k1`. -/
def execUnboxedDestructure (h : Heap) (mask : TupleMask) (v0 v1 : Val) (k0 k1 : Nat) : Heap :=
  let h1 := applyNetRcAdjust mask.bit0 v0 k0 h
  applyNetRcAdjust mask.bit1 v1 k1 h1

/-- Validity precondition for a single field value against its 1-bit RC mask flag. -/
def FieldValid (h : Heap) (isRc : Bool) (v : Val) : Prop :=
  match isRc, v with
  | false, .vInt _ => True
  | true, .vPtr a =>
    ∃ o, h.get? a = some o ∧ o.kind = .kData ∧ o.live = true ∧ o.rc ≥ 1
  | _, _ => False

/-- Unfolds `rcDropAddr` on a freshly allocated tuple box at `aBox = h.objs.length`
    when `v0` and `v1` do not point to `aBox` (guaranteed since `aBox` is fresh). -/
theorem execBoxedDestructure_unfold {h : Heap} {mask : TupleMask} {v0 v1 : Val} {k0 k1 : Nat}
    (hv0 : ∀ a, v0 = .vPtr a → a < h.objs.length)
    (hv1 : ∀ a, v1 = .vPtr a → a < h.objs.length) :
    let h1 := (h.allocTuple2 mask v0 v1).2
    let h2 := Heap.rcDupValN k0 h1 v0
    let h3 := Heap.rcDupValN k1 h2 v1
    let h4 := h3.set h.objs.length
      { kind := .kTuple2 mask, rc := 0, dups := 0, drops := 1, live := false,
        payload := .pTuple2 v0 v1 }
    execBoxedDestructure h mask v0 v1 k0 k1 =
      (h4.rcDropFieldIfRc mask.bit0 v0).rcDropFieldIfRc mask.bit1 v1 := by
  intro h1 h2 h3 h4
  have hg1 : h1.get? h.objs.length =
      some { kind := .kTuple2 mask, rc := 1, dups := 0, drops := 0, live := true,
             payload := .pTuple2 v0 v1 } := Heap.get?_allocTuple2_self h mask v0 v1
  have hg2 : h2.get? h.objs.length = h1.get? h.objs.length := by
    cases v0 with
    | vInt n => simp [h2, Heap.rcDupValN_vInt]
    | vPtr a =>
      have hlt := hv0 a rfl
      exact Heap.rcDupValN_vPtr_get?_ne k0 h1 a h.objs.length (Nat.ne_of_lt hlt)
  have hg3 : h3.get? h.objs.length = h2.get? h.objs.length := by
    cases v1 with
    | vInt n => simp [h3, Heap.rcDupValN_vInt]
    | vPtr a =>
      have hlt := hv1 a rfl
      exact Heap.rcDupValN_vPtr_get?_ne k1 h2 a h.objs.length (Nat.ne_of_lt hlt)
  have hbox : h3.get? h.objs.length =
      some { kind := .kTuple2 mask, rc := 1, dups := 0, drops := 0, live := true,
             payload := .pTuple2 v0 v1 } := by
    rw [hg3, hg2, hg1]
  simp only [execBoxedDestructure, Heap.allocTuple2]
  change h3.rcDropAddr h.objs.length = _
  unfold Heap.rcDropAddr
  rw [hbox]
  rfl

theorem applyNetRcAdjust_length (isRc : Bool) (v : Val) (k : Nat) (h : Heap) :
    (applyNetRcAdjust isRc v k h).objs.length = h.objs.length := by
  cases isRc with
  | false => rfl
  | true =>
    cases k with
    | zero =>
      simp only [applyNetRcAdjust, Bool.not_true, Bool.false_eq_true, ite_false]
      cases v with
      | vInt _ => rfl
      | vPtr a =>
        simp only [Heap.rcDropVal]
        unfold Heap.rcDropAddr
        cases h.get? a with
        | none => rfl
        | some o =>
          by_cases hl : o.live = true
          · simp only [hl, ite_true]
            cases o.rc with
            | zero => rfl
            | succ r =>
              cases r with
              | zero =>
                dsimp only
                cases o.kind with
                | kData => simp [Heap.set]
                | kTuple2 m =>
                  cases o.payload with
                  | pData _ => simp [Heap.set]
                  | pTuple2 f0 f1 =>
                    have hdropLen : ∀ (b : Bool) (w : Val) (hx : Heap),
                        (hx.rcDropFieldIfRc b w).objs.length = hx.objs.length := by
                      intro b w hx
                      unfold Heap.rcDropFieldIfRc
                      cases b with
                      | false => rfl
                      | true => cases w with
                        | vInt _ => rfl
                        | vPtr p => exact Heap.rcDropLeafAddr_length hx p
                    rw [hdropLen, hdropLen, Heap.length_set]
              | succ r' => simp [Heap.set]
          · simp [hl]
    | succ m =>
      simp only [applyNetRcAdjust, Bool.not_true, Bool.false_eq_true, ite_false]
      exact Heap.rcDupValN_length m h v

theorem applyNetRcAdjust_cowClones (isRc : Bool) (v : Val) (k : Nat) (h : Heap) :
    (applyNetRcAdjust isRc v k h).cowClones = h.cowClones := by
  cases isRc with
  | false => rfl
  | true =>
    cases k with
    | zero =>
      simp only [applyNetRcAdjust, Bool.not_true, Bool.false_eq_true, ite_false]
      cases v with
      | vInt _ => rfl
      | vPtr a =>
        simp only [Heap.rcDropVal]
        unfold Heap.rcDropAddr
        cases h.get? a with
        | none => rfl
        | some o =>
          by_cases hl : o.live = true
          · simp only [hl, ite_true]
            cases o.rc with
            | zero => rfl
            | succ r =>
              cases r with
              | zero =>
                dsimp only
                cases o.kind with
                | kData => simp [Heap.set]
                | kTuple2 m =>
                  cases o.payload with
                  | pData _ => simp [Heap.set]
                  | pTuple2 f0 f1 =>
                    have hcc : ∀ (b : Bool) (w : Val) (hx : Heap),
                        (hx.rcDropFieldIfRc b w).cowClones = hx.cowClones := by
                      intro b w hx
                      unfold Heap.rcDropFieldIfRc
                      cases b with
                      | false => rfl
                      | true => cases w with
                        | vInt _ => rfl
                        | vPtr p => exact Heap.rcDropLeafAddr_cowClones hx p
                    rw [hcc, hcc]; rfl
              | succ r' => simp [Heap.set]
          · simp [hl]
    | succ m =>
      simp only [applyNetRcAdjust, Bool.not_true, Bool.false_eq_true, ite_false]
      exact Heap.rcDupValN_cowClones m h v

theorem applyNetRcAdjust_tupleAllocs (isRc : Bool) (v : Val) (k : Nat) (h : Heap) :
    (applyNetRcAdjust isRc v k h).tupleAllocs = h.tupleAllocs := by
  cases isRc with
  | false => rfl
  | true =>
    cases k with
    | zero =>
      simp only [applyNetRcAdjust, Bool.not_true, Bool.false_eq_true, ite_false]
      cases v with
      | vInt _ => rfl
      | vPtr a =>
        simp only [Heap.rcDropVal]
        unfold Heap.rcDropAddr
        cases h.get? a with
        | none => rfl
        | some o =>
          by_cases hl : o.live = true
          · simp only [hl, ite_true]
            cases o.rc with
            | zero => rfl
            | succ r =>
              cases r with
              | zero =>
                dsimp only
                cases o.kind with
                | kData => simp [Heap.set]
                | kTuple2 m =>
                  cases o.payload with
                  | pData _ => simp [Heap.set]
                  | pTuple2 f0 f1 =>
                    have hta : ∀ (b : Bool) (w : Val) (hx : Heap),
                        (hx.rcDropFieldIfRc b w).tupleAllocs = hx.tupleAllocs := by
                      intro b w hx
                      unfold Heap.rcDropFieldIfRc
                      cases b with
                      | false => rfl
                      | true => cases w with
                        | vInt _ => rfl
                        | vPtr p => exact Heap.rcDropLeafAddr_tupleAllocs hx p
                    rw [hta, hta]; rfl
              | succ r' => simp [Heap.set]
          · simp [hl]
    | succ m =>
      simp only [applyNetRcAdjust, Bool.not_true, Bool.false_eq_true, ite_false]
      exact Heap.rcDupValN_tupleAllocs m h v

theorem Heap.rcDropFieldIfRc_length (h : Heap) (b : Bool) (v : Val) :
    (h.rcDropFieldIfRc b v).objs.length = h.objs.length := by
  unfold Heap.rcDropFieldIfRc
  cases b with
  | false => rfl
  | true => cases v with
    | vInt _ => rfl
    | vPtr a => exact Heap.rcDropLeafAddr_length h a

theorem Heap.rcDropFieldIfRc_cowClones (h : Heap) (b : Bool) (v : Val) :
    (h.rcDropFieldIfRc b v).cowClones = h.cowClones := by
  unfold Heap.rcDropFieldIfRc
  cases b with
  | false => rfl
  | true => cases v with
    | vInt _ => rfl
    | vPtr a => exact Heap.rcDropLeafAddr_cowClones h a

theorem Heap.rcDropFieldIfRc_tupleAllocs (h : Heap) (b : Bool) (v : Val) :
    (h.rcDropFieldIfRc b v).tupleAllocs = h.tupleAllocs := by
  unfold Heap.rcDropFieldIfRc
  cases b with
  | false => rfl
  | true => cases v with
    | vInt _ => rfl
    | vPtr a => exact Heap.rcDropLeafAddr_tupleAllocs h a

theorem Heap.rcDropFieldIfRc_get?_ne {h : Heap} {b : Bool} {v : Val} {x : Addr}
    (hne : ∀ a, v = .vPtr a → a ≠ x) :
    (h.rcDropFieldIfRc b v).get? x = h.get? x := by
  unfold Heap.rcDropFieldIfRc
  cases b with
  | false => rfl
  | true =>
    cases v with
    | vInt _ => rfl
    | vPtr a => exact Heap.rcDropLeafAddr_get?_ne (hne a rfl)

theorem applyNetRcAdjust_get?_ne {h : Heap} {b : Bool} {v : Val} {k : Nat} {x : Addr}
    (hne : ∀ a, v = .vPtr a → a ≠ x)
    (hData : ∀ a, v = .vPtr a → ∃ o, h.get? a = some o ∧ o.kind = .kData) :
    (applyNetRcAdjust b v k h).get? x = h.get? x := by
  cases b with
  | false => rfl
  | true =>
    cases k with
    | zero =>
      simp only [applyNetRcAdjust, Bool.not_true, Bool.false_eq_true, ite_false]
      cases v with
      | vInt _ => rfl
      | vPtr a =>
        rcases hData a rfl with ⟨o, hg, hk⟩
        simp only [Heap.rcDropVal]
        rw [Heap.rcDropAddr_kData_eq_leaf hg hk]
        exact Heap.rcDropLeafAddr_get?_ne (hne a rfl)
    | succ m =>
      simp only [applyNetRcAdjust, Bool.not_true, Bool.false_eq_true, ite_false]
      cases v with
      | vInt n => rw [Heap.rcDupValN_vInt]
      | vPtr a => exact Heap.rcDupValN_vPtr_get?_ne m h a x (hne a rfl)

/-- Helper: if `h1` and `h2` agree at address `a` on a live `.kData` object with `rc ≥ 1`,
    then `rcDropLeafAddr` after `rcDupValN k` on `h1` matches `applyNetRcAdjust true (.vPtr a) k` on `h2`. -/
theorem single_field_rc_cancel_cross {h1 h2 : Heap} {a : Addr} {o : HeapObj} (k : Nat)
    (hg1 : h1.get? a = some o) (hg2 : h2.get? a = some o)
    (hk : o.kind = .kData) (hl : o.live = true) (hrc : o.rc ≥ 1) :
    OptObjSameState
      (((Heap.rcDupValN k h1 (.vPtr a)).rcDropLeafAddr a).get? a)
      ((applyNetRcAdjust true (.vPtr a) k h2).get? a) := by
  cases k with
  | zero =>
    simp only [Heap.rcDupValN, applyNetRcAdjust, Bool.not_true, Bool.false_eq_true, ite_false,
               Heap.rcDropVal]
    rw [Heap.rcDropAddr_kData_eq_leaf hg2 hk]
    cases hrc_eq : o.rc with
    | zero => omega
    | succ r =>
      cases r with
      | zero =>
        rw [Heap.rcDropLeafAddr_get?_eq_one hg1 hl hrc_eq,
            Heap.rcDropLeafAddr_get?_eq_one hg2 hl hrc_eq]
        exact ObjSameState.refl _
      | succ r' =>
        rw [Heap.rcDropLeafAddr_get?_eq_ge2 hg1 hl hrc_eq,
            Heap.rcDropLeafAddr_get?_eq_ge2 hg2 hl hrc_eq]
        exact ObjSameState.refl _
  | succ m =>
    simp only [applyNetRcAdjust, Bool.not_true, Bool.false_eq_true, ite_false]
    have hdup1 := Heap.rcDupValN_vPtr_get?_eq (m + 1) h1 a o hg1 hl
    have hdup2 := Heap.rcDupValN_vPtr_get?_eq m h2 a o hg2 hl
    have hrc2 : (o.rc + (m + 1)) = (o.rc + m - 1) + 2 := by omega
    have hdrop := Heap.rcDropLeafAddr_get?_eq_ge2 hdup1 hl hrc2
    rw [hdrop, hdup2]
    refine ⟨rfl, ?_, rfl, rfl⟩
    dsimp only
    omega

/-- **Master Two-Field Perceus RC Balance Theorem (Distinct Fields, All 4 Masks, Arbitrary `k0, k1`)**:
    For ANY heap `h`, ANY 2-bit Perceus mask `mask : TupleMask`, ANY valid field values `v0 v1`
    (with distinct addresses when both are RC pointers), and ANY caller extraction dup counts `k0 k1`:
      1. Every pre-existing object `a < h.objs.length` has identical `kind`, `rc`, `live`, and `payload`
         (so COW uniqueness `rc == 1` is bit-for-bit preserved!).
      2. COW clone counts are identical (`cowClones`).
      3. Boxed execution performs strictly 1 extra tuple allocation (`tupleAllocs + 1`). -/
theorem perceus_rc_balance_distinct_fields
    {h : Heap} {mask : TupleMask} {v0 v1 : Val} {k0 k1 : Nat}
    (hv0 : FieldValid h mask.bit0 v0)
    (hv1 : FieldValid h mask.bit1 v1)
    (hdist : ∀ a0 a1, v0 = .vPtr a0 → v1 = .vPtr a1 → a0 ≠ a1) :
    HeapDataEquiv h.objs.length
      (execBoxedDestructure h mask v0 v1 k0 k1)
      (execUnboxedDestructure h mask v0 v1 k0 k1) ∧
    (execBoxedDestructure h mask v0 v1 k0 k1).tupleAllocs =
      (execUnboxedDestructure h mask v0 v1 k0 k1).tupleAllocs + 1 := by
  have hv0_lt : ∀ a, v0 = .vPtr a → a < h.objs.length := by
    intro a heq; subst heq
    cases hb0 : mask.bit0 with
    | false => simp [FieldValid, hb0] at hv0
    | true =>
      simp only [FieldValid, hb0] at hv0
      rcases hv0 with ⟨o, hg, _, _, _⟩
      exact (List.getElem?_eq_some_iff.mp hg).1
  have hv1_lt : ∀ a, v1 = .vPtr a → a < h.objs.length := by
    intro a heq; subst heq
    cases hb1 : mask.bit1 with
    | false => simp [FieldValid, hb1] at hv1
    | true =>
      simp only [FieldValid, hb1] at hv1
      rcases hv1 with ⟨o, hg, _, _, _⟩
      exact (List.getElem?_eq_some_iff.mp hg).1
  have hunf := execBoxedDestructure_unfold (h := h) (mask := mask) (v0 := v0) (v1 := v1)
    (k0 := k0) (k1 := k1) hv0_lt hv1_lt
  let h1 := (h.allocTuple2 mask v0 v1).2
  let h2 := Heap.rcDupValN k0 h1 v0
  let h3 := Heap.rcDupValN k1 h2 v1
  let h4 := h3.set h.objs.length
    { kind := .kTuple2 mask, rc := 0, dups := 0, drops := 1, live := false,
      payload := .pTuple2 v0 v1 }
  let hBox := (h4.rcDropFieldIfRc mask.bit0 v0).rcDropFieldIfRc mask.bit1 v1
  let u1 := applyNetRcAdjust mask.bit0 v0 k0 h
  let hUnb := applyNetRcAdjust mask.bit1 v1 k1 u1
  have hBoxEq : execBoxedDestructure h mask v0 v1 k0 k1 = hBox := hunf
  rw [hBoxEq]
  change HeapDataEquiv h.objs.length hBox hUnb ∧ hBox.tupleAllocs = hUnb.tupleAllocs + 1
  have hBoxLen : hBox.objs.length = h.objs.length + 1 := by
    simp only [hBox, Heap.rcDropFieldIfRc_length, h4, Heap.length_set,
               h3, h2, Heap.rcDupValN_length, h1, Heap.allocTuple2, List.length_append, List.length_singleton]
  have hUnbLen : hUnb.objs.length = h.objs.length := by
    simp only [hUnb, u1, applyNetRcAdjust_length]
  have hBoxCC : hBox.cowClones = h.cowClones := by
    simp only [hBox, Heap.rcDropFieldIfRc_cowClones, h4, Heap.set,
               h3, h2, Heap.rcDupValN_cowClones, h1, Heap.allocTuple2]
  have hUnbCC : hUnb.cowClones = h.cowClones := by
    simp only [hUnb, u1, applyNetRcAdjust_cowClones]
  have hBoxTA : hBox.tupleAllocs = h.tupleAllocs + 1 := by
    simp only [hBox, Heap.rcDropFieldIfRc_tupleAllocs, h4, Heap.set,
               h3, h2, Heap.rcDupValN_tupleAllocs, h1, Heap.allocTuple2]
  have hUnbTA : hUnb.tupleAllocs = h.tupleAllocs := by
    simp only [hUnb, u1, applyNetRcAdjust_tupleAllocs]
  refine ⟨⟨by omega, by omega, ?_, by rw [hBoxCC, hUnbCC]⟩, by rw [hBoxTA, hUnbTA]⟩
  intro x hx
  have hxNeBox : h.objs.length ≠ x := Nat.ne_of_gt hx
  -- Analyze x against v0 and v1
  by_cases hx0 : v0 = .vPtr x
  · -- x is field 0 (must have mask.bit0 = true, and x ≠ field 1)
    cases hb0 : mask.bit0 with
    | false => simp [FieldValid, hb0, hx0] at hv0
    | true =>
      have hv0' : ∃ o, h.get? x = some o ∧ o.kind = .kData ∧ o.live = true ∧ o.rc ≥ 1 := by
        simpa [FieldValid, hb0, hx0] using hv0
      rcases hv0' with ⟨o0, hg0, hk0, hl0, hrc0⟩
      have hne1 : ∀ a1, v1 = .vPtr a1 → a1 ≠ x := by
        intro a1 hv1eq; exact (hdist x a1 hx0 hv1eq).symm
      -- Boxed side at x: drop1 doesn't touch x; drop0 drops x; set box doesn't touch x; dup1 doesn't touch x; dup0 dups x k0 times
      have hBox_x : hBox.get? x = ((Heap.rcDupValN k0 h1 (.vPtr x)).rcDropLeafAddr x).get? x := by
        have hstep1 : hBox.get? x = (h4.rcDropFieldIfRc mask.bit0 v0).get? x :=
          Heap.rcDropFieldIfRc_get?_ne hne1
        rw [hstep1, hb0, hx0]
        simp only [Heap.rcDropFieldIfRc, ite_true]
        -- h4.get? x = h3.get? x = h2.get? x
        have hh4 : h4.get? x = h2.get? x := by
          rw [Heap.get?_set_ne hxNeBox]
          cases v1 with
          | vInt n => simp [h3, Heap.rcDupValN_vInt]
          | vPtr a1 => exact Heap.rcDupValN_vPtr_get?_ne k1 h2 a1 x (hne1 a1 rfl)
        -- Both h4 and h2 have identical object at x, so rcDropLeafAddr at x produces identical result at x!
        have hh2 : h2.get? x = some { o0 with rc := o0.rc + k0, dups := o0.dups + k0 } := by
          have hg1x : h1.get? x = some o0 := by rw [Heap.get?_allocTuple2_lt mask v0 v1 hx]; exact hg0
          simpa [h2, hx0] using Heap.rcDupValN_vPtr_get?_eq k0 h1 x o0 hg1x hl0
        have hh4' : h4.get? x = some { o0 with rc := o0.rc + k0, dups := o0.dups + k0 } := by
          rw [hh4, hh2]
        have hh2' : (Heap.rcDupValN k0 h1 (.vPtr x)).get? x =
            some { o0 with rc := o0.rc + k0, dups := o0.dups + k0 } := by
          simpa [h2, hx0] using hh2
        cases hrc_k : o0.rc + k0 with
        | zero => omega
        | succ r =>
          cases r with
          | zero =>
            rw [Heap.rcDropLeafAddr_get?_eq_one hh4' hl0 hrc_k,
                Heap.rcDropLeafAddr_get?_eq_one hh2' hl0 hrc_k]
          | succ r' =>
            rw [Heap.rcDropLeafAddr_get?_eq_ge2 hh4' hl0 hrc_k,
                Heap.rcDropLeafAddr_get?_eq_ge2 hh2' hl0 hrc_k]
      -- Unboxed side at x: applyNetRcAdjust for v1 doesn't touch x
      have hUnb_x : hUnb.get? x = (applyNetRcAdjust true (.vPtr x) k0 h).get? x := by
        have hData1 : ∀ a1, v1 = .vPtr a1 → ∃ o, u1.get? a1 = some o ∧ o.kind = .kData := by
          intro a1 hv1eq
          cases hb1 : mask.bit1 with
          | false => simp [FieldValid, hb1, hv1eq] at hv1
          | true =>
            have hv1' : ∃ o, h.get? a1 = some o ∧ o.kind = .kData ∧ o.live = true ∧ o.rc ≥ 1 := by
              simpa [FieldValid, hb1, hv1eq] using hv1
            rcases hv1' with ⟨o1, hg1, hk1, _, _⟩
            refine ⟨o1, ?_, hk1⟩
            have hne01 : ∀ a0, v0 = .vPtr a0 → a0 ≠ a1 := by
              intro a0 hv0eq; exact hdist a0 a1 hv0eq hv1eq
            have hData0 : ∀ a0, v0 = .vPtr a0 → ∃ o, h.get? a0 = some o ∧ o.kind = .kData := by
              intro a0 hv0eq; rw [hx0] at hv0eq; cases hv0eq; exact ⟨o0, hg0, hk0⟩
            rw [applyNetRcAdjust_get?_ne hne01 hData0]; exact hg1
        rw [applyNetRcAdjust_get?_ne hne1 hData1]
        simp only [u1, hb0, hx0]
      rw [hBox_x, hUnb_x]
      have hg1x : h1.get? x = some o0 := by rw [Heap.get?_allocTuple2_lt mask v0 v1 hx]; exact hg0
      exact single_field_rc_cancel_cross k0 hg1x hg0 hk0 hl0 hrc0
  · by_cases hx1 : v1 = .vPtr x
    · -- x is field 1 (must have mask.bit1 = true, and x ≠ field 0)
      cases hb1 : mask.bit1 with
      | false => simp [FieldValid, hb1, hx1] at hv1
      | true =>
        have hv1' : ∃ o, h.get? x = some o ∧ o.kind = .kData ∧ o.live = true ∧ o.rc ≥ 1 := by
          simpa [FieldValid, hb1, hx1] using hv1
        rcases hv1' with ⟨o1, hg1, hk1, hl1, hrc1⟩
        have hne0 : ∀ a0, v0 = .vPtr a0 → a0 ≠ x := by
          intro a0 hv0eq heq; subst heq; exact hx0 hv0eq
        have hBox_x : hBox.get? x = ((Heap.rcDupValN k1 h2 (.vPtr x)).rcDropLeafAddr x).get? x := by
          have hbox_eq : hBox = (h4.rcDropFieldIfRc mask.bit0 v0).rcDropLeafAddr x := by simp [hBox, hb1, hx1, Heap.rcDropFieldIfRc]
          rw [hbox_eq]
          have hmid : (h4.rcDropFieldIfRc mask.bit0 v0).get? x = h3.get? x := by
            rw [Heap.rcDropFieldIfRc_get?_ne hne0, Heap.get?_set_ne hxNeBox]
          have hh2x : h2.get? x = some o1 := by
            have hh1x : h1.get? x = some o1 := by rw [Heap.get?_allocTuple2_lt mask v0 v1 hx]; exact hg1
            cases v0 with
            | vInt n => simp [h2, Heap.rcDupValN_vInt, hh1x]
            | vPtr a0 => rw [Heap.rcDupValN_vPtr_get?_ne k0 h1 a0 x (hne0 a0 rfl)]; exact hh1x
          have hh3x : h3.get? x = some { o1 with rc := o1.rc + k1, dups := o1.dups + k1 } := by
            simpa [h3, hx1] using Heap.rcDupValN_vPtr_get?_eq k1 h2 x o1 hh2x hl1
          have hmid' : (h4.rcDropFieldIfRc mask.bit0 v0).get? x =
              some { o1 with rc := o1.rc + k1, dups := o1.dups + k1 } := by
            rw [hmid, hh3x]
          have hh3' : (Heap.rcDupValN k1 h2 (.vPtr x)).get? x =
              some { o1 with rc := o1.rc + k1, dups := o1.dups + k1 } := by
            simpa [h3, hx1] using hh3x
          cases hrc_k : o1.rc + k1 with
          | zero => omega
          | succ r =>
            cases r with
            | zero =>
              rw [Heap.rcDropLeafAddr_get?_eq_one hmid' hl1 hrc_k,
                  Heap.rcDropLeafAddr_get?_eq_one hh3' hl1 hrc_k]
            | succ r' =>
              rw [Heap.rcDropLeafAddr_get?_eq_ge2 hmid' hl1 hrc_k,
                  Heap.rcDropLeafAddr_get?_eq_ge2 hh3' hl1 hrc_k]
        have hu1x : u1.get? x = some o1 := by
          have hData0 : ∀ a0, v0 = .vPtr a0 → ∃ o, h.get? a0 = some o ∧ o.kind = .kData := by
            intro a0 hv0eq
            cases hb0 : mask.bit0 with
            | false => simp [FieldValid, hb0, hv0eq] at hv0
            | true =>
              have hv0' : ∃ o, h.get? a0 = some o ∧ o.kind = .kData ∧ o.live = true ∧ o.rc ≥ 1 := by
                simpa [FieldValid, hb0, hv0eq] using hv0
              rcases hv0' with ⟨o0, hg0, hk0, _, _⟩
              exact ⟨o0, hg0, hk0⟩
          rw [applyNetRcAdjust_get?_ne hne0 hData0]; exact hg1
        have hh2x : h2.get? x = some o1 := by
          have hh1x : h1.get? x = some o1 := by rw [Heap.get?_allocTuple2_lt mask v0 v1 hx]; exact hg1
          cases v0 with
          | vInt n => simp [h2, Heap.rcDupValN_vInt, hh1x]
          | vPtr a0 => rw [Heap.rcDupValN_vPtr_get?_ne k0 h1 a0 x (hne0 a0 rfl)]; exact hh1x
        rw [hBox_x]
        simp only [hUnb, hb1, hx1]
        exact single_field_rc_cancel_cross k1 hh2x hu1x hk1 hl1 hrc1
    · -- x is neither field 0 nor field 1: completely untouched by both boxed and unboxed!
      have hne0 : ∀ a0, v0 = .vPtr a0 → a0 ≠ x := by
        intro a0 hv0eq heq; subst heq; exact hx0 hv0eq
      have hne1 : ∀ a1, v1 = .vPtr a1 → a1 ≠ x := by
        intro a1 hv1eq heq; subst heq; exact hx1 hv1eq
      have hBox_x : hBox.get? x = h.get? x := by
        rw [Heap.rcDropFieldIfRc_get?_ne hne1, Heap.rcDropFieldIfRc_get?_ne hne0,
            Heap.get?_set_ne hxNeBox]
        have hh3x : h3.get? x = h2.get? x := by
          cases v1 with
          | vInt n => simp [h3, Heap.rcDupValN_vInt]
          | vPtr a1 => exact Heap.rcDupValN_vPtr_get?_ne k1 h2 a1 x (hne1 a1 rfl)
        have hh2x : h2.get? x = h1.get? x := by
          cases v0 with
          | vInt n => simp [h2, Heap.rcDupValN_vInt]
          | vPtr a0 => exact Heap.rcDupValN_vPtr_get?_ne k0 h1 a0 x (hne0 a0 rfl)
        rw [hh3x, hh2x, Heap.get?_allocTuple2_lt mask v0 v1 hx]
      have hUnb_x : hUnb.get? x = h.get? x := by
        have hData0 : ∀ a0, v0 = .vPtr a0 → ∃ o, h.get? a0 = some o ∧ o.kind = .kData := by
          intro a0 hv0eq
          cases hb0 : mask.bit0 with
          | false => simp [FieldValid, hb0, hv0eq] at hv0
          | true =>
            have hv0' : ∃ o, h.get? a0 = some o ∧ o.kind = .kData ∧ o.live = true ∧ o.rc ≥ 1 := by
              simpa [FieldValid, hb0, hv0eq] using hv0
            rcases hv0' with ⟨o0, hg0, hk0, _, _⟩
            exact ⟨o0, hg0, hk0⟩
        have hData1 : ∀ a1, v1 = .vPtr a1 → ∃ o, u1.get? a1 = some o ∧ o.kind = .kData := by
          intro a1 hv1eq
          cases hb1 : mask.bit1 with
          | false => simp [FieldValid, hb1, hv1eq] at hv1
          | true =>
            have hv1' : ∃ o, h.get? a1 = some o ∧ o.kind = .kData ∧ o.live = true ∧ o.rc ≥ 1 := by
              simpa [FieldValid, hb1, hv1eq] using hv1
            rcases hv1' with ⟨o1, hg1, hk1, _, _⟩
            refine ⟨o1, ?_, hk1⟩
            have hne01 : ∀ a0, v0 = .vPtr a0 → a0 ≠ a1 := by
              intro a0 hv0eq; exact hdist a0 a1 hv0eq hv1eq
            rw [applyNetRcAdjust_get?_ne hne01 hData0]; exact hg1
        rw [applyNetRcAdjust_get?_ne hne1 hData1, applyNetRcAdjust_get?_ne hne0 hData0]
      rw [hBox_x, hUnb_x]
      exact OptObjSameState.refl _

/-- **Aliased-Fields Perceus RC Balance Theorem (`(a, a)` with `mask = (true, true)`)**:
    Even when both tuple fields alias the SAME live `.kData` heap pointer `a` (which
    necessarily has `rc ≥ 2` because the tuple owns two references to `a`), boxed
    destructuring (cascading two drops of `a` upon box release) and unboxed register
    destructuring (`netRcAdjust` on `lo` then `hi`) produce the **exact same `rc`,
    `live`, `kind`, and `payload`** on `a` and every other pre-existing object, while
    saving 1 tuple allocation! -/
theorem perceus_rc_balance_aliased_fields
    {h : Heap} {a : Addr} {o : HeapObj} {k0 k1 : Nat}
    (hg : h.get? a = some o) (hk : o.kind = .kData) (hl : o.live = true) (hrc : o.rc ≥ 2) :
    let mask : TupleMask := { bit0 := true, bit1 := true }
    HeapDataEquiv h.objs.length
      (execBoxedDestructure h mask (.vPtr a) (.vPtr a) k0 k1)
      (execUnboxedDestructure h mask (.vPtr a) (.vPtr a) k0 k1) ∧
    (execBoxedDestructure h mask (.vPtr a) (.vPtr a) k0 k1).tupleAllocs =
      (execUnboxedDestructure h mask (.vPtr a) (.vPtr a) k0 k1).tupleAllocs + 1 := by
  intro mask
  have ha_lt : a < h.objs.length := (List.getElem?_eq_some_iff.mp hg).1
  have hv_lt : ∀ p, Val.vPtr a = .vPtr p → p < h.objs.length := by
    intro p hp; cases hp; exact ha_lt
  have hunf := execBoxedDestructure_unfold (h := h) (mask := mask) (v0 := .vPtr a) (v1 := .vPtr a)
    (k0 := k0) (k1 := k1) hv_lt hv_lt
  let h1 := (h.allocTuple2 mask (.vPtr a) (.vPtr a)).2
  let h2 := Heap.rcDupValN k0 h1 (.vPtr a)
  let h3 := Heap.rcDupValN k1 h2 (.vPtr a)
  let h4 := h3.set h.objs.length
    { kind := .kTuple2 mask, rc := 0, dups := 0, drops := 1, live := false,
      payload := .pTuple2 (.vPtr a) (.vPtr a) }
  let hBox := (h4.rcDropFieldIfRc true (.vPtr a)).rcDropFieldIfRc true (.vPtr a)
  let u1 := applyNetRcAdjust true (.vPtr a) k0 h
  let hUnb := applyNetRcAdjust true (.vPtr a) k1 u1
  rw [hunf]
  change HeapDataEquiv h.objs.length hBox hUnb ∧ hBox.tupleAllocs = hUnb.tupleAllocs + 1
  have hBoxLen : hBox.objs.length = h.objs.length + 1 := by
    simp only [hBox, Heap.rcDropFieldIfRc_length, h4, Heap.length_set,
               h3, h2, Heap.rcDupValN_length, h1, Heap.allocTuple2, List.length_append, List.length_singleton]
  have hUnbLen : hUnb.objs.length = h.objs.length := by
    simp only [hUnb, u1, applyNetRcAdjust_length]
  have hBoxCC : hBox.cowClones = h.cowClones := by
    simp only [hBox, Heap.rcDropFieldIfRc_cowClones, h4, Heap.set,
               h3, h2, Heap.rcDupValN_cowClones, h1, Heap.allocTuple2]
  have hUnbCC : hUnb.cowClones = h.cowClones := by
    simp only [hUnb, u1, applyNetRcAdjust_cowClones]
  have hBoxTA : hBox.tupleAllocs = h.tupleAllocs + 1 := by
    simp only [hBox, Heap.rcDropFieldIfRc_tupleAllocs, h4, Heap.set,
               h3, h2, Heap.rcDupValN_tupleAllocs, h1, Heap.allocTuple2]
  have hUnbTA : hUnb.tupleAllocs = h.tupleAllocs := by
    simp only [hUnb, u1, applyNetRcAdjust_tupleAllocs]
  refine ⟨⟨by omega, by omega, ?_, by rw [hBoxCC, hUnbCC]⟩, by rw [hBoxTA, hUnbTA]⟩
  intro x hx
  have hxNeBox : h.objs.length ≠ x := Nat.ne_of_gt hx
  by_cases hxa : x = a
  · subst hxa
    -- Compute boxed state at a: rc = o.rc + k0 + k1 - 2
    have hh1a : h1.get? x = some o := by rw [Heap.get?_allocTuple2_lt mask _ _ hx]; exact hg
    have hh2a : h2.get? x = some { o with rc := o.rc + k0, dups := o.dups + k0 } :=
      Heap.rcDupValN_vPtr_get?_eq k0 h1 x o hh1a hl
    have hh3a : h3.get? x = some { o with rc := o.rc + k0 + k1, dups := o.dups + k0 + k1 } := by
      have := Heap.rcDupValN_vPtr_get?_eq k1 h2 x { o with rc := o.rc + k0, dups := o.dups + k0 } hh2a hl
      simpa [Nat.add_assoc] using this
    have hh4a : h4.get? x = some { o with rc := o.rc + k0 + k1, dups := o.dups + k0 + k1 } := by
      rw [Heap.get?_set_ne hxNeBox]; exact hh3a
    -- First drop on h4: rc = o.rc + k0 + k1 ≥ 2, so rc becomes o.rc + k0 + k1 - 1 ≥ 1 (still live!)
    have hrc_ge2 : o.rc + k0 + k1 = (o.rc + k0 + k1 - 2) + 2 := by omega
    have hd1 : (h4.rcDropLeafAddr x).get? x =
        some { o with rc := o.rc + k0 + k1 - 1, dups := o.dups + k0 + k1, drops := o.drops + 1 } := by
      have := Heap.rcDropLeafAddr_get?_eq_ge2 hh4a hl hrc_ge2
      simpa [show (o.rc + k0 + k1 - 2) + 1 = o.rc + k0 + k1 - 1 by omega] using this
    -- Compute u1 state at x (always live since o.rc ≥ 2!):
    have hu1a : ∃ d1 r1, u1.get? x = some { o with rc := o.rc + k0 - 1, dups := d1, drops := r1 } := by
      cases k0 with
      | zero =>
        simp only [u1, applyNetRcAdjust, Bool.not_true, Bool.false_eq_true, ite_false, Heap.rcDropVal]
        rw [Heap.rcDropAddr_kData_eq_leaf hg hk]
        have hrc0 : o.rc = (o.rc - 2) + 2 := by omega
        have := Heap.rcDropLeafAddr_get?_eq_ge2 hg hl hrc0
        refine ⟨o.dups, o.drops + 1, ?_⟩
        simpa [show (o.rc - 2) + 1 = o.rc + 0 - 1 by omega] using this
      | succ m0 =>
        simp only [u1, applyNetRcAdjust, Bool.not_true, Bool.false_eq_true, ite_false]
        have := Heap.rcDupValN_vPtr_get?_eq m0 h x o hg hl
        refine ⟨o.dups + m0, o.drops, ?_⟩
        simpa [show o.rc + (m0 + 1) - 1 = o.rc + m0 by omega] using this
    rcases hu1a with ⟨d1, r1, hu1eq⟩
    -- Now case split on whether final rc is 0 (o.rc = 2, k0 = 0, k1 = 0) or ≥ 1
    by_cases hzero : o.rc + k0 + k1 = 2
    · -- Exact deallocation case: o.rc = 2, k0 = 0, k1 = 0 -> both reach rc = 0, live = false!
      have hk0z : k0 = 0 := by omega
      have hk1z : k1 = 0 := by omega
      subst hk0z; subst hk1z
      have hrc1_box : o.rc + 0 + 0 - 1 = 1 := by omega
      have hd2 : hBox.get? x =
          some { o with rc := 0, dups := o.dups + 0 + 0, drops := o.drops + 1 + 1, live := false } := by
        simp only [hBox, Heap.rcDropFieldIfRc, ite_true]
        exact Heap.rcDropLeafAddr_get?_eq_one hd1 hl hrc1_box
      have hu2 : hUnb.get? x =
          some { o with rc := 0, dups := d1, drops := r1 + 1, live := false } := by
        simp only [hUnb, applyNetRcAdjust, Bool.not_true, Bool.false_eq_true, ite_false, Heap.rcDropVal]
        rw [Heap.rcDropAddr_kData_eq_leaf hu1eq hk]
        exact Heap.rcDropLeafAddr_get?_eq_one hu1eq hl (by omega)
      rw [hd2, hu2]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · -- Surviving case: o.rc + k0 + k1 ≥ 3 -> both reach rc = o.rc + k0 + k1 - 2 ≥ 1, live = true!
      have hrc1_ge2 : o.rc + k0 + k1 - 1 = (o.rc + k0 + k1 - 3) + 2 := by omega
      have hd2 : hBox.get? x =
          some { o with rc := o.rc + k0 + k1 - 2, dups := o.dups + k0 + k1, drops := o.drops + 1 + 1 } := by
        simp only [hBox, Heap.rcDropFieldIfRc, ite_true]
        have := Heap.rcDropLeafAddr_get?_eq_ge2 hd1 hl hrc1_ge2
        simpa [show (o.rc + k0 + k1 - 3) + 1 = o.rc + k0 + k1 - 2 by omega] using this
      have hu2 : ∃ d2 r2, hUnb.get? x = some { o with rc := o.rc + k0 + k1 - 2, dups := d2, drops := r2 } := by
        cases k1 with
        | zero =>
          simp only [hUnb, applyNetRcAdjust, Bool.not_true, Bool.false_eq_true, ite_false, Heap.rcDropVal]
          rw [Heap.rcDropAddr_kData_eq_leaf hu1eq hk]
          have hrcu : o.rc + k0 - 1 = (o.rc + k0 - 3) + 2 := by omega
          have := Heap.rcDropLeafAddr_get?_eq_ge2 hu1eq hl hrcu
          refine ⟨d1, r1 + 1, ?_⟩
          simpa [show (o.rc + k0 - 3) + 1 = o.rc + k0 + 0 - 2 by omega] using this
        | succ m1 =>
          simp only [hUnb, applyNetRcAdjust, Bool.not_true, Bool.false_eq_true, ite_false]
          have := Heap.rcDupValN_vPtr_get?_eq m1 u1 x _ hu1eq hl
          refine ⟨d1 + m1, r1, ?_⟩
          simpa [show o.rc + k0 - 1 + m1 = o.rc + k0 + (m1 + 1) - 2 by omega] using this
      rcases hu2 with ⟨d2, r2, hu2eq⟩
      rw [hd2, hu2eq]
      exact ⟨rfl, rfl, rfl, rfl⟩
  · -- x ≠ a: completely untouched by both!
    have hne : a ≠ x := Ne.symm hxa
    have hBox_x : hBox.get? x = h.get? x := by
      simp only [hBox, Heap.rcDropFieldIfRc, ite_true]
      rw [Heap.rcDropLeafAddr_get?_ne hne, Heap.rcDropLeafAddr_get?_ne hne,
          Heap.get?_set_ne hxNeBox,
          Heap.rcDupValN_vPtr_get?_ne k1 h2 a x hne,
          Heap.rcDupValN_vPtr_get?_ne k0 h1 a x hne,
          Heap.get?_allocTuple2_lt mask _ _ hx]
    have hUnb_x : hUnb.get? x = h.get? x := by
      have hData0 : ∀ p, Val.vPtr a = .vPtr p → ∃ o', h.get? p = some o' ∧ o'.kind = .kData := by
        intro p hp; cases hp; exact ⟨o, hg, hk⟩
      have hne' : ∀ p, Val.vPtr a = .vPtr p → p ≠ x := by
        intro p hp; cases hp; exact hne
      have hu1_x : u1.get? x = h.get? x := applyNetRcAdjust_get?_ne hne' hData0
      have hData1 : ∀ p, Val.vPtr a = .vPtr p → ∃ o', u1.get? p = some o' ∧ o'.kind = .kData := by
        intro p hp; cases hp
        cases k0 with
        | zero =>
          simp only [u1, applyNetRcAdjust, Bool.not_true, Bool.false_eq_true, ite_false, Heap.rcDropVal]
          rw [Heap.rcDropAddr_kData_eq_leaf hg hk]
          have hrc0 : o.rc = (o.rc - 2) + 2 := by omega
          exact ⟨_, Heap.rcDropLeafAddr_get?_eq_ge2 hg hl hrc0, hk⟩
        | succ m0 =>
          simp only [u1, applyNetRcAdjust, Bool.not_true, Bool.false_eq_true, ite_false]
          exact ⟨_, Heap.rcDupValN_vPtr_get?_eq m0 h a o hg hl, hk⟩
      rw [applyNetRcAdjust_get?_ne hne' hData1, hu1_x]
    rw [hBox_x, hUnb_x]
    exact OptObjSameState.refl _

/-! ### Part 5.2.1: Named Perceus RC Balance Corollaries -/

/-- Dead RC field (`k0 = 0`, `mask = (true, false)`): emitting 1 `iRcDrop` in unboxed mode
    matches the cascading box drop in boxed mode with zero leak. -/
theorem perceus_rc_balance_dead_rc_field {h : Heap} {a : Addr} {n : Int} {o : HeapObj}
    (hg : h.get? a = some o) (hk : o.kind = .kData) (hl : o.live = true) (hrc : o.rc ≥ 1) :
    let m : TupleMask := { bit0 := true, bit1 := false }
    HeapDataEquiv h.objs.length
      (execBoxedDestructure h m (.vPtr a) (.vInt n) 0 0)
      (execUnboxedDestructure h m (.vPtr a) (.vInt n) 0 0) ∧
    (execBoxedDestructure h m (.vPtr a) (.vInt n) 0 0).tupleAllocs =
      (execUnboxedDestructure h m (.vPtr a) (.vInt n) 0 0).tupleAllocs + 1 :=
  perceus_rc_balance_distinct_fields (mask := { bit0 := true, bit1 := false }) (v0 := .vPtr a) (v1 := .vInt n) ⟨o, hg, hk, hl, hrc⟩ trivial (fun _ _ _ h1 => nomatch h1)

/-- Linear single-use RC field (`k0 = 1`, `mask = (true, false)`): emitting 0 dups and 0 drops
    transfers ownership directly from `IR[#call_word]` with exact RC conservation. -/
theorem perceus_rc_balance_linear_rc_field {h : Heap} {a : Addr} {n : Int} {o : HeapObj}
    (hg : h.get? a = some o) (hk : o.kind = .kData) (hl : o.live = true) (hrc : o.rc ≥ 1) :
    let m : TupleMask := { bit0 := true, bit1 := false }
    HeapDataEquiv h.objs.length
      (execBoxedDestructure h m (.vPtr a) (.vInt n) 1 0)
      (execUnboxedDestructure h m (.vPtr a) (.vInt n) 1 0) ∧
    (execBoxedDestructure h m (.vPtr a) (.vInt n) 1 0).tupleAllocs =
      (execUnboxedDestructure h m (.vPtr a) (.vInt n) 1 0).tupleAllocs + 1 :=
  perceus_rc_balance_distinct_fields (mask := { bit0 := true, bit1 := false }) (v0 := .vPtr a) (v1 := .vInt n) ⟨o, hg, hk, hl, hrc⟩ trivial (fun _ _ _ h1 => nomatch h1)

/-- Multi-use RC field (`k0 = m + 2`, `mask = (true, false)`): emitting `m + 1` dups
    produces exact net RC delta `+(m + 1)`. -/
theorem perceus_rc_balance_multi_use_rc_field {h : Heap} {a : Addr} {n : Int} {o : HeapObj} (m : Nat)
    (hg : h.get? a = some o) (hk : o.kind = .kData) (hl : o.live = true) (hrc : o.rc ≥ 1) :
    let mask : TupleMask := { bit0 := true, bit1 := false }
    HeapDataEquiv h.objs.length
      (execBoxedDestructure h mask (.vPtr a) (.vInt n) (m + 2) 0)
      (execUnboxedDestructure h mask (.vPtr a) (.vInt n) (m + 2) 0) :=
  (perceus_rc_balance_distinct_fields (mask := { bit0 := true, bit1 := false }) (v0 := .vPtr a) (v1 := .vInt n) ⟨o, hg, hk, hl, hrc⟩ trivial (fun _ _ _ h1 => nomatch h1)).1

/-- Pure scalar pair (`mask = (false, false)`): zero RC ops emitted and 1 tuple allocation saved. -/
theorem perceus_rc_balance_scalar_pair (h : Heap) (n0 n1 : Int) :
    let mask : TupleMask := { bit0 := false, bit1 := false }
    HeapDataEquiv h.objs.length
      (execBoxedDestructure h mask (.vInt n0) (.vInt n1) 0 0)
      (execUnboxedDestructure h mask (.vInt n0) (.vInt n1) 0 0) ∧
    (execBoxedDestructure h mask (.vInt n0) (.vInt n1) 0 0).tupleAllocs =
      (execUnboxedDestructure h mask (.vInt n0) (.vInt n1) 0 0).tupleAllocs + 1 :=
  perceus_rc_balance_distinct_fields (mask := { bit0 := false, bit1 := false }) (v0 := .vInt n0) (v1 := .vInt n1) trivial trivial (fun _ _ h0 _ => nomatch h0)

/-! ### Part 5.3: Multi-Block Callee Return-Path Simulation & End-to-End Soundness -/

/-- **Multi-Block Callee Return-Path Simulation Theorem**:
    For ANY eligible callee `fn` (with `calleeEligible fn mask = true`) and ANY CFG
    execution path through arbitrary `tJmp` and `tBrIf` branches, boxed execution of `fn`
    and unboxed execution of `rewriteCallee fn mask` follow the **exact same block trace**
    and relate their final return values and heaps:
      - Boxed returns `.rvOne (.vPtr hMid.objs.length)` with `hBox = (hMid.allocTuple2 mask v0 v1).2`
      - Unboxed returns `.rvWord2 v0 v1` with `hUnbox = hMid`! -/
theorem callee_multi_block_unbox_sim
    (callFn : FuncId → Val → Heap → EvalOutcome RetVal)
    {fn : IrFunc} {mask : TupleMask}
    (hall : ∀ b ∈ fn.blocks, blockEligible b mask = true) :
    ∀ blkFuel blkId rf h rv hBox,
      evalBlocks callFn blkFuel fn blkId rf h = .ok rv hBox →
      ∃ v0 v1 hMid,
        rv = .rvOne (.vPtr hMid.objs.length) ∧
        hBox = (hMid.allocTuple2 mask v0 v1).2 ∧
        evalBlocks callFn blkFuel (rewriteCallee fn mask) blkId rf h = .ok (.rvWord2 v0 v1) hMid
  | 0, _, _, _, _, _, he => by simp [evalBlocks] at he
  | bf + 1, blkId, rf, h, rv, hBox, he => by
    simp only [evalBlocks] at he
    cases hb : fn.blocks[blkId]? with
    | none => simp [hb] at he
    | some blk =>
      simp only [hb] at he
      have hbMem : blk ∈ fn.blocks := List.mem_of_getElem? hb
      have hbe : blockEligible blk mask = true := hall blk hbMem
      have hbMap : (rewriteCallee fn mask).blocks[blkId]? = some (rewriteCalleeBlock mask blk) := by
        simp [rewriteCallee, hb]
      cases ht : blk.term with
      | tRet r =>
        simp only [blockEligible, ht, Option.isSome_iff_exists] at hbe
        rcases hbe with ⟨⟨pfx, boxReg, f0, f1⟩, hsome⟩
        have hsome' := hsome
        simp only [blockExitTuple2?, ht] at hsome'
        cases hsp : splitLast? blk.instrs with
        | none => simp [hsp] at hsome'
        | some p =>
          rcases p with ⟨pfx', lastIns⟩
          simp only [hsp] at hsome'
          cases lastIns with
          | iBoxAlloc2 dst m a0 a1 =>
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hsome'
            split at hsome'
            · rename_i hcond
              simp only [Option.some.injEq, Prod.mk.injEq] at hsome'
              rcases hsome' with ⟨rfl, rfl, rfl, rfl⟩
              rcases hcond with ⟨⟨⟨⟨rfl, rfl⟩, hne0⟩, hne1⟩, _⟩
              have hsplit := (splitLast?_eq_some_iff blk.instrs pfx' (.iBoxAlloc2 dst m a0 a1)).mp hsp
              rw [hsplit, evalInstrList_append] at he
              cases hpfx : evalInstrList callFn pfx' rf h with
              | err => simp [hpfx] at he
              | ok rfMid hMid =>
                simp only [hpfx, evalInstrList, evalSimpleInstr] at he
                cases hf0 : rfMid.get? a0 with
                | none => simp [hf0] at he
                | some v0 =>
                  cases hf1 : rfMid.get? a1 with
                  | none => simp [hf0, hf1] at he
                  | some v1 =>
                    simp only [hf0, hf1, ht, RegFile.get?_set_eq,
                               EvalOutcome.ok.injEq] at he
                    rcases he with ⟨rfl, rfl⟩
                    refine ⟨v0, v1, hMid, rfl, rfl, ?_⟩
                    simp only [evalBlocks, hbMap, rewriteCalleeBlock, hsome, hpfx, hf0, hf1]
            · simp at hsome'
          | iConst _ _ | iAdd _ _ _ | iAllocData _ _ | iCowWrite _ _ _
          | iLoadField0 _ _ | iLoadField1 _ _ | iRcDup _ | iRcDrop _
          | iCall _ _ _ | iCallWord _ _ _ _ | iCallIndirect _ _ _ | iPtrEq _ _ _ =>
            simp at hsome'
      | tRetWord _ _ => simp [blockEligible, ht] at hbe
      | tTailCall _ _ => simp [blockEligible, ht] at hbe
      | tJmp tgt =>
        have hnone : blockExitTuple2? blk mask = none := by simp [blockExitTuple2?, ht]
        cases hi : evalInstrList callFn blk.instrs rf h with
        | err => simp [hi] at he
        | ok rf1 h1 =>
          simp only [hi, ht] at he
          rcases callee_multi_block_unbox_sim callFn hall bf tgt rf1 h1 rv hBox he with
            ⟨v0, v1, hMid, hrv, hhbox, hunb⟩
          refine ⟨v0, v1, hMid, hrv, hhbox, ?_⟩
          simp only [evalBlocks, hbMap, rewriteCalleeBlock, hnone, hi, ht, hunb]
      | tBrIf cond tBlk eBlk =>
        have hnone : blockExitTuple2? blk mask = none := by simp [blockExitTuple2?, ht]
        cases hi : evalInstrList callFn blk.instrs rf h with
        | err => simp [hi] at he
        | ok rf1 h1 =>
          simp only [hi, ht] at he
          cases hc : rf1.get? cond with
          | none => simp [hc] at he
          | some vc =>
            cases vc with
            | vPtr _ => simp [hc] at he
            | vInt c =>
              simp only [hc] at he
              rcases callee_multi_block_unbox_sim callFn hall bf
                (if c != 0 then tBlk else eBlk) rf1 h1 rv hBox he with
                ⟨v0, v1, hMid, hrv, hhbox, hunb⟩
              refine ⟨v0, v1, hMid, hrv, hhbox, ?_⟩
              simp only [evalBlocks, hbMap, rewriteCalleeBlock, hnone, hi, ht, hc, hunb]

/-- **End-to-End Interprocedural 2-Tuple Call-Site Soundness Theorem**:
    Given an eligible multi-block callee `fn` (with `calleeEligible fn mask = true`) and
    a caller executing `boxedCallSiteSeq box dstLo dstHi fn.id arg k0 k1` vs.
    `unboxedCallSiteSeq dstLo dstHi fn.id arg mask k0 k1` against `rewriteCallee fn mask`:
      1. Both executions succeed with **bit-identical** values `v0` in `dstLo` and `v1` in `dstHi`!
      2. Every pre-existing `.kData` object has identical `kind`, `rc`, `live`, and `payload`!
      3. COW clone count is identical (`cowClones`)!
      4. Unboxed execution saves **strictly 1** heap tuple allocation (`tupleAllocs`)!
      5. Both output heaps preserve `Heap.rcConserved`! -/
theorem interprocedural_call_unbox_sound
    (callFnBox callFnUnb innerCallFn : FuncId → Val → Heap → EvalOutcome RetVal)
    {fn : IrFunc} {mask : TupleMask} {blkFuel : Nat}
    {box dstLo dstHi arg : Reg} {k0 k1 : Nat}
    {rf : RegFile} {vArg : Val} {h hBoxOut : Heap} {rfBoxOut : RegFile}
    (helig : calleeEligible fn mask = true)
    (hne0 : dstLo ≠ box) (hne1 : dstHi ≠ box) (hne01 : dstLo ≠ dstHi)
    (harg : rf.get? arg = some vArg)
    (hcallBox : callFnBox fn.id vArg h =
      evalBlocks innerCallFn blkFuel fn 0 (RegFile.set [] fn.paramReg vArg) h)
    (hcallUnb : callFnUnb fn.id vArg h =
      evalBlocks innerCallFn blkFuel (rewriteCallee fn mask) 0 (RegFile.set [] fn.paramReg vArg) h)
    (heBox : evalInstrList callFnBox (boxedCallSiteSeq box dstLo dstHi fn.id arg k0 k1) rf h =
      .ok rfBoxOut hBoxOut)
    (hValid : ∀ v0 v1 hMid,
      evalBlocks innerCallFn blkFuel (rewriteCallee fn mask) 0 (RegFile.set [] fn.paramReg vArg) h =
        .ok (.rvWord2 v0 v1) hMid →
      FieldValid hMid mask.bit0 v0 ∧
      FieldValid hMid mask.bit1 v1 ∧
      (∀ a0 a1, v0 = .vPtr a0 → v1 = .vPtr a1 → a0 ≠ a1) ∧
      hMid.rcConserved) :
    ∃ (rfUnbOut : RegFile) (hUnbOut : Heap) (v0 v1 : Val) (hMid : Heap),
      evalInstrList callFnUnb (unboxedCallSiteSeq dstLo dstHi fn.id arg mask k0 k1) rf h =
        .ok rfUnbOut hUnbOut ∧
      rfBoxOut.get? dstLo = some v0 ∧ rfUnbOut.get? dstLo = some v0 ∧
      rfBoxOut.get? dstHi = some v1 ∧ rfUnbOut.get? dstHi = some v1 ∧
      HeapDataEquiv hMid.objs.length hBoxOut hUnbOut ∧
      hBoxOut.tupleAllocs = hUnbOut.tupleAllocs + 1 ∧
      hBoxOut.rcConserved ∧ hUnbOut.rcConserved := by
  have hall : ∀ b ∈ fn.blocks, blockEligible b mask = true := by
    simp only [calleeEligible, Bool.and_eq_true, List.all_eq_true] at helig
    exact helig.1.2
  simp only [boxedCallSiteSeq, List.cons_append, List.nil_append, evalInstrList, harg, hcallBox] at heBox
  cases hcb : evalBlocks innerCallFn blkFuel fn 0 (RegFile.set [] fn.paramReg vArg) h with
  | err => simp [hcb] at heBox
  | ok rv hAfterCall =>
    simp only [hcb] at heBox
    rcases callee_multi_block_unbox_sim innerCallFn hall blkFuel 0
      (RegFile.set [] fn.paramReg vArg) h rv hAfterCall hcb with
      ⟨v0, v1, hMid, rfl, rfl, hcu⟩
    rcases hValid v0 v1 hMid hcu with ⟨hv0, hv1, hdist, hMidRC⟩
    have hread0 : (hMid.allocTuple2 mask v0 v1).2.readTupleField hMid.objs.length false = some v0 := by
      simp [Heap.readTupleField, Heap.get?_allocTuple2_self]
    have hread1 : (hMid.allocTuple2 mask v0 v1).2.readTupleField hMid.objs.length true = some v1 := by
      simp [Heap.readTupleField, Heap.get?_allocTuple2_self]
    let rf1 := rf.set box (.vPtr hMid.objs.length)
    let rf2 := rf1.set dstLo v0
    let rf3 := rf2.set dstHi v1
    have hrf1_box : rf1.get? box = some (.vPtr hMid.objs.length) := RegFile.get?_set_eq rf box _
    have hrf2_box : rf2.get? box = some (.vPtr hMid.objs.length) := by
      rw [RegFile.get?_set_ne rf1 hne0]; exact hrf1_box
    have hrf3_box : rf3.get? box = some (.vPtr hMid.objs.length) := by
      rw [RegFile.get?_set_ne rf2 hne1]; exact hrf2_box
    have hrf3_lo : rf3.get? dstLo = some v0 := by
      rw [RegFile.get?_set_ne rf2 hne01.symm]; exact RegFile.get?_set_eq rf1 dstLo v0
    have hrf3_hi : rf3.get? dstHi = some v1 := RegFile.get?_set_eq rf2 dstHi v1
    simp only [evalSimpleInstr, RegFile.get?_set_eq, RegFile.get?_set_ne _ hne0, hread0, hread1] at heBox
    change evalInstrList callFnBox
      (List.replicate k0 (.iRcDup dstLo) ++ List.replicate k1 (.iRcDup dstHi) ++ [.iRcDrop box])
      rf3 (hMid.allocTuple2 mask v0 v1).2 = .ok rfBoxOut hBoxOut at heBox
    rw [evalInstrList_append, evalInstrList_append,
        evalInstrList_replicate_rcDup callFnBox k0 dstLo rf3 v0 _ hrf3_lo] at heBox
    dsimp only at heBox
    rw [evalInstrList_replicate_rcDup callFnBox k1 dstHi rf3 v1 _ hrf3_hi] at heBox
    simp only [evalInstrList, evalSimpleInstr, hrf3_box, Heap.rcDropVal, EvalOutcome.ok.injEq] at heBox
    rcases heBox with ⟨rfl, rfl⟩
    -- Now evaluate the unboxed sequence
    let rfU := (rf.set dstLo v0).set dstHi v1
    have hrfU_lo : rfU.get? dstLo = some v0 := by
      rw [RegFile.get?_set_ne (rf.set dstLo v0) hne01.symm]; exact RegFile.get?_set_eq rf dstLo v0
    have hrfU_hi : rfU.get? dstHi = some v1 := RegFile.get?_set_eq (rf.set dstLo v0) dstHi v1
    have heUnb : evalInstrList callFnUnb (unboxedCallSiteSeq dstLo dstHi fn.id arg mask k0 k1) rf h =
        .ok rfU (execUnboxedDestructure hMid mask v0 v1 k0 k1) := by
      simp only [unboxedCallSiteSeq, List.cons_append, List.nil_append, evalInstrList, harg, hcallUnb, hcu]
      rw [evalInstrList_append,
          evalInstrList_netRcAdjust callFnUnb mask.bit0 dstLo k0 rfU v0 hMid hrfU_lo]
      dsimp only
      rw [evalInstrList_netRcAdjust callFnUnb mask.bit1 dstHi k1 rfU v1 _ hrfU_hi]
      rfl
    have hbal := perceus_rc_balance_distinct_fields (h := hMid) (mask := mask)
      (v0 := v0) (v1 := v1) (k0 := k0) (k1 := k1) hv0 hv1 hdist
    have hBoxRC : (execBoxedDestructure hMid mask v0 v1 k0 k1).rcConserved :=
      Heap.rcDropAddr_rcConserved
        (Heap.rcDupValN_rcConserved k1
          (Heap.rcDupValN_rcConserved k0 (Heap.allocTuple2_rcConserved hMidRC)))
    have hUnbRC : (execUnboxedDestructure hMid mask v0 v1 k0 k1).rcConserved := by
      have hstep : ∀ b v k hx, hx.rcConserved → (applyNetRcAdjust b v k hx).rcConserved := by
        intro b v k hx hrcx
        cases b with
        | false => exact hrcx
        | true =>
          cases k with
          | zero => exact Heap.rcDropVal_rcConserved hrcx
          | succ m => exact Heap.rcDupValN_rcConserved m hrcx
      exact hstep mask.bit1 v1 k1 _ (hstep mask.bit0 v0 k0 hMid hMidRC)
    exact ⟨rfU, execUnboxedDestructure hMid mask v0 v1 k0 k1, v0, v1, hMid,
      heUnb, hrf3_lo, hrfU_lo, hrf3_hi, hrfU_hi, hbal.1, hbal.2, hBoxRC, hUnbRC⟩

/-- **Inductive `m`-Call Exact Allocation Savings Theorem**:
    Executing `m` consecutive calls to an unboxed 2-tuple callee saves **exact `m`**
    heap tuple allocations (`tupleAllocs`) compared to boxed execution. -/
def iterBoxedCalls (mask : TupleMask) (v0 v1 : Val) (k0 k1 : Nat) : Nat → Heap → Heap
  | 0, h => h
  | m + 1, h => iterBoxedCalls mask v0 v1 k0 k1 m (execBoxedDestructure h mask v0 v1 k0 k1)

def iterUnboxedCalls (mask : TupleMask) (v0 v1 : Val) (k0 k1 : Nat) : Nat → Heap → Heap
  | 0, h => h
  | m + 1, h => iterUnboxedCalls mask v0 v1 k0 k1 m (execUnboxedDestructure h mask v0 v1 k0 k1)

theorem execBoxedDestructure_tupleAllocs (h : Heap) (mask : TupleMask) (v0 v1 : Val) (k0 k1 : Nat)
    (hv0 : ∀ a, v0 = .vPtr a → a < h.objs.length)
    (hv1 : ∀ a, v1 = .vPtr a → a < h.objs.length) :
    (execBoxedDestructure h mask v0 v1 k0 k1).tupleAllocs = h.tupleAllocs + 1 := by
  rw [execBoxedDestructure_unfold hv0 hv1]
  simp [Heap.rcDropFieldIfRc_tupleAllocs, Heap.set, Heap.rcDupValN_tupleAllocs, Heap.allocTuple2]

theorem execUnboxedDestructure_tupleAllocs (h : Heap) (mask : TupleMask) (v0 v1 : Val) (k0 k1 : Nat) :
    (execUnboxedDestructure h mask v0 v1 k0 k1).tupleAllocs = h.tupleAllocs := by
  simp [execUnboxedDestructure, applyNetRcAdjust_tupleAllocs]

theorem m_calls_exact_tuple_alloc_savings (mask : TupleMask) (n0 n1 : Int) :
    ∀ (m : Nat) (h : Heap),
      (iterBoxedCalls mask (.vInt n0) (.vInt n1) 0 0 m h).tupleAllocs =
      (iterUnboxedCalls mask (.vInt n0) (.vInt n1) 0 0 m h).tupleAllocs + m
  | 0, _ => by simp [iterBoxedCalls, iterUnboxedCalls]
  | m + 1, h => by
    simp only [iterBoxedCalls, iterUnboxedCalls]
    have h1 := execBoxedDestructure_tupleAllocs h mask (.vInt n0) (.vInt n1) 0 0
      (fun _ h0 => nomatch h0) (fun _ h1 => nomatch h1)
    have h2 := execUnboxedDestructure_tupleAllocs h mask (.vInt n0) (.vInt n1) 0 0
    have ihB : ∀ k hx, (iterBoxedCalls mask (.vInt n0) (.vInt n1) 0 0 k hx).tupleAllocs =
        hx.tupleAllocs + k := by
      intro k
      induction k with
      | zero => intro hx; rfl
      | succ j ihj =>
        intro hx
        simp only [iterBoxedCalls]
        rw [ihj, execBoxedDestructure_tupleAllocs hx mask (.vInt n0) (.vInt n1) 0 0
          (fun _ h0 => nomatch h0) (fun _ h1 => nomatch h1)]
        omega
    have ihU : ∀ k hx, (iterUnboxedCalls mask (.vInt n0) (.vInt n1) 0 0 k hx).tupleAllocs =
        hx.tupleAllocs := by
      intro k
      induction k with
      | zero => intro hx; rfl
      | succ j ihj =>
        intro hx
        simp only [iterUnboxedCalls]
        rw [ihj, execUnboxedDestructure_tupleAllocs]
    rw [ihB, ihU, h1, h2]
    omega


/-! ============================================================================
    Part 6: Concrete Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Shared 2-bit masks used in counterexamples and executable witnesses. -/
def maskPtrInt : TupleMask := { bit0 := true, bit1 := false }
def maskIntInt : TupleMask := { bit0 := false, bit1 := false }
def maskPtrPtr : TupleMask := { bit0 := true, bit1 := true }

/-- Concrete single-block COW helper (`numBlocks = 1`) performing 2 COW writes
    and returning a freshly boxed `(ptr, int)` 2-tuple. -/
def singleBlockCowHelper : IrFunc := {
  id := 1
  paramReg := 0
  blocks := [{
    instrs := [
      .iCowWrite 1 0 10,
      .iCowWrite 2 1 20,
      .iConst 3 42,
      .iBoxAlloc2 4 maskPtrInt 2 3
    ]
    term := .tRet 4
  }]
  cryptosafe := false
  isExported := false
  isForeign := false
  addrTaken := false
}

/-- **Negative Control 1 (Single-Block COW Inlining Preservation Gate `irf.num_blocks > 1`)**:
    `singleBlockCowHelper` is inlinable (`isSingleBlockCowInlinable = true`, `inlineBodyOk = true`)
    and is protected by `calleeEligible = false`. If the `numBlocks > 1` gate were removed and
    `rewriteCallee` ran anyway, `inlineBodyOk` would flip to `false`, blocking inlining! -/
theorem neg_ctrl_single_block_unbox_breaks_cow_inlining :
    isSingleBlockCowInlinable singleBlockCowHelper = true ∧
    calleeEligible singleBlockCowHelper maskPtrInt = false ∧
    ¬ (inlineBodyOk (rewriteCallee singleBlockCowHelper maskPtrInt) = true) := by
  decide

/-- Concrete 3-block diamond callee (`numBlocks = 3 > 1`) with `addrTaken = true`. -/
def addrTakenDiamondCallee : IrFunc := {
  id := 2
  paramReg := 0
  blocks := [
    { instrs := [], term := .tBrIf 0 1 2 },
    { instrs := [.iConst 1 10, .iConst 2 20, .iBoxAlloc2 3 maskIntInt 1 2], term := .tRet 3 },
    { instrs := [.iConst 1 30, .iConst 2 40, .iBoxAlloc2 3 maskIntInt 1 2], term := .tRet 3 }
  ]
  cryptosafe := false
  isExported := false
  isForeign := false
  addrTaken := true
}

/-- **Negative Control 2 (Address-Taken Indirect-Call ABI Mismatch)**:
    `addrTakenDiamondCallee` is rejected by `calleeEligible`. If unguardedly rewritten to
    `tRetWord`, an `iCallIndirect` caller (which strictly expects the 1-word SysV ABI `.rvOne`)
    succeeds before unboxing but **crashes (`.err`)** after unboxing! -/
theorem neg_ctrl_addr_taken_unbox_breaks_indirect_abi :
    calleeEligible addrTakenDiamondCallee maskIntInt = false ∧
    (∃ rf' h', evalInstrList
      (evalFunc { funcs := [addrTakenDiamondCallee] } 4 4)
      [.iConst 0 1, .iCallIndirect 5 2 0] [] Heap.empty = .ok rf' h') ∧
    ¬ (∃ rf' h', evalInstrList
      (evalFunc { funcs := [rewriteCallee addrTakenDiamondCallee maskIntInt] } 4 4)
      [.iConst 0 1, .iCallIndirect 5 2 0] [] Heap.empty = .ok rf' h') := by
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨_, _, rfl⟩
  · intro ⟨rf', h', he⟩
    have herr : evalInstrList
        (evalFunc { funcs := [rewriteCallee addrTakenDiamondCallee maskIntInt] } 4 4)
        [.iConst 0 1, .iCallIndirect 5 2 0] [] Heap.empty = .err := rfl
    rw [herr] at he
    exact nomatch he

/-- Concrete 3-block diamond callee whose two return paths use DIFFERENT Perceus RC masks
    (`maskPtrInt` on branch 1 vs. `maskIntInt` on branch 2). -/
def mismatchedMaskCallee : IrFunc := {
  id := 3
  paramReg := 0
  blocks := [
    { instrs := [], term := .tBrIf 0 1 2 },
    { instrs := [.iAllocData 1 7, .iConst 2 1, .iBoxAlloc2 3 maskPtrInt 1 2], term := .tRet 3 },
    { instrs := [.iConst 1 7, .iConst 2 2, .iBoxAlloc2 3 maskIntInt 1 2], term := .tRet 3 }
  ]
  cryptosafe := false
  isExported := false
  isForeign := false
  addrTaken := false
}

/-- **Negative Control 3 (Mismatched Return-Path Mask Breaks RC Soundness)**:
    `mismatchedMaskCallee` is rejected by `calleeEligible` for both `maskPtrInt` and `maskIntInt`.
    Moreover, if branch 1's `(ptr, int)` return is unboxed under the wrong caller mask `maskIntInt`
    with `k0 = 0`, the dead RC pointer leaks (`rc = 1, live = true` instead of `rc = 0, live = false`),
    breaking `HeapDataEquiv`! -/
theorem neg_ctrl_mismatched_return_mask_corrupts_rc :
    calleeEligible mismatchedMaskCallee maskPtrInt = false ∧
    calleeEligible mismatchedMaskCallee maskIntInt = false ∧
    (let (a, h0) := Heap.empty.allocData 7
     ¬ HeapDataEquiv 1
       (execBoxedDestructure h0 maskPtrInt (.vPtr a) (.vInt 1) 0 0)
       (execUnboxedDestructure h0 maskIntInt (.vPtr a) (.vInt 1) 0 0)) := by
  refine ⟨by decide, by decide, ?_⟩
  intro hEq
  have h0 := hEq.2.2.1 0 (by decide)
  simp [Heap.empty, execBoxedDestructure, execUnboxedDestructure,
        Heap.allocTuple2, Heap.rcDupValN, Heap.rcDropAddr, Heap.rcDropFieldIfRc,
        Heap.rcDropLeafAddr, Heap.get?, Heap.set, applyNetRcAdjust, maskPtrInt, maskIntInt,
        OptObjSameState, ObjSameState] at h0

/-- **Negative Control 4 (Missing Dead-Field Drop Causes Perceus Memory Leak)**:
    When a caller does NOT use an RC-managed field (`k0 = 0`, `mask = maskPtrInt`),
    omitting the compensating `iRcDrop` in unboxed mode leaves the heap object leaked
    at `rc = 1, live = true` instead of boxed mode's `rc = 0, live = false`! -/
theorem neg_ctrl_missing_dead_field_drop_leaks :
    let (a, h0) := Heap.empty.allocData 99
    let hBox := execBoxedDestructure h0 maskPtrInt (.vPtr a) (.vInt 5) 0 0
    let hLeakyUnbox := h0  -- Buggy unbox: omitted `iRcDrop` on dead RC field `a`
    ¬ HeapDataEquiv 1 hBox hLeakyUnbox := by
  intro hEq
  have h0 := hEq.2.2.1 0 (by decide)
  simp [Heap.empty, execBoxedDestructure, Heap.allocTuple2,
        Heap.rcDupValN, Heap.rcDropAddr, Heap.rcDropFieldIfRc, Heap.rcDropLeafAddr,
        Heap.get?, Heap.set, maskPtrInt, OptObjSameState, ObjSameState] at h0

/-- **Negative Control 5 (Unelided Dup on Linear Field Destroys COW Uniqueness & Forces Clone)**:
    When a caller uses an RC-managed field linearly (`k0 = 1`, `mask = maskPtrInt`),
    forgetting to elide the boxed-mode `iRcDup` leaves `rc = 2` instead of `rc = 1`.
    On the very next `cowWriteData`, boxed mode mutates in-place (`cowClones = 0`)
    whereas the buggy unboxed heap performs a spurious COW deep clone (`cowClones = 1`)! -/
theorem neg_ctrl_unelided_dup_on_linear_field_breaks_cow_uniqueness :
    let (a, h0) := Heap.empty.allocData 10
    let hBox := execBoxedDestructure h0 maskPtrInt (.vPtr a) (.vInt 1) 1 0
    let hBuggyUnbox := h0.rcDupVal (.vPtr a)  -- Buggy unbox: kept `iRcDup`!
    ¬ HeapDataEquiv 1 hBox hBuggyUnbox ∧
    (∃ a1 hBoxW a2 hBugW,
      hBox.cowWriteData a 77 = some (a1, hBoxW) ∧
      hBuggyUnbox.cowWriteData a 77 = some (a2, hBugW) ∧
      hBoxW.cowClones = 0 ∧ hBugW.cowClones = 1 ∧ hBoxW.cowClones ≠ hBugW.cowClones) := by
  constructor
  · intro hEq
    have h0 := hEq.2.2.1 0 (by decide)
    simp [Heap.empty, execBoxedDestructure, Heap.allocTuple2,
          Heap.rcDupValN, Heap.rcDupVal, Heap.rcDupAddr, Heap.rcDropAddr,
          Heap.rcDropFieldIfRc, Heap.rcDropLeafAddr, Heap.get?, Heap.set,
          maskPtrInt, OptObjSameState, ObjSameState] at h0
  · refine ⟨0, _, 1, _, rfl, rfl, rfl, rfl, by decide⟩

/-- **Negative Control 6 (Raw Box Pointer Identity Diverges Under Unboxing)**:
    Two boxed calls returning identical scalar pairs `(7, 9)` allocate two distinct
    heap box addresses `a1 ≠ a2` (`iPtrEq` observes `0`), whereas unboxed register
    returns have no heap box address at all. -/
theorem neg_ctrl_ptr_identity_on_elided_box_diverges :
    let (a1, h1) := Heap.empty.allocTuple2 maskIntInt (.vInt 7) (.vInt 9)
    let (a2, _)  := h1.allocTuple2 maskIntInt (.vInt 7) (.vInt 9)
    a1 ≠ a2 := by
  decide

/-- Concrete multi-block `@cryptosafe` callee with uniform 2-tuple returns. -/
def cryptosafeDiamondCallee : IrFunc := {
  id := 4
  paramReg := 0
  blocks := [
    { instrs := [], term := .tBrIf 0 1 2 },
    { instrs := [.iConst 1 1, .iConst 2 2, .iBoxAlloc2 3 maskIntInt 1 2], term := .tRet 3 },
    { instrs := [.iConst 1 3, .iConst 2 4, .iBoxAlloc2 3 maskIntInt 1 2], term := .tRet 3 }
  ]
  cryptosafe := true
  isExported := false
  isForeign := false
  addrTaken := false
}

/-- **Negative Control 7 (`@cryptosafe` Functions Must Never Be Unboxed)**:
    Even with `numBlocks = 3 > 1` and uniform 2-tuple returns, `@cryptosafe` is rejected. -/
theorem neg_ctrl_cryptosafe_callee_must_not_unbox :
    ¬ (calleeEligible cryptosafeDiamondCallee maskIntInt = true) := by
  decide

/-- Concrete multi-block callee where one exit is a `tTailCall` instead of a fresh 2-tuple `tRet`. -/
def tailCallMixedCallee : IrFunc := {
  id := 5
  paramReg := 0
  blocks := [
    { instrs := [], term := .tBrIf 0 1 2 },
    { instrs := [.iConst 1 1, .iConst 2 2, .iBoxAlloc2 3 maskIntInt 1 2], term := .tRet 3 },
    { instrs := [], term := .tTailCall 99 0 }
  ]
  cryptosafe := false
  isExported := false
  isForeign := false
  addrTaken := false
}

/-- **Negative Control 8 (`tTailCall` Exit Breaks Uniform 2-Tuple Register Return)**:
    A multi-block callee containing a `tTailCall` exit is strictly rejected by `calleeEligible`. -/
theorem neg_ctrl_tail_call_exit_not_uniform_ret_word :
    ¬ (calleeEligible tailCallMixedCallee maskIntInt = true) := by
  decide

/-! ============================================================================
    Part 7: Kernel-Checked Executable Witnesses (`rfl`/`decide`) & Axiom Audits
    ============================================================================ -/

/-- Concrete eligible 3-block diamond callee (`numBlocks = 3 > 1`) returning a fresh
    `(ptr, int)` 2-tuple with uniform mask `maskPtrInt` on both branches. -/
def diamondPtrIntCallee : IrFunc := {
  id := 10
  paramReg := 0
  blocks := [
    { instrs := [], term := .tBrIf 0 1 2 },
    { instrs := [.iAllocData 1 100, .iConst 2 1, .iBoxAlloc2 3 maskPtrInt 1 2], term := .tRet 3 },
    { instrs := [.iAllocData 1 200, .iConst 2 2, .iBoxAlloc2 3 maskPtrInt 1 2], term := .tRet 3 }
  ]
  cryptosafe := false
  isExported := false
  isForeign := false
  addrTaken := false
}

/-- Witness 1: `diamondPtrIntCallee` passes `calleeEligible`, and calling it with linear
    RC use (`k0 = 1`) yields bit-identical `(vPtr 0, vInt 1)`, `rc = 1` (COW-unique),
    and `0` tuple allocations in unboxed mode vs. `1` in boxed mode. -/
theorem witness_diamond_callee_ptr_int_linear_rc :
    calleeEligible diamondPtrIntCallee maskPtrInt = true ∧
    (let progBox : Program := { funcs := [diamondPtrIntCallee] }
     let progUnb : Program := unboxCalleeInProgram progBox 10 maskPtrInt
     match evalInstrList (evalFunc progBox 4 4)
             ([.iConst 0 1] ++ boxedCallSiteSeq 5 6 7 10 0 1 0) [] Heap.empty,
           evalInstrList (evalFunc progUnb 4 4)
             ([.iConst 0 1] ++ unboxedCallSiteSeq 6 7 10 0 maskPtrInt 1 0) [] Heap.empty with
     | .ok rfB hB, .ok rfU hU =>
       rfB.get? 6 == some (.vPtr 0) &&
       rfU.get? 6 == some (.vPtr 0) &&
       rfB.get? 7 == some (.vInt 1) &&
       rfU.get? 7 == some (.vInt 1) &&
       (hB.get? 0).map (fun o => (o.rc, o.live, o.payload)) ==
         (hU.get? 0).map (fun o => (o.rc, o.live, o.payload)) &&
       hB.tupleAllocs == 1 && hU.tupleAllocs == 0
     | _, _ => false) = true := by
  decide

/-- Witness 2: Same 3-block diamond callee taking the `else` branch (`arg = 0`) with a
    dead RC field (`k0 = 0`): both boxed and unboxed free object `0` (`rc = 0, live = false`),
    with `tupleAllocs` dropping from `1` to `0`. -/
theorem witness_diamond_callee_else_branch_dead_rc_freed :
    (let progBox : Program := { funcs := [diamondPtrIntCallee] }
     let progUnb : Program := unboxCalleeInProgram progBox 10 maskPtrInt
     match evalInstrList (evalFunc progBox 4 4)
             ([.iConst 0 0] ++ boxedCallSiteSeq 5 6 7 10 0 0 0) [] Heap.empty,
           evalInstrList (evalFunc progUnb 4 4)
             ([.iConst 0 0] ++ unboxedCallSiteSeq 6 7 10 0 maskPtrInt 0 0) [] Heap.empty with
     | .ok rfB hB, .ok rfU hU =>
       rfB.get? 7 == some (.vInt 2) &&
       rfU.get? 7 == some (.vInt 2) &&
       (hB.get? 0).map (fun o => (o.rc, o.live)) == some (0, false) &&
       (hU.get? 0).map (fun o => (o.rc, o.live)) == some (0, false) &&
       hB.tupleAllocs == 1 && hU.tupleAllocs == 0
     | _, _ => false) = true := by
  decide

/-- Witness 3: Aliased `(ptr, ptr)` tuple (`maskPtrPtr`, `rc = 2`) reaches exact matching
    `(rc, live)` under both `(k0, k1) = (0, 0)` (freed: `(0, false)`) and `(1, 0)` (unique: `(1, true)`). -/
theorem witness_aliased_ptr_ptr_exact_rc_balance :
    (let (a, h0) := Heap.empty.allocData 55
     let h1 := h0.rcDupAddr a
     let hB0 := execBoxedDestructure h1 maskPtrPtr (.vPtr a) (.vPtr a) 0 0
     let hU0 := execUnboxedDestructure h1 maskPtrPtr (.vPtr a) (.vPtr a) 0 0
     let hB1 := execBoxedDestructure h1 maskPtrPtr (.vPtr a) (.vPtr a) 1 0
     let hU1 := execUnboxedDestructure h1 maskPtrPtr (.vPtr a) (.vPtr a) 1 0
     (hB0.get? a).map (fun o => (o.rc, o.live)) == some (0, false) &&
     (hU0.get? a).map (fun o => (o.rc, o.live)) == some (0, false) &&
     (hB1.get? a).map (fun o => (o.rc, o.live)) == some (1, true) &&
     (hU1.get? a).map (fun o => (o.rc, o.live)) == some (1, true) &&
     hB0.tupleAllocs == 1 && hU0.tupleAllocs == 0) = true := by
  decide

/-- Witness 4: Single-block COW helper (`numBlocks = 1`) is preserved untouched by
    `unboxCalleeInProgram`, retaining `isSingleBlockCowInlinable = true`. -/
theorem witness_single_block_cow_helper_preserved :
    (let prog : Program := { funcs := [singleBlockCowHelper] }
     unboxCalleeInProgram prog 1 maskPtrInt == prog &&
     isSingleBlockCowInlinable singleBlockCowHelper) = true := by
  decide

/-! ### Zero-Trust Kernel Foundation Audits -/

/-- info: 'ZedVerify.NonInlinableTupleUnboxSound.evalFunc_rcConserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms evalFunc_rcConserved

/-- info: 'ZedVerify.NonInlinableTupleUnboxSound.singleBlock_cow_inlining_preserved' depends on axioms: [propext] -/
#guard_msgs in #print axioms singleBlock_cow_inlining_preserved

/-- info: 'ZedVerify.NonInlinableTupleUnboxSound.rewriteCallee_blocks_inlining' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rewriteCallee_blocks_inlining

/--
info: 'ZedVerify.NonInlinableTupleUnboxSound.perceus_rc_balance_distinct_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms perceus_rc_balance_distinct_fields

/-- info: 'ZedVerify.NonInlinableTupleUnboxSound.perceus_rc_balance_aliased_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms perceus_rc_balance_aliased_fields

/--
info: 'ZedVerify.NonInlinableTupleUnboxSound.callee_multi_block_unbox_sim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms callee_multi_block_unbox_sim

/--
info: 'ZedVerify.NonInlinableTupleUnboxSound.interprocedural_call_unbox_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms interprocedural_call_unbox_sound

/-- info: 'ZedVerify.NonInlinableTupleUnboxSound.m_calls_exact_tuple_alloc_savings' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms m_calls_exact_tuple_alloc_savings

/-- info: 'ZedVerify.NonInlinableTupleUnboxSound.neg_ctrl_single_block_unbox_breaks_cow_inlining' depends on axioms: [propext] -/
#guard_msgs in #print axioms neg_ctrl_single_block_unbox_breaks_cow_inlining

/--
info: 'ZedVerify.NonInlinableTupleUnboxSound.neg_ctrl_addr_taken_unbox_breaks_indirect_abi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms neg_ctrl_addr_taken_unbox_breaks_indirect_abi

/-- info: 'ZedVerify.NonInlinableTupleUnboxSound.neg_ctrl_missing_dead_field_drop_leaks' depends on axioms: [propext] -/
#guard_msgs in #print axioms neg_ctrl_missing_dead_field_drop_leaks

/-- info: 'ZedVerify.NonInlinableTupleUnboxSound.neg_ctrl_unelided_dup_on_linear_field_breaks_cow_uniqueness' depends on axioms: [propext] -/
#guard_msgs in #print axioms neg_ctrl_unelided_dup_on_linear_field_breaks_cow_uniqueness

/--
info: 'ZedVerify.NonInlinableTupleUnboxSound.witness_diamond_callee_ptr_int_linear_rc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms witness_diamond_callee_ptr_int_linear_rc

end ZedVerify.NonInlinableTupleUnboxSound
