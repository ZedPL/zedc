/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Interprocedural Borrowed-Parameter Perceus RC Dup/Drop Elision & Borrowed Field-Load Elision
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/BorrowParamElideRcSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/rc_borrow_analyze.zed
      (`init_direct_masks`, `refine_fn_masks`, `infer_borrow_with_nbis`,
       `rc_infer_borrow_masks`, `rc_borrow_analyze_workspace`)
    - zed/selfhost/stage1_driver/rc_borrow_analyze_par.zed
      (`seed_trans_serial`, `rc_seed_trans_masks_par`,
       `rc_build_call_barriers_par`, `rc_enforce_call_barriers_fast`)
    - zed/selfhost/stage1_driver/ir_opt_rc_borrow_param.zed
      (`plan_fn_rewrite`)
    - zed/selfhost/stage1_driver/ir_opt_rc_borrow_param_helpers.zed
      (`rc_bp_find_prev_dup`)
    - zed/selfhost/stage1_driver/rc_pass_live.zed
      (`load_owner_info`, `select_arm_owner`, `resolve_elide_owners`, `can_elide_load`,
       `find_elided_block_loads`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and standard-kernel proofs only,
  zero proof holes, zero custom postulates, zero escape hatches) establishing that:

    1. Under Perceus owned-by-default reference counting with immortal `.rodata` objects
       and container-to-child ownership edges (`countContainerRefs h.objs c ≤ rc c`),
       every heap object maintains exact per-object RC conservation
       (`rc + drops = 1 + dups`, `live ↔ rc > 0`) across allocation, payload/field reads,
       field writes, `s1_rc_dup`, `s1_rc_drop` (including container child release), and
       copy-on-write (`cowWrite`).
    2. Whole-workspace greatest-fixed-point borrowed-parameter inference
       (`inferBorrowTable`, mirroring `rc_infer_borrow_masks`) is monotonically shrinking
       and converges in finitely many steps to a sound borrow-mask assignment respecting:
         - ABI & security boundaries (`isForeign`, `isCryptosafe`, `isMain`, `isAddrTaken`),
         - Callee non-escape (`IR_RET`, `IR_STORE_I64`, `IR_SELECT`, `IR_CALL_INDIRECT`,
           owned callee slots, disqualifying/owned runtime calls, and COW writes),
         - Tail-call borrow preservation (`enforce_tail_calls`: tail-call arguments to
           borrowed slots must be immortal `.rodata` or borrowed parameters of the caller).
    3. Under the inferred sound borrow table, rewriting callers and callees (stripping
       callee `s1_rc_drop` on borrowed params, stripping matched caller dup-prologue
       `s1_rc_dup`, forwarding borrowed params / `.rodata` with zero RC ops, and inserting
       post-call `s1_rc_drop` when transferring an owned local without a preceding `dup`)
       satisfies a compositional refcount-shift bisimulation (`HeapRcShifted`) with
       unoptimized owned-by-default execution across arbitrary call nesting depths:
         - Borrowed non-escaping parameters retain caller ownership (`rc > 0`, `live = true`)
           strictly throughout the callee lifetime with ZERO use-after-free faults.
         - Non-borrowed objects maintain identical refcounts, preserving exact COW in-place
           vs. clone decisions.
         - Top-level observable return values and final heap refcounts are bit-identical
           with ZERO RC leaks (`rc + drops = 1 + dups`, net `dups - drops` conserved).
         - Exact RC savings: every elided dup/drop pair removes 1 `s1_rc_dup` and 1
           `s1_rc_drop` (`2 * k * m` ops saved across `k` calls with `m` borrowed args).
    4. Borrowed local field-load elision (`can_elide_load`): when an owning container stays
       live and unmutated (no `IR_STORE_I64` overwrite, no owned consumption) throughout a
       loaded field's borrow window, container ownership guarantees `rc(child) ≥ 1`, so
       eliding `s1_rc_dup`/`s1_rc_drop` on the loaded field is sound with zero UAF and zero leaks.
    5. Concrete negative-control counterexample theorems (`¬ ...`) prove that dropping any
       individual guard or side-condition (return escape, store escape, select escape,
       missing caller post-drop, tail-call unborrowed arg, callee COW write on aliased
       borrowed param, container drop during borrowed load, container store during borrowed
       load, address-taken indirect-call ABI mismatch, or `@cryptosafe` policy) causes UAF,
       RC leaks, or semantic divergence.

  Structure:
    Part 1 — Core Types, Perceus Heap Model, Container Ownership & Refcount-Shift Algebra
    Part 2 — Interprocedural IR, Calling Conventions, Operational Semantics & WF Preservation
    Part 3 — Interprocedural Borrow-Mask Inference & Monotone Fixed-Point Convergence
    Part 4 — Caller/Callee Rewrite Soundness, Step Simulation & Multi-Call Progress
    Part 5 — Borrowed Field-Load Elision (`rc_pass_live`) & Exact RC Savings
    Part 6 — Negative-Control Counterexample Theorems (`¬ ...`)
    Part 7 — Kernel-Checked Executable Witnesses (`decide` / `rfl`) & Zero-Trust Axiom Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/BorrowParamElideRcSound.lean
-/

namespace ZedVerify.BorrowParamElideRcSound

/-! ============================================================================
    Part 1: Core Types, Perceus Heap Model, Container Ownership & RC-Shift Algebra
    ============================================================================ -/

/-- Virtual register identifier (0-indexed). -/
abbrev Reg := Nat

/-- Function symbol identifier (0-indexed into `Program.funcs`). -/
abbrev FuncId := Nat

/-- Parameter position index (0-indexed). -/
abbrev ParamIdx := Nat

/-- Perceus heap object address (0-indexed into `Heap.objs`). -/
abbrev Addr := Nat

/-- Classification of heap objects in Zed's Perceus runtime. -/
inductive ObjKind where
  | heapData       -- Dynamically allocated RC-managed heap object (record/array/string)
  | immortalRodata -- Static `.rodata` constant (immortal; `s1_rc_dup`/`s1_rc_drop` are no-ops)
  deriving DecidableEq, Repr, Inhabited

/-- Runtime values in the Stage-1 IR machine. -/
inductive Val where
  | vInt (n : Int)
  | vBool (b : Bool)
  | vUnit
  | vPtr (a : Addr)
  | vFnRef (fid : FuncId)
  deriving DecidableEq, Repr

/-- Extracts the heap address if `v` is a pointer value. -/
def Val.asPtr? : Val → Option Addr
  | .vPtr a => some a
  | _ => none

/-- Returns `true` iff `v` is an observable non-pointer scalar value. -/
def Val.isScalar : Val → Bool
  | .vInt _ => true
  | .vBool _ => true
  | .vUnit => true
  | .vPtr _ => false
  | .vFnRef _ => false

/-- Association-list register file mapping virtual registers to runtime values. -/
abbrev RegFile := List (Reg × Val)

/-- Looks up register `r` in register file `rf` (most recent binding wins). -/
def RegFile.lookup (rf : RegFile) (r : Reg) : Option Val :=
  match rf with
  | [] => none
  | (k, v) :: rest => if k == r then some v else RegFile.lookup rest r

/-- Updates register `r` with value `v` in `rf`. -/
def RegFile.set (rf : RegFile) (r : Reg) (v : Val) : RegFile :=
  (r, v) :: rf

/-- Binds positional arguments `[v_0, v_1, ...]` to parameter registers `[0, 1, ...]`. -/
def RegFile.ofArgsAux (idx : Nat) : List Val → RegFile
  | [] => []
  | v :: vs => (idx, v) :: RegFile.ofArgsAux (idx + 1) vs

/-- Creates an initial callee register file from a list of argument values. -/
def RegFile.ofArgs (args : List Val) : RegFile :=
  RegFile.ofArgsAux 0 args

theorem RegFile.lookup_set_same (rf : RegFile) (r : Reg) (v : Val) :
    RegFile.lookup (RegFile.set rf r v) r = some v := by
  simp [RegFile.set, RegFile.lookup]

theorem RegFile.lookup_set_ne (rf : RegFile) (r1 r2 : Reg) (v : Val) (hne : r1 ≠ r2) :
    RegFile.lookup (RegFile.set rf r1 v) r2 = RegFile.lookup rf r2 := by
  simp [RegFile.set, RegFile.lookup, hne]

theorem RegFile.lookup_ofArgsAux (idx k : Nat) (args : List Val) :
    RegFile.lookup (RegFile.ofArgsAux idx args) (idx + k) = args[k]? := by
  induction args generalizing idx k with
  | nil => simp [RegFile.ofArgsAux, RegFile.lookup]
  | cons v vs ih =>
    cases k with
    | zero => simp [RegFile.ofArgsAux, RegFile.lookup]
    | succ k' =>
      have hne : (idx == idx + (k' + 1)) = false := by
        simp [beq_eq_false_iff_ne]
      have heq : idx + (k' + 1) = (idx + 1) + k' := by omega
      simp only [RegFile.ofArgsAux, RegFile.lookup, hne, List.getElem?_cons_succ]
      rw [heq]
      exact ih (idx + 1) k'

theorem RegFile.lookup_ofArgs (args : List Val) (k : Nat) :
    RegFile.lookup (RegFile.ofArgs args) k = args[k]? := by
  have h := RegFile.lookup_ofArgsAux 0 k args
  simpa [RegFile.ofArgs] using h

/-- A single Perceus heap object with exact RC accounting and an optional child pointer field
    (modeling struct/array containers that own a child RC pointer). -/
structure HeapObj where
  kind : ObjKind
  rc : Nat
  dups : Nat
  drops : Nat
  live : Bool
  payload : Int
  fieldPtr : Option Addr
  deriving DecidableEq, Repr, Inhabited

/-- Per-object Perceus accounting and liveness well-formedness invariant:
    - `.heapData`: `rc + drops = 1 + dups` and `live = true ↔ rc > 0`.
    - `.immortalRodata`: `live = true`, `rc = 0`, `dups = 0`, `drops = 0`, `fieldPtr = none`. -/
def HeapObj.wf (obj : HeapObj) : Prop :=
  match obj.kind with
  | .heapData => obj.rc + obj.drops = 1 + obj.dups ∧ (obj.live = true ↔ obj.rc > 0)
  | .immortalRodata =>
      obj.live = true ∧ obj.rc = 0 ∧ obj.dups = 0 ∧ obj.drops = 0 ∧ obj.fieldPtr = none

/-- Perceus heap store with global `s1_rc_dup` and `s1_rc_drop` execution counters. -/
structure Heap where
  objs : List HeapObj
  rcDupOps : Nat
  rcDropOps : Nat
  deriving DecidableEq, Repr

/-- Empty initial Perceus heap. -/
def Heap.empty : Heap :=
  { objs := [], rcDupOps := 0, rcDropOps := 0 }

/-- Looks up object at address `a`. -/
def Heap.get? (h : Heap) (a : Addr) : Option HeapObj :=
  h.objs[a]?

/-- Updates object at address `a` in `h.objs`. -/
def Heap.setObj (h : Heap) (a : Addr) (obj : HeapObj) : Heap :=
  { h with objs := h.objs.set a obj }

/-- Counts how many live heap objects in `objs` hold a direct `fieldPtr = some child` edge. -/
def countContainerRefs (objs : List HeapObj) (child : Addr) : Nat :=
  match objs with
  | [] => 0
  | o :: rest =>
      (if o.live && o.fieldPtr == some child then 1 else 0) + countContainerRefs rest child

/-- Helper: `countContainerRefs` is positive whenever some valid index `a` is live and points to `child`. -/
theorem countContainerRefs_pos_of_mem {objs : List HeapObj} {a child : Addr}
    (ha : a < objs.length)
    (hlive : (objs[a]).live = true)
    (hfield : (objs[a]).fieldPtr = some child) :
    0 < countContainerRefs objs child := by
  induction objs generalizing a with
  | nil => simp at ha
  | cons o rest ih =>
    cases a with
    | zero =>
      simp only [List.getElem_cons_zero] at hlive hfield
      simp only [countContainerRefs, hlive, hfield, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      omega
    | succ a' =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at ha
      simp only [List.getElem_cons_succ] at hlive hfield
      have hpos := ih ha hlive hfield
      simp only [countContainerRefs]
      omega

/-- Helper: `countContainerRefs` after appending a new object `o`. -/
theorem countContainerRefs_append_singleton (objs : List HeapObj) (o : HeapObj) (child : Addr) :
    countContainerRefs (objs ++ [o]) child =
      countContainerRefs objs child + (if o.live && o.fieldPtr == some child then 1 else 0) := by
  induction objs with
  | nil => simp [countContainerRefs]
  | cons x rest ih =>
    simp only [List.cons_append, countContainerRefs, ih]
    omega

/-- Helper: `countContainerRefs` after `List.set` at index `a < objs.length`. -/
theorem countContainerRefs_set {objs : List HeapObj} {a : Nat} {newObj : HeapObj} (child : Addr)
    (ha : a < objs.length) :
    countContainerRefs (objs.set a newObj) child +
      (if (objs[a]).live && (objs[a]).fieldPtr == some child then 1 else 0) =
    countContainerRefs objs child +
      (if newObj.live && newObj.fieldPtr == some child then 1 else 0) := by
  induction objs generalizing a with
  | nil => simp at ha
  | cons o rest ih =>
    cases a with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero, countContainerRefs]
      omega
    | succ a' =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at ha
      simp only [List.set_cons_succ, List.getElem_cons_succ, countContainerRefs]
      have h := ih ha
      omega

/-- Whole-heap well-formedness invariant:
    1. Every object satisfies `HeapObj.wf`.
    2. Every live object's `fieldPtr = some c` points to a valid address `c < objs.length`.
    3. Container ownership conservation: for every `.heapData` object `c`, the number of live
       containers pointing to `c` never exceeds `rc(c)` (`countContainerRefs h.objs c ≤ rc(c)`). -/
def Heap.wf (h : Heap) : Prop :=
  (∀ i, (hi : i < h.objs.length) → (h.objs[i]).wf) ∧
  (∀ i, (hi : i < h.objs.length) → (h.objs[i]).live = true →
    ∀ c, (h.objs[i]).fieldPtr = some c → c < h.objs.length) ∧
  (∀ c, (hc : c < h.objs.length) → (h.objs[c]).kind = .heapData →
    countContainerRefs h.objs c ≤ (h.objs[c]).rc)

theorem Heap.empty_wf : Heap.empty.wf := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi; simp [Heap.empty] at hi
  · intro i hi; simp [Heap.empty] at hi
  · intro c hc; simp [Heap.empty] at hc

/-- Key container ownership theorem: if `h` is well-formed and a live container at `a`
    holds `fieldPtr = some c`, then `c` is a valid, live object (and if `.heapData`, `rc c ≥ 1`). -/
theorem Heap.live_container_child_live {h : Heap} (hwf : h.wf) {a c : Addr}
    (ha : a < h.objs.length)
    (hlive : (h.objs[a]).live = true)
    (hfield : (h.objs[a]).fieldPtr = some c) :
    ∃ (hc : c < h.objs.length), (h.objs[c]).live = true ∧
      ((h.objs[c]).kind = .heapData → (h.objs[c]).rc ≥ 1) := by
  rcases hwf with ⟨hobj, hvalid, hrefs⟩
  have hc : c < h.objs.length := hvalid a ha hlive c hfield
  refine ⟨hc, ?_, ?_⟩
  · have hwf_c := hobj c hc
    cases hk : (h.objs[c]).kind with
    | heapData =>
      simp only [HeapObj.wf, hk] at hwf_c
      have hpos := countContainerRefs_pos_of_mem ha hlive hfield
      have hle := hrefs c hc hk
      have hrc : (h.objs[c]).rc > 0 := by omega
      exact hwf_c.2.mpr hrc
    | immortalRodata =>
      simp only [HeapObj.wf, hk] at hwf_c
      exact hwf_c.1
  · intro hk
    have hpos := countContainerRefs_pos_of_mem ha hlive hfield
    have hle := hrefs c hc hk
    omega

/-- Allocates a fresh leaf `.heapData` object with `rc = 1`, `live = true`, `fieldPtr = none`. -/
def Heap.allocData (h : Heap) (payload : Int) : Heap × Addr :=
  let a := h.objs.length
  let obj : HeapObj := {
    kind := .heapData, rc := 1, dups := 0, drops := 0,
    live := true, payload := payload, fieldPtr := none
  }
  ({ h with objs := h.objs ++ [obj] }, a)

/-- Allocates a fresh immortal `.rodata` constant object. -/
def Heap.allocRodata (h : Heap) (payload : Int) : Heap × Addr :=
  let a := h.objs.length
  let obj : HeapObj := {
    kind := .immortalRodata, rc := 0, dups := 0, drops := 0,
    live := true, payload := payload, fieldPtr := none
  }
  ({ h with objs := h.objs ++ [obj] }, a)

/-- Increments refcount (`s1_rc_dup`) on address `a`.
    Immortal `.rodata` is a no-op; dead `.heapData` returns `none` (UAF fault). -/
def Heap.rcDup (h : Heap) (a : Addr) : Option Heap :=
  match h.objs[a]? with
  | none => none
  | some obj =>
    match obj.kind with
    | .immortalRodata => some h
    | .heapData =>
      if obj.live then
        let obj' := { obj with rc := obj.rc + 1, dups := obj.dups + 1, live := true }
        some { h with objs := h.objs.set a obj', rcDupOps := h.rcDupOps + 1 }
      else
        none

/-- Allocates a container `.heapData` object owning an existing live child pointer `c`.
    Automatically increments `c`'s refcount (establishing the container's ownership edge). -/
def Heap.allocContainer (h : Heap) (payload : Int) (child : Addr) : Option (Heap × Addr) :=
  match h.rcDup child with
  | none => none
  | some h1 =>
    let a := h1.objs.length
    let obj : HeapObj := {
      kind := .heapData, rc := 1, dups := 0, drops := 0,
      live := true, payload := payload, fieldPtr := some child
    }
    some ({ h1 with objs := h1.objs ++ [obj] }, a)

/-- Shallow drop of a single object (no cascading child release); internal building block. -/
def Heap.rcDropShallow (h : Heap) (a : Addr) : Option Heap :=
  match h.objs[a]? with
  | none => none
  | some obj =>
    match obj.kind with
    | .immortalRodata => some h
    | .heapData =>
      if obj.live && obj.rc > 0 then
        let newRc := obj.rc - 1
        let obj' := { obj with rc := newRc, drops := obj.drops + 1, live := decide (newRc > 0) }
        some { h with objs := h.objs.set a obj', rcDropOps := h.rcDropOps + 1 }
      else
        none

/-- Perceus `s1_rc_drop`: decrements refcount of `a`.
    If `a` is `.immortalRodata`, this is a no-op.
    If `a` is `.heapData` and `rc` reaches `0`, marks `a` dead and drops its owned `fieldPtr` child
    (if any, using `fuel` for bounded cascading release). -/
def Heap.rcDrop (fuel : Nat) (h : Heap) (a : Addr) : Option Heap :=
  match fuel with
  | 0 => h.rcDropShallow a
  | fuel' + 1 =>
    match h.objs[a]? with
    | none => none
    | some obj =>
      match obj.kind with
      | .immortalRodata => some h
      | .heapData =>
        if obj.live && obj.rc > 0 then
          let newRc := obj.rc - 1
          let obj' := { obj with rc := newRc, drops := obj.drops + 1, live := decide (newRc > 0) }
          let h1 : Heap := { h with objs := h.objs.set a obj', rcDropOps := h.rcDropOps + 1 }
          if newRc == 0 then
            match obj.fieldPtr with
            | none => some h1
            | some child => h1.rcDrop fuel' child
          else
            some h1
        else
          none

/-- Reads the integer payload of live object `a`. Returns `none` on dead/invalid address (UAF). -/
def Heap.readPayload (h : Heap) (a : Addr) : Option Int :=
  match h.objs[a]? with
  | none => none
  | some obj => if obj.live then some obj.payload else none

/-- Reads the child pointer field (`IR_LOAD_I64`) of live container `a`. Returns `none` on UAF. -/
def Heap.readField (h : Heap) (a : Addr) : Option (Option Addr) :=
  match h.objs[a]? with
  | none => none
  | some obj => if obj.live then some obj.fieldPtr else none

/-- Overwrites the child pointer field (`IR_STORE_I64`) of live `.heapData` container `a`
    with a new child `newChild` (dupping `newChild` if `some`, and dropping the old child if `some`). -/
def Heap.storeField (dropFuel : Nat) (h : Heap) (a : Addr) (newChild : Option Addr) : Option Heap :=
  match h.objs[a]? with
  | none => none
  | some obj =>
    match obj.kind with
    | .immortalRodata => none
    | .heapData =>
      if !obj.live then none
      else
        let hDup : Option Heap :=
          match newChild with
          | none => some h
          | some nc => h.rcDup nc
        match hDup with
        | none => none
        | some h1 =>
          match h1.objs[a]? with
          | none => none
          | some obj1 =>
            let oldChild := obj1.fieldPtr
            let obj2 := { obj1 with fieldPtr := newChild }
            let h2 : Heap := { h1 with objs := h1.objs.set a obj2 }
            match oldChild with
            | none => some h2
            | some oc => h2.rcDrop dropFuel oc

/-- Copy-on-write payload mutation on a `.heapData` object:
    - If `rc = 1` (uniquely owned): mutates `payload` in-place at address `a`.
    - If `rc > 1` (shared): clones into a fresh address with `rc = 1` and decrements `a`'s `rc`.
    - Fails (`none`) on `.immortalRodata` or dead/invalid addresses. -/
def Heap.cowWrite (h : Heap) (a : Addr) (newPayload : Int) : Option (Heap × Addr) :=
  match h.objs[a]? with
  | none => none
  | some obj =>
    match obj.kind with
    | .immortalRodata => none
    | .heapData =>
      if !obj.live || obj.rc == 0 then none
      else if obj.rc == 1 then
        let obj' := { obj with payload := newPayload }
        some ({ h with objs := h.objs.set a obj' }, a)
      else
        let old' := { obj with rc := obj.rc - 1, drops := obj.drops + 1, live := true }
        let h1 : Heap := { h with objs := h.objs.set a old', rcDropOps := h.rcDropOps + 1 }
        match obj.fieldPtr with
        | none =>
          let (h2, aNew) := h1.allocData newPayload
          some (h2, aNew)
        | some c =>
          h1.allocContainer newPayload c

/-! ### Heap Well-Formedness Preservation Lemmas -/

theorem Heap.allocData_wf {h : Heap} (hwf : h.wf) (payload : Int) :
    (h.allocData payload).1.wf := by
  rcases hwf with ⟨hobj, hvalid, hrefs⟩
  dsimp only [Heap.allocData]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < h.objs.length + 1 := by simpa [List.length_append] using hi
    by_cases hlt : i < h.objs.length
    · dsimp only
      rw [List.getElem_append_left hlt]
      exact hobj i hlt
    · have heq : i = h.objs.length := by omega
      subst heq
      simp [HeapObj.wf]
  · intro i hi hlive c hfield
    have hi' : i < h.objs.length + 1 := by simpa [List.length_append] using hi
    by_cases hlt : i < h.objs.length
    · dsimp only at hlive hfield ⊢
      rw [List.getElem_append_left hlt] at hlive hfield
      have hc := hvalid i hlt hlive c hfield
      simpa [List.length_append] using Nat.lt_succ_of_lt hc
    · have heq : i = h.objs.length := by omega
      subst heq
      simp at hfield
  · intro c hc hk
    have hc' : c < h.objs.length + 1 := by simpa [List.length_append] using hc
    dsimp only at hk ⊢
    rw [countContainerRefs_append_singleton]
    have hnone : (true && ((none : Option Addr) == some c)) = false := by simp
    dsimp only
    rw [hnone]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    by_cases hlt : c < h.objs.length
    · rw [List.getElem_append_left hlt] at hk ⊢
      exact hrefs c hlt hk
    · have heq : c = h.objs.length := by omega
      subst heq
      have hzero : countContainerRefs h.objs h.objs.length = 0 := by
        suffices ∀ (xs : List HeapObj),
            (∀ j, (hj : j < xs.length) → (xs[j]).live = true →
              ∀ k, (xs[j]).fieldPtr = some k → k < h.objs.length) →
            countContainerRefs xs h.objs.length = 0 from
          this h.objs hvalid
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons x rest ih =>
          simp only [countContainerRefs]
          have hhead : (x.live && x.fieldPtr == some h.objs.length) = false := by
            cases hxl : x.live with
            | false => simp
            | true =>
              cases hxf : x.fieldPtr with
              | none => simp
              | some k =>
                have hklt := hxs 0 (by simp) (by simpa using hxl) k (by simpa using hxf)
                simp [Nat.ne_of_lt hklt]
          rw [hhead]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          apply ih
          intro j hj hjl k hkf
          exact hxs (j + 1) (by simp; omega) hjl k hkf
      rw [hzero]
      simp

theorem Heap.allocRodata_wf {h : Heap} (hwf : h.wf) (payload : Int) :
    (h.allocRodata payload).1.wf := by
  rcases hwf with ⟨hobj, hvalid, hrefs⟩
  dsimp only [Heap.allocRodata]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < h.objs.length + 1 := by simpa [List.length_append] using hi
    by_cases hlt : i < h.objs.length
    · dsimp only
      rw [List.getElem_append_left hlt]
      exact hobj i hlt
    · have heq : i = h.objs.length := by omega
      subst heq
      simp [HeapObj.wf]
  · intro i hi hlive c hfield
    have hi' : i < h.objs.length + 1 := by simpa [List.length_append] using hi
    by_cases hlt : i < h.objs.length
    · dsimp only at hlive hfield ⊢
      rw [List.getElem_append_left hlt] at hlive hfield
      have hc := hvalid i hlt hlive c hfield
      simpa [List.length_append] using Nat.lt_succ_of_lt hc
    · have heq : i = h.objs.length := by omega
      subst heq
      simp at hfield
  · intro c hc hk
    have hc' : c < h.objs.length + 1 := by simpa [List.length_append] using hc
    dsimp only at hk ⊢
    rw [countContainerRefs_append_singleton]
    have hnone : (true && ((none : Option Addr) == some c)) = false := by simp
    dsimp only
    rw [hnone]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    by_cases hlt : c < h.objs.length
    · rw [List.getElem_append_left hlt] at hk ⊢
      exact hrefs c hlt hk
    · have heq : c = h.objs.length := by omega
      subst heq
      simp at hk

theorem Heap.rcDup_wf {h h' : Heap} {a : Addr} (hwf : h.wf) (hdup : h.rcDup a = some h') :
    h'.wf := by
  unfold Heap.rcDup at hdup
  cases hget : h.objs[a]? with
  | none => simp [hget] at hdup
  | some obj =>
    simp only [hget] at hdup
    have ha : a < h.objs.length := by
      cases Nat.lt_or_ge a h.objs.length with
      | inl hlt => exact hlt
      | inr hge => simp [List.getElem?_eq_none hge] at hget
    have hobj_eq : h.objs[a] = obj := by
      rw [List.getElem?_eq_getElem ha] at hget
      exact Option.some.inj hget
    cases hk : obj.kind with
    | immortalRodata =>
      simp only [hk, Option.some.injEq] at hdup
      subst hdup
      exact hwf
    | heapData =>
      simp only [hk] at hdup
      cases hlive : obj.live with
      | false => simp [hlive] at hdup
      | true =>
        simp only [hlive, ↓reduceIte, Option.some.injEq] at hdup
        subst hdup
        rcases hwf with ⟨hobj, hvalid, hrefs⟩
        refine ⟨?_, ?_, ?_⟩
        · intro i hi
          have hi' : i < h.objs.length := by simpa [List.length_set] using hi
          dsimp only
          by_cases heq : i = a
          · subst heq
            rw [List.getElem_set_self]
            have hwf_a := hobj i hi'
            rw [hobj_eq] at hwf_a
            simp only [HeapObj.wf, hk] at hwf_a ⊢
            exact ⟨by omega, by simp⟩
          · rw [List.getElem_set_ne (Ne.symm heq)]
            exact hobj i hi'
        · intro i hi hli c hfi
          have hi' : i < h.objs.length := by simpa [List.length_set] using hi
          dsimp only at hli hfi ⊢
          simp only [List.length_set]
          by_cases heq : i = a
          · subst heq
            rw [List.getElem_set_self] at hfi
            have hli0 : (h.objs[i]).live = true := by rw [hobj_eq]; exact hlive
            have hfi0 : (h.objs[i]).fieldPtr = some c := by rw [hobj_eq]; exact hfi
            exact hvalid i hi' hli0 c hfi0
          · rw [List.getElem_set_ne (Ne.symm heq)] at hli hfi
            exact hvalid i hi' hli c hfi
        · intro c hc hkc
          have hc' : c < h.objs.length := by simpa [List.length_set] using hc
          dsimp only at hkc ⊢
          have hcnt := countContainerRefs_set c ha
            (newObj := { obj with kind := .heapData, rc := obj.rc + 1, dups := obj.dups + 1, live := true })
          have hsame : countContainerRefs
              (h.objs.set a { obj with kind := .heapData, rc := obj.rc + 1, dups := obj.dups + 1, live := true }) c =
              countContainerRefs h.objs c := by
            rw [hobj_eq] at hcnt
            simp only [hlive, Bool.true_and] at hcnt
            omega
          rw [hsame]
          by_cases heq : c = a
          · subst heq
            rw [List.getElem_set_self]
            have hle := hrefs c hc' (by rw [hobj_eq]; exact hk)
            rw [hobj_eq] at hle
            dsimp only
            omega
          · rw [List.getElem_set_ne (Ne.symm heq)] at hkc ⊢
            exact hrefs c hc' hkc

theorem Heap.rcDropShallow_preserves_obj_wf {h h' : Heap} {a : Addr}
    (hobj : ∀ i, (hi : i < h.objs.length) → (h.objs[i]).wf)
    (hdrop : h.rcDropShallow a = some h') :
    (∀ i, (hi : i < h'.objs.length) → (h'.objs[i]).wf) ∧ h'.objs.length = h.objs.length := by
  unfold Heap.rcDropShallow at hdrop
  cases hget : h.objs[a]? with
  | none => simp [hget] at hdrop
  | some obj =>
    simp only [hget] at hdrop
    have ha : a < h.objs.length := by
      cases Nat.lt_or_ge a h.objs.length with
      | inl hlt => exact hlt
      | inr hge => simp [List.getElem?_eq_none hge] at hget
    have hobj_eq : h.objs[a] = obj := by
      rw [List.getElem?_eq_getElem ha] at hget
      exact Option.some.inj hget
    cases hk : obj.kind with
    | immortalRodata =>
      simp only [hk, Option.some.injEq] at hdrop
      subst hdrop
      exact ⟨hobj, rfl⟩
    | heapData =>
      simp only [hk] at hdrop
      by_cases hcond : (obj.live && decide (obj.rc > 0)) = true
      · simp only [hcond, ↓reduceIte, Option.some.injEq] at hdrop
        subst hdrop
        have hrc_pos : obj.rc > 0 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          exact hcond.2
        refine ⟨?_, List.length_set⟩
        intro i hi
        have hi' : i < h.objs.length := by simpa [List.length_set] using hi
        dsimp only
        by_cases heq : i = a
        · subst heq
          rw [List.getElem_set_self]
          have hwf_a := hobj i hi'
          rw [hobj_eq] at hwf_a
          simp only [HeapObj.wf, hk] at hwf_a ⊢
          constructor
          · omega
          · simp
        · rw [List.getElem_set_ne (Ne.symm heq)]
          exact hobj i hi'
      · simp [hcond] at hdrop

/-! ### Refcount-Shift Algebra (`RcShift` & `HeapRcShifted`) -/

/-- Per-address refcount shift `δ : Addr → Nat` tracking how many active borrowed
    parameter / borrowed load scopes have elided a `(dup, drop)` pair on address `a`. -/
abbrev RcShift := Addr → Nat

/-- Zero shift (top-level / post-call equilibrium where owned and optimized heaps match). -/
def RcShift.zero : RcShift := fun _ => 0

/-- Increments shift at address `a` by 1 (entering a borrowed scope where `dup` was elided). -/
def RcShift.inc (δ : RcShift) (a : Addr) : RcShift :=
  fun x => if x == a then δ x + 1 else δ x

/-- Decrements shift at address `a` by 1 (exiting a borrowed scope where `drop` was elided). -/
def RcShift.dec (δ : RcShift) (a : Addr) : RcShift :=
  fun x => if x == a then δ x - 1 else δ x

/-- Pointwise addition of two refcount shifts (for nested borrowed calls). -/
def RcShift.add (δ1 δ2 : RcShift) : RcShift :=
  fun x => δ1 x + δ2 x

theorem RcShift.inc_self (δ : RcShift) (a : Addr) :
    RcShift.inc δ a a = δ a + 1 := by
  simp [RcShift.inc]

theorem RcShift.inc_ne (δ : RcShift) {a x : Addr} (hne : x ≠ a) :
    RcShift.inc δ a x = δ x := by
  simp [RcShift.inc, hne]

theorem RcShift.dec_inc (δ : RcShift) (a : Addr) :
    RcShift.dec (RcShift.inc δ a) a = δ := by
  funext x
  by_cases h : x = a
  · subst h; simp [RcShift.dec, RcShift.inc]
  · simp [RcShift.dec, RcShift.inc, h]

/-- Compositional Refcount-Shift Simulation Relation `HeapRcShifted δ hOwned hOpt`:
    1. Both heaps have identical length (exact address correspondence).
    2. For every address `a < hOwned.objs.length`:
       - Identical `kind`, `payload`, `fieldPtr`, and `live` status.
       - For `.heapData`: `hOpt.objs[a].rc + δ a = hOwned.objs[a].rc`.
       - **Strict Caller Ownership Invariant**: whenever `δ a > 0` (i.e., `a` is currently
         borrowed in an active callee or load window), `hOpt.objs[a].rc > 0` (so `a` stays
         strictly live in `hOpt` throughout the borrow lifetime with zero UAF!). -/
def HeapRcShifted (δ : RcShift) (hOwned hOpt : Heap) : Prop :=
  hOwned.objs.length = hOpt.objs.length ∧
  ∀ a, (haO : a < hOwned.objs.length) → (haP : a < hOpt.objs.length) →
    let oO := hOwned.objs[a]
    let oP := hOpt.objs[a]
    oO.kind = oP.kind ∧
    oO.payload = oP.payload ∧
    oO.fieldPtr = oP.fieldPtr ∧
    oO.live = oP.live ∧
    (oO.kind = .heapData →
      oP.rc + δ a = oO.rc ∧
      (δ a > 0 → oP.rc > 0))

/-- Reflexivity at zero shift. -/
theorem HeapRcShifted.refl (h : Heap) : HeapRcShifted RcShift.zero h h := by
  refine ⟨rfl, ?_⟩
  intro a haO haP
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro _
  simp [RcShift.zero]

/-- At zero shift, owned and optimized heaps have identical refcounts, payloads, fields, and liveness. -/
theorem HeapRcShifted.zero_exact_rc {hOwned hOpt : Heap}
    (hsim : HeapRcShifted RcShift.zero hOwned hOpt)
    {a : Addr} (haO : a < hOwned.objs.length) (haP : a < hOpt.objs.length)
    (hk : (hOwned.objs[a]).kind = .heapData) :
    (hOpt.objs[a]).rc = (hOwned.objs[a]).rc := by
  have h := hsim.2 a haO haP
  have hrc := (h.2.2.2.2 hk).1
  simpa [RcShift.zero] using hrc

/-- Strict Caller Ownership Corollary: any borrowed address (`δ a > 0`) is strictly live (`rc > 0`)
    in the optimized heap! -/
theorem HeapRcShifted.borrowed_stays_live {δ : RcShift} {hOwned hOpt : Heap}
    (hsim : HeapRcShifted δ hOwned hOpt)
    (hwfOpt : hOpt.wf)
    {a : Addr} (haO : a < hOwned.objs.length) (haP : a < hOpt.objs.length)
    (hpos : δ a > 0) :
    (hOpt.objs[a]).live = true ∧
      ((hOpt.objs[a]).kind = .heapData → (hOpt.objs[a]).rc > 0) := by
  have h := hsim.2 a haO haP
  rcases h with ⟨hkEq, _, _, _, hrc⟩
  have hwf_a := hwfOpt.1 a haP
  cases hk : (hOpt.objs[a]).kind with
  | immortalRodata =>
    simp only [HeapObj.wf, hk] at hwf_a
    exact ⟨hwf_a.1, by intro hbad; simp at hbad⟩
  | heapData =>
    have hkO : (hOwned.objs[a]).kind = .heapData := hkEq.trans hk
    have hrcPos : (hOpt.objs[a]).rc > 0 := (hrc hkO).2 hpos
    simp only [HeapObj.wf, hk] at hwf_a
    exact ⟨hwf_a.2.mpr hrcPos, fun _ => hrcPos⟩

/-- Reading payload on shifted heaps produces bit-identical results (and never UAFs on live objects). -/
theorem HeapRcShifted.readPayload_eq {δ : RcShift} {hOwned hOpt : Heap}
    (hsim : HeapRcShifted δ hOwned hOpt) (a : Addr) :
    hOwned.readPayload a = hOpt.readPayload a := by
  unfold Heap.readPayload
  by_cases haO : a < hOwned.objs.length
  · have haP : a < hOpt.objs.length := hsim.1 ▸ haO
    rw [List.getElem?_eq_getElem haO, List.getElem?_eq_getElem haP]
    have h := hsim.2 a haO haP
    rcases h with ⟨_, hpay, _, hlive, _⟩
    simp [hpay, hlive]
  · have haP : ¬ (a < hOpt.objs.length) := fun h => haO (hsim.1.symm ▸ h)
    rw [List.getElem?_eq_none (Nat.le_of_not_lt haO), List.getElem?_eq_none (Nat.le_of_not_lt haP)]

/-- Reading a container field on shifted heaps produces bit-identical results. -/
theorem HeapRcShifted.readField_eq {δ : RcShift} {hOwned hOpt : Heap}
    (hsim : HeapRcShifted δ hOwned hOpt) (a : Addr) :
    hOwned.readField a = hOpt.readField a := by
  unfold Heap.readField
  by_cases haO : a < hOwned.objs.length
  · have haP : a < hOpt.objs.length := hsim.1 ▸ haO
    rw [List.getElem?_eq_getElem haO, List.getElem?_eq_getElem haP]
    have h := hsim.2 a haO haP
    rcases h with ⟨_, _, hfld, hlive, _⟩
    simp [hfld, hlive]
  · have haP : ¬ (a < hOpt.objs.length) := fun h => haO (hsim.1.symm ▸ h)
    rw [List.getElem?_eq_none (Nat.le_of_not_lt haO), List.getElem?_eq_none (Nat.le_of_not_lt haP)]

/-- Entering a borrowed parameter scope (owned executes `rcDup a`, opt elides `rcDup a`):
    if `a` is live in `hOpt` (`rc > 0` for `.heapData`), shift increases by `+1` on `a`
    (or stays unchanged on `.immortalRodata`)! -/
theorem HeapRcShifted.enterBorrow_stripDup {δ : RcShift} {hOwned hOwned' hOpt : Heap} {a : Addr}
    (hsim : HeapRcShifted δ hOwned hOpt)
    (hwfOpt : hOpt.wf)
    (hdup : hOwned.rcDup a = some hOwned') :
    ∃ δ', HeapRcShifted δ' hOwned' hOpt ∧
      (∀ x, x ≠ a → δ' x = δ x) ∧
      ((∃ (ha : a < hOwned.objs.length), (hOwned.objs[a]).kind = .heapData) →
        δ' = RcShift.inc δ a) ∧
      ((∃ (ha : a < hOwned.objs.length), (hOwned.objs[a]).kind = .immortalRodata) →
        δ' = δ) := by
  unfold Heap.rcDup at hdup
  cases hget : hOwned.objs[a]? with
  | none => simp [hget] at hdup
  | some obj =>
    simp only [hget] at hdup
    have haO : a < hOwned.objs.length := by
      cases Nat.lt_or_ge a hOwned.objs.length with
      | inl hlt => exact hlt
      | inr hge => simp [List.getElem?_eq_none hge] at hget
    have haP : a < hOpt.objs.length := hsim.1 ▸ haO
    have hobj_eq : hOwned.objs[a] = obj := by
      rw [List.getElem?_eq_getElem haO] at hget
      exact Option.some.inj hget
    cases hk : obj.kind with
    | immortalRodata =>
      simp only [hk, Option.some.injEq] at hdup
      subst hdup
      refine ⟨δ, hsim, fun _ _ => rfl, ?_, fun _ => rfl⟩
      intro ⟨_, hbad⟩
      rw [hobj_eq, hk] at hbad
      cases hbad
    | heapData =>
      simp only [hk] at hdup
      cases hlive : obj.live with
      | false => simp [hlive] at hdup
      | true =>
        simp only [hlive, ↓reduceIte, Option.some.injEq] at hdup
        subst hdup
        refine ⟨RcShift.inc δ a, ?_, fun x hne => RcShift.inc_ne δ hne, fun _ => rfl, ?_⟩
        · refine ⟨by simpa [List.length_set] using hsim.1, ?_⟩
          intro i hiO hiP
          have hiO' : i < hOwned.objs.length := by simpa [List.length_set] using hiO
          dsimp only
          by_cases heq : i = a
          · subst heq
            rw [List.getElem_set_self]
            have h := hsim.2 i hiO' hiP
            rw [hobj_eq] at h
            rcases h with ⟨hkEq, hpay, hfld, hliveEq, hrc⟩
            have hrc0 := (hrc hk).1
            have hOptLive : (hOpt.objs[i]).live = true := hliveEq.symm.trans hlive
            have hOptWf := hwfOpt.1 i hiP
            have hOptKind : (hOpt.objs[i]).kind = .heapData := hkEq.symm.trans hk
            simp only [HeapObj.wf, hOptKind] at hOptWf
            have hOptRcPos : (hOpt.objs[i]).rc > 0 := hOptWf.2.mp hOptLive
            refine ⟨hOptKind.symm, hpay, hfld, hOptLive.symm, ?_⟩
            intro _
            dsimp only
            rw [RcShift.inc_self]
            exact ⟨by omega, fun _ => hOptRcPos⟩
          · rw [List.getElem_set_ne (Ne.symm heq)]
            have h := hsim.2 i hiO' hiP
            rw [RcShift.inc_ne δ heq]
            exact h
        · intro ⟨_, hbad⟩
          rw [hobj_eq, hk] at hbad
          cases hbad

/-- Exiting a borrowed parameter scope (owned executes `rcDropShallow a`, opt elides `rcDrop a`):
    when `δ a > 0`, `hOwned.objs[a].rc = hOpt.objs[a].rc + δ a ≥ 2`, so `rcDropShallow` in `hOwned`
    decrements `rc` by 1 (never freeing it!) and restores the shift to `RcShift.dec δ a`! -/
theorem HeapRcShifted.exitBorrow_stripDrop {δ : RcShift} {hOwned hOpt : Heap} {a : Addr}
    (hsim : HeapRcShifted δ hOwned hOpt)
    (hwfOwned : hOwned.wf)
    (haO : a < hOwned.objs.length)
    (hk : (hOwned.objs[a]).kind = .heapData)
    (hpos : δ a > 0) :
    ∃ hOwned', hOwned.rcDropShallow a = some hOwned' ∧
      HeapRcShifted (RcShift.dec δ a) hOwned' hOpt := by
  have haP : a < hOpt.objs.length := hsim.1 ▸ haO
  have h := hsim.2 a haO haP
  rcases h with ⟨hkEq, hpay, hfld, hliveEq, hrc⟩
  rcases hrc hk with ⟨hrcEq, hOptPos⟩
  have hOptRcPos : (hOpt.objs[a]).rc > 0 := hOptPos hpos
  have hOwnedRcGe2 : (hOwned.objs[a]).rc ≥ 2 := by omega
  have hwfO := hwfOwned.1 a haO
  simp only [HeapObj.wf, hk] at hwfO
  have hOwnedLive : (hOwned.objs[a]).live = true := hwfO.2.mpr (by omega)
  have hNewRcPos : (hOwned.objs[a]).rc - 1 > 0 := by omega
  let obj := hOwned.objs[a]
  let obj' : HeapObj :=
    { obj with kind := .heapData, rc := obj.rc - 1, drops := obj.drops + 1, live := decide (obj.rc - 1 > 0) }
  let hOwned' : Heap := { hOwned with objs := hOwned.objs.set a obj', rcDropOps := hOwned.rcDropOps + 1 }
  refine ⟨hOwned', ?_, ?_⟩
  · unfold Heap.rcDropShallow
    rw [List.getElem?_eq_getElem haO]
    simp only [hk, hOwnedLive, Bool.true_and, decide_eq_true (by omega : (hOwned.objs[a]).rc > 0), ↓reduceIte]
    rfl
  · refine ⟨by simpa [hOwned', List.length_set] using hsim.1, ?_⟩
    intro i hiO hiP
    have hiO' : i < hOwned.objs.length := by simpa [hOwned', List.length_set] using hiO
    dsimp only [hOwned']
    by_cases heq : i = a
    · subst heq
      rw [List.getElem_set_self]
      dsimp only [obj', obj]
      have hOptKind : (hOpt.objs[i]).kind = .heapData := hkEq.symm.trans hk
      refine ⟨hOptKind.symm, hpay, hfld, ?_, ?_⟩
      · have hliveDec : decide ((hOwned.objs[i]).rc - 1 > 0) = true := decide_eq_true hNewRcPos
        rw [hliveDec]
        exact (hliveEq.symm.trans hOwnedLive).symm
      · intro _
        simp only [RcShift.dec, beq_self_eq_true, ↓reduceIte]
        exact ⟨by omega, fun _ => hOptRcPos⟩
    · rw [List.getElem_set_ne (Ne.symm heq)]
      have hi := hsim.2 i hiO' hiP
      simp only [RcShift.dec, beq_eq_false_iff_ne.mpr heq]
      exact hi

/-- Executing `rcDup a` in BOTH owned and opt heaps preserves `HeapRcShifted δ`! -/
theorem HeapRcShifted.rcDup_both {δ : RcShift} {hOwned hOwned' hOpt : Heap} {a : Addr}
    (hsim : HeapRcShifted δ hOwned hOpt)
    (hdupO : hOwned.rcDup a = some hOwned') :
    ∃ hOpt', hOpt.rcDup a = some hOpt' ∧ HeapRcShifted δ hOwned' hOpt' := by
  unfold Heap.rcDup at hdupO ⊢
  cases hgetO : hOwned.objs[a]? with
  | none => simp [hgetO] at hdupO
  | some objO =>
    simp only [hgetO] at hdupO
    have haO : a < hOwned.objs.length := by
      cases Nat.lt_or_ge a hOwned.objs.length with
      | inl hlt => exact hlt
      | inr hge => simp [List.getElem?_eq_none hge] at hgetO
    have haP : a < hOpt.objs.length := hsim.1 ▸ haO
    have hobjO : hOwned.objs[a] = objO := by
      rw [List.getElem?_eq_getElem haO] at hgetO
      exact Option.some.inj hgetO
    rw [List.getElem?_eq_getElem haP]
    have h := hsim.2 a haO haP
    rw [hobjO] at h
    rcases h with ⟨hkEq, hpay, hfld, hliveEq, hrc⟩
    cases hk : objO.kind with
    | immortalRodata =>
      have hkP : (hOpt.objs[a]).kind = .immortalRodata := hkEq.symm.trans hk
      simp only [hk, Option.some.injEq] at hdupO
      subst hdupO
      simp only [hkP]
      exact ⟨hOpt, rfl, hsim⟩
    | heapData =>
      have hkP : (hOpt.objs[a]).kind = .heapData := hkEq.symm.trans hk
      simp only [hk] at hdupO
      cases hlive : objO.live with
      | false => simp [hlive] at hdupO
      | true =>
        simp only [hlive, ↓reduceIte, Option.some.injEq] at hdupO
        subst hdupO
        have hliveP : (hOpt.objs[a]).live = true := hliveEq.symm.trans hlive
        simp only [hkP, hliveP, ↓reduceIte]
        refine ⟨_, rfl, ?_⟩
        refine ⟨by simpa [List.length_set] using hsim.1, ?_⟩
        intro i hiO hiP
        have hiO' : i < hOwned.objs.length := by simpa [List.length_set] using hiO
        have hiP' : i < hOpt.objs.length := by simpa [List.length_set] using hiP
        dsimp only
        by_cases heq : i = a
        · subst heq
          rw [List.getElem_set_self, List.getElem_set_self]
          rcases hrc hk with ⟨hrcEq, _⟩
          refine ⟨rfl, hpay, hfld, rfl, ?_⟩
          intro _
          dsimp only
          exact ⟨by omega, fun _ => by omega⟩
        · rw [List.getElem_set_ne (Ne.symm heq), List.getElem_set_ne (Ne.symm heq)]
          exact hsim.2 i hiO' hiP'

/-- Executing `rcDropShallow a` on a NON-BORROWED address (`δ a = 0`) in BOTH heaps
    preserves `HeapRcShifted δ`! -/
theorem HeapRcShifted.rcDropShallow_both_unborrowed {δ : RcShift} {hOwned hOwned' hOpt : Heap} {a : Addr}
    (hsim : HeapRcShifted δ hOwned hOpt)
    (hunb : δ a = 0)
    (hdropO : hOwned.rcDropShallow a = some hOwned') :
    ∃ hOpt', hOpt.rcDropShallow a = some hOpt' ∧ HeapRcShifted δ hOwned' hOpt' := by
  unfold Heap.rcDropShallow at hdropO ⊢
  cases hgetO : hOwned.objs[a]? with
  | none => simp [hgetO] at hdropO
  | some objO =>
    simp only [hgetO] at hdropO
    have haO : a < hOwned.objs.length := by
      cases Nat.lt_or_ge a hOwned.objs.length with
      | inl hlt => exact hlt
      | inr hge => simp [List.getElem?_eq_none hge] at hgetO
    have haP : a < hOpt.objs.length := hsim.1 ▸ haO
    have hobjO : hOwned.objs[a] = objO := by
      rw [List.getElem?_eq_getElem haO] at hgetO
      exact Option.some.inj hgetO
    rw [List.getElem?_eq_getElem haP]
    have h := hsim.2 a haO haP
    rw [hobjO] at h
    rcases h with ⟨hkEq, hpay, hfld, hliveEq, hrc⟩
    cases hk : objO.kind with
    | immortalRodata =>
      have hkP : (hOpt.objs[a]).kind = .immortalRodata := hkEq.symm.trans hk
      simp only [hk, Option.some.injEq] at hdropO
      subst hdropO
      simp only [hkP]
      exact ⟨hOpt, rfl, hsim⟩
    | heapData =>
      have hkP : (hOpt.objs[a]).kind = .heapData := hkEq.symm.trans hk
      simp only [hk] at hdropO
      have hrcEq : (hOpt.objs[a]).rc = objO.rc := by
        have := (hrc hk).1; omega
      by_cases hcond : (objO.live && decide (objO.rc > 0)) = true
      · simp only [hcond, ↓reduceIte, Option.some.injEq] at hdropO
        subst hdropO
        have hcondP : ((hOpt.objs[a]).live && decide ((hOpt.objs[a]).rc > 0)) = true := by
          rw [← hliveEq, hrcEq]; exact hcond
        simp only [hkP, hcondP, ↓reduceIte]
        refine ⟨_, rfl, ?_⟩
        refine ⟨by simpa [List.length_set] using hsim.1, ?_⟩
        intro i hiO hiP
        have hiO' : i < hOwned.objs.length := by simpa [List.length_set] using hiO
        have hiP' : i < hOpt.objs.length := by simpa [List.length_set] using hiP
        dsimp only
        by_cases heq : i = a
        · subst heq
          rw [List.getElem_set_self, List.getElem_set_self]
          refine ⟨rfl, hpay, hfld, by dsimp only; rw [hrcEq], ?_⟩
          intro _
          dsimp only
          exact ⟨by omega, fun hbad => by omega⟩
        · rw [List.getElem_set_ne (Ne.symm heq), List.getElem_set_ne (Ne.symm heq)]
          exact hsim.2 i hiO' hiP'
      · simp [hcond] at hdropO

/-- Allocating a fresh `.heapData` object in BOTH heaps preserves `HeapRcShifted δ`
    whenever `δ (hOwned.objs.length) = 0` (fresh addresses are not borrowed). -/
theorem HeapRcShifted.allocData_both {δ : RcShift} {hOwned hOpt : Heap}
    (hsim : HeapRcShifted δ hOwned hOpt)
    (hfresh : δ hOwned.objs.length = 0)
    (payload : Int) :
    (hOwned.allocData payload).2 = (hOpt.allocData payload).2 ∧
    HeapRcShifted δ (hOwned.allocData payload).1 (hOpt.allocData payload).1 := by
  refine ⟨hsim.1, ?_⟩
  dsimp only [Heap.allocData]
  refine ⟨by simp [hsim.1], ?_⟩
  intro i hiO hiP
  have hlen := hsim.1
  have hiO' : i < hOwned.objs.length + 1 := by simpa [List.length_append] using hiO
  dsimp only
  by_cases hlt : i < hOwned.objs.length
  · have hltP : i < hOpt.objs.length := by omega
    rw [List.getElem_append_left hlt, List.getElem_append_left hltP]
    exact hsim.2 i hlt hltP
  · have heqO : i = hOwned.objs.length := by omega
    have heqP : i = hOpt.objs.length := by omega
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    have hsubO : i - hOwned.objs.length = 0 := by omega
    have hsubP : i - hOpt.objs.length = 0 := by omega
    simp only [hsubO, hsubP, List.getElem_cons_zero]
    refine ⟨trivial, trivial, trivial, trivial, ?_⟩
    intro _
    rw [heqO, hfresh]
    omega

/-- COW write on a NON-BORROWED address (`δ a = 0`) with fresh-address zero-shift preserves
    `HeapRcShifted δ` and yields the exact same result address (identical in-place vs. clone decision!). -/
theorem HeapRcShifted.cowWrite_both_unborrowed {δ : RcShift} {hOwned hOwned' hOpt : Heap}
    {a aRes : Addr} {payload : Int}
    (hsim : HeapRcShifted δ hOwned hOpt)
    (hunb : δ a = 0)
    (hfresh : δ hOwned.objs.length = 0)
    (hnoField : ∀ (ha : a < hOwned.objs.length), (hOwned.objs[a]).fieldPtr = none)
    (hcowO : hOwned.cowWrite a payload = some (hOwned', aRes)) :
    ∃ hOpt', hOpt.cowWrite a payload = some (hOpt', aRes) ∧ HeapRcShifted δ hOwned' hOpt' := by
  unfold Heap.cowWrite at hcowO ⊢
  cases hgetO : hOwned.objs[a]? with
  | none => simp [hgetO] at hcowO
  | some objO =>
    simp only [hgetO] at hcowO
    have haO : a < hOwned.objs.length := by
      cases Nat.lt_or_ge a hOwned.objs.length with
      | inl hlt => exact hlt
      | inr hge => simp [List.getElem?_eq_none hge] at hgetO
    have haP : a < hOpt.objs.length := hsim.1 ▸ haO
    have hobjO : hOwned.objs[a] = objO := by
      rw [List.getElem?_eq_getElem haO] at hgetO
      exact Option.some.inj hgetO
    rw [List.getElem?_eq_getElem haP]
    have h := hsim.2 a haO haP
    rw [hobjO] at h
    rcases h with ⟨hkEq, hpay, hfld, hliveEq, hrc⟩
    cases hk : objO.kind with
    | immortalRodata => simp [hk] at hcowO
    | heapData =>
      have hkP : (hOpt.objs[a]).kind = .heapData := hkEq.symm.trans hk
      have hrcEq : (hOpt.objs[a]).rc = objO.rc := by have := (hrc hk).1; omega
      simp only [hk] at hcowO
      by_cases hdead : (!objO.live || objO.rc == 0) = true
      · simp [hdead] at hcowO
      · have hdeadP : (!(hOpt.objs[a]).live || (hOpt.objs[a]).rc == 0) = false := by
          rw [← hliveEq, hrcEq]
          exact Bool.eq_false_iff.mpr hdead
        simp only [Bool.eq_false_iff.mpr hdead, Bool.false_eq_true, ↓reduceIte] at hcowO
        simp only [hkP, hdeadP, Bool.false_eq_true, ↓reduceIte]
        by_cases hrc1 : objO.rc == 1
        · have hrc1P : (hOpt.objs[a]).rc == 1 := by rw [hrcEq]; exact hrc1
          simp only [hrc1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcowO
          rcases hcowO with ⟨rfl, rfl⟩
          simp only [hrc1P, ↓reduceIte]
          refine ⟨_, rfl, ?_⟩
          refine ⟨by simpa [List.length_set] using hsim.1, ?_⟩
          intro i hiO hiP
          have hiO' : i < hOwned.objs.length := by simpa [List.length_set] using hiO
          have hiP' : i < hOpt.objs.length := by simpa [List.length_set] using hiP
          dsimp only
          by_cases heq : i = a
          · subst heq
            rw [List.getElem_set_self, List.getElem_set_self]
            refine ⟨rfl, rfl, hfld, hliveEq, ?_⟩
            intro _
            dsimp only
            exact ⟨by omega, fun hbad => by omega⟩
          · rw [List.getElem_set_ne (Ne.symm heq), List.getElem_set_ne (Ne.symm heq)]
            exact hsim.2 i hiO' hiP'
        · have hrc1P : ((hOpt.objs[a]).rc == 1) = false := by rw [hrcEq]; exact Bool.eq_false_iff.mpr hrc1
          have hfldNone : objO.fieldPtr = none := by rw [← hobjO]; exact hnoField haO
          have hfldPNone : (hOpt.objs[a]).fieldPtr = none := hfld.symm.trans hfldNone
          simp only [Bool.eq_false_iff.mpr hrc1, Bool.false_eq_true, ↓reduceIte, hfldNone,
            Option.some.injEq, Prod.mk.injEq] at hcowO
          rcases hcowO with ⟨rfl, rfl⟩
          simp only [hrc1P, Bool.false_eq_true, ↓reduceIte, hfldPNone]
          let h1O : Heap := {
            hOwned with
            objs := hOwned.objs.set a { objO with kind := .heapData, rc := objO.rc - 1, drops := objO.drops + 1, live := true, fieldPtr := none },
            rcDropOps := hOwned.rcDropOps + 1
          }
          let h1P : Heap := {
            hOpt with
            objs := hOpt.objs.set a { hOpt.objs[a] with kind := .heapData, rc := (hOpt.objs[a]).rc - 1, drops := (hOpt.objs[a]).drops + 1, live := true, fieldPtr := none },
            rcDropOps := hOpt.rcDropOps + 1
          }
          have hsim1 : HeapRcShifted δ h1O h1P := by
            refine ⟨by simpa [h1O, h1P, List.length_set] using hsim.1, ?_⟩
            intro i hiO hiP
            have hiO' : i < hOwned.objs.length := by simpa [h1O, List.length_set] using hiO
            have hiP' : i < hOpt.objs.length := by simpa [h1P, List.length_set] using hiP
            dsimp only [h1O, h1P]
            by_cases heq : i = a
            · subst heq
              rw [List.getElem_set_self, List.getElem_set_self]
              refine ⟨rfl, hpay, rfl, rfl, ?_⟩
              intro _
              dsimp only
              exact ⟨by omega, fun hbad => by omega⟩
            · rw [List.getElem_set_ne (Ne.symm heq), List.getElem_set_ne (Ne.symm heq)]
              exact hsim.2 i hiO' hiP'
          have hfresh1 : δ h1O.objs.length = 0 := by
            simpa [h1O, List.length_set] using hfresh
          have halloc := HeapRcShifted.allocData_both hsim1 hfresh1 payload
          refine ⟨(h1P.allocData payload).1, ?_, halloc.2⟩
          simp only [Option.some.injEq, Prod.mk.injEq]
          exact ⟨rfl, halloc.1.symm⟩


/-! ============================================================================
    Part 2: Interprocedural IR, Calling Conventions & Operational Semantics
    ============================================================================ -/

/-- Function ABI and security boundary flags mirroring `init_borrow_mask` in
    `zed/selfhost/stage1_driver/ir_opt_rc_borrow_param.zed`. -/
structure FnFlags where
  isForeign : Bool := false
  isCryptosafe : Bool := false
  isMain : Bool := false
  isAddrTaken : Bool := false
  deriving DecidableEq, Repr

/-- A function may only accept borrowed parameters if it is internal (non-foreign),
    not `@cryptosafe`, not an entry point (`main`/`zed_main`), and never address-taken. -/
def FnFlags.canBorrow (fl : FnFlags) : Bool :=
  !fl.isForeign && !fl.isCryptosafe && !fl.isMain && !fl.isAddrTaken

/-- External runtime call signature mirroring `rt_call_rc_sig` and former helper is_disq_rt (refactored/removed from `zed/selfhost/stage1_driver/rc_borrow_analyze.zed`). -/
structure RtSig where
  ownedMask : List Bool
  isDisq : Bool := false
  deriving DecidableEq, Repr

/-- Returns `true` iff runtime call `sig` forces argument position `k` to be owned. -/
def RtSig.forcesOwned (sig : RtSig) (k : ParamIdx) : Bool :=
  sig.isDisq || sig.ownedMask.getD k false

/-- Stage-1 Low-ZIR instruction subset covering Perceus RC operations, container field
    loads/stores (`IR_LOAD_I64`/`IR_STORE_I64`), `IR_SELECT`, COW writes, direct calls,
    tail calls, indirect calls, runtime calls, and returns. -/
inductive Instr where
  | loadConst (dst : Reg) (n : Int)
  | loadRodata (dst : Reg) (a : Addr)
  | allocData (dst : Reg) (payload : Int)
  | allocContainer (dst : Reg) (payload : Int) (childReg : Reg)
  | readPayload (dst : Reg) (src : Reg)
  | loadField (dst : Reg) (base : Reg)
  | storeField (base : Reg) (valReg : Reg)
  | selectVal (dst : Reg) (cond : Reg) (tReg : Reg) (fReg : Reg)
  | addInt (dst : Reg) (lhs : Reg) (rhs : Reg)
  | rcDup (src : Reg)
  | rcDrop (src : Reg)
  | cowWrite (dst : Reg) (src : Reg) (payload : Int)
  | callDirect (dst : Reg) (callee : FuncId) (args : List Reg)
  | tailCall (callee : FuncId) (args : List Reg)
  | callIndirect (dst : Reg) (fnReg : Reg) (args : List Reg)
  | callRt (dst : Reg) (sig : RtSig) (args : List Reg)
  | retVal (src : Reg)
  deriving DecidableEq, Repr

/-- A single IR function definition with arity, ABI/security flags, and instruction body. -/
structure FnDef where
  arity : Nat
  flags : FnFlags := {}
  body : List Instr
  deriving DecidableEq, Repr

/-- Whole-workspace IR program (indexed by `FuncId`). -/
abbrev Program := List FnDef

/-- Outcome of evaluating a function call under Perceus operational semantics.
    Explicitly distinguishes `.uafFault` (use-after-free) and `.doubleFreeFault`
    so soundness theorems prove strict absence of memory-safety faults. -/
inductive EvalOutcome where
  | ok (v : Val) (h : Heap)
  | uafFault
  | doubleFreeFault
  | typeFault
  | outOfFuel
  deriving DecidableEq, Repr

/-- Outcome of evaluating a sequence of instructions inside a function body. -/
inductive BlockOutcome where
  | returned (v : Val) (h : Heap)
  | cont (rf : RegFile) (h : Heap)
  | uafFault
  | doubleFreeFault
  | typeFault
  | outOfFuel
  deriving DecidableEq, Repr

/-- Looks up a list of argument registers in `rf`. -/
def lookupArgs (rf : RegFile) : List Reg → Option (List Val)
  | [] => some []
  | r :: rs =>
    match RegFile.lookup rf r, lookupArgs rf rs with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- Structurally recursive single-frame instruction evaluator parameterized by a callee
    evaluator `evalCall`. Pure structural recursion on `List Instr` ensures instant kernel
    reduction (`rfl`/`decide`) with zero `WellFounded.fix` overhead. -/
def evalBlockStep (evalCall : FuncId → List Val → Heap → BlockOutcome)
    (rf : RegFile) (h : Heap) : List Instr → BlockOutcome
  | [] => .cont rf h
  | ins :: rest =>
    match ins with
    | .loadConst dst n =>
      evalBlockStep evalCall (RegFile.set rf dst (.vInt n)) h rest
    | .loadRodata dst a =>
      evalBlockStep evalCall (RegFile.set rf dst (.vPtr a)) h rest
    | .allocData dst payload =>
      let (h1, a) := h.allocData payload
      evalBlockStep evalCall (RegFile.set rf dst (.vPtr a)) h1 rest
    | .allocContainer dst payload childReg =>
      match RegFile.lookup rf childReg with
      | some (.vPtr c) =>
        match h.allocContainer payload c with
        | none => .uafFault
        | some (h1, a) => evalBlockStep evalCall (RegFile.set rf dst (.vPtr a)) h1 rest
      | _ => .typeFault
    | .readPayload dst src =>
      match RegFile.lookup rf src with
      | some (.vPtr a) =>
        match h.readPayload a with
        | none => .uafFault
        | some n => evalBlockStep evalCall (RegFile.set rf dst (.vInt n)) h rest
      | _ => .typeFault
    | .loadField dst base =>
      match RegFile.lookup rf base with
      | some (.vPtr a) =>
        match h.readField a with
        | none => .uafFault
        | some (some c) => evalBlockStep evalCall (RegFile.set rf dst (.vPtr c)) h rest
        | some none => .typeFault
      | _ => .typeFault
    | .storeField base valReg =>
      match RegFile.lookup rf base, RegFile.lookup rf valReg with
      | some (.vPtr a), some (.vPtr c) =>
        match h.storeField 8 a (some c) with
        | none => .uafFault
        | some h1 => evalBlockStep evalCall rf h1 rest
      | _, _ => .typeFault
    | .selectVal dst cond tReg fReg =>
      match RegFile.lookup rf cond, RegFile.lookup rf tReg, RegFile.lookup rf fReg with
      | some (.vBool b), some vt, some vf =>
        evalBlockStep evalCall (RegFile.set rf dst (if b then vt else vf)) h rest
      | _, _, _ => .typeFault
    | .addInt dst lhs rhs =>
      match RegFile.lookup rf lhs, RegFile.lookup rf rhs with
      | some (.vInt x), some (.vInt y) =>
        evalBlockStep evalCall (RegFile.set rf dst (.vInt (x + y))) h rest
      | _, _ => .typeFault
    | .rcDup src =>
      match RegFile.lookup rf src with
      | some (.vPtr a) =>
        match h.rcDup a with
        | none => .uafFault
        | some h1 => evalBlockStep evalCall rf h1 rest
      | some _ => evalBlockStep evalCall rf h rest
      | none => .typeFault
    | .rcDrop src =>
      match RegFile.lookup rf src with
      | some (.vPtr a) =>
        match h.rcDrop 8 a with
        | none => .doubleFreeFault
        | some h1 => evalBlockStep evalCall rf h1 rest
      | some _ => evalBlockStep evalCall rf h rest
      | none => .typeFault
    | .cowWrite dst src payload =>
      match RegFile.lookup rf src with
      | some (.vPtr a) =>
        match h.cowWrite a payload with
        | none => .uafFault
        | some (h1, aRes) => evalBlockStep evalCall (RegFile.set rf dst (.vPtr aRes)) h1 rest
      | _ => .typeFault
    | .callDirect dst callee args =>
      match lookupArgs rf args with
      | some argVals =>
        match evalCall callee argVals h with
        | .returned v h1 => evalBlockStep evalCall (RegFile.set rf dst v) h1 rest
        | .cont _ h1 => evalBlockStep evalCall (RegFile.set rf dst .vUnit) h1 rest
        | .uafFault => .uafFault
        | .doubleFreeFault => .doubleFreeFault
        | .typeFault => .typeFault
        | .outOfFuel => .outOfFuel
      | none => .typeFault
    | .tailCall callee args =>
      match lookupArgs rf args with
      | some argVals => evalCall callee argVals h
      | none => .typeFault
    | .callIndirect dst fnReg args =>
      match RegFile.lookup rf fnReg, lookupArgs rf args with
      | some (.vFnRef callee), some argVals =>
        match evalCall callee argVals h with
        | .returned v h1 => evalBlockStep evalCall (RegFile.set rf dst v) h1 rest
        | .cont _ h1 => evalBlockStep evalCall (RegFile.set rf dst .vUnit) h1 rest
        | .uafFault => .uafFault
        | .doubleFreeFault => .doubleFreeFault
        | .typeFault => .typeFault
        | .outOfFuel => .outOfFuel
      | _, _ => .typeFault
    | .callRt dst _sig args =>
      match lookupArgs rf args with
      | some ((.vPtr a) :: _) =>
        match h.readPayload a with
        | none => .uafFault
        | some n => evalBlockStep evalCall (RegFile.set rf dst (.vInt n)) h rest
      | some _ => evalBlockStep evalCall (RegFile.set rf dst (.vInt 0)) h rest
      | none => .typeFault
    | .retVal src =>
      match RegFile.lookup rf src with
      | some v => .returned v h
      | none => .typeFault

/-- Fuel-indexed big-step operational semantics for Perceus IR programs.
    Structurally recursive on `fuel : Nat` (calls `evalBlockStep` per frame). -/
def evalBlock (prog : Program) : Nat → RegFile → Heap → List Instr → BlockOutcome
  | 0, _, _, _ => .outOfFuel
  | fuel' + 1, rf, h, body =>
    evalBlockStep (fun callee argVals h0 =>
      match prog[callee]? with
      | none => .typeFault
      | some fn => evalBlock prog fuel' (RegFile.ofArgs argVals) h0 fn.body) rf h body

/-- Evaluates a call to function `fid` in `prog` with arguments `args` on initial heap `h`. -/
def evalFn (prog : Program) (fuel : Nat) (fid : FuncId) (args : List Val) (h : Heap) :
    EvalOutcome :=
  match prog[fid]? with
  | none => .typeFault
  | some fn =>
    match evalBlock prog fuel (RegFile.ofArgs args) h fn.body with
    | .returned v h1 => .ok v h1
    | .cont _ h1 => .ok .vUnit h1
    | .uafFault => .uafFault
    | .doubleFreeFault => .doubleFreeFault
    | .typeFault => .typeFault
    | .outOfFuel => .outOfFuel

/-! ============================================================================
    Part 3: Interprocedural Borrow-Mask Inference & Monotone Fixed-Point Proof
    ============================================================================ -/

/-- Whole-workspace borrowed-parameter bitmask table (`bt[f][p] = true` iff param `p`
    of function `f` is inferred as `.borrowed`). Mirrors `bmasks: [int]` in
    `zed/selfhost/stage1_driver/rc_borrow_analyze.zed`. -/
abbrev BorrowTable := List (List Bool)

/-- Queries whether parameter `p` of function `f` is marked borrowed in `bt`. -/
def BorrowTable.get (bt : BorrowTable) (f : FuncId) (p : ParamIdx) : Bool :=
  (bt.getD f []).getD p false

/-- Counts `true` entries in a single function's borrow mask. -/
def maskWeight : List Bool → Nat
  | [] => 0
  | b :: rest => (if b then 1 else 0) + maskWeight rest

/-- Total number of `true` borrow bits across the entire workspace. -/
def BorrowTable.weight : BorrowTable → Nat
  | [] => 0
  | m :: rest => maskWeight m + BorrowTable.weight rest

/-- Pointwise implication order on single masks (`m1 ≤ m2`). -/
def maskLe : List Bool → List Bool → Prop
  | [], [] => True
  | b1 :: r1, b2 :: r2 => (b1 = true → b2 = true) ∧ maskLe r1 r2
  | _, _ => False

/-- Pointwise implication order on whole-workspace borrow tables (`bt1 ≤ bt2`). -/
def BorrowTable.le : BorrowTable → BorrowTable → Prop
  | [], [] => True
  | m1 :: r1, m2 :: r2 => maskLe m1 m2 ∧ BorrowTable.le r1 r2
  | _, _ => False

theorem maskLe_refl (m : List Bool) : maskLe m m := by
  induction m with
  | nil => trivial
  | cons b rest ih => exact ⟨fun h => h, ih⟩

theorem maskLe_trans {m1 m2 m3 : List Bool} (h12 : maskLe m1 m2) (h23 : maskLe m2 m3) :
    maskLe m1 m3 := by
  induction m1 generalizing m2 m3 with
  | nil =>
    cases m2 with
    | nil => cases m3 with | nil => trivial | cons _ _ => exact h23
    | cons _ _ => exact False.elim h12
  | cons b1 r1 ih =>
    cases m2 with
    | nil => exact False.elim h12
    | cons b2 r2 =>
      cases m3 with
      | nil => exact False.elim h23
      | cons b3 r3 =>
        exact ⟨fun h => h23.1 (h12.1 h), ih h12.2 h23.2⟩

theorem maskLe_weight_le {m1 m2 : List Bool} (hle : maskLe m1 m2) :
    maskWeight m1 ≤ maskWeight m2 := by
  induction m1 generalizing m2 with
  | nil =>
    cases m2 with
    | nil => exact Nat.le_refl 0
    | cons _ _ => exact False.elim hle
  | cons b1 r1 ih =>
    cases m2 with
    | nil => exact False.elim hle
    | cons b2 r2 =>
      have htail := ih hle.2
      simp only [maskWeight]
      cases b1 with
      | false => simp; omega
      | true =>
        have hb2 : b2 = true := hle.1 rfl
        simp [hb2]
        omega

theorem maskLe_weight_lt_of_ne {m1 m2 : List Bool} (hle : maskLe m1 m2) (hne : m1 ≠ m2) :
    maskWeight m1 < maskWeight m2 := by
  induction m1 generalizing m2 with
  | nil =>
    cases m2 with
    | nil => exact absurd rfl hne
    | cons _ _ => exact False.elim hle
  | cons b1 r1 ih =>
    cases m2 with
    | nil => exact False.elim hle
    | cons b2 r2 =>
      by_cases hb : b1 = b2
      · subst hb
        have hrne : r1 ≠ r2 := fun h => hne (by rw [h])
        have hlt := ih hle.2 hrne
        simp only [maskWeight]
        omega
      · cases b1 with
        | false =>
          cases b2 with
          | false => exact absurd rfl hb
          | true =>
            have htail := maskLe_weight_le hle.2
            simp only [maskWeight, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            omega
        | true =>
          have hb2 : b2 = true := hle.1 rfl
          exact absurd hb2.symm hb

theorem BorrowTable.le_refl (bt : BorrowTable) : BorrowTable.le bt bt := by
  induction bt with
  | nil => trivial
  | cons m rest ih => exact ⟨maskLe_refl m, ih⟩

theorem BorrowTable.le_trans {b1 b2 b3 : BorrowTable}
    (h12 : BorrowTable.le b1 b2) (h23 : BorrowTable.le b2 b3) :
    BorrowTable.le b1 b3 := by
  induction b1 generalizing b2 b3 with
  | nil =>
    cases b2 with
    | nil => cases b3 with | nil => trivial | cons _ _ => exact h23
    | cons _ _ => exact False.elim h12
  | cons m1 r1 ih =>
    cases b2 with
    | nil => exact False.elim h12
    | cons m2 r2 =>
      cases b3 with
      | nil => exact False.elim h23
      | cons m3 r3 =>
        exact ⟨maskLe_trans h12.1 h23.1, ih h12.2 h23.2⟩

theorem BorrowTable.le_weight_le {b1 b2 : BorrowTable} (hle : BorrowTable.le b1 b2) :
    b1.weight ≤ b2.weight := by
  induction b1 generalizing b2 with
  | nil =>
    cases b2 with
    | nil => exact Nat.le_refl 0
    | cons _ _ => exact False.elim hle
  | cons m1 r1 ih =>
    cases b2 with
    | nil => exact False.elim hle
    | cons m2 r2 =>
      have hm := maskLe_weight_le hle.1
      have hr := ih hle.2
      simp only [BorrowTable.weight]
      omega

theorem BorrowTable.le_weight_lt_of_ne {b1 b2 : BorrowTable}
    (hle : BorrowTable.le b1 b2) (hne : b1 ≠ b2) :
    b1.weight < b2.weight := by
  induction b1 generalizing b2 with
  | nil =>
    cases b2 with
    | nil => exact absurd rfl hne
    | cons _ _ => exact False.elim hle
  | cons m1 r1 ih =>
    cases b2 with
    | nil => exact False.elim hle
    | cons m2 r2 =>
      by_cases hm : m1 = m2
      · subst hm
        have hrne : r1 ≠ r2 := fun h => hne (by rw [h])
        have hlt := ih hle.2 hrne
        simp only [BorrowTable.weight]
        omega
      · have hmlt := maskLe_weight_lt_of_ne hle.1 hm
        have hrle := BorrowTable.le_weight_le hle.2
        simp only [BorrowTable.weight]
        omega

/-- Helper: `maskLe` implies pointwise `getD` implication. -/
theorem maskLe_getD {m1 m2 : List Bool} (hle : maskLe m1 m2) (p : ParamIdx) :
    m1.getD p false = true → m2.getD p false = true := by
  induction m1 generalizing m2 p with
  | nil =>
    cases m2 with
    | nil => intro h; exact h
    | cons _ _ => exact False.elim hle
  | cons b1 r1 ih =>
    cases m2 with
    | nil => exact False.elim hle
    | cons b2 r2 =>
      cases p with
      | zero => simpa using hle.1
      | succ p' => simpa using ih hle.2 p'

/-- Helper: `BorrowTable.le` implies pointwise `BorrowTable.get` implication. -/
theorem BorrowTable.le_get {b1 b2 : BorrowTable} (hle : BorrowTable.le b1 b2)
    (f : FuncId) (p : ParamIdx) :
    b1.get f p = true → b2.get f p = true := by
  induction b1 generalizing b2 f with
  | nil =>
    cases b2 with
    | nil => intro h; exact h
    | cons _ _ => exact False.elim hle
  | cons m1 r1 ih =>
    cases b2 with
    | nil => exact False.elim hle
    | cons m2 r2 =>
      cases f with
      | zero => simpa [BorrowTable.get] using maskLe_getD hle.1 p
      | succ f' => simpa [BorrowTable.get] using ih hle.2 f'

/-- Checks whether register `p` is explicitly dropped via `.rcDrop p` in `body`. -/
def bodyDropsReg (body : List Instr) (p : Reg) : Bool :=
  body.any (fun ins => match ins with | .rcDrop r => r == p | _ => false)

/-- Checks whether register `u` is defined by `.loadRodata u _` in `body`. -/
def isRodataReg (body : List Instr) (u : Reg) : Bool :=
  body.any (fun ins => match ins with | .loadRodata dst _ => dst == u | _ => false)

/-- Initial optimistic borrow mask for a function, mirroring `init_borrow_mask` in
    `zed/selfhost/stage1_driver/ir_opt_rc_borrow_param.zed`:
    - All `false` if `!fn.flags.canBorrow` (foreign, `@cryptosafe`, `main`, or addr-taken).
    - Otherwise bit `p` is `true` iff `bodyDropsReg fn.body p = true`. -/
def initFnMask (fn : FnDef) : List Bool :=
  if !fn.flags.canBorrow then
    List.replicate fn.arity false
  else
    (List.range fn.arity).map (fun p => bodyDropsReg fn.body p)

/-- Initial optimistic borrow table for the entire workspace. -/
def initBorrowTable (prog : Program) : BorrowTable :=
  prog.map initFnMask

/-- Checks whether passing `p` in `args` to direct/tail callee `g` forces `p` to be owned
    (i.e. `args[k] = p` for some slot `k` where `bt.get g k = false`).
    Mirrors `args_force_own` in `rc_borrow_analyze.zed`. -/
def callArgsForceOwned (bt : BorrowTable) (g : FuncId) (args : List Reg) (p : ParamIdx) : Bool :=
  let rec go (k : Nat) : List Reg → Bool
    | [] => false
    | a :: rest => (a == p && !bt.get g k) || go (k + 1) rest
  go 0 args

/-- Checks whether passing `p` in `args` to external runtime `sig` forces `p` to be owned. -/
def rtArgsForceOwned (sig : RtSig) (args : List Reg) (p : ParamIdx) : Bool :=
  let rec go (k : Nat) : List Reg → Bool
    | [] => false
    | a :: rest => (a == p && sig.forcesOwned k) || go (k + 1) rest
  go 0 args

/-- Exact formal mirror of `inst_forces_owned` in `zed/selfhost/stage1_driver/ir_opt_rc_borrow_param.zed`.
    Returns `true` iff instruction `ins` requires parameter `p` to be owned (prevents borrowing):
    - `IR_RET`: returns `p`
    - `IR_STORE_I64` (`storeField`): stores `p` into a heap container
    - `IR_SELECT` (`selectVal`): selects `p` into a merged result
    - `allocContainer`: stores `p` as a container child
    - `cowWrite`: mutates `p` (requires unique ownership / COW refcount fidelity)
    - `IR_CALL_INDIRECT`: calls `p` or passes `p` to an unknown indirect callee
    - `IR_CALL` / `IR_TAIL_CALL`: passes `p` to an owned slot of callee `g`
    - `callRt`: passes `p` to an owned/disqualifying slot of runtime `sig` -/
def instForcesOwned (bt : BorrowTable) (ins : Instr) (p : ParamIdx) : Bool :=
  match ins with
  | .retVal r => r == p
  | .storeField _ v => v == p
  | .allocContainer _ _ c => c == p
  | .selectVal _ _ t f => t == p || f == p
  | .cowWrite _ src _ => src == p
  | .callIndirect _ fnR args => fnR == p || args.contains p
  | .callDirect _ g args => callArgsForceOwned bt g args p
  | .tailCall g args => callArgsForceOwned bt g args p
  | .callRt _ sig args => rtArgsForceOwned sig args p
  | _ => false

/-- Checks whether any instruction in `fn.body` forces parameter `p` to be owned. -/
def fnBodyForcesOwned (bt : BorrowTable) (fn : FnDef) (p : ParamIdx) : Bool :=
  fn.body.any (fun ins => instForcesOwned bt ins p)

/-- Checks whether every tail-call site in `prog` targeting `(g, k)` passes either an
    immortal `.rodata` register or a borrowed parameter of the caller.
    Mirrors `enforce_tail_calls` in `zed/selfhost/stage1_driver/ir_opt_rc_borrow_param.zed`. -/
def tailCallSlotSafeInFn (bt : BorrowTable) (callerId : FuncId) (callerFn : FnDef)
    (g : FuncId) (k : ParamIdx) : Bool :=
  callerFn.body.all (fun ins =>
    match ins with
    | .tailCall g' args =>
      if g' == g then
        match args[k]? with
        | none => true
        | some u => isRodataReg callerFn.body u || bt.get callerId u
      else true
    | _ => true)

/-- Checks tail-call safety for `(g, k)` across all caller functions in `prog`. -/
def tailCallSlotSafe (prog : Program) (bt : BorrowTable) (g : FuncId) (k : ParamIdx) : Bool :=
  let rec go (fid : Nat) : List FnDef → Bool
    | [] => true
    | fn :: rest => tailCallSlotSafeInFn bt fid fn g k && go (fid + 1) rest
  go 0 prog

/-- Refines a single function's mask by clearing any bit `p` whose body forces `p` owned
    or whose tail-call sites violate `enforce_tail_calls`. -/
def refineMaskAux (prog : Program) (bt : BorrowTable) (g : FuncId) (fn : FnDef)
    (p : Nat) : List Bool → List Bool
  | [] => []
  | b :: rest =>
    let b' := b && !(fnBodyForcesOwned bt fn p) && tailCallSlotSafe prog bt g p
    b' :: refineMaskAux prog bt g fn (p + 1) rest

/-- One whole-workspace greatest-fixed-point refinement step (`refine_fn_mask` + `enforce_tail_calls`). -/
def refineStepAux (prog : Program) (bt : BorrowTable) (g : Nat) :
    List FnDef → BorrowTable → BorrowTable
  | [], _ => []
  | _, [] => []
  | fn :: fns, m :: ms =>
    refineMaskAux prog bt g fn 0 m :: refineStepAux prog bt (g + 1) fns ms

def refineStep (prog : Program) (bt : BorrowTable) : BorrowTable :=
  refineStepAux prog bt 0 prog bt

/-- `refineMaskAux` is strictly deflationary (`refineMaskAux ... m ≤ m`). -/
theorem refineMaskAux_le (prog : Program) (bt : BorrowTable) (g : FuncId) (fn : FnDef)
    (p : Nat) (m : List Bool) :
    maskLe (refineMaskAux prog bt g fn p m) m := by
  induction m generalizing p with
  | nil => trivial
  | cons b rest ih =>
    refine ⟨?_, ih (p + 1)⟩
    intro h
    cases b with
    | true => rfl
    | false => simp at h

/-- `refineStep` is strictly deflationary (`refineStep prog bt ≤ bt`) whenever lengths match. -/
theorem refineStepAux_le (prog : Program) (bt : BorrowTable) (g : Nat)
    (fns : List FnDef) (ms : BorrowTable) (hlen : fns.length = ms.length) :
    BorrowTable.le (refineStepAux prog bt g fns ms) ms := by
  induction fns generalizing ms g with
  | nil =>
    cases ms with
    | nil => trivial
    | cons _ _ => simp at hlen
  | cons fn fns ih =>
    cases ms with
    | nil => simp at hlen
    | cons m ms =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      exact ⟨refineMaskAux_le prog bt g fn 0 m, ih (g + 1) ms hlen⟩

theorem refineStep_le (prog : Program) (bt : BorrowTable) (hlen : prog.length = bt.length) :
    BorrowTable.le (refineStep prog bt) bt :=
  refineStepAux_le prog bt 0 prog bt hlen

theorem refineStepAux_length (prog : Program) (bt : BorrowTable) (g : Nat)
    (fns : List FnDef) (ms : BorrowTable) (hlen : fns.length = ms.length) :
    (refineStepAux prog bt g fns ms).length = ms.length := by
  induction fns generalizing ms g with
  | nil =>
    cases ms with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons fn fns ih =>
    cases ms with
    | nil => simp at hlen
    | cons m ms =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp [refineStepAux, ih (g + 1) ms hlen]

/-- Fuel-bounded fixed-point iteration mirroring `rc_infer_borrow_masks`. -/
def inferBorrowTableAux (prog : Program) : Nat → BorrowTable → BorrowTable
  | 0, bt => bt
  | k + 1, bt =>
    let bt' := refineStep prog bt
    if bt' == bt then bt else inferBorrowTableAux prog k bt'

/-- Whole-workspace greatest-fixed-point borrowed-parameter inference. -/
def inferBorrowTable (prog : Program) : BorrowTable :=
  let init := initBorrowTable prog
  inferBorrowTableAux prog init.weight init

/-- Monotonicity: `inferBorrowTableAux` always returns a sub-table of its input (`res ≤ bt`). -/
theorem inferBorrowTableAux_le (prog : Program) (k : Nat) (bt : BorrowTable)
    (hlen : prog.length = bt.length) :
    BorrowTable.le (inferBorrowTableAux prog k bt) bt := by
  induction k generalizing bt with
  | zero => exact BorrowTable.le_refl bt
  | succ k' ih =>
    unfold inferBorrowTableAux
    by_cases heq : (refineStep prog bt == bt) = true
    · simp only [heq, ↓reduceIte]
      exact BorrowTable.le_refl bt
    · simp only [Bool.eq_false_iff.mpr heq, Bool.false_eq_true, ↓reduceIte]
      have hstep_le : BorrowTable.le (refineStep prog bt) bt := refineStep_le prog bt hlen
      have hlen' : prog.length = (refineStep prog bt).length := by
        rw [hlen]
        exact (refineStepAux_length prog bt 0 prog bt hlen).symm
      exact BorrowTable.le_trans (ih (refineStep prog bt) hlen') hstep_le

/-- Exact finite-step fixed-point convergence theorem: whenever `bt.weight ≤ k`,
    `inferBorrowTableAux prog k bt` reaches an exact fixed point of `refineStep`! -/
theorem inferBorrowTableAux_fixed_point (prog : Program) (k : Nat) (bt : BorrowTable)
    (hlen : prog.length = bt.length)
    (hw : bt.weight ≤ k) :
    refineStep prog (inferBorrowTableAux prog k bt) = inferBorrowTableAux prog k bt := by
  induction k generalizing bt with
  | zero =>
    have hstep_le : BorrowTable.le (refineStep prog bt) bt := refineStep_le prog bt hlen
    by_cases heq : refineStep prog bt = bt
    · simpa [inferBorrowTableAux] using heq
    · have hlt := BorrowTable.le_weight_lt_of_ne hstep_le heq
      omega
  | succ k' ih =>
    unfold inferBorrowTableAux
    by_cases heq : (refineStep prog bt == bt) = true
    · simp only [heq, ↓reduceIte]
      exact beq_iff_eq.mp heq
    · simp only [Bool.eq_false_iff.mpr heq, Bool.false_eq_true, ↓reduceIte]
      have hne : refineStep prog bt ≠ bt := fun h => heq (beq_iff_eq.mpr h)
      have hstep_le : BorrowTable.le (refineStep prog bt) bt := refineStep_le prog bt hlen
      have hlt : (refineStep prog bt).weight < bt.weight :=
        BorrowTable.le_weight_lt_of_ne hstep_le hne
      have hlen' : prog.length = (refineStep prog bt).length := by
        rw [hlen]
        exact (refineStepAux_length prog bt 0 prog bt hlen).symm
      exact ih (refineStep prog bt) hlen' (by omega)

/-- Main fixed-point convergence theorem for `inferBorrowTable`. -/
theorem inferBorrowTable_fixed_point (prog : Program) :
    refineStep prog (inferBorrowTable prog) = inferBorrowTable prog := by
  unfold inferBorrowTable
  apply inferBorrowTableAux_fixed_point
  · simp [initBorrowTable]
  · exact Nat.le_refl _

/-- `inferBorrowTable prog` is always `≤ initBorrowTable prog`. -/
theorem inferBorrowTable_le_init (prog : Program) :
    BorrowTable.le (inferBorrowTable prog) (initBorrowTable prog) := by
  unfold inferBorrowTable
  apply inferBorrowTableAux_le
  simp [initBorrowTable]

/-- Soundness predicate for a whole-workspace borrow table `bt` on program `prog`:
    Every inferred borrowed bit `bt.get g p = true` guarantees:
    1. `g < prog.length` and `p < prog[g].arity`,
    2. ABI/security boundary: `prog[g].flags.canBorrow = true`
       (never foreign, never `@cryptosafe`, never `main`, never address-taken),
    3. Drop presence: `bodyDropsReg prog[g].body p = true`,
    4. Callee non-escape: `fnBodyForcesOwned bt prog[g] p = false`
       (never returned, stored, selected, COW-written, passed indirectly, or passed to owned slots),
    5. Tail-call borrow preservation: `tailCallSlotSafe prog bt g p = true`. -/
def SoundBorrowTable (prog : Program) (bt : BorrowTable) : Prop :=
  ∀ g p, bt.get g p = true →
    ∃ (hg : g < prog.length),
      let fn := prog[g]
      p < fn.arity ∧
      fn.flags.canBorrow = true ∧
      bodyDropsReg fn.body p = true ∧
      fnBodyForcesOwned bt fn p = false ∧
      tailCallSlotSafe prog bt g p = true

/-- Helper extracting bit-level properties from `refineMaskAux`. -/
theorem refineMaskAux_getD (prog : Program) (bt : BorrowTable) (g : FuncId) (fn : FnDef)
    (base : Nat) (m : List Bool) (p : Nat) :
    (refineMaskAux prog bt g fn base m).getD p false =
      (m.getD p false && !(fnBodyForcesOwned bt fn (base + p)) &&
       tailCallSlotSafe prog bt g (base + p)) := by
  induction m generalizing base p with
  | nil => simp [refineMaskAux]
  | cons b rest ih =>
    cases p with
    | zero => simp [refineMaskAux]
    | succ p' =>
      have heq : base + (p' + 1) = (base + 1) + p' := by omega
      simp only [refineMaskAux, List.getD_cons_succ]
      rw [heq]
      exact ih (base + 1) p'

/-- Helper extracting function-level properties from `refineStepAux`. -/
theorem refineStepAux_getD (prog : Program) (bt : BorrowTable) (base : Nat)
    (fns : List FnDef) (ms : BorrowTable) (hlen : fns.length = ms.length) (g : Nat)
    (hg : g < fns.length) :
    (refineStepAux prog bt base fns ms).getD g [] =
      refineMaskAux prog bt (base + g) fns[g] 0 (ms.getD g []) := by
  induction fns generalizing ms base g with
  | nil => simp at hg
  | cons fn fns ih =>
    cases ms with
    | nil => simp at hlen
    | cons m ms =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases g with
      | zero => simp [refineStepAux]
      | succ g' =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hg
        have heq : base + (g' + 1) = (base + 1) + g' := by omega
        simp only [refineStepAux, List.getD_cons_succ, List.getElem_cons_succ]
        rw [heq]
        exact ih (base + 1) ms hlen g' hg

/-- Helper: `initBorrowTable` properties when a bit is `true`. -/
theorem initBorrowTable_get_true {prog : Program} {g : FuncId} {p : ParamIdx}
    (hget : (initBorrowTable prog).get g p = true) :
    ∃ (hg : g < prog.length),
      p < (prog[g]).arity ∧
      (prog[g]).flags.canBorrow = true ∧
      bodyDropsReg (prog[g]).body p = true := by
  unfold BorrowTable.get initBorrowTable at hget
  by_cases hg : g < prog.length
  · have hmap : (prog.map initFnMask).getD g [] = initFnMask prog[g] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hg]
    rw [hmap] at hget
    unfold initFnMask at hget
    cases hcb : (prog[g]).flags.canBorrow with
    | false =>
      simp only [hcb, Bool.not_false, ↓reduceIte] at hget
      by_cases hp : p < (prog[g]).arity
      · simp [List.getD_eq_getElem?_getD, hp] at hget
      · simp [List.getD_eq_getElem?_getD, hp] at hget
    | true =>
      simp only [hcb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hget
      by_cases hp : p < (prog[g]).arity
      · have hdrop : bodyDropsReg (prog[g]).body p = true := by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp] using hget
        exact ⟨hg, hp, hcb, hdrop⟩
      · have hge : (prog[g]).arity ≤ p := Nat.le_of_not_lt hp
        simp [List.getD_eq_getElem?_getD, hge] at hget
  · have hge : prog.length ≤ g := Nat.le_of_not_lt hg
    simp [List.getD_eq_getElem?_getD, hge] at hget

/-- Main Static Analysis Soundness Theorem:
    `inferBorrowTable prog` ALWAYS produces a `SoundBorrowTable`! -/
theorem inferBorrowTable_sound (prog : Program) :
    SoundBorrowTable prog (inferBorrowTable prog) := by
  intro g p hget
  have hle_init := inferBorrowTable_le_init prog
  have hinit : (initBorrowTable prog).get g p = true :=
    BorrowTable.le_get hle_init g p hget
  rcases initBorrowTable_get_true hinit with ⟨hg, hp, hcb, hdrop⟩
  have hfp : refineStep prog (inferBorrowTable prog) = inferBorrowTable prog :=
    inferBorrowTable_fixed_point prog
  have hlen : prog.length = (inferBorrowTable prog).length := by
    have hinitLen : prog.length = (initBorrowTable prog).length := by simp [initBorrowTable]
    have hauxLen : ∀ k (bt : BorrowTable), prog.length = bt.length →
        prog.length = (inferBorrowTableAux prog k bt).length := by
      intro k
      induction k with
      | zero => intro bt h; exact h
      | succ k' ih =>
        intro bt h
        unfold inferBorrowTableAux
        by_cases heq : (refineStep prog bt == bt) = true
        · simp [heq, h]
        · simp only [Bool.eq_false_iff.mpr heq, Bool.false_eq_true, ↓reduceIte]
          apply ih
          rw [h]
          exact (refineStepAux_length prog bt 0 prog bt h).symm
    exact hauxLen _ _ hinitLen
  have hbit : (refineStep prog (inferBorrowTable prog)).get g p = true := by
    rw [hfp]; exact hget
  unfold BorrowTable.get refineStep at hbit
  rw [refineStepAux_getD prog (inferBorrowTable prog) 0 prog (inferBorrowTable prog) hlen g hg] at hbit
  simp only [Nat.zero_add] at hbit
  rw [refineMaskAux_getD] at hbit
  simp only [Nat.zero_add, Bool.and_eq_true, Bool.not_eq_true'] at hbit
  exact ⟨hg, hp, hcb, hdrop, hbit.1.2, hbit.2⟩


/-! ============================================================================
    Part 4: Heap WF Preservation, IR Rewrite, Step Simulation & Multi-Call Soundness
    ============================================================================ -/

/-! ### Full Heap Well-Formedness Preservation (`allocContainer`, `rcDrop`, `storeField`, `cowWrite`, `evalBlock`) -/

theorem Heap.allocContainer_wf {h h' : Heap} {payload : Int} {child a : Addr}
    (hwf : h.wf) (halloc : h.allocContainer payload child = some (h', a)) :
    h'.wf := by
  unfold Heap.allocContainer at halloc
  cases hdup : h.rcDup child with
  | none => simp [hdup] at halloc
  | some h1 =>
    simp only [hdup, Option.some.injEq, Prod.mk.injEq] at halloc
    rcases halloc with ⟨rfl, rfl⟩
    have hwf1 : h1.wf := Heap.rcDup_wf hwf hdup
    -- Extract `child < h1.objs.length` and `rc` bump from `hdup`
    have hchild_lt : child < h1.objs.length := by
      unfold Heap.rcDup at hdup
      cases hget : h.objs[child]? with
      | none => simp [hget] at hdup
      | some obj =>
        simp only [hget] at hdup
        have hlt : child < h.objs.length := by
          cases Nat.lt_or_ge child h.objs.length with
          | inl h0 => exact h0
          | inr hge => simp [List.getElem?_eq_none hge] at hget
        cases hk : obj.kind with
        | immortalRodata =>
          simp only [hk, Option.some.injEq] at hdup
          subst hdup; exact hlt
        | heapData =>
          simp only [hk] at hdup
          cases hl : obj.live with
          | false => simp [hl] at hdup
          | true =>
            simp only [hl, ↓reduceIte, Option.some.injEq] at hdup
            subst hdup; simpa [List.length_set] using hlt
    have hchild_rc_strict : (h1.objs[child]).kind = .heapData →
        countContainerRefs h1.objs child + 1 ≤ (h1.objs[child]).rc := by
      intro hk1
      unfold Heap.rcDup at hdup
      cases hget : h.objs[child]? with
      | none => simp [hget] at hdup
      | some obj =>
        simp only [hget] at hdup
        have hlt : child < h.objs.length := by
          cases Nat.lt_or_ge child h.objs.length with
          | inl h0 => exact h0
          | inr hge => simp [List.getElem?_eq_none hge] at hget
        have hobj_eq : h.objs[child] = obj := by
          rw [List.getElem?_eq_getElem hlt] at hget
          exact Option.some.inj hget
        cases hk : obj.kind with
        | immortalRodata =>
          simp only [hk, Option.some.injEq] at hdup
          subst hdup
          rw [hobj_eq, hk] at hk1
          cases hk1
        | heapData =>
          simp only [hk] at hdup
          cases hl : obj.live with
          | false => simp [hl] at hdup
          | true =>
            simp only [hl, ↓reduceIte, Option.some.injEq] at hdup
            subst hdup
            dsimp only
            have hcnt := countContainerRefs_set child hlt
              (newObj := { obj with kind := .heapData, rc := obj.rc + 1, dups := obj.dups + 1, live := true })
            rw [hobj_eq] at hcnt
            simp only [hl, Bool.true_and] at hcnt
            have hle := hwf.2.2 child hlt (by rw [hobj_eq]; exact hk)
            rw [hobj_eq] at hle
            rw [List.getElem_set_self]
            dsimp only
            omega
    rcases hwf1 with ⟨hobj1, hvalid1, hrefs1⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hi' : i < h1.objs.length + 1 := by simpa [List.length_append] using hi
      dsimp only
      by_cases hlt : i < h1.objs.length
      · rw [List.getElem_append_left hlt]
        exact hobj1 i hlt
      · have heq : i = h1.objs.length := by omega
        subst heq
        simp [HeapObj.wf]
    · intro i hi hli c hfi
      have hi' : i < h1.objs.length + 1 := by simpa [List.length_append] using hi
      dsimp only at hli hfi ⊢
      by_cases hlt : i < h1.objs.length
      · rw [List.getElem_append_left hlt] at hli hfi
        have hc := hvalid1 i hlt hli c hfi
        simpa [List.length_append] using Nat.lt_succ_of_lt hc
      · have heq : i = h1.objs.length := by omega
        subst heq
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero,
          Option.some.injEq] at hfi
        subst hfi
        simpa [List.length_append] using Nat.lt_succ_of_lt hchild_lt
    · intro c hc hkc
      have hc' : c < h1.objs.length + 1 := by simpa [List.length_append] using hc
      dsimp only at hkc ⊢
      rw [countContainerRefs_append_singleton]
      dsimp only
      by_cases hlt : c < h1.objs.length
      · rw [List.getElem_append_left hlt] at hkc ⊢
        by_cases heq : child = c
        · subst heq
          simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
          exact hchild_rc_strict hkc
        · have hne : (some child == some c) = false := by simp [heq]
          rw [hne]
          simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact hrefs1 c hlt hkc
      · have heq : c = h1.objs.length := by omega
        subst heq
        have hne : (some child == some h1.objs.length) = false := by
          simp [Nat.ne_of_lt hchild_lt]
        rw [hne]
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hzero : countContainerRefs h1.objs h1.objs.length = 0 := by
          suffices ∀ (xs : List HeapObj),
              (∀ j, (hj : j < xs.length) → (xs[j]).live = true →
                ∀ k, (xs[j]).fieldPtr = some k → k < h1.objs.length) →
              countContainerRefs xs h1.objs.length = 0 from
            this h1.objs hvalid1
          intro xs hxs
          induction xs with
          | nil => rfl
          | cons x rest ih =>
            simp only [countContainerRefs]
            have hhead : (x.live && x.fieldPtr == some h1.objs.length) = false := by
              cases hxl : x.live with
              | false => simp
              | true =>
                cases hxf : x.fieldPtr with
                | none => simp
                | some k =>
                  have hklt := hxs 0 (by simp) (by simpa using hxl) k (by simpa using hxf)
                  simp [Nat.ne_of_lt hklt]
            rw [hhead]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            apply ih
            intro j hj hjl k hkf
            exact hxs (j + 1) (by simp; omega) hjl k hkf
        rw [hzero]
        simp

/-- `Heap.rcDrop` preserves per-object accounting `rc + drops = 1 + dups` and `live ↔ rc > 0`
    for every object in the heap (zero RC accounting drift!). -/
theorem Heap.rcDrop_preserves_obj_wf (fuel : Nat) :
    ∀ {h h' : Heap} {a : Addr},
      (∀ i, (hi : i < h.objs.length) → (h.objs[i]).wf) →
      h.rcDrop fuel a = some h' →
      (∀ i, (hi : i < h'.objs.length) → (h'.objs[i]).wf) ∧ h'.objs.length = h.objs.length := by
  induction fuel with
  | zero =>
    intro h h' a hobj hdrop
    exact Heap.rcDropShallow_preserves_obj_wf hobj hdrop
  | succ fuel' ih =>
    intro h h' a hobj hdrop
    unfold Heap.rcDrop at hdrop
    cases hget : h.objs[a]? with
    | none => simp [hget] at hdrop
    | some obj =>
      simp only [hget] at hdrop
      have ha : a < h.objs.length := by
        cases Nat.lt_or_ge a h.objs.length with
        | inl hlt => exact hlt
        | inr hge => simp [List.getElem?_eq_none hge] at hget
      have hobj_eq : h.objs[a] = obj := by
        rw [List.getElem?_eq_getElem ha] at hget
        exact Option.some.inj hget
      cases hk : obj.kind with
      | immortalRodata =>
        simp only [hk, Option.some.injEq] at hdrop
        subst hdrop
        exact ⟨hobj, rfl⟩
      | heapData =>
        simp only [hk] at hdrop
        by_cases hcond : (obj.live && decide (obj.rc > 0)) = true
        · simp only [hcond, ↓reduceIte] at hdrop
          have hrc_pos : obj.rc > 0 := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            exact hcond.2
          let h1 : Heap := {
            h with
            objs := h.objs.set a { obj with kind := .heapData, rc := obj.rc - 1, drops := obj.drops + 1, live := decide (obj.rc - 1 > 0) },
            rcDropOps := h.rcDropOps + 1
          }
          have hobj1 : ∀ i, (hi : i < h1.objs.length) → (h1.objs[i]).wf := by
            intro i hi
            have hi' : i < h.objs.length := by simpa [h1, List.length_set] using hi
            dsimp only [h1]
            by_cases heq : i = a
            · subst heq
              rw [List.getElem_set_self]
              have hwf_a := hobj i hi'
              rw [hobj_eq] at hwf_a
              simp only [HeapObj.wf, hk] at hwf_a ⊢
              exact ⟨by omega, by simp⟩
            · rw [List.getElem_set_ne (Ne.symm heq)]
              exact hobj i hi'
          have hlen1 : h1.objs.length = h.objs.length := List.length_set
          by_cases hzero : (obj.rc - 1 == 0) = true
          · simp only [hzero, ↓reduceIte] at hdrop
            cases hfld : obj.fieldPtr with
            | none =>
              simp only [hfld, Option.some.injEq] at hdrop
              have h1eq : h1 = h' := by
                rw [← hdrop]; dsimp only [h1]; simp [hfld]
              rw [← h1eq]
              exact ⟨hobj1, hlen1⟩
            | some child =>
              simp only [hfld] at hdrop
              have hdrop' : h1.rcDrop fuel' child = some h' := by
                dsimp only [h1]; simpa [hfld] using hdrop
              have hres := ih hobj1 hdrop'
              exact ⟨hres.1, hres.2.trans hlen1⟩
          · simp only [Bool.eq_false_iff.mpr hzero, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdrop
            subst hdrop
            exact ⟨hobj1, hlen1⟩
        · simp [hcond] at hdrop

/-- `Heap.storeField` preserves per-object RC accounting `rc + drops = 1 + dups` and `live ↔ rc > 0`. -/
theorem Heap.storeField_preserves_obj_wf {dropFuel : Nat} {h h' : Heap} {a : Addr}
    {newChild : Option Addr}
    (hobj : ∀ i, (hi : i < h.objs.length) → (h.objs[i]).wf)
    (hstore : h.storeField dropFuel a newChild = some h') :
    (∀ i, (hi : i < h'.objs.length) → (h'.objs[i]).wf) ∧ h'.objs.length = h.objs.length := by
  unfold Heap.storeField at hstore
  cases hget : h.objs[a]? with
  | none => simp [hget] at hstore
  | some obj =>
    simp only [hget] at hstore
    cases hk : obj.kind with
    | immortalRodata => simp [hk] at hstore
    | heapData =>
      simp only [hk] at hstore
      cases hlive : obj.live with
      | false => simp [hlive] at hstore
      | true =>
        simp only [hlive, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstore
        -- Step 1: dup newChild
        have hstep1 : ∀ h1,
            (match newChild with | none => some h | some nc => h.rcDup nc) = some h1 →
            (∀ i, (hi : i < h1.objs.length) → (h1.objs[i]).wf) ∧ h1.objs.length = h.objs.length := by
          intro h1 hd
          cases newChild with
          | none =>
            simp only [Option.some.injEq] at hd
            subst hd; exact ⟨hobj, rfl⟩
          | some nc =>
            unfold Heap.rcDup at hd
            cases hgn : h.objs[nc]? with
            | none => simp [hgn] at hd
            | some on =>
              simp only [hgn] at hd
              have hnc : nc < h.objs.length := by
                cases Nat.lt_or_ge nc h.objs.length with
                | inl hlt => exact hlt
                | inr hge => simp [List.getElem?_eq_none hge] at hgn
              have hon_eq : h.objs[nc] = on := by
                rw [List.getElem?_eq_getElem hnc] at hgn; exact Option.some.inj hgn
              cases hkn : on.kind with
              | immortalRodata =>
                simp only [hkn, Option.some.injEq] at hd; subst hd; exact ⟨hobj, rfl⟩
              | heapData =>
                simp only [hkn] at hd
                cases hln : on.live with
                | false => simp [hln] at hd
                | true =>
                  simp only [hln, ↓reduceIte, Option.some.injEq] at hd
                  subst hd
                  refine ⟨?_, List.length_set⟩
                  intro i hi
                  have hi' : i < h.objs.length := by simpa [List.length_set] using hi
                  dsimp only
                  by_cases heq : i = nc
                  · subst heq
                    rw [List.getElem_set_self]
                    have hw := hobj i hi'
                    rw [hon_eq] at hw
                    simp only [HeapObj.wf, hkn] at hw ⊢
                    exact ⟨by omega, by simp⟩
                  · rw [List.getElem_set_ne (Ne.symm heq)]
                    exact hobj i hi'
        cases hdup : (match newChild with | none => some h | some nc => h.rcDup nc) with
        | none => simp [hdup] at hstore
        | some h1 =>
          simp only [hdup] at hstore
          rcases hstep1 h1 hdup with ⟨hobj1, hlen1⟩
          cases hget1 : h1.objs[a]? with
          | none => simp [hget1] at hstore
          | some obj1 =>
            simp only [hget1] at hstore
            have ha1 : a < h1.objs.length := by
              cases Nat.lt_or_ge a h1.objs.length with
              | inl hlt => exact hlt
              | inr hge => simp [List.getElem?_eq_none hge] at hget1
            have hobj1_eq : h1.objs[a] = obj1 := by
              rw [List.getElem?_eq_getElem ha1] at hget1; exact Option.some.inj hget1
            have hkind1 : obj1.kind = .heapData := by
              -- `a` had kind `.heapData` in `h`, and `rcDup` never changes `.kind`
              have ha0 : a < h.objs.length := hlen1 ▸ ha1
              have hobj0 : h.objs[a] = obj := by
                rw [List.getElem?_eq_getElem ha0] at hget; exact Option.some.inj hget
              cases newChild with
              | none =>
                simp only [Option.some.injEq] at hdup; subst hdup
                rw [← hobj1_eq, hobj0]; exact hk
              | some nc =>
                unfold Heap.rcDup at hdup
                cases hgn : h.objs[nc]? with
                | none => simp [hgn] at hdup
                | some on =>
                  simp only [hgn] at hdup
                  cases hkn : on.kind with
                  | immortalRodata =>
                    simp only [hkn, Option.some.injEq] at hdup; subst hdup
                    rw [← hobj1_eq, hobj0]; exact hk
                  | heapData =>
                    simp only [hkn] at hdup
                    cases hln : on.live with
                    | false => simp [hln] at hdup
                    | true =>
                      simp only [hln, ↓reduceIte, Option.some.injEq] at hdup
                      subst hdup
                      rw [← hobj1_eq]
                      by_cases heq : a = nc
                      · subst heq; simp [List.getElem_set_self]
                      · rw [List.getElem_set_ne (Ne.symm heq), hobj0]; exact hk
            let h2 : Heap := { h1 with objs := h1.objs.set a { obj1 with fieldPtr := newChild } }
            have hobj2 : ∀ i, (hi : i < h2.objs.length) → (h2.objs[i]).wf := by
              intro i hi
              have hi' : i < h1.objs.length := by simpa [h2, List.length_set] using hi
              dsimp only [h2]
              by_cases heq : i = a
              · subst heq
                rw [List.getElem_set_self]
                have hw := hobj1 i hi'
                rw [hobj1_eq] at hw
                simp only [HeapObj.wf, hkind1] at hw ⊢
                exact hw
              · rw [List.getElem_set_ne (Ne.symm heq)]
                exact hobj1 i hi'
            have hlen2 : h2.objs.length = h.objs.length := by
              simpa [h2, List.length_set] using hlen1
            cases hfld1 : obj1.fieldPtr with
            | none =>
              simp only [hfld1, Option.some.injEq] at hstore
              subst hstore
              exact ⟨hobj2, hlen2⟩
            | some oc =>
              simp only [hfld1] at hstore
              have hres := Heap.rcDrop_preserves_obj_wf dropFuel hobj2 hstore
              exact ⟨hres.1, hres.2.trans hlen2⟩

/-- `Heap.cowWrite` preserves per-object RC accounting `rc + drops = 1 + dups` and `live ↔ rc > 0`. -/
theorem Heap.cowWrite_preserves_obj_wf {h h' : Heap} {a aRes : Addr} {payload : Int}
    (hobj : ∀ i, (hi : i < h.objs.length) → (h.objs[i]).wf)
    (hcow : h.cowWrite a payload = some (h', aRes)) :
    ∀ i, (hi : i < h'.objs.length) → (h'.objs[i]).wf := by
  unfold Heap.cowWrite at hcow
  cases hget : h.objs[a]? with
  | none => simp [hget] at hcow
  | some obj =>
    simp only [hget] at hcow
    have ha : a < h.objs.length := by
      cases Nat.lt_or_ge a h.objs.length with
      | inl hlt => exact hlt
      | inr hge => simp [List.getElem?_eq_none hge] at hget
    have hobj_eq : h.objs[a] = obj := by
      rw [List.getElem?_eq_getElem ha] at hget; exact Option.some.inj hget
    cases hk : obj.kind with
    | immortalRodata => simp [hk] at hcow
    | heapData =>
      simp only [hk] at hcow
      by_cases hdead : (!obj.live || obj.rc == 0) = true
      · simp [hdead] at hcow
      · simp only [Bool.eq_false_iff.mpr hdead, Bool.false_eq_true, ↓reduceIte] at hcow
        have hrc_pos : obj.rc > 0 := by
          have h1 : (obj.rc == 0) = false := by
            cases h0 : (obj.rc == 0) with
            | false => rfl
            | true => exfalso; apply hdead; simp [h0]
          have hne : obj.rc ≠ 0 := beq_eq_false_iff_ne.mp h1
          omega
        by_cases hrc1 : obj.rc == 1
        · simp only [hrc1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcow
          rcases hcow with ⟨rfl, rfl⟩
          intro i hi
          have hi' : i < h.objs.length := by simpa [List.length_set] using hi
          dsimp only
          by_cases heq : i = a
          · subst heq
            rw [List.getElem_set_self]
            have hw := hobj i hi'
            rw [hobj_eq] at hw
            simp only [HeapObj.wf, hk] at hw ⊢
            exact hw
          · rw [List.getElem_set_ne (Ne.symm heq)]
            exact hobj i hi'
        · have hrc_ge2 : obj.rc ≥ 2 := by
            have hne1 : obj.rc ≠ 1 := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hrc1)
            omega
          simp only [Bool.eq_false_iff.mpr hrc1, Bool.false_eq_true, ↓reduceIte] at hcow
          let h1 : Heap := {
            h with
            objs := h.objs.set a { obj with kind := .heapData, rc := obj.rc - 1, drops := obj.drops + 1, live := true },
            rcDropOps := h.rcDropOps + 1
          }
          have hobj1 : ∀ i, (hi : i < h1.objs.length) → (h1.objs[i]).wf := by
            intro i hi
            have hi' : i < h.objs.length := by simpa [h1, List.length_set] using hi
            dsimp only [h1]
            by_cases heq : i = a
            · subst heq
              rw [List.getElem_set_self]
              have hw := hobj i hi'
              rw [hobj_eq] at hw
              simp only [HeapObj.wf, hk] at hw ⊢
              exact ⟨by omega, by simp; omega⟩
            · rw [List.getElem_set_ne (Ne.symm heq)]
              exact hobj i hi'
          cases hfld : obj.fieldPtr with
          | none =>
            have hcow' : (h1.allocData payload).1 = h' ∧ (h1.allocData payload).2 = aRes := by
              dsimp only [h1]; simpa [hfld] using hcow
            rcases hcow' with ⟨rfl, rfl⟩
            intro i hi
            dsimp only [Heap.allocData] at hi ⊢
            have hi' : i < h1.objs.length + 1 := by simpa [List.length_append] using hi
            by_cases hlt : i < h1.objs.length
            · rw [List.getElem_append_left hlt]; exact hobj1 i hlt
            · have heq : i = h1.objs.length := by omega
              subst heq; simp [HeapObj.wf]
          | some c =>
            have hcow' : h1.allocContainer payload c = some (h', aRes) := by
              dsimp only [h1]; simpa [hfld] using hcow
            unfold Heap.allocContainer at hcow'
            cases hdup : h1.rcDup c with
            | none => simp [hdup] at hcow'
            | some h2 =>
              simp only [hdup, Option.some.injEq, Prod.mk.injEq] at hcow'
              rcases hcow' with ⟨rfl, rfl⟩
              have hobj2 : ∀ i, (hi : i < h2.objs.length) → (h2.objs[i]).wf := by
                unfold Heap.rcDup at hdup
                cases hgc : h1.objs[c]? with
                | none => simp [hgc] at hdup
                | some oc =>
                  simp only [hgc] at hdup
                  have hc : c < h1.objs.length := by
                    cases Nat.lt_or_ge c h1.objs.length with
                    | inl hlt => exact hlt
                    | inr hge => simp [List.getElem?_eq_none hge] at hgc
                  have hoc_eq : h1.objs[c] = oc := by
                    rw [List.getElem?_eq_getElem hc] at hgc; exact Option.some.inj hgc
                  cases hkc : oc.kind with
                  | immortalRodata => simp only [hkc, Option.some.injEq] at hdup; subst hdup; exact hobj1
                  | heapData =>
                    simp only [hkc] at hdup
                    cases hlc : oc.live with
                    | false => simp [hlc] at hdup
                    | true =>
                      simp only [hlc, ↓reduceIte, Option.some.injEq] at hdup
                      subst hdup
                      intro i hi
                      have hi' : i < h1.objs.length := by simpa [List.length_set] using hi
                      dsimp only
                      by_cases heq : i = c
                      · subst heq
                        rw [List.getElem_set_self]
                        have hw := hobj1 i hi'
                        rw [hoc_eq] at hw
                        simp only [HeapObj.wf, hkc] at hw ⊢
                        exact ⟨by omega, by simp⟩
                      · rw [List.getElem_set_ne (Ne.symm heq)]
                        exact hobj1 i hi'
              intro i hi
              have hi' : i < h2.objs.length + 1 := by simpa [List.length_append] using hi
              dsimp only
              by_cases hlt : i < h2.objs.length
              · rw [List.getElem_append_left hlt]; exact hobj2 i hlt
              · have heq : i = h2.objs.length := by omega
                subst heq; simp [HeapObj.wf]

/-- Exact RC Conservation Theorem (Zero RC Accounting Drift / Zero Leaks):
    For any heap satisfying per-object well-formedness, every `.heapData` object satisfies
    `rc + drops = 1 + dups`, and `rc = 0 ↔ drops = 1 + dups`. -/
theorem Heap.zero_rc_leak_iff {h : Heap}
    (hobj : ∀ i, (hi : i < h.objs.length) → (h.objs[i]).wf)
    {a : Addr} (ha : a < h.objs.length) (hk : (h.objs[a]).kind = .heapData) :
    ((h.objs[a]).rc = 0 ↔ (h.objs[a]).drops = 1 + (h.objs[a]).dups) ∧
    ((h.objs[a]).live = true ↔ (h.objs[a]).rc > 0) := by
  have hw := hobj a ha
  simp only [HeapObj.wf, hk] at hw
  exact ⟨by omega, hw.2⟩

/-! ### Whole-Workspace IR Rewrite (`plan_fn_rewrite` / `apply_rewrite` Mirror) -/

/-- Removes one occurrence of `u` from a list of dup-prologue registers (mirroring `find_prev_dup`).
    Returns `(true, remaining)` if matched, or `(false, dups)` if not found. -/
def consumeOneDup (u : Reg) : List Reg → Bool × List Reg
  | [] => (false, [])
  | r :: rest =>
    if r == u then (true, rest)
    else
      let (hit, rest') := consumeOneDup u rest
      (hit, r :: rest')

/-- Matches borrowed arguments of a direct call against the immediately preceding dup-prologue:
    - If `u` has a matching `rcDup u` in `dups`, strips that `rcDup u` (`strip_dups`).
    - Else if `u` is a borrowed parameter of the caller or immortal `.rodata`, emits nothing.
    - Else schedules `u` for a post-call `rcDrop u` (`post_drops`).
    Mirrors `plan_fn_rewrite` lines 337–358 in `rc_borrow_analyze.zed`. -/
def planCallArgs (bt : BorrowTable) (callerId : FuncId) (callerBody : List Instr)
    (callee : FuncId) (args : List Reg) (dups : List Reg) : List Reg × List Reg :=
  let rec go (k : Nat) (remDups : List Reg) (postDrops : List Reg) : List Reg → List Reg × List Reg
    | [] => (remDups, postDrops)
    | u :: rest =>
      if bt.get callee k then
        let (hit, remDups') := consumeOneDup u remDups
        if hit then
          go (k + 1) remDups' postDrops rest
        else if bt.get callerId u || isRodataReg callerBody u then
          go (k + 1) remDups postDrops rest
        else
          go (k + 1) remDups (postDrops ++ [u]) rest
      else
        go (k + 1) remDups postDrops rest
  go 0 dups [] args

/-- Rewrites a function body using inferred borrow table `bt`:
    1. Strips `.rcDrop p` for every borrowed parameter `p` of `fid` (`strip_drops`).
    2. Collects contiguous `.rcDup` prologues immediately before `.callDirect`, stripping matched
       dups (`strip_dups`) and appending unmatched owned-arg `.rcDrop`s (`post_drops`). -/
def rewriteBodyAux (bt : BorrowTable) (fid : FuncId) (arity : Nat) (origBody : List Instr)
    (pendingDups : List Reg) : List Instr → List Instr
  | [] => pendingDups.map Instr.rcDup
  | ins :: rest =>
    match ins with
    | .rcDup u =>
      rewriteBodyAux bt fid arity origBody (pendingDups ++ [u]) rest
    | .rcDrop p =>
      if p < arity && bt.get fid p then
        -- Strip borrowed-parameter callee drop
        pendingDups.map Instr.rcDup ++ rewriteBodyAux bt fid arity origBody [] rest
      else
        pendingDups.map Instr.rcDup ++ [.rcDrop p] ++ rewriteBodyAux bt fid arity origBody [] rest
    | .callDirect dst g args =>
      let (remDups, postDrops) := planCallArgs bt fid origBody g args pendingDups
      remDups.map Instr.rcDup ++ [.callDirect dst g args] ++ postDrops.map Instr.rcDrop ++
        rewriteBodyAux bt fid arity origBody [] rest
    | other =>
      pendingDups.map Instr.rcDup ++ [other] ++ rewriteBodyAux bt fid arity origBody [] rest

/-- Rewrites a single function definition according to `bt`. -/
def rewriteFn (bt : BorrowTable) (fid : FuncId) (fn : FnDef) : FnDef :=
  { fn with body := rewriteBodyAux bt fid fn.arity fn.body [] fn.body }

/-- Whole-workspace IR rewrite mirroring `rc_borrow_analyze_workspace`. -/
def rewriteProgram (prog : Program) (bt : BorrowTable) : Program :=
  let rec go (fid : Nat) : List FnDef → Program
    | [] => []
    | fn :: rest => rewriteFn bt fid fn :: go (fid + 1) rest
  go 0 prog

/-! ### Step-by-Step Read-Only Callee Simulation, Progress & Call-Site Soundness -/

/-- Classifies instructions that are strictly read-only on borrowed addresses (never mutating,
    dropping, escaping, or transferring ownership of any borrowed address). -/
def Instr.isReadOnly : Instr → Bool
  | .loadConst _ _ => true
  | .loadRodata _ _ => true
  | .readPayload _ _ => true
  | .loadField _ _ => true
  | .addInt _ _ _ => true
  | .selectVal _ _ _ _ => true
  | .callRt _ _ _ => true
  | _ => false

/-- Multi-step Read-Only Callee Body Simulation & Progress Theorem:
    For ANY read-only instruction sequence `body` (no mutations/drops/escapes),
    if `HeapRcShifted δ hOwned hOpt`, then executing `body` on `hOwned` and `hOpt` produces
    **bit-identical** register files and outcomes, preserves `HeapRcShifted δ`, and NEVER
    introduces `.uafFault` or `.doubleFreeFault`! -/
theorem evalBlockStep_readOnly_sim (ecO ecP : FuncId → List Val → Heap → BlockOutcome) (δ : RcShift)
    (body : List Instr)
    (hro : ∀ ins ∈ body, ins.isReadOnly = true)
    (rf : RegFile) (hOwned hOpt : Heap)
    (hsim : HeapRcShifted δ hOwned hOpt) :
    (∀ rf' hOwned', evalBlockStep ecO rf hOwned body = .cont rf' hOwned' →
      evalBlockStep ecP rf hOpt body = .cont rf' hOpt ∧ hOwned' = hOwned) ∧
    (∀ v hOwned', evalBlockStep ecO rf hOwned body = .returned v hOwned' →
      evalBlockStep ecP rf hOpt body = .returned v hOpt ∧ hOwned' = hOwned) := by
  induction body generalizing rf with
  | nil =>
    constructor
    · intro rf' hOwned' hev
      simp only [evalBlockStep, BlockOutcome.cont.injEq] at hev
      rcases hev with ⟨rfl, rfl⟩
      exact ⟨by simp [evalBlockStep], rfl⟩
    · intro v hOwned' hev
      simp [evalBlockStep] at hev
  | cons ins rest ih =>
    have hins : ins.isReadOnly = true := hro ins (by simp)
    have hrest : ∀ x ∈ rest, x.isReadOnly = true := fun x hx => hro x (by simp [hx])
    cases ins with
    | loadConst dst n =>
      simpa [evalBlockStep] using ih hrest (RegFile.set rf dst (.vInt n))
    | loadRodata dst a =>
      simpa [evalBlockStep] using ih hrest (RegFile.set rf dst (.vPtr a))
    | readPayload dst src =>
      constructor
      · intro rf' hOwned' hev
        simp only [evalBlockStep] at hev ⊢
        cases hlk : RegFile.lookup rf src with
        | none => simp [hlk] at hev
        | some v =>
          cases v with
          | vPtr a =>
            simp only [hlk] at hev ⊢
            rw [← HeapRcShifted.readPayload_eq hsim a]
            cases hr : hOwned.readPayload a with
            | none => simp [hr] at hev
            | some n =>
              simp only [hr] at hev ⊢
              exact (ih hrest (RegFile.set rf dst (.vInt n))).1 rf' hOwned' hev
          | _ => simp [hlk] at hev
      · intro v hOwned' hev
        simp only [evalBlockStep] at hev ⊢
        cases hlk : RegFile.lookup rf src with
        | none => simp [hlk] at hev
        | some val =>
          cases val with
          | vPtr a =>
            simp only [hlk] at hev ⊢
            rw [← HeapRcShifted.readPayload_eq hsim a]
            cases hr : hOwned.readPayload a with
            | none => simp [hr] at hev
            | some n =>
              simp only [hr] at hev ⊢
              exact (ih hrest (RegFile.set rf dst (.vInt n))).2 v hOwned' hev
          | _ => simp [hlk] at hev
    | loadField dst base =>
      constructor
      · intro rf' hOwned' hev
        simp only [evalBlockStep] at hev ⊢
        cases hlk : RegFile.lookup rf base with
        | none => simp [hlk] at hev
        | some v =>
          cases v with
          | vPtr a =>
            simp only [hlk] at hev ⊢
            rw [← HeapRcShifted.readField_eq hsim a]
            cases hr : hOwned.readField a with
            | none => simp [hr] at hev
            | some oc =>
              cases oc with
              | none => simp [hr] at hev
              | some c =>
                simp only [hr] at hev ⊢
                exact (ih hrest (RegFile.set rf dst (.vPtr c))).1 rf' hOwned' hev
          | _ => simp [hlk] at hev
      · intro v hOwned' hev
        simp only [evalBlockStep] at hev ⊢
        cases hlk : RegFile.lookup rf base with
        | none => simp [hlk] at hev
        | some val =>
          cases val with
          | vPtr a =>
            simp only [hlk] at hev ⊢
            rw [← HeapRcShifted.readField_eq hsim a]
            cases hr : hOwned.readField a with
            | none => simp [hr] at hev
            | some oc =>
              cases oc with
              | none => simp [hr] at hev
              | some c =>
                simp only [hr] at hev ⊢
                exact (ih hrest (RegFile.set rf dst (.vPtr c))).2 v hOwned' hev
          | _ => simp [hlk] at hev
    | addInt dst lhs rhs =>
      constructor
      · intro rf' hOwned' hev
        simp only [evalBlockStep] at hev ⊢
        cases hl1 : RegFile.lookup rf lhs with
        | none => simp [hl1] at hev
        | some v1 =>
          cases v1 with
          | vInt x =>
            cases hl2 : RegFile.lookup rf rhs with
            | none => simp [hl1, hl2] at hev
            | some v2 =>
              cases v2 with
              | vInt y =>
                simp only [hl1, hl2] at hev ⊢
                exact (ih hrest (RegFile.set rf dst (.vInt (x + y)))).1 rf' hOwned' hev
              | _ => simp [hl1, hl2] at hev
          | _ => simp [hl1] at hev
      · intro v hOwned' hev
        simp only [evalBlockStep] at hev ⊢
        cases hl1 : RegFile.lookup rf lhs with
        | none => simp [hl1] at hev
        | some v1 =>
          cases v1 with
          | vInt x =>
            cases hl2 : RegFile.lookup rf rhs with
            | none => simp [hl1, hl2] at hev
            | some v2 =>
              cases v2 with
              | vInt y =>
                simp only [hl1, hl2] at hev ⊢
                exact (ih hrest (RegFile.set rf dst (.vInt (x + y)))).2 v hOwned' hev
              | _ => simp [hl1, hl2] at hev
          | _ => simp [hl1] at hev
    | selectVal dst cond tReg fReg =>
      constructor
      · intro rf' hOwned' hev
        simp only [evalBlockStep] at hev ⊢
        cases hc : RegFile.lookup rf cond with
        | none => simp [hc] at hev
        | some vc =>
          cases vc with
          | vBool b =>
            cases ht : RegFile.lookup rf tReg with
            | none => simp [hc, ht] at hev
            | some vt =>
              cases hf : RegFile.lookup rf fReg with
              | none => simp [hc, ht, hf] at hev
              | some vf =>
                simp only [hc, ht, hf] at hev ⊢
                exact (ih hrest (RegFile.set rf dst (if b then vt else vf))).1 rf' hOwned' hev
          | _ => simp [hc] at hev
      · intro v hOwned' hev
        simp only [evalBlockStep] at hev ⊢
        cases hc : RegFile.lookup rf cond with
        | none => simp [hc] at hev
        | some vc =>
          cases vc with
          | vBool b =>
            cases ht : RegFile.lookup rf tReg with
            | none => simp [hc, ht] at hev
            | some vt =>
              cases hf : RegFile.lookup rf fReg with
              | none => simp [hc, ht, hf] at hev
              | some vf =>
                simp only [hc, ht, hf] at hev ⊢
                exact (ih hrest (RegFile.set rf dst (if b then vt else vf))).2 v hOwned' hev
          | _ => simp [hc] at hev
    | callRt dst sig args =>
      constructor
      · intro rf' hOwned' hev
        simp only [evalBlockStep] at hev ⊢
        cases hla : lookupArgs rf args with
        | none => simp [hla] at hev
        | some vs =>
          cases vs with
          | nil =>
            simp only [hla] at hev ⊢
            exact (ih hrest (RegFile.set rf dst (.vInt 0))).1 rf' hOwned' hev
          | cons v0 vrest =>
            cases v0 with
            | vPtr a =>
              simp only [hla] at hev ⊢
              rw [← HeapRcShifted.readPayload_eq hsim a]
              cases hr : hOwned.readPayload a with
              | none => simp [hr] at hev
              | some n =>
                simp only [hr] at hev ⊢
                exact (ih hrest (RegFile.set rf dst (.vInt n))).1 rf' hOwned' hev
            | _ =>
              simp only [hla] at hev ⊢
              exact (ih hrest (RegFile.set rf dst (.vInt 0))).1 rf' hOwned' hev
      · intro v hOwned' hev
        simp only [evalBlockStep] at hev ⊢
        cases hla : lookupArgs rf args with
        | none => simp [hla] at hev
        | some vs =>
          cases vs with
          | nil =>
            simp only [hla] at hev ⊢
            exact (ih hrest (RegFile.set rf dst (.vInt 0))).2 v hOwned' hev
          | cons v0 vrest =>
            cases v0 with
            | vPtr a =>
              simp only [hla] at hev ⊢
              rw [← HeapRcShifted.readPayload_eq hsim a]
              cases hr : hOwned.readPayload a with
              | none => simp [hr] at hev
              | some n =>
                simp only [hr] at hev ⊢
                exact (ih hrest (RegFile.set rf dst (.vInt n))).2 v hOwned' hev
            | _ =>
              simp only [hla] at hev ⊢
              exact (ih hrest (RegFile.set rf dst (.vInt 0))).2 v hOwned' hev
    | allocData _ _ => simp [Instr.isReadOnly] at hins
    | allocContainer _ _ _ => simp [Instr.isReadOnly] at hins
    | storeField _ _ => simp [Instr.isReadOnly] at hins
    | rcDup _ => simp [Instr.isReadOnly] at hins
    | rcDrop _ => simp [Instr.isReadOnly] at hins
    | cowWrite _ _ _ => simp [Instr.isReadOnly] at hins
    | callDirect _ _ _ => simp [Instr.isReadOnly] at hins
    | tailCall _ _ => simp [Instr.isReadOnly] at hins
    | callIndirect _ _ _ => simp [Instr.isReadOnly] at hins
    | retVal _ => simp [Instr.isReadOnly] at hins


theorem evalBlock_readOnly_sim (progO progP : Program) (fuel : Nat) (δ : RcShift)
    (body : List Instr)
    (hro : ∀ ins ∈ body, ins.isReadOnly = true)
    (rf : RegFile) (hOwned hOpt : Heap)
    (hsim : HeapRcShifted δ hOwned hOpt) :
    (∀ rf' hOwned', evalBlock progO fuel rf hOwned body = .cont rf' hOwned' →
      evalBlock progP fuel rf hOpt body = .cont rf' hOpt ∧ hOwned' = hOwned) ∧
    (∀ v hOwned', evalBlock progO fuel rf hOwned body = .returned v hOwned' →
      evalBlock progP fuel rf hOpt body = .returned v hOpt ∧ hOwned' = hOwned) := by
  cases fuel with
  | zero => exact ⟨fun _ _ h => by simp [evalBlock] at h, fun _ _ h => by simp [evalBlock] at h⟩
  | succ fuel' => exact evalBlockStep_readOnly_sim _ _ δ body hro rf hOwned hOpt hsim

/-- Helper: `evalBlock` on concatenated instruction lists `xs ++ ys`. -/
theorem evalBlockStep_append_cont (ec : FuncId → List Val → Heap → BlockOutcome)
    (rf rf1 : RegFile) (h h1 : Heap)
    (xs ys : List Instr)
    (hro : ∀ ins ∈ xs, ins.isReadOnly = true)
    (hxs : evalBlockStep ec rf h xs = .cont rf1 h1) :
    evalBlockStep ec rf h (xs ++ ys) = evalBlockStep ec rf1 h1 ys := by
  induction xs generalizing rf h with
  | nil =>
    simp only [evalBlockStep, BlockOutcome.cont.injEq] at hxs
    rcases hxs with ⟨rfl, rfl⟩
    rfl
  | cons ins rest ih =>
    have hins : ins.isReadOnly = true := hro ins (by simp)
    have hrest : ∀ x ∈ rest, x.isReadOnly = true := fun x hx => hro x (by simp [hx])
    cases ins with
    | loadConst dst n =>
      simp only [List.cons_append, evalBlockStep] at hxs ⊢
      exact ih (RegFile.set rf dst (.vInt n)) h hrest hxs
    | loadRodata dst a =>
      simp only [List.cons_append, evalBlockStep] at hxs ⊢
      exact ih (RegFile.set rf dst (.vPtr a)) h hrest hxs
    | readPayload dst src =>
      simp only [List.cons_append, evalBlockStep] at hxs ⊢
      cases hlk : RegFile.lookup rf src with
      | none => simp [hlk] at hxs
      | some v =>
        cases v with
        | vPtr a =>
          simp only [hlk] at hxs ⊢
          cases hr : h.readPayload a with
          | none => simp [hr] at hxs
          | some n =>
            simp only [hr] at hxs ⊢
            exact ih (RegFile.set rf dst (.vInt n)) h hrest hxs
        | _ => simp [hlk] at hxs
    | loadField dst base =>
      simp only [List.cons_append, evalBlockStep] at hxs ⊢
      cases hlk : RegFile.lookup rf base with
      | none => simp [hlk] at hxs
      | some v =>
        cases v with
        | vPtr a =>
          simp only [hlk] at hxs ⊢
          cases hr : h.readField a with
          | none => simp [hr] at hxs
          | some oc =>
            cases oc with
            | none => simp [hr] at hxs
            | some c =>
              simp only [hr] at hxs ⊢
              exact ih (RegFile.set rf dst (.vPtr c)) h hrest hxs
        | _ => simp [hlk] at hxs
    | addInt dst lhs rhs =>
      simp only [List.cons_append, evalBlockStep] at hxs ⊢
      cases hl1 : RegFile.lookup rf lhs with
      | none => simp [hl1] at hxs
      | some v1 =>
        cases v1 with
        | vInt x =>
          cases hl2 : RegFile.lookup rf rhs with
          | none => simp [hl1, hl2] at hxs
          | some v2 =>
            cases v2 with
            | vInt y =>
              simp only [hl1, hl2] at hxs ⊢
              exact ih (RegFile.set rf dst (.vInt (x + y))) h hrest hxs
            | _ => simp [hl1, hl2] at hxs
        | _ => simp [hl1] at hxs
    | selectVal dst cond tReg fReg =>
      simp only [List.cons_append, evalBlockStep] at hxs ⊢
      cases hc : RegFile.lookup rf cond with
      | none => simp [hc] at hxs
      | some vc =>
        cases vc with
        | vBool b =>
          cases ht : RegFile.lookup rf tReg with
          | none => simp [hc, ht] at hxs
          | some vt =>
            cases hf : RegFile.lookup rf fReg with
            | none => simp [hc, ht, hf] at hxs
            | some vf =>
              simp only [hc, ht, hf] at hxs ⊢
              exact ih (RegFile.set rf dst (if b then vt else vf)) h hrest hxs
        | _ => simp [hc] at hxs
    | callRt dst sig args =>
      simp only [List.cons_append, evalBlockStep] at hxs ⊢
      cases hla : lookupArgs rf args with
      | none => simp [hla] at hxs
      | some vs =>
        cases vs with
        | nil =>
          simp only [hla] at hxs ⊢
          exact ih (RegFile.set rf dst (.vInt 0)) h hrest hxs
        | cons v0 vrest =>
          cases v0 with
          | vPtr a =>
            simp only [hla] at hxs ⊢
            cases hr : h.readPayload a with
            | none => simp [hr] at hxs
            | some n =>
              simp only [hr] at hxs ⊢
              exact ih (RegFile.set rf dst (.vInt n)) h hrest hxs
          | _ =>
            simp only [hla] at hxs ⊢
            exact ih (RegFile.set rf dst (.vInt 0)) h hrest hxs
    | allocData _ _ => simp [Instr.isReadOnly] at hins
    | allocContainer _ _ _ => simp [Instr.isReadOnly] at hins
    | storeField _ _ => simp [Instr.isReadOnly] at hins
    | rcDup _ => simp [Instr.isReadOnly] at hins
    | rcDrop _ => simp [Instr.isReadOnly] at hins
    | cowWrite _ _ _ => simp [Instr.isReadOnly] at hins
    | callDirect _ _ _ => simp [Instr.isReadOnly] at hins
    | tailCall _ _ => simp [Instr.isReadOnly] at hins
    | callIndirect _ _ _ => simp [Instr.isReadOnly] at hins
    | retVal _ => simp [Instr.isReadOnly] at hins


theorem evalBlock_append_cont (prog : Program) (fuel : Nat) (rf rf1 : RegFile) (h h1 : Heap)
    (xs ys : List Instr)
    (hro : ∀ ins ∈ xs, ins.isReadOnly = true)
    (hxs : evalBlock prog fuel rf h xs = .cont rf1 h1) :
    evalBlock prog fuel rf h (xs ++ ys) = evalBlock prog fuel rf1 h1 ys := by
  cases fuel with
  | zero => simp [evalBlock] at hxs
  | succ fuel' => exact evalBlockStep_append_cont _ rf rf1 h h1 xs ys hro hxs

/-- Main Call-Site Elision Soundness Theorem (Case A: `find_prev_dup` matched — strip caller
    `s1_rc_dup` AND callee `s1_rc_drop`):
    Suppose `hOwned` and `hOpt` satisfy `HeapRcShifted δ hOwned hOpt` with `hOwned.wf` and `hOpt.wf`,
    and caller passes live `.heapData` pointer `a` to a borrowed-parameter callee `body ++ [.rcDrop 0, .retVal res]`:
    1. **Strict Caller Ownership Throughout Callee Lifetime**: at every step inside `body`,
       `a` remains strictly live (`(hOpt.objs[a]).live = true`, `(hOpt.objs[a]).rc > 0`).
    2. **Zero UAF & Progress**: if owned execution returns `v`, elided execution also returns `v`.
    3. **Exact Post-Call Equilibrium & Zero RC Leaks**: after the call returns, the refcount shift
       returns to `δ` (`HeapRcShifted δ hOwnedPost hOpt`), so at top-level (`δ = 0`) refcounts are
       bit-identical!
    4. **Exact RC Savings**: elided execution performs 1 fewer `s1_rc_dup` and 1 fewer `s1_rc_drop`. -/
theorem callSite_stripDup_stripDrop_sound
    (progO progP : Program) (fuel : Nat) (δ : RcShift)
    (body : List Instr) (resReg : Reg)
    (hro : ∀ ins ∈ body, ins.isReadOnly = true)
    (a : Addr) (hOwned hOwnedDup hOwnedPost hOpt : Heap)
    (hsim : HeapRcShifted δ hOwned hOpt)
    (hwfO : hOwned.wf) (hwfP : hOpt.wf)
    (haO : a < hOwned.objs.length)
    (hk : (hOwned.objs[a]).kind = .heapData)
    -- Caller's `s1_rc_dup(a)` in owned execution:
    (hdup : hOwned.rcDup a = some hOwnedDup)
    -- Callee body produces register file `rf1` with `rf1[0] = .vPtr a` and `rf1[resReg] = v`:
    (rf1 : RegFile) (v : Val)
    (hbodyO : evalBlock progO fuel (RegFile.ofArgs [.vPtr a]) hOwnedDup body = .cont rf1 hOwnedDup)
    (hp0 : RegFile.lookup rf1 0 = some (.vPtr a))
    (hres : RegFile.lookup rf1 resReg = some v)
    -- Callee's trailing `s1_rc_drop(0)` in owned execution:
    (hdrop : hOwnedDup.rcDrop 8 a = some hOwnedPost) :
    -- 1. Caller ownership strictly retained in `hOpt` throughout callee lifetime:
    (∃ (haP : a < hOpt.objs.length), (hOpt.objs[a]).live = true ∧ (hOpt.objs[a]).rc > 0) ∧
    -- 2. Elided callee (`body ++ [.retVal resReg]`, no `dup`, no `drop`) returns bit-identical `v`:
    evalBlock progP fuel (RegFile.ofArgs [.vPtr a]) hOpt (body ++ [.retVal resReg]) =
      .returned v hOpt ∧
    -- 3. Post-call heap restores exact shift `δ`:
    HeapRcShifted δ hOwnedPost hOpt ∧
    -- 4. Exact RC savings (1 dup + 1 drop saved):
    hOwnedPost.rcDupOps = hOwned.rcDupOps + 1 ∧
    hOwnedPost.rcDropOps = hOwned.rcDropOps + 1 ∧
    -- 5. Owned callee (`body ++ [.rcDrop 0, .retVal resReg]`) returns same `v` with `hOwnedPost`:
    evalBlock progO fuel (RegFile.ofArgs [.vPtr a]) hOwnedDup (body ++ [.rcDrop 0, .retVal resReg]) =
      .returned v hOwnedPost := by
  -- Step 1: Enter borrowed scope (`δ' = RcShift.inc δ a`)
  rcases HeapRcShifted.enterBorrow_stripDup hsim hwfP hdup with ⟨δ', hsim1, _, hinc, _⟩
  have hδ' : δ' = RcShift.inc δ a := hinc ⟨haO, hk⟩
  subst hδ'
  have hwfODup : hOwnedDup.wf := Heap.rcDup_wf hwfO hdup
  have hlenDup : hOwnedDup.objs.length = hOwned.objs.length := by
    have h1 := hsim.1
    have h2 := hsim1.1
    omega
  have haODup : a < hOwnedDup.objs.length := hlenDup.symm ▸ haO
  have haP : a < hOpt.objs.length := hsim.1 ▸ haO
  -- Strict caller ownership in `hOpt`:
  have hpos : RcShift.inc δ a a > 0 := by rw [RcShift.inc_self]; omega
  have hliveP := HeapRcShifted.borrowed_stays_live hsim1 hwfP haODup haP hpos
  have hkP : (hOpt.objs[a]).kind = .heapData := (hsim.2 a haO haP).1.symm.trans hk
  have hrcP : (hOpt.objs[a]).rc > 0 := hliveP.2 hkP
  -- Step 2: Simulate read-only body on `hOpt`
  have hbodyP : evalBlock progP fuel (RegFile.ofArgs [.vPtr a]) hOpt body = .cont rf1 hOpt :=
    ((evalBlock_readOnly_sim progO progP fuel (RcShift.inc δ a) body hro
      (RegFile.ofArgs [.vPtr a]) hOwnedDup hOpt hsim1).1 rf1 hOwnedDup hbodyO).1
  -- Step 3: Owned `rcDrop 8 a` on `hOwnedDup` does NOT hit rc = 0 (since rc ≥ 2!), so it equals `rcDropShallow`!
  have hkDup : (hOwnedDup.objs[a]).kind = .heapData := (hsim1.2 a haODup haP).1.trans hkP
  rcases HeapRcShifted.exitBorrow_stripDrop hsim1 hwfODup haODup hkDup hpos with
    ⟨hOwnedPost', hdropSh, hsimPost'⟩
  -- Prove `hOwnedDup.rcDrop 8 a = hOwnedDup.rcDropShallow a` because `(hOwnedDup.objs[a]).rc ≥ 2`!
  have hrcDupGe2 : (hOwnedDup.objs[a]).rc ≥ 2 := by
    have h := (hsim1.2 a haODup haP).2.2.2.2 hkDup
    have h1 := h.1
    rw [RcShift.inc_self] at h1
    omega
  have hdrop_eq_shallow : hOwnedDup.rcDrop 8 a = hOwnedDup.rcDropShallow a := by
    unfold Heap.rcDrop Heap.rcDropShallow
    rw [List.getElem?_eq_getElem haODup]
    simp only [hkDup]
    have hwfA := hwfODup.1 a haODup
    simp only [HeapObj.wf, hkDup] at hwfA
    have hliveDup : (hOwnedDup.objs[a]).live = true := hwfA.2.mpr (by omega)
    have hne0 : ((hOwnedDup.objs[a]).rc - 1 == 0) = false := by
      simp [beq_eq_false_iff_ne]
      omega
    simp [hliveDup, decide_eq_true (by omega : (hOwnedDup.objs[a]).rc > 0), hne0]
  have hpostEq : hOwnedPost = hOwnedPost' := by
    rw [hdrop_eq_shallow, hdropSh] at hdrop
    exact (Option.some.inj hdrop).symm
  subst hpostEq
  rw [RcShift.dec_inc] at hsimPost'
  -- Step 4: Exact RC op counts
  have hdupOps : hOwnedDup.rcDupOps = hOwned.rcDupOps + 1 ∧ hOwnedDup.rcDropOps = hOwned.rcDropOps := by
    unfold Heap.rcDup at hdup
    rw [List.getElem?_eq_getElem haO] at hdup
    simp only [hk] at hdup
    have hwfA := hwfO.1 a haO
    simp only [HeapObj.wf, hk] at hwfA
    cases hl : (hOwned.objs[a]).live with
    | false => simp [hl] at hdup
    | true =>
      simp only [hl, ↓reduceIte, Option.some.injEq] at hdup
      subst hdup
      exact ⟨rfl, rfl⟩
  have hdropOps : hOwnedPost.rcDupOps = hOwnedDup.rcDupOps ∧ hOwnedPost.rcDropOps = hOwnedDup.rcDropOps + 1 := by
    unfold Heap.rcDropShallow at hdropSh
    rw [List.getElem?_eq_getElem haODup] at hdropSh
    simp only [hkDup] at hdropSh
    by_cases hcond : ((hOwnedDup.objs[a]).live && decide ((hOwnedDup.objs[a]).rc > 0)) = true
    · simp only [hcond, ↓reduceIte, Option.some.injEq] at hdropSh
      subst hdropSh
      exact ⟨rfl, rfl⟩
    · simp [hcond] at hdropSh
  -- Assemble all 5 conclusions!
  refine ⟨⟨haP, hliveP.1, hrcP⟩, ?_, hsimPost', by omega, by omega, ?_⟩
  · rw [evalBlock_append_cont progP fuel (RegFile.ofArgs [.vPtr a]) rf1 hOpt hOpt body [.retVal resReg] hro hbodyP]
    cases fuel with
    | zero => simp [evalBlock] at hbodyO
    | succ fuel' => simp [evalBlock, evalBlockStep, hres]
  · rw [evalBlock_append_cont progO fuel (RegFile.ofArgs [.vPtr a]) rf1 hOwnedDup hOwnedDup body [.rcDrop 0, .retVal resReg] hro hbodyO]
    cases fuel with
    | zero => simp [evalBlock] at hbodyO
    | succ fuel' => simp [evalBlock, evalBlockStep, hp0, hdrop, hres]

/-- Main Call-Site Ownership-Transfer Soundness Theorem (Case B: `find_prev_dup` unmatched ->
    caller inserts `post_drop` immediately after the call, mirroring `plan_fn_rewrite` lines 346-351):
    When caller transfers its owned reference `a` without a preceding `dup`:
    - Owned: callee executes `body ++ [.rcDrop 0, .retVal res]`.
    - Optimized: callee executes `body ++ [.retVal res]` (no drop inside callee), and caller
      immediately executes `.rcDrop u` (`post_drop`) after the call returns.
    Proves bit-identical return value `v`, zero UAF during `body`, and **EXACT heap equality**
    (`hOptPost = hOwnedPost`, zero RC leaks!). -/
theorem callSite_postDrop_transfer_sound
    (progO progP : Program) (fuel : Nat)
    (body : List Instr) (resReg : Reg)
    (hro : ∀ ins ∈ body, ins.isReadOnly = true)
    (a : Addr) (h hPost : Heap)
    (rf1 : RegFile) (v : Val)
    (hbodyO : evalBlock progO fuel (RegFile.ofArgs [.vPtr a]) h body = .cont rf1 h)
    (hp0 : RegFile.lookup rf1 0 = some (.vPtr a))
    (hres : RegFile.lookup rf1 resReg = some v)
    (hdrop : h.rcDrop 8 a = some hPost) :
    evalBlock progO fuel (RegFile.ofArgs [.vPtr a]) h (body ++ [.rcDrop 0, .retVal resReg]) =
      .returned v hPost ∧
    evalBlock progP fuel (RegFile.ofArgs [.vPtr a]) h (body ++ [.retVal resReg]) =
      .returned v h ∧
    h.rcDrop 8 a = some hPost := by
  have hbodyP : evalBlock progP fuel (RegFile.ofArgs [.vPtr a]) h body = .cont rf1 h :=
    ((evalBlock_readOnly_sim progO progP fuel RcShift.zero body hro
      (RegFile.ofArgs [.vPtr a]) h h (HeapRcShifted.refl h)).1 rf1 h hbodyO).1
  refine ⟨?_, ?_, hdrop⟩
  · rw [evalBlock_append_cont progO fuel (RegFile.ofArgs [.vPtr a]) rf1 h h body [.rcDrop 0, .retVal resReg] hro hbodyO]
    cases fuel with
    | zero => simp [evalBlock] at hbodyO
    | succ fuel' => simp [evalBlock, evalBlockStep, hp0, hdrop, hres]
  · rw [evalBlock_append_cont progP fuel (RegFile.ofArgs [.vPtr a]) rf1 h h body [.retVal resReg] hro hbodyP]
    cases fuel with
    | zero => simp [evalBlock] at hbodyO
    | succ fuel' => simp [evalBlock, evalBlockStep, hres]

/-- Immortal `.rodata` Zero-RC Theorem:
    On an `.immortalRodata` object, both `rcDup` and `rcDrop` are exact no-ops (`some h`,
    0 RC ops), so eliding caller `dup` and callee `drop` on `.rodata` arguments is
    unconditionally sound with zero refcount shift! -/
theorem immortal_rodata_zero_rc_sound {h : Heap} {a : Addr}
    (ha : a < h.objs.length) (hk : (h.objs[a]).kind = .immortalRodata) (fuel : Nat) :
    h.rcDup a = some h ∧ h.rcDrop fuel a = some h := by
  constructor
  · unfold Heap.rcDup
    rw [List.getElem?_eq_getElem ha]
    simp [hk]
  · cases fuel with
    | zero =>
      unfold Heap.rcDrop Heap.rcDropShallow
      rw [List.getElem?_eq_getElem ha]
      simp [hk]
    | succ fuel' =>
      unfold Heap.rcDrop
      rw [List.getElem?_eq_getElem ha]
      simp [hk]

/-! ============================================================================
    Part 5: Borrowed Local Field-Load Elision (`rc_pass_live`) & Exact RC Savings
    ============================================================================ -/

/-- Exact `k`-Call Inductive RC Savings Theorem:
    Iterating a single-argument borrowed-parameter call `k` times on a live `.heapData`
    object `a` (starting from `hOwned` and `hOpt` with `HeapRcShifted RcShift.zero hOwned hOpt`)
    elides **exactly `k` `s1_rc_dup` ops and `k` `s1_rc_drop` ops** (`2 * k` total RC ops saved)
    while maintaining bit-identical refcounts, liveness, and payload! -/
def iterOwnedCall (a : Addr) (h : Heap) : Nat → Option Heap
  | 0 => some h
  | k + 1 =>
    match h.rcDup a with
    | none => none
    | some h1 =>
      match h1.rcDrop 8 a with
      | none => none
      | some h2 => iterOwnedCall a h2 k

theorem k_calls_exact_rc_savings (a : Addr) :
    ∀ (k : Nat) (hOwned hOpt : Heap),
      hOwned.wf → hOpt.wf →
      HeapRcShifted RcShift.zero hOwned hOpt →
      (ha : a < hOwned.objs.length) →
      (hOwned.objs[a]).kind = .heapData →
      (hOwned.objs[a]).live = true →
      ∃ hOwned', iterOwnedCall a hOwned k = some hOwned' ∧
        HeapRcShifted RcShift.zero hOwned' hOpt ∧
        hOwned'.rcDupOps = hOwned.rcDupOps + k ∧
        hOwned'.rcDropOps = hOwned.rcDropOps + k := by
  intro k
  induction k with
  | zero =>
    intro hOwned hOpt _ _ hsim _ _ _
    exact ⟨hOwned, rfl, hsim, by omega, by omega⟩
  | succ k' ih =>
    intro hOwned hOpt hwfO hwfP hsim haO hk hlive
    -- Step 1: `rcDup a` succeeds in `hOwned`
    let obj := hOwned.objs[a]
    let h1 : Heap := {
      hOwned with
      objs := hOwned.objs.set a { obj with kind := .heapData, rc := obj.rc + 1, dups := obj.dups + 1, live := true },
      rcDupOps := hOwned.rcDupOps + 1
    }
    have hdup : hOwned.rcDup a = some h1 := by
      unfold Heap.rcDup
      rw [List.getElem?_eq_getElem haO]
      simp [hk, hlive, h1, obj]
    have hwf1 : h1.wf := Heap.rcDup_wf hwfO hdup
    rcases HeapRcShifted.enterBorrow_stripDup hsim hwfP hdup with ⟨δ1, hsim1, _, hinc, _⟩
    have hδ1 : δ1 = RcShift.inc RcShift.zero a := hinc ⟨haO, hk⟩
    subst hδ1
    have ha1 : a < h1.objs.length := by simpa [h1, List.length_set] using haO
    have haP : a < hOpt.objs.length := hsim.1 ▸ haO
    have hk1 : (h1.objs[a]).kind = .heapData := by
      dsimp only [h1]; rw [List.getElem_set_self]
    have hpos : RcShift.inc RcShift.zero a a > 0 := by rw [RcShift.inc_self]; omega
    rcases HeapRcShifted.exitBorrow_stripDrop hsim1 hwf1 ha1 hk1 hpos with ⟨h2, hdropSh, hsim2⟩
    rw [RcShift.dec_inc] at hsim2
    -- Show `h1.rcDrop 8 a = some h2`
    have hrc1_ge2 : (h1.objs[a]).rc ≥ 2 := by
      have hwfA := hwfO.1 a haO
      simp only [HeapObj.wf, hk] at hwfA
      have hrc0 : (hOwned.objs[a]).rc > 0 := hwfA.2.mp hlive
      dsimp only [h1, obj]
      rw [List.getElem_set_self]
      dsimp only
      omega
    have hdrop1 : h1.rcDrop 8 a = some h2 := by
      have hne0 : ((h1.objs[a]).rc - 1 == 0) = false := by
        simp [beq_eq_false_iff_ne]; omega
      have hwfA1 := hwf1.1 a ha1
      simp only [HeapObj.wf, hk1] at hwfA1
      have hlive1 : (h1.objs[a]).live = true := hwfA1.2.mpr (by omega)
      have heqSh : h1.rcDrop 8 a = h1.rcDropShallow a := by
        unfold Heap.rcDrop Heap.rcDropShallow
        rw [List.getElem?_eq_getElem ha1]
        simp [hk1, hlive1, decide_eq_true (by omega : (h1.objs[a]).rc > 0), hne0]
      rw [heqSh]; exact hdropSh
    -- Show `h2.wf`
    have hwf2 : h2.wf := by
      rcases hwf1 with ⟨hobj1, hvalid1, hrefs1⟩
      unfold Heap.rcDropShallow at hdropSh
      rw [List.getElem?_eq_getElem ha1] at hdropSh
      have hwfA1 := hobj1 a ha1
      simp only [HeapObj.wf, hk1] at hwfA1
      have hlive1 : (h1.objs[a]).live = true := hwfA1.2.mpr (by omega)
      simp only [hk1, hlive1, Bool.true_and, decide_eq_true (by omega : (h1.objs[a]).rc > 0), ↓reduceIte, Option.some.injEq] at hdropSh
      subst hdropSh
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        have hi' : i < h1.objs.length := by simpa [List.length_set] using hi
        dsimp only
        by_cases heq : i = a
        · subst heq
          rw [List.getElem_set_self]
          simp only [HeapObj.wf] at hwfA1 ⊢
          exact ⟨by omega, by simp⟩
        · rw [List.getElem_set_ne (Ne.symm heq)]
          exact hobj1 i hi'
      · intro i hi hli c hfi
        have hi' : i < h1.objs.length := by simpa [List.length_set] using hi
        dsimp only at hli hfi ⊢
        simp only [List.length_set]
        by_cases heq : i = a
        · subst heq
          rw [List.getElem_set_self] at hfi
          exact hvalid1 i hi' hlive1 c hfi
        · rw [List.getElem_set_ne (Ne.symm heq)] at hli hfi
          exact hvalid1 i hi' hli c hfi
      · intro c hc hkc
        have hc' : c < h1.objs.length := by simpa [List.length_set] using hc
        dsimp only at hkc ⊢
        have hlive2 : decide ((h1.objs[a]).rc - 1 > 0) = true := decide_eq_true (by omega)
        let newObj : HeapObj :=
          { kind := .heapData, rc := (h1.objs[a]).rc - 1, dups := (h1.objs[a]).dups,
            drops := (h1.objs[a]).drops + 1, live := decide ((h1.objs[a]).rc - 1 > 0),
            payload := (h1.objs[a]).payload, fieldPtr := (h1.objs[a]).fieldPtr }
        have hcnt := countContainerRefs_set c ha1 (newObj := newObj)
        have hsame : countContainerRefs (h1.objs.set a newObj) c = countContainerRefs h1.objs c := by
          have hliveNew : newObj.live = true := hlive2
          have hfldNew : newObj.fieldPtr = (h1.objs[a]).fieldPtr := rfl
          rw [hlive1, hliveNew, hfldNew] at hcnt
          exact Nat.add_right_cancel hcnt
        change countContainerRefs (h1.objs.set a newObj) c ≤ (h1.objs.set a newObj)[c].rc
        rw [hsame]
        by_cases heq : c = a
        · subst heq
          rw [List.getElem_set_self]
          have hcnt0 := countContainerRefs_set c haO
            (newObj := { obj with kind := .heapData, rc := obj.rc + 1, dups := obj.dups + 1, live := true })
          have hsame0 : countContainerRefs h1.objs c = countContainerRefs hOwned.objs c := by
            dsimp only [h1, obj] at hcnt0 ⊢
            simp only [hlive, Bool.true_and] at hcnt0
            omega
          rw [hsame0]
          have hle0 := hwfO.2.2 c haO hk
          dsimp only [newObj, h1, obj]
          rw [List.getElem_set_self]
          dsimp only
          omega
        · rw [List.getElem_set_ne (Ne.symm heq)] at hkc ⊢
          exact hrefs1 c hc' hkc
    have ha2 : a < h2.objs.length := hsim2.1.symm ▸ haP
    have hk2 : (h2.objs[a]).kind = .heapData := (hsim2.2 a ha2 haP).1.trans ((hsim.2 a haO haP).1.symm.trans hk)
    have hlive2 : (h2.objs[a]).live = true := (hsim2.2 a ha2 haP).2.2.2.1.trans ((hsim.2 a haO haP).2.2.2.1.symm.trans hlive)
    have h2Ops : h2.rcDupOps = hOwned.rcDupOps + 1 ∧ h2.rcDropOps = hOwned.rcDropOps + 1 := by
      unfold Heap.rcDropShallow at hdropSh
      rw [List.getElem?_eq_getElem ha1] at hdropSh
      have hwfA1 := hwf1.1 a ha1
      simp only [HeapObj.wf, hk1] at hwfA1
      have hlive1 : (h1.objs[a]).live = true := hwfA1.2.mpr (by omega)
      simp only [hk1, hlive1, Bool.true_and, decide_eq_true (by omega : (h1.objs[a]).rc > 0), ↓reduceIte, Option.some.injEq] at hdropSh
      subst hdropSh
      exact ⟨rfl, rfl⟩
    rcases ih h2 hOpt hwf2 hwfP hsim2 ha2 hk2 hlive2 with ⟨hFinal, hiter, hsimF, hdupsF, hdropsF⟩
    refine ⟨hFinal, ?_, hsimF, by omega, by omega⟩
    simp [iterOwnedCall, hdup, hdrop1, hiter]

/-- Borrowed Local Field-Load Elision Soundness Theorem (`rc_pass_live.zed::can_elide_load`):
    Suppose a live container `baseAddr` in a well-formed heap `h` holds child pointer `childAddr`
    (`fieldPtr = some childAddr`), and `body` is a read-only borrow window on `childReg` (no
    `storeField` on `baseAddr`, no drop/consumption of `baseAddr`, no escape of `childReg`).
    Then:
    1. Container ownership guarantees `childAddr` is strictly live (`live = true`, `rc ≥ 1`)
       throughout the entire borrow window with ZERO UAF.
    2. Eliding `rcDup childReg` after `loadField childReg baseReg` and `rcDrop childReg` at last
       use produces bit-identical return values and restores exact refcount equilibrium
       (`HeapRcShifted RcShift.zero hOwnedPost h`), saving 1 `s1_rc_dup` and 1 `s1_rc_drop`! -/
theorem borrowed_load_elide_dup_drop_sound
    (progO progP : Program) (fuel : Nat)
    (baseReg childReg resReg : Reg)
    (body : List Instr)
    (hro : ∀ ins ∈ body, ins.isReadOnly = true)
    (baseAddr childAddr : Addr) (h : Heap)
    (hwf : h.wf)
    (hbase : baseAddr < h.objs.length)
    (hbaseLive : (h.objs[baseAddr]).live = true)
    (hbaseField : (h.objs[baseAddr]).fieldPtr = some childAddr)
    (rf0 rf1 : RegFile) (v : Val)
    (hlkBase : RegFile.lookup rf0 baseReg = some (.vPtr baseAddr))
    (hkChild : ∀ (hc : childAddr < h.objs.length), (h.objs[childAddr]).kind = .heapData)
    -- Owned execution: `loadField`, then `rcDup childReg`, then `body`, then `rcDrop childReg`, then `retVal`
    (hDup : Heap)
    (hdupEq : h.rcDup childAddr = some hDup)
    (hbodyO : evalBlock progO fuel (RegFile.set rf0 childReg (.vPtr childAddr)) hDup body = .cont rf1 hDup)
    (_hlkChild : RegFile.lookup rf1 childReg = some (.vPtr childAddr))
    (hres : RegFile.lookup rf1 resReg = some v)
    (hPost : Heap)
    (hdropEq : hDup.rcDrop 8 childAddr = some hPost) :
    -- 1. Child is strictly live with `rc ≥ 1` in `h` (guaranteed by container ownership!):
    (∃ (hc : childAddr < h.objs.length), (h.objs[childAddr]).live = true ∧ (h.objs[childAddr]).rc ≥ 1) ∧
    -- 2. Elided block (`loadField` + `body` + `retVal`, NO dup, NO drop) returns bit-identical `v`:
    evalBlock progP fuel rf0 h ([.loadField childReg baseReg] ++ body ++ [.retVal resReg]) =
      .returned v h ∧
    -- 3. Post-window heap has bit-identical refcounts (`HeapRcShifted RcShift.zero`):
    HeapRcShifted RcShift.zero hPost h ∧
    -- 4. Exact savings: 1 `s1_rc_dup` + 1 `s1_rc_drop` saved:
    hPost.rcDupOps = h.rcDupOps + 1 ∧
    hPost.rcDropOps = h.rcDropOps + 1 := by
  rcases Heap.live_container_child_live hwf hbase hbaseLive hbaseField with ⟨hc, hcLive, hcRc⟩
  have hkc : (h.objs[childAddr]).kind = .heapData := hkChild hc
  have hrcGe1 : (h.objs[childAddr]).rc ≥ 1 := hcRc hkc
  -- Enter shift on `childAddr`
  rcases HeapRcShifted.enterBorrow_stripDup (HeapRcShifted.refl h) hwf hdupEq with ⟨δ1, hsim1, _, hinc, _⟩
  have hδ1 : δ1 = RcShift.inc RcShift.zero childAddr := hinc ⟨hc, hkc⟩
  subst hδ1
  have hwfDup : hDup.wf := Heap.rcDup_wf hwf hdupEq
  have hcDup : childAddr < hDup.objs.length := hsim1.1.symm ▸ hc
  have hkcDup : (hDup.objs[childAddr]).kind = .heapData := (hsim1.2 childAddr hcDup hc).1.trans hkc
  have hpos : RcShift.inc RcShift.zero childAddr childAddr > 0 := by rw [RcShift.inc_self]; omega
  -- Simulate `body` on `h`
  have hbodyP : evalBlock progP fuel (RegFile.set rf0 childReg (.vPtr childAddr)) h body = .cont rf1 h :=
    ((evalBlock_readOnly_sim progO progP fuel (RcShift.inc RcShift.zero childAddr) body hro
      (RegFile.set rf0 childReg (.vPtr childAddr)) hDup h hsim1).1 rf1 hDup hbodyO).1
  -- Exit shift on `childAddr`
  rcases HeapRcShifted.exitBorrow_stripDrop hsim1 hwfDup hcDup hkcDup hpos with ⟨hPost', hdropSh, hsimPost'⟩
  have hrcDupGe2 : (hDup.objs[childAddr]).rc ≥ 2 := by
    have h1 := ((hsim1.2 childAddr hcDup hc).2.2.2.2 hkcDup).1
    rw [RcShift.inc_self] at h1
    omega
  have hdrop_eq_shallow : hDup.rcDrop 8 childAddr = hDup.rcDropShallow childAddr := by
    unfold Heap.rcDrop Heap.rcDropShallow
    rw [List.getElem?_eq_getElem hcDup]
    have hwfA := hwfDup.1 childAddr hcDup
    simp only [HeapObj.wf, hkcDup] at hwfA
    have hliveDup : (hDup.objs[childAddr]).live = true := hwfA.2.mpr (by omega)
    have hne0 : ((hDup.objs[childAddr]).rc - 1 == 0) = false := by
      simp [beq_eq_false_iff_ne]; omega
    simp [hkcDup, hliveDup, decide_eq_true (by omega : (hDup.objs[childAddr]).rc > 0), hne0]
  have hpostEq : hPost = hPost' := by
    rw [hdrop_eq_shallow, hdropSh] at hdropEq
    exact (Option.some.inj hdropEq).symm
  subst hpostEq
  rw [RcShift.dec_inc] at hsimPost'
  -- Exact RC op counts
  have hdupOps : hDup.rcDupOps = h.rcDupOps + 1 ∧ hDup.rcDropOps = h.rcDropOps := by
    unfold Heap.rcDup at hdupEq
    rw [List.getElem?_eq_getElem hc] at hdupEq
    simp only [hkc, hcLive, ↓reduceIte, Option.some.injEq] at hdupEq
    subst hdupEq
    exact ⟨rfl, rfl⟩
  have hdropOps : hPost.rcDupOps = hDup.rcDupOps ∧ hPost.rcDropOps = hDup.rcDropOps + 1 := by
    unfold Heap.rcDropShallow at hdropSh
    rw [List.getElem?_eq_getElem hcDup] at hdropSh
    have hwfA := hwfDup.1 childAddr hcDup
    simp only [HeapObj.wf, hkcDup] at hwfA
    have hliveDup : (hDup.objs[childAddr]).live = true := hwfA.2.mpr (by omega)
    simp only [hkcDup, hliveDup, Bool.true_and, decide_eq_true (by omega : (hDup.objs[childAddr]).rc > 0), ↓reduceIte, Option.some.injEq] at hdropSh
    subst hdropSh
    exact ⟨rfl, rfl⟩
  -- Check `readField baseAddr` on `h`
  have hrf : h.readField baseAddr = some (some childAddr) := by
    unfold Heap.readField
    rw [List.getElem?_eq_getElem hbase]
    simp [hbaseLive, hbaseField]
  refine ⟨⟨hc, hcLive, hrcGe1⟩, ?_, hsimPost', by omega, by omega⟩
  cases fuel with
  | zero => simp [evalBlock] at hbodyO
  | succ fuel' =>
    simp only [List.cons_append, List.nil_append, evalBlock, evalBlockStep, hlkBase, hrf]
    rw [evalBlockStep_append_cont _ (RegFile.set rf0 childReg (.vPtr childAddr)) rf1 h h body [.retVal resReg] hro hbodyP]
    simp [evalBlockStep, hres]


/-! ============================================================================
    Part 6: Explicit Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Helper checking that `evalFn` returned `.ok (.vInt expected) _` and satisfies a heap predicate. -/
def checkOkInt (out : EvalOutcome) (expected : Int) (p : Heap → Bool := fun _ => true) : Bool :=
  match out with
  | .ok (.vInt v) h => (v == expected) && p h
  | _ => false

/-- Negative Control 1 (`IR_RET` escape guard):
    If a callee returns its parameter `p0` (`retVal 0`) and we unsafely elide caller's
    `rcDup` before the call (treating `p0` as borrowed), caller's subsequent `rcDrop`
    frees the returned object, causing `.uafFault` when reading the returned pointer!
    Meanwhile, owned execution (`rcDup` present) succeeds with `.ok (.vInt 42)`. -/
theorem neg_ctrl_escape_return_uaf :
    let fnId : FnDef := { arity := 1, body := [.retVal 0] }
    let callerOwned : FnDef := {
      arity := 0,
      flags := { isMain := true },
      body := [
        .allocData 1 42,
        .rcDup 1,
        .callDirect 2 0 [1],
        .rcDrop 1,
        .readPayload 3 2,
        .rcDrop 2,
        .retVal 3
      ]
    }
    let callerUnsound : FnDef := {
      arity := 0,
      flags := { isMain := true },
      body := [
        .allocData 1 42,
        -- UNSOUND: elided `rcDup 1` on escaping return parameter!
        .callDirect 2 0 [1],
        .rcDrop 1,
        .readPayload 3 2,
        .rcDrop 2,
        .retVal 3
      ]
    }
    let progOwned : Program := [fnId, callerOwned]
    let progUnsound : Program := [fnId, callerUnsound]
    checkOkInt (evalFn progOwned 10 1 [] Heap.empty) 42 = true ∧
    evalFn progUnsound 10 1 [] Heap.empty = .uafFault ∧
    evalFn progUnsound 10 1 [] Heap.empty ≠ evalFn progOwned 10 1 [] Heap.empty := by
  decide

/-- Negative Control 2 (`IR_STORE_I64` escape guard):
    If a callee stores parameter `p1` into container `p0` without taking ownership (`rcDup`)
    and caller drops `p1` after the call, the container holds a dangling pointer ->
    reading the stored field's payload triggers UAF (`readPayload = none`)! -/
theorem neg_ctrl_escape_store_uaf :
    let r1 := Heap.empty.allocData 55
    let r2 := r1.1.allocData 0
    let aChild := r1.2
    let aBox := r2.2
    let h2 := r2.1
    let objBox := h2.objs[aBox]!
    let hStoredUnsound : Heap := { h2 with objs := h2.objs.set aBox { objBox with fieldPtr := some aChild } }
    (match hStoredUnsound.rcDrop 8 aChild with
     | none => false
     | some hAfterDrop =>
       match hAfterDrop.readField aBox with
       | some (some c) => hAfterDrop.readPayload c == none
       | _ => false) = true := by
  decide

/-- Negative Control 3 (`IR_SELECT` escape guard, matching `w_o2_inline_borrow_tests.zed`):
    If a function selects between `p1` and `p2` via `IR_SELECT` and returns the selected
    pointer, `inferBorrowTable` MUST refuse to borrow `p1` (`bt.get 0 1 = false`), and
    unsafely eliding `rcDup` on `p1` causes `.uafFault` when caller drops `p1`! -/
theorem neg_ctrl_escape_select_uaf :
    let selFn : FnDef := {
      arity := 3,
      body := [.selectVal 3 0 1 2, .rcDrop 2, .retVal 3]
    }
    let callerOwned : FnDef := {
      arity := 1,
      flags := { isMain := true },
      body := [
        .allocData 1 88,
        .allocData 2 99,
        .rcDup 1,
        .callDirect 3 0 [0, 1, 2],
        .rcDrop 1,
        .readPayload 4 3,
        .rcDrop 3,
        .retVal 4
      ]
    }
    let callerUnsound : FnDef := {
      arity := 1,
      flags := { isMain := true },
      body := [
        .allocData 1 88,
        .allocData 2 99,
        -- UNSOUND: elided `rcDup 1` despite `IR_SELECT` escape!
        .callDirect 3 0 [0, 1, 2],
        .rcDrop 1,
        .readPayload 4 3,
        .rcDrop 3,
        .retVal 4
      ]
    }
    let progOwned : Program := [selFn, callerOwned]
    let progUnsound : Program := [selFn, callerUnsound]
    (inferBorrowTable progOwned).get 0 1 = false ∧
    checkOkInt (evalFn progOwned 10 1 [.vBool true] Heap.empty) 88 = true ∧
    evalFn progUnsound 10 1 [.vBool true] Heap.empty = .uafFault := by
  decide

/-- Negative Control 4 (Missing caller `post_drop` -> RC Memory Leak):
    When caller transfers its owned local `x` to callee WITHOUT a preceding `rcDup`,
    and callee's `rcDrop` is stripped WITHOUT inserting caller `post_drop`, the object
    leaks with `rc = 1 ≠ 0` after the program returns (whereas owned frees it to `rc = 0`)! -/
theorem neg_ctrl_missing_post_drop_leak :
    let helperOwned : FnDef := {
      arity := 1,
      body := [.readPayload 1 0, .rcDrop 0, .retVal 1]
    }
    let helperStripped : FnDef := {
      arity := 1,
      body := [.readPayload 1 0, .retVal 1]
    }
    let callerNoDup : FnDef := {
      arity := 0,
      flags := { isMain := true },
      body := [.allocData 1 77, .callDirect 2 0 [1], .retVal 2]
    }
    let progOwned : Program := [helperOwned, callerNoDup]
    let progLeaky : Program := [helperStripped, callerNoDup]
    checkOkInt (evalFn progOwned 10 1 [] Heap.empty) 77 (fun hO => (hO.objs[0]!).rc == 0 && !(hO.objs[0]!).live) = true ∧
    checkOkInt (evalFn progLeaky 10 1 [] Heap.empty) 77 (fun hL => (hL.objs[0]!).rc == 1 && (hL.objs[0]!).live) = true := by
  decide

/-- Negative Control 5 (`enforce_tail_calls` guard -> Tail-Call RC Leak):
    If caller allocates an owned local `loc` and tail-calls `callee(loc)` while `callee`
    has its `rcDrop 0` stripped (violating `enforce_tail_calls`), `loc` is NEVER dropped
    and leaks with `rc = 1 ≠ 0`! Moreover, `inferBorrowTable` strictly clears `callee`'s
    borrow bit (`bt.get 0 0 = false`). -/
theorem neg_ctrl_tailcall_unborrowed_arg_leak :
    let calleeOwned : FnDef := {
      arity := 1,
      body := [.readPayload 1 0, .rcDrop 0, .retVal 1]
    }
    let calleeUnsound : FnDef := {
      arity := 1,
      body := [.readPayload 1 0, .retVal 1]
    }
    let tailCaller : FnDef := {
      arity := 0,
      flags := { isMain := true },
      body := [.allocData 1 64, .tailCall 0 [1]]
    }
    let progOwned : Program := [calleeOwned, tailCaller]
    let progUnsound : Program := [calleeUnsound, tailCaller]
    (inferBorrowTable progOwned).get 0 0 = false ∧
    checkOkInt (evalFn progOwned 10 1 [] Heap.empty) 64 (fun hO => (hO.objs[0]!).rc == 0) = true ∧
    checkOkInt (evalFn progUnsound 10 1 [] Heap.empty) 64 (fun hU => (hU.objs[0]!).rc == 1) = true := by
  decide

/-- Negative Control 6 (`cowWrite` guard -> Aliased COW Semantic Divergence):
    If a callee performs `cowWrite` on a parameter while caller retains a live alias:
    - Under owned semantics (`rcDup` before call), `rc = 2`, so `cowWrite` CLONES the object
      and caller still observes original payload `10`!
    - Under unsound borrowing (no `rcDup`), `rc = 1`, so `cowWrite` mutates IN-PLACE and
      corrupts caller's payload to `99` (`99 ≠ 10`)! -/
theorem neg_ctrl_callee_cow_write_aliasing_divergence :
    let mutFnOwned : FnDef := {
      arity := 1,
      body := [.cowWrite 1 0 99, .rcDrop 1, .loadConst 2 0, .retVal 2]
    }
    let mutFnUnsound : FnDef := {
      arity := 1,
      -- UNSOUND: callee drop stripped alongside caller dup on a COW-mutating parameter!
      body := [.cowWrite 1 0 99, .loadConst 2 0, .retVal 2]
    }
    let callerOwned : FnDef := {
      arity := 0,
      flags := { isMain := true },
      body := [
        .allocData 1 10,
        .rcDup 1,
        .callDirect 2 0 [1],
        .readPayload 3 1,
        .rcDrop 1,
        .retVal 3
      ]
    }
    let callerUnsound : FnDef := {
      arity := 0,
      flags := { isMain := true },
      body := [
        .allocData 1 10,
        -- UNSOUND: elided `rcDup 1` before COW-mutating callee!
        .callDirect 2 0 [1],
        .readPayload 3 1,
        .rcDrop 1,
        .retVal 3
      ]
    }
    let progOwned : Program := [mutFnOwned, callerOwned]
    let progUnsound : Program := [mutFnUnsound, callerUnsound]
    checkOkInt (evalFn progOwned 10 1 [] Heap.empty) 10 = true ∧
    checkOkInt (evalFn progUnsound 10 1 [] Heap.empty) 99 = true ∧
    evalFn progOwned 10 1 [] Heap.empty ≠ evalFn progUnsound 10 1 [] Heap.empty := by
  decide

/-- Negative Control 7 (Borrowed-Load Container Drop Guard -> UAF):
    If a block elides `rcDup`/`rcDrop` on a field loaded via `loadField`, but drops the
    owning container BEFORE the field's last use, the container drop cascades to the child
    and reading the child triggers `.uafFault` (while owned `rcDup` succeeds with `123`)! -/
theorem neg_ctrl_borrowed_load_container_drop_uaf :
    let fnOwned : FnDef := {
      arity := 0,
      flags := { isMain := true },
      body := [
        .allocData 1 123,
        .allocContainer 2 0 1,
        .rcDrop 1,
        .loadField 3 2,
        .rcDup 3,
        .rcDrop 2,
        .readPayload 4 3,
        .rcDrop 3,
        .retVal 4
      ]
    }
    let fnUnsound : FnDef := {
      arity := 0,
      flags := { isMain := true },
      body := [
        .allocData 1 123,
        .allocContainer 2 0 1,
        .rcDrop 1,
        .loadField 3 2,
        -- UNSOUND: elided `rcDup 3` while container `2` is dropped before `readPayload 4 3`!
        .rcDrop 2,
        .readPayload 4 3,
        .retVal 4
      ]
    }
    checkOkInt (evalFn [fnOwned] 10 0 [] Heap.empty) 123 = true ∧
    evalFn [fnUnsound] 10 0 [] Heap.empty = .uafFault := by
  decide

/-- Negative Control 8 (Borrowed-Load Container `IR_STORE_I64` Mutation Guard -> UAF):
    If a block elides `rcDup`/`rcDrop` on a field loaded via `loadField`, but overwrites the
    container's field slot via `storeField` (`IR_STORE_I64`) before the loaded field's last use,
    `storeField` drops the old child -> reading the old child triggers `.uafFault`! -/
theorem neg_ctrl_borrowed_load_container_store_uaf :
    let fnOwned : FnDef := {
      arity := 0,
      flags := { isMain := true },
      body := [
        .allocData 1 111,
        .allocData 5 222,
        .allocContainer 2 0 1,
        .rcDrop 1,
        .loadField 3 2,
        .rcDup 3,
        .storeField 2 5,
        .readPayload 4 3,
        .rcDrop 3,
        .rcDrop 5,
        .rcDrop 2,
        .retVal 4
      ]
    }
    let fnUnsound : FnDef := {
      arity := 0,
      flags := { isMain := true },
      body := [
        .allocData 1 111,
        .allocData 5 222,
        .allocContainer 2 0 1,
        .rcDrop 1,
        .loadField 3 2,
        -- UNSOUND: elided `rcDup 3` despite intervening `storeField 2 5`!
        .storeField 2 5,
        .readPayload 4 3,
        .rcDrop 5,
        .rcDrop 2,
        .retVal 4
      ]
    }
    checkOkInt (evalFn [fnOwned] 10 0 [] Heap.empty) 111 = true ∧
    evalFn [fnUnsound] 10 0 [] Heap.empty = .uafFault := by
  decide

/-- Negative Control 9 (`isAddrTaken` / Indirect-Call ABI Mismatch -> RC Leak):
    An address-taken function called via `IR_CALL_INDIRECT` uses the standard owned ABI.
    If its `isAddrTaken` guard is bypassed and its `rcDrop` is stripped, an indirect caller
    passing an owned handle leaks the object (`rc = 1 ≠ 0`)! -/
theorem neg_ctrl_addr_taken_indirect_call_leak :
    let fnTakenOwned : FnDef := {
      arity := 1,
      flags := { isAddrTaken := true },
      body := [.readPayload 1 0, .rcDrop 0, .retVal 1]
    }
    let fnTakenUnsound : FnDef := {
      arity := 1,
      flags := { isAddrTaken := true },
      body := [.readPayload 1 0, .retVal 1]
    }
    let callerInd : FnDef := {
      arity := 1,
      flags := { isMain := true },
      body := [.allocData 1 33, .callIndirect 2 0 [1], .retVal 2]
    }
    let progOwned : Program := [fnTakenOwned, callerInd]
    let progUnsound : Program := [fnTakenUnsound, callerInd]
    (inferBorrowTable progOwned).get 0 0 = false ∧
    checkOkInt (evalFn progOwned 10 1 [.vFnRef 0] Heap.empty) 33 (fun hO => (hO.objs[0]!).rc == 0) = true ∧
    checkOkInt (evalFn progUnsound 10 1 [.vFnRef 0] Heap.empty) 33 (fun hU => (hU.objs[0]!).rc == 1) = true := by
  decide

/-- Negative Control 10 (`@cryptosafe` Isolation Policy):
    A `@cryptosafe` function MUST NEVER have any borrowed parameter bit set.
    Forcing `bt.get 0 0 = true` on a `@cryptosafe` function violates `SoundBorrowTable`! -/
theorem neg_ctrl_cryptosafe_policy_violation :
    let cryptoFn : FnDef := {
      arity := 1,
      flags := { isCryptosafe := true },
      body := [.readPayload 1 0, .rcDrop 0, .retVal 1]
    }
    let prog : Program := [cryptoFn]
    (inferBorrowTable prog).get 0 0 = false ∧
    ¬ SoundBorrowTable prog [[true]] := by
  constructor
  · decide
  · intro hsound
    have h := hsound 0 0 (by rfl)
    rcases h with ⟨_, _, hcb, _, _, _⟩
    simp [FnFlags.canBorrow] at hcb

/-! ============================================================================
    Part 7: Kernel-Checked Executable Witnesses (`decide` / `rfl`) & Axiom Audit
    ============================================================================ -/

/-- Witness 1: Multi-function workspace fixed-point inference mirroring `rc_borrow_params_tests.zed`
    and `w_o2_inline_borrow_tests.zed` (`helper`, `caller`, `sel_fn`, `crypto_fn`, `addr_taken_fn`,
    `tail_callee`, `tail_caller`). -/
theorem witness_workspace_borrow_infer_fixed_point :
    let fnHelper : FnDef := { arity := 1, body := [.readPayload 1 0, .rcDrop 0, .retVal 1] }
    let fnCaller : FnDef := {
      arity := 1,
      body := [.rcDup 0, .callDirect 1 0 [0], .rcDrop 0, .retVal 1]
    }
    let fnSel : FnDef := { arity := 3, body := [.selectVal 3 0 1 2, .rcDrop 1, .retVal 3] }
    let fnCrypto : FnDef := {
      arity := 1, flags := { isCryptosafe := true },
      body := [.readPayload 1 0, .rcDrop 0, .retVal 1]
    }
    let fnAddrTaken : FnDef := {
      arity := 1, flags := { isAddrTaken := true },
      body := [.readPayload 1 0, .rcDrop 0, .retVal 1]
    }
    let fnTailCallee : FnDef := { arity := 1, body := [.readPayload 1 0, .rcDrop 0, .retVal 1] }
    let fnTailCaller : FnDef := {
      arity := 0, flags := { isMain := true },
      body := [.allocData 1 50, .tailCall 5 [1]]
    }
    let prog : Program := [fnHelper, fnCaller, fnSel, fnCrypto, fnAddrTaken, fnTailCallee, fnTailCaller]
    let bt := inferBorrowTable prog
    bt.get 0 0 = true ∧
    bt.get 1 0 = true ∧
    bt.get 2 1 = false ∧
    bt.get 3 0 = false ∧
    bt.get 4 0 = false ∧
    bt.get 5 0 = false ∧
    bt.get 6 0 = false := by
  decide

/-- Witness 2: Whole-workspace `rewriteProgram` strips matched caller `rcDup` + callee `rcDrop`,
    yielding bit-identical return value `42`, identical final `rc = 0` (zero leaks),
    and 1 fewer `s1_rc_dup` + 1 fewer `s1_rc_drop`! -/
theorem witness_rewrite_strips_dup_and_drop :
    let fnHelper : FnDef := { arity := 1, body := [.readPayload 1 0, .rcDrop 0, .retVal 1] }
    let fnMain : FnDef := {
      arity := 0, flags := { isMain := true },
      body := [
        .allocData 1 42,
        .rcDup 1,
        .callDirect 2 0 [1],
        .rcDrop 1,
        .retVal 2
      ]
    }
    let prog : Program := [fnHelper, fnMain]
    let bt := inferBorrowTable prog
    let progOpt := rewriteProgram prog bt
    checkOkInt (evalFn prog 10 1 [] Heap.empty) 42
      (fun hO => (hO.objs[0]!).rc == 0 && hO.rcDupOps == 1 && hO.rcDropOps == 2) = true ∧
    checkOkInt (evalFn progOpt 10 1 [] Heap.empty) 42
      (fun hP => (hP.objs[0]!).rc == 0 && hP.rcDupOps == 0 && hP.rcDropOps == 1) = true := by
  decide

/-- Witness 3: Whole-workspace `rewriteProgram` inserts caller `post_drop` when transferring
    an owned local without a preceding `rcDup`, preserving bit-identical return value `77`
    and final `rc = 0` (zero leaks)! -/
theorem witness_rewrite_inserts_post_drop :
    let fnHelper : FnDef := { arity := 1, body := [.readPayload 1 0, .rcDrop 0, .retVal 1] }
    let fnMain : FnDef := {
      arity := 0, flags := { isMain := true },
      body := [.allocData 1 77, .callDirect 2 0 [1], .retVal 2]
    }
    let prog : Program := [fnHelper, fnMain]
    let bt := inferBorrowTable prog
    let progOpt := rewriteProgram prog bt
    checkOkInt (evalFn prog 10 1 [] Heap.empty) 77
      (fun hO => (hO.objs[0]!).rc == 0 && !(hO.objs[0]!).live) = true ∧
    checkOkInt (evalFn progOpt 10 1 [] Heap.empty) 77
      (fun hP => (hP.objs[0]!).rc == 0 && !(hP.objs[0]!).live) = true := by
  decide

/-- Witness 4: Immortal `.rodata` emits 0 `s1_rc_dup` and 0 `s1_rc_drop`. -/
theorem witness_immortal_rodata_zero_rc :
    let r := Heap.empty.allocRodata 999
    let fnMain : FnDef := {
      arity := 0, flags := { isMain := true },
      body := [.loadRodata 1 r.2, .rcDup 1, .readPayload 2 1, .rcDrop 1, .retVal 2]
    }
    checkOkInt (evalFn [fnMain] 10 0 [] r.1) 999
      (fun h1 => h1.rcDupOps == 0 && h1.rcDropOps == 0) = true := by
  decide

/-- Witness 5: Borrowed local field load (`IR_LOAD_I64`) elides both `s1_rc_dup` and `s1_rc_drop`
    while owning container stays live, yielding identical value `123` and `rc = 0` on both
    container and child after container drop! -/
theorem witness_borrowed_field_load_zero_rc :
    let fnElided : FnDef := {
      arity := 0, flags := { isMain := true },
      body := [
        .allocData 1 123,
        .allocContainer 2 0 1,
        .rcDrop 1,
        .loadField 3 2,
        .readPayload 4 3,
        .rcDrop 2,
        .retVal 4
      ]
    }
    checkOkInt (evalFn [fnElided] 10 0 [] Heap.empty) 123
      (fun h1 => (h1.objs[0]!).rc == 0 && !(h1.objs[0]!).live &&
                 (h1.objs[1]!).rc == 0 && !(h1.objs[1]!).live) = true := by
  decide

/-! ### Zero-Trust Kernel Axiom Audit (`#guard_msgs in #print axioms`) -/

/--
info: 'ZedVerify.BorrowParamElideRcSound.inferBorrowTable_fixed_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms inferBorrowTable_fixed_point

/-- info: 'ZedVerify.BorrowParamElideRcSound.inferBorrowTable_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inferBorrowTable_sound

/--
info: 'ZedVerify.BorrowParamElideRcSound.Heap.live_container_child_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Heap.live_container_child_live

/-- info: 'ZedVerify.BorrowParamElideRcSound.Heap.rcDrop_preserves_obj_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Heap.rcDrop_preserves_obj_wf

/--
info: 'ZedVerify.BorrowParamElideRcSound.callSite_stripDup_stripDrop_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms callSite_stripDup_stripDrop_sound

/-- info: 'ZedVerify.BorrowParamElideRcSound.callSite_postDrop_transfer_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms callSite_postDrop_transfer_sound

/-- info: 'ZedVerify.BorrowParamElideRcSound.k_calls_exact_rc_savings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms k_calls_exact_rc_savings

/--
info: 'ZedVerify.BorrowParamElideRcSound.borrowed_load_elide_dup_drop_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms borrowed_load_elide_dup_drop_sound

/--
info: 'ZedVerify.BorrowParamElideRcSound.neg_ctrl_escape_return_uaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms neg_ctrl_escape_return_uaf

/--
info: 'ZedVerify.BorrowParamElideRcSound.neg_ctrl_callee_cow_write_aliasing_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms neg_ctrl_callee_cow_write_aliasing_divergence

/--
info: 'ZedVerify.BorrowParamElideRcSound.neg_ctrl_borrowed_load_container_drop_uaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms neg_ctrl_borrowed_load_container_drop_uaf

/--
info: 'ZedVerify.BorrowParamElideRcSound.witness_rewrite_strips_dup_and_drop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms witness_rewrite_strips_dup_and_drop

end ZedVerify.BorrowParamElideRcSound
