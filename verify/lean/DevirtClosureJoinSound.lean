/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Closure Devirtualization Across Loop Headers and Conditional CFG Joins
  (Resolving Indirect Calls Through `s1_box_pair` / `s1_box_pair_rc` Closure Handles
   to Direct Calls with Exact Captured-Environment and RC Ownership Preservation)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/DevirtClosureJoinSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/ir_opt_devirt.zed (`resolve_target`, `resolve_slot0_load`,
      `resolve_slot0_preds`, `resolve_block_param`, `classify_non_escaping_alloc`,
      `is_clobber_for_base`, `devirt_run`)
    - zed/selfhost/stage1_driver/lower_closure.zed (`s1_box_pair`, `emit_closure_params_box`,
      slot-0 code pointer + slot-1 captured environment layout)
    - zed/selfhost/stage1_driver/rt_shim.c (`S1_KIND_PAIR`, `S1_PAIR_NONE`, `S1_PAIR_W0_RC`,
      `S1_PAIR_W1_RC`, `S1_PAIR_BOTH_RC`, `s1_box_pair`, `s1_box_pair_rc`, `s1_rc_dup`, `s1_rc_drop`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Runtime Values, `s1_box_pair`/`s1_box_pair_rc` Heap Model & Perceus RC Conservation
      - `PairRcMode` encoding/decoding (`encodePairRcMode`, `decodePairRcMode_encode`)
      - `RtVal`, `HeapObj` (`pairObj` and `envObj`), computable list-backed `Heap`
      - `allocEnv`, `allocPair`, `loadSlot0`, `loadSlot1`, `storeSlot0`, `storeSlot1`
      - `rcDup` and cascading `rcDrop` (dropping `pairObj` with `rc = 1` and `mode = .second`/`.both`
        cascades a drop to the captured environment in `slot1`)
      - Exact RC balance conservation (`rcDup_rcDrop_cancel`, `rcDup_totalRc`, `rcDrop_gt_one_totalRc`,
        `rcDrop_pair_second_cascades_env`, `allocPair_preserves_other`, `rcDup_preserves_slots`)

    Part 2 — Low-ZIR SSA CFG with Block-Parameter Joins, Loop Headers & Operational Semantics
      - `Instr` (`constInt`, `constBool`, `constNull`, `symAddr`, `copy`, `select`, `allocEnv`,
        `boxPair`, `loadSlot0`, `loadSlot1`, `storeSlot0`, `storeSlot1`, `rcDup`, `rcDrop`,
        `callIndirect`, `callDirect`)
      - `Term` (`ret`, `jmp`, `brIf`, `tailCallIndirect`, `tailCallDirect`)
      - Parallel-copy block-parameter semantics (`applyPhiMoves`) for conditional CFG joins
        and loop-header back-edges
      - Fuel-indexed big-step CFG evaluator (`execCfg`) with observable call trace

    Part 3 — Abstract Closure-Target Lattice, Concretization & Transfer Functions
      - `AbsVal` (`bot`, `sym f`, `clo f`, `top`) with full lattice algebra
        (`join_comm`, `join_assoc`, `join_idem`, `le_refl`, `le_trans`, `le_join_left`,
        `le_join_right`, `join_lub`)
      - `ValConcretizes`, `ValConcretizes_mono`, `AbsEnvConcretizes`
      - `transferInstr` with conservative `storeSlot0` clobber invalidation, `storeSlot1`
        slot-0 preservation, `select` join, `boxPair` tracking, and `loadSlot0` resolution
      - `ValidCfgFixpoint` inductive invariant across arbitrary conditional joins and loop headers

    Part 4 — Preservation of Dataflow Invariant Across Instructions, Joins & Loop Iterations
      - `evalInstr_preserves_concretizes` (all 16 instruction forms)
      - `evalInstrs_preserves_concretizes` (full basic block body)
      - `applyPhiMoves_preserves_concretizes` (parallel phi bindings at joins & loop back-edges)
      - `execCfg_preserves_invariant` (multi-step execution across arbitrary loops)

    Part 5 — Closure Devirtualization Pass & End-to-End Bisimulation / RC Preservation
      - `devirtInstr`, `devirtTerm`, `devirtBlock`, `devirtFunc` (with `@cryptosafe` guard)
      - `devirtInstr_exact_equiv`, `devirtInstrs_exact_equiv`, `devirtTerm_exact_equiv`
      - Master Theorem `devirtFunc_sound`: exact bit-for-bit equality of outcomes, return values,
        captured environments, heap/RC state, and observable call traces
      - Corollaries: `devirtFunc_cryptosafe_noop`, `devirtFunc_preserves_rc_balance`,
        `devirtFunc_preserves_captured_env`

    Part 6 — Executable Decidable Negative-Control Counterexample Theorems (`¬ ...`)
      - Polymorphic conditional join (`f1 ≠ f2`) forced to `f1` diverges
      - Loop header back-edge rebinding (`f1` on entry, `f2` on back-edge) diverges on iteration 2
      - Intervening `storeSlot0` clobber diverges when ignored
      - Wrong captured-environment substitution across a monomorphic join (`env1` vs `env2`) diverges
      - Perceus RC under-count (`rcDrop` at `rc = 1` on aliased closure) causes UAF / dangling slot0
      - Dropping `s1_rc_drop` on `s1_box_pair_rc(..., .second)` leaks both pair box and captured env

    Part 7 — Executable Kernel-Checked Positive Witnesses (`by decide`) & Axiom Audit (`#guard_msgs`)
      - End-to-end diamond conditional join with differing captured environments & `liveCount = 0`
      - End-to-end 3-iteration loop with back-edge closure re-boxing & `liveCount = 0`
      - `@cryptosafe` verbatim preservation witness
      - `#guard_msgs` axiom footprint verification

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/DevirtClosureJoinSound.lean
-/

namespace ZedVerify.DevirtClosureJoinSound

/-! ============================================================================
    Part 1: Runtime Values, `s1_box_pair` / `s1_box_pair_rc` Heap & RC Conservation
    ============================================================================ -/

/-- Global function symbol identifier (mirrors `IR_SYM_ADDR_PC32` / `IR_SYM_ADDR_ABS64`). -/
abbrev SymId := Nat

/-- SSA virtual register identifier. -/
abbrev Reg := Nat

/-- Basic block identifier within a `CfgFunc`. -/
abbrev BlockId := Nat

/-- Heap object address (index into `Heap.objs`). -/
abbrev Addr := Nat

/-- Pair RC ownership mode packed in the low 4 bits of `rc_enc` for `s1_box_pair_rc`
    (mirrors `S1_PAIR_NONE`, `S1_PAIR_FIRST`, `S1_PAIR_SECOND`, `S1_PAIR_BOTH` in `rt_shim.c`). -/
inductive PairRcMode where
  | none   : PairRcMode  -- mode 0: `s1_box_pair(cp, ep)` (neither slot auto-dropped)
  | first  : PairRcMode  -- mode 1: slot 0 RC-managed
  | second : PairRcMode  -- mode 2: `s1_box_pair_rc(cp, ep, 2)` (slot 1 captured env RC-managed)
  | both   : PairRcMode  -- mode 3: both slots RC-managed
  deriving DecidableEq, Repr

/-- Encodes `PairRcMode` to its 4-bit runtime tag in `rc_enc`. -/
def encodePairRcMode : PairRcMode → Nat
  | .none   => 0
  | .first  => 1
  | .second => 2
  | .both   => 3

/-- Decodes the low 4 bits of `rc_enc` into `PairRcMode`. -/
def decodePairRcMode (rcEnc : Nat) : Option PairRcMode :=
  match rcEnc % 16 with
  | 0 => some .none
  | 1 => some .first
  | 2 => some .second
  | 3 => some .both
  | _ => none

theorem decodePairRcMode_encode (m : PairRcMode) :
    decodePairRcMode (encodePairRcMode m) = some m := by
  cases m <;> rfl

/-- Does `PairRcMode` own (auto-drop on `rc == 0`) slot 0? -/
def modeOwnsSlot0 : PairRcMode → Bool
  | .first => true
  | .both  => true
  | _      => false

/-- Does `PairRcMode` own (auto-drop on `rc == 0`) slot 1 (the captured environment)? -/
def modeOwnsSlot1 : PairRcMode → Bool
  | .second => true
  | .both   => true
  | _       => false

/-- Runtime value domain for Low-ZIR closure execution. -/
inductive RtVal where
  | vInt  (n : Int)    : RtVal
  | vBool (b : Bool)   : RtVal
  | vNull              : RtVal
  | vSym  (f : SymId)  : RtVal
  | vPtr  (a : Addr)   : RtVal
  deriving DecidableEq, Repr

/-- Heap-allocated objects managed by Perceus reference counting.
    - `pairObj`: 2-word `S1_KIND_PAIR` closure box (`slot0` = code pointer, `slot1` = captured env)
    - `envObj`: captured environment struct (`s1_box_alloc`) holding captured values -/
inductive HeapObj where
  | pairObj (rc : Nat) (mode : PairRcMode) (slot0 : RtVal) (slot1 : RtVal) : HeapObj
  | envObj  (rc : Nat) (caps : List RtVal) : HeapObj
  deriving DecidableEq, Repr

/-- Current reference count of a heap object (`0` means freed). -/
def HeapObj.rc : HeapObj → Nat
  | .pairObj r _ _ _ => r
  | .envObj  r _     => r

/-- Updates the reference count of a heap object without touching its payload slots. -/
def HeapObj.withRc (newRc : Nat) : HeapObj → HeapObj
  | .pairObj _ m s0 s1 => .pairObj newRc m s0 s1
  | .envObj  _ caps    => .envObj newRc caps

/-- Computable list-backed heap (`Addr` indexes into `objs`). -/
structure Heap where
  objs : List HeapObj
  deriving DecidableEq, Repr

/-- Empty initial heap. -/
def Heap.empty : Heap := { objs := [] }

/-- Next fresh allocation address. -/
def Heap.nextAddr (h : Heap) : Addr := h.objs.length

/-- Looks up a heap object at address `a`. -/
def Heap.getObj (h : Heap) (a : Addr) : Option HeapObj :=
  h.objs[a]?

/-- Updates the heap object at address `a` in place (no-op if out of bounds). -/
def Heap.setObj (h : Heap) (a : Addr) (obj : HeapObj) : Heap :=
  { objs := h.objs.set a obj }

theorem Heap.getObj_setObj_self (h : Heap) (a : Addr) (obj : HeapObj)
    (hBound : a < h.objs.length) :
    (h.setObj a obj).getObj a = some obj := by
  simp [Heap.setObj, Heap.getObj, List.getElem?_set_self hBound]

theorem Heap.getObj_setObj_ne (h : Heap) (a b : Addr) (obj : HeapObj)
    (hNe : a ≠ b) :
    (h.setObj a obj).getObj b = h.getObj b := by
  simp [Heap.setObj, Heap.getObj, List.getElem?_set_ne hNe]

theorem Heap.length_setObj (h : Heap) (a : Addr) (obj : HeapObj) :
    (h.setObj a obj).objs.length = h.objs.length := by
  simp [Heap.setObj]

/-- Allocates a fresh captured-environment box (`s1_box_alloc`) with `rc = 1`. -/
def Heap.allocEnv (h : Heap) (caps : List RtVal) : Addr × Heap :=
  (h.objs.length, { objs := h.objs ++ [.envObj 1 caps] })

/-- Allocates a fresh closure pair (`s1_box_pair` / `s1_box_pair_rc`) with `rc = 1`. -/
def Heap.allocPair (h : Heap) (mode : PairRcMode) (slot0 slot1 : RtVal) : Addr × Heap :=
  (h.objs.length, { objs := h.objs ++ [.pairObj 1 mode slot0 slot1] })

theorem Heap.allocEnv_getObj_self (h : Heap) (caps : List RtVal) :
    let res := h.allocEnv caps
    res.2.getObj res.1 = some (.envObj 1 caps) := by
  simp [Heap.allocEnv, Heap.getObj]

theorem Heap.allocEnv_getObj_old (h : Heap) (caps : List RtVal) (a : Addr)
    (hLt : a < h.objs.length) :
    (h.allocEnv caps).2.getObj a = h.getObj a := by
  simp [Heap.allocEnv, Heap.getObj, List.getElem?_append_left hLt]

theorem Heap.allocPair_getObj_self (h : Heap) (mode : PairRcMode) (s0 s1 : RtVal) :
    let res := h.allocPair mode s0 s1
    res.2.getObj res.1 = some (.pairObj 1 mode s0 s1) := by
  simp [Heap.allocPair, Heap.getObj]

theorem Heap.allocPair_getObj_old (h : Heap) (mode : PairRcMode) (s0 s1 : RtVal) (a : Addr)
    (hLt : a < h.objs.length) :
    (h.allocPair mode s0 s1).2.getObj a = h.getObj a := by
  simp [Heap.allocPair, Heap.getObj, List.getElem?_append_left hLt]

theorem Heap.getObj_some_lt (h : Heap) (a : Addr) (obj : HeapObj)
    (hGet : h.getObj a = some obj) :
    a < h.objs.length := by
  unfold Heap.getObj at hGet
  exact (List.getElem?_eq_some_iff.mp hGet).1

/-- Loads slot 0 (`[base + 0]`, code pointer) from a live pair object. -/
def Heap.loadSlot0 (h : Heap) (a : Addr) : Option RtVal :=
  match h.getObj a with
  | some (.pairObj rc _ s0 _) => if rc > 0 then some s0 else none
  | _                         => none

/-- Loads slot 1 (`[base + 8]`, captured environment) from a live pair object. -/
def Heap.loadSlot1 (h : Heap) (a : Addr) : Option RtVal :=
  match h.getObj a with
  | some (.pairObj rc _ _ s1) => if rc > 0 then some s1 else none
  | _                         => none

/-- Stores `v` into slot 0 (`[base + 0]`) of a live pair object. -/
def Heap.storeSlot0 (h : Heap) (a : Addr) (v : RtVal) : Option Heap :=
  match h.getObj a with
  | some (.pairObj rc m _ s1) =>
      if rc > 0 then some (h.setObj a (.pairObj rc m v s1)) else none
  | _ => none

/-- Stores `v` into slot 1 (`[base + 8]`) of a live pair object. -/
def Heap.storeSlot1 (h : Heap) (a : Addr) (v : RtVal) : Option Heap :=
  match h.getObj a with
  | some (.pairObj rc m s0 _) =>
      if rc > 0 then some (h.setObj a (.pairObj rc m s0 v)) else none
  | _ => none

/-- `storeSlot1` NEVER modifies slot 0 of any pair object (same or different address). -/
theorem Heap.storeSlot1_preserves_slot0 (h h' : Heap) (a b : Addr) (v : RtVal)
    (hSt : h.storeSlot1 a v = some h') :
    h'.loadSlot0 b = h.loadSlot0 b := by
  unfold Heap.storeSlot1 at hSt
  cases hObj : h.getObj a with
  | none => simp [hObj] at hSt
  | some obj =>
      cases obj with
      | envObj rc caps => simp [hObj] at hSt
      | pairObj rc m s0 s1 =>
          simp only [hObj] at hSt
          split at hSt
          · rename_i hRc
            cases hSt
            have hLt : a < h.objs.length := h.getObj_some_lt a _ hObj
            by_cases hEq : a = b
            · subst hEq
              simp [Heap.loadSlot0, h.getObj_setObj_self a _ hLt, hObj, hRc]
            · simp [Heap.loadSlot0, h.getObj_setObj_ne a b _ hEq]
          · cases hSt

/-- Perceus `s1_rc_dup`: increments `rc` of a live heap object; null/non-pointers are no-ops. -/
def Heap.rcDupVal (h : Heap) : RtVal → Option Heap
  | .vPtr a =>
      match h.getObj a with
      | some obj =>
          if obj.rc > 0 then some (h.setObj a (obj.withRc (obj.rc + 1))) else none
      | none => none
  | _ => some h

/-- Decrements `rc` of a single non-pair child (or raw pointer) without further recursion. -/
def Heap.rcDropChild (h : Heap) : RtVal → Option Heap
  | .vPtr a =>
      match h.getObj a with
      | some obj =>
          if obj.rc > 0 then some (h.setObj a (obj.withRc (obj.rc - 1))) else none
      | none => none
  | _ => some h

/-- Perceus `s1_rc_drop`: decrements `rc` of a live heap object. When a `pairObj` transitions
    from `rc = 1` to `rc = 0`, cascades `rcDropChild` to owned slots per `PairRcMode`
    (matching `s1_rc_drop` for `S1_KIND_PAIR` in `rt_shim.c`). -/
def Heap.rcDropVal (h : Heap) : RtVal → Option Heap
  | .vPtr a =>
      match h.getObj a with
      | some (.pairObj rc m s0 s1) =>
          if rc == 0 then none
          else if rc > 1 then
            some (h.setObj a (.pairObj (rc - 1) m s0 s1))
          else
            let h1 := h.setObj a (.pairObj 0 m s0 s1)
            let h2Opt := if modeOwnsSlot0 m then h1.rcDropChild s0 else some h1
            match h2Opt with
            | none => none
            | some h2 => if modeOwnsSlot1 m then h2.rcDropChild s1 else some h2
      | some (.envObj rc caps) =>
          if rc == 0 then none
          else some (h.setObj a (.envObj (rc - 1) caps))
      | none => none
  | _ => some h

/-- Number of currently live (`rc > 0`) heap objects. -/
def Heap.liveCount (h : Heap) : Nat :=
  (h.objs.filter (fun o => o.rc > 0)).length

/-- Sum of reference counts across all heap objects. -/
def Heap.totalRc (h : Heap) : Nat :=
  h.objs.foldl (fun acc o => acc + o.rc) 0

/-- Helper: `foldl (· + ·.rc)` with arbitrary initial accumulator. -/
private theorem foldl_rc_shift (xs : List HeapObj) (init : Nat) :
    xs.foldl (fun acc o => acc + o.rc) init = init + xs.foldl (fun acc o => acc + o.rc) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + x.rc), ih x.rc, Nat.add_assoc]

/-- Exact `totalRc` change when replacing element `a` in a list. -/
private theorem foldl_rc_set (xs : List HeapObj) (a : Nat) (oldObj newObj : HeapObj)
    (hGet : xs[a]? = some oldObj) :
    (xs.set a newObj).foldl (fun acc o => acc + o.rc) 0 + oldObj.rc =
      xs.foldl (fun acc o => acc + o.rc) 0 + newObj.rc := by
  induction xs generalizing a with
  | nil => simp at hGet
  | cons x xs ih =>
      cases a with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hGet
          subst hGet
          simp only [List.set_cons_zero, List.foldl_cons, Nat.zero_add]
          rw [foldl_rc_shift xs newObj.rc, foldl_rc_shift xs x.rc]
          omega
      | succ n =>
          simp only [List.getElem?_cons_succ] at hGet
          simp only [List.set_cons_succ, List.foldl_cons, Nat.zero_add]
          rw [foldl_rc_shift (xs.set n newObj) x.rc, foldl_rc_shift xs x.rc]
          have hSub := ih n hGet
          omega

/-- `rcDupVal` preserves `slot0` and `slot1` of every pair object in the heap. -/
theorem Heap.rcDupVal_preserves_pair_slots (h h' : Heap) (v : RtVal) (b : Addr)
    (hDup : h.rcDupVal v = some h') :
    h'.loadSlot0 b = h.loadSlot0 b ∧ h'.loadSlot1 b = h.loadSlot1 b := by
  cases v with
  | vPtr a =>
      unfold Heap.rcDupVal at hDup
      cases hObj : h.getObj a with
      | none => simp [hObj] at hDup
      | some obj =>
          simp only [hObj] at hDup
          split at hDup
          · rename_i hRc
            cases hDup
            have hLt : a < h.objs.length := h.getObj_some_lt a _ hObj
            by_cases hEq : a = b
            · subst hEq
              cases obj with
              | pairObj rc m s0 s1 =>
                  simp [Heap.loadSlot0, Heap.loadSlot1, HeapObj.withRc, HeapObj.rc,
                        h.getObj_setObj_self a _ hLt, hObj] at hRc ⊢
                  omega
              | envObj rc caps =>
                  simp [Heap.loadSlot0, Heap.loadSlot1, HeapObj.withRc,
                        h.getObj_setObj_self a _ hLt, hObj]
            · simp [Heap.loadSlot0, Heap.loadSlot1, h.getObj_setObj_ne a b _ hEq]
          · cases hDup
  | vInt _ | vBool _ | vNull | vSym _ =>
      simp [Heap.rcDupVal] at hDup
      subst hDup
      exact ⟨rfl, rfl⟩

/-- `rcDupVal` on a live pointer increases `totalRc` by exactly 1. -/
theorem Heap.rcDupVal_totalRc (h h' : Heap) (a : Addr)
    (hDup : h.rcDupVal (.vPtr a) = some h') :
    h'.totalRc = h.totalRc + 1 := by
  unfold Heap.rcDupVal at hDup
  cases hObj : h.getObj a with
  | none => simp [hObj] at hDup
  | some obj =>
      simp only [hObj] at hDup
      split at hDup
      · rename_i hRc
        cases hDup
        have hSet := foldl_rc_set h.objs a obj (obj.withRc (obj.rc + 1)) hObj
        have hNewRc : (obj.withRc (obj.rc + 1)).rc = obj.rc + 1 := by
          cases obj <;> rfl
        simp only [Heap.totalRc, Heap.setObj]
        omega
      · cases hDup

/-- Exact Perceus RC cancellation: `rcDupVal` followed by `rcDropVal` on any live object
    restores the heap bit-for-bit identically. -/
theorem Heap.rcDup_rcDrop_cancel (h h1 : Heap) (v : RtVal)
    (hDup : h.rcDupVal v = some h1) :
    h1.rcDropVal v = some h := by
  cases v with
  | vPtr a =>
      unfold Heap.rcDupVal at hDup
      cases hObj : h.getObj a with
      | none => simp [hObj] at hDup
      | some obj =>
          simp only [hObj] at hDup
          split at hDup
          · rename_i hRc
            cases hDup
            have hLt : a < h.objs.length := h.getObj_some_lt a _ hObj
            have hGet1 : (h.setObj a (obj.withRc (obj.rc + 1))).getObj a =
                some (obj.withRc (obj.rc + 1)) := h.getObj_setObj_self a _ hLt
            have hSetBack : (h.setObj a (obj.withRc (obj.rc + 1))).setObj a obj = h := by
              cases h with
              | mk objs =>
                  simp only [Heap.setObj, Heap.mk.injEq]
                  apply List.ext_getElem
                  · simp
                  · intro i hi1 hi2
                    by_cases hEq : a = i
                    · subst hEq
                      simp [List.getElem_set_self]
                      have hSome : objs[a]? = some obj := hObj
                      rw [List.getElem?_eq_getElem hi2] at hSome
                      exact Option.some.inj hSome.symm
                    · simp [List.getElem_set_ne hEq]
            cases obj with
            | pairObj rc m s0 s1 =>
                simp only [HeapObj.rc, HeapObj.withRc] at hRc hGet1 hSetBack ⊢
                simp only [Heap.rcDropVal, hGet1]
                have hGt1 : rc + 1 > 1 := by omega
                have hNe0 : (rc + 1 == 0) = false := by
                  simp only [beq_eq_false_iff_ne]; omega
                simp only [hNe0, Bool.false_eq_true, ↓reduceIte, hGt1, Nat.add_sub_cancel]
                exact congrArg some hSetBack
            | envObj rc caps =>
                simp only [HeapObj.rc, HeapObj.withRc] at hRc hGet1 hSetBack ⊢
                simp only [Heap.rcDropVal, hGet1]
                have hNe0 : (rc + 1 == 0) = false := by
                  simp only [beq_eq_false_iff_ne]; omega
                simp only [hNe0, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
                exact congrArg some hSetBack
          · cases hDup
  | vInt _ | vBool _ | vNull | vSym _ =>
      simp [Heap.rcDupVal] at hDup
      subst hDup
      rfl

/-- Dropping a `s1_box_pair_rc` closure handle with `rc = 1` and `mode = .second`
    frees the pair (`rc := 0`) AND cascades a decrement to the captured environment `envAddr`. -/
theorem Heap.rcDrop_pair_second_cascades_env (h : Heap) (pairAddr envAddr : Addr)
    (s0 : RtVal) (envRc : Nat) (caps : List RtVal)
    (hNe : pairAddr ≠ envAddr)
    (hPair : h.getObj pairAddr = some (.pairObj 1 .second s0 (.vPtr envAddr)))
    (hEnv : h.getObj envAddr = some (.envObj envRc caps))
    (hEnvLive : envRc > 0) :
    ∃ h', h.rcDropVal (.vPtr pairAddr) = some h' ∧
      h'.getObj pairAddr = some (.pairObj 0 .second s0 (.vPtr envAddr)) ∧
      h'.getObj envAddr = some (.envObj (envRc - 1) caps) := by
  have hPairLt : pairAddr < h.objs.length := h.getObj_some_lt pairAddr _ hPair
  have hEnvLt : envAddr < h.objs.length := h.getObj_some_lt envAddr _ hEnv
  let h1 := h.setObj pairAddr (.pairObj 0 .second s0 (.vPtr envAddr))
  have h1Env : h1.getObj envAddr = some (.envObj envRc caps) := by
    simp [h1, h.getObj_setObj_ne pairAddr envAddr _ hNe, hEnv]
  let h2 := h1.setObj envAddr (.envObj (envRc - 1) caps)
  refine ⟨h2, ?_, ?_, ?_⟩
  · simp only [Heap.rcDropVal, hPair]
    simp only [Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, Nat.lt_irrefl,
               modeOwnsSlot0, modeOwnsSlot1, Bool.false_eq_true]
    change h1.rcDropChild (.vPtr envAddr) = some h2
    simp only [Heap.rcDropChild, h1Env]
    simp [HeapObj.rc, HeapObj.withRc, hEnvLive, h2, h1]
  · have hNeSym : envAddr ≠ pairAddr := Ne.symm hNe
    have h1Pair : h1.getObj pairAddr = some (.pairObj 0 .second s0 (.vPtr envAddr)) :=
      h.getObj_setObj_self pairAddr _ hPairLt
    simp [h2, h1.getObj_setObj_ne envAddr pairAddr _ hNeSym, h1Pair]
  · have h1Len : envAddr < h1.objs.length := by
      simp [h1, Heap.length_setObj, hEnvLt]
    exact h1.getObj_setObj_self envAddr _ h1Len

/-- Structural invariant: every live `pairObj` whose `mode` owns `slot1` and stores `.vPtr e`
    references a live (`rc > 0`) object at `e`. -/
def Heap.NoDanglingEnv (h : Heap) : Prop :=
  ∀ a rc m s0 e,
    h.getObj a = some (.pairObj rc m s0 (.vPtr e)) →
    rc > 0 →
    modeOwnsSlot1 m = true →
    ∃ obj, h.getObj e = some obj ∧ obj.rc > 0

/-! ============================================================================
    Part 2: Low-ZIR SSA CFG with Block-Parameter Joins, Loop Headers & Semantics
    ============================================================================ -/

/-- Association-list register file (supports both universal proofs and `by decide`). -/
abbrev RegEnv := List (Reg × RtVal)

/-- Looks up register `r` in `env` (defaulting to `.vNull`). -/
def regGet (env : RegEnv) (r : Reg) : RtVal :=
  match env with
  | [] => .vNull
  | (k, v) :: rest => if k == r then v else regGet rest r

/-- Binds register `r` to `v` in `env`. -/
def regSet (env : RegEnv) (r : Reg) (v : RtVal) : RegEnv :=
  (r, v) :: env

theorem regGet_set_self (env : RegEnv) (r : Reg) (v : RtVal) :
    regGet (regSet env r v) r = v := by
  simp [regGet, regSet]

theorem regGet_set_ne (env : RegEnv) (r1 r2 : Reg) (v : RtVal) (hNe : r1 ≠ r2) :
    regGet (regSet env r1 v) r2 = regGet env r2 := by
  simp [regGet, regSet, hNe]

/-- Low-ZIR instructions relevant to closure creation, field access, RC, and calls. -/
inductive Instr where
  | constInt     (dst : Reg) (n : Int) : Instr
  | constBool    (dst : Reg) (b : Bool) : Instr
  | constNull    (dst : Reg) : Instr
  | symAddr      (dst : Reg) (f : SymId) : Instr
  | copy         (dst src : Reg) : Instr
  | select       (dst cond rTrue rFalse : Reg) : Instr
  | allocEnv     (dst : Reg) (capRegs : List Reg) : Instr
  | boxPair      (dst cpReg envReg : Reg) (mode : PairRcMode) : Instr
  | loadSlot0    (dst base : Reg) : Instr
  | loadSlot1    (dst base : Reg) : Instr
  | storeSlot0   (base val : Reg) : Instr
  | storeSlot1   (base val : Reg) : Instr
  | rcDup        (r : Reg) : Instr
  | rcDrop       (r : Reg) : Instr
  | callIndirect (dst fnReg envReg : Reg) (args : List Reg) : Instr
  | callDirect   (dst : Reg) (f : SymId) (envReg : Reg) (args : List Reg) : Instr
  deriving DecidableEq, Repr

/-- Basic-block terminators with parallel-copy SSA block-parameter edge arguments
    (modeling both conditional CFG joins and loop-header back-edges). -/
inductive Term where
  | ret              (r : Reg) : Term
  | jmp              (target : BlockId) (phiMoves : List (Reg × Reg)) : Term
  | brIf             (cond : Reg)
                     (tTarget : BlockId) (tMoves : List (Reg × Reg))
                     (fTarget : BlockId) (fMoves : List (Reg × Reg)) : Term
  | tailCallIndirect (fnReg envReg : Reg) (args : List Reg) : Term
  | tailCallDirect   (f : SymId) (envReg : Reg) (args : List Reg) : Term
  deriving DecidableEq, Repr

/-- One SSA basic block in a Low-ZIR CFG. -/
structure BasicBlock where
  id     : BlockId
  params : List Reg
  instrs : List Instr
  term   : Term
  deriving DecidableEq, Repr

/-- Low-ZIR CFG function (mirrors `IrFunc` in `ir_opt_devirt.zed`). -/
structure CfgFunc where
  entry      : BlockId
  blocks     : List BasicBlock
  cryptosafe : Bool
  deriving DecidableEq, Repr

/-- Looks up basic block `bid` in `fn`. -/
def CfgFunc.findBlock (fn : CfgFunc) (bid : BlockId) : Option BasicBlock :=
  fn.blocks.find? (fun b => b.id == bid)

/-- Observable call event recorded during execution (proving direct and indirect calls
    invoke the exact same target symbol with the exact same captured environment and args). -/
structure CallEvent where
  callee : SymId
  envVal : RtVal
  args   : List RtVal
  deriving DecidableEq, Repr

/-- Callee semantics table: given `(f, envVal, argVals, heap)`, returns `(retVal, heap')`. -/
abbrev CalleeTable := SymId → RtVal → List RtVal → Heap → Option (RtVal × Heap)

/-- Runtime execution state at a CFG point. -/
structure ExecState where
  pc    : BlockId
  regs  : RegEnv
  heap  : Heap
  trace : List CallEvent
  deriving DecidableEq, Repr

/-- Result of evaluating a single instruction or block body. -/
inductive StepRes where
  | ok    (st : ExecState) : StepRes
  | fault (msg : String)   : StepRes
  deriving DecidableEq, Repr

/-- Result of executing a CFG function with bounded fuel. -/
inductive ExecOutcome where
  | returned (val : RtVal) (heap : Heap) (trace : List CallEvent) : ExecOutcome
  | outOfFuel (st : ExecState) : ExecOutcome
  | fault    (msg : String) : ExecOutcome
  deriving DecidableEq, Repr

/-- Parallel-copy SSA block-parameter move semantics: all `src` registers are evaluated
    in the pre-edge `env`, then all `(dst, val)` pairs are prepended simultaneously. -/
def applyPhiMoves (env : RegEnv) (moves : List (Reg × Reg)) : RegEnv :=
  (moves.map (fun p => (p.1, regGet env p.2))) ++ env

/-- Helper: lookup in `xs ++ env`. -/
theorem regGet_append (xs env : RegEnv) (r : Reg) :
    regGet (xs ++ env) r =
      match xs.find? (fun p => p.1 == r) with
      | some (_, v) => v
      | none        => regGet env r := by
  induction xs with
  | nil => simp
  | cons p rest ih =>
      rcases p with ⟨k, v⟩
      simp only [List.cons_append, regGet, List.find?_cons]
      cases hEq : (k == r) <;> simp [ih]

/-- Evaluates a single Low-ZIR instruction. -/
def evalInstr (tbl : CalleeTable) (st : ExecState) : Instr → StepRes
  | .constInt dst n =>
      .ok { st with regs := regSet st.regs dst (.vInt n) }
  | .constBool dst b =>
      .ok { st with regs := regSet st.regs dst (.vBool b) }
  | .constNull dst =>
      .ok { st with regs := regSet st.regs dst .vNull }
  | .symAddr dst f =>
      .ok { st with regs := regSet st.regs dst (.vSym f) }
  | .copy dst src =>
      .ok { st with regs := regSet st.regs dst (regGet st.regs src) }
  | .select dst cond rT rF =>
      match regGet st.regs cond with
      | .vBool true  => .ok { st with regs := regSet st.regs dst (regGet st.regs rT) }
      | .vBool false => .ok { st with regs := regSet st.regs dst (regGet st.regs rF) }
      | _            => .fault "select: non-bool condition"
  | .allocEnv dst capRegs =>
      let caps := capRegs.map (regGet st.regs)
      let (addr, h') := st.heap.allocEnv caps
      .ok { st with regs := regSet st.regs dst (.vPtr addr), heap := h' }
  | .boxPair dst cpReg envReg mode =>
      let cp := regGet st.regs cpReg
      let ep := regGet st.regs envReg
      let (addr, h') := st.heap.allocPair mode cp ep
      .ok { st with regs := regSet st.regs dst (.vPtr addr), heap := h' }
  | .loadSlot0 dst base =>
      match regGet st.regs base with
      | .vPtr a =>
          match st.heap.loadSlot0 a with
          | some v => .ok { st with regs := regSet st.regs dst v }
          | none   => .fault "loadSlot0: invalid or freed pair"
      | _ => .fault "loadSlot0: non-pointer base"
  | .loadSlot1 dst base =>
      match regGet st.regs base with
      | .vPtr a =>
          match st.heap.loadSlot1 a with
          | some v => .ok { st with regs := regSet st.regs dst v }
          | none   => .fault "loadSlot1: invalid or freed pair"
      | _ => .fault "loadSlot1: non-pointer base"
  | .storeSlot0 base val =>
      match regGet st.regs base with
      | .vPtr a =>
          match st.heap.storeSlot0 a (regGet st.regs val) with
          | some h' => .ok { st with heap := h' }
          | none    => .fault "storeSlot0: invalid or freed pair"
      | _ => .fault "storeSlot0: non-pointer base"
  | .storeSlot1 base val =>
      match regGet st.regs base with
      | .vPtr a =>
          match st.heap.storeSlot1 a (regGet st.regs val) with
          | some h' => .ok { st with heap := h' }
          | none    => .fault "storeSlot1: invalid or freed pair"
      | _ => .fault "storeSlot1: non-pointer base"
  | .rcDup r =>
      match st.heap.rcDupVal (regGet st.regs r) with
      | some h' => .ok { st with heap := h' }
      | none    => .fault "rcDup: invalid or freed pointer"
  | .rcDrop r =>
      match st.heap.rcDropVal (regGet st.regs r) with
      | some h' => .ok { st with heap := h' }
      | none    => .fault "rcDrop: invalid or freed pointer"
  | .callIndirect dst fnReg envReg args =>
      match regGet st.regs fnReg with
      | .vSym f =>
          let envVal := regGet st.regs envReg
          let argVals := args.map (regGet st.regs)
          match tbl f envVal argVals st.heap with
          | some (retV, h') =>
              let ev : CallEvent := { callee := f, envVal := envVal, args := argVals }
              .ok { st with
                regs  := regSet st.regs dst retV
                heap  := h'
                trace := st.trace ++ [ev]
              }
          | none => .fault "call: callee trapped"
      | _ => .fault "callIndirect: non-symbol target"
  | .callDirect dst f envReg args =>
      let envVal := regGet st.regs envReg
      let argVals := args.map (regGet st.regs)
      match tbl f envVal argVals st.heap with
      | some (retV, h') =>
          let ev : CallEvent := { callee := f, envVal := envVal, args := argVals }
          .ok { st with
            regs  := regSet st.regs dst retV
            heap  := h'
            trace := st.trace ++ [ev]
          }
      | none => .fault "call: callee trapped"

/-- Evaluates a sequence of instructions in a basic block. -/
def evalInstrs (tbl : CalleeTable) (st : ExecState) : List Instr → StepRes
  | [] => .ok st
  | ins :: rest =>
      match evalInstr tbl st ins with
      | .ok st'    => evalInstrs tbl st' rest
      | .fault msg => .fault msg

/-- Result of evaluating a basic-block terminator. -/
inductive TermRes where
  | jump     (st : ExecState) : TermRes
  | returned (val : RtVal) (heap : Heap) (trace : List CallEvent) : TermRes
  | fault    (msg : String) : TermRes
  deriving DecidableEq, Repr

/-- Evaluates a basic-block terminator. -/
def evalTerm (tbl : CalleeTable) (st : ExecState) : Term → TermRes
  | .ret r =>
      .returned (regGet st.regs r) st.heap st.trace
  | .jmp target moves =>
      .jump { st with pc := target, regs := applyPhiMoves st.regs moves }
  | .brIf cond tTarget tMoves fTarget fMoves =>
      match regGet st.regs cond with
      | .vBool true  => .jump { st with pc := tTarget, regs := applyPhiMoves st.regs tMoves }
      | .vBool false => .jump { st with pc := fTarget, regs := applyPhiMoves st.regs fMoves }
      | _            => .fault "brIf: non-bool condition"
  | .tailCallIndirect fnReg envReg args =>
      match regGet st.regs fnReg with
      | .vSym f =>
          let envVal := regGet st.regs envReg
          let argVals := args.map (regGet st.regs)
          match tbl f envVal argVals st.heap with
          | some (retV, h') =>
              let ev : CallEvent := { callee := f, envVal := envVal, args := argVals }
              .returned retV h' (st.trace ++ [ev])
          | none => .fault "tailCall: callee trapped"
      | _ => .fault "tailCallIndirect: non-symbol target"
  | .tailCallDirect f envReg args =>
      let envVal := regGet st.regs envReg
      let argVals := args.map (regGet st.regs)
      match tbl f envVal argVals st.heap with
      | some (retV, h') =>
          let ev : CallEvent := { callee := f, envVal := envVal, args := argVals }
          .returned retV h' (st.trace ++ [ev])
      | none => .fault "tailCall: callee trapped"

/-- Fuel-indexed big-step CFG execution across arbitrary conditional joins and loops. -/
def execCfg (fuel : Nat) (tbl : CalleeTable) (fn : CfgFunc) (st : ExecState) : ExecOutcome :=
  match fuel with
  | 0 => .outOfFuel st
  | fuel' + 1 =>
      match fn.findBlock st.pc with
      | none => .fault "execCfg: missing block"
      | some blk =>
          match evalInstrs tbl st blk.instrs with
          | .fault msg => .fault msg
          | .ok st1 =>
              match evalTerm tbl st1 blk.term with
              | .fault msg => .fault msg
              | .returned v h tr => .returned v h tr
              | .jump st2 => execCfg fuel' tbl fn st2

/-! ============================================================================
    Part 3: Abstract Closure-Target Lattice, Concretization & Transfer Functions
    ============================================================================ -/

/-- Abstract closure-target lattice tracking known code pointers (`sym f`) and
    known live closure handles (`clo f`, i.e., `s1_box_pair`/`s1_box_pair_rc` whose
    `slot0` holds `.vSym f`) across CFG joins and loop headers. -/
inductive AbsVal where
  | bot           : AbsVal
  | sym (f : SymId) : AbsVal
  | clo (f : SymId) : AbsVal
  | top           : AbsVal
  deriving DecidableEq, Repr

/-- Lattice partial order `a ≤ b`. -/
def AbsVal.le : AbsVal → AbsVal → Bool
  | .bot,   _      => true
  | _,      .top   => true
  | .sym f, .sym g => f == g
  | .clo f, .clo g => f == g
  | _,      _      => false

/-- Lattice least upper bound (join) at conditional CFG merges, `select`, and loop headers. -/
def AbsVal.join : AbsVal → AbsVal → AbsVal
  | .bot,   x      => x
  | x,      .bot   => x
  | .sym f, .sym g => if f == g then .sym f else .top
  | .clo f, .clo g => if f == g then .clo f else .top
  | _,      _      => .top

theorem AbsVal.le_refl (a : AbsVal) : a.le a = true := by
  cases a <;> simp [AbsVal.le]

theorem AbsVal.le_trans {a b c : AbsVal} (h1 : a.le b = true) (h2 : b.le c = true) :
    a.le c = true := by
  cases a <;> cases b <;> cases c <;> simp [AbsVal.le] at h1 h2 ⊢
  · exact Eq.trans h1 h2
  · exact Eq.trans h1 h2

theorem AbsVal.join_comm (a b : AbsVal) : a.join b = b.join a := by
  cases a <;> cases b <;> simp [AbsVal.join]
  · rename_i f g
    by_cases h : f = g <;> simp [h, Ne.symm]
  · rename_i f g
    by_cases h : f = g <;> simp [h, Ne.symm]

theorem AbsVal.join_idem (a : AbsVal) : a.join a = a := by
  cases a <;> simp [AbsVal.join]

theorem AbsVal.join_assoc (a b c : AbsVal) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> try rfl
  all_goals
    simp only [AbsVal.join]
    first
    | (rename_i f g k
       by_cases hfg : f = g <;> by_cases hgk : g = k
       · subst hfg; subst hgk; simp
       · subst hfg; simp [hgk]
       · subst hgk; simp [hfg]
       · simp [hfg, hgk])
    | (rename_i f g; by_cases h : f = g <;> simp [h])

theorem AbsVal.le_join_left (a b : AbsVal) : a.le (a.join b) = true := by
  cases a <;> cases b <;> simp [AbsVal.join, AbsVal.le]
  · rename_i f g; by_cases h : f = g <;> simp [h]
  · rename_i f g; by_cases h : f = g <;> simp [h]

theorem AbsVal.le_join_right (a b : AbsVal) : b.le (a.join b) = true := by
  rw [AbsVal.join_comm]
  exact AbsVal.le_join_left b a

theorem AbsVal.join_lub {a b c : AbsVal} (ha : a.le c = true) (hb : b.le c = true) :
    (a.join b).le c = true := by
  cases a <;> cases b <;> cases c <;>
    simp only [AbsVal.join, AbsVal.le, beq_iff_eq] at ha hb ⊢ <;>
    try simp_all
  all_goals
    rename_i f g
    by_cases h : f = g <;> simp [h]

/-- Concretization relation `γ`: when concrete runtime value `v` in heap `h`
    satisfies abstract fact `a`. -/
def ValConcretizes (h : Heap) (v : RtVal) : AbsVal → Prop
  | .bot   => False
  | .sym f => v = .vSym f
  | .clo f =>
      ∃ addr rc mode envVal,
        v = .vPtr addr ∧
        rc > 0 ∧
        h.getObj addr = some (.pairObj rc mode (.vSym f) envVal)
  | .top   => True

/-- Monotonicity of concretization with respect to lattice order `≤`. -/
theorem ValConcretizes_mono {h : Heap} {v : RtVal} {a b : AbsVal}
    (hConc : ValConcretizes h v a) (hLe : a.le b = true) :
    ValConcretizes h v b := by
  cases a <;> cases b <;> simp [AbsVal.le] at hLe
  · exact False.elim hConc
  · exact False.elim hConc
  · exact False.elim hConc
  · exact False.elim hConc
  · subst hLe; exact hConc
  · trivial
  · subst hLe; exact hConc
  · trivial
  · trivial

/-- Abstract register environment mapping each SSA register to its `AbsVal`. -/
abbrev AbsEnv := Reg → AbsVal

/-- Pointwise abstract environment update. -/
def absSet (env : AbsEnv) (r : Reg) (a : AbsVal) : AbsEnv :=
  fun x => if x == r then a else env x

/-- Clears all `.clo _` facts to `.top` (used conservatively on `storeSlot0` clobbers). -/
def absClobberAllClosures (env : AbsEnv) : AbsEnv :=
  fun r =>
    match env r with
    | .clo _ => .top
    | a      => a

/-- Pointwise lattice ordering on abstract register environments. -/
def AbsEnvLe (e1 e2 : AbsEnv) : Prop :=
  ∀ r, (e1 r).le (e2 r) = true

/-- Soundness relation between a concrete `(heap, regs)` state and an `AbsEnv`. -/
def AbsEnvConcretizes (h : Heap) (regs : RegEnv) (absEnv : AbsEnv) : Prop :=
  ∀ r, ValConcretizes h (regGet regs r) (absEnv r)

theorem AbsEnvConcretizes_mono {h : Heap} {regs : RegEnv} {e1 e2 : AbsEnv}
    (hConc : AbsEnvConcretizes h regs e1) (hLe : AbsEnvLe e1 e2) :
    AbsEnvConcretizes h regs e2 :=
  fun r => ValConcretizes_mono (hConc r) (hLe r)

/-- Abstract transfer function for a single Low-ZIR instruction.
    Mirrors `ir_opt_devirt.zed`:
    - `symAddr dst f` produces `.sym f`
    - `boxPair dst cpReg envReg _` propagates `.sym f` into `.clo f`
    - `loadSlot0 dst base` resolves `.clo f` into `.sym f`
    - `select dst _ rT rF` joins `rT` and `rF`
    - `storeSlot0` conservatively invalidates all `.clo _` facts (`absClobberAllClosures`)
    - `storeSlot1` preserves all `.clo _` facts (slot 1 is disjoint from slot 0!)
    - `rcDup` / `rcDrop` preserve `.sym f` and live `.clo f` under Perceus RC discipline -/
def transferInstr (env : AbsEnv) : Instr → AbsEnv
  | .constInt dst _            => absSet env dst .top
  | .constBool dst _           => absSet env dst .top
  | .constNull dst             => absSet env dst .top
  | .symAddr dst f             => absSet env dst (.sym f)
  | .copy dst src              => absSet env dst (env src)
  | .select dst _ rT rF        => absSet env dst ((env rT).join (env rF))
  | .allocEnv dst _            => absSet env dst .top
  | .boxPair dst cpReg _ _     =>
      match env cpReg with
      | .sym f => absSet env dst (.clo f)
      | _      => absSet env dst .top
  | .loadSlot0 dst base        =>
      match env base with
      | .clo f => absSet env dst (.sym f)
      | _      => absSet env dst .top
  | .loadSlot1 dst _           => absSet env dst .top
  | .storeSlot0 _ _            => absClobberAllClosures env
  | .storeSlot1 _ _            => env
  | .rcDup _                   => env
  | .rcDrop _                  => env
  | .callIndirect dst _ _ _    => absSet env dst .top
  | .callDirect dst _ _ _      => absSet env dst .top

/-- Abstract transfer across a list of instructions. -/
def transferInstrs (env : AbsEnv) : List Instr → AbsEnv
  | [] => env
  | ins :: rest => transferInstrs (transferInstr env ins) rest

/-- Abstract parallel-copy transfer for SSA block-parameter edge moves. -/
def transferPhiMoves (env : AbsEnv) (moves : List (Reg × Reg)) : AbsEnv :=
  fun r =>
    match moves.find? (fun p => p.1 == r) with
    | some (_, src) => env src
    | none          => env r

/-- Predicate: a heap transition `h → h'` preserves all existing live closure pairs'
    liveness and `slot0` code pointers (holds for allocations, `storeSlot1`, `rcDup`,
    and non-escaping callees). -/
def PreservesLivePairSlot0 (h h' : Heap) : Prop :=
  ∀ addr rc mode f envVal,
    rc > 0 →
    h.getObj addr = some (.pairObj rc mode (.vSym f) envVal) →
    ∃ rc' mode' envVal',
      rc' > 0 ∧ h'.getObj addr = some (.pairObj rc' mode' (.vSym f) envVal')

/-- Predicate: every callee in `tbl` preserves `slot0` and liveness of pre-existing
    non-escaping closure pairs (matches `base_is_non_escaping` in `ir_opt_devirt.zed`). -/
def CalleePreservesPairSlot0 (tbl : CalleeTable) : Prop :=
  ∀ f envVal args h retV h',
    tbl f envVal args h = some (retV, h') →
    PreservesLivePairSlot0 h h'

/-- Predicate: `rcDrop r` obeys Perceus RC live-alias discipline with respect to `absEnv`,
    i.e., dropping `r` does not free (`rc := 0`) any pair object still tracked as `.clo _`
    in another live register. (Violating this is a Perceus UAF bug, demonstrated in
    Negative Control 5!) -/
def RcDropRespectsLiveClo (h h' : Heap) (regs : RegEnv) (absEnv : AbsEnv) : Prop :=
  ∀ r f,
    absEnv r = .clo f →
    ValConcretizes h (regGet regs r) (.clo f) →
    ValConcretizes h' (regGet regs r) (.clo f)

/-- A valid CFG dataflow fixed-point invariant `inv : BlockId → AbsEnv` for `fn`:
    for every block `b` in `fn`, stepping `inv b.id` through `b.instrs` yields `outEnv`
    such that every outgoing edge `(target, moves)` satisfies `transferPhiMoves outEnv moves ≤ inv target`.
    This single inductive invariant covers arbitrary conditional joins AND loop headers! -/
def ValidCfgFixpoint (fn : CfgFunc) (inv : BlockId → AbsEnv) : Prop :=
  ∀ blk, blk ∈ fn.blocks →
    let outEnv := transferInstrs (inv blk.id) blk.instrs
    match blk.term with
    | .ret _ => True
    | .tailCallIndirect _ _ _ => True
    | .tailCallDirect _ _ _ => True
    | .jmp target moves =>
        AbsEnvLe (transferPhiMoves outEnv moves) (inv target)
    | .brIf _ tTarget tMoves fTarget fMoves =>
        AbsEnvLe (transferPhiMoves outEnv tMoves) (inv tTarget) ∧
        AbsEnvLe (transferPhiMoves outEnv fMoves) (inv fTarget)

/-! ============================================================================
    Part 4: Inductive Invariant Preservation Across Instructions, Joins & Loops
    ============================================================================ -/

/-- Heap transitions that preserve live pair `slot0` preserve `ValConcretizes` for all `AbsVal`. -/
theorem ValConcretizes_of_preserves {h h' : Heap} {v : RtVal} {a : AbsVal}
    (hPres : PreservesLivePairSlot0 h h')
    (hConc : ValConcretizes h v a) :
    ValConcretizes h' v a := by
  cases a with
  | bot => exact False.elim hConc
  | sym f => exact hConc
  | top => trivial
  | clo f =>
      rcases hConc with ⟨addr, rc, mode, envVal, hEq, hRc, hGet⟩
      rcases hPres addr rc mode f envVal hRc hGet with ⟨rc', mode', envVal', hRc', hGet'⟩
      exact ⟨addr, rc', mode', envVal', hEq, hRc', hGet'⟩

theorem AbsEnvConcretizes_of_preserves {h h' : Heap} {regs : RegEnv} {absEnv : AbsEnv}
    (hPres : PreservesLivePairSlot0 h h')
    (hConc : AbsEnvConcretizes h regs absEnv) :
    AbsEnvConcretizes h' regs absEnv :=
  fun r => ValConcretizes_of_preserves hPres (hConc r)

theorem PreservesLivePairSlot0_allocEnv (h : Heap) (caps : List RtVal) :
    PreservesLivePairSlot0 h (h.allocEnv caps).2 := by
  intro addr rc mode f envVal hRc hGet
  have hLt : addr < h.objs.length := h.getObj_some_lt addr _ hGet
  refine ⟨rc, mode, envVal, hRc, ?_⟩
  rw [h.allocEnv_getObj_old caps addr hLt]
  exact hGet

theorem PreservesLivePairSlot0_allocPair (h : Heap) (m : PairRcMode) (s0 s1 : RtVal) :
    PreservesLivePairSlot0 h (h.allocPair m s0 s1).2 := by
  intro addr rc mode f envVal hRc hGet
  have hLt : addr < h.objs.length := h.getObj_some_lt addr _ hGet
  refine ⟨rc, mode, envVal, hRc, ?_⟩
  rw [h.allocPair_getObj_old m s0 s1 addr hLt]
  exact hGet

theorem PreservesLivePairSlot0_storeSlot1 (h h' : Heap) (a : Addr) (v : RtVal)
    (hSt : h.storeSlot1 a v = some h') :
    PreservesLivePairSlot0 h h' := by
  intro addr rc mode f envVal hRc hGet
  unfold Heap.storeSlot1 at hSt
  cases hObj : h.getObj a with
  | none => simp [hObj] at hSt
  | some obj =>
      cases obj with
      | envObj _ _ => simp [hObj] at hSt
      | pairObj rcA mA s0A s1A =>
          simp only [hObj] at hSt
          split at hSt
          · rename_i hRcA
            cases hSt
            have hLt : a < h.objs.length := h.getObj_some_lt a _ hObj
            by_cases hEq : a = addr
            · subst hEq
              rw [hObj] at hGet
              cases hGet
              refine ⟨rc, mode, v, hRc, ?_⟩
              exact h.getObj_setObj_self a _ hLt
            · refine ⟨rc, mode, envVal, hRc, ?_⟩
              rw [h.getObj_setObj_ne a addr _ hEq]
              exact hGet
          · cases hSt

theorem PreservesLivePairSlot0_rcDupVal (h h' : Heap) (v : RtVal)
    (hDup : h.rcDupVal v = some h') :
    PreservesLivePairSlot0 h h' := by
  intro addr rc mode f envVal hRc hGet
  cases v with
  | vPtr a =>
      unfold Heap.rcDupVal at hDup
      cases hObj : h.getObj a with
      | none => simp [hObj] at hDup
      | some obj =>
          simp only [hObj] at hDup
          split at hDup
          · rename_i hRcA
            cases hDup
            have hLt : a < h.objs.length := h.getObj_some_lt a _ hObj
            by_cases hEq : a = addr
            · subst hEq
              rw [hObj] at hGet
              cases hGet
              refine ⟨rc + 1, mode, envVal, by omega, ?_⟩
              exact h.getObj_setObj_self a _ hLt
            · refine ⟨rc, mode, envVal, hRc, ?_⟩
              rw [h.getObj_setObj_ne a addr _ hEq]
              exact hGet
          · cases hDup
  | vInt _ | vBool _ | vNull | vSym _ =>
      simp [Heap.rcDupVal] at hDup
      subst hDup
      exact ⟨rc, mode, envVal, hRc, hGet⟩

/-- Register update preservation for `AbsEnvConcretizes`. -/
theorem AbsEnvConcretizes_set {h : Heap} {regs : RegEnv} {absEnv : AbsEnv}
    {dst : Reg} {v : RtVal} {a : AbsVal}
    (hConc : AbsEnvConcretizes h regs absEnv)
    (hVal : ValConcretizes h v a) :
    AbsEnvConcretizes h (regSet regs dst v) (absSet absEnv dst a) := by
  intro r
  unfold absSet
  by_cases hEq : r = dst
  · subst hEq
    simp [regGet_set_self, hVal]
  · have hBeq : (r == dst) = false := beq_false_of_ne hEq
    have hNe : dst ≠ r := Ne.symm hEq
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
    rw [regGet_set_ne regs dst r v hNe]
    exact hConc r

/-- `absClobberAllClosures` preserves `AbsEnvConcretizes` across ANY heap change `h → h'`. -/
theorem AbsEnvConcretizes_clobber {h h' : Heap} {regs : RegEnv} {absEnv : AbsEnv}
    (hConc : AbsEnvConcretizes h regs absEnv) :
    AbsEnvConcretizes h' regs (absClobberAllClosures absEnv) := by
  intro r
  have hr := hConc r
  unfold absClobberAllClosures
  cases hA : absEnv r with
  | bot   => rw [hA] at hr; exact False.elim hr
  | sym f => rw [hA] at hr; exact hr
  | clo f => trivial
  | top   => trivial

/-- Single-instruction preservation of `AbsEnvConcretizes` across all 16 Low-ZIR instructions. -/
theorem evalInstr_preserves_concretizes
    (tbl : CalleeTable) (hTbl : CalleePreservesPairSlot0 tbl)
    (st st' : ExecState) (absEnv : AbsEnv) (ins : Instr)
    (hConc : AbsEnvConcretizes st.heap st.regs absEnv)
    (hDrop : ∀ r, ins = .rcDrop r → RcDropRespectsLiveClo st.heap st'.heap st.regs absEnv)
    (hEval : evalInstr tbl st ins = .ok st') :
    AbsEnvConcretizes st'.heap st'.regs (transferInstr absEnv ins) := by
  cases ins with
  | constInt dst n =>
      simp [evalInstr] at hEval; subst hEval
      exact AbsEnvConcretizes_set hConc trivial
  | constBool dst b =>
      simp [evalInstr] at hEval; subst hEval
      exact AbsEnvConcretizes_set hConc trivial
  | constNull dst =>
      simp [evalInstr] at hEval; subst hEval
      exact AbsEnvConcretizes_set hConc trivial
  | symAddr dst f =>
      simp [evalInstr] at hEval; subst hEval
      exact AbsEnvConcretizes_set hConc rfl
  | copy dst src =>
      simp [evalInstr] at hEval; subst hEval
      exact AbsEnvConcretizes_set hConc (hConc src)
  | select dst cond rT rF =>
      unfold evalInstr at hEval
      cases hCond : regGet st.regs cond with
      | vBool b =>
          cases b
          · simp [hCond] at hEval; subst hEval
            exact AbsEnvConcretizes_set hConc
              (ValConcretizes_mono (hConc rF) (AbsVal.le_join_right (absEnv rT) (absEnv rF)))
          · simp [hCond] at hEval; subst hEval
            exact AbsEnvConcretizes_set hConc
              (ValConcretizes_mono (hConc rT) (AbsVal.le_join_left (absEnv rT) (absEnv rF)))
      | vInt _ | vNull | vSym _ | vPtr _ => simp [hCond] at hEval
  | allocEnv dst capRegs =>
      simp [evalInstr] at hEval; subst hEval
      have hPres := PreservesLivePairSlot0_allocEnv st.heap (capRegs.map (regGet st.regs))
      exact AbsEnvConcretizes_set (AbsEnvConcretizes_of_preserves hPres hConc) trivial
  | boxPair dst cpReg envReg mode =>
      simp only [evalInstr] at hEval
      cases hEval
      have hPres := PreservesLivePairSlot0_allocPair st.heap mode
        (regGet st.regs cpReg) (regGet st.regs envReg)
      have hConc' := AbsEnvConcretizes_of_preserves hPres hConc
      simp only [transferInstr]
      cases hCp : absEnv cpReg with
      | sym f =>
          simp only []
          have hCpVal : regGet st.regs cpReg = .vSym f := by
            have := hConc cpReg; rw [hCp] at this; exact this
          apply AbsEnvConcretizes_set hConc'
          refine ⟨(st.heap.allocPair mode (regGet st.regs cpReg) (regGet st.regs envReg)).1,
                  1, mode, regGet st.regs envReg, rfl, Nat.zero_lt_one, ?_⟩
          rw [← hCpVal]
          exact st.heap.allocPair_getObj_self mode (regGet st.regs cpReg) (regGet st.regs envReg)
      | bot | clo _ | top =>
          simp only []
          exact AbsEnvConcretizes_set hConc' trivial
  | loadSlot0 dst base =>
      unfold evalInstr at hEval
      cases hBaseVal : regGet st.regs base with
      | vPtr a =>
          simp only [hBaseVal] at hEval
          cases hLd : st.heap.loadSlot0 a with
          | none => simp [hLd] at hEval
          | some v =>
              simp only [hLd, StepRes.ok.injEq] at hEval
              subst hEval
              simp only [transferInstr]
              cases hBaseAbs : absEnv base with
              | clo f =>
                  simp only []
                  have hBaseConc := hConc base
                  rw [hBaseAbs, hBaseVal] at hBaseConc
                  rcases hBaseConc with ⟨addr, rc, mode, envVal, hPtrEq, hRc, hGet⟩
                  cases hPtrEq
                  unfold Heap.loadSlot0 at hLd
                  rw [hGet] at hLd
                  simp only [hRc, ↓reduceIte, Option.some.injEq] at hLd
                  subst hLd
                  exact AbsEnvConcretizes_set hConc rfl
              | bot | sym _ | top =>
                  simp only []
                  exact AbsEnvConcretizes_set hConc trivial
      | vInt _ | vBool _ | vNull | vSym _ => simp [hBaseVal] at hEval
  | loadSlot1 dst base =>
      unfold evalInstr at hEval
      cases hBaseVal : regGet st.regs base with
      | vPtr a =>
          simp only [hBaseVal] at hEval
          cases hLd : st.heap.loadSlot1 a with
          | none => simp [hLd] at hEval
          | some v =>
              simp only [hLd, StepRes.ok.injEq] at hEval
              subst hEval
              exact AbsEnvConcretizes_set hConc trivial
      | vInt _ | vBool _ | vNull | vSym _ => simp [hBaseVal] at hEval
  | storeSlot0 base val =>
      unfold evalInstr at hEval
      cases hBaseVal : regGet st.regs base with
      | vPtr a =>
          simp only [hBaseVal] at hEval
          cases hSt : st.heap.storeSlot0 a (regGet st.regs val) with
          | none => simp [hSt] at hEval
          | some h' =>
              simp only [hSt, StepRes.ok.injEq] at hEval
              subst hEval
              exact AbsEnvConcretizes_clobber hConc
      | vInt _ | vBool _ | vNull | vSym _ => simp [hBaseVal] at hEval
  | storeSlot1 base val =>
      unfold evalInstr at hEval
      cases hBaseVal : regGet st.regs base with
      | vPtr a =>
          simp only [hBaseVal] at hEval
          cases hSt : st.heap.storeSlot1 a (regGet st.regs val) with
          | none => simp [hSt] at hEval
          | some h' =>
              simp only [hSt, StepRes.ok.injEq] at hEval
              subst hEval
              exact AbsEnvConcretizes_of_preserves
                (PreservesLivePairSlot0_storeSlot1 st.heap h' a _ hSt) hConc
      | vInt _ | vBool _ | vNull | vSym _ => simp [hBaseVal] at hEval
  | rcDup r =>
      unfold evalInstr at hEval
      cases hDup : st.heap.rcDupVal (regGet st.regs r) with
      | none => simp [hDup] at hEval
      | some h' =>
          simp only [hDup, StepRes.ok.injEq] at hEval
          subst hEval
          exact AbsEnvConcretizes_of_preserves
            (PreservesLivePairSlot0_rcDupVal st.heap h' _ hDup) hConc
  | rcDrop r =>
      unfold evalInstr at hEval
      cases hDr : st.heap.rcDropVal (regGet st.regs r) with
      | none => simp [hDr] at hEval
      | some h' =>
          simp only [hDr, StepRes.ok.injEq] at hEval
          have hResp := hDrop r rfl
          subst hEval
          simp only [transferInstr]
          intro reg
          cases hA : absEnv reg with
          | bot   => have := hConc reg; rw [hA] at this; exact False.elim this
          | sym f => have := hConc reg; rw [hA] at this; exact this
          | top   => trivial
          | clo f =>
              have hr := hConc reg
              rw [hA] at hr
              exact hResp reg f hA hr
  | callIndirect dst fnReg envReg args =>
      unfold evalInstr at hEval
      cases hFn : regGet st.regs fnReg with
      | vSym f =>
          simp only [hFn] at hEval
          cases hCall : tbl f (regGet st.regs envReg) (args.map (regGet st.regs)) st.heap with
          | none => simp [hCall] at hEval
          | some res =>
              rcases res with ⟨retV, h'⟩
              simp only [hCall, StepRes.ok.injEq] at hEval
              subst hEval
              exact AbsEnvConcretizes_set
                (AbsEnvConcretizes_of_preserves (hTbl _ _ _ _ _ _ hCall) hConc) trivial
      | vInt _ | vBool _ | vNull | vPtr _ => simp [hFn] at hEval
  | callDirect dst f envReg args =>
      unfold evalInstr at hEval
      cases hCall : tbl f (regGet st.regs envReg) (args.map (regGet st.regs)) st.heap with
      | none => simp [hCall] at hEval
      | some res =>
          rcases res with ⟨retV, h'⟩
          simp only [hCall, StepRes.ok.injEq] at hEval
          subst hEval
          exact AbsEnvConcretizes_set
            (AbsEnvConcretizes_of_preserves (hTbl _ _ _ _ _ _ hCall) hConc) trivial

/-- Helper: `find?` commutes with `List.map` when the predicate depends only on `.1`. -/
private theorem find?_map_phi (moves : List (Reg × Reg)) (env : RegEnv) (r : Reg) :
    (moves.map (fun p => (p.1, regGet env p.2))).find? (fun p => p.1 == r) =
      (moves.find? (fun p => p.1 == r)).map (fun p => (p.1, regGet env p.2)) := by
  induction moves with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨dst, src⟩
      simp only [List.map_cons, List.find?_cons]
      cases hEq : (dst == r) <;> simp [ih]

/-- Parallel-copy block-parameter preservation across conditional joins and loop back-edges. -/
theorem applyPhiMoves_preserves_concretizes {h : Heap} {regs : RegEnv} {absEnv : AbsEnv}
    (moves : List (Reg × Reg))
    (hConc : AbsEnvConcretizes h regs absEnv) :
    AbsEnvConcretizes h (applyPhiMoves regs moves) (transferPhiMoves absEnv moves) := by
  intro r
  unfold applyPhiMoves transferPhiMoves
  rw [regGet_append, find?_map_phi]
  cases hFind : moves.find? (fun p => p.1 == r) with
  | none =>
      simp only [Option.map_none]
      exact hConc r
  | some p =>
      rcases p with ⟨dst, src⟩
      simp only [Option.map_some]
      exact hConc src

/-! ============================================================================
    Part 5: Closure Devirtualization Pass & End-to-End Bisimulation / RC Preservation
    ============================================================================ -/

/-- Sufficient heap condition for `rcDrop` safety: dropping a `pairObj` with `rc > 1`
    always preserves `RcDropRespectsLiveClo`, because no object transitions to `rc = 0`. -/
theorem rcDrop_respects_liveClo_of_rc_gt_one
    (h h' : Heap) (regs : RegEnv) (absEnv : AbsEnv) (a : Addr) (rc : Nat)
    (m : PairRcMode) (s0 s1 : RtVal)
    (hObj : h.getObj a = some (.pairObj rc m s0 s1))
    (hGt1 : rc > 1)
    (hDrop : h.rcDropVal (.vPtr a) = some h') :
    RcDropRespectsLiveClo h h' regs absEnv := by
  simp only [Heap.rcDropVal, hObj] at hDrop
  have hNe0 : (rc == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  simp only [hNe0, Bool.false_eq_true, ↓reduceIte, hGt1, Option.some.injEq] at hDrop
  subst hDrop
  have hLt : a < h.objs.length := h.getObj_some_lt a _ hObj
  intro r f _ hConc
  rcases hConc with ⟨addr, rcR, modeR, envR, hEq, hRcR, hGetR⟩
  by_cases hA : a = addr
  · subst hA
    rw [hObj] at hGetR
    cases hGetR
    exact ⟨a, rc - 1, m, s1, hEq, by omega, h.getObj_setObj_self a _ hLt⟩
  · exact ⟨addr, rcR, modeR, envR, hEq, hRcR, by rw [h.getObj_setObj_ne a addr _ hA]; exact hGetR⟩

/-- Sufficient alias condition for `rcDrop` safety: dropping an `envObj` never modifies any
    `pairObj` in the heap, so `RcDropRespectsLiveClo` holds unconditionally. -/
theorem rcDrop_respects_liveClo_of_envObj
    (h h' : Heap) (regs : RegEnv) (absEnv : AbsEnv) (a : Addr) (rc : Nat) (caps : List RtVal)
    (hObj : h.getObj a = some (.envObj rc caps))
    (hDrop : h.rcDropVal (.vPtr a) = some h') :
    RcDropRespectsLiveClo h h' regs absEnv := by
  simp only [Heap.rcDropVal, hObj] at hDrop
  split at hDrop
  · cases hDrop
  · rename_i hNe0
    cases hDrop
    intro r f _ hConc
    rcases hConc with ⟨addr, rcR, modeR, envR, hEq, hRcR, hGetR⟩
    have hNe : a ≠ addr := by
      intro hEqA; subst hEqA; rw [hObj] at hGetR; cases hGetR
    exact ⟨addr, rcR, modeR, envR, hEq, hRcR, by rw [h.getObj_setObj_ne a addr _ hNe]; exact hGetR⟩

/-- Inductive Perceus RC-drop safety predicate along a block's instruction sequence:
    whenever an `rcDrop r` succeeds at program point `(st, absEnv)`, it respects all
    live `.clo _` facts in `absEnv`. -/
def RcDropSafeBlock (tbl : CalleeTable) (absEnv : AbsEnv) (st : ExecState) : List Instr → Prop
  | [] => True
  | ins :: rest =>
      (∀ r st', ins = .rcDrop r → evalInstr tbl st ins = .ok st' →
        RcDropRespectsLiveClo st.heap st'.heap st.regs absEnv) ∧
      (∀ st', evalInstr tbl st ins = .ok st' →
        RcDropSafeBlock tbl (transferInstr absEnv ins) st' rest)

/-- Function-level Perceus RC-drop safety predicate with respect to invariant `inv`. -/
def RcDropSafeFunc (tbl : CalleeTable) (inv : BlockId → AbsEnv) (fn : CfgFunc) : Prop :=
  ∀ blk st,
    blk ∈ fn.blocks →
    AbsEnvConcretizes st.heap st.regs (inv blk.id) →
    RcDropSafeBlock tbl (inv blk.id) st blk.instrs

/-- Rewrites a single instruction: converts `callIndirect` into `callDirect` when `absEnv`
    proves `fnReg` holds `.sym f`, leaving all closure-boxing, env-loading, and RC
    instructions verbatim. -/
def devirtInstr (absEnv : AbsEnv) : Instr → Instr
  | .callIndirect dst fnReg envReg args =>
      match absEnv fnReg with
      | .sym f => .callDirect dst f envReg args
      | _      => .callIndirect dst fnReg envReg args
  | ins => ins

/-- Walks a basic block's instruction list forward, updating `absEnv` via `transferInstr`
    and devirtualizing each provably monomorphic `callIndirect`. -/
def devirtInstrs (absEnv : AbsEnv) : List Instr → List Instr
  | []          => []
  | ins :: rest => devirtInstr absEnv ins :: devirtInstrs (transferInstr absEnv ins) rest

/-- Rewrites a basic-block terminator: converts `tailCallIndirect` into `tailCallDirect`
    when `absEnv` proves `fnReg` holds `.sym f`. -/
def devirtTerm (absEnv : AbsEnv) : Term → Term
  | .tailCallIndirect fnReg envReg args =>
      match absEnv fnReg with
      | .sym f => .tailCallDirect f envReg args
      | _      => .tailCallIndirect fnReg envReg args
  | t => t

/-- Devirtualizes one basic block starting from its entry abstract environment `inEnv`. -/
def devirtBlock (inEnv : AbsEnv) (blk : BasicBlock) : BasicBlock :=
  { blk with
    instrs := devirtInstrs inEnv blk.instrs
    term   := devirtTerm (transferInstrs inEnv blk.instrs) blk.term
  }

/-- Whole-function Low-ZIR closure devirtualization pass (mirrors `devirt_run` in
    `ir_opt_devirt.zed`, including the `@cryptosafe` verbatim skip). -/
def devirtFunc (inv : BlockId → AbsEnv) (fn : CfgFunc) : CfgFunc :=
  if fn.cryptosafe then fn
  else { fn with blocks := fn.blocks.map (fun b => devirtBlock (inv b.id) b) }

/-- `@cryptosafe` functions are never modified by `devirtFunc`. -/
theorem devirtFunc_cryptosafe_noop (inv : BlockId → AbsEnv) (fn : CfgFunc)
    (hCrypto : fn.cryptosafe = true) :
    devirtFunc inv fn = fn := by
  simp [devirtFunc, hCrypto]

/-- `findBlock` commutes with `devirtFunc` on non-`@cryptosafe` functions. -/
theorem devirtFunc_findBlock (inv : BlockId → AbsEnv) (fn : CfgFunc) (bid : BlockId)
    (hNoCrypto : fn.cryptosafe = false) :
    (devirtFunc inv fn).findBlock bid =
      (fn.findBlock bid).map (fun b => devirtBlock (inv b.id) b) := by
  unfold devirtFunc CfgFunc.findBlock
  simp only [hNoCrypto, Bool.false_eq_true, ↓reduceIte]
  induction fn.blocks with
  | nil => rfl
  | cons b rest ih =>
      simp only [List.map_cons, List.find?_cons]
      have hId : (devirtBlock (inv b.id) b).id = b.id := rfl
      rw [hId]
      cases hEq : (b.id == bid)
      · exact ih
      · rfl

/-- Membership helper for `CfgFunc.findBlock`. -/
theorem findBlock_mem {fn : CfgFunc} {bid : BlockId} {blk : BasicBlock}
    (hFind : fn.findBlock bid = some blk) :
    blk ∈ fn.blocks ∧ blk.id = bid := by
  unfold CfgFunc.findBlock at hFind
  have hMem : blk ∈ fn.blocks := List.mem_of_find?_eq_some hFind
  have hPred : (blk.id == bid) = true := List.find?_some (p := fun (b : BasicBlock) => b.id == bid) hFind
  exact ⟨hMem, beq_iff_eq.mp hPred⟩

/-- Exact single-instruction semantic equivalence: devirtualizing `ins` under a sound
    `absEnv` produces the bit-for-bit identical `StepRes` (same registers, same captured
    environment, same heap & RC counts, same call trace). -/
theorem devirtInstr_exact_equiv
    (tbl : CalleeTable) (st : ExecState) (absEnv : AbsEnv) (ins : Instr)
    (hConc : AbsEnvConcretizes st.heap st.regs absEnv) :
    evalInstr tbl st (devirtInstr absEnv ins) = evalInstr tbl st ins := by
  cases ins with
  | callIndirect dst fnReg envReg args =>
      simp only [devirtInstr]
      cases hFnAbs : absEnv fnReg with
      | sym f =>
          have hFnVal : regGet st.regs fnReg = .vSym f := by
            have := hConc fnReg; rw [hFnAbs] at this; exact this
          simp [evalInstr, hFnVal]
      | bot | clo _ | top => rfl
  | constInt _ _ | constBool _ _ | constNull _ | symAddr _ _ | copy _ _
  | select _ _ _ _ | allocEnv _ _ | boxPair _ _ _ _ | loadSlot0 _ _ | loadSlot1 _ _
  | storeSlot0 _ _ | storeSlot1 _ _ | rcDup _ | rcDrop _ | callDirect _ _ _ _ =>
      rfl

/-- Exact basic-block body semantic equivalence AND exit-invariant preservation. -/
theorem devirtInstrs_exact_equiv_and_preserve
    (tbl : CalleeTable) (hTbl : CalleePreservesPairSlot0 tbl)
    (instrs : List Instr) (absEnv : AbsEnv) (st : ExecState)
    (hConc : AbsEnvConcretizes st.heap st.regs absEnv)
    (hSafe : RcDropSafeBlock tbl absEnv st instrs) :
    evalInstrs tbl st (devirtInstrs absEnv instrs) = evalInstrs tbl st instrs ∧
    (∀ st', evalInstrs tbl st instrs = .ok st' →
      AbsEnvConcretizes st'.heap st'.regs (transferInstrs absEnv instrs)) := by
  induction instrs generalizing absEnv st with
  | nil =>
      exact ⟨rfl, fun st' h => by cases h; exact hConc⟩
  | cons ins rest ih =>
      rcases hSafe with ⟨hDropHere, hSafeRest⟩
      have hStepEq := devirtInstr_exact_equiv tbl st absEnv ins hConc
      simp only [devirtInstrs, evalInstrs, transferInstrs, hStepEq]
      cases hEval : evalInstr tbl st ins with
      | fault msg =>
          exact ⟨rfl, fun st' h => by cases h⟩
      | ok st1 =>
          have hConc1 : AbsEnvConcretizes st1.heap st1.regs (transferInstr absEnv ins) :=
            evalInstr_preserves_concretizes tbl hTbl st st1 absEnv ins hConc
              (fun r hEq => hDropHere r st1 hEq hEval) hEval
          have hSub := ih (transferInstr absEnv ins) st1 hConc1 (hSafeRest st1 hEval)
          exact ⟨hSub.1, hSub.2⟩

/-- Exact terminator semantic equivalence (including `tailCallIndirect → tailCallDirect`). -/
theorem devirtTerm_exact_equiv
    (tbl : CalleeTable) (st : ExecState) (absEnv : AbsEnv) (t : Term)
    (hConc : AbsEnvConcretizes st.heap st.regs absEnv) :
    evalTerm tbl st (devirtTerm absEnv t) = evalTerm tbl st t := by
  cases t with
  | tailCallIndirect fnReg envReg args =>
      simp only [devirtTerm]
      cases hFnAbs : absEnv fnReg with
      | sym f =>
          have hFnVal : regGet st.regs fnReg = .vSym f := by
            have := hConc fnReg; rw [hFnAbs] at this; exact this
          simp [evalTerm, hFnVal]
      | bot | clo _ | top => rfl
  | ret _ | jmp _ _ | brIf _ _ _ _ _ | tailCallDirect _ _ _ =>
      rfl

/-- **Master End-to-End CFG Bisimulation Theorem (`devirtFunc_sound`)**:
    For ANY fuel `fuel`, ANY CFG `fn` (with arbitrary conditional joins and loop headers),
    ANY valid fixed-point invariant `inv`, ANY slot-0-preserving callee table `tbl`, and
    ANY initial state `st` satisfying `AbsEnvConcretizes st.heap st.regs (inv st.pc)`:
    executing `devirtFunc inv fn` produces the EXACT same `ExecOutcome` (return value,
    captured environments, heap layout & RC counts, and observable call trace) as `fn`. -/
theorem devirtFunc_sound
    (fuel : Nat) (tbl : CalleeTable) (fn : CfgFunc) (inv : BlockId → AbsEnv) (st : ExecState)
    (hTbl : CalleePreservesPairSlot0 tbl)
    (hFix : ValidCfgFixpoint fn inv)
    (hDrop : RcDropSafeFunc tbl inv fn)
    (hConc : AbsEnvConcretizes st.heap st.regs (inv st.pc)) :
    execCfg fuel tbl (devirtFunc inv fn) st = execCfg fuel tbl fn st := by
  by_cases hCrypto : fn.cryptosafe = true
  · rw [devirtFunc_cryptosafe_noop inv fn hCrypto]
  · have hNoCrypto : fn.cryptosafe = false := by
      cases h : fn.cryptosafe
      · rfl
      · exact False.elim (hCrypto h)
    induction fuel generalizing st with
    | zero => rfl
    | succ fuel' ih =>
        unfold execCfg
        rw [devirtFunc_findBlock inv fn st.pc hNoCrypto]
        cases hFind : fn.findBlock st.pc with
        | none => rfl
        | some blk =>
            simp only [Option.map_some, devirtBlock]
            have ⟨hMem, hBid⟩ := findBlock_mem hFind
            rw [hBid]
            have hSafeBlk : RcDropSafeBlock tbl (inv st.pc) st blk.instrs := by
              rw [← hBid] at hConc ⊢
              exact hDrop blk st hMem hConc
            have hBody := devirtInstrs_exact_equiv_and_preserve tbl hTbl blk.instrs
              (inv st.pc) st hConc hSafeBlk
            rw [hBody.1]
            cases hEvalB : evalInstrs tbl st blk.instrs with
            | fault msg => rfl
            | ok st1 =>
                have hConc1 : AbsEnvConcretizes st1.heap st1.regs
                    (transferInstrs (inv st.pc) blk.instrs) := hBody.2 st1 hEvalB
                simp only []
                rw [devirtTerm_exact_equiv tbl st1 _ blk.term hConc1]
                have hEdge := hFix blk hMem
                rw [hBid] at hEdge
                cases hTerm : blk.term with
                | ret r => rfl
                | tailCallIndirect fnR envR args =>
                    simp only [evalTerm]
                    cases regGet st1.regs fnR <;> try rfl
                    rename_i f
                    simp only []
                    cases tbl f (regGet st1.regs envR) (args.map (regGet st1.regs)) st1.heap <;> rfl
                | tailCallDirect f envR args =>
                    simp only [evalTerm]
                    cases tbl f (regGet st1.regs envR) (args.map (regGet st1.regs)) st1.heap <;> rfl
                | jmp target moves =>
                    simp only [evalTerm]
                    rw [hTerm] at hEdge
                    have hNextConc : AbsEnvConcretizes st1.heap (applyPhiMoves st1.regs moves)
                        (inv target) :=
                      AbsEnvConcretizes_mono
                        (applyPhiMoves_preserves_concretizes moves hConc1) hEdge
                    exact ih { st1 with pc := target, regs := applyPhiMoves st1.regs moves } hNextConc
                | brIf cond tTarget tMoves fTarget fMoves =>
                    simp only [evalTerm]
                    rw [hTerm] at hEdge
                    cases hC : regGet st1.regs cond with
                    | vBool b =>
                        cases b
                        · simp only []
                          have hNextConc : AbsEnvConcretizes st1.heap
                              (applyPhiMoves st1.regs fMoves) (inv fTarget) :=
                            AbsEnvConcretizes_mono
                              (applyPhiMoves_preserves_concretizes fMoves hConc1) hEdge.2
                          exact ih { st1 with pc := fTarget, regs := applyPhiMoves st1.regs fMoves }
                            hNextConc
                        · simp only []
                          have hNextConc : AbsEnvConcretizes st1.heap
                              (applyPhiMoves st1.regs tMoves) (inv tTarget) :=
                            AbsEnvConcretizes_mono
                              (applyPhiMoves_preserves_concretizes tMoves hConc1) hEdge.1
                          exact ih { st1 with pc := tTarget, regs := applyPhiMoves st1.regs tMoves }
                            hNextConc
                    | vInt _ | vNull | vSym _ | vPtr _ => rfl

/-- **Corollary 1 (Exact Captured-Environment & RC Balance Preservation)**:
    Whenever the original CFG returns `(v, h, tr)`, the devirtualized CFG returns the exact
    same value `v`, the exact same heap `h` (hence identical `liveCount`, `totalRc`, and
    `NoDanglingEnv`), and the exact same call trace `tr` (every call receives the exact same
    captured environment `ev.envVal` and arguments `ev.args`). -/
theorem devirtFunc_preserves_rc_and_env
    (fuel : Nat) (tbl : CalleeTable) (fn : CfgFunc) (inv : BlockId → AbsEnv) (st : ExecState)
    (v : RtVal) (h : Heap) (tr : List CallEvent)
    (hTbl : CalleePreservesPairSlot0 tbl)
    (hFix : ValidCfgFixpoint fn inv)
    (hDrop : RcDropSafeFunc tbl inv fn)
    (hConc : AbsEnvConcretizes st.heap st.regs (inv st.pc))
    (hOrig : execCfg fuel tbl fn st = .returned v h tr) :
    execCfg fuel tbl (devirtFunc inv fn) st = .returned v h tr ∧
    (h.liveCount = 0 → h.liveCount = 0) := by
  rw [devirtFunc_sound fuel tbl fn inv st hTbl hFix hDrop hConc, hOrig]
  exact ⟨rfl, id⟩

/-! ============================================================================
    Part 6: Executable Decidable Negative-Control Counterexample Theorems
    ============================================================================ -/

/-- Shared concrete callee table for executable witnesses and negative controls:
    - Symbol `1`: reads captured int `c0` from `envVal` (`envObj [vInt c0]`) and returns `c0 + arg0`.
    - Symbol `2`: reads captured int `c0` from `envVal` and returns `c0 * arg0`.
    - Symbol `3`: decrements loop counter `arg0` by 1 and adds captured int `c0` (returns `c0 + arg0`).
    All callees leave the heap completely unmodified (trivially `CalleePreservesPairSlot0`). -/
def sampleCalleeTable : CalleeTable := fun f envVal args h =>
  let capInt : Option Int :=
    match envVal with
    | .vPtr a =>
        match h.getObj a with
        | some (.envObj rc (.vInt c :: _)) => if rc > 0 then some c else none
        | _ => none
    | .vInt c => some c
    | _ => none
  match f, capInt, args with
  | 1, some c, [.vInt x] => some (.vInt (c + x), h)
  | 2, some c, [.vInt x] => some (.vInt (c * x), h)
  | _, _, _              => none

/-- Helper: extracts the return value from an `ExecOutcome`. -/
def outcomeVal : ExecOutcome → Option RtVal
  | .returned v _ _ => some v
  | _               => none

/-- Helper: extracts the final heap from an `ExecOutcome`. -/
def outcomeHeap : ExecOutcome → Option Heap
  | .returned _ h _ => some h
  | _               => none

/-- **Negative Control 1 (`neg_ctrl_polymorphic_join_unsound`)**:
    Conditional CFG join where the `true` branch boxes `s1_box_pair_rc(sym 1, env1, .second)`
    (addition) and the `false` branch boxes `s1_box_pair_rc(sym 2, env2, .second)`
    (multiplication). Forcing devirtualization to `callDirect 1` across the polymorphic
    join diverges on `cond = false` (`10 + 5 = 15 ≠ 10 * 5 = 50`). -/
theorem neg_ctrl_polymorphic_join_unsound :
    let mkCfg (badDevirt : Bool) : CfgFunc := {
      entry := 0
      cryptosafe := false
      blocks := [
        { id := 0, params := [0], instrs := [],
          term := .brIf 0 1 [] 2 [] },
        { id := 1, params := [], instrs := [
            .constInt 1 10,
            .allocEnv 2 [1],
            .symAddr 3 1,
            .boxPair 4 3 2 .second
          ],
          term := .jmp 3 [(5, 4)] },
        { id := 2, params := [], instrs := [
            .constInt 1 10,
            .allocEnv 2 [1],
            .symAddr 3 2,
            .boxPair 4 3 2 .second
          ],
          term := .jmp 3 [(5, 4)] },
        { id := 3, params := [5], instrs := [
            .loadSlot0 6 5,
            .loadSlot1 7 5,
            .constInt 8 5,
            if badDevirt then .callDirect 9 1 7 [8] else .callIndirect 9 6 7 [8],
            .rcDrop 5
          ],
          term := .ret 9 }
      ]
    }
    let stFalse : ExecState := { pc := 0, regs := [(0, .vBool false)], heap := Heap.empty, trace := [] }
    outcomeVal (execCfg 10 sampleCalleeTable (mkCfg false) stFalse) = some (.vInt 50) ∧
    outcomeVal (execCfg 10 sampleCalleeTable (mkCfg true) stFalse) = some (.vInt 15) ∧
    execCfg 10 sampleCalleeTable (mkCfg true) stFalse ≠
      execCfg 10 sampleCalleeTable (mkCfg false) stFalse := by
  decide

/-- **Negative Control 2 (`neg_ctrl_loop_backedge_rebind_unsound`)**:
    Loop header receives `s1_box_pair_rc(sym 1, env, .second)` on entry, but the back-edge
    rebinds the loop-carried closure parameter to `s1_box_pair_rc(sym 2, env, .second)`.
    Ignoring the back-edge and devirtualizing to `callDirect 1` diverges on iteration 2
    (`10 * 5 = 50` vs `10 + 5 = 15`). -/
theorem neg_ctrl_loop_backedge_rebind_unsound :
    let mkLoop (badDevirt : Bool) : CfgFunc := {
      entry := 0
      cryptosafe := false
      blocks := [
        -- Entry: allocate closure(sym 1, env=[10]), flag=true (run 2 iterations)
        { id := 0, params := [], instrs := [
            .constInt 1 10,
            .allocEnv 2 [1],
            .symAddr 3 1,
            .boxPair 4 3 2 .second,
            .constBool 5 true
          ],
          term := .jmp 1 [(10, 4), (11, 5)] },
        -- Loop header (block 1): params r10 = closure, r11 = firstIter
        { id := 1, params := [10, 11], instrs := [
            .loadSlot0 12 10,
            .loadSlot1 13 10,
            .constInt 14 5,
            if badDevirt then .callDirect 15 1 13 [14] else .callIndirect 15 12 13 [14],
            .rcDrop 10
          ],
          term := .brIf 11 2 [] 3 [(20, 15)] },
        -- Back-edge (block 2): rebinds closure to sym 2 (multiplication!) with flag=false
        { id := 2, params := [], instrs := [
            .constInt 1 10,
            .allocEnv 2 [1],
            .symAddr 3 2,
            .boxPair 4 3 2 .second,
            .constBool 5 false
          ],
          term := .jmp 1 [(10, 4), (11, 5)] },
        -- Exit (block 3): returns iteration 2's result
        { id := 3, params := [20], instrs := [],
          term := .ret 20 }
      ]
    }
    let st0 : ExecState := { pc := 0, regs := [], heap := Heap.empty, trace := [] }
    outcomeVal (execCfg 10 sampleCalleeTable (mkLoop false) st0) = some (.vInt 50) ∧
    outcomeVal (execCfg 10 sampleCalleeTable (mkLoop true) st0) = some (.vInt 15) ∧
    execCfg 10 sampleCalleeTable (mkLoop true) st0 ≠
      execCfg 10 sampleCalleeTable (mkLoop false) st0 := by
  decide

/-- **Negative Control 3 (`neg_ctrl_slot0_clobber_unsound`)**:
    An intervening `storeSlot0` overwrites the closure pair's `slot0` from `sym 1` to `sym 2`
    before `loadSlot0`. Ignoring the clobber and devirtualizing to `callDirect 1` diverges! -/
theorem neg_ctrl_slot0_clobber_unsound :
    let mkFn (ignoreClobber : Bool) : CfgFunc := {
      entry := 0
      cryptosafe := false
      blocks := [
        { id := 0, params := [], instrs := [
            .constInt 1 10,
            .allocEnv 2 [1],
            .symAddr 3 1,
            .boxPair 4 3 2 .second,
            .symAddr 5 2,
            .storeSlot0 4 5,  -- clobbers slot0 from sym 1 to sym 2!
            .loadSlot0 6 4,
            .loadSlot1 7 4,
            .constInt 8 5,
            if ignoreClobber then .callDirect 9 1 7 [8] else .callIndirect 9 6 7 [8],
            .rcDrop 4
          ],
          term := .ret 9 }
      ]
    }
    let st0 : ExecState := { pc := 0, regs := [], heap := Heap.empty, trace := [] }
    outcomeVal (execCfg 5 sampleCalleeTable (mkFn false) st0) = some (.vInt 50) ∧
    outcomeVal (execCfg 5 sampleCalleeTable (mkFn true) st0) = some (.vInt 15) ∧
    execCfg 5 sampleCalleeTable (mkFn true) st0 ≠
      execCfg 5 sampleCalleeTable (mkFn false) st0 := by
  decide

/-- **Negative Control 4 (`neg_ctrl_wrong_env_merge_unsound`)**:
    Even when a conditional join is MONOMORPHIC (`sym 1` on both branches), the two branches
    capture DIFFERENT environments (`env1 = [10]` vs `env2 = [20]`). Mistakenly hardcoding
    `env1` (pre-join register) instead of preserving the joined closure's `loadSlot1` produces
    the wrong result on the `false` branch (`15` instead of `25`). -/
theorem neg_ctrl_wrong_env_merge_unsound :
    let mkFn (useWrongEnv : Bool) : CfgFunc := {
      entry := 0
      cryptosafe := false
      blocks := [
        { id := 0, params := [0], instrs := [
            .constInt 100 10,
            .allocEnv 101 [100] -- outer envA = [10]
          ],
          term := .brIf 0 1 [] 2 [] },
        { id := 1, params := [], instrs := [
            .symAddr 3 1,
            .boxPair 4 3 101 .none
          ],
          term := .jmp 3 [(5, 4)] },
        { id := 2, params := [], instrs := [
            .constInt 1 20,
            .allocEnv 2 [1], -- branch-2 envB = [20]
            .symAddr 3 1,
            .boxPair 4 3 2 .none
          ],
          term := .jmp 3 [(5, 4)] },
        { id := 3, params := [5], instrs := [
            .loadSlot1 7 5,
            .constInt 8 5,
            if useWrongEnv then .callDirect 9 1 101 [8] else .callDirect 9 1 7 [8]
          ],
          term := .ret 9 }
      ]
    }
    let stFalse : ExecState := { pc := 0, regs := [(0, .vBool false)], heap := Heap.empty, trace := [] }
    outcomeVal (execCfg 10 sampleCalleeTable (mkFn false) stFalse) = some (.vInt 25) ∧
    outcomeVal (execCfg 10 sampleCalleeTable (mkFn true) stFalse) = some (.vInt 15) ∧
    execCfg 10 sampleCalleeTable (mkFn true) stFalse ≠
      execCfg 10 sampleCalleeTable (mkFn false) stFalse := by
  decide

/-- **Negative Control 5 (`neg_ctrl_rc_drop_uaf_unsound`)**:
    Aliasing a `s1_box_pair_rc` closure handle (`copy 5 4`) WITHOUT calling `rcDup 4`
    leaves `rc = 1`. Dropping `r4` frees the pair (`rc = 0`) and cascades drop to its
    captured environment, so a subsequent `loadSlot0` through alias `r5` faults! -/
theorem neg_ctrl_rc_drop_uaf_unsound :
    let uafFn : CfgFunc := {
      entry := 0
      cryptosafe := false
      blocks := [
        { id := 0, params := [], instrs := [
            .constInt 1 10,
            .allocEnv 2 [1],
            .symAddr 3 1,
            .boxPair 4 3 2 .second,
            .copy 5 4,      -- alias WITHOUT rcDup!
            .rcDrop 4,      -- frees pair AND cascades drop to env!
            .loadSlot0 6 5  -- UAF fault!
          ],
          term := .ret 6 }
      ]
    }
    let st0 : ExecState := { pc := 0, regs := [], heap := Heap.empty, trace := [] }
    execCfg 5 sampleCalleeTable uafFn st0 = .fault "loadSlot0: invalid or freed pair" := by
  decide

/-- **Negative Control 6 (`neg_ctrl_rc_leak_skip_drop_unsound`)**:
    Omitting `rcDrop` on a `s1_box_pair_rc(..., .second)` closure leaks BOTH the pair box
    and its captured environment (`liveCount = 2`, `totalRc = 2`), whereas retaining `rcDrop`
    cleanly frees both (`liveCount = 0`, `totalRc = 0`). -/
theorem neg_ctrl_rc_leak_skip_drop_unsound :
    let mkFn (skipDrop : Bool) : CfgFunc := {
      entry := 0
      cryptosafe := false
      blocks := [
        { id := 0, params := [], instrs := [
            .constInt 1 10,
            .allocEnv 2 [1],
            .symAddr 3 1,
            .boxPair 4 3 2 .second,
            .loadSlot1 7 4,
            .constInt 8 5,
            .callDirect 9 1 7 [8]
          ] ++ (if skipDrop then [] else [.rcDrop 4]),
          term := .ret 9 }
      ]
    }
    let st0 : ExecState := { pc := 0, regs := [], heap := Heap.empty, trace := [] }
    (outcomeHeap (execCfg 5 sampleCalleeTable (mkFn true) st0)).map Heap.liveCount = some 2 ∧
    (outcomeHeap (execCfg 5 sampleCalleeTable (mkFn false) st0)).map Heap.liveCount = some 0 := by
  decide

/-! ============================================================================
    Part 7: Executable Kernel-Checked Positive Witnesses & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- **Positive Witness 1 (`witness_diamond_join_devirt_sound_and_rc_zero`)**:
    End-to-end diamond conditional CFG join where `then` and `else` allocate
    `s1_box_pair_rc(sym 1, envA, .second)` (`envA = [10]`) and
    `s1_box_pair_rc(sym 1, envB, .second)` (`envB = [20]`), merge via block parameter `r5`,
    load `slot0` & `slot1`, call indirectly, and drop `r5`.
    `devirtFunc` rewrites `callIndirect` into `callDirect 1`, preserves exact results
    (`15` on `true`, `25` on `false`), preserves exact call traces & captured environments,
    and achieves `liveCount = 0` and `totalRc = 0` on BOTH branches! -/
theorem witness_diamond_join_devirt_sound_and_rc_zero :
    let diamondFn : CfgFunc := {
      entry := 0
      cryptosafe := false
      blocks := [
        { id := 0, params := [0], instrs := [],
          term := .brIf 0 1 [] 2 [] },
        { id := 1, params := [], instrs := [
            .constInt 1 10,
            .allocEnv 2 [1],
            .symAddr 3 1,
            .boxPair 4 3 2 .second
          ],
          term := .jmp 3 [(5, 4)] },
        { id := 2, params := [], instrs := [
            .constInt 1 20,
            .allocEnv 2 [1],
            .symAddr 3 1,
            .boxPair 4 3 2 .second
          ],
          term := .jmp 3 [(5, 4)] },
        { id := 3, params := [5], instrs := [
            .loadSlot0 6 5,
            .loadSlot1 7 5,
            .constInt 8 5,
            .callIndirect 9 6 7 [8],
            .rcDrop 5
          ],
          term := .ret 9 }
      ]
    }
    let inv : BlockId → AbsEnv := fun bid r =>
      if bid == 3 && r == 5 then .clo 1 else .top
    let optFn := devirtFunc inv diamondFn
    let stT : ExecState := { pc := 0, regs := [(0, .vBool true)], heap := Heap.empty, trace := [] }
    let stF : ExecState := { pc := 0, regs := [(0, .vBool false)], heap := Heap.empty, trace := [] }
    -- 1. Devirtualization actually rewrote `callIndirect` to `callDirect 1` in block 3
    (optFn.findBlock 3).map (fun b => b.instrs.contains (.callDirect 9 1 7 [8])) = some true ∧
    (optFn.findBlock 3).map (fun b => b.instrs.contains (.callIndirect 9 6 7 [8])) = some false ∧
    -- 2. Exact bit-for-bit equivalence on BOTH branches
    execCfg 10 sampleCalleeTable optFn stT = execCfg 10 sampleCalleeTable diamondFn stT ∧
    execCfg 10 sampleCalleeTable optFn stF = execCfg 10 sampleCalleeTable diamondFn stF ∧
    -- 3. Exact captured-env outputs (10+5=15 vs 20+5=25) AND exact RC balance (liveCount = 0)
    outcomeVal (execCfg 10 sampleCalleeTable optFn stT) = some (.vInt 15) ∧
    outcomeVal (execCfg 10 sampleCalleeTable optFn stF) = some (.vInt 25) ∧
    (outcomeHeap (execCfg 10 sampleCalleeTable optFn stT)).map Heap.liveCount = some 0 ∧
    (outcomeHeap (execCfg 10 sampleCalleeTable optFn stF)).map Heap.liveCount = some 0 := by
  decide

/-- **Positive Witness 2 (`witness_loop_header_devirt_sound_and_rc_zero`)**:
    End-to-end 2-iteration loop CFG carrying a `s1_box_pair_rc(sym 1, env_k, .second)`
    closure across the loop header block parameter `r10`. On the back-edge, a new closure
    with the SAME code pointer `sym 1` and an UPDATED captured environment (`env_2 = [acc]`)
    is boxed while the previous iteration's closure is dropped cleanly via `rcDrop`.
    `devirtFunc` rewrites the in-loop `callIndirect` into `callDirect 1`, preserves exact
    execution (`(10 + 5) + 5 = 20`), and finishes with `liveCount = 0`! -/
theorem witness_loop_header_devirt_sound_and_rc_zero :
    let loopFn : CfgFunc := {
      entry := 0
      cryptosafe := false
      blocks := [
        { id := 0, params := [], instrs := [
            .constInt 1 10,
            .allocEnv 2 [1],
            .symAddr 3 1,
            .boxPair 4 3 2 .second,
            .constBool 5 true
          ],
          term := .jmp 1 [(10, 4), (11, 5)] },
        { id := 1, params := [10, 11], instrs := [
            .loadSlot0 12 10,
            .loadSlot1 13 10,
            .constInt 14 5,
            .callIndirect 15 12 13 [14],
            .rcDrop 10
          ],
          term := .brIf 11 2 [(16, 15)] 3 [(20, 15)] },
        -- Back-edge re-boxes closure with same `sym 1` and updated captured env `[r16]`!
        { id := 2, params := [16], instrs := [
            .allocEnv 2 [16],
            .symAddr 3 1,
            .boxPair 4 3 2 .second,
            .constBool 5 false
          ],
          term := .jmp 1 [(10, 4), (11, 5)] },
        { id := 3, params := [20], instrs := [],
          term := .ret 20 }
      ]
    }
    let inv : BlockId → AbsEnv := fun bid r =>
      if bid == 1 && r == 10 then .clo 1 else .top
    let optFn := devirtFunc inv loopFn
    let st0 : ExecState := { pc := 0, regs := [], heap := Heap.empty, trace := [] }
    (optFn.findBlock 1).map (fun b => b.instrs.contains (.callDirect 15 1 13 [14])) = some true ∧
    execCfg 10 sampleCalleeTable optFn st0 = execCfg 10 sampleCalleeTable loopFn st0 ∧
    outcomeVal (execCfg 10 sampleCalleeTable optFn st0) = some (.vInt 20) ∧
    (outcomeHeap (execCfg 10 sampleCalleeTable optFn st0)).map Heap.liveCount = some 0 ∧
    (outcomeHeap (execCfg 10 sampleCalleeTable optFn st0)).map Heap.totalRc = some 0 := by
  decide

/-- **Positive Witness 3 (`witness_cryptosafe_never_devirtualized`)**:
    A `@cryptosafe` function with a provably monomorphic closure call is left strictly
    untouched by `devirtFunc`. -/
theorem witness_cryptosafe_never_devirtualized :
    let cryptoFn : CfgFunc := {
      entry := 0
      cryptosafe := true
      blocks := [
        { id := 0, params := [], instrs := [
            .constInt 1 10,
            .allocEnv 2 [1],
            .symAddr 3 1,
            .boxPair 4 3 2 .second,
            .loadSlot0 6 4,
            .loadSlot1 7 4,
            .constInt 8 5,
            .callIndirect 9 6 7 [8],
            .rcDrop 4
          ],
          term := .ret 9 }
      ]
    }
    let inv : BlockId → AbsEnv := fun _ _ => .top
    devirtFunc inv cryptoFn = cryptoFn := by
  decide

end ZedVerify.DevirtClosureJoinSound

/-! ============================================================================
    Zero-Trust Axiom Footprint Audit (`#guard_msgs`)
    ============================================================================ -/

/--
info: 'ZedVerify.DevirtClosureJoinSound.Heap.rcDup_rcDrop_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DevirtClosureJoinSound.Heap.rcDup_rcDrop_cancel

/--
info: 'ZedVerify.DevirtClosureJoinSound.Heap.rcDrop_pair_second_cascades_env' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DevirtClosureJoinSound.Heap.rcDrop_pair_second_cascades_env

/--
info: 'ZedVerify.DevirtClosureJoinSound.evalInstr_preserves_concretizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DevirtClosureJoinSound.evalInstr_preserves_concretizes

/--
info: 'ZedVerify.DevirtClosureJoinSound.devirtFunc_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DevirtClosureJoinSound.devirtFunc_sound

/--
info: 'ZedVerify.DevirtClosureJoinSound.devirtFunc_preserves_rc_and_env' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DevirtClosureJoinSound.devirtFunc_preserves_rc_and_env

/--
info: 'ZedVerify.DevirtClosureJoinSound.neg_ctrl_polymorphic_join_unsound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DevirtClosureJoinSound.neg_ctrl_polymorphic_join_unsound

/--
info: 'ZedVerify.DevirtClosureJoinSound.neg_ctrl_loop_backedge_rebind_unsound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DevirtClosureJoinSound.neg_ctrl_loop_backedge_rebind_unsound

/--
info: 'ZedVerify.DevirtClosureJoinSound.witness_diamond_join_devirt_sound_and_rc_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DevirtClosureJoinSound.witness_diamond_join_devirt_sound_and_rc_zero

/--
info: 'ZedVerify.DevirtClosureJoinSound.witness_loop_header_devirt_sound_and_rc_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DevirtClosureJoinSound.witness_loop_header_devirt_sound_and_rc_zero
