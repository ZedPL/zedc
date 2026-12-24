/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Multi-Block Helper Inlining with PHI Splicing & Non-Escaping Box SROA Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/HotInlineSroaSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `opaque`,
  zero `partial`) modeling:

    Part 1 — Values, Partial SSA Register Environment (`RegEnv`), & Box Heap (`Heap`)
      - Exact live-object counter (`liveCount = countLive cells nextAddr`) and freshness frontier
      - `Heap.alloc_wellFormed`, `Heap.drop_wellFormed`, `Heap.liveCount_zero_all_none`
      - `Heap.alloc_get_same`, `Heap.alloc_get_other`, `Heap.alloc_drop_liveCount`

    Part 2 — Multi-Block SSA CFG with PHI Nodes, Box Ops (`box_alloc`/`box_get`/`box_drop`),
             Calls, Relational Big-Step Semantics (`EvalInst`, `EvalInsts`, `EvalSteps`, `EvalCFG`),
             and Executable Fuel-Bounded Evaluator (`runCFG`)
      - Parallel-copy SSA PHI evaluation (`evalPhis`)
      - `EvalInsts.append`, `EvalInsts.split`

    Part 3 — Multi-Block Helper Inlining with Fresh VReg/Block Renaming & Return-Value PHI Splicing
      - `inlineCFG`: splits caller block at `Inst.call dst callee args`, emits parameter copies,
        shifts callee vregs by `+ vOff` and callee blocks by `+ bOff + 1`, rewrites every callee
        `Term.ret r` to `Term.jmp mergeBlk`, builds return-value PHI `[PhiNode dst retIncoming]`
        at `mergeBlk = bOff`, and remaps caller PHI predecessors `callBlk ↦ mergeBlk`
      - `callee_spliced_sim` (multi-block callee bisimulation across arbitrary branches/loops)
      - `inlineCFG_steps_sim`, `inlineCFG_sound` (full multi-block caller + hot-loop inlining
        soundness preserving exact return value and exact heap / live count)

    Part 4 — Non-Escaping Box SROA Soundness (Scalar Replacement + `box_alloc`/`box_drop` Elision)
      - Heap-and-value bisimulation (`ValSim`, `HeapSim`, `SroaEnvSim`) tracking the elided box
        slot and exact `liveCount` delta (`+1` while live, `0` before alloc and after drop)
      - Typestate box-lifetime protocol (`BoxProtocol`, `CFG.SroaValid`) certifying non-escaping
        alloc/get/drop pairing across multi-block CFGs (branches, merges, and loops)
      - `sroaInst_other_sound`, `sroaInsts_sound`, `sroaSteps_sound`, `sroaCFG_sound`
        (exact scalar output equality and exact zero-leak live count preservation)

    Part 5 — End-to-End Composition: Hot Multi-Block Inlining Followed by Non-Escaping Box SROA
      - `hotInline_then_sroa_sound`

    Part 6 — Explicit Fail-Closed Negative-Control Counterexamples
      - `neg_inline_vreg_collision_fails`
      - `neg_inline_missing_phi_edge_fails`
      - `neg_sroa_escaping_box_fails`
      - `neg_sroa_missing_drop_leaks`
      - `neg_sroa_no_snapshot_copy_fails`

    Part 7 — Executable Kernel-Checked `decide` Witnesses & `#print axioms` Zero-Trust Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/HotInlineSroaSound.lean
-/

namespace ZedVerify.HotInlineSroaSound

/-! ============================================================================
    Part 1: Values, SSA Register Environment, & Heap Model with Live Count
    ============================================================================ -/

abbrev VReg := Nat
abbrev BlockId := Nat
abbrev FuncId := Nat
abbrev Addr := Nat
abbrev FieldIdx := Nat

/-- Runtime SSA values: integers, booleans, and heap box pointers. -/
inductive Val : Type where
  | int (n : Int)
  | bool (b : Bool)
  | ptr (a : Addr)
  deriving DecidableEq, Repr

/-- Scalar predicate: values containing no heap pointer. -/
def Val.isScalar : Val → Prop
  | .int _ => True
  | .bool _ => True
  | .ptr _ => False

/-- Partial SSA register file (`none` denotes an uninitialized register). -/
abbrev RegEnv := VReg → Option Val

def RegEnv.empty : RegEnv := fun _ => none

def RegEnv.set (env : RegEnv) (r : VReg) (v : Val) : RegEnv :=
  fun x => if x = r then some v else env x

@[simp] theorem RegEnv.set_same (env : RegEnv) (r : VReg) (v : Val) :
    (env.set r v) r = some v := by
  simp [RegEnv.set]

@[simp] theorem RegEnv.set_other (env : RegEnv) (r x : VReg) (v : Val) (h : x ≠ r) :
    (env.set r v) x = env x := by
  simp [RegEnv.set, h]

/-- Exact count of live boxes below frontier `n`. -/
def countLive (cells : Addr → Option (List Val)) : Nat → Nat
  | 0 => 0
  | n + 1 => countLive cells n + match cells n with | some _ => 1 | none => 0

theorem countLive_congr {c1 c2 : Addr → Option (List Val)} {n : Nat}
    (h : ∀ a : Nat, a < n → c1 a = c2 a) :
    countLive c1 n = countLive c2 n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [countLive]
      rw [ih (fun a ha => h a (Nat.lt_succ_of_lt ha)), h k (Nat.lt_succ_self k)]

theorem countLive_pos_of_some {cells : Addr → Option (List Val)} {n a : Nat} {fs : List Val}
    (hlt : a < n) (hs : cells a = some fs) :
    1 ≤ countLive cells n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero a hlt)
  | succ k ih =>
      simp only [countLive]
      by_cases hak : a = k
      · subst hak; rw [hs]; exact Nat.le_add_left 1 _
      · have hlt' : a < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hak
        exact Nat.le_trans (ih hlt') (Nat.le_add_right _ _)

theorem countLive_zero_all_none {cells : Addr → Option (List Val)} {n : Nat}
    (hz : countLive cells n = 0) :
    ∀ a : Nat, a < n → cells a = none := by
  intro a hlt
  cases hc : cells a with
  | none => rfl
  | some fs =>
      have hpos := countLive_pos_of_some hlt hc
      rw [hz] at hpos
      exact False.elim (Nat.not_succ_le_zero 0 hpos)

theorem countLive_alloc (cells : Addr → Option (List Val)) (n : Nat) (fs : List Val) :
    countLive (fun x => if x = n then some fs else cells x) (n + 1) =
    countLive cells n + 1 := by
  simp only [countLive, ↓reduceIte]
  rw [countLive_congr (c2 := cells) (fun a ha => by simp [Nat.ne_of_lt ha])]

theorem countLive_drop {cells : Addr → Option (List Val)} {n a : Nat} {fs : List Val}
    (hlt : a < n) (hs : cells a = some fs) :
    countLive (fun x => if x = a then none else cells x) n =
    countLive cells n - 1 := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero a hlt)
  | succ k ih =>
      simp only [countLive]
      by_cases hak : a = k
      · subst hak
        simp only [↓reduceIte, hs]
        rw [countLive_congr (c2 := cells) (fun x hx => by simp [Nat.ne_of_lt hx])]
        exact (Nat.add_sub_cancel _ 1).symm
      · have hlt' : a < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hak
        have hpos : 1 ≤ countLive cells k := countLive_pos_of_some hlt' hs
        have hne : k ≠ a := Ne.symm hak
        simp only [hne, ↓reduceIte]
        rw [ih hlt']
        cases cells k with
        | none => rfl
        | some _ => omega

/-- Heap storing immutable field-list boxes, fresh address frontier, and exact live count. -/
structure Heap where
  cells : Addr → Option (List Val)
  nextAddr : Addr
  liveCount : Nat

def Heap.empty : Heap :=
  { cells := fun _ => none, nextAddr := 0, liveCount := 0 }

/-- Well-formedness: freshness frontier + exact live-count accuracy (`liveCount = countLive`). -/
structure Heap.WellFormed (h : Heap) : Prop where
  fresh : ∀ a : Nat, a ≥ h.nextAddr → h.cells a = none
  liveAccurate : h.liveCount = countLive h.cells h.nextAddr

theorem Heap.empty_wellFormed : Heap.empty.WellFormed where
  fresh := fun _ _ => rfl
  liveAccurate := rfl

/-- Zero-leak semantic characterization: `liveCount = 0` means zero live boxes anywhere in heap. -/
theorem Heap.liveCount_zero_all_none {h : Heap} (hwf : h.WellFormed) (hz : h.liveCount = 0) :
    ∀ a : Nat, h.cells a = none := by
  intro a
  by_cases hlt : a < h.nextAddr
  · exact countLive_zero_all_none (hwf.liveAccurate.symm.trans hz) a hlt
  · exact hwf.fresh a (Nat.le_of_not_lt hlt)

theorem Heap.liveCount_pos_of_some {h : Heap} (hwf : h.WellFormed) {a : Nat} {fs : List Val}
    (hs : h.cells a = some fs) : 1 ≤ h.liveCount := by
  have hlt : a < h.nextAddr :=
    match Nat.lt_or_ge a h.nextAddr with
    | .inl hlt => hlt
    | .inr hge => by
        have hnone := hwf.fresh a hge
        rw [hs] at hnone; cases hnone
  rw [hwf.liveAccurate]
  exact countLive_pos_of_some hlt hs

/-- Allocate a new heap box with `fields`, returning `(addr, heap')`. -/
def Heap.alloc (h : Heap) (fields : List Val) : Addr × Heap :=
  let a := h.nextAddr
  (a, {
    cells := fun x => if x = a then some fields else h.cells x
    nextAddr := h.nextAddr + 1
    liveCount := h.liveCount + 1
  })

/-- Read field `idx` from live box at `a`. -/
def Heap.get (h : Heap) (a : Addr) (idx : FieldIdx) : Option Val :=
  match h.cells a with
  | some fs => fs[idx]?
  | none => none

/-- Drop (free) a live box at `a`, decrementing `liveCount` by 1. -/
def Heap.drop (h : Heap) (a : Addr) : Option Heap :=
  match h.cells a with
  | some _ =>
      some {
        cells := fun x => if x = a then none else h.cells x
        nextAddr := h.nextAddr
        liveCount := h.liveCount - 1
      }
  | none => none

theorem Heap.alloc_wellFormed (h : Heap) (fs : List Val) (hwf : h.WellFormed) :
    (h.alloc fs).2.WellFormed where
  fresh := by
    intro a ha
    simp only [Heap.alloc] at ha ⊢
    have hne : a ≠ h.nextAddr := Nat.ne_of_gt ha
    have hge : a ≥ h.nextAddr := Nat.le_of_succ_le ha
    simp [hne, hwf.fresh a hge]
  liveAccurate := by
    simp only [Heap.alloc]
    rw [countLive_alloc, hwf.liveAccurate]

theorem Heap.drop_wellFormed (h h' : Heap) (a : Addr) (hwf : h.WellFormed)
    (hdrop : h.drop a = some h') : h'.WellFormed := by
  unfold Heap.drop at hdrop
  cases hcell : h.cells a with
  | none => simp [hcell] at hdrop
  | some fs =>
      simp only [hcell, Option.some.injEq] at hdrop
      subst hdrop
      have hlt : a < h.nextAddr :=
        match Nat.lt_or_ge a h.nextAddr with
        | .inl hlt => hlt
        | .inr hge => by
            have hnone := hwf.fresh a hge
            rw [hcell] at hnone; cases hnone
      refine ⟨?_, ?_⟩
      · intro x hx
        by_cases hxa : x = a
        · simp [hxa]
        · simp [hxa, hwf.fresh x hx]
      · simp only [countLive_drop hlt hcell, hwf.liveAccurate]

theorem Heap.alloc_get_same (h : Heap) (fs : List Val) (idx : FieldIdx) :
    (h.alloc fs).2.get (h.alloc fs).1 idx = fs[idx]? := by
  simp [Heap.alloc, Heap.get]

theorem Heap.alloc_get_other (h : Heap) (fs : List Val) (a : Addr) (idx : FieldIdx)
    (hne : a ≠ h.nextAddr) :
    (h.alloc fs).2.get a idx = h.get a idx := by
  simp [Heap.alloc, Heap.get, hne]

theorem Heap.alloc_drop_liveCount (h : Heap) (fs : List Val) :
    ∃ h', (h.alloc fs).2.drop (h.alloc fs).1 = some h' ∧ h'.liveCount = h.liveCount := by
  refine ⟨{ cells := fun x => if x = h.nextAddr then none else (h.alloc fs).2.cells x
            nextAddr := h.nextAddr + 1
            liveCount := h.liveCount }, ?_, rfl⟩
  simp only [Heap.alloc, Heap.drop, ↓reduceIte, Nat.add_sub_cancel]
  rfl

/-- Association-list lookup with `DecidableEq`. -/
def lookupAssoc {α β : Type} [DecidableEq α] (k : α) : List (α × β) → Option β
  | [] => none
  | (k', v) :: rest => if k = k' then some v else lookupAssoc k rest

/-- Key uniqueness predicate for association lists. -/
def UniqueKeys {α β : Type} [DecidableEq α] : List (α × β) → Prop
  | [] => True
  | (k, _) :: rest => lookupAssoc k rest = none ∧ UniqueKeys rest

theorem lookupAssoc_append_left {α β : Type} [DecidableEq α] (k : α) (xs ys : List (α × β))
    (v : β) (h : lookupAssoc k xs = some v) :
    lookupAssoc k (xs ++ ys) = some v := by
  induction xs with
  | nil => simp [lookupAssoc] at h
  | cons p rest ih =>
      rcases p with ⟨k', v'⟩
      simp only [List.cons_append, lookupAssoc] at h ⊢
      by_cases hk : k = k'
      · simp [hk] at h ⊢; exact h
      · simp [hk] at h ⊢; exact ih h

theorem lookupAssoc_append_right {α β : Type} [DecidableEq α] (k : α) (xs ys : List (α × β))
    (h : lookupAssoc k xs = none) :
    lookupAssoc k (xs ++ ys) = lookupAssoc k ys := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨k', v'⟩
      simp only [List.cons_append, lookupAssoc] at h ⊢
      by_cases hk : k = k'
      · simp [hk] at h
      · simp [hk] at h ⊢; exact ih h

theorem lookupAssoc_map_inj {α β γ δ : Type} [DecidableEq α] [DecidableEq γ]
    (f : α → γ) (hf : ∀ x y, f x = f y → x = y) (g : β → δ)
    (k : α) (xs : List (α × β)) :
    lookupAssoc (f k) (xs.map (fun p => (f p.1, g p.2))) = (lookupAssoc k xs).map g := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨k', v'⟩
      simp only [List.map_cons, lookupAssoc]
      by_cases hk : k = k'
      · subst hk; simp
      · have hfk : f k ≠ f k' := fun h => hk (hf k k' h)
        simp [hk, hfk, ih]

theorem lookupAssoc_map_val {α β γ : Type} [DecidableEq α] (g : β → γ)
    (k : α) (xs : List (α × β)) :
    lookupAssoc k (xs.map (fun p => (p.1, g p.2))) = (lookupAssoc k xs).map g :=
  lookupAssoc_map_inj id (fun _ _ h => h) g k xs

theorem lookupAssoc_mem {α β : Type} [DecidableEq α] {k : α} {v : β} {xs : List (α × β)}
    (h : lookupAssoc k xs = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp [lookupAssoc] at h
  | cons p rest ih =>
      rcases p with ⟨k', v'⟩
      simp only [lookupAssoc] at h
      by_cases hk : k = k'
      · subst hk
        simp at h
        subst h
        exact List.Mem.head _
      · simp [hk] at h
        exact List.Mem.tail _ (ih h)

/-- Evaluate a list of registers in `env`. -/
def evalRegs (env : RegEnv) : List VReg → Option (List Val)
  | [] => some []
  | r :: rs =>
      match env r, evalRegs env rs with
      | some v, some vs => some (v :: vs)
      | _, _ => none

theorem evalRegs_length {env : RegEnv} {rs : List VReg} {vs : List Val}
    (h : evalRegs env rs = some vs) : vs.length = rs.length := by
  induction rs generalizing vs with
  | nil =>
      simp only [evalRegs, Option.some.injEq] at h
      subst h; rfl
  | cons r rest ih =>
      simp only [evalRegs] at h
      cases hr : env r with
      | none => simp [hr] at h
      | some v =>
          cases hrest : evalRegs env rest with
          | none => simp [hr, hrest] at h
          | some vs' =>
              simp [hr, hrest] at h
              subst h
              simp [ih hrest]

/-- Bind formal parameter registers to argument values left-to-right. -/
def bindParams (base : RegEnv) : List VReg → List Val → RegEnv
  | [], _ => base
  | _, [] => base
  | p :: ps, v :: vs => bindParams (base.set p v) ps vs

/-! ============================================================================
    Part 2: Multi-Block SSA CFG, PHI Nodes, Box Ops, & Big-Step Semantics
    ============================================================================ -/

inductive BinOp : Type where
  | add
  | sub
  | mul
  | eq
  | lt
  deriving DecidableEq, Repr

def evalBinOp : BinOp → Val → Val → Option Val
  | .add, .int a, .int b => some (.int (a + b))
  | .sub, .int a, .int b => some (.int (a - b))
  | .mul, .int a, .int b => some (.int (a * b))
  | .eq,  .int a, .int b => some (.bool (a == b))
  | .lt,  .int a, .int b => some (.bool (decide (a < b)))
  | _, _, _ => none

/-- SSA instructions including heap box allocation, field projection, drop, and direct calls. -/
inductive Inst : Type where
  | constInt (dst : VReg) (n : Int)
  | constBool (dst : VReg) (b : Bool)
  | copy (dst : VReg) (src : VReg)
  | binOp (dst : VReg) (op : BinOp) (lhs rhs : VReg)
  | boxAlloc (dst : VReg) (fields : List VReg)
  | boxGet (dst : VReg) (boxReg : VReg) (idx : FieldIdx)
  | boxDrop (boxReg : VReg)
  | call (dst : VReg) (callee : FuncId) (args : List VReg)
  deriving DecidableEq, Repr

/-- SSA PHI node merging values from predecessor blocks. -/
structure PhiNode where
  dst : VReg
  incoming : List (BlockId × VReg)
  deriving DecidableEq, Repr

/-- Basic block terminators. -/
inductive Term : Type where
  | jmp (target : BlockId)
  | br (cond : VReg) (tTarget fTarget : BlockId)
  | ret (val : VReg)
  deriving DecidableEq, Repr

/-- Basic block: parallel PHI nodes, sequential instructions, and a terminator. -/
structure BasicBlock where
  phis : List PhiNode
  insts : List Inst
  term : Term
  deriving DecidableEq, Repr

/-- Multi-block CFG with entry block ID and association list of basic blocks. -/
structure CFG where
  params : List VReg
  entry : BlockId
  blocks : List (BlockId × BasicBlock)
  deriving DecidableEq, Repr

def CFG.getBlock (cfg : CFG) (b : BlockId) : Option BasicBlock :=
  lookupAssoc b cfg.blocks

/-- Program mapping function IDs to CFGs. -/
abbrev Prog := FuncId → Option CFG

/-- Evaluate one PHI node given predecessor `pred` and pre-PHI environment `env`. -/
def evalPhi (pred : BlockId) (env : RegEnv) (p : PhiNode) : Option (VReg × Val) :=
  match lookupAssoc pred p.incoming with
  | some src =>
      match env src with
      | some v => some (p.dst, v)
      | none => none
  | none => none

/-- Evaluate all PHI nodes in parallel against the pre-PHI environment `baseEnv`. -/
def evalPhiList (pred : BlockId) (baseEnv : RegEnv) : List PhiNode → Option (List (VReg × Val))
  | [] => some []
  | p :: ps =>
      match evalPhi pred baseEnv p, evalPhiList pred baseEnv ps with
      | some kv, some rest => some (kv :: rest)
      | _, _ => none

/-- Apply a list of `(dst, val)` updates to `env`. -/
def applyUpdates (env : RegEnv) : List (VReg × Val) → RegEnv
  | [] => env
  | (r, v) :: rest => applyUpdates (env.set r v) rest

/-- Parallel-copy PHI block evaluation. -/
def evalPhis (pred : BlockId) (env : RegEnv) (phis : List PhiNode) : Option RegEnv :=
  match evalPhiList pred env phis with
  | some ups => some (applyUpdates env ups)
  | none => none

@[simp] theorem evalPhis_nil (pred : BlockId) (env : RegEnv) :
    evalPhis pred env [] = some env := rfl

/-- Evaluate a block terminator to either the next block (`Sum.inl`) or return value (`Sum.inr`). -/
def evalTerm (env : RegEnv) : Term → Option (Sum BlockId Val)
  | .jmp t => some (.inl t)
  | .br c t f =>
      match env c with
      | some (.bool true) => some (.inl t)
      | some (.bool false) => some (.inl f)
      | _ => none
  | .ret r =>
      match env r with
      | some v => some (.inr v)
      | none => none

-- Relational big-step semantics for instructions, instruction lists, CFG steps, and calls.
mutual
  /-- Big-step evaluation of a single SSA instruction. -/
  inductive EvalInst (prog : Prog) : Inst → RegEnv → Heap → RegEnv → Heap → Prop where
    | constInt (dst : VReg) (n : Int) (env : RegEnv) (h : Heap) :
        EvalInst prog (.constInt dst n) env h (env.set dst (.int n)) h
    | constBool (dst : VReg) (b : Bool) (env : RegEnv) (h : Heap) :
        EvalInst prog (.constBool dst b) env h (env.set dst (.bool b)) h
    | copy (dst src : VReg) (env : RegEnv) (h : Heap) (v : Val)
        (hsrc : env src = some v) :
        EvalInst prog (.copy dst src) env h (env.set dst v) h
    | binOp (dst : VReg) (op : BinOp) (lhs rhs : VReg) (env : RegEnv) (h : Heap)
        (v1 v2 v : Val)
        (hl : env lhs = some v1) (hr : env rhs = some v2)
        (hop : evalBinOp op v1 v2 = some v) :
        EvalInst prog (.binOp dst op lhs rhs) env h (env.set dst v) h
    | boxAlloc (dst : VReg) (fields : List VReg) (env : RegEnv) (h : Heap)
        (vals : List Val)
        (hvals : evalRegs env fields = some vals) :
        EvalInst prog (.boxAlloc dst fields) env h
          (env.set dst (.ptr (h.alloc vals).1)) (h.alloc vals).2
    | boxGet (dst boxReg : VReg) (idx : FieldIdx) (env : RegEnv) (h : Heap)
        (a : Addr) (v : Val)
        (hptr : env boxReg = some (.ptr a))
        (hget : h.get a idx = some v) :
        EvalInst prog (.boxGet dst boxReg idx) env h (env.set dst v) h
    | boxDrop (boxReg : VReg) (env : RegEnv) (h h' : Heap) (a : Addr)
        (hptr : env boxReg = some (.ptr a))
        (hdrop : h.drop a = some h') :
        EvalInst prog (.boxDrop boxReg) env h env h'
    | call (dst : VReg) (fid : FuncId) (args : List VReg) (env : RegEnv) (h h' : Heap)
        (callee : CFG) (argVals : List Val) (retVal : Val)
        (hcal : prog fid = some callee)
        (hargs : evalRegs env args = some argVals)
        (hlen : args.length = callee.params.length)
        (heval : EvalCFG prog callee argVals h retVal h') :
        EvalInst prog (.call dst fid args) env h (env.set dst retVal) h'

  /-- Big-step evaluation of a sequence of SSA instructions. -/
  inductive EvalInsts (prog : Prog) : List Inst → RegEnv → Heap → RegEnv → Heap → Prop where
    | nil (env : RegEnv) (h : Heap) :
        EvalInsts prog [] env h env h
    | cons (i : Inst) (is : List Inst) (env env1 env2 : RegEnv) (h h1 h2 : Heap)
        (hi : EvalInst prog i env h env1 h1)
        (his : EvalInsts prog is env1 h1 env2 h2) :
        EvalInsts prog (i :: is) env h env2 h2

  /-- Multi-block CFG evaluation from block `cur` with optional predecessor `pred`. -/
  inductive EvalSteps (prog : Prog) :
      CFG → BlockId → Option BlockId → RegEnv → Heap → Val → Heap → Prop where
    | retStep (cfg : CFG) (cur : BlockId) (pred : Option BlockId) (blk : BasicBlock)
        (env envPhi envEnd : RegEnv) (h hEnd : Heap) (r : VReg) (retVal : Val)
        (hblk : cfg.getBlock cur = some blk)
        (hphi : match pred with
                | none => blk.phis = [] ∧ envPhi = env
                | some p => evalPhis p env blk.phis = some envPhi)
        (hinsts : EvalInsts prog blk.insts envPhi h envEnd hEnd)
        (hterm : blk.term = .ret r)
        (hret : envEnd r = some retVal) :
        EvalSteps prog cfg cur pred env h retVal hEnd
    | jmpStep (cfg : CFG) (cur next : BlockId) (pred : Option BlockId) (blk : BasicBlock)
        (env envPhi envEnd : RegEnv) (h hEnd hFinal : Heap) (retVal : Val)
        (hblk : cfg.getBlock cur = some blk)
        (hphi : match pred with
                | none => blk.phis = [] ∧ envPhi = env
                | some p => evalPhis p env blk.phis = some envPhi)
        (hinsts : EvalInsts prog blk.insts envPhi h envEnd hEnd)
        (hterm : evalTerm envEnd blk.term = some (.inl next))
        (hcont : EvalSteps prog cfg next (some cur) envEnd hEnd retVal hFinal) :
        EvalSteps prog cfg cur pred env h retVal hFinal

  /-- Top-level CFG invocation from `cfg.entry` with formal parameters bound to `argVals`. -/
  inductive EvalCFG (prog : Prog) :
      CFG → List Val → Heap → Val → Heap → Prop where
    | intro (cfg : CFG) (argVals : List Val) (h : Heap) (retVal : Val) (h' : Heap)
        (hsteps : EvalSteps prog cfg cfg.entry none
                        (bindParams RegEnv.empty cfg.params argVals) h retVal h') :
        EvalCFG prog cfg argVals h retVal h'
end

theorem EvalInsts.append {prog : Prog} {is1 is2 : List Inst}
    {env env1 env2 : RegEnv} {h h1 h2 : Heap}
    (h1e : EvalInsts prog is1 env h env1 h1)
    (h2e : EvalInsts prog is2 env1 h1 env2 h2) :
    EvalInsts prog (is1 ++ is2) env h env2 h2 := by
  induction is1 generalizing env h with
  | nil =>
      cases h1e
      exact h2e
  | cons i rest ih =>
      cases h1e with
      | cons _ _ _ envM _ _ hM _ hi hrest =>
          exact .cons i _ _ _ _ _ _ _ hi (ih hrest)

theorem EvalInsts.split {prog : Prog} {is1 is2 : List Inst}
    {env env2 : RegEnv} {h h2 : Heap}
    (he : EvalInsts prog (is1 ++ is2) env h env2 h2) :
    ∃ env1 h1, EvalInsts prog is1 env h env1 h1 ∧ EvalInsts prog is2 env1 h1 env2 h2 := by
  induction is1 generalizing env h with
  | nil => exact ⟨env, h, .nil env h, he⟩
  | cons i rest ih =>
      cases he with
      | cons _ _ _ env1 _ _ h1 _ hi hrest =>
          rcases ih hrest with ⟨envM, hM, h1m, h2m⟩
          exact ⟨envM, hM, .cons i rest _ _ _ _ _ _ hi h1m, h2m⟩

/-- Executable single-instruction evaluator parameterized by a call handler. -/
def runInstWith (evalCall : FuncId → List Val → Heap → Option (Val × Heap))
    (i : Inst) (env : RegEnv) (h : Heap) : Option (RegEnv × Heap) :=
  match i with
  | .constInt dst n => some (env.set dst (.int n), h)
  | .constBool dst b => some (env.set dst (.bool b), h)
  | .copy dst src =>
      match env src with
      | some v => some (env.set dst v, h)
      | none => none
  | .binOp dst op lhs rhs =>
      match env lhs, env rhs with
      | some v1, some v2 =>
          match evalBinOp op v1 v2 with
          | some v => some (env.set dst v, h)
          | none => none
      | _, _ => none
  | .boxAlloc dst fields =>
      match evalRegs env fields with
      | some vals =>
          let (a, h') := h.alloc vals
          some (env.set dst (.ptr a), h')
      | none => none
  | .boxGet dst boxReg idx =>
      match env boxReg with
      | some (.ptr a) =>
          match h.get a idx with
          | some v => some (env.set dst v, h)
          | none => none
      | _ => none
  | .boxDrop boxReg =>
      match env boxReg with
      | some (.ptr a) =>
          match h.drop a with
          | some h' => some (env, h')
          | none => none
      | _ => none
  | .call dst fid args =>
      match evalRegs env args with
      | some argVals =>
          match evalCall fid argVals h with
          | some (retVal, h') => some (env.set dst retVal, h')
          | none => none
      | none => none

/-- Executable instruction-list evaluator parameterized by a call handler. -/
def runInstsWith (evalCall : FuncId → List Val → Heap → Option (Val × Heap)) :
    List Inst → RegEnv → Heap → Option (RegEnv × Heap)
  | [], env, h => some (env, h)
  | i :: is, env, h =>
      match runInstWith evalCall i env h with
      | some (env1, h1) => runInstsWith evalCall is env1 h1
      | none => none

/-- Structurally recursive fuel-bounded multi-block CFG evaluator (kernel-reducible for `decide`). -/
def runSteps (prog : Prog) :
    Nat → CFG → BlockId → Option BlockId → RegEnv → Heap → Option (Val × Heap)
  | 0, _, _, _, _, _ => none
  | fuel + 1, cfg, cur, pred, env, h =>
      match cfg.getBlock cur with
      | none => none
      | some blk =>
          let envPhiOpt :=
            match pred with
            | none => if blk.phis.isEmpty then some env else none
            | some p => evalPhis p env blk.phis
          match envPhiOpt with
          | none => none
          | some envPhi =>
              let evalCall (fid : FuncId) (argVals : List Val) (hc : Heap) : Option (Val × Heap) :=
                match prog fid with
                | some callee =>
                    if argVals.length == callee.params.length then
                      runSteps prog fuel callee callee.entry none
                        (bindParams RegEnv.empty callee.params argVals) hc
                    else none
                | none => none
              match runInstsWith evalCall blk.insts envPhi h with
              | none => none
              | some (envEnd, hEnd) =>
                  match blk.term with
                  | .ret r =>
                      match envEnd r with
                      | some v => some (v, hEnd)
                      | none => none
                  | _ =>
                      match evalTerm envEnd blk.term with
                      | some (.inl next) => runSteps prog fuel cfg next (some cur) envEnd hEnd
                      | _ => none

/-- Executable top-level CFG evaluator. -/
def runCFG (prog : Prog) (fuel : Nat) (cfg : CFG) (argVals : List Val) (h : Heap) :
    Option (Val × Heap) :=
  runSteps prog fuel cfg cfg.entry none (bindParams RegEnv.empty cfg.params argVals) h

/-- Convenience projection returning `(returnValue, finalLiveCount)` for `decide` checks. -/
def runCFGResult (prog : Prog) (fuel : Nat) (cfg : CFG) (argVals : List Val) :
    Option (Val × Nat) :=
  (runCFG prog fuel cfg argVals Heap.empty).map fun (v, h) => (v, h.liveCount)

/-! ============================================================================
    Part 3: Multi-Block Helper Inlining with Fresh Renaming & PHI Splicing
    ============================================================================ -/

/-- Shift a callee virtual register by `+ vOff`. -/
def shiftVReg (vOff : Nat) (r : VReg) : VReg := r + vOff

/-- Shift a callee block ID by `+ bOff + 1` (reserving `bOff` for the PHI merge block). -/
def shiftBlock (bOff : Nat) (b : BlockId) : BlockId := b + bOff + 1

theorem shiftVReg_inj (vOff x y : Nat) (h : shiftVReg vOff x = shiftVReg vOff y) : x = y := by
  unfold shiftVReg at h
  exact Nat.add_right_cancel h

theorem shiftBlock_inj (bOff x y : Nat) (h : shiftBlock bOff x = shiftBlock bOff y) : x = y := by
  unfold shiftBlock at h
  exact Nat.add_right_cancel (Nat.add_right_cancel h)

theorem ne_shiftVReg_of_lt {vOff c r : Nat} (hc : c < vOff) : c ≠ shiftVReg vOff r := by
  unfold shiftVReg
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hc (Nat.le_add_left vOff r))

theorem shiftBlock_ne_merge (bOff b : Nat) : shiftBlock bOff b ≠ bOff := by
  unfold shiftBlock
  have h1 : bOff < b + bOff + 1 := Nat.lt_succ_of_le (Nat.le_add_left bOff b)
  exact Nat.ne_of_gt h1

theorem shiftBlock_ge_merge (bOff b : Nat) : shiftBlock bOff b ≥ bOff := by
  unfold shiftBlock
  exact Nat.le_succ_of_le (Nat.le_add_left bOff b)

/-- Rename all vregs in an instruction by `+ vOff`. -/
def renameInst (vOff : Nat) : Inst → Inst
  | .constInt dst n => .constInt (shiftVReg vOff dst) n
  | .constBool dst b => .constBool (shiftVReg vOff dst) b
  | .copy dst src => .copy (shiftVReg vOff dst) (shiftVReg vOff src)
  | .binOp dst op l r => .binOp (shiftVReg vOff dst) op (shiftVReg vOff l) (shiftVReg vOff r)
  | .boxAlloc dst fs => .boxAlloc (shiftVReg vOff dst) (fs.map (shiftVReg vOff))
  | .boxGet dst b idx => .boxGet (shiftVReg vOff dst) (shiftVReg vOff b) idx
  | .boxDrop b => .boxDrop (shiftVReg vOff b)
  | .call dst fid args => .call (shiftVReg vOff dst) fid (args.map (shiftVReg vOff))

/-- Rename a callee PHI node's destination and incoming `(block, vreg)` edges. -/
def renamePhi (vOff bOff : Nat) (p : PhiNode) : PhiNode :=
  { dst := shiftVReg vOff p.dst
    incoming := p.incoming.map (fun e => (shiftBlock bOff e.1, shiftVReg vOff e.2)) }

/-- Rename a callee terminator, redirecting every `Term.ret _` to `Term.jmp mergeBlk`. -/
def renameCalleeTerm (vOff bOff mergeBlk : Nat) : Term → Term
  | .jmp t => .jmp (shiftBlock bOff t)
  | .br c t f => .br (shiftVReg vOff c) (shiftBlock bOff t) (shiftBlock bOff f)
  | .ret _ => .jmp mergeBlk

/-- Rename a callee basic block for splicing into the caller CFG. -/
def renameCalleeBlock (vOff bOff mergeBlk : Nat) (blk : BasicBlock) : BasicBlock :=
  { phis := blk.phis.map (renamePhi vOff bOff)
    insts := blk.insts.map (renameInst vOff)
    term := renameCalleeTerm vOff bOff mergeBlk blk.term }

/-- Collect `(shiftedRetBlock, shiftedRetReg)` edges for the merge block's return-value PHI. -/
def collectRetIncoming (vOff bOff : Nat) : List (BlockId × BasicBlock) → List (BlockId × VReg)
  | [] => []
  | (b, blk) :: rest =>
      match blk.term with
      | .ret r => (shiftBlock bOff b, shiftVReg vOff r) :: collectRetIncoming vOff bOff rest
      | _ => collectRetIncoming vOff bOff rest

/-- Remap a single predecessor ID `oldPred ↦ newPred` in a caller PHI node. -/
def remapPhiPred (oldPred newPred : BlockId) (p : PhiNode) : PhiNode :=
  { dst := p.dst
    incoming := p.incoming.map (fun e => (if e.1 = oldPred then newPred else e.1, e.2)) }

/-- Build argument copy instructions binding caller `argRegs` into shifted callee `params`. -/
def buildArgCopies (vOff : Nat) : List VReg → List VReg → List Inst
  | [], _ => []
  | _, [] => []
  | p :: ps, a :: as => .copy (shiftVReg vOff p) a :: buildArgCopies vOff ps as

/-- Split of a caller basic block around a direct call site `(pre, dst, fid, args, post)`. -/
structure CallSiteSplit where
  callBlkId : BlockId
  preInsts : List Inst
  dst : VReg
  calleeId : FuncId
  argRegs : List VReg
  postInsts : List Inst
  origPhis : List PhiNode
  origTerm : Term

/-- Well-formedness of a `CallSiteSplit` against `caller` and `prog`. -/
def CallSiteSplit.Matches (prog : Prog) (caller callee : CFG) (site : CallSiteSplit) : Prop :=
  prog site.calleeId = some callee ∧
  caller.getBlock site.callBlkId =
    some { phis := site.origPhis
           insts := site.preInsts ++ [.call site.dst site.calleeId site.argRegs] ++ site.postInsts
           term := site.origTerm }

/-- Multi-block CFG inlining with fresh vreg/block renaming (`vOff`, `bOff`),
    return-value PHI merge block at `mergeBlk = bOff`, and caller PHI predecessor remapping. -/
def inlineCFG (caller callee : CFG) (site : CallSiteSplit) (vOff bOff : Nat) : CFG :=
  let mergeBlkId : BlockId := bOff
  let argCopies := buildArgCopies vOff callee.params site.argRegs
  let preBlock : BasicBlock :=
    { phis := site.origPhis.map (remapPhiPred site.callBlkId mergeBlkId)
      insts := site.preInsts ++ argCopies
      term := .jmp (shiftBlock bOff callee.entry) }
  let retPhi : PhiNode :=
    { dst := site.dst
      incoming := collectRetIncoming vOff bOff callee.blocks }
  let mergeBlock : BasicBlock :=
    { phis := [retPhi]
      insts := site.postInsts
      term := site.origTerm }
  let rewrittenCallerBlocks : List (BlockId × BasicBlock) :=
    caller.blocks.map fun (b, blk) =>
      if b = site.callBlkId then
        (b, preBlock)
      else
        (b, { phis := blk.phis.map (remapPhiPred site.callBlkId mergeBlkId)
              insts := blk.insts
              term := blk.term })
  let splicedCalleeBlocks : List (BlockId × BasicBlock) :=
    callee.blocks.map fun (b, blk) =>
      (shiftBlock bOff b, renameCalleeBlock vOff bOff mergeBlkId blk)
  { params := caller.params
    entry := caller.entry
    blocks := rewrittenCallerBlocks ++ [(mergeBlkId, mergeBlock)] ++ splicedCalleeBlocks }

/-- Every register read or written by an instruction is strictly below `vOff`. -/
def Inst.RegsBelow (vOff : Nat) : Inst → Prop
  | .constInt d _ => d < vOff
  | .constBool d _ => d < vOff
  | .copy d s => d < vOff ∧ s < vOff
  | .binOp d _ l r => d < vOff ∧ l < vOff ∧ r < vOff
  | .boxAlloc d fs => d < vOff ∧ ∀ r ∈ fs, r < vOff
  | .boxGet d b _ => d < vOff ∧ b < vOff
  | .boxDrop b => b < vOff
  | .call d _ args => d < vOff ∧ ∀ r ∈ args, r < vOff

def PhiNode.Bounds (vOff bOff : Nat) (p : PhiNode) : Prop :=
  p.dst < vOff ∧ ∀ e ∈ p.incoming, e.1 < bOff ∧ e.2 < vOff

def Term.RegsBelow (vOff : Nat) : Term → Prop
  | .jmp _ => True
  | .br c _ _ => c < vOff
  | .ret r => r < vOff

def BasicBlock.Bounds (vOff bOff : Nat) (blk : BasicBlock) : Prop :=
  (∀ p ∈ blk.phis, p.Bounds vOff bOff) ∧
  (∀ i ∈ blk.insts, i.RegsBelow vOff) ∧
  blk.term.RegsBelow vOff

def CFG.Bounds (vOff bOff : Nat) (cfg : CFG) : Prop :=
  (∀ r ∈ cfg.params, r < vOff) ∧
  cfg.entry < bOff ∧
  (∀ entry ∈ cfg.blocks, entry.1 < bOff ∧ entry.2.Bounds vOff bOff)

/-- Agreement on all caller registers `< vOff`. -/
def CallerAgree (vOff : Nat) (env1 env2 : RegEnv) : Prop :=
  ∀ r : Nat, r < vOff → env2 r = env1 r

/-- Extension agreement on shifted callee registers `r ↦ r + vOff`. -/
def ShiftAgree (vOff : Nat) (envCallee envInlined : RegEnv) : Prop :=
  ∀ r v, envCallee r = some v → envInlined (shiftVReg vOff r) = some v

theorem CallerAgree.refl (vOff : Nat) (env : RegEnv) : CallerAgree vOff env env :=
  fun _ _ => rfl

theorem CallerAgree.set_shifted {vOff : Nat} {env1 env2 : RegEnv}
    (h : CallerAgree vOff env1 env2) (r : VReg) (v : Val) :
    CallerAgree vOff env1 (env2.set (shiftVReg vOff r) v) := by
  intro c hc
  rw [RegEnv.set_other _ _ _ _ (ne_shiftVReg_of_lt hc)]
  exact h c hc

theorem CallerAgree.set_both {vOff : Nat} {env1 env2 : RegEnv}
    (h : CallerAgree vOff env1 env2) (r : VReg) (v : Val) :
    CallerAgree vOff (env1.set r v) (env2.set r v) := by
  intro c hc
  by_cases hcr : c = r
  · subst hcr; simp
  · simp [hcr, h c hc]

theorem ShiftAgree.empty (vOff : Nat) (envI : RegEnv) : ShiftAgree vOff RegEnv.empty envI := by
  intro r v h
  simp [RegEnv.empty] at h

theorem ShiftAgree.set_both {vOff : Nat} {envC envI : RegEnv}
    (h : ShiftAgree vOff envC envI) (r : VReg) (v : Val) :
    ShiftAgree vOff (envC.set r v) (envI.set (shiftVReg vOff r) v) := by
  intro x vx hx
  by_cases hxr : x = r
  · subst hxr
    simp only [RegEnv.set_same, Option.some.injEq] at hx
    subst hx
    simp
  · rw [RegEnv.set_other _ _ _ _ hxr] at hx
    have hne : shiftVReg vOff x ≠ shiftVReg vOff r := fun heq => hxr (shiftVReg_inj vOff x r heq)
    rw [RegEnv.set_other _ _ _ _ hne]
    exact h x vx hx

theorem evalRegs_of_callerAgree {vOff : Nat} {env1 env2 : RegEnv}
    (h : CallerAgree vOff env1 env2) {rs : List VReg} (hb : ∀ r ∈ rs, r < vOff) :
    evalRegs env2 rs = evalRegs env1 rs := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
      simp only [evalRegs]
      rw [h r (hb r (List.Mem.head _))]
      rw [ih (fun x hx => hb x (List.Mem.tail _ hx))]

theorem evalRegs_of_shiftAgree {vOff : Nat} {envC envI : RegEnv}
    (h : ShiftAgree vOff envC envI) {rs : List VReg} {vals : List Val}
    (he : evalRegs envC rs = some vals) :
    evalRegs envI (rs.map (shiftVReg vOff)) = some vals := by
  induction rs generalizing vals with
  | nil =>
      simp only [evalRegs, Option.some.injEq] at he
      subst he; rfl
  | cons r rest ih =>
      simp only [evalRegs] at he
      cases hr : envC r with
      | none => simp [hr] at he
      | some v =>
          cases hrest : evalRegs envC rest with
          | none => simp [hr, hrest] at he
          | some vs =>
              simp [hr, hrest] at he
              subst he
              simp only [List.map_cons, evalRegs, h r v hr, ih hrest]

theorem evalArgCopies_spec {prog : Prog} {vOff : Nat}
    (params argRegs : List VReg) (argVals : List Val)
    (env0 envI0 : RegEnv) (h : Heap) (envC0 : RegEnv)
    (hca : CallerAgree vOff env0 envI0)
    (hsa : ShiftAgree vOff envC0 envI0)
    (hargs : evalRegs env0 argRegs = some argVals)
    (hargB : ∀ r ∈ argRegs, r < vOff)
    (hlen : argRegs.length = params.length) :
    ∃ envI1,
      EvalInsts prog (buildArgCopies vOff params argRegs) envI0 h envI1 h ∧
      CallerAgree vOff env0 envI1 ∧
      ShiftAgree vOff (bindParams envC0 params argVals) envI1 := by
  induction params generalizing argRegs argVals envI0 envC0 with
  | nil =>
      cases argRegs with
      | nil =>
          cases argVals with
          | nil => exact ⟨envI0, .nil envI0 h, hca, hsa⟩
          | cons _ _ => simp [evalRegs] at hargs
      | cons _ _ => simp at hlen
  | cons p ps ih =>
      cases argRegs with
      | nil => simp at hlen
      | cons a as =>
          simp only [evalRegs] at hargs
          cases ha : env0 a with
          | none => simp [ha] at hargs
          | some va =>
              cases has : evalRegs env0 as with
              | none => simp [ha, has] at hargs
              | some vas =>
                  simp [ha, has] at hargs
                  subst hargs
                  have haB : a < vOff := hargB a (List.Mem.head _)
                  have hasB : ∀ r ∈ as, r < vOff := fun r hr => hargB r (List.Mem.tail _ hr)
                  have haI : envI0 a = some va := by rw [hca a haB]; exact ha
                  have hstep : EvalInst prog (.copy (shiftVReg vOff p) a) envI0 h
                      (envI0.set (shiftVReg vOff p) va) h :=
                    .copy (shiftVReg vOff p) a envI0 h va haI
                  have hca1 : CallerAgree vOff env0 (envI0.set (shiftVReg vOff p) va) :=
                    hca.set_shifted p va
                  have hsa1 : ShiftAgree vOff (envC0.set p va) (envI0.set (shiftVReg vOff p) va) :=
                    hsa.set_both p va
                  have hlen' : as.length = ps.length := by simpa using hlen
                  rcases ih as vas (envI0.set (shiftVReg vOff p) va) (envC0.set p va)
                      hca1 hsa1 has hasB hlen' with ⟨envI2, hrest, hca2, hsa2⟩
                  exact ⟨envI2, .cons _ _ _ _ _ _ _ _ hstep hrest, hca2, hsa2⟩

theorem lookupAssoc_collectRetIncoming (vOff bOff : Nat)
    (blks : List (BlockId × BasicBlock)) (b : BlockId) (blk : BasicBlock) (r : VReg)
    (huniq : UniqueKeys blks)
    (hfind : lookupAssoc b blks = some blk)
    (hret : blk.term = .ret r) :
    lookupAssoc (shiftBlock bOff b) (collectRetIncoming vOff bOff blks) =
      some (shiftVReg vOff r) := by
  induction blks with
  | nil => simp [lookupAssoc] at hfind
  | cons entry rest ih =>
      rcases entry with ⟨b', blk'⟩
      rcases huniq with ⟨_, huniqRest⟩
      simp only [lookupAssoc] at hfind
      by_cases hb : b = b'
      · subst hb
        simp at hfind
        subst hfind
        simp [collectRetIncoming, hret, lookupAssoc]
      · simp [hb] at hfind
        have hne : shiftBlock bOff b ≠ shiftBlock bOff b' := fun heq => hb (shiftBlock_inj bOff b b' heq)
        unfold collectRetIncoming
        cases hterm' : blk'.term with
        | jmp _ => exact ih huniqRest hfind
        | br _ _ _ => exact ih huniqRest hfind
        | ret r' =>
            simp only [lookupAssoc, hne, ↓reduceIte]
            exact ih huniqRest hfind

theorem evalPhiList_renameCallee (vOff bOff : Nat) (pred : BlockId)
    (envC envI : RegEnv) (phis : List PhiNode) (ups : List (VReg × Val))
    (hsa : ShiftAgree vOff envC envI)
    (hphi : evalPhiList pred envC phis = some ups) :
    evalPhiList (shiftBlock bOff pred) envI (phis.map (renamePhi vOff bOff)) =
      some (ups.map (fun kv => (shiftVReg vOff kv.1, kv.2))) := by
  induction phis generalizing ups with
  | nil =>
      simp only [evalPhiList, Option.some.injEq] at hphi
      subst hphi; rfl
  | cons p ps ih =>
      simp only [evalPhiList] at hphi
      cases hp : evalPhi pred envC p with
      | none => simp [hp] at hphi
      | some kv =>
          cases hps : evalPhiList pred envC ps with
          | none => simp [hp, hps] at hphi
          | some rest =>
              simp [hp, hps] at hphi
              subst hphi
              unfold evalPhi at hp
              cases hlk : lookupAssoc pred p.incoming with
              | none => simp [hlk] at hp
              | some src =>
                  cases hv : envC src with
                  | none => simp [hlk, hv] at hp
                  | some val =>
                      simp [hlk, hv] at hp
                      subst hp
                      have hlk' : lookupAssoc (shiftBlock bOff pred)
                          (p.incoming.map (fun e => (shiftBlock bOff e.1, shiftVReg vOff e.2))) =
                          some (shiftVReg vOff src) := by
                        rw [lookupAssoc_map_inj (shiftBlock bOff) (shiftBlock_inj bOff)
                              (shiftVReg vOff) pred p.incoming]
                        simp [hlk]
                      have hp' : evalPhi (shiftBlock bOff pred) envI (renamePhi vOff bOff p) =
                          some (shiftVReg vOff p.dst, val) := by
                        unfold evalPhi renamePhi
                        rw [hlk']
                        dsimp only
                        rw [hsa src val hv]
                      simp only [List.map_cons, evalPhiList, hp', ih rest hps]

theorem applyUpdates_shiftAgree (vOff : Nat) (env0 envC envI : RegEnv)
    (ups : List (VReg × Val))
    (hca : CallerAgree vOff env0 envI)
    (hsa : ShiftAgree vOff envC envI) :
    CallerAgree vOff env0 (applyUpdates envI (ups.map (fun kv => (shiftVReg vOff kv.1, kv.2)))) ∧
    ShiftAgree vOff (applyUpdates envC ups)
      (applyUpdates envI (ups.map (fun kv => (shiftVReg vOff kv.1, kv.2)))) := by
  induction ups generalizing envC envI with
  | nil => exact ⟨hca, hsa⟩
  | cons kv rest ih =>
      rcases kv with ⟨r, v⟩
      simp only [List.map_cons, applyUpdates]
      exact ih (envC.set r v) (envI.set (shiftVReg vOff r) v)
        (hca.set_shifted r v) (hsa.set_both r v)

theorem applyUpdates_callerAgree (vOff : Nat) (env1 env2 : RegEnv) (ups : List (VReg × Val))
    (hca : CallerAgree vOff env1 env2) :
    CallerAgree vOff (applyUpdates env1 ups) (applyUpdates env2 ups) := by
  induction ups generalizing env1 env2 with
  | nil => exact hca
  | cons kv rest ih =>
      rcases kv with ⟨r, v⟩
      simp only [applyUpdates]
      exact ih (env1.set r v) (env2.set r v) (hca.set_both r v)

theorem lookupAssoc_remapPred {bOff : Nat} (oldPred p : Nat)
    (hp : p < bOff) (inc : List (BlockId × VReg)) (hinc : ∀ e ∈ inc, e.1 < bOff) :
    lookupAssoc (if p = oldPred then bOff else p)
      (inc.map fun e => (if e.1 = oldPred then bOff else e.1, e.2)) =
    lookupAssoc p inc := by
  induction inc with
  | nil => rfl
  | cons e rest ih =>
      rcases e with ⟨k, r⟩
      have hk : k < bOff := hinc (k, r) (List.Mem.head _)
      have hrest : ∀ x ∈ rest, x.1 < bOff := fun x hx => hinc x (List.Mem.tail _ hx)
      simp only [List.map_cons, lookupAssoc]
      by_cases hpk : p = k
      · subst hpk; simp
      · have hne : (if p = oldPred then bOff else p) ≠ (if k = oldPred then bOff else k) := by
          by_cases hpo : p = oldPred
          · by_cases hko : k = oldPred
            · exact absurd (hpo.trans hko.symm) hpk
            · simp [hpo, hko]; exact Nat.ne_of_gt hk
          · by_cases hko : k = oldPred
            · simp [hpo, hko]; exact Nat.ne_of_lt hp
            · simp [hpo, hko]; exact hpk
        simp [hpk, hne, ih hrest]

theorem evalPhiList_remapCaller {vOff bOff : Nat} (oldPred p : BlockId)
    (hp : p < bOff) (env1 env2 : RegEnv) (phis : List PhiNode)
    (hca : CallerAgree vOff env1 env2)
    (hB : ∀ phi ∈ phis, phi.Bounds vOff bOff) :
    evalPhiList (if p = oldPred then bOff else p) env2 (phis.map (remapPhiPred oldPred bOff)) =
    evalPhiList p env1 phis := by
  induction phis with
  | nil => rfl
  | cons phi rest ih =>
      have hphiB := hB phi (List.Mem.head _)
      have hrestB : ∀ q ∈ rest, q.Bounds vOff bOff := fun q hq => hB q (List.Mem.tail _ hq)
      simp only [List.map_cons, evalPhiList]
      have hlk : lookupAssoc (if p = oldPred then bOff else p) (remapPhiPred oldPred bOff phi).incoming =
          lookupAssoc p phi.incoming := by
        unfold remapPhiPred
        exact lookupAssoc_remapPred oldPred p hp phi.incoming (fun e he => (hphiB.2 e he).1)
      have hphiEq : evalPhi (if p = oldPred then bOff else p) env2 (remapPhiPred oldPred bOff phi) =
          evalPhi p env1 phi := by
        unfold evalPhi
        rw [hlk]
        cases hfind : lookupAssoc p phi.incoming with
        | none => rfl
        | some src =>
            have hsrcB : src < vOff := (hphiB.2 (p, src) (lookupAssoc_mem hfind)).2
            simp [remapPhiPred, hca src hsrcB]
      rw [hphiEq, ih hrestB]

theorem evalInst_callerAgree {prog : Prog} {vOff : Nat} {i : Inst}
    {env1 env1' env2 : RegEnv} {h h' : Heap}
    (hca : CallerAgree vOff env1 env2)
    (hB : i.RegsBelow vOff)
    (he : EvalInst prog i env1 h env1' h') :
    ∃ env2', EvalInst prog i env2 h env2' h' ∧ CallerAgree vOff env1' env2' := by
  cases he with
  | constInt d n _ _ =>
      exact ⟨env2.set d (.int n), .constInt d n env2 h, hca.set_both d _⟩
  | constBool d b _ _ =>
      exact ⟨env2.set d (.bool b), .constBool d b env2 h, hca.set_both d _⟩
  | copy d s _ _ v hsrc =>
      have hs : env2 s = some v := by rw [hca s hB.2]; exact hsrc
      exact ⟨env2.set d v, .copy d s env2 h v hs, hca.set_both d v⟩
  | binOp d op l r _ _ v1 v2 v hl hr hop =>
      have hl' : env2 l = some v1 := by rw [hca l hB.2.1]; exact hl
      have hr' : env2 r = some v2 := by rw [hca r hB.2.2]; exact hr
      exact ⟨env2.set d v, .binOp d op l r env2 h v1 v2 v hl' hr' hop, hca.set_both d v⟩
  | boxAlloc d fs _ _ vals hvals =>
      have hvals' : evalRegs env2 fs = some vals := by
        rw [evalRegs_of_callerAgree hca hB.2]; exact hvals
      exact ⟨env2.set d (.ptr (h.alloc vals).1),
        .boxAlloc d fs env2 h vals hvals', hca.set_both d _⟩
  | boxGet d b idx _ _ a v hptr hget =>
      have hptr' : env2 b = some (.ptr a) := by rw [hca b hB.2]; exact hptr
      exact ⟨env2.set d v, .boxGet d b idx env2 h a v hptr' hget, hca.set_both d v⟩
  | boxDrop b _ _ _ a hptr hdrop =>
      have hptr' : env2 b = some (.ptr a) := by rw [hca b hB]; exact hptr
      exact ⟨env2, .boxDrop b env2 h h' a hptr' hdrop, hca⟩
  | call d fid args _ _ _ callee argVals retVal hcal hargs hlen heval =>
      have hargs' : evalRegs env2 args = some argVals := by
        rw [evalRegs_of_callerAgree hca hB.2]; exact hargs
      exact ⟨env2.set d retVal,
        .call d fid args env2 h h' callee argVals retVal hcal hargs' hlen heval,
        hca.set_both d retVal⟩

theorem evalInsts_callerAgree {prog : Prog} {vOff : Nat} {is : List Inst}
    {env1 env1' env2 : RegEnv} {h h' : Heap}
    (hca : CallerAgree vOff env1 env2)
    (hB : ∀ i ∈ is, i.RegsBelow vOff)
    (he : EvalInsts prog is env1 h env1' h') :
    ∃ env2', EvalInsts prog is env2 h env2' h' ∧ CallerAgree vOff env1' env2' := by
  induction is generalizing env1 env2 h with
  | nil =>
      cases he
      exact ⟨env2, .nil env2 _, hca⟩
  | cons i rest ih =>
      cases he with
      | cons _ _ _ envM _ _ hM _ hi hrest =>
          rcases evalInst_callerAgree hca (hB i (List.Mem.head _)) hi with ⟨env2', hi', hca'⟩
          rcases ih hca' (fun x hx => hB x (List.Mem.tail _ hx)) hrest with ⟨env2'', hrest', hca''⟩
          exact ⟨env2'', .cons i rest _ _ _ _ _ _ hi' hrest', hca''⟩

theorem evalInst_renameCallee {prog : Prog} {vOff : Nat} {i : Inst}
    {env0 envC envC' envI : RegEnv} {h h' : Heap}
    (hca : CallerAgree vOff env0 envI)
    (hsa : ShiftAgree vOff envC envI)
    (he : EvalInst prog i envC h envC' h') :
    ∃ envI',
      EvalInst prog (renameInst vOff i) envI h envI' h' ∧
      CallerAgree vOff env0 envI' ∧
      ShiftAgree vOff envC' envI' := by
  cases he with
  | constInt dst n _ _ =>
      exact ⟨envI.set (shiftVReg vOff dst) (.int n),
        .constInt _ n envI h, hca.set_shifted dst _, hsa.set_both dst _⟩
  | constBool dst b _ _ =>
      exact ⟨envI.set (shiftVReg vOff dst) (.bool b),
        .constBool _ b envI h, hca.set_shifted dst _, hsa.set_both dst _⟩
  | copy dst src _ _ v hsrc =>
      exact ⟨envI.set (shiftVReg vOff dst) v,
        .copy _ _ envI h v (hsa src v hsrc),
        hca.set_shifted dst v, hsa.set_both dst v⟩
  | binOp dst op l r _ _ v1 v2 v hl hr hop =>
      exact ⟨envI.set (shiftVReg vOff dst) v,
        .binOp _ op _ _ envI h v1 v2 v (hsa l v1 hl) (hsa r v2 hr) hop,
        hca.set_shifted dst v, hsa.set_both dst v⟩
  | boxAlloc dst fs _ _ vals hvals =>
      exact ⟨envI.set (shiftVReg vOff dst) (.ptr (h.alloc vals).1),
        .boxAlloc _ _ envI h vals (evalRegs_of_shiftAgree hsa hvals),
        hca.set_shifted dst _, hsa.set_both dst _⟩
  | boxGet dst b idx _ _ a v hptr hget =>
      exact ⟨envI.set (shiftVReg vOff dst) v,
        .boxGet _ _ idx envI h a v (hsa b (.ptr a) hptr) hget,
        hca.set_shifted dst v, hsa.set_both dst v⟩
  | boxDrop b _ _ _ a hptr hdrop =>
      exact ⟨envI, .boxDrop _ envI h h' a (hsa b (.ptr a) hptr) hdrop, hca, hsa⟩
  | call dst fid args _ _ _ callee argVals retVal hcal hargs hlen heval =>
      have hlen' : (args.map (shiftVReg vOff)).length = callee.params.length := by
        simpa using hlen
      exact ⟨envI.set (shiftVReg vOff dst) retVal,
        .call _ fid _ envI h h' callee argVals retVal hcal
          (evalRegs_of_shiftAgree hsa hargs) hlen' heval,
        hca.set_shifted dst retVal, hsa.set_both dst retVal⟩

theorem evalInsts_renameCallee {prog : Prog} {vOff : Nat} {is : List Inst}
    {env0 envC envC' envI : RegEnv} {h h' : Heap}
    (hca : CallerAgree vOff env0 envI)
    (hsa : ShiftAgree vOff envC envI)
    (he : EvalInsts prog is envC h envC' h') :
    ∃ envI',
      EvalInsts prog (is.map (renameInst vOff)) envI h envI' h' ∧
      CallerAgree vOff env0 envI' ∧
      ShiftAgree vOff envC' envI' := by
  induction is generalizing envC envI h with
  | nil =>
      cases he
      exact ⟨envI, .nil envI _, hca, hsa⟩
  | cons i rest ih =>
      cases he with
      | cons _ _ _ envM _ _ hM _ hi hrest =>
          rcases evalInst_renameCallee hca hsa hi with ⟨envI1, hi', hca1, hsa1⟩
          rcases ih hca1 hsa1 hrest with ⟨envI2, hrest', hca2, hsa2⟩
          exact ⟨envI2, .cons _ _ _ _ _ _ _ _ hi' hrest', hca2, hsa2⟩

theorem lookupAssoc_caller_none_ge {bOff : Nat} (blks : List (BlockId × BasicBlock))
    (hb : ∀ e ∈ blks, e.1 < bOff) (k : Nat) (hk : k ≥ bOff) :
    lookupAssoc k blks = none := by
  induction blks with
  | nil => rfl
  | cons e rest ih =>
      rcases e with ⟨b', blk'⟩
      have hlt : b' < bOff := hb (b', blk') (List.Mem.head _)
      have hne : k ≠ b' := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hk)
      simp only [lookupAssoc, hne, ↓reduceIte]
      exact ih (fun x hx => hb x (List.Mem.tail _ hx))

theorem inlineCFG_getBlock_caller (caller callee : CFG) (site : CallSiteSplit) (vOff bOff : Nat)
    (b : BlockId) (blk : BasicBlock) (hblk : caller.getBlock b = some blk) :
    (inlineCFG caller callee site vOff bOff).getBlock b =
      some (if b = site.callBlkId then
              { phis := site.origPhis.map (remapPhiPred site.callBlkId bOff)
                insts := site.preInsts ++ buildArgCopies vOff callee.params site.argRegs
                term := .jmp (shiftBlock bOff callee.entry) }
            else
              { phis := blk.phis.map (remapPhiPred site.callBlkId bOff)
                insts := blk.insts
                term := blk.term }) := by
  unfold CFG.getBlock at hblk ⊢
  unfold inlineCFG
  simp only [List.append_assoc]
  apply lookupAssoc_append_left
  generalize caller.blocks = blks at hblk ⊢
  induction blks with
  | nil => simp [lookupAssoc] at hblk
  | cons entry rest ih =>
      rcases entry with ⟨b', blk'⟩
      simp only [lookupAssoc] at hblk
      by_cases hbb : b = b'
      · subst hbb
        simp at hblk
        subst hblk
        by_cases hcs : b = site.callBlkId <;> simp [List.map_cons, hcs, lookupAssoc]
      · simp [hbb] at hblk
        by_cases hcs' : b' = site.callBlkId
        · have hne : b ≠ site.callBlkId := hcs' ▸ hbb
          simp only [List.map_cons, hcs', ↓reduceIte, lookupAssoc, hne]
          simpa [hne] using ih hblk
        · simp only [List.map_cons, hcs', ↓reduceIte, lookupAssoc, hbb]
          exact ih hblk

theorem inlineCFG_getBlock_merge (caller callee : CFG) (site : CallSiteSplit) (vOff bOff : Nat)
    (hB : caller.Bounds vOff bOff) :
    (inlineCFG caller callee site vOff bOff).getBlock bOff =
      some { phis := [{ dst := site.dst, incoming := collectRetIncoming vOff bOff callee.blocks }]
             insts := site.postInsts
             term := site.origTerm } := by
  unfold CFG.getBlock inlineCFG
  simp only [List.append_assoc]
  rw [lookupAssoc_append_right]
  · simp [lookupAssoc]
  · apply lookupAssoc_caller_none_ge (bOff := bOff)
    · intro e he
      rcases List.mem_map.mp he with ⟨⟨b', blk'⟩, hmem, hEq⟩
      have hlt : b' < bOff := (hB.2.2 (b', blk') hmem).1
      dsimp only at hEq
      by_cases hcs : b' = site.callBlkId
      · simp only [hcs, ↓reduceIte] at hEq
        rw [← hEq]; exact hcs ▸ hlt
      · simp only [hcs, ↓reduceIte] at hEq
        rw [← hEq]; exact hlt
    · exact Nat.le_refl bOff

theorem inlineCFG_getBlock_callee (caller callee : CFG) (site : CallSiteSplit) (vOff bOff : Nat)
    (hB : caller.Bounds vOff bOff) (b : BlockId) (blk : BasicBlock)
    (hblk : callee.getBlock b = some blk) :
    (inlineCFG caller callee site vOff bOff).getBlock (shiftBlock bOff b) =
      some (renameCalleeBlock vOff bOff bOff blk) := by
  unfold CFG.getBlock at hblk ⊢
  unfold inlineCFG
  simp only [List.append_assoc]
  rw [lookupAssoc_append_right]
  · have hne : shiftBlock bOff b ≠ bOff := shiftBlock_ne_merge bOff b
    simp only [List.cons_append, List.nil_append, lookupAssoc, hne, ↓reduceIte]
    rw [lookupAssoc_map_inj (shiftBlock bOff) (shiftBlock_inj bOff)
          (renameCalleeBlock vOff bOff bOff) b callee.blocks]
    simp [hblk]
  · apply lookupAssoc_caller_none_ge (bOff := bOff)
    · intro e he
      rcases List.mem_map.mp he with ⟨⟨b', blk'⟩, hmem, hEq⟩
      have hlt : b' < bOff := (hB.2.2 (b', blk') hmem).1
      dsimp only at hEq
      by_cases hcs : b' = site.callBlkId
      · simp only [hcs, ↓reduceIte] at hEq
        rw [← hEq]; exact hcs ▸ hlt
      · simp only [hcs, ↓reduceIte] at hEq
        rw [← hEq]; exact hlt
    · exact shiftBlock_ge_merge bOff b

/-- Continuation-passing multi-block callee bisimulation:
    any terminating execution of a multi-block, multi-return `callee` (with arbitrary branches,
    loops, and PHIs) simulates in `inlineCFG` and arrives at the return-value PHI merge block
    `bOff` with all caller registers `< vOff` preserved and the shifted return register holding
    `retVal`. -/
theorem callee_spliced_sim {prog : Prog} {caller callee : CFG} {site : CallSiteSplit}
    {vOff bOff : Nat}
    (hB : caller.Bounds vOff bOff)
    {cur : BlockId} {pred : Option BlockId}
    {env0 envC envI : RegEnv} {h hEnd : Heap} {retVal : Val}
    (hca : CallerAgree vOff env0 envI)
    (hsa : ShiftAgree vOff envC envI)
    (hsteps : EvalSteps prog callee cur pred envC h retVal hEnd)
    {predI : Option BlockId}
    (hpred : match pred with
             | none => True
             | some p => predI = some (shiftBlock bOff p))
    {finalVal : Val} {hFinal : Heap}
    (hmergeCont : ∀ (retBlk : BlockId) (envEndI : RegEnv),
        CallerAgree vOff env0 envEndI →
        (∃ r blk, callee.getBlock retBlk = some blk ∧ blk.term = .ret r ∧
          envEndI (shiftVReg vOff r) = some retVal) →
        EvalSteps prog (inlineCFG caller callee site vOff bOff) bOff
          (some (shiftBlock bOff retBlk)) envEndI hEnd finalVal hFinal) :
    EvalSteps prog (inlineCFG caller callee site vOff bOff)
      (shiftBlock bOff cur) predI envI h finalVal hFinal := by
  match hsteps with
  | .retStep _ cur pred blk envC envPhi envEnd h hEnd r retVal hblk hphi hinsts hterm hret =>
      have hblkI := inlineCFG_getBlock_callee caller callee site vOff bOff hB cur blk hblk
      have hphiI : ∃ envPhiI,
          (match predI with
           | none => (renameCalleeBlock vOff bOff bOff blk).phis = [] ∧ envPhiI = envI
           | some p => evalPhis p envI (renameCalleeBlock vOff bOff bOff blk).phis = some envPhiI) ∧
          CallerAgree vOff env0 envPhiI ∧
          ShiftAgree vOff envPhi envPhiI := by
        cases pred with
        | none =>
            rcases hphi with ⟨hphisNil, hEq⟩
            subst hEq
            cases predI with
            | none => exact ⟨envI, ⟨by simp [renameCalleeBlock, hphisNil], rfl⟩, hca, hsa⟩
            | some pb => exact ⟨envI, by simp [renameCalleeBlock, hphisNil], hca, hsa⟩
        | some p =>
            simp only at hpred
            subst hpred
            unfold evalPhis at hphi
            cases hlist : evalPhiList p envC blk.phis with
            | none => simp [hlist] at hphi
            | some ups =>
                simp [hlist] at hphi
                subst hphi
                have hlist' := evalPhiList_renameCallee vOff bOff p envC envI blk.phis ups hsa hlist
                rcases applyUpdates_shiftAgree vOff env0 envC envI ups hca hsa with ⟨hca1, hsa1⟩
                refine ⟨applyUpdates envI (ups.map fun kv => (shiftVReg vOff kv.1, kv.2)),
                  ?_, hca1, hsa1⟩
                simp [renameCalleeBlock, evalPhis, hlist']
      rcases hphiI with ⟨envPhiI, hphiStep, hca1, hsa1⟩
      rcases evalInsts_renameCallee hca1 hsa1 hinsts with ⟨envEndI, hinstsI, hca2, hsa2⟩
      have htermI : evalTerm envEndI (renameCalleeBlock vOff bOff bOff blk).term = some (.inl bOff) := by
        simp [renameCalleeBlock, hterm, renameCalleeTerm, evalTerm]
      exact .jmpStep _ (shiftBlock bOff cur) bOff predI (renameCalleeBlock vOff bOff bOff blk)
        envI envPhiI envEndI h hEnd hFinal finalVal hblkI hphiStep hinstsI htermI
        (hmergeCont cur envEndI hca2 ⟨r, blk, hblk, hterm, hsa2 r retVal hret⟩)
  | .jmpStep _ cur next pred blk envC envPhi envEnd h hMid hCalleeEnd retVal
      hblk hphi hinsts hterm hrest =>
      have hblkI := inlineCFG_getBlock_callee caller callee site vOff bOff hB cur blk hblk
      have hphiI : ∃ envPhiI,
          (match predI with
           | none => (renameCalleeBlock vOff bOff bOff blk).phis = [] ∧ envPhiI = envI
           | some p => evalPhis p envI (renameCalleeBlock vOff bOff bOff blk).phis = some envPhiI) ∧
          CallerAgree vOff env0 envPhiI ∧
          ShiftAgree vOff envPhi envPhiI := by
        cases pred with
        | none =>
            rcases hphi with ⟨hphisNil, hEq⟩
            subst hEq
            cases predI with
            | none => exact ⟨envI, ⟨by simp [renameCalleeBlock, hphisNil], rfl⟩, hca, hsa⟩
            | some pb => exact ⟨envI, by simp [renameCalleeBlock, hphisNil], hca, hsa⟩
        | some p =>
            simp only at hpred
            subst hpred
            unfold evalPhis at hphi
            cases hlist : evalPhiList p envC blk.phis with
            | none => simp [hlist] at hphi
            | some ups =>
                simp [hlist] at hphi
                subst hphi
                have hlist' := evalPhiList_renameCallee vOff bOff p envC envI blk.phis ups hsa hlist
                rcases applyUpdates_shiftAgree vOff env0 envC envI ups hca hsa with ⟨hca1, hsa1⟩
                refine ⟨applyUpdates envI (ups.map fun kv => (shiftVReg vOff kv.1, kv.2)),
                  ?_, hca1, hsa1⟩
                simp [renameCalleeBlock, evalPhis, hlist']
      rcases hphiI with ⟨envPhiI, hphiStep, hca1, hsa1⟩
      rcases evalInsts_renameCallee hca1 hsa1 hinsts with ⟨envEndI, hinstsI, hca2, hsa2⟩
      have htermI : evalTerm envEndI (renameCalleeBlock vOff bOff bOff blk).term =
          some (.inl (shiftBlock bOff next)) := by
        cases ht : blk.term with
        | jmp t =>
            simp [ht, evalTerm] at hterm
            subst hterm
            simp [renameCalleeBlock, ht, renameCalleeTerm, evalTerm]
        | br c t f =>
            simp only [ht, evalTerm] at hterm
            cases hc : envEnd c with
            | none => simp [hc] at hterm
            | some vc =>
                cases vc with
                | int _ => simp [hc] at hterm
                | ptr _ => simp [hc] at hterm
                | bool bv =>
                    cases bv with
                    | true =>
                        simp [hc] at hterm; subst hterm
                        simp [renameCalleeBlock, ht, renameCalleeTerm, evalTerm, hsa2 c _ hc]
                    | false =>
                        simp [hc] at hterm; subst hterm
                        simp [renameCalleeBlock, ht, renameCalleeTerm, evalTerm, hsa2 c _ hc]
        | ret r =>
            simp only [ht, evalTerm] at hterm
            cases hr : envEnd r <;> simp [hr] at hterm
      exact .jmpStep _ (shiftBlock bOff cur) (shiftBlock bOff next) predI
        (renameCalleeBlock vOff bOff bOff blk)
        envI envPhiI envEndI h hMid hFinal finalVal
        hblkI hphiStep hinstsI htermI
        (callee_spliced_sim hB hca2 hsa2 hrest rfl hmergeCont)

/-- Remap a caller predecessor `Option BlockId` across `callBlkId ↦ bOff`. -/
def mapCallerPred (callBlkId bOff : BlockId) : Option BlockId → Option BlockId
  | none => none
  | some p => some (if p = callBlkId then bOff else p)

theorem evalCallerPhis_sim {vOff bOff : Nat} {callBlkId : BlockId}
    {pred : Option BlockId} {phis : List PhiNode} {env envPhi envI : RegEnv}
    (hca : CallerAgree vOff env envI)
    (hphisB : ∀ phi ∈ phis, phi.Bounds vOff bOff)
    (hphi : match pred with
            | none => phis = [] ∧ envPhi = env
            | some p => evalPhis p env phis = some envPhi)
    (hpredB : ∀ p, pred = some p → p < bOff) :
    ∃ envPhiI,
      (match mapCallerPred callBlkId bOff pred with
       | none => phis.map (remapPhiPred callBlkId bOff) = [] ∧ envPhiI = envI
       | some p => evalPhis p envI (phis.map (remapPhiPred callBlkId bOff)) = some envPhiI) ∧
      CallerAgree vOff envPhi envPhiI := by
  cases pred with
  | none =>
      rcases hphi with ⟨hNil, hEq⟩
      subst hNil; subst hEq
      exact ⟨envI, ⟨rfl, rfl⟩, hca⟩
  | some p =>
      have hp : p < bOff := hpredB p rfl
      unfold evalPhis at hphi
      cases hlist : evalPhiList p env phis with
      | none => simp [hlist] at hphi
      | some ups =>
          simp [hlist] at hphi
          subst hphi
          have hlist' := evalPhiList_remapCaller callBlkId p hp env envI phis hca hphisB
          rw [hlist] at hlist'
          refine ⟨applyUpdates envI ups, ?_, applyUpdates_callerAgree vOff env envI ups hca⟩
          simp [mapCallerPred, evalPhis, hlist']

theorem evalTerm_callerAgree {vOff : Nat} {t : Term} {env1 env2 : RegEnv}
    (hca : CallerAgree vOff env1 env2) (hB : t.RegsBelow vOff) :
    evalTerm env2 t = evalTerm env1 t := by
  cases t with
  | jmp _ => rfl
  | br c t f => simp [evalTerm, hca c hB]
  | ret r => simp [evalTerm, hca r hB]

/-- Main multi-block caller simulation theorem for `inlineCFG`:
    handles arbitrary caller CFGs including hot loops that revisit `site.callBlkId`
    arbitrarily many times. -/
theorem inlineCFG_steps_sim {prog : Prog} {caller callee : CFG} {site : CallSiteSplit}
    {vOff bOff : Nat}
    (hB : caller.Bounds vOff bOff)
    (hMatch : site.Matches prog caller callee)
    (hUniq : UniqueKeys callee.blocks)
    {cur : BlockId} {pred : Option BlockId}
    {env envI : RegEnv} {h hFinal : Heap} {finalVal : Val}
    (hca : CallerAgree vOff env envI)
    (hpredB : ∀ p, pred = some p → p < bOff)
    (hsteps : EvalSteps prog caller cur pred env h finalVal hFinal) :
    EvalSteps prog (inlineCFG caller callee site vOff bOff)
      cur (mapCallerPred site.callBlkId bOff pred) envI h finalVal hFinal := by
  match hsteps with
  | .retStep _ _ _ blk _ envPhi envEnd _ _ r _ hblk hphi hinsts hterm hret =>
      have hcurMem := lookupAssoc_mem hblk
      have hblkB : blk.Bounds vOff bOff := (hB.2.2 (cur, blk) hcurMem).2
      have hblkI := inlineCFG_getBlock_caller caller callee site vOff bOff cur blk hblk
      by_cases hcs : cur = site.callBlkId
      · subst hcs
        have hblkEq : blk = { phis := site.origPhis
                              insts := site.preInsts ++ [.call site.dst site.calleeId site.argRegs] ++ site.postInsts
                              term := site.origTerm } := by
          rw [hMatch.2] at hblk; exact Option.some.inj hblk.symm
        subst hblkEq
        simp only [↓reduceIte] at hblkI
        rcases evalCallerPhis_sim (callBlkId := site.callBlkId) hca hblkB.1 hphi hpredB with
          ⟨envPhiI, hphiI, hcaPhi⟩
        have hpreB : ∀ i ∈ site.preInsts, i.RegsBelow vOff := fun i hi =>
          hblkB.2.1 i (List.mem_append_left _ (List.mem_append_left _ hi))
        have hcallB : (Inst.call site.dst site.calleeId site.argRegs).RegsBelow vOff :=
          hblkB.2.1 _ (List.mem_append_left _ (List.mem_append_right _ (List.Mem.head _)))
        have hpostB : ∀ i ∈ site.postInsts, i.RegsBelow vOff := fun i hi =>
          hblkB.2.1 i (List.mem_append_right _ hi)
        rcases EvalInsts.split hinsts with ⟨envAfterCall, hAfterCall, hPreCall, hPost⟩
        rcases EvalInsts.split hPreCall with ⟨envPre, hPre, hPreEval, hCallEval⟩
        cases hCallEval with
        | cons _ _ _ envCall1 _ _ hCall1 _ hCallInst hCallNil =>
            cases hCallNil
            cases hCallInst with
            | call _ _ _ _ _ _ callee' argVals calleeRet hcal' hargs hlen heval =>
                have hcalEq : callee' = callee := by
                  rw [hMatch.1] at hcal'; exact Option.some.inj hcal'.symm
                rcases hcalEq.symm with rfl
                rcases evalInsts_callerAgree hcaPhi hpreB hPreEval with ⟨envPreI, hPreI, hcaPre⟩
                rcases evalArgCopies_spec callee.params site.argRegs argVals envPre envPreI hPre
                    RegEnv.empty hcaPre (ShiftAgree.empty vOff envPreI) hargs hcallB.2 hlen with
                  ⟨envArgsI, hArgsI, hcaArgs, hsaArgs⟩
                have hPreBlockInsts : EvalInsts prog
                    (site.preInsts ++ buildArgCopies vOff callee.params site.argRegs)
                    envPhiI h envArgsI hPre := EvalInsts.append hPreI hArgsI
                cases heval with
                | intro _ _ _ _ _ hcalleeSteps =>
                    have hcalleeSim := callee_spliced_sim (caller := caller) (site := site)
                      hB hcaArgs hsaArgs hcalleeSteps (predI := some site.callBlkId) trivial
                      (fun retBlk envEndI hcaEndI hretInfo => by
                        rcases hretInfo with ⟨retR, retBlkObj, hretBlk, hretTerm, hretValI⟩
                        have hmergeBlk := inlineCFG_getBlock_merge caller callee site vOff bOff hB
                        have hlk := lookupAssoc_collectRetIncoming vOff bOff callee.blocks
                          retBlk retBlkObj retR hUniq hretBlk hretTerm
                        have hmergePhi : evalPhis (shiftBlock bOff retBlk) envEndI
                            [{ dst := site.dst, incoming := collectRetIncoming vOff bOff callee.blocks }] =
                            some (envEndI.set site.dst calleeRet) := by
                          simp [evalPhis, evalPhiList, evalPhi, hlk, hretValI, applyUpdates]
                        have hcaAfterPhi : CallerAgree vOff (envPre.set site.dst calleeRet)
                            (envEndI.set site.dst calleeRet) := hcaEndI.set_both site.dst calleeRet
                        rcases evalInsts_callerAgree hcaAfterPhi hpostB hPost with
                          ⟨envPostI, hPostI, hcaPost⟩
                        have hretI : envPostI r = some finalVal := by
                          have hrLt : r < vOff := by have ht := hblkB.2.2; rw [hterm] at ht; exact ht
                          rw [hcaPost r hrLt]; exact hret
                        exact .retStep _ bOff (some (shiftBlock bOff retBlk)) _ envEndI
                          (envEndI.set site.dst calleeRet) envPostI hAfterCall hFinal r finalVal
                          hmergeBlk hmergePhi hPostI hterm hretI)
                    exact .jmpStep _ site.callBlkId (shiftBlock bOff callee.entry)
                      (mapCallerPred site.callBlkId bOff pred) _ envI envPhiI envArgsI h hPre hFinal finalVal
                      hblkI hphiI hPreBlockInsts rfl hcalleeSim
      · simp only [hcs, ↓reduceIte] at hblkI
        rcases evalCallerPhis_sim (callBlkId := site.callBlkId) hca hblkB.1 hphi hpredB with
          ⟨envPhiI, hphiI, hcaPhi⟩
        rcases evalInsts_callerAgree hcaPhi hblkB.2.1 hinsts with ⟨envEndI, hinstsI, hcaEnd⟩
        have hretI : envEndI r = some finalVal := by
          have hrLt : r < vOff := by have ht := hblkB.2.2; rw [hterm] at ht; exact ht
          rw [hcaEnd r hrLt]; exact hret
        exact .retStep _ cur (mapCallerPred site.callBlkId bOff pred) _ envI envPhiI envEndI
          h hFinal r finalVal hblkI hphiI hinstsI hterm hretI
  | .jmpStep _ _ next _ blk _ envPhi envEnd _ hEnd _ _
      hblk hphi hinsts hterm hrest =>
      have hcurMem := lookupAssoc_mem hblk
      have hcurLt : cur < bOff := (hB.2.2 (cur, blk) hcurMem).1
      have hblkB : blk.Bounds vOff bOff := (hB.2.2 (cur, blk) hcurMem).2
      have hblkI := inlineCFG_getBlock_caller caller callee site vOff bOff cur blk hblk
      have hnextPredB : ∀ p, some cur = some p → p < bOff := by
        intro p hp; cases hp; exact hcurLt
      have hrestIH : ∀ envNextI, CallerAgree vOff envEnd envNextI →
          EvalSteps prog (inlineCFG caller callee site vOff bOff)
            next (mapCallerPred site.callBlkId bOff (some cur)) envNextI hEnd finalVal hFinal :=
        fun envNextI hcaNext => inlineCFG_steps_sim hB hMatch hUniq hcaNext hnextPredB hrest
      by_cases hcs : cur = site.callBlkId
      · subst hcs
        have hblkEq : blk = { phis := site.origPhis
                              insts := site.preInsts ++ [.call site.dst site.calleeId site.argRegs] ++ site.postInsts
                              term := site.origTerm } := by
          rw [hMatch.2] at hblk; exact Option.some.inj hblk.symm
        subst hblkEq
        simp only [↓reduceIte] at hblkI
        rcases evalCallerPhis_sim (callBlkId := site.callBlkId) hca hblkB.1 hphi hpredB with
          ⟨envPhiI, hphiI, hcaPhi⟩
        have hpreB : ∀ i ∈ site.preInsts, i.RegsBelow vOff := fun i hi =>
          hblkB.2.1 i (List.mem_append_left _ (List.mem_append_left _ hi))
        have hcallB : (Inst.call site.dst site.calleeId site.argRegs).RegsBelow vOff :=
          hblkB.2.1 _ (List.mem_append_left _ (List.mem_append_right _ (List.Mem.head _)))
        have hpostB : ∀ i ∈ site.postInsts, i.RegsBelow vOff := fun i hi =>
          hblkB.2.1 i (List.mem_append_right _ hi)
        rcases EvalInsts.split hinsts with ⟨envAfterCall, hAfterCall, hPreCall, hPost⟩
        rcases EvalInsts.split hPreCall with ⟨envPre, hPre, hPreEval, hCallEval⟩
        cases hCallEval with
        | cons _ _ _ envCall1 _ _ hCall1 _ hCallInst hCallNil =>
            cases hCallNil
            cases hCallInst with
            | call _ _ _ _ _ _ callee' argVals calleeRet hcal' hargs hlen heval =>
                have hcalEq : callee' = callee := by
                  rw [hMatch.1] at hcal'; exact Option.some.inj hcal'.symm
                rcases hcalEq.symm with rfl
                rcases evalInsts_callerAgree hcaPhi hpreB hPreEval with ⟨envPreI, hPreI, hcaPre⟩
                rcases evalArgCopies_spec callee.params site.argRegs argVals envPre envPreI hPre
                    RegEnv.empty hcaPre (ShiftAgree.empty vOff envPreI) hargs hcallB.2 hlen with
                  ⟨envArgsI, hArgsI, hcaArgs, hsaArgs⟩
                have hPreBlockInsts : EvalInsts prog
                    (site.preInsts ++ buildArgCopies vOff callee.params site.argRegs)
                    envPhiI h envArgsI hPre := EvalInsts.append hPreI hArgsI
                cases heval with
                | intro _ _ _ _ _ hcalleeSteps =>
                    have hcalleeSim := callee_spliced_sim (caller := caller) (site := site)
                      hB hcaArgs hsaArgs hcalleeSteps (predI := some site.callBlkId) trivial
                      (fun retBlk envEndI hcaEndI hretInfo => by
                        rcases hretInfo with ⟨retR, retBlkObj, hretBlk, hretTerm, hretValI⟩
                        have hmergeBlk := inlineCFG_getBlock_merge caller callee site vOff bOff hB
                        have hlk := lookupAssoc_collectRetIncoming vOff bOff callee.blocks
                          retBlk retBlkObj retR hUniq hretBlk hretTerm
                        have hmergePhi : evalPhis (shiftBlock bOff retBlk) envEndI
                            [{ dst := site.dst, incoming := collectRetIncoming vOff bOff callee.blocks }] =
                            some (envEndI.set site.dst calleeRet) := by
                          simp [evalPhis, evalPhiList, evalPhi, hlk, hretValI, applyUpdates]
                        have hcaAfterPhi : CallerAgree vOff (envPre.set site.dst calleeRet)
                            (envEndI.set site.dst calleeRet) := hcaEndI.set_both site.dst calleeRet
                        rcases evalInsts_callerAgree hcaAfterPhi hpostB hPost with
                          ⟨envPostI, hPostI, hcaPost⟩
                        have htermI : evalTerm envPostI site.origTerm = some (.inl next) := by
                          rw [evalTerm_callerAgree hcaPost hblkB.2.2]; exact hterm
                        have hcontI := hrestIH envPostI hcaPost
                        simp only [mapCallerPred, ↓reduceIte] at hcontI
                        exact .jmpStep _ bOff next (some (shiftBlock bOff retBlk)) _ envEndI
                          (envEndI.set site.dst calleeRet) envPostI hAfterCall hEnd hFinal finalVal
                          hmergeBlk hmergePhi hPostI htermI hcontI)
                    exact .jmpStep _ site.callBlkId (shiftBlock bOff callee.entry)
                      (mapCallerPred site.callBlkId bOff pred) _ envI envPhiI envArgsI h hPre hFinal finalVal
                      hblkI hphiI hPreBlockInsts rfl hcalleeSim
      · simp only [hcs, ↓reduceIte] at hblkI
        rcases evalCallerPhis_sim (callBlkId := site.callBlkId) hca hblkB.1 hphi hpredB with
          ⟨envPhiI, hphiI, hcaPhi⟩
        rcases evalInsts_callerAgree hcaPhi hblkB.2.1 hinsts with ⟨envEndI, hinstsI, hcaEnd⟩
        have htermI : evalTerm envEndI blk.term = some (.inl next) := by
          rw [evalTerm_callerAgree hcaEnd hblkB.2.2]; exact hterm
        have hcontI := hrestIH envEndI hcaEnd
        simp only [mapCallerPred, hcs, ↓reduceIte] at hcontI
        exact .jmpStep _ cur next (mapCallerPred site.callBlkId bOff pred) _ envI envPhiI envEndI
          h hEnd hFinal finalVal hblkI hphiI hinstsI htermI hcontI

/-- **Theorem 1 (Multi-Block Helper Inlining with PHI Splicing Soundness)**:
    Splicing a single-entry, multi-return callee CFG into a caller block with fresh
    vreg/block renaming (`vOff`, `bOff`), return-value PHI merge block (`bOff`), and caller
    PHI predecessor remapping preserves exact return value AND exact final heap (including
    exact `liveCount`). -/
theorem inlineCFG_sound {prog : Prog} {caller callee : CFG} {site : CallSiteSplit}
    {vOff bOff : Nat} {argVals : List Val} {h hFinal : Heap} {retVal : Val}
    (hB : caller.Bounds vOff bOff)
    (hMatch : site.Matches prog caller callee)
    (hUniq : UniqueKeys callee.blocks)
    (heval : EvalCFG prog caller argVals h retVal hFinal) :
    EvalCFG prog (inlineCFG caller callee site vOff bOff) argVals h retVal hFinal := by
  cases heval with
  | intro _ _ _ _ _ hsteps =>
      refine .intro _ _ _ _ _ ?_
      have hsim := inlineCFG_steps_sim hB hMatch hUniq
        (CallerAgree.refl vOff (bindParams RegEnv.empty caller.params argVals))
        (by intro p hp; cases hp) hsteps
      simpa [inlineCFG, mapCallerPred] using hsim

/-! ============================================================================
    Part 4: Non-Escaping Box SROA Soundness (Scalar Replacement & Zero-Leak)
    ============================================================================ -/

/-- Replace a single instruction under SROA for non-escaping box `boxReg` with fresh
    scalar field registers `scalarRegs`. -/
def sroaInst (boxReg : VReg) (scalarRegs : List VReg) : Inst → List Inst
  | .boxAlloc d fields =>
      if d = boxReg then List.zipWith .copy scalarRegs fields
      else [.boxAlloc d fields]
  | .boxGet d b idx =>
      if b = boxReg then
        match scalarRegs[idx]? with
        | some sr => [.copy d sr]
        | none => [.boxGet d b idx]
      else [.boxGet d b idx]
  | .boxDrop b =>
      if b = boxReg then [] else [.boxDrop b]
  | i => [i]

/-- Apply SROA across an instruction list. -/
def sroaInsts (boxReg : VReg) (scalarRegs : List VReg) (is : List Inst) : List Inst :=
  (is.map (sroaInst boxReg scalarRegs)).flatten

theorem sroaInsts_cons (boxReg : VReg) (scalarRegs : List VReg) (i : Inst) (is : List Inst) :
    sroaInsts boxReg scalarRegs (i :: is) =
      sroaInst boxReg scalarRegs i ++ sroaInsts boxReg scalarRegs is := rfl

/-- Apply SROA to a basic block. -/
def sroaBlock (boxReg : VReg) (scalarRegs : List VReg) (blk : BasicBlock) : BasicBlock :=
  { phis := blk.phis
    insts := sroaInsts boxReg scalarRegs blk.insts
    term := blk.term }

/-- Apply SROA across all blocks of a multi-block CFG. -/
def sroaCFG (boxReg : VReg) (scalarRegs : List VReg) (cfg : CFG) : CFG :=
  { params := cfg.params
    entry := cfg.entry
    blocks := cfg.blocks.map fun (b, blk) => (b, sroaBlock boxReg scalarRegs blk) }

theorem sroaCFG_getBlock (boxReg : VReg) (scalarRegs : List VReg) (cfg : CFG) (b : BlockId) :
    (sroaCFG boxReg scalarRegs cfg).getBlock b = (cfg.getBlock b).map (sroaBlock boxReg scalarRegs) := by
  unfold CFG.getBlock sroaCFG
  exact lookupAssoc_map_val (sroaBlock boxReg scalarRegs) b cfg.blocks

/-- Partial address injection relating non-elided live heap boxes between original & SROA heaps. -/
abbrev AddrMap := Addr → Option Addr

def AddrMap.Injective (ρ : AddrMap) : Prop :=
  ∀ a1 a2 b, ρ a1 = some b → ρ a2 = some b → a1 = a2

/-- Value bisimulation modulo `ρ`. -/
def ValSim (ρ : AddrMap) : Val → Val → Prop
  | .int n, .int m => n = m
  | .bool b1, .bool b2 => b1 = b2
  | .ptr a1, .ptr a2 => ρ a1 = some a2
  | _, _ => False

theorem ValSim.scalar_eq {ρ : AddrMap} {v1 v2 : Val}
    (hscal : v1.isScalar) (hsim : ValSim ρ v1 v2) : v1 = v2 := by
  cases v1 with
  | int n =>
      cases v2 with
      | int m => simp [ValSim] at hsim; subst hsim; rfl
      | bool _ => simp [ValSim] at hsim
      | ptr _ => simp [ValSim] at hsim
  | bool b =>
      cases v2 with
      | int _ => simp [ValSim] at hsim
      | bool b2 => simp [ValSim] at hsim; subst hsim; rfl
      | ptr _ => simp [ValSim] at hsim
  | ptr _ => simp [Val.isScalar] at hscal

theorem ValSim.of_scalar (ρ : AddrMap) {v : Val} (hscal : v.isScalar) : ValSim ρ v v := by
  cases v with
  | int _ => rfl
  | bool _ => rfl
  | ptr _ => exact False.elim hscal

theorem ValSim.evalBinOp {ρ : AddrMap} {op : BinOp} {v1 v1' v2 v2' res : Val}
    (h1 : ValSim ρ v1 v1') (h2 : ValSim ρ v2 v2')
    (hop : evalBinOp op v1 v2 = some res) :
    evalBinOp op v1' v2' = some res ∧ ValSim ρ res res := by
  cases v1 with
  | bool _ => cases op <;> cases v2 <;> cases hop
  | ptr _ => cases op <;> cases v2 <;> cases hop
  | int a =>
      cases v2 with
      | bool _ => cases op <;> cases hop
      | ptr _ => cases op <;> cases hop
      | int b =>
          cases v1' with
          | bool _ => cases h1
          | ptr _ => cases h1
          | int a' =>
              simp only [ValSim] at h1; subst h1
              cases v2' with
              | bool _ => cases h2
              | ptr _ => cases h2
              | int b' =>
                  simp only [ValSim] at h2; subst h2
                  cases op <;> cases hop <;> exact ⟨rfl, rfl⟩

/-- List-level `ValSim` correspondence. -/
def ValListSim (ρ : AddrMap) : List Val → List Val → Prop
  | [], [] => True
  | v1 :: vs1, v2 :: vs2 => ValSim ρ v1 v2 ∧ ValListSim ρ vs1 vs2
  | _, _ => False

theorem ValListSim.getElem? {ρ : AddrMap} {xs ys : List Val}
    (h : ValListSim ρ xs ys) (idx : Nat) :
    match xs[idx]?, ys[idx]? with
    | none, none => True
    | some v1, some v2 => ValSim ρ v1 v2
    | _, _ => False := by
  induction xs generalizing ys idx with
  | nil =>
      cases ys with
      | nil => simp
      | cons _ _ => simp [ValListSim] at h
  | cons x rest ih =>
      cases ys with
      | nil => simp [ValListSim] at h
      | cons y rest' =>
          rcases h with ⟨hxy, hrest⟩
          cases idx with
          | zero => simpa using hxy
          | succ k => simpa using ih hrest k

theorem ValSim.mono {ρ ρ' : AddrMap} (hext : ∀ a b, ρ a = some b → ρ' a = some b)
    {v1 v2 : Val} (h : ValSim ρ v1 v2) : ValSim ρ' v1 v2 := by
  cases v1 <;> cases v2 <;> simp [ValSim] at h ⊢
  · exact h
  · exact h
  · exact hext _ _ h

theorem ValListSim.mono {ρ ρ' : AddrMap} (hext : ∀ a b, ρ a = some b → ρ' a = some b)
    {xs ys : List Val} (h : ValListSim ρ xs ys) : ValListSim ρ' xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> exact h
  | cons x rest ih =>
      cases ys with
      | nil => exact h
      | cons y rest' => exact ⟨h.1.mono hext, ih h.2⟩

/-- Heap bisimulation relating original heap `h1` and SROA heap `h2`, with optional
    currently-live elided box address `excl : Option Addr` and exact `liveCount` delta. -/
structure HeapSim (ρ : AddrMap) (excl : Option Addr) (h1 h2 : Heap) : Prop where
  wf1 : h1.WellFormed
  wf2 : h2.WellFormed
  inj : ρ.Injective
  domBound : ∀ a1 a2, ρ a1 = some a2 → a1 < h1.nextAddr ∧ a2 < h2.nextAddr
  exclSpec : ∀ a, excl = some a → ρ a = none ∧ a < h1.nextAddr ∧ ∃ fs, h1.cells a = some fs
  cellSim : ∀ a1 a2, ρ a1 = some a2 →
    match h1.cells a1, h2.cells a2 with
    | none, none => True
    | some fs1, some fs2 => ValListSim ρ fs1 fs2
    | _, _ => False
  liveDelta : match excl with
    | none => h1.liveCount = h2.liveCount
    | some _ => h1.liveCount = h2.liveCount + 1

theorem HeapSim.empty : HeapSim (fun _ => none) none Heap.empty Heap.empty where
  wf1 := Heap.empty_wellFormed
  wf2 := Heap.empty_wellFormed
  inj := fun _ _ _ h => by cases h
  domBound := fun _ _ h => by cases h
  exclSpec := fun _ h => by cases h
  cellSim := fun _ _ h => by cases h
  liveDelta := rfl

/-- Distinctness predicate for a list of fresh scalar registers. -/
def PairwiseNe : List VReg → Prop
  | [] => True
  | r :: rs => (∀ x ∈ rs, r ≠ x) ∧ PairwiseNe rs

/-- Program-register and scalar-field bisimulation for SROA. -/
structure SroaEnvSim (boxReg : VReg) (scalarRegs : List VReg)
    (ρ : AddrMap) (excl : Option Addr) (h1 : Heap) (env1 env2 : RegEnv) : Prop where
  progAgree : ∀ r, r ≠ boxReg → r ∉ scalarRegs →
    match env1 r, env2 r with
    | none, _ => True
    | some v1, some v2 => ValSim ρ v1 v2
    | some _, none => False
  boxLive : ∀ aBox, excl = some aBox →
    env1 boxReg = some (.ptr aBox) ∧
    ∃ fs1, h1.cells aBox = some fs1 ∧ fs1.length = scalarRegs.length ∧
      ∀ (idx : Nat) (v1 : Val), fs1[idx]? = some v1 →
        ∃ sr v2, scalarRegs[idx]? = some sr ∧ env2 sr = some v2 ∧ ValSim ρ v1 v2

/-- Static non-escaping box discipline for an instruction (post-inlining body). -/
def Inst.NonEscaping (boxReg : VReg) (scalarRegs : List VReg) : Inst → Prop
  | .constInt d _ => d ≠ boxReg ∧ d ∉ scalarRegs
  | .constBool d _ => d ≠ boxReg ∧ d ∉ scalarRegs
  | .copy d s => d ≠ boxReg ∧ d ∉ scalarRegs ∧ s ≠ boxReg ∧ s ∉ scalarRegs
  | .binOp d _ l r =>
      d ≠ boxReg ∧ d ∉ scalarRegs ∧ l ≠ boxReg ∧ l ∉ scalarRegs ∧ r ≠ boxReg ∧ r ∉ scalarRegs
  | .boxAlloc d fields =>
      d ∉ scalarRegs ∧
      (∀ f ∈ fields, f ≠ boxReg ∧ f ∉ scalarRegs) ∧
      (d = boxReg → fields.length = scalarRegs.length)
  | .boxGet d b idx =>
      d ≠ boxReg ∧ d ∉ scalarRegs ∧ b ∉ scalarRegs ∧ (b = boxReg → idx < scalarRegs.length)
  | .boxDrop b => b ∉ scalarRegs
  | .call _ _ _ => False

def PhiNode.NonEscaping (boxReg : VReg) (scalarRegs : List VReg) (p : PhiNode) : Prop :=
  p.dst ≠ boxReg ∧ p.dst ∉ scalarRegs ∧
  ∀ e ∈ p.incoming, e.2 ≠ boxReg ∧ e.2 ∉ scalarRegs

def Term.NonEscaping (boxReg : VReg) (scalarRegs : List VReg) : Term → Prop
  | .jmp _ => True
  | .br c _ _ => c ≠ boxReg ∧ c ∉ scalarRegs
  | .ret r => r ≠ boxReg ∧ r ∉ scalarRegs

def BasicBlock.NonEscaping (boxReg : VReg) (scalarRegs : List VReg) (blk : BasicBlock) : Prop :=
  (∀ p ∈ blk.phis, p.NonEscaping boxReg scalarRegs) ∧
  (∀ i ∈ blk.insts, i.NonEscaping boxReg scalarRegs) ∧
  blk.term.NonEscaping boxReg scalarRegs

/-- Typestate protocol tracking whether `boxReg` is currently live (`Bool`) across an instruction list. -/
inductive BoxProtocol (boxReg : VReg) : Bool → List Inst → Bool → Prop where
  | nil (b : Bool) : BoxProtocol boxReg b [] b
  | allocBox (fields : List VReg) (rest : List Inst) (bOut : Bool)
      (hrest : BoxProtocol boxReg true rest bOut) :
      BoxProtocol boxReg false (.boxAlloc boxReg fields :: rest) bOut
  | getBox (d : VReg) (idx : FieldIdx) (rest : List Inst) (bOut : Bool)
      (hrest : BoxProtocol boxReg true rest bOut) :
      BoxProtocol boxReg true (.boxGet d boxReg idx :: rest) bOut
  | dropBox (rest : List Inst) (bOut : Bool)
      (hrest : BoxProtocol boxReg false rest bOut) :
      BoxProtocol boxReg true (.boxDrop boxReg :: rest) bOut
  | other (b bOut : Bool) (i : Inst) (rest : List Inst)
      (hnotAlloc : ∀ fs, i ≠ .boxAlloc boxReg fs)
      (hnotGet : ∀ d idx, i ≠ .boxGet d boxReg idx)
      (hnotDrop : i ≠ .boxDrop boxReg)
      (hrest : BoxProtocol boxReg b rest bOut) :
      BoxProtocol boxReg b (i :: rest) bOut

/-- Full multi-block SROA validity certificate for a CFG:
    non-escaping discipline + typestate `liveIn : BlockId → Bool` with `liveIn entry = false`
    and `bOut = false` at every return block (guaranteeing paired drop / zero leak). -/
structure CFG.SroaValid (boxReg : VReg) (scalarRegs : List VReg) (cfg : CFG) where
  boxNotScalar : boxReg ∉ scalarRegs
  scalarsDistinct : PairwiseNe scalarRegs
  paramsOk : ∀ p ∈ cfg.params, p ≠ boxReg ∧ p ∉ scalarRegs
  blocksOk : ∀ e ∈ cfg.blocks, e.2.NonEscaping boxReg scalarRegs
  liveIn : BlockId → Bool
  entryDead : liveIn cfg.entry = false
  blockProto : ∀ e ∈ cfg.blocks, ∃ bOut,
    BoxProtocol boxReg (liveIn e.1) e.2.insts bOut ∧
    match e.2.term with
    | .jmp t => liveIn t = bOut
    | .br _ t f => liveIn t = bOut ∧ liveIn f = bOut
    | .ret _ => bOut = false

/-- Correspondence between boolean typestate `live : Bool` and `excl : Option Addr`. -/
def LiveMatches (live : Bool) (excl : Option Addr) : Prop :=
  match live, excl with
  | false, none => True
  | true, some _ => True
  | _, _ => False

theorem evalScalarCopies_spec {prog : Prog} {ρ : AddrMap} {env1 env2 : RegEnv} {h2 : Heap}
    (scalarRegs fields : List VReg) (vals1 : List Val)
    (hdist : PairwiseNe scalarRegs)
    (hlen : fields.length = scalarRegs.length)
    (hvals1 : evalRegs env1 fields = some vals1)
    (hfieldsDisj : ∀ f ∈ fields, f ∉ scalarRegs)
    (hfieldsSim : ∀ f ∈ fields, match env1 f, env2 f with
      | none, _ => True
      | some v1, some v2 => ValSim ρ v1 v2
      | some _, none => False) :
    ∃ env2',
      EvalInsts prog (List.zipWith .copy scalarRegs fields) env2 h2 env2' h2 ∧
      (∀ r, r ∉ scalarRegs → env2' r = env2 r) ∧
      (∀ (idx : Nat) (v1 : Val), vals1[idx]? = some v1 →
        ∃ sr v2, scalarRegs[idx]? = some sr ∧ env2' sr = some v2 ∧ ValSim ρ v1 v2) := by
  induction scalarRegs generalizing fields vals1 env2 with
  | nil =>
      cases fields with
      | nil =>
          cases vals1 with
          | nil => exact ⟨env2, .nil env2 h2, fun _ _ => rfl, fun idx _ h => by simp at h⟩
          | cons _ _ => simp [evalRegs] at hvals1
      | cons _ _ => simp at hlen
  | cons sr srs ih =>
      cases fields with
      | nil => simp at hlen
      | cons f fs =>
          simp only [evalRegs] at hvals1
          cases hf : env1 f with
          | none => simp [hf] at hvals1
          | some vf1 =>
              cases hfs : evalRegs env1 fs with
              | none => simp [hf, hfs] at hvals1
              | some vfs1 =>
                  simp [hf, hfs] at hvals1
                  subst hvals1
                  have hfSim := hfieldsSim f (List.Mem.head _)
                  rw [hf] at hfSim
                  cases hf2 : env2 f with
                  | none => simp [hf2] at hfSim
                  | some vf2 =>
                      rw [hf2] at hfSim
                      have hstep : EvalInst prog (.copy sr f) env2 h2 (env2.set sr vf2) h2 :=
                        .copy sr f env2 h2 vf2 hf2
                      have hfsDisj : ∀ x ∈ fs, x ∉ srs := fun x hx hm =>
                        hfieldsDisj x (List.Mem.tail _ hx) (List.Mem.tail _ hm)
                      have hfsSim : ∀ x ∈ fs, match env1 x, (env2.set sr vf2) x with
                          | none, _ => True
                          | some v1, some v2 => ValSim ρ v1 v2
                          | some _, none => False := by
                        intro x hx
                        have hne : x ≠ sr := fun heq =>
                          hfieldsDisj x (List.Mem.tail _ hx) (heq ▸ List.Mem.head _)
                        rw [RegEnv.set_other _ _ _ _ hne]
                        exact hfieldsSim x (List.Mem.tail _ hx)
                      have hlen' : fs.length = srs.length := by simpa using hlen
                      rcases ih fs vfs1 (env2 := env2.set sr vf2)
                          hdist.2 hlen' hfs hfsDisj hfsSim with ⟨env2', hrest, hpres, hidx⟩
                      refine ⟨env2', .cons _ _ _ _ _ _ _ _ hstep hrest, ?_, ?_⟩
                      · intro r hr
                        have hneSr : r ≠ sr := fun heq => hr (heq ▸ List.Mem.head _)
                        have hnotSrs : r ∉ srs := fun hm => hr (List.Mem.tail _ hm)
                        rw [hpres r hnotSrs, RegEnv.set_other _ _ _ _ hneSr]
                      · intro idx v1 hv1
                        cases idx with
                        | zero =>
                            simp only [List.getElem?_cons_zero, Option.some.injEq] at hv1
                            subst hv1
                            have hsrNotIn : sr ∉ srs := fun hm => hdist.1 sr hm rfl
                            refine ⟨sr, vf2, by simp, ?_, hfSim⟩
                            rw [hpres sr hsrNotIn, RegEnv.set_same]
                        | succ k =>
                            simp only [List.getElem?_cons_succ] at hv1 ⊢
                            exact hidx k v1 hv1

theorem evalRegs_sroaSim {boxReg : VReg} {scalarRegs : List VReg}
    {ρ : AddrMap} {excl : Option Addr} {h1 : Heap} {env1 env2 : RegEnv}
    (hes : SroaEnvSim boxReg scalarRegs ρ excl h1 env1 env2)
    {fields : List VReg} {vals1 : List Val}
    (hfOk : ∀ f ∈ fields, f ≠ boxReg ∧ f ∉ scalarRegs)
    (he : evalRegs env1 fields = some vals1) :
    ∃ vals2, evalRegs env2 fields = some vals2 ∧ ValListSim ρ vals1 vals2 := by
  induction fields generalizing vals1 with
  | nil =>
      simp only [evalRegs, Option.some.injEq] at he
      subst he; exact ⟨[], rfl, trivial⟩
  | cons f rest ih =>
      simp only [evalRegs] at he
      cases hf : env1 f with
      | none => simp [hf] at he
      | some v1 =>
          cases hrest : evalRegs env1 rest with
          | none => simp [hf, hrest] at he
          | some vs1 =>
              simp [hf, hrest] at he
              subst he
              have hok := hfOk f (List.Mem.head _)
              have hsim := hes.progAgree f hok.1 hok.2
              rw [hf] at hsim
              cases hf2 : env2 f with
              | none => simp [hf2] at hsim
              | some v2 =>
                  rw [hf2] at hsim
                  rcases ih (fun x hx => hfOk x (List.Mem.tail _ hx)) hrest with ⟨vs2, hrest2, hls⟩
                  exact ⟨v2 :: vs2, by simp [evalRegs, hf2, hrest2], ⟨hsim, hls⟩⟩

theorem SroaEnvSim.set_prog {boxReg : VReg} {scalarRegs : List VReg}
    {ρ : AddrMap} {excl : Option Addr} {h1 : Heap} {env1 env2 : RegEnv}
    (hes : SroaEnvSim boxReg scalarRegs ρ excl h1 env1 env2)
    {d : VReg} {v1 v2 : Val}
    (hdB : d ≠ boxReg) (hdS : d ∉ scalarRegs) (hv : ValSim ρ v1 v2) :
    SroaEnvSim boxReg scalarRegs ρ excl h1 (env1.set d v1) (env2.set d v2) where
  progAgree := by
    intro r hrb hrs
    by_cases hrd : r = d
    · subst hrd; simp [hv]
    · simp [hrd]; exact hes.progAgree r hrb hrs
  boxLive := by
    intro aBox hex
    rcases hes.boxLive aBox hex with ⟨hbox, fs1, hcell, hlen, hfields⟩
    refine ⟨?_, fs1, hcell, hlen, ?_⟩
    · rw [RegEnv.set_other _ _ _ _ (Ne.symm hdB)]; exact hbox
    · intro idx vf hvf
      rcases hfields idx vf hvf with ⟨sr, vf2, hsr, hsr2, hvs⟩
      have hsrMem : sr ∈ scalarRegs := List.mem_of_getElem? hsr
      have hne : sr ≠ d := fun heq => hdS (heq ▸ hsrMem)
      exact ⟨sr, vf2, hsr, by rw [RegEnv.set_other _ _ _ _ hne]; exact hsr2, hvs⟩

theorem SroaEnvSim.mono {boxReg : VReg} {scalarRegs : List VReg}
    {ρ ρ' : AddrMap} {excl : Option Addr} {h1 h1' : Heap} {env1 env2 : RegEnv}
    (hes : SroaEnvSim boxReg scalarRegs ρ excl h1 env1 env2)
    (hext : ∀ a b, ρ a = some b → ρ' a = some b)
    (hcellExcl : ∀ aBox, excl = some aBox → h1'.cells aBox = h1.cells aBox) :
    SroaEnvSim boxReg scalarRegs ρ' excl h1' env1 env2 where
  progAgree := by
    intro r hrb hrs
    have h := hes.progAgree r hrb hrs
    cases h1r : env1 r <;> cases h2r : env2 r <;> simp [h1r, h2r] at h ⊢
    exact h.mono hext
  boxLive := by
    intro aBox hex
    rcases hes.boxLive aBox hex with ⟨hbox, fs1, hcell, hlen, hfields⟩
    refine ⟨hbox, fs1, ?_, hlen, ?_⟩
    · rw [hcellExcl aBox hex]; exact hcell
    · intro idx v1 hv1
      rcases hfields idx v1 hv1 with ⟨sr, v2, hsr, hsr2, hvs⟩
      exact ⟨sr, v2, hsr, hsr2, hvs.mono hext⟩

/-- Single-instruction SROA bisimulation step (non-elided instruction). -/
theorem sroaInst_other_sound {prog : Prog} {boxReg : VReg} {scalarRegs : List VReg}
    {ρ : AddrMap} {excl : Option Addr} {h1 h1' h2 : Heap} {env1 env1' env2 : RegEnv}
    {i : Inst}
    (hne : i.NonEscaping boxReg scalarRegs)
    (hnotAlloc : ∀ fs, i ≠ .boxAlloc boxReg fs)
    (hnotGet : ∀ d idx, i ≠ .boxGet d boxReg idx)
    (hnotDrop : i ≠ .boxDrop boxReg)
    (hhs : HeapSim ρ excl h1 h2)
    (hes : SroaEnvSim boxReg scalarRegs ρ excl h1 env1 env2)
    (he : EvalInst prog i env1 h1 env1' h1') :
    ∃ ρ' env2' h2',
      EvalInsts prog (sroaInst boxReg scalarRegs i) env2 h2 env2' h2' ∧
      HeapSim ρ' excl h1' h2' ∧
      SroaEnvSim boxReg scalarRegs ρ' excl h1' env1' env2' := by
  cases he with
  | constInt d n _ _ =>
      refine ⟨ρ, env2.set d (.int n), h2,
        .cons _ [] _ _ _ _ _ _ (.constInt d n env2 h2) (.nil _ _), hhs,
        hes.set_prog hne.1 hne.2 rfl⟩
  | constBool d b _ _ =>
      refine ⟨ρ, env2.set d (.bool b), h2,
        .cons _ [] _ _ _ _ _ _ (.constBool d b env2 h2) (.nil _ _), hhs,
        hes.set_prog hne.1 hne.2 rfl⟩
  | copy d s _ _ v1 hsrc =>
      have hs := hes.progAgree s hne.2.2.1 hne.2.2.2
      rw [hsrc] at hs
      cases hs2 : env2 s with
      | none => simp [hs2] at hs
      | some v2 =>
          rw [hs2] at hs
          refine ⟨ρ, env2.set d v2, h2,
            .cons _ [] _ _ _ _ _ _ (.copy d s env2 h2 v2 hs2) (.nil _ _), hhs,
            hes.set_prog hne.1 hne.2.1 hs⟩
  | binOp d op l r _ _ v1 v2 res hl hr hop =>
      have hlS := hes.progAgree l hne.2.2.1 hne.2.2.2.1
      have hrS := hes.progAgree r hne.2.2.2.2.1 hne.2.2.2.2.2
      rw [hl] at hlS; rw [hr] at hrS
      cases hl2 : env2 l with
      | none => simp [hl2] at hlS
      | some v1' =>
          cases hr2 : env2 r with
          | none => simp [hr2] at hrS
          | some v2' =>
              rw [hl2] at hlS; rw [hr2] at hrS
              rcases ValSim.evalBinOp hlS hrS hop with ⟨hop', hresSim⟩
              refine ⟨ρ, env2.set d res, h2,
                .cons _ [] _ _ _ _ _ _ (.binOp d op l r env2 h2 v1' v2' res hl2 hr2 hop') (.nil _ _),
                hhs, hes.set_prog hne.1 hne.2.1 hresSim⟩
  | boxAlloc d fields _ _ vals1 hvals1 =>
      have hdNe : d ≠ boxReg := fun heq => hnotAlloc fields (heq ▸ rfl)
      rcases evalRegs_sroaSim hes hne.2.1 hvals1 with ⟨vals2, hvals2, hvls⟩
      let a1 := (h1.alloc vals1).1
      let a2 := (h2.alloc vals2).1
      let ρ' : AddrMap := fun a => if a = a1 then some a2 else ρ a
      have hext : ∀ a b, ρ a = some b → ρ' a = some b := by
        intro a b hab
        have hlt := (hhs.domBound a b hab).1
        have hneA : a ≠ a1 := Nat.ne_of_lt hlt
        simp [ρ', hneA, hab]
      have hhs' : HeapSim ρ' excl (h1.alloc vals1).2 (h2.alloc vals2).2 := {
        wf1 := Heap.alloc_wellFormed h1 vals1 hhs.wf1
        wf2 := Heap.alloc_wellFormed h2 vals2 hhs.wf2
        inj := by
          intro x y b hx hy
          by_cases hx1 : x = a1 <;> by_cases hy1 : y = a1
          · exact hx1.trans hy1.symm
          · simp [ρ', hx1] at hx; subst hx
            simp [ρ', hy1] at hy
            exact absurd (hhs.domBound y a2 hy).2 (Nat.lt_irrefl a2)
          · simp [ρ', hy1] at hy; subst hy
            simp [ρ', hx1] at hx
            exact absurd (hhs.domBound x a2 hx).2 (Nat.lt_irrefl a2)
          · simp [ρ', hx1] at hx; simp [ρ', hy1] at hy
            exact hhs.inj x y b hx hy
        domBound := by
          intro x y hxy
          by_cases hx1 : x = a1
          · subst hx1; simp [ρ'] at hxy; subst hxy
            exact ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩
          · simp [ρ', hx1] at hxy
            rcases hhs.domBound x y hxy with ⟨h1b, h2b⟩
            exact ⟨Nat.lt_succ_of_lt h1b, Nat.lt_succ_of_lt h2b⟩
        exclSpec := by
          intro a hex
          rcases hhs.exclSpec a hex with ⟨hnone, hlt, fs, hcell⟩
          have hneA : a ≠ a1 := Nat.ne_of_lt hlt
          refine ⟨by simp [ρ', hneA, hnone], Nat.lt_succ_of_lt hlt, fs, ?_⟩
          simp [Heap.alloc, a1] at hneA ⊢
          simp [hneA, hcell]
        cellSim := by
          intro x y hxy
          by_cases hx1 : x = a1
          · subst hx1; simp [ρ'] at hxy; subst hxy
            simp [Heap.alloc, a1, a2]
            exact hvls.mono hext
          · simp [ρ', hx1] at hxy
            have hy2 : y ≠ a2 := Nat.ne_of_lt (hhs.domBound x y hxy).2
            simp [Heap.alloc, a1, a2] at hx1 hy2 ⊢
            simp only [hx1, hy2, ↓reduceIte]
            have hcs := hhs.cellSim x y hxy
            cases hc1 : h1.cells x <;> cases hc2 : h2.cells y <;> simp [hc1, hc2] at hcs ⊢
            exact hcs.mono hext
        liveDelta := by
          cases excl with
          | none =>
              have hl := hhs.liveDelta
              simp [Heap.alloc, hl]
          | some _ =>
              have hl := hhs.liveDelta
              simp [Heap.alloc, hl]
      }
      have hes' : SroaEnvSim boxReg scalarRegs ρ' excl (h1.alloc vals1).2
          (env1.set d (.ptr a1)) (env2.set d (.ptr a2)) := by
        have hmono := hes.mono (h1' := (h1.alloc vals1).2) hext (fun aBox hex => by
          have hneA : aBox ≠ h1.nextAddr := Nat.ne_of_lt (hhs.exclSpec aBox hex).2.1
          change (if aBox = h1.nextAddr then some vals1 else h1.cells aBox) = h1.cells aBox
          simp [hneA])
        exact hmono.set_prog hdNe hne.1 (by simp [ValSim, ρ'])
      refine ⟨ρ', env2.set d (.ptr a2), (h2.alloc vals2).2, ?_, hhs', hes'⟩
      simp only [sroaInst, hdNe, ↓reduceIte]
      exact .cons _ [] _ _ _ _ _ _ (.boxAlloc d fields env2 h2 vals2 hvals2) (.nil _ _)
  | boxGet d b idx _ _ a1 v1 hptr hget =>
      have hbNe : b ≠ boxReg := fun heq => hnotGet d idx (heq ▸ rfl)
      have hbSim := hes.progAgree b hbNe hne.2.2.1
      rw [hptr] at hbSim
      cases hb2 : env2 b with
      | none => simp [hb2] at hbSim
      | some vb2 =>
          rw [hb2] at hbSim
          cases vb2 with
          | int _ => simp [ValSim] at hbSim
          | bool _ => simp [ValSim] at hbSim
          | ptr a2 =>
              simp only [ValSim] at hbSim
              have hcs := hhs.cellSim a1 a2 hbSim
              unfold Heap.get at hget
              cases hc1 : h1.cells a1 with
              | none => simp [hc1] at hget
              | some fs1 =>
                  rw [hc1] at hget hcs
                  dsimp only at hget
                  cases hc2 : h2.cells a2 with
                  | none => simp [hc2] at hcs
                  | some fs2 =>
                      rw [hc2] at hcs
                      have hElem := hcs.getElem? idx
                      rw [hget] at hElem
                      cases h2v : fs2[idx]? with
                      | none => simp [h2v] at hElem
                      | some v2 =>
                          rw [h2v] at hElem
                          have hget2 : h2.get a2 idx = some v2 := by
                            simp [Heap.get, hc2, h2v]
                          refine ⟨ρ, env2.set d v2, h2, ?_, hhs, hes.set_prog hne.1 hne.2.1 hElem⟩
                          simp only [sroaInst, hbNe, ↓reduceIte]
                          exact .cons _ [] _ _ _ _ _ _ (.boxGet d b idx env2 h2 a2 v2 hb2 hget2) (.nil _ _)
  | boxDrop b _ _ _ a1 hptr hdrop =>
      have hbNe : b ≠ boxReg := fun heq => hnotDrop (heq ▸ rfl)
      have hbSim := hes.progAgree b hbNe hne
      rw [hptr] at hbSim
      cases hb2 : env2 b with
      | none => simp [hb2] at hbSim
      | some vb2 =>
          rw [hb2] at hbSim
          cases vb2 with
          | int _ => simp [ValSim] at hbSim
          | bool _ => simp [ValSim] at hbSim
          | ptr a2 =>
              simp only [ValSim] at hbSim
              have hcs := hhs.cellSim a1 a2 hbSim
              unfold Heap.drop at hdrop
              cases hc1 : h1.cells a1 with
              | none => simp [hc1] at hdrop
              | some fs1 =>
                  simp only [hc1, Option.some.injEq] at hdrop
                  subst hdrop
                  rw [hc1] at hcs
                  cases hc2 : h2.cells a2 with
                  | none => simp [hc2] at hcs
                  | some fs2 =>
                      let h2' : Heap := {
                        cells := fun x => if x = a2 then none else h2.cells x
                        nextAddr := h2.nextAddr
                        liveCount := h2.liveCount - 1
                      }
                      have hdrop2 : h2.drop a2 = some h2' := by simp [Heap.drop, hc2, h2']
                      have hpos2 : 1 ≤ h2.liveCount := Heap.liveCount_pos_of_some hhs.wf2 hc2
                      have hhs' : HeapSim ρ excl
                          { cells := fun x => if x = a1 then none else h1.cells x
                            nextAddr := h1.nextAddr
                            liveCount := h1.liveCount - 1 } h2' := {
                        wf1 := Heap.drop_wellFormed h1 _ a1 hhs.wf1 (by simp [Heap.drop, hc1])
                        wf2 := Heap.drop_wellFormed h2 h2' a2 hhs.wf2 hdrop2
                        inj := hhs.inj
                        domBound := hhs.domBound
                        exclSpec := by
                          intro a hex
                          rcases hhs.exclSpec a hex with ⟨hnone, hlt, fs, hca⟩
                          have hneA : a ≠ a1 := fun heq => by rw [heq, hbSim] at hnone; cases hnone
                          exact ⟨hnone, hlt, fs, by simp [hneA, hca]⟩
                        cellSim := by
                          intro x y hxy
                          by_cases hx1 : x = a1
                          · subst hx1
                            rw [hbSim] at hxy; cases hxy
                            simp [h2']
                          · have hy2 : y ≠ a2 := fun heq => hx1 (hhs.inj x a1 a2 (heq ▸ hxy) hbSim)
                            simp only [hx1, hy2, ↓reduceIte, h2']
                            exact hhs.cellSim x y hxy
                        liveDelta := by
                          cases excl with
                          | none =>
                              have hl := hhs.liveDelta
                              simp [h2', hl]
                          | some _ =>
                              have hl := hhs.liveDelta
                              simp only [h2', hl]
                              omega
                      }
                      have hes' : SroaEnvSim boxReg scalarRegs ρ excl
                          { cells := fun x => if x = a1 then none else h1.cells x
                            nextAddr := h1.nextAddr
                            liveCount := h1.liveCount - 1 } env1 env2 :=
                        hes.mono (fun _ _ h => h) (fun aBox hex => by
                          have hnone := (hhs.exclSpec aBox hex).1
                          have hneA : aBox ≠ a1 := fun heq => by rw [heq, hbSim] at hnone; cases hnone
                          simp [hneA])
                      refine ⟨ρ, env2, h2', ?_, hhs', hes'⟩
                      simp only [sroaInst, hbNe, ↓reduceIte]
                      exact .cons _ [] _ _ _ _ _ _ (.boxDrop b env2 h2 h2' a2 hb2 hdrop2) (.nil _ _)
  | call _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hne

/-- Instruction-list SROA bisimulation across `BoxProtocol` transitions (`allocBox`, `getBox`,
    `dropBox`, and arbitrary intervening instructions including other heap boxes). -/
theorem sroaInsts_sound {prog : Prog} {boxReg : VReg} {scalarRegs : List VReg}
    (hdist : PairwiseNe scalarRegs)
    {bIn bOut : Bool} {is : List Inst}
    (hproto : BoxProtocol boxReg bIn is bOut)
    (hne : ∀ i ∈ is, i.NonEscaping boxReg scalarRegs)
    {ρ : AddrMap} {excl : Option Addr} {h1 h1' h2 : Heap} {env1 env1' env2 : RegEnv}
    (hlm : LiveMatches bIn excl)
    (hhs : HeapSim ρ excl h1 h2)
    (hes : SroaEnvSim boxReg scalarRegs ρ excl h1 env1 env2)
    (he : EvalInsts prog is env1 h1 env1' h1') :
    ∃ ρ' excl' env2' h2',
      EvalInsts prog (sroaInsts boxReg scalarRegs is) env2 h2 env2' h2' ∧
      LiveMatches bOut excl' ∧
      HeapSim ρ' excl' h1' h2' ∧
      SroaEnvSim boxReg scalarRegs ρ' excl' h1' env1' env2' := by
  induction hproto generalizing ρ excl h1 h2 env1 env2 with
  | nil b =>
      cases he
      exact ⟨ρ, excl, env2, h2, .nil env2 h2, hlm, hhs, hes⟩
  | allocBox fields rest bOut hrest ih =>
      cases excl with
      | some _ => exact False.elim hlm
      | none =>
          cases he with
          | cons _ _ _ envM _ _ hM _ hi hrestEval =>
              cases hi with
              | boxAlloc _ _ _ _ vals1 hvals1 =>
                  have hiNe := hne _ (List.Mem.head _)
                  have hrestNe : ∀ x ∈ rest, x.NonEscaping boxReg scalarRegs :=
                    fun x hx => hne x (List.Mem.tail _ hx)
                  have hlen : fields.length = scalarRegs.length := hiNe.2.2 rfl
                  have hfieldsDisj : ∀ f ∈ fields, f ∉ scalarRegs := fun f hf => (hiNe.2.1 f hf).2
                  have hfieldsSim : ∀ f ∈ fields, match env1 f, env2 f with
                      | none, _ => True
                      | some v1, some v2 => ValSim ρ v1 v2
                      | some _, none => False :=
                    fun f hf => hes.progAgree f (hiNe.2.1 f hf).1 (hiNe.2.1 f hf).2
                  rcases evalScalarCopies_spec scalarRegs fields vals1 hdist hlen hvals1
                      hfieldsDisj hfieldsSim with ⟨env2M, hcopies, hpres, hidx⟩
                  let aBox := (h1.alloc vals1).1
                  have hhsM : HeapSim ρ (some aBox) (h1.alloc vals1).2 h2 := {
                    wf1 := Heap.alloc_wellFormed h1 vals1 hhs.wf1
                    wf2 := hhs.wf2
                    inj := hhs.inj
                    domBound := fun x y hxy =>
                      let hb := hhs.domBound x y hxy
                      ⟨Nat.lt_succ_of_lt hb.1, hb.2⟩
                    exclSpec := by
                      intro a hex
                      cases hex
                      have hnone : ρ aBox = none := by
                        cases hpa : ρ aBox with
                        | none => rfl
                        | some b =>
                            exact False.elim (Nat.lt_irrefl aBox (hhs.domBound aBox b hpa).1)
                      exact ⟨hnone, Nat.lt_succ_self _, vals1, by simp [Heap.alloc, aBox]⟩
                    cellSim := by
                      intro x y hxy
                      have hneA : x ≠ aBox := Nat.ne_of_lt (hhs.domBound x y hxy).1
                      simp [Heap.alloc, aBox] at hneA ⊢
                      simp only [hneA, ↓reduceIte]
                      exact hhs.cellSim x y hxy
                    liveDelta := by
                      have hl := hhs.liveDelta
                      simp [Heap.alloc, hl]
                  }
                  have hesM : SroaEnvSim boxReg scalarRegs ρ (some aBox) (h1.alloc vals1).2
                      (env1.set boxReg (.ptr aBox)) env2M := {
                    progAgree := by
                      intro r hrb hrs
                      rw [RegEnv.set_other _ _ _ _ hrb, hpres r hrs]
                      exact hes.progAgree r hrb hrs
                    boxLive := by
                      intro a hex
                      cases hex
                      refine ⟨RegEnv.set_same _ _ _, vals1, by simp [Heap.alloc, aBox], ?_, hidx⟩
                      rw [evalRegs_length hvals1, hlen]
                  }
                  rcases ih hrestNe (excl := some aBox) trivial hhsM hesM hrestEval with
                    ⟨ρ', excl', env2', h2', hrest2, hlm', hhs', hes'⟩
                  refine ⟨ρ', excl', env2', h2', ?_, hlm', hhs', hes'⟩
                  rw [sroaInsts_cons]
                  simp only [sroaInst, ↓reduceIte]
                  exact EvalInsts.append hcopies hrest2
  | getBox d idx rest bOut hrest ih =>
      cases excl with
      | none => exact False.elim hlm
      | some aBox =>
          cases he with
          | cons _ _ _ envM _ _ hM _ hi hrestEval =>
              cases hi with
              | boxGet _ _ _ _ _ a1 v1 hptr hget =>
                  have hiNe := hne _ (List.Mem.head _)
                  have hrestNe : ∀ x ∈ rest, x.NonEscaping boxReg scalarRegs :=
                    fun x hx => hne x (List.Mem.tail _ hx)
                  rcases hes.boxLive aBox rfl with ⟨hbox, fs1, hcell, _, hfields⟩
                  rw [hbox] at hptr
                  cases hptr
                  unfold Heap.get at hget
                  rw [hcell] at hget
                  rcases hfields idx v1 hget with ⟨sr, v2, hsr, hsr2, hvs⟩
                  have hstep : EvalInst prog (.copy d sr) env2 h2 (env2.set d v2) h2 :=
                    .copy d sr env2 h2 v2 hsr2
                  have hesM := hes.set_prog hiNe.1 hiNe.2.1 hvs
                  rcases ih hrestNe (excl := some aBox) trivial hhs hesM hrestEval with
                    ⟨ρ', excl', env2', h2', hrest2, hlm', hhs', hes'⟩
                  refine ⟨ρ', excl', env2', h2', ?_, hlm', hhs', hes'⟩
                  rw [sroaInsts_cons]
                  simp only [sroaInst, ↓reduceIte, hsr]
                  exact EvalInsts.append (.cons _ [] _ _ _ _ _ _ hstep (.nil _ _)) hrest2
  | dropBox rest bOut hrest ih =>
      cases excl with
      | none => exact False.elim hlm
      | some aBox =>
          cases he with
          | cons _ _ _ envM _ _ hM _ hi hrestEval =>
              cases hi with
              | boxDrop _ _ _ _ a1 hptr hdrop =>
                  have hrestNe : ∀ x ∈ rest, x.NonEscaping boxReg scalarRegs :=
                    fun x hx => hne x (List.Mem.tail _ hx)
                  rcases hes.boxLive aBox rfl with ⟨hbox, fs1, hcell, _, _⟩
                  rw [hbox] at hptr
                  cases hptr
                  have hhsM : HeapSim ρ none hM h2 := {
                    wf1 := Heap.drop_wellFormed h1 hM aBox hhs.wf1 hdrop
                    wf2 := hhs.wf2
                    inj := hhs.inj
                    domBound := by
                      intro x y hxy
                      unfold Heap.drop at hdrop
                      rw [hcell] at hdrop
                      simp only [Option.some.injEq] at hdrop
                      subst hdrop
                      exact hhs.domBound x y hxy
                    exclSpec := fun _ h => by cases h
                    cellSim := by
                      intro x y hxy
                      unfold Heap.drop at hdrop
                      rw [hcell] at hdrop
                      simp only [Option.some.injEq] at hdrop
                      subst hdrop
                      have hneA : x ≠ aBox := by
                        intro heq
                        rw [heq] at hxy
                        have hnone := (hhs.exclSpec aBox rfl).1
                        rw [hnone] at hxy; cases hxy
                      simp only [hneA, ↓reduceIte]
                      exact hhs.cellSim x y hxy
                    liveDelta := by
                      unfold Heap.drop at hdrop
                      rw [hcell] at hdrop
                      simp only [Option.some.injEq] at hdrop
                      subst hdrop
                      have hl := hhs.liveDelta
                      simp only [hl, Nat.add_sub_cancel]
                  }
                  have hesM : SroaEnvSim boxReg scalarRegs ρ none hM env1 env2 := {
                    progAgree := hes.progAgree
                    boxLive := fun _ h => by cases h
                  }
                  rcases ih hrestNe (excl := none) trivial hhsM hesM hrestEval with
                    ⟨ρ', excl', env2', h2', hrest2, hlm', hhs', hes'⟩
                  refine ⟨ρ', excl', env2', h2', ?_, hlm', hhs', hes'⟩
                  rw [sroaInsts_cons]
                  simp only [sroaInst, ↓reduceIte, List.nil_append]
                  exact hrest2
  | other b bOut i rest hnotAlloc hnotGet hnotDrop hrest ih =>
      cases he with
      | cons _ _ _ envM _ _ hM _ hi hrestEval =>
          have hiNe := hne i (List.Mem.head _)
          have hrestNe : ∀ x ∈ rest, x.NonEscaping boxReg scalarRegs :=
            fun x hx => hne x (List.Mem.tail _ hx)
          rcases sroaInst_other_sound hiNe hnotAlloc hnotGet hnotDrop hhs hes hi with
            ⟨ρM, env2M, h2M, hi2, hhsM, hesM⟩
          rcases ih hrestNe hlm hhsM hesM hrestEval with
            ⟨ρ', excl', env2', h2', hrest2, hlm', hhs', hes'⟩
          refine ⟨ρ', excl', env2', h2', ?_, hlm', hhs', hes'⟩
          rw [sroaInsts_cons]
          exact EvalInsts.append hi2 hrest2

/-- PHI list evaluation preserves `SroaEnvSim` under `PhiNode.NonEscaping`. -/
theorem evalPhiList_sroaSim {boxReg : VReg} {scalarRegs : List VReg}
    {ρ : AddrMap} {excl : Option Addr} {h1 : Heap} {env1 env2 : RegEnv}
    (hes : SroaEnvSim boxReg scalarRegs ρ excl h1 env1 env2)
    {pred : BlockId} {phis : List PhiNode} {ups1 : List (VReg × Val)}
    (hphisNe : ∀ p ∈ phis, p.NonEscaping boxReg scalarRegs)
    (hphi1 : evalPhiList pred env1 phis = some ups1) :
    ∃ ups2, evalPhiList pred env2 phis = some ups2 ∧
      ups1.length = ups2.length ∧
      ∀ envA envB, SroaEnvSim boxReg scalarRegs ρ excl h1 envA envB →
        SroaEnvSim boxReg scalarRegs ρ excl h1 (applyUpdates envA ups1) (applyUpdates envB ups2) := by
  induction phis generalizing ups1 with
  | nil =>
      simp only [evalPhiList, Option.some.injEq] at hphi1
      subst hphi1
      exact ⟨[], rfl, rfl, fun _ _ h => h⟩
  | cons p ps ih =>
      simp only [evalPhiList] at hphi1
      cases hp : evalPhi pred env1 p with
      | none => simp [hp] at hphi1
      | some kv =>
          cases hps : evalPhiList pred env1 ps with
          | none => simp [hp, hps] at hphi1
          | some rest1 =>
              simp [hp, hps] at hphi1
              subst hphi1
              have hpNe := hphisNe p (List.Mem.head _)
              have hpsNe : ∀ q ∈ ps, q.NonEscaping boxReg scalarRegs :=
                fun q hq => hphisNe q (List.Mem.tail _ hq)
              unfold evalPhi at hp
              cases hlk : lookupAssoc pred p.incoming with
              | none => simp [hlk] at hp
              | some src =>
                  cases hv1 : env1 src with
                  | none => simp [hlk, hv1] at hp
                  | some v1 =>
                      simp [hlk, hv1] at hp
                      subst hp
                      have hsrcNe := hpNe.2.2 (pred, src) (lookupAssoc_mem hlk)
                      have hsim := hes.progAgree src hsrcNe.1 hsrcNe.2
                      rw [hv1] at hsim
                      cases hv2 : env2 src with
                      | none => simp [hv2] at hsim
                      | some v2 =>
                          rw [hv2] at hsim
                          have hp2 : evalPhi pred env2 p = some (p.dst, v2) := by
                            unfold evalPhi; rw [hlk]; dsimp only; rw [hv2]
                          rcases ih hpsNe hps with ⟨rest2, hps2, hlen, happ⟩
                          refine ⟨(p.dst, v2) :: rest2, by simp [evalPhiList, hp2, hps2],
                            by simp [hlen], ?_⟩
                          intro envA envB hab
                          simp only [applyUpdates]
                          exact happ (envA.set p.dst v1) (envB.set p.dst v2)
                            (hab.set_prog hpNe.1 hpNe.2.1 hsim)

/-- Multi-block CFG SROA bisimulation across arbitrary branches, PHI merges, and loops. -/
theorem sroaSteps_sound {prog : Prog} {boxReg : VReg} {scalarRegs : List VReg} {cfg : CFG}
    (hvalid : cfg.SroaValid boxReg scalarRegs)
    {cur : BlockId} {pred : Option BlockId}
    {ρ : AddrMap} {excl : Option Addr}
    {env1 env2 : RegEnv} {h1 h1Final h2 : Heap} {retVal1 : Val}
    (hlm : LiveMatches (hvalid.liveIn cur) excl)
    (hhs : HeapSim ρ excl h1 h2)
    (hes : SroaEnvSim boxReg scalarRegs ρ excl h1 env1 env2)
    (hsteps : EvalSteps prog cfg cur pred env1 h1 retVal1 h1Final) :
    ∃ ρ' retVal2 h2Final,
      EvalSteps prog (sroaCFG boxReg scalarRegs cfg) cur pred env2 h2 retVal2 h2Final ∧
      ValSim ρ' retVal1 retVal2 ∧
      HeapSim ρ' none h1Final h2Final := by
  match hsteps with
  | .retStep _ cur pred blk env1 envPhi1 envEnd1 h1 h1End r retVal1 hblk hphi hinsts hterm hret =>
      have hcurMem := lookupAssoc_mem hblk
      have hblkNe := hvalid.blocksOk (cur, blk) hcurMem
      rcases hvalid.blockProto (cur, blk) hcurMem with ⟨bOut, hproto, htermProto⟩
      rw [hterm] at htermProto
      subst htermProto
      have hblkS : (sroaCFG boxReg scalarRegs cfg).getBlock cur =
          some (sroaBlock boxReg scalarRegs blk) := by
        rw [sroaCFG_getBlock, hblk]; rfl
      have hphiS : ∃ envPhi2,
          (match pred with
           | none => (sroaBlock boxReg scalarRegs blk).phis = [] ∧ envPhi2 = env2
           | some p => evalPhis p env2 (sroaBlock boxReg scalarRegs blk).phis = some envPhi2) ∧
          SroaEnvSim boxReg scalarRegs ρ excl h1 envPhi1 envPhi2 := by
        cases pred with
        | none =>
            rcases hphi with ⟨hNil, hEq⟩
            subst hEq
            exact ⟨env2, ⟨by simp [sroaBlock, hNil], rfl⟩, hes⟩
        | some p =>
            unfold evalPhis at hphi
            cases hlist : evalPhiList p env1 blk.phis with
            | none => simp [hlist] at hphi
            | some ups1 =>
                simp [hlist] at hphi
                subst hphi
                rcases evalPhiList_sroaSim hes hblkNe.1 hlist with ⟨ups2, hlist2, _, happ⟩
                exact ⟨applyUpdates env2 ups2, by simp [sroaBlock, evalPhis, hlist2],
                  happ env1 env2 hes⟩
      rcases hphiS with ⟨envPhi2, hphiStep, hesPhi⟩
      rcases sroaInsts_sound hvalid.scalarsDistinct hproto hblkNe.2.1 hlm hhs hesPhi hinsts with
        ⟨ρ', excl', envEnd2, h2End, hinsts2, hlm', hhs', hes'⟩
      cases excl' with
      | some _ => exact False.elim hlm'
      | none =>
          have hrNe : r ≠ boxReg ∧ r ∉ scalarRegs := by
            have ht := hblkNe.2.2; rw [hterm] at ht; exact ht
          have hrSim := hes'.progAgree r hrNe.1 hrNe.2
          rw [hret] at hrSim
          cases hr2 : envEnd2 r with
          | none => simp [hr2] at hrSim
          | some retVal2 =>
              rw [hr2] at hrSim
              exact ⟨ρ', retVal2, h2End,
                .retStep _ cur pred (sroaBlock boxReg scalarRegs blk) env2 envPhi2 envEnd2
                  h2 h2End r retVal2 hblkS hphiStep hinsts2 hterm hr2,
                hrSim, hhs'⟩
  | .jmpStep _ cur next pred blk env1 envPhi1 envEnd1 h1 h1End h1Final retVal1
      hblk hphi hinsts hterm hrest =>
      have hcurMem := lookupAssoc_mem hblk
      have hblkNe := hvalid.blocksOk (cur, blk) hcurMem
      rcases hvalid.blockProto (cur, blk) hcurMem with ⟨bOut, hproto, htermProto⟩
      have hblkS : (sroaCFG boxReg scalarRegs cfg).getBlock cur =
          some (sroaBlock boxReg scalarRegs blk) := by
        rw [sroaCFG_getBlock, hblk]; rfl
      have hphiS : ∃ envPhi2,
          (match pred with
           | none => (sroaBlock boxReg scalarRegs blk).phis = [] ∧ envPhi2 = env2
           | some p => evalPhis p env2 (sroaBlock boxReg scalarRegs blk).phis = some envPhi2) ∧
          SroaEnvSim boxReg scalarRegs ρ excl h1 envPhi1 envPhi2 := by
        cases pred with
        | none =>
            rcases hphi with ⟨hNil, hEq⟩
            subst hEq
            exact ⟨env2, ⟨by simp [sroaBlock, hNil], rfl⟩, hes⟩
        | some p =>
            unfold evalPhis at hphi
            cases hlist : evalPhiList p env1 blk.phis with
            | none => simp [hlist] at hphi
            | some ups1 =>
                simp [hlist] at hphi
                subst hphi
                rcases evalPhiList_sroaSim hes hblkNe.1 hlist with ⟨ups2, hlist2, _, happ⟩
                exact ⟨applyUpdates env2 ups2, by simp [sroaBlock, evalPhis, hlist2],
                  happ env1 env2 hes⟩
      rcases hphiS with ⟨envPhi2, hphiStep, hesPhi⟩
      rcases sroaInsts_sound hvalid.scalarsDistinct hproto hblkNe.2.1 hlm hhs hesPhi hinsts with
        ⟨ρM, exclM, envEnd2, h2End, hinsts2, hlmM, hhsM, hesM⟩
      have htermAndNext : evalTerm envEnd2 (sroaBlock boxReg scalarRegs blk).term = some (.inl next) ∧
          hvalid.liveIn next = bOut := by
        cases ht : blk.term with
        | jmp t =>
            simp [ht, evalTerm] at hterm
            subst hterm
            rw [ht] at htermProto
            exact ⟨by simp [sroaBlock, ht, evalTerm], htermProto⟩
        | br c t f =>
            have hcNe : c ≠ boxReg ∧ c ∉ scalarRegs := by
              have htb := hblkNe.2.2; rw [ht] at htb; exact htb
            rw [ht] at htermProto
            simp only [ht, evalTerm] at hterm
            cases hc1 : envEnd1 c with
            | none => simp [hc1] at hterm
            | some vc1 =>
                have hcSim := hesM.progAgree c hcNe.1 hcNe.2
                rw [hc1] at hcSim
                cases hc2 : envEnd2 c with
                | none => simp [hc2] at hcSim
                | some vc2 =>
                    rw [hc2] at hcSim
                    cases vc1 with
                    | int _ => simp [hc1] at hterm
                    | ptr _ => simp [hc1] at hterm
                    | bool bv =>
                        have hveq : vc2 = .bool bv := (ValSim.scalar_eq (v1 := .bool bv) trivial hcSim).symm
                        cases bv with
                        | true =>
                            simp [hc1] at hterm; subst hterm
                            exact ⟨by simp [sroaBlock, ht, evalTerm, hc2, hveq], htermProto.1⟩
                        | false =>
                            simp [hc1] at hterm; subst hterm
                            exact ⟨by simp [sroaBlock, ht, evalTerm, hc2, hveq], htermProto.2⟩
        | ret r =>
            simp only [ht, evalTerm] at hterm
            cases hr : envEnd1 r <;> simp [hr] at hterm
      rcases htermAndNext with ⟨hterm2, hliveNext⟩
      have hlmNext : LiveMatches (hvalid.liveIn next) exclM := by rw [hliveNext]; exact hlmM
      rcases sroaSteps_sound hvalid hlmNext hhsM hesM hrest with
        ⟨ρ', retVal2, h2Final, hcont2, hretSim, hhsFinal⟩
      exact ⟨ρ', retVal2, h2Final,
        .jmpStep _ cur next pred (sroaBlock boxReg scalarRegs blk) env2 envPhi2 envEnd2
          h2 h2End h2Final retVal2 hblkS hphiStep hinsts2 hterm2 hcont2,
        hretSim, hhsFinal⟩

theorem bindParams_sroaSim {boxReg : VReg} {scalarRegs : List VReg} {ρ : AddrMap} {h1 : Heap}
    (params : List VReg) (args1 args2 : List Val)
    (env1 env2 : RegEnv)
    (hparams : ∀ p ∈ params, p ≠ boxReg ∧ p ∉ scalarRegs)
    (hargs : ValListSim ρ args1 args2)
    (hes : SroaEnvSim boxReg scalarRegs ρ none h1 env1 env2) :
    SroaEnvSim boxReg scalarRegs ρ none h1 (bindParams env1 params args1) (bindParams env2 params args2) := by
  induction params generalizing args1 args2 env1 env2 with
  | nil => exact hes
  | cons p ps ih =>
      cases args1 with
      | nil =>
          cases args2 with
          | nil => exact hes
          | cons _ _ => exact False.elim hargs
      | cons v1 vs1 =>
          cases args2 with
          | nil => exact False.elim hargs
          | cons v2 vs2 =>
              have hp := hparams p (List.Mem.head _)
              have hps : ∀ q ∈ ps, q ≠ boxReg ∧ q ∉ scalarRegs :=
                fun q hq => hparams q (List.Mem.tail _ hq)
              exact ih vs1 vs2 (env1.set p v1) (env2.set p v2) hps hargs.2
                (hes.set_prog hp.1 hp.2 hargs.1)

/-- **Theorem 2 (Non-Escaping Box SROA Soundness — Exact Output & Zero-Leak Live Count)**:
    Replacing a non-escaping box `boxReg`'s fields with fresh scalar SSA registers `scalarRegs`
    and eliding `box_alloc` / `box_drop` across a multi-block CFG:
    1. Preserves exact scalar return value (`retVal2 = retVal1`),
    2. Preserves exact final live-object count (`h2Final.liveCount = h1Final.liveCount`), and
    3. Preserves zero-leak heap cleanliness (`h1Final.liveCount = 0 → h2Final.liveCount = 0 ∧ ∀ a, h2Final.cells a = none`)! -/
theorem sroaCFG_sound {prog : Prog} {boxReg : VReg} {scalarRegs : List VReg} {cfg : CFG}
    (hvalid : cfg.SroaValid boxReg scalarRegs)
    {argVals : List Val} (hargsScalar : ∀ v ∈ argVals, v.isScalar)
    {retVal : Val} (hretScalar : retVal.isScalar)
    {h1Final : Heap}
    (heval : EvalCFG prog cfg argVals Heap.empty retVal h1Final) :
    ∃ h2Final,
      EvalCFG prog (sroaCFG boxReg scalarRegs cfg) argVals Heap.empty retVal h2Final ∧
      h2Final.liveCount = h1Final.liveCount ∧
      (h1Final.liveCount = 0 → h2Final.liveCount = 0 ∧ ∀ a : Nat, h2Final.cells a = none) := by
  have hargSim : ValListSim (fun _ => none) argVals argVals := by
    clear heval
    induction argVals with
    | nil => trivial
    | cons v vs ih =>
        exact ⟨ValSim.of_scalar _ (hargsScalar v (List.Mem.head _)),
          ih (fun x hx => hargsScalar x (List.Mem.tail _ hx))⟩
  cases heval with
  | intro _ _ _ _ _ hsteps =>
      have hes0 : SroaEnvSim boxReg scalarRegs (fun _ => none) none Heap.empty
          RegEnv.empty RegEnv.empty := {
        progAgree := fun _ _ _ => trivial
        boxLive := fun _ h => by cases h
      }
      have hesInit := bindParams_sroaSim cfg.params argVals argVals RegEnv.empty RegEnv.empty
        hvalid.paramsOk hargSim hes0
      have hlm0 : LiveMatches (hvalid.liveIn cfg.entry) none := by
        rw [hvalid.entryDead]; trivial
      rcases sroaSteps_sound hvalid hlm0 HeapSim.empty hesInit hsteps with
        ⟨ρ', retVal2, h2Final, hsteps2, hretSim, hhsFinal⟩
      have hretEq : retVal = retVal2 := ValSim.scalar_eq hretScalar hretSim
      subst hretEq
      have hliveEq : h2Final.liveCount = h1Final.liveCount := hhsFinal.liveDelta.symm
      refine ⟨h2Final, .intro _ _ _ _ _ hsteps2, hliveEq, ?_⟩
      intro hz1
      have hz2 : h2Final.liveCount = 0 := hliveEq.trans hz1
      exact ⟨hz2, Heap.liveCount_zero_all_none hhsFinal.wf2 hz2⟩

/-! ============================================================================
    Part 5: End-to-End Composition (Multi-Block Inlining + Non-Escaping Box SROA)
    ============================================================================ -/

/-- **Theorem 3 (End-to-End Hot Inlining + Non-Escaping Box SROA Composition Soundness)**:
    Splicing a multi-block helper `callee` into `caller` with fresh vreg/block renaming and
    return-value PHI merging, followed by SROA eliminating a non-escaping box `boxReg` in the
    inlined CFG, preserves exact scalar output and exact zero-leak live count. -/
theorem hotInline_then_sroa_sound {prog : Prog} {caller callee : CFG} {site : CallSiteSplit}
    {vOff bOff : Nat} {boxReg : VReg} {scalarRegs : List VReg}
    {argVals : List Val} {retVal : Val} {h1Final : Heap}
    (hB : caller.Bounds vOff bOff)
    (hMatch : site.Matches prog caller callee)
    (hUniq : UniqueKeys callee.blocks)
    (hSroa : (inlineCFG caller callee site vOff bOff).SroaValid boxReg scalarRegs)
    (hargsScalar : ∀ v ∈ argVals, v.isScalar)
    (hretScalar : retVal.isScalar)
    (heval : EvalCFG prog caller argVals Heap.empty retVal h1Final) :
    ∃ h2Final,
      EvalCFG prog (sroaCFG boxReg scalarRegs (inlineCFG caller callee site vOff bOff))
        argVals Heap.empty retVal h2Final ∧
      h2Final.liveCount = h1Final.liveCount ∧
      (h1Final.liveCount = 0 → h2Final.liveCount = 0 ∧ ∀ a : Nat, h2Final.cells a = none) := by
  have hInlined := inlineCFG_sound hB hMatch hUniq heval
  exact sroaCFG_sound hSroa hargsScalar hretScalar hInlined

/-! ============================================================================
    Part 6: Explicit Fail-Closed Negative-Control Counterexamples
    ============================================================================ -/

/-- Multi-return diamond callee `absLike(x)`:
    if `x < 0` returns `0 - x` (block 1), else returns `x` (block 2). -/
def diamondCallee : CFG :=
  { params := [0]
    entry := 0
    blocks := [
      (0, { phis := []
            insts := [.constInt 1 0, .binOp 2 .lt 0 1]
            term := .br 2 1 2 }),
      (1, { phis := []
            insts := [.binOp 3 .sub 1 0]
            term := .ret 3 }),
      (2, { phis := []
            insts := []
            term := .ret 0 })
    ] }

/-- Caller using vreg `1` live across a call to `diamondCallee` (fid = 1):
    `v1 := 10; v2 := call diamondCallee(v0); v3 := v1 + v2; ret v3`. -/
def callerWithLiveV1 : CFG :=
  { params := [0]
    entry := 0
    blocks := [
      (0, { phis := []
            insts := [.constInt 1 10, .call 2 1 [0], .binOp 3 .add 1 2]
            term := .ret 3 })
    ] }

def splitLiveV1 : CallSiteSplit :=
  { callBlkId := 0
    preInsts := [.constInt 1 10]
    dst := 2
    calleeId := 1
    argRegs := [0]
    postInsts := [.binOp 3 .add 1 2]
    origPhis := []
    origTerm := .ret 3 }

def progDiamond : Prog
  | 1 => some diamondCallee
  | _ => none

/-- **Negative Control 1**: Omitting fresh vreg renaming (`vOff = 0`) causes callee's
    `constInt 1 0` to clobber caller's live register `v1 = 10`, producing `5` instead of `15`! -/
theorem neg_inline_vreg_collision_fails :
    runCFGResult progDiamond 20 callerWithLiveV1 [.int (-5)] = some (.int 15, 0) ∧
    runCFGResult progDiamond 20 (inlineCFG callerWithLiveV1 diamondCallee splitLiveV1 0 1) [.int (-5)] =
      some (.int 5, 0) := by
  decide

/-- **Negative Control 2**: A merge-block PHI that drops one return block's incoming edge
    (omitting block 2 of `diamondCallee`) gets stuck (`none`) on the `x ≥ 0` branch! -/
def brokenMergeCFG : CFG :=
  let good := inlineCFG callerWithLiveV1 diamondCallee splitLiveV1 10 1
  { good with
    blocks := good.blocks.map fun (b, blk) =>
      if b = 1 then
        (b, { blk with phis := [{ dst := 2, incoming := [(shiftBlock 1 1, shiftVReg 10 3)] }] })
      else (b, blk) }

theorem neg_inline_missing_phi_edge_fails :
    runCFGResult progDiamond 20 callerWithLiveV1 [.int 7] = some (.int 17, 0) ∧
    runCFGResult progDiamond 20 brokenMergeCFG [.int 7] = none := by
  decide

/-- **Negative Control 3**: Escaping box (aliased via `copy` and read through alias `v2`):
    eliding `boxAlloc 1` leaves `v1` uninitialized so `copy 2 1` fails (`none`)! -/
def escapingBoxCFG : CFG :=
  { params := [0]
    entry := 0
    blocks := [
      (0, { phis := []
            insts := [.boxAlloc 1 [0], .copy 2 1, .boxGet 3 2 0, .boxDrop 2]
            term := .ret 3 })
    ] }

theorem neg_sroa_escaping_box_fails :
    runCFGResult (fun _ => none) 10 escapingBoxCFG [.int 42] = some (.int 42, 0) ∧
    runCFGResult (fun _ => none) 10 (sroaCFG 1 [10] escapingBoxCFG) [.int 42] = none := by
  decide

/-- **Negative Control 4**: Missing `box_drop` leaks (`liveCount = 1` in original vs `0` in SROA),
    violating exact live-count preservation when the paired-drop protocol is omitted! -/
def leakingBoxCFG : CFG :=
  { params := [0]
    entry := 0
    blocks := [
      (0, { phis := []
            insts := [.boxAlloc 1 [0], .boxGet 2 1 0]
            term := .ret 2 })
    ] }

theorem neg_sroa_missing_drop_leaks :
    runCFGResult (fun _ => none) 10 leakingBoxCFG [.int 9] = some (.int 9, 1) ∧
    runCFGResult (fun _ => none) 10 (sroaCFG 1 [10] leakingBoxCFG) [.int 9] = some (.int 9, 0) := by
  decide

/-- **Negative Control 5**: Reading `initReg` directly at `box_get` without snapshotting into
    a fresh scalar register at `box_alloc` produces the wrong value when `initReg` is overwritten! -/
def overwriteInitBoxCFG : CFG :=
  { params := [0]
    entry := 0
    blocks := [
      (0, { phis := []
            insts := [.boxAlloc 1 [0], .constInt 0 999, .boxGet 2 1 0, .boxDrop 1]
            term := .ret 2 })
    ] }

def brokenNoSnapshotCFG : CFG :=
  { params := [0]
    entry := 0
    blocks := [
      (0, { phis := []
            insts := [.constInt 0 999, .copy 2 0]
            term := .ret 2 })
    ] }

theorem neg_sroa_no_snapshot_copy_fails :
    runCFGResult (fun _ => none) 10 overwriteInitBoxCFG [.int 7] = some (.int 7, 0) ∧
    runCFGResult (fun _ => none) 10 (sroaCFG 1 [10] overwriteInitBoxCFG) [.int 7] = some (.int 7, 0) ∧
    runCFGResult (fun _ => none) 10 brokenNoSnapshotCFG [.int 7] = some (.int 999, 0) := by
  decide

/-! ============================================================================
    Part 7: Executable Kernel-Checked `decide` Witnesses & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- Witness 1: Multi-block diamond callee inlined with fresh renaming (`vOff = 10`, `bOff = 1`)
    matches original caller on both return branches (`x = -5` and `x = 7`). -/
theorem witness_inline_diamond_both_branches :
    runCFGResult progDiamond 20 callerWithLiveV1 [.int (-5)] =
      runCFGResult progDiamond 20 (inlineCFG callerWithLiveV1 diamondCallee splitLiveV1 10 1) [.int (-5)] ∧
    runCFGResult progDiamond 20 callerWithLiveV1 [.int 7] =
      runCFGResult progDiamond 20 (inlineCFG callerWithLiveV1 diamondCallee splitLiveV1 10 1) [.int 7] ∧
    runCFGResult progDiamond 20 (inlineCFG callerWithLiveV1 diamondCallee splitLiveV1 10 1) [.int (-5)] =
      some (.int 15, 0) ∧
    runCFGResult progDiamond 20 (inlineCFG callerWithLiveV1 diamondCallee splitLiveV1 10 1) [.int 7] =
      some (.int 17, 0) := by
  decide

/-- Witness 2: Non-escaping 2-field box across a multi-block diamond CFG:
    block 0 allocates box `(x, y)` in vreg 2 and branches on `x < y`;
    block 1 reads field 0; block 2 reads field 1;
    block 3 merges via PHI, adds field 0 + field 1, drops box 2, and returns! -/
def multiBlockBoxCFG : CFG :=
  { params := [0, 1]
    entry := 0
    blocks := [
      (0, { phis := []
            insts := [.boxAlloc 2 [0, 1], .binOp 3 .lt 0 1]
            term := .br 3 1 2 }),
      (1, { phis := []
            insts := [.boxGet 4 2 0]
            term := .jmp 3 }),
      (2, { phis := []
            insts := [.boxGet 5 2 1]
            term := .jmp 3 }),
      (3, { phis := [{ dst := 6, incoming := [(1, 4), (2, 5)] }]
            insts := [.boxGet 7 2 1, .binOp 8 .add 6 7, .boxDrop 2]
            term := .ret 8 })
    ] }

theorem witness_sroa_multiblock_box_zero_leak :
    runCFGResult (fun _ => none) 20 multiBlockBoxCFG [.int 3, .int 10] = some (.int 13, 0) ∧
    runCFGResult (fun _ => none) 20 (sroaCFG 2 [20, 21] multiBlockBoxCFG) [.int 3, .int 10] =
      some (.int 13, 0) ∧
    runCFGResult (fun _ => none) 20 multiBlockBoxCFG [.int 12, .int 5] = some (.int 10, 0) ∧
    runCFGResult (fun _ => none) 20 (sroaCFG 2 [20, 21] multiBlockBoxCFG) [.int 12, .int 5] =
      some (.int 10, 0) := by
  decide

-- Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`):
-- Every main theorem depends strictly on Lean's core kernel axioms (zero `sorryAx`, zero custom axioms).

/-- info: 'ZedVerify.HotInlineSroaSound.Heap.liveCount_zero_all_none' does not depend on any axioms -/
#guard_msgs in #print axioms Heap.liveCount_zero_all_none

/-- info: 'ZedVerify.HotInlineSroaSound.callee_spliced_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms callee_spliced_sim

/-- info: 'ZedVerify.HotInlineSroaSound.inlineCFG_steps_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inlineCFG_steps_sim

/-- info: 'ZedVerify.HotInlineSroaSound.inlineCFG_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inlineCFG_sound

/-- info: 'ZedVerify.HotInlineSroaSound.sroaInsts_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sroaInsts_sound

/-- info: 'ZedVerify.HotInlineSroaSound.sroaSteps_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sroaSteps_sound

/-- info: 'ZedVerify.HotInlineSroaSound.sroaCFG_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sroaCFG_sound

/-- info: 'ZedVerify.HotInlineSroaSound.hotInline_then_sroa_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hotInline_then_sroa_sound

/--
info: 'ZedVerify.HotInlineSroaSound.neg_inline_vreg_collision_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms neg_inline_vreg_collision_fails

/-- info: 'ZedVerify.HotInlineSroaSound.neg_sroa_missing_drop_leaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms neg_sroa_missing_drop_leaks

end ZedVerify.HotInlineSroaSound
