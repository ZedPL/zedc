/-
  Wave 75 — Zero-Trust Lean 4.36.0 Formal Soundness Proof
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/OptFipStaticallyUniqueInPlaceSetSound.lean

  Fully-In-Place (FIP) Statically-Unique Array `.set(i, v)` Reuse in Generation Loops:
  Formalizes and machine-proves that in a generation loop updating an array binding
  `a' = a.set(i, v)`, whenever:
    1. Entry uniqueness holds (`entryUnique = true`, so generation `a` enters the loop
       with `rc == 1` and no external alias),
    2. Every read of the pre-update generation `a` strictly precedes the unique write
       `a' = a.set(i, v)` (and every read of `a'` follows that write),
    3. There is exactly one `.set` write to generation `a` per iteration, and
    4. All six surviving-alias / escape edges `E1..E6` are statically absent:
         - E1 (`e1ReturnOldGen`):    returning/yielding old generation `a`
         - E2 (`e2HeapStoreAlias`):  storing `a` into a heap container / global slot
         - E3 (`e3PolyAnyEscape`):   boxing/coercing `a` into a polymorphic `#any` slot
         - E4 (`e4LocalDupAlias`):   explicit local `dup` / alias copy surviving `.set`
         - E5 (`e5EscapingCall`):    passing `a` to an escaping/owning callee
         - E6 (`e6PhiSharedMerge`):  CFG PHI merge with a shared/non-unique buffer

  then mutating the backing buffer directly in place WITHOUT a runtime `rc == 1` branch
  check produces:
    - an observably identical final array and scalar accumulator across arbitrary trip counts
      relative to both pure functional copy-then-drop semantics and runtime-checked COW,
    - zero runtime `rc == 1` branch checks (`rcChecks = 0`),
    - zero inner-loop heap allocations and zero inner-loop frees,
    - exact backing-buffer identity reuse (`curBuf = initBuf`), and
    - zero memory leaks (`liveBufCount = 1` throughout the loop, `liveBufCount = 0` after
      final caller drop).

  Structure:
    - Section 1: Concrete Perceus Backing-Buffer Heap, Telemetry, and `List.set` Lemmas.
    - Section 2: Generation-Loop IR, Escape Edges `E1..E6`, and Fail-Closed Verifier.
    - Section 3: Three Concrete Semantics (Functional Copy-Drop, Runtime-Checked COW,
                 Branchless FIP In-Place) and Fail-Closed Compiler Dispatch.
    - Section 4: Core Heap & Buffer Invariants (`liveBufCount`, `alloc`, `drop`, `inPlaceSet`).
    - Section 5: Universal Soundness Theorems (Body Bisimulation, Single-Iteration &
                 `n`-Trip Loop Bisimulation, Zero-RC-Check & Zero-Leak Theorems,
                 Fail-Closed Compiler Dispatch Soundness, and Guard Completeness).
    - Section 6: Concrete Executable Positive Witnesses & Negative-Control Counterexample
                 Theorems for Every Precondition (`readAfterWrite`, `multipleWrites`,
                 `missingWrite`, `readNewBeforeWrite`, all six `E1..E6`, and `nonUniqueEntry`).

  Pure Lean 4 core (`Init` only — zero external dependencies).
  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/OptFipStaticallyUniqueInPlaceSetSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/OptFipStaticallyUniqueInPlaceSetSound.lean
-/

namespace ZedVerify.OptFipStaticallyUniqueInPlaceSetSound

/-! ## Section 1: Concrete Perceus Backing-Buffer Heap, Telemetry & List Helpers -/

abbrev BufId   := Nat
abbrev ElemVal := Int

/-- A heap-allocated backing buffer with explicit Perceus reference count and payload.
    `rc = 0` denotes a reclaimed/freed slot; `rc ≥ 1` denotes a live backing buffer. -/
structure BufCell where
  rc   : Nat
  data : List ElemVal
  deriving DecidableEq, Repr

/-- Exact runtime cost & memory telemetry counters. -/
structure MemStats where
  allocs        : Nat := 0
  frees         : Nat := 0
  rcChecks      : Nat := 0
  inPlaceWrites : Nat := 0
  deriving DecidableEq, Repr

/-- Concrete finite Perceus array heap with explicit memory-safety fault flag. -/
structure Heap where
  bufs  : List BufCell
  fault : Bool := false
  stats : MemStats := {}
  deriving DecidableEq, Repr

/-- Count of currently live backing buffers (`rc > 0`) in a buffer table. -/
def liveBufCountList : List BufCell → Nat
  | []      => 0
  | c :: cs => (if c.rc > 0 then 1 else 0) + liveBufCountList cs

/-- Count of currently live backing buffers in a heap (zero-leak invariant metric). -/
def Heap.liveBufCount (h : Heap) : Nat :=
  liveBufCountList h.bufs

/-- Look up a backing buffer cell by `BufId`. -/
def Heap.getBuf (h : Heap) (b : BufId) : Option BufCell :=
  h.bufs[b]?

/-- Read the reference count of `b` (0 if out-of-range or freed). -/
def Heap.rcOf (h : Heap) (b : BufId) : Nat :=
  match h.getBuf b with
  | some c => c.rc
  | none   => 0

/-- Observable array value of buffer `b` (returns `none` if freed or out-of-range). -/
def Heap.dataOf (h : Heap) (b : BufId) : Option (List ElemVal) :=
  match h.getBuf b with
  | some c => if c.rc > 0 then some c.data else none
  | none   => none

/-- Read element `idx` from live buffer `b` (returns `none` if freed or OOB). -/
def Heap.readElem (h : Heap) (b : BufId) (idx : Nat) : Option ElemVal :=
  match h.dataOf b with
  | some xs => xs[idx]?
  | none    => none

/-- Allocate a fresh uniquely owned (`rc = 1`) backing buffer with contents `xs`. -/
def Heap.alloc (h : Heap) (xs : List ElemVal) : Heap × BufId :=
  let bid := h.bufs.length
  let cell : BufCell := { rc := 1, data := xs }
  let h' : Heap := {
    bufs  := h.bufs ++ [cell]
    fault := h.fault
    stats := { h.stats with allocs := h.stats.allocs + 1 }
  }
  (h', bid)

/-- Increment reference count (`dup`) of a live buffer; faults on freed/missing buffer. -/
def Heap.dup (h : Heap) (b : BufId) : Heap :=
  match h.getBuf b with
  | some c =>
      if c.rc > 0 then
        { h with bufs := h.bufs.set b { c with rc := c.rc + 1 } }
      else
        { h with fault := true }
  | none =>
      { h with fault := true }

/-- Decrement reference count (`drop`) of a live buffer, freeing when `rc` reaches 0. -/
def Heap.drop (h : Heap) (b : BufId) : Heap :=
  match h.getBuf b with
  | some c =>
      if c.rc > 0 then
        let newRc := c.rc - 1
        let frees' := if newRc == 0 then h.stats.frees + 1 else h.stats.frees
        { bufs  := h.bufs.set b { c with rc := newRc }
          fault := h.fault
          stats := { h.stats with frees := frees' } }
      else
        { h with fault := true }
  | none =>
      { h with fault := true }

/-- Pure functional array update `a' = a.set(idx, v)` allocating a fresh buffer `b'`
    with `rc = 1` while leaving `b` untouched (Perceus drops `b` when its binding dies). -/
def Heap.functionalSet (h : Heap) (b : BufId) (idx : Nat) (v : ElemVal) : Heap × BufId :=
  match h.getBuf b with
  | some c =>
      if c.rc > 0 then
        h.alloc (c.data.set idx v)
      else
        ({ h with fault := true }, b)
  | none =>
      ({ h with fault := true }, b)

/-- Runtime-checked COW array update `a' = a.set(idx, v)` with explicit `rc == 1` branch. -/
def Heap.cowSet (h : Heap) (b : BufId) (idx : Nat) (v : ElemVal) : Heap × BufId :=
  let hChk : Heap := { h with stats := { h.stats with rcChecks := h.stats.rcChecks + 1 } }
  match hChk.getBuf b with
  | some c =>
      if c.rc == 1 then
        let hMut : Heap := {
          bufs  := hChk.bufs.set b { c with data := c.data.set idx v }
          fault := hChk.fault
          stats := { hChk.stats with inPlaceWrites := hChk.stats.inPlaceWrites + 1 }
        }
        (hMut, b)
      else if c.rc > 1 then
        let hDec : Heap := {
          bufs  := hChk.bufs.set b { c with rc := c.rc - 1 }
          fault := hChk.fault
          stats := hChk.stats
        }
        hDec.alloc (c.data.set idx v)
      else
        ({ hChk with fault := true }, b)
  | none =>
      ({ hChk with fault := true }, b)

/-- Branchless FIP statically-unique in-place array update `a' = a.set(idx, v)`:
    mutates backing buffer `b` directly in place with ZERO `rc == 1` branch checks,
    ZERO allocations, and ZERO frees. -/
def Heap.fipInPlaceSet (h : Heap) (b : BufId) (idx : Nat) (v : ElemVal) : Heap × BufId :=
  match h.getBuf b with
  | some c =>
      if c.rc > 0 then
        let hMut : Heap := {
          bufs  := h.bufs.set b { c with data := c.data.set idx v }
          fault := h.fault
          stats := { h.stats with inPlaceWrites := h.stats.inPlaceWrites + 1 }
        }
        (hMut, b)
      else
        ({ h with fault := true }, b)
  | none =>
      ({ h with fault := true }, b)

/-- Initial single-array heap containing one uniquely owned buffer (`BufId = 0`, `rc = 1`). -/
def mkUniqueHeap (initData : List ElemVal) : Heap × BufId :=
  Heap.alloc { bufs := [] } initData

/-- Initial shared-array heap containing one aliased buffer (`BufId = 0`, `rc = 2`). -/
def mkSharedHeap (initData : List ElemVal) : Heap × BufId :=
  let (h1, b) := mkUniqueHeap initData
  (h1.dup b, b)

/-! ## Section 2: Generation-Loop IR, Escape Edges E1..E6 & Fail-Closed Verifier -/

/-- The six forbidden alias / escape edges `E1..E6` that can create a surviving alias
    to generation `a` and invalidate branchless FIP in-place `.set` reuse. -/
inductive AliasEscapeEdge where
  /-- E1: Returning or yielding old generation `a` from the loop/frame. -/
  | e1ReturnOldGen
  /-- E2: Storing `a` into a heap container or global root. -/
  | e2HeapStoreAlias
  /-- E3: Boxing/coercing `a` into a polymorphic `#any` slot. -/
  | e3PolyAnyEscape
  /-- E4: Explicit local `dup` / alias copy of `a` surviving past `.set`. -/
  | e4LocalDupAlias
  /-- E5: Passing `a` to an escaping / owning callee. -/
  | e5EscapingCall
  /-- E6: CFG PHI join merging `a` with a shared / non-unique buffer. -/
  | e6PhiSharedMerge
  deriving DecidableEq, Repr

/-- Deterministic affine expression over `(iter, acc)` used for array indices and values. -/
structure AffineExpr where
  iterCoeff : Int := 0
  accCoeff  : Int := 0
  constTerm : Int := 0
  deriving DecidableEq, Repr

def AffineExpr.eval (e : AffineExpr) (iter : Nat) (acc : Int) : Int :=
  e.iterCoeff * Int.ofNat iter + e.accCoeff * acc + e.constTerm

def AffineExpr.evalNat (e : AffineExpr) (iter : Nat) (acc : Int) : Nat :=
  (e.eval iter acc).toNat

/-- Concrete IR instructions inside a generation-loop body for array generation `a`. -/
inductive LoopInstr where
  /-- Read `a[idx]` from the pre-update generation `a` and add it to `acc`. -/
  | readOldGen (idxExpr : AffineExpr)
  /-- Read `a'[idx]` from the post-update generation `a'` and add it to `acc`. -/
  | readNewGen (idxExpr : AffineExpr)
  /-- Generation update `a' = a.set(idx, val)` consuming generation `a`. -/
  | setGen (idxExpr : AffineExpr) (valExpr : AffineExpr)
  /-- Surviving alias / escape event on generation `a` (one of `E1..E6`). -/
  | aliasEscape (edge : AliasEscapeEdge)
  deriving DecidableEq, Repr

/-- A generation-loop program carrying an entry-uniqueness certificate and loop body. -/
structure LoopProg where
  entryUnique : Bool
  body        : List LoopInstr
  deriving DecidableEq, Repr

/-- Structured fail-closed rejection diagnostics for the FIP `.set` reuse verifier. -/
inductive RejectReason where
  | nonUniqueEntry
  | readAfterWrite
  | readNewBeforeWrite
  | multipleWrites
  | missingWrite
  | forbiddenEscape (edge : AliasEscapeEdge)
  deriving DecidableEq, Repr

/-- Decidable result of static FIP `.set` eligibility verification. -/
inductive VerifyResult where
  | ok
  | reject (reason : RejectReason)
  deriving DecidableEq, Repr

/-- Two-phase static checker enforcing:
    - every `readOldGen` precedes the unique `setGen`,
    - every `readNewGen` follows the unique `setGen`,
    - exactly one `setGen` occurs in the loop body, and
    - none of the six escape edges `E1..E6` occur. -/
def checkBodyInstrs (seenWrite : Bool) : List LoopInstr → VerifyResult
  | [] =>
      if seenWrite then .ok else .reject .missingWrite
  | .readOldGen _ :: rest =>
      if seenWrite then .reject .readAfterWrite else checkBodyInstrs false rest
  | .readNewGen _ :: rest =>
      if seenWrite then checkBodyInstrs true rest else .reject .readNewBeforeWrite
  | .setGen _ _ :: rest =>
      if seenWrite then .reject .multipleWrites else checkBodyInstrs true rest
  | .aliasEscape edge :: _ =>
      .reject (.forbiddenEscape edge)

/-- Fail-closed static eligibility verifier for branchless FIP in-place `.set` reuse. -/
def verifyFipLoop (prog : LoopProg) : VerifyResult :=
  if !prog.entryUnique then
    .reject .nonUniqueEntry
  else
    checkBodyInstrs false prog.body

/-! ## Section 3: Concrete Operational Semantics & Fail-Closed Compiler Dispatch -/

/-- Execution state during a single functional (copy-then-drop) loop iteration. -/
structure FuncBodyState where
  h       : Heap
  oldBuf  : BufId
  newBuf  : Option BufId
  acc     : Int
  escaped : List BufId
  deriving DecidableEq, Repr

/-- Execute one instruction under pure functional (copy-then-drop) semantics. -/
def stepFuncInstr (iter : Nat) (st : FuncBodyState) : LoopInstr → FuncBodyState
  | .readOldGen idxExpr =>
      let idx := idxExpr.evalNat iter st.acc
      let delta := (st.h.readElem st.oldBuf idx).getD 0
      { st with acc := st.acc + delta }
  | .readNewGen idxExpr =>
      match st.newBuf with
      | some bNew =>
          let idx := idxExpr.evalNat iter st.acc
          let delta := (st.h.readElem bNew idx).getD 0
          { st with acc := st.acc + delta }
      | none =>
          { st with h := { st.h with fault := true } }
  | .setGen idxExpr valExpr =>
      let idx := idxExpr.evalNat iter st.acc
      let val := valExpr.eval iter st.acc
      let (h', bNew) := st.h.functionalSet st.oldBuf idx val
      { st with h := h', newBuf := some bNew }
  | .aliasEscape _ =>
      let h' := st.h.dup st.oldBuf
      { st with h := h', escaped := st.escaped ++ [st.oldBuf] }

def execFuncInstrs (iter : Nat) : List LoopInstr → FuncBodyState → FuncBodyState
  | [], st          => st
  | ins :: rest, st => execFuncInstrs iter rest (stepFuncInstr iter st ins)

/-- Loop-level state shared across all three semantics. -/
structure LoopState where
  h       : Heap
  curBuf  : BufId
  acc     : Int
  escaped : List BufId := []
  deriving DecidableEq, Repr

/-- Execute one generation-loop iteration under pure functional copy-then-drop semantics:
    after the body finishes, `oldBuf` is dropped (freeing it if `rc == 1`), and `curBuf`
    advances to the newly written generation `newBuf` (or `oldBuf` if no write ran). -/
def execIterFunctional (iter : Nat) (body : List LoopInstr) (st : LoopState) : LoopState :=
  let initBody : FuncBodyState := {
    h       := st.h
    oldBuf  := st.curBuf
    newBuf  := none
    acc     := st.acc
    escaped := st.escaped
  }
  let finBody := execFuncInstrs iter body initBody
  match finBody.newBuf with
  | some bNew =>
      let hDropped := finBody.h.drop finBody.oldBuf
      { h := hDropped, curBuf := bNew, acc := finBody.acc, escaped := finBody.escaped }
  | none =>
      { h := finBody.h, curBuf := finBody.oldBuf, acc := finBody.acc, escaped := finBody.escaped }

/-- Execute `trips` iterations under pure functional copy-then-drop semantics. -/
def execLoopFunctionalAux (startIter : Nat) : Nat → List LoopInstr → LoopState → LoopState
  | 0, _, st        => st
  | n + 1, body, st =>
      let st1 := execIterFunctional startIter body st
      execLoopFunctionalAux (startIter + 1) n body st1

def execLoopFunctional (trips : Nat) (body : List LoopInstr) (st : LoopState) : LoopState :=
  execLoopFunctionalAux 0 trips body st

/-- Execute one instruction under runtime-checked COW semantics (`rc == 1` branch). -/
def stepCowInstr (iter : Nat) (st : LoopState) : LoopInstr → LoopState
  | .readOldGen idxExpr =>
      let idx := idxExpr.evalNat iter st.acc
      let delta := (st.h.readElem st.curBuf idx).getD 0
      { st with acc := st.acc + delta }
  | .readNewGen idxExpr =>
      let idx := idxExpr.evalNat iter st.acc
      let delta := (st.h.readElem st.curBuf idx).getD 0
      { st with acc := st.acc + delta }
  | .setGen idxExpr valExpr =>
      let idx := idxExpr.evalNat iter st.acc
      let val := valExpr.eval iter st.acc
      let (h', b') := st.h.cowSet st.curBuf idx val
      { st with h := h', curBuf := b' }
  | .aliasEscape _ =>
      let h' := st.h.dup st.curBuf
      { st with h := h', escaped := st.escaped ++ [st.curBuf] }

def execCowInstrs (iter : Nat) : List LoopInstr → LoopState → LoopState
  | [], st          => st
  | ins :: rest, st => execCowInstrs iter rest (stepCowInstr iter st ins)

def execIterCow (iter : Nat) (body : List LoopInstr) (st : LoopState) : LoopState :=
  execCowInstrs iter body st

def execLoopCowAux (startIter : Nat) : Nat → List LoopInstr → LoopState → LoopState
  | 0, _, st        => st
  | n + 1, body, st =>
      let st1 := execIterCow startIter body st
      execLoopCowAux (startIter + 1) n body st1

def execLoopCow (trips : Nat) (body : List LoopInstr) (st : LoopState) : LoopState :=
  execLoopCowAux 0 trips body st

/-- Execute one instruction under branchless FIP statically-unique in-place semantics:
    mutates `curBuf` directly in place with ZERO `rc == 1` checks, ZERO allocations,
    and ZERO frees. -/
def stepFipInstr (iter : Nat) (st : LoopState) : LoopInstr → LoopState
  | .readOldGen idxExpr =>
      let idx := idxExpr.evalNat iter st.acc
      let delta := (st.h.readElem st.curBuf idx).getD 0
      { st with acc := st.acc + delta }
  | .readNewGen idxExpr =>
      let idx := idxExpr.evalNat iter st.acc
      let delta := (st.h.readElem st.curBuf idx).getD 0
      { st with acc := st.acc + delta }
  | .setGen idxExpr valExpr =>
      let idx := idxExpr.evalNat iter st.acc
      let val := valExpr.eval iter st.acc
      let (h', b') := st.h.fipInPlaceSet st.curBuf idx val
      { st with h := h', curBuf := b' }
  | .aliasEscape _ =>
      let h' := st.h.dup st.curBuf
      { st with h := h', escaped := st.escaped ++ [st.curBuf] }

def execFipInstrs (iter : Nat) : List LoopInstr → LoopState → LoopState
  | [], st          => st
  | ins :: rest, st => execFipInstrs iter rest (stepFipInstr iter st ins)

def execIterFip (iter : Nat) (body : List LoopInstr) (st : LoopState) : LoopState :=
  execFipInstrs iter body st

def execLoopFipAux (startIter : Nat) : Nat → List LoopInstr → LoopState → LoopState
  | 0, _, st        => st
  | n + 1, body, st =>
      let st1 := execIterFip startIter body st
      execLoopFipAux (startIter + 1) n body st1

def execLoopFip (trips : Nat) (body : List LoopInstr) (st : LoopState) : LoopState :=
  execLoopFipAux 0 trips body st

/-- Fail-closed compiler dispatch: emits branchless FIP in-place `.set` reuse iff
    `verifyFipLoop prog = .ok`, and otherwise retains pure functional copy-then-drop. -/
def compileAndExecLoop (trips : Nat) (prog : LoopProg) (st : LoopState) : LoopState :=
  match verifyFipLoop prog with
  | .ok       => execLoopFip trips prog.body st
  | .reject _ => execLoopFunctional trips prog.body st

/-- Observable snapshot of a loop execution: final array contents, accumulator,
    escaped-alias observations, and memory-safety fault flag. -/
structure ObservableOutcome where
  finalArray    : Option (List ElemVal)
  finalAcc      : Int
  escapedArrays : List (Option (List ElemVal))
  fault         : Bool
  deriving DecidableEq, Repr

def observe (st : LoopState) : ObservableOutcome :=
  { finalArray    := st.h.dataOf st.curBuf
    finalAcc      := st.acc
    escapedArrays := st.escaped.map (fun b => st.h.dataOf b)
    fault         := st.h.fault }

/-! ## Section 4: Core List, Buffer & Memory-Leak Invariant Lemmas -/

theorem getElem?_set_eq {α : Type} :
    ∀ (xs : List α) (i : Nat) (v : α), i < xs.length → (xs.set i v)[i]? = some v
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, i + 1, v, h => by
      simp only [List.set, List.getElem?_cons_succ]
      exact getElem?_set_eq xs i v (Nat.lt_of_succ_lt_succ h)

theorem getElem?_set_ne {α : Type} :
    ∀ (xs : List α) (i j : Nat) (v : α), i ≠ j → (xs.set i v)[j]? = xs[j]?
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, h => False.elim (h rfl)
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: xs, i + 1, j + 1, v, h => by
      simp only [List.set, List.getElem?_cons_succ]
      exact getElem?_set_ne xs i j v (fun heq => h (congrArg Nat.succ heq))

theorem lt_length_of_getElem?_eq_some {α : Type} :
    ∀ (xs : List α) (i : Nat) (v : α), xs[i]? = some v → i < xs.length
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: xs, i + 1, v, h => by
      simp only [List.getElem?_cons_succ] at h
      exact Nat.succ_lt_succ (lt_length_of_getElem?_eq_some xs i v h)

theorem getElem?_append_left_of_lt {α : Type} :
    ∀ (xs ys : List α) (i : Nat), i < xs.length → (xs ++ ys)[i]? = xs[i]?
  | [], _, _, h => by cases h
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, i + 1, h => by
      simp only [List.cons_append, List.getElem?_cons_succ]
      exact getElem?_append_left_of_lt xs ys i (Nat.lt_of_succ_lt_succ h)

theorem getElem?_append_self_single {α : Type} :
    ∀ (xs : List α) (v : α), (xs ++ [v])[xs.length]? = some v
  | [], _ => rfl
  | _ :: xs, v => by
      simp only [List.cons_append, List.length_cons, List.getElem?_cons_succ]
      exact getElem?_append_self_single xs v

theorem liveBufCountList_append_single :
    ∀ (xs : List BufCell) (c : BufCell),
      liveBufCountList (xs ++ [c]) = liveBufCountList xs + (if c.rc > 0 then 1 else 0)
  | [], c => by simp [liveBufCountList]
  | x :: xs, c => by
      simp only [List.cons_append, liveBufCountList, liveBufCountList_append_single xs c]
      omega

theorem liveBufCountList_set :
    ∀ (xs : List BufCell) (i : Nat) (old new : BufCell),
      xs[i]? = some old →
      liveBufCountList (xs.set i new) + (if old.rc > 0 then 1 else 0) =
      liveBufCountList xs + (if new.rc > 0 then 1 else 0)
  | [], _, _, _, h => by simp at h
  | x :: xs, 0, old, new, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set, liveBufCountList]
      omega
  | x :: xs, i + 1, old, new, h => by
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set, liveBufCountList]
      have ih := liveBufCountList_set xs i old new h
      omega

/-- Allocating a fresh buffer increments `liveBufCount` by 1 and preserves all existing buffers. -/
theorem Heap.alloc_props (h : Heap) (xs : List ElemVal) :
    (h.alloc xs).2 = h.bufs.length ∧
    (h.alloc xs).1.fault = h.fault ∧
    (h.alloc xs).1.getBuf (h.alloc xs).2 = some { rc := 1, data := xs } ∧
    (h.alloc xs).1.liveBufCount = h.liveBufCount + 1 ∧
    (h.alloc xs).1.stats.allocs = h.stats.allocs + 1 ∧
    (h.alloc xs).1.stats.frees = h.stats.frees ∧
    (h.alloc xs).1.stats.rcChecks = h.stats.rcChecks ∧
    (∀ b, b < h.bufs.length → (h.alloc xs).1.getBuf b = h.getBuf b) := by
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · exact getElem?_append_self_single h.bufs { rc := 1, data := xs }
  · simp only [Heap.alloc, Heap.liveBufCount]
    rw [liveBufCountList_append_single]
    simp
  · intro b hb
    simpa [Heap.alloc, Heap.getBuf] using getElem?_append_left_of_lt h.bufs [{ rc := 1, data := xs }] b hb

/-- Dropping a uniquely owned (`rc = 1`) buffer frees it (`rc = 0`), decrements `liveBufCount`
    by 1, increments `frees` by 1, and leaves all other buffers untouched. -/
theorem Heap.drop_unique_props (h : Heap) (b : BufId) (d : List ElemVal)
    (hb : h.getBuf b = some { rc := 1, data := d }) :
    (h.drop b).fault = h.fault ∧
    (h.drop b).getBuf b = some { rc := 0, data := d } ∧
    (h.drop b).liveBufCount + 1 = h.liveBufCount ∧
    (h.drop b).stats.frees = h.stats.frees + 1 ∧
    (∀ b2, b2 ≠ b → (h.drop b).getBuf b2 = h.getBuf b2) := by
  have hlt : b < h.bufs.length := lt_length_of_getElem?_eq_some h.bufs b _ hb
  have hdropEq : h.drop b =
      { bufs := h.bufs.set b { rc := 0, data := d }
        fault := h.fault
        stats := { h.stats with frees := h.stats.frees + 1 } } := by
    simp [Heap.drop, hb]
  rw [hdropEq]
  refine ⟨rfl, ?_, ?_, rfl, ?_⟩
  · exact getElem?_set_eq h.bufs b { rc := 0, data := d } hlt
  · simp only [Heap.liveBufCount]
    have hcnt := liveBufCountList_set h.bufs b { rc := 1, data := d } { rc := 0, data := d } hb
    simp at hcnt
    omega
  · intro b2 hne
    exact getElem?_set_ne h.bufs b b2 { rc := 0, data := d } (Ne.symm hne)

/-- Branchless FIP in-place `.set` on a uniquely owned buffer mutates `data` in place,
    preserves `rc = 1`, `liveBufCount`, `allocs`, `frees`, and `rcChecks`, and keeps `b`. -/
theorem Heap.fipInPlaceSet_unique_props (h : Heap) (b : BufId) (d : List ElemVal)
    (idx : Nat) (v : ElemVal)
    (hb : h.getBuf b = some { rc := 1, data := d }) :
    (h.fipInPlaceSet b idx v).2 = b ∧
    (h.fipInPlaceSet b idx v).1.fault = h.fault ∧
    (h.fipInPlaceSet b idx v).1.getBuf b = some { rc := 1, data := d.set idx v } ∧
    (h.fipInPlaceSet b idx v).1.liveBufCount = h.liveBufCount ∧
    (h.fipInPlaceSet b idx v).1.stats.allocs = h.stats.allocs ∧
    (h.fipInPlaceSet b idx v).1.stats.frees = h.stats.frees ∧
    (h.fipInPlaceSet b idx v).1.stats.rcChecks = h.stats.rcChecks ∧
    (h.fipInPlaceSet b idx v).1.stats.inPlaceWrites = h.stats.inPlaceWrites + 1 := by
  have hlt : b < h.bufs.length := lt_length_of_getElem?_eq_some h.bufs b _ hb
  have hfipEq : h.fipInPlaceSet b idx v =
      ({ bufs := h.bufs.set b { rc := 1, data := d.set idx v }
         fault := h.fault
         stats := { h.stats with inPlaceWrites := h.stats.inPlaceWrites + 1 } }, b) := by
    simp [Heap.fipInPlaceSet, hb]
  rw [hfipEq]
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · exact getElem?_set_eq h.bufs b { rc := 1, data := d.set idx v } hlt
  · simp only [Heap.liveBufCount]
    have hcnt := liveBufCountList_set h.bufs b { rc := 1, data := d } { rc := 1, data := d.set idx v } hb
    simp at hcnt
    omega

/-- Runtime-checked COW `.set` on a uniquely owned (`rc = 1`) buffer produces the exact same
    buffer contents and `liveBufCount` as FIP in-place `.set`, while paying `+1` `rcChecks`. -/
theorem Heap.cowSet_unique_props (h : Heap) (b : BufId) (d : List ElemVal)
    (idx : Nat) (v : ElemVal)
    (hb : h.getBuf b = some { rc := 1, data := d }) :
    (h.cowSet b idx v).2 = b ∧
    (h.cowSet b idx v).1.fault = h.fault ∧
    (h.cowSet b idx v).1.getBuf b = some { rc := 1, data := d.set idx v } ∧
    (h.cowSet b idx v).1.liveBufCount = h.liveBufCount ∧
    (h.cowSet b idx v).1.stats.allocs = h.stats.allocs ∧
    (h.cowSet b idx v).1.stats.frees = h.stats.frees ∧
    (h.cowSet b idx v).1.stats.rcChecks = h.stats.rcChecks + 1 ∧
    (h.cowSet b idx v).1.stats.inPlaceWrites = h.stats.inPlaceWrites + 1 := by
  have hlt : b < h.bufs.length := lt_length_of_getElem?_eq_some h.bufs b _ hb
  have hcowEq : h.cowSet b idx v =
      ({ bufs := h.bufs.set b { rc := 1, data := d.set idx v }
         fault := h.fault
         stats := { h.stats with
                    rcChecks := h.stats.rcChecks + 1
                    inPlaceWrites := h.stats.inPlaceWrites + 1 } }, b) := by
    simp [Heap.cowSet, Heap.getBuf]
    have hb' : h.bufs[b]? = some { rc := 1, data := d } := hb
    rw [hb']
    simp
  rw [hcowEq]
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · exact getElem?_set_eq h.bufs b { rc := 1, data := d.set idx v } hlt
  · simp only [Heap.liveBufCount]
    have hcnt := liveBufCountList_set h.bufs b { rc := 1, data := d } { rc := 1, data := d.set idx v } hb
    simp at hcnt
    omega

/-! ## Section 5: Universal Soundness, Zero-RC-Check & Zero-Leak Theorems -/

/-- Phase-indexed bisimulation invariant relating functional execution (`FuncBodyState`)
    and branchless FIP in-place execution (`LoopState`) inside a verified loop body. -/
def BodyBisimInv (seenWrite : Bool) (stF : FuncBodyState) (stI : LoopState) : Prop :=
  stF.h.fault = false ∧
  stI.h.fault = false ∧
  stF.acc = stI.acc ∧
  stF.escaped = [] ∧
  stI.escaped = [] ∧
  stI.h.liveBufCount = 1 ∧
  match seenWrite with
  | false =>
      ∃ curData,
        stF.newBuf = none ∧
        stF.h.getBuf stF.oldBuf = some { rc := 1, data := curData } ∧
        stI.h.getBuf stI.curBuf = some { rc := 1, data := curData } ∧
        stF.h.liveBufCount = 1
  | true =>
      ∃ bNew oldData newData,
        stF.newBuf = some bNew ∧
        bNew ≠ stF.oldBuf ∧
        stF.h.getBuf stF.oldBuf = some { rc := 1, data := oldData } ∧
        stF.h.getBuf bNew = some { rc := 1, data := newData } ∧
        stI.h.getBuf stI.curBuf = some { rc := 1, data := newData } ∧
        stF.h.liveBufCount = 2

/-- Telemetry preservation invariant for branchless FIP execution inside a verified body:
    zero `rcChecks`, zero `allocs`, zero `frees`, and exact buffer-ID reuse. -/
def FipBodyZeroOverhead (stI0 stI1 : LoopState) : Prop :=
  stI1.curBuf = stI0.curBuf ∧
  stI1.h.stats.allocs = stI0.h.stats.allocs ∧
  stI1.h.stats.frees = stI0.h.stats.frees ∧
  stI1.h.stats.rcChecks = stI0.h.stats.rcChecks

/-- Universal body bisimulation theorem: for ANY instruction list accepted by
    `checkBodyInstrs`, functional execution and branchless FIP in-place execution preserve
    `BodyBisimInv`, reach the `seenWrite = true` post-state, and incur zero FIP overhead. -/
theorem body_bisim_func_vs_fip (iter : Nat) :
    ∀ (body : List LoopInstr) (seenWrite : Bool) (stF : FuncBodyState) (stI : LoopState),
      checkBodyInstrs seenWrite body = .ok →
      BodyBisimInv seenWrite stF stI →
      let stF' := execFuncInstrs iter body stF
      let stI' := execFipInstrs iter body stI
      BodyBisimInv true stF' stI' ∧ FipBodyZeroOverhead stI stI'
  | [], seenWrite, stF, stI, hchk, hinv => by
      cases seenWrite with
      | false => simp [checkBodyInstrs] at hchk
      | true =>
          exact ⟨hinv, rfl, rfl, rfl, rfl⟩
  | .readOldGen idxExpr :: rest, seenWrite, stF, stI, hchk, hinv => by
      cases seenWrite with
      | true => simp [checkBodyInstrs] at hchk
      | false =>
          simp only [checkBodyInstrs] at hchk
          rcases hinv with ⟨hfF, hfI, hacc, hescF, hescI, hliveI, curData, hnb, hgetF, hgetI, hliveF⟩
          have hreadEq : stF.h.readElem stF.oldBuf (idxExpr.evalNat iter stF.acc) =
                         stI.h.readElem stI.curBuf (idxExpr.evalNat iter stI.acc) := by
            rw [hacc]
            simp [Heap.readElem, Heap.dataOf, hgetF, hgetI]
          have hinv1 : BodyBisimInv false (stepFuncInstr iter stF (.readOldGen idxExpr))
                                          (stepFipInstr iter stI (.readOldGen idxExpr)) := by
            refine ⟨hfF, hfI, ?_, hescF, hescI, hliveI, curData, hnb, hgetF, hgetI, hliveF⟩
            simp only [stepFuncInstr, stepFipInstr]
            rw [hreadEq, hacc]
          have hih := body_bisim_func_vs_fip iter rest false
            (stepFuncInstr iter stF (.readOldGen idxExpr))
            (stepFipInstr iter stI (.readOldGen idxExpr)) hchk hinv1
          simpa [execFuncInstrs, execFipInstrs, stepFipInstr, FipBodyZeroOverhead] using hih
  | .readNewGen idxExpr :: rest, seenWrite, stF, stI, hchk, hinv => by
      cases seenWrite with
      | false => simp [checkBodyInstrs] at hchk
      | true =>
          simp only [checkBodyInstrs] at hchk
          rcases hinv with ⟨hfF, hfI, hacc, hescF, hescI, hliveI, bNew, oldData, newData,
                            hnb, hne, hgetOld, hgetNew, hgetI, hliveF⟩
          have hreadEq : stF.h.readElem bNew (idxExpr.evalNat iter stF.acc) =
                         stI.h.readElem stI.curBuf (idxExpr.evalNat iter stI.acc) := by
            rw [hacc]
            simp [Heap.readElem, Heap.dataOf, hgetNew, hgetI]
          have hinv1 : BodyBisimInv true (stepFuncInstr iter stF (.readNewGen idxExpr))
                                         (stepFipInstr iter stI (.readNewGen idxExpr)) := by
            refine ⟨?_, hfI, ?_, ?_, hescI, hliveI, bNew, oldData, newData,
                    ?_, by simpa [stepFuncInstr, hnb] using hne, ?_, ?_, hgetI, ?_⟩
            · simp [stepFuncInstr, hnb, hfF]
            · simp only [stepFuncInstr, stepFipInstr, hnb]
              rw [hreadEq, hacc]
            · simp [stepFuncInstr, hnb, hescF]
            · simp [stepFuncInstr, hnb]
            · simp [stepFuncInstr, hnb, hgetOld]
            · simp [stepFuncInstr, hnb, hgetNew]
            · simp [stepFuncInstr, hnb, hliveF]
          have hih := body_bisim_func_vs_fip iter rest true
            (stepFuncInstr iter stF (.readNewGen idxExpr))
            (stepFipInstr iter stI (.readNewGen idxExpr)) hchk hinv1
          simpa [execFuncInstrs, execFipInstrs, stepFipInstr, FipBodyZeroOverhead] using hih
  | .setGen idxExpr valExpr :: rest, seenWrite, stF, stI, hchk, hinv => by
      cases seenWrite with
      | true => simp [checkBodyInstrs] at hchk
      | false =>
          simp only [checkBodyInstrs] at hchk
          rcases hinv with ⟨hfF, hfI, hacc, hescF, hescI, hliveI, curData, _, hgetF, hgetI, hliveF⟩
          let idx := idxExpr.evalNat iter stI.acc
          let val := valExpr.eval iter stI.acc
          have hidxEq : idxExpr.evalNat iter stF.acc = idx := by rw [hacc]
          have hvalEq : valExpr.eval iter stF.acc = val := by rw [hacc]
          have hltOld : stF.oldBuf < stF.h.bufs.length :=
            lt_length_of_getElem?_eq_some stF.h.bufs stF.oldBuf _ hgetF
          have halloc := Heap.alloc_props stF.h (curData.set idx val)
          rcases halloc with ⟨hbid, hfaultF', hgetNewF, hliveF', _, _, _, hpresF⟩
          have hfip := Heap.fipInPlaceSet_unique_props stI.h stI.curBuf curData idx val hgetI
          rcases hfip with ⟨hbI', hfaultI', hgetI', hliveI', hallocsI, hfreesI, hrcI, _⟩
          have hstepF : stepFuncInstr iter stF (.setGen idxExpr valExpr) =
              { stF with
                h := (stF.h.alloc (curData.set idx val)).1
                newBuf := some (stF.h.alloc (curData.set idx val)).2 } := by
            simp [stepFuncInstr, Heap.functionalSet, hgetF, hidxEq, hvalEq]
          have hstepI : stepFipInstr iter stI (.setGen idxExpr valExpr) =
              { stI with
                h := (stI.h.fipInPlaceSet stI.curBuf idx val).1
                curBuf := (stI.h.fipInPlaceSet stI.curBuf idx val).2 } := by
            simp [stepFipInstr, idx, val]
          have hinv1 : BodyBisimInv true (stepFuncInstr iter stF (.setGen idxExpr valExpr))
                                         (stepFipInstr iter stI (.setGen idxExpr valExpr)) := by
            rw [hstepF, hstepI]
            refine ⟨by rw [hfaultF', hfF], by rw [hfaultI', hfI], hacc, hescF, hescI,
                    by rw [hliveI', hliveI],
                    (stF.h.alloc (curData.set idx val)).2, curData, curData.set idx val,
                    rfl, ?_, ?_, hgetNewF, ?_, by rw [hliveF', hliveF]⟩
            · rw [hbid]; exact Nat.ne_of_gt hltOld
            · rw [hpresF stF.oldBuf hltOld, hgetF]
            · rw [hbI']; exact hgetI'
          have hih := body_bisim_func_vs_fip iter rest true
            (stepFuncInstr iter stF (.setGen idxExpr valExpr))
            (stepFipInstr iter stI (.setGen idxExpr valExpr)) hchk hinv1
          rcases hih with ⟨hfinalInv, hcurEq, hallocEq, hfreeEq, hrcEq⟩
          refine ⟨hfinalInv, ?_, ?_, ?_, ?_⟩
          · simp only [execFipInstrs] at hcurEq ⊢
            rw [hcurEq, hstepI, hbI']
          · simp only [execFipInstrs] at hallocEq ⊢
            rw [hallocEq, hstepI, hallocsI]
          · simp only [execFipInstrs] at hfreeEq ⊢
            rw [hfreeEq, hstepI, hfreesI]
          · simp only [execFipInstrs] at hrcEq ⊢
            rw [hrcEq, hstepI, hrcI]
  | .aliasEscape _ :: _, _, _, _, hchk, _ => by
      simp [checkBodyInstrs] at hchk

/-- Loop-header bisimulation invariant between two `LoopState`s: both carry a single live
    uniquely owned backing buffer with identical array contents, identical accumulator,
    no escaped aliases, and no memory-safety faults. -/
def LoopBisimInv (stA stB : LoopState) : Prop :=
  stA.h.fault = false ∧
  stB.h.fault = false ∧
  stA.acc = stB.acc ∧
  stA.escaped = [] ∧
  stB.escaped = [] ∧
  stA.h.liveBufCount = 1 ∧
  stB.h.liveBufCount = 1 ∧
  ∃ d,
    stA.h.getBuf stA.curBuf = some { rc := 1, data := d } ∧
    stB.h.getBuf stB.curBuf = some { rc := 1, data := d }

/-- Single-iteration bisimulation: one iteration of functional copy-then-drop and one
    iteration of branchless FIP in-place execution preserve `LoopBisimInv` with zero
    FIP `rcChecks`, zero FIP `allocs`, zero FIP `frees`, and exact buffer reuse. -/
theorem iter_bisim_func_vs_fip (iter : Nat) (body : List LoopInstr)
    (stF stI : LoopState)
    (hchk : checkBodyInstrs false body = .ok)
    (hinv : LoopBisimInv stF stI) :
    let stF' := execIterFunctional iter body stF
    let stI' := execIterFip iter body stI
    LoopBisimInv stF' stI' ∧ FipBodyZeroOverhead stI stI' := by
  rcases hinv with ⟨hfF, hfI, hacc, hescF, hescI, hliveF, hliveI, d, hgetF, hgetI⟩
  let initBody : FuncBodyState := {
    h := stF.h, oldBuf := stF.curBuf, newBuf := none, acc := stF.acc, escaped := stF.escaped
  }
  have hbodyInit : BodyBisimInv false initBody stI :=
    ⟨hfF, hfI, hacc, hescF, hescI, hliveI, d, rfl, hgetF, hgetI, hliveF⟩
  have hbody := body_bisim_func_vs_fip iter body false initBody stI hchk hbodyInit
  rcases hbody with ⟨⟨hfF1, hfI1, hacc1, hescF1, hescI1, hliveI1,
                      bNew, oldData, newData, hnb, hne, hgetOld, hgetNew, hgetI1, hliveF1⟩, hzero⟩
  have hdrop := Heap.drop_unique_props (execFuncInstrs iter body initBody).h
    (execFuncInstrs iter body initBody).oldBuf oldData hgetOld
  rcases hdrop with ⟨hdropFault, _, hdropLive, _, hdropPres⟩
  refine ⟨?_, hzero⟩
  simp only [execIterFunctional, execIterFip]
  change LoopBisimInv
    (match (execFuncInstrs iter body initBody).newBuf with
     | some bNew =>
         { h := (execFuncInstrs iter body initBody).h.drop (execFuncInstrs iter body initBody).oldBuf
           curBuf := bNew
           acc := (execFuncInstrs iter body initBody).acc
           escaped := (execFuncInstrs iter body initBody).escaped }
     | none =>
         { h := (execFuncInstrs iter body initBody).h
           curBuf := (execFuncInstrs iter body initBody).oldBuf
           acc := (execFuncInstrs iter body initBody).acc
           escaped := (execFuncInstrs iter body initBody).escaped })
    (execFipInstrs iter body stI)
  rw [hnb]
  refine ⟨by rw [hdropFault, hfF1], hfI1, hacc1, hescF1, hescI1,
          by exact Nat.succ.inj (hdropLive.trans hliveF1), hliveI1, newData, ?_, hgetI1⟩
  rw [hdropPres bNew hne]
  exact hgetNew

/-- Arbitrary `trips`-iteration bisimulation between pure functional copy-then-drop
    and branchless FIP statically-unique in-place `.set` reuse. -/
theorem loop_bisim_func_vs_fip_aux (body : List LoopInstr)
    (hchk : checkBodyInstrs false body = .ok) :
    ∀ (trips startIter : Nat) (stF stI : LoopState),
      LoopBisimInv stF stI →
      let stF' := execLoopFunctionalAux startIter trips body stF
      let stI' := execLoopFipAux startIter trips body stI
      LoopBisimInv stF' stI' ∧ FipBodyZeroOverhead stI stI'
  | 0, _, _, _, hinv => ⟨hinv, rfl, rfl, rfl, rfl⟩
  | n + 1, startIter, stF, stI, hinv => by
      have h1 := iter_bisim_func_vs_fip startIter body stF stI hchk hinv
      rcases h1 with ⟨hinv1, hcur1, halloc1, hfree1, hrc1⟩
      have h2 := loop_bisim_func_vs_fip_aux body hchk n (startIter + 1)
        (execIterFunctional startIter body stF) (execIterFip startIter body stI) hinv1
      rcases h2 with ⟨hinv2, hcur2, halloc2, hfree2, hrc2⟩
      refine ⟨hinv2, ?_, ?_, ?_, ?_⟩
      · simp only [execLoopFipAux]; rw [hcur2, hcur1]
      · simp only [execLoopFipAux]; rw [halloc2, halloc1]
      · simp only [execLoopFipAux]; rw [hfree2, hfree1]
      · simp only [execLoopFipAux]; rw [hrc2, hrc1]

/-- **Master Theorem 1 (Observable Equivalence, Zero RC Checks, Zero Allocs/Frees, Zero Leaks):**
    For any verified FIP generation loop (`verifyFipLoop prog = .ok`), any initial array
    `initData`, any initial accumulator `initAcc`, and any trip count `trips : Nat`:
      1. Branchless FIP in-place execution produces the EXACT same `ObservableOutcome`
         (final array contents, accumulator, escaped aliases, and `fault = false`) as
         pure functional copy-then-drop semantics;
      2. FIP executes ZERO runtime `rc == 1` branch checks (`rcChecks = 0`);
      3. FIP performs ZERO inner-loop allocations (`allocs = 1`, only the initial array)
         and ZERO inner-loop frees (`frees = 0`), reusing buffer `0` across all iterations;
      4. FIP has ZERO memory leaks (`liveBufCount = 1` at loop exit, and `liveBufCount = 0`
         after the caller drops the final array). -/
theorem fip_statically_unique_in_place_set_sound
    (prog : LoopProg) (initData : List ElemVal) (initAcc : Int) (trips : Nat)
    (hver : verifyFipLoop prog = .ok) :
    let (h0, b0) := mkUniqueHeap initData
    let st0 : LoopState := { h := h0, curBuf := b0, acc := initAcc }
    let stF := execLoopFunctional trips prog.body st0
    let stI := execLoopFip trips prog.body st0
    observe stI = observe stF ∧
    stI.h.fault = false ∧
    stI.curBuf = b0 ∧
    stI.h.stats.rcChecks = 0 ∧
    stI.h.stats.allocs = 1 ∧
    stI.h.stats.frees = 0 ∧
    stI.h.liveBufCount = 1 ∧
    (stI.h.drop stI.curBuf).liveBufCount = 0 := by
  have hentry : prog.entryUnique = true := by
    cases h : prog.entryUnique
    · simp [verifyFipLoop, h] at hver
    · rfl
  have hchk : checkBodyInstrs false prog.body = .ok := by
    simpa [verifyFipLoop, hentry] using hver
  let st0 : LoopState := {
    h := (mkUniqueHeap initData).1, curBuf := (mkUniqueHeap initData).2, acc := initAcc
  }
  have h0inv : LoopBisimInv st0 st0 := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, initData, ?_, ?_⟩
    · simp [st0, mkUniqueHeap, Heap.alloc, Heap.liveBufCount, liveBufCountList]
    · simp [st0, mkUniqueHeap, Heap.alloc, Heap.liveBufCount, liveBufCountList]
    · simp [st0, mkUniqueHeap, Heap.alloc, Heap.getBuf]
    · simp [st0, mkUniqueHeap, Heap.alloc, Heap.getBuf]
  have hloop := loop_bisim_func_vs_fip_aux prog.body hchk trips 0 st0 st0 h0inv
  rcases hloop with ⟨⟨hfF, hfI, hacc, hescF, hescI, _, hliveI, d, hgetF, hgetI⟩,
                     hcurEq, hallocEq, hfreeEq, hrcEq⟩
  have hdrop := Heap.drop_unique_props
    (execLoopFipAux 0 trips prog.body st0).h
    (execLoopFipAux 0 trips prog.body st0).curBuf
    d hgetI
  have hdataF : (execLoopFunctionalAux 0 trips prog.body st0).h.dataOf
      (execLoopFunctionalAux 0 trips prog.body st0).curBuf = some d := by
    simp [Heap.dataOf, hgetF]
  have hdataI : (execLoopFipAux 0 trips prog.body st0).h.dataOf
      (execLoopFipAux 0 trips prog.body st0).curBuf = some d := by
    simp [Heap.dataOf, hgetI]
  refine ⟨?_, hfI, hcurEq, ?_, ?_, ?_, hliveI, ?_⟩
  · change observe (execLoopFipAux 0 trips prog.body st0) =
           observe (execLoopFunctionalAux 0 trips prog.body st0)
    simp only [observe]
    rw [hdataI, hdataF, hacc, hescI, hescF, hfI, hfF]
    simp
  · change (execLoopFipAux 0 trips prog.body st0).h.stats.rcChecks = 0
    simpa [st0, mkUniqueHeap, Heap.alloc] using hrcEq
  · change (execLoopFipAux 0 trips prog.body st0).h.stats.allocs = 1
    simpa [st0, mkUniqueHeap, Heap.alloc] using hallocEq
  · change (execLoopFipAux 0 trips prog.body st0).h.stats.frees = 0
    simpa [st0, mkUniqueHeap, Heap.alloc] using hfreeEq
  · change ((execLoopFipAux 0 trips prog.body st0).h.drop
            (execLoopFipAux 0 trips prog.body st0).curBuf).liveBufCount = 0
    exact Nat.succ.inj (hdrop.2.2.1.trans hliveI)

/-- Phase-indexed bisimulation between runtime-checked COW and branchless FIP in-place:
    for any verified body, COW and FIP produce identical observable arrays & accumulators,
    while COW pays `+1` runtime `rc == 1` branch check per `.set` and FIP pays `0`. -/
theorem body_bisim_cow_vs_fip (iter : Nat) :
    ∀ (body : List LoopInstr) (seenWrite : Bool) (stC stI : LoopState),
      checkBodyInstrs seenWrite body = .ok →
      LoopBisimInv stC stI →
      let stC' := execCowInstrs iter body stC
      let stI' := execFipInstrs iter body stI
      LoopBisimInv stC' stI' ∧
      stC'.h.stats.rcChecks = stC.h.stats.rcChecks + (if seenWrite then 0 else 1) ∧
      stI'.h.stats.rcChecks = stI.h.stats.rcChecks
  | [], seenWrite, stC, stI, hchk, hinv => by
      cases seenWrite with
      | false => simp [checkBodyInstrs] at hchk
      | true => exact ⟨hinv, by simp [execCowInstrs], rfl⟩
  | .readOldGen idxExpr :: rest, seenWrite, stC, stI, hchk, hinv => by
      cases seenWrite with
      | true => simp [checkBodyInstrs] at hchk
      | false =>
          simp only [checkBodyInstrs] at hchk
          rcases hinv with ⟨hfC, hfI, hacc, hescC, hescI, hliveC, hliveI, d, hgetC, hgetI⟩
          have hreadEq : stC.h.readElem stC.curBuf (idxExpr.evalNat iter stC.acc) =
                         stI.h.readElem stI.curBuf (idxExpr.evalNat iter stI.acc) := by
            rw [hacc]; simp [Heap.readElem, Heap.dataOf, hgetC, hgetI]
          have hinv1 : LoopBisimInv (stepCowInstr iter stC (.readOldGen idxExpr))
                                    (stepFipInstr iter stI (.readOldGen idxExpr)) := by
            refine ⟨hfC, hfI, ?_, hescC, hescI, hliveC, hliveI, d, hgetC, hgetI⟩
            simp only [stepCowInstr, stepFipInstr]; rw [hreadEq, hacc]
          simpa [execCowInstrs, execFipInstrs, stepCowInstr, stepFipInstr] using
            body_bisim_cow_vs_fip iter rest false _ _ hchk hinv1
  | .readNewGen idxExpr :: rest, seenWrite, stC, stI, hchk, hinv => by
      cases seenWrite with
      | false => simp [checkBodyInstrs] at hchk
      | true =>
          simp only [checkBodyInstrs] at hchk
          rcases hinv with ⟨hfC, hfI, hacc, hescC, hescI, hliveC, hliveI, d, hgetC, hgetI⟩
          have hreadEq : stC.h.readElem stC.curBuf (idxExpr.evalNat iter stC.acc) =
                         stI.h.readElem stI.curBuf (idxExpr.evalNat iter stI.acc) := by
            rw [hacc]; simp [Heap.readElem, Heap.dataOf, hgetC, hgetI]
          have hinv1 : LoopBisimInv (stepCowInstr iter stC (.readNewGen idxExpr))
                                    (stepFipInstr iter stI (.readNewGen idxExpr)) := by
            refine ⟨hfC, hfI, ?_, hescC, hescI, hliveC, hliveI, d, hgetC, hgetI⟩
            simp only [stepCowInstr, stepFipInstr]; rw [hreadEq, hacc]
          simpa [execCowInstrs, execFipInstrs, stepCowInstr, stepFipInstr] using
            body_bisim_cow_vs_fip iter rest true _ _ hchk hinv1
  | .setGen idxExpr valExpr :: rest, seenWrite, stC, stI, hchk, hinv => by
      cases seenWrite with
      | true => simp [checkBodyInstrs] at hchk
      | false =>
          simp only [checkBodyInstrs] at hchk
          rcases hinv with ⟨hfC, hfI, hacc, hescC, hescI, hliveC, hliveI, d, hgetC, hgetI⟩
          let idx := idxExpr.evalNat iter stI.acc
          let val := valExpr.eval iter stI.acc
          have hidxEq : idxExpr.evalNat iter stC.acc = idx := by rw [hacc]
          have hvalEq : valExpr.eval iter stC.acc = val := by rw [hacc]
          have hcow := Heap.cowSet_unique_props stC.h stC.curBuf d idx val hgetC
          rcases hcow with ⟨hbC', hfaultC', hgetC', hliveC', _, _, hrcC', _⟩
          have hfip := Heap.fipInPlaceSet_unique_props stI.h stI.curBuf d idx val hgetI
          rcases hfip with ⟨hbI', hfaultI', hgetI', hliveI', _, _, hrcI', _⟩
          have hstepC : stepCowInstr iter stC (.setGen idxExpr valExpr) =
              { stC with
                h := (stC.h.cowSet stC.curBuf idx val).1
                curBuf := (stC.h.cowSet stC.curBuf idx val).2 } := by
            simp [stepCowInstr, hidxEq, hvalEq]
          have hstepI : stepFipInstr iter stI (.setGen idxExpr valExpr) =
              { stI with
                h := (stI.h.fipInPlaceSet stI.curBuf idx val).1
                curBuf := (stI.h.fipInPlaceSet stI.curBuf idx val).2 } := by
            simp [stepFipInstr, idx, val]
          have hinv1 : LoopBisimInv (stepCowInstr iter stC (.setGen idxExpr valExpr))
                                    (stepFipInstr iter stI (.setGen idxExpr valExpr)) := by
            rw [hstepC, hstepI]
            refine ⟨by rw [hfaultC', hfC], by rw [hfaultI', hfI], hacc, hescC, hescI,
                    by rw [hliveC', hliveC], by rw [hliveI', hliveI], d.set idx val,
                    by rw [hbC']; exact hgetC', by rw [hbI']; exact hgetI'⟩
          have hih := body_bisim_cow_vs_fip iter rest true _ _ hchk hinv1
          rcases hih with ⟨hfin, hrcC2, hrcI2⟩
          refine ⟨hfin, ?_, ?_⟩
          · simp only [execCowInstrs] at hrcC2 ⊢
            rw [hrcC2, hstepC, hrcC']; simp
          · simp only [execFipInstrs] at hrcI2 ⊢
            rw [hrcI2, hstepI, hrcI']
  | .aliasEscape _ :: _, _, _, _, hchk, _ => by
      simp [checkBodyInstrs] at hchk

/-- **Master Theorem 2 (Exact `rc == 1` Branch Elision vs Runtime-Checked COW):**
    Over `trips` iterations of any verified FIP loop, branchless FIP produces the exact same
    observable outcome as runtime-checked COW while eliding all `trips` runtime `rc == 1`
    branch checks (`cow.rcChecks = trips`, `fip.rcChecks = 0`). -/
theorem loop_bisim_cow_vs_fip_aux (body : List LoopInstr)
    (hchk : checkBodyInstrs false body = .ok) :
    ∀ (trips startIter : Nat) (stC stI : LoopState),
      LoopBisimInv stC stI →
      let stC' := execLoopCowAux startIter trips body stC
      let stI' := execLoopFipAux startIter trips body stI
      LoopBisimInv stC' stI' ∧
      stC'.h.stats.rcChecks = stC.h.stats.rcChecks + trips ∧
      stI'.h.stats.rcChecks = stI.h.stats.rcChecks
  | 0, _, _, _, hinv => ⟨hinv, by simp [execLoopCowAux], rfl⟩
  | n + 1, startIter, stC, stI, hinv => by
      have h1 := body_bisim_cow_vs_fip startIter body false stC stI hchk hinv
      rcases h1 with ⟨hinv1, hrcC1, hrcI1⟩
      simp at hrcC1
      have h2 := loop_bisim_cow_vs_fip_aux body hchk n (startIter + 1)
        (execIterCow startIter body stC) (execIterFip startIter body stI) hinv1
      rcases h2 with ⟨hinv2, hrcC2, hrcI2⟩
      refine ⟨hinv2, ?_, ?_⟩
      · simp only [execLoopCowAux, execIterCow] at hrcC2 ⊢
        omega
      · simp only [execLoopFipAux, execIterFip] at hrcI2 ⊢
        omega

/-- **Master Theorem 3 (Fail-Closed Compiler Dispatch Soundness):**
    For EVERY loop program `prog` (accepted OR rejected), `compileAndExecLoop` on a unique
    initial buffer produces the exact same `ObservableOutcome` as `execLoopFunctional`. -/
theorem compileAndExecLoop_always_sound
    (prog : LoopProg) (initData : List ElemVal) (initAcc : Int) (trips : Nat) :
    let (h0, b0) := mkUniqueHeap initData
    let st0 : LoopState := { h := h0, curBuf := b0, acc := initAcc }
    observe (compileAndExecLoop trips prog st0) = observe (execLoopFunctional trips prog.body st0) := by
  unfold compileAndExecLoop
  cases h : verifyFipLoop prog with
  | ok =>
      exact (fip_statically_unique_in_place_set_sound prog initData initAcc trips h).1
  | reject _ =>
      rfl

/-- **Master Theorem 4 (Fail-Closed Escape-Edge Completeness for E1..E6):**
    Any loop body containing ANY of the six alias/escape edges `E1..E6` is strictly rejected
    by `verifyFipLoop` (never returns `.ok`). -/
theorem checkBodyInstrs_rejects_escape :
    ∀ (pre post : List LoopInstr) (edge : AliasEscapeEdge) (seenWrite : Bool),
      checkBodyInstrs seenWrite (pre ++ .aliasEscape edge :: post) ≠ .ok
  | [], _, edge, seenWrite => by
      simp [checkBodyInstrs]
  | ins :: pre, post, edge, seenWrite => by
      cases ins with
      | readOldGen _ =>
          cases seenWrite with
          | true => simp [checkBodyInstrs]
          | false =>
              simp only [List.cons_append, checkBodyInstrs]
              exact checkBodyInstrs_rejects_escape pre post edge false
      | readNewGen _ =>
          cases seenWrite with
          | false => simp [checkBodyInstrs]
          | true =>
              simp only [List.cons_append, checkBodyInstrs]
              exact checkBodyInstrs_rejects_escape pre post edge true
      | setGen _ _ =>
          cases seenWrite with
          | true => simp [checkBodyInstrs]
          | false =>
              simp only [List.cons_append, checkBodyInstrs]
              exact checkBodyInstrs_rejects_escape pre post edge true
      | aliasEscape _ =>
          simp [checkBodyInstrs]

theorem verifyFipLoop_rejects_any_E1_to_E6
    (entryUnique : Bool) (pre post : List LoopInstr) (edge : AliasEscapeEdge) :
    verifyFipLoop { entryUnique := entryUnique, body := pre ++ .aliasEscape edge :: post } ≠ .ok := by
  cases entryUnique with
  | false => simp [verifyFipLoop]
  | true =>
      simp only [verifyFipLoop, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact checkBodyInstrs_rejects_escape pre post edge false

/-! ## Section 6: Concrete Executable Witnesses & Negative-Control Counterexamples -/

/-- Positive witness program: reads `a[iter]` and `a[0]` BEFORE `a' = a.set(iter, acc + 1)`,
    then reads `a'[iter]` AFTER the write, with zero `E1..E6` escapes. -/
def witnessValidProg : LoopProg :=
  { entryUnique := true
    body := [
      .readOldGen { iterCoeff := 1 },
      .readOldGen { constTerm := 0 },
      .setGen { iterCoeff := 1 } { accCoeff := 1, constTerm := 1 },
      .readNewGen { iterCoeff := 1 }
    ] }

/-- **Positive Witness 1 (Verified FIP vs Functional & COW over 4 iterations):**
    `witnessValidProg` passes `verifyFipLoop`, matches functional & COW on final array
    and accumulator, executes 0 runtime `rc == 1` checks (vs 4 for COW), performs 0
    inner-loop allocations (vs 4 for functional), reuses buffer 0, and has 0 leaks. -/
theorem witness_valid_4_trips :
    let (h0, b0) := mkUniqueHeap [10, 20, 30, 40]
    let st0 : LoopState := { h := h0, curBuf := b0, acc := 0 }
    let stF := execLoopFunctional 4 witnessValidProg.body st0
    let stC := execLoopCow 4 witnessValidProg.body st0
    let stI := execLoopFip 4 witnessValidProg.body st0
    verifyFipLoop witnessValidProg = .ok ∧
    observe stI = observe stF ∧
    observe stI = observe stC ∧
    stI.curBuf = 0 ∧
    stI.h.stats.rcChecks = 0 ∧
    stC.h.stats.rcChecks = 4 ∧
    stI.h.stats.allocs = 1 ∧
    stF.h.stats.allocs = 5 ∧
    stI.h.stats.inPlaceWrites = 4 ∧
    stI.h.liveBufCount = 1 ∧
    (stI.h.drop stI.curBuf).liveBufCount = 0 := by
  decide

/-- **Negative Control CE1 (Read of Old Generation `a` After Write `a' = a.set`):**
    Dropping read-before-write ordering causes unchecked FIP in-place mutation to read
    the newly written value `99` instead of old generation value `10` (`acc = 99 ≠ 10`).
    Verifier fails closed with `.reject .readAfterWrite`. -/
def progCe1ReadAfterWrite : LoopProg :=
  { entryUnique := true
    body := [
      .setGen { constTerm := 0 } { constTerm := 99 },
      .readOldGen { constTerm := 0 }
    ] }

theorem control_ce1_read_after_write_diverges_and_fails_closed :
    let (h0, b0) := mkUniqueHeap [10, 20]
    let st0 : LoopState := { h := h0, curBuf := b0, acc := 0 }
    verifyFipLoop progCe1ReadAfterWrite = .reject .readAfterWrite ∧
    (observe (execLoopFunctional 1 progCe1ReadAfterWrite.body st0)).finalAcc = 10 ∧
    (observe (execLoopFip 1 progCe1ReadAfterWrite.body st0)).finalAcc = 99 ∧
    observe (execLoopFip 1 progCe1ReadAfterWrite.body st0) ≠
      observe (execLoopFunctional 1 progCe1ReadAfterWrite.body st0) ∧
    observe (compileAndExecLoop 1 progCe1ReadAfterWrite st0) =
      observe (execLoopFunctional 1 progCe1ReadAfterWrite.body st0) := by
  decide

/-- **Negative Control CE2 (Duplicate `.set` Write to Generation `a`):**
    Two `.setGen` writes to the same generation `a` diverge between functional semantics
    (second write overwrites from unmodified `oldBuf`, producing `[10, 2]`) and unchecked
    FIP in-place mutation (producing `[1, 2]`). Verifier fails closed with `.multipleWrites`. -/
def progCe2MultipleWrites : LoopProg :=
  { entryUnique := true
    body := [
      .setGen { constTerm := 0 } { constTerm := 1 },
      .setGen { constTerm := 1 } { constTerm := 2 }
    ] }

theorem control_ce2_multiple_writes_diverges_and_fails_closed :
    let (h0, b0) := mkUniqueHeap [10, 20]
    let st0 : LoopState := { h := h0, curBuf := b0, acc := 0 }
    verifyFipLoop progCe2MultipleWrites = .reject .multipleWrites ∧
    (observe (execLoopFunctional 1 progCe2MultipleWrites.body st0)).finalArray = some [10, 2] ∧
    (observe (execLoopFip 1 progCe2MultipleWrites.body st0)).finalArray = some [1, 2] ∧
    observe (execLoopFip 1 progCe2MultipleWrites.body st0) ≠
      observe (execLoopFunctional 1 progCe2MultipleWrites.body st0) := by
  decide

/-- **Negative Control CE3 (Missing `.set` Write & Premature `readNewGen`):**
    A loop body lacking `.setGen` fails closed with `.missingWrite`; reading `a'` before
    `.setGen` fails closed with `.readNewBeforeWrite` (functional execution traps). -/
theorem control_ce3_missing_write_and_read_new_before_write_fail_closed :
    verifyFipLoop { entryUnique := true, body := [.readOldGen { constTerm := 0 }] } =
      .reject .missingWrite ∧
    verifyFipLoop { entryUnique := true,
                    body := [.readNewGen { constTerm := 0 },
                             .setGen { constTerm := 0 } { constTerm := 7 }] } =
      .reject .readNewBeforeWrite := by
  decide

/-- Helper building a single-iteration loop body with escape edge `e` before `.set(0, 99)`. -/
def mkEscapeProg (e : AliasEscapeEdge) : LoopProg :=
  { entryUnique := true
    body := [
      .aliasEscape e,
      .setGen { constTerm := 0 } { constTerm := 99 }
    ] }

/-- **Negative Control CE4..CE9 (All Six Escape Edges E1..E6 Clobber Surviving Aliases):**
    For EVERY escape edge `e ∈ {E1, E2, E3, E4, E5, E6}`, dropping the no-escape gate lets
    unchecked FIP in-place mutation clobber the escaped alias from `[10, 20]` to `[99, 20]`,
    whereas functional semantics preserves `[10, 20]` on the surviving alias.
    The verifier rejects every single edge with `.reject (.forbiddenEscape e)`. -/
theorem control_ce4_to_ce9_all_six_escape_edges_clobber_and_fail_closed
    (e : AliasEscapeEdge) :
    let prog := mkEscapeProg e
    let (h0, b0) := mkUniqueHeap [10, 20]
    let st0 : LoopState := { h := h0, curBuf := b0, acc := 0 }
    verifyFipLoop prog = .reject (.forbiddenEscape e) ∧
    (observe (execLoopFunctional 1 prog.body st0)).escapedArrays = [some [10, 20]] ∧
    (observe (execLoopFip 1 prog.body st0)).escapedArrays = [some [99, 20]] ∧
    observe (execLoopFip 1 prog.body st0) ≠ observe (execLoopFunctional 1 prog.body st0) ∧
    observe (compileAndExecLoop 1 prog st0) = observe (execLoopFunctional 1 prog.body st0) := by
  cases e <;> decide

/-- **Negative Control CE10 (Non-Unique Entry Buffer `rc = 2`, `entryUnique = false`):**
    When the caller holds a surviving external alias to the entry buffer (`rc = 2`),
    unchecked FIP in-place mutation without an `rc == 1` branch silently clobbers the
    external alias from `[10, 20]` to `[99, 20]`, whereas functional & COW preserve
    `[10, 20]` on buffer `0`! Verifier fails closed with `.reject .nonUniqueEntry`. -/
def progCe10SharedEntry : LoopProg :=
  { entryUnique := false
    body := [.setGen { constTerm := 0 } { constTerm := 99 }] }

theorem control_ce10_shared_entry_clobbers_external_alias_and_fails_closed :
    let (h0, b0) := mkSharedHeap [10, 20]
    let st0 : LoopState := { h := h0, curBuf := b0, acc := 0 }
    let stF := execLoopFunctional 1 progCe10SharedEntry.body st0
    let stC := execLoopCow 1 progCe10SharedEntry.body st0
    let stI := execLoopFip 1 progCe10SharedEntry.body st0
    verifyFipLoop progCe10SharedEntry = .reject .nonUniqueEntry ∧
    stF.h.dataOf b0 = some [10, 20] ∧
    stC.h.dataOf b0 = some [10, 20] ∧
    stI.h.dataOf b0 = some [99, 20] ∧
    stI.h.dataOf b0 ≠ stF.h.dataOf b0 ∧
    (compileAndExecLoop 1 progCe10SharedEntry st0).h.dataOf b0 = some [10, 20] := by
  decide

end ZedVerify.OptFipStaticallyUniqueInPlaceSetSound
