/-
  PerceusVerifierSound — Machine-checked Lean 4 soundness proof for Zed's
  Perceus linear ownership & reference-counting verifier (`rc_verify.zed`,
  Pillar 2 / Pillar 3).

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/PerceusVerifierSound.lean

  Formalizes:
  * Perceus heap (`addr → Option (rc : Nat, alive : Bool, payload)`), supporting
    both scalar-boxed objects and `boxPairRc` heap pairs with recursive drop.
  * Ownership states (`untracked`, `owned`, `borrowed`, `moved`, `dead`).
  * Operations: `alloc`, `dup`, `drop`, `use`, `boxPairRc`, structured branch
    joins (`branch`), and function return (`retScalar` / `retOwned`).
  * Executable linear verifier `verifyPerceus : Program → Bool`.
  * Machine-checked theorems (zero `sorry`, zero custom axioms):
    - `perceus_refcount_conservation`: for every reachable state of a verified
      program, the heap refcount of every allocated object equals the exact
      count of `#owned` handles referencing it (`rc(a) == ownedRefs(state, a)`).
    - `perceus_no_uaf_no_double_free`: every `use`, `dup`, and `drop` accesses
      only an allocated live object with `rc > 0` (zero UAF, zero double-free).
    - `perceus_zero_leak_on_return`: upon normal function return, every object
      allocated inside the function that was not transferred to the return value
      has `rc == 0` and `alive == false` (`liveObjects == 0` on scalar return).
    - `#print axioms` guards confirming ONLY Lean 4 core axioms.
-/

namespace ZedVerify.PerceusVerifierSound

abbrev Addr  := Nat
abbrev VarId := Nat

/-- Heap object payload: either a scalar payload or a boxed pair of child RC addresses. -/
inductive Payload where
  | scalar (v : Int)
  | pair   (fst snd : Addr)
deriving DecidableEq, Repr

/-- Perceus heap cell storing reference count, liveness flag, and payload. -/
structure HeapCell where
  rc      : Nat
  alive   : Bool
  payload : Payload
deriving DecidableEq, Repr

abbrev Heap := Addr → Option HeapCell

def heapSet (h : Heap) (a : Addr) (c : HeapCell) : Heap :=
  fun k => if k == a then some c else h k

/-- Linear ownership states mirroring Pillar 2's `rc_verify.zed`. -/
inductive OwnState where
  | untracked
  | owned
  | borrowed
  | moved
  | dead
deriving DecidableEq, Repr

/-- Structured Perceus IR statements. -/
inductive Stmt where
  | alloc     (dst : VarId) (val : Int)
  | dup       (dst : VarId) (src : VarId)
  | drop      (v : VarId)
  | use       (v : VarId)
  | boxPairRc (dst : VarId) (lhs rhs : VarId)
  | branch    (condId : Nat) (thenBranch elseBranch : List Stmt)

/-- Function return terminator. -/
inductive RetStmt where
  | retScalar (val : Int)
  | retOwned  (v : VarId)
deriving DecidableEq, Repr

/-- Complete Perceus function program. -/
structure Program where
  numVars        : Nat
  borrowedParams : List VarId
  body           : List Stmt
  ret            : RetStmt

/-! ### Executable Linear Verifier `verifyPerceus` -/

abbrev OwnEnv := List OwnState

def envGet (env : OwnEnv) (v : VarId) : Option OwnState :=
  env[v]?

def envSet (env : OwnEnv) (v : VarId) (st : OwnState) : OwnEnv :=
  env.set v st

def initOwnEnv (numVars : Nat) (borrowedParams : List VarId) : OwnEnv :=
  (List.range numVars).map (fun v => if borrowedParams.contains v then .borrowed else .untracked)

def canOverwrite (st : OwnState) : Bool :=
  match st with
  | .owned => false
  | _      => true

def canUseOrDup (st : OwnState) : Bool :=
  match st with
  | .owned | .borrowed => true
  | _                  => false

mutual
  def verifyStmt (numVars : Nat) (env : OwnEnv) : Stmt → Option OwnEnv
    | .alloc dst _ =>
        if dst < numVars then
          match envGet env dst with
          | some st => if canOverwrite st then some (envSet env dst .owned) else none
          | none    => none
        else none
    | .dup dst src =>
        if dst < numVars && src < numVars && dst != src then
          match envGet env src, envGet env dst with
          | some sSt, some dSt =>
              if canUseOrDup sSt && canOverwrite dSt then
                some (envSet env dst .owned)
              else none
          | _, _ => none
        else none
    | .drop v =>
        if v < numVars then
          match envGet env v with
          | some .owned => some (envSet env v .dead)
          | _           => none
        else none
    | .use v =>
        if v < numVars then
          match envGet env v with
          | some st => if canUseOrDup st then some env else none
          | none    => none
        else none
    | .boxPairRc dst lhs rhs =>
        if dst < numVars && lhs < numVars && rhs < numVars && lhs != rhs then
          match envGet env lhs, envGet env rhs with
          | some .owned, some .owned =>
              let env1 := envSet (envSet env lhs .moved) rhs .moved
              match envGet env1 dst with
              | some dSt => if canOverwrite dSt then some (envSet env1 dst .owned) else none
              | none     => none
          | _, _ => none
        else none
    | .branch _ thenB elseB =>
        match verifyStmts numVars env thenB, verifyStmts numVars env elseB with
        | some e1, some e2 => if e1 == e2 then some e1 else none
        | _, _             => none

  def verifyStmts (numVars : Nat) (env : OwnEnv) : List Stmt → Option OwnEnv
    | [] => some env
    | s :: rest =>
        match verifyStmt numVars env s with
        | none      => none
        | some env' => verifyStmts numVars env' rest
end

def verifyRet (numVars : Nat) (env : OwnEnv) : RetStmt → Bool
  | .retScalar _ =>
      env.all (fun st => st != .owned)
  | .retOwned v =>
      v < numVars &&
      envGet env v == some .owned &&
      (List.range numVars).all (fun u => u == v || envGet env u != some .owned)

/-- Executable Perceus ownership verifier mirroring Pillar 2's `rc_verify.zed`. -/
def verifyPerceus (p : Program) : Bool :=
  let env0 := initOwnEnv p.numVars p.borrowedParams
  match verifyStmts p.numVars env0 p.body with
  | none     => false
  | some env => verifyRet p.numVars env p.ret

/-! ### Operational Semantics & Runtime State -/

abbrev ValEnv := VarId → Option Addr

def valSet (vals : ValEnv) (v : VarId) (a : Addr) : ValEnv :=
  fun k => if k == v then some a else vals k

/-- Recursive Perceus drop with fuel bounded by `a + 1` (terminates by heap acyclicity). -/
def dropAddrFuel : Nat → Heap → Addr → Heap
  | 0, h, _ => h
  | fuel + 1, h, a =>
      match h a with
      | none => h
      | some c =>
          if c.rc ≤ 1 then
            let h1 := heapSet h a { c with rc := 0, alive := false }
            match c.payload with
            | .scalar _ => h1
            | .pair f1 f2 =>
                let h2 := dropAddrFuel fuel h1 f1
                dropAddrFuel fuel h2 f2
          else
            heapSet h a { c with rc := c.rc - 1 }

def dropAddr (h : Heap) (a : Addr) : Heap :=
  dropAddrFuel (a + 1) h a

/-- Runtime state of a Perceus function execution. -/
structure RuntimeState where
  numVars      : Nat
  initNextAddr : Addr
  callerRefs   : Addr → Nat
  ownEnv       : OwnEnv
  valEnv       : ValEnv
  heap         : Heap
  nextAddr     : Addr

/-- Runtime safety faults that `verifyPerceus` rules out. -/
inductive Fault where
  | uaf
  | doubleFree
  | invalidHandle
  | uninitialized
deriving DecidableEq, Repr

inductive ExecRes where
  | ok    (s : RuntimeState)
  | fault (f : Fault)

inductive RetVal where
  | scalar (v : Int)
  | owned  (a : Addr)
deriving DecidableEq, Repr

inductive ProgRes where
  | returned (rv : RetVal) (finalState : RuntimeState)
  | fault    (f : Fault)

/-- Branch oracle modeling arbitrary runtime branch outcomes. -/
abbrev BranchOracle := Nat → Bool

mutual
  def evalStmt (oracle : BranchOracle) (s : RuntimeState) : Stmt → ExecRes
    | .alloc dst val =>
        let a := s.nextAddr
        .ok { s with
          ownEnv   := envSet s.ownEnv dst .owned
          valEnv   := valSet s.valEnv dst a
          heap     := heapSet s.heap a { rc := 1, alive := true, payload := .scalar val }
          nextAddr := a + 1 }
    | .dup dst src =>
        match s.valEnv src with
        | none => .fault .uninitialized
        | some a =>
            match s.heap a with
            | none => .fault .uaf
            | some c =>
                if c.alive && c.rc > 0 then
                  .ok { s with
                    ownEnv := envSet s.ownEnv dst .owned
                    valEnv := valSet s.valEnv dst a
                    heap   := heapSet s.heap a { c with rc := c.rc + 1 } }
                else
                  .fault .uaf
    | .drop v =>
        match s.valEnv v with
        | none => .fault .uninitialized
        | some a =>
            match s.heap a with
            | none => .fault .doubleFree
            | some c =>
                if c.alive && c.rc > 0 then
                  .ok { s with
                    ownEnv := envSet s.ownEnv v .dead
                    heap   := dropAddr s.heap a }
                else
                  .fault .doubleFree
    | .use v =>
        match s.valEnv v with
        | none => .fault .uninitialized
        | some a =>
            match s.heap a with
            | none => .fault .uaf
            | some c =>
                if c.alive && c.rc > 0 then .ok s else .fault .uaf
    | .boxPairRc dst lhs rhs =>
        match s.valEnv lhs, s.valEnv rhs with
        | some a1, some a2 =>
            match s.heap a1, s.heap a2 with
            | some c1, some c2 =>
                if c1.alive && c1.rc > 0 && c2.alive && c2.rc > 0 then
                  let p := s.nextAddr
                  let env1 := envSet (envSet s.ownEnv lhs .moved) rhs .moved
                  .ok { s with
                    ownEnv   := envSet env1 dst .owned
                    valEnv   := valSet s.valEnv dst p
                    heap     := heapSet s.heap p { rc := 1, alive := true, payload := .pair a1 a2 }
                    nextAddr := p + 1 }
                else
                  .fault .uaf
            | _, _ => .fault .uaf
        | _, _ => .fault .uninitialized
    | .branch cid thenB elseB =>
        if oracle cid then
          evalStmts oracle s thenB
        else
          evalStmts oracle s elseB

  def evalStmts (oracle : BranchOracle) (s : RuntimeState) : List Stmt → ExecRes
    | [] => .ok s
    | st :: rest =>
        match evalStmt oracle s st with
        | .fault f => .fault f
        | .ok s'   => evalStmts oracle s' rest
end

def evalRet (s : RuntimeState) : RetStmt → ProgRes
  | .retScalar v => .returned (.scalar v) s
  | .retOwned v =>
      match s.valEnv v with
      | none => .fault .uninitialized
      | some a =>
          match s.heap a with
          | some c => if c.alive && c.rc > 0 then .returned (.owned a) s else .fault .uaf
          | none   => .fault .uaf

def evalProgram (oracle : BranchOracle) (s0 : RuntimeState) (p : Program) : ProgRes :=
  match evalStmts oracle s0 p.body with
  | .fault f => .fault f
  | .ok s1   => evalRet s1 p.ret

/-! ### Counting Primitives & Reference-Count Conservation Invariants -/

/-- Sum of `f i` for `0 ≤ i < n`. -/
def countRange : Nat → (Nat → Nat) → Nat
  | 0, _     => 0
  | n + 1, f => countRange n f + f n

def stackRefAt (ownEnv : OwnEnv) (valEnv : ValEnv) (a : Addr) (v : VarId) : Nat :=
  if ownEnv[v]? == some .owned && valEnv v == some a then 1 else 0

def stackOwnedRefs (numVars : Nat) (ownEnv : OwnEnv) (valEnv : ValEnv) (a : Addr) : Nat :=
  countRange numVars (stackRefAt ownEnv valEnv a)

def heapPairRefAt (h : Heap) (a : Addr) (p : Addr) : Nat :=
  match h p with
  | some c =>
      if c.alive then
        match c.payload with
        | .pair f1 f2 => (if f1 == a then 1 else 0) + (if f2 == a then 1 else 0)
        | .scalar _   => 0
      else 0
  | none => 0

def heapPairRefs (h : Heap) (nextAddr : Addr) (a : Addr) : Nat :=
  countRange nextAddr (heapPairRefAt h a)

/-- Total `#owned` references (caller + stack `#owned` handles + live heap pair children)
    pointing to address `a` in state `s`. -/
def ownedRefs (s : RuntimeState) (a : Addr) : Nat :=
  s.callerRefs a + stackOwnedRefs s.numVars s.ownEnv s.valEnv a + heapPairRefs s.heap s.nextAddr a

/-- Count of currently live heap objects in state `s`. -/
def liveObjects (s : RuntimeState) : Nat :=
  countRange s.nextAddr (fun a =>
    match s.heap a with
    | some c => if c.alive then 1 else 0
    | none   => 0)

/-- Heap RC conservation parameterized by an external reference-count map `extRefs`. -/
def HeapRcInvariant (nextAddr : Addr) (extRefs : Addr → Nat) (h : Heap) : Prop :=
  (∀ k, k ≥ nextAddr → h k = none) ∧
  (∀ k, k < nextAddr → ∃ c,
    h k = some c ∧
    (c.alive = true ↔ c.rc > 0) ∧
    c.rc = extRefs k + heapPairRefs h nextAddr k ∧
    (∀ f1 f2, c.payload = .pair f1 f2 → f1 < k ∧ f2 < k))

/-- Full runtime invariant connecting static `OwnEnv` with the Perceus heap. -/
structure StateInv (s : RuntimeState) : Prop where
  envLen      : s.ownEnv.length = s.numVars
  initLe      : s.initNextAddr ≤ s.nextAddr
  callerZero  : ∀ a, a ≥ s.initNextAddr → s.callerRefs a = 0
  ownedValid  : ∀ v, v < s.numVars → s.ownEnv[v]? = some .owned →
                  ∃ a, s.valEnv v = some a ∧ a < s.nextAddr
  borrowValid : ∀ v, v < s.numVars → s.ownEnv[v]? = some .borrowed →
                  ∃ a, s.valEnv v = some a ∧ a < s.initNextAddr ∧ s.callerRefs a > 0
  heapInv     : HeapRcInvariant s.nextAddr
                  (fun a => s.callerRefs a + stackOwnedRefs s.numVars s.ownEnv s.valEnv a)
                  s.heap

/-! ### `countRange` Helper Lemmas -/

private theorem countRange_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i = g i) : countRange n f = countRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [countRange]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem countRange_eq_zero {n : Nat} {f : Nat → Nat}
    (h : ∀ i, i < n → f i = 0) : countRange n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [countRange]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem countRange_pos_of_pos {n k : Nat} {f : Nat → Nat}
    (hk : k < n) (hpos : f k > 0) : countRange n f > 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
      simp only [countRange]
      by_cases heq : k = n
      · subst heq; omega
      · have hlt : k < n := by omega
        have := ih hlt
        omega

private theorem countRange_update {n k v : Nat} {f : Nat → Nat}
    (hk : k < n) :
    countRange n (fun i => if i == k then v else f i) + f k = countRange n f + v := by
  induction n with
  | zero => omega
  | succ n ih =>
      simp only [countRange]
      by_cases heq : k = n
      · subst heq
        have hcongr : countRange k (fun i => if i == k then v else f i) = countRange k f := by
          apply countRange_congr
          intro i hi
          have hne : i ≠ k := Nat.ne_of_lt hi
          simp [beq_false_of_ne hne]
        rw [hcongr]
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
      · have hlt : k < n := by omega
        have hne : n ≠ k := fun h => heq h.symm
        simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        have := ih hlt
        omega

/-! ### List / Environment Update Lemmas -/

private theorem getElem?_set_eq {env : OwnEnv} {v : VarId} {st : OwnState}
    (hv : v < env.length) : (envSet env v st)[v]? = some st := by
  simp [envSet, List.getElem?_set_self hv]

private theorem getElem?_set_ne {env : OwnEnv} {v u : VarId} {st : OwnState}
    (hne : u ≠ v) : (envSet env v st)[u]? = env[u]? := by
  simp [envSet, List.getElem?_set_ne hne.symm]

private theorem envSet_length (env : OwnEnv) (v : VarId) (st : OwnState) :
    (envSet env v st).length = env.length := by
  simp [envSet]

/-! ### Core `dropAddrFuel` Conservation Theorem -/

private theorem heapPairRefs_update_same_alive_payload {h : Heap} {nextAddr a : Addr}
    {c c' : HeapCell} (ha : h a = some c) (halive : c'.alive = c.alive)
    (hpay : c'.payload = c.payload) (k : Addr) :
    heapPairRefs (heapSet h a c') nextAddr k = heapPairRefs h nextAddr k := by
  apply countRange_congr
  intro p _
  unfold heapPairRefAt
  by_cases heq : p = a
  · subst heq; simp [heapSet, ha, halive, hpay]
  · simp [heapSet, beq_false_of_ne heq]

private theorem heapPairRefs_free_scalar {h : Heap} {nextAddr a : Addr} {c : HeapCell} {v : Int}
    (ha : h a = some c) (hpay : c.payload = .scalar v) (k : Addr) :
    heapPairRefs (heapSet h a { c with rc := 0, alive := false }) nextAddr k =
    heapPairRefs h nextAddr k := by
  apply countRange_congr
  intro p _
  unfold heapPairRefAt
  by_cases heq : p = a
  · subst heq; simp [heapSet, ha, hpay]
  · simp [heapSet, beq_false_of_ne heq]

private theorem heapPairRefs_free_pair {h : Heap} {nextAddr a f1 f2 : Addr} {c : HeapCell}
    (hlt : a < nextAddr) (ha : h a = some c) (halive : c.alive = true)
    (hpay : c.payload = .pair f1 f2) (k : Addr) :
    heapPairRefs (heapSet h a { c with rc := 0, alive := false }) nextAddr k +
      ((if f1 == k then 1 else 0) + (if f2 == k then 1 else 0)) =
    heapPairRefs h nextAddr k := by
  have hcongr :
      countRange nextAddr (heapPairRefAt (heapSet h a { c with rc := 0, alive := false }) k) =
      countRange nextAddr (fun p => if p == a then 0 else heapPairRefAt h k p) := by
    apply countRange_congr
    intro p _
    by_cases heq : p = a
    · subst heq; simp [heapPairRefAt, heapSet]
    · simp [heapPairRefAt, heapSet, beq_false_of_ne heq]
  unfold heapPairRefs
  rw [hcongr]
  have hupd := countRange_update (n := nextAddr) (k := a) (v := 0) (f := heapPairRefAt h k) hlt
  have hat : heapPairRefAt h k a = (if f1 == k then 1 else 0) + (if f2 == k then 1 else 0) := by
    simp [heapPairRefAt, ha, halive, hpay]
  rw [hat] at hupd
  omega

private theorem dropAddrFuel_preserves (fuel : Nat) (nextAddr : Nat)
    (extRefs : Nat → Nat) (h : Heap) (a : Nat)
    (hinv : HeapRcInvariant nextAddr extRefs h)
    (haLt : a < nextAddr)
    (hfuel : a < fuel)
    (hext : extRefs a ≥ 1) :
    HeapRcInvariant nextAddr (fun k => if k == a then extRefs a - 1 else extRefs k)
      (dropAddrFuel fuel h a) := by
  induction fuel generalizing h extRefs a with
  | zero => exact False.elim (Nat.not_lt_zero a hfuel)
  | succ fuel ih =>
      obtain ⟨hnone, hlive⟩ := hinv
      obtain ⟨c, hca, hcAlive, hcRc, hcAcyc⟩ := hlive a haLt
      have hrcPos : c.rc > 0 := by omega
      have hcAliveTrue : c.alive = true := hcAlive.mpr hrcPos
      simp only [dropAddrFuel, hca]
      by_cases hle : c.rc ≤ 1
      · simp only [hle, ↓reduceIte]
        have hextOne : extRefs a = 1 := by omega
        have hpairZero : heapPairRefs h nextAddr a = 0 := by omega
        have hnone1 : ∀ k, k ≥ nextAddr → heapSet h a { c with rc := 0, alive := false } k = none := by
          intro k hk
          have hne : k ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le haLt hk)
          simp [heapSet, beq_false_of_ne hne, hnone k hk]
        cases hpay : c.payload with
        | scalar v =>
            simp only []
            refine ⟨?_, ?_⟩
            · intro k hk
              have := hnone1 k hk
              simpa [hpay] using this
            · intro k hk
              by_cases heq : k = a
              · subst heq
                refine ⟨{ rc := 0, alive := false, payload := .scalar v },
                  by simp [heapSet], by simp, ?_, ?_⟩
                · have hfp := heapPairRefs_free_scalar (nextAddr := nextAddr) hca hpay k
                  simp only [hpay] at hfp
                  rw [hfp]
                  simp [hextOne, hpairZero]
                · intro f1 f2 hcontra; cases hcontra
              · obtain ⟨ck, hck, hckAlive, hckRc, hckAcyc⟩ := hlive k hk
                refine ⟨ck, by simp [heapSet, beq_false_of_ne heq, hck], hckAlive, ?_, hckAcyc⟩
                have hfp := heapPairRefs_free_scalar (nextAddr := nextAddr) hca hpay k
                simp only [hpay] at hfp
                rw [hfp]
                simp [beq_false_of_ne heq, hckRc]
        | pair f1 f2 =>
            simp only []
            obtain ⟨hf1Lt, hf2Lt⟩ := hcAcyc f1 f2 hpay
            have hf1Next : f1 < nextAddr := Nat.lt_trans hf1Lt haLt
            have hf2Next : f2 < nextAddr := Nat.lt_trans hf2Lt haLt
            have hf1Fuel : f1 < fuel := Nat.lt_of_lt_of_le hf1Lt (Nat.le_of_lt_succ hfuel)
            have hf2Fuel : f2 < fuel := Nat.lt_of_lt_of_le hf2Lt (Nat.le_of_lt_succ hfuel)
            let h1 : Heap := heapSet h a { rc := 0, alive := false, payload := .pair f1 f2 }
            let ext0 : Nat → Nat := fun k => if k == a then extRefs a - 1 else extRefs k
            let ext1 : Nat → Nat := fun k =>
              ext0 k + (if f1 == k then 1 else 0) + (if f2 == k then 1 else 0)
            have hinv1 : HeapRcInvariant nextAddr ext1 h1 := by
              refine ⟨?_, ?_⟩
              · intro k hk
                have := hnone1 k hk
                simpa [h1, hpay] using this
              · intro k hk
                have hpairEq := heapPairRefs_free_pair haLt hca hcAliveTrue hpay k
                simp only [hpay] at hpairEq
                by_cases heq : k = a
                · subst heq
                  have hf1Ne : (f1 == k) = false := beq_false_of_ne (Nat.ne_of_lt hf1Lt)
                  have hf2Ne : (f2 == k) = false := beq_false_of_ne (Nat.ne_of_lt hf2Lt)
                  refine ⟨{ rc := 0, alive := false, payload := .pair f1 f2 },
                    by simp [h1, heapSet], by simp, ?_, ?_⟩
                  · simp only [ext1, ext0, beq_self_eq_true, ↓reduceIte, hf1Ne, hf2Ne,
                      Bool.false_eq_true]
                    simp only [hf1Ne, hf2Ne, Bool.false_eq_true, ↓reduceIte] at hpairEq
                    dsimp only [h1]
                    omega
                  · intro g1 g2 hpg
                    simp only [Payload.pair.injEq] at hpg
                    obtain ⟨rfl, rfl⟩ := hpg
                    exact ⟨hf1Lt, hf2Lt⟩
                · obtain ⟨ck, hck, hckAlive, hckRc, hckAcyc⟩ := hlive k hk
                  refine ⟨ck, by simp [h1, heapSet, beq_false_of_ne heq, hck], hckAlive, ?_, hckAcyc⟩
                  simp only [ext1, ext0, beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
                  dsimp only [h1]
                  omega
            have hext1F1 : ext1 f1 ≥ 1 := by
              simp only [ext1, beq_self_eq_true, ↓reduceIte]
              omega
            have hinv2 := ih ext1 h1 f1 hinv1 hf1Next hf1Fuel hext1F1
            let ext2 : Nat → Nat := fun k => ext0 k + (if f2 == k then 1 else 0)
            have hext2Eq : (fun k => if k == f1 then ext1 f1 - 1 else ext1 k) = ext2 := by
              funext k
              by_cases heq : k = f1
              · subst heq
                simp only [ext1, ext2, beq_self_eq_true, ↓reduceIte]
                omega
              · have hne : (f1 == k) = false := beq_false_of_ne (fun h => heq h.symm)
                simp only [ext1, ext2, beq_false_of_ne heq, hne, Bool.false_eq_true, ↓reduceIte]
                omega
            rw [hext2Eq] at hinv2
            have hext2F2 : ext2 f2 ≥ 1 := by
              simp only [ext2, beq_self_eq_true, ↓reduceIte]
              omega
            have hinv3 := ih ext2 (dropAddrFuel fuel h1 f1) f2 hinv2 hf2Next hf2Fuel hext2F2
            have hext3Eq : (fun k => if k == f2 then ext2 f2 - 1 else ext2 k) = ext0 := by
              funext k
              by_cases heq : k = f2
              · subst heq
                simp only [ext2, beq_self_eq_true, ↓reduceIte]
                omega
              · have hne : (f2 == k) = false := beq_false_of_ne (fun h => heq h.symm)
                simp only [ext2, beq_false_of_ne heq, hne, Bool.false_eq_true, ↓reduceIte]
                omega
            rw [hext3Eq] at hinv3
            exact hinv3
      · simp only [hle, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · intro k hk
          have hne : k ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le haLt hk)
          simp [heapSet, beq_false_of_ne hne, hnone k hk]
        · intro k hk
          have hpairEq := heapPairRefs_update_same_alive_payload (nextAddr := nextAddr) (c' := { c with rc := c.rc - 1 })
            hca rfl rfl k
          by_cases heq : k = a
          · subst heq
            refine ⟨{ c with rc := c.rc - 1 }, by simp [heapSet], ?_, ?_, hcAcyc⟩
            · simp only [hcAliveTrue, true_iff]; omega
            · rw [hpairEq]; simp only [beq_self_eq_true, ↓reduceIte]; omega
          · obtain ⟨ck, hck, hckAlive, hckRc, hckAcyc⟩ := hlive k hk
            refine ⟨ck, by simp [heapSet, beq_false_of_ne heq, hck], hckAlive, ?_, hckAcyc⟩
            rw [hpairEq]
            simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
            exact hckRc

/-! ### Stack Reference Count Delta Lemmas -/

private theorem stackOwnedRefs_set_nonOwned_to_owned {n : Nat} {ownEnv : OwnEnv} {valEnv : ValEnv}
    {dst : VarId} {a0 : Addr}
    (hlen : ownEnv.length = n) (hdst : dst < n)
    (hnot : ownEnv[dst]? ≠ some .owned) (k : Addr) :
    stackOwnedRefs n (envSet ownEnv dst .owned) (valSet valEnv dst a0) k =
    stackOwnedRefs n ownEnv valEnv k + (if a0 == k then 1 else 0) := by
  have hcongr :
      countRange n (stackRefAt (envSet ownEnv dst .owned) (valSet valEnv dst a0) k) =
      countRange n (fun v => if v == dst then (if a0 == k then 1 else 0)
                              else stackRefAt ownEnv valEnv k v) := by
    apply countRange_congr
    intro v _
    by_cases heq : v = dst
    · subst heq
      have hdstLen : v < ownEnv.length := by omega
      simp only [stackRefAt, getElem?_set_eq hdstLen, valSet, beq_self_eq_true, ↓reduceIte,
        Bool.true_and]
      by_cases hk : a0 = k
      · subst hk; simp
      · simp [beq_false_of_ne hk]
    · simp only [stackRefAt, getElem?_set_ne heq, valSet, beq_false_of_ne heq,
        Bool.false_eq_true, ↓reduceIte]
  unfold stackOwnedRefs
  rw [hcongr]
  have hupd := countRange_update (n := n) (k := dst) (v := if a0 == k then 1 else 0)
    (f := stackRefAt ownEnv valEnv k) hdst
  have hzero : stackRefAt ownEnv valEnv k dst = 0 := by
    unfold stackRefAt
    have hneq : (ownEnv[dst]? == some .owned) = false := beq_false_of_ne hnot
    simp [hneq]
  rw [hzero] at hupd
  omega

private theorem stackOwnedRefs_set_owned_to_nonOwned {n : Nat} {ownEnv : OwnEnv} {valEnv : ValEnv}
    {v0 : VarId} {st : OwnState} {a0 : Addr}
    (hlen : ownEnv.length = n) (hv0 : v0 < n)
    (hown : ownEnv[v0]? = some .owned) (hval : valEnv v0 = some a0)
    (hst : st ≠ .owned) (k : Addr) :
    stackOwnedRefs n (envSet ownEnv v0 st) valEnv k + (if a0 == k then 1 else 0) =
    stackOwnedRefs n ownEnv valEnv k := by
  have hcongr :
      countRange n (stackRefAt (envSet ownEnv v0 st) valEnv k) =
      countRange n (fun v => if v == v0 then 0 else stackRefAt ownEnv valEnv k v) := by
    apply countRange_congr
    intro v _
    by_cases heq : v = v0
    · subst heq
      have hvLen : v < ownEnv.length := by omega
      simp [stackRefAt, getElem?_set_eq hvLen, hst]
    · simp [stackRefAt, getElem?_set_ne heq, beq_false_of_ne heq]
  unfold stackOwnedRefs
  rw [hcongr]
  have hupd := countRange_update (n := n) (k := v0) (v := 0)
    (f := stackRefAt ownEnv valEnv k) hv0
  have hone : stackRefAt ownEnv valEnv k v0 = if a0 == k then 1 else 0 := by
    simp [stackRefAt, hown, hval]
  rw [hone] at hupd
  omega

private theorem heapPairRefs_alloc_scalar {h : Heap} {nextAddr : Addr} {v : Int} (k : Addr) :
    heapPairRefs (heapSet h nextAddr { rc := 1, alive := true, payload := .scalar v })
      (nextAddr + 1) k = heapPairRefs h nextAddr k := by
  unfold heapPairRefs
  simp only [countRange]
  have hlast : heapPairRefAt (heapSet h nextAddr { rc := 1, alive := true, payload := .scalar v })
      k nextAddr = 0 := by
    simp [heapPairRefAt, heapSet]
  rw [hlast]
  have hprev : countRange nextAddr
      (heapPairRefAt (heapSet h nextAddr { rc := 1, alive := true, payload := .scalar v }) k) =
      countRange nextAddr (heapPairRefAt h k) := by
    apply countRange_congr
    intro p hp
    have hne : p ≠ nextAddr := Nat.ne_of_lt hp
    simp [heapPairRefAt, heapSet, beq_false_of_ne hne]
  rw [hprev]
  omega

private theorem heapPairRefs_alloc_pair {h : Heap} {nextAddr f1 f2 : Addr} (k : Addr) :
    heapPairRefs (heapSet h nextAddr { rc := 1, alive := true, payload := .pair f1 f2 })
      (nextAddr + 1) k =
    heapPairRefs h nextAddr k + ((if f1 == k then 1 else 0) + (if f2 == k then 1 else 0)) := by
  unfold heapPairRefs
  simp only [countRange]
  have hlast : heapPairRefAt (heapSet h nextAddr { rc := 1, alive := true, payload := .pair f1 f2 })
      k nextAddr = (if f1 == k then 1 else 0) + (if f2 == k then 1 else 0) := by
    simp [heapPairRefAt, heapSet]
  rw [hlast]
  have hprev : countRange nextAddr
      (heapPairRefAt (heapSet h nextAddr { rc := 1, alive := true, payload := .pair f1 f2 }) k) =
      countRange nextAddr (heapPairRefAt h k) := by
    apply countRange_congr
    intro p hp
    have hne : p ≠ nextAddr := Nat.ne_of_lt hp
    simp [heapPairRefAt, heapSet, beq_false_of_ne hne]
  rw [hprev]

/-! ### Statement & Block Soundness (Preservation + No-Fault) -/

private theorem stateInv_live_of_owned {s : RuntimeState} {v : VarId}
    (hinv : StateInv s) (hv : v < s.numVars) (hown : s.ownEnv[v]? = some .owned) :
    ∃ a c, s.valEnv v = some a ∧ a < s.nextAddr ∧ s.heap a = some c ∧ c.alive = true ∧ c.rc > 0 := by
  obtain ⟨a, hva, haLt⟩ := hinv.ownedValid v hv hown
  obtain ⟨c, hca, hcAlive, hcRc, _⟩ := hinv.heapInv.2 a haLt
  dsimp only at hcRc
  have hstackPos : stackOwnedRefs s.numVars s.ownEnv s.valEnv a > 0 := by
    apply countRange_pos_of_pos hv
    simp [stackRefAt, hown, hva]
  have hrcPos : c.rc > 0 := by omega
  exact ⟨a, c, hva, haLt, hca, hcAlive.mpr hrcPos, hrcPos⟩

private theorem stateInv_live_of_borrowed {s : RuntimeState} {v : VarId}
    (hinv : StateInv s) (hv : v < s.numVars) (hbor : s.ownEnv[v]? = some .borrowed) :
    ∃ a c, s.valEnv v = some a ∧ a < s.nextAddr ∧ s.heap a = some c ∧ c.alive = true ∧ c.rc > 0 := by
  obtain ⟨a, hva, haInit, hcaller⟩ := hinv.borrowValid v hv hbor
  have haLt : a < s.nextAddr := Nat.lt_of_lt_of_le haInit hinv.initLe
  obtain ⟨c, hca, hcAlive, hcRc, _⟩ := hinv.heapInv.2 a haLt
  dsimp only at hcRc
  have hrcPos : c.rc > 0 := by omega
  exact ⟨a, c, hva, haLt, hca, hcAlive.mpr hrcPos, hrcPos⟩

mutual
  private theorem evalStmt_sound (oracle : BranchOracle) (s : RuntimeState)
      (st : Stmt) (env' : OwnEnv)
      (hinv : StateInv s)
      (hv : verifyStmt s.numVars s.ownEnv st = some env') :
      ∃ s', evalStmt oracle s st = .ok s' ∧ s'.ownEnv = env' ∧
        s'.numVars = s.numVars ∧ s'.initNextAddr = s.initNextAddr ∧
        s'.callerRefs = s.callerRefs ∧ StateInv s' := by
    cases st with
    | alloc dst val =>
        simp only [verifyStmt] at hv
        split at hv
        · rename_i hdst
          cases hget : envGet s.ownEnv dst with
          | none => simp [hget] at hv
          | some dSt =>
              simp only [hget] at hv
              split at hv
              · rename_i hcan
                injection hv with henv'
                have hnot : s.ownEnv[dst]? ≠ some .owned := by
                  cases dSt <;> simp [canOverwrite] at hcan
                  all_goals (simp [envGet] at hget; simp [hget])
                let a := s.nextAddr
                let h' := heapSet s.heap a { rc := 1, alive := true, payload := .scalar val }
                let s' : RuntimeState := { s with
                  ownEnv := envSet s.ownEnv dst .owned
                  valEnv := valSet s.valEnv dst a
                  heap := h'
                  nextAddr := a + 1 }
                have hinitLe := hinv.initLe
                refine ⟨s', rfl, henv', rfl, rfl, rfl, ?_⟩
                refine ⟨by simp [s', envSet_length, hinv.envLen],
                  Nat.le_trans hinitLe (Nat.le_succ s.nextAddr), hinv.callerZero, ?_, ?_, ?_⟩
                · intro v hvLt hvOwn
                  by_cases heq : v = dst
                  · subst heq; exact ⟨a, by simp [s', valSet], Nat.lt_succ_self a⟩
                  · simp only [s', getElem?_set_ne heq] at hvOwn
                    obtain ⟨av, hav, havLt⟩ := hinv.ownedValid v hvLt hvOwn
                    exact ⟨av, by simp [s', valSet, beq_false_of_ne heq, hav], Nat.lt_succ_of_lt havLt⟩
                · intro v hvLt hvBor
                  by_cases heq : v = dst
                  · subst heq
                    have hvLen : v < s.ownEnv.length := by rw [hinv.envLen]; exact hvLt
                    simp [s', getElem?_set_eq hvLen] at hvBor
                  · simp only [s', getElem?_set_ne heq] at hvBor
                    obtain ⟨av, hav, havInit, hcal⟩ := hinv.borrowValid v hvLt hvBor
                    exact ⟨av, by simp [s', valSet, beq_false_of_ne heq, hav], havInit, hcal⟩
                · refine ⟨?_, ?_⟩
                  · intro k hk
                    dsimp only [s', a] at hk
                    have hne : k ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self a) hk)
                    have hge : k ≥ s.nextAddr := Nat.le_trans (Nat.le_succ s.nextAddr) hk
                    simp [s', h', heapSet, beq_false_of_ne hne, hinv.heapInv.1 k hge]
                  · intro k hk
                    dsimp only [s', a] at hk
                    have hstack := stackOwnedRefs_set_nonOwned_to_owned (valEnv := s.valEnv) hinv.envLen hdst hnot (a0 := a) k
                    have hpair := heapPairRefs_alloc_scalar (h := s.heap) (nextAddr := a) (v := val) k
                    by_cases heq : k = a
                    · subst heq
                      have hcal0 : s.callerRefs a = 0 := hinv.callerZero a hinitLe
                      have hst0 : stackOwnedRefs s.numVars s.ownEnv s.valEnv a = 0 := by
                        apply countRange_eq_zero
                        intro v hvLt
                        unfold stackRefAt
                        cases hvo : s.ownEnv[v]? with
                        | some st0 =>
                            cases st0 with
                            | owned =>
                                obtain ⟨av, hav, havLt⟩ := hinv.ownedValid v hvLt hvo
                                have hne : av ≠ a := Nat.ne_of_lt havLt
                                simp [hav, beq_false_of_ne hne]
                            | _ => simp
                        | none => simp
                      have hp0 : heapPairRefs s.heap a a = 0 := by
                        apply countRange_eq_zero
                        intro p hp
                        obtain ⟨cp, hcp, _, _, hacyc⟩ := hinv.heapInv.2 p hp
                        unfold heapPairRefAt
                        simp only [hcp]
                        split
                        · cases hpp : cp.payload with
                          | scalar _ => rfl
                          | pair f1 f2 =>
                              obtain ⟨hf1, hf2⟩ := hacyc f1 f2 hpp
                              have h1 : f1 ≠ a := Nat.ne_of_lt (Nat.lt_trans hf1 hp)
                              have h2 : f2 ≠ a := Nat.ne_of_lt (Nat.lt_trans hf2 hp)
                              simp [beq_false_of_ne h1, beq_false_of_ne h2]
                        · rfl
                      refine ⟨{ rc := 1, alive := true, payload := .scalar val },
                        by simp [s', h', heapSet], by simp, ?_, ?_⟩
                      · simp only [s', h']
                        rw [hstack, hpair, hcal0, hst0, hp0]
                        simp
                      · intro f1 f2 hcontra; cases hcontra
                    · have hkLt : k < a := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) heq
                      obtain ⟨ck, hck, hckAlive, hckRc, hckAcyc⟩ := hinv.heapInv.2 k hkLt
                      dsimp only at hckRc
                      have hne : (a == k) = false := beq_false_of_ne (fun h => heq h.symm)
                      refine ⟨ck, by simp [s', h', heapSet, beq_false_of_ne heq, hck],
                        hckAlive, ?_, hckAcyc⟩
                      simp only [s', h']
                      rw [hstack, hpair, hne]
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      omega
              · simp at hv
        · simp at hv
    | dup dst src =>
        simp only [verifyStmt] at hv
        split at hv
        · rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
          obtain ⟨⟨hdst, hsrc⟩, hneDS⟩ := hcond
          cases hgetS : envGet s.ownEnv src with
          | none => simp [hgetS] at hv
          | some sSt =>
              cases hgetD : envGet s.ownEnv dst with
              | none => simp [hgetS, hgetD] at hv
              | some dSt =>
                  simp only [hgetS, hgetD] at hv
                  split at hv
                  · rename_i hcan
                    simp only [Bool.and_eq_true] at hcan
                    obtain ⟨hcanS, hcanD⟩ := hcan
                    injection hv with henv'
                    have hnotD : s.ownEnv[dst]? ≠ some .owned := by
                      cases dSt <;> simp [canOverwrite] at hcanD
                      all_goals (simp [envGet] at hgetD; simp [hgetD])
                    have hliveS : ∃ a c, s.valEnv src = some a ∧ a < s.nextAddr ∧
                        s.heap a = some c ∧ c.alive = true ∧ c.rc > 0 := by
                      simp only [envGet] at hgetS
                      cases sSt with
                      | owned => exact stateInv_live_of_owned hinv hsrc hgetS
                      | borrowed => exact stateInv_live_of_borrowed hinv hsrc hgetS
                      | _ => simp [canUseOrDup] at hcanS
                    obtain ⟨a, c, hva, haLt, hca, hcAlive, hcRcPos⟩ := hliveS
                    let h' := heapSet s.heap a { c with rc := c.rc + 1 }
                    let s' : RuntimeState := { s with
                      ownEnv := envSet s.ownEnv dst .owned
                      valEnv := valSet s.valEnv dst a
                      heap := h' }
                    refine ⟨s', by simp [evalStmt, hva, hca, hcAlive, hcRcPos, s', h'],
                      henv', rfl, rfl, rfl, ?_⟩
                    refine ⟨by simp [s', envSet_length, hinv.envLen], hinv.initLe, hinv.callerZero,
                      ?_, ?_, ?_⟩
                    · intro v hvLt hvOwn
                      by_cases heq : v = dst
                      · subst heq; exact ⟨a, by simp [s', valSet], haLt⟩
                      · simp only [s', getElem?_set_ne heq] at hvOwn
                        obtain ⟨av, hav, havLt⟩ := hinv.ownedValid v hvLt hvOwn
                        exact ⟨av, by simp [s', valSet, beq_false_of_ne heq, hav], havLt⟩
                    · intro v hvLt hvBor
                      by_cases heq : v = dst
                      · subst heq
                        have hvLen : v < s.ownEnv.length := by rw [hinv.envLen]; exact hvLt
                        simp [s', getElem?_set_eq hvLen] at hvBor
                      · simp only [s', getElem?_set_ne heq] at hvBor
                        obtain ⟨av, hav, havInit, hcal⟩ := hinv.borrowValid v hvLt hvBor
                        exact ⟨av, by simp [s', valSet, beq_false_of_ne heq, hav], havInit, hcal⟩
                    · refine ⟨?_, ?_⟩
                      · intro k hk
                        dsimp only [s'] at hk
                        have hne : k ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le haLt hk)
                        simp [s', h', heapSet, beq_false_of_ne hne, hinv.heapInv.1 k hk]
                      · intro k hk
                        have hstack := stackOwnedRefs_set_nonOwned_to_owned (valEnv := s.valEnv) hinv.envLen hdst hnotD (a0 := a) k
                        have hpair := heapPairRefs_update_same_alive_payload (nextAddr := s.nextAddr)
                          (c' := { c with rc := c.rc + 1 }) hca rfl rfl k
                        by_cases heq : k = a
                        · subst heq
                          obtain ⟨c0, hc0, _, hc0Rc, hc0Acyc⟩ := hinv.heapInv.2 k haLt
                          dsimp only at hc0Rc
                          rw [hca] at hc0; injection hc0 with hEq; subst hEq
                          refine ⟨{ c with rc := c.rc + 1 }, by simp [s', h', heapSet],
                            by simp [hcAlive], ?_, hc0Acyc⟩
                          simp only [s', h']
                          rw [hstack, hpair]
                          simp only [beq_self_eq_true, ↓reduceIte]
                          omega
                        · obtain ⟨ck, hck, hckAlive, hckRc, hckAcyc⟩ := hinv.heapInv.2 k hk
                          dsimp only at hckRc
                          have hne : (a == k) = false := beq_false_of_ne (fun h => heq h.symm)
                          refine ⟨ck, by simp [s', h', heapSet, beq_false_of_ne heq, hck],
                            hckAlive, ?_, hckAcyc⟩
                          simp only [s', h']
                          rw [hstack, hpair, hne]
                          simp only [Bool.false_eq_true, ↓reduceIte]
                          omega
                  · simp at hv
        · simp at hv
    | drop v =>
        simp only [verifyStmt] at hv
        split at hv
        · rename_i hvLt
          cases hget : envGet s.ownEnv v with
          | none => simp [hget] at hv
          | some st0 =>
              cases st0 with
              | owned =>
                  simp only [hget] at hv
                  injection hv with henv'
                  simp only [envGet] at hget
                  obtain ⟨a, c, hva, haLt, hca, hcAlive, hcRcPos⟩ :=
                    stateInv_live_of_owned hinv hvLt hget
                  let s' : RuntimeState := { s with
                    ownEnv := envSet s.ownEnv v .dead
                    heap   := dropAddr s.heap a }
                  refine ⟨s', by simp [evalStmt, hva, hca, hcAlive, hcRcPos, s'],
                    henv', rfl, rfl, rfl, ?_⟩
                  refine ⟨by simp [s', envSet_length, hinv.envLen], hinv.initLe, hinv.callerZero,
                    ?_, ?_, ?_⟩
                  · intro u huLt huOwn
                    by_cases heq : u = v
                    · subst heq
                      have hvLen : u < s.ownEnv.length := by rw [hinv.envLen]; exact huLt
                      simp [s', getElem?_set_eq hvLen] at huOwn
                    · simp only [s', getElem?_set_ne heq] at huOwn
                      exact hinv.ownedValid u huLt huOwn
                  · intro u huLt huBor
                    by_cases heq : u = v
                    · subst heq
                      have hvLen : u < s.ownEnv.length := by rw [hinv.envLen]; exact huLt
                      simp [s', getElem?_set_eq hvLen] at huBor
                    · simp only [s', getElem?_set_ne heq] at huBor
                      exact hinv.borrowValid u huLt huBor
                  · have hstackPos : stackOwnedRefs s.numVars s.ownEnv s.valEnv a ≥ 1 := by
                      exact countRange_pos_of_pos (f := stackRefAt s.ownEnv s.valEnv a) hvLt (by simp [stackRefAt, hget, hva])
                    have hextA : s.callerRefs a + stackOwnedRefs s.numVars s.ownEnv s.valEnv a ≥ 1 := by
                      omega
                    have hdrop := dropAddrFuel_preserves (a + 1) s.nextAddr
                      (fun k => s.callerRefs k + stackOwnedRefs s.numVars s.ownEnv s.valEnv k)
                      s.heap a hinv.heapInv haLt (Nat.lt_succ_self a) hextA
                    have hextEq :
                        (fun k => if k == a then
                            s.callerRefs a + stackOwnedRefs s.numVars s.ownEnv s.valEnv a - 1
                          else s.callerRefs k + stackOwnedRefs s.numVars s.ownEnv s.valEnv k) =
                        (fun k => s.callerRefs k +
                            stackOwnedRefs s.numVars (envSet s.ownEnv v .dead) s.valEnv k) := by
                      funext k
                      have hst := stackOwnedRefs_set_owned_to_nonOwned hinv.envLen hvLt hget hva
                        (st := .dead) (by decide) k
                      by_cases heq : k = a
                      · subst heq
                        simp only [beq_self_eq_true, ↓reduceIte] at hst ⊢
                        omega
                      · have hne : (a == k) = false := beq_false_of_ne (fun h => heq h.symm)
                        simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
                        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hst
                        omega
                    rw [hextEq] at hdrop
                    exact hdrop
              | untracked | borrowed | moved | dead =>
                  simp [hget] at hv
        · simp at hv
    | use v =>
        simp only [verifyStmt] at hv
        split at hv
        · rename_i hvLt
          cases hget : envGet s.ownEnv v with
          | none => simp [hget] at hv
          | some st0 =>
              simp only [hget] at hv
              split at hv
              · rename_i hcan
                injection hv with henv'
                have hliveV : ∃ a c, s.valEnv v = some a ∧ a < s.nextAddr ∧
                    s.heap a = some c ∧ c.alive = true ∧ c.rc > 0 := by
                  simp only [envGet] at hget
                  cases st0 with
                  | owned => exact stateInv_live_of_owned hinv hvLt hget
                  | borrowed => exact stateInv_live_of_borrowed hinv hvLt hget
                  | _ => simp [canUseOrDup] at hcan
                obtain ⟨a, c, hva, _, hca, hcAlive, hcRcPos⟩ := hliveV
                exact ⟨s, by simp [evalStmt, hva, hca, hcAlive, hcRcPos], henv', rfl, rfl, rfl, hinv⟩
              · simp at hv
        · simp at hv
    | boxPairRc dst lhs rhs =>
        simp only [verifyStmt] at hv
        split at hv
        · rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
          obtain ⟨⟨⟨hdst, hlhs⟩, hrhs⟩, hneLR⟩ := hcond
          cases hgetL : envGet s.ownEnv lhs with
          | none => simp [hgetL] at hv
          | some stL =>
              cases stL with
              | owned =>
                  cases hgetR : envGet s.ownEnv rhs with
                  | none => simp [hgetL, hgetR] at hv
                  | some stR =>
                      cases stR with
                      | owned =>
                          simp only [hgetL, hgetR] at hv
                          let env1 := envSet (envSet s.ownEnv lhs .moved) rhs .moved
                          cases hgetD : envGet env1 dst with
                          | none =>
                              dsimp only [env1] at hgetD
                              simp [hgetD] at hv
                          | some dSt =>
                              have hgetD' : envGet (envSet (envSet s.ownEnv lhs .moved) rhs .moved) dst = some dSt := hgetD
                              simp only [hgetD'] at hv
                              split at hv
                              · rename_i hcanD
                                injection hv with henv'
                                simp only [envGet] at hgetL hgetR hgetD
                                obtain ⟨a1, c1, hva1, ha1Lt, hc1a, hc1Alive, hc1Pos⟩ :=
                                  stateInv_live_of_owned hinv hlhs hgetL
                                obtain ⟨a2, c2, hva2, ha2Lt, hc2a, hc2Alive, hc2Pos⟩ :=
                                  stateInv_live_of_owned hinv hrhs hgetR
                                have hnotD : env1[dst]? ≠ some .owned := by
                                  cases dSt <;> simp [canOverwrite] at hcanD
                                  all_goals simp [hgetD]
                                let p := s.nextAddr
                                let h' := heapSet s.heap p { rc := 1, alive := true, payload := .pair a1 a2 }
                                let s' : RuntimeState := { s with
                                  ownEnv := envSet env1 dst .owned
                                  valEnv := valSet s.valEnv dst p
                                  heap := h'
                                  nextAddr := p + 1 }
                                have hinitLe := hinv.initLe
                                refine ⟨s', by simp [evalStmt, hva1, hva2, hc1a, hc2a,
                                    hc1Alive, hc1Pos, hc2Alive, hc2Pos, s', h', env1, p],
                                  henv', rfl, rfl, rfl, ?_⟩
                                have hlen1 : env1.length = s.numVars := by
                                  simp [env1, envSet_length, hinv.envLen]
                                refine ⟨by simp [s', envSet_length, hlen1],
                                  Nat.le_trans hinitLe (Nat.le_succ s.nextAddr), hinv.callerZero, ?_, ?_, ?_⟩
                                · intro v hvLt hvOwn
                                  by_cases heqD : v = dst
                                  · subst heqD; exact ⟨p, by simp [s', valSet], Nat.lt_succ_self p⟩
                                  · simp only [s', getElem?_set_ne heqD] at hvOwn
                                    by_cases heqR : v = rhs
                                    · subst heqR
                                      have hrLen : v < (envSet s.ownEnv lhs .moved).length := by rw [envSet_length, hinv.envLen]; exact hvLt
                                      dsimp only [env1] at hvOwn; rw [getElem?_set_eq hrLen] at hvOwn; cases hvOwn
                                    · simp only [env1, getElem?_set_ne heqR] at hvOwn
                                      by_cases heqL : v = lhs
                                      · subst heqL
                                        have hlLen : v < s.ownEnv.length := by rw [hinv.envLen]; exact hvLt
                                        rw [getElem?_set_eq hlLen] at hvOwn; cases hvOwn
                                      · simp only [getElem?_set_ne heqL] at hvOwn
                                        obtain ⟨av, hav, havLt⟩ := hinv.ownedValid v hvLt hvOwn
                                        exact ⟨av, by simp [s', valSet, beq_false_of_ne heqD, hav],
                                          Nat.lt_succ_of_lt havLt⟩
                                · intro v hvLt hvBor
                                  by_cases heqD : v = dst
                                  · subst heqD
                                    have hdLen : v < env1.length := by rw [hlen1]; exact hvLt
                                    dsimp only [s'] at hvBor; rw [getElem?_set_eq hdLen] at hvBor; cases hvBor
                                  · simp only [s', getElem?_set_ne heqD] at hvBor
                                    by_cases heqR : v = rhs
                                    · subst heqR
                                      have hrLen : v < (envSet s.ownEnv lhs .moved).length := by rw [envSet_length, hinv.envLen]; exact hvLt
                                      dsimp only [env1] at hvBor; rw [getElem?_set_eq hrLen] at hvBor; cases hvBor
                                    · simp only [env1, getElem?_set_ne heqR] at hvBor
                                      by_cases heqL : v = lhs
                                      · subst heqL
                                        have hlLen : v < s.ownEnv.length := by rw [hinv.envLen]; exact hvLt
                                        rw [getElem?_set_eq hlLen] at hvBor; cases hvBor
                                      · simp only [getElem?_set_ne heqL] at hvBor
                                        obtain ⟨av, hav, havInit, hcal⟩ := hinv.borrowValid v hvLt hvBor
                                        exact ⟨av, by simp [s', valSet, beq_false_of_ne heqD, hav],
                                          havInit, hcal⟩
                                · refine ⟨?_, ?_⟩
                                  · intro k hk
                                    dsimp only [s', p] at hk
                                    have hne : k ≠ p := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self p) hk)
                                    have hge : k ≥ s.nextAddr := Nat.le_trans (Nat.le_succ s.nextAddr) hk
                                    simp [s', h', heapSet, beq_false_of_ne hne, hinv.heapInv.1 k hge]
                                  · intro k hk
                                    dsimp only [s', p] at hk
                                    have hstL := stackOwnedRefs_set_owned_to_nonOwned hinv.envLen hlhs
                                      hgetL hva1 (st := .moved) (by decide) k
                                    have hlenL : (envSet s.ownEnv lhs .moved).length = s.numVars := by
                                      simp [envSet_length, hinv.envLen]
                                    have hgetR' : (envSet s.ownEnv lhs .moved)[rhs]? = some .owned := by
                                      rw [getElem?_set_ne hneLR.symm]; exact hgetR
                                    have hstR := stackOwnedRefs_set_owned_to_nonOwned hlenL hrhs
                                      hgetR' hva2 (st := .moved) (by decide) k
                                    have hstD := stackOwnedRefs_set_nonOwned_to_owned hlen1 hdst hnotD
                                      (valEnv := s.valEnv) (a0 := p) k
                                    have hpair := heapPairRefs_alloc_pair (h := s.heap) (nextAddr := p)
                                      (f1 := a1) (f2 := a2) k
                                    by_cases heq : k = p
                                    · subst heq
                                      have hcal0 : s.callerRefs p = 0 := hinv.callerZero p hinitLe
                                      have hst0 : stackOwnedRefs s.numVars s.ownEnv s.valEnv p = 0 := by
                                        apply countRange_eq_zero
                                        intro v hvLt
                                        unfold stackRefAt
                                        cases hvo : s.ownEnv[v]? with
                                        | some st0 =>
                                            cases st0 with
                                            | owned =>
                                                obtain ⟨av, hav, havLt⟩ := hinv.ownedValid v hvLt hvo
                                                have hne : av ≠ p := Nat.ne_of_lt havLt
                                                simp [hav, beq_false_of_ne hne]
                                            | _ => simp
                                        | none => simp
                                      have hp0 : heapPairRefs s.heap p p = 0 := by
                                        apply countRange_eq_zero
                                        intro q hq
                                        obtain ⟨cq, hcq, _, _, hacyc⟩ := hinv.heapInv.2 q hq
                                        unfold heapPairRefAt
                                        simp only [hcq]
                                        split
                                        · cases hpp : cq.payload with
                                          | scalar _ => rfl
                                          | pair f1 f2 =>
                                              obtain ⟨hf1, hf2⟩ := hacyc f1 f2 hpp
                                              have h1 : f1 ≠ p := Nat.ne_of_lt (Nat.lt_trans hf1 hq)
                                              have h2 : f2 ≠ p := Nat.ne_of_lt (Nat.lt_trans hf2 hq)
                                              simp [beq_false_of_ne h1, beq_false_of_ne h2]
                                        · rfl
                                      have ha1Ne : (a1 == p) = false := beq_false_of_ne (Nat.ne_of_lt ha1Lt)
                                      have ha2Ne : (a2 == p) = false := beq_false_of_ne (Nat.ne_of_lt ha2Lt)
                                      refine ⟨{ rc := 1, alive := true, payload := .pair a1 a2 },
                                        by simp [s', h', heapSet], by simp, ?_, ?_⟩
                                      · simp only [s', h']
                                        rw [hstD, hpair, hcal0, hp0]
                                        simp only [ha1Ne, ha2Ne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hstL hstR ⊢
                                        dsimp only [env1] at hstD ⊢
                                        omega
                                      · intro f1 f2 hpg
                                        simp only [Payload.pair.injEq] at hpg
                                        obtain ⟨rfl, rfl⟩ := hpg
                                        exact ⟨ha1Lt, ha2Lt⟩
                                    · have hkLt : k < p := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) heq
                                      obtain ⟨ck, hck, hckAlive, hckRc, hckAcyc⟩ := hinv.heapInv.2 k hkLt
                                      dsimp only at hckRc
                                      have hpNe : (p == k) = false := beq_false_of_ne (fun h => heq h.symm)
                                      refine ⟨ck, by simp [s', h', heapSet, beq_false_of_ne heq, hck],
                                        hckAlive, ?_, hckAcyc⟩
                                      simp only [s', h']
                                      rw [hstD, hpair, hpNe]
                                      simp only [Bool.false_eq_true, ↓reduceIte]
                                      dsimp only [env1, p] at hstD hpair ⊢
                                      omega
                              · simp at hv
                      | untracked | borrowed | moved | dead => simp [hgetL, hgetR] at hv
              | untracked | borrowed | moved | dead => simp [hgetL] at hv
        · simp at hv
    | branch cid thenB elseB =>
        simp only [verifyStmt] at hv
        cases hv1 : verifyStmts s.numVars s.ownEnv thenB with
        | none => simp [hv1] at hv
        | some e1 =>
            cases hv2 : verifyStmts s.numVars s.ownEnv elseB with
            | none => simp [hv1, hv2] at hv
            | some e2 =>
                simp only [hv1, hv2] at hv
                split at hv
                · rename_i heq
                  simp only [beq_iff_eq] at heq
                  injection hv with henv'
                  simp only [evalStmt]
                  split
                  · obtain ⟨s', hev, hsEnv, h1, h2, h3, hinv'⟩ :=
                      evalStmts_sound oracle s thenB e1 hinv hv1
                    exact ⟨s', hev, by rw [hsEnv, henv'], h1, h2, h3, hinv'⟩
                  · obtain ⟨s', hev, hsEnv, h1, h2, h3, hinv'⟩ :=
                      evalStmts_sound oracle s elseB e2 hinv hv2
                    exact ⟨s', hev, by rw [hsEnv, ← heq, henv'], h1, h2, h3, hinv'⟩
                · simp at hv

  private theorem evalStmts_sound (oracle : BranchOracle) (s : RuntimeState)
      (stmts : List Stmt) (env' : OwnEnv)
      (hinv : StateInv s)
      (hv : verifyStmts s.numVars s.ownEnv stmts = some env') :
      ∃ s', evalStmts oracle s stmts = .ok s' ∧ s'.ownEnv = env' ∧
        s'.numVars = s.numVars ∧ s'.initNextAddr = s.initNextAddr ∧
        s'.callerRefs = s.callerRefs ∧ StateInv s' := by
    cases stmts with
    | nil =>
        simp only [verifyStmts] at hv
        injection hv with henv'
        exact ⟨s, rfl, henv', rfl, rfl, rfl, hinv⟩
    | cons st rest =>
        simp only [verifyStmts] at hv
        cases h1 : verifyStmt s.numVars s.ownEnv st with
        | none => simp [h1] at hv
        | some env1 =>
            simp only [h1] at hv
            obtain ⟨s1, hev1, hs1Env, hnum1, hinit1, hcal1, hinv1⟩ :=
              evalStmt_sound oracle s st env1 hinv h1
            have hv2 : verifyStmts s1.numVars s1.ownEnv rest = some env' := by
              rw [hnum1, hs1Env]; exact hv
            obtain ⟨s2, hev2, hs2Env, hnum2, hinit2, hcal2, hinv2⟩ :=
              evalStmts_sound oracle s1 rest env' hinv1 hv2
            exact ⟨s2, by simp [evalStmts, hev1, hev2], hs2Env,
              hnum2.trans hnum1, hinit2.trans hinit1, hcal2.trans hcal1, hinv2⟩
end

/-! ### Reachability & Main Machine-Checked Soundness Theorems -/

/-- Valid initial execution state matching `p`'s static ownership environment. -/
def ValidInitState (p : Program) (s0 : RuntimeState) : Prop :=
  s0.numVars = p.numVars ∧
  s0.ownEnv = initOwnEnv p.numVars p.borrowedParams ∧
  StateInv s0

/-- **Theorem 1 (`perceus_refcount_conservation`)**: For every state reached after
    executing a verified program `p` from a valid initial state `s0`, the heap
    refcount of every allocated object `a < finalState.nextAddr` equals the exact
    count of `#owned` handles referencing it (`rc(a) == ownedRefs(finalState, a)`),
    and `alive = true ↔ rc > 0`. -/
theorem perceus_refcount_conservation (oracle : BranchOracle) (p : Program)
    (s0 : RuntimeState)
    (hv : verifyPerceus p = true)
    (hinit : ValidInitState p s0) :
    ∃ rv sf, evalProgram oracle s0 p = .returned rv sf ∧
      ∀ a, a < sf.nextAddr →
        ∃ c, sf.heap a = some c ∧
          c.rc = ownedRefs sf a ∧
          (c.alive = true ↔ c.rc > 0) := by
  obtain ⟨hnum, henv0, hinv0⟩ := hinit
  unfold verifyPerceus at hv
  cases hbody : verifyStmts p.numVars (initOwnEnv p.numVars p.borrowedParams) p.body with
  | none => simp [hbody] at hv
  | some envEnd =>
      simp only [hbody] at hv
      have hbody' : verifyStmts s0.numVars s0.ownEnv p.body = some envEnd := by
        rw [hnum, henv0]; exact hbody
      obtain ⟨s1, hev1, hs1Env, hs1Num, _, _, hinv1⟩ :=
        evalStmts_sound oracle s0 p.body envEnd hinv0 hbody'
      cases hret : p.ret with
      | retScalar val =>
          refine ⟨.scalar val, s1, by simp [evalProgram, hev1, evalRet, hret], ?_⟩
          intro a ha
          obtain ⟨c, hca, hcAlive, hcRc, _⟩ := hinv1.heapInv.2 a ha
          exact ⟨c, hca, hcRc, hcAlive⟩
      | retOwned v =>
          simp only [hret, verifyRet, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
          obtain ⟨⟨hvLt, hvOwn⟩, _⟩ := hv
          have hvLt' : v < s1.numVars := by rw [hs1Num, hnum]; exact hvLt
          have hvOwn' : s1.ownEnv[v]? = some .owned := by
            rw [hs1Env]; exact hvOwn
          obtain ⟨a, c, hva, _, hca, hcAlive, hcPos⟩ :=
            stateInv_live_of_owned hinv1 hvLt' hvOwn'
          refine ⟨.owned a, s1, by simp [evalProgram, hev1, evalRet, hret, hva, hca, hcAlive, hcPos], ?_⟩
          intro k hk
          obtain ⟨ck, hck, hckAlive, hckRc, _⟩ := hinv1.heapInv.2 k hk
          exact ⟨ck, hck, hckRc, hckAlive⟩

/-- **Theorem 2 (`perceus_no_uaf_no_double_free`)**: A verified program never
    triggers any UAF, double-free, or invalid-handle fault under any branch oracle. -/
theorem perceus_no_uaf_no_double_free (oracle : BranchOracle) (p : Program)
    (s0 : RuntimeState)
    (hv : verifyPerceus p = true)
    (hinit : ValidInitState p s0) :
    ∀ f, evalProgram oracle s0 p ≠ .fault f := by
  intro f hfault
  obtain ⟨rv, sf, hret, _⟩ := perceus_refcount_conservation oracle p s0 hv hinit
  rw [hret] at hfault
  cases hfault

/-- **Step-level corollary (`perceus_op_accesses_live_rc_pos`)**: For any verified
    `use`, `dup`, or `drop` statement on variable `v` in a valid state `s`, the
    target heap cell exists, is `alive = true`, and has `rc > 0`. -/
theorem perceus_op_accesses_live_rc_pos (s : RuntimeState) (st : Stmt) (env' : OwnEnv)
    (hinv : StateInv s)
    (hv : verifyStmt s.numVars s.ownEnv st = some env') :
    match st with
    | .use v | .dup _ v | .drop v =>
        ∃ a c, s.valEnv v = some a ∧ s.heap a = some c ∧ c.alive = true ∧ c.rc > 0
    | _ => True := by
  cases st with
  | use v =>
      simp only [verifyStmt] at hv
      split at hv
      · rename_i hvLt
        cases hget : envGet s.ownEnv v with
        | none => simp [hget] at hv
        | some st0 =>
            simp only [hget] at hv
            split at hv
            · rename_i hcan
              simp only [envGet] at hget
              cases st0 with
              | owned =>
                  obtain ⟨a, c, hva, _, hca, ha, hp⟩ := stateInv_live_of_owned hinv hvLt hget
                  exact ⟨a, c, hva, hca, ha, hp⟩
              | borrowed =>
                  obtain ⟨a, c, hva, _, hca, ha, hp⟩ := stateInv_live_of_borrowed hinv hvLt hget
                  exact ⟨a, c, hva, hca, ha, hp⟩
              | _ => simp [canUseOrDup] at hcan
            · simp at hv
      · simp at hv
  | dup dst src =>
      simp only [verifyStmt] at hv
      split at hv
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
        obtain ⟨⟨_, hsrc⟩, _⟩ := hcond
        cases hgetS : envGet s.ownEnv src with
        | none => simp [hgetS] at hv
        | some sSt =>
            cases hgetD : envGet s.ownEnv dst with
            | none => simp [hgetS, hgetD] at hv
            | some dSt =>
                simp only [hgetS, hgetD] at hv
                split at hv
                · rename_i hcan
                  simp only [Bool.and_eq_true] at hcan
                  simp only [envGet] at hgetS
                  cases sSt with
                  | owned =>
                      obtain ⟨a, c, hva, _, hca, ha, hp⟩ := stateInv_live_of_owned hinv hsrc hgetS
                      exact ⟨a, c, hva, hca, ha, hp⟩
                  | borrowed =>
                      obtain ⟨a, c, hva, _, hca, ha, hp⟩ := stateInv_live_of_borrowed hinv hsrc hgetS
                      exact ⟨a, c, hva, hca, ha, hp⟩
                  | _ => simp [canUseOrDup] at hcan
                · simp at hv
      · simp at hv
  | drop v =>
      simp only [verifyStmt] at hv
      split at hv
      · rename_i hvLt
        cases hget : envGet s.ownEnv v with
        | none => simp [hget] at hv
        | some st0 =>
            cases st0 with
            | owned =>
                simp only [envGet] at hget
                obtain ⟨a, c, hva, _, hca, ha, hp⟩ := stateInv_live_of_owned hinv hvLt hget
                exact ⟨a, c, hva, hca, ha, hp⟩
            | untracked | borrowed | moved | dead => simp [hget] at hv
      · simp at hv
  | alloc _ _ => trivial
  | boxPairRc _ _ _ => trivial
  | branch _ _ _ => trivial

/-! ### Zero-Leak on Function Return -/

/-- Reachability of heap address `target` from `root` through live `pair` cells. -/
inductive ReachableFrom (h : Heap) : Addr → Addr → Prop where
  | refl (a : Addr) : ReachableFrom h a a
  | stepL {p f1 f2 target : Addr} {c : HeapCell} :
      h p = some c → c.alive = true → c.payload = .pair f1 f2 →
      ReachableFrom h f1 target → ReachableFrom h p target
  | stepR {p f1 f2 target : Addr} {c : HeapCell} :
      h p = some c → c.alive = true → c.payload = .pair f1 f2 →
      ReachableFrom h f2 target → ReachableFrom h p target

private theorem ReachableFrom.trans {h : Heap} {a b c : Addr}
    (hab : ReachableFrom h a b) (hbc : ReachableFrom h b c) :
    ReachableFrom h a c := by
  induction hab with
  | refl _ => exact hbc
  | stepL hp ha hpay _ ih => exact .stepL hp ha hpay (ih hbc)
  | stepR hp ha hpay _ ih => exact .stepR hp ha hpay (ih hbc)

/-- Strong downward induction over `bound ≥ s.nextAddr - a` proving all unkept
    locally allocated objects have `rc = 0` and `alive = false`. -/
private theorem local_unreachable_freed_strong (s : RuntimeState) (hinv : StateInv s)
    (keepPred : Addr → Prop)
    (hstack : ∀ a, s.initNextAddr ≤ a → a < s.nextAddr → ¬ keepPred a →
      stackOwnedRefs s.numVars s.ownEnv s.valEnv a = 0)
    (hclosed : ∀ p c f1 f2, s.heap p = some c → c.alive = true →
      c.payload = .pair f1 f2 → keepPred p → keepPred f1 ∧ keepPred f2) :
    ∀ bound a, s.nextAddr - a ≤ bound → s.initNextAddr ≤ a → a < s.nextAddr → ¬ keepPred a →
      ∃ c, s.heap a = some c ∧ c.rc = 0 ∧ c.alive = false := by
  intro bound
  induction bound with
  | zero => intro a hle _ haLt _; exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt haLt) hle))
  | succ b ih =>
      intro a hle hge haLt hnotKeep
      obtain ⟨c, hca, hcAlive, hcRc, _⟩ := hinv.heapInv.2 a haLt
      dsimp only at hcRc
      have hcal0 : s.callerRefs a = 0 := hinv.callerZero a hge
      have hst0 : stackOwnedRefs s.numVars s.ownEnv s.valEnv a = 0 := hstack a hge haLt hnotKeep
      have hpair0 : heapPairRefs s.heap s.nextAddr a = 0 := by
        apply countRange_eq_zero
        intro p hpLt
        obtain ⟨cp, hcp, _, _, hacyc⟩ := hinv.heapInv.2 p hpLt
        unfold heapPairRefAt
        simp only [hcp]
        cases hpAlive : cp.alive with
        | false => rfl
        | true =>
            simp only [↓reduceIte]
            cases hpp : cp.payload with
            | scalar _ => rfl
            | pair f1 f2 =>
                obtain ⟨hf1, hf2⟩ := hacyc f1 f2 hpp
                have hne1 : f1 ≠ a := by
                  intro hEq; subst hEq
                  have hpNotKeep : ¬ keepPred p :=
                    fun hkp => hnotKeep (hclosed p cp f1 f2 hcp hpAlive hpp hkp).1
                  obtain ⟨cp', hcp', _, hdead⟩ :=
                    ih p (by dsimp only [Addr] at *; omega) (Nat.le_trans hge (Nat.le_of_lt hf1)) hpLt hpNotKeep
                  rw [hcp] at hcp'; injection hcp' with hEqC; subst hEqC
                  rw [hpAlive] at hdead; cases hdead
                have hne2 : f2 ≠ a := by
                  intro hEq; subst hEq
                  have hpNotKeep : ¬ keepPred p :=
                    fun hkp => hnotKeep (hclosed p cp f1 f2 hcp hpAlive hpp hkp).2
                  obtain ⟨cp', hcp', _, hdead⟩ :=
                    ih p (by dsimp only [Addr] at *; omega) (Nat.le_trans hge (Nat.le_of_lt hf2)) hpLt hpNotKeep
                  rw [hcp] at hcp'; injection hcp' with hEqC; subst hEqC
                  rw [hpAlive] at hdead; cases hdead
                simp [beq_false_of_ne hne1, beq_false_of_ne hne2]
      have hrc0 : c.rc = 0 := by omega
      have haliveF : c.alive = false := by
        cases hcaB : c.alive with
        | false => rfl
        | true => have := hcAlive.mp hcaB; omega
      exact ⟨c, hca, hrc0, haliveF⟩

/-- **Theorem 3 (`perceus_zero_leak_on_return`)**: Upon normal function return of
    a verified program `p`, every object allocated inside the function
    (`s0.initNextAddr ≤ a < sf.nextAddr`) that was not transferred to the return
    value has `rc == 0` and `alive == false` (zero heap leaks). -/
theorem perceus_zero_leak_on_return (oracle : BranchOracle) (p : Program)
    (s0 : RuntimeState)
    (hv : verifyPerceus p = true)
    (hinit : ValidInitState p s0) :
    ∃ rv sf, evalProgram oracle s0 p = .returned rv sf ∧
      ∀ a, s0.initNextAddr ≤ a → a < sf.nextAddr →
        (match rv with
         | .scalar _   => True
         | .owned retA => ¬ ReachableFrom sf.heap retA a) →
        ∃ c, sf.heap a = some c ∧ c.rc = 0 ∧ c.alive = false := by
  obtain ⟨hnum, henv0, hinv0⟩ := hinit
  unfold verifyPerceus at hv
  cases hbody : verifyStmts p.numVars (initOwnEnv p.numVars p.borrowedParams) p.body with
  | none => simp [hbody] at hv
  | some envEnd =>
      simp only [hbody] at hv
      have hbody' : verifyStmts s0.numVars s0.ownEnv p.body = some envEnd := by
        rw [hnum, henv0]; exact hbody
      obtain ⟨s1, hev1, hs1Env, hs1Num, hs1Init, _, hinv1⟩ :=
        evalStmts_sound oracle s0 p.body envEnd hinv0 hbody'
      cases hret : p.ret with
      | retScalar val =>
          simp only [hret, verifyRet, List.all_eq_true, bne_iff_ne] at hv
          refine ⟨.scalar val, s1, by simp [evalProgram, hev1, evalRet, hret], ?_⟩
          intro a haGe haLt _
          apply local_unreachable_freed_strong s1 hinv1 (fun _ => False)
            (by
              intro k _ _ _
              apply countRange_eq_zero
              intro v hvLt
              unfold stackRefAt
              have hvLen : v < envEnd.length := by
                have := hinv1.envLen; rw [hs1Env] at this; omega
              have hmem : envEnd[v] ∈ envEnd := List.getElem_mem hvLen
              have hne : envEnd[v] ≠ .owned := hv _ hmem
              have hget : s1.ownEnv[v]? = some envEnd[v] := by
                rw [hs1Env, List.getElem?_eq_getElem hvLen]
              simp [hget, beq_false_of_ne hne])
            (by intro _ _ _ _ _ _ _ hf; exact False.elim hf)
            s1.nextAddr a (Nat.sub_le s1.nextAddr a) (by rw [hs1Init]; exact haGe) haLt (by intro h; exact h)
      | retOwned v =>
          simp only [hret, verifyRet, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
            List.all_eq_true, Bool.or_eq_true, bne_iff_ne] at hv
          obtain ⟨⟨hvLt, hvOwn⟩, hother⟩ := hv
          have hvLt' : v < s1.numVars := by rw [hs1Num, hnum]; exact hvLt
          have hvOwn' : s1.ownEnv[v]? = some .owned := by rw [hs1Env]; exact hvOwn
          obtain ⟨retA, cRet, hvaRet, _, hcRet, hcRetAlive, hcRetPos⟩ :=
            stateInv_live_of_owned hinv1 hvLt' hvOwn'
          refine ⟨.owned retA, s1,
            by simp [evalProgram, hev1, evalRet, hret, hvaRet, hcRet, hcRetAlive, hcRetPos], ?_⟩
          intro a haGe haLt hnotReach
          apply local_unreachable_freed_strong s1 hinv1 (fun x => ReachableFrom s1.heap retA x)
            (by
              intro k _ _ hnotR
              apply countRange_eq_zero
              intro u huLt
              unfold stackRefAt
              by_cases heq : u = v
              · subst heq
                have hne : retA ≠ k := fun hEq => hnotR (hEq ▸ ReachableFrom.refl retA)
                simp [hvaRet, beq_false_of_ne hne]
              · have huMem : u ∈ List.range p.numVars := List.mem_range.mpr (by rw [← hnum, ← hs1Num]; exact huLt)
                rcases hother u huMem with hEq | hNotOwn
                · exact False.elim (heq hEq)
                · rw [hs1Env]
                  have hne : (envEnd[u]? == some .owned) = false := beq_false_of_ne hNotOwn
                  simp [hne])
            (by
              intro p0 cp f1 f2 hcp hpAlive hpp hreachP
              exact ⟨hreachP.trans (.stepL hcp hpAlive hpp (.refl f1)),
                     hreachP.trans (.stepR hcp hpAlive hpp (.refl f2))⟩)
            s1.nextAddr a (Nat.sub_le s1.nextAddr a) (by rw [hs1Init]; exact haGe) haLt hnotReach

/-- **Corollary (`perceus_zero_leak_on_scalar_return`)**: When a verified
    function starting from an empty heap (`s0.initNextAddr = 0`) returns a
    scalar, `liveObjects sf = 0` (every allocated heap object is freed). -/
theorem perceus_zero_leak_on_scalar_return (oracle : BranchOracle) (p : Program)
    (s0 : RuntimeState) (val : Int)
    (hv : verifyPerceus p = true)
    (hinit : ValidInitState p s0)
    (hempty : s0.initNextAddr = 0)
    (hscalar : p.ret = .retScalar val) :
    ∃ sf, evalProgram oracle s0 p = .returned (.scalar val) sf ∧ liveObjects sf = 0 := by
  obtain ⟨rv, sf, hret, hfreed⟩ := perceus_zero_leak_on_return oracle p s0 hv hinit
  have hrv : rv = .scalar val := by
    unfold evalProgram at hret
    cases hst : evalStmts oracle s0 p.body with
    | fault f => simp [hst] at hret
    | ok s1 =>
        simp only [hst, hscalar, evalRet, ProgRes.returned.injEq] at hret
        exact hret.1.symm
  subst hrv
  refine ⟨sf, hret, ?_⟩
  unfold liveObjects
  apply countRange_eq_zero
  intro a haLt
  obtain ⟨c, hca, _, hdead⟩ := hfreed a (by rw [hempty]; exact Nat.zero_le a) haLt trivial
  simp [hca, hdead]

/-! ### Concrete Positive & Negative Witness Checks (`decide` / `#eval`) -/

/-- Positive witness 1: allocates two objects, duplicates one, uses it, boxes a
    pair via `boxPairRc`, branches with matching ownership joins, drops the
    pair (recursively freeing children), and returns a scalar with 0 leaks. -/
def posPairBranchProg : Program := {
  numVars := 4
  borrowedParams := []
  body := [
    .alloc 0 10,
    .alloc 1 20,
    .dup 2 0,
    .use 2,
    .drop 2,
    .boxPairRc 3 0 1,
    .branch 0
      [.use 3, .drop 3]
      [.drop 3]
  ]
  ret := .retScalar 0
}

/-- Positive witness 2: returns a boxed pair (`retOwned`), transferring ownership
    of the pair and its children while freeing an unrelated local allocation. -/
def posRetOwnedProg : Program := {
  numVars := 4
  borrowedParams := []
  body := [
    .alloc 0 1,
    .alloc 1 2,
    .alloc 2 999,
    .drop 2,
    .boxPairRc 3 0 1
  ]
  ret := .retOwned 3
}

/-- Negative witness 1 (UAF): `use` after `drop`. -/
def negUafProg : Program := {
  numVars := 1
  borrowedParams := []
  body := [.alloc 0 42, .drop 0, .use 0]
  ret := .retScalar 0
}

/-- Negative witness 2 (Double-Free): `drop` twice on the same variable. -/
def negDoubleFreeProg : Program := {
  numVars := 1
  borrowedParams := []
  body := [.alloc 0 42, .drop 0, .drop 0]
  ret := .retScalar 0
}

/-- Negative witness 3 (Heap Leak): returning a scalar without dropping owned handle. -/
def negLeakOnReturnProg : Program := {
  numVars := 1
  borrowedParams := []
  body := [.alloc 0 42, .use 0]
  ret := .retScalar 0
}

/-- Negative witness 4 (Branch Join Mismatch): one branch drops, the other does not. -/
def negBranchMismatchProg : Program := {
  numVars := 1
  borrowedParams := []
  body := [
    .alloc 0 7,
    .branch 0 [.drop 0] [.use 0]
  ]
  ret := .retScalar 0
}

/-- Negative witness 5 (Borrow Drop Violation): attempting to `drop` a borrowed parameter. -/
def negDropBorrowedProg : Program := {
  numVars := 1
  borrowedParams := [0]
  body := [.drop 0]
  ret := .retScalar 0
}

theorem pos_pair_branch_verifies : verifyPerceus posPairBranchProg = true := by decide
theorem pos_ret_owned_verifies : verifyPerceus posRetOwnedProg = true := by decide
theorem neg_uaf_rejected : verifyPerceus negUafProg = false := by decide
theorem neg_double_free_rejected : verifyPerceus negDoubleFreeProg = false := by decide
theorem neg_leak_on_return_rejected : verifyPerceus negLeakOnReturnProg = false := by decide
theorem neg_branch_mismatch_rejected : verifyPerceus negBranchMismatchProg = false := by decide
theorem neg_drop_borrowed_rejected : verifyPerceus negDropBorrowedProg = false := by decide

/-- Concrete execution check: running `posPairBranchProg` returns scalar `0` with `liveObjects = 0`. -/
def runPosPairBranch (b : Bool) : Option (RetVal × Nat) :=
  let s0 : RuntimeState := {
    numVars := posPairBranchProg.numVars
    initNextAddr := 0
    callerRefs := fun _ => 0
    ownEnv := initOwnEnv posPairBranchProg.numVars posPairBranchProg.borrowedParams
    valEnv := fun _ => none
    heap := fun _ => none
    nextAddr := 0
  }
  match evalProgram (fun _ => b) s0 posPairBranchProg with
  | .returned rv sf => some (rv, liveObjects sf)
  | .fault _        => none

/--
info: some (ZedVerify.PerceusVerifierSound.RetVal.scalar 0, 0)
-/
#guard_msgs in
#eval runPosPairBranch true

/--
info: some (ZedVerify.PerceusVerifierSound.RetVal.scalar 0, 0)
-/
#guard_msgs in
#eval runPosPairBranch false

/--
info: 'ZedVerify.PerceusVerifierSound.perceus_refcount_conservation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms perceus_refcount_conservation

/--
info: 'ZedVerify.PerceusVerifierSound.perceus_no_uaf_no_double_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms perceus_no_uaf_no_double_free

/--
info: 'ZedVerify.PerceusVerifierSound.perceus_zero_leak_on_return' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms perceus_zero_leak_on_return

/--
info: 'ZedVerify.PerceusVerifierSound.perceus_zero_leak_on_scalar_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms perceus_zero_leak_on_scalar_return

end ZedVerify.PerceusVerifierSound
