/-
  Wave 69 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/GenieZed024NestedLoopPortOrderSound.lean

  ZED-024 Nested Loop Port-Push Linearization & FIFO Order Soundness:
  Formalizes port push (`port <- v`) linearization inside arbitrarily nested
  `if` / `match` / `for` / `loop` blocks via explicit SSA state-threading and
  break-barrier guarding, proving exact multi-port FIFO output-trace
  preservation regardless of nesting depth or early `break`:
    1. Multi-port FIFO event-log model (`pushPort`, `portTrace`) with append
       homomorphism and cross-port non-interference
    2. Direct-style operational semantics (`evalSrc`) for nested `if`, `match`,
       `for`, `loop`, and lexically scoped early `break`
    3. Trace-append homomorphism & FIFO prefix preservation (`evalSrc_fifo_prefix`)
    4. Explicit SSA state-threaded IR (`LinStmt`) with linear port-state tokens
       (`FrontierInv`), `Gamma` joins, `Theta` latches, and `BarrierGamma`
       break-bypass guards
    5. Compiler lowering (`linearizeStmt`), `WellThreaded` invariant, and
       master soundness (`linearize_preserves_fifo_trace`)
    6. Algebraic break-scoping & arbitrary nesting-depth preservation theorems
    7. Executable nested multi-port witnesses + 6 negative-control refutations

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/GenieZed024NestedLoopPortOrderSound.lean
-/

namespace ZedVerify.GenieZed024NestedLoopPortOrderSound

/-! ## Section 1: Multi-Port FIFO Traces, Environments, and Expressions -/

abbrev Var := Nat
abbrev PortId := Nat
abbrev StateVar := Nat
abbrev Env := List (Var × Int)
abbrev Trace := List (PortId × Int)

def lookupEnv : Env → Var → Int
  | [], _ => 0
  | (k, v) :: rest, x => if k == x then v else lookupEnv rest x

def setEnv (env : Env) (x : Var) (v : Int) : Env := (x, v) :: env
def pushPort (tr : Trace) (p : PortId) (v : Int) : Trace := tr ++ [(p, v)]
def portTrace (tr : Trace) (p : PortId) : List Int :=
  (tr.filter (fun e => e.1 == p)).map Prod.snd

theorem portTrace_append (t1 t2 : Trace) (p : PortId) :
    portTrace (t1 ++ t2) p = portTrace t1 p ++ portTrace t2 p := by
  simp [portTrace, List.filter_append, List.map_append]

theorem portTrace_push_self (tr : Trace) (p : PortId) (v : Int) :
    portTrace (pushPort tr p v) p = portTrace tr p ++ [v] := by
  simp [pushPort, portTrace]

theorem portTrace_push_other {tr : Trace} {p q : PortId} {v : Int} (hne : p ≠ q) :
    portTrace (pushPort tr p v) q = portTrace tr q := by
  have hbeq : (p == q) = false := beq_false_of_ne hne
  simp [pushPort, portTrace, hbeq]

inductive Flow where | normal | broke deriving DecidableEq, Repr

inductive Expr where
  | lit (n : Int) | var (x : Var) | add (a b : Expr) | sub (a b : Expr)
  | lt (a b : Expr) | eq (a b : Expr) | modNat (a : Expr) (m : Nat)
deriving DecidableEq, Repr

def evalExpr (env : Env) : Expr → Int
  | .lit n => n
  | .var x => lookupEnv env x
  | .add a b => evalExpr env a + evalExpr env b
  | .sub a b => evalExpr env a - evalExpr env b
  | .lt a b => if evalExpr env a < evalExpr env b then 1 else 0
  | .eq a b => if evalExpr env a == evalExpr env b then 1 else 0
  | .modNat a m => if m == 0 then 0 else evalExpr env a % (m : Int)

/-! ## Section 2: Direct-Style Source Language & Operational Semantics -/

mutual
inductive Stmt where
  | noop | assign (x : Var) (e : Expr) | push (p : PortId) (e : Expr) | breakStmt
  | seq (s1 s2 : Stmt) | ite (cond : Expr) (tBranch eBranch : Stmt)
  | matchStmt (scrut : Expr) (arms : MatchArms)
  | forRange (iter : Var) (lo hi : Expr) (body : Stmt)
  | loopStmt (cond : Expr) (body : Stmt)
deriving Repr

inductive MatchArms where
  | defaultArm (body : Stmt)
  | arm (tag : Int) (body : Stmt) (rest : MatchArms)
deriving Repr
end

abbrev SrcForStep := Var → Int → Int → Stmt → Env → Trace → Env × Trace × Flow
abbrev SrcLoopStep := Expr → Stmt → Env → Trace → Env × Trace × Flow

mutual
def evalSrcAux (sf : SrcForStep) (sl : SrcLoopStep) :
    Stmt → Env → Trace → Env × Trace × Flow
  | .noop, e, t => (e, t, .normal)
  | .assign x a, e, t => (setEnv e x (evalExpr e a), t, .normal)
  | .push p a, e, t => (e, pushPort t p (evalExpr e a), .normal)
  | .breakStmt, e, t => (e, t, .broke)
  | .seq s1 s2, e, t =>
      let r1 := evalSrcAux sf sl s1 e t
      match r1.2.2 with | .broke => r1 | .normal => evalSrcAux sf sl s2 r1.1 r1.2.1
  | .ite c tB eB, e, t =>
      if evalExpr e c != 0 then evalSrcAux sf sl tB e t else evalSrcAux sf sl eB e t
  | .matchStmt sc arms, e, t => evalSrcArmsAux sf sl (evalExpr e sc) arms e t
  | .forRange iter lo hi body, e, t => sf iter (evalExpr e lo) (evalExpr e hi) body e t
  | .loopStmt c body, e, t => sl c body e t

def evalSrcArmsAux (sf : SrcForStep) (sl : SrcLoopStep) (v : Int) :
    MatchArms → Env → Trace → Env × Trace × Flow
  | .defaultArm b, e, t => evalSrcAux sf sl b e t
  | .arm tag b r, e, t =>
      if tag == v then evalSrcAux sf sl b e t else evalSrcArmsAux sf sl v r e t
end

def evalSrc : Nat → Stmt → Env → Trace → Env × Trace × Flow
  | 0, s, e, t =>
      evalSrcAux (fun _ _ _ _ e0 t0 => (e0, t0, .normal))
                 (fun _ _ e0 t0 => (e0, t0, .normal)) s e t
  | f + 1, s, e, t =>
      evalSrcAux
        (fun iter lo hi body e0 t0 =>
          if lo < hi then
            let r1 := evalSrc f body (setEnv e0 iter lo) t0
            match r1.2.2 with
            | .broke => (r1.1, r1.2.1, .normal)
            | .normal => evalSrc f (.forRange iter (.lit (lo + 1)) (.lit hi) body) r1.1 r1.2.1
          else (e0, t0, .normal))
        (fun c body e0 t0 =>
          if evalExpr e0 c != 0 then
            let r1 := evalSrc f body e0 t0
            match r1.2.2 with
            | .broke => (r1.1, r1.2.1, .normal)
            | .normal => evalSrc f (.loopStmt c body) r1.1 r1.2.1
          else (e0, t0, .normal))
        s e t

/-! ## Section 3: Trace-Append Homomorphism & Multi-Port FIFO Prefix Preservation -/

abbrev ForAppendInv (sf : SrcForStep) : Prop :=
  ∀ iter lo hi b e pref t,
    sf iter lo hi b e (pref ++ t) =
      let r := sf iter lo hi b e t; (r.1, pref ++ r.2.1, r.2.2)

abbrev LoopAppendInv (sl : SrcLoopStep) : Prop :=
  ∀ c b e pref t,
    sl c b e (pref ++ t) =
      let r := sl c b e t; (r.1, pref ++ r.2.1, r.2.2)

mutual
theorem evalSrcAux_trace_append {sf : SrcForStep} {sl : SrcLoopStep}
    (hF : ForAppendInv sf) (hL : LoopAppendInv sl) :
    ∀ s e pref t,
      evalSrcAux sf sl s e (pref ++ t) =
        let r := evalSrcAux sf sl s e t; (r.1, pref ++ r.2.1, r.2.2)
  | .noop, _, _, _ => rfl
  | .assign _ _, _, _, _ => rfl
  | .push _ _, _, _, _ => by simp [evalSrcAux, pushPort, List.append_assoc]
  | .breakStmt, _, _, _ => rfl
  | .seq s1 s2, e, pref, t => by
      simp only [evalSrcAux]
      rw [evalSrcAux_trace_append hF hL s1 e pref t]
      cases hfl : (evalSrcAux sf sl s1 e t).2.2
      · exact evalSrcAux_trace_append hF hL s2 (evalSrcAux sf sl s1 e t).1 pref
          (evalSrcAux sf sl s1 e t).2.1
      · rfl
  | .ite _ tB eB, e, pref, t => by
      simp only [evalSrcAux]; split
      · exact evalSrcAux_trace_append hF hL tB e pref t
      · exact evalSrcAux_trace_append hF hL eB e pref t
  | .matchStmt sc arms, e, pref, t =>
      evalSrcArmsAux_trace_append hF hL (evalExpr e sc) arms e pref t
  | .forRange iter lo hi b, e, pref, t => hF iter (evalExpr e lo) (evalExpr e hi) b e pref t
  | .loopStmt c b, e, pref, t => hL c b e pref t

theorem evalSrcArmsAux_trace_append {sf : SrcForStep} {sl : SrcLoopStep}
    (hF : ForAppendInv sf) (hL : LoopAppendInv sl) (v : Int) :
    ∀ arms e pref t,
      evalSrcArmsAux sf sl v arms e (pref ++ t) =
        let r := evalSrcArmsAux sf sl v arms e t; (r.1, pref ++ r.2.1, r.2.2)
  | .defaultArm b, e, pref, t => evalSrcAux_trace_append hF hL b e pref t
  | .arm _ b r, e, pref, t => by
      simp only [evalSrcArmsAux]; split
      · exact evalSrcAux_trace_append hF hL b e pref t
      · exact evalSrcArmsAux_trace_append hF hL v r e pref t
end

theorem evalSrc_trace_append :
    ∀ (f : Nat) (s : Stmt) (e : Env) (pref t : Trace),
      evalSrc f s e (pref ++ t) =
        let r := evalSrc f s e t; (r.1, pref ++ r.2.1, r.2.2)
  | 0, s, e, pref, t =>
      evalSrcAux_trace_append (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) s e pref t
  | f + 1, s, e, pref, t =>
      evalSrcAux_trace_append
        (fun iter lo hi b e0 pref0 t0 => by
          dsimp only; split
          · rw [evalSrc_trace_append f b (setEnv e0 iter lo) pref0 t0]
            dsimp only
            cases hfl : (evalSrc f b (setEnv e0 iter lo) t0).2.2
            · exact evalSrc_trace_append f (.forRange iter (.lit (lo + 1)) (.lit hi) b)
                (evalSrc f b (setEnv e0 iter lo) t0).1 pref0
                (evalSrc f b (setEnv e0 iter lo) t0).2.1
            · rfl
          · rfl)
        (fun c b e0 pref0 t0 => by
          dsimp only; split
          · rw [evalSrc_trace_append f b e0 pref0 t0]
            dsimp only
            cases hfl : (evalSrc f b e0 t0).2.2
            · exact evalSrc_trace_append f (.loopStmt c b)
                (evalSrc f b e0 t0).1 pref0 (evalSrc f b e0 t0).2.1
            · rfl
          · rfl)
        s e pref t

theorem evalSrc_fifo_prefix (f : Nat) (s : Stmt) (e : Env) (t : Trace) :
    (evalSrc f s e t).2.1 = t ++ (evalSrc f s e []).2.1 := by
  simpa using congrArg (fun r => r.2.1) (evalSrc_trace_append f s e t [])

theorem evalSrc_port_fifo_prefix (f : Nat) (s : Stmt) (e : Env) (t : Trace) (p : PortId) :
    portTrace (evalSrc f s e t).2.1 p =
      portTrace t p ++ portTrace (evalSrc f s e []).2.1 p := by
  rw [evalSrc_fifo_prefix, portTrace_append]

/-! ## Section 4: Explicit SSA State-Threaded IR & Linear Token Semantics -/

structure PortState where
  ver : Nat
  trace : Trace
deriving DecidableEq, Repr

abbrev SEnv := List (StateVar × PortState)

def lookupState : SEnv → StateVar → PortState
  | [], _ => ⟨0, []⟩
  | (k, ps) :: rest, x => if k == x then ps else lookupState rest x

def setState (senv : SEnv) (x : StateVar) (ps : PortState) : SEnv := (x, ps) :: senv

theorem lookupState_setState_self (senv : SEnv) (x : StateVar) (ps : PortState) :
    lookupState (setState senv x ps) x = ps := by simp [setState, lookupState]

structure LinState where
  env : Env
  senv : SEnv
  flow : Flow
  nextVer : Nat
  consumed : List Nat
  linearOk : Bool
deriving DecidableEq, Repr

def initLinState (env : Env) (s0 : StateVar) (tr0 : Trace) : LinState :=
  { env := env, senv := [(s0, ⟨0, tr0⟩)], flow := .normal
    nextVer := 1, consumed := [], linearOk := true }

def forwardState (st : LinState) (sIn sOut : StateVar) : LinState :=
  { st with senv := setState st.senv sOut (lookupState st.senv sIn) }

def consumeAndPush (st : LinState) (sIn sOut : StateVar) (p : PortId) (v : Int) : LinState :=
  let ps := lookupState st.senv sIn
  { env := st.env, senv := setState st.senv sOut ⟨st.nextVer, pushPort ps.trace p v⟩
    flow := .normal, nextVer := st.nextVer + 1, consumed := ps.ver :: st.consumed
    linearOk := st.linearOk && !(st.consumed.contains ps.ver) }

mutual
inductive LinStmt where
  | noop (sIn sOut : StateVar)
  | assign (x : Var) (e : Expr) (sIn sOut : StateVar)
  | push (p : PortId) (e : Expr) (sIn sOut : StateVar)
  | breakStmt (sIn sOut : StateVar)
  | seq (s1 s2 : LinStmt)
  | ite (cond : Expr) (sIn sT sE sJoin : StateVar) (bT bE : LinStmt)
  | matchStmt (scrut : Expr) (sIn sJoin : StateVar) (arms : LinArms)
  | forRange (iter : Var) (lo hi : Expr) (sEntry sHdr sBodyOut sExit : StateVar) (body : LinStmt)
  | loopStmt (cond : Expr) (sEntry sHdr sBodyOut sExit : StateVar) (body : LinStmt)
deriving Repr

inductive LinArms where
  | defaultArm (sOut : StateVar) (body : LinStmt)
  | arm (tag : Int) (sOut : StateVar) (body : LinStmt) (rest : LinArms)
deriving Repr
end

abbrev LinForStep :=
  Var → Int → Int → StateVar → StateVar → StateVar → StateVar → LinStmt → LinState → LinState
abbrev LinLoopStep :=
  Expr → StateVar → StateVar → StateVar → StateVar → LinStmt → LinState → LinState

mutual
def evalLinAux (lf : LinForStep) (ll : LinLoopStep) : LinStmt → LinState → LinState
  | .noop sIn sOut, st => forwardState st sIn sOut
  | .assign x e sIn sOut, st =>
      match st.flow with
      | .broke => forwardState st sIn sOut
      | .normal => forwardState { st with env := setEnv st.env x (evalExpr st.env e) } sIn sOut
  | .push p e sIn sOut, st =>
      match st.flow with
      | .broke => forwardState st sIn sOut
      | .normal => consumeAndPush st sIn sOut p (evalExpr st.env e)
  | .breakStmt sIn sOut, st => forwardState { st with flow := .broke } sIn sOut
  | .seq s1 s2, st => evalLinAux lf ll s2 (evalLinAux lf ll s1 st)
  | .ite c sIn sT sE sJoin bT bE, st =>
      match st.flow with
      | .broke => forwardState st sIn sJoin
      | .normal =>
          if evalExpr st.env c != 0 then forwardState (evalLinAux lf ll bT st) sT sJoin
          else forwardState (evalLinAux lf ll bE st) sE sJoin
  | .matchStmt sc sIn sJoin arms, st =>
      match st.flow with
      | .broke => forwardState st sIn sJoin
      | .normal => evalLinArmsAux lf ll (evalExpr st.env sc) sJoin arms st
  | .forRange iter lo hi sE sH sB sX body, st =>
      match st.flow with
      | .broke => forwardState st sE sX
      | .normal => lf iter (evalExpr st.env lo) (evalExpr st.env hi) sE sH sB sX body st
  | .loopStmt c sE sH sB sX body, st =>
      match st.flow with
      | .broke => forwardState st sE sX
      | .normal => ll c sE sH sB sX body st

def evalLinArmsAux (lf : LinForStep) (ll : LinLoopStep) (v : Int) (sJoin : StateVar) :
    LinArms → LinState → LinState
  | .defaultArm sOut b, st => forwardState (evalLinAux lf ll b st) sOut sJoin
  | .arm tag sOut b rest, st =>
      if tag == v then forwardState (evalLinAux lf ll b st) sOut sJoin
      else evalLinArmsAux lf ll v sJoin rest st
end

def evalLin : Nat → LinStmt → LinState → LinState
  | 0, s, st =>
      evalLinAux (fun _ _ _ sE _ _ sX _ st0 => forwardState st0 sE sX)
                 (fun _ sE _ _ sX _ st0 => forwardState st0 sE sX) s st
  | f + 1, s, st =>
      evalLinAux
        (fun iter lo hi sE sH sB sX body st0 =>
          let stHdr := forwardState st0 sE sH
          if lo < hi then
            let st1 := evalLin f body { stHdr with env := setEnv stHdr.env iter lo }
            match st1.flow with
            | .broke => forwardState { st1 with flow := .normal } sB sX
            | .normal =>
                evalLin f (.forRange iter (.lit (lo + 1)) (.lit hi) sB sH sB sX body) st1
          else forwardState stHdr sH sX)
        (fun c sE sH sB sX body st0 =>
          let stHdr := forwardState st0 sE sH
          if evalExpr stHdr.env c != 0 then
            let st1 := evalLin f body stHdr
            match st1.flow with
            | .broke => forwardState { st1 with flow := .normal } sB sX
            | .normal => evalLin f (.loopStmt c sB sH sB sX body) st1
          else forwardState stHdr sH sX)
        s st

/-! ## Section 5: Frontier Invariant, Well-Threadedness & Compiler Lowering -/

def FrontierInv (sCur : StateVar) (st : LinState) : Prop :=
  st.linearOk = true ∧
  (lookupState st.senv sCur).ver < st.nextVer ∧
  ∀ v, v ∈ st.consumed → v < (lookupState st.senv sCur).ver

theorem FrontierInv_init (env : Env) (s0 : StateVar) (tr0 : Trace) :
    FrontierInv s0 (initLinState env s0 tr0) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [initLinState, lookupState]
  · intro v hv; simp [initLinState] at hv

theorem FrontierInv_forward {sIn sOut : StateVar} {st : LinState}
    (h : FrontierInv sIn st) : FrontierInv sOut (forwardState st sIn sOut) := by
  rcases h with ⟨hok, hlt, hcons⟩
  refine ⟨hok, ?_, ?_⟩
  · simpa [forwardState, lookupState_setState_self] using hlt
  · intro v hv; simpa [forwardState, lookupState_setState_self] using hcons v hv

theorem FrontierInv_consumeAndPush {sIn sOut : StateVar} {st : LinState} {p : PortId} {val : Int}
    (h : FrontierInv sIn st) : FrontierInv sOut (consumeAndPush st sIn sOut p val) := by
  rcases h with ⟨hok, hlt, hcons⟩
  have hnm : (lookupState st.senv sIn).ver ∉ st.consumed :=
    fun hmem => Nat.lt_irrefl _ (hcons _ hmem)
  refine ⟨?_, ?_, ?_⟩
  · simp [consumeAndPush, hok, hnm]
  · simp [consumeAndPush, lookupState_setState_self]
  · intro v hv
    simp only [consumeAndPush, lookupState_setState_self, List.mem_cons] at hv ⊢
    rcases hv with rfl | hmem
    · exact hlt
    · exact Nat.lt_trans (hcons v hmem) hlt

mutual
inductive WellThreaded : StateVar → StateVar → Stmt → LinStmt → Prop where
  | noop (sIn sOut : StateVar) : WellThreaded sIn sOut .noop (.noop sIn sOut)
  | assign (x : Var) (e : Expr) (sIn sOut : StateVar) :
      WellThreaded sIn sOut (.assign x e) (.assign x e sIn sOut)
  | push (p : PortId) (e : Expr) (sIn sOut : StateVar) :
      WellThreaded sIn sOut (.push p e) (.push p e sIn sOut)
  | breakStmt (sIn sOut : StateVar) : WellThreaded sIn sOut .breakStmt (.breakStmt sIn sOut)
  | seq {sIn sMid sOut : StateVar} {a b : Stmt} {la lb : LinStmt} :
      WellThreaded sIn sMid a la → WellThreaded sMid sOut b lb →
      WellThreaded sIn sOut (.seq a b) (.seq la lb)
  | ite {sIn sT sE sJoin : StateVar} {c : Expr} {bT bE : Stmt} {lbT lbE : LinStmt} :
      WellThreaded sIn sT bT lbT → WellThreaded sIn sE bE lbE →
      WellThreaded sIn sJoin (.ite c bT bE) (.ite c sIn sT sE sJoin lbT lbE)
  | matchStmt {sIn sJoin : StateVar} {sc : Expr} {arms : MatchArms} {larms : LinArms} :
      WellThreadedArms sIn arms larms →
      WellThreaded sIn sJoin (.matchStmt sc arms) (.matchStmt sc sIn sJoin larms)
  | forRange {iter : Var} {lo hi : Expr} {sE sH sB sX : StateVar} {b : Stmt} {lb : LinStmt} :
      WellThreaded sH sB b lb →
      WellThreaded sE sX (.forRange iter lo hi b) (.forRange iter lo hi sE sH sB sX lb)
  | loopStmt {c : Expr} {sE sH sB sX : StateVar} {b : Stmt} {lb : LinStmt} :
      WellThreaded sH sB b lb →
      WellThreaded sE sX (.loopStmt c b) (.loopStmt c sE sH sB sX lb)

inductive WellThreadedArms : StateVar → MatchArms → LinArms → Prop where
  | defaultArm {sIn sOut : StateVar} {b : Stmt} {lb : LinStmt} :
      WellThreaded sIn sOut b lb → WellThreadedArms sIn (.defaultArm b) (.defaultArm sOut lb)
  | arm {sIn sOut : StateVar} {tag : Int} {b : Stmt} {lb : LinStmt} {r : MatchArms} {lr : LinArms} :
      WellThreaded sIn sOut b lb → WellThreadedArms sIn r lr →
      WellThreadedArms sIn (.arm tag b r) (.arm tag sOut lb lr)
end

mutual
def linearizeStmt : Stmt → StateVar → Nat → LinStmt × StateVar × Nat
  | .noop, sIn, n => (.noop sIn n, n, n + 1)
  | .assign x e, sIn, n => (.assign x e sIn n, n, n + 1)
  | .push p e, sIn, n => (.push p e sIn n, n, n + 1)
  | .breakStmt, sIn, n => (.breakStmt sIn n, n, n + 1)
  | .seq a b, sIn, n =>
      let (la, sMid, n1) := linearizeStmt a sIn n
      let (lb, sOut, n2) := linearizeStmt b sMid n1
      (.seq la lb, sOut, n2)
  | .ite c bT bE, sIn, n =>
      let (lbT, sT, n1) := linearizeStmt bT sIn n
      let (lbE, sE, n2) := linearizeStmt bE sIn n1
      (.ite c sIn sT sE n2 lbT lbE, n2, n2 + 1)
  | .matchStmt sc arms, sIn, n =>
      let (larms, n1) := linearizeArms arms sIn n
      (.matchStmt sc sIn n1 larms, n1, n1 + 1)
  | .forRange iter lo hi b, sIn, n =>
      let (lb, sB, n1) := linearizeStmt b n (n + 1)
      (.forRange iter lo hi sIn n sB n1 lb, n1, n1 + 1)
  | .loopStmt c b, sIn, n =>
      let (lb, sB, n1) := linearizeStmt b n (n + 1)
      (.loopStmt c sIn n sB n1 lb, n1, n1 + 1)

def linearizeArms : MatchArms → StateVar → Nat → LinArms × Nat
  | .defaultArm b, sIn, n =>
      let (lb, sOut, n1) := linearizeStmt b sIn n; (.defaultArm sOut lb, n1)
  | .arm tag b r, sIn, n =>
      let (lb, sOut, n1) := linearizeStmt b sIn n
      let (lr, n2) := linearizeArms r sIn n1
      (.arm tag sOut lb lr, n2)
end

mutual
theorem linearizeStmt_wellThreaded :
    ∀ (s : Stmt) (sIn n : Nat),
      let r := linearizeStmt s sIn n; WellThreaded sIn r.2.1 s r.1
  | .noop, sIn, n => .noop sIn n
  | .assign x e, sIn, n => .assign x e sIn n
  | .push p e, sIn, n => .push p e sIn n
  | .breakStmt, sIn, n => .breakStmt sIn n
  | .seq a b, sIn, n =>
      .seq (linearizeStmt_wellThreaded a sIn n)
           (linearizeStmt_wellThreaded b (linearizeStmt a sIn n).2.1 (linearizeStmt a sIn n).2.2)
  | .ite _ bT bE, sIn, n =>
      .ite (linearizeStmt_wellThreaded bT sIn n)
           (linearizeStmt_wellThreaded bE sIn (linearizeStmt bT sIn n).2.2)
  | .matchStmt _ arms, sIn, n => .matchStmt (linearizeArms_wellThreaded arms sIn n)
  | .forRange _ _ _ b, _, n => .forRange (linearizeStmt_wellThreaded b n (n + 1))
  | .loopStmt _ b, _, n => .loopStmt (linearizeStmt_wellThreaded b n (n + 1))

theorem linearizeArms_wellThreaded :
    ∀ (arms : MatchArms) (sIn n : Nat),
      WellThreadedArms sIn arms (linearizeArms arms sIn n).1
  | .defaultArm b, sIn, n => .defaultArm (linearizeStmt_wellThreaded b sIn n)
  | .arm _ b r, sIn, n =>
      .arm (linearizeStmt_wellThreaded b sIn n)
           (linearizeArms_wellThreaded r sIn (linearizeStmt b sIn n).2.2)
end

/-! ## Section 6: Barrier-Gamma Bypass & Master FIFO Soundness Proof -/

theorem evalLinAux_broke_bypass {lf : LinForStep} {ll : LinLoopStep} :
    ∀ {sIn sOut : StateVar} {s : Stmt} {ls : LinStmt} {st : LinState},
      WellThreaded sIn sOut s ls → st.flow = .broke → FrontierInv sIn st →
      let st' := evalLinAux lf ll ls st
      FrontierInv sOut st' ∧ st'.env = st.env ∧
      (lookupState st'.senv sOut).trace = (lookupState st.senv sIn).trace ∧ st'.flow = .broke
  | _, _, _, _, _, .noop _ _, hbrk, hfr => by
      simp [evalLinAux, forwardState, lookupState_setState_self, hbrk]; exact FrontierInv_forward hfr
  | _, _, _, _, _, .assign _ _ _ _, hbrk, hfr => by
      simp [evalLinAux, hbrk, forwardState, lookupState_setState_self]; exact FrontierInv_forward hfr
  | _, _, _, _, _, .push _ _ _ _, hbrk, hfr => by
      simp [evalLinAux, hbrk, forwardState, lookupState_setState_self]; exact FrontierInv_forward hfr
  | _, _, _, _, _, .breakStmt _ _, _, hfr => by
      simp [evalLinAux, forwardState, lookupState_setState_self]
      exact FrontierInv_forward (by simpa [FrontierInv] using hfr)
  | _, _, _, _, _, .seq h1 h2, hbrk, hfr => by
      have ⟨hfr1, henv1, htr1, hbrk1⟩ := evalLinAux_broke_bypass (lf := lf) (ll := ll) h1 hbrk hfr
      have ⟨hfr2, henv2, htr2, hbrk2⟩ := evalLinAux_broke_bypass (lf := lf) (ll := ll) h2 hbrk1 hfr1
      exact ⟨hfr2, by rw [evalLinAux, henv2, henv1], by rw [evalLinAux, htr2, htr1], hbrk2⟩
  | _, _, _, _, _, .ite _ _, hbrk, hfr => by
      simp [evalLinAux, hbrk, forwardState, lookupState_setState_self]; exact FrontierInv_forward hfr
  | _, _, _, _, _, .matchStmt _, hbrk, hfr => by
      simp [evalLinAux, hbrk, forwardState, lookupState_setState_self]; exact FrontierInv_forward hfr
  | _, _, _, _, _, .forRange _, hbrk, hfr => by
      simp [evalLinAux, hbrk, forwardState, lookupState_setState_self]; exact FrontierInv_forward hfr
  | _, _, _, _, _, .loopStmt _, hbrk, hfr => by
      simp [evalLinAux, hbrk, forwardState, lookupState_setState_self]; exact FrontierInv_forward hfr

abbrev ForSimInv (sf : SrcForStep) (lf : LinForStep) : Prop :=
  ∀ iter lo hi sE sH sB sX b lb st,
    WellThreaded sH sB b lb → st.flow = .normal → FrontierInv sE st →
    let src := sf iter lo hi b st.env (lookupState st.senv sE).trace
    let lin := lf iter lo hi sE sH sB sX lb st
    FrontierInv sX lin ∧ lin.env = src.1 ∧
    (lookupState lin.senv sX).trace = src.2.1 ∧ lin.flow = src.2.2

abbrev LoopSimInv (sl : SrcLoopStep) (ll : LinLoopStep) : Prop :=
  ∀ c sE sH sB sX b lb st,
    WellThreaded sH sB b lb → st.flow = .normal → FrontierInv sE st →
    let src := sl c b st.env (lookupState st.senv sE).trace
    let lin := ll c sE sH sB sX lb st
    FrontierInv sX lin ∧ lin.env = src.1 ∧
    (lookupState lin.senv sX).trace = src.2.1 ∧ lin.flow = src.2.2

mutual
theorem evalLinAux_sim {sf : SrcForStep} {sl : SrcLoopStep}
    {lf : LinForStep} {ll : LinLoopStep}
    (hF : ForSimInv sf lf) (hL : LoopSimInv sl ll) :
    ∀ {sIn sOut : StateVar} {s : Stmt} {ls : LinStmt} {st : LinState},
      WellThreaded sIn sOut s ls → st.flow = .normal → FrontierInv sIn st →
      let src := evalSrcAux sf sl s st.env (lookupState st.senv sIn).trace
      let lin := evalLinAux lf ll ls st
      FrontierInv sOut lin ∧ lin.env = src.1 ∧
      (lookupState lin.senv sOut).trace = src.2.1 ∧ lin.flow = src.2.2
  | _, _, _, _, _, .noop _ _, hnorm, hfr => by
      simp [evalSrcAux, evalLinAux, forwardState, lookupState_setState_self, hnorm]
      exact FrontierInv_forward hfr
  | _, _, _, _, _, .assign _ _ _ _, hnorm, hfr => by
      simp [evalSrcAux, evalLinAux, hnorm, forwardState, lookupState_setState_self]
      exact FrontierInv_forward (by simpa [FrontierInv] using hfr)
  | _, _, _, _, _, .push _ _ _ _, hnorm, hfr => by
      simp [evalSrcAux, evalLinAux, hnorm, consumeAndPush, lookupState_setState_self]
      exact FrontierInv_consumeAndPush hfr
  | _, _, _, _, _, .breakStmt _ _, _, hfr => by
      simp [evalSrcAux, evalLinAux, forwardState, lookupState_setState_self]
      exact FrontierInv_forward (by simpa [FrontierInv] using hfr)
  | sIn, _, _, _, st, .seq (a := a) (la := la) h1 h2, hnorm, hfr => by
      have ⟨hfr1, henv1, htr1, hfl1⟩ := evalLinAux_sim hF hL h1 hnorm hfr
      simp only [evalSrcAux, evalLinAux]
      cases hsrc1 : (evalSrcAux sf sl a st.env (lookupState st.senv sIn).trace).2.2
      · have hnorm1 : (evalLinAux lf ll la st).flow = .normal := by rw [hfl1, hsrc1]
        have ⟨hfr2, henv2, htr2, hfl2⟩ := evalLinAux_sim hF hL h2 hnorm1 hfr1
        exact ⟨hfr2, by simpa [henv1, htr1] using henv2,
               by simpa [henv1, htr1] using htr2, by simpa [henv1, htr1] using hfl2⟩
      · have hbrk1 : (evalLinAux lf ll la st).flow = .broke := by rw [hfl1, hsrc1]
        have ⟨hfr2, henv2, htr2, hbrk2⟩ := evalLinAux_broke_bypass (lf := lf) (ll := ll) h2 hbrk1 hfr1
        exact ⟨hfr2, by rw [henv2, henv1], by rw [htr2, htr1], by rw [hbrk2, hsrc1]⟩
  | _, _, _, _, _, .ite hT hE, hnorm, hfr => by
      simp only [evalSrcAux, evalLinAux, hnorm]; split
      · have ⟨hfr1, henv1, htr1, hfl1⟩ := evalLinAux_sim hF hL hT hnorm hfr
        exact ⟨FrontierInv_forward hfr1, by simpa [forwardState] using henv1,
               by simpa [forwardState, lookupState_setState_self] using htr1,
               by simpa [forwardState] using hfl1⟩
      · have ⟨hfr1, henv1, htr1, hfl1⟩ := evalLinAux_sim hF hL hE hnorm hfr
        exact ⟨FrontierInv_forward hfr1, by simpa [forwardState] using henv1,
               by simpa [forwardState, lookupState_setState_self] using htr1,
               by simpa [forwardState] using hfl1⟩
  | _, _, _, _, st, .matchStmt hA, hnorm, hfr => by
      simp only [evalSrcAux, evalLinAux, hnorm]
      exact evalLinArmsAux_sim hF hL (evalExpr st.env _) _ hA hnorm hfr
  | _, _, _, _, st, .forRange hB, hnorm, hfr => by
      simp only [evalSrcAux, evalLinAux, hnorm]; exact hF _ _ _ _ _ _ _ _ _ st hB hnorm hfr
  | _, _, _, _, st, .loopStmt hB, hnorm, hfr => by
      simp only [evalSrcAux, evalLinAux, hnorm]; exact hL _ _ _ _ _ _ _ st hB hnorm hfr

theorem evalLinArmsAux_sim {sf : SrcForStep} {sl : SrcLoopStep}
    {lf : LinForStep} {ll : LinLoopStep}
    (hF : ForSimInv sf lf) (hL : LoopSimInv sl ll) (v : Int) (sJoin : StateVar) :
    ∀ {sIn : StateVar} {arms : MatchArms} {larms : LinArms} {st : LinState},
      WellThreadedArms sIn arms larms → st.flow = .normal → FrontierInv sIn st →
      let src := evalSrcArmsAux sf sl v arms st.env (lookupState st.senv sIn).trace
      let lin := evalLinArmsAux lf ll v sJoin larms st
      FrontierInv sJoin lin ∧ lin.env = src.1 ∧
      (lookupState lin.senv sJoin).trace = src.2.1 ∧ lin.flow = src.2.2
  | _, _, _, _, .defaultArm hB, hnorm, hfr => by
      have ⟨hfr1, henv1, htr1, hfl1⟩ := evalLinAux_sim hF hL hB hnorm hfr
      exact ⟨FrontierInv_forward hfr1, by simpa [evalLinArmsAux, evalSrcArmsAux, forwardState] using henv1,
             by simpa [evalLinArmsAux, evalSrcArmsAux, forwardState, lookupState_setState_self] using htr1,
             by simpa [evalLinArmsAux, evalSrcArmsAux, forwardState] using hfl1⟩
  | _, _, _, _, .arm hB hR, hnorm, hfr => by
      simp only [evalSrcArmsAux, evalLinArmsAux]; split
      · have ⟨hfr1, henv1, htr1, hfl1⟩ := evalLinAux_sim hF hL hB hnorm hfr
        exact ⟨FrontierInv_forward hfr1, by simpa [forwardState] using henv1,
               by simpa [forwardState, lookupState_setState_self] using htr1,
               by simpa [forwardState] using hfl1⟩
      · exact evalLinArmsAux_sim hF hL v sJoin hR hnorm hfr
end

theorem evalLin_sim :
    ∀ (f : Nat) {sIn sOut : StateVar} {s : Stmt} {ls : LinStmt} {st : LinState},
      WellThreaded sIn sOut s ls → st.flow = .normal → FrontierInv sIn st →
      let src := evalSrc f s st.env (lookupState st.senv sIn).trace
      let lin := evalLin f ls st
      FrontierInv sOut lin ∧ lin.env = src.1 ∧
      (lookupState lin.senv sOut).trace = src.2.1 ∧ lin.flow = src.2.2
  | 0, _, _, _, _, _, hWT, hnorm, hfr =>
      evalLinAux_sim
        (fun _ _ _ _ _ _ _ _ _ _ _ hnorm0 hfr0 =>
          ⟨FrontierInv_forward hfr0, rfl, by simp [forwardState, lookupState_setState_self],
           by simpa [forwardState] using hnorm0⟩)
        (fun _ _ _ _ _ _ _ _ _ hnorm0 hfr0 =>
          ⟨FrontierInv_forward hfr0, rfl, by simp [forwardState, lookupState_setState_self],
           by simpa [forwardState] using hnorm0⟩)
        hWT hnorm hfr
  | f + 1, _, _, _, _, _, hWT, hnorm, hfr =>
      evalLinAux_sim
        (fun iter lo hi sE sH sB sX b lb st0 hB hnorm0 hfr0 => by
          dsimp only
          have hfrH : FrontierInv sH (forwardState st0 sE sH) := FrontierInv_forward hfr0
          split
          · let stIter : LinState := { forwardState st0 sE sH with
                env := setEnv (forwardState st0 sE sH).env iter lo }
            have hfrIter : FrontierInv sH stIter := by simpa [stIter, FrontierInv] using hfrH
            have hnormIter : stIter.flow = .normal := by simpa [stIter, forwardState] using hnorm0
            have ⟨hfr1, henv1, htr1, hfl1⟩ := evalLin_sim f (st := stIter) hB hnormIter hfrIter
            have htrIter : (lookupState stIter.senv sH).trace = (lookupState st0.senv sE).trace := by
              simp [stIter, forwardState, lookupState_setState_self]
            have henvIter : stIter.env = setEnv st0.env iter lo := rfl
            rw [henvIter, htrIter] at henv1 htr1 hfl1
            cases hsrc1 : (evalSrc f b (setEnv st0.env iter lo) (lookupState st0.senv sE).trace).2.2
            · have hnorm1 : (evalLin f lb stIter).flow = .normal := by rw [hfl1, hsrc1]
              have ⟨hfr2, henv2, htr2, hfl2⟩ := evalLin_sim f (st := evalLin f lb stIter)
                (.forRange (iter := iter) (lo := .lit (lo + 1)) (hi := .lit hi)
                  (sE := sB) (sH := sH) (sB := sB) (sX := sX) hB) hnorm1 hfr1
              change FrontierInv sX (match (evalLin f lb stIter).flow with | .broke => _ | .normal => _) ∧ _
              rw [hnorm1]
              exact ⟨hfr2, by simpa [henv1, htr1] using henv2,
                     by simpa [henv1, htr1] using htr2, by simpa [henv1, htr1] using hfl2⟩
            · have hbrk1 : (evalLin f lb stIter).flow = .broke := by rw [hfl1, hsrc1]
              change FrontierInv sX (match (evalLin f lb stIter).flow with | .broke => _ | .normal => _) ∧ _
              rw [hbrk1]
              exact ⟨FrontierInv_forward (by simpa [FrontierInv] using hfr1), henv1,
                     by dsimp only [forwardState]; rw [lookupState_setState_self]; exact htr1, rfl⟩
          · exact ⟨FrontierInv_forward hfrH, rfl,
                   by simp [forwardState, lookupState_setState_self],
                   by simpa [forwardState] using hnorm0⟩)
        (fun c sE sH sB sX b lb st0 hB hnorm0 hfr0 => by
          dsimp only
          let stHdr := forwardState st0 sE sH
          have hfrH : FrontierInv sH stHdr := FrontierInv_forward hfr0
          have hnormH : stHdr.flow = .normal := by simpa [stHdr, forwardState] using hnorm0
          have htrH : (lookupState stHdr.senv sH).trace = (lookupState st0.senv sE).trace := by
            simp [stHdr, forwardState, lookupState_setState_self]
          split
          · rename_i hc
            have hc0 : (evalExpr st0.env c != 0) = true := hc
            simp only [hc0, ite_true]
            have ⟨hfr1, henv1, htr1, hfl1⟩ := evalLin_sim f (st := stHdr) hB hnormH hfrH
            have henvH : stHdr.env = st0.env := rfl
            rw [henvH, htrH] at henv1 htr1 hfl1
            cases hsrc1 : (evalSrc f b st0.env (lookupState st0.senv sE).trace).2.2
            · have hnorm1 : (evalLin f lb stHdr).flow = .normal := by rw [hfl1, hsrc1]
              have ⟨hfr2, henv2, htr2, hfl2⟩ := evalLin_sim f (st := evalLin f lb stHdr)
                (.loopStmt (c := c) (sE := sB) (sH := sH) (sB := sB) (sX := sX) hB) hnorm1 hfr1
              change FrontierInv sX (match (evalLin f lb stHdr).flow with | .broke => _ | .normal => _) ∧ _
              rw [hnorm1]
              exact ⟨hfr2, by simpa [henv1, htr1] using henv2,
                     by simpa [henv1, htr1] using htr2, by simpa [henv1, htr1] using hfl2⟩
            · have hbrk1 : (evalLin f lb stHdr).flow = .broke := by rw [hfl1, hsrc1]
              change FrontierInv sX (match (evalLin f lb stHdr).flow with | .broke => _ | .normal => _) ∧ _
              rw [hbrk1]
              exact ⟨FrontierInv_forward (by simpa [FrontierInv] using hfr1), henv1,
                     by dsimp only [forwardState]; rw [lookupState_setState_self]; exact htr1, rfl⟩
          · rename_i hc
            have hc0 : ¬((evalExpr st0.env c != 0) = true) := hc
            simp only [hc0]
            exact ⟨FrontierInv_forward hfrH, rfl,
                   by simp [forwardState, lookupState_setState_self],
                   by simpa [stHdr, forwardState] using hnorm0⟩)
        hWT hnorm hfr

/-- Master Soundness Theorem:
    Linearizing any arbitrarily nested `if`/`match`/`for`/`loop` program with
    early `break` via explicit state-threading preserves linear token validity,
    variable environment, exact global FIFO trace, exact per-port FIFO traces,
    and control-flow status. -/
theorem linearize_preserves_fifo_trace (f : Nat) (s : Stmt) (env : Env) (tr : Trace)
    (sIn nextS : Nat) :
    let res := linearizeStmt s sIn nextS
    let src := evalSrc f s env tr
    let lin := evalLin f res.1 (initLinState env sIn tr)
    lin.linearOk = true ∧
    lin.env = src.1 ∧
    (lookupState lin.senv res.2.1).trace = src.2.1 ∧
    (∀ p : PortId, portTrace (lookupState lin.senv res.2.1).trace p = portTrace src.2.1 p) ∧
    lin.flow = src.2.2 := by
  have hWT := linearizeStmt_wellThreaded s sIn nextS
  have ⟨hfr, henv, htr, hfl⟩ := evalLin_sim f hWT rfl (FrontierInv_init env sIn tr)
  have hinit : (lookupState (initLinState env sIn tr).senv sIn).trace = tr := by
    simp [initLinState, lookupState]
  have henv0 : (initLinState env sIn tr).env = env := rfl
  rw [hinit, henv0] at henv htr hfl
  exact ⟨hfr.1, henv, htr, fun p => by rw [htr], hfl⟩

/-! ## Section 7: Arbitrary Nesting-Depth & Break-Scoping Theorems -/

def nestForIf : Nat → Stmt → Stmt
  | 0, inner => inner
  | d + 1, inner =>
      .forRange d (.lit 0) (.lit 2) (.ite (.lt (.var d) (.lit 2)) (nestForIf d inner) .noop)

theorem depth_k_nested_loops_preserve_fifo (d f : Nat) (inner : Stmt)
    (env : Env) (tr : Trace) (sIn nextS : Nat) (p : PortId) :
    let res := linearizeStmt (nestForIf d inner) sIn nextS
    let lin := evalLin f res.1 (initLinState env sIn tr)
    portTrace (lookupState lin.senv res.2.1).trace p =
      portTrace (evalSrc f (nestForIf d inner) env tr).2.1 p :=
  (linearize_preserves_fifo_trace f (nestForIf d inner) env tr sIn nextS).2.2.2.1 p

theorem inner_break_commits_pre_and_skips_post (f : Nat) (p1 p2 : PortId) (v1 v2 : Int)
    (after : Stmt) (env : Env) (tr : Trace) :
    let innerBody := Stmt.seq (.push p1 (.lit v1)) (.seq .breakStmt (.push p2 (.lit v2)))
    let prog := Stmt.seq (.loopStmt (.lit 1) innerBody) after
    evalSrc (f + 1) prog env tr = evalSrc (f + 1) after env (pushPort tr p1 v1) := by
  cases f <;> simp [evalSrc, evalSrcAux, evalExpr]

/-! ## Section 8: Executable Nested Multi-Port Witnesses & Negative Controls -/

def witnessNestedProg : Stmt :=
  .forRange 0 (.lit 0) (.lit 3)
    (.seq (.assign 1 (.lit 0))
      (.seq
        (.loopStmt (.lt (.var 1) (.lit 3))
          (.seq
            (.matchStmt (.var 1)
              (.arm 0 (.push 0 (.add (.var 0) (.lit 10)))
              (.arm 1
                (.ite (.eq (.var 0) (.lit 1))
                  (.seq (.push 1 (.lit 99)) (.seq .breakStmt (.push 1 (.lit 999))))
                  (.push 1 (.var 0)))
              (.defaultArm (.push 0 (.lit 50))))))
            (.assign 1 (.add (.var 1) (.lit 1)))))
        (.push 0 (.lit 777))))

theorem witness1_nested_multiport_fifo_exact :
    let res := linearizeStmt witnessNestedProg 0 1
    let src := evalSrc 20 witnessNestedProg [] []
    let lin := evalLin 20 res.1 (initLinState [] 0 [])
    lin.linearOk = true ∧ (lookupState lin.senv res.2.1).trace = src.2.1 ∧
    portTrace (lookupState lin.senv res.2.1).trace 0 = [10, 50, 777, 11, 777, 12, 50, 777] ∧
    portTrace (lookupState lin.senv res.2.1).trace 1 = [0, 99, 2] := by decide

def witnessDoubleForProg : Stmt :=
  .forRange 0 (.lit 0) (.lit 2)
    (.forRange 1 (.lit 0) (.lit 3)
      (.matchStmt (.var 1)
        (.arm 1 (.seq (.push 0 (.var 0)) (.seq .breakStmt (.push 0 (.lit (-1)))))
        (.defaultArm (.push 1 (.add (.var 0) (.var 1)))))))

theorem witness2_double_for_break_fifo_exact :
    let res := linearizeStmt witnessDoubleForProg 0 1
    let src := evalSrc 20 witnessDoubleForProg [] []
    let lin := evalLin 20 res.1 (initLinState [] 0 [])
    lin.linearOk = true ∧ (lookupState lin.senv res.2.1).trace = src.2.1 ∧
    portTrace (lookupState lin.senv res.2.1).trace 0 = [0, 1] ∧
    portTrace (lookupState lin.senv res.2.1).trace 1 = [0, 1] := by decide

def buggyPushLifo (tr : Trace) (p : PortId) (v : Int) : Trace := (p, v) :: tr

theorem ce1_lifo_prepend_breaks_fifo :
    let fifo := pushPort (pushPort [] 0 1) 0 2
    let lifo := buggyPushLifo (buggyPushLifo [] 0 1) 0 2
    portTrace fifo 0 = [1, 2] ∧ portTrace lifo 0 = [2, 1] ∧ fifo ≠ lifo := by decide

theorem ce2_missing_if_join_loses_push :
    let src := evalSrc 5 (.ite (.lit 1) (.push 0 (.lit 42)) .noop) [] []
    let buggyLin : LinStmt := .ite (.lit 1) 0 0 2 3 (.push 0 (.lit 42) 0 1) (.noop 0 2)
    let st := evalLin 5 buggyLin (initLinState [] 0 [])
    (lookupState st.senv 3).trace = [] ∧ src.2.1 = [(0, 42)] ∧
    (lookupState st.senv 3).trace ≠ src.2.1 := by decide

theorem ce3_missing_match_join_loses_push :
    let src := evalSrc 5 (.matchStmt (.lit 1) (.arm 1 (.push 1 (.lit 77)) (.defaultArm .noop))) [] []
    let buggyLin : LinStmt :=
      .matchStmt (.lit 1) 0 3 (.arm 1 0 (.push 1 (.lit 77) 0 1) (.defaultArm 2 (.noop 0 2)))
    let st := evalLin 5 buggyLin (initLinState [] 0 [])
    (lookupState st.senv 3).trace = [] ∧ src.2.1 = [(1, 77)] ∧
    (lookupState st.senv 3).trace ≠ src.2.1 := by decide

def buggyForReset : Nat → Trace
  | 0 => []
  | n + 1 => pushPort [] 0 (n : Int)

theorem ce4_missing_loop_latch_loses_iterations :
    let src := evalSrc 10 (.forRange 0 (.lit 0) (.lit 3) (.push 0 (.var 0))) [] []
    buggyForReset 3 = [(0, 2)] ∧ src.2.1 = [(0, 0), (0, 1), (0, 2)] ∧
    buggyForReset 3 ≠ src.2.1 := by decide

theorem ce5_break_rollback_loses_pre_break_push :
    let src := evalSrc 10 (.loopStmt (.lit 1) (.seq (.push 0 (.lit 10)) .breakStmt)) [] []
    let buggyLin : LinStmt :=
      .loopStmt (.lit 1) 0 1 1 3 (.seq (.push 0 (.lit 10) 1 2) (.breakStmt 1 1))
    let st := evalLin 10 buggyLin (initLinState [] 0 [])
    (lookupState st.senv 3).trace = [] ∧ src.2.1 = [(0, 10)] ∧
    (lookupState st.senv 3).trace ≠ src.2.1 := by decide

def buggyOuterForLeakyBreak : Trace :=
  let r0 := evalSrc 10 (.seq (.push 0 (.lit 0)) .breakStmt) [] []
  match r0.2.2 with | .broke => r0.2.1 | .normal => pushPort r0.2.1 0 1

theorem ce6_unscoped_break_aborts_outer_loop :
    let prog := Stmt.forRange 0 (.lit 0) (.lit 2)
      (.loopStmt (.lit 1) (.seq (.push 0 (.var 0)) .breakStmt))
    let src := evalSrc 15 prog [] []
    buggyOuterForLeakyBreak = [(0, 0)] ∧ src.2.1 = [(0, 0), (0, 1)] ∧
    buggyOuterForLeakyBreak ≠ src.2.1 := by decide

end ZedVerify.GenieZed024NestedLoopPortOrderSound
