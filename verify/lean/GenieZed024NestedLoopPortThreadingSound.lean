/-
  Wave 66 — Zero-Trust Soundness of ZED-024 Nested Loop Port-Token Threading.
  Proves trace-order preservation & linear port-token threading when `m.stdout <-` writes are
  nested inside `match` and `if` branches within a `loop` body: (1) direct-style semantics &
  trace-append homomorphism; (2) SSA linear port-token IR (`FrontierInv`, `used.Nodup`);
  (3) `WellThreaded` invariant, `lowerStmt` lowering, and master soundness; (4) executable
  counterexample refutations CE1–CE6 & nested-loop witnesses (`decide`) + axiom audit.
  Pure Lean 4 `Init`; zero `sorry`/`admit`/`axiom`/`unsafe`/`implemented_by`/`partial`/`native_decide`.
-/
namespace Zed024
/-! ## 1. Expressions, Environments, and Direct-Style Source Semantics -/
abbrev Var := Nat
abbrev TokVar := Nat
abbrev Env := List (Var × Int)
abbrev Trace := List Int
def lookupEnv : Env → Var → Int
  | [], _ => 0 | (k, v) :: rest, x => if k == x then v else lookupEnv rest x
def setEnv (env : Env) (x : Var) (v : Int) : Env := (x, v) :: env
inductive Expr where
  | lit (n : Int) | var (x : Var) | add (a b : Expr) | sub (a b : Expr)
  | lt (a b : Expr) | eq (a b : Expr) | modNat (a : Expr) (m : Nat)
  deriving DecidableEq, Repr
def evalExpr (env : Env) : Expr → Int
  | .lit n => n | .var x => lookupEnv env x
  | .add a b => evalExpr env a + evalExpr env b | .sub a b => evalExpr env a - evalExpr env b
  | .lt a b => if evalExpr env a < evalExpr env b then 1 else 0
  | .eq a b => if evalExpr env a == evalExpr env b then 1 else 0
  | .modNat a m => if m == 0 then 0 else evalExpr env a % (m : Int)
mutual
inductive Stmt where
  | noop | assign (x : Var) (e : Expr) | writeStdout (e : Expr) | seq (s1 s2 : Stmt)
  | ite (cond : Expr) (tBranch eBranch : Stmt) | matchStmt (scrut : Expr) (arms : MatchArms)
  | loop (cond : Expr) (body : Stmt) deriving Repr
inductive MatchArms where
  | defaultArm (body : Stmt) | arm (tag : Nat) (body : Stmt) (rest : MatchArms) deriving Repr
end
abbrev SrcLoopStep := Expr → Stmt → Env → Trace → Env × Trace
mutual
def evalStmtAux (sl : SrcLoopStep) : Stmt → Env → Trace → Env × Trace
  | .noop, e, t => (e, t) | .assign x a, e, t => (setEnv e x (evalExpr e a), t)
  | .writeStdout a, e, t => (e, t ++ [evalExpr e a])
  | .seq s1 s2, e, t => let (e1, t1) := evalStmtAux sl s1 e t; evalStmtAux sl s2 e1 t1
  | .ite c tB eB, e, t => if evalExpr e c != 0 then evalStmtAux sl tB e t else evalStmtAux sl eB e t
  | .matchStmt sc arms, e, t => evalArmsAux sl (evalExpr e sc) arms e t
  | .loop c b, e, t => sl c b e t
def evalArmsAux (sl : SrcLoopStep) (v : Int) : MatchArms → Env → Trace → Env × Trace
  | .defaultArm b, e, t => evalStmtAux sl b e t
  | .arm tag b r, e, t => if (tag : Int) == v then evalStmtAux sl b e t else evalArmsAux sl v r e t
end
def evalStmt : Nat → Stmt → Env → Trace → Env × Trace
  | 0, s, e, t => evalStmtAux (fun _ _ e t => (e, t)) s e t
  | f + 1, s, e, t => evalStmtAux (fun c b e t =>
      if evalExpr e c != 0 then let (e1, t1) := evalStmt f b e t; evalStmt f (.loop c b) e1 t1
      else (e, t)) s e t
abbrev LoopAppendInv (sl : SrcLoopStep) : Prop :=
  ∀ c b e p t, sl c b e (p ++ t) = ((sl c b e t).1, p ++ (sl c b e t).2)
mutual
theorem evalStmtAux_trace_append {sl : SrcLoopStep} (hL : LoopAppendInv sl) :
    ∀ s e p t, evalStmtAux sl s e (p ++ t) = ((evalStmtAux sl s e t).1, p ++ (evalStmtAux sl s e t).2)
  | .noop, _, _, _ => rfl | .assign _ _, _, _, _ => rfl
  | .writeStdout _, _, _, _ => by simp [evalStmtAux, List.append_assoc]
  | .seq s1 s2, e, p, t => by
      simp only [evalStmtAux]; rw [evalStmtAux_trace_append hL s1 e p t]
      exact evalStmtAux_trace_append hL s2 (evalStmtAux sl s1 e t).1 p (evalStmtAux sl s1 e t).2
  | .ite _ tB eB, e, p, t => by
      simp only [evalStmtAux]; split <;> exact evalStmtAux_trace_append hL _ e p t
  | .matchStmt sc arms, e, p, t => evalArmsAux_trace_append hL (evalExpr e sc) arms e p t
  | .loop c b, e, p, t => hL c b e p t
theorem evalArmsAux_trace_append {sl : SrcLoopStep} (hL : LoopAppendInv sl) (v : Int) :
    ∀ arms e p t,
      evalArmsAux sl v arms e (p ++ t) = ((evalArmsAux sl v arms e t).1, p ++ (evalArmsAux sl v arms e t).2)
  | .defaultArm b, e, p, t => evalStmtAux_trace_append hL b e p t
  | .arm _ b r, e, p, t => by
      simp only [evalArmsAux]; split
      · exact evalStmtAux_trace_append hL b e p t
      · exact evalArmsAux_trace_append hL v r e p t
end
theorem evalStmt_trace_append :
    ∀ (f : Nat) (s : Stmt) (e : Env) (p t : Trace),
      evalStmt f s e (p ++ t) = ((evalStmt f s e t).1, p ++ (evalStmt f s e t).2)
  | 0, s, e, p, t => evalStmtAux_trace_append (fun _ _ _ _ _ => rfl) s e p t
  | f + 1, s, e, p, t => evalStmtAux_trace_append (fun c b e p t => by
      split
      · rw [evalStmt_trace_append f b e p t]
        exact evalStmt_trace_append f (.loop c b) (evalStmt f b e t).1 p (evalStmt f b e t).2
      · rfl) s e p t
theorem evalStmt_trace_prefix (f : Nat) (s : Stmt) (e : Env) (t : Trace) :
    (evalStmt f s e t).2 = t ++ (evalStmt f s e []).2 := by
  simpa using congrArg Prod.snd (evalStmt_trace_append f s e t [])
/-! ## 2. Explicit SSA Linear Port-Token IR & Runtime Semantics -/
structure PortTok where
  ver : Nat
  tr : Trace
  deriving DecidableEq, Repr
abbrev TokEnv := List (TokVar × PortTok)
def lookupTok : TokEnv → TokVar → PortTok
  | [], _ => ⟨0, []⟩ | (k, tok) :: rest, x => if k == x then tok else lookupTok rest x
def setTok (tenv : TokEnv) (x : TokVar) (tok : PortTok) : TokEnv := (x, tok) :: tenv
theorem lookupTok_setTok_self (tenv : TokEnv) (x : TokVar) (tok : PortTok) :
    lookupTok (setTok tenv x tok) x = tok := by simp [setTok, lookupTok]
structure TokState where
  env : Env
  tenv : TokEnv
  fresh : Nat
  used : List Nat
  ok : Bool
  deriving DecidableEq, Repr
def initTokState (env : Env) (t0 : TokVar) (tr0 : Trace) : TokState :=
  { env := env, tenv := [(t0, ⟨0, tr0⟩)], fresh := 1, used := [], ok := true }
def consumeAndWrite (st : TokState) (tIn tOut : TokVar) (val : Int) : TokState :=
  let tok := lookupTok st.tenv tIn
  { env := st.env, tenv := setTok st.tenv tOut ⟨st.fresh, tok.tr ++ [val]⟩
    fresh := st.fresh + 1, used := tok.ver :: st.used, ok := st.ok && !(st.used.contains tok.ver) }
mutual
inductive TokStmt where
  | noop (tIn tOut : TokVar) | assign (x : Var) (e : Expr) (tIn tOut : TokVar)
  | writeStdout (e : Expr) (tIn tOut : TokVar) | seq (s1 s2 : TokStmt)
  | ite (cond : Expr) (tThen tElse tJoin : TokVar) (bThen bElse : TokStmt)
  | matchStmt (scrut : Expr) (tJoin : TokVar) (arms : TokArms)
  | loop (tEntry tHdr tBodyOut tExit : TokVar) (cond : Expr) (body : TokStmt) deriving Repr
inductive TokArms where
  | defaultArm (tOut : TokVar) (body : TokStmt)
  | arm (tag : Nat) (tOut : TokVar) (body : TokStmt) (rest : TokArms) deriving Repr
end
abbrev TokLoopStep := TokVar → TokVar → TokVar → TokVar → Expr → TokStmt → TokState → TokState
mutual
def evalTokStmtAux (sl : TokLoopStep) : TokStmt → TokState → TokState
  | .noop tIn tOut, st => { st with tenv := setTok st.tenv tOut (lookupTok st.tenv tIn) }
  | .assign x e tIn tOut, st =>
      { st with env := setEnv st.env x (evalExpr st.env e)
                tenv := setTok st.tenv tOut (lookupTok st.tenv tIn) }
  | .writeStdout e tIn tOut, st => consumeAndWrite st tIn tOut (evalExpr st.env e)
  | .seq s1 s2, st => evalTokStmtAux sl s2 (evalTokStmtAux sl s1 st)
  | .ite c tT tE tJoin bT bE, st =>
      let (tOut, st1) := if evalExpr st.env c != 0 then (tT, evalTokStmtAux sl bT st)
        else (tE, evalTokStmtAux sl bE st)
      { st1 with tenv := setTok st1.tenv tJoin (lookupTok st1.tenv tOut) }
  | .matchStmt sc tJoin arms, st => evalTokArmsAux sl (evalExpr st.env sc) tJoin arms st
  | .loop tE tH tB tX c body, st => sl tE tH tB tX c body st
def evalTokArmsAux (sl : TokLoopStep) (v : Int) (tJoin : TokVar) : TokArms → TokState → TokState
  | .defaultArm tOut b, st =>
      let s1 := evalTokStmtAux sl b st; { s1 with tenv := setTok s1.tenv tJoin (lookupTok s1.tenv tOut) }
  | .arm tag tOut b rest, st =>
      if (tag : Int) == v then
        let s1 := evalTokStmtAux sl b st; { s1 with tenv := setTok s1.tenv tJoin (lookupTok s1.tenv tOut) }
      else evalTokArmsAux sl v tJoin rest st
end
def evalTokStmt : Nat → TokStmt → TokState → TokState
  | 0, s, st => evalTokStmtAux (fun tE tH _ tX _ _ s0 =>
      let s1 := { s0 with tenv := setTok s0.tenv tH (lookupTok s0.tenv tE) }
      { s1 with tenv := setTok s1.tenv tX (lookupTok s1.tenv tH) }) s st
  | f + 1, s, st => evalTokStmtAux (fun tE tH tB tX c body s0 =>
      let s1 := { s0 with tenv := setTok s0.tenv tH (lookupTok s0.tenv tE) }
      if evalExpr s1.env c != 0 then
        let s2 := evalTokStmt f body s1
        let s3 := { s2 with tenv := setTok s2.tenv tH (lookupTok s2.tenv tB) }
        evalTokStmt f (.loop tH tH tB tX c body) s3
      else { s1 with tenv := setTok s1.tenv tX (lookupTok s1.tenv tH) }) s st
/-! ## 3. Linear Frontier Invariant, Well-Threadedness & Compiler Lowering -/
structure FrontierInv (st : TokState) (tok : PortTok) : Prop where
  ok_true : st.ok = true
  ver_lt_fresh : tok.ver < st.fresh
  used_lt_ver : ∀ u ∈ st.used, u < tok.ver
  used_nodup : st.used.Nodup
theorem FrontierInv.withEnv {st : TokState} {tok : PortTok} {env' : Env} {tenv' : TokEnv}
    (h : FrontierInv st tok) : FrontierInv { st with env := env', tenv := tenv' } tok :=
  ⟨h.ok_true, h.ver_lt_fresh, h.used_lt_ver, h.used_nodup⟩
theorem initTokState_frontier (env : Env) (t0 : TokVar) (tr0 : Trace) :
    FrontierInv (initTokState env t0 tr0) (lookupTok (initTokState env t0 tr0).tenv t0) :=
  ⟨rfl, by simp [initTokState, lookupTok], fun _ hu => by simp [initTokState] at hu, List.nodup_nil⟩
theorem consumeAndWrite_frontier {st : TokState} {tIn tOut : TokVar} (val : Int)
    (hInv : FrontierInv st (lookupTok st.tenv tIn)) :
    let st' := consumeAndWrite st tIn tOut val
    FrontierInv st' (lookupTok st'.tenv tOut) ∧
    (lookupTok st'.tenv tOut).tr = (lookupTok st.tenv tIn).tr ++ [val] ∧
    st'.used.length = st.used.length + 1 := by
  dsimp only [consumeAndWrite]
  have hNotMem : (lookupTok st.tenv tIn).ver ∉ st.used := by
    intro hMem; have hlt := hInv.used_lt_ver _ hMem; omega
  refine ⟨⟨by simp [hInv.ok_true, hNotMem], by simp [lookupTok_setTok_self], ?_,
    List.nodup_cons.2 ⟨hNotMem, hInv.used_nodup⟩⟩, by simp [lookupTok_setTok_self], by simp⟩
  intro u hu; simp only [List.mem_cons] at hu; rw [lookupTok_setTok_self]
  rcases hu with rfl | hmem
  · exact hInv.ver_lt_fresh
  · exact Nat.lt_trans (hInv.used_lt_ver u hmem) hInv.ver_lt_fresh
mutual
inductive WellThreaded : TokVar → TokVar → TokStmt → Prop where
  | noop (tIn tOut : TokVar) : WellThreaded tIn tOut (.noop tIn tOut)
  | assign (x : Var) (e : Expr) (tIn tOut : TokVar) : WellThreaded tIn tOut (.assign x e tIn tOut)
  | writeStdout (e : Expr) (tIn tOut : TokVar) : WellThreaded tIn tOut (.writeStdout e tIn tOut)
  | seq {tIn tMid tOut : TokVar} {s1 s2 : TokStmt} :
      WellThreaded tIn tMid s1 → WellThreaded tMid tOut s2 → WellThreaded tIn tOut (.seq s1 s2)
  | ite {tIn t1 t2 tJoin : TokVar} {c : Expr} {b1 b2 : TokStmt} :
      WellThreaded tIn t1 b1 → WellThreaded tIn t2 b2 → WellThreaded tIn tJoin (.ite c t1 t2 tJoin b1 b2)
  | matchStmt {tIn tJoin : TokVar} {sc : Expr} {arms : TokArms} :
      WellThreadedArms tIn arms → WellThreaded tIn tJoin (.matchStmt sc tJoin arms)
  | loop {tEntry tHdr tBodyOut tExit : TokVar} {c : Expr} {body : TokStmt} :
      WellThreaded tHdr tBodyOut body → WellThreaded tEntry tExit (.loop tEntry tHdr tBodyOut tExit c body)
inductive WellThreadedArms : TokVar → TokArms → Prop where
  | defaultArm {tIn tOut : TokVar} {body : TokStmt} :
      WellThreaded tIn tOut body → WellThreadedArms tIn (.defaultArm tOut body)
  | arm {tIn tOut : TokVar} {tag : Nat} {body : TokStmt} {rest : TokArms} :
      WellThreaded tIn tOut body → WellThreadedArms tIn rest →
      WellThreadedArms tIn (.arm tag tOut body rest)
end
abbrev LoopLinearInv (sl : TokLoopStep) : Prop :=
  ∀ tE tH tB tX c b st, WellThreaded tH tB b → FrontierInv st (lookupTok st.tenv tE) →
    FrontierInv (sl tE tH tB tX c b st) (lookupTok (sl tE tH tB tX c b st).tenv tX)
mutual
theorem wellThreaded_aux_linear_sound {sl : TokLoopStep} (hL : LoopLinearInv sl) :
    ∀ {tIn tOut : TokVar} {ts : TokStmt}, WellThreaded tIn tOut ts → ∀ st,
      FrontierInv st (lookupTok st.tenv tIn) →
      FrontierInv (evalTokStmtAux sl ts st) (lookupTok (evalTokStmtAux sl ts st).tenv tOut)
  | _, _, _, .noop _ _, _, h => by simpa [evalTokStmtAux, lookupTok_setTok_self] using h.withEnv
  | _, _, _, .assign _ _ _ _, _, h => by simpa [evalTokStmtAux, lookupTok_setTok_self] using h.withEnv
  | _, _, _, .writeStdout e _ _, st, h => (consumeAndWrite_frontier (evalExpr st.env e) h).1
  | _, _, _, .seq h1 h2, st, h =>
      wellThreaded_aux_linear_sound hL h2 _ (wellThreaded_aux_linear_sound hL h1 st h)
  | _, _, _, .ite hT hE, st, h => by
      simp only [evalTokStmtAux]; split
      · simpa [lookupTok_setTok_self] using (wellThreaded_aux_linear_sound hL hT st h).withEnv
      · simpa [lookupTok_setTok_self] using (wellThreaded_aux_linear_sound hL hE st h).withEnv
  | _, _, _, .matchStmt hA, st, h => wellThreadedArms_aux_linear_sound hL (evalExpr st.env _) _ hA st h
  | _, _, _, .loop hB, st, h => hL _ _ _ _ _ _ st hB h
theorem wellThreadedArms_aux_linear_sound {sl : TokLoopStep} (hL : LoopLinearInv sl)
    (v : Int) (tJoin : TokVar) :
    ∀ {tIn : TokVar} {arms : TokArms}, WellThreadedArms tIn arms → ∀ st,
      FrontierInv st (lookupTok st.tenv tIn) →
      FrontierInv (evalTokArmsAux sl v tJoin arms st)
        (lookupTok (evalTokArmsAux sl v tJoin arms st).tenv tJoin)
  | _, _, .defaultArm hB, st, h => by
      simpa [evalTokArmsAux, lookupTok_setTok_self] using (wellThreaded_aux_linear_sound hL hB st h).withEnv
  | _, _, .arm hB hR, st, h => by
      simp only [evalTokArmsAux]; split
      · simpa [lookupTok_setTok_self] using (wellThreaded_aux_linear_sound hL hB st h).withEnv
      · exact wellThreadedArms_aux_linear_sound hL v tJoin hR st h
end
theorem wellThreaded_linear_sound :
    ∀ (fuel : Nat) {tIn tOut : TokVar} {ts : TokStmt}, WellThreaded tIn tOut ts → ∀ (st : TokState),
      FrontierInv st (lookupTok st.tenv tIn) →
      FrontierInv (evalTokStmt fuel ts st) (lookupTok (evalTokStmt fuel ts st).tenv tOut)
  | 0, _, _, _, hWT, st, hInv => wellThreaded_aux_linear_sound (fun _ _ _ _ _ _ _ _ h0 => by
      simpa [lookupTok_setTok_self] using h0.withEnv) hWT st hInv
  | f + 1, _, _, _, hWT, st, hInv => wellThreaded_aux_linear_sound (fun tE tH tB tX c b s0 hBody h0 => by
      dsimp only; let s1 : TokState := { s0 with tenv := setTok s0.tenv tH (lookupTok s0.tenv tE) }
      have h1 : FrontierInv s1 (lookupTok s1.tenv tH) := by simpa [s1, lookupTok_setTok_self] using h0.withEnv
      split
      · let s2 := evalTokStmt f b s1
        let s3 : TokState := { s2 with tenv := setTok s2.tenv tH (lookupTok s2.tenv tB) }
        have h3 : FrontierInv s3 (lookupTok s3.tenv tH) := by
          simpa [s3, s2, lookupTok_setTok_self] using (wellThreaded_linear_sound f hBody s1 h1).withEnv
        exact wellThreaded_linear_sound f (.loop hBody) s3 h3
      · simpa [s1, lookupTok_setTok_self] using h1.withEnv) hWT st hInv
mutual
def lowerStmt (tIn nv : TokVar) : Stmt → TokStmt × TokVar × TokVar
  | .noop => (.noop tIn tIn, tIn, nv) | .assign x e => (.assign x e tIn tIn, tIn, nv)
  | .writeStdout e => (.writeStdout e tIn nv, nv, nv + 1)
  | .seq s1 s2 => let (ts1, t1, nv1) := lowerStmt tIn nv s1; let (ts2, t2, nv2) := lowerStmt t1 nv1 s2
      (.seq ts1 ts2, t2, nv2)
  | .ite cond b1 b2 => let (tb1, t1, nv1) := lowerStmt tIn nv b1; let (tb2, t2, nv2) := lowerStmt tIn nv1 b2
      (.ite cond t1 t2 nv2 tb1 tb2, nv2, nv2 + 1)
  | .matchStmt sc arms => let (lA, nv1) := lowerArms tIn nv arms; (.matchStmt sc nv1 lA, nv1, nv1 + 1)
  | .loop cond body => let (lB, tB, nv1) := lowerStmt nv (nv + 1) body
      (.loop tIn nv tB nv1 cond lB, nv1, nv1 + 1)
def lowerArms (tIn nv : TokVar) : MatchArms → TokArms × TokVar
  | .defaultArm b => let (lB, tA, nv1) := lowerStmt tIn nv b; (.defaultArm tA lB, nv1)
  | .arm tag b r => let (lB, tA, nv1) := lowerStmt tIn nv b; let (lR, nv2) := lowerArms tIn nv1 r
      (.arm tag tA lB lR, nv2)
end
/-! ## 4. Master Soundness: Well-Threadedness & Exact Trace-Order Preservation -/
mutual
theorem lowerStmt_wellThreaded (tIn nv : TokVar) :
    ∀ s : Stmt, WellThreaded tIn (lowerStmt tIn nv s).2.1 (lowerStmt tIn nv s).1
  | .noop => .noop tIn tIn | .assign x e => .assign x e tIn tIn | .writeStdout e => .writeStdout e tIn nv
  | .seq s1 s2 => .seq (lowerStmt_wellThreaded tIn nv s1) (lowerStmt_wellThreaded _ _ s2)
  | .ite _ b1 b2 => .ite (lowerStmt_wellThreaded tIn nv b1) (lowerStmt_wellThreaded tIn _ b2)
  | .matchStmt _ arms => .matchStmt (lowerArms_wellThreaded tIn nv arms)
  | .loop _ body => .loop (lowerStmt_wellThreaded nv (nv + 1) body)
theorem lowerArms_wellThreaded (tIn nv : TokVar) :
    ∀ arms : MatchArms, WellThreadedArms tIn (lowerArms tIn nv arms).1
  | .defaultArm b => .defaultArm (lowerStmt_wellThreaded tIn nv b)
  | .arm _ b r => .arm (lowerStmt_wellThreaded tIn nv b) (lowerArms_wellThreaded tIn _ r)
end
def MatchResult (st st' : TokState) (tIn tOut : TokVar) (src : Env × Trace) : Prop :=
  st'.env = src.1 ∧ (lookupTok st'.tenv tOut).tr = src.2 ∧ FrontierInv st' (lookupTok st'.tenv tOut) ∧
  st'.used.length + (lookupTok st.tenv tIn).tr.length = st.used.length + (lookupTok st'.tenv tOut).tr.length
abbrev LoopSoundInv (sS : SrcLoopStep) (sT : TokLoopStep) : Prop :=
  ∀ tIn nv c b st, FrontierInv st (lookupTok st.tenv tIn) → let lb := lowerStmt nv (nv + 1) b
    MatchResult st (sT tIn nv lb.2.1 lb.2.2 c lb.1 st) tIn lb.2.2 (sS c b st.env (lookupTok st.tenv tIn).tr)
mutual
theorem lowerStmtAux_sound {sS : SrcLoopStep} {sT : TokLoopStep} (hL : LoopSoundInv sS sT) :
    ∀ (s : Stmt) (tIn nv : TokVar) (st : TokState), FrontierInv st (lookupTok st.tenv tIn) →
      let res := lowerStmt tIn nv s
      MatchResult st (evalTokStmtAux sT res.1 st) tIn res.2.1
        (evalStmtAux sS s st.env (lookupTok st.tenv tIn).tr)
  | .noop, _, _, _, h => by
      simpa [MatchResult, lowerStmt, evalTokStmtAux, evalStmtAux, lookupTok_setTok_self] using h.withEnv
  | .assign _ _, _, _, _, h => by
      simpa [MatchResult, lowerStmt, evalTokStmtAux, evalStmtAux, lookupTok_setTok_self] using h.withEnv
  | .writeStdout e, _, _, st, h => by
      rcases consumeAndWrite_frontier (evalExpr st.env e) h with ⟨hF, hTr, hLen⟩
      refine ⟨rfl, by simpa [lowerStmt, evalTokStmtAux, evalStmtAux] using hTr,
        by simpa [lowerStmt, evalTokStmtAux] using hF, ?_⟩
      simp only [lowerStmt, evalTokStmtAux]; rw [hTr, hLen, List.length_append]; simp; omega
  | .seq s1 s2, tIn, nv, st, h => by
      have h1 := lowerStmtAux_sound hL s1 tIn nv st h
      rcases h1eq : lowerStmt tIn nv s1 with ⟨ts1, t1, nv1⟩
      rw [h1eq] at h1; dsimp only [MatchResult] at h1; rcases h1 with ⟨hE1, hT1, hF1, hL1⟩
      have h2 := lowerStmtAux_sound hL s2 t1 nv1 (evalTokStmtAux sT ts1 st) hF1
      rcases h2eq : lowerStmt t1 nv1 s2 with ⟨ts2, t2, nv2⟩
      rw [h2eq] at h2; dsimp only [MatchResult] at h2; rcases h2 with ⟨hE2, hT2, hF2, hL2⟩
      simp only [MatchResult, lowerStmt, h1eq, h2eq, evalTokStmtAux, evalStmtAux]
      rw [hE1, hT1] at hE2 hT2; exact ⟨hE2, hT2, hF2, by omega⟩
  | .ite _ b1 b2, tIn, nv, st, h => by
      simp only [MatchResult, lowerStmt, evalTokStmtAux, evalStmtAux]; split
      · rcases lowerStmtAux_sound hL b1 tIn nv st h with ⟨hE, hT, hF, hLen⟩
        simpa [lookupTok_setTok_self] using ⟨hE, hT, hF.withEnv, hLen⟩
      · rcases lowerStmtAux_sound hL b2 tIn (lowerStmt tIn nv b1).2.2 st h with ⟨hE, hT, hF, hLen⟩
        simpa [lookupTok_setTok_self] using ⟨hE, hT, hF.withEnv, hLen⟩
  | .matchStmt sc arms, tIn, nv, st, h =>
      lowerArmsAux_sound hL (evalExpr st.env sc) (lowerArms tIn nv arms).2 arms tIn nv st h
  | .loop c body, tIn, nv, st, h => hL tIn nv c body st h
theorem lowerArmsAux_sound {sS : SrcLoopStep} {sT : TokLoopStep} (hL : LoopSoundInv sS sT)
    (v : Int) (tJoin : TokVar) :
    ∀ (arms : MatchArms) (tIn nv : TokVar) (st : TokState), FrontierInv st (lookupTok st.tenv tIn) →
      MatchResult st (evalTokArmsAux sT v tJoin (lowerArms tIn nv arms).1 st) tIn tJoin
        (evalArmsAux sS v arms st.env (lookupTok st.tenv tIn).tr)
  | .defaultArm b, tIn, nv, st, h => by
      simp only [MatchResult, lowerArms, evalTokArmsAux, evalArmsAux]
      rcases lowerStmtAux_sound hL b tIn nv st h with ⟨hE, hT, hF, hLen⟩
      simpa [lookupTok_setTok_self] using ⟨hE, hT, hF.withEnv, hLen⟩
  | .arm _ b r, tIn, nv, st, h => by
      simp only [MatchResult, lowerArms, evalTokArmsAux, evalArmsAux]; split
      · rcases lowerStmtAux_sound hL b tIn nv st h with ⟨hE, hT, hF, hLen⟩
        simpa [lookupTok_setTok_self] using ⟨hE, hT, hF.withEnv, hLen⟩
      · exact lowerArmsAux_sound hL v tJoin r tIn (lowerStmt tIn nv b).2.2 st h
end
theorem lowerStmt_trace_order_sound :
    ∀ (fuel : Nat) (s : Stmt) (tIn nv : TokVar) (st : TokState),
      FrontierInv st (lookupTok st.tenv tIn) → let res := lowerStmt tIn nv s
      MatchResult st (evalTokStmt fuel res.1 st) tIn res.2.1
        (evalStmt fuel s st.env (lookupTok st.tenv tIn).tr)
  | 0, s, tIn, nv, st, hInv => lowerStmtAux_sound (fun _ _ _ _ _ h0 => by
      simpa [MatchResult, lookupTok_setTok_self] using h0.withEnv) s tIn nv st hInv
  | f + 1, s, tIn, nv, st, hInv => lowerStmtAux_sound (fun t0 n0 c b s0 h0 => by
      dsimp only [MatchResult]; rcases hlb : lowerStmt n0 (n0 + 1) b with ⟨lb, tB, nv1⟩
      let s1 : TokState := { s0 with tenv := setTok s0.tenv n0 (lookupTok s0.tenv t0) }
      have h1 : FrontierInv s1 (lookupTok s1.tenv n0) := by simpa [s1, lookupTok_setTok_self] using h0.withEnv
      have hTr1 : (lookupTok s1.tenv n0).tr = (lookupTok s0.tenv t0).tr := by simp [s1, lookupTok_setTok_self]
      by_cases hC : (evalExpr s0.env c != 0) = true
      · simp only [hC, ↓reduceIte]
        have hBody := lowerStmt_trace_order_sound f b n0 (n0 + 1) s1 h1
        rw [hlb] at hBody; dsimp only [MatchResult] at hBody; rcases hBody with ⟨hEB, hTB, hFB, hLB⟩
        let s2 := evalTokStmt f lb s1
        let s3 : TokState := { s2 with tenv := setTok s2.tenv n0 (lookupTok s2.tenv tB) }
        have h3 : FrontierInv s3 (lookupTok s3.tenv n0) := by
          simpa [s3, s2, lookupTok_setTok_self] using hFB.withEnv
        have hLoop := lowerStmt_trace_order_sound f (.loop c b) n0 n0 s3 h3
        simp only [lowerStmt, hlb, MatchResult] at hLoop; rcases hLoop with ⟨hEL, hTL, hFL, hLL⟩
        have hE3 : s3.env = (evalStmt f b s0.env (lookupTok s0.tenv t0).tr).1 := by
          simpa [s3, s2, s1, hTr1] using hEB
        have hT3 : (lookupTok s3.tenv n0).tr = (evalStmt f b s0.env (lookupTok s0.tenv t0).tr).2 := by
          simpa [s3, s2, s1, lookupTok_setTok_self, hTr1] using hTB
        rw [hE3, hT3] at hEL hTL; refine ⟨hEL, hTL, hFL, ?_⟩
        have hLen3 : (lookupTok s3.tenv n0).tr.length = (lookupTok s2.tenv tB).tr.length := by
          simp [s3, lookupTok_setTok_self]
        dsimp only [s3, s2, s1] at hLB hLL hLen3 ⊢; rw [hTr1] at hLB; omega
      · simpa [hC, lookupTok_setTok_self] using h0.withEnv) s tIn nv st hInv
theorem zed024_program_sound (fuel : Nat) (s : Stmt) (env : Env) :
    let lowered := lowerStmt 0 1 s; let st' := evalTokStmt fuel lowered.1 (initTokState env 0 [])
    let src := evalStmt fuel s env []
    st'.env = src.1 ∧ (lookupTok st'.tenv lowered.2.1).tr = src.2 ∧
    st'.ok = true ∧ st'.used.Nodup ∧ st'.used.length = src.2.length := by
  rcases lowerStmt_trace_order_sound fuel s 0 1 (initTokState env 0 [])
    (initTokState_frontier env 0 []) with ⟨hEnv, hTr, hF, hLen⟩
  refine ⟨hEnv, hTr, hF.ok_true, hF.used_nodup, ?_⟩
  simp only [initTokState, lookupTok, beq_self_eq_true, ↓reduceIte, List.length_nil] at hLen hTr ⊢
  rw [← hTr]; omega
/-! ## 5. Executable Counterexample Refutations (CE1–CE6) & Positive Witnesses -/
private abbrev v0 : Expr := .var 0
private abbrev inc0 : Stmt := .assign 0 (.add v0 (.lit 1))
private abbrev inc0T (t : TokVar) : TokStmt := .assign 0 (.add v0 (.lit 1)) t t
theorem ce1_dropped_if_phi :
    let src : Stmt := .loop (.lt v0 (.lit 2))
      (.seq (.ite (.eq v0 (.lit 0)) (.writeStdout (.lit 10)) .noop) (.seq (.writeStdout (.lit 20)) inc0))
    let buggy : TokStmt := .loop 0 1 4 5 (.lt v0 (.lit 2))
      (.seq (.ite (.eq v0 (.lit 0)) 2 1 3 (.writeStdout (.lit 10) 1 2) (.noop 1 1))
        (.seq (.writeStdout (.lit 20) 1 4) (inc0T 4)))
    let stB := evalTokStmt 4 buggy (initTokState [] 0 [])
    (lookupTok stB.tenv 5).tr ≠ (evalStmt 4 src [] []).2 ∧ stB.ok = false := by decide
theorem ce2_dropped_match_phi :
    let src : Stmt := .loop (.lt v0 (.lit 2))
      (.seq (.matchStmt v0 (.arm 0 (.writeStdout (.lit 77)) (.defaultArm .noop)))
        (.seq (.writeStdout (.lit 88)) inc0))
    let buggy : TokStmt := .loop 0 1 4 5 (.lt v0 (.lit 2))
      (.seq (.matchStmt v0 3 (.arm 0 2 (.writeStdout (.lit 77) 1 2) (.defaultArm 1 (.noop 1 1))))
        (.seq (.writeStdout (.lit 88) 1 4) (inc0T 4)))
    let stB := evalTokStmt 4 buggy (initTokState [] 0 [])
    (lookupTok stB.tenv 5).tr ≠ (evalStmt 4 src [] []).2 ∧ stB.ok = false := by decide
theorem ce3_broken_loop_backedge :
    let src : Stmt := .loop (.lt v0 (.lit 2)) (.seq (.writeStdout (.add v0 (.lit 1))) inc0)
    let buggy : TokStmt := .loop 0 1 0 3 (.lt v0 (.lit 2))
      (.seq (.writeStdout (.add v0 (.lit 1)) 1 2) (inc0T 2))
    let stB := evalTokStmt 4 buggy (initTokState [] 0 [])
    (lookupTok stB.tenv 3).tr ≠ (evalStmt 4 src [] []).2 ∧ stB.ok = false := by decide
theorem ce4_stale_seq_token :
    let src : Stmt := .seq (.writeStdout (.lit 1)) (.writeStdout (.lit 2))
    let buggy : TokStmt := .seq (.writeStdout (.lit 1) 0 1) (.writeStdout (.lit 2) 0 2)
    let stB := evalTokStmt 2 buggy (initTokState [] 0 [])
    (lookupTok stB.tenv 2).tr ≠ (evalStmt 2 src [] []).2 ∧ stB.ok = false := by decide
theorem ce5_wrong_loop_exit_token :
    let src : Stmt := .seq (.loop (.lt v0 (.lit 2)) (.seq (.writeStdout (.lit 5)) inc0))
      (.writeStdout (.lit 9))
    let buggy : TokStmt := .seq (.loop 0 1 2 3 (.lt v0 (.lit 2))
      (.seq (.writeStdout (.lit 5) 1 2) (inc0T 2))) (.writeStdout (.lit 9) 0 4)
    let stB := evalTokStmt 4 buggy (initTokState [] 0 [])
    (lookupTok stB.tenv 4).tr ≠ (evalStmt 4 src [] []).2 ∧ stB.ok = false := by decide
theorem ce6_reordered_writes_break_trace_order :
    let src : Stmt := .seq (.writeStdout (.lit 10)) (.writeStdout (.lit 20))
    let swapped : TokStmt := .seq (.writeStdout (.lit 20) 0 1) (.writeStdout (.lit 10) 1 2)
    let stS := evalTokStmt 2 swapped (initTokState [] 0 [])
    stS.ok = true ∧ (lookupTok stS.tenv 2).tr ≠ (evalStmt 2 src [] []).2 := by decide
theorem witness1_loop_match_if_nested :
    let prog : Stmt := .seq (.loop (.lt v0 (.lit 4)) (.seq (.matchStmt (.modNat v0 3)
      (.arm 0 (.seq (.writeStdout (.lit 100)) (.writeStdout (.lit 101)))
      (.arm 1 (.ite (.eq v0 (.lit 1)) (.writeStdout (.lit 200)) .noop)
      (.defaultArm (.ite (.lt v0 (.lit 3)) (.writeStdout (.lit 300)) .noop))))) inc0))
      (.writeStdout (.lit 999))
    let lo := lowerStmt 0 1 prog; let s' := evalTokStmt 6 lo.1 (initTokState [] 0 [])
    (lookupTok s'.tenv lo.2.1).tr = [100, 101, 200, 300, 100, 101, 999] ∧
    (lookupTok s'.tenv lo.2.1).tr = (evalStmt 6 prog [] []).2 ∧ s'.ok = true ∧ s'.used.length = 7 := by decide
theorem witness2_double_nested_loop :
    let inner : Stmt := .seq (.matchStmt (.var 1)
      (.arm 0 (.ite (.eq v0 (.lit 0)) (.writeStdout (.lit 11)) (.writeStdout (.lit 21)))
      (.defaultArm (.writeStdout (.add v0 (.var 1)))))) (.assign 1 (.add (.var 1) (.lit 1)))
    let prog : Stmt := .loop (.lt v0 (.lit 2))
      (.seq (.assign 1 (.lit 0)) (.seq (.loop (.lt (.var 1) (.lit 2)) inner) inc0))
    let lo := lowerStmt 0 1 prog; let s' := evalTokStmt 5 lo.1 (initTokState [] 0 [])
    (lookupTok s'.tenv lo.2.1).tr = [11, 1, 21, 2] ∧
    (lookupTok s'.tenv lo.2.1).tr = (evalStmt 5 prog [] []).2 ∧ s'.ok = true ∧ s'.used.length = 4 := by decide
/-! ## 6. Zero-Trust Kernel Axiom Audit (`#guard_msgs in #print axioms`) -/
/-- info: 'Zed024.evalStmt_trace_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms evalStmt_trace_append
/-- info: 'Zed024.wellThreaded_linear_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wellThreaded_linear_sound
/-- info: 'Zed024.lowerStmt_wellThreaded' does not depend on any axioms -/
#guard_msgs in #print axioms lowerStmt_wellThreaded
/-- info: 'Zed024.zed024_program_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zed024_program_sound
end Zed024
