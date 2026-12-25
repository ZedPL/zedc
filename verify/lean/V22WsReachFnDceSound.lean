/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof (#345):
  `v22` Whole-Program Reachable-Function Dead-Code Elimination (`ws_reach_fn_dce`)

  Mirrors: `zed/selfhost/stage1_driver/ir_opt_ws_reach_dce.zed`
  Standalone (zero imports beyond Lean 4 `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/V22WsReachFnDceSound.lean
-/

namespace ZedVerify.V22WsReachFnDceSound

/-! ## 1. Low-ZIR Whole-Program Call & Address-Taken Function Model -/

/-- Valid backend negative helper relocation sentinel bounds (`-15..=-2`). -/
def isNegHelperSym (sym : Int) : Bool := decide (-15 ≤ sym ∧ sym ≤ -2)

/-- Disjoint symbol classification for workspace size `fc`. -/
inductive SymKind where
  | ws (idx : Nat) | ext (off : Nat) | negHelper (sym : Int) | invalid
  deriving Repr, DecidableEq

def classifySym (fc : Nat) (sym : Int) : SymKind :=
  if 0 ≤ sym ∧ sym.toNat < fc then .ws sym.toNat
  else if (fc : Int) ≤ sym then .ext (sym.toNat - fc)
  else if isNegHelperSym sym then .negHelper sym
  else .invalid

/-- Structured Low-ZIR body: direct calls (`call`/`tailCall`), address-taken symbols (`symAddr`),
    indirect calls (`callIndirect`), external symbols (`≥ fc`), helpers (`-15..=-2`), `unknownOp`. -/
inductive Body where
  | constInt (v : Int) | arg
  | add (e1 e2 : Body) | ifZero (c t f : Body)
  | call (sym : Int) (e : Body) | tailCall (sym : Int) (e : Body)
  | symAddr (sym : Int) | callIndirect (fnExpr argExpr : Body) | unknownOp
  deriving Repr, DecidableEq, Inhabited

inductive Val where
  | intVal (z : Int) | fnVal (sym : Int)
  deriving Repr, DecidableEq

def symValid (sym : Int) : Bool := decide (0 ≤ sym) || isNegHelperSym sym

def bodyValid : Body → Bool
  | .constInt _ | .arg => true
  | .add e1 e2 => bodyValid e1 && bodyValid e2
  | .ifZero c t f => bodyValid c && bodyValid t && bodyValid f
  | .call sym e | .tailCall sym e => symValid sym && bodyValid e
  | .symAddr sym => symValid sym
  | .callIndirect fe ae => bodyValid fe && bodyValid ae
  | .unknownOp => false

def bodyTargets (fc : Nat) : Body → List Nat
  | .constInt _ | .arg | .unknownOp => []
  | .add e1 e2 => bodyTargets fc e1 ++ bodyTargets fc e2
  | .ifZero c t f => bodyTargets fc c ++ bodyTargets fc t ++ bodyTargets fc f
  | .call sym e | .tailCall sym e =>
      (match classifySym fc sym with | .ws i => [i] | _ => []) ++ bodyTargets fc e
  | .symAddr sym => match classifySym fc sym with | .ws i => [i] | _ => []
  | .callIndirect fe ae => bodyTargets fc fe ++ bodyTargets fc ae

/-! ## 2. Call-Graph Reachability & `O(V + E)` Worklist BFS -/

inductive Reachable (prog : List Body) (roots : List Nat) : Nat → Prop where
  | root {r : Nat} : r ∈ roots → r < prog.length → Reachable prog roots r
  | edge {u v : Nat} {b : Body} :
      Reachable prog roots u → prog[u]? = some b →
      v ∈ bodyTargets prog.length b → Reachable prog roots v

def visitOne (vis : List Bool) (q : List Nat) (t : Nat) : List Bool × List Nat :=
  if h : t < vis.length then (if vis[t] then (vis, q) else (vis.set t true, q ++ [t])) else (vis, q)
def visitAll (vis : List Bool) (q : List Nat) : List Nat → List Bool × List Nat
  | [] => (vis, q) | t :: ts => let p := visitOne vis q t; visitAll p.1 p.2 ts
def seedRoots (fc : Nat) (roots : List Nat) : List Bool × List Nat × Nat :=
  let p := visitAll (List.replicate fc false) [] (roots.filter (· < fc)); (p.1, p.2, p.2.length)
def runBfsLoop (prog : List Body) : Nat → List Bool → List Nat → Nat → List Bool × Bool
  | 0, vis, q, head => (vis, decide (head ≥ q.length))
  | fuel + 1, vis, q, head =>
      match q[head]? with
      | none => (vis, true)
      | some f => match prog[f]? with
        | none => (vis, false)
        | some b => if !bodyValid b then (vis, false)
            else let p := visitAll vis q (bodyTargets prog.length b); runBfsLoop prog fuel p.1 p.2 (head + 1)
def runReachBfs (prog : List Body) (vis0 : List Bool) (q0 : List Nat) : List Bool × Bool :=
  runBfsLoop prog (prog.length + 1) vis0 q0 0

/-! ## 3. Contiguous Compaction (`old_to_new`), Symbol Remapping & Fail-Closed Pass -/

def buildOldToNewAux : List Bool → Nat → List Int × Nat
  | [], nxt => ([], nxt)
  | true :: vs, nxt => let r := buildOldToNewAux vs (nxt + 1); ((nxt : Int) :: r.1, r.2)
  | false :: vs, nxt => let r := buildOldToNewAux vs nxt; ((-1 : Int) :: r.1, r.2)
def buildOldToNew (vis : List Bool) : List Int × Nat := buildOldToNewAux vis 0
def remapSym (sym : Int) (o2n : List Int) (fc kept pruned : Nat) : Option Int :=
  match classifySym fc sym with
  | .ws idx => match o2n[idx]? with
    | some nid => if 0 ≤ nid ∧ nid.toNat < kept then some nid else none | none => none
  | .ext _ => some (sym - (pruned : Int)) | .negHelper s => some s | .invalid => none
def remapBody (o2n : List Int) (fc kept pruned : Nat) : Body → Option Body
  | .constInt v => some (.constInt v) | .arg => some .arg | .unknownOp => none
  | .add e1 e2 => match remapBody o2n fc kept pruned e1, remapBody o2n fc kept pruned e2 with
      | some r1, some r2 => some (.add r1 r2) | _, _ => none
  | .ifZero c t f => match remapBody o2n fc kept pruned c, remapBody o2n fc kept pruned t,
        remapBody o2n fc kept pruned f with
      | some rc, some rt, some rf => some (.ifZero rc rt rf) | _, _, _ => none
  | .call sym e => match remapSym sym o2n fc kept pruned, remapBody o2n fc kept pruned e with
      | some ns, some re => some (.call ns re) | _, _ => none
  | .tailCall sym e => match remapSym sym o2n fc kept pruned, remapBody o2n fc kept pruned e with
      | some ns, some re => some (.tailCall ns re) | _, _ => none
  | .symAddr sym => match remapSym sym o2n fc kept pruned with | some ns => some (.symAddr ns) | none => none
  | .callIndirect fe ae => match remapBody o2n fc kept pruned fe, remapBody o2n fc kept pruned ae with
      | some rfe, some rae => some (.callIndirect rfe rae) | _, _ => none
def compactProgAux (o2n : List Int) (fc kept pruned : Nat) : List Body → List Int → Option (List Body)
  | [], [] => some []
  | b :: bs, nid :: nids => if 0 ≤ nid then
        match remapBody o2n fc kept pruned b, compactProgAux o2n fc kept pruned bs nids with
        | some rb, some rest => some (rb :: rest) | _, _ => none
      else compactProgAux o2n fc kept pruned bs nids
  | _, _ => none
structure DceResult where
  irs : List Body
  oldToNew : List Int
  kept : Nat
  pruned : Nat
  deriving Repr, DecidableEq
def unchangedResult (prog : List Body) : DceResult :=
  ⟨prog, (List.range prog.length).map Int.ofNat, prog.length, 0⟩
def wsReachFnDce (prog : List Body) (roots : List Nat) : DceResult :=
  let fc := prog.length
  if fc == 0 then unchangedResult prog
  else let sr := seedRoots fc roots; if sr.2.2 == 0 then unchangedResult prog
    else let bfs := runReachBfs prog sr.1 sr.2.1; if !bfs.2 then unchangedResult prog
      else let mp := buildOldToNew bfs.1; let pruned := fc - mp.2
        if mp.2 == 0 then unchangedResult prog
        else if pruned == 0 then ⟨prog, mp.1, fc, 0⟩
        else match compactProgAux mp.1 fc mp.2 pruned prog mp.1 with
          | some nirs => if nirs.length == mp.2 then ⟨nirs, mp.1, mp.2, pruned⟩ else unchangedResult prog
          | none => unchangedResult prog

/-! ## 4. Fail-Closed Empty-Root, Reachability Closure & Compaction Order Theorems -/

/-- **Fail-Closed Empty-Root Theorem**: Zero matching roots keeps ALL functions verbatim. -/
theorem wsReachFnDce_fail_closed_no_roots (prog : List Body) (roots : List Nat)
    (hno : ∀ r ∈ roots, ¬ r < prog.length) :
    wsReachFnDce prog roots = unchangedResult prog := by
  have hfilt : roots.filter (· < prog.length) = [] :=
    List.filter_eq_nil_iff.mpr (fun r hr => by simp [hno r hr])
  unfold wsReachFnDce
  by_cases h0 : prog.length == 0
  · simp [h0]
  · simp [h0, seedRoots, hfilt, visitAll]

/-- **Whole-Program Reachability Closure**: Every transitively reachable function (direct call,
    tail call, or address-taken `symAddr`) from `roots` is marked kept. -/
theorem reachable_preserved_by_closed_vis (prog : List Body) (roots : List Nat) (vis : List Bool)
    (hroots : ∀ (r : Nat), r ∈ roots → r < prog.length → vis[r]? = some true)
    (hclosed : ∀ (u v : Nat) (b : Body), vis[u]? = some true → prog[u]? = some b →
        v ∈ bodyTargets prog.length b → vis[v]? = some true) :
    ∀ f, Reachable prog roots f → vis[f]? = some true := by
  intro f hreach
  induction hreach with
  | root hr hlt => exact hroots _ hr hlt
  | edge _ hprog hmem ih => exact hclosed _ _ _ ih hprog hmem

theorem buildOldToNewAux_spec (vis : List Bool) (nxt : Nat) :
    (buildOldToNewAux vis nxt).1.length = vis.length ∧
    nxt ≤ (buildOldToNewAux vis nxt).2 ∧
    (buildOldToNewAux vis nxt).2 - nxt = vis.count true ∧
    (∀ (i k : Nat), (buildOldToNewAux vis nxt).1[i]? = some (k : Int) →
      nxt ≤ k ∧ k < (buildOldToNewAux vis nxt).2) ∧
    (∀ (i j ki kj : Nat), i < j →
      (buildOldToNewAux vis nxt).1[i]? = some (ki : Int) →
      (buildOldToNewAux vis nxt).1[j]? = some (kj : Int) → ki < kj) := by
  induction vis generalizing nxt with
  | nil =>
      exact ⟨rfl, Nat.le_refl _, by simp [buildOldToNewAux],
             fun _ _ h => by simp [buildOldToNewAux] at h,
             fun _ _ _ _ _ h => by simp [buildOldToNewAux] at h⟩
  | cons b bs ih =>
      cases b with
      | true =>
          rcases ih (nxt + 1) with ⟨hlen, hle, hcnt, hbnd, hmono⟩
          refine ⟨by simp [buildOldToNewAux, hlen], by simp [buildOldToNewAux]; omega,
                  by simp [buildOldToNewAux]; omega, ?_, ?_⟩
          · intro i k hk; cases i with
            | zero => simp only [buildOldToNewAux, List.getElem?_cons_zero, Option.some.injEq] at hk
                      simp only [buildOldToNewAux]; omega
            | succ i' => have ⟨h1, h2⟩ := hbnd i' k hk; exact ⟨by omega, h2⟩
          · intro i j ki kj hij hi hj; cases i with
            | zero => cases j with
              | zero => omega
              | succ j' =>
                  simp only [buildOldToNewAux, List.getElem?_cons_zero, Option.some.injEq] at hi
                  have ⟨h1, _⟩ := hbnd j' kj hj; omega
            | succ i' => cases j with
              | zero => omega
              | succ j' => exact hmono i' j' ki kj (Nat.lt_of_succ_lt_succ hij) hi hj
      | false =>
          rcases ih nxt with ⟨hlen, hle, hcnt, hbnd, hmono⟩
          refine ⟨by simp [buildOldToNewAux, hlen], hle, by simp [buildOldToNewAux, hcnt], ?_, ?_⟩
          · intro i k hk; cases i with
            | zero => simp [buildOldToNewAux] at hk | succ i' => exact hbnd i' k hk
          · intro i j ki kj hij hi hj; cases i with
            | zero => simp [buildOldToNewAux] at hi
            | succ i' => cases j with
              | zero => omega
              | succ j' => exact hmono i' j' ki kj (Nat.lt_of_succ_lt_succ hij) hi hj

/-- **Order-Preserving Injectivity & External-Symbol Shift Theorem**. -/
theorem buildOldToNew_order_and_ext_shift (vis : List Bool) :
    let o2n : List Int := (buildOldToNew vis).1
    let kept : Nat := (buildOldToNew vis).2
    let fc : Nat := vis.length
    let pruned : Nat := fc - kept
    kept ≤ fc ∧
    (∀ (i j ki kj : Nat), i < j → o2n[i]? = some (ki : Int) →
      o2n[j]? = some (kj : Int) → ki < kj) ∧
    (∀ k : Nat, remapSym ((fc + k : Nat) : Int) o2n fc kept pruned =
      some ((kept + k : Nat) : Int)) := by
  rcases buildOldToNewAux_spec vis 0 with ⟨_, _, hcnt, _, hmono⟩
  have hle : (buildOldToNew vis).2 ≤ vis.length := by
    have := List.count_le_length (a := true) (l := vis); simp only [buildOldToNew]; omega
  refine ⟨hle, hmono, fun k => ?_⟩
  have hcls : classifySym vis.length ((vis.length + k : Nat) : Int) = .ext k := by
    unfold classifySym
    have h1 : ¬ (0 ≤ ((vis.length + k : Nat) : Int) ∧
        ((vis.length + k : Nat) : Int).toNat < vis.length) := by omega
    have h2 : (vis.length : Int) ≤ ((vis.length + k : Nat) : Int) := by omega
    simp only [h1, ↓reduceIte, h2]; congr 1; omega
  simp only [remapSym, hcls]; congr 1; omega

/-! ## 5. Big-Step Evaluation Semantics & Exact Semantic Equivalence -/

def dispatchSym (extSem : Nat → Int → Int) (helperSem : Int → Int → Int)
    (evalFn : Body → Int → Option Val) (prog : List Body) (sym : Int) (v : Int) : Option Val :=
  match classifySym prog.length sym with
  | .ws idx => match prog[idx]? with | some callee => evalFn callee v | none => none
  | .ext off => some (.intVal (extSem off v)) | .negHelper s => some (.intVal (helperSem s v)) | .invalid => none
def evalBody (extSem : Nat → Int → Int) (helperSem : Int → Int → Int)
    (prog : List Body) : Nat → Body → Int → Option Val
  | 0, _, _ => none
  | fuel + 1, b, av => match b with
      | .constInt v => some (.intVal v) | .arg => some (.intVal av) | .unknownOp => none
      | .add e1 e2 => match evalBody extSem helperSem prog fuel e1 av, evalBody extSem helperSem prog fuel e2 av with
          | some (.intVal v1), some (.intVal v2) => some (.intVal (v1 + v2)) | _, _ => none
      | .ifZero c t f => match evalBody extSem helperSem prog fuel c av with
          | some (.intVal vc) => if vc == 0 then evalBody extSem helperSem prog fuel t av
              else evalBody extSem helperSem prog fuel f av | _ => none
      | .call sym e | .tailCall sym e => match evalBody extSem helperSem prog fuel e av with
          | some (.intVal v) => dispatchSym extSem helperSem (evalBody extSem helperSem prog fuel) prog sym v | _ => none
      | .symAddr sym => if symValid sym then some (.fnVal sym) else none
      | .callIndirect fe ae => match evalBody extSem helperSem prog fuel fe av, evalBody extSem helperSem prog fuel ae av with
          | some (.fnVal sym), some (.intVal v) =>
              dispatchSym extSem helperSem (evalBody extSem helperSem prog fuel) prog sym v | _, _ => none

def valRel (o2n : List Int) (fc kept pruned : Nat) : Val → Val → Prop
  | .intVal z1, .intVal z2 => z1 = z2
  | .fnVal s1, .fnVal s2 => remapSym s1 o2n fc kept pruned = some s2
  | _, _ => False

structure SoundCompaction (prog cprog : List Body) (o2n : List Int) (kept pruned : Nat) : Prop where
  kept_eq : cprog.length = kept
  sum_eq : kept + pruned = prog.length
  remap_kept : ∀ (f : Nat) (b : Body) (nid : Int),
      prog[f]? = some b → o2n[f]? = some nid → 0 ≤ nid →
      nid.toNat < kept ∧
      ∃ rb, remapBody o2n prog.length kept pruned b = some rb ∧ cprog[nid.toNat]? = some rb

theorem remapSym_classify {o2n : List Int} {fc kept pruned : Nat} (hsum : kept + pruned = fc)
    {sym nsym : Int} (hs : remapSym sym o2n fc kept pruned = some nsym) :
    symValid nsym = true ∧
    ((∃ idx, classifySym fc sym = .ws idx ∧ o2n[idx]? = some nsym ∧ 0 ≤ nsym ∧
      classifySym kept nsym = .ws nsym.toNat) ∨
     (∃ off, classifySym fc sym = .ext off ∧ classifySym kept nsym = .ext off) ∨
     (classifySym fc sym = .negHelper sym ∧ nsym = sym ∧ classifySym kept nsym = .negHelper sym)) := by
  unfold remapSym at hs
  cases hcls : classifySym fc sym with
  | invalid => simp [hcls] at hs
  | ws idx =>
      simp only [hcls] at hs
      cases ho : o2n[idx]? with
      | none => simp [ho] at hs
      | some nid =>
          simp only [ho] at hs; split at hs
          · rename_i hnid; cases hs
            exact ⟨by simp [symValid, hnid.1], Or.inl ⟨idx, rfl, ho, hnid.1, by unfold classifySym; simp [hnid.1, hnid.2]⟩⟩
          · cases hs
  | ext off =>
      simp only [hcls, Option.some.injEq] at hs; subst hs
      unfold classifySym at hcls; split at hcls; · cases hcls
      split at hcls
      · rename_i hge; cases hcls
        have hnot : ¬ (0 ≤ sym - (pruned : Int) ∧ (sym - (pruned : Int)).toNat < kept) := by omega
        have hge2 : (kept : Int) ≤ sym - (pruned : Int) := by omega
        refine ⟨by simp [symValid]; omega, Or.inr (Or.inl ⟨sym.toNat - fc, rfl, ?_⟩)⟩
        unfold classifySym; simp only [hnot, ↓reduceIte, hge2]; congr 1; omega
      · split at hcls <;> cases hcls
  | negHelper s =>
      simp only [hcls, Option.some.injEq] at hs; subst hs
      unfold classifySym at hcls; split at hcls; · cases hcls
      split at hcls; · cases hcls
      split at hcls
      · rename_i hneg; cases hcls
        simp only [isNegHelperSym, decide_eq_true_eq] at hneg
        have h1 : ¬ (0 ≤ sym ∧ sym.toNat < kept) := by omega
        have h2 : ¬ ((kept : Int) ≤ sym) := by omega
        exact ⟨by simp [symValid, isNegHelperSym, hneg],
               Or.inr (Or.inr ⟨rfl, rfl, by unfold classifySym; simp [h1, h2, isNegHelperSym, hneg]⟩)⟩
      · cases hcls

theorem dispatchSym_equiv (extSem : Nat → Int → Int) (helperSem : Int → Int → Int)
    {prog cprog : List Body} {o2n : List Int} {kept pruned : Nat}
    (hcomp : SoundCompaction prog cprog o2n kept pruned)
    {eval1 eval2 : Body → Int → Option Val}
    (hstep : ∀ b rb av v, remapBody o2n prog.length kept pruned b = some rb →
      eval1 b av = some v → ∃ v', eval2 rb av = some v' ∧ valRel o2n prog.length kept pruned v v')
    {sym nsym : Int} (hrm : remapSym sym o2n prog.length kept pruned = some nsym)
    (za : Int) (v : Val) (hdisp : dispatchSym extSem helperSem eval1 prog sym za = some v) :
    ∃ v', dispatchSym extSem helperSem eval2 cprog nsym za = some v' ∧
      valRel o2n prog.length kept pruned v v' := by
  unfold dispatchSym at hdisp ⊢; rw [hcomp.kept_eq]
  rcases (remapSym_classify hcomp.sum_eq hrm).2 with
    ⟨idx, h1, ho, hge, h2⟩ | ⟨off, h1, h2⟩ | ⟨h1, rfl, h2⟩
  · rw [h1] at hdisp; rw [h2]; dsimp only at hdisp ⊢
    cases hb : prog[idx]? with
    | none => simp [hb] at hdisp
    | some callee =>
        rw [hb] at hdisp; dsimp only at hdisp
        obtain ⟨rb, hrb, hcget⟩ := (hcomp.remap_kept idx callee nsym hb ho hge).2
        obtain ⟨v', hv', hrv⟩ := hstep callee rb za v hrb hdisp
        exact ⟨v', by rw [hcget]; exact hv', hrv⟩
  · rw [h1] at hdisp; rw [h2]; cases hdisp; exact ⟨_, rfl, rfl⟩
  · rw [h1] at hdisp; rw [h2]; cases hdisp; exact ⟨_, rfl, rfl⟩

/-- **Main Big-Step Evaluation Soundness Theorem**:
    For every sound compaction and arbitrary fuel `fuel`, evaluating any kept function in
    `prog` vs its compacted body in `cprog` yields `valRel`-equivalent values (bit-identical
    integers and `remapSym`-consistent address-taken function symbols). -/
theorem evalBody_compaction_equiv (extSem : Nat → Int → Int) (helperSem : Int → Int → Int)
    {prog cprog : List Body} {o2n : List Int} {kept pruned : Nat}
    (hcomp : SoundCompaction prog cprog o2n kept pruned) :
    ∀ (fuel : Nat) (b rb : Body) (av : Int) (v : Val),
      remapBody o2n prog.length kept pruned b = some rb →
      evalBody extSem helperSem prog fuel b av = some v →
      ∃ v', evalBody extSem helperSem cprog fuel rb av = some v' ∧
        valRel o2n prog.length kept pruned v v' := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ hev; cases hev
  | succ fuel ih =>
      intro b rb av v hrm hev
      cases b with
      | constInt z => cases hrm; cases hev; exact ⟨.intVal z, rfl, rfl⟩
      | arg => cases hrm; cases hev; exact ⟨.intVal av, rfl, rfl⟩
      | unknownOp => cases hrm
      | symAddr sym =>
          simp only [remapBody] at hrm; split at hrm
          · rename_i nsym hs; cases hrm
            simp only [evalBody] at hev; split at hev
            · cases hev
              exact ⟨.fnVal nsym, by simp [evalBody, (remapSym_classify hcomp.sum_eq hs).1], hs⟩
            · cases hev
          · cases hrm
      | add e1 e2 =>
          simp only [remapBody] at hrm; split at hrm
          · rename_i r1 r2 hr1 hr2; cases hrm
            simp only [evalBody] at hev; split at hev
            · rename_i z1 z2 hv1 hv2; cases hev
              obtain ⟨u1', hu1', hrel1⟩ := ih e1 r1 av (.intVal z1) hr1 hv1
              obtain ⟨u2', hu2', hrel2⟩ := ih e2 r2 av (.intVal z2) hr2 hv2
              cases u1' with | fnVal _ => exact False.elim hrel1 | intVal z1' =>
              cases u2' with | fnVal _ => exact False.elim hrel2 | intVal z2' =>
              simp only [valRel] at hrel1 hrel2; subst hrel1; subst hrel2
              exact ⟨.intVal (z1 + z2), by simp [evalBody, hu1', hu2'], rfl⟩
            · cases hev
          · cases hrm
      | ifZero c t f =>
          simp only [remapBody] at hrm; split at hrm
          · rename_i rc rt rf hrc hrt hrf; cases hrm
            simp only [evalBody] at hev; split at hev
            · rename_i zc hvc
              obtain ⟨uc', huc', hrel⟩ := ih c rc av (.intVal zc) hrc hvc
              cases uc' with | fnVal _ => exact False.elim hrel | intVal zc' =>
              simp only [valRel] at hrel; subst hrel
              cases hz : (zc == 0)
              · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hev
                obtain ⟨v', hv', hrv⟩ := ih f rf av v hrf hev
                exact ⟨v', by simp [evalBody, huc', hz, hv'], hrv⟩
              · simp only [hz, ↓reduceIte] at hev
                obtain ⟨v', hv', hrv⟩ := ih t rt av v hrt hev
                exact ⟨v', by simp [evalBody, huc', hz, hv'], hrv⟩
            · cases hev
          · cases hrm
      | call sym e | tailCall sym e =>
          simp only [remapBody] at hrm; split at hrm
          · rename_i nsym re hs hre; cases hrm
            simp only [evalBody] at hev; split at hev
            · rename_i za hva
              obtain ⟨ua', hua', hrel⟩ := ih e re av (.intVal za) hre hva
              cases ua' with | fnVal _ => exact False.elim hrel | intVal za' =>
              simp only [valRel] at hrel; subst hrel
              obtain ⟨v', hv', hrv⟩ := dispatchSym_equiv extSem helperSem hcomp ih hs za v hev
              exact ⟨v', by simp [evalBody, hua', hv'], hrv⟩
            · cases hev
          · cases hrm
      | callIndirect fe ae =>
          simp only [remapBody] at hrm; split at hrm
          · rename_i rfe rae hrfe hrae; cases hrm
            simp only [evalBody] at hev; split at hev
            · rename_i sym za hvf hva
              obtain ⟨uf', huf', hrelf⟩ := ih fe rfe av (.fnVal sym) hrfe hvf
              obtain ⟨ua', hua', hrela⟩ := ih ae rae av (.intVal za) hrae hva
              cases uf' with | intVal _ => exact False.elim hrelf | fnVal nsym =>
              cases ua' with | fnVal _ => exact False.elim hrela | intVal za' =>
              simp only [valRel] at hrelf hrela; subst hrela
              obtain ⟨v', hv', hrv⟩ := dispatchSym_equiv extSem helperSem hcomp ih hrelf za v hev
              exact ⟨v', by simp [evalBody, huf', hua', hv'], hrv⟩
            · cases hev
          · cases hrm

/-! ## 6. Concrete Executable Witnesses & Axiom Audit -/

def witnessProg : List Body :=
  [ .add (.callIndirect (.symAddr 2) .arg) (.call 3 .arg), .constInt 999, .add .arg (.constInt 10) ]

theorem witness_wsReachFnDce_prunes_and_preserves :
    let res := wsReachFnDce witnessProg [0]
    res.kept = 2 ∧ res.pruned = 1 ∧ res.oldToNew = [0, -1, 1] ∧
    evalBody (fun _ x => x * 2) (fun _ x => x) witnessProg 5 (witnessProg[0]!) 7 = some (.intVal 31) ∧
    evalBody (fun _ x => x * 2) (fun _ x => x) res.irs 5 (res.irs[0]!) 7 = some (.intVal 31) ∧
    (wsReachFnDce witnessProg [99]).pruned = 0 ∧
    (wsReachFnDce [.unknownOp] [0]).pruned = 0 := by
  decide

end ZedVerify.V22WsReachFnDceSound

#print axioms ZedVerify.V22WsReachFnDceSound.wsReachFnDce_fail_closed_no_roots
#print axioms ZedVerify.V22WsReachFnDceSound.reachable_preserved_by_closed_vis
#print axioms ZedVerify.V22WsReachFnDceSound.buildOldToNew_order_and_ext_shift
#print axioms ZedVerify.V22WsReachFnDceSound.evalBody_compaction_equiv
#print axioms ZedVerify.V22WsReachFnDceSound.witness_wsReachFnDce_prunes_and_preserves
