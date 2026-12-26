/-
  Wave 65 — Stage 1 CLAUDE_AUDIT S77: Memoized Nested Ranged-Loop Verification &
  Precomputed Enclosing-Loop Map Soundness, Equivalence, and O(N) Complexity.
  Proves interval/iteration soundness, enclosing-loop map equivalence & O(N) build,
  context-keyed memoized nested-loop equivalence/soundness/O(N) steps vs. >= 2^d naive
  blowup, and executable witnesses CE1–CE5 (`decide`). Pure Lean 4 `Init`.
-/
namespace ZedVerify.Stage1S77MemoizedNestedLoopRangeComplexitySound
/-! ## 1. Signed Integer Intervals, Environments, and Expressions -/
structure IntRange where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr
def IntRange.valid (r : IntRange) : Bool := decide (r.lo ≤ r.hi)
def IntRange.contains (r : IntRange) (v : Int) : Bool := decide (r.lo ≤ v ∧ v ≤ r.hi)
def IntRange.subset (a b : IntRange) : Bool := decide (b.lo ≤ a.lo ∧ a.hi ≤ b.hi)
theorem IntRange.contains_iff (r : IntRange) (v : Int) :
    r.contains v = true ↔ r.lo ≤ v ∧ v ≤ r.hi := by simp [IntRange.contains]
theorem IntRange.subset_sound {a b : IntRange} {v : Int}
    (hsub : a.subset b = true) (hmem : a.contains v = true) : b.contains v = true := by
  simp only [IntRange.subset, IntRange.contains, decide_eq_true_eq] at *; omega
abbrev Env := List (Nat × IntRange)
def lookupEnv : Env → Nat → Option IntRange
  | [], _ => none | (k, r) :: rest, v => if k == v then some r else lookupEnv rest v
def setEnv (env : Env) (v : Nat) (r : IntRange) : Env := (v, r) :: env
def envHolds (env : Env) (σ : Nat → Int) : Prop :=
  ∀ v r, lookupEnv env v = some r → r.contains (σ v) = true
def updState (σ : Nat → Int) (v : Nat) (val : Int) : Nat → Int :=
  fun x => if x == v then val else σ x
theorem envHolds_setEnv {env : Env} {σ : Nat → Int} (v : Nat) {r : IntRange} {val : Int}
    (hEnv : envHolds env σ) (hVal : r.contains val = true) :
    envHolds (setEnv env v r) (updState σ v val) := by
  intro x rx hLook; simp only [setEnv, lookupEnv] at hLook
  by_cases hEq : v = x
  · subst hEq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hLook
    subst hLook; simpa [updState] using hVal
  · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte] at hLook
    simpa [updState, beq_false_of_ne (Ne.symm hEq)] using hEnv x rx hLook
inductive RExpr where
  | lit (n : Int) | var (v : Nat) | add (a b : RExpr) | clamp (e : RExpr) (lo hi : Int)
  deriving DecidableEq, Repr
def evalExpr (σ : Nat → Int) : RExpr → Int
  | .lit n => n | .var v => σ v | .add a b => evalExpr σ a + evalExpr σ b
  | .clamp e lo hi => let v := evalExpr σ e; if v < lo then lo else if hi < v then hi else v
def inferRange (env : Env) : RExpr → Option IntRange
  | .lit n => some ⟨n, n⟩ | .var v => lookupEnv env v
  | .add a b => match inferRange env a, inferRange env b with
      | some ra, some rb => some ⟨ra.lo + rb.lo, ra.hi + rb.hi⟩ | _, _ => none
  | .clamp _ lo hi => if decide (lo ≤ hi) then some ⟨lo, hi⟩ else none
theorem inferRange_sound {env : Env} {σ : Nat → Int} {e : RExpr} {r : IntRange}
    (hEnv : envHolds env σ) (hInf : inferRange env e = some r) :
    r.contains (evalExpr σ e) = true := by
  induction e generalizing r with
  | lit n => simp only [inferRange, Option.some.injEq] at hInf; subst hInf; simp [evalExpr, IntRange.contains]
  | var v => exact hEnv v r hInf
  | add a b iha ihb =>
      simp only [inferRange] at hInf
      cases ha : inferRange env a <;> cases hb : inferRange env b <;> simp [ha, hb] at hInf
      subst hInf; have h1 := (IntRange.contains_iff _ _).1 (iha ha)
      have h2 := (IntRange.contains_iff _ _).1 (ihb hb)
      rw [IntRange.contains_iff]; simp only [evalExpr]; omega
  | clamp e lo hi _ =>
      simp only [inferRange] at hInf
      by_cases hle : lo ≤ hi
      · simp only [decide_eq_true hle, ↓reduceIte, Option.some.injEq] at hInf; subst hInf
        rw [IntRange.contains_iff]; simp only [evalExpr]; split <;> (try split) <;> omega
      · simp [decide_eq_false hle] at hInf
/-! ## 2. Nested Loop AST, Unique IDs, and Enclosing-Loop Map -/
inductive AstNode where
  | leaf (nid : Nat) (expr : RExpr)
  | seq (nid : Nat) (left right : AstNode)
  | loop (nid : Nat) (varId : Nat) (decl : IntRange)
         (initExpr : RExpr) (updExpr : RExpr) (body : AstNode)
  deriving DecidableEq, Repr
def AstNode.nodeId : AstNode → Nat
  | .leaf nid _ | .seq nid _ _ | .loop nid _ _ _ _ _ => nid
def AstNode.size : AstNode → Nat
  | .leaf _ _ => 1 | .seq _ l r => 1 + l.size + r.size | .loop _ _ _ _ _ b => 1 + b.size
def AstNode.allIds : AstNode → List Nat
  | .leaf nid _ => [nid] | .seq nid l r => nid :: (l.allIds ++ r.allIds)
  | .loop nid _ _ _ _ b => nid :: b.allIds
def AstNode.containsId (target : Nat) : AstNode → Bool
  | .leaf nid _ => nid == target
  | .seq nid l r => (nid == target) || l.containsId target || r.containsId target
  | .loop nid _ _ _ _ b => (nid == target) || b.containsId target
theorem AstNode.nodeId_mem_allIds (t : AstNode) : t.nodeId ∈ t.allIds := by
  cases t <;> simp [AstNode.nodeId, AstNode.allIds]
theorem AstNode.containsId_iff_mem (target : Nat) (t : AstNode) :
    t.containsId target = true ↔ target ∈ t.allIds := by
  induction t with
  | leaf _ _ =>
      simp only [AstNode.containsId, AstNode.allIds, beq_iff_eq, List.mem_singleton]
      exact ⟨Eq.symm, Eq.symm⟩
  | seq _ _ _ ihl ihr =>
      simp only [AstNode.containsId, AstNode.allIds, Bool.or_eq_true, beq_iff_eq,
        List.mem_cons, List.mem_append, ihl, ihr]
      constructor
      · rintro ((rfl | hl) | hr); exact Or.inl rfl; exact Or.inr (Or.inl hl); exact Or.inr (Or.inr hr)
      · rintro (rfl | hl | hr); exact Or.inl (Or.inl rfl); exact Or.inl (Or.inr hl); exact Or.inr hr
  | loop _ _ _ _ _ _ ihb =>
      simp only [AstNode.containsId, AstNode.allIds, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ihb]
      exact ⟨fun h => h.elim (fun e => Or.inl e.symm) Or.inr,
             fun h => h.elim (fun e => Or.inl e.symm) Or.inr⟩
theorem AstNode.containsId_false {t : AstNode} {x : Nat} (h : x ∉ t.allIds) : t.containsId x = false := by
  cases hc : t.containsId x; rfl; exact absurd ((AstNode.containsId_iff_mem x t).1 hc) h
inductive UniqueIds : AstNode → Prop where
  | leaf (nid : Nat) (e : RExpr) : UniqueIds (.leaf nid e)
  | seq (nid : Nat) (l r : AstNode) :
      UniqueIds l → UniqueIds r → nid ∉ l.allIds → nid ∉ r.allIds →
      (∀ x, x ∈ l.allIds → x ∉ r.allIds) → UniqueIds (.seq nid l r)
  | loop (nid varId : Nat) (decl : IntRange) (i u : RExpr) (b : AstNode) :
      UniqueIds b → nid ∉ b.allIds → UniqueIds (.loop nid varId decl i u b)
def naiveEnclosingLoop (cur : Option Nat) (target : Nat) : AstNode → Option (Option Nat)
  | .leaf nid _ => if nid == target then some cur else none
  | .seq nid l r =>
      if nid == target then some cur
      else if l.containsId target then naiveEnclosingLoop cur target l
      else if r.containsId target then naiveEnclosingLoop cur target r else none
  | .loop nid _ _ _ _ b =>
      if nid == target then some cur
      else if b.containsId target then naiveEnclosingLoop (some nid) target b else none
def buildEnclosingMap (cur : Option Nat) : AstNode → List (Nat × Option Nat)
  | .leaf nid _ => [(nid, cur)]
  | .seq nid l r => (nid, cur) :: (buildEnclosingMap cur l ++ buildEnclosingMap cur r)
  | .loop nid _ _ _ _ b => (nid, cur) :: buildEnclosingMap (some nid) b
def buildEnclosingSteps : AstNode → Nat
  | .leaf _ _ => 1 | .seq _ l r => 1 + buildEnclosingSteps l + buildEnclosingSteps r
  | .loop _ _ _ _ _ b => 1 + buildEnclosingSteps b
def lookupEnc : List (Nat × Option Nat) → Nat → Option (Option Nat)
  | [], _ => none | (k, v) :: rest, target => if k == target then some v else lookupEnc rest target
theorem lookupEnc_append (m1 m2 : List (Nat × Option Nat)) (target : Nat) :
    lookupEnc (m1 ++ m2) target =
      match lookupEnc m1 target with | some v => some v | none => lookupEnc m2 target := by
  induction m1 with
  | nil => rfl
  | cons hd _ ih =>
      rcases hd with ⟨k, v⟩; simp only [List.cons_append, lookupEnc]
      by_cases h : (k == target) = true <;> simp [h, ih]
theorem lookupEnc_buildEnclosingMap_none {cur : Option Nat} {target : Nat} {t : AstNode}
    (hNot : target ∉ t.allIds) : lookupEnc (buildEnclosingMap cur t) target = none := by
  induction t generalizing cur with
  | leaf _ _ =>
      simp only [AstNode.allIds, List.mem_singleton] at hNot
      simp [buildEnclosingMap, lookupEnc, beq_false_of_ne (Ne.symm hNot)]
  | seq _ _ _ ihl ihr =>
      simp only [AstNode.allIds, List.mem_cons, List.mem_append, not_or] at hNot
      simp [buildEnclosingMap, lookupEnc, beq_false_of_ne (Ne.symm hNot.1),
        lookupEnc_append, ihl hNot.2.1, ihr hNot.2.2]
  | loop _ _ _ _ _ _ ihb =>
      simp only [AstNode.allIds, List.mem_cons, not_or] at hNot
      simp [buildEnclosingMap, lookupEnc, beq_false_of_ne (Ne.symm hNot.1), ihb hNot.2]
theorem lookupEnc_buildEnclosingMap_isSome {cur : Option Nat} {target : Nat} {t : AstNode}
    (hMem : target ∈ t.allIds) : (lookupEnc (buildEnclosingMap cur t) target).isSome = true := by
  induction t generalizing cur with
  | leaf _ _ =>
      simp only [AstNode.allIds, List.mem_singleton] at hMem; subst hMem; simp [buildEnclosingMap, lookupEnc]
  | seq nid l r ihl ihr =>
      simp only [AstNode.allIds, List.mem_cons, List.mem_append] at hMem
      simp only [buildEnclosingMap, lookupEnc]
      by_cases hEq : nid = target
      · subst hEq; simp
      · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte, lookupEnc_append]
        rcases hMem with rfl | hl | hr
        · exact absurd rfl hEq
        · cases hL : lookupEnc (buildEnclosingMap cur l) target with
          | some _ => rfl | none => have hS := ihl (cur := cur) hl; simp [hL] at hS
        · cases lookupEnc (buildEnclosingMap cur l) target with | some _ => rfl | none => exact ihr hr
  | loop nid _ _ _ _ _ ihb =>
      simp only [AstNode.allIds, List.mem_cons] at hMem; simp only [buildEnclosingMap, lookupEnc]
      by_cases hEq : nid = target
      · subst hEq; simp
      · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
        rcases hMem with rfl | hb; exact absurd rfl hEq; exact ihb hb
theorem buildEnclosingMap_equiv {cur : Option Nat} {target : Nat} {t : AstNode} (hUniq : UniqueIds t) :
    lookupEnc (buildEnclosingMap cur t) target = naiveEnclosingLoop cur target t := by
  induction hUniq generalizing cur with
  | leaf _ _ => simp [buildEnclosingMap, lookupEnc, naiveEnclosingLoop]
  | seq nid l r _ _ _ _ _ ihl ihr =>
      simp only [buildEnclosingMap, lookupEnc, naiveEnclosingLoop]
      by_cases hEq : nid = target
      · subst hEq; simp
      · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte, lookupEnc_append]
        by_cases hInL : target ∈ l.allIds
        · have hSome := lookupEnc_buildEnclosingMap_isSome (cur := cur) hInL
          cases hRes : lookupEnc (buildEnclosingMap cur l) target with
          | none => simp [hRes] at hSome
          | some v => simp [(AstNode.containsId_iff_mem target l).2 hInL, ← ihl, hRes]
        · simp only [AstNode.containsId_false hInL, Bool.false_eq_true, ↓reduceIte,
            lookupEnc_buildEnclosingMap_none hInL]
          by_cases hInR : target ∈ r.allIds
          · simp [(AstNode.containsId_iff_mem target r).2 hInR, ihr]
          · simp [AstNode.containsId_false hInR, lookupEnc_buildEnclosingMap_none hInR]
  | loop nid _ _ _ _ b _ _ ihb =>
      simp only [buildEnclosingMap, lookupEnc, naiveEnclosingLoop]
      by_cases hEq : nid = target
      · subst hEq; simp
      · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
        by_cases hInB : target ∈ b.allIds
        · simp [(AstNode.containsId_iff_mem target b).2 hInB, ihb]
        · simp [AstNode.containsId_false hInB, lookupEnc_buildEnclosingMap_none hInB]
theorem buildEnclosingMap_length_eq_size (cur : Option Nat) (t : AstNode) :
    (buildEnclosingMap cur t).length = t.size := by
  induction t generalizing cur with
  | leaf _ _ => rfl | seq _ _ _ ihl ihr => simp [buildEnclosingMap, AstNode.size, ihl, ihr]; omega
  | loop _ _ _ _ _ _ ihb => simp [buildEnclosingMap, AstNode.size, ihb]; omega
theorem buildEnclosingSteps_eq_size (t : AstNode) : buildEnclosingSteps t = t.size := by
  induction t with
  | leaf _ _ => rfl | seq _ _ _ ihl ihr => simp [buildEnclosingSteps, AstNode.size, ihl, ihr]
  | loop _ _ _ _ _ _ ihb => simp [buildEnclosingSteps, AstNode.size, ihb]
/-! ## 3. Single-Loop Semantics, Memoized Verification, and O(N) Complexity -/
def checkSingleLoop (env : Env) (varId : Nat) (decl : IntRange) (initExpr updExpr : RExpr) : Bool :=
  decl.valid &&
  (match inferRange env initExpr with | some ri => ri.subset decl | none => false) &&
  (match inferRange (setEnv env varId decl) updExpr with | some ru => ru.subset decl | none => false)
def iterVal (σ : Nat → Int) (varId : Nat) (initExpr updExpr : RExpr) : Nat → Int
  | 0 => evalExpr σ initExpr
  | k + 1 => evalExpr (updState σ varId (iterVal σ varId initExpr updExpr k)) updExpr
theorem checkSingleLoop_iter_sound {env : Env} {σ : Nat → Int} {varId : Nat}
    {decl : IntRange} {initExpr updExpr : RExpr} (hEnv : envHolds env σ)
    (hOk : checkSingleLoop env varId decl initExpr updExpr = true) (k : Nat) :
    decl.contains (iterVal σ varId initExpr updExpr k) = true := by
  simp only [checkSingleLoop, Bool.and_eq_true] at hOk; rcases hOk with ⟨⟨_, hInit⟩, hUpd⟩
  induction k with
  | zero => cases hi : inferRange env initExpr <;> simp [hi] at hInit
            exact IntRange.subset_sound hInit (inferRange_sound hEnv hi)
  | succ k ih => cases hu : inferRange (setEnv env varId decl) updExpr <;> simp [hu] at hUpd
                 exact IntRange.subset_sound hUpd (inferRange_sound (envHolds_setEnv varId hEnv ih) hu)
def checkSpec (env : Env) : AstNode → Bool
  | .leaf _ _ => true | .seq _ l r => checkSpec env l && checkSpec env r
  | .loop _ v decl init upd b => checkSingleLoop env v decl init upd && checkSpec (setEnv env v decl) b
def AllLoopsSafe (env : Env) : AstNode → Prop
  | .leaf _ _ => True | .seq _ l r => AllLoopsSafe env l ∧ AllLoopsSafe env r
  | .loop _ v decl init upd b =>
      (∀ σ k, envHolds env σ → decl.contains (iterVal σ v init upd k) = true) ∧
      AllLoopsSafe (setEnv env v decl) b
theorem checkSpec_sound {env : Env} {t : AstNode} (h : checkSpec env t = true) : AllLoopsSafe env t := by
  induction t generalizing env with
  | leaf _ _ => trivial
  | seq _ _ _ ihl ihr => simp only [checkSpec, Bool.and_eq_true] at h; exact ⟨ihl h.1, ihr h.2⟩
  | loop _ _ _ _ _ _ ihb =>
      simp only [checkSpec, Bool.and_eq_true] at h
      exact ⟨fun σ k hEnv => checkSingleLoop_iter_sound hEnv h.1 k, ihb h.2⟩
def checkNaive (env : Env) : AstNode → Bool × Nat
  | .leaf _ _ => (true, 1)
  | .seq _ l r =>
      let (okL, sL) := checkNaive env l; let (okR, sR) := checkNaive env r; (okL && okR, 1 + sL + sR)
  | .loop _ v decl init upd b =>
      let env' := setEnv env v decl
      let (okB1, sB1) := checkNaive env' b; let (okB2, sB2) := checkNaive env' b
      (checkSingleLoop env v decl init upd && okB1 && okB2, 1 + sB1 + sB2)
theorem checkNaive_equiv_spec (env : Env) (t : AstNode) : (checkNaive env t).1 = checkSpec env t := by
  induction t generalizing env with
  | leaf _ _ => rfl | seq _ _ _ ihl ihr => simp [checkNaive, checkSpec, ihl, ihr]
  | loop _ v decl init upd b ihb =>
      simp only [checkNaive, checkSpec, ihb]
      cases checkSingleLoop env v decl init upd <;> cases checkSpec (setEnv env v decl) b <;> rfl
abbrev MemoKey := Nat × Env
abbrev MemoCache := List (MemoKey × Bool)
structure CheckRes where
  ok : Bool
  memo : MemoCache
  steps : Nat
  deriving DecidableEq, Repr
def lookupMemo : MemoCache → MemoKey → Option Bool
  | [], _ => none | (k, v) :: rest, key => if k == key then some v else lookupMemo rest key
def checkMemo (env : Env) (memo : MemoCache) : AstNode → CheckRes
  | .leaf _ _ => ⟨true, memo, 1⟩
  | .seq _ l r =>
      let resL := checkMemo env memo l; let resR := checkMemo env resL.memo r
      ⟨resL.ok && resR.ok, resR.memo, 1 + resL.steps + resR.steps⟩
  | .loop nid v decl init upd b =>
      match lookupMemo memo (nid, env) with
      | some cached => ⟨cached, memo, 1⟩
      | none =>
          let resB := checkMemo (setEnv env v decl) memo b
          let ok := checkSingleLoop env v decl init upd && resB.ok
          ⟨ok, ((nid, env), ok) :: resB.memo, 1 + resB.steps⟩
def checkMemoWithRecheck (env : Env) (memo : MemoCache) (t : AstNode) : CheckRes :=
  let r1 := checkMemo env memo t; let r2 := checkMemo env r1.memo t
  ⟨r1.ok && r2.ok, r2.memo, r1.steps + r2.steps⟩
inductive Subtree : AstNode → AstNode → Prop where
  | refl (t : AstNode) : Subtree t t
  | seqL {nid : Nat} {l r s : AstNode} : Subtree s l → Subtree s (.seq nid l r)
  | seqR {nid : Nat} {l r s : AstNode} : Subtree s r → Subtree s (.seq nid l r)
  | loopB {nid v : Nat} {d : IntRange} {i u : RExpr} {b s : AstNode} :
      Subtree s b → Subtree s (.loop nid v d i u b)
theorem Subtree.trans {a b c : AstNode} (h1 : Subtree a b) (h2 : Subtree b c) : Subtree a c := by
  induction h2 with
  | refl _ => exact h1 | seqL _ ih => exact .seqL (ih h1)
  | seqR _ ih => exact .seqR (ih h1) | loopB _ ih => exact .loopB (ih h1)
theorem subtree_nodeId_mem {s t : AstNode} (h : Subtree s t) : s.nodeId ∈ t.allIds := by
  induction h with
  | refl t => exact t.nodeId_mem_allIds | _ _ ih => simp [AstNode.allIds, ih]
theorem uniqueIds_subtree_eq {root s1 s2 : AstNode} (hUniq : UniqueIds root)
    (h1 : Subtree s1 root) (h2 : Subtree s2 root) (hId : s1.nodeId = s2.nodeId) : s1 = s2 := by
  induction hUniq generalizing s1 s2 with
  | leaf _ _ => cases h1; cases h2; rfl
  | seq _ _ _ _ _ hnl hnr hDisj ihl ihr =>
      cases h1 <;> cases h2
      · rfl
      · rename_i h2l; simp only [AstNode.nodeId] at hId; exact absurd (hId ▸ subtree_nodeId_mem h2l) hnl
      · rename_i h2r; simp only [AstNode.nodeId] at hId; exact absurd (hId ▸ subtree_nodeId_mem h2r) hnr
      · rename_i h1l; simp only [AstNode.nodeId] at hId
        exact absurd (hId.symm ▸ subtree_nodeId_mem h1l) hnl
      · rename_i h1l h2l; exact ihl h1l h2l hId
      · rename_i h1l h2r; exact absurd (hId ▸ subtree_nodeId_mem h2r) (hDisj _ (subtree_nodeId_mem h1l))
      · rename_i h1r; simp only [AstNode.nodeId] at hId
        exact absurd (hId.symm ▸ subtree_nodeId_mem h1r) hnr
      · rename_i h1r h2l
        exact absurd (hId.symm ▸ subtree_nodeId_mem h1r) (hDisj _ (subtree_nodeId_mem h2l))
      · rename_i h1r h2r; exact ihr h1r h2r hId
  | loop _ _ _ _ _ _ _ hnb ihb =>
      cases h1 <;> cases h2
      · rfl
      · rename_i h2b; simp only [AstNode.nodeId] at hId; exact absurd (hId ▸ subtree_nodeId_mem h2b) hnb
      · rename_i h1b; simp only [AstNode.nodeId] at hId
        exact absurd (hId.symm ▸ subtree_nodeId_mem h1b) hnb
      · rename_i h1b h2b; exact ihb h1b h2b hId
def MemoValid (root : AstNode) (memo : MemoCache) : Prop :=
  ∀ sub env res, Subtree sub root →
    lookupMemo memo (sub.nodeId, env) = some res → res = checkSpec env sub
theorem checkMemo_correct {root t : AstNode} {env : Env} {memo : MemoCache}
    (hUniq : UniqueIds root) (hSub : Subtree t root) (hValid : MemoValid root memo) :
    (checkMemo env memo t).ok = checkSpec env t ∧ MemoValid root (checkMemo env memo t).memo := by
  induction t generalizing env memo with
  | leaf _ _ => exact ⟨rfl, hValid⟩
  | seq _ l r ihl ihr =>
      have ⟨hOkL, hVal1⟩ := ihl (env := env) (Subtree.trans (.seqL (.refl l)) hSub) hValid
      have ⟨hOkR, hVal2⟩ := ihr (env := env) (Subtree.trans (.seqR (.refl r)) hSub) hVal1
      exact ⟨by simp [checkMemo, checkSpec, hOkL, hOkR], hVal2⟩
  | loop nid v decl init upd b ihb =>
      simp only [checkMemo]
      cases hLook : lookupMemo memo (nid, env) with
      | some cached => exact ⟨hValid (.loop nid v decl init upd b) env cached hSub hLook, hValid⟩
      | none =>
          have ⟨hOkB, hVal1⟩ := ihb (env := setEnv env v decl) (.trans (.loopB (.refl b)) hSub) hValid
          refine ⟨by simp [checkSpec, hOkB], fun sub env' res hSub' hLook' => ?_⟩
          simp only [lookupMemo] at hLook'
          by_cases hKey : ((nid, env) == (sub.nodeId, env')) = true
          · simp only [hKey, ↓reduceIte, Option.some.injEq] at hLook'
            have hPair : (nid, env) = (sub.nodeId, env') := eq_of_beq hKey; cases hPair
            rw [← uniqueIds_subtree_eq hUniq hSub hSub' rfl]; simpa [checkSpec, hOkB] using hLook'.symm
          · simp only [hKey] at hLook'; exact hVal1 sub env' res hSub' hLook'
theorem checkMemo_equiv_naive {t : AstNode} {env : Env} (hUniq : UniqueIds t) :
    (checkMemo env [] t).ok = (checkNaive env t).1 := by
  have hM := (checkMemo_correct (env := env) (memo := []) hUniq (.refl t) (fun _ _ _ _ h => by cases h)).1
  rw [hM, checkNaive_equiv_spec]
theorem checkMemo_sound {t : AstNode} {env : Env} (hUniq : UniqueIds t)
    (hOk : (checkMemo env [] t).ok = true) : AllLoopsSafe env t := by
  have hM := (checkMemo_correct (env := env) (memo := []) hUniq (.refl t) (fun _ _ _ _ h => by cases h)).1
  exact checkSpec_sound (hM ▸ hOk)
theorem checkMemo_steps_le_size (env : Env) (memo : MemoCache) (t : AstNode) :
    (checkMemo env memo t).steps ≤ t.size := by
  induction t generalizing env memo with
  | leaf _ _ => simp [checkMemo, AstNode.size]
  | seq _ l r ihl ihr =>
      simp only [checkMemo, AstNode.size]
      have h1 := ihl env memo; have h2 := ihr env (checkMemo env memo l).memo; omega
  | loop nid v decl _ _ _ ihb =>
      simp only [checkMemo, AstNode.size]
      cases lookupMemo memo (nid, env) with
      | some _ => simp | none => have h1 := ihb (setEnv env v decl) memo; simp; omega
theorem checkMemoWithRecheck_linear (env : Env) (memo : MemoCache) (t : AstNode) :
    (checkMemoWithRecheck env memo t).steps ≤ 2 * t.size := by
  simp only [checkMemoWithRecheck]
  have h1 := checkMemo_steps_le_size env memo t
  have h2 := checkMemo_steps_le_size env (checkMemo env memo t).memo t; omega
def nestedChain : Nat → AstNode
  | 0 => .leaf 0 (.lit 0)
  | d + 1 => .loop (d + 1) (d + 1) ⟨0, 10⟩ (.lit 0)
      (.clamp (.add (.var (d + 1)) (.lit 1)) 0 10) (nestedChain d)
theorem nestedChain_size (d : Nat) : (nestedChain d).size = d + 1 := by
  induction d with | zero => rfl | succ d ih => simp [nestedChain, AstNode.size, ih]; omega
theorem checkNaive_nestedChain_exp (d : Nat) (env : Env) :
    2 ^ d ≤ (checkNaive env (nestedChain d)).2 := by
  induction d generalizing env with
  | zero => simp [nestedChain, checkNaive]
  | succ d ih =>
      simp only [nestedChain, checkNaive]; have h := ih (setEnv env (d + 1) ⟨0, 10⟩)
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      omega
theorem checkMemo_nestedChain_linear (d : Nat) (env : Env) :
    (checkMemo env [] (nestedChain d)).steps ≤ d + 1 :=
  nestedChain_size d ▸ checkMemo_steps_le_size env [] (nestedChain d)
/-! ## 4. Executable Counterexample Refutations & Positive Witnesses -/
section Witnesses
def checkMemoBuggyNoEnv (env : Env) (memo : List (Nat × Bool)) : AstNode → Bool × List (Nat × Bool)
  | .leaf _ _ => (true, memo)
  | .seq _ l r =>
      let (okL, m1) := checkMemoBuggyNoEnv env memo l
      let (okR, m2) := checkMemoBuggyNoEnv env m1 r; (okL && okR, m2)
  | .loop nid v decl init upd b =>
      match memo.find? (fun p => p.1 == nid) with
      | some (_, cached) => (cached, memo)
      | none =>
          let (okB, m1) := checkMemoBuggyNoEnv (setEnv env v decl) memo b
          let ok := checkSingleLoop env v decl init upd && okB; (ok, (nid, ok) :: m1)
/-- CE1: Context-blind ID-only cache falsely reuses `true` from `x ∈ [0, 5]` under `x ∈ [0, 50]`. -/
theorem ce1_context_blind_memo_unsound :
    let t : AstNode := .loop 1 1 ⟨0, 10⟩ (.lit 0) (.add (.var 0) (.lit 1)) (.leaf 2 (.lit 0))
    let safeEnv : Env := [(0, ⟨0, 5⟩)]; let badEnv : Env := [(0, ⟨0, 50⟩)]
    let (okSafe, buggyCache) := checkMemoBuggyNoEnv safeEnv [] t
    let (buggyVerdict, _) := checkMemoBuggyNoEnv badEnv buggyCache t
    let goodRes2 := checkMemo badEnv (checkMemo safeEnv [] t).memo t
    let runtimeVal := iterVal (fun _ => 50) 1 (.lit 0) (.add (.var 0) (.lit 1)) 1
    okSafe = true ∧ buggyVerdict = true ∧ goodRes2.ok = false ∧
    IntRange.contains ⟨0, 10⟩ runtimeVal = false := by decide
def buildEnclosingMapBuggyOutermost (cur : Option Nat) : AstNode → List (Nat × Option Nat)
  | .leaf nid _ => [(nid, cur)]
  | .seq nid l r =>
      (nid, cur) :: (buildEnclosingMapBuggyOutermost cur l ++ buildEnclosingMapBuggyOutermost cur r)
  | .loop nid _ _ _ _ b =>
      (nid, cur) :: buildEnclosingMapBuggyOutermost (match cur with | some _ => cur | none => some nid) b
/-- CE2: Outermost-only enclosing map misattributes leaf 30 to outer loop 10 instead of inner 20. -/
theorem ce2_outermost_enclosing_map_wrong :
    let t : AstNode := .loop 10 1 ⟨0, 10⟩ (.lit 0) (.lit 1)
      (.loop 20 2 ⟨0, 5⟩ (.lit 0) (.lit 1) (.leaf 30 (.var 2)))
    lookupEnc (buildEnclosingMapBuggyOutermost none t) 30 = some (some 10) ∧
    lookupEnc (buildEnclosingMap none t) 30 = some (some 20) ∧
    naiveEnclosingLoop none 30 t = some (some 20) := by decide
/-- CE3: Exponential naive blowup (127 steps) vs. linear memoized (7 steps, 8 with recheck) at d=6. -/
theorem ce3_naive_exponential_vs_memo_linear :
    let t := nestedChain 6
    (checkNaive [] t).1 = true ∧ (checkMemo [] [] t).ok = true ∧
    (checkNaive [] t).2 = 127 ∧ (checkMemo [] [] t).steps = 7 ∧
    (checkMemoWithRecheck [] [] t).steps = 8 ∧ buildEnclosingSteps t = 7 ∧ t.size = 7 := by decide
/-- CE4: Out-of-range inner loop update rejected by both checkers; runtime hits 11 ∉ [0, 5]. -/
theorem ce4_out_of_range_inner_update_rejected :
    let t : AstNode := .loop 10 1 ⟨0, 10⟩ (.lit 0) (.clamp (.add (.var 1) (.lit 1)) 0 10)
      (.loop 20 2 ⟨0, 5⟩ (.lit 0) (.add (.var 1) (.lit 1)) (.leaf 30 (.var 2)))
    (checkNaive [] t).1 = false ∧ (checkMemo [] [] t).ok = false ∧
    IntRange.contains ⟨0, 5⟩
      (iterVal (fun _ => 10) 2 (.lit 0) (.add (.var 1) (.lit 1)) 1) = false := by decide
/-- CE5: Positive 3-level nested program with sibling sequence verified in exact O(N) steps. -/
theorem ce5_valid_3level_nested_program :
    let t : AstNode := .loop 1 1 ⟨0, 8⟩ (.lit 0) (.clamp (.add (.var 1) (.lit 1)) 0 8)
      (.seq 2 (.loop 3 2 ⟨0, 4⟩ (.lit 0) (.clamp (.add (.var 2) (.lit 1)) 0 4)
        (.loop 4 3 ⟨0, 2⟩ (.lit 0) (.clamp (.add (.var 3) (.lit 1)) 0 2) (.leaf 5 (.var 3))))
        (.leaf 6 (.var 1)))
    (checkMemo [] [] t).ok = true ∧ (checkNaive [] t).1 = true ∧
    (checkMemo [] [] t).steps = 6 ∧ t.size = 6 ∧
    lookupEnc (buildEnclosingMap none t) 5 = some (some 4) ∧
    naiveEnclosingLoop none 5 t = some (some 4) ∧
    lookupEnc (buildEnclosingMap none t) 6 = some (some 1) ∧
    naiveEnclosingLoop none 6 t = some (some 1) := by decide
end Witnesses
end ZedVerify.Stage1S77MemoizedNestedLoopRangeComplexitySound
