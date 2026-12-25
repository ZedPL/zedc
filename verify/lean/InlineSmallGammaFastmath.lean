/-
  Wave 5D-32 — Zero-Trust Lean 4 (`--trust=0`) Soundness Proof:
  `inline_small` `Gamma`/`Theta` `val_map` Remapping & Prelude Fast-Math Wrapper Preservation.
  Mechanizes `zed/selfhost/opt/inline_small.zed`.
-/

namespace ZedVerify.InlineSmallGammaFastmath
abbrev ValMap := Nat → Nat
abbrev Scope := Nat → Bool
abbrev Env := Nat → Int
def updateMap (m : ValMap) (k v : Nat) : ValMap := fun x => if x == k then v else m x
def addScope (s : Scope) (k : Nat) : Scope := fun x => (x == k) || s x
def updateEnv (e : Env) (k : Nat) (v : Int) : Env := fun x => if x == k then v else e x
/-- Floating-point rounding / contraction discipline (`@approx` vs strict IEEE-754). -/
inductive FloatMode where | strictIEEE | approxFastMath deriving DecidableEq, Repr
/-- Primitive arithmetic operations, including mode-tagged FMA. -/
inductive OpKind where | add | sub | mul | fma (mode : FloatMode) deriving DecidableEq, Repr
mutual
  inductive RvsdgNode where
    | const (v : Int) (out : Nat)
    | binOp (op : OpKind) (lhs rhs out : Nat)
    | gamma (cond tp : Nat) (tBody : RvsdgBlock) (tRes ep : Nat) (eBody : RvsdgBlock) (eRes out : Nat)
    | theta (init lp : Nat) (body : RvsdgBlock) (condVar nextVar out : Nat)
    | callFastMath (mode : FloatMode) (isPreludeWrapper : Bool) (arg out : Nat)
    deriving DecidableEq, Repr
  inductive RvsdgBlock where
    | nil | cons (head : RvsdgNode) (tail : RvsdgBlock)
    deriving DecidableEq, Repr
end

/-! ### 1. Arm-Isolated `val_map` Cloning (`zed/selfhost/opt/inline_small.zed` & `zed/selfhost/opt/inline_small.zed`) -/
mutual
  def cloneNode (n : RvsdgNode) (vm : ValMap) (next : Nat) : RvsdgNode × ValMap × Nat :=
    match n with
    | .const v out => (.const v next, updateMap vm out next, next + 1)
    | .binOp op lhs rhs out => (.binOp op (vm lhs) (vm rhs) next, updateMap vm out next, next + 1)
    | .gamma cond tp tBody tRes ep eBody eRes out =>
      let (tBody', tVm, n1) := cloneBlock tBody (updateMap vm tp next) (next + 1)
      let (eBody', eVm, n2) := cloneBlock eBody (updateMap vm ep n1) (n1 + 1)
      (.gamma (vm cond) next tBody' (tVm tRes) n1 eBody' (eVm eRes) n2, updateMap vm out n2, n2 + 1)
    | .theta init lp body condVar nextVar out =>
      let (body', lVm, n1) := cloneBlock body (updateMap vm lp next) (next + 1)
      (.theta (vm init) next body' (lVm condVar) (lVm nextVar) n1, updateMap vm out n1, n1 + 1)
    | .callFastMath mode isPrelude arg out =>
      (.callFastMath mode isPrelude (vm arg) next, updateMap vm out next, next + 1)
  def cloneBlock (b : RvsdgBlock) (vm : ValMap) (next : Nat) : RvsdgBlock × ValMap × Nat :=
    match b with
    | .nil => (.nil, vm, next)
    | .cons hd tl =>
      let (hd', vm1, n1) := cloneNode hd vm next
      let (tl', vm2, n2) := cloneBlock tl vm1 n1
      (.cons hd' tl', vm2, n2)
end
def nodeOut : RvsdgNode → Nat
  | .const _ out | .binOp _ _ _ out | .gamma _ _ _ _ _ _ _ out
  | .theta _ _ _ _ _ out | .callFastMath _ _ _ out => out
def postScope (s : Scope) : RvsdgBlock → Scope
  | .nil => s | .cons hd tl => postScope (addScope s (nodeOut hd)) tl

/-! ### 2. SSA Dominance / Well-Scopedness & Fast-Math Tag Extraction -/
mutual
  def WellScopedNode (s : Scope) : RvsdgNode → Prop
    | .const _ _ => True
    | .binOp _ lhs rhs _ => s lhs = true ∧ s rhs = true
    | .gamma cond tp tBody tRes ep eBody eRes _ =>
      s cond = true ∧
      WellScopedBlock (addScope s tp) tBody ∧ postScope (addScope s tp) tBody tRes = true ∧
      WellScopedBlock (addScope s ep) eBody ∧ postScope (addScope s ep) eBody eRes = true
    | .theta init lp body condVar nextVar _ =>
      s init = true ∧ WellScopedBlock (addScope s lp) body ∧
      postScope (addScope s lp) body condVar = true ∧ postScope (addScope s lp) body nextVar = true
    | .callFastMath _ _ arg _ => s arg = true
  def WellScopedBlock (s : Scope) : RvsdgBlock → Prop
    | .nil => True | .cons hd tl => WellScopedNode s hd ∧ WellScopedBlock (addScope s (nodeOut hd)) tl
end
mutual
  def floatTagsNode : RvsdgNode → List (FloatMode × Bool)
    | .const _ _ => [] | .binOp (.fma m) _ _ _ => [(m, false)] | .binOp _ _ _ _ => []
    | .gamma _ _ tBody _ _ eBody _ _ => floatTagsBlock tBody ++ floatTagsBlock eBody
    | .theta _ _ body _ _ _ => floatTagsBlock body
    | .callFastMath m p _ _ => [(m, p)]
  def floatTagsBlock : RvsdgBlock → List (FloatMode × Bool)
    | .nil => [] | .cons hd tl => floatTagsNode hd ++ floatTagsBlock tl
end

/-! ### 3. Operational Semantics (`@approx` vs strict IEEE-754) -/
def evalOp (op : OpKind) (a b : Int) : Int :=
  match op with
  | .add => a + b | .sub => a - b | .mul => a * b
  | .fma .strictIEEE => a * b + 1 | .fma .approxFastMath => a * b + 2
def evalFastMath (mode : FloatMode) (x : Int) : Int :=
  match mode with | .strictIEEE => x * 2 | .approxFastMath => x * 2 + 1
mutual
  def evalNode (fuel : Nat) (e : Env) (n : RvsdgNode) : Env :=
    match n with
    | .const v out => updateEnv e out v
    | .binOp op lhs rhs out => updateEnv e out (evalOp op (e lhs) (e rhs))
    | .gamma cond tp tBody tRes ep eBody eRes out =>
      let cv := e cond
      if cv != 0 then updateEnv e out (evalBlock fuel (updateEnv e tp cv) tBody tRes)
      else updateEnv e out (evalBlock fuel (updateEnv e ep cv) eBody eRes)
    | .theta init lp body condVar nextVar out =>
      updateEnv e out (evalTheta fuel e lp body condVar nextVar (e init))
    | .callFastMath mode _ arg out => updateEnv e out (evalFastMath mode (e arg))
  def evalBlock (fuel : Nat) (e : Env) (b : RvsdgBlock) : Env :=
    match b with | .nil => e | .cons hd tl => evalBlock fuel (evalNode fuel e hd) tl
  def evalTheta (fuel : Nat) (e : Env) (lp : Nat) (body : RvsdgBlock)
      (condVar nextVar : Nat) (acc : Int) : Int :=
    match fuel with
    | 0 => acc
    | k + 1 =>
      let stepEnv := evalBlock k (updateEnv e lp acc) body
      let nextAcc := stepEnv nextVar
      if stepEnv condVar != 0 then evalTheta k e lp body condVar nextVar nextAcc else nextAcc
end

/-! ### 4. Core Invariants: Freshness, Arm Isolation, Dominance & Exact Semantics -/
def ScopeBelow (s : Scope) (bound : Nat) : Prop := ∀ v, s v = true → v < bound
def MapInScope (srcScope dstScope : Scope) (vm : ValMap) : Prop := ∀ v, srcScope v = true → dstScope (vm v) = true
def EnvAgree (srcScope : Scope) (vm : ValMap) (srcEnv dstEnv : Env) : Prop :=
  ∀ v, srcScope v = true → dstEnv (vm v) = srcEnv v
theorem scopeBelow_mono {s : Scope} {b1 b2 : Nat} (hb : ScopeBelow s b1) (hle : b1 ≤ b2) :
    ScopeBelow s b2 := fun v hv => Nat.lt_of_lt_of_le (hb v hv) hle
theorem scopeBelow_add {s : Scope} {b : Nat} (hb : ScopeBelow s b) :
    ScopeBelow (addScope s b) (b + 1) := by
  intro v hv; simp only [addScope, Bool.or_eq_true, beq_iff_eq] at hv
  cases hv with
  | inl h => subst h; omega
  | inr hs => have := hb v hs; omega
theorem mapInScope_extend {srcScope dstScope : Scope} {vm : ValMap} {k v : Nat}
    (hm : MapInScope srcScope dstScope vm) :
    MapInScope (addScope srcScope k) (addScope dstScope v) (updateMap vm k v) := by
  intro x hx; simp only [addScope, updateMap, Bool.or_eq_true, beq_iff_eq] at hx ⊢
  by_cases hxk : x = k
  · subst hxk; simp
  · simp only [hxk, ↓reduceIte]
    cases hx with
    | inl h => exact absurd h hxk
    | inr hs => exact Or.inr (hm x hs)
theorem envAgree_extend_fresh {srcScope dstScope : Scope} {vm : ValMap}
    {srcEnv dstEnv : Env} {k fresh : Nat} {val : Int}
    (hAgree : EnvAgree srcScope vm srcEnv dstEnv) (hMap : MapInScope srcScope dstScope vm)
    (hBelow : ScopeBelow dstScope fresh) :
    EnvAgree (addScope srcScope k) (updateMap vm k fresh)
      (updateEnv srcEnv k val) (updateEnv dstEnv fresh val) := by
  intro x hx; simp only [addScope, Bool.or_eq_true, beq_iff_eq] at hx
  by_cases hxk : x = k
  · subst hxk; simp [updateMap, updateEnv]
  · have hs : srcScope x = true := by rcases hx with rfl | h; exact absurd rfl hxk; exact h
    have hne : vm x ≠ fresh := Nat.ne_of_lt (hBelow (vm x) (hMap x hs))
    simp [updateMap, updateEnv, hxk, hne, hAgree x hs]
/-- info: 'ZedVerify.InlineSmallGammaFastmath.scopeBelow_mono' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.InlineSmallGammaFastmath.scopeBelow_mono
/-- info: 'ZedVerify.InlineSmallGammaFastmath.scopeBelow_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.InlineSmallGammaFastmath.scopeBelow_add
/-- info: 'ZedVerify.InlineSmallGammaFastmath.mapInScope_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.InlineSmallGammaFastmath.mapInScope_extend
/-- info: 'ZedVerify.InlineSmallGammaFastmath.envAgree_extend_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.InlineSmallGammaFastmath.envAgree_extend_fresh
mutual
  /-- Theorem 1a: `cloneNode` strictly advances the fresh `ValId` counter. -/
  theorem clone_next_gt_node (n : RvsdgNode) (vm : ValMap) (next : Nat) :
      next < (cloneNode n vm next).2.2 := by
    cases n with
    | const _ _ | binOp _ _ _ _ | callFastMath _ _ _ _ => simp [cloneNode]
    | gamma _ tp tBody _ ep eBody _ _ =>
      have h1 := clone_next_ge_block tBody (updateMap vm tp next) (next + 1)
      have h2 := clone_next_ge_block eBody
        (updateMap vm ep (cloneBlock tBody (updateMap vm tp next) (next + 1)).2.2)
        ((cloneBlock tBody (updateMap vm tp next) (next + 1)).2.2 + 1)
      change next < (cloneBlock eBody (updateMap vm ep (cloneBlock tBody (updateMap vm tp next) (next + 1)).2.2)
        ((cloneBlock tBody (updateMap vm tp next) (next + 1)).2.2 + 1)).2.2 + 1
      omega
    | theta _ lp body _ _ _ =>
      have h1 := clone_next_ge_block body (updateMap vm lp next) (next + 1)
      change next < (cloneBlock body (updateMap vm lp next) (next + 1)).2.2 + 1
      omega
  /-- Theorem 1b: `cloneBlock` monotonically advances the fresh `ValId` counter. -/
  theorem clone_next_ge_block (b : RvsdgBlock) (vm : ValMap) (next : Nat) :
      next ≤ (cloneBlock b vm next).2.2 := by
    cases b with
    | nil => simp [cloneBlock]
    | cons hd tl =>
      have h1 := clone_next_gt_node hd vm next
      have h2 := clone_next_ge_block tl (cloneNode hd vm next).2.1 (cloneNode hd vm next).2.2
      change next ≤ (cloneBlock tl (cloneNode hd vm next).2.1 (cloneNode hd vm next).2.2).2.2
      omega
end
/-- info: 'ZedVerify.InlineSmallGammaFastmath.clone_next_gt_node' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.InlineSmallGammaFastmath.clone_next_gt_node
/-- info: 'ZedVerify.InlineSmallGammaFastmath.clone_next_ge_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.InlineSmallGammaFastmath.clone_next_ge_block
/-- Theorem 2: Arm-isolated `val_map` never leaks `Gamma` arm or `Theta` body bindings into outer `val_map`. -/
theorem clone_node_outer_valmap_isolated (n : RvsdgNode) (vm : ValMap) (next x : Nat)
    (hx : x ≠ nodeOut n) : (cloneNode n vm next).2.1 x = vm x := by
  cases n <;> simp only [nodeOut] at hx <;> simp [cloneNode, updateMap, hx]
/-- info: 'ZedVerify.InlineSmallGammaFastmath.clone_node_outer_valmap_isolated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.InlineSmallGammaFastmath.clone_node_outer_valmap_isolated
/-- Theorem 3: Cloned `Gamma` arms allocate strictly disjoint fresh `ValId` ranges (`[next, n1)` vs `[n1, n2)`). -/
theorem clone_gamma_arms_disjoint_fresh (tp ep : Nat) (tBody eBody : RvsdgBlock) (vm : ValMap) (next : Nat) :
    let r1 := cloneBlock tBody (updateMap vm tp next) (next + 1)
    let r2 := cloneBlock eBody (updateMap vm ep r1.2.2) (r1.2.2 + 1)
    next < r1.2.2 ∧ r1.2.2 < r2.2.2 := by
  have h1 := clone_next_ge_block tBody (updateMap vm tp next) (next + 1)
  have h2 := clone_next_ge_block eBody (updateMap vm ep (cloneBlock tBody (updateMap vm tp next) (next + 1)).2.2)
    ((cloneBlock tBody (updateMap vm tp next) (next + 1)).2.2 + 1)
  exact ⟨by omega, by omega⟩
/-- info: 'ZedVerify.InlineSmallGammaFastmath.clone_gamma_arms_disjoint_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.InlineSmallGammaFastmath.clone_gamma_arms_disjoint_fresh
mutual
  /-- Theorem 4a: `cloneNode` preserves exact SSA dominance (`WellScopedNode`) across nested `Gamma`/`Theta`. -/
  theorem clone_preserves_wellscoped_node (n : RvsdgNode) (srcScope dstScope : Scope)
      (vm : ValMap) (next : Nat) (hWs : WellScopedNode srcScope n)
      (hMap : MapInScope srcScope dstScope vm) (hBelow : ScopeBelow dstScope next) :
      let res := cloneNode n vm next
      WellScopedNode dstScope res.1 ∧
      MapInScope (addScope srcScope (nodeOut n)) (addScope dstScope (nodeOut res.1)) res.2.1 ∧
      ScopeBelow (addScope dstScope (nodeOut res.1)) res.2.2 := by
    cases n with
    | const _ _ => exact ⟨trivial, mapInScope_extend hMap, scopeBelow_add hBelow⟩
    | binOp _ lhs rhs _ =>
      rcases hWs with ⟨hl, hr⟩
      exact ⟨⟨hMap lhs hl, hMap rhs hr⟩, mapInScope_extend hMap, scopeBelow_add hBelow⟩
    | callFastMath _ _ arg _ => exact ⟨hMap arg hWs, mapInScope_extend hMap, scopeBelow_add hBelow⟩
    | gamma cond tp tBody tRes ep eBody eRes _ =>
      rcases hWs with ⟨hc, hTws, hTres, hEws, hEres⟩
      have ⟨hTws', hTmap', _⟩ := clone_preserves_wellscoped_block tBody (addScope srcScope tp)
        (addScope dstScope next) (updateMap vm tp next) (next + 1) hTws (mapInScope_extend hMap) (scopeBelow_add hBelow)
      let n1 := (cloneBlock tBody (updateMap vm tp next) (next + 1)).2.2
      have hBelow1 : ScopeBelow dstScope n1 := scopeBelow_mono hBelow
        (by have := clone_next_ge_block tBody (updateMap vm tp next) (next + 1); omega)
      have ⟨hEws', hEmap', _⟩ := clone_preserves_wellscoped_block eBody (addScope srcScope ep)
        (addScope dstScope n1) (updateMap vm ep n1) (n1 + 1) hEws (mapInScope_extend hMap) (scopeBelow_add hBelow1)
      have hBelow2 : ScopeBelow dstScope (cloneBlock eBody (updateMap vm ep n1) (n1 + 1)).2.2 :=
        scopeBelow_mono hBelow1 (by have := clone_next_ge_block eBody (updateMap vm ep n1) (n1 + 1); omega)
      exact ⟨⟨hMap cond hc, hTws', hTmap' tRes hTres, hEws', hEmap' eRes hEres⟩,
        mapInScope_extend hMap, scopeBelow_add hBelow2⟩
    | theta init lp body condVar nextVar _ =>
      rcases hWs with ⟨hi, hBws, hCond, hNextV⟩
      have ⟨hBws', hBmap', _⟩ := clone_preserves_wellscoped_block body (addScope srcScope lp)
        (addScope dstScope next) (updateMap vm lp next) (next + 1) hBws (mapInScope_extend hMap) (scopeBelow_add hBelow)
      have hBelow1 : ScopeBelow dstScope (cloneBlock body (updateMap vm lp next) (next + 1)).2.2 :=
        scopeBelow_mono hBelow (by have := clone_next_ge_block body (updateMap vm lp next) (next + 1); omega)
      exact ⟨⟨hMap init hi, hBws', hBmap' condVar hCond, hBmap' nextVar hNextV⟩,
        mapInScope_extend hMap, scopeBelow_add hBelow1⟩
  /-- Theorem 4b: `cloneBlock` preserves exact SSA dominance (`WellScopedBlock`) across sequences. -/
  theorem clone_preserves_wellscoped_block (b : RvsdgBlock) (srcScope dstScope : Scope)
      (vm : ValMap) (next : Nat) (hWs : WellScopedBlock srcScope b)
      (hMap : MapInScope srcScope dstScope vm) (hBelow : ScopeBelow dstScope next) :
      let res := cloneBlock b vm next
      WellScopedBlock dstScope res.1 ∧
      MapInScope (postScope srcScope b) (postScope dstScope res.1) res.2.1 ∧
      ScopeBelow (postScope dstScope res.1) res.2.2 := by
    cases b with
    | nil => exact ⟨trivial, hMap, hBelow⟩
    | cons hd tl =>
      rcases hWs with ⟨hHd, hTl⟩
      have ⟨hHd', hMap1, hBelow1⟩ := clone_preserves_wellscoped_node hd srcScope dstScope vm next hHd hMap hBelow
      have ⟨hTl', hMap2, hBelow2⟩ := clone_preserves_wellscoped_block tl (addScope srcScope (nodeOut hd))
        (addScope dstScope (nodeOut (cloneNode hd vm next).1))
        (cloneNode hd vm next).2.1 (cloneNode hd vm next).2.2 hTl hMap1 hBelow1
      exact ⟨⟨hHd', hTl'⟩, hMap2, hBelow2⟩
end
/-- info: 'ZedVerify.InlineSmallGammaFastmath.clone_preserves_wellscoped_node' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.InlineSmallGammaFastmath.clone_preserves_wellscoped_node
/-- info: 'ZedVerify.InlineSmallGammaFastmath.clone_preserves_wellscoped_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.InlineSmallGammaFastmath.clone_preserves_wellscoped_block
mutual
  /-- Theorem 5a: `cloneNode` preserves every `@approx` / strict-IEEE tag in exact order. -/
  theorem clone_preserves_float_tags_node (n : RvsdgNode) (vm : ValMap) (next : Nat) :
      floatTagsNode (cloneNode n vm next).1 = floatTagsNode n := by
    cases n with
    | const _ _ | callFastMath _ _ _ _ => rfl
    | binOp op _ _ _ => cases op <;> rfl
    | gamma _ _ tBody _ _ eBody _ _ =>
      simp only [cloneNode, floatTagsNode]
      rw [clone_preserves_float_tags_block tBody, clone_preserves_float_tags_block eBody]
    | theta _ _ body _ _ _ =>
      simp only [cloneNode, floatTagsNode]; exact clone_preserves_float_tags_block body _ _
  /-- Theorem 5b: `cloneBlock` preserves every `@approx` / strict-IEEE tag across regions. -/
  theorem clone_preserves_float_tags_block (b : RvsdgBlock) (vm : ValMap) (next : Nat) :
      floatTagsBlock (cloneBlock b vm next).1 = floatTagsBlock b := by
    cases b with
    | nil => rfl
    | cons hd tl =>
      simp only [cloneBlock, floatTagsBlock]
      rw [clone_preserves_float_tags_node hd, clone_preserves_float_tags_block tl]
end
/-- info: 'ZedVerify.InlineSmallGammaFastmath.clone_preserves_float_tags_node' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.InlineSmallGammaFastmath.clone_preserves_float_tags_node
/-- info: 'ZedVerify.InlineSmallGammaFastmath.clone_preserves_float_tags_block' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.InlineSmallGammaFastmath.clone_preserves_float_tags_block
mutual
  /-- Theorem 6a: Exact semantic preservation for `cloneNode` across nested `Gamma`, `Theta`, and fast-math ops. -/
  theorem clone_preserves_semantics_node (fuel : Nat) (n : RvsdgNode)
      (srcScope dstScope : Scope) (vm : ValMap) (next : Nat) (srcEnv dstEnv : Env)
      (hWs : WellScopedNode srcScope n) (hMap : MapInScope srcScope dstScope vm)
      (hBelow : ScopeBelow dstScope next) (hAgree : EnvAgree srcScope vm srcEnv dstEnv) :
      let res := cloneNode n vm next
      EnvAgree (addScope srcScope (nodeOut n)) res.2.1 (evalNode fuel srcEnv n) (evalNode fuel dstEnv res.1) := by
    cases n with
    | const _ _ => simp only [cloneNode, nodeOut, evalNode]; exact envAgree_extend_fresh hAgree hMap hBelow
    | binOp _ lhs rhs _ =>
      rcases hWs with ⟨hl, hr⟩; simp only [cloneNode, nodeOut, evalNode, hAgree lhs hl, hAgree rhs hr]
      exact envAgree_extend_fresh hAgree hMap hBelow
    | callFastMath _ _ arg _ =>
      simp only [cloneNode, nodeOut, evalNode, hAgree arg hWs]; exact envAgree_extend_fresh hAgree hMap hBelow
    | gamma cond tp tBody tRes ep eBody eRes _ =>
      rcases hWs with ⟨hc, hTws, hTres, hEws, hEres⟩
      let n1 := (cloneBlock tBody (updateMap vm tp next) (next + 1)).2.2
      have hBelow1 : ScopeBelow dstScope n1 := scopeBelow_mono hBelow
        (by have := clone_next_ge_block tBody (updateMap vm tp next) (next + 1); omega)
      have hBelow2 : ScopeBelow dstScope (cloneBlock eBody (updateMap vm ep n1) (n1 + 1)).2.2 :=
        scopeBelow_mono hBelow1 (by have := clone_next_ge_block eBody (updateMap vm ep n1) (n1 + 1); omega)
      simp only [cloneNode, nodeOut, evalNode, hAgree cond hc]
      by_cases hBranch : (srcEnv cond != 0) = true
      · simp only [hBranch, ↓reduceIte]
        have hT := clone_preserves_semantics_block fuel tBody (addScope srcScope tp) (addScope dstScope next)
          (updateMap vm tp next) (next + 1) (updateEnv srcEnv tp (srcEnv cond)) (updateEnv dstEnv next (srcEnv cond))
          hTws (mapInScope_extend hMap) (scopeBelow_add hBelow)
          (envAgree_extend_fresh (val := srcEnv cond) (k := tp) hAgree hMap hBelow)
        rw [hT tRes hTres]; exact envAgree_extend_fresh hAgree hMap hBelow2
      · simp only [hBranch, Bool.false_eq_true, ↓reduceIte]
        have hE := clone_preserves_semantics_block fuel eBody (addScope srcScope ep) (addScope dstScope n1)
          (updateMap vm ep n1) (n1 + 1) (updateEnv srcEnv ep (srcEnv cond)) (updateEnv dstEnv n1 (srcEnv cond))
          hEws (mapInScope_extend hMap) (scopeBelow_add hBelow1)
          (envAgree_extend_fresh (val := srcEnv cond) (k := ep) hAgree hMap hBelow1)
        rw [hE eRes hEres]; exact envAgree_extend_fresh hAgree hMap hBelow2
    | theta init lp body condVar nextVar _ =>
      rcases hWs with ⟨hi, hBws, hCond, hNextV⟩
      have hBelow1 : ScopeBelow dstScope (cloneBlock body (updateMap vm lp next) (next + 1)).2.2 :=
        scopeBelow_mono hBelow (by have := clone_next_ge_block body (updateMap vm lp next) (next + 1); omega)
      have hLoop := clone_preserves_semantics_theta fuel body condVar nextVar lp next
        srcScope dstScope vm srcEnv dstEnv (srcEnv init) hBws hCond hNextV hMap hBelow hAgree
      simp only [cloneNode, nodeOut, evalNode, hAgree init hi]; rw [hLoop]
      exact envAgree_extend_fresh hAgree hMap hBelow1
  /-- Theorem 6b: Exact semantic preservation for `cloneBlock`. -/
  theorem clone_preserves_semantics_block (fuel : Nat) (b : RvsdgBlock)
      (srcScope dstScope : Scope) (vm : ValMap) (next : Nat) (srcEnv dstEnv : Env)
      (hWs : WellScopedBlock srcScope b) (hMap : MapInScope srcScope dstScope vm)
      (hBelow : ScopeBelow dstScope next) (hAgree : EnvAgree srcScope vm srcEnv dstEnv) :
      let res := cloneBlock b vm next
      EnvAgree (postScope srcScope b) res.2.1 (evalBlock fuel srcEnv b) (evalBlock fuel dstEnv res.1) := by
    cases b with
    | nil => simp only [cloneBlock, postScope, evalBlock]; exact hAgree
    | cons hd tl =>
      rcases hWs with ⟨hHd, hTl⟩
      have ⟨_, hMap1, hBelow1⟩ := clone_preserves_wellscoped_node hd srcScope dstScope vm next hHd hMap hBelow
      have hA1 := clone_preserves_semantics_node fuel hd srcScope dstScope vm next srcEnv dstEnv hHd hMap hBelow hAgree
      simp only [cloneBlock, postScope, evalBlock]
      exact clone_preserves_semantics_block fuel tl (addScope srcScope (nodeOut hd))
        (addScope dstScope (nodeOut (cloneNode hd vm next).1)) (cloneNode hd vm next).2.1 (cloneNode hd vm next).2.2
        (evalNode fuel srcEnv hd) (evalNode fuel dstEnv (cloneNode hd vm next).1) hTl hMap1 hBelow1 hA1
  /-- Theorem 6c: Exact semantic preservation for fuel-bounded `Theta` loop iteration. -/
  theorem clone_preserves_semantics_theta (fuel : Nat) (body : RvsdgBlock)
      (condVar nextVar lp next : Nat) (srcScope dstScope : Scope) (vm : ValMap) (srcEnv dstEnv : Env) (acc : Int)
      (hBws : WellScopedBlock (addScope srcScope lp) body) (hCond : postScope (addScope srcScope lp) body condVar = true)
      (hNextV : postScope (addScope srcScope lp) body nextVar = true) (hMap : MapInScope srcScope dstScope vm)
      (hBelow : ScopeBelow dstScope next) (hAgree : EnvAgree srcScope vm srcEnv dstEnv) :
      let bRes := cloneBlock body (updateMap vm lp next) (next + 1)
      evalTheta fuel dstEnv next bRes.1 (bRes.2.1 condVar) (bRes.2.1 nextVar) acc =
      evalTheta fuel srcEnv lp body condVar nextVar acc := by
    cases fuel with
    | zero => simp [evalTheta]
    | succ k =>
      simp only [evalTheta]
      have hStep := clone_preserves_semantics_block k body (addScope srcScope lp) (addScope dstScope next)
        (updateMap vm lp next) (next + 1) (updateEnv srcEnv lp acc) (updateEnv dstEnv next acc)
        hBws (mapInScope_extend hMap) (scopeBelow_add hBelow)
        (envAgree_extend_fresh (val := acc) (k := lp) hAgree hMap hBelow)
      rw [hStep condVar hCond, hStep nextVar hNextV]
      by_cases hLoop : (evalBlock k (updateEnv srcEnv lp acc) body condVar != 0) = true
      · simp only [hLoop, ↓reduceIte]
        exact clone_preserves_semantics_theta k body condVar nextVar lp next srcScope dstScope vm
          srcEnv dstEnv (evalBlock k (updateEnv srcEnv lp acc) body nextVar) hBws hCond hNextV hMap hBelow hAgree
      · simp only [hLoop, Bool.false_eq_true, ↓reduceIte]
end
/-- info: 'ZedVerify.InlineSmallGammaFastmath.clone_preserves_semantics_node' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.InlineSmallGammaFastmath.clone_preserves_semantics_node
/-- info: 'ZedVerify.InlineSmallGammaFastmath.clone_preserves_semantics_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.InlineSmallGammaFastmath.clone_preserves_semantics_block
/-- info: 'ZedVerify.InlineSmallGammaFastmath.clone_preserves_semantics_theta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.InlineSmallGammaFastmath.clone_preserves_semantics_theta

/-! ### 5. Prelude Fast-Math Wrapper & Eligibility Gate Preservation (`zed/selfhost/opt/inline_small.zed`) -/
inductive CalleeEligibility where | eligible (nodes : Nat) | recursive | impureOrSpecial | tooLarge deriving DecidableEq, Repr
/-- Exact bitmask check from `zed/selfhost/opt/inline_small.zed` (`[0x3, 0x1c, 0x1e0, 0xe20]`). -/
def isPreludeMathCore (mask : Nat) : Bool :=
  ((mask &&& 0x3) == 0x3) || ((mask &&& 0x1c) == 0x1c) || ((mask &&& 0x1e0) == 0x1e0) || ((mask &&& 0xe20) == 0xe20)
/-- Exact prelude fast-math wrapper detector from `zed/selfhost/opt/inline_small.zed`. -/
def isPreludeFastMathWrapper (oneFloatIO isMathSqrt onlyGuardPrims : Bool) (calleeMask : Nat) : Bool :=
  oneFloatIO && (isMathSqrt || (onlyGuardPrims && isPreludeMathCore calleeMask))
def thetaNestingAllowed (thetaDepth : Nat) : Bool := decide (thetaDepth < 1)
def classifyCallee (isRecursive isBaseSpecial isPreludeWrapper : Bool)
    (nodes gammas thetas maxNodes maxGammas maxThetas : Nat) : CalleeEligibility :=
  if isRecursive then .recursive
  else if isBaseSpecial || isPreludeWrapper then .impureOrSpecial
  else if thetas > maxThetas then if maxThetas == 0 then .impureOrSpecial else .tooLarge
  else if nodes > maxNodes || gammas > maxGammas then .tooLarge
  else .eligible nodes
def canInlineCall (callerCryptosafe calleeCryptosafe : Bool) (elig : CalleeEligibility) : Bool :=
  if callerCryptosafe != calleeCryptosafe then false
  else match elig with | .eligible _ => true | _ => false
/-- Theorem 7: Any detected prelude fast-math wrapper is never eligible for inlining. -/
theorem prelude_fast_math_wrapper_never_inlined
    (isRec isBaseSpecial callerCs calleeCs oneFloatIO isMathSqrt onlyGuardPrims : Bool)
    (calleeMask nodes gammas thetas maxN maxG maxT : Nat)
    (hWrap : isPreludeFastMathWrapper oneFloatIO isMathSqrt onlyGuardPrims calleeMask = true) :
    canInlineCall callerCs calleeCs (classifyCallee isRec isBaseSpecial
      (isPreludeFastMathWrapper oneFloatIO isMathSqrt onlyGuardPrims calleeMask)
      nodes gammas thetas maxN maxG maxT) = false := by
  rw [hWrap]; cases isRec <;> cases isBaseSpecial <;> cases callerCs <;> cases calleeCs <;>
    simp [classifyCallee, canInlineCall]
/-- info: 'ZedVerify.InlineSmallGammaFastmath.prelude_fast_math_wrapper_never_inlined' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.InlineSmallGammaFastmath.prelude_fast_math_wrapper_never_inlined
/-- Theorem 8: Mismatched `@cryptosafe` boundaries are strictly rejected by `canInlineCall`. -/
theorem cryptosafe_mismatch_never_inlined (callerCs calleeCs : Bool) (elig : CalleeEligibility)
    (hne : callerCs ≠ calleeCs) : canInlineCall callerCs calleeCs elig = false := by
  cases callerCs <;> cases calleeCs <;> simp_all [canInlineCall]
/-- info: 'ZedVerify.InlineSmallGammaFastmath.cryptosafe_mismatch_never_inlined' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.InlineSmallGammaFastmath.cryptosafe_mismatch_never_inlined
/-- Theorem 9: Nested `Theta` loops (`thetaDepth ≥ 1`) are rejected (`zed/selfhost/opt/inline_small.zed`). -/
theorem nested_theta_rejected (d : Nat) (hd : d ≥ 1) : thetaNestingAllowed d = false := by
  simp only [thetaNestingAllowed, decide_eq_false_iff_not]; omega
/-- info: 'ZedVerify.InlineSmallGammaFastmath.nested_theta_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.InlineSmallGammaFastmath.nested_theta_rejected

/-! ### 6. Negative Controls (Counterexamples Proving Soundness Fails if Preconditions Are Dropped) -/
def cloneGammaSharedBug (cond tp tRes ep eRes : Nat) (tBody eBody : RvsdgBlock) (vm : ValMap) (next : Nat) : RvsdgNode :=
  let (tBody', tVm, n1) := cloneBlock tBody (updateMap vm tp next) (next + 1)
  let (eBody', eVm, n2) := cloneBlock eBody (updateMap tVm ep n1) (n1 + 1)
  .gamma (vm cond) next tBody' (tVm tRes) n1 eBody' (eVm eRes) n2
def sampleGamma : RvsdgNode := .gamma 1 2 (.cons (.const 10 0) .nil) 0 3 .nil 0 4
def sampleScope : Scope := fun v => v == 0 || v == 1
def sampleEnv : Env := fun v => if v == 0 then 1 else 0
/-- Theorem 10 (Negative Control 1): Shared mutable `val_map` across `Gamma` arms corrupts SSA bindings
    (violates `WellScopedNode` AND produces wrong value), while arm-isolated `cloneNode` is sound. -/
theorem neg_ctrl_shared_valmap_corrupts_gamma_ssa :
    let buggy := cloneGammaSharedBug 1 2 0 3 0 (.cons (.const 10 0) .nil) .nil id 10
    let fixed := (cloneNode sampleGamma id 10).1
    ¬ WellScopedNode sampleScope buggy ∧
    evalNode 1 sampleEnv buggy (nodeOut buggy) ≠ evalNode 1 sampleEnv sampleGamma 4 ∧
    WellScopedNode sampleScope fixed ∧
    evalNode 1 sampleEnv fixed (nodeOut fixed) = evalNode 1 sampleEnv sampleGamma 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hWs; rcases hWs with ⟨_, _, _, _, hEres⟩; simp [postScope, addScope, sampleScope, updateMap] at hEres
  · simp [cloneGammaSharedBug, sampleGamma, cloneBlock, cloneNode, nodeOut, evalNode, evalBlock, sampleEnv, updateMap, updateEnv]
  · simp [sampleGamma, cloneNode, cloneBlock, nodeOut, WellScopedNode, WellScopedBlock, postScope, addScope, sampleScope, updateMap]
  · simp [sampleGamma, cloneNode, cloneBlock, nodeOut, evalNode, evalBlock, sampleEnv, updateMap, updateEnv]
/-- info: 'ZedVerify.InlineSmallGammaFastmath.neg_ctrl_shared_valmap_corrupts_gamma_ssa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.InlineSmallGammaFastmath.neg_ctrl_shared_valmap_corrupts_gamma_ssa
/-- Theorem 11 (Negative Control 2): Dropping/downgrading `.strictIEEE` to `.approxFastMath` breaks semantics. -/
theorem neg_ctrl_dropped_float_mode_breaks_ieee_semantics :
    evalFastMath .strictIEEE 7 ≠ evalFastMath .approxFastMath 7 ∧
    evalOp (.fma .strictIEEE) 3 4 ≠ evalOp (.fma .approxFastMath) 3 4 := by decide
/-- info: 'ZedVerify.InlineSmallGammaFastmath.neg_ctrl_dropped_float_mode_breaks_ieee_semantics' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.InlineSmallGammaFastmath.neg_ctrl_dropped_float_mode_breaks_ieee_semantics
/-- Theorem 12 (Negative Control 3): Omitting `isPreludeFastMathWrapper` from `special` allows inlining a math wrapper. -/
theorem neg_ctrl_dropped_prelude_wrapper_guard_inlines_math :
    isPreludeFastMathWrapper true false true 0x3 = true ∧
    canInlineCall false false (classifyCallee false false false 4 0 0 48 4 1) = true ∧
    canInlineCall false false (classifyCallee false false true 4 0 0 48 4 1) = false := by decide
/-- info: 'ZedVerify.InlineSmallGammaFastmath.neg_ctrl_dropped_prelude_wrapper_guard_inlines_math' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.InlineSmallGammaFastmath.neg_ctrl_dropped_prelude_wrapper_guard_inlines_math
/-- Theorem 13 (Negative Control 4): Dropping the `@cryptosafe` parity check allows cross-boundary inlining. -/
theorem neg_ctrl_dropped_cryptosafe_guard_allows_mismatch :
    canInlineCall true false (.eligible 4) = false ∧ canInlineCall true true (.eligible 4) = true := by decide
/-- info: 'ZedVerify.InlineSmallGammaFastmath.neg_ctrl_dropped_cryptosafe_guard_allows_mismatch' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.InlineSmallGammaFastmath.neg_ctrl_dropped_cryptosafe_guard_allows_mismatch
/-- Theorem 14 (Negative Control 5): Dropping `ScopeBelow dstScope next` (non-fresh allocator) clobbers live SSA bindings. -/
theorem neg_ctrl_non_fresh_allocator_clobbers_live_ssa :
    let srcBlock := RvsdgBlock.cons (.const 99 5) (.cons (.binOp .add 0 5 6) .nil)
    let badClone := (cloneBlock srcBlock id 0).1
    evalBlock 1 sampleEnv badClone 1 ≠ evalBlock 1 sampleEnv srcBlock 6 := by
  simp [cloneBlock, cloneNode, evalBlock, evalNode, evalOp, sampleEnv, updateMap, updateEnv]
/-- info: 'ZedVerify.InlineSmallGammaFastmath.neg_ctrl_non_fresh_allocator_clobbers_live_ssa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.InlineSmallGammaFastmath.neg_ctrl_non_fresh_allocator_clobbers_live_ssa

end ZedVerify.InlineSmallGammaFastmath
