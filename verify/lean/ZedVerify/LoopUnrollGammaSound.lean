/-
  ZedVerify.LoopUnrollGammaSound — Zero-Trust Lean 4 Soundness Proofs (Wave 5D-7):
  Counted `Theta` `2x`/`4x` loop unrolling (`zed/selfhost/opt/loop_unroll/{analyze,rewrite}.zed`):
  (a) Exact `has_bulk = (i0 + u ≤ n)` bulk + `need_rem = (!has_bulk || i_mid < n)` epilogue equivalence.
  (b) `GammaBranch` `LoadParam { index }` scoping against `br.params[index]` (NOT enclosing `ThetaBody`).
  (c) Outer `ThetaBody`-captured value preservation across `Gamma` cloning (`bmap = vmap.clone()`).
  (d) Multi-output (`zip snap.outputs new_outs`) & nested `Gamma` cloning + `u`-fold `ThetaBody` unrolling.
  (e) Fail-closed guards (`@cryptosafe`, `depth > 4`, non-unit stride, variant bound, impure ops).
-/
namespace ZedVerify.LoopUnrollGammaSound
/-! ## Part 1: Counted `Theta` Semantics & Bulk (`2x`/`4x`) + Scalar Epilogue Equivalence -/
def iterN {α : Type} (f : α → α) : Nat → α → α | 0, s => s | k + 1, s => iterN f k (f s)
private theorem iterN_add {α : Type} (f : α → α) (a b : Nat) (s : α) : iterN f (a + b) s = iterN f b (iterN f a s) := by
  induction a generalizing s with | zero => simp [iterN] | succ k ih => rw [Nat.succ_add, iterN, iterN, ih]
private theorem iv_iterN {α : Type} (iv : α → Int) (step : α → α) (hstr : ∀ s, iv (step s) = iv s + 1) (k : Nat) (s : α) :
    iv (iterN step k s) = iv s + (k : Int) := by
  induction k generalizing s with | zero => simp [iterN] | succ m ih => rw [iterN, ih, hstr]; omega
def origTrips (i0 n : Int) : Nat := if n ≤ i0 + 1 then 1 else (n - i0).toNat
def execScalarTheta {α : Type} (iv : α → Int) (step : α → α) (hstr : ∀ s, iv (step s) = iv s + 1) (n : Int) (s : α) : α × Nat :=
  if _ : iv (step s) < n then let r := execScalarTheta iv step hstr n (step s); (r.1, r.2 + 1) else (step s, 1)
termination_by (n - iv s).toNat
decreasing_by have := hstr s; omega
def execBulkTheta {α : Type} (iv : α → Int) (step : α → α) (hstr : ∀ s, iv (step s) = iv s + 1)
    (u : Nat) (hu : 0 < u) (n : Int) (s : α) : α × Nat :=
  if _ : iv (iterN step u s) + (u : Int) ≤ n then let r := execBulkTheta iv step hstr u hu n (iterN step u s); (r.1, r.2 + u) else (iterN step u s, u)
termination_by (n - iv s).toNat
decreasing_by have := iv_iterN iv step hstr u s; omega
def execUnrolled {α : Type} (iv : α → Int) (step : α → α) (hstr : ∀ s, iv (step s) = iv s + 1)
    (u : Nat) (hu : 0 < u) (n : Int) (s0 : α) : α × Nat :=
  let hb := decide (iv s0 + (u : Int) ≤ n)
  let mid := if hb then execBulkTheta iv step hstr u hu n s0 else (s0, 0)
  let fin := if (!hb) || decide (iv mid.1 < n) then execScalarTheta iv step hstr n mid.1 else (mid.1, 0)
  (fin.1, mid.2 + fin.2)
/-- Theorem 1: Original scalar `Theta` executes `origTrips (iv s) n` iterations exactly. -/
theorem execScalarTheta_spec {α : Type} (iv : α → Int) (step : α → α) (hstr : ∀ s, iv (step s) = iv s + 1) (n : Int) (s : α) :
    execScalarTheta iv step hstr n s = (iterN step (origTrips (iv s) n) s, origTrips (iv s) n) := by
  rw [execScalarTheta]; have hs := hstr s; split
  · rw [execScalarTheta_spec iv step hstr n (step s),
      show origTrips (iv s) n = origTrips (iv (step s)) n + 1 by unfold origTrips; split <;> split <;> omega,
      Nat.add_comm (origTrips (iv (step s)) n) 1, iterN_add]; simp [iterN, Nat.add_comm]
  · rw [show origTrips (iv s) n = 1 by unfold origTrips; split <;> omega]; rfl
termination_by (n - iv s).toNat
decreasing_by have := hstr s; omega
/-- Theorem 2: Under `iv s + u ≤ n`, bulk `Theta` executes `u * ((n - iv s).toNat / u)` iterations. -/
theorem execBulkTheta_spec {α : Type} (iv : α → Int) (step : α → α) (hstr : ∀ s, iv (step s) = iv s + 1)
    (u : Nat) (hu : 0 < u) (n : Int) (s : α) (hbulk : iv s + (u : Int) ≤ n) :
    execBulkTheta iv step hstr u hu n s = (iterN step (u * ((n - iv s).toNat / u)) s, u * ((n - iv s).toNat / u)) := by
  rw [execBulkTheta]; have hs := iv_iterN iv step hstr u s; split
  · rename_i hc; rw [execBulkTheta_spec iv step hstr u hu n (iterN step u s) hc]
    have hdiv : (n - iv s).toNat / u = ((n - iv s).toNat - u) / u + 1 := by
      have h := Nat.add_div_right ((n - iv s).toNat - u) hu; rwa [show (n - iv s).toNat - u + u = (n - iv s).toNat by omega] at h
    rw [show u * ((n - iv s).toNat / u) = u + u * ((n - iv (iterN step u s)).toNat / u) by
      rw [hdiv, show (n - iv (iterN step u s)).toNat = (n - iv s).toNat - u by omega, Nat.mul_add, Nat.mul_one, Nat.add_comm], iterN_add]; simp [Nat.add_comm]
  · have h1 : ((n - iv s).toNat - u) / u = 0 := Nat.div_eq_of_lt (by omega)
    have h2 := Nat.add_div_right ((n - iv s).toNat - u) hu
    rw [show (n - iv s).toNat - u + u = (n - iv s).toNat by omega, h1] at h2; rw [h2, Nat.mul_one]
termination_by (n - iv s).toNat
decreasing_by have := iv_iterN iv step hstr u s; omega
/-- Theorem 3: Exact bulk + scalar remainder epilogue equivalence & trip count for ALL `i0 n : Int`, `u > 0`. -/
theorem unrolled_bulk_rem_equiv {α : Type} (iv : α → Int) (step : α → α) (hstr : ∀ s, iv (step s) = iv s + 1)
    (u : Nat) (hu : 0 < u) (i0 n : Int) (s0 : α) (hi0 : iv s0 = i0) :
    execUnrolled iv step hstr u hu n s0 = execScalarTheta iv step hstr n s0 ∧
    (execUnrolled iv step hstr u hu n s0).2 = origTrips i0 n := by
  have heq : execUnrolled iv step hstr u hu n s0 = execScalarTheta iv step hstr n s0 := by
    unfold execUnrolled; by_cases hbulk : iv s0 + (u : Int) ≤ n
    · simp only [decide_eq_true hbulk, ↓reduceIte, Bool.not_true, Bool.false_or]
      rw [execBulkTheta_spec iv step hstr u hu n s0 hbulk, execScalarTheta_spec iv step hstr n s0]
      have hdm : u * ((n - iv s0).toNat / u) + (n - iv s0).toNat % u = (n - iv s0).toNat := Nat.div_add_mod _ u
      have hivMid := iv_iterN iv step hstr (u * ((n - iv s0).toNat / u)) s0
      have htr0 : origTrips (iv s0) n = (n - iv s0).toNat := by unfold origTrips; split <;> omega
      by_cases hrem : (n - iv s0).toNat % u = 0
      · have hmul : u * ((n - iv s0).toNat / u) = (n - iv s0).toNat := by omega
        have hnotlt : ¬ (iv (iterN step (n - iv s0).toNat s0) < n) := by rw [← hmul]; omega
        simp [hmul, hnotlt, htr0]
      · have hlt : iv (iterN step (u * ((n - iv s0).toNat / u)) s0) < n := by omega
        have htrMid : origTrips (iv (iterN step (u * ((n - iv s0).toNat / u)) s0)) n = (n - iv s0).toNat % u := by unfold origTrips; split <;> omega
        simp only [decide_eq_true hlt, ↓reduceIte, execScalarTheta_spec iv step hstr n (iterN step (u * ((n - iv s0).toNat / u)) s0)]
        rw [htrMid, ← iterN_add, hdm, htr0]
    · simp [decide_eq_false hbulk]
  exact ⟨heq, by rw [heq, execScalarTheta_spec, hi0]⟩
/-- Theorem 4: Explicit `2x`/`4x` specialization (`n ≤ i0`, `n = i0 + 1`, exact & non-multiples). -/
theorem unroll_2x_4x_exact_cases {α : Type} (iv : α → Int) (step : α → α) (hstr : ∀ s, iv (step s) = iv s + 1)
    (u : Nat) (hu : u = 2 ∨ u = 4) (i0 : Int) (s0 : α) (hi0 : iv s0 = i0) :
    have hpos : 0 < u := by omega
    (∀ n, execUnrolled iv step hstr u hpos n s0 = execScalarTheta iv step hstr n s0) ∧
    (∀ n, n ≤ i0 + 1 → (execUnrolled iv step hstr u hpos n s0).2 = 1) ∧
    (∀ m : Nat, 1 ≤ m → (execUnrolled iv step hstr u hpos (i0 + (u * m : Nat)) s0).2 = u * m) ∧
    (∀ m r : Nat, 1 ≤ m → 1 ≤ r → r < u → (execUnrolled iv step hstr u hpos (i0 + (u * m + r : Nat)) s0).2 = u * m + r) := by
  have hpos : 0 < u := by omega
  refine ⟨fun n => (unrolled_bulk_rem_equiv iv step hstr u hpos i0 n s0 hi0).1, ?_, ?_, ?_⟩
  · intro n hle; rw [(unrolled_bulk_rem_equiv iv step hstr u hpos i0 n s0 hi0).2]; unfold origTrips; simp [hle]
  · intro m hm; rw [(unrolled_bulk_rem_equiv iv step hstr u hpos i0 _ s0 hi0).2]; unfold origTrips; rcases hu with rfl | rfl <;> (split <;> omega)
  · intro m r hm hr hru; rw [(unrolled_bulk_rem_equiv iv step hstr u hpos i0 _ s0 hi0).2]; unfold origTrips; rcases hu with rfl | rfl <;> (split <;> omega)
/-- Theorem 5 (Negative): Omitting `!has_bulk` from `need_rem` breaks do-while `Theta` at `n ≤ i0`. -/
theorem neg_missing_not_has_bulk :
    let hstr : ∀ s : Int, id (s + 1) = id s + 1 := fun _ => rfl
    let buggy (n s0 : Int) : Int × Nat :=
      let mid := if decide (s0 + 4 ≤ n) then execBulkTheta id (· + 1) hstr 4 (by omega) n s0 else (s0, 0)
      if mid.1 < n then let f := execScalarTheta id (· + 1) hstr n mid.1; (f.1, mid.2 + f.2) else mid
    buggy 0 0 ≠ execScalarTheta id (· + 1) hstr 0 0 := by
  have h : execScalarTheta id (· + 1) (fun _ => rfl) 0 0 = (1, 1) := by rw [execScalarTheta_spec]; rfl
  simp [h]
/-! ## Part 2: RVSDG Region/Gamma/LoadParam Semantics & Wave 5D-7 Cloner Soundness -/
inductive PrimOp where | add | sub | mul | neg | eq | lt | le | bitAnd | bitXor | arrGet | impure (tag : Nat) deriving DecidableEq
def PrimOp.isSafeUnroll : PrimOp → Bool | .impure _ => false | _ => true
inductive Val where | int (n : Int) | bool (b : Bool) deriving DecidableEq
def valToIdx : Val → Nat | .bool false => 0 | .bool true => 1 | .int k => k.toNat
def evalPrim (o : Nat → Int → Val) : PrimOp → List Val → Val
  | .add, [.int a, .int b] => .int (a + b) | .sub, [.int a, .int b] => .int (a - b) | .mul, [.int a, .int b] => .int (a * b)
  | .neg, [.int a] => .int (-a) | .eq, [a, b] => .bool (decide (a = b)) | .lt, [.int a, .int b] => .bool (decide (a < b))
  | .le, [.int a, .int b] => .bool (decide (a ≤ b)) | .arrGet, [.int a, .int i] => o a.toNat i | _, _ => .int 0
mutual
  inductive Node where
    | constVal (outs : List Nat) (v : Val) | loadParam (outs : List Nat) (index : Nat)
    | prim (outs : List Nat) (op : PrimOp) (ins : List Nat) | gamma (outs : List Nat) (pred : Nat) (ins : List Nat) (branches : List Region)
  inductive Region where | mk (params : List Nat) (nodes : List Node) (results : List Nat)
end
def Node.outputs : Node → List Nat | .constVal o _ | .loadParam o _ | .prim o _ _ | .gamma o _ _ _ => o
def Region.params : Region → List Nat | .mk ps _ _ => ps
def Region.nodes : Region → List Node | .mk _ ns _ => ns
def Region.results : Region → List Nat | .mk _ _ rs => rs
abbrev Env := Nat → Val
def updateMap {α : Type} (m : Nat → α) (k : Nat) (v : α) : Nat → α := fun x => if x = k then v else m x
def bindZip {α : Type} (m : Nat → α) : List Nat → List α → Nat → α | k :: ks, v :: vs => bindZip (updateMap m k v) ks vs | _, _ => m
def freshIds (s : Nat) : Nat → List Nat | 0 => [] | k + 1 => s :: freshIds (s + 1) k
private theorem freshIds_len (s n : Nat) : (freshIds s n).length = n := by induction n generalizing s with | zero => rfl | succ k ih => simp [freshIds, ih]
private theorem mem_freshIds {s n x : Nat} (hx : x ∈ freshIds s n) : s ≤ x ∧ x < s + n := by
  induction n generalizing s with | zero => simp [freshIds] at hx | succ k ih =>
    simp only [freshIds, List.mem_cons] at hx; rcases hx with rfl | h; { exact ⟨by omega, by omega⟩ }; { have ⟨h1, h2⟩ := ih h; exact ⟨by omega, by omega⟩ }
private theorem bindZip_not_mem {α : Type} (m : Nat → α) (ks : List Nat) (vs : List α) {x : Nat} (hx : x ∉ ks) : bindZip m ks vs x = m x := by
  induction ks generalizing m vs with | nil => rfl | cons k ks ih => cases vs with | nil => rfl | cons v vs =>
    simp only [List.mem_cons, not_or] at hx; rw [bindZip, ih _ vs hx.2, updateMap, ite_eq_right hx.1]
private theorem bindZip_freshIds_map {α : Type} (m : Nat → α) (s : Nat) (vs : List α) : (freshIds s vs.length).map (bindZip m (freshIds s vs.length) vs) = vs := by
  induction vs generalizing m s with | nil => rfl | cons v vs ih =>
    simp only [List.length_cons, freshIds, List.map_cons, bindZip]
    rw [bindZip_not_mem _ _ _ (fun h => by have ⟨h1, _⟩ := mem_freshIds h; omega), updateMap, ite_eq_left rfl, ih]
private theorem bindZip_freshIds_lt {α : Type} (m : Nat → α) (s : Nat) (vs : List α) {x : Nat} (hx : x < s) :
    bindZip m (freshIds s vs.length) vs x = m x := bindZip_not_mem m _ vs (fun h => by have ⟨h1, _⟩ := mem_freshIds h; omega)
mutual
  def evalRegion (o : Nat → Int → Val) (outer : Env) (args : List Val) : Region → List Val | .mk ps ns rs => rs.map (evalNodes o ps (bindZip outer ps args) ns)
  termination_by r => sizeOf r
  def evalNodes (o : Nat → Int → Val) (rp : List Nat) (env : Env) : List Node → Env | [] => env | nd :: nds => evalNodes o rp (bindZip env nd.outputs (evalNode o rp env nd)) nds
  termination_by nds => sizeOf nds
  def evalNode (o : Nat → Int → Val) (rp : List Nat) (env : Env) : Node → List Val
    | .constVal _ v => [v] | .loadParam _ idx => [match rp[idx]? with | some p => env p | none => .int 0]
    | .prim _ op ins => [evalPrim o op (ins.map env)] | .gamma outs pred ins brs => evalBranchList o env (ins.map env) outs.length (valToIdx (env pred)) brs
  termination_by nd => sizeOf nd
  def evalBranchList (o : Nat → Int → Val) (env : Env) (args : List Val) (ar : Nat) : Nat → List Region → List Val
    | _, [] => List.replicate ar (.int 0) | 0, br :: _ => evalRegion o env args br | k + 1, _ :: brs => evalBranchList o env args ar k brs
  termination_by _ brs => sizeOf brs
end
private theorem evalNodes_append (o : Nat → Int → Val) (rp : List Nat) (env : Env) (a b : List Node) :
    evalNodes o rp env (a ++ b) = evalNodes o rp (evalNodes o rp env a) b := by induction a generalizing env with | nil => simp [evalNodes] | cons _ _ ih => simp [evalNodes, ih]
mutual
  def cloneGammaBranch (vm : Nat → Nat) (nid : Nat) : Region → Region × Nat
    | .mk ps ns rs => let nps := freshIds nid ps.length; let (nns, bm1, n1) := cloneNodes (bindZip vm ps nps) ps (nid + ps.length) ns; (.mk nps nns (rs.map bm1), n1)
  termination_by r => sizeOf r
  def cloneBranches (vm : Nat → Nat) (nid : Nat) : List Region → List Region × Nat
    | [] => ([], nid) | br :: brs => let (b', n1) := cloneGammaBranch vm nid br; let (bs', n2) := cloneBranches vm n1 brs; (b' :: bs', n2)
  termination_by brs => sizeOf brs
  def cloneNodes (vm : Nat → Nat) (cp : List Nat) (nid : Nat) : List Node → List Node × (Nat → Nat) × Nat
    | [] => ([], vm, nid) | nd :: nds => let (em, vm1, n1) := cloneNode vm cp nid nd; let (rs, vm2, n2) := cloneNodes vm1 cp n1 nds; (em ++ rs, vm2, n2)
  termination_by nds => sizeOf nds
  def cloneNode (vm : Nat → Nat) (cp : List Nat) (nid : Nat) : Node → List Node × (Nat → Nat) × Nat
    | .constVal outs v => let no := freshIds nid outs.length; ([.constVal no v], bindZip vm outs no, nid + outs.length)
    | .loadParam outs idx => match cp[idx]? with | some p => ([], bindZip vm outs [vm p], nid) | none => ([], vm, nid)
    | .prim outs op ins => let no := freshIds nid outs.length; ([.prim no op (ins.map vm)], bindZip vm outs no, nid + outs.length)
    | .gamma outs pred ins brs => let (nbs, n1) := cloneBranches vm nid brs; let no := freshIds n1 outs.length; ([.gamma no (vm pred) (ins.map vm) nbs], bindZip vm outs no, n1 + outs.length)
  termination_by nd => sizeOf nd
end
mutual
  def RegionWF (base : Nat) : Region → Prop | .mk ps ns rs => (∀ p ∈ ps, p < base) ∧ (∀ r ∈ rs, r < base) ∧ NodesWF base ps ns
  termination_by r => sizeOf r
  def NodesWF (base : Nat) (rp : List Nat) : List Node → Prop | [] => True | nd :: nds => NodeWF base rp nd ∧ NodesWF base rp nds
  termination_by nds => sizeOf nds
  def NodeWF (base : Nat) (rp : List Nat) : Node → Prop
    | .constVal outs _ => outs.length = 1 ∧ ∀ o ∈ outs, o < base | .loadParam outs idx => outs.length = 1 ∧ idx < rp.length ∧ ∀ o ∈ outs, o < base
    | .prim outs _ ins => outs.length = 1 ∧ (∀ o ∈ outs, o < base) ∧ (∀ i ∈ ins, i < base)
    | .gamma outs pred ins brs => (∀ o ∈ outs, o < base) ∧ pred < base ∧ (∀ i ∈ ins, i < base) ∧ BranchesWF base ins.length outs.length brs
  termination_by nd => sizeOf nd
  def BranchesWF (base arIn arOut : Nat) : List Region → Prop | [] => True | br :: brs => br.params.length = arIn ∧ br.results.length = arOut ∧ RegionWF base br ∧ BranchesWF base arIn arOut brs
  termination_by brs => sizeOf brs
end
def MapBounded (vm : Nat → Nat) (base nid : Nat) : Prop := ∀ x, x < base → vm x < nid
def EnvAgree (vm : Nat → Nat) (oe ne : Env) (base : Nat) : Prop := ∀ x, x < base → ne (vm x) = oe x
private theorem mb_upd {vm : Nat → Nat} {base nid k c : Nat} (hmb : MapBounded vm base nid) (hc : c < nid) : MapBounded (updateMap vm k c) base nid :=
  fun x hx => by unfold updateMap; by_cases h : x = k; { simp [h, hc] }; { simp [h, hmb x hx] }
private theorem ea_upd {vm : Nat → Nat} {oe ne : Env} {base k c : Nat} {v : Val} (hea : EnvAgree vm oe ne base) (hcv : ne c = v) :
    EnvAgree (updateMap vm k c) (updateMap oe k v) ne base := fun x hx => by unfold updateMap; by_cases h : x = k; { simp [h, hcv] }; { simp [h, hea x hx] }
private theorem bindZip_fresh_step {vm : Nat → Nat} {oe ne : Env} {base nid : Nat}
    (ks : List Nat) (vs : List Val) (hlen : ks.length = vs.length) (hmb : MapBounded vm base nid) (hea : EnvAgree vm oe ne base) :
    MapBounded (bindZip vm ks (freshIds nid ks.length)) base (nid + ks.length) ∧
    EnvAgree (bindZip vm ks (freshIds nid ks.length)) (bindZip oe ks vs) (bindZip ne (freshIds nid ks.length) vs) base ∧
    (∀ x, x < nid → bindZip ne (freshIds nid ks.length) vs x = ne x) := by
  induction ks generalizing vm oe ne nid vs with
  | nil => cases vs with | nil => exact ⟨hmb, hea, fun _ _ => rfl⟩ | cons _ _ => cases hlen
  | cons k ks ih => cases vs with | nil => cases hlen | cons v vs =>
      simp only [List.length_cons] at hlen ⊢; simp only [freshIds, bindZip]
      have hmb1 := mb_upd (fun x hx => Nat.lt_succ_of_lt (hmb x hx)) (Nat.lt_succ_self nid) (k := k)
      have hea1 : EnvAgree (updateMap vm k nid) (updateMap oe k v) (updateMap ne nid v) base := fun x hx => by
        unfold updateMap; by_cases h : x = k; { simp [h] }; { have hne := Nat.ne_of_lt (hmb x hx); simp [h, hne, hea x hx] }
      have ⟨h1, h2, h3⟩ := ih vs (Nat.succ.inj hlen) hmb1 hea1
      rw [show nid + 1 + ks.length = nid + (ks.length + 1) by omega] at h1
      exact ⟨h1, h2, fun x hx => by rw [h3 x (by omega), updateMap, ite_eq_right (by omega)]⟩
private theorem evalBranchList_len (o : Nat → Int → Val) (env : Env) (args : List Val) (base arIn arOut idx : Nat) (brs : List Region)
    (hwf : BranchesWF base arIn arOut brs) : (evalBranchList o env args arOut idx brs).length = arOut := by
  induction brs generalizing idx with | nil => simp [evalBranchList] | cons br brs ih =>
    simp only [BranchesWF] at hwf; cases idx with
    | zero => cases br with | mk _ _ _ => simp only [evalBranchList, evalRegion, List.length_map]; exact hwf.2.1
    | succ k => simp only [evalBranchList]; exact ih k hwf.2.2.2
private theorem map_env_agree {vm : Nat → Nat} {oe ne : Env} {base : Nat} (hea : EnvAgree vm oe ne base)
    (xs : List Nat) (hxs : ∀ x ∈ xs, x < base) : (xs.map vm).map ne = xs.map oe := by
  induction xs with | nil => rfl | cons x xs ih => simp only [List.map_cons]; rw [hea x (hxs x (List.mem_cons_self ..)), ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))]
mutual
  /-- Theorem 6a: Single-node cloning soundness (`Const`, `LoadParam`, `Prim`, multi-output & nested `Gamma`). -/
  theorem cloneNode_sound (o : Nat → Int → Val) (base : Nat) (rp dstP : List Nat) (vm : Nat → Nat) (oe ne : Env) (nid : Nat) (nd : Node)
      (hp : ∀ p ∈ rp, p < base) (hwf : NodeWF base rp nd) (hmb : MapBounded vm base nid) (hea : EnvAgree vm oe ne base) :
      let r := cloneNode vm rp nid nd
      nid ≤ r.2.2 ∧ MapBounded r.2.1 base r.2.2 ∧
      EnvAgree r.2.1 (bindZip oe nd.outputs (evalNode o rp oe nd)) (evalNodes o dstP ne r.1) base ∧ (∀ x, x < nid → evalNodes o dstP ne r.1 x = ne x) := by
    cases nd with
    | constVal outs v => simp only [NodeWF] at hwf; simp only [cloneNode, Node.outputs, evalNode, evalNodes]; exact ⟨by omega, bindZip_fresh_step outs [v] hwf.1 hmb hea⟩
    | loadParam outs idx =>
      simp only [NodeWF] at hwf; rcases hwf with ⟨hlen, hidx, _⟩
      have hgp : rp[idx]? = some rp[idx] := List.getElem?_eq_getElem hidx; have hpLt := hp _ (List.getElem_mem hidx)
      cases outs with | nil => cases hlen | cons a as => cases as with | cons _ _ => cases hlen | nil =>
        simp only [cloneNode, hgp, Node.outputs, evalNode, evalNodes, bindZip]
        exact ⟨Nat.le_refl _, mb_upd hmb (hmb _ hpLt), ea_upd hea (hea _ hpLt), fun _ _ => trivial⟩
    | prim outs op ins =>
      simp only [NodeWF] at hwf; simp only [cloneNode, Node.outputs, evalNode, evalNodes]; rw [map_env_agree hea ins hwf.2.2]
      exact ⟨by omega, bindZip_fresh_step outs [evalPrim o op (ins.map oe)] hwf.1 hmb hea⟩
    | gamma outs pred ins brs =>
      simp only [NodeWF] at hwf; rcases hwf with ⟨_, hpred, hins, hbrs⟩
      have hbr := cloneBranches_sound o base vm oe ne nid (ins.map oe) ins.length outs.length brs (by simp) hbrs hmb hea
      simp only [cloneNode, Node.outputs, evalNode, evalNodes, freshIds_len]; rw [hea pred hpred, map_env_agree hea ins hins, hbr.2 (valToIdx (oe pred))]
      have hs := bindZip_fresh_step outs (evalBranchList o oe (ins.map oe) outs.length (valToIdx (oe pred)) brs)
        (evalBranchList_len o oe (ins.map oe) base ins.length outs.length (valToIdx (oe pred)) brs hbrs).symm (fun x hx => Nat.lt_of_lt_of_le (hmb x hx) hbr.1) hea
      exact ⟨by omega, hs.1, hs.2.1, fun x hx => hs.2.2 x (Nat.lt_of_lt_of_le hx hbr.1)⟩
  termination_by sizeOf nd
  /-- Theorem 6b: Node-list cloning soundness preserving `MapBounded`, `EnvAgree`, and `< nid` values. -/
  theorem cloneNodes_sound (o : Nat → Int → Val) (base : Nat) (rp dstP : List Nat) (vm : Nat → Nat) (oe ne : Env) (nid : Nat) (nds : List Node)
      (hp : ∀ p ∈ rp, p < base) (hwf : NodesWF base rp nds) (hmb : MapBounded vm base nid) (hea : EnvAgree vm oe ne base) :
      let r := cloneNodes vm rp nid nds
      nid ≤ r.2.2 ∧ MapBounded r.2.1 base r.2.2 ∧ EnvAgree r.2.1 (evalNodes o rp oe nds) (evalNodes o dstP ne r.1) base ∧ (∀ x, x < nid → evalNodes o dstP ne r.1 x = ne x) := by
    cases nds with
    | nil => simp [cloneNodes, evalNodes, hmb, hea]
    | cons nd nds =>
      simp only [NodesWF] at hwf; have h1 := cloneNode_sound o base rp dstP vm oe ne nid nd hp hwf.1 hmb hea
      have h2 := cloneNodes_sound o base rp dstP (cloneNode vm rp nid nd).2.1 (bindZip oe nd.outputs (evalNode o rp oe nd))
        (evalNodes o dstP ne (cloneNode vm rp nid nd).1) (cloneNode vm rp nid nd).2.2 nds hp hwf.2 h1.2.1 h1.2.2.1
      simp only [cloneNodes, evalNodes, evalNodes_append]
      exact ⟨Nat.le_trans h1.1 h2.1, h2.2.1, h2.2.2.1, fun x hx => by rw [h2.2.2.2 x (Nat.lt_of_lt_of_le hx h1.1), h1.2.2.2 x hx]⟩
  termination_by sizeOf nds
  /-- Theorem 6c: `GammaBranch` cloning soundness (local `br.params`, outer `vmap`, multi-output results). -/
  theorem cloneGammaBranch_sound (o : Nat → Int → Val) (base : Nat) (vm : Nat → Nat) (oe ne : Env) (nid : Nat) (args : List Val)
      (br : Region) (hlen : br.params.length = args.length) (hwf : RegionWF base br) (hmb : MapBounded vm base nid) (hea : EnvAgree vm oe ne base) :
      let r := cloneGammaBranch vm nid br; nid ≤ r.2 ∧ evalRegion o ne args r.1 = evalRegion o oe args br := by
    cases br with | mk ps ns rs =>
      simp only [Region.params] at hlen; simp only [RegionWF] at hwf; rcases hwf with ⟨hp, hres, hnds⟩
      have hb := bindZip_fresh_step ps args hlen hmb hea
      have hcl := cloneNodes_sound o base ps (freshIds nid ps.length) (bindZip vm ps (freshIds nid ps.length))
        (bindZip oe ps args) (bindZip ne (freshIds nid ps.length) args) (nid + ps.length) ns hp hnds hb.1 hb.2.1
      simp only [cloneGammaBranch, evalRegion]; exact ⟨Nat.le_trans (Nat.le_add_right _ _) hcl.1, map_env_agree hcl.2.2.1 rs hres⟩
  termination_by sizeOf br
  /-- Theorem 6d: Branch-list cloning soundness across all branches of a `Gamma`. -/
  theorem cloneBranches_sound (o : Nat → Int → Val) (base : Nat) (vm : Nat → Nat) (oe ne : Env) (nid : Nat) (args : List Val)
      (arIn arOut : Nat) (brs : List Region) (hargs : args.length = arIn) (hwf : BranchesWF base arIn arOut brs) (hmb : MapBounded vm base nid) (hea : EnvAgree vm oe ne base) :
      let r := cloneBranches vm nid brs; nid ≤ r.2 ∧ ∀ idx, evalBranchList o ne args arOut idx r.1 = evalBranchList o oe args arOut idx brs := by
    cases brs with
    | nil => simp [cloneBranches, evalBranchList]
    | cons br brs =>
      simp only [BranchesWF] at hwf; rcases hwf with ⟨hpin, _, hbrwf, hrest⟩
      have h1 := cloneGammaBranch_sound o base vm oe ne nid args br (hpin.trans hargs.symm) hbrwf hmb hea
      have h2 := cloneBranches_sound o base vm oe ne (cloneGammaBranch vm nid br).2 args arIn arOut brs hargs hrest (fun x hx => Nat.lt_of_lt_of_le (hmb x hx) h1.1) hea
      simp only [cloneBranches]; refine ⟨Nat.le_trans h1.1 h2.1, fun idx => ?_⟩
      cases idx with | zero => simp only [evalBranchList]; exact h1.2 | succ k => simp only [evalBranchList]; exact h2.2 k
  termination_by sizeOf brs
end
/-- Theorem 7 (Spec b): `LoadParam { index }` inside `GammaBranch` resolves against `br.params[index]`. -/
theorem gamma_load_param_sound (o : Nat → Int → Val) (base : Nat) (vm : Nat → Nat) (oe ne : Env) (nid idx : Nat)
    (brParams : List Nat) (outId : Nat) (args : List Val) (hidx : idx < brParams.length) (hlen : brParams.length = args.length)
    (hp : ∀ p ∈ brParams, p < base) (ho : outId < base) (hmb : MapBounded vm base nid) (hea : EnvAgree vm oe ne base) :
    let br := Region.mk brParams [.loadParam [outId] idx] [outId]; evalRegion o ne args (cloneGammaBranch vm nid br).1 = evalRegion o oe args br :=
  (cloneGammaBranch_sound o base vm oe ne nid args (Region.mk brParams [.loadParam [outId] idx] [outId]) hlen
    (by simp [RegionWF, NodesWF, NodeWF, hidx, ho]; exact hp) hmb hea).2
/-- Theorem 8 (Spec c): `bmap = bindZip vmap brParams newParams` preserves outer captures & branch semantics. -/
theorem outer_theta_capture_sound (o : Nat → Int → Val) (base : Nat) (vm : Nat → Nat) (oe ne : Env) (nid : Nat)
    (brP : List Nat) (args : List Val) (outerCap pOut resOut : Nat) (h0 : 0 < brP.length) (hl : brP.length = args.length)
    (hp : ∀ p ∈ brP, p < base) (hcap : outerCap < base) (hpo : pOut < base) (hro : resOut < base) (hnot : outerCap ∉ brP)
    (hmb : MapBounded vm base nid) (hea : EnvAgree vm oe ne base) :
    let br := Region.mk brP [.loadParam [pOut] 0, .prim [resOut] .add [pOut, outerCap]] [resOut]
    bindZip vm brP (freshIds nid brP.length) outerCap = vm outerCap ∧
    evalRegion o ne args (cloneGammaBranch vm nid br).1 = evalRegion o oe args br :=
  ⟨bindZip_not_mem vm brP _ hnot, (cloneGammaBranch_sound o base vm oe ne nid args
      (Region.mk brP [.loadParam [pOut] 0, .prim [resOut] .add [pOut, outerCap]] [resOut]) hl
      (by simp [RegionWF, NodesWF, NodeWF, h0, hpo, hro, hcap]; exact hp) hmb hea).2⟩
/-- Theorem 9 (Spec d): Multi-output & nested `Gamma` compositional soundness (all `outs` preserved). -/
theorem multi_out_nested_gamma_sound (o : Nat → Int → Val) (base : Nat) (rp dstP : List Nat) (vm : Nat → Nat) (oe ne : Env)
    (nid : Nat) (outs : List Nat) (pred : Nat) (ins : List Nat) (brs : List Region) (hp : ∀ p ∈ rp, p < base)
    (hwf : NodeWF base rp (.gamma outs pred ins brs)) (hmb : MapBounded vm base nid) (hea : EnvAgree vm oe ne base) :
    let nd := Node.gamma outs pred ins brs; let res := cloneNode vm rp nid nd
    (outs.map res.2.1).map (evalNodes o dstP ne res.1) = outs.map (bindZip oe outs (evalNode o rp oe nd)) := by
  have h := cloneNode_sound o base rp dstP vm oe ne nid (.gamma outs pred ins brs) hp hwf hmb hea; simp only [NodeWF] at hwf; exact map_env_agree h.2.2.1 outs hwf.1
/-- Theorem 10 (Negative — pre-5D-7 bug): Resolving `GammaBranch` `LoadParam 0` against enclosing `ThetaBody` fails. -/
theorem neg_buggy_load_param_scope :
    let o : Nat → Int → Val := fun _ _ => .int 0; let oe : Env := fun id => if id = 0 then .int 10 else .int 0
    evalRegion o oe [.int 42] (Region.mk [3] [] [0]) ≠ evalRegion o oe [.int 42] (Region.mk [1] [.loadParam [2] 0] [2]) := by
  simp [evalRegion, evalNodes, evalNode, Node.outputs, bindZip, updateMap]
/-! ## Part 3: `u`-Fold `ThetaBody` Unroll Cloning & End-to-End Composition -/
def evalBodyStep (o : Nat → Int → Val) (outer : Env) (body : Region) (s : List Val) : List Val := (evalRegion o outer s body).tail
def unrollBodySteps (body : Region) : Nat → List Nat → Nat → List Node × List Nat × Nat
  | 0, cur, nid => ([], cur, nid)
  | k + 1, cur, nid =>
    let (sn, vm1, n1) := cloneNodes (bindZip id body.params cur) body.params nid body.nodes
    let (rn, fin, n2) := unrollBodySteps body k (body.results.tail.map vm1) n1; (sn ++ rn, fin, n2)
def mkUnrolledBody (body : Region) (base u : Nat) : Region :=
  let tp := freshIds base body.params.length; let (ns, fin, _) := unrollBodySteps body u tp (base + body.params.length); .mk tp ns fin
private theorem bindZip_id_step {outer ne : Env} {base nid : Nat} (ps cur : List Nat) (vals : List Val)
    (hl1 : ps.length = cur.length) (hl2 : cur.length = vals.length) (hcurLt : ∀ v ∈ cur, v < nid) (hcurVal : cur.map ne = vals)
    (hb : base ≤ nid) (ho : ∀ x, x < base → ne x = outer x) : MapBounded (bindZip id ps cur) base nid ∧ EnvAgree (bindZip id ps cur) (bindZip outer ps vals) ne base := by
  have aux : ∀ (vm : Nat → Nat) (oe : Env), MapBounded vm base nid → EnvAgree vm oe ne base →
      MapBounded (bindZip vm ps cur) base nid ∧ EnvAgree (bindZip vm ps cur) (bindZip oe ps vals) ne base := by
    induction ps generalizing cur vals with
    | nil => intro vm oe hmb hea; cases cur with | nil => (cases vals with | nil => exact ⟨hmb, hea⟩ | cons _ _ => cases hl2) | cons _ _ => cases hl1
    | cons p ps ih => intro vm oe hmb hea; cases cur with | nil => cases hl1 | cons c cs => cases vals with | nil => cases hl2 | cons v vs =>
        simp only [List.map_cons, List.cons.injEq] at hcurVal; simp only [bindZip]
        exact ih cs vs (Nat.succ.inj hl1) (Nat.succ.inj hl2) (fun y hy => hcurLt y (List.mem_cons_of_mem c hy))
          hcurVal.2 (updateMap vm p c) (updateMap oe p v) (mb_upd hmb (hcurLt c (List.mem_cons_self ..))) (ea_upd hea hcurVal.1)
  exact aux id outer (fun x hx => Nat.lt_of_lt_of_le hx hb) ho
private theorem unrollBodySteps_aux (o : Nat → Int → Val) (base : Nat) (body : Region) (outer : Env) (dstP : List Nat) (u : Nat)
    (hwf : RegionWF base body) (hresLen : body.results.tail.length = body.params.length) (cur : List Nat) (nid : Nat) (ne : Env)
    (curVals : List Val) (hl1 : body.params.length = cur.length) (hl2 : cur.length = curVals.length) (hcurLt : ∀ v ∈ cur, v < nid)
    (hcurVal : cur.map ne = curVals) (hb : base ≤ nid) (ho : ∀ x, x < base → ne x = outer x) :
    let res := unrollBodySteps body u cur nid; res.2.1.map (evalNodes o dstP ne res.1) = iterN (evalBodyStep o outer body) u curVals := by
  cases body with | mk ps ns rs =>
    have ⟨hp, hres, hnds⟩ : (∀ p ∈ ps, p < base) ∧ (∀ r ∈ rs, r < base) ∧ NodesWF base ps ns := by simpa [RegionWF] using hwf
    induction u generalizing cur nid ne curVals with
    | zero => simp only [unrollBodySteps, evalNodes, iterN]; exact hcurVal
    | succ k ih =>
      have ⟨hmb0, hea0⟩ := bindZip_id_step ps cur curVals hl1 hl2 hcurLt hcurVal hb ho
      have hcl := cloneNodes_sound o base ps dstP (bindZip id ps cur) (bindZip outer ps curVals) ne nid ns hp hnds hmb0 hea0
      let r1 := cloneNodes (bindZip id ps cur) ps nid ns; have htailLt : ∀ r ∈ rs.tail, r < base := fun r hr => hres r (List.mem_of_mem_tail hr)
      have hnextVal : (rs.tail.map r1.2.1).map (evalNodes o dstP ne r1.1) = evalBodyStep o outer (.mk ps ns rs) curVals := by
        simp only [evalBodyStep, evalRegion, ← List.map_tail]; exact map_env_agree hcl.2.2.1 rs.tail htailLt
      have hnextLt : ∀ v ∈ rs.tail.map r1.2.1, v < r1.2.2 := fun v hv => by rw [List.mem_map] at hv; rcases hv with ⟨r, hr, rfl⟩; exact hcl.2.1 r (htailLt r hr)
      simp only [unrollBodySteps, Region.params, Region.nodes, Region.results, evalNodes_append, iterN]
      exact ih (rs.tail.map r1.2.1) r1.2.2 (evalNodes o dstP ne r1.1) (evalBodyStep o outer (.mk ps ns rs) curVals) (by rw [← hnextVal]; simp) hnextLt hnextVal
        (Nat.le_trans hb hcl.1) (fun x hx => by rw [hcl.2.2.2 x (Nat.lt_of_lt_of_le hx hb), ho x hx]) (by rw [List.length_map]; exact hresLen.symm)
/-- Theorem 11: Evaluating `mkUnrolledBody body base u` equals `iterN (evalBodyStep outer body) u s0`. -/
theorem unroll_body_steps_sound (o : Nat → Int → Val) (base u : Nat) (body : Region) (outer : Env) (s0 : List Val)
    (hwf : RegionWF base body) (hresLen : body.results.tail.length = body.params.length) (hs0 : s0.length = body.params.length) :
    evalRegion o outer s0 (mkUnrolledBody body base u) = iterN (evalBodyStep o outer body) u s0 := by
  unfold mkUnrolledBody; simp only [evalRegion]
  exact unrollBodySteps_aux o base body outer (freshIds base body.params.length) u hwf hresLen (freshIds base body.params.length)
    (base + body.params.length) (bindZip outer (freshIds base body.params.length) s0) s0 (freshIds_len base body.params.length).symm
    (by rw [freshIds_len, hs0]) (fun v hv => (mem_freshIds hv).2) (by rw [← hs0]; exact bindZip_freshIds_map outer base s0)
    (by omega) (fun x hx => by rw [← hs0]; exact bindZip_freshIds_lt outer base s0 hx)
/-- Theorem 12 (End-to-End Composition a+b+c+d): Cloned `u`-unrolled bulk + scalar remainder `Theta` is exact. -/
theorem theta_gamma_unroll_e2e_sound (o : Nat → Int → Val) (base u : Nat) (hu : u = 2 ∨ u = 4) (body : Region) (outer : Env)
    (i0 n : Int) (s0 : List Val) (hwf : RegionWF base body) (hresLen : body.results.tail.length = body.params.length)
    (hs0 : s0.length = body.params.length) (iv : List Val → Int) (hi0 : iv s0 = i0) (hstr : ∀ s, iv (evalBodyStep o outer body s) = iv s + 1) :
    have hpos : 0 < u := by omega
    evalRegion o outer s0 (mkUnrolledBody body base u) = iterN (evalBodyStep o outer body) u s0 ∧
    evalRegion o outer s0 (mkUnrolledBody body base 1) = evalBodyStep o outer body s0 ∧
    execUnrolled iv (evalBodyStep o outer body) hstr u hpos n s0 = execScalarTheta iv (evalBodyStep o outer body) hstr n s0 := by
  have hpos : 0 < u := by omega
  exact ⟨unroll_body_steps_sound o base u body outer s0 hwf hresLen hs0, by simpa [iterN] using unroll_body_steps_sound o base 1 body outer s0 hwf hresLen hs0,
    (unrolled_bulk_rem_equiv iv (evalBodyStep o outer body) hstr u hpos i0 n s0 hi0).1⟩
/-! ## Part 4: Fail-Closed Eligibility Guards (Spec e — `zed/selfhost/opt/loop_unroll/analyze.zed`) -/
mutual
  def isPureRegion (d : Nat) : Region → Bool | .mk _ ns _ => if d > 4 then false else isPureNodes d ns
  termination_by r => sizeOf r
  def isPureNodes (d : Nat) : List Node → Bool | [] => true | nd :: nds => isPureNode d nd && isPureNodes d nds
  termination_by nds => sizeOf nds
  def isPureNode (d : Nat) : Node → Bool
    | .constVal _ _ | .loadParam _ _ => true | .prim _ op _ => op.isSafeUnroll | .gamma _ _ _ brs => !brs.isEmpty && isPureBranches (d + 1) brs
  termination_by nd => sizeOf nd
  def isPureBranches (d : Nat) : List Region → Bool | [] => true | br :: brs => isPureRegion d br && isPureBranches d brs
  termination_by brs => sizeOf brs
end
inductive HasImpure : Region → Prop
  | direct {ps ns rs outs tag ins} : Node.prim outs (.impure tag) ins ∈ ns → HasImpure (.mk ps ns rs)
  | nested {ps ns rs outs p ins brs br} : Node.gamma outs p ins brs ∈ ns → br ∈ brs → HasImpure br → HasImpure (.mk ps ns rs)
private theorem isPureNodes_false_mem {d : Nat} {nds : List Node} {nd : Node} (hm : nd ∈ nds) (hf : isPureNode d nd = false) : isPureNodes d nds = false := by
  induction nds with | nil => cases hm | cons x xs ih => simp only [List.mem_cons] at hm; simp only [isPureNodes]; cases hm with | inl h => subst h; simp [hf] | inr h => simp [ih h]
private theorem isPureBranches_false_mem {d : Nat} {brs : List Region} {br : Region} (hm : br ∈ brs) (hf : isPureRegion d br = false) : isPureBranches d brs = false := by
  induction brs with | nil => cases hm | cons x xs ih => simp only [List.mem_cons] at hm; simp only [isPureBranches]; cases hm with | inl h => subst h; simp [hf] | inr h => simp [ih h]
private theorem hasImpure_not_pure {r : Region} (h : HasImpure r) : ∀ d, isPureRegion d r = false := by
  induction h with
  | direct hm => intro d; simp only [isPureRegion]; split; rfl; exact isPureNodes_false_mem hm (by simp [isPureNode, PrimOp.isSafeUnroll])
  | nested hm hbr _ ih => intro d; simp only [isPureRegion]; split; rfl; exact isPureNodes_false_mem hm (by simp [isPureNode, isPureBranches_false_mem hbr (ih (d + 1))])
def nestGamma : Nat → Region → Region | 0, r => r | k + 1, r => .mk [] [.gamma [] 0 [] [nestGamma k r]] []
structure UnrollConfig where
  enabled : Bool
  maxBodyNodes : Nat
  maxUnroll4Nodes : Nat
  maxModuleGrowth : Nat
structure ThetaCandidate where
  body : Region
  bodyNodes : Nat
  isCryptosafe : Bool
  stride : Int
  boundInvariant : Bool
  growthUsed : Nat
def selectFactor (cfg : UnrollConfig) (bodyNodes : Nat) : Nat := if bodyNodes ≤ cfg.maxUnroll4Nodes then 4 else 2
def isEligible (cfg : UnrollConfig) (c : ThetaCandidate) : Bool :=
  cfg.enabled && !c.isCryptosafe && (0 < c.bodyNodes) && (c.bodyNodes ≤ cfg.maxBodyNodes) && isPureRegion 0 c.body &&
  (c.stride == 1) && c.boundInvariant && (c.growthUsed + (c.bodyNodes * (selectFactor cfg c.bodyNodes + 1) + 24) ≤ cfg.maxModuleGrowth)
def applyUnrollDecision (cfg : UnrollConfig) (c : ThetaCandidate) : Option Nat := if isEligible cfg c then some (selectFactor cfg c.bodyNodes) else none
/-- Theorem 13 (Spec e): `@cryptosafe` functions and disabled configs always fail closed. -/
theorem fail_closed_cryptosafe (cfg : UnrollConfig) (c : ThetaCandidate) (h : c.isCryptosafe = true ∨ cfg.enabled = false) :
    applyUnrollDecision cfg c = none := by unfold applyUnrollDecision isEligible; rcases h with h | h <;> simp [h]
/-- Theorem 14 (Spec e): Nesting `depth > 4` (and `> 4` nested `Gamma`s in `ThetaBody`) always fails closed. -/
theorem fail_closed_depth_gt_4 (d k : Nat) (r : Region) (h : d + k > 4) :
    isPureRegion d (nestGamma k r) = false ∧ (d = 0 → ∀ cfg c, c.body = nestGamma k r → applyUnrollDecision cfg c = none) := by
  have hp : ∀ d k, d + k > 4 → isPureRegion d (nestGamma k r) = false := by
    intro d k; induction k generalizing d with
    | zero => intro hd; cases r with | mk _ _ _ => simp [nestGamma, isPureRegion, show d > 4 by omega]
    | succ k ih => intro hd; simp only [nestGamma, isPureRegion]; split; rfl; simp [isPureNodes, isPureNode, isPureBranches, ih (d + 1) (by omega)]
  exact ⟨hp d k h, fun hd cfg c hc => by subst hd; unfold applyUnrollDecision isEligible; simp [hc, hp 0 k h]⟩
/-- Theorem 15 (Spec e): Non-unit stride (`stride ≠ 1`) or loop-variant bound always fails closed. -/
theorem fail_closed_stride_bound (cfg : UnrollConfig) (c : ThetaCandidate) (h : c.stride ≠ 1 ∨ c.boundInvariant = false) :
    applyUnrollDecision cfg c = none := by unfold applyUnrollDecision isEligible; cases h with | inl hs => simp [beq_false_of_ne hs] | inr hb => simp [hb]
/-- Theorem 16 (Spec e): Any impure `PrimOp` in `ThetaBody` or ANY nested `GammaBranch` fails closed. -/
theorem fail_closed_impure_op (cfg : UnrollConfig) (c : ThetaCandidate) (himp : HasImpure c.body) :
    applyUnrollDecision cfg c = none := by unfold applyUnrollDecision isEligible; simp [hasImpure_not_pure himp 0]
/-- Theorem 17 (Master Pass Soundness): Every candidate fails closed (identity) or unrolls with `u ∈ {2, 4}` soundly. -/
theorem unroll_pass_always_sound {α : Type} (cfg : UnrollConfig) (c : ThetaCandidate)
    (iv : α → Int) (step : α → α) (hstr : ∀ s, iv (step s) = iv s + 1) (i0 n : Int) (s0 : α) (hi0 : iv s0 = i0) :
    match applyUnrollDecision cfg c with
    | none => True
    | some u => (u = 2 ∨ u = 4) ∧ ∃ hu : 0 < u, execUnrolled iv step hstr u hu n s0 = execScalarTheta iv step hstr n s0 := by
  unfold applyUnrollDecision; by_cases he : isEligible cfg c <;> simp only [he, ↓reduceIte]
  · have hfac : selectFactor cfg c.bodyNodes = 2 ∨ selectFactor cfg c.bodyNodes = 4 := by unfold selectFactor; split <;> simp
    exact ⟨hfac, by omega, (unrolled_bulk_rem_equiv iv step hstr _ (by omega) i0 n s0 hi0).1⟩
  · trivial
/-! ## Axiom Guards (Core Lean Axioms Only) -/
/-- info: 'ZedVerify.LoopUnrollGammaSound.execScalarTheta_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms execScalarTheta_spec
/-- info: 'ZedVerify.LoopUnrollGammaSound.execBulkTheta_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms execBulkTheta_spec
/-- info: 'ZedVerify.LoopUnrollGammaSound.unrolled_bulk_rem_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms unrolled_bulk_rem_equiv
/-- info: 'ZedVerify.LoopUnrollGammaSound.unroll_2x_4x_exact_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms unroll_2x_4x_exact_cases
/-- info: 'ZedVerify.LoopUnrollGammaSound.neg_missing_not_has_bulk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms neg_missing_not_has_bulk
/-- info: 'ZedVerify.LoopUnrollGammaSound.cloneNode_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cloneNode_sound
/-- info: 'ZedVerify.LoopUnrollGammaSound.cloneNodes_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cloneNodes_sound
/-- info: 'ZedVerify.LoopUnrollGammaSound.cloneGammaBranch_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cloneGammaBranch_sound
/-- info: 'ZedVerify.LoopUnrollGammaSound.cloneBranches_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cloneBranches_sound
/-- info: 'ZedVerify.LoopUnrollGammaSound.gamma_load_param_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms gamma_load_param_sound
/-- info: 'ZedVerify.LoopUnrollGammaSound.outer_theta_capture_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms outer_theta_capture_sound
/-- info: 'ZedVerify.LoopUnrollGammaSound.multi_out_nested_gamma_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms multi_out_nested_gamma_sound
/-- info: 'ZedVerify.LoopUnrollGammaSound.neg_buggy_load_param_scope' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms neg_buggy_load_param_scope
/-- info: 'ZedVerify.LoopUnrollGammaSound.unroll_body_steps_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms unroll_body_steps_sound
/-- info: 'ZedVerify.LoopUnrollGammaSound.theta_gamma_unroll_e2e_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms theta_gamma_unroll_e2e_sound
/-- info: 'ZedVerify.LoopUnrollGammaSound.fail_closed_cryptosafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fail_closed_cryptosafe
/-- info: 'ZedVerify.LoopUnrollGammaSound.fail_closed_depth_gt_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fail_closed_depth_gt_4
/-- info: 'ZedVerify.LoopUnrollGammaSound.fail_closed_stride_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fail_closed_stride_bound
/-- info: 'ZedVerify.LoopUnrollGammaSound.fail_closed_impure_op' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fail_closed_impure_op
/-- info: 'ZedVerify.LoopUnrollGammaSound.unroll_pass_always_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unroll_pass_always_sound
end ZedVerify.LoopUnrollGammaSound
