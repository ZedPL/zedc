/-
  ZedVerify.PostLinkStackDepthCert — Zero-trust Lean 4 (`--trust=0`) soundness proofs
  for post-link `@stack(bytes: N)` machine-code stack-depth certification in ZedPL:
  * Call graph over functions `0..n-1` with frame sizes `frame : Nat → Nat`, declared
    limits `limit : Nat → Nat`, and directed call edges `edges : List (Nat × Nat)`,
  * Computable Kahn topological sort (`kahnTopoSort`), topological certificate validator
    (`isValidTopoOrder`), saturated/overflow-checked bottom-up worst-case stack-depth DP
    (`worstDepth`), and fail-closed certifier (`verifyStackDepthCert`),
  * Soundness theorems (`topo_cert_implies_acyclic`, `dp_bounds_every_call_chain`,
    `verify_accepts_implies_all_paths_within_limit`, `verify_accepts_implies_acyclic`),
    positive diamond-DAG control, and fail-closed negative controls for recursion cycles,
    over-limit chains (omitted callee frame), modular overflow wrap, and self-loops.
  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.PostLinkStackDepthCert

/-! ## Section 1: Call Graph Model, Call Chains & Saturated/Checked Addition -/

/-- Call graph over functions `0..n-1`. -/
structure CallGraph where
  n     : Nat
  frame : Nat → Nat
  limit : Nat → Nat
  edges : List (Nat × Nat)

/-- Valid call chain `u → ... → v` in `g`, recording visited function IDs in order. -/
inductive CallPath (g : CallGraph) : Nat → Nat → List Nat → Prop where
  | single (u : Nat) (hu : u < g.n) : CallPath g u u [u]
  | step {u v w : Nat} {rest : List Nat}
      (hu : u < g.n) (he : (u, v) ∈ g.edges) (hrest : CallPath g v w rest) :
      CallPath g u w (u :: rest)

/-- Total stack bytes consumed along a call chain (sum of frame sizes). -/
def pathBytes (g : CallGraph) : List Nat → Nat
  | [] => 0
  | u :: rest => g.frame u + pathBytes g rest

def maxNat (a b : Nat) : Nat := if a ≤ b then b else a
/-- Saturated addition against `maxBound`; clamps to overflow sentinel `maxBound + 1`. -/
def satAdd (maxBound a b : Nat) : Nat := if a + b ≤ maxBound then a + b else maxBound + 1
/-- Overflow-checked addition against `maxBound`; returns `none` on overflow. -/
def checkedAdd (maxBound a b : Nat) : Option Nat := if a + b ≤ maxBound then some (a + b) else none

theorem satAdd_le_maxBound_iff (maxBound a b : Nat) :
    satAdd maxBound a b ≤ maxBound ↔ a + b ≤ maxBound := by
  unfold satAdd; split
  · next h => exact ⟨fun _ => h, fun _ => h⟩
  · next h => exact ⟨fun h1 => False.elim (Nat.not_succ_le_self _ h1), fun h2 => False.elim (h h2)⟩
/-- info: 'ZedVerify.PostLinkStackDepthCert.satAdd_le_maxBound_iff' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.PostLinkStackDepthCert.satAdd_le_maxBound_iff

theorem satAdd_eq_add_of_le (maxBound a b : Nat) (h : satAdd maxBound a b ≤ maxBound) :
    satAdd maxBound a b = a + b := by
  have hab : a + b ≤ maxBound := (satAdd_le_maxBound_iff maxBound a b).mp h
  unfold satAdd; rw [ite_eq_left hab]
/-- info: 'ZedVerify.PostLinkStackDepthCert.satAdd_eq_add_of_le' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.PostLinkStackDepthCert.satAdd_eq_add_of_le

theorem satAdd_checkedAdd_equiv (maxBound a b : Nat) :
    (∃ r, checkedAdd maxBound a b = some r ∧ r = satAdd maxBound a b) ↔
      satAdd maxBound a b ≤ maxBound := by
  constructor
  · rintro ⟨r, hchk, _⟩; unfold checkedAdd at hchk; split at hchk
    · next h => exact (satAdd_le_maxBound_iff maxBound a b).mpr h
    · cases hchk
  · intro hle
    have hab := (satAdd_le_maxBound_iff maxBound a b).mp hle
    refine ⟨a + b, ?_, (satAdd_eq_add_of_le maxBound a b hle).symm⟩
    unfold checkedAdd; rw [ite_eq_left hab]
/-- info: 'ZedVerify.PostLinkStackDepthCert.satAdd_checkedAdd_equiv' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.PostLinkStackDepthCert.satAdd_checkedAdd_equiv

/-! ## Section 2: Computable Kahn Topo Sort, Bottom-Up Depth DP & Certifier -/

/-- Decidable membership, duplicate-free check, and `0`-indexed position in `List Nat`. -/
def memNat : List Nat → Nat → Bool
  | [], _ => false
  | x :: xs, u => decide (x = u) || memNat xs u

def noDupsBool : List Nat → Bool
  | [] => true
  | x :: xs => !memNat xs x && noDupsBool xs

def indexOf : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, u => if x = u then 0 else indexOf xs u + 1

def edgesInBounds (g : CallGraph) : Bool :=
  g.edges.all (fun e => decide (e.1 < g.n) && decide (e.2 < g.n))
def isZeroInDeg (edges : List (Nat × Nat)) (remaining : List Nat) (u : Nat) : Bool :=
  edges.all (fun e => !(decide (e.2 = u) && memNat remaining e.1))
def removeNode (xs : List Nat) (u : Nat) : List Nat :=
  xs.filter (fun x => !decide (x = u))

/-- Fuel-bounded Kahn loop: repeatedly emit a zero-in-degree function from `remaining`. -/
def kahnLoop (edges : List (Nat × Nat)) : Nat → List Nat → List Nat → Option (List Nat)
  | 0, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | _ + 1, [], acc => some acc.reverse
  | fuel + 1, remaining, acc =>
      match remaining.find? (isZeroInDeg edges remaining) with
      | none => none
      | some u => kahnLoop edges fuel (removeNode remaining u) (u :: acc)

/-- Computable Kahn topological sort over functions `0..n-1` (`none` on cycle). -/
def kahnTopoSort (g : CallGraph) : Option (List Nat) :=
  kahnLoop g.edges g.n (List.range g.n) []

/-- Computable topological certificate validator for `g`. -/
def isValidTopoOrder (g : CallGraph) (order : List Nat) : Bool :=
  edgesInBounds g && noDupsBool order &&
  (List.range g.n).all (fun u => memNat order u) &&
  g.edges.all (fun e => decide (indexOf order e.1 < indexOf order e.2))

def updateFn (f : Nat → Nat) (u val : Nat) : Nat → Nat :=
  fun x => if x = u then val else f x

/-- Maximum DP stack depth over all direct callees of `u` (`0` for leaves). -/
def maxCalleeDepth (edges : List (Nat × Nat)) (dp : Nat → Nat) (u : Nat) : Nat :=
  match edges with
  | [] => 0
  | (src, dst) :: rest =>
      if src = u then maxNat (dp dst) (maxCalleeDepth rest dp u) else maxCalleeDepth rest dp u

/-- Single bottom-up DP step for function `u` with saturated addition against `maxBound`. -/
def dpStep (g : CallGraph) (maxBound : Nat) (dp : Nat → Nat) (u : Nat) : Nat → Nat :=
  updateFn dp u (satAdd maxBound (g.frame u) (maxCalleeDepth g.edges dp u))

/-- Worst-case stack depth table computed bottom-up (right-to-left) along `order`. -/
def worstDepth (g : CallGraph) (maxBound : Nat) (order : List Nat) : Nat → Nat :=
  order.foldr (fun u dp => dpStep g maxBound dp u) (fun _ => 0)

/-- Computable post-link Kahn/topological worst-case stack-depth certificate verifier. -/
def verifyStackDepthCert (g : CallGraph) (maxBound : Nat) : Bool :=
  match kahnTopoSort g with
  | none => false
  | some order =>
      isValidTopoOrder g order &&
      let dp := worstDepth g maxBound order
      (List.range g.n).all (fun u => decide (dp u ≤ maxBound) && decide (dp u ≤ g.limit u))

/-! ## Section 3: List Helpers & Topological Acyclicity -/

theorem memNat_iff_mem (xs : List Nat) (u : Nat) : memNat xs u = true ↔ u ∈ xs := by
  induction xs with
  | nil => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | cons x tl ih =>
      constructor
      · intro h; unfold memNat at h; cases hd : decide (x = u)
        · rw [hd] at h; exact List.mem_cons_of_mem x (ih.mp h)
        · exact of_decide_eq_true hd ▸ List.mem_cons_self ..
      · intro h; unfold memNat; cases h with
        | head => rw [decide_eq_true rfl]; rfl
        | tail _ htl => rw [ih.mpr htl, Bool.or_true]
/-- info: 'ZedVerify.PostLinkStackDepthCert.memNat_iff_mem' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.PostLinkStackDepthCert.memNat_iff_mem

theorem list_all_mem {α : Type} (xs : List α) (p : α → Bool)
    (h : xs.all p = true) {x : α} (hx : x ∈ xs) : p x = true := by
  induction xs with
  | nil => cases hx
  | cons a tl ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      cases hx with
      | head => exact h.1
      | tail _ htl => exact ih h.2 htl
/-- info: 'ZedVerify.PostLinkStackDepthCert.list_all_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.PostLinkStackDepthCert.list_all_mem

theorem callPath_start_lt {g : CallGraph} {u v : Nat} {p : List Nat}
    (hp : CallPath g u v p) : u < g.n := by
  cases hp with | single _ hu => exact hu | step hu _ _ => exact hu
/-- info: 'ZedVerify.PostLinkStackDepthCert.callPath_start_lt' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.PostLinkStackDepthCert.callPath_start_lt

theorem path_increases_rank (g : CallGraph) (rank : Nat → Nat)
    (hord : ∀ a b, (a, b) ∈ g.edges → rank a < rank b)
    {u v : Nat} {p : List Nat} (hp : CallPath g u v p) :
    rank u ≤ rank v ∧ (2 ≤ p.length → rank u < rank v) := by
  induction hp with
  | single u _ => exact ⟨Nat.le_refl _, fun hlen => False.elim (Nat.not_succ_le_self 1 hlen)⟩
  | step _ he _ ih =>
      have hlt : rank _ < rank _ := Nat.lt_of_lt_of_le (hord _ _ he) ih.1
      exact ⟨Nat.le_of_lt hlt, fun _ => hlt⟩
/-- info: 'ZedVerify.PostLinkStackDepthCert.path_increases_rank' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.PostLinkStackDepthCert.path_increases_rank

/-- Theorem 1: Any accepted topological order witnesses zero self-loops, zero back-edges
    (every edge strictly advances rank), and zero cycles of any length. -/
theorem topo_cert_implies_acyclic (g : CallGraph) (order : List Nat)
    (htopo : isValidTopoOrder g order = true) :
    (∀ u, (u, u) ∉ g.edges) ∧
    (∀ u v, (u, v) ∈ g.edges → indexOf order u < indexOf order v) ∧
    (∀ u p, CallPath g u u p → 2 ≤ p.length → False) := by
  unfold isValidTopoOrder at htopo; simp only [Bool.and_eq_true] at htopo
  have hedge : ∀ a b, (a, b) ∈ g.edges → indexOf order a < indexOf order b := fun a b hab =>
    of_decide_eq_true
      (list_all_mem g.edges (fun e => decide (indexOf order e.1 < indexOf order e.2)) htopo.2 hab)
  refine ⟨fun u huu => Nat.lt_irrefl _ (hedge u u huu), hedge, ?_⟩
  intro u p hp hlen
  exact Nat.lt_irrefl _ ((path_increases_rank g (indexOf order) hedge hp).2 hlen)
/-- info: 'ZedVerify.PostLinkStackDepthCert.topo_cert_implies_acyclic' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.PostLinkStackDepthCert.topo_cert_implies_acyclic

/-! ## Section 4: Bottom-Up DP Bellman Equation & Call-Chain Soundness -/

theorem le_maxCalleeDepth (edges : List (Nat × Nat)) (dp : Nat → Nat)
    {u v : Nat} (he : (u, v) ∈ edges) : dp v ≤ maxCalleeDepth edges dp u := by
  induction edges with
  | nil => cases he
  | cons e rest ih =>
      rcases e with ⟨src, dst⟩; unfold maxCalleeDepth
      cases he with
      | head => rw [ite_eq_left rfl]; unfold maxNat; split; assumption; exact Nat.le_refl _
      | tail _ hrest =>
          have hih := ih hrest; split
          · unfold maxNat; split; exact hih
            next h => exact Nat.le_trans hih (Nat.le_of_lt (Nat.lt_of_not_le h))
          · exact hih
/-- info: 'ZedVerify.PostLinkStackDepthCert.le_maxCalleeDepth' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.PostLinkStackDepthCert.le_maxCalleeDepth

theorem maxCalleeDepth_congr (edges : List (Nat × Nat)) (dp₁ dp₂ : Nat → Nat) (u : Nat)
    (h : ∀ v, (u, v) ∈ edges → dp₁ v = dp₂ v) :
    maxCalleeDepth edges dp₁ u = maxCalleeDepth edges dp₂ u := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
      rcases e with ⟨src, dst⟩; unfold maxCalleeDepth
      have hrest := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
      split
      · next hsu => subst hsu; rw [h dst (List.mem_cons_self ..), hrest]
      · exact hrest
/-- info: 'ZedVerify.PostLinkStackDepthCert.maxCalleeDepth_congr' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.PostLinkStackDepthCert.maxCalleeDepth_congr

theorem worstDepth_bellman (g : CallGraph) (maxBound : Nat) (xs : List Nat)
    (hnd : noDupsBool xs = true)
    (hord : ∀ u v, (u, v) ∈ g.edges → u ∈ xs → v ∈ xs → indexOf xs u < indexOf xs v) :
    ∀ u, u ∈ xs →
      worstDepth g maxBound xs u =
        satAdd maxBound (g.frame u) (maxCalleeDepth g.edges (worstDepth g maxBound xs) u) := by
  induction xs with
  | nil => intro u hu; cases hu
  | cons a tl ih =>
      simp only [noDupsBool, Bool.and_eq_true, Bool.not_eq_true'] at hnd
      have ha_notin : a ∉ tl := fun hm => by
        have ht := (memNat_iff_mem tl a).mpr hm; rw [hnd.1] at ht; cases ht
      have hord_tl : ∀ u v, (u, v) ∈ g.edges → u ∈ tl → v ∈ tl →
          indexOf tl u < indexOf tl v := by
        intro u v he hu hv
        have hau : a ≠ u := fun h => ha_notin (h ▸ hu)
        have hav : a ≠ v := fun h => ha_notin (h ▸ hv)
        have hlt := hord u v he (List.mem_cons_of_mem a hu) (List.mem_cons_of_mem a hv)
        unfold indexOf at hlt; rw [ite_eq_right hau, ite_eq_right hav] at hlt
        exact Nat.lt_of_succ_lt_succ hlt
      have hih := ih hnd.2 hord_tl
      intro u hu
      change dpStep g maxBound (worstDepth g maxBound tl) a u =
        satAdd maxBound (g.frame u)
          (maxCalleeDepth g.edges (dpStep g maxBound (worstDepth g maxBound tl) a) u)
      have hno_to_a : ∀ v, (u, v) ∈ g.edges → v ≠ a := by
        intro v he hva; subst hva
        have hlt := hord u v he hu (List.mem_cons_self ..)
        unfold indexOf at hlt; rw [ite_eq_left rfl] at hlt; exact Nat.not_lt_zero _ hlt
      have hcongr : maxCalleeDepth g.edges (dpStep g maxBound (worstDepth g maxBound tl) a) u =
          maxCalleeDepth g.edges (worstDepth g maxBound tl) u :=
        maxCalleeDepth_congr g.edges _ _ u (fun v he => by
          unfold dpStep updateFn; rw [ite_eq_right (hno_to_a v he)])
      rw [hcongr]
      cases hu with
      | head => unfold dpStep updateFn; rw [ite_eq_left rfl]
      | tail _ hutl =>
          have hua : u ≠ a := fun h => ha_notin (h ▸ hutl)
          unfold dpStep updateFn; rw [ite_eq_right hua]; exact hih u hutl
/-- info: 'ZedVerify.PostLinkStackDepthCert.worstDepth_bellman' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.PostLinkStackDepthCert.worstDepth_bellman

/-- Theorem 2: For every valid call chain `u → ... → v`, when `order` is a valid topological
    certificate and no node overflows `maxBound`, `pathBytes g path ≤ worstDepth ... u`. -/
theorem dp_bounds_every_call_chain (g : CallGraph) (maxBound : Nat) (order : List Nat)
    (htopo : isValidTopoOrder g order = true)
    (hnoOv : ∀ x, x < g.n → worstDepth g maxBound order x ≤ maxBound)
    {u v : Nat} {path : List Nat} (hp : CallPath g u v path) :
    pathBytes g path ≤ worstDepth g maxBound order u := by
  unfold isValidTopoOrder at htopo; simp only [Bool.and_eq_true] at htopo
  have hcov : ∀ x, x < g.n → x ∈ order := fun x hx =>
    (memNat_iff_mem order x).mp
      (list_all_mem (List.range g.n) (fun y => memNat order y) htopo.1.2 (List.mem_range.mpr hx))
  have hord : ∀ a b, (a, b) ∈ g.edges → a ∈ order → b ∈ order →
      indexOf order a < indexOf order b := fun a b hab _ _ =>
    of_decide_eq_true
      (list_all_mem g.edges (fun e => decide (indexOf order e.1 < indexOf order e.2)) htopo.2 hab)
  have hbell := worstDepth_bellman g maxBound order htopo.1.1.2 hord
  induction hp with
  | single x hx =>
      have heq := hbell x (hcov x hx)
      rw [heq, satAdd_eq_add_of_le maxBound _ _ (heq ▸ hnoOv x hx)]
      change g.frame x + 0 ≤ _; rw [Nat.add_zero]; exact Nat.le_add_right _ _
  | @step x y _ _ hx he _ ih =>
      have heq := hbell x (hcov x hx)
      rw [heq, satAdd_eq_add_of_le maxBound _ _ (heq ▸ hnoOv x hx)]
      exact Nat.add_le_add_left
        (Nat.le_trans ih (le_maxCalleeDepth g.edges (worstDepth g maxBound order) he)) (g.frame x)
/-- info: 'ZedVerify.PostLinkStackDepthCert.dp_bounds_every_call_chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.PostLinkStackDepthCert.dp_bounds_every_call_chain

/-! ## Section 5: End-to-End Verifier Soundness -/

/-- Theorem 3: When `verifyStackDepthCert g maxBound` returns `true`, every call chain
    starting at `u` has total stack bytes `≤ g.limit u`. -/
theorem verify_accepts_implies_all_paths_within_limit (g : CallGraph) (maxBound : Nat)
    (hacc : verifyStackDepthCert g maxBound = true)
    {u v : Nat} {path : List Nat} (hp : CallPath g u v path) :
    pathBytes g path ≤ g.limit u := by
  unfold verifyStackDepthCert at hacc
  cases hk : kahnTopoSort g with
  | none => rw [hk] at hacc; cases hacc
  | some order =>
      rw [hk] at hacc; simp only [Bool.and_eq_true] at hacc
      have hchk : ∀ x, x < g.n →
          worstDepth g maxBound order x ≤ maxBound ∧
          worstDepth g maxBound order x ≤ g.limit x := by
        intro x hx
        have hb := list_all_mem (List.range g.n)
          (fun y => decide (worstDepth g maxBound order y ≤ maxBound) &&
                    decide (worstDepth g maxBound order y ≤ g.limit y))
          hacc.2 (List.mem_range.mpr hx)
        simp only [Bool.and_eq_true] at hb
        exact ⟨of_decide_eq_true hb.1, of_decide_eq_true hb.2⟩
      exact Nat.le_trans
        (dp_bounds_every_call_chain g maxBound order hacc.1 (fun x hx => (hchk x hx).1) hp)
        (hchk u (callPath_start_lt hp)).2
/-- info:
'ZedVerify.PostLinkStackDepthCert.verify_accepts_implies_all_paths_within_limit' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.PostLinkStackDepthCert.verify_accepts_implies_all_paths_within_limit

/-- Corollary: An accepted certificate also witnesses complete call-graph acyclicity. -/
theorem verify_accepts_implies_acyclic (g : CallGraph) (maxBound : Nat)
    (hacc : verifyStackDepthCert g maxBound = true) :
    (∀ u, (u, u) ∉ g.edges) ∧ (∀ u p, CallPath g u u p → 2 ≤ p.length → False) := by
  unfold verifyStackDepthCert at hacc
  cases hk : kahnTopoSort g with
  | none => rw [hk] at hacc; cases hacc
  | some order =>
      rw [hk] at hacc; simp only [Bool.and_eq_true] at hacc
      have h := topo_cert_implies_acyclic g order hacc.1; exact ⟨h.1, h.2.2⟩
/-- info: 'ZedVerify.PostLinkStackDepthCert.verify_accepts_implies_acyclic' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.PostLinkStackDepthCert.verify_accepts_implies_acyclic

/-! ## Section 6: Positive Control & Fail-Closed Negative Controls -/

/-- Concrete 4-node diamond call DAG: `0 → 1 → 3` (176 B) and `0 → 2 → 3` (120 B). -/
def diamondGraph : CallGraph :=
  { n := 4
    frame := fun | 0 => 32 | 1 => 96 | 2 => 40 | _ => 48
    limit := fun | 0 => 176 | 1 => 144 | 2 => 88 | _ => 48
    edges := [(0, 1), (0, 2), (1, 3), (2, 3)] }

theorem pos_ctrl_diamond_dag_accepted :
    verifyStackDepthCert diamondGraph 1024 = true ∧
    kahnTopoSort diamondGraph = some [0, 1, 2, 3] ∧
    worstDepth diamondGraph 1024 [0, 1, 2, 3] 0 = 176 := ⟨rfl, rfl, rfl⟩
/-- info: 'ZedVerify.PostLinkStackDepthCert.pos_ctrl_diamond_dag_accepted' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.PostLinkStackDepthCert.pos_ctrl_diamond_dag_accepted

/-- Concrete 2-node mutually recursive cycle `0 → 1 → 0` and unbounded recursion family. -/
def cycleGraph2 : CallGraph :=
  { n := 2, frame := fun _ => 16, limit := fun _ => 1024, edges := [(0, 1), (1, 0)] }

def cycleChain : Nat → List Nat
  | 0 => [0]
  | k + 1 => 0 :: 1 :: cycleChain k

theorem cycleChain_valid_and_bytes (k : Nat) :
    CallPath cycleGraph2 0 0 (cycleChain k) ∧
    pathBytes cycleGraph2 (cycleChain k) = 16 + 32 * k := by
  induction k with
  | zero => exact ⟨CallPath.single 0 (by decide), rfl⟩
  | succ k ih =>
      refine ⟨CallPath.step (by decide) (List.mem_cons_self ..)
        (CallPath.step (by decide) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ih.1), ?_⟩
      change 16 + (16 + pathBytes cycleGraph2 (cycleChain k)) = 16 + 32 * (k + 1)
      rw [ih.2, Nat.mul_succ, ← Nat.add_assoc 16 16 (16 + 32 * k)]
      exact (Nat.add_comm 32 (16 + 32 * k)).trans (Nat.add_assoc 16 (32 * k) 32)
/-- info: 'ZedVerify.PostLinkStackDepthCert.cycleChain_valid_and_bytes' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.PostLinkStackDepthCert.cycleChain_valid_and_bytes

/-- Unsound verifier omitting the Kahn/topological cycle guard. -/
def unsoundVerifyNoCycleGuard (g : CallGraph) (maxBound : Nat) : Bool :=
  let dp := worstDepth g maxBound (List.range g.n)
  (List.range g.n).all (fun u => decide (dp u ≤ maxBound) && decide (dp u ≤ g.limit u))

/-- Theorem 4 (Negative control): 2-node cycle `0 → 1 → 0` rejected fail-closed; dropping
    the cycle guard falsely accepts despite `cycleChain 32` exceeding `limit 0 = 1024`. -/
theorem neg_ctrl_cycle_rejected :
    verifyStackDepthCert cycleGraph2 4096 = false ∧
    kahnTopoSort cycleGraph2 = none ∧
    (∀ order, isValidTopoOrder cycleGraph2 order = false) ∧
    unsoundVerifyNoCycleGuard cycleGraph2 4096 = true ∧
    (CallPath cycleGraph2 0 0 (cycleChain 32) ∧
      cycleGraph2.limit 0 < pathBytes cycleGraph2 (cycleChain 32)) := by
  refine ⟨rfl, rfl, ?_, rfl, ?_⟩
  · intro order; cases h : isValidTopoOrder cycleGraph2 order
    · rfl
    · have ha := topo_cert_implies_acyclic cycleGraph2 order h
      have h01 := ha.2.1 0 1 (List.mem_cons_self ..)
      have h10 := ha.2.1 1 0 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_trans h01 h10))
  · have hc := cycleChain_valid_and_bytes 32
    exact ⟨hc.1, hc.2 ▸ (by decide : 1024 < 16 + 32 * 32)⟩
/-- info: 'ZedVerify.PostLinkStackDepthCert.neg_ctrl_cycle_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.PostLinkStackDepthCert.neg_ctrl_cycle_rejected

/-- Concrete 3-node chain `0 → 1 → 2` (192 B > limit 128 B) and callee-omitting verifier. -/
def overLimitGraph : CallGraph :=
  { n := 3, frame := fun _ => 64, limit := fun _ => 128, edges := [(0, 1), (1, 2)] }

def unsoundVerifyOmitCallee (g : CallGraph) (maxBound : Nat) : Bool :=
  match kahnTopoSort g with
  | none => false
  | some order =>
      isValidTopoOrder g order &&
      (List.range g.n).all (fun u => decide (g.frame u ≤ maxBound) && decide (g.frame u ≤ g.limit u))

/-- Theorem 5 (Negative control): Chain `0 → 1 → 2` (192 B > 128 B) rejected fail-closed;
    omitting callee frames falsely accepts while `[0, 1, 2]` breaks `limit 0 = 128`. -/
theorem neg_ctrl_over_limit_rejected :
    verifyStackDepthCert overLimitGraph 4096 = false ∧
    unsoundVerifyOmitCallee overLimitGraph 4096 = true ∧
    (CallPath overLimitGraph 0 2 [0, 1, 2] ∧
      overLimitGraph.limit 0 < pathBytes overLimitGraph [0, 1, 2]) :=
  ⟨rfl, rfl, CallPath.step (by decide) (List.mem_cons_self ..)
    (CallPath.step (by decide) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (CallPath.single 2 (by decide))), by decide⟩
/-- info: 'ZedVerify.PostLinkStackDepthCert.neg_ctrl_over_limit_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.PostLinkStackDepthCert.neg_ctrl_over_limit_rejected

/-- Concrete 2-node overflow graph (`60 + 60 = 120 > maxBound = 100`) and wrap verifier. -/
def overflowGraph : CallGraph :=
  { n := 2, frame := fun _ => 60, limit := fun _ => 80, edges := [(0, 1)] }

def unsoundVerifyWrapAdd (g : CallGraph) (maxBound : Nat) : Bool :=
  match kahnTopoSort g with
  | none => false
  | some order =>
      isValidTopoOrder g order &&
      let dp := order.foldr (fun u t =>
        updateFn t u ((g.frame u + maxCalleeDepth g.edges t u) % (maxBound + 1))) (fun _ => 0)
      (List.range g.n).all (fun u => decide (dp u ≤ maxBound) && decide (dp u ≤ g.limit u))

/-- Negative control: Overflow against `maxBound = 100` rejected fail-closed; modular wrap
    (`120 % 101 = 19 ≤ 80`) falsely accepts while `[0, 1]` consumes `120 > 80 = limit 0`. -/
theorem neg_ctrl_overflow_rejected :
    verifyStackDepthCert overflowGraph 100 = false ∧
    unsoundVerifyWrapAdd overflowGraph 100 = true ∧
    (CallPath overflowGraph 0 1 [0, 1] ∧
      overflowGraph.limit 0 < pathBytes overflowGraph [0, 1]) :=
  ⟨rfl, rfl, CallPath.step (by decide) (List.mem_cons_self ..) (CallPath.single 1 (by decide)),
    by decide⟩
/-- info: 'ZedVerify.PostLinkStackDepthCert.neg_ctrl_overflow_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.PostLinkStackDepthCert.neg_ctrl_overflow_rejected

/-- Negative control: Direct recursion self-loop `0 → 0` is rejected fail-closed. -/
def selfLoopGraph : CallGraph :=
  { n := 1, frame := fun _ => 8, limit := fun _ => 1024, edges := [(0, 0)] }

theorem neg_ctrl_self_loop_rejected :
    verifyStackDepthCert selfLoopGraph 4096 = false ∧
    ∀ order, isValidTopoOrder selfLoopGraph order = false := by
  refine ⟨rfl, fun order => ?_⟩
  cases h : isValidTopoOrder selfLoopGraph order
  · rfl
  · exact False.elim ((topo_cert_implies_acyclic selfLoopGraph order h).1 0 (List.mem_cons_self ..))
/-- info: 'ZedVerify.PostLinkStackDepthCert.neg_ctrl_self_loop_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.PostLinkStackDepthCert.neg_ctrl_self_loop_rejected

end ZedVerify.PostLinkStackDepthCert
