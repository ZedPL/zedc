/-
  Wave 83 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Task: w83_lean_07_egraph_ac_hashcons
  Repository: ZedPL/zedc
  Module: verify/lean/EgraphAcHashconsLawSound.lean

  Hash-Consed AC E-Graph Union-Find Congruence & Law-Gated Rewrite Soundness:
  Formalizes and proves the core invariants of `zed/selfhost/opt/egraph_ac_hashcons_fast.zed`:
    1. Path-compressed union-by-rank union-find maintains a well-founded parent forest
       and an exact equivalence relation (reflexive, symmetric, transitive), invariant
       under iterative path compression and exact least-equivalence extension under union.
    2. Hash-consed e-graph congruence closure preserves semantic denotation soundness:
       canonicalizing children and merging colliding hash-cons entries preserves `EGraphSound`,
       while deterministic node hashing prevents false misses on identical canonical keys.
    3. Exact algebraic law gating (`acCheckLicense`) permits AC flattening and canonical
       sorting ONLY on law-certified associative-commutative carriers (`exactInt`,
       `exactRat`, `exactBool`, `modRing m` with `m ≥ 2`, `octonionInt` addition, or
       explicitly opted-in `approxF64`), strictly refusing `strictF64`, non-associative
       operators (`sub`, `octonionInt` multiplication), invalid moduli (`m < 2`), and
       `@cryptosafe`/secret classes.
    4. Concrete negative-control counterexamples prove that both associativity and
       commutativity are strictly necessary (rounded float-like addition, integer
       subtraction, octonion basis multiplication, and 2×2 matrix multiplication).
    5. Explicit fuel budgets guarantee total termination of path traversal, flattening,
       union, and rebuild fixpoint iteration within `fuel` steps while preserving
       `UFWellFormed` and `EGraphSound` even upon `#fuelExhausted`.

  Zero-Trust Guarantee:
    ZERO `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `partial`, `native_decide`.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/EgraphAcHashconsLawSound.lean
-/

namespace ZedVerify.EgraphAcHashconsLawSound

/-! ## Section 1: Path-Compressed Union-By-Rank Union-Find & Equivalence Relation -/

/-- Flat-array union-find state modeling `uf_parent` and `uf_rank` over classes `0 .. size - 1`. -/
structure UF where
  size   : Nat
  parent : Nat → Nat
  rank   : Nat → Nat

/-- Rank-strict well-formedness invariant for a union-find forest:
    - Parent pointers stay in bounds `[0, size)`.
    - Every non-root strictly increases rank toward its parent (`rank x < rank (parent x)`).
    - All ranks are bounded by `maxRank`. -/
structure UFWellFormed (uf : UF) (maxRank : Nat) : Prop where
  inBounds   : ∀ x, x < uf.size → uf.parent x < uf.size
  rankStrict : ∀ x, x < uf.size → uf.parent x ≠ x → uf.rank x < uf.rank (uf.parent x)
  rankBound  : ∀ x, x < uf.size → uf.rank x ≤ maxRank

/-- Initial empty union-find with `size = 0`. -/
def ufEmpty : UF :=
  { size := 0, parent := id, rank := fun _ => 0 }

theorem ufEmpty_wf : UFWellFormed ufEmpty 0 where
  inBounds x hx := absurd hx (Nat.not_lt_zero x)
  rankStrict x hx := absurd hx (Nat.not_lt_zero x)
  rankBound x hx := absurd hx (Nat.not_lt_zero x)

/-- Push a fresh singleton e-class `id = uf.size` with self-parent and rank 0. -/
def ufPush (uf : UF) : UF :=
  { size   := uf.size + 1
    parent := fun x => if x == uf.size then uf.size else uf.parent x
    rank   := fun x => if x == uf.size then 0 else uf.rank x }

theorem ufPush_wf {uf : UF} {m : Nat} (hwf : UFWellFormed uf m) :
    UFWellFormed (ufPush uf) m where
  inBounds x hx := by
    simp only [ufPush] at hx ⊢
    by_cases h : x = uf.size
    · subst h; simp
    · have hlt : x < uf.size := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hx) h
      have hne : (x == uf.size) = false := beq_false_of_ne h
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact Nat.lt_succ_of_lt (hwf.inBounds x hlt)
  rankStrict x hx hne := by
    simp only [ufPush] at hx hne ⊢
    by_cases h : x = uf.size
    · subst h; simp at hne
    · have hlt : x < uf.size := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hx) h
      have hbeq : (x == uf.size) = false := beq_false_of_ne h
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      have hp_lt : uf.parent x < uf.size := hwf.inBounds x hlt
      have hp_beq : (uf.parent x == uf.size) = false := beq_false_of_ne (Nat.ne_of_lt hp_lt)
      simp only [hp_beq, Bool.false_eq_true, ↓reduceIte]
      exact hwf.rankStrict x hlt hne
  rankBound x hx := by
    simp only [ufPush] at hx ⊢
    by_cases h : x = uf.size
    · subst h; simp
    · have hlt : x < uf.size := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hx) h
      have hbeq : (x == uf.size) = false := beq_false_of_ne h
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact hwf.rankBound x hlt

/-- Read-only bounded parent-pointer chase (`ac_eg_find_imm`). -/
def findImm (par : Nat → Nat) : Nat → Nat → Nat
  | 0,     x => x
  | k + 1, x => if par x == x then x else findImm par k (par x)

theorem findImm_root_fixed (par : Nat → Nat) (r : Nat) (hr : par r = r) :
    ∀ k, findImm par k r = r
  | 0 => rfl
  | k + 1 => by
      simp [findImm, hr]

/-- Every in-bounds node converges to a root within `maxRank - rank x` steps. -/
theorem findImm_reaches_root {uf : UF} {m : Nat} (hwf : UFWellFormed uf m) :
    ∀ (d : Nat) (x : Nat), x < uf.size → m - uf.rank x ≤ d →
      uf.parent (findImm uf.parent d x) = findImm uf.parent d x ∧
      findImm uf.parent d x < uf.size ∧
      (uf.parent x = x ∨ uf.rank x < uf.rank (findImm uf.parent d x)) := by
  intro d
  induction d with
  | zero =>
    intro x hx hle
    have hge : m ≤ uf.rank x := Nat.le_of_sub_eq_zero (Nat.le_zero.mp hle)
    have hroot : uf.parent x = x := by
      by_cases hp : uf.parent x = x
      · exact hp
      · have hlt := hwf.rankStrict x hx hp
        have hbd := hwf.rankBound (uf.parent x) (hwf.inBounds x hx)
        omega
    exact ⟨hroot, hx, Or.inl hroot⟩
  | succ k ih =>
    intro x hx hle
    by_cases hp : uf.parent x = x
    · simp [findImm, hp, hx]
    · have hbeq : (uf.parent x == x) = false := beq_false_of_ne hp
      simp only [findImm, hbeq]
      have hpx_lt : uf.parent x < uf.size := hwf.inBounds x hx
      have hrk_lt : uf.rank x < uf.rank (uf.parent x) := hwf.rankStrict x hx hp
      have hpx_bd : uf.rank (uf.parent x) ≤ m := hwf.rankBound (uf.parent x) hpx_lt
      have hsub : m - uf.rank (uf.parent x) ≤ k := by omega
      have ⟨hroot, hlt, hord⟩ := ih (uf.parent x) hpx_lt hsub
      refine ⟨hroot, hlt, Or.inr ?_⟩
      cases hord with
      | inl hpr =>
        have hfind : findImm uf.parent k (uf.parent x) = uf.parent x :=
          findImm_root_fixed uf.parent (uf.parent x) hpr k
        rw [hfind]; exact hrk_lt
      | inr hlt2 => exact Nat.lt_trans hrk_lt hlt2

/-- Canonical root lookup using the sufficient fuel bound `maxRank`. -/
def ufRoot (uf : UF) (m : Nat) (x : Nat) : Nat :=
  findImm uf.parent m x

theorem findImm_stable {uf : UF} {m : Nat} (hwf : UFWellFormed uf m)
    {x : Nat} (hx : x < uf.size) :
    ∀ k₁ k₂, m - uf.rank x ≤ k₁ → m - uf.rank x ≤ k₂ →
      findImm uf.parent k₁ x = findImm uf.parent k₂ x := by
  intro k₁
  induction k₁ generalizing x with
  | zero =>
    intro k₂ h1 _
    have hroot : uf.parent x = x := (findImm_reaches_root hwf 0 x hx h1).1
    rw [findImm, findImm_root_fixed uf.parent x hroot k₂]
  | succ j₁ ih =>
    intro k₂ h1 h2
    cases k₂ with
    | zero =>
      have hroot : uf.parent x = x := (findImm_reaches_root hwf 0 x hx h2).1
      rw [findImm_root_fixed uf.parent x hroot (j₁ + 1), findImm]
    | succ j₂ =>
      by_cases hp : uf.parent x = x
      · simp [findImm, hp]
      · have hbeq : (uf.parent x == x) = false := beq_false_of_ne hp
        simp only [findImm, hbeq]
        have hpx_lt := hwf.inBounds x hx
        have hrk_lt := hwf.rankStrict x hx hp
        have hpx_bd := hwf.rankBound (uf.parent x) hpx_lt
        exact ih hpx_lt j₂ (by omega) (by omega)

theorem ufRoot_is_root {uf : UF} {m : Nat} (hwf : UFWellFormed uf m)
    {x : Nat} (hx : x < uf.size) :
    uf.parent (ufRoot uf m x) = ufRoot uf m x :=
  (findImm_reaches_root hwf m x hx (Nat.sub_le m (uf.rank x))).1

theorem ufRoot_inBounds {uf : UF} {m : Nat} (hwf : UFWellFormed uf m)
    {x : Nat} (hx : x < uf.size) :
    ufRoot uf m x < uf.size :=
  (findImm_reaches_root hwf m x hx (Nat.sub_le m (uf.rank x))).2.1

theorem ufRoot_idempotent {uf : UF} {m : Nat} (hwf : UFWellFormed uf m)
    {x : Nat} (hx : x < uf.size) :
    ufRoot uf m (ufRoot uf m x) = ufRoot uf m x :=
  findImm_root_fixed uf.parent (ufRoot uf m x) (ufRoot_is_root hwf hx) m

theorem ufRoot_of_parent {uf : UF} {m : Nat} (hwf : UFWellFormed uf m)
    {x : Nat} (hx : x < uf.size) :
    ufRoot uf m (uf.parent x) = ufRoot uf m x := by
  by_cases hp : uf.parent x = x
  · rw [hp]
  · have hpx_lt := hwf.inBounds x hx
    have hrk_lt := hwf.rankStrict x hx hp
    have hpx_bd := hwf.rankBound (uf.parent x) hpx_lt
    have h1 : findImm uf.parent (m + 1) x = findImm uf.parent m (uf.parent x) := by
      have hbeq : (uf.parent x == x) = false := beq_false_of_ne hp
      simp [findImm, hbeq]
    have h2 : findImm uf.parent (m + 1) x = findImm uf.parent m x :=
      findImm_stable hwf hx (m + 1) m (by omega) (by omega)
    rw [ufRoot, ufRoot, ← h1, h2]

theorem ufRoot_rank_gt_of_ne {uf : UF} {m : Nat} (hwf : UFWellFormed uf m)
    {x : Nat} (hx : x < uf.size) (hne : ufRoot uf m x ≠ x) :
    uf.rank x < uf.rank (ufRoot uf m x) := by
  have hord := (findImm_reaches_root hwf m x hx (Nat.sub_le m (uf.rank x))).2.2
  cases hord with
  | inl hp =>
    have hfix : ufRoot uf m x = x := findImm_root_fixed uf.parent x hp m
    exact absurd hfix hne
  | inr hlt => exact hlt

/-- Union-find equivalence relation: two in-bounds nodes share the same canonical root. -/
def ufEquiv (uf : UF) (m : Nat) (a b : Nat) : Prop :=
  ufRoot uf m a = ufRoot uf m b

theorem ufEquiv_refl (uf : UF) (m : Nat) (a : Nat) : ufEquiv uf m a a := rfl

theorem ufEquiv_symm {uf : UF} {m a b : Nat} (h : ufEquiv uf m a b) : ufEquiv uf m b a :=
  h.symm

theorem ufEquiv_trans {uf : UF} {m a b c : Nat}
    (h1 : ufEquiv uf m a b) (h2 : ufEquiv uf m b c) : ufEquiv uf m a c :=
  h1.trans h2

/-- Single-node path compression step: redirect `u` directly to its root `r = ufRoot uf m u`. -/
def ufCompressStep (uf : UF) (u r : Nat) : UF :=
  { uf with parent := fun y => if y == u then r else uf.parent y }

theorem ufCompressStep_wf {uf : UF} {m : Nat} (hwf : UFWellFormed uf m)
    {u : Nat} (hu : u < uf.size) :
    UFWellFormed (ufCompressStep uf u (ufRoot uf m u)) m where
  inBounds x hx := by
    simp only [ufCompressStep] at hx ⊢
    by_cases h : x = u
    · subst h; simp [ufRoot_inBounds hwf hu]
    · simp [beq_false_of_ne h, hwf.inBounds x hx]
  rankStrict x hx hne := by
    simp only [ufCompressStep] at hx hne ⊢
    by_cases h : x = u
    · subst h
      simp only [beq_self_eq_true, ↓reduceIte] at hne ⊢
      exact ufRoot_rank_gt_of_ne hwf hu hne
    · have hbeq : (x == u) = false := beq_false_of_ne h
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      exact hwf.rankStrict x hx hne
  rankBound x hx := hwf.rankBound x hx

/-- Single-step path compression preserves the canonical root of EVERY node in the forest. -/
theorem ufCompressStep_preserves_root {uf : UF} {m : Nat} (hwf : UFWellFormed uf m)
    {u : Nat} (hu : u < uf.size) :
    ∀ x, x < uf.size →
      ufRoot (ufCompressStep uf u (ufRoot uf m u)) m x = ufRoot uf m x := by
  have hwf' := ufCompressStep_wf hwf hu
  have hr_root : uf.parent (ufRoot uf m u) = ufRoot uf m u := ufRoot_is_root hwf hu
  have hr_root' : (ufCompressStep uf u (ufRoot uf m u)).parent (ufRoot uf m u) = ufRoot uf m u := by
    simp only [ufCompressStep]
    by_cases h : ufRoot uf m u = u
    · simp [h]
    · have hb : (ufRoot uf m u == u) = false := beq_false_of_ne h
      simp [hb, hr_root]
  have aux : ∀ d x, x < uf.size → m - uf.rank x ≤ d →
      ufRoot (ufCompressStep uf u (ufRoot uf m u)) m x = ufRoot uf m x := by
    intro d
    induction d with
    | zero =>
      intro x hx hle
      have hroot : uf.parent x = x := (findImm_reaches_root hwf 0 x hx hle).1
      have hroot' : (ufCompressStep uf u (ufRoot uf m u)).parent x = x := by
        simp only [ufCompressStep]
        by_cases h : x = u
        · subst h
          have hfix : ufRoot uf m x = x := findImm_root_fixed uf.parent x hroot m
          simp [hfix]
        · have hb : (x == u) = false := beq_false_of_ne h
          simp [hb, hroot]
      have lhs_eq : ufRoot (ufCompressStep uf u (ufRoot uf m u)) m x = x :=
        findImm_root_fixed _ x hroot' m
      have rhs_eq : ufRoot uf m x = x :=
        findImm_root_fixed _ x hroot m
      rw [lhs_eq, rhs_eq]
    | succ k ih =>
      intro x hx hle
      by_cases hxu : x = u
      · subst hxu
        have hp' : (ufCompressStep uf x (ufRoot uf m x)).parent x = ufRoot uf m x := by
          simp [ufCompressStep]
        have hstep := ufRoot_of_parent hwf' hx
        rw [hp'] at hstep
        have hr_fix : ufRoot (ufCompressStep uf x (ufRoot uf m x)) m (ufRoot uf m x) =
            ufRoot uf m x :=
          findImm_root_fixed _ (ufRoot uf m x) hr_root' m
        rw [← hstep, hr_fix]
      · have hxu_b : (x == u) = false := beq_false_of_ne hxu
        by_cases hroot : uf.parent x = x
        · have hroot' : (ufCompressStep uf u (ufRoot uf m u)).parent x = x := by
            simp only [ufCompressStep, hxu_b, Bool.false_eq_true, ↓reduceIte, hroot]
          have lhs_eq : ufRoot (ufCompressStep uf u (ufRoot uf m u)) m x = x :=
            findImm_root_fixed _ x hroot' m
          have rhs_eq : ufRoot uf m x = x :=
            findImm_root_fixed _ x hroot m
          rw [lhs_eq, rhs_eq]
        · have hp' : (ufCompressStep uf u (ufRoot uf m u)).parent x = uf.parent x := by
            simp only [ufCompressStep, hxu_b, Bool.false_eq_true, ↓reduceIte]
          have hpx_lt := hwf.inBounds x hx
          have hrk_lt := hwf.rankStrict x hx hroot
          have hpx_bd := hwf.rankBound (uf.parent x) hpx_lt
          have h1 := ufRoot_of_parent hwf' hx
          rw [hp'] at h1
          have h2 := ufRoot_of_parent hwf hx
          rw [← h1, ← h2]
          exact ih (uf.parent x) hpx_lt (by omega)
  intro x hx
  exact aux m x hx (Nat.sub_le m (uf.rank x))

/-- Two-pass iterative path compression loop (`ac_eg_find` pass 2):
    walks from `cur` toward `root`, compressing each visited node to point directly to `root`. -/
def ufCompressLoop (uf : UF) (root : Nat) : Nat → Nat → UF
  | 0,     _   => uf
  | k + 1, cur =>
    if cur == root then uf
    else
      let nxt := uf.parent cur
      let uf1 := if nxt == root then uf else ufCompressStep uf cur root
      ufCompressLoop uf1 root k nxt

/-- Full two-pass path-compressed `find` (`ac_eg_find`). -/
def ufFindCompress (uf : UF) (m : Nat) (x : Nat) : UF × Nat :=
  let r := ufRoot uf m x
  (ufCompressLoop uf r m x, r)

theorem ufCompressLoop_wf_and_preserves {m : Nat} :
    ∀ (k : Nat) (uf : UF) (cur root : Nat),
      UFWellFormed uf m →
      cur < uf.size →
      ufRoot uf m cur = root →
      UFWellFormed (ufCompressLoop uf root k cur) m ∧
      (ufCompressLoop uf root k cur).size = uf.size ∧
      (∀ y, y < uf.size → ufRoot (ufCompressLoop uf root k cur) m y = ufRoot uf m y) := by
  intro k
  induction k with
  | zero =>
    intro uf cur root hwf _ _
    exact ⟨hwf, rfl, fun _ _ => rfl⟩
  | succ j ih =>
    intro uf cur root hwf hcur hrt
    simp only [ufCompressLoop]
    by_cases hcr : cur = root
    · have hcr_b : (cur == root) = true := beq_iff_eq.mpr hcr
      simp only [hcr_b, ↓reduceIte]
      exact ⟨hwf, trivial, fun _ _ => trivial⟩
    · have hbeq : (cur == root) = false := beq_false_of_ne hcr
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hnxt_lt : uf.parent cur < uf.size := hwf.inBounds cur hcur
      have hnxt_rt : ufRoot uf m (uf.parent cur) = root := by
        rw [ufRoot_of_parent hwf hcur, hrt]
      by_cases hnr : uf.parent cur = root
      · have hnr_b : (uf.parent cur == root) = true := beq_iff_eq.mpr hnr
        simp only [hnr_b, ↓reduceIte]
        exact ih uf (uf.parent cur) root hwf hnxt_lt hnxt_rt
      · have hnr_beq : (uf.parent cur == root) = false := beq_false_of_ne hnr
        simp only [hnr_beq, Bool.false_eq_true, ↓reduceIte]
        have hwf1 : UFWellFormed (ufCompressStep uf cur root) m := by
          rw [← hrt]; exact ufCompressStep_wf hwf hcur
        have hpres1 : ∀ y, y < uf.size →
            ufRoot (ufCompressStep uf cur root) m y = ufRoot uf m y := by
          rw [← hrt]; exact ufCompressStep_preserves_root hwf hcur
        have hnxt_rt1 : ufRoot (ufCompressStep uf cur root) m (uf.parent cur) = root := by
          rw [hpres1 (uf.parent cur) hnxt_lt, hnxt_rt]
        have ⟨hwf2, hsz2, hpres2⟩ :=
          ih (ufCompressStep uf cur root) (uf.parent cur) root hwf1 hnxt_lt hnxt_rt1
        refine ⟨hwf2, hsz2, fun y hy => ?_⟩
        rw [hpres2 y hy, hpres1 y hy]

/-- Path-compressed `find` preserves `UFWellFormed`, `size`, all canonical roots, and
    the exact equivalence relation `ufEquiv`. -/
theorem ufFindCompress_sound {uf : UF} {m x : Nat}
    (hwf : UFWellFormed uf m) (hx : x < uf.size) :
    let uf' := (ufFindCompress uf m x).1
    let r   := (ufFindCompress uf m x).2
    UFWellFormed uf' m ∧
    uf'.size = uf.size ∧
    r = ufRoot uf m x ∧
    (∀ y, y < uf.size → ufRoot uf' m y = ufRoot uf m y) ∧
    (∀ a b, a < uf.size → b < uf.size → (ufEquiv uf' m a b ↔ ufEquiv uf m a b)) := by
  have ⟨hwf', hsz', hpres'⟩ := ufCompressLoop_wf_and_preserves m uf x (ufRoot uf m x) hwf hx rfl
  refine ⟨hwf', hsz', rfl, hpres', ?_⟩
  intro a b ha hb
  simp only [ufEquiv, ufFindCompress, hpres' a ha, hpres' b hb]

/-- Helper for deterministic winner selection in union-by-rank. -/
def unionWin (uf : UF) (ra rb : Nat) : Nat :=
  let rka := uf.rank ra
  let rkb := uf.rank rb
  if rka > rkb || (rka == rkb && ra < rb) then ra else rb

def unionLose (uf : UF) (ra rb : Nat) : Nat :=
  if unionWin uf ra rb == ra then rb else ra

/-- Union-by-rank with deterministic tie-breaking (`ac_eg_union`):
    returns the updated `UF` and new rank bound `m'`. -/
def ufUnion (uf : UF) (m a b : Nat) : UF × Nat :=
  let ra := ufRoot uf m a
  let rb := ufRoot uf m b
  if ra == rb then
    (uf, m)
  else
    let rka := uf.rank ra
    let rkb := uf.rank rb
    let win := unionWin uf ra rb
    let lose := unionLose uf ra rb
    let rk' := if rka == rkb then (fun y => if y == win then rka + 1 else uf.rank y) else uf.rank
    let m' := if rka == rkb then max m (rka + 1) else m
    ({ size   := uf.size
       parent := fun y => if y == lose then win else uf.parent y
       rank   := rk' }, m')

theorem unionWin_lose_cases (uf : UF) {ra rb : Nat} (hne : ra ≠ rb) :
    (unionWin uf ra rb = ra ∧ unionLose uf ra rb = rb) ∨
    (unionWin uf ra rb = rb ∧ unionLose uf ra rb = ra) := by
  simp only [unionLose, unionWin]
  by_cases h : (decide (uf.rank ra > uf.rank rb) ||
      (uf.rank ra == uf.rank rb && decide (ra < rb))) = true
  · left; simp [h]
  · right; simp [h, beq_false_of_ne (Ne.symm hne)]

/-- Union-by-rank preserves `UFWellFormed` with updated rank bound `m' ≤ m + 1`. -/
theorem ufUnion_wf {uf : UF} {m a b : Nat}
    (hwf : UFWellFormed uf m) (ha : a < uf.size) (hb : b < uf.size) :
    UFWellFormed (ufUnion uf m a b).1 (ufUnion uf m a b).2 ∧
    (ufUnion uf m a b).1.size = uf.size ∧
    (ufUnion uf m a b).2 ≤ m + 1 := by
  have hra_lt : ufRoot uf m a < uf.size := ufRoot_inBounds hwf ha
  have hrb_lt : ufRoot uf m b < uf.size := ufRoot_inBounds hwf hb
  have hra_rt : uf.parent (ufRoot uf m a) = ufRoot uf m a := ufRoot_is_root hwf ha
  have hrb_rt : uf.parent (ufRoot uf m b) = ufRoot uf m b := ufRoot_is_root hwf hb
  unfold ufUnion
  by_cases heq : ufRoot uf m a = ufRoot uf m b
  · have heq_b : (ufRoot uf m a == ufRoot uf m b) = true := beq_iff_eq.mpr heq
    simp only [heq_b, ↓reduceIte]
    exact ⟨hwf, trivial, Nat.le_succ m⟩
  · have hneq_b : (ufRoot uf m a == ufRoot uf m b) = false := beq_false_of_ne heq
    simp only [hneq_b, Bool.false_eq_true, ↓reduceIte]
    have hwl := unionWin_lose_cases uf heq
    have hwin_lt : unionWin uf (ufRoot uf m a) (ufRoot uf m b) < uf.size := by
      rcases hwl with ⟨hw, _⟩ | ⟨hw, _⟩ <;> rw [hw] <;> assumption
    have hwin_rt : uf.parent (unionWin uf (ufRoot uf m a) (ufRoot uf m b)) =
        unionWin uf (ufRoot uf m a) (ufRoot uf m b) := by
      rcases hwl with ⟨hw, _⟩ | ⟨hw, _⟩ <;> rw [hw] <;> assumption
    have hwin_ne_lose :
        unionWin uf (ufRoot uf m a) (ufRoot uf m b) ≠
        unionLose uf (ufRoot uf m a) (ufRoot uf m b) := by
      rcases hwl with ⟨hw, hl⟩ | ⟨hw, hl⟩ <;> rw [hw, hl]
      · exact heq
      · exact Ne.symm heq
    by_cases hrkeq : uf.rank (ufRoot uf m a) = uf.rank (ufRoot uf m b)
    · have hrkeq_b : (uf.rank (ufRoot uf m a) == uf.rank (ufRoot uf m b)) = true :=
        beq_iff_eq.mpr hrkeq
      simp only [hrkeq_b, ↓reduceIte]
      have hwin_rk : uf.rank (unionWin uf (ufRoot uf m a) (ufRoot uf m b)) =
          uf.rank (ufRoot uf m a) := by
        rcases hwl with ⟨hw, _⟩ | ⟨hw, _⟩
        · rw [hw]
        · rw [hw]; exact hrkeq.symm
      have hlose_rk : uf.rank (unionLose uf (ufRoot uf m a) (ufRoot uf m b)) =
          uf.rank (ufRoot uf m a) := by
        rcases hwl with ⟨_, hl⟩ | ⟨_, hl⟩
        · rw [hl]; exact hrkeq.symm
        · rw [hl]
      have hle_m : uf.rank (ufRoot uf m a) ≤ m := hwf.rankBound _ hra_lt
      refine ⟨?_, trivial, by omega⟩
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        by_cases hxl : x = unionLose uf (ufRoot uf m a) (ufRoot uf m b)
        · subst hxl; simp [hwin_lt]
        · have hb' : (x == unionLose uf (ufRoot uf m a) (ufRoot uf m b)) = false :=
            beq_false_of_ne hxl
          simp only [hb', Bool.false_eq_true, ↓reduceIte]
          exact hwf.inBounds x hx
      · intro x hx hne
        by_cases hxl : x = unionLose uf (ufRoot uf m a) (ufRoot uf m b)
        · subst hxl
          have hb_nw : (unionLose uf (ufRoot uf m a) (ufRoot uf m b) ==
              unionWin uf (ufRoot uf m a) (ufRoot uf m b)) = false :=
            beq_false_of_ne (Ne.symm hwin_ne_lose)
          simp only [beq_self_eq_true, ↓reduceIte, hb_nw, Bool.false_eq_true]
          rw [hlose_rk]; omega
        · have hxl_b : (x == unionLose uf (ufRoot uf m a) (ufRoot uf m b)) = false :=
            beq_false_of_ne hxl
          simp only [hxl_b, Bool.false_eq_true, ↓reduceIte] at hne ⊢
          have hxw : x ≠ unionWin uf (ufRoot uf m a) (ufRoot uf m b) := by
            intro h; subst h; exact hne hwin_rt
          have hxw_b : (x == unionWin uf (ufRoot uf m a) (ufRoot uf m b)) = false :=
            beq_false_of_ne hxw
          simp only [hxw_b, Bool.false_eq_true, ↓reduceIte]
          have hlt := hwf.rankStrict x hx hne
          by_cases hpxw : uf.parent x = unionWin uf (ufRoot uf m a) (ufRoot uf m b)
          · have hb' : (uf.parent x == unionWin uf (ufRoot uf m a) (ufRoot uf m b)) = true :=
              beq_iff_eq.mpr hpxw
            simp only [hb', ↓reduceIte]
            rw [hpxw, hwin_rk] at hlt; omega
          · have hb' : (uf.parent x == unionWin uf (ufRoot uf m a) (ufRoot uf m b)) = false :=
              beq_false_of_ne hpxw
            simp only [hb', Bool.false_eq_true, ↓reduceIte]
            exact hlt
      · intro x hx
        by_cases hxw : x = unionWin uf (ufRoot uf m a) (ufRoot uf m b)
        · have hb' : (x == unionWin uf (ufRoot uf m a) (ufRoot uf m b)) = true :=
            beq_iff_eq.mpr hxw
          simp only [hb', ↓reduceIte]; omega
        · have hb' : (x == unionWin uf (ufRoot uf m a) (ufRoot uf m b)) = false :=
            beq_false_of_ne hxw
          simp only [hb', Bool.false_eq_true, ↓reduceIte]
          have := hwf.rankBound x hx; omega
    · have hrkeq_b : (uf.rank (ufRoot uf m a) == uf.rank (ufRoot uf m b)) = false :=
        beq_false_of_ne hrkeq
      simp only [hrkeq_b, Bool.false_eq_true, ↓reduceIte]
      have hrank_lt : uf.rank (unionLose uf (ufRoot uf m a) (ufRoot uf m b)) <
          uf.rank (unionWin uf (ufRoot uf m a) (ufRoot uf m b)) := by
        simp only [unionLose, unionWin, hrkeq_b, Bool.false_and, Bool.or_false]
        by_cases hgt : uf.rank (ufRoot uf m a) > uf.rank (ufRoot uf m b)
        · simp only [decide_eq_true hgt, ↓reduceIte, beq_self_eq_true]
          exact hgt
        · simp only [decide_eq_false hgt, Bool.false_eq_true, ↓reduceIte,
            beq_false_of_ne (Ne.symm heq)]
          omega
      refine ⟨?_, trivial, Nat.le_succ m⟩
      refine ⟨?_, ?_, hwf.rankBound⟩
      · intro x hx
        by_cases hxl : x = unionLose uf (ufRoot uf m a) (ufRoot uf m b)
        · subst hxl; simp [hwin_lt]
        · have hb' : (x == unionLose uf (ufRoot uf m a) (ufRoot uf m b)) = false :=
            beq_false_of_ne hxl
          simp only [hb', Bool.false_eq_true, ↓reduceIte]
          exact hwf.inBounds x hx
      · intro x hx hne
        by_cases hxl : x = unionLose uf (ufRoot uf m a) (ufRoot uf m b)
        · subst hxl
          simp only [beq_self_eq_true, ↓reduceIte]
          exact hrank_lt
        · have hxl_b : (x == unionLose uf (ufRoot uf m a) (ufRoot uf m b)) = false :=
            beq_false_of_ne hxl
          simp only [hxl_b, Bool.false_eq_true, ↓reduceIte] at hne ⊢
          exact hwf.rankStrict x hx hne

/-- Exact root characterization after `ufUnion`: nodes in `lose`'s class redirect to `win`,
    all other nodes keep their exact canonical root. -/
theorem ufUnion_root_spec {uf : UF} {m a b : Nat}
    (hwf : UFWellFormed uf m) (ha : a < uf.size) (hb : b < uf.size) :
    ∀ x, x < uf.size →
      ufRoot (ufUnion uf m a b).1 (ufUnion uf m a b).2 x =
        if ufRoot uf m x = ufRoot uf m a ∨ ufRoot uf m x = ufRoot uf m b then
          unionWin uf (ufRoot uf m a) (ufRoot uf m b)
        else
          ufRoot uf m x := by
  have ⟨hwf', hsz', _⟩ := ufUnion_wf hwf ha hb
  have hra_lt : ufRoot uf m a < uf.size := ufRoot_inBounds hwf ha
  have hrb_lt : ufRoot uf m b < uf.size := ufRoot_inBounds hwf hb
  have hra_rt : uf.parent (ufRoot uf m a) = ufRoot uf m a := ufRoot_is_root hwf ha
  have hrb_rt : uf.parent (ufRoot uf m b) = ufRoot uf m b := ufRoot_is_root hwf hb
  by_cases heq : ufRoot uf m a = ufRoot uf m b
  · have heq_b : (ufRoot uf m a == ufRoot uf m b) = true := beq_iff_eq.mpr heq
    have hwin_eq : unionWin uf (ufRoot uf m a) (ufRoot uf m b) = ufRoot uf m a := by
      simp only [unionWin]; split
      · rfl
      · exact heq.symm
    intro x _
    have huf_eq : ufUnion uf m a b = (uf, m) := by
      unfold ufUnion; simp [heq_b]
    rw [huf_eq, hwin_eq]
    by_cases h : ufRoot uf m x = ufRoot uf m a ∨ ufRoot uf m x = ufRoot uf m b
    · simp only [h, ↓reduceIte]
      cases h with
      | inl h1 => exact h1
      | inr h2 => exact h2.trans heq.symm
    · simp only [h, ↓reduceIte]
  · have hneq_b : (ufRoot uf m a == ufRoot uf m b) = false := beq_false_of_ne heq
    have hwl := unionWin_lose_cases uf heq
    have hwin_ne_lose :
        unionWin uf (ufRoot uf m a) (ufRoot uf m b) ≠
        unionLose uf (ufRoot uf m a) (ufRoot uf m b) := by
      rcases hwl with ⟨hw, hl⟩ | ⟨hw, hl⟩ <;> rw [hw, hl]
      · exact heq
      · exact Ne.symm heq
    have hwin_rt : uf.parent (unionWin uf (ufRoot uf m a) (ufRoot uf m b)) =
        unionWin uf (ufRoot uf m a) (ufRoot uf m b) := by
      rcases hwl with ⟨hw, _⟩ | ⟨hw, _⟩ <;> rw [hw] <;> assumption
    have hlose_lt : unionLose uf (ufRoot uf m a) (ufRoot uf m b) < uf.size := by
      rcases hwl with ⟨_, hl⟩ | ⟨_, hl⟩ <;> rw [hl] <;> assumption
    have hlose_rt : uf.parent (unionLose uf (ufRoot uf m a) (ufRoot uf m b)) =
        unionLose uf (ufRoot uf m a) (ufRoot uf m b) := by
      rcases hwl with ⟨_, hl⟩ | ⟨_, hl⟩ <;> rw [hl] <;> assumption
    have hpar_eq : ∀ y, (ufUnion uf m a b).1.parent y =
        if y == unionLose uf (ufRoot uf m a) (ufRoot uf m b) then
          unionWin uf (ufRoot uf m a) (ufRoot uf m b)
        else
          uf.parent y := by
      intro y; unfold ufUnion; simp [hneq_b]
    have hwin_rt' : (ufUnion uf m a b).1.parent (unionWin uf (ufRoot uf m a) (ufRoot uf m b)) =
        unionWin uf (ufRoot uf m a) (ufRoot uf m b) := by
      rw [hpar_eq, beq_false_of_ne hwin_ne_lose]; exact hwin_rt
    have hlose_root' : ufRoot (ufUnion uf m a b).1 (ufUnion uf m a b).2
        (unionLose uf (ufRoot uf m a) (ufRoot uf m b)) =
        unionWin uf (ufRoot uf m a) (ufRoot uf m b) := by
      have h1 := ufRoot_of_parent hwf' (by rw [hsz']; exact hlose_lt)
      simp only [hpar_eq, beq_self_eq_true, ↓reduceIte] at h1
      rw [← h1]
      exact findImm_root_fixed _ _ hwin_rt' _
    have hmap : ∀ d x, x < uf.size → m - uf.rank x ≤ d →
        ufRoot (ufUnion uf m a b).1 (ufUnion uf m a b).2 x =
          if ufRoot uf m x = unionLose uf (ufRoot uf m a) (ufRoot uf m b) then
            unionWin uf (ufRoot uf m a) (ufRoot uf m b)
          else
            ufRoot uf m x := by
      intro d
      induction d with
      | zero =>
        intro x hx hle
        have hrt : uf.parent x = x := (findImm_reaches_root hwf 0 x hx hle).1
        have hx_rt : ufRoot uf m x = x := findImm_root_fixed uf.parent x hrt m
        rw [hx_rt]
        by_cases hxl : x = unionLose uf (ufRoot uf m a) (ufRoot uf m b)
        · subst hxl; simp only [↓reduceIte]; exact hlose_root'
        · simp only [hxl, ↓reduceIte]
          have hrt' : (ufUnion uf m a b).1.parent x = x := by
            rw [hpar_eq, beq_false_of_ne hxl]; exact hrt
          exact findImm_root_fixed _ x hrt' _
      | succ k ih =>
        intro x hx hle
        by_cases hrt : uf.parent x = x
        · have hx_rt : ufRoot uf m x = x := findImm_root_fixed uf.parent x hrt m
          rw [hx_rt]
          by_cases hxl : x = unionLose uf (ufRoot uf m a) (ufRoot uf m b)
          · subst hxl; simp only [↓reduceIte]; exact hlose_root'
          · simp only [hxl, ↓reduceIte]
            have hrt' : (ufUnion uf m a b).1.parent x = x := by
              rw [hpar_eq, beq_false_of_ne hxl]; exact hrt
            exact findImm_root_fixed _ x hrt' _
        · have hxl : x ≠ unionLose uf (ufRoot uf m a) (ufRoot uf m b) := by
            intro h; subst h; exact hrt hlose_rt
          have hpx_lt := hwf.inBounds x hx
          have hrk_lt := hwf.rankStrict x hx hrt
          have hpx_bd := hwf.rankBound (uf.parent x) hpx_lt
          have h1 := ufRoot_of_parent hwf' (by rw [hsz']; exact hx)
          rw [hpar_eq, beq_false_of_ne hxl] at h1
          have h2 := ufRoot_of_parent hwf hx
          rw [← h1, ← h2]
          exact ih (uf.parent x) hpx_lt (by omega)
    intro x hx
    rw [hmap m x hx (Nat.sub_le m (uf.rank x))]
    rcases hwl with ⟨hw, hl⟩ | ⟨hw, hl⟩
    · rw [hw, hl]
      by_cases hxra : ufRoot uf m x = ufRoot uf m a
      · simp [hxra, heq]
      · by_cases hxrb : ufRoot uf m x = ufRoot uf m b
        · simp [hxrb]
        · simp [hxra, hxrb]
    · rw [hw, hl]
      by_cases hxra : ufRoot uf m x = ufRoot uf m a
      · simp [hxra]
      · by_cases hxrb : ufRoot uf m x = ufRoot uf m b
        · simp [hxrb, Ne.symm heq]
        · simp [hxra, hxrb]

/-- Union-by-rank merges `a` and `b` and produces the exact least equivalence extension. -/
theorem ufUnion_equiv_iff {uf : UF} {m a b : Nat}
    (hwf : UFWellFormed uf m) (ha : a < uf.size) (hb : b < uf.size) :
    ∀ x y, x < uf.size → y < uf.size →
      (ufEquiv (ufUnion uf m a b).1 (ufUnion uf m a b).2 x y ↔
        ufEquiv uf m x y ∨
        (ufEquiv uf m x a ∧ ufEquiv uf m b y) ∨
        (ufEquiv uf m x b ∧ ufEquiv uf m a y)) := by
  have hspec := ufUnion_root_spec hwf ha hb
  have hwin_ab : unionWin uf (ufRoot uf m a) (ufRoot uf m b) = ufRoot uf m a ∨
      unionWin uf (ufRoot uf m a) (ufRoot uf m b) = ufRoot uf m b := by
    simp only [unionWin]; split <;> simp
  intro x y hx hy
  simp only [ufEquiv]
  rw [hspec x hx, hspec y hy]
  have hne_other : ∀ z, ufRoot uf m z ≠ ufRoot uf m a → ufRoot uf m z ≠ ufRoot uf m b →
      ufRoot uf m z ≠ unionWin uf (ufRoot uf m a) (ufRoot uf m b) := by
    intro z hza hzb heq
    rcases hwin_ab with hw | hw
    · exact hza (heq.trans hw)
    · exact hzb (heq.trans hw)
  by_cases hxa : ufRoot uf m x = ufRoot uf m a
  · by_cases hya : ufRoot uf m y = ufRoot uf m a
    · simp [hxa, hya]
    · by_cases hyb : ufRoot uf m y = ufRoot uf m b
      · simp [hxa, hyb]
      · simp only [hxa, true_or, ↓reduceIte, hya, hyb, or_self]
        constructor
        · intro heq; exact absurd heq.symm (hne_other y hya hyb)
        · rintro (h | ⟨_, h⟩ | ⟨_, h⟩)
          · exact absurd h.symm hya
          · exact absurd h.symm hyb
          · exact absurd h.symm hya
  · by_cases hxb : ufRoot uf m x = ufRoot uf m b
    · by_cases hya : ufRoot uf m y = ufRoot uf m a
      · simp [hxb, hya]
      · by_cases hyb : ufRoot uf m y = ufRoot uf m b
        · simp [hxb, hyb]
        · simp only [hxb, or_true, ↓reduceIte, hya, hyb, or_self]
          constructor
          · intro heq; exact absurd heq.symm (hne_other y hya hyb)
          · rintro (h | ⟨_, h⟩ | ⟨_, h⟩)
            · exact absurd h.symm hyb
            · exact absurd h.symm hyb
            · exact absurd h.symm hya
    · by_cases hya : ufRoot uf m y = ufRoot uf m a
      · simp only [hxa, hxb, or_self, ↓reduceIte, hya, true_or]
        constructor
        · intro heq; exact absurd heq (hne_other x hxa hxb)
        · rintro (h | ⟨h, _⟩ | ⟨h, _⟩) <;> exact False.elim h
      · by_cases hyb : ufRoot uf m y = ufRoot uf m b
        · simp only [hxa, hxb, or_self, ↓reduceIte, hyb, or_true]
          constructor
          · intro heq; exact absurd heq (hne_other x hxa hxb)
          · rintro (h | ⟨h, _⟩ | ⟨h, _⟩) <;> exact False.elim h
        · simp only [hxa, hxb, hya, hyb, or_self, ↓reduceIte]
          constructor
          · intro h; exact Or.inl h
          · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
            · exact h
            · exact False.elim h
            · exact False.elim h

/-! ## Section 2: Algebraic Carriers, Operators & Exact Law Gating (`ac_check_license`) -/

/-- Carrier domain tags matching `AcCarrier` in `zed/selfhost/opt/egraph_ac_hashcons_fast.zed`. -/
inductive AcCarrier where
  | exactInt
  | exactRat
  | exactBool
  | modRing (modulus : Int)
  | strictF64
  | approxF64
  | octonionInt
  deriving DecidableEq, Repr

/-- Operator tags matching `AcOp` in `zed/selfhost/opt/egraph_ac_hashcons_fast.zed`. -/
inductive AcOp where
  | constInt
  | constRat
  | var
  | add
  | mul
  | bitAnd
  | bitOr
  | bitXor
  | sub
  deriving DecidableEq, Repr

/-- Law-gating license outcomes matching `AcLicense`. -/
inductive AcLicense where
  | acAllowed
  | refStrictFloat
  | refNonAssoc
  | refCrypto
  | refInvalid
  deriving DecidableEq, Repr

/-- E-graph operation status codes matching `AcStatus`. -/
inductive AcStatus where
  | ok
  | fuelExhausted
  | nodeLimit
  | arityLimit
  | invalidClass
  | cryptoSafeRefused
  deriving DecidableEq, Repr

/-- Configuration matching `AcConfig`. -/
structure AcConfig where
  fuel         : Nat
  maxNodes     : Nat
  maxArity     : Nat
  allowApprox  : Bool
  isCryptosafe : Bool
  deriving DecidableEq, Repr

def opCode : AcOp → Nat
  | .constInt => 1
  | .constRat => 2
  | .var      => 3
  | .add      => 4
  | .mul      => 5
  | .bitAnd   => 6
  | .bitOr    => 7
  | .bitXor   => 8
  | .sub      => 9

/-- Exact algebraic law gate matching `ac_check_license` in `egraph_ac_hashcons_fast.zed`. -/
def acCheckLicense (op : AcOp) (c : AcCarrier) (approx sec : Bool) (cfg : AcConfig) : AcLicense :=
  let oc := opCode op
  if cfg.isCryptosafe || sec then
    .refCrypto
  else if oc < 4 || oc > 8 then
    .refNonAssoc
  else
    let arith := oc ≤ 5
    match c with
    | .exactInt    => .acAllowed
    | .exactRat    => if arith then .acAllowed else .refNonAssoc
    | .exactBool   => if !arith then .acAllowed else .refNonAssoc
    | .modRing m   => if m < 2 then .refInvalid else if arith then .acAllowed else .refNonAssoc
    | .strictF64   => .refStrictFloat
    | .approxF64   => if approx && cfg.allowApprox && arith then .acAllowed else .refStrictFloat
    | .octonionInt => if oc == 4 then .acAllowed else .refNonAssoc

/-- Strict IEEE-754 `f64` is NEVER licensed for AC rewrites under any config or operator. -/
theorem strictF64_never_acAllowed (op : AcOp) (approx sec : Bool) (cfg : AcConfig) :
    acCheckLicense op .strictF64 approx sec cfg ≠ .acAllowed := by
  unfold acCheckLicense
  by_cases h1 : (cfg.isCryptosafe || sec) = true
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (decide (opCode op < 4) || decide (opCode op > 8)) = true
    · simp [h2]
    · simp [h2]

/-- `@cryptosafe` mode or secret e-nodes are ALWAYS refused with `#refCrypto`. -/
theorem cryptosafe_or_secret_always_refCrypto (op : AcOp) (c : AcCarrier)
    (approx sec : Bool) (cfg : AcConfig)
    (h : cfg.isCryptosafe = true ∨ sec = true) :
    acCheckLicense op c approx sec cfg = .refCrypto := by
  unfold acCheckLicense
  have hcond : (cfg.isCryptosafe || sec) = true := by
    cases h with
    | inl h1 => simp [h1]
    | inr h2 => simp [h2]
  simp [hcond]

/-- Subtraction (`#sub`) is NEVER licensed for AC rewrites. -/
theorem sub_never_acAllowed (c : AcCarrier) (approx sec : Bool) (cfg : AcConfig) :
    acCheckLicense .sub c approx sec cfg ≠ .acAllowed := by
  unfold acCheckLicense opCode
  by_cases h1 : (cfg.isCryptosafe || sec) = true <;> simp [h1]

/-- Octonion multiplication is refused (`#refNonAssoc`) when non-secret. -/
theorem octonion_mul_refused (approx : Bool) (cfg : AcConfig) (hc : cfg.isCryptosafe = false) :
    acCheckLicense .mul .octonionInt approx false cfg = .refNonAssoc := by
  simp [acCheckLicense, opCode, hc]

/-- Modular rings with modulus `m < 2` are refused (`#refInvalid`) when non-secret. -/
theorem modRing_invalid_modulus_refused (op : AcOp) (m : Int) (approx : Bool) (cfg : AcConfig)
    (hm : m < 2) (hc : cfg.isCryptosafe = false)
    (hop : op = .add ∨ op = .mul ∨ op = .bitAnd ∨ op = .bitOr ∨ op = .bitXor) :
    acCheckLicense op (.modRing m) approx false cfg = .refInvalid := by
  rcases hop with rfl | rfl | rfl | rfl | rfl <;>
    simp [acCheckLicense, opCode, hc, hm]

/-- `approxF64` requires BOTH `approx = true` AND `cfg.allowApprox = true` AND an arithmetic op. -/
theorem approxF64_requires_explicit_opt_in (op : AcOp) (approx : Bool) (cfg : AcConfig)
    (hc : cfg.isCryptosafe = false)
    (hno : approx = false ∨ cfg.allowApprox = false)
    (hop : op = .add ∨ op = .mul ∨ op = .bitAnd ∨ op = .bitOr ∨ op = .bitXor) :
    acCheckLicense op .approxF64 approx false cfg = .refStrictFloat := by
  rcases hop with rfl | rfl | rfl | rfl | rfl <;>
    rcases hno with h | h <;>
    simp [acCheckLicense, opCode, hc, h]

/-! ## Section 3: Algebraic Law Certificates & AC Flattening / Sorting Soundness -/

/-- Associativity law certificate over a semantic relation `eqv`. -/
structure AssocLawRel {α : Type} (eqv : α → α → Prop) (f : α → α → α) : Prop where
  assoc : ∀ x y z : α, eqv (f (f x y) z) (f x (f y z))

/-- Commutativity law certificate over a semantic relation `eqv`. -/
structure CommLawRel {α : Type} (eqv : α → α → Prop) (f : α → α → α) : Prop where
  comm : ∀ x y : α, eqv (f x y) (f y x)

/-- Combined Associative-Commutative (AC) law certificate for strict equality `(=)`. -/
structure AcLaw {α : Type} (f : α → α → α) : Prop where
  assoc : ∀ x y z : α, f (f x y) z = f x (f y z)
  comm  : ∀ x y : α, f x y = f y x

/-- Left-commutativity (`x ⊕ (y ⊕ z) = y ⊕ (x ⊕ z)`), derived directly from `AcLaw`. -/
theorem AcLaw.left_comm {α : Type} {f : α → α → α} (hlaw : AcLaw f) (x y z : α) :
    f x (f y z) = f y (f x z) := by
  rw [← hlaw.assoc, hlaw.comm x y, hlaw.assoc]

/-- Right-associated n-ary evaluation of a non-empty operand list under binary op `f`. -/
def evalAcList {α : Type} (f : α → α → α) (d : α) : List α → α
  | []      => d
  | [x]     => x
  | x :: xs => f x (evalAcList f d xs)

/-- Associative flattening theorem: concatenating two non-empty operand lists preserves
    `evalAcList` (requires ONLY associativity!). -/
theorem evalAcList_append {α : Type} {f : α → α → α}
    (hassoc : ∀ x y z : α, f (f x y) z = f x (f y z)) (d : α) :
    ∀ xs ys : List α, xs ≠ [] → ys ≠ [] →
      evalAcList f d (xs ++ ys) = f (evalAcList f d xs) (evalAcList f d ys) := by
  intro xs
  induction xs with
  | nil => intro _ hne; exact absurd rfl hne
  | cons x rest ih =>
    intro ys _ hys
    cases rest with
    | nil =>
      cases ys with
      | nil => exact absurd rfl hys
      | cons y yrest => simp [evalAcList]
    | cons x2 rest2 =>
      have hne : x2 :: rest2 ≠ [] := List.cons_ne_nil x2 rest2
      have hsub := ih ys hne hys
      have hne_app : (x2 :: rest2) ++ ys ≠ [] := List.cons_ne_nil x2 (rest2 ++ ys)
      calc
        evalAcList f d ((x :: x2 :: rest2) ++ ys)
            = evalAcList f d (x :: ((x2 :: rest2) ++ ys)) := rfl
        _   = f x (evalAcList f d ((x2 :: rest2) ++ ys)) := by
              cases h : ((x2 :: rest2) ++ ys) with
              | nil => exact absurd h hne_app
              | cons _ _ => rfl
        _   = f x (f (evalAcList f d (x2 :: rest2)) (evalAcList f d ys)) := by rw [hsub]
        _   = f (f x (evalAcList f d (x2 :: rest2))) (evalAcList f d ys) := (hassoc _ _ _).symm
        _   = f (evalAcList f d (x :: x2 :: rest2)) (evalAcList f d ys) := rfl

/-- Single-child AC flattening: replacing a child whose denotation equals `evalAcList f d sub`
    with the spliced list `sub` preserves `evalAcList f d`. -/
theorem acFlatten_splice_sound {α : Type} {f : α → α → α}
    (hassoc : ∀ x y z : α, f (f x y) z = f x (f y z)) (d : α)
    (pre suf sub : List α) (hsub : sub ≠ []) :
    evalAcList f d (pre ++ sub ++ suf) =
      evalAcList f d (pre ++ [evalAcList f d sub] ++ suf) := by
  cases pre with
  | nil =>
    cases suf with
    | nil => simp [evalAcList]
    | cons s ss =>
      simp only [List.nil_append]
      rw [evalAcList_append hassoc d sub (s :: ss) hsub (List.cons_ne_nil s ss)]
      simp [evalAcList]
  | cons p ps =>
    cases suf with
    | nil =>
      simp only [List.append_nil]
      rw [evalAcList_append hassoc d (p :: ps) sub (List.cons_ne_nil p ps) hsub]
      rw [evalAcList_append hassoc d (p :: ps) [evalAcList f d sub] (List.cons_ne_nil p ps) (List.cons_ne_nil _ [])]
      simp [evalAcList]
    | cons s ss =>
      have hps : p :: ps ≠ [] := List.cons_ne_nil p ps
      have hss : s :: ss ≠ [] := List.cons_ne_nil s ss
      have hsub_s : sub ++ (s :: ss) ≠ [] := by
        cases sub with
        | nil => exact absurd rfl hsub
        | cons _ _ => exact List.cons_ne_nil _ _
      simp only [List.append_assoc, List.singleton_append]
      rw [evalAcList_append hassoc d (p :: ps) (sub ++ s :: ss) hps hsub_s]
      rw [evalAcList_append hassoc d sub (s :: ss) hsub hss]
      rw [evalAcList_append hassoc d (p :: ps) (evalAcList f d sub :: s :: ss) hps (List.cons_ne_nil _ _)]
      simp [evalAcList]

/-- Insertion into an ascending-sorted `List Nat` (functional model of `sort_ints_asc`). -/
def insertAsc (x : Nat) : List Nat → List Nat
  | []      => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertAsc x ys

/-- Insertion sort ascending (`sort_ints_asc`). -/
def sortAsc : List Nat → List Nat
  | []      => []
  | x :: xs => insertAsc x (sortAsc xs)

theorem insertAsc_ne_nil (x : Nat) (xs : List Nat) : insertAsc x xs ≠ [] := by
  cases xs with
  | nil => simp [insertAsc]
  | cons y ys =>
    simp only [insertAsc]
    split <;> exact List.cons_ne_nil _ _

theorem sortAsc_eq_nil_iff (xs : List Nat) : sortAsc xs = [] ↔ xs = [] := by
  cases xs with
  | nil => simp [sortAsc]
  | cons x rest =>
    simp only [sortAsc]
    exact ⟨fun h => absurd h (insertAsc_ne_nil x (sortAsc rest)),
           fun h => absurd h (List.cons_ne_nil x rest)⟩

/-- Inserting a child into sorted order preserves AC denotation. -/
theorem evalAcList_insertAsc {α : Type} {f : α → α → α} (hlaw : AcLaw f) (d : α)
    (val : Nat → α) (x : Nat) :
    ∀ xs : List Nat,
      evalAcList f d ((insertAsc x xs).map val) = evalAcList f d ((x :: xs).map val) := by
  intro xs
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertAsc]
    by_cases hle : x ≤ y
    · simp [hle]
    · simp only [hle, ↓reduceIte, List.map_cons]
      have hne : insertAsc x ys ≠ [] := insertAsc_ne_nil x ys
      have h1 : evalAcList f d (val y :: (insertAsc x ys).map val) =
          f (val y) (evalAcList f d ((insertAsc x ys).map val)) := by
        cases h : (insertAsc x ys) with
        | nil => exact absurd h hne
        | cons _ _ => rfl
      rw [h1, ih]
      cases ys with
      | nil =>
        simp only [List.map_nil, List.map_cons, evalAcList]
        exact hlaw.comm (val y) (val x)
      | cons z zs =>
        simp only [List.map_cons, evalAcList]
        exact hlaw.left_comm (val y) (val x) (evalAcList f d (val z :: zs.map val))

/-- Sorting children ascending (`sort_ints_asc`) preserves denotation on ANY AC-certified carrier. -/
theorem evalAcList_sortAsc_sound {α : Type} {f : α → α → α} (hlaw : AcLaw f) (d : α)
    (val : Nat → α) :
    ∀ xs : List Nat,
      evalAcList f d ((sortAsc xs).map val) = evalAcList f d (xs.map val) := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [sortAsc]
    rw [evalAcList_insertAsc hlaw d val x (sortAsc rest)]
    cases rest with
    | nil => rfl
    | cons y ys =>
      have hne : sortAsc (y :: ys) ≠ [] := by
        intro h
        exact List.cons_ne_nil y ys ((sortAsc_eq_nil_iff (y :: ys)).mp h)
      have h1 : evalAcList f d ((x :: sortAsc (y :: ys)).map val) =
          f (val x) (evalAcList f d ((sortAsc (y :: ys)).map val)) := by
        cases h : sortAsc (y :: ys) with
        | nil => exact absurd h hne
        | cons _ _ => rfl
      rw [h1, ih]
      rfl

/-! ## Section 4: Concrete Carrier AC Certifications & Negative-Control Counterexamples -/

/-- Exact integer addition satisfies `AcLaw`. -/
theorem exactInt_add_ac : AcLaw (fun a b : Int => a + b) where
  assoc a b c := Int.add_assoc a b c
  comm  a b   := Int.add_comm a b

/-- Exact integer multiplication satisfies `AcLaw`. -/
theorem exactInt_mul_ac : AcLaw (fun a b : Int => a * b) where
  assoc a b c := Int.mul_assoc a b c
  comm  a b   := Int.mul_comm a b

/-- Exact boolean `and` satisfies `AcLaw`. -/
theorem exactBool_and_ac : AcLaw (fun a b : Bool => a && b) where
  assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  comm  a b   := by cases a <;> cases b <;> rfl

/-- Exact boolean `or` satisfies `AcLaw`. -/
theorem exactBool_or_ac : AcLaw (fun a b : Bool => a || b) where
  assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  comm  a b   := by cases a <;> cases b <;> rfl

/-- Exact boolean `xor` satisfies `AcLaw`. -/
theorem exactBool_xor_ac : AcLaw (fun a b : Bool => xor a b) where
  assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  comm  a b   := by cases a <;> cases b <;> rfl

/-- Modular ring carrier `Z / mZ` for `m ≥ 2`. -/
structure ModElem (m : Nat) where
  val : Nat
  lt  : val < m
  deriving DecidableEq, Repr

def modAdd {m : Nat} (hm : 0 < m) (a b : ModElem m) : ModElem m :=
  ⟨(a.val + b.val) % m, Nat.mod_lt _ hm⟩

def modMul {m : Nat} (hm : 0 < m) (a b : ModElem m) : ModElem m :=
  ⟨(a.val * b.val) % m, Nat.mod_lt _ hm⟩

/-- Modular ring addition `(a + b) mod m` satisfies `AcLaw` for every `m ≥ 2`. -/
theorem modRing_add_ac {m : Nat} (hm : 2 ≤ m) : AcLaw (modAdd (Nat.lt_of_lt_of_le (by omega) hm)) where
  assoc a b c := by
    apply (ModElem.mk.injEq _ _ _ _).mpr
    simp only [modAdd]
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  comm a b := by
    apply (ModElem.mk.injEq _ _ _ _).mpr
    simp only [Nat.add_comm]

/-- Modular ring multiplication `(a * b) mod m` satisfies `AcLaw` for every `m ≥ 2`. -/
theorem modRing_mul_ac {m : Nat} (hm : 2 ≤ m) : AcLaw (modMul (Nat.lt_of_lt_of_le (by omega) hm)) where
  assoc a b c := by
    apply (ModElem.mk.injEq _ _ _ _).mpr
    simp only [modMul]
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  comm a b := by
    apply (ModElem.mk.injEq _ _ _ _).mpr
    simp only [Nat.mul_comm]

/-- Exact rational model `num / den` (`den > 0`) with semantic equivalence `RatEq`. -/
structure ExactRat where
  num : Int
  den : Nat
  pos : 0 < den
  deriving Repr

def RatEq (x y : ExactRat) : Prop :=
  x.num * (y.den : Int) = y.num * (x.den : Int)

def ratAdd (x y : ExactRat) : ExactRat :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Nat.mul_pos x.pos y.pos⟩

def ratMul (x y : ExactRat) : ExactRat :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.pos y.pos⟩

/-- Exact rational addition is associative and commutative under `RatEq`. -/
theorem exactRat_add_ac : AssocLawRel RatEq ratAdd ∧ CommLawRel RatEq ratAdd := by
  constructor
  · refine ⟨fun x y z => ?_⟩
    simp only [RatEq, ratAdd, Int.natCast_mul]
    have h1 : (x.num * ↑y.den + y.num * ↑x.den) * ↑z.den + z.num * (↑x.den * ↑y.den) =
        x.num * (↑y.den * ↑z.den) + (y.num * ↑z.den + z.num * ↑y.den) * ↑x.den := by
      rw [Int.add_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
      rw [Int.add_assoc]
      congr 1
      have hc1 : y.num * (↑x.den * ↑z.den) = y.num * (↑z.den * ↑x.den) := by
        rw [Int.mul_comm (↑x.den : Int) (↑z.den : Int)]
      have hc2 : z.num * (↑x.den * ↑y.den) = z.num * (↑y.den * ↑x.den) := by
        rw [Int.mul_comm (↑x.den : Int) (↑y.den : Int)]
      rw [hc1, hc2]
    have h2 : ((↑x.den : Int) * ↑y.den) * ↑z.den = ↑x.den * (↑y.den * ↑z.den) := Int.mul_assoc _ _ _
    rw [h1, h2]
  · refine ⟨fun x y => ?_⟩
    simp only [RatEq, ratAdd, Int.natCast_mul]
    rw [Int.add_comm (x.num * ↑y.den), Int.mul_comm (↑x.den : Int) (↑y.den : Int)]

/-- Exact rational multiplication is associative and commutative under `RatEq`. -/
theorem exactRat_mul_ac : AssocLawRel RatEq ratMul ∧ CommLawRel RatEq ratMul := by
  constructor
  · refine ⟨fun x y z => ?_⟩
    simp only [RatEq, ratMul, Int.natCast_mul]
    rw [Int.mul_assoc x.num y.num z.num, Int.mul_assoc (↑x.den : Int) (↑y.den : Int) (↑z.den : Int)]
  · refine ⟨fun x y => ?_⟩
    simp only [RatEq, ratMul, Int.natCast_mul]
    rw [Int.mul_comm x.num y.num, Int.mul_comm (↑x.den : Int) (↑y.den : Int)]

/-! ### Negative-Control Counterexamples: Proving Law Certification Is Strictly Necessary -/

/-- Negative Control 1 (Strict IEEE-754 / Rounded Floating-Point Absorption):
    Precision-bounded rounding models finite-mantissa absorption of small terms against
    large magnitudes: `(1000 + 1) + (-1000) = 0 ≠ 1 = 1000 + (1 + (-1000))`. -/
def roundedFloatAdd (x y : Int) : Int :=
  let s := x + y
  if s ≥ 1000 ∨ s ≤ -1000 then (s / 10) * 10 else s

theorem strictFloat_not_assoc :
    ∃ x y z : Int, roundedFloatAdd (roundedFloatAdd x y) z ≠ roundedFloatAdd x (roundedFloatAdd y z) := by
  refine ⟨1000, 1, -1000, ?_⟩
  decide

/-- Negative Control 2 (Subtraction): `Int.sub` violates BOTH associativity AND commutativity. -/
theorem int_sub_not_assoc_and_not_comm :
    (∃ x y z : Int, (x - y) - z ≠ x - (y - z)) ∧
    (∃ x y : Int, x - y ≠ y - x) := by
  exact ⟨⟨1, 2, 3, by decide⟩, ⟨1, 2, by decide⟩⟩

/-- Negative Control 3 (Non-associative Octonion Multiplication):
    Signed octonion basis elements `±e_i` (`i ∈ Fin 8`) using the standard Fano plane
    multiplication table (`(1,2,3), (1,4,5), (1,7,6), (2,4,6), (2,5,7), (3,4,7), (3,6,5)`). -/
structure SignedOctBasis where
  neg : Bool
  idx : Fin 8
  deriving DecidableEq, Repr

def octBasisMulRaw (i j : Fin 8) : Bool × Fin 8 :=
  match i.val, j.val with
  | 0, _ => (false, j)
  | _, 0 => (false, i)
  | 1, 1 => (true,  ⟨0, by omega⟩)
  | 2, 2 => (true,  ⟨0, by omega⟩)
  | 3, 3 => (true,  ⟨0, by omega⟩)
  | 4, 4 => (true,  ⟨0, by omega⟩)
  | 5, 5 => (true,  ⟨0, by omega⟩)
  | 6, 6 => (true,  ⟨0, by omega⟩)
  | 7, 7 => (true,  ⟨0, by omega⟩)
  -- Fano triples (cyclic positive, anti-cyclic negative):
  | 1, 2 => (false, ⟨3, by omega⟩) | 2, 3 => (false, ⟨1, by omega⟩) | 3, 1 => (false, ⟨2, by omega⟩)
  | 2, 1 => (true,  ⟨3, by omega⟩) | 3, 2 => (true,  ⟨1, by omega⟩) | 1, 3 => (true,  ⟨2, by omega⟩)
  | 1, 4 => (false, ⟨5, by omega⟩) | 4, 5 => (false, ⟨1, by omega⟩) | 5, 1 => (false, ⟨4, by omega⟩)
  | 4, 1 => (true,  ⟨5, by omega⟩) | 5, 4 => (true,  ⟨1, by omega⟩) | 1, 5 => (true,  ⟨4, by omega⟩)
  | 1, 7 => (false, ⟨6, by omega⟩) | 7, 6 => (false, ⟨1, by omega⟩) | 6, 1 => (false, ⟨7, by omega⟩)
  | 7, 1 => (true,  ⟨6, by omega⟩) | 6, 7 => (true,  ⟨1, by omega⟩) | 1, 6 => (true,  ⟨7, by omega⟩)
  | 2, 4 => (false, ⟨6, by omega⟩) | 4, 6 => (false, ⟨2, by omega⟩) | 6, 2 => (false, ⟨4, by omega⟩)
  | 4, 2 => (true,  ⟨6, by omega⟩) | 6, 4 => (true,  ⟨2, by omega⟩) | 2, 6 => (true,  ⟨4, by omega⟩)
  | 2, 5 => (false, ⟨7, by omega⟩) | 5, 7 => (false, ⟨2, by omega⟩) | 7, 2 => (false, ⟨5, by omega⟩)
  | 5, 2 => (true,  ⟨7, by omega⟩) | 7, 5 => (true,  ⟨2, by omega⟩) | 2, 7 => (true,  ⟨5, by omega⟩)
  | 3, 4 => (false, ⟨7, by omega⟩) | 4, 7 => (false, ⟨3, by omega⟩) | 7, 3 => (false, ⟨4, by omega⟩)
  | 4, 3 => (true,  ⟨7, by omega⟩) | 7, 4 => (true,  ⟨3, by omega⟩) | 3, 7 => (true,  ⟨4, by omega⟩)
  | 3, 6 => (false, ⟨5, by omega⟩) | 6, 5 => (false, ⟨3, by omega⟩) | 5, 3 => (false, ⟨6, by omega⟩)
  | 6, 3 => (true,  ⟨5, by omega⟩) | 5, 6 => (true,  ⟨3, by omega⟩) | 3, 5 => (true,  ⟨6, by omega⟩)
  | _, _ => (false, ⟨0, by omega⟩)

def octMul (a b : SignedOctBasis) : SignedOctBasis :=
  let (s, idx) := octBasisMulRaw a.idx b.idx
  ⟨xor (xor a.neg b.neg) s, idx⟩

/-- Octonion multiplication is NEITHER associative (`(e1 * e2) * e4 ≠ e1 * (e2 * e4)`)
    NOR commutative (`e1 * e2 ≠ e2 * e1`). -/
theorem octonion_mul_not_assoc_and_not_comm :
    (∃ x y z : SignedOctBasis, octMul (octMul x y) z ≠ octMul x (octMul y z)) ∧
    (∃ x y : SignedOctBasis, octMul x y ≠ octMul y x) := by
  refine ⟨⟨⟨false, ⟨1, by omega⟩⟩, ⟨false, ⟨2, by omega⟩⟩, ⟨false, ⟨4, by omega⟩⟩, by decide⟩,
          ⟨⟨false, ⟨1, by omega⟩⟩, ⟨false, ⟨2, by omega⟩⟩, by decide⟩⟩

/-- Negative Control 4 (Associative-Only Non-Commutative Carrier: 2×2 Integer Matrices):
    Matrix multiplication is associative (so flattening is sound), but NOT commutative
    (so canonical sorting breaks denotation!). -/
structure Mat2 where
  a00 : Int
  a01 : Int
  a10 : Int
  a11 : Int
  deriving DecidableEq, Repr

def mat2Mul (x y : Mat2) : Mat2 :=
  ⟨x.a00 * y.a00 + x.a01 * y.a10, x.a00 * y.a01 + x.a01 * y.a11,
   x.a10 * y.a00 + x.a11 * y.a10, x.a10 * y.a01 + x.a11 * y.a11⟩

theorem mat2_not_comm_so_ac_sort_unsound :
    ∃ x y : Mat2, mat2Mul x y ≠ mat2Mul y x := by
  refine ⟨⟨1, 1, 0, 1⟩, ⟨1, 0, 1, 1⟩, by decide⟩

/-! ## Section 5: Hash-Consed E-Graph Congruence Closure & Fuel-Bounded Termination -/

/-- E-node representation matching `AcNode` in `zed/selfhost/opt/egraph_ac_hashcons_fast.zed`. -/
structure AcNode where
  op       : AcOp
  carrier  : AcCarrier
  approx   : Bool
  secret   : Bool
  a        : Int
  b        : Int
  children : List Nat
  deriving DecidableEq, Repr

/-- Canonicalize an e-node's children through the union-find root map, sorting ascending
    ONLY when `acCheckLicense` returns `.acAllowed`. -/
def canonicalizeNode (uf : UF) (m : Nat) (cfg : AcConfig) (nd : AcNode) : AcNode :=
  let ncs := nd.children.map (ufRoot uf m)
  let lic := acCheckLicense nd.op nd.carrier nd.approx nd.secret cfg
  let cs' := match lic with
    | .acAllowed => sortAsc ncs
    | _          => ncs
  { nd with children := cs' }

/-- Abstract semantic interpreter for an e-node given class valuations `val : Nat → α`. -/
structure SemInterp (α : Type) where
  evalLeaf : AcOp → AcCarrier → Int → Int → α
  evalOp   : AcOp → AcCarrier → List α → α
  /-- Law-soundness obligation: whenever `acCheckLicense` grants `.acAllowed`,
      `evalOp` on that `(op, carrier)` is backed by an `AcLaw`-certified binary op `f`. -/
  acOpOf   : AcOp → AcCarrier → Option ((α → α → α) × α)
  acSound  : ∀ op c approx sec cfg,
    acCheckLicense op c approx sec cfg = .acAllowed →
    ∃ f d, acOpOf op c = some (f, d) ∧ AcLaw f ∧
      ∀ xs : List α, evalOp op c xs = evalAcList f d xs

/-- Semantic denotation of a single `AcNode` under `interp` and class valuation `val`. -/
def evalNode {α : Type} (interp : SemInterp α) (val : Nat → α) (nd : AcNode) : α :=
  match nd.children with
  | [] => interp.evalLeaf nd.op nd.carrier nd.a nd.b
  | _  => interp.evalOp nd.op nd.carrier (nd.children.map val)

/-- E-graph node table entry pairing an `AcNode` with its owning e-class ID. -/
structure EEntry where
  node    : AcNode
  classId : Nat
  deriving DecidableEq, Repr

/-- Formal hash-consed e-graph state with explicit fuel budget and rank bound. -/
structure AcEGraph where
  cfg      : AcConfig
  fuel     : Nat
  uf       : UF
  maxRank  : Nat
  entries  : List EEntry
  dirty    : Bool

/-- Semantic soundness invariant of an `AcEGraph` with respect to valuation `val : Nat → α`:
    1. `uf` is rank-strict well-formed (`UFWellFormed uf maxRank`).
    2. Union-find soundness: equivalent in-bounds classes have identical denotations.
    3. Every stored e-node's class ID and child IDs are in bounds, and the node's denotation
       equals its owning e-class's denotation. -/
structure EGraphSound {α : Type} (interp : SemInterp α) (val : Nat → α) (eg : AcEGraph) : Prop where
  ufWf     : UFWellFormed eg.uf eg.maxRank
  ufSound  : ∀ a b, a < eg.uf.size → b < eg.uf.size →
               ufEquiv eg.uf eg.maxRank a b → val a = val b
  entriesOk : ∀ e ∈ eg.entries,
    e.classId < eg.uf.size ∧
    (∀ c ∈ e.node.children, c < eg.uf.size) ∧
    evalNode interp val e.node = val e.classId

/-- Helper: mapping `val ∘ ufRoot` over in-bounds children equals mapping `val` under `EGraphSound`. -/
theorem map_val_ufRoot_eq {α : Type} {interp : SemInterp α} {val : Nat → α} {eg : AcEGraph}
    (hs : EGraphSound interp val eg) :
    ∀ cs : List Nat, (∀ c ∈ cs, c < eg.uf.size) →
      (cs.map (ufRoot eg.uf eg.maxRank)).map val = cs.map val := by
  intro cs
  induction cs with
  | nil => intro _; rfl
  | cons c rest ih =>
    intro hmem
    have hc : c < eg.uf.size := hmem c (List.mem_cons_self ..)
    have hrt_lt : ufRoot eg.uf eg.maxRank c < eg.uf.size := ufRoot_inBounds hs.ufWf hc
    have heqv : ufEquiv eg.uf eg.maxRank (ufRoot eg.uf eg.maxRank c) c :=
      ufRoot_idempotent hs.ufWf hc
    have hval : val (ufRoot eg.uf eg.maxRank c) = val c :=
      hs.ufSound _ _ hrt_lt hc heqv
    simp only [List.map_cons, hval]
    congr 1
    exact ih (fun y hy => hmem y (List.mem_cons_of_mem c hy))

/-- Canonicalizing an e-node (chasing roots + law-gated AC sorting) preserves its denotation! -/
theorem canonicalizeNode_preserves_denotation {α : Type} {interp : SemInterp α}
    {val : Nat → α} {eg : AcEGraph}
    (hs : EGraphSound interp val eg) (nd : AcNode)
    (hkids : ∀ c ∈ nd.children, c < eg.uf.size) :
    evalNode interp val (canonicalizeNode eg.uf eg.maxRank eg.cfg nd) =
      evalNode interp val nd := by
  simp only [canonicalizeNode, evalNode]
  have hmap : (nd.children.map (ufRoot eg.uf eg.maxRank)).map val = nd.children.map val :=
    map_val_ufRoot_eq hs nd.children hkids
  cases hlic : acCheckLicense nd.op nd.carrier nd.approx nd.secret eg.cfg with
  | acAllowed =>
    have ⟨f, d, _, hlaw, heval⟩ := interp.acSound nd.op nd.carrier nd.approx nd.secret eg.cfg hlic
    cases hcs : nd.children with
    | nil =>
      simp [sortAsc]
    | cons c rest =>
      have hne : sortAsc ((c :: rest).map (ufRoot eg.uf eg.maxRank)) ≠ [] := by
        intro h
        exact List.cons_ne_nil _ _ ((sortAsc_eq_nil_iff _).mp h)
      cases hsrt : sortAsc ((c :: rest).map (ufRoot eg.uf eg.maxRank)) with
      | nil => exact absurd hsrt hne
      | cons s ss =>
        rw [heval, heval]
        have hsort := evalAcList_sortAsc_sound hlaw d val ((c :: rest).map (ufRoot eg.uf eg.maxRank))
        rw [hsrt] at hsort
        rw [hsort]
        rw [hcs] at hmap
        rw [hmap]
  | refStrictFloat | refNonAssoc | refCrypto | refInvalid =>
    cases hcs : nd.children with
    | nil => rfl
    | cons c rest =>
      rw [hcs] at hmap
      simp only [List.map_cons] at hmap ⊢
      rw [hmap]

/-- Congruence Closure Soundness:
    If two e-entries in a sound e-graph canonicalize to the same `AcNode`, then their
    owning e-classes MUST have identical denotations (`val e1.classId = val e2.classId`). -/
theorem congruence_collision_denotation_eq {α : Type} {interp : SemInterp α}
    {val : Nat → α} {eg : AcEGraph}
    (hs : EGraphSound interp val eg)
    {e1 e2 : EEntry} (he1 : e1 ∈ eg.entries) (he2 : e2 ∈ eg.entries)
    (hcoll : canonicalizeNode eg.uf eg.maxRank eg.cfg e1.node =
             canonicalizeNode eg.uf eg.maxRank eg.cfg e2.node) :
    val e1.classId = val e2.classId := by
  have ⟨_, hkids1, heval1⟩ := hs.entriesOk e1 he1
  have ⟨_, hkids2, heval2⟩ := hs.entriesOk e2 he2
  rw [← heval1, ← heval2]
  rw [← canonicalizeNode_preserves_denotation hs e1.node hkids1]
  rw [← canonicalizeNode_preserves_denotation hs e2.node hkids2]
  rw [hcoll]

/-- Merging any two semantically equal e-classes (`val a = val b`) via `ufUnion`
    preserves `EGraphSound`! -/
theorem ufUnion_preserves_EGraphSound {α : Type} {interp : SemInterp α}
    {val : Nat → α} {eg : AcEGraph}
    (hs : EGraphSound interp val eg)
    {a b : Nat} (ha : a < eg.uf.size) (hb : b < eg.uf.size)
    (hval : val a = val b)
    (fuel' : Nat) (dirty' : Bool) :
    EGraphSound interp val
      { eg with fuel := fuel',
                uf := (ufUnion eg.uf eg.maxRank a b).1,
                maxRank := (ufUnion eg.uf eg.maxRank a b).2,
                dirty := dirty' } := by
  have ⟨hwf', hsz', _⟩ := ufUnion_wf hs.ufWf ha hb
  have heqv_iff := ufUnion_equiv_iff hs.ufWf ha hb
  refine ⟨hwf', ?_, ?_⟩
  · intro x y hx hy heqv
    dsimp only at hx hy heqv
    rw [hsz'] at hx hy
    have hcases := (heqv_iff x y hx hy).mp heqv
    rcases hcases with hxy | ⟨hxa, hby⟩ | ⟨hxb, hay⟩
    · exact hs.ufSound x y hx hy hxy
    · exact (hs.ufSound x a hx ha hxa).trans (hval.trans (hs.ufSound b y hb hy hby))
    · exact (hs.ufSound x b hx hb hxb).trans (hval.symm.trans (hs.ufSound a y ha hy hay))
  · intro e he
    have ⟨hc, hkids, heval⟩ := hs.entriesOk e he
    dsimp only
    exact ⟨by omega, fun c hcm => by have := hkids c hcm; omega, heval⟩

/-- Path compression via `ufFindCompress` preserves `EGraphSound`. -/
theorem ufFindCompress_preserves_EGraphSound {α : Type} {interp : SemInterp α}
    {val : Nat → α} {eg : AcEGraph}
    (hs : EGraphSound interp val eg) {x : Nat} (hx : x < eg.uf.size) :
    EGraphSound interp val { eg with uf := (ufFindCompress eg.uf eg.maxRank x).1 } := by
  have ⟨hwf', hsz', _, _, heqv_iff⟩ := ufFindCompress_sound hs.ufWf hx
  refine ⟨hwf', ?_, ?_⟩
  · intro a b ha hb heqv
    dsimp only at ha hb heqv
    rw [hsz'] at ha hb
    exact hs.ufSound a b ha hb ((heqv_iff a b ha hb).mp heqv)
  · intro e he
    have ⟨hc, hkids, heval⟩ := hs.entriesOk e he
    dsimp only
    exact ⟨by omega, fun c hcm => by have := hkids c hcm; omega, heval⟩

/-- Deterministic hash-consing table lookup model: checks exact canonical `AcNode` equality
    (`ac_node_eq`) on hash matches, guaranteeing zero false-positive merges even under hash
    collisions. -/
def hcFindMatch (hashFn : AcNode → Nat) (tbl : List (Nat × AcNode × Nat)) (key : AcNode) :
    Option Nat :=
  match tbl.find? (fun entry => entry.1 == hashFn key && entry.2.1 == key) with
  | some (_, _, cid) => some cid
  | none             => none

/-- Hash-consing hit soundness: any hit returned by `hcFindMatch` corresponds to a stored
    entry with identical `AcNode` key (immune to hash collisions). -/
theorem hcFindMatch_sound (hashFn : AcNode → Nat) (tbl : List (Nat × AcNode × Nat))
    (key : AcNode) (cid : Nat)
    (hhit : hcFindMatch hashFn tbl key = some cid) :
    ∃ h, (h, key, cid) ∈ tbl ∧ h = hashFn key := by
  unfold hcFindMatch at hhit
  cases hfind : tbl.find? (fun entry => entry.1 == hashFn key && entry.2.1 == key) with
  | none => rw [hfind] at hhit; cases hhit
  | some entry =>
    rw [hfind] at hhit
    rcases entry with ⟨h, nd, c⟩
    injection hhit with hcid
    subst hcid
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    rcases hpred with ⟨hh, hnd⟩
    subst hnd
    exact ⟨h, hmem, hh⟩

/-! ### Fuel-Bounded Rebuild Pass & Total Termination Guarantee -/

/-- One hash-cons congruence scan over `entries`, merging colliding classes using `ufUnion`
    (refusing merges when `cfg.isCryptosafe = true` or either node is secret). -/
def rebuildScan (hashFn : AcNode → Nat) (eg : AcEGraph) :
    List (Nat × AcNode × Nat) → List EEntry → AcEGraph × Bool
  | _, [] => (eg, false)
  | tbl, e :: rest =>
    if e.node.secret then
      rebuildScan hashFn eg tbl rest
    else
      let key := canonicalizeNode eg.uf eg.maxRank eg.cfg e.node
      let h := hashFn key
      match hcFindMatch hashFn tbl key with
      | some hitCid =>
        let ra := ufRoot eg.uf eg.maxRank hitCid
        let rb := ufRoot eg.uf eg.maxRank e.classId
        if ra == rb then
          rebuildScan hashFn eg tbl rest
        else
          let res := ufUnion eg.uf eg.maxRank ra rb
          let eg1 := { eg with uf := res.1, maxRank := res.2, dirty := true }
          let (eg2, _) := rebuildScan hashFn eg1 tbl rest
          (eg2, true)
      | none =>
        rebuildScan hashFn eg ((h, key, e.classId) :: tbl) rest

/-- Fuel-bounded rebuild fixpoint loop (`ac_eg_rebuild`):
    - No-op (`#ok`) if `cfg.isCryptosafe = true` or `dirty = false`.
    - Fails closed (`#fuelExhausted`) if `dirty = true` and `fuel = 0`.
    - Otherwise consumes 1 fuel, runs `rebuildScan`, and iterates until fixpoint or fuel = 0.
    Structural recursion on `fuel` guarantees total termination with zero `partial`. -/
def acEgRebuildLoop (hashFn : AcNode → Nat) : Nat → AcEGraph → AcEGraph × AcStatus
  | 0, eg =>
    if eg.cfg.isCryptosafe || !eg.dirty then (eg, .ok)
    else ({ eg with fuel := 0 }, .fuelExhausted)
  | f + 1, eg =>
    if eg.cfg.isCryptosafe || !eg.dirty then
      (eg, .ok)
    else
      let eg0 := { eg with fuel := f, dirty := false }
      let (eg1, merged) := rebuildScan hashFn eg0 [] eg0.entries
      if merged && eg1.dirty then
        acEgRebuildLoop hashFn f eg1
      else
        (eg1, .ok)

/-- Entry point for fuel-bounded e-graph rebuild using `eg.fuel`. -/
def acEgRebuild (hashFn : AcNode → Nat) (eg : AcEGraph) : AcEGraph × AcStatus :=
  acEgRebuildLoop hashFn eg.fuel eg

/-- Helper: every table entry accumulated during `rebuildScan` represents a valid e-entry
    whose denotation matches `evalNode interp val key`. -/
def TableSound {α : Type} (interp : SemInterp α) (val : Nat → α) (eg : AcEGraph)
    (tbl : List (Nat × AcNode × Nat)) : Prop :=
  ∀ h key cid, (h, key, cid) ∈ tbl →
    cid < eg.uf.size ∧ evalNode interp val key = val cid

/-- `rebuildScan` preserves `EGraphSound` across all hash-cons congruence merges. -/
theorem rebuildScan_preserves_EGraphSound {α : Type} {interp : SemInterp α}
    {val : Nat → α} (hashFn : AcNode → Nat) :
    ∀ (es : List EEntry) (eg : AcEGraph) (tbl : List (Nat × AcNode × Nat)),
      EGraphSound interp val eg →
      TableSound interp val eg tbl →
      (∀ e ∈ es, e ∈ eg.entries) →
      EGraphSound interp val (rebuildScan hashFn eg tbl es).1 := by
  intro es
  induction es with
  | nil =>
    intro eg tbl hs _ _
    exact hs
  | cons e rest ih =>
    intro eg tbl hs htbl hsub
    simp only [rebuildScan]
    by_cases hsec : e.node.secret = true
    · simp only [hsec, ↓reduceIte]
      exact ih eg tbl hs htbl (fun x hx => hsub x (List.mem_cons_of_mem e hx))
    · simp only [hsec, Bool.false_eq_true, ↓reduceIte]
      have he_mem : e ∈ eg.entries := hsub e (List.mem_cons_self ..)
      have ⟨he_cid_lt, he_kids, he_eval⟩ := hs.entriesOk e he_mem
      have hkey_eval :
          evalNode interp val (canonicalizeNode eg.uf eg.maxRank eg.cfg e.node) = val e.classId := by
        rw [canonicalizeNode_preserves_denotation hs e.node he_kids, he_eval]
      cases hhit : hcFindMatch hashFn tbl (canonicalizeNode eg.uf eg.maxRank eg.cfg e.node) with
      | none =>
        have htbl' : TableSound interp val eg
            ((hashFn (canonicalizeNode eg.uf eg.maxRank eg.cfg e.node),
              canonicalizeNode eg.uf eg.maxRank eg.cfg e.node, e.classId) :: tbl) := by
          intro h' k' c' hmem'
          cases hmem' with
          | head => exact ⟨he_cid_lt, hkey_eval⟩
          | tail _ hm => exact htbl h' k' c' hm
        exact ih eg _ hs htbl' (fun x hx => hsub x (List.mem_cons_of_mem e hx))
      | some hitCid =>
        have ⟨h', hmem_tbl, _⟩ := hcFindMatch_sound hashFn tbl _ hitCid hhit
        have ⟨hhit_lt, hhit_eval⟩ := htbl h' _ hitCid hmem_tbl
        have hval_eq : val hitCid = val e.classId := hhit_eval.symm.trans hkey_eval
        by_cases hrab : ufRoot eg.uf eg.maxRank hitCid = ufRoot eg.uf eg.maxRank e.classId
        · have hrab_b : (ufRoot eg.uf eg.maxRank hitCid == ufRoot eg.uf eg.maxRank e.classId) = true :=
            beq_iff_eq.mpr hrab
          simp only [hrab_b, ↓reduceIte]
          exact ih eg tbl hs htbl (fun x hx => hsub x (List.mem_cons_of_mem e hx))
        · have hrab_b : (ufRoot eg.uf eg.maxRank hitCid == ufRoot eg.uf eg.maxRank e.classId) = false :=
            beq_false_of_ne hrab
          simp only [hrab_b, Bool.false_eq_true, ↓reduceIte]
          have hra_lt : ufRoot eg.uf eg.maxRank hitCid < eg.uf.size :=
            ufRoot_inBounds hs.ufWf hhit_lt
          have hrb_lt : ufRoot eg.uf eg.maxRank e.classId < eg.uf.size :=
            ufRoot_inBounds hs.ufWf he_cid_lt
          have hra_val : val (ufRoot eg.uf eg.maxRank hitCid) = val hitCid :=
            hs.ufSound _ _ hra_lt hhit_lt (ufRoot_idempotent hs.ufWf hhit_lt)
          have hrb_val : val (ufRoot eg.uf eg.maxRank e.classId) = val e.classId :=
            hs.ufSound _ _ hrb_lt he_cid_lt (ufRoot_idempotent hs.ufWf he_cid_lt)
          have hmerge_val :
              val (ufRoot eg.uf eg.maxRank hitCid) = val (ufRoot eg.uf eg.maxRank e.classId) :=
            hra_val.trans (hval_eq.trans hrb_val.symm)
          have hs1 := ufUnion_preserves_EGraphSound hs hra_lt hrb_lt hmerge_val eg.fuel true
          have hsz1 : (ufUnion eg.uf eg.maxRank (ufRoot eg.uf eg.maxRank hitCid)
              (ufRoot eg.uf eg.maxRank e.classId)).1.size = eg.uf.size :=
            (ufUnion_wf hs.ufWf hra_lt hrb_lt).2.1
          have htbl1 : TableSound interp val
              { eg with uf := (ufUnion eg.uf eg.maxRank (ufRoot eg.uf eg.maxRank hitCid)
                                (ufRoot eg.uf eg.maxRank e.classId)).1,
                        maxRank := (ufUnion eg.uf eg.maxRank (ufRoot eg.uf eg.maxRank hitCid)
                                     (ufRoot eg.uf eg.maxRank e.classId)).2,
                        dirty := true } tbl := by
            intro h0 k0 c0 hm0
            have ⟨hc0, he0⟩ := htbl h0 k0 c0 hm0
            dsimp only
            exact ⟨by omega, he0⟩
          exact ih _ tbl hs1 htbl1 (fun x hx => hsub x (List.mem_cons_of_mem e hx))

/-- Fuel-bounded rebuild preserves `EGraphSound` for EVERY fuel budget `f : Nat`,
    including when rebuild terminates early with `#fuelExhausted`. -/
theorem acEgRebuildLoop_preserves_EGraphSound {α : Type} {interp : SemInterp α}
    {val : Nat → α} (hashFn : AcNode → Nat) :
    ∀ (f : Nat) (eg : AcEGraph),
      EGraphSound interp val eg →
      EGraphSound interp val (acEgRebuildLoop hashFn f eg).1 := by
  intro f
  induction f with
  | zero =>
    intro eg hs
    simp only [acEgRebuildLoop]
    split
    · exact hs
    · exact ⟨hs.ufWf, hs.ufSound, hs.entriesOk⟩
  | succ k ih =>
    intro eg hs
    simp only [acEgRebuildLoop]
    split
    · exact hs
    · have hs0 : EGraphSound interp val { eg with fuel := k, dirty := false } :=
        ⟨hs.ufWf, hs.ufSound, hs.entriesOk⟩
      have htbl0 : TableSound interp val { eg with fuel := k, dirty := false } [] := by
        intro _ _ _ hm; cases hm
      have hs1 : EGraphSound interp val
          (rebuildScan hashFn { eg with fuel := k, dirty := false } [] eg.entries).1 :=
        rebuildScan_preserves_EGraphSound hashFn eg.entries { eg with fuel := k, dirty := false }
          [] hs0 htbl0 (fun _ hm => hm)
      split
      · exact ih _ hs1
      · exact hs1

/-- Helper: `rebuildScan` does not modify the outer pass `fuel` field. -/
theorem rebuildScan_preserves_fuel (hashFn : AcNode → Nat) :
    ∀ (es : List EEntry) (g : AcEGraph) (tbl : List (Nat × AcNode × Nat)),
      (rebuildScan hashFn g tbl es).1.fuel = g.fuel := by
  intro es
  induction es with
  | nil => intro g tbl; rfl
  | cons e rest ihs =>
    intro g tbl
    simp only [rebuildScan]
    by_cases hsec : e.node.secret = true
    · simp only [hsec, ↓reduceIte]
      exact ihs g tbl
    · simp only [hsec, Bool.false_eq_true, ↓reduceIte]
      cases hcFindMatch hashFn tbl (canonicalizeNode g.uf g.maxRank g.cfg e.node) with
      | none => exact ihs g _
      | some hitCid =>
        by_cases hrab : ufRoot g.uf g.maxRank hitCid = ufRoot g.uf g.maxRank e.classId
        · have hb : (ufRoot g.uf g.maxRank hitCid == ufRoot g.uf g.maxRank e.classId) = true :=
            beq_iff_eq.mpr hrab
          simp only [hb, ↓reduceIte]
          exact ihs g tbl
        · have hb : (ufRoot g.uf g.maxRank hitCid == ufRoot g.uf g.maxRank e.classId) = false :=
            beq_false_of_ne hrab
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          exact ihs _ tbl

/-- Fuel monotonicity & termination outcome: `acEgRebuildLoop` always terminates in at most
    `f` passes, returning either `.ok` or `.fuelExhausted`, with final `fuel ≤ f`. -/
theorem acEgRebuildLoop_fuel_termination (hashFn : AcNode → Nat) :
    ∀ (f : Nat) (eg : AcEGraph),
      eg.fuel ≤ f →
      ((acEgRebuildLoop hashFn f eg).2 = .ok ∨ (acEgRebuildLoop hashFn f eg).2 = .fuelExhausted) ∧
      (acEgRebuildLoop hashFn f eg).1.fuel ≤ f ∧
      ((acEgRebuildLoop hashFn f eg).2 = .fuelExhausted → (acEgRebuildLoop hashFn f eg).1.fuel = 0) := by
  intro f
  induction f with
  | zero =>
    intro eg hle
    simp only [acEgRebuildLoop]
    split
    · exact ⟨Or.inl rfl, hle, fun h => by cases h⟩
    · exact ⟨Or.inr rfl, Nat.le_refl 0, fun _ => rfl⟩
  | succ k ih =>
    intro eg hle
    simp only [acEgRebuildLoop]
    split
    · exact ⟨Or.inl rfl, hle, fun h => by cases h⟩
    · have hf1 : (rebuildScan hashFn { eg with fuel := k, dirty := false } [] eg.entries).1.fuel = k :=
        rebuildScan_preserves_fuel hashFn eg.entries { eg with fuel := k, dirty := false } []
      split
      · have ⟨hst, hfl, hz⟩ := ih _ (Nat.le_of_eq hf1)
        exact ⟨hst, Nat.le_succ_of_le hfl, hz⟩
      · dsimp only
        exact ⟨Or.inl rfl, by omega, fun h => by cases h⟩

/-- Cryptosafe non-interference: when `cfg.isCryptosafe = true`, `acEgRebuild` leaves the
    e-graph completely unchanged and returns `.ok`. -/
theorem acEgRebuild_cryptosafe_noop (hashFn : AcNode → Nat) (eg : AcEGraph)
    (hc : eg.cfg.isCryptosafe = true) :
    acEgRebuild hashFn eg = (eg, .ok) := by
  unfold acEgRebuild
  cases eg.fuel with
  | zero => simp [acEgRebuildLoop, hc]
  | succ k => simp [acEgRebuildLoop, hc]

/-! ## Section 6: Master Zero-Trust Soundness Theorem -/

/-- Master Soundness Theorem for Wave 83 (`w83_lean_07_egraph_ac_hashcons`):
    Unifies:
    1. Path-compressed union-find equivalence relation & least-equivalence union-by-rank;
    2. Hash-consed e-graph congruence closure & collision-immune lookup soundness;
    3. Law-gated AC flattening & canonical sorting soundness on certified AC carriers
       (`exactInt`, `exactBool`, `modRing m` for `m ≥ 2`, `exactRat`);
    4. Fail-closed refusal of non-AC, strict IEEE-754 float, invalid modulus, and `@cryptosafe`
       cases, backed by explicit negative-control counterexamples;
    5. Fuel-bounded total termination & `EGraphSound` preservation (even on `#fuelExhausted`). -/
theorem egraph_ac_hashcons_law_master_soundness :
    -- (1) Path-compressed union-find maintains an equivalence relation & exact union extension
    (∀ (uf : UF) (m x : Nat), UFWellFormed uf m → x < uf.size →
      let uf' := (ufFindCompress uf m x).1
      let r   := (ufFindCompress uf m x).2
      UFWellFormed uf' m ∧ r = ufRoot uf m x ∧
      (∀ a b, a < uf.size → b < uf.size → (ufEquiv uf' m a b ↔ ufEquiv uf m a b))) ∧
    (∀ (uf : UF) (m a b : Nat), UFWellFormed uf m → a < uf.size → b < uf.size →
      UFWellFormed (ufUnion uf m a b).1 (ufUnion uf m a b).2 ∧
      (∀ x y, x < uf.size → y < uf.size →
        (ufEquiv (ufUnion uf m a b).1 (ufUnion uf m a b).2 x y ↔
          ufEquiv uf m x y ∨
          (ufEquiv uf m x a ∧ ufEquiv uf m b y) ∨
          (ufEquiv uf m x b ∧ ufEquiv uf m a y)))) ∧
    -- (2) Certified AC flattening & canonical sorting preserve denotation
    (∀ {α : Type} {f : α → α → α}, AcLaw f →
      ∀ (d : α) (val : Nat → α) (xs : List Nat),
        evalAcList f d ((sortAsc xs).map val) = evalAcList f d (xs.map val)) ∧
    (AcLaw (fun a b : Int => a + b) ∧
     AcLaw (fun a b : Int => a * b) ∧
     AcLaw (fun a b : Bool => a && b) ∧
     AcLaw (fun a b : Bool => a || b) ∧
     AcLaw (fun a b : Bool => xor a b) ∧
     (∀ m (hm : 2 ≤ m), AcLaw (modAdd (Nat.lt_of_lt_of_le (by omega) hm))) ∧
     (∀ m (hm : 2 ≤ m), AcLaw (modMul (Nat.lt_of_lt_of_le (by omega) hm))) ∧
     (AssocLawRel RatEq ratAdd ∧ CommLawRel RatEq ratAdd) ∧
     (AssocLawRel RatEq ratMul ∧ CommLawRel RatEq ratMul)) ∧
    -- (3) Strict law gating & negative-control necessity counterexamples
    (∀ op approx sec cfg, acCheckLicense op .strictF64 approx sec cfg ≠ .acAllowed) ∧
    (∀ op c approx sec cfg, (cfg.isCryptosafe = true ∨ sec = true) →
      acCheckLicense op c approx sec cfg = .refCrypto) ∧
    ((∃ x y z : Int, roundedFloatAdd (roundedFloatAdd x y) z ≠ roundedFloatAdd x (roundedFloatAdd y z)) ∧
     (∃ x y z : Int, (x - y) - z ≠ x - (y - z)) ∧
     (∃ x y z : SignedOctBasis, octMul (octMul x y) z ≠ octMul x (octMul y z)) ∧
     (∃ x y : Mat2, mat2Mul x y ≠ mat2Mul y x)) ∧
    -- (4) Hash-cons congruence & fuel-bounded rebuild termination + soundness preservation
    (∀ {α : Type} (interp : SemInterp α) (val : Nat → α) (hashFn : AcNode → Nat) (eg : AcEGraph),
      EGraphSound interp val eg →
      EGraphSound interp val (acEgRebuild hashFn eg).1 ∧
      ((acEgRebuild hashFn eg).2 = .ok ∨ (acEgRebuild hashFn eg).2 = .fuelExhausted) ∧
      (acEgRebuild hashFn eg).1.fuel ≤ eg.fuel ∧
      ((acEgRebuild hashFn eg).2 = .fuelExhausted → (acEgRebuild hashFn eg).1.fuel = 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro uf m x hwf hx
    have ⟨hwf', _, hr, _, heqv⟩ := ufFindCompress_sound hwf hx
    exact ⟨hwf', hr, heqv⟩
  · intro uf m a b hwf ha hb
    exact ⟨(ufUnion_wf hwf ha hb).1, ufUnion_equiv_iff hwf ha hb⟩
  · intro α f hlaw d val xs
    exact evalAcList_sortAsc_sound hlaw d val xs
  · exact ⟨exactInt_add_ac, exactInt_mul_ac, exactBool_and_ac, exactBool_or_ac,
           exactBool_xor_ac, fun _ hm => modRing_add_ac hm, fun _ hm => modRing_mul_ac hm,
           exactRat_add_ac, exactRat_mul_ac⟩
  · exact strictF64_never_acAllowed
  · exact cryptosafe_or_secret_always_refCrypto
  · exact ⟨strictFloat_not_assoc, int_sub_not_assoc_and_not_comm.1,
           octonion_mul_not_assoc_and_not_comm.1, mat2_not_comm_so_ac_sort_unsound⟩
  · intro α interp val hashFn eg hs
    have hsound := acEgRebuildLoop_preserves_EGraphSound hashFn eg.fuel eg hs
    have hterm := acEgRebuildLoop_fuel_termination hashFn eg.fuel eg (Nat.le_refl eg.fuel)
    exact ⟨hsound, hterm.1, hterm.2.1, hterm.2.2⟩

end ZedVerify.EgraphAcHashconsLawSound

#print axioms ZedVerify.EgraphAcHashconsLawSound.egraph_ac_hashcons_law_master_soundness
