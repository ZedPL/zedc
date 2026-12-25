/-
  Zero-Trust Lean 4 Proofs: Multi-Block `@cryptosafe` x86-64 Machine-Code Taint Verification
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/X64CryptoSafeMultiBlockTaintSound.lean

  Mirrors Audit Proofs L6 — multi-block `@cryptosafe` machine-code taint verification
  (`zed/backend/x64_full/mop_verify.zed`):

    Part 1 — Finite-Height Secret-Taint Product Lattice `(RegTaint × SlotTaint)`
      - Pointwise order `TaintLe`, bitwise join `taintJoin` (`⊔`), bottom, top
      - Full join-semilattice laws (reflexivity, antisymmetry, transitivity,
        commutativity, associativity, idempotence, upper bounds, least upper bound)
      - Strict finite-height rank `taintRank ≤ nRegs + nSlots` and CFG-wide
        product lattice `CfgTaint` with `cfgRank ≤ nBlocks * (nRegs + nSlots)`

    Part 2 — Multi-Block x86-64 CFG, Concrete Operational Semantics & Leakage Trace
      - Finite register set (`Fin nRegs`), finite stack-slot set (`Fin nSlots`),
        finite basic-block set (`Fin nBlocks`)
      - Constant-time ALU, `cmov`, immediate/self-xor scrubbing, stack-slot load/store/zero,
        indexed memory load/store, variable-latency ops (`idiv`, variable shift),
        unconditional jumps (loops/backedges), conditional branches, and `ret`
      - Observable trace capturing PC sequence, memory-address sequence, and
        variable-latency operand observations

    Part 3 — Monotone Abstract Transfer `stepTaint` & Bounded-Step Worklist Fixpoint
      - `stepInstTaint`, `stepBodyTaint`, `cfgStep`
      - Monotonicity (`stepInstTaint_mono`, `stepBodyTaint_mono`, `cfgStep_mono`)
      - Inflationary iteration `iterFixpoint` terminates in `≤ nBlocks * (nRegs + nSlots) + 1`
        steps and yields the least post-fixpoint inductive invariant `Inv`

    Part 4 — Multi-Block Post-Fixpoint Soundness, Constant-Time Non-Interference &
             Complete Exit Scrubbing
      - `postFixpoint_inductive_soundness`: every reachable concrete state along ANY
        loop/branch path satisfies `LowEquiv (Inv bb)` (every secret-dependent reg or
        stack slot is marked tainted in `Inv bb`)
      - `multiblock_ct_noninterference_and_exit_scrubbing`: any two secret-equivalent
        executions have identical full traces, identical PC traces, identical
        memory-address traces, identical variable-latency observations, and zero
        leaked secret state in non-return registers and stack slots at return
      - `end_to_end_worklist_verify_noninterference`: composes bounded-step fixpoint
        computation with multi-block verification and non-interference

    Part 5 — Concrete Positive Witness & Fail-Closed Negative Controls
      - Positive multi-block loop with `cmov`, spill, and complete exit scrubbing
      - Negative controls: secret backedge branch, secret memory address, and
        unscrubbed exit state (each rejected by verifier + concrete divergence proof)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/X64CryptoSafeMultiBlockTaintSound.lean
-/

namespace ZedVerify.X64CryptoSafeMultiBlockTaintSound

/-! ============================================================================
    Part 1: Finite-Height Secret-Taint Product Lattice `(RegTaint × SlotTaint)`
    ============================================================================ -/

/-- Register taint vector over a finite set of `nRegs` architectural registers. -/
abbrev RegTaint (nRegs : Nat) := Fin nRegs → Bool

/-- Stack-slot taint vector over a finite set of `nSlots` stack frame slots. -/
abbrev SlotTaint (nSlots : Nat) := Fin nSlots → Bool

/-- Product secret-taint abstract state `(RegTaint × SlotTaint)`. -/
abbrev TaintState (nRegs nSlots : Nat) := RegTaint nRegs × SlotTaint nSlots

/-- Per-block taint map across a finite CFG of `nBlocks` basic blocks. -/
abbrev CfgTaint (nBlocks nRegs nSlots : Nat) := Fin nBlocks → TaintState nRegs nSlots

/-- Boolean implication order on 1-bit secret taint (`false ≤ true`). -/
def boolLe (a b : Bool) : Bool := !a || b

/-- Pointwise order on a finite boolean vector. -/
def vecLe {n : Nat} (f g : Fin n → Bool) : Prop :=
  ∀ i : Fin n, f i = true → g i = true

/-- Computable pointwise order on a finite boolean vector. -/
def vecLeB : {n : Nat} → (Fin n → Bool) → (Fin n → Bool) → Bool
  | 0, _, _ => true
  | n + 1, f, g =>
    boolLe (f ⟨n, Nat.lt_succ_self n⟩) (g ⟨n, Nat.lt_succ_self n⟩) &&
      vecLeB (fun i : Fin n => f i.castSucc) (fun i : Fin n => g i.castSucc)

/-- Computable pointwise equality on a finite boolean vector. -/
def vecEqB : {n : Nat} → (Fin n → Bool) → (Fin n → Bool) → Bool
  | 0, _, _ => true
  | n + 1, f, g =>
    (f ⟨n, Nat.lt_succ_self n⟩ == g ⟨n, Nat.lt_succ_self n⟩) &&
      vecEqB (fun i : Fin n => f i.castSucc) (fun i : Fin n => g i.castSucc)

/-- Number of `true` bits in a finite boolean vector (lattice rank). -/
def countTrue : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, f =>
    (if f ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) +
      countTrue (fun i : Fin n => f i.castSucc)

/-- Bitwise join on a finite boolean vector. -/
def vecJoin {n : Nat} (f g : Fin n → Bool) : Fin n → Bool :=
  fun i => f i || g i

/-- Functional update on a finite vector. -/
def vecUpdate {n : Nat} {α : Type} (f : Fin n → α) (idx : Fin n) (v : α) : Fin n → α :=
  fun i => if i = idx then v else f i

/-- Product lattice order on `TaintState nRegs nSlots`. -/
def TaintLe {nRegs nSlots : Nat} (t1 t2 : TaintState nRegs nSlots) : Prop :=
  vecLe t1.1 t2.1 ∧ vecLe t1.2 t2.2

/-- Computable product lattice order on `TaintState nRegs nSlots`. -/
def taintLeB {nRegs nSlots : Nat} (t1 t2 : TaintState nRegs nSlots) : Bool :=
  vecLeB t1.1 t2.1 && vecLeB t1.2 t2.2

/-- Computable product lattice equality on `TaintState nRegs nSlots`. -/
def taintEqB {nRegs nSlots : Nat} (t1 t2 : TaintState nRegs nSlots) : Bool :=
  vecEqB t1.1 t2.1 && vecEqB t1.2 t2.2

/-- Bitwise join `⊔` on the product lattice `(RegTaint × SlotTaint)`. -/
def taintJoin {nRegs nSlots : Nat} (t1 t2 : TaintState nRegs nSlots) :
    TaintState nRegs nSlots :=
  (vecJoin t1.1 t2.1, vecJoin t1.2 t2.2)

infixl:65 " ⊔ₜ " => taintJoin

/-- Bottom element of `(RegTaint × SlotTaint)` (all public / untainted). -/
def taintBot {nRegs nSlots : Nat} : TaintState nRegs nSlots :=
  (fun _ => false, fun _ => false)

/-- Top element of `(RegTaint × SlotTaint)` (all secret / tainted). -/
def taintTop {nRegs nSlots : Nat} : TaintState nRegs nSlots :=
  (fun _ => true, fun _ => true)

/-- Finite-height rank of a product taint state (`≤ nRegs + nSlots`). -/
def taintRank {nRegs nSlots : Nat} (t : TaintState nRegs nSlots) : Nat :=
  countTrue t.1 + countTrue t.2

/-- Pointwise order on CFG-wide taint maps. -/
def CfgTaintLe {nBlocks nRegs nSlots : Nat}
    (I1 I2 : CfgTaint nBlocks nRegs nSlots) : Prop :=
  ∀ bb : Fin nBlocks, TaintLe (I1 bb) (I2 bb)

/-- Computable pointwise order on CFG-wide taint maps. -/
def cfgTaintLeB : {nBlocks : Nat} → {nRegs nSlots : Nat} →
    CfgTaint nBlocks nRegs nSlots → CfgTaint nBlocks nRegs nSlots → Bool
  | 0, _, _, _, _ => true
  | b + 1, _, _, I1, I2 =>
    taintLeB (I1 ⟨b, Nat.lt_succ_self b⟩) (I2 ⟨b, Nat.lt_succ_self b⟩) &&
      cfgTaintLeB (fun i : Fin b => I1 i.castSucc) (fun i : Fin b => I2 i.castSucc)

/-- Computable pointwise equality on CFG-wide taint maps. -/
def cfgTaintEqB : {nBlocks : Nat} → {nRegs nSlots : Nat} →
    CfgTaint nBlocks nRegs nSlots → CfgTaint nBlocks nRegs nSlots → Bool
  | 0, _, _, _, _ => true
  | b + 1, _, _, I1, I2 =>
    taintEqB (I1 ⟨b, Nat.lt_succ_self b⟩) (I2 ⟨b, Nat.lt_succ_self b⟩) &&
      cfgTaintEqB (fun i : Fin b => I1 i.castSucc) (fun i : Fin b => I2 i.castSucc)

/-- CFG-wide bottom taint map. -/
def cfgTaintBot {nBlocks nRegs nSlots : Nat} : CfgTaint nBlocks nRegs nSlots :=
  fun _ => taintBot

/-- CFG-wide finite-height rank (`≤ nBlocks * (nRegs + nSlots)`). -/
def cfgRank : {nBlocks : Nat} → {nRegs nSlots : Nat} →
    CfgTaint nBlocks nRegs nSlots → Nat
  | 0, _, _, _ => 0
  | b + 1, _, _, I =>
    taintRank (I ⟨b, Nat.lt_succ_self b⟩) +
      cfgRank (fun i : Fin b => I i.castSucc)

/-! ### Vector & Product Lattice Lemmas -/

theorem vecLeB_iff {n : Nat} (f g : Fin n → Bool) :
    vecLeB f g = true ↔ vecLe f g := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ m ih =>
    simp only [vecLeB, Bool.and_eq_true, boolLe, Bool.or_eq_true, Bool.not_eq_true']
    rw [ih]
    constructor
    · rintro ⟨hhead, htail⟩ i hi
      by_cases hlast : i.val = m
      · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast
        rw [heq] at hi ⊢
        cases hhead with
        | inl hf => rw [hf] at hi; cases hi
        | inr hg => exact hg
      · have hlt : i.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hlast
        have heq : i = (⟨i.val, hlt⟩ : Fin m).castSucc := Fin.ext rfl
        rw [heq] at hi ⊢
        exact htail ⟨i.val, hlt⟩ hi
    · intro h
      refine ⟨?_, fun i hi => h i.castSucc hi⟩
      cases hf : f ⟨m, Nat.lt_succ_self m⟩ with
      | false => exact Or.inl rfl
      | true => exact Or.inr (h ⟨m, Nat.lt_succ_self m⟩ hf)

theorem vecEqB_iff {n : Nat} (f g : Fin n → Bool) :
    vecEqB f g = true ↔ f = g := by
  induction n with
  | zero =>
    constructor
    · intro _; funext i; exact Fin.elim0 i
    · intro _; rfl
  | succ m ih =>
    simp only [vecEqB, Bool.and_eq_true, beq_iff_eq]
    rw [ih]
    constructor
    · rintro ⟨hhead, htail⟩
      funext i
      by_cases hlast : i.val = m
      · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast
        rw [heq]; exact hhead
      · have hlt : i.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hlast
        have heq : i = (⟨i.val, hlt⟩ : Fin m).castSucc := Fin.ext rfl
        rw [heq]
        exact congrFun htail ⟨i.val, hlt⟩
    · intro h
      subst h
      exact ⟨rfl, rfl⟩

theorem taintLeB_iff {nRegs nSlots : Nat} (t1 t2 : TaintState nRegs nSlots) :
    taintLeB t1 t2 = true ↔ TaintLe t1 t2 := by
  simp only [taintLeB, TaintLe, Bool.and_eq_true, vecLeB_iff]

theorem taintEqB_iff {nRegs nSlots : Nat} (t1 t2 : TaintState nRegs nSlots) :
    taintEqB t1 t2 = true ↔ t1 = t2 := by
  rcases t1 with ⟨r1, s1⟩
  rcases t2 with ⟨r2, s2⟩
  simp only [taintEqB, Bool.and_eq_true, vecEqB_iff, Prod.mk.injEq]

theorem cfgTaintLeB_iff {nBlocks nRegs nSlots : Nat}
    (I1 I2 : CfgTaint nBlocks nRegs nSlots) :
    cfgTaintLeB I1 I2 = true ↔ CfgTaintLe I1 I2 := by
  induction nBlocks with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ b ih =>
    simp only [cfgTaintLeB, Bool.and_eq_true, taintLeB_iff]
    rw [ih]
    constructor
    · rintro ⟨hhead, htail⟩ i
      by_cases hlast : i.val = b
      · have heq : i = ⟨b, Nat.lt_succ_self b⟩ := Fin.ext hlast
        rw [heq]; exact hhead
      · have hlt : i.val < b := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hlast
        have heq : i = (⟨i.val, hlt⟩ : Fin b).castSucc := Fin.ext rfl
        rw [heq]; exact htail ⟨i.val, hlt⟩
    · intro h
      exact ⟨h ⟨b, Nat.lt_succ_self b⟩, fun i => h i.castSucc⟩

theorem cfgTaintEqB_iff {nBlocks nRegs nSlots : Nat}
    (I1 I2 : CfgTaint nBlocks nRegs nSlots) :
    cfgTaintEqB I1 I2 = true ↔ I1 = I2 := by
  induction nBlocks with
  | zero =>
    constructor
    · intro _; funext i; exact Fin.elim0 i
    · intro _; rfl
  | succ b ih =>
    simp only [cfgTaintEqB, Bool.and_eq_true, taintEqB_iff]
    rw [ih]
    constructor
    · rintro ⟨hhead, htail⟩
      funext i
      by_cases hlast : i.val = b
      · have heq : i = ⟨b, Nat.lt_succ_self b⟩ := Fin.ext hlast
        rw [heq]; exact hhead
      · have hlt : i.val < b := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hlast
        have heq : i = (⟨i.val, hlt⟩ : Fin b).castSucc := Fin.ext rfl
        rw [heq]; exact congrFun htail ⟨i.val, hlt⟩
    · intro h
      subst h
      exact ⟨rfl, rfl⟩

theorem taintLe_refl {nRegs nSlots : Nat} (t : TaintState nRegs nSlots) :
    TaintLe t t :=
  ⟨fun _ h => h, fun _ h => h⟩

theorem taintLe_trans {nRegs nSlots : Nat} {t1 t2 t3 : TaintState nRegs nSlots}
    (h12 : TaintLe t1 t2) (h23 : TaintLe t2 t3) : TaintLe t1 t3 :=
  ⟨fun r h => h23.1 r (h12.1 r h), fun s h => h23.2 s (h12.2 s h)⟩

theorem vecLe_antisymm {n : Nat} {f g : Fin n → Bool}
    (hfg : vecLe f g) (hgf : vecLe g f) : f = g := by
  funext i
  cases hf : f i with
  | true => exact (hfg i hf).symm
  | false =>
    cases hg : g i with
    | false => rfl
    | true =>
      have := hgf i hg
      rw [hf] at this
      cases this

theorem taintLe_antisymm {nRegs nSlots : Nat} {t1 t2 : TaintState nRegs nSlots}
    (h12 : TaintLe t1 t2) (h21 : TaintLe t2 t1) : t1 = t2 := by
  rcases t1 with ⟨r1, s1⟩
  rcases t2 with ⟨r2, s2⟩
  exact Prod.ext (vecLe_antisymm h12.1 h21.1) (vecLe_antisymm h12.2 h21.2)

theorem taintBot_le {nRegs nSlots : Nat} (t : TaintState nRegs nSlots) :
    TaintLe taintBot t :=
  And.intro (fun _ h => nomatch h) (fun _ h => nomatch h)

theorem taintLe_top {nRegs nSlots : Nat} (t : TaintState nRegs nSlots) :
    TaintLe t taintTop :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem taintJoin_comm {nRegs nSlots : Nat} (t1 t2 : TaintState nRegs nSlots) :
    (t1 ⊔ₜ t2) = (t2 ⊔ₜ t1) := by
  rcases t1 with ⟨r1, s1⟩
  rcases t2 with ⟨r2, s2⟩
  simp only [taintJoin, Prod.mk.injEq]
  exact ⟨funext fun i => Bool.or_comm (r1 i) (r2 i),
         funext fun i => Bool.or_comm (s1 i) (s2 i)⟩

theorem taintJoin_assoc {nRegs nSlots : Nat} (t1 t2 t3 : TaintState nRegs nSlots) :
    ((t1 ⊔ₜ t2) ⊔ₜ t3) = (t1 ⊔ₜ (t2 ⊔ₜ t3)) := by
  rcases t1 with ⟨r1, s1⟩
  rcases t2 with ⟨r2, s2⟩
  rcases t3 with ⟨r3, s3⟩
  simp only [taintJoin, Prod.mk.injEq]
  exact ⟨funext fun i => Bool.or_assoc (r1 i) (r2 i) (r3 i),
         funext fun i => Bool.or_assoc (s1 i) (s2 i) (s3 i)⟩

theorem taintJoin_idem {nRegs nSlots : Nat} (t : TaintState nRegs nSlots) :
    (t ⊔ₜ t) = t := by
  rcases t with ⟨r, s⟩
  simp only [taintJoin, Prod.mk.injEq]
  exact ⟨funext fun i => Bool.or_self (r i),
         funext fun i => Bool.or_self (s i)⟩

theorem taintLe_join_left {nRegs nSlots : Nat} (t1 t2 : TaintState nRegs nSlots) :
    TaintLe t1 (t1 ⊔ₜ t2) :=
  ⟨fun r h => by simp [taintJoin, vecJoin, h],
   fun s h => by simp [taintJoin, vecJoin, h]⟩

theorem taintLe_join_right {nRegs nSlots : Nat} (t1 t2 : TaintState nRegs nSlots) :
    TaintLe t2 (t1 ⊔ₜ t2) :=
  ⟨fun r h => by simp [taintJoin, vecJoin, h],
   fun s h => by simp [taintJoin, vecJoin, h]⟩

theorem taintJoin_lub {nRegs nSlots : Nat} {t1 t2 u : TaintState nRegs nSlots}
    (h1 : TaintLe t1 u) (h2 : TaintLe t2 u) : TaintLe (t1 ⊔ₜ t2) u := by
  constructor
  · intro r hr
    simp only [taintJoin, vecJoin, Bool.or_eq_true] at hr
    cases hr with
    | inl hr1 => exact h1.1 r hr1
    | inr hr2 => exact h2.1 r hr2
  · intro s hs
    simp only [taintJoin, vecJoin, Bool.or_eq_true] at hs
    cases hs with
    | inl hs1 => exact h1.2 s hs1
    | inr hs2 => exact h2.2 s hs2

theorem taintJoin_mono {nRegs nSlots : Nat} {a1 a2 b1 b2 : TaintState nRegs nSlots}
    (ha : TaintLe a1 a2) (hb : TaintLe b1 b2) : TaintLe (a1 ⊔ₜ b1) (a2 ⊔ₜ b2) :=
  taintJoin_lub
    (taintLe_trans ha (taintLe_join_left a2 b2))
    (taintLe_trans hb (taintLe_join_right a2 b2))

/-! ### Finite-Height Rank Bounds -/

theorem countTrue_le {n : Nat} (f : Fin n → Bool) : countTrue f ≤ n := by
  induction n with
  | zero => simp [countTrue]
  | succ m ih =>
    simp only [countTrue]
    have htail := ih (fun i : Fin m => f i.castSucc)
    cases f ⟨m, Nat.lt_succ_self m⟩ <;> simp <;> omega

theorem countTrue_mono {n : Nat} {f g : Fin n → Bool} (h : vecLe f g) :
    countTrue f ≤ countTrue g := by
  induction n with
  | zero => simp [countTrue]
  | succ m ih =>
    simp only [countTrue]
    have htail : countTrue (fun i : Fin m => f i.castSucc) ≤
        countTrue (fun i : Fin m => g i.castSucc) :=
      ih (fun i hi => h i.castSucc hi)
    cases hf : f ⟨m, Nat.lt_succ_self m⟩ with
    | false =>
      cases g ⟨m, Nat.lt_succ_self m⟩ <;> simp <;> omega
    | true =>
      have hg := h ⟨m, Nat.lt_succ_self m⟩ hf
      simp [hg]
      omega

theorem countTrue_lt_of_strict {n : Nat} {f g : Fin n → Bool}
    (h : vecLe f g) (hne : f ≠ g) : countTrue f < countTrue g := by
  induction n with
  | zero =>
    exfalso; apply hne; funext i; exact Fin.elim0 i
  | succ m ih =>
    simp only [countTrue]
    have htail_le : countTrue (fun i : Fin m => f i.castSucc) ≤
        countTrue (fun i : Fin m => g i.castSucc) :=
      countTrue_mono (fun i hi => h i.castSucc hi)
    by_cases hhead : f ⟨m, Nat.lt_succ_self m⟩ = g ⟨m, Nat.lt_succ_self m⟩
    · have htail_ne : (fun i : Fin m => f i.castSucc) ≠ (fun i : Fin m => g i.castSucc) := by
        intro heq
        apply hne
        funext i
        by_cases hlast : i.val = m
        · have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast
          rw [hi]; exact hhead
        · have hlt : i.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hlast
          have hi : i = (⟨i.val, hlt⟩ : Fin m).castSucc := Fin.ext rfl
          rw [hi]; exact congrFun heq ⟨i.val, hlt⟩
      have htail_lt := ih (fun i hi => h i.castSucc hi) htail_ne
      rw [hhead]
      omega
    · cases hf : f ⟨m, Nat.lt_succ_self m⟩ with
      | false =>
        cases hg : g ⟨m, Nat.lt_succ_self m⟩ with
        | false => exact absurd (hf.trans hg.symm) hhead
        | true => simp; omega
      | true =>
        have hg := h ⟨m, Nat.lt_succ_self m⟩ hf
        exact absurd (hf.trans hg.symm) hhead

theorem taintRank_le {nRegs nSlots : Nat} (t : TaintState nRegs nSlots) :
    taintRank t ≤ nRegs + nSlots := by
  unfold taintRank
  have h1 := countTrue_le t.1
  have h2 := countTrue_le t.2
  omega

theorem taintRank_mono {nRegs nSlots : Nat} {t1 t2 : TaintState nRegs nSlots}
    (h : TaintLe t1 t2) : taintRank t1 ≤ taintRank t2 := by
  unfold taintRank
  have h1 := countTrue_mono h.1
  have h2 := countTrue_mono h.2
  omega

theorem taintRank_lt_of_strict {nRegs nSlots : Nat} {t1 t2 : TaintState nRegs nSlots}
    (h : TaintLe t1 t2) (hne : t1 ≠ t2) : taintRank t1 < taintRank t2 := by
  rcases t1 with ⟨r1, s1⟩
  rcases t2 with ⟨r2, s2⟩
  rcases h with ⟨h1, h2⟩
  dsimp only at h1 h2
  simp only [taintRank]
  by_cases hr : r1 = r2
  · have hs : s1 ≠ s2 := by
      intro hs; apply hne; exact Prod.ext hr hs
    have hlt := countTrue_lt_of_strict h2 hs
    rw [hr]
    omega
  · have hlt := countTrue_lt_of_strict h1 hr
    have hle := countTrue_mono h2
    omega

theorem cfgRank_le {nBlocks nRegs nSlots : Nat} (I : CfgTaint nBlocks nRegs nSlots) :
    cfgRank I ≤ nBlocks * (nRegs + nSlots) := by
  induction nBlocks with
  | zero => simp [cfgRank]
  | succ b ih =>
    simp only [cfgRank]
    have h1 := taintRank_le (I ⟨b, Nat.lt_succ_self b⟩)
    have h2 := ih (fun i : Fin b => I i.castSucc)
    rw [Nat.succ_mul]
    omega

theorem cfgRank_mono {nBlocks nRegs nSlots : Nat} {I1 I2 : CfgTaint nBlocks nRegs nSlots}
    (h : CfgTaintLe I1 I2) : cfgRank I1 ≤ cfgRank I2 := by
  induction nBlocks with
  | zero => simp [cfgRank]
  | succ b ih =>
    simp only [cfgRank]
    have h1 := taintRank_mono (h ⟨b, Nat.lt_succ_self b⟩)
    have h2 := ih (fun i : Fin b => h i.castSucc)
    omega

theorem cfgRank_lt_of_strict {nBlocks nRegs nSlots : Nat}
    {I1 I2 : CfgTaint nBlocks nRegs nSlots}
    (h : CfgTaintLe I1 I2) (hne : I1 ≠ I2) : cfgRank I1 < cfgRank I2 := by
  induction nBlocks with
  | zero =>
    exfalso; apply hne; funext i; exact Fin.elim0 i
  | succ b ih =>
    simp only [cfgRank]
    by_cases hhead : I1 ⟨b, Nat.lt_succ_self b⟩ = I2 ⟨b, Nat.lt_succ_self b⟩
    · have htail_ne : (fun i : Fin b => I1 i.castSucc) ≠ (fun i : Fin b => I2 i.castSucc) := by
        intro heq
        apply hne
        funext i
        by_cases hlast : i.val = b
        · have hi : i = ⟨b, Nat.lt_succ_self b⟩ := Fin.ext hlast
          rw [hi]; exact hhead
        · have hlt : i.val < b := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hlast
          have hi : i = (⟨i.val, hlt⟩ : Fin b).castSucc := Fin.ext rfl
          rw [hi]; exact congrFun heq ⟨i.val, hlt⟩
      have htail_lt := ih (fun i => h i.castSucc) htail_ne
      rw [hhead]
      omega
    · have hhead_lt := taintRank_lt_of_strict (h ⟨b, Nat.lt_succ_self b⟩) hhead
      have htail_le := cfgRank_mono (fun i : Fin b => h i.castSucc)
      omega

/-! ============================================================================
    Part 2: Multi-Block x86-64 CFG, Concrete Semantics & Leakage Trace
    ============================================================================ -/

/-- 64-bit x86-64 machine word. -/
abbrev Word := UInt64

/-- Constant-time unary x86-64 ALU operations. -/
inductive Alu1Op where
  | mov
  | neg
  | not
  | shlImm (amt : Word)
  | shrImm (amt : Word)
  deriving DecidableEq, Repr

/-- Constant-time binary x86-64 ALU operations (DOIT-safe). -/
inductive Alu2Op where
  | add
  | sub
  | xor
  | and
  | or
  | mul
  deriving DecidableEq, Repr

/-- Variable-latency x86-64 operations subject to `@cryptosafe` operand taint checks. -/
inductive VarLatOp where
  | idiv    -- both dividend and divisor are timing-sensitive
  | varShl  -- shift count (`src2`) is timing-sensitive
  | varShr  -- shift count (`src2`) is timing-sensitive
  deriving DecidableEq, Repr

/-- x86-64 machine instruction over `nRegs` registers and `nSlots` stack slots. -/
inductive X64Inst (nRegs nSlots : Nat) where
  | movImm (dst : Fin nRegs) (imm : Word)
  | selfXor (dst : Fin nRegs)
  | alu1 (op : Alu1Op) (dst src : Fin nRegs)
  | alu2 (op : Alu2Op) (dst src1 src2 : Fin nRegs)
  | cmov (dst src cond : Fin nRegs)
  | varLat (op : VarLatOp) (dst src1 src2 : Fin nRegs)
  | loadSlot (dst : Fin nRegs) (slot : Fin nSlots)
  | storeSlot (slot : Fin nSlots) (src : Fin nRegs)
  | zeroSlot (slot : Fin nSlots)
  | loadPublicMem (dst base idx : Fin nRegs) (disp : Word)
  | loadSecretMem (dst base idx : Fin nRegs) (disp : Word)
  | storeMem (base idx src : Fin nRegs) (disp : Word)
  deriving DecidableEq, Repr

/-- Basic-block terminator in a multi-block x86-64 CFG. -/
inductive Term (nRegs nBlocks : Nat) where
  | jmp (target : Fin nBlocks)
  | br (cond : Fin nRegs) (tTarget fTarget : Fin nBlocks)
  | ret (retReg : Fin nRegs)
  deriving DecidableEq, Repr

/-- One basic block consisting of a linear instruction body and a terminator. -/
structure BasicBlock (nRegs nSlots nBlocks : Nat) where
  body : List (X64Inst nRegs nSlots)
  term : Term nRegs nBlocks

/-- Multi-block x86-64 control-flow graph with designated entry block. -/
structure Cfg (nRegs nSlots nBlocks : Nat) where
  entry : Fin nBlocks
  blocks : Fin nBlocks → BasicBlock nRegs nSlots nBlocks

/-- Decidable CFG edge relation `pred -> succ`. -/
def edgeExists {nRegs nSlots nBlocks : Nat}
    (cfg : Cfg nRegs nSlots nBlocks) (pred succ : Fin nBlocks) : Bool :=
  match (cfg.blocks pred).term with
  | .jmp t => t == succ
  | .br _ t f => (t == succ) || (f == succ)
  | .ret _ => false

/-- Concrete machine state: register file, stack-frame slots, public rodata, mutable memory. -/
structure ConcreteState (nRegs nSlots : Nat) where
  regs : Fin nRegs → Word
  slots : Fin nSlots → Word
  rodata : Word → Word
  mem : Word → Word

/-- Observable microarchitectural leakage event (PC, memory address, variable-latency op). -/
inductive TraceEvent (nSlots nBlocks : Nat) where
  | enterBlock (bb : Fin nBlocks)
  | slotRead (slot : Fin nSlots)
  | slotWrite (slot : Fin nSlots)
  | memRead (addr : Word)
  | memWrite (addr : Word)
  | varLatObs (v1 v2 : Word)
  | branchTaken (condVal : Bool) (nextBb : Fin nBlocks)
  | retBlock (bb : Fin nBlocks)
  deriving DecidableEq, Repr

/-- Projection of PC / control-flow events from an execution trace. -/
def pcTrace {nSlots nBlocks : Nat} : List (TraceEvent nSlots nBlocks) → List (TraceEvent nSlots nBlocks)
  | [] => []
  | e :: es =>
    match e with
    | .enterBlock _ | .branchTaken _ _ | .retBlock _ => e :: pcTrace es
    | _ => pcTrace es

/-- Projection of memory-address events from an execution trace. -/
def memAddrTrace {nSlots nBlocks : Nat} : List (TraceEvent nSlots nBlocks) → List (TraceEvent nSlots nBlocks)
  | [] => []
  | e :: es =>
    match e with
    | .slotRead _ | .slotWrite _ | .memRead _ | .memWrite _ => e :: memAddrTrace es
    | _ => memAddrTrace es

/-- Projection of variable-latency operand observations from an execution trace. -/
def varLatTrace {nSlots nBlocks : Nat} : List (TraceEvent nSlots nBlocks) → List (TraceEvent nSlots nBlocks)
  | [] => []
  | e :: es =>
    match e with
    | .varLatObs _ _ => e :: varLatTrace es
    | _ => varLatTrace es

/-- Pure semantics of constant-time unary ALU operations. -/
def evalAlu1 (op : Alu1Op) (v : Word) : Word :=
  match op with
  | .mov => v
  | .neg => 0 - v
  | .not => ~~~v
  | .shlImm amt => v <<< amt
  | .shrImm amt => v >>> amt

/-- Pure semantics of constant-time binary ALU operations. -/
def evalAlu2 (op : Alu2Op) (v1 v2 : Word) : Word :=
  match op with
  | .add => v1 + v2
  | .sub => v1 - v2
  | .xor => v1 ^^^ v2
  | .and => v1 &&& v2
  | .or  => v1 ||| v2
  | .mul => v1 * v2

/-- Pure semantics of variable-latency operations. -/
def evalVarLat (op : VarLatOp) (v1 v2 : Word) : Word :=
  match op with
  | .idiv => if v2 == 0 then 0 else v1 / v2
  | .varShl => v1 <<< v2
  | .varShr => v1 >>> v2

/-- Single-instruction concrete operational semantics returning `(nextState, optionalTraceEvent)`. -/
def execInst {nRegs nSlots nBlocks : Nat}
    (inst : X64Inst nRegs nSlots) (st : ConcreteState nRegs nSlots) :
    ConcreteState nRegs nSlots × Option (TraceEvent nSlots nBlocks) :=
  match inst with
  | .movImm dst imm =>
    ({ st with regs := vecUpdate st.regs dst imm }, none)
  | .selfXor dst =>
    ({ st with regs := vecUpdate st.regs dst 0 }, none)
  | .alu1 op dst src =>
    ({ st with regs := vecUpdate st.regs dst (evalAlu1 op (st.regs src)) }, none)
  | .alu2 op dst src1 src2 =>
    ({ st with regs := vecUpdate st.regs dst (evalAlu2 op (st.regs src1) (st.regs src2)) }, none)
  | .cmov dst src cond =>
    let v := if st.regs cond != 0 then st.regs src else st.regs dst
    ({ st with regs := vecUpdate st.regs dst v }, none)
  | .varLat op dst src1 src2 =>
    let v1 := st.regs src1
    let v2 := st.regs src2
    let obs := match op with
      | .idiv => some (.varLatObs v1 v2)
      | .varShl => some (.varLatObs 0 v2)
      | .varShr => some (.varLatObs 0 v2)
    ({ st with regs := vecUpdate st.regs dst (evalVarLat op v1 v2) }, obs)
  | .loadSlot dst slot =>
    ({ st with regs := vecUpdate st.regs dst (st.slots slot) }, some (.slotRead slot))
  | .storeSlot slot src =>
    ({ st with slots := vecUpdate st.slots slot (st.regs src) }, some (.slotWrite slot))
  | .zeroSlot slot =>
    ({ st with slots := vecUpdate st.slots slot 0 }, some (.slotWrite slot))
  | .loadPublicMem dst base idx disp =>
    let addr := st.regs base + st.regs idx + disp
    ({ st with regs := vecUpdate st.regs dst (st.rodata addr) }, some (.memRead addr))
  | .loadSecretMem dst base idx disp =>
    let addr := st.regs base + st.regs idx + disp
    ({ st with regs := vecUpdate st.regs dst (st.mem addr) }, some (.memRead addr))
  | .storeMem base idx src disp =>
    let addr := st.regs base + st.regs idx + disp
    let newMem := fun a => if a = addr then st.regs src else st.mem a
    ({ st with mem := newMem }, some (.memWrite addr))

/-- Concrete execution of a basic-block instruction body. -/
def execBody {nRegs nSlots nBlocks : Nat} :
    List (X64Inst nRegs nSlots) → ConcreteState nRegs nSlots →
    ConcreteState nRegs nSlots × List (TraceEvent nSlots nBlocks)
  | [], st => (st, [])
  | inst :: rest, st =>
    let (st1, ev) := execInst (nBlocks := nBlocks) inst st
    let (st2, tr) := execBody rest st1
    match ev with
    | none => (st2, tr)
    | some e => (st2, e :: tr)

/-- Result status of bounded multi-block execution. -/
inductive ExecStatus (nRegs nSlots nBlocks : Nat) where
  | running (bb : Fin nBlocks) (st : ConcreteState nRegs nSlots)
  | returned (retBb : Fin nBlocks) (retReg : Fin nRegs) (st : ConcreteState nRegs nSlots)

/-- Bounded multi-block CFG execution trace & final status. -/
structure ExecOutcome (nRegs nSlots nBlocks : Nat) where
  status : ExecStatus nRegs nSlots nBlocks
  trace : List (TraceEvent nSlots nBlocks)

/-- Executes `fuel` basic-block transitions of `cfg` starting at `(bb, st)`. -/
def execCfg {nRegs nSlots nBlocks : Nat}
    (cfg : Cfg nRegs nSlots nBlocks) :
    Nat → Fin nBlocks → ConcreteState nRegs nSlots → ExecOutcome nRegs nSlots nBlocks
  | 0, bb, st => ⟨.running bb st, []⟩
  | fuel + 1, bb, st =>
    let blk := cfg.blocks bb
    let (st1, bodyTr) := execBody (nBlocks := nBlocks) blk.body st
    let prefixTr := TraceEvent.enterBlock bb :: bodyTr
    match blk.term with
    | .jmp target =>
      let res := execCfg cfg fuel target st1
      ⟨res.status, prefixTr ++ res.trace⟩
    | .br cond tTarget fTarget =>
      let taken := st1.regs cond != 0
      let nextBb := if taken then tTarget else fTarget
      let res := execCfg cfg fuel nextBb st1
      ⟨res.status, prefixTr ++ (TraceEvent.branchTaken taken nextBb :: res.trace)⟩
    | .ret retReg =>
      ⟨.returned bb retReg st1, prefixTr ++ [TraceEvent.retBlock bb]⟩

/-! ============================================================================
    Part 3: Monotone Abstract Transfer `stepTaint` & Bounded Worklist Fixpoint
    ============================================================================ -/

/-- Abstract taint transfer for a single x86-64 instruction. -/
def stepInstTaint {nRegs nSlots : Nat}
    (inst : X64Inst nRegs nSlots) (t : TaintState nRegs nSlots) :
    TaintState nRegs nSlots :=
  match inst with
  | .movImm dst _ =>
    (vecUpdate t.1 dst false, t.2)
  | .selfXor dst =>
    (vecUpdate t.1 dst false, t.2)
  | .alu1 _ dst src =>
    (vecUpdate t.1 dst (t.1 src), t.2)
  | .alu2 _ dst src1 src2 =>
    (vecUpdate t.1 dst (t.1 src1 || t.1 src2), t.2)
  | .cmov dst src cond =>
    (vecUpdate t.1 dst (t.1 dst || t.1 src || t.1 cond), t.2)
  | .varLat _ dst src1 src2 =>
    (vecUpdate t.1 dst (t.1 src1 || t.1 src2), t.2)
  | .loadSlot dst slot =>
    (vecUpdate t.1 dst (t.2 slot), t.2)
  | .storeSlot slot src =>
    (t.1, vecUpdate t.2 slot (t.1 src))
  | .zeroSlot slot =>
    (t.1, vecUpdate t.2 slot false)
  | .loadPublicMem dst base idx _ =>
    (vecUpdate t.1 dst (t.1 base || t.1 idx), t.2)
  | .loadSecretMem dst _ _ _ =>
    (vecUpdate t.1 dst true, t.2)
  | .storeMem _ _ _ _ =>
    t

/-- Abstract taint transfer across a basic-block instruction body. -/
def stepBodyTaint {nRegs nSlots : Nat} :
    List (X64Inst nRegs nSlots) → TaintState nRegs nSlots → TaintState nRegs nSlots
  | [], t => t
  | inst :: rest, t => stepBodyTaint rest (stepInstTaint inst t)

/-- Helper: updating a vector preserves `vecLe` when the new value is monotone. -/
theorem vecUpdate_mono {n : Nat} {f g : Fin n → Bool} {idx : Fin n} {v1 v2 : Bool}
    (hfg : vecLe f g) (hv : v1 = true → v2 = true) :
    vecLe (vecUpdate f idx v1) (vecUpdate g idx v2) := by
  intro i hi
  unfold vecUpdate at hi ⊢
  by_cases h : i = idx
  · simp [h] at hi ⊢; exact hv hi
  · simp [h] at hi ⊢; exact hfg i hi

/-- Single-instruction abstract transfer `stepInstTaint` is monotone. -/
theorem stepInstTaint_mono {nRegs nSlots : Nat}
    (inst : X64Inst nRegs nSlots) {t1 t2 : TaintState nRegs nSlots}
    (hle : TaintLe t1 t2) :
    TaintLe (stepInstTaint inst t1) (stepInstTaint inst t2) := by
  cases inst with
  | movImm dst _ =>
    exact ⟨vecUpdate_mono hle.1 (fun h => h), hle.2⟩
  | selfXor dst =>
    exact ⟨vecUpdate_mono hle.1 (fun h => h), hle.2⟩
  | alu1 _ dst src =>
    exact ⟨vecUpdate_mono hle.1 (hle.1 src), hle.2⟩
  | alu2 _ dst src1 src2 =>
    refine ⟨vecUpdate_mono hle.1 ?_, hle.2⟩
    intro h
    simp only [Bool.or_eq_true] at h ⊢
    cases h with
    | inl h1 => exact Or.inl (hle.1 src1 h1)
    | inr h2 => exact Or.inr (hle.1 src2 h2)
  | cmov dst src cond =>
    refine ⟨vecUpdate_mono hle.1 ?_, hle.2⟩
    intro h
    simp only [Bool.or_eq_true] at h ⊢
    rcases h with (h1 | h2) | h3
    · exact Or.inl (Or.inl (hle.1 dst h1))
    · exact Or.inl (Or.inr (hle.1 src h2))
    · exact Or.inr (hle.1 cond h3)
  | varLat _ dst src1 src2 =>
    refine ⟨vecUpdate_mono hle.1 ?_, hle.2⟩
    intro h
    simp only [Bool.or_eq_true] at h ⊢
    cases h with
    | inl h1 => exact Or.inl (hle.1 src1 h1)
    | inr h2 => exact Or.inr (hle.1 src2 h2)
  | loadSlot dst slot =>
    exact ⟨vecUpdate_mono hle.1 (hle.2 slot), hle.2⟩
  | storeSlot slot src =>
    exact ⟨hle.1, vecUpdate_mono hle.2 (hle.1 src)⟩
  | zeroSlot slot =>
    exact ⟨hle.1, vecUpdate_mono hle.2 (fun h => h)⟩
  | loadPublicMem dst base idx _ =>
    refine ⟨vecUpdate_mono hle.1 ?_, hle.2⟩
    intro h
    simp only [Bool.or_eq_true] at h ⊢
    cases h with
    | inl h1 => exact Or.inl (hle.1 base h1)
    | inr h2 => exact Or.inr (hle.1 idx h2)
  | loadSecretMem dst _ _ _ =>
    exact ⟨vecUpdate_mono hle.1 (fun _ => rfl), hle.2⟩
  | storeMem _ _ _ _ =>
    exact hle

/-- Basic-block abstract transfer `stepBodyTaint` is monotone. -/
theorem stepBodyTaint_mono {nRegs nSlots : Nat}
    (body : List (X64Inst nRegs nSlots)) {t1 t2 : TaintState nRegs nSlots}
    (hle : TaintLe t1 t2) :
    TaintLe (stepBodyTaint body t1) (stepBodyTaint body t2) := by
  induction body generalizing t1 t2 with
  | nil => exact hle
  | cons inst rest ih =>
    exact ih (stepInstTaint_mono inst hle)

/-- Joins outgoing taint from all predecessors `pred < k` with an edge `pred -> bb`. -/
def joinPredsUpTo {nRegs nSlots nBlocks : Nat}
    (cfg : Cfg nRegs nSlots nBlocks) (I : CfgTaint nBlocks nRegs nSlots)
    (bb : Fin nBlocks) : (k : Nat) → k ≤ nBlocks → TaintState nRegs nSlots
  | 0, _ => taintBot
  | k + 1, hk =>
    let prev := joinPredsUpTo cfg I bb k (Nat.le_of_lt hk)
    let pred : Fin nBlocks := ⟨k, hk⟩
    if edgeExists cfg pred bb then
      prev ⊔ₜ stepBodyTaint (cfg.blocks pred).body (I pred)
    else
      prev

/-- One synchronous worklist/round-robin join step over the entire CFG. -/
def cfgStep {nRegs nSlots nBlocks : Nat}
    (cfg : Cfg nRegs nSlots nBlocks)
    (init : TaintState nRegs nSlots)
    (I : CfgTaint nBlocks nRegs nSlots) :
    CfgTaint nBlocks nRegs nSlots :=
  fun bb =>
    let base := if bb == cfg.entry then I bb ⊔ₜ init else I bb
    base ⊔ₜ joinPredsUpTo cfg I bb nBlocks (Nat.le_refl nBlocks)

/-- Post-fixpoint (inductive invariant) predicate for a multi-block CFG. -/
def IsPostFixpoint {nRegs nSlots nBlocks : Nat}
    (cfg : Cfg nRegs nSlots nBlocks)
    (init : TaintState nRegs nSlots)
    (Inv : CfgTaint nBlocks nRegs nSlots) : Prop :=
  TaintLe init (Inv cfg.entry) ∧
  ∀ pred succ : Fin nBlocks,
    edgeExists cfg pred succ = true →
    TaintLe (stepBodyTaint (cfg.blocks pred).body (Inv pred)) (Inv succ)

/-- Bounded-fuel iterative fixpoint solver. -/
def iterFixpoint {nRegs nSlots nBlocks : Nat}
    (cfg : Cfg nRegs nSlots nBlocks)
    (init : TaintState nRegs nSlots) :
    Nat → CfgTaint nBlocks nRegs nSlots → CfgTaint nBlocks nRegs nSlots
  | 0, I => I
  | k + 1, I =>
    let I' := cfgStep cfg init I
    if cfgTaintEqB I I' then I else iterFixpoint cfg init k I'

/-- Canonical worklist fixpoint starting from `cfgTaintBot` with tight height fuel. -/
def computeFixpoint {nRegs nSlots nBlocks : Nat}
    (cfg : Cfg nRegs nSlots nBlocks)
    (init : TaintState nRegs nSlots) :
    CfgTaint nBlocks nRegs nSlots :=
  iterFixpoint cfg init (nBlocks * (nRegs + nSlots) + 1) cfgTaintBot

theorem joinPredsUpTo_ge {nRegs nSlots nBlocks : Nat}
    (cfg : Cfg nRegs nSlots nBlocks) (I : CfgTaint nBlocks nRegs nSlots)
    (bb pred : Fin nBlocks) (k : Nat) (hk : k ≤ nBlocks)
    (hpred : pred.val < k) (hedge : edgeExists cfg pred bb = true) :
    TaintLe (stepBodyTaint (cfg.blocks pred).body (I pred))
      (joinPredsUpTo cfg I bb k hk) := by
  induction k with
  | zero => omega
  | succ m ih =>
    simp only [joinPredsUpTo]
    by_cases hlast : pred.val = m
    · have heq : pred = ⟨m, hk⟩ := Fin.ext hlast
      rw [← heq, hedge]
      simp only [ite_true]
      exact taintLe_join_right _ _
    · have hlt : pred.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hpred) hlast
      have hprev := ih (Nat.le_of_lt hk) hlt
      by_cases hcur : edgeExists cfg ⟨m, hk⟩ bb = true
      · simp only [hcur, ite_true]
        exact taintLe_trans hprev (taintLe_join_left _ _)
      · simp only [hcur, Bool.false_eq_true, ite_false]
        exact hprev

theorem joinPredsUpTo_lub {nRegs nSlots nBlocks : Nat}
    (cfg : Cfg nRegs nSlots nBlocks) (I : CfgTaint nBlocks nRegs nSlots)
    (bb : Fin nBlocks) (u : TaintState nRegs nSlots) (k : Nat) (hk : k ≤ nBlocks)
    (h : ∀ pred : Fin nBlocks, pred.val < k → edgeExists cfg pred bb = true →
      TaintLe (stepBodyTaint (cfg.blocks pred).body (I pred)) u) :
    TaintLe (joinPredsUpTo cfg I bb k hk) u := by
  induction k with
  | zero => exact taintBot_le u
  | succ m ih =>
    simp only [joinPredsUpTo]
    have hprev := ih (Nat.le_of_lt hk) (fun p hp hedge => h p (Nat.lt_succ_of_lt hp) hedge)
    by_cases hcur : edgeExists cfg ⟨m, hk⟩ bb = true
    · simp only [hcur, ite_true]
      exact taintJoin_lub hprev (h ⟨m, hk⟩ (Nat.lt_succ_self m) hcur)
    · simp only [hcur, Bool.false_eq_true, ite_false]
      exact hprev

theorem joinPredsUpTo_mono {nRegs nSlots nBlocks : Nat}
    (cfg : Cfg nRegs nSlots nBlocks) {I1 I2 : CfgTaint nBlocks nRegs nSlots}
    (hle : CfgTaintLe I1 I2) (bb : Fin nBlocks) (k : Nat) (hk : k ≤ nBlocks) :
    TaintLe (joinPredsUpTo cfg I1 bb k hk) (joinPredsUpTo cfg I2 bb k hk) := by
  induction k with
  | zero => exact taintLe_refl taintBot
  | succ m ih =>
    simp only [joinPredsUpTo]
    have hprev := ih (Nat.le_of_lt hk)
    by_cases hcur : edgeExists cfg ⟨m, hk⟩ bb = true
    · simp only [hcur, ite_true]
      exact taintJoin_mono hprev (stepBodyTaint_mono _ (hle ⟨m, hk⟩))
    · simp only [hcur, Bool.false_eq_true, ite_false]
      exact hprev

/-- `cfgStep` is inflationary: `I ⊑ cfgStep cfg init I`. -/
theorem cfgStep_inflationary {nRegs nSlots nBlocks : Nat}
    (cfg : Cfg nRegs nSlots nBlocks) (init : TaintState nRegs nSlots)
    (I : CfgTaint nBlocks nRegs nSlots) :
    CfgTaintLe I (cfgStep cfg init I) := by
  intro bb
  unfold cfgStep
  by_cases hentry : bb == cfg.entry
  · simp only [hentry, ite_true]
    exact taintLe_trans (taintLe_join_left _ _) (taintLe_join_left _ _)
  · simp only [hentry, Bool.false_eq_true, ite_false]
    exact taintLe_join_left _ _

/-- `cfgStep` is monotone. -/
theorem cfgStep_mono {nRegs nSlots nBlocks : Nat}
    (cfg : Cfg nRegs nSlots nBlocks) (init : TaintState nRegs nSlots)
    {I1 I2 : CfgTaint nBlocks nRegs nSlots} (hle : CfgTaintLe I1 I2) :
    CfgTaintLe (cfgStep cfg init I1) (cfgStep cfg init I2) := by
  intro bb
  unfold cfgStep
  have hpreds := joinPredsUpTo_mono cfg hle bb nBlocks (Nat.le_refl nBlocks)
  by_cases hentry : bb == cfg.entry
  · simp only [hentry, ite_true]
    exact taintJoin_mono (taintJoin_mono (hle bb) (taintLe_refl init)) hpreds
  · simp only [hentry, Bool.false_eq_true, ite_false]
    exact taintJoin_mono (hle bb) hpreds

/-- Fixed points of `cfgStep` are precisely post-fixpoints of `cfg` from `init`. -/
theorem cfgStep_eq_iff_isPostFixpoint {nRegs nSlots nBlocks : Nat}
    (cfg : Cfg nRegs nSlots nBlocks) (init : TaintState nRegs nSlots)
    (Inv : CfgTaint nBlocks nRegs nSlots) :
    cfgStep cfg init Inv = Inv ↔ IsPostFixpoint cfg init Inv := by
  constructor
  · intro heq
    constructor
    · have hbb := congrFun heq cfg.entry
      rw [← hbb]
      unfold cfgStep
      simp only [beq_self_eq_true, ite_true]
      exact taintLe_trans (taintLe_join_right _ _) (taintLe_join_left _ _)
    · intro pred succ hedge
      have hbb := congrFun heq succ
      rw [← hbb]
      unfold cfgStep
      have hpred := joinPredsUpTo_ge cfg Inv succ pred nBlocks (Nat.le_refl nBlocks) pred.isLt hedge
      exact taintLe_trans hpred (taintLe_join_right _ _)
  · rintro ⟨hentry, hedges⟩
    funext bb
    apply taintLe_antisymm
    · unfold cfgStep
      have hpreds : TaintLe (joinPredsUpTo cfg Inv bb nBlocks (Nat.le_refl nBlocks)) (Inv bb) :=
        joinPredsUpTo_lub cfg Inv bb (Inv bb) nBlocks (Nat.le_refl nBlocks)
          (fun p _ hedge => hedges p bb hedge)
      by_cases hbb : (bb == cfg.entry) = true
      · simp only [hbb, ite_true]
        have heq : bb = cfg.entry := beq_iff_eq.mp hbb
        rw [heq] at hpreds ⊢
        exact taintJoin_lub (taintJoin_lub (taintLe_refl _) hentry) hpreds
      · simp only [hbb]
        exact taintJoin_lub (taintLe_refl _) hpreds
    · exact cfgStep_inflationary cfg init Inv bb

/-- Any post-fixpoint `J` upper-bounds every iterate of `iterFixpoint` starting below `J`. -/
theorem iterFixpoint_le_of_postFixpoint {nRegs nSlots nBlocks : Nat}
    (cfg : Cfg nRegs nSlots nBlocks) (init : TaintState nRegs nSlots)
    {J : CfgTaint nBlocks nRegs nSlots} (hJ : IsPostFixpoint cfg init J)
    (fuel : Nat) (I : CfgTaint nBlocks nRegs nSlots) (hIJ : CfgTaintLe I J) :
    CfgTaintLe (iterFixpoint cfg init fuel I) J := by
  induction fuel generalizing I with
  | zero => exact hIJ
  | succ k ih =>
    unfold iterFixpoint
    by_cases heq : cfgTaintEqB I (cfgStep cfg init I) = true
    · simp only [heq, ite_true]
      exact hIJ
    · simp only [heq]
      have hstep : CfgTaintLe (cfgStep cfg init I) J := by
        have h1 := cfgStep_mono cfg init hIJ
        have h2 := (cfgStep_eq_iff_isPostFixpoint cfg init J).mpr hJ
        rw [h2] at h1
        exact h1
      exact ih (cfgStep cfg init I) hstep

/-- Bounded-step termination helper: once `cfgRank I + fuel > maxHeight`, `iterFixpoint` reaches a fixpoint. -/
theorem iterFixpoint_reaches_fixpoint {nRegs nSlots nBlocks : Nat}
    (cfg : Cfg nRegs nSlots nBlocks) (init : TaintState nRegs nSlots)
    (fuel : Nat) (I : CfgTaint nBlocks nRegs nSlots)
    (hfuel : nBlocks * (nRegs + nSlots) < cfgRank I + fuel) :
    cfgStep cfg init (iterFixpoint cfg init fuel I) = iterFixpoint cfg init fuel I := by
  induction fuel generalizing I with
  | zero =>
    have hle := cfgRank_le I
    omega
  | succ k ih =>
    unfold iterFixpoint
    by_cases heq : cfgTaintEqB I (cfgStep cfg init I) = true
    · simp only [heq, ite_true]
      exact ((cfgTaintEqB_iff I (cfgStep cfg init I)).mp heq).symm
    · simp only [heq]
      have hne : I ≠ cfgStep cfg init I := by
        intro h
        exact heq ((cfgTaintEqB_iff I (cfgStep cfg init I)).mpr h)
      have hlt : cfgRank I < cfgRank (cfgStep cfg init I) :=
        cfgRank_lt_of_strict (cfgStep_inflationary cfg init I) hne
      apply ih (cfgStep cfg init I)
      omega

/-- **Main Theorem 1 (Lattice Termination & Least Post-Fixpoint Soundness)**:
    `computeFixpoint cfg init` terminates in at most `nBlocks * (nRegs + nSlots) + 1` steps,
    yields an inductive post-fixpoint `Inv`, and is the least post-fixpoint of `cfg` from `init`. -/
theorem computeFixpoint_terminates_least_postfixpoint {nRegs nSlots nBlocks : Nat}
    (cfg : Cfg nRegs nSlots nBlocks) (init : TaintState nRegs nSlots) :
    let Inv := computeFixpoint cfg init
    IsPostFixpoint cfg init Inv ∧
    (∀ J : CfgTaint nBlocks nRegs nSlots, IsPostFixpoint cfg init J → CfgTaintLe Inv J) := by
  dsimp only [computeFixpoint]
  have hfix : cfgStep cfg init (iterFixpoint cfg init (nBlocks * (nRegs + nSlots) + 1) cfgTaintBot) =
      iterFixpoint cfg init (nBlocks * (nRegs + nSlots) + 1) cfgTaintBot :=
    iterFixpoint_reaches_fixpoint cfg init (nBlocks * (nRegs + nSlots) + 1) cfgTaintBot (by omega)
  constructor
  · exact (cfgStep_eq_iff_isPostFixpoint cfg init _).mp hfix
  · intro J hJ
    exact iterFixpoint_le_of_postFixpoint cfg init hJ _ cfgTaintBot (fun bb => taintBot_le (J bb))

/-! ============================================================================
    Part 4: Multi-Block Verifier, Post-Fixpoint Soundness, Constant-Time
            Non-Interference & Complete Exit Scrubbing
    ============================================================================ -/

/-- Secret-equivalence (low-equivalence) of two concrete machine states relative to taint `t`:
    every untainted register and every untainted stack slot holds the exact same value. -/
def LowEquiv {nRegs nSlots : Nat}
    (t : TaintState nRegs nSlots) (s1 s2 : ConcreteState nRegs nSlots) : Prop :=
  (∀ r : Fin nRegs, t.1 r = false → s1.regs r = s2.regs r) ∧
  (∀ sl : Fin nSlots, t.2 sl = false → s1.slots sl = s2.slots sl)

/-- Low-equivalence is antitone in the taint state (weakening / join soundness). -/
theorem lowEquiv_weaken {nRegs nSlots : Nat} {t1 t2 : TaintState nRegs nSlots}
    {s1 s2 : ConcreteState nRegs nSlots}
    (hle : TaintLe t1 t2) (heq : LowEquiv t1 s1 s2) : LowEquiv t2 s1 s2 := by
  constructor
  · intro r hr
    apply heq.1 r
    cases h1 : t1.1 r with
    | false => rfl
    | true =>
      have h2 := hle.1 r h1
      rw [hr] at h2
      cases h2
  · intro sl hsl
    apply heq.2 sl
    cases h1 : t1.2 sl with
    | false => rfl
    | true =>
      have h2 := hle.2 sl h1
      rw [hsl] at h2
      cases h2

/-- Per-instruction constant-time safety check (no tainted memory address or variable-latency op). -/
def instSafe {nRegs nSlots : Nat}
    (inst : X64Inst nRegs nSlots) (t : TaintState nRegs nSlots) : Bool :=
  match inst with
  | .movImm _ _ | .selfXor _ | .alu1 _ _ _ | .alu2 _ _ _ _ | .cmov _ _ _
  | .loadSlot _ _ | .storeSlot _ _ | .zeroSlot _ => true
  | .varLat .idiv _ src1 src2 => !t.1 src1 && !t.1 src2
  | .varLat .varShl _ _ src2 => !t.1 src2
  | .varLat .varShr _ _ src2 => !t.1 src2
  | .loadPublicMem _ base idx _ => !t.1 base && !t.1 idx
  | .loadSecretMem _ base idx _ => !t.1 base && !t.1 idx
  | .storeMem base idx _ _ => !t.1 base && !t.1 idx

/-- Checks all instructions in a basic-block body while stepping abstract taint. -/
def verifyBody {nRegs nSlots : Nat} :
    List (X64Inst nRegs nSlots) → TaintState nRegs nSlots → Bool
  | [], _ => true
  | inst :: rest, t =>
    instSafe inst t && verifyBody rest (stepInstTaint inst t)

/-- Checks that every register `r ≠ retReg` is untainted (`false`). -/
def allNonRetRegsClean : {nRegs : Nat} → Fin nRegs → RegTaint nRegs → Bool
  | 0, r, _ => Fin.elim0 r
  | n + 1, retReg, rt =>
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let headOk := if last == retReg then true else !rt last
    headOk &&
      (if h : retReg.val < n then
        allNonRetRegsClean ⟨retReg.val, h⟩ (fun i : Fin n => rt i.castSucc)
      else
        vecEqB (fun i : Fin n => rt i.castSucc) (fun _ => false))

/-- Checks that every stack slot is untainted (`false`). -/
def allSlotsClean {nSlots : Nat} (st : SlotTaint nSlots) : Bool :=
  vecEqB st (fun _ => false)

/-- Terminator constant-time check:
    - `br`: branch condition must be untainted
    - `ret`: all non-return registers and all stack slots must be scrubbed (untainted) -/
def verifyTerm {nRegs nSlots nBlocks : Nat}
    (term : Term nRegs nBlocks) (t : TaintState nRegs nSlots) : Bool :=
  match term with
  | .jmp _ => true
  | .br cond _ _ => !t.1 cond
  | .ret retReg => allNonRetRegsClean retReg t.1 && allSlotsClean t.2

/-- Checks every basic block in `cfg` against candidate invariant `Inv`. -/
def verifyBlocksUpTo {nRegs nSlots nBlocks : Nat}
    (cfg : Cfg nRegs nSlots nBlocks) (Inv : CfgTaint nBlocks nRegs nSlots) :
    (k : Nat) → k ≤ nBlocks → Bool
  | 0, _ => true
  | k + 1, hk =>
    let bb : Fin nBlocks := ⟨k, hk⟩
    let blk := cfg.blocks bb
    let outT := stepBodyTaint blk.body (Inv bb)
    verifyBody blk.body (Inv bb) &&
      verifyTerm blk.term outT &&
      verifyBlocksUpTo cfg Inv k (Nat.le_of_lt hk)

/-- Checks all blocks of `cfg` against `Inv`. -/
def verifyBlocks {nRegs nSlots nBlocks : Nat}
    (cfg : Cfg nRegs nSlots nBlocks) (Inv : CfgTaint nBlocks nRegs nSlots) : Bool :=
  verifyBlocksUpTo cfg Inv nBlocks (Nat.le_refl nBlocks)

/-- Complete multi-block `@cryptosafe` verifier: `Inv` is a post-fixpoint AND all blocks pass CT & scrub checks. -/
def verifyCfg {nRegs nSlots nBlocks : Nat}
    (cfg : Cfg nRegs nSlots nBlocks)
    (init : TaintState nRegs nSlots)
    (Inv : CfgTaint nBlocks nRegs nSlots) : Bool :=
  cfgTaintEqB (cfgStep cfg init Inv) Inv && verifyBlocks cfg Inv

/-! ### Correctness of Cleanliness & Block Verification Checkers -/

theorem allNonRetRegsClean_sound {nRegs : Nat} (retReg : Fin nRegs) (rt : RegTaint nRegs)
    (h : allNonRetRegsClean retReg rt = true) :
    ∀ r : Fin nRegs, r ≠ retReg → rt r = false := by
  induction nRegs with
  | zero => exact Fin.elim0 retReg
  | succ n ih =>
    unfold allNonRetRegsClean at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨hhead, htail⟩
    intro r hne
    by_cases hlast : r.val = n
    · have hr : r = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
      have hneq : (⟨n, Nat.lt_succ_self n⟩ == retReg) = false := by
        cases hc : (⟨n, Nat.lt_succ_self n⟩ == retReg) with
        | false => rfl
        | true =>
          have : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = retReg := beq_iff_eq.mp hc
          exact absurd (hr.trans this) hne
      rw [hneq] at hhead
      simp only [Bool.false_eq_true, ite_false, Bool.not_eq_true'] at hhead
      rw [hr]; exact hhead
    · have hlt : r.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ r.isLt) hlast
      have hr : r = (⟨r.val, hlt⟩ : Fin n).castSucc := Fin.ext rfl
      rw [hr]
      by_cases hret : retReg.val < n
      · simp only [hret, dite_true] at htail
        have hne' : (⟨r.val, hlt⟩ : Fin n) ≠ ⟨retReg.val, hret⟩ := by
          intro heq
          apply hne
          apply Fin.ext
          exact congrArg (fun x : Fin n => x.val) heq
        exact ih ⟨retReg.val, hret⟩ (fun i : Fin n => rt i.castSucc) htail ⟨r.val, hlt⟩ hne'
      · simp only [hret, dite_false] at htail
        have heq := (vecEqB_iff (fun i : Fin n => rt i.castSucc) (fun _ => false)).mp htail
        exact congrFun heq ⟨r.val, hlt⟩

theorem allSlotsClean_sound {nSlots : Nat} (st : SlotTaint nSlots)
    (h : allSlotsClean st = true) : ∀ sl : Fin nSlots, st sl = false := by
  have heq := (vecEqB_iff st (fun _ => false)).mp h
  intro sl
  exact congrFun heq sl

theorem verifyBlocksUpTo_sound {nRegs nSlots nBlocks : Nat}
    (cfg : Cfg nRegs nSlots nBlocks) (Inv : CfgTaint nBlocks nRegs nSlots)
    (k : Nat) (hk : k ≤ nBlocks)
    (h : verifyBlocksUpTo cfg Inv k hk = true)
    (bb : Fin nBlocks) (hbb : bb.val < k) :
    verifyBody (cfg.blocks bb).body (Inv bb) = true ∧
    verifyTerm (cfg.blocks bb).term (stepBodyTaint (cfg.blocks bb).body (Inv bb)) = true := by
  induction k with
  | zero => omega
  | succ m ih =>
    unfold verifyBlocksUpTo at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨hbody, hterm⟩, hrest⟩
    by_cases hlast : bb.val = m
    · have heq : bb = ⟨m, hk⟩ := Fin.ext hlast
      rw [heq]
      exact ⟨hbody, hterm⟩
    · have hlt : bb.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hbb) hlast
      exact ih (Nat.le_of_lt hk) hrest hlt

theorem verifyBlocks_sound {nRegs nSlots nBlocks : Nat}
    (cfg : Cfg nRegs nSlots nBlocks) (Inv : CfgTaint nBlocks nRegs nSlots)
    (h : verifyBlocks cfg Inv = true) (bb : Fin nBlocks) :
    verifyBody (cfg.blocks bb).body (Inv bb) = true ∧
    verifyTerm (cfg.blocks bb).term (stepBodyTaint (cfg.blocks bb).body (Inv bb)) = true :=
  verifyBlocksUpTo_sound cfg Inv nBlocks (Nat.le_refl nBlocks) h bb bb.isLt

/-! ### Single-Instruction & Basic-Block Soundness -/

theorem execInst_preserves_rodata {nRegs nSlots nBlocks : Nat}
    (inst : X64Inst nRegs nSlots) (st : ConcreteState nRegs nSlots) :
    (execInst (nBlocks := nBlocks) inst st).1.rodata = st.rodata := by
  cases inst <;> rfl

theorem execBody_preserves_rodata {nRegs nSlots nBlocks : Nat}
    (body : List (X64Inst nRegs nSlots)) (st : ConcreteState nRegs nSlots) :
    (execBody (nBlocks := nBlocks) body st).1.rodata = st.rodata := by
  induction body generalizing st with
  | nil => rfl
  | cons inst rest ih =>
    simp only [execBody]
    have h1 := execInst_preserves_rodata (nBlocks := nBlocks) inst st
    have h2 := ih (execInst (nBlocks := nBlocks) inst st).1
    cases hEv : (execInst (nBlocks := nBlocks) inst st).2 <;> simp only [h2, h1]

theorem vecUpdate_lowEquiv_reg {nRegs nSlots : Nat}
    {t : TaintState nRegs nSlots} {s1 s2 : ConcreteState nRegs nSlots}
    (heq : LowEquiv t s1 s2) (dst : Fin nRegs) (v1 v2 : Word) (newT : Bool)
    (hv : newT = false → v1 = v2) :
    LowEquiv (vecUpdate t.1 dst newT, t.2)
      { s1 with regs := vecUpdate s1.regs dst v1 }
      { s2 with regs := vecUpdate s2.regs dst v2 } := by
  constructor
  · intro r hr
    unfold vecUpdate at hr ⊢
    by_cases h : r = dst
    · simp [h] at hr ⊢; exact hv hr
    · simp [h] at hr ⊢; exact heq.1 r hr
  · exact heq.2

theorem vecUpdate_lowEquiv_slot {nRegs nSlots : Nat}
    {t : TaintState nRegs nSlots} {s1 s2 : ConcreteState nRegs nSlots}
    (heq : LowEquiv t s1 s2) (slot : Fin nSlots) (v1 v2 : Word) (newT : Bool)
    (hv : newT = false → v1 = v2) :
    LowEquiv (t.1, vecUpdate t.2 slot newT)
      { s1 with slots := vecUpdate s1.slots slot v1 }
      { s2 with slots := vecUpdate s2.slots slot v2 } := by
  constructor
  · exact heq.1
  · intro sl hsl
    unfold vecUpdate at hsl ⊢
    by_cases h : sl = slot
    · simp [h] at hsl ⊢; exact hv hsl
    · simp [h] at hsl ⊢; exact heq.2 sl hsl

/-- Single-instruction constant-time & taint soundness. -/
theorem stepInst_sound {nRegs nSlots nBlocks : Nat}
    (inst : X64Inst nRegs nSlots) (t : TaintState nRegs nSlots)
    (s1 s2 : ConcreteState nRegs nSlots)
    (heq : LowEquiv t s1 s2)
    (hro : s1.rodata = s2.rodata)
    (hsafe : instSafe inst t = true) :
    let (s1', ev1) := execInst (nBlocks := nBlocks) inst s1
    let (s2', ev2) := execInst (nBlocks := nBlocks) inst s2
    ev1 = ev2 ∧ LowEquiv (stepInstTaint inst t) s1' s2' := by
  cases inst with
  | movImm dst imm =>
    exact ⟨rfl, vecUpdate_lowEquiv_reg heq dst imm imm false (fun _ => rfl)⟩
  | selfXor dst =>
    exact ⟨rfl, vecUpdate_lowEquiv_reg heq dst 0 0 false (fun _ => rfl)⟩
  | alu1 op dst src =>
    refine ⟨rfl, vecUpdate_lowEquiv_reg heq dst _ _ (t.1 src) ?_⟩
    intro hfalse
    rw [heq.1 src hfalse]
  | alu2 op dst src1 src2 =>
    refine ⟨rfl, vecUpdate_lowEquiv_reg heq dst _ _ (t.1 src1 || t.1 src2) ?_⟩
    intro hfalse
    simp only [Bool.or_eq_false_iff] at hfalse
    rw [heq.1 src1 hfalse.1, heq.1 src2 hfalse.2]
  | cmov dst src cond =>
    refine ⟨rfl, vecUpdate_lowEquiv_reg heq dst _ _ (t.1 dst || t.1 src || t.1 cond) ?_⟩
    intro hfalse
    simp only [Bool.or_eq_false_iff] at hfalse
    rw [heq.1 dst hfalse.1.1, heq.1 src hfalse.1.2, heq.1 cond hfalse.2]
  | varLat op dst src1 src2 =>
    cases op with
    | idiv =>
      simp only [instSafe, Bool.and_eq_true, Bool.not_eq_true'] at hsafe
      have h1 := heq.1 src1 hsafe.1
      have h2 := heq.1 src2 hsafe.2
      refine ⟨by simp [h1, h2],
        vecUpdate_lowEquiv_reg heq dst _ _ (t.1 src1 || t.1 src2) ?_⟩
      intro _
      rw [h1, h2]
    | varShl =>
      simp only [instSafe, Bool.not_eq_true'] at hsafe
      have h2 := heq.1 src2 hsafe
      refine ⟨by simp [h2],
        vecUpdate_lowEquiv_reg heq dst _ _ (t.1 src1 || t.1 src2) ?_⟩
      intro hfalse
      simp only [Bool.or_eq_false_iff] at hfalse
      rw [heq.1 src1 hfalse.1, h2]
    | varShr =>
      simp only [instSafe, Bool.not_eq_true'] at hsafe
      have h2 := heq.1 src2 hsafe
      refine ⟨by simp [h2],
        vecUpdate_lowEquiv_reg heq dst _ _ (t.1 src1 || t.1 src2) ?_⟩
      intro hfalse
      simp only [Bool.or_eq_false_iff] at hfalse
      rw [heq.1 src1 hfalse.1, h2]
  | loadSlot dst slot =>
    refine ⟨rfl, vecUpdate_lowEquiv_reg heq dst _ _ (t.2 slot) ?_⟩
    intro hfalse
    exact heq.2 slot hfalse
  | storeSlot slot src =>
    refine ⟨rfl, vecUpdate_lowEquiv_slot heq slot _ _ (t.1 src) ?_⟩
    intro hfalse
    exact heq.1 src hfalse
  | zeroSlot slot =>
    exact ⟨rfl, vecUpdate_lowEquiv_slot heq slot 0 0 false (fun _ => rfl)⟩
  | loadPublicMem dst base idx disp =>
    simp only [instSafe, Bool.and_eq_true, Bool.not_eq_true'] at hsafe
    have hb := heq.1 base hsafe.1
    have hi := heq.1 idx hsafe.2
    refine ⟨by simp [hb, hi],
      vecUpdate_lowEquiv_reg heq dst _ _ (t.1 base || t.1 idx) ?_⟩
    intro _
    rw [hb, hi, hro]
  | loadSecretMem dst base idx disp =>
    simp only [instSafe, Bool.and_eq_true, Bool.not_eq_true'] at hsafe
    have hb := heq.1 base hsafe.1
    have hi := heq.1 idx hsafe.2
    refine ⟨by simp [hb, hi],
      vecUpdate_lowEquiv_reg heq dst _ _ true (fun h => by cases h)⟩
  | storeMem base idx src disp =>
    simp only [instSafe, Bool.and_eq_true, Bool.not_eq_true'] at hsafe
    have hb := heq.1 base hsafe.1
    have hi := heq.1 idx hsafe.2
    exact ⟨by simp [hb, hi], heq⟩

/-- Basic-block body constant-time & taint soundness. -/
theorem stepBody_sound {nRegs nSlots nBlocks : Nat}
    (body : List (X64Inst nRegs nSlots)) (t : TaintState nRegs nSlots)
    (s1 s2 : ConcreteState nRegs nSlots)
    (heq : LowEquiv t s1 s2)
    (hro : s1.rodata = s2.rodata)
    (hver : verifyBody body t = true) :
    let (s1', tr1) := execBody (nBlocks := nBlocks) body s1
    let (s2', tr2) := execBody (nBlocks := nBlocks) body s2
    tr1 = tr2 ∧ LowEquiv (stepBodyTaint body t) s1' s2' := by
  induction body generalizing t s1 s2 with
  | nil =>
    exact ⟨rfl, heq⟩
  | cons inst rest ih =>
    simp only [verifyBody, Bool.and_eq_true] at hver
    rcases hver with ⟨hsafe, hrest⟩
    have hstep := stepInst_sound (nBlocks := nBlocks) inst t s1 s2 heq hro hsafe
    have hro1 : (execInst (nBlocks := nBlocks) inst s1).1.rodata =
        (execInst (nBlocks := nBlocks) inst s2).1.rodata := by
      rw [execInst_preserves_rodata, execInst_preserves_rodata, hro]
    simp only [execBody, stepBodyTaint]
    generalize hp1 : execInst (nBlocks := nBlocks) inst s1 = p1 at hstep hro1 ⊢
    generalize hp2 : execInst (nBlocks := nBlocks) inst s2 = p2 at hstep hro1 ⊢
    rcases p1 with ⟨s1a, ev1⟩
    rcases p2 with ⟨s2a, ev2⟩
    rcases hstep with ⟨hev, hlow1⟩
    have hih := ih (stepInstTaint inst t) s1a s2a hlow1 hro1 hrest
    generalize hb1 : execBody (nBlocks := nBlocks) rest s1a = b1 at hih ⊢
    generalize hb2 : execBody (nBlocks := nBlocks) rest s2a = b2 at hih ⊢
    rcases b1 with ⟨s1b, tr1⟩
    rcases b2 with ⟨s2b, tr2⟩
    subst hev
    cases ev1 with
    | none => exact hih
    | some e => exact ⟨congrArg (e :: ·) hih.1, hih.2⟩

/-! ### Multi-Block Inductive Invariant, Non-Interference & Complete Exit Scrubbing -/

/-- Outcome agreement predicate for two executions starting from secret-equivalent states:
    1. Both reach the exact same block (with `LowEquiv (Inv bb)`) OR both return from the exact
       same `ret` block with identical values in ALL non-return registers and ALL stack slots. -/
def OutcomesAgree {nRegs nSlots nBlocks : Nat}
    (Inv : CfgTaint nBlocks nRegs nSlots)
    (st1 st2 : ExecStatus nRegs nSlots nBlocks) : Prop :=
  match st1, st2 with
  | .running bb1 s1, .running bb2 s2 =>
    bb1 = bb2 ∧ LowEquiv (Inv bb1) s1 s2
  | .returned rb1 rr1 s1, .returned rb2 rr2 s2 =>
    rb1 = rb2 ∧ rr1 = rr2 ∧
    (∀ r : Fin nRegs, r ≠ rr1 → s1.regs r = s2.regs r) ∧
    (∀ sl : Fin nSlots, s1.slots sl = s2.slots sl)
  | _, _ => False

/-- Inductive multi-block execution soundness from ANY block `bb` satisfying `LowEquiv (Inv bb)`. -/
theorem execCfg_sound_from_block {nRegs nSlots nBlocks : Nat}
    (cfg : Cfg nRegs nSlots nBlocks)
    (init : TaintState nRegs nSlots)
    (Inv : CfgTaint nBlocks nRegs nSlots)
    (hpost : IsPostFixpoint cfg init Inv)
    (hblks : verifyBlocks cfg Inv = true)
    (fuel : Nat) (bb : Fin nBlocks) (s1 s2 : ConcreteState nRegs nSlots)
    (heq : LowEquiv (Inv bb) s1 s2)
    (hro : s1.rodata = s2.rodata) :
    let r1 := execCfg cfg fuel bb s1
    let r2 := execCfg cfg fuel bb s2
    r1.trace = r2.trace ∧ OutcomesAgree Inv r1.status r2.status := by
  induction fuel generalizing bb s1 s2 with
  | zero =>
    exact ⟨rfl, rfl, heq⟩
  | succ k ih =>
    have ⟨hbodyVer, htermVer⟩ := verifyBlocks_sound cfg Inv hblks bb
    have hbody := stepBody_sound (nBlocks := nBlocks) (cfg.blocks bb).body (Inv bb) s1 s2 heq hro hbodyVer
    have hro1 : (execBody (nBlocks := nBlocks) (cfg.blocks bb).body s1).1.rodata =
        (execBody (nBlocks := nBlocks) (cfg.blocks bb).body s2).1.rodata := by
      rw [execBody_preserves_rodata, execBody_preserves_rodata, hro]
    simp only [execCfg]
    generalize hs1 : execBody (nBlocks := nBlocks) (cfg.blocks bb).body s1 = p1 at hbody hro1 ⊢
    generalize hs2 : execBody (nBlocks := nBlocks) (cfg.blocks bb).body s2 = p2 at hbody hro1 ⊢
    rcases p1 with ⟨st1, tr1⟩
    rcases p2 with ⟨st2, tr2⟩
    rcases hbody with ⟨htr, hlow⟩
    cases hterm : (cfg.blocks bb).term with
    | jmp target =>
      have hedge : edgeExists cfg bb target = true := by
        simp [edgeExists, hterm]
      have hle : TaintLe (stepBodyTaint (cfg.blocks bb).body (Inv bb)) (Inv target) :=
        hpost.2 bb target hedge
      have hlowNext : LowEquiv (Inv target) st1 st2 := lowEquiv_weaken hle hlow
      have hih := ih target st1 st2 hlowNext hro1
      exact ⟨by simp [htr, hih.1], hih.2⟩
    | br cond tTarget fTarget =>
      rw [hterm] at htermVer
      simp only [verifyTerm, Bool.not_eq_true'] at htermVer
      have hcondEq : st1.regs cond = st2.regs cond := hlow.1 cond htermVer
      have htakenEq : (st1.regs cond != 0) = (st2.regs cond != 0) := by rw [hcondEq]
      cases htaken : (st1.regs cond != 0) with
      | true =>
        have htaken2 : (st2.regs cond != 0) = true := htakenEq.symm.trans htaken
        have hedge : edgeExists cfg bb tTarget = true := by
          simp [edgeExists, hterm]
        have hle := hpost.2 bb tTarget hedge
        have hlowNext := lowEquiv_weaken hle hlow
        have hih := ih tTarget st1 st2 hlowNext hro1
        simp only [htaken, htaken2, ite_true]
        exact ⟨by simp [htr, hih.1], hih.2⟩
      | false =>
        have htaken2 : (st2.regs cond != 0) = false := htakenEq.symm.trans htaken
        have hedge : edgeExists cfg bb fTarget = true := by
          simp [edgeExists, hterm]
        have hle := hpost.2 bb fTarget hedge
        have hlowNext := lowEquiv_weaken hle hlow
        have hih := ih fTarget st1 st2 hlowNext hro1
        simp only [htaken, htaken2, Bool.false_eq_true, ite_false]
        exact ⟨by simp [htr, hih.1], hih.2⟩
    | ret retReg =>
      rw [hterm] at htermVer
      simp only [verifyTerm, Bool.and_eq_true] at htermVer
      have hregsClean := allNonRetRegsClean_sound retReg _ htermVer.1
      have hslotsClean := allSlotsClean_sound _ htermVer.2
      refine ⟨by simp [htr], rfl, rfl, ?_, ?_⟩
      · intro r hne
        exact hlow.1 r (hregsClean r hne)
      · intro sl
        exact hlow.2 sl (hslotsClean sl)

/-- **Main Theorem 2 (Post-Fixpoint Inductive Soundness — Secret Dependence Coverage)**:
    If `verifyCfg cfg init Inv = true`, then along ANY execution path of ANY length `fuel`
    from secret-equivalent initial states `(s1, s2)`, if both executions are at block `bb`
    with states `(cur1, cur2)`, then EVERY register or stack slot whose concrete value differs
    between `cur1` and `cur2` (i.e. depends on secret inputs) is marked tainted (`true`) in `Inv bb`. -/
theorem postFixpoint_secret_dependence_sound {nRegs nSlots nBlocks : Nat}
    (cfg : Cfg nRegs nSlots nBlocks)
    (init : TaintState nRegs nSlots)
    (Inv : CfgTaint nBlocks nRegs nSlots)
    (hver : verifyCfg cfg init Inv = true)
    (fuel : Nat) (s1 s2 : ConcreteState nRegs nSlots)
    (hinit : LowEquiv init s1 s2)
    (hro : s1.rodata = s2.rodata)
    (bb1 bb2 : Fin nBlocks) (cur1 cur2 : ConcreteState nRegs nSlots)
    (h1 : (execCfg cfg fuel cfg.entry s1).status = .running bb1 cur1)
    (h2 : (execCfg cfg fuel cfg.entry s2).status = .running bb2 cur2) :
    bb1 = bb2 ∧
    (∀ r : Fin nRegs, cur1.regs r ≠ cur2.regs r → (Inv bb1).1 r = true) ∧
    (∀ sl : Fin nSlots, cur1.slots sl ≠ cur2.slots sl → (Inv bb1).2 sl = true) := by
  simp only [verifyCfg, Bool.and_eq_true] at hver
  have hpost : IsPostFixpoint cfg init Inv :=
    (cfgStep_eq_iff_isPostFixpoint cfg init Inv).mp ((cfgTaintEqB_iff _ _).mp hver.1)
  have hlowEntry : LowEquiv (Inv cfg.entry) s1 s2 := lowEquiv_weaken hpost.1 hinit
  have hsound := execCfg_sound_from_block cfg init Inv hpost hver.2 fuel cfg.entry s1 s2 hlowEntry hro
  have hagree := hsound.2
  rw [h1, h2] at hagree
  rcases hagree with ⟨hbb, hlow⟩
  refine ⟨hbb, ?_, ?_⟩
  · intro r hne
    cases ht : (Inv bb1).1 r with
    | true => rfl
    | false => exact absurd (hlow.1 r ht) hne
  · intro sl hne
    cases ht : (Inv bb1).2 sl with
    | true => rfl
    | false => exact absurd (hlow.2 sl ht) hne

/-- **Main Theorem 3 (Multi-Block Constant-Time Non-Interference & Complete Exit Scrubbing)**:
    If `verifyCfg cfg init Inv = true`, then for ANY two secret-equivalent initial states
    `(s1, s2)` (sharing public rodata) and ANY step bound `fuel`:
    1. Full execution traces are identical (`r1.trace = r2.trace`).
    2. PC traces are identical (`pcTrace r1.trace = pcTrace r2.trace`).
    3. Memory-address traces are identical (`memAddrTrace r1.trace = memAddrTrace r2.trace`).
    4. Variable-latency operand traces are identical (`varLatTrace r1.trace = varLatTrace r2.trace`).
    5. Complete exit scrubbing: if execution 1 returns at `(retBb, retReg, fin1)`, then execution 2
       returns at the exact same `(retBb, retReg, fin2)` with ZERO leaked secret state in all
       non-return registers (`r ≠ retReg`) and all stack slots (`sl`). -/
theorem multiblock_ct_noninterference_and_exit_scrubbing {nRegs nSlots nBlocks : Nat}
    (cfg : Cfg nRegs nSlots nBlocks)
    (init : TaintState nRegs nSlots)
    (Inv : CfgTaint nBlocks nRegs nSlots)
    (hver : verifyCfg cfg init Inv = true)
    (fuel : Nat) (s1 s2 : ConcreteState nRegs nSlots)
    (hinit : LowEquiv init s1 s2)
    (hro : s1.rodata = s2.rodata) :
    let r1 := execCfg cfg fuel cfg.entry s1
    let r2 := execCfg cfg fuel cfg.entry s2
    r1.trace = r2.trace ∧
    pcTrace r1.trace = pcTrace r2.trace ∧
    memAddrTrace r1.trace = memAddrTrace r2.trace ∧
    varLatTrace r1.trace = varLatTrace r2.trace ∧
    (∀ retBb retReg fin1,
      r1.status = .returned retBb retReg fin1 →
      ∃ fin2,
        r2.status = .returned retBb retReg fin2 ∧
        (∀ r : Fin nRegs, r ≠ retReg → fin1.regs r = fin2.regs r) ∧
        (∀ sl : Fin nSlots, fin1.slots sl = fin2.slots sl)) := by
  simp only [verifyCfg, Bool.and_eq_true] at hver
  have hpost : IsPostFixpoint cfg init Inv :=
    (cfgStep_eq_iff_isPostFixpoint cfg init Inv).mp ((cfgTaintEqB_iff _ _).mp hver.1)
  have hlowEntry : LowEquiv (Inv cfg.entry) s1 s2 := lowEquiv_weaken hpost.1 hinit
  have hsound := execCfg_sound_from_block cfg init Inv hpost hver.2 fuel cfg.entry s1 s2 hlowEntry hro
  refine ⟨hsound.1, congrArg pcTrace hsound.1, congrArg memAddrTrace hsound.1,
    congrArg varLatTrace hsound.1, ?_⟩
  intro retBb retReg fin1 hret1
  have hagree := hsound.2
  rw [hret1] at hagree
  cases hret2 : (execCfg cfg fuel cfg.entry s2).status with
  | running _ _ =>
    rw [hret2] at hagree
    exact False.elim hagree
  | returned rb2 rr2 fin2 =>
    rw [hret2] at hagree
    rcases hagree with ⟨hrb, hrr, hregs, hslots⟩
    subst hrb
    subst hrr
    exact ⟨fin2, rfl, hregs, hslots⟩

/-- **Main Theorem 4 (End-to-End Worklist Fixpoint + Multi-Block Verification Composition)**:
    Computing `Inv := computeFixpoint cfg init` (bounded-step worklist iteration) and passing
    `verifyBlocks cfg Inv = true` automatically implies `verifyCfg cfg init Inv = true` and
    guarantees full multi-block constant-time non-interference and complete exit scrubbing. -/
theorem end_to_end_worklist_verify_noninterference {nRegs nSlots nBlocks : Nat}
    (cfg : Cfg nRegs nSlots nBlocks)
    (init : TaintState nRegs nSlots)
    (hblks : verifyBlocks cfg (computeFixpoint cfg init) = true)
    (fuel : Nat) (s1 s2 : ConcreteState nRegs nSlots)
    (hinit : LowEquiv init s1 s2)
    (hro : s1.rodata = s2.rodata) :
    let r1 := execCfg cfg fuel cfg.entry s1
    let r2 := execCfg cfg fuel cfg.entry s2
    r1.trace = r2.trace ∧
    pcTrace r1.trace = pcTrace r2.trace ∧
    memAddrTrace r1.trace = memAddrTrace r2.trace ∧
    varLatTrace r1.trace = varLatTrace r2.trace ∧
    (∀ retBb retReg fin1,
      r1.status = .returned retBb retReg fin1 →
      ∃ fin2,
        r2.status = .returned retBb retReg fin2 ∧
        (∀ r : Fin nRegs, r ≠ retReg → fin1.regs r = fin2.regs r) ∧
        (∀ sl : Fin nSlots, fin1.slots sl = fin2.slots sl)) := by
  have hfix := (computeFixpoint_terminates_least_postfixpoint cfg init).1
  have heq : cfgStep cfg init (computeFixpoint cfg init) = computeFixpoint cfg init :=
    (cfgStep_eq_iff_isPostFixpoint cfg init _).mpr hfix
  have hver : verifyCfg cfg init (computeFixpoint cfg init) = true := by
    simp only [verifyCfg, Bool.and_eq_true]
    exact ⟨(cfgTaintEqB_iff _ _).mpr heq, hblks⟩
  exact multiblock_ct_noninterference_and_exit_scrubbing cfg init (computeFixpoint cfg init)
    hver fuel s1 s2 hinit hro

/-! ============================================================================
    Part 5: Concrete Positive Witness & Fail-Closed Negative Controls
    ============================================================================ -/

section ConcreteWitnesses

/-
  Register layout for 4-register, 2-slot concrete witnesses:
    r0 = rax (return register)
    r1 = rdi (secret input)
    r2 = rsi (public loop counter / public index)
    r3 = rdx (scratch register)
    s0, s1 = stack spill slots
-/
private abbrev r0 : Fin 4 := ⟨0, by omega⟩
private abbrev r1 : Fin 4 := ⟨1, by omega⟩
private abbrev r2 : Fin 4 := ⟨2, by omega⟩
private abbrev r3 : Fin 4 := ⟨3, by omega⟩
private abbrev s0 : Fin 2 := ⟨0, by omega⟩
private abbrev s1 : Fin 2 := ⟨1, by omega⟩

/-- Initial taint: `r1` (`rdi`) holds a `#secret` value; all other regs & slots are public. -/
private def initSecretR1 : TaintState 4 2 :=
  (fun r => r == r1, fun _ => false)

/-- Positive Witness CFG (3 blocks: entry -> constant-time loop with `cmov` + spill -> scrubbed `ret`).
    - Block 0 (entry): `movImm r0 0; storeSlot s0 r1; jmp 1`
    - Block 1 (loop):  `loadSlot r3 s0; cmov r0 r3 r1; alu2 add r2 r2 r2; br r2 1 2`
    - Block 2 (exit):  `selfXor r1; selfXor r3; zeroSlot s0; ret r0` -/
private def posLoopCfg : Cfg 4 2 3 where
  entry := ⟨0, by omega⟩
  blocks := fun bb =>
    match bb.val with
    | 0 => {
        body := [.movImm r0 0, .storeSlot s0 r1],
        term := .jmp ⟨1, by omega⟩
      }
    | 1 => {
        body := [.loadSlot r3 s0, .cmov r0 r3 r1, .alu2 .add r2 r2 r2],
        term := .br r2 ⟨1, by omega⟩ ⟨2, by omega⟩
      }
    | _ => {
        body := [.selfXor r1, .selfXor r3, .zeroSlot s0],
        term := .ret r0
      }

/-- Positive Witness: the worklist fixpoint + multi-block verifier accepts `posLoopCfg`,
    and therefore all constant-time non-interference & exit-scrubbing properties hold. -/
theorem pos_witness_multiblock_loop_verified :
    verifyCfg posLoopCfg initSecretR1 (computeFixpoint posLoopCfg initSecretR1) = true := by
  decide

theorem pos_witness_multiblock_loop_ct_sound
    (fuel : Nat) (st1 st2 : ConcreteState 4 2)
    (hinit : LowEquiv initSecretR1 st1 st2)
    (hro : st1.rodata = st2.rodata) :
    let o1 := execCfg posLoopCfg fuel posLoopCfg.entry st1
    let o2 := execCfg posLoopCfg fuel posLoopCfg.entry st2
    pcTrace o1.trace = pcTrace o2.trace ∧
    memAddrTrace o1.trace = memAddrTrace o2.trace ∧
    (∀ retBb retReg fin1,
      o1.status = .returned retBb retReg fin1 →
      ∃ fin2,
        o2.status = .returned retBb retReg fin2 ∧
        (∀ r : Fin 4, r ≠ retReg → fin1.regs r = fin2.regs r) ∧
        (∀ sl : Fin 2, fin1.slots sl = fin2.slots sl)) := by
  have h := multiblock_ct_noninterference_and_exit_scrubbing
    posLoopCfg initSecretR1 (computeFixpoint posLoopCfg initSecretR1)
    pos_witness_multiblock_loop_verified fuel st1 st2 hinit hro
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩

/-- Negative Control 1: Secret taint propagates across a loop backedge into a branch condition.
    - Block 0 (entry/loop header): `br r3 1 2` (initially `r3` is public, but backedge taints `r3`!)
    - Block 1 (loop body): `alu1 mov r3 r1; jmp 0` (copies secret `r1` into `r3` and jumps back!)
    - Block 2 (exit): `selfXor r1; selfXor r3; ret r0` -/
private def negBackedgeBranchCfg : Cfg 4 2 3 where
  entry := ⟨0, by omega⟩
  blocks := fun bb =>
    match bb.val with
    | 0 => { body := [], term := .br r3 ⟨1, by omega⟩ ⟨2, by omega⟩ }
    | 1 => { body := [.alu1 .mov r3 r1], term := .jmp ⟨0, by omega⟩ }
    | _ => { body := [.selfXor r1, .selfXor r3], term := .ret r0 }

/-- Fail-closed rejection: ANY post-fixpoint invariant is rejected on `negBackedgeBranchCfg`,
    and two secret-equivalent inputs diverge in their PC trace after the backedge! -/
theorem neg_control_1_backedge_secret_branch_rejected :
    verifyCfg negBackedgeBranchCfg initSecretR1
      (computeFixpoint negBackedgeBranchCfg initSecretR1) = false := by
  decide

theorem neg_control_1_backedge_secret_branch_pc_diverges :
    ∃ st1 st2 : ConcreteState 4 2,
      LowEquiv initSecretR1 st1 st2 ∧
      st1.rodata = st2.rodata ∧
      pcTrace (execCfg negBackedgeBranchCfg 3 negBackedgeBranchCfg.entry st1).trace ≠
      pcTrace (execCfg negBackedgeBranchCfg 3 negBackedgeBranchCfg.entry st2).trace := by
  let st1 : ConcreteState 4 2 := {
    regs := fun r => if r == r1 then 0 else if r == r3 then 1 else 0,
    slots := fun _ => 0,
    rodata := fun _ => 0,
    mem := fun _ => 0
  }
  let st2 : ConcreteState 4 2 := {
    regs := fun r => if r == r1 then 1 else if r == r3 then 1 else 0,
    slots := fun _ => 0,
    rodata := fun _ => 0,
    mem := fun _ => 0
  }
  refine ⟨st1, st2, ?_, rfl, ?_⟩
  · constructor
    · intro r hr
      dsimp only [initSecretR1] at hr
      dsimp only [st1, st2]
      rw [hr]
      rfl
    · intro sl _; rfl
  · decide

/-- Negative Control 2: Secret-indexed memory load in a successor block.
    - Block 0: `jmp 1`
    - Block 1: `loadPublicMem r0 r2 r1 0; selfXor r1; ret r0` -/
private def negSecretAddrCfg : Cfg 4 2 2 where
  entry := ⟨0, by omega⟩
  blocks := fun bb =>
    match bb.val with
    | 0 => { body := [], term := .jmp ⟨1, by omega⟩ }
    | _ => { body := [.loadPublicMem r0 r2 r1 0, .selfXor r1], term := .ret r0 }

theorem neg_control_2_secret_mem_addr_rejected :
    verifyCfg negSecretAddrCfg initSecretR1
      (computeFixpoint negSecretAddrCfg initSecretR1) = false := by
  decide

theorem neg_control_2_secret_mem_addr_diverges :
    ∃ st1 st2 : ConcreteState 4 2,
      LowEquiv initSecretR1 st1 st2 ∧
      st1.rodata = st2.rodata ∧
      memAddrTrace (execCfg negSecretAddrCfg 2 negSecretAddrCfg.entry st1).trace ≠
      memAddrTrace (execCfg negSecretAddrCfg 2 negSecretAddrCfg.entry st2).trace := by
  let st1 : ConcreteState 4 2 := {
    regs := fun r => if r == r1 then 0 else 0,
    slots := fun _ => 0,
    rodata := fun _ => 0,
    mem := fun _ => 0
  }
  let st2 : ConcreteState 4 2 := {
    regs := fun r => if r == r1 then 8 else 0,
    slots := fun _ => 0,
    rodata := fun _ => 0,
    mem := fun _ => 0
  }
  refine ⟨st1, st2, ?_, rfl, ?_⟩
  · constructor
    · intro r hr
      dsimp only [initSecretR1] at hr
      dsimp only [st1, st2]
      rw [hr]
      rfl
    · intro sl _; rfl
  · decide

/-- Negative Control 3: Unscrubbed secret stack spill at `ret`.
    - Block 0: `storeSlot s0 r1; selfXor r1; ret r0` (forgets `zeroSlot s0`!) -/
private def negUnscrubbedExitCfg : Cfg 4 2 1 where
  entry := ⟨0, by omega⟩
  blocks := fun _ =>
    { body := [.storeSlot s0 r1, .selfXor r1], term := .ret r0 }

theorem neg_control_3_unscrubbed_exit_rejected :
    verifyCfg negUnscrubbedExitCfg initSecretR1
      (computeFixpoint negUnscrubbedExitCfg initSecretR1) = false := by
  decide

theorem neg_control_3_unscrubbed_exit_leaks_slot :
    ∃ st1 st2 fin1 fin2 : ConcreteState 4 2,
      LowEquiv initSecretR1 st1 st2 ∧
      st1.rodata = st2.rodata ∧
      (execCfg negUnscrubbedExitCfg 1 negUnscrubbedExitCfg.entry st1).status =
        .returned ⟨0, by omega⟩ r0 fin1 ∧
      (execCfg negUnscrubbedExitCfg 1 negUnscrubbedExitCfg.entry st2).status =
        .returned ⟨0, by omega⟩ r0 fin2 ∧
      fin1.slots s0 ≠ fin2.slots s0 := by
  let st1 : ConcreteState 4 2 := {
    regs := fun r => if r == r1 then 42 else 0,
    slots := fun _ => 0,
    rodata := fun _ => 0,
    mem := fun _ => 0
  }
  let st2 : ConcreteState 4 2 := {
    regs := fun r => if r == r1 then 99 else 0,
    slots := fun _ => 0,
    rodata := fun _ => 0,
    mem := fun _ => 0
  }
  refine ⟨st1, st2,
    (execBody (nBlocks := 1) (negUnscrubbedExitCfg.blocks ⟨0, by omega⟩).body st1).1,
    (execBody (nBlocks := 1) (negUnscrubbedExitCfg.blocks ⟨0, by omega⟩).body st2).1,
    ?_, rfl, rfl, rfl, ?_⟩
  · constructor
    · intro r hr
      dsimp only [initSecretR1] at hr
      dsimp only [st1, st2]
      rw [hr]
      rfl
    · intro sl _; rfl
  · decide

end ConcreteWitnesses

/-! ============================================================================
    Axiom Audits (`#print axioms` on every main theorem)
    ============================================================================ -/

#print axioms ZedVerify.X64CryptoSafeMultiBlockTaintSound.stepInstTaint_mono
#print axioms ZedVerify.X64CryptoSafeMultiBlockTaintSound.stepBodyTaint_mono
#print axioms ZedVerify.X64CryptoSafeMultiBlockTaintSound.cfgStep_mono
#print axioms ZedVerify.X64CryptoSafeMultiBlockTaintSound.computeFixpoint_terminates_least_postfixpoint
#print axioms ZedVerify.X64CryptoSafeMultiBlockTaintSound.postFixpoint_secret_dependence_sound
#print axioms ZedVerify.X64CryptoSafeMultiBlockTaintSound.multiblock_ct_noninterference_and_exit_scrubbing
#print axioms ZedVerify.X64CryptoSafeMultiBlockTaintSound.end_to_end_worklist_verify_noninterference
#print axioms ZedVerify.X64CryptoSafeMultiBlockTaintSound.pos_witness_multiblock_loop_verified
#print axioms ZedVerify.X64CryptoSafeMultiBlockTaintSound.pos_witness_multiblock_loop_ct_sound
#print axioms ZedVerify.X64CryptoSafeMultiBlockTaintSound.neg_control_1_backedge_secret_branch_rejected
#print axioms ZedVerify.X64CryptoSafeMultiBlockTaintSound.neg_control_1_backedge_secret_branch_pc_diverges
#print axioms ZedVerify.X64CryptoSafeMultiBlockTaintSound.neg_control_2_secret_mem_addr_rejected
#print axioms ZedVerify.X64CryptoSafeMultiBlockTaintSound.neg_control_2_secret_mem_addr_diverges
#print axioms ZedVerify.X64CryptoSafeMultiBlockTaintSound.neg_control_3_unscrubbed_exit_rejected
#print axioms ZedVerify.X64CryptoSafeMultiBlockTaintSound.neg_control_3_unscrubbed_exit_leaks_slot

end ZedVerify.X64CryptoSafeMultiBlockTaintSound
