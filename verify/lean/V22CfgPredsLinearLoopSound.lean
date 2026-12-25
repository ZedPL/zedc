/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof (#351):
  `v22` Linear `O(B + E)` CSR Predecessor Table & Multi-Latch Natural Loop Discovery
  (`build_cfg_preds`, `cfg_pred_count`, `cfg_find_multi_latch_loops`)

  Mirrors: `zed/selfhost/stage1_driver/ir_cfg_preds.zed`
  Scope: Formalizes a mechanized Lean 4 model of the CFG CSR predecessor table and multi-latch natural loop discovery pass's invariants.
  Standalone (zero imports beyond Lean 4 `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/V22CfgPredsLinearLoopSound.lean
-/

namespace ZedVerify.V22CfgPredsLinearLoopSound

/-! ## 1. CFG Terminators, Parallel-Edge Deduplication & Quadratic Reference Spec -/

inductive Term where
  | jmp (t0 : Nat) | brIf (t0 t1 : Nat) | other
  deriving Repr, DecidableEq, Inhabited

/-- Mirrors `term_targets`: deduplicates parallel `br_if` edges when `t0 == t1`. -/
def termTargets : Term → Option Nat × Option Nat
  | .jmp t0 => (some t0, none)
  | .brIf t0 t1 => (some t0, if t1 != t0 then some t1 else none)
  | .other => (none, none)

/-- Mirrors `blk_targets`: block `b` directly targets block `t`. -/
def blkTargets (cfg : List Term) (b t : Nat) : Bool :=
  match cfg[b]? with
  | none => false
  | some term => let p := termTargets term; p.1 == some t || p.2 == some t

def quadPredsPrefix (cfg : List Term) (k t : Nat) : List Nat :=
  (List.range k).filter (fun b => blkTargets cfg b t)
def quadPreds (cfg : List Term) (t : Nat) : List Nat := quadPredsPrefix cfg cfg.length t
def quadPredCount (cfg : List Term) (t : Nat) : Nat := (quadPreds cfg t).length

theorem termTargets_distinct (term : Term) {x y : Nat}
    (h : termTargets term = (some x, some y)) : x ≠ y := by
  cases term with
  | jmp _ | other => simp [termTargets] at h
  | brIf t0 t1 =>
      simp only [termTargets] at h; split at h
      · rename_i hne; simp only [Prod.mk.injEq, Option.some.injEq] at h
        rcases h with ⟨rfl, rfl⟩; intro heq; subst heq; simp at hne
      · simp at h

theorem quadPredsPrefix_succ (cfg : List Term) (k t : Nat) :
    quadPredsPrefix cfg (k + 1) t =
      quadPredsPrefix cfg k t ++ (if blkTargets cfg k t then [k] else []) := by
  simp only [quadPredsPrefix, List.range_succ, List.filter_append]
  cases h : blkTargets cfg k t <;> simp [h]

theorem quadPredsPrefix_mono_len (cfg : List Term) {k m : Nat} (hkm : k ≤ m) (t : Nat) :
    (quadPredsPrefix cfg k t).length ≤ (quadPredsPrefix cfg m t).length := by
  induction m with
  | zero =>
      have hk0 : k = 0 := by omega
      subst hk0; exact Nat.le_refl _
  | succ m ih =>
      by_cases h : k ≤ m
      · have := ih h; rw [quadPredsPrefix_succ, List.length_append]; omega
      · have hkeq : k = m + 1 := by omega
        subst hkeq; exact Nat.le_refl _

/-! ## 2. Exact `O(B + E)` CSR Predecessor Table (`build_cfg_preds`, `cfg_pred_count`) -/

structure CfgPreds where
  off : List Nat
  preds : List Nat
  deriving Repr, DecidableEq

def incOpt (nb : Nat) (deg : List Nat) : Option Nat → List Nat
  | some x => if h : x < deg.length ∧ x < nb then deg.set x (deg[x]'(h.1) + 1) else deg
  | none => deg

def countDegStep (nb : Nat) (deg : List Nat) (term : Term) : List Nat :=
  let p := termTargets term; incOpt nb (incOpt nb deg p.1) p.2

def countDegLoop (cfg : List Term) (nb : Nat) : Nat → List Nat
  | 0 => List.replicate nb 0
  | k + 1 => match cfg[k]? with
      | some term => countDegStep nb (countDegLoop cfg nb k) term
      | none => countDegLoop cfg nb k

def prefixSumAux : List Nat → Nat → List Nat × List Nat × Nat
  | [], acc => ([acc], [], acc)
  | d :: ds, acc => let r := prefixSumAux ds (acc + d); (acc :: r.1, acc :: r.2.1, r.2.2)

def writePredOpt (nb : Nat) (cur preds : List Nat) (b : Nat) : Option Nat → List Nat × List Nat
  | some x =>
      if h : x < cur.length ∧ x < nb then (cur.set x (cur[x]'(h.1) + 1), preds.set (cur[x]'(h.1)) b)
      else (cur, preds)
  | none => (cur, preds)

def fillPredsStep (nb : Nat) (cur preds : List Nat) (b : Nat) (term : Term) : List Nat × List Nat :=
  let p := termTargets term
  let r1 := writePredOpt nb cur preds b p.1
  writePredOpt nb r1.1 r1.2 b p.2

def fillPredsLoop (cfg : List Term) (nb : Nat) (cur0 preds0 : List Nat) : Nat → List Nat × List Nat
  | 0 => (cur0, preds0)
  | k + 1 =>
      let r := fillPredsLoop cfg nb cur0 preds0 k
      match cfg[k]? with | some term => fillPredsStep nb r.1 r.2 k term | none => r

/-- Exact 3-pass `O(B + E)` CSR builder mirroring `build_cfg_preds`. -/
def buildCfgPreds (cfg : List Term) : CfgPreds :=
  let nb := cfg.length
  if nb == 0 then ⟨[0], []⟩
  else
    let ps := prefixSumAux (countDegLoop cfg nb nb) 0
    ⟨ps.1, (fillPredsLoop cfg nb ps.2.1 (List.replicate ps.2.2 0) nb).2⟩

/-- Mirrors `cfg_pred_count`: `O(1)` predecessor count from CSR offset differences. -/
def cfgPredCount (cp : CfgPreds) (b : Nat) : Nat :=
  if h : b + 1 < cp.off.length then cp.off[b + 1]'h - cp.off[b]'(Nat.lt_of_succ_lt h) else 0

/-- CSR predecessor slice `preds[off[b] ..< off[b + 1]]`. -/
def cfgPredSlice (cp : CfgPreds) (b : Nat) : List Nat :=
  if h : b + 1 < cp.off.length then
    (cp.preds.drop (cp.off[b]'(Nat.lt_of_succ_lt h))).take (cfgPredCount cp b)
  else []

/-! ## 3. Exact Degree, Prefix-Sum & CSR Slice/Membership Equivalence Proofs -/

theorem incOpt_spec (nb : Nat) (deg : List Nat) (o : Option Nat) (hlen : deg.length = nb) :
    (incOpt nb deg o).length = nb ∧
    ∀ t < nb, (incOpt nb deg o)[t]? = some ((deg[t]?.getD 0) + if o == some t then 1 else 0) := by
  cases o with
  | none => exact ⟨hlen, fun t ht => by simp [incOpt, List.getElem?_eq_getElem (hlen ▸ ht)]⟩
  | some x =>
      unfold incOpt
      by_cases hx : x < deg.length ∧ x < nb
      · simp only [hx, ↓reduceDIte, List.length_set, hlen, true_and]
        intro t ht; have hlt : t < deg.length := hlen ▸ ht
        by_cases htx : t = x
        · subst htx; simp [List.getElem?_set_self hlt, List.getElem?_eq_getElem hlt]
        · have hne : x ≠ t := Ne.symm htx
          simp [List.getElem?_set_ne hne, List.getElem?_eq_getElem hlt, beq_false_of_ne hne]
      · simp only [hx, ↓reduceDIte]; refine ⟨hlen, fun t ht => ?_⟩
        have hlt : t < deg.length := hlen ▸ ht; have hne : x ≠ t := by omega
        simp [List.getElem?_eq_getElem hlt, beq_false_of_ne hne]

theorem countDegLoop_spec (cfg : List Term) (k : Nat) (hk : k ≤ cfg.length) :
    (countDegLoop cfg cfg.length k).length = cfg.length ∧
    ∀ t < cfg.length, (countDegLoop cfg cfg.length k)[t]? = some (quadPredsPrefix cfg k t).length := by
  induction k with
  | zero => exact ⟨by simp [countDegLoop], fun t ht => by simp [countDegLoop, quadPredsPrefix, ht]⟩
  | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨hlen, hdeg⟩
      have hlt : k < cfg.length := hk
      have hcfg : cfg[k]? = some (cfg[k]'hlt) := List.getElem?_eq_getElem hlt
      simp only [countDegLoop, hcfg, countDegStep]
      generalize hp : termTargets (cfg[k]'hlt) = p
      rcases incOpt_spec cfg.length (countDegLoop cfg cfg.length k) p.1 hlen with ⟨hlen1, h1⟩
      rcases incOpt_spec cfg.length (incOpt cfg.length (countDegLoop cfg cfg.length k) p.1) p.2 hlen1 with
        ⟨hlen2, h2⟩
      refine ⟨hlen2, fun t ht => ?_⟩
      rw [h2 t ht, h1 t ht, hdeg t ht]
      simp only [Option.getD_some, quadPredsPrefix_succ, List.length_append, blkTargets, hcfg, hp]
      cases hp1 : p.1 <;> cases hp2 : p.2
      · simp
      · rename_i y; by_cases hty : y = t <;> simp [hty]
      · rename_i x; by_cases htx : x = t <;> simp [htx]
      · rename_i x y
        have hxy : x ≠ y := termTargets_distinct (cfg[k]'hlt) (by rw [hp]; exact Prod.ext hp1 hp2)
        by_cases htx : x = t
        · subst htx; simp [beq_false_of_ne (Ne.symm hxy)]
        · by_cases hty : y = t <;> simp [beq_false_of_ne htx, hty]

theorem prefixSumAux_spec (ds : List Nat) (acc : Nat) :
    let r := prefixSumAux ds acc
    r.1.length = ds.length + 1 ∧ r.2.1.length = ds.length ∧
    r.1[0]? = some acc ∧ r.1[ds.length]? = some r.2.2 ∧
    (∀ i < ds.length, r.2.1[i]? = r.1[i]?) ∧
    (∀ i < ds.length, ∃ o d, r.1[i]? = some o ∧ ds[i]? = some d ∧ r.1[i + 1]? = some (o + d)) ∧
    (∀ (i j oi oj : Nat), i ≤ j → r.1[i]? = some oi → r.1[j]? = some oj → oi ≤ oj) := by
  induction ds generalizing acc with
  | nil =>
      refine ⟨rfl, rfl, rfl, rfl, fun _ h => by simp at h, fun _ h => by simp at h, ?_⟩
      intro i j oi oj _ hi hj; cases i with
      | zero => cases j with
        | zero => simp [prefixSumAux] at hi hj; omega
        | succ _ => simp [prefixSumAux] at hj
      | succ _ => simp [prefixSumAux] at hi
  | cons d ds ih =>
      rcases ih (acc + d) with ⟨hl1, hl2, h0, hlast, hcur, hdiff, hmono⟩
      refine ⟨by simp [prefixSumAux, hl1], by simp [prefixSumAux, hl2], rfl,
              by simpa [prefixSumAux] using hlast, ?_, ?_, ?_⟩
      · intro i hi; cases i with | zero => rfl | succ i' => exact hcur i' (Nat.lt_of_succ_lt_succ hi)
      · intro i hi; cases i with
        | zero => exact ⟨acc, d, rfl, rfl, h0⟩
        | succ i' => exact hdiff i' (Nat.lt_of_succ_lt_succ hi)
      · intro i j oi oj hij hi hj; cases i with
        | zero =>
            simp only [prefixSumAux, List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
            cases j with
            | zero => simp only [prefixSumAux, List.getElem?_cons_zero, Option.some.injEq] at hj; omega
            | succ j' => have := hmono 0 j' (acc + d) oj (Nat.zero_le _) h0 hj; omega
        | succ i' =>
            cases j with | zero => omega | succ j' => exact hmono i' j' oi oj (Nat.le_of_succ_le_succ hij) hi hj

/-- **Main Count Equivalence Theorem**: For every `t < cfg.length`, `cfg_pred_count` equals `quadPredCount`. -/
theorem cfgPredCount_eq_quadPredCount (cfg : List Term) (t : Nat) (ht : t < cfg.length) :
    cfgPredCount (buildCfgPreds cfg) t = quadPredCount cfg t := by
  unfold buildCfgPreds cfgPredCount quadPredCount
  cases hlen : cfg.length with
  | zero => omega
  | succ n =>
      have hne : (n + 1 == 0) = false := by simp
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hdeg := countDegLoop_spec cfg (n + 1) (by omega); rw [hlen] at hdeg
      have hps := prefixSumAux_spec (countDegLoop cfg (n + 1) (n + 1)) 0
      have hoffLen : (prefixSumAux (countDegLoop cfg (n + 1) (n + 1)) 0).1.length = n + 2 := by rw [hps.1, hdeg.1]
      have hlt : t + 1 < (prefixSumAux (countDegLoop cfg (n + 1) (n + 1)) 0).1.length := by omega
      simp only [hlt, ↓reduceDIte]
      have hd_lt : t < (countDegLoop cfg (n + 1) (n + 1)).length := by rw [hdeg.1]; omega
      rcases hps.2.2.2.2.2.1 t hd_lt with ⟨o, d, ho, hd, ho1⟩
      have hdq := hdeg.2 t (by omega); rw [hd] at hdq; cases hdq
      have hgo : (prefixSumAux (countDegLoop cfg (n + 1) (n + 1)) 0).1[t]'(Nat.lt_of_succ_lt hlt) = o := by
        have := List.getElem?_eq_getElem (Nat.lt_of_succ_lt hlt); rw [this] at ho; exact Option.some.inj ho
      have hgo1 : (prefixSumAux (countDegLoop cfg (n + 1) (n + 1)) 0).1[t + 1]'hlt =
          o + (quadPredsPrefix cfg (n + 1) t).length := by
        have := List.getElem?_eq_getElem hlt; rw [this] at ho1; exact Option.some.inj ho1
      rw [hgo, hgo1]; simp [quadPreds, hlen]

/-- Bucket-fill invariant for Pass 3 of `build_cfg_preds`. -/
structure FillInv (nb : Nat) (off : List Nat) (cap : Nat → Nat)
    (spec : Nat → List Nat) (cur preds : List Nat) : Prop where
  cur_len : cur.length = nb
  preds_len : preds.length = off[nb]?.getD 0
  bound : ∀ t < nb, (spec t).length ≤ cap t
  cur_eq : ∀ t < nb, cur[t]? = some ((off[t]?.getD 0) + (spec t).length)
  slice_eq : ∀ t < nb, ∀ j < (spec t).length, preds[(off[t]?.getD 0) + j]? = (spec t)[j]?

theorem writePredOpt_preserves_inv {nb : Nat} {off : List Nat} {cap : Nat → Nat}
    (hoffStep : ∀ t < nb, off[t + 1]?.getD 0 = off[t]?.getD 0 + cap t)
    (hoffMono : ∀ i j, i ≤ j → j ≤ nb → off[i]?.getD 0 ≤ off[j]?.getD 0)
    {spec : Nat → List Nat} {cur preds : List Nat} (b : Nat) (o : Option Nat)
    (hinv : FillInv nb off cap spec cur preds)
    (hfit : ∀ x, o = some x → x < nb → (spec x).length < cap x) :
    let r := writePredOpt nb cur preds b o
    FillInv nb off cap (fun t => if o == some t then spec t ++ [b] else spec t) r.1 r.2 := by
  dsimp only; cases o with
  | none => simpa [writePredOpt] using hinv
  | some x =>
      simp only [writePredOpt]; split
      · rename_i hx
        have hxnb : x < nb := hx.2; have hxlen : x < cur.length := hx.1
        have hcap := hfit x rfl hxnb
        have hcurx : cur[x]'hxlen = off[x]?.getD 0 + (spec x).length := by
          have := hinv.cur_eq x hxnb; rw [List.getElem?_eq_getElem hxlen] at this; exact Option.some.inj this
        have hidx_lt_next : cur[x]'hxlen < off[x + 1]?.getD 0 := by rw [hcurx, hoffStep x hxnb]; omega
        have hidx_lt_tot : cur[x]'hxlen < preds.length := by
          rw [hinv.preds_len]; have := hoffMono (x + 1) nb (by omega) (Nat.le_refl _); omega
        refine ⟨by simp [hinv.cur_len], by simp [hinv.preds_len], ?_, ?_, ?_⟩
        · intro t ht; by_cases htx : t = x
          · subst htx; simp; omega
          · simp [beq_false_of_ne (Ne.symm htx)]; exact hinv.bound t ht
        · intro t ht; have htlen : t < cur.length := by rw [hinv.cur_len]; exact ht
          by_cases htx : t = x
          · subst htx; simp [List.getElem?_set_self htlen, hcurx, Nat.add_assoc]
          · have hne : x ≠ t := Ne.symm htx
            simp [List.getElem?_set_ne hne, hinv.cur_eq t ht, beq_false_of_ne hne]
        · intro t ht j hj; by_cases htx : t = x
          · subst htx
            simp only [beq_self_eq_true, ↓reduceIte, List.length_append, List.length_singleton] at hj ⊢
            by_cases hjlt : j < (spec t).length
            · have hne_idx : cur[t]'hxlen ≠ off[t]?.getD 0 + j := by rw [hcurx]; omega
              rw [List.getElem?_set_ne hne_idx, hinv.slice_eq t ht j hjlt, List.getElem?_append_left hjlt]
            · have hjeq : j = (spec t).length := by omega
              subst hjeq
              rw [← hcurx, List.getElem?_set_self hidx_lt_tot, List.getElem?_append_right (Nat.le_refl _)]; simp
          · have hne : (some x == some t) = false := by simp [beq_false_of_ne (Ne.symm htx)]
            simp only [hne, Bool.false_eq_true, ↓reduceIte] at hj ⊢
            have htj_lt : off[t]?.getD 0 + j < off[t + 1]?.getD 0 := by
              rw [hoffStep t ht]; have := hinv.bound t ht; omega
            have hne_idx : cur[x]'hxlen ≠ off[t]?.getD 0 + j := by
              by_cases htxlt : t < x
              · have := hoffMono (t + 1) x (by omega) (by omega); rw [hcurx]; omega
              · have := hoffMono (x + 1) t (by omega) (by omega); omega
            rw [List.getElem?_set_ne hne_idx, hinv.slice_eq t ht j hj]
      · rename_i hx
        have hnotx : ¬ x < nb := by rw [hinv.cur_len] at hx; omega
        refine ⟨hinv.cur_len, hinv.preds_len, ?_, ?_, ?_⟩
        · intro t ht; simpa [beq_false_of_ne (by omega : x ≠ t)] using hinv.bound t ht
        · intro t ht; simpa [beq_false_of_ne (by omega : x ≠ t)] using hinv.cur_eq t ht
        · intro t ht j hj
          have hne : (some x == some t) = false := by simp [beq_false_of_ne (by omega : x ≠ t)]
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hj ⊢
          exact hinv.slice_eq t ht j hj

theorem fillPredsLoop_spec (cfg : List Term) (off cur0 preds0 : List Nat)
    (hoffStep : ∀ t < cfg.length, off[t + 1]?.getD 0 = off[t]?.getD 0 + (quadPreds cfg t).length)
    (hoffMono : ∀ i j, i ≤ j → j ≤ cfg.length → off[i]?.getD 0 ≤ off[j]?.getD 0)
    (hcurLen : cur0.length = cfg.length) (hpredsLen : preds0.length = off[cfg.length]?.getD 0)
    (hcurInit : ∀ t < cfg.length, cur0[t]? = some (off[t]?.getD 0)) :
    ∀ k ≤ cfg.length,
      let r := fillPredsLoop cfg cfg.length cur0 preds0 k
      FillInv cfg.length off (fun t => (quadPreds cfg t).length) (quadPredsPrefix cfg k) r.1 r.2 := by
  intro k hk; induction k with
  | zero =>
      simp only [fillPredsLoop]
      refine ⟨hcurLen, hpredsLen, fun _ _ => Nat.zero_le _,
              fun t ht => by simpa [quadPredsPrefix] using hcurInit t ht,
              fun _ _ _ hj => by simp [quadPredsPrefix] at hj⟩
  | succ k ih =>
      have hinv := ih (Nat.le_of_succ_le hk); have hlt : k < cfg.length := hk
      have hcfg : cfg[k]? = some (cfg[k]'hlt) := List.getElem?_eq_getElem hlt
      simp only [fillPredsLoop, hcfg, fillPredsStep]
      generalize hp : termTargets (cfg[k]'hlt) = p
      have hfit1 : ∀ x, p.1 = some x → x < cfg.length →
          (quadPredsPrefix cfg k x).length < (quadPreds cfg x).length := by
        intro x hp1 hx; have hbt : blkTargets cfg k x = true := by simp [blkTargets, hcfg, hp, hp1]
        have hstep : (quadPredsPrefix cfg (k + 1) x).length = (quadPredsPrefix cfg k x).length + 1 := by
          simp [quadPredsPrefix_succ, hbt]
        have := quadPredsPrefix_mono_len cfg hk x; simp only [quadPreds]; omega
      have hinv1 := writePredOpt_preserves_inv hoffStep hoffMono k p.1 hinv hfit1
      have hfit2 : ∀ y, p.2 = some y → y < cfg.length →
          (if p.1 == some y then quadPredsPrefix cfg k y ++ [k] else quadPredsPrefix cfg k y).length <
            (quadPreds cfg y).length := by
        intro y hp2 hy
        have hne1 : (p.1 == some y) = false := by
          cases hp1 : p.1 with
          | none => rfl
          | some x => simp [beq_false_of_ne (termTargets_distinct (cfg[k]'hlt) (by rw [hp]; exact Prod.ext hp1 hp2))]
        simp only [hne1, Bool.false_eq_true, ↓reduceIte]
        have hbt : blkTargets cfg k y = true := by simp [blkTargets, hcfg, hp, hp2]
        have hstep : (quadPredsPrefix cfg (k + 1) y).length = (quadPredsPrefix cfg k y).length + 1 := by
          simp [quadPredsPrefix_succ, hbt]
        have := quadPredsPrefix_mono_len cfg hk y; simp only [quadPreds]; omega
      have hinv2 := writePredOpt_preserves_inv hoffStep hoffMono k p.2 hinv1 hfit2
      have hspecEq : (fun t =>
          if p.2 == some t then
            (if p.1 == some t then quadPredsPrefix cfg k t ++ [k] else quadPredsPrefix cfg k t) ++ [k]
          else if p.1 == some t then quadPredsPrefix cfg k t ++ [k] else quadPredsPrefix cfg k t) =
          quadPredsPrefix cfg (k + 1) := by
        funext t; rw [quadPredsPrefix_succ]; simp only [blkTargets, hcfg, hp]
        cases hp1 : p.1 <;> cases hp2 : p.2
        · simp
        · rename_i y; by_cases hty : y = t <;> simp [hty]
        · rename_i x; by_cases htx : x = t <;> simp [htx]
        · rename_i x y
          have hxy := termTargets_distinct (cfg[k]'hlt) (by rw [hp]; exact Prod.ext hp1 hp2)
          by_cases htx : x = t
          · subst htx; simp [beq_false_of_ne (Ne.symm hxy)]
          · by_cases hty : y = t <;> simp [beq_false_of_ne htx, hty]
      rw [hspecEq] at hinv2; exact hinv2

/-- **Main CSR Predecessor Slice & Membership Equivalence Theorem**:
    For every `t < cfg.length`, the `O(B + E)` CSR predecessor slice equals `quadPreds cfg t`. -/
theorem cfgPredSlice_eq_quadPreds (cfg : List Term) (t : Nat) (ht : t < cfg.length) :
    cfgPredSlice (buildCfgPreds cfg) t = quadPreds cfg t := by
  have hcnt := cfgPredCount_eq_quadPredCount cfg t ht
  unfold cfgPredSlice buildCfgPreds at *
  cases hlen : cfg.length with
  | zero => omega
  | succ n =>
      have hne : (n + 1 == 0) = false := by simp
      rw [hlen] at hcnt; simp only [hne, Bool.false_eq_true, ↓reduceIte] at hcnt ⊢
      let deg := countDegLoop cfg (n + 1) (n + 1)
      let ps := prefixSumAux deg 0
      have hdeg : deg.length = n + 1 ∧
          ∀ u < n + 1, deg[u]? = some (quadPredsPrefix cfg (n + 1) u).length := by
        have h := countDegLoop_spec cfg (n + 1) (by omega); rwa [hlen] at h
      have hps := prefixSumAux_spec deg 0
      have hoffLen : ps.1.length = n + 2 := by rw [hps.1, hdeg.1]
      have hlt : t + 1 < ps.1.length := by omega
      change cfgPredCount
          ⟨ps.1, (fillPredsLoop cfg (n + 1) ps.2.1 (List.replicate ps.2.2 0) (n + 1)).2⟩ t =
        quadPredCount cfg t at hcnt
      change (if h : t + 1 < ps.1.length then
        ((fillPredsLoop cfg (n + 1) ps.2.1 (List.replicate ps.2.2 0) (n + 1)).2.drop
          (ps.1[t]'(Nat.lt_of_succ_lt h))).take
          (cfgPredCount ⟨ps.1, (fillPredsLoop cfg (n + 1) ps.2.1 (List.replicate ps.2.2 0) (n + 1)).2⟩ t)
        else []) = quadPreds cfg t
      split
      · rw [hcnt]
        have hoffStep : ∀ u < cfg.length, ps.1[u + 1]?.getD 0 = ps.1[u]?.getD 0 + (quadPreds cfg u).length := by
          intro u hu; have hu' : u < deg.length := (by rw [hdeg.1]; omega)
          rcases hps.2.2.2.2.2.1 u hu' with ⟨o, d, ho, hd, ho1⟩
          have hdq := hdeg.2 u (by omega); rw [hd] at hdq; cases hdq
          dsimp only [ps]; simp [ho, ho1, quadPreds, hlen]
        have hoffMono : ∀ i j, i ≤ j → j ≤ cfg.length → ps.1[i]?.getD 0 ≤ ps.1[j]?.getD 0 := by
          intro i j hij hj; have hi : i < ps.1.length := (by omega)
          have hj' : j < ps.1.length := (by omega)
          have := hps.2.2.2.2.2.2 i j (ps.1[i]'hi) (ps.1[j]'hj') hij
            (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj')
          simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj'] using this
        have hcurInit : ∀ u < cfg.length, ps.2.1[u]? = some (ps.1[u]?.getD 0) := by
          intro u hu; have hu1 : u < deg.length := (by rw [hdeg.1]; omega)
          have hu2 : u < ps.1.length := (by omega)
          rw [hps.2.2.2.2.1 u hu1, List.getElem?_eq_getElem hu2]; rfl
        have hpredsLen : (List.replicate ps.2.2 0).length = ps.1[cfg.length]?.getD 0 := by
          have hlast := hps.2.2.2.1; rw [hdeg.1] at hlast; dsimp only [ps]; simp [hlen, hlast]
        have hinv := fillPredsLoop_spec cfg ps.1 ps.2.1 (List.replicate ps.2.2 0)
          hoffStep hoffMono (by rw [hps.2.1, hdeg.1, hlen]) hpredsLen hcurInit cfg.length (Nat.le_refl _)
        have hfillLen : (fillPredsLoop cfg (n + 1) ps.2.1 (List.replicate ps.2.2 0) (n + 1)).2.length =
            ps.1[n + 1]?.getD 0 := by simpa [hlen] using hinv.preds_len
        have ht_off : ps.1[t]'(Nat.lt_of_succ_lt hlt) = ps.1[t]?.getD 0 := by
          simp [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hlt)]
        have htot_ge : ps.1[t]?.getD 0 + (quadPreds cfg t).length ≤
            (fillPredsLoop cfg (n + 1) ps.2.1 (List.replicate ps.2.2 0) (n + 1)).2.length := by
          rw [hfillLen, ← hoffStep t (by omega)]; exact hoffMono (t + 1) (n + 1) (by omega) (by omega)
        apply List.ext_getElem
        · simp only [List.length_take, List.length_drop, quadPredCount, ht_off]; omega
        · intro j hj1 hj2
          have hget := hinv.slice_eq t (by omega) j (by simpa [quadPreds, hlen] using hj2)
          simp only [List.getElem_take, List.getElem_drop, ht_off]
          have hidx_lt : ps.1[t]?.getD 0 + j <
              (fillPredsLoop cfg (n + 1) ps.2.1 (List.replicate ps.2.2 0) (n + 1)).2.length := by omega
          have hget1 := List.getElem?_eq_getElem hidx_lt; have hget2 := List.getElem?_eq_getElem hj2
          rw [hlen] at hget; simp only [quadPreds, hlen] at hget2 ⊢; rw [hget1, hget2] at hget
          exact Option.some.inj hget
      · contradiction

theorem mem_cfgPredSlice_iff_blkTargets (cfg : List Term) (t p : Nat) (ht : t < cfg.length) :
    p ∈ cfgPredSlice (buildCfgPreds cfg) t ↔ (p < cfg.length ∧ blkTargets cfg p t = true) := by
  rw [cfgPredSlice_eq_quadPreds cfg t ht]; simp [quadPreds, quadPredsPrefix]

/-! ## 4. `cfg_find_multi_latch_loops` & 2-Predecessor `d0 ≠ d1 ↔ pc = 1 ∧ lc = 1` Equivalence -/

def countPreLat (dom : Nat → Nat → Bool) (h : Nat) : List Nat → Nat × Nat
  | [] => (0, 0)
  | p :: ps => let r := countPreLat dom h ps; if dom h p then (r.1, r.2 + 1) else (r.1 + 1, r.2)

theorem countPreLat_sum (dom : Nat → Nat → Bool) (h : Nat) (ps : List Nat) :
    (countPreLat dom h ps).1 + (countPreLat dom h ps).2 = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [countPreLat]; cases dom h p <;> simp <;> omega

/-- **2-Predecessor Equivalence Theorem**: `d0 ≠ d1 ↔ (pc = 1 ∧ lc = 1)`. -/
theorem two_pred_dom_ne_iff_pc1_lc1 (dom : Nat → Nat → Bool) (h p0 p1 : Nat) :
    (dom h p0 ≠ dom h p1) ↔ (countPreLat dom h [p0, p1] = (1, 1)) := by
  cases h0 : dom h p0 <;> cases h1 : dom h p1 <;> simp [countPreLat, h0, h1]

def isJmpBlock (cfg : List Term) (b : Nat) : Bool :=
  match cfg[b]? with | some (.jmp _) => true | _ => false

def isMultiLatchLoopHeader (cfg : List Term) (dom : Nat → Nat → Bool) (cp : CfgPreds) (h : Nat) : Bool :=
  let ps := cfgPredSlice cp h; let r := countPreLat dom h ps
  decide (cfgPredCount cp h ≥ 2 ∧ r.1 = 1 ∧ r.2 ≥ 1) &&
    match ps.filter (fun p => !dom h p) with | [pre] => isJmpBlock cfg pre | _ => false

theorem multiLatch_implies_predCount_ge2 (cfg : List Term) (dom : Nat → Nat → Bool) (h : Nat)
    (ht : h < cfg.length)
    (hpc : (countPreLat dom h (cfgPredSlice (buildCfgPreds cfg) h)).1 = 1)
    (hlc : (countPreLat dom h (cfgPredSlice (buildCfgPreds cfg) h)).2 ≥ 1) :
    cfgPredCount (buildCfgPreds cfg) h ≥ 2 := by
  have hsum := countPreLat_sum dom h (cfgPredSlice (buildCfgPreds cfg) h)
  rw [cfgPredSlice_eq_quadPreds cfg h ht] at hsum hpc hlc
  rw [cfgPredCount_eq_quadPredCount cfg h ht, quadPredCount]; omega

/-! ## 5. Concrete Executable Witnesses (Parallel-Edge Dedup & Multi-Latch Loop) -/

def witnessMultiLatchCfg : List Term := [.jmp 1, .brIf 2 3, .brIf 1 1, .jmp 1]
def witnessDom (h p : Nat) : Bool := if h == 1 then (p == 1 || p == 2 || p == 3) else (h == p)

theorem witness_csr_dedup_and_multi_latch :
    let cp := buildCfgPreds witnessMultiLatchCfg
    cfgPredCount cp 1 = 3 ∧ cfgPredSlice cp 1 = [0, 2, 3] ∧
    quadPreds witnessMultiLatchCfg 1 = [0, 2, 3] ∧
    countPreLat witnessDom 1 (cfgPredSlice cp 1) = (1, 2) ∧
    isMultiLatchLoopHeader witnessMultiLatchCfg witnessDom cp 1 = true := by
  decide

end ZedVerify.V22CfgPredsLinearLoopSound

#print axioms ZedVerify.V22CfgPredsLinearLoopSound.cfgPredCount_eq_quadPredCount
#print axioms ZedVerify.V22CfgPredsLinearLoopSound.cfgPredSlice_eq_quadPreds
#print axioms ZedVerify.V22CfgPredsLinearLoopSound.mem_cfgPredSlice_iff_blkTargets
#print axioms ZedVerify.V22CfgPredsLinearLoopSound.two_pred_dom_ne_iff_pc1_lc1
#print axioms ZedVerify.V22CfgPredsLinearLoopSound.multiLatch_implies_predCount_ge2
#print axioms ZedVerify.V22CfgPredsLinearLoopSound.witness_csr_dedup_and_multi_latch
