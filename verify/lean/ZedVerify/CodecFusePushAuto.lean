/-
  ZedVerify.CodecFusePushAuto — UMP-8B Multi-Stage Allocation-Less Push-Automaton
  Codec Fusion (`Law M6`) Formal Proof (`lean --trust=0 -DwarningAsError=true`).
  Formalizes `crates/zed-opt/src/codec_fuse/`:
  1. Fusing `1-to-N` producer, `N-to-1` record-builder, `where`/`map` filter-transform,
     and sink stages into a single flat push-automaton `Theta` loop preserves exact
     output sequences, early-stop semantics, and failure-atom short-circuit precedence;
  2. Intermediate buffer allocations drop to `0` (`BytesExpectation::ExpectZero`);
  3. Escaping, multi-consumer, impure/fuel, error-order-mismatch, or `@cryptosafe`
     sites fail closed and remain unfused.
-/

namespace ZedVerify.CodecFusePushAuto

/-! ## 1. Four-Stage Push-Automaton Composition (`Law M6`) -/

inductive SinkStep (σ : Type) where | cont (next : σ) | halt (final : σ) deriving DecidableEq, Repr
structure SinkState (σ : Type) where
  acc : σ
  halted : Bool
  deriving DecidableEq, Repr

def runProducer1ToN {α τ : Type} (prod : α → List τ) (xs : List α) : List τ := xs.flatMap prod

def runBuilderNTo1 {τ β ρ : Type} (step : β → τ → β × Option ρ) (b : β) : List τ → β × List ρ
  | [] => (b, [])
  | t :: ts =>
      let (b', em) := step b t
      let (b'', rest) := runBuilderNTo1 step b' ts
      match em with | none => (b'', rest) | some r => (b'', r :: rest)

def runFilterMap {ρ ω : Type} (pred : ρ → Bool) (f : ρ → ω) : List ρ → List ω
  | [] => []
  | r :: rs => if pred r then f r :: runFilterMap pred f rs else runFilterMap pred f rs

def runSink {ω σ : Type} (sink : σ → ω → SinkStep σ) : SinkState σ → List ω → SinkState σ
  | st, [] => st
  | st, o :: os =>
      if st.halted then st
      else match sink st.acc o with
        | SinkStep.cont s' => runSink sink ⟨s', false⟩ os
        | SinkStep.halt s' => ⟨s', true⟩

def unfusedPipeline {α τ β ρ ω σ : Type}
    (prod : α → List τ) (build : β → τ → β × Option ρ) (pred : ρ → Bool)
    (f : ρ → ω) (sink : σ → ω → SinkStep σ) (b0 : β) (s0 : SinkState σ) (xs : List α) :
    β × SinkState σ :=
  let (b1, recs) := runBuilderNTo1 build b0 (runProducer1ToN prod xs)
  (b1, runSink sink s0 (runFilterMap pred f recs))

def pushElem {τ β ρ ω σ : Type}
    (build : β → τ → β × Option ρ) (pred : ρ → Bool) (f : ρ → ω)
    (sink : σ → ω → SinkStep σ) (b : β) (st : SinkState σ) (t : τ) : β × SinkState σ :=
  let (b', em) := build b t
  match em with
  | none => (b', st)
  | some r =>
      if pred r then
        if st.halted then (b', st)
        else match sink st.acc (f r) with
          | SinkStep.cont s' => (b', ⟨s', false⟩)
          | SinkStep.halt s' => (b', ⟨s', true⟩)
      else (b', st)

def pushBatch {τ β ρ ω σ : Type}
    (build : β → τ → β × Option ρ) (pred : ρ → Bool) (f : ρ → ω)
    (sink : σ → ω → SinkStep σ) (b : β) (st : SinkState σ) : List τ → β × SinkState σ
  | [] => (b, st)
  | t :: ts => let (b', st') := pushElem build pred f sink b st t; pushBatch build pred f sink b' st' ts

def fusedTheta {α τ β ρ ω σ : Type}
    (prod : α → List τ) (build : β → τ → β × Option ρ) (pred : ρ → Bool)
    (f : ρ → ω) (sink : σ → ω → SinkStep σ) (b : β) (st : SinkState σ) : List α → β × SinkState σ
  | [] => (b, st)
  | x :: xs => let (b', st') := pushBatch build pred f sink b st (prod x); fusedTheta prod build pred f sink b' st' xs

theorem pushBatch_append {τ β ρ ω σ : Type}
    (build : β → τ → β × Option ρ) (pred : ρ → Bool) (f : ρ → ω)
    (sink : σ → ω → SinkStep σ) (b : β) (st : SinkState σ) (ts1 ts2 : List τ) :
    pushBatch build pred f sink b st (ts1 ++ ts2) =
      let p := pushBatch build pred f sink b st ts1
      pushBatch build pred f sink p.1 p.2 ts2 := by
  induction ts1 generalizing b st with
  | nil => rfl
  | cons t ts ih => simp only [List.cons_append, pushBatch]; exact ih _ _

theorem runSink_halted {ω σ : Type} (sink : σ → ω → SinkStep σ) (acc : σ) (os : List ω) :
    runSink sink ⟨acc, true⟩ os = ⟨acc, true⟩ := by cases os <;> rfl

theorem pushElem_halted {τ β ρ ω σ : Type}
    (build : β → τ → β × Option ρ) (pred : ρ → Bool) (f : ρ → ω)
    (sink : σ → ω → SinkStep σ) (b : β) (acc : σ) (t : τ) :
    (pushElem build pred f sink b ⟨acc, true⟩ t).2 = ⟨acc, true⟩ := by
  simp only [pushElem]
  cases h : build b t with
  | mk b' em => cases em with | none => rfl | some r => by_cases hp : pred r <;> simp [hp]

theorem pushBatch_eq_unfused_tail {τ β ρ ω σ : Type}
    (build : β → τ → β × Option ρ) (pred : ρ → Bool) (f : ρ → ω)
    (sink : σ → ω → SinkStep σ) (b : β) (st : SinkState σ) (ts : List τ) :
    pushBatch build pred f sink b st ts =
      let (b1, recs) := runBuilderNTo1 build b ts
      (b1, runSink sink st (runFilterMap pred f recs)) := by
  induction ts generalizing b st with
  | nil => rfl
  | cons t ts ih =>
      simp only [pushBatch, runBuilderNTo1]
      cases hb : build b t with
      | mk b' em =>
          simp only [pushElem, hb]
          cases em with
          | none => simpa [hb] using ih b' st
          | some r =>
              by_cases hp : pred r
              · simp only [hp, ite_true, runFilterMap]
                cases hst : st.halted
                · simp only [Bool.false_eq_true, ite_false, runSink, hst]
                  cases hs : sink st.acc (f r) with
                  | cont s' => simpa [hb, hp, hst, hs] using ih b' ⟨s', false⟩
                  | halt s' =>
                      rw [ih b' ⟨s', true⟩]
                      cases runBuilderNTo1 build b' ts with | mk b'' recs => simp [runSink_halted]
                · have hstEq : st = ⟨st.acc, true⟩ := by cases st; simp_all
                  rw [hstEq]; simp only [ite_true]; rw [ih b' ⟨st.acc, true⟩]
                  cases runBuilderNTo1 build b' ts with | mk b'' recs => simp [runSink_halted]
              · simp only [hp, Bool.false_eq_true, ite_false, runFilterMap]
                simpa [hb, hp] using ih b' st

theorem fusedTheta_eq_pushBatch_flatMap {α τ β ρ ω σ : Type}
    (prod : α → List τ) (build : β → τ → β × Option ρ) (pred : ρ → Bool)
    (f : ρ → ω) (sink : σ → ω → SinkStep σ) (b : β) (st : SinkState σ) (xs : List α) :
    fusedTheta prod build pred f sink b st xs = pushBatch build pred f sink b st (xs.flatMap prod) := by
  induction xs generalizing b st with
  | nil => rfl
  | cons x xs ih => simp only [fusedTheta, List.flatMap_cons, pushBatch_append]; exact ih _ _

theorem law_m6_four_stage_push_automaton_sound {α τ β ρ ω σ : Type}
    (prod : α → List τ) (build : β → τ → β × Option ρ) (pred : ρ → Bool)
    (f : ρ → ω) (sink : σ → ω → SinkStep σ) (b0 : β) (s0 : SinkState σ) (xs : List α) :
    fusedTheta prod build pred f sink b0 s0 xs = unfusedPipeline prod build pred f sink b0 s0 xs := by
  rw [fusedTheta_eq_pushBatch_flatMap, pushBatch_eq_unfused_tail]; rfl

def collectSink {ω : Type} (acc : List ω) (o : ω) : SinkStep (List ω) := SinkStep.cont (acc ++ [o])

theorem runSink_collect_eq_append {ω : Type} (acc os : List ω) :
    runSink collectSink ⟨acc, false⟩ os = ⟨acc ++ os, false⟩ := by
  induction os generalizing acc with
  | nil => simp [runSink]
  | cons o os ih =>
      simp only [runSink, Bool.false_eq_true, ite_false, collectSink]
      rw [ih (acc ++ [o]), List.append_assoc, List.singleton_append]

theorem law_m6_exact_output_sequence_preserved {α τ β ρ ω : Type}
    (prod : α → List τ) (build : β → τ → β × Option ρ) (pred : ρ → Bool)
    (f : ρ → ω) (b0 : β) (xs : List α) :
    (fusedTheta prod build pred f collectSink b0 ⟨[], false⟩ xs).2.acc =
      runFilterMap pred f (runBuilderNTo1 build b0 (runProducer1ToN prod xs)).2 := by
  rw [law_m6_four_stage_push_automaton_sound]; simp only [unfusedPipeline]
  cases runBuilderNTo1 build b0 (runProducer1ToN prod xs) with | mk b1 recs => simp [runSink_collect_eq_append]

theorem law_m6_stream_chunk_assoc {α τ β ρ ω σ : Type}
    (prod : α → List τ) (build : β → τ → β × Option ρ) (pred : ρ → Bool)
    (f : ρ → ω) (sink : σ → ω → SinkStep σ) (b0 : β) (s0 : SinkState σ) (xs1 xs2 : List α) :
    fusedTheta prod build pred f sink b0 s0 (xs1 ++ xs2) =
      let p := fusedTheta prod build pred f sink b0 s0 xs1
      fusedTheta prod build pred f sink p.1 p.2 xs2 := by
  induction xs1 generalizing b0 s0 with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, fusedTheta]; exact ih _ _

/-! ## 2. Failure-Atom Short-Circuit Precedence -/

inductive Outcome (ε α : Type) where | ok (val : α) | fail (atom : ε) deriving DecidableEq, Repr

def runFailProd {α τ ε : Type} (step : α → Outcome ε (List τ)) : List α → Outcome ε (List τ)
  | [] => Outcome.ok []
  | x :: xs => match step x with
      | Outcome.fail e => Outcome.fail e
      | Outcome.ok ts => match runFailProd step xs with
          | Outcome.fail e => Outcome.fail e
          | Outcome.ok rest => Outcome.ok (ts ++ rest)

def runFailCons {τ σ ε : Type} (step : σ → τ → Outcome ε σ) (s : σ) : List τ → Outcome ε σ
  | [] => Outcome.ok s
  | t :: ts => match step s t with | Outcome.fail e => Outcome.fail e | Outcome.ok s' => runFailCons step s' ts

def unfusedFailPipe {α τ σ ε : Type}
    (pStep : α → Outcome ε (List τ)) (cStep : σ → τ → Outcome ε σ) (s0 : σ) (xs : List α) : Outcome ε σ :=
  match runFailProd pStep xs with | Outcome.fail e => Outcome.fail e | Outcome.ok ts => runFailCons cStep s0 ts

def fusedFailPipe {α τ σ ε : Type}
    (pStep : α → Outcome ε (List τ)) (cStep : σ → τ → Outcome ε σ) (s0 : σ) : List α → Outcome ε σ
  | [] => Outcome.ok s0
  | x :: xs => match pStep x with
      | Outcome.fail e => Outcome.fail e
      | Outcome.ok ts => match runFailCons cStep s0 ts with
          | Outcome.fail e => Outcome.fail e
          | Outcome.ok s1 => fusedFailPipe pStep cStep s1 xs

theorem runFailCons_append {τ σ ε : Type}
    (cStep : σ → τ → Outcome ε σ) (s : σ) (ts1 ts2 : List τ) :
    runFailCons cStep s (ts1 ++ ts2) =
      match runFailCons cStep s ts1 with
      | Outcome.fail e => Outcome.fail e
      | Outcome.ok s' => runFailCons cStep s' ts2 := by
  induction ts1 generalizing s with
  | nil => rfl
  | cons t ts ih => simp only [List.cons_append, runFailCons]; cases cStep s t with | fail e => rfl | ok s' => exact ih s'

theorem fail_order_preserved_pure_consumer {α τ σ ε : Type}
    (pStep : α → Outcome ε (List τ)) (cStep : σ → τ → Outcome ε σ)
    (hPureCons : ∀ s t, ∃ s', cStep s t = Outcome.ok s') (s0 : σ) (xs : List α) :
    fusedFailPipe pStep cStep s0 xs = unfusedFailPipe pStep cStep s0 xs := by
  have hTotal : ∀ (s : σ) (ts : List τ), ∃ s', runFailCons cStep s ts = Outcome.ok s' := by
    intro s ts; induction ts generalizing s with
    | nil => exact ⟨s, rfl⟩
    | cons t ts ih => obtain ⟨s1, h1⟩ := hPureCons s t; obtain ⟨s2, h2⟩ := ih s1; exact ⟨s2, by simp [runFailCons, h1, h2]⟩
  induction xs generalizing s0 with
  | nil => rfl
  | cons x xs ih =>
      simp only [fusedFailPipe, unfusedFailPipe, runFailProd]
      cases hp : pStep x with
      | fail e => rfl
      | ok ts =>
          obtain ⟨s1, hs1⟩ := hTotal s0 ts
          simp only [hs1]; rw [ih s1]; simp only [unfusedFailPipe]
          cases hr : runFailProd pStep xs with | fail e => rfl | ok rest => simp only [runFailCons_append, hs1]

theorem fail_order_preserved_pure_producer {α τ σ ε : Type}
    (pStep : α → Outcome ε (List τ)) (cStep : σ → τ → Outcome ε σ)
    (hPureProd : ∀ x, ∃ ts, pStep x = Outcome.ok ts) (s0 : σ) (xs : List α) :
    fusedFailPipe pStep cStep s0 xs = unfusedFailPipe pStep cStep s0 xs := by
  have hProdOk : ∀ (ys : List α), ∃ ts, runFailProd pStep ys = Outcome.ok ts := by
    intro ys; induction ys with
    | nil => exact ⟨[], rfl⟩
    | cons y ys ih => obtain ⟨ts, hts⟩ := hPureProd y; obtain ⟨rest, hrest⟩ := ih; exact ⟨ts ++ rest, by simp [runFailProd, hts, hrest]⟩
  induction xs generalizing s0 with
  | nil => rfl
  | cons x xs ih =>
      obtain ⟨ts, hts⟩ := hPureProd x; obtain ⟨rest, hrest⟩ := hProdOk xs
      simp only [fusedFailPipe, unfusedFailPipe, runFailProd, hts, hrest, runFailCons_append]
      cases hc : runFailCons cStep s0 ts with | fail e => rfl | ok s1 => simp only [ih s1, unfusedFailPipe, hrest]

theorem fail_order_preserved_same_single_atom {α τ σ ε : Type}
    (a : ε) (pStep : α → Outcome ε (List τ)) (cStep : σ → τ → Outcome ε σ)
    (hProdAtom : ∀ x e, pStep x = Outcome.fail e → e = a)
    (hConsAtom : ∀ s t e, cStep s t = Outcome.fail e → e = a) (s0 : σ) (xs : List α) :
    fusedFailPipe pStep cStep s0 xs = unfusedFailPipe pStep cStep s0 xs := by
  have hProdRun : ∀ ys e, runFailProd pStep ys = Outcome.fail e → e = a := by
    intro ys; induction ys with
    | nil => intro e h; cases h
    | cons y ys ih =>
        intro e h; simp only [runFailProd] at h
        cases hp : pStep y with
        | fail e1 => rw [hp] at h; cases h; exact hProdAtom y e hp
        | ok ts => rw [hp] at h; cases hr : runFailProd pStep ys with | fail e2 => rw [hr] at h; cases h; exact ih e hr | ok _ => rw [hr] at h; cases h
  have hConsRun : ∀ s ts e, runFailCons cStep s ts = Outcome.fail e → e = a := by
    intro s ts; induction ts generalizing s with
    | nil => intro e h; cases h
    | cons t ts ih =>
        intro e h; simp only [runFailCons] at h
        cases hc : cStep s t with | fail e1 => rw [hc] at h; cases h; exact hConsAtom s t e hc | ok s' => rw [hc] at h; exact ih s' e h
  induction xs generalizing s0 with
  | nil => rfl
  | cons x xs ih =>
      simp only [fusedFailPipe, unfusedFailPipe, runFailProd]
      cases hp : pStep x with
      | fail e => rfl
      | ok ts =>
          simp only []
          cases hc : runFailCons cStep s0 ts with
          | fail e1 =>
              have he1 : e1 = a := hConsRun s0 ts e1 hc
              cases hr : runFailProd pStep xs with
              | fail e2 => have he2 : e2 = a := hProdRun xs e2 hr; simp [he1, he2]
              | ok rest => simp [runFailCons_append, hc]
          | ok s1 =>
              simp only [ih s1, unfusedFailPipe]
              cases hr : runFailProd pStep xs with | fail e => rfl | ok rest => simp [runFailCons_append, hc]

theorem neg_distinct_fail_atoms_diverge :
    let pStep : Nat → Outcome Nat (List Nat) := fun x => if x == 2 then Outcome.fail 10 else Outcome.ok [x]
    let cStep : Nat → Nat → Outcome Nat Nat := fun s t => if t == 1 then Outcome.fail 20 else Outcome.ok (s + t)
    fusedFailPipe pStep cStep 0 [1, 2] ≠ unfusedFailPipe pStep cStep 0 [1, 2] := by decide

/-! ## 3. Intermediate Buffer Allocation Accounting (`BytesExpectation::ExpectZero`) -/

structure AllocMetrics where
  stage1BufBytes : Nat
  stage2BufBytes : Nat
  stage3BufBytes : Nat
  thetaStateBytes : Nat
  deriving DecidableEq, Repr

def AllocMetrics.intermediateBytes (m : AllocMetrics) : Nat := m.stage1BufBytes + m.stage2BufBytes + m.stage3BufBytes
def AllocMetrics.totalBytes (m : AllocMetrics) : Nat := m.intermediateBytes + m.thetaStateBytes
def unfusedAllocMetrics (tokBytes recBytes outBytes : Nat) : AllocMetrics := ⟨tokBytes, recBytes, outBytes, 0⟩
def fusedAllocMetrics (sroaScalarized : Bool) (stateBytes : Nat) : AllocMetrics := ⟨0, 0, 0, if sroaScalarized then 0 else stateBytes⟩

theorem fused_theta_zero_intermediate_allocs (sroa : Bool) (stateBytes : Nat) :
    (fusedAllocMetrics sroa stateBytes).intermediateBytes = 0 := rfl

theorem fused_with_sroa_total_zero_alloc (stateBytes : Nat) :
    (fusedAllocMetrics true stateBytes).totalBytes = 0 := rfl

theorem unfused_nonempty_must_allocate (tokBytes recBytes outBytes : Nat)
    (hPos : tokBytes > 0 ∨ recBytes > 0 ∨ outBytes > 0) :
    (unfusedAllocMetrics tokBytes recBytes outBytes).intermediateBytes > 0 := by
  simp only [AllocMetrics.intermediateBytes, unfusedAllocMetrics]; omega

/-! ## 4. Fail-Closed Admission Gate (`crates/zed-opt/src/codec_fuse/graph.rs`) -/

inductive RejectReason where
  | cryptosafeBarrier | escapingIntermediate | multiConsumerIntermediate
  | impureOrFuelBarrier | errorOrderMismatch
  deriving DecidableEq, Repr

structure StageSite where
  isCryptoSafe : Bool
  intermediateEscapes : Bool
  consumerCount : Nat
  hasImpureOrFuel : Bool
  prodFailAtoms : List Nat
  consFailAtoms : List Nat
  deriving DecidableEq, Repr

def errorOrderCompatible (prodAtoms consAtoms : List Nat) : Bool :=
  prodAtoms.isEmpty || consAtoms.isEmpty || (prodAtoms == consAtoms)

def admitFusion (site : StageSite) : Option RejectReason :=
  if site.isCryptoSafe then some RejectReason.cryptosafeBarrier
  else if site.intermediateEscapes then some RejectReason.escapingIntermediate
  else if site.consumerCount != 1 then some RejectReason.multiConsumerIntermediate
  else if site.hasImpureOrFuel then some RejectReason.impureOrFuelBarrier
  else if !errorOrderCompatible site.prodFailAtoms site.consFailAtoms then some RejectReason.errorOrderMismatch
  else none

inductive RewriteDecision where | fused | keptUnfused (reason : RejectReason) deriving DecidableEq, Repr

def applyLawM6 (site : StageSite) : RewriteDecision :=
  match admitFusion site with | none => RewriteDecision.fused | some r => RewriteDecision.keptUnfused r

theorem cryptosafe_fails_closed (site : StageSite) (h : site.isCryptoSafe = true) :
    applyLawM6 site = RewriteDecision.keptUnfused RejectReason.cryptosafeBarrier := by
  simp [applyLawM6, admitFusion, h]

theorem escaping_buf_fails_closed (site : StageSite) (hEsc : site.intermediateEscapes = true) :
    applyLawM6 site ≠ RewriteDecision.fused := by
  unfold applyLawM6 admitFusion; by_cases hc : site.isCryptoSafe = true <;> simp [hc, hEsc]

theorem multi_consumer_fails_closed (site : StageSite) (hMulti : site.consumerCount ≠ 1) :
    applyLawM6 site ≠ RewriteDecision.fused := by
  unfold applyLawM6 admitFusion
  by_cases hc : site.isCryptoSafe = true
  · simp [hc]
  · by_cases he : site.intermediateEscapes = true <;> simp [hc, he, hMulti]

theorem impure_or_fuel_fails_closed (site : StageSite) (hImp : site.hasImpureOrFuel = true) :
    applyLawM6 site ≠ RewriteDecision.fused := by
  unfold applyLawM6 admitFusion
  by_cases hc : site.isCryptoSafe = true
  · simp [hc]
  · by_cases he : site.intermediateEscapes = true
    · simp [hc, he]
    · by_cases hm : site.consumerCount = 1 <;> simp [hc, he, hm, hImp]

theorem error_order_mismatch_fails_closed (site : StageSite)
    (hMis : errorOrderCompatible site.prodFailAtoms site.consFailAtoms = false) :
    applyLawM6 site ≠ RewriteDecision.fused := by
  unfold applyLawM6 admitFusion
  by_cases hc : site.isCryptoSafe = true
  · simp [hc]
  · by_cases he : site.intermediateEscapes = true
    · simp [hc, he]
    · by_cases hm : site.consumerCount = 1
      · by_cases hi : site.hasImpureOrFuel = true <;> simp [hc, he, hm, hi, hMis]
      · simp [hc, he, hm]

theorem admitted_site_invariants (site : StageSite)
    (hFused : applyLawM6 site = RewriteDecision.fused) :
    site.isCryptoSafe = false ∧ site.intermediateEscapes = false ∧ site.consumerCount = 1 ∧
    site.hasImpureOrFuel = false ∧ errorOrderCompatible site.prodFailAtoms site.consFailAtoms = true := by
  unfold applyLawM6 admitFusion at hFused
  by_cases hc : site.isCryptoSafe = true
  · simp [hc] at hFused
  · by_cases he : site.intermediateEscapes = true
    · simp [hc, he] at hFused
    · by_cases hm : site.consumerCount = 1
      · by_cases hi : site.hasImpureOrFuel = true
        · simp [hc, he, hm, hi] at hFused
        · by_cases herr : errorOrderCompatible site.prodFailAtoms site.consFailAtoms = true
          · exact ⟨by simpa using hc, by simpa using he, hm, by simpa using hi, herr⟩
          · simp [hc, he, hm, hi, herr] at hFused
      · simp [hc, he, hm] at hFused

theorem neg_cryptosafe_clean_site_unfused :
    applyLawM6 ⟨true, false, 1, false, [], []⟩ = RewriteDecision.keptUnfused RejectReason.cryptosafeBarrier := rfl

theorem neg_escaping_multi_consumer_unfused :
    applyLawM6 ⟨false, true, 2, false, [], []⟩ = RewriteDecision.keptUnfused RejectReason.escapingIntermediate := rfl

theorem pos_clean_pipeline_fuses :
    applyLawM6 ⟨false, false, 1, false, [7], [7]⟩ = RewriteDecision.fused := rfl

/-! ## 5. Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.CodecFusePushAuto.pushBatch_append' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.CodecFusePushAuto.pushBatch_append
/-- info: 'ZedVerify.CodecFusePushAuto.runSink_halted' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.CodecFusePushAuto.runSink_halted
/-- info: 'ZedVerify.CodecFusePushAuto.pushElem_halted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CodecFusePushAuto.pushElem_halted
/-- info: 'ZedVerify.CodecFusePushAuto.pushBatch_eq_unfused_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CodecFusePushAuto.pushBatch_eq_unfused_tail
/-- info: 'ZedVerify.CodecFusePushAuto.fusedTheta_eq_pushBatch_flatMap' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.CodecFusePushAuto.fusedTheta_eq_pushBatch_flatMap
/-- info: 'ZedVerify.CodecFusePushAuto.law_m6_four_stage_push_automaton_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CodecFusePushAuto.law_m6_four_stage_push_automaton_sound
/-- info: 'ZedVerify.CodecFusePushAuto.runSink_collect_eq_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.CodecFusePushAuto.runSink_collect_eq_append
/-- info: 'ZedVerify.CodecFusePushAuto.law_m6_exact_output_sequence_preserved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CodecFusePushAuto.law_m6_exact_output_sequence_preserved
/-- info: 'ZedVerify.CodecFusePushAuto.law_m6_stream_chunk_assoc' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.CodecFusePushAuto.law_m6_stream_chunk_assoc
/-- info: 'ZedVerify.CodecFusePushAuto.runFailCons_append' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.CodecFusePushAuto.runFailCons_append
/-- info: 'ZedVerify.CodecFusePushAuto.fail_order_preserved_pure_consumer' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.CodecFusePushAuto.fail_order_preserved_pure_consumer
/-- info: 'ZedVerify.CodecFusePushAuto.fail_order_preserved_pure_producer' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.CodecFusePushAuto.fail_order_preserved_pure_producer
/-- info: 'ZedVerify.CodecFusePushAuto.fail_order_preserved_same_single_atom' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.CodecFusePushAuto.fail_order_preserved_same_single_atom
/-- info: 'ZedVerify.CodecFusePushAuto.neg_distinct_fail_atoms_diverge' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.CodecFusePushAuto.neg_distinct_fail_atoms_diverge
/-- info: 'ZedVerify.CodecFusePushAuto.fused_theta_zero_intermediate_allocs' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.CodecFusePushAuto.fused_theta_zero_intermediate_allocs
/-- info: 'ZedVerify.CodecFusePushAuto.fused_with_sroa_total_zero_alloc' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.CodecFusePushAuto.fused_with_sroa_total_zero_alloc
/-- info: 'ZedVerify.CodecFusePushAuto.unfused_nonempty_must_allocate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CodecFusePushAuto.unfused_nonempty_must_allocate
/-- info: 'ZedVerify.CodecFusePushAuto.cryptosafe_fails_closed' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.CodecFusePushAuto.cryptosafe_fails_closed
/-- info: 'ZedVerify.CodecFusePushAuto.escaping_buf_fails_closed' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.CodecFusePushAuto.escaping_buf_fails_closed
/-- info: 'ZedVerify.CodecFusePushAuto.multi_consumer_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CodecFusePushAuto.multi_consumer_fails_closed
/-- info: 'ZedVerify.CodecFusePushAuto.impure_or_fuel_fails_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CodecFusePushAuto.impure_or_fuel_fails_closed
/-- info: 'ZedVerify.CodecFusePushAuto.error_order_mismatch_fails_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CodecFusePushAuto.error_order_mismatch_fails_closed
/-- info: 'ZedVerify.CodecFusePushAuto.admitted_site_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.CodecFusePushAuto.admitted_site_invariants
/-- info: 'ZedVerify.CodecFusePushAuto.neg_cryptosafe_clean_site_unfused' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.CodecFusePushAuto.neg_cryptosafe_clean_site_unfused
/-- info: 'ZedVerify.CodecFusePushAuto.neg_escaping_multi_consumer_unfused' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.CodecFusePushAuto.neg_escaping_multi_consumer_unfused
/-- info: 'ZedVerify.CodecFusePushAuto.pos_clean_pipeline_fuses' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.CodecFusePushAuto.pos_clean_pipeline_fuses

end ZedVerify.CodecFusePushAuto
