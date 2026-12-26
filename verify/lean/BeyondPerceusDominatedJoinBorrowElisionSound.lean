/-
  Beyond-Perceus Wave 68 — Zero-Trust Lean 4.36.0 Formal Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/BeyondPerceusDominatedJoinBorrowElisionSound.lean

  Formalizes Region-Dominated Borrow Elision (Card == K > 1):
  When all K > 1 consumers of an immutable, uniquely owned value are dominated
  by its allocation and post-dominated by a single enclosing join J (no escape
  past J), eliding all 2K consumer dup/drop RC operations and emitting a single
  unconditional free after J preserves exact memory safety:
    - Exact observable read-trace bisimulation for arbitrary valid interleavings
      (including sequential and fork-join fan-out/fan-in consumer schedules),
    - Zero use-after-free (UAF) and zero double-free faults,
    - Exact deallocation (zero memory leak; live count returns to 0 after J),
    - Exact 2K RC operation savings (`perceusRcOps = 2 * K`, `elidedRcOps = 0`)
      and exactly 1 unconditional free emitted after J,
    - Multi-object heap framing (disjoint objects remain untouched),
    - Fail-closed negative-control theorems (CE1–CE5) for dropped preconditions.

  Verify standalone with:
    lean --trust=0 -DwarningAsError=true verify/lean/BeyondPerceusDominatedJoinBorrowElisionSound.lean
-/

namespace ZedVerify.BeyondPerceusDominatedJoinBorrowElisionSound

/-! ## Section 1: Core Heap, Cell & Read-Outcome Model -/

abbrev ObjId := Nat
abbrev Val := Nat
abbrev BlockId := Nat

/-- Observable outcome of reading a heap cell (explicitly tracks UAF). -/
inductive ReadOutcome where | ok (v : Val) | uaf deriving DecidableEq, Repr

/-- Per-object heap cell modeling immutable payload, Perceus RC, and liveness. -/
structure HeapCell where
  val : Val
  rc : Nat
  live : Bool
  freed : Bool
  deriving DecidableEq, Repr

abbrev Heap := ObjId → Option HeapCell
def emptyHeap : Heap := fun _ => none
def setCell (h : Heap) (id : ObjId) (c : Option HeapCell) : Heap :=
  fun k => if k == id then c else h k

theorem setCell_eq (h : Heap) (id : ObjId) (c : Option HeapCell) :
    setCell h id c id = c := by simp [setCell]

theorem setCell_ne (h : Heap) (id k : ObjId) (c : Option HeapCell) (hne : k ≠ id) :
    setCell h id c k = h k := by
  have hbeq : (k == id) = false := beq_false_of_ne hne
  simp [setCell, hbeq]

/-! ## Section 2: Region IR, Balance Invariant & Static Eligibility Gate -/

/-- Pre-join operations executed by consumers on a shared immutable value. -/
inductive PreJoinOp where | dup | read | drop deriving DecidableEq, Repr
/-- Count occurrences of a specific `PreJoinOp` in a pre-join trace. -/
def countOp (t : PreJoinOp) : List PreJoinOp → Nat
  | [] => 0 | op :: rest => countOp t rest + if op == t then 1 else 0
/-- Borrow-elision transform: strips all consumer `dup`/`drop`, preserving reads. -/
def elidePreJoin : List PreJoinOp → List PreJoinOp
  | [] => []
  | .dup :: rest => elidePreJoin rest
  | .drop :: rest => elidePreJoin rest
  | .read :: rest => .read :: elidePreJoin rest

/-- Running borrow-balance invariant: starting with `b` active consumer handles,
    no prefix underflows and all borrows close (`b = 0`) at the enclosing join. -/
inductive BalancedFrom : Nat → List PreJoinOp → Prop where
  | nil : BalancedFrom 0 []
  | dup  {b : Nat} {rest : List PreJoinOp} : BalancedFrom (b + 1) rest → BalancedFrom b (.dup :: rest)
  | read {b : Nat} {rest : List PreJoinOp} : BalancedFrom b rest → BalancedFrom b (.read :: rest)
  | drop {b : Nat} {rest : List PreJoinOp} : BalancedFrom b rest → BalancedFrom (b + 1) (.drop :: rest)

/-- Static CFG region descriptor for Region-Dominated Borrow Elision. -/
structure RegionCfg where
  allocBlock        : BlockId
  joinBlock         : BlockId
  consumers         : List BlockId
  immutable         : Bool
  ownerUniqueEntry  : Bool
  allocDominates    : BlockId → Bool
  joinPostDominates : BlockId → Bool
  escapesAfterJoin  : Bool

/-- Executable static eligibility gate enforcing `Card == K > 1`, immutability,
    unique entry ownership, alloc dominance, single enclosing join post-dominance,
    and no escape past the join. -/
def isElisionEligible (cfg : RegionCfg) : Bool :=
  cfg.consumers.length > 1 && cfg.immutable && cfg.ownerUniqueEntry && !cfg.escapesAfterJoin &&
  cfg.consumers.all (fun b => cfg.allocDominates b && cfg.joinPostDominates b)
/-- Canonical sequential schedule for `K` consumers: `K` rounds of `[dup, read, drop]`. -/
def seqConsumers : Nat → List PreJoinOp
  | 0 => [] | k + 1 => .dup :: .read :: .drop :: seqConsumers k
/-- Canonical fork-join schedule for `K` consumers: `K` dups, `K` reads, `K` drops. -/
def forkJoinConsumers (k : Nat) : List PreJoinOp :=
  List.replicate k .dup ++ List.replicate k .read ++ List.replicate k .drop

/-! ## Section 3: Baseline Perceus & Elided Borrow Operational Semantics -/

structure ExecState where
  heap : Heap
  liveObjects : Nat
  regionDupOps : Nat
  regionDropOps : Nat
  uncondFreeOps : Nat
  uafCount : Nat
  doubleFreeCount : Nat
  reads : List ReadOutcome

def allocFresh (h : Heap) (live : Nat) (id : ObjId) (v : Val) : ExecState :=
  { heap := setCell h id (some { val := v, rc := 1, live := true, freed := false })
  , liveObjects := live + 1, regionDupOps := 0, regionDropOps := 0
  , uncondFreeOps := 0, uafCount := 0, doubleFreeCount := 0, reads := [] }

/-- Perceus `rc_dup` step on `id`. -/
def stepDup (st : ExecState) (id : ObjId) : ExecState :=
  match st.heap id with
  | some c =>
      if c.live && !c.freed && c.rc > 0 then
        { st with heap := setCell st.heap id (some { c with rc := c.rc + 1 })
                  regionDupOps := st.regionDupOps + 1 }
      else { st with uafCount := st.uafCount + 1, regionDupOps := st.regionDupOps + 1 }
  | none => { st with uafCount := st.uafCount + 1, regionDupOps := st.regionDupOps + 1 }
/-- Immutable read step on `id` (shared by Baseline Perceus and Elided semantics). -/
def stepRead (st : ExecState) (id : ObjId) : ExecState :=
  match st.heap id with
  | some c =>
      if c.live && !c.freed then { st with reads := st.reads ++ [.ok c.val] }
      else { st with uafCount := st.uafCount + 1, reads := st.reads ++ [.uaf] }
  | none => { st with uafCount := st.uafCount + 1, reads := st.reads ++ [.uaf] }
/-- Perceus `rc_drop` step (tracks `regionDropOps` when `inRegion = true`). -/
def stepRcDrop (inRegion : Bool) (st : ExecState) (id : ObjId) : ExecState :=
  let d := if inRegion then st.regionDropOps + 1 else st.regionDropOps
  match st.heap id with
  | some c =>
      if c.live && !c.freed && c.rc > 0 then
        if c.rc == 1 then
          { st with heap := setCell st.heap id (some { c with rc := 0, live := false, freed := true })
                    liveObjects := st.liveObjects - 1, regionDropOps := d }
        else { st with heap := setCell st.heap id (some { c with rc := c.rc - 1 }), regionDropOps := d }
      else { st with doubleFreeCount := st.doubleFreeCount + 1, regionDropOps := d }
  | none => { st with doubleFreeCount := st.doubleFreeCount + 1, regionDropOps := d }
/-- Single unconditional free emitted after the enclosing join `J` under elision. -/
def stepUncondFreeAfterJoin (st : ExecState) (id : ObjId) : ExecState :=
  match st.heap id with
  | some c =>
      if c.live && !c.freed then
        { st with heap := setCell st.heap id (some { c with rc := 0, live := false, freed := true })
                  liveObjects := st.liveObjects - 1, uncondFreeOps := st.uncondFreeOps + 1 }
      else { st with doubleFreeCount := st.doubleFreeCount + 1, uncondFreeOps := st.uncondFreeOps + 1 }
  | none => { st with doubleFreeCount := st.doubleFreeCount + 1, uncondFreeOps := st.uncondFreeOps + 1 }

def stepPerceusOp (id : ObjId) (st : ExecState) : PreJoinOp → ExecState
  | .dup  => stepDup st id
  | .read => stepRead st id
  | .drop => stepRcDrop true st id
def runPreJoinPerceus (id : ObjId) (st : ExecState) : List PreJoinOp → ExecState
  | [] => st | op :: rest => runPreJoinPerceus id (stepPerceusOp id st op) rest
def runPreJoinElided (id : ObjId) (st : ExecState) (ops : List PreJoinOp) : ExecState :=
  runPreJoinPerceus id st (elidePreJoin ops)

/-- Full Baseline Perceus execution: pre-join consumer trace + owner drop after join. -/
def execRegionPerceus (h : Heap) (live : Nat) (id : ObjId) (v : Val)
    (ops : List PreJoinOp) : ExecState :=
  stepRcDrop false (runPreJoinPerceus id (allocFresh h live id v) ops) id

/-- Full Elided Borrow execution: elided pre-join trace + single unconditional free after join. -/
def execRegionElided (h : Heap) (live : Nat) (id : ObjId) (v : Val)
    (ops : List PreJoinOp) : ExecState :=
  stepUncondFreeAfterJoin (runPreJoinElided id (allocFresh h live id v) ops) id

/-! ## Section 4: Balance Algebra & Pre-Join Induction Invariants -/

theorem balanced_counts {b : Nat} {ops : List PreJoinOp} (hbal : BalancedFrom b ops) :
    countOp .drop ops = b + countOp .dup ops := by
  induction hbal with
  | nil => rfl
  | dup _ ih => simp [countOp]; omega
  | read _ ih => simp [countOp]; exact ih
  | drop _ ih => simp [countOp]; omega

theorem balanced0_dups_eq_drops {ops : List PreJoinOp} (hbal : BalancedFrom 0 ops) :
    countOp .drop ops = countOp .dup ops := by
  have h := balanced_counts hbal; omega

/-- Pre-join invariant for Baseline Perceus over arbitrary balanced interleavings. -/
theorem perceus_prejoin_invariant {b : Nat} {ops : List PreJoinOp}
    (hbal : BalancedFrom b ops) :
    ∀ (id : ObjId) (v : Val) (st : ExecState),
      st.heap id = some { val := v, rc := b + 1, live := true, freed := false } →
      let st' := runPreJoinPerceus id st ops
      st'.heap id = some { val := v, rc := 1, live := true, freed := false } ∧
      st'.liveObjects = st.liveObjects ∧
      st'.regionDupOps = st.regionDupOps + countOp .dup ops ∧
      st'.regionDropOps = st.regionDropOps + countOp .drop ops ∧
      st'.uncondFreeOps = st.uncondFreeOps ∧
      st'.uafCount = st.uafCount ∧
      st'.doubleFreeCount = st.doubleFreeCount ∧
      st'.reads = st.reads ++ List.replicate (countOp .read ops) (.ok v) ∧
      (∀ k, k ≠ id → st'.heap k = st.heap k) := by
  induction hbal with
  | nil =>
      intro id v st hcell
      simp [runPreJoinPerceus, countOp, hcell]
  | @dup b rest _ ih =>
      intro id v st hcell
      have hstep : stepPerceusOp id st .dup =
          { st with heap := setCell st.heap id (some { val := v, rc := b + 2, live := true, freed := false })
                    regionDupOps := st.regionDupOps + 1 } := by
        simp [stepPerceusOp, stepDup, hcell]
      have hcell' : (stepPerceusOp id st .dup).heap id =
          some { val := v, rc := (b + 1) + 1, live := true, freed := false } := by
        rw [hstep]; simp [setCell_eq]
      rcases ih id v (stepPerceusOp id st .dup) hcell' with
        ⟨hc, hl, hdu, hdr, huf, huaf, hdf, hr, hframe⟩
      simp only [runPreJoinPerceus, countOp]
      refine ⟨hc, by rw [hl, hstep], by rw [hdu, hstep]; dsimp; omega,
        by rw [hdr, hstep]; simp, by rw [huf, hstep], by rw [huaf, hstep],
        by rw [hdf, hstep], by rw [hr, hstep]; simp, ?_⟩
      intro k hne; rw [hframe k hne, hstep]; dsimp; exact setCell_ne st.heap id k _ hne
  | @read b rest _ ih =>
      intro id v st hcell
      have hstep : stepPerceusOp id st .read = { st with reads := st.reads ++ [.ok v] } := by
        simp [stepPerceusOp, stepRead, hcell]
      have hcell' : (stepPerceusOp id st .read).heap id =
          some { val := v, rc := b + 1, live := true, freed := false } := by
        rw [hstep]; exact hcell
      rcases ih id v (stepPerceusOp id st .read) hcell' with
        ⟨hc, hl, hdu, hdr, huf, huaf, hdf, hr, hframe⟩
      simp only [runPreJoinPerceus, countOp]
      refine ⟨hc, by rw [hl, hstep], by rw [hdu, hstep]; simp, by rw [hdr, hstep]; simp,
        by rw [huf, hstep], by rw [huaf, hstep], by rw [hdf, hstep], ?_, ?_⟩
      · rw [hr, hstep]; dsimp; rw [List.append_assoc]; simp [List.replicate_succ]
      · intro k hne; rw [hframe k hne, hstep]
  | @drop b rest _ ih =>
      intro id v st hcell
      have hne1 : ((b + 1 + 1 == 1) : Bool) = false := by cases b <;> rfl
      have hstep : stepPerceusOp id st .drop =
          { st with heap := setCell st.heap id (some { val := v, rc := b + 1, live := true, freed := false })
                    regionDropOps := st.regionDropOps + 1 } := by
        simp [stepPerceusOp, stepRcDrop, hcell, hne1]
      have hcell' : (stepPerceusOp id st .drop).heap id =
          some { val := v, rc := b + 1, live := true, freed := false } := by
        rw [hstep]; simp [setCell_eq]
      rcases ih id v (stepPerceusOp id st .drop) hcell' with
        ⟨hc, hl, hdu, hdr, huf, huaf, hdf, hr, hframe⟩
      simp only [runPreJoinPerceus, countOp]
      refine ⟨hc, by rw [hl, hstep], by rw [hdu, hstep]; simp, by rw [hdr, hstep]; dsimp; omega,
        by rw [huf, hstep], by rw [huaf, hstep], by rw [hdf, hstep], by rw [hr, hstep]; simp, ?_⟩
      intro k hne; rw [hframe k hne, hstep]; dsimp; exact setCell_ne st.heap id k _ hne

/-- Pre-join invariant for Elided Borrow execution: zero dup/drop ops, heap unchanged,
    exact `countOp .read ops` valid `.ok v` reads with zero faults. -/
theorem elided_prejoin_invariant (ops : List PreJoinOp) :
    ∀ (id : ObjId) (v : Val) (st : ExecState),
      st.heap id = some { val := v, rc := 1, live := true, freed := false } →
      let st' := runPreJoinElided id st ops
      st'.heap = st.heap ∧
      st'.liveObjects = st.liveObjects ∧
      st'.regionDupOps = st.regionDupOps ∧
      st'.regionDropOps = st.regionDropOps ∧
      st'.uncondFreeOps = st.uncondFreeOps ∧
      st'.uafCount = st.uafCount ∧
      st'.doubleFreeCount = st.doubleFreeCount ∧
      st'.reads = st.reads ++ List.replicate (countOp .read ops) (.ok v) := by
  induction ops with
  | nil => intro id v st _; simp [runPreJoinElided, elidePreJoin, runPreJoinPerceus, countOp]
  | cons op rest ih =>
      intro id v st hcell
      cases op with
      | dup => simpa [runPreJoinElided, elidePreJoin, countOp] using ih id v st hcell
      | drop => simpa [runPreJoinElided, elidePreJoin, countOp] using ih id v st hcell
      | read =>
          have hstep : stepPerceusOp id st .read = { st with reads := st.reads ++ [.ok v] } := by
            simp [stepPerceusOp, stepRead, hcell]
          have hcell' : (stepPerceusOp id st .read).heap id =
              some { val := v, rc := 1, live := true, freed := false } := by
            rw [hstep]; exact hcell
          rcases ih id v (stepPerceusOp id st .read) hcell' with
            ⟨hh, hl, hdu, hdr, huf, huaf, hdf, hr⟩
          simp only [runPreJoinElided, elidePreJoin, runPreJoinPerceus, countOp] at *
          refine ⟨by rw [hh, hstep], by rw [hl, hstep], by rw [hdu, hstep], by rw [hdr, hstep],
            by rw [huf, hstep], by rw [huaf, hstep], by rw [hdf, hstep], ?_⟩
          rw [hr, hstep]; dsimp; rw [List.append_assoc]; simp [List.replicate_succ]

/-! ## Section 5: Master Soundness, 2K Savings, Canonical Schedules & Framing -/

/-- Master Soundness Theorem for Region-Dominated Borrow Elision (`Card == K > 1`):
    Eliding all `2 * K` dup/drop ops and emitting 1 unconditional free after the
    enclosing join preserves exact read-trace bisimulation, zero UAF, zero double-free,
    exact deallocation (`liveObjects = live`), and multi-object heap framing. -/
theorem region_dominated_borrow_elision_sound
    (cfg : RegionCfg) (hElig : isElisionEligible cfg = true)
    (h : Heap) (live : Nat) (id : ObjId) (v : Val)
    (ops : List PreJoinOp) (hbal : BalancedFrom 0 ops)
    (hCard : countOp .dup ops = cfg.consumers.length) :
    let K := cfg.consumers.length
    let p := execRegionPerceus h live id v ops
    let e := execRegionElided h live id v ops
    K > 1 ∧ e.reads = p.reads ∧
    p.uafCount = 0 ∧ e.uafCount = 0 ∧
    p.doubleFreeCount = 0 ∧ e.doubleFreeCount = 0 ∧
    p.liveObjects = live ∧ e.liveObjects = live ∧
    p.heap id = some { val := v, rc := 0, live := false, freed := true } ∧
    e.heap id = some { val := v, rc := 0, live := false, freed := true } ∧
    p.regionDupOps + p.regionDropOps = 2 * K ∧
    e.regionDupOps + e.regionDropOps = 0 ∧
    e.uncondFreeOps = 1 ∧
    (∀ k, k ≠ id → e.heap k = h k ∧ p.heap k = h k) := by
  have hKgt1 : cfg.consumers.length > 1 := by
    simp [isElisionEligible, Bool.and_eq_true] at hElig; exact hElig.1.1.1.1
  have hDropsEq : countOp .drop ops = cfg.consumers.length := by
    rw [balanced0_dups_eq_drops hbal, hCard]
  have hInitCell : (allocFresh h live id v).heap id =
      some { val := v, rc := 1, live := true, freed := false } := by
    simp [allocFresh, setCell_eq]
  rcases perceus_prejoin_invariant hbal id v (allocFresh h live id v) hInitCell with
    ⟨hpCell, hpLive, hpDup, hpDrop, _, hpUaf, hpDF, hpReads, hpFrame⟩
  rcases elided_prejoin_invariant ops id v (allocFresh h live id v) hInitCell with
    ⟨heHeap, heLive, heDup, heDrop, heUF, heUaf, heDF, heReads⟩
  have heCell : (runPreJoinElided id (allocFresh h live id v) ops).heap id =
      some { val := v, rc := 1, live := true, freed := false } := by
    rw [heHeap]; exact hInitCell
  have hgt : decide (1 > 0) = true := rfl
  dsimp only [execRegionPerceus, execRegionElided]
  simp only [stepRcDrop, stepUncondFreeAfterJoin, hpCell, heCell, hgt,
             Bool.and_true, Bool.not_false, beq_self_eq_true, ite_true,
             Bool.false_eq_true, ite_false]
  refine ⟨hKgt1, by simp [hpReads, heReads], by rw [hpUaf]; rfl, by rw [heUaf]; rfl,
    by rw [hpDF]; rfl, by rw [heDF]; rfl, by rw [hpLive]; simp [allocFresh],
    by rw [heLive]; simp [allocFresh], by simp [setCell_eq], by simp [setCell_eq],
    by rw [hpDup, hpDrop, hCard, hDropsEq]; simp [allocFresh]; omega,
    by rw [heDup, heDrop]; rfl, by rw [heUF]; rfl, ?_⟩
  intro k hne
  exact ⟨by rw [setCell_ne _ id k _ hne, heHeap]; simp [allocFresh, setCell_ne _ id k _ hne],
         by rw [setCell_ne _ id k _ hne, hpFrame k hne]; simp [allocFresh, setCell_ne _ id k _ hne]⟩
/-- Canonical sequential schedule (`seqConsumers K`) is balanced with `K` dups. -/
theorem seqConsumers_balanced (k : Nat) :
    BalancedFrom 0 (seqConsumers k) ∧ countOp .dup (seqConsumers k) = k := by
  induction k with
  | zero => exact ⟨.nil, rfl⟩
  | succ n ih => exact ⟨.dup (.read (.drop ih.1)), by simp [seqConsumers, countOp, ih.2]⟩

private theorem balanced_rep_drops (k : Nat) : BalancedFrom k (List.replicate k .drop) := by
  induction k with | zero => exact .nil | succ n ih => exact .drop ih
private theorem balanced_rep_reads (b m : Nat) {rest : List PreJoinOp}
    (h : BalancedFrom b rest) : BalancedFrom b (List.replicate m .read ++ rest) := by
  induction m with | zero => exact h | succ n ih => exact .read ih
private theorem balanced_rep_dups (b m : Nat) {rest : List PreJoinOp}
    (h : BalancedFrom (b + m) rest) : BalancedFrom b (List.replicate m .dup ++ rest) := by
  induction m generalizing b with
  | zero => simpa using h
  | succ n ih =>
      apply BalancedFrom.dup; apply ih (b + 1)
      have hEq : b + 1 + n = b + (n + 1) := by omega
      rw [hEq]; exact h
private theorem countOp_append (t : PreJoinOp) (xs ys : List PreJoinOp) :
    countOp t (xs ++ ys) = countOp t xs + countOp t ys := by
  induction xs with | nil => simp [countOp] | cons x rest ih => simp [countOp, ih]; omega
private theorem countOp_replicate (t op : PreJoinOp) (k : Nat) :
    countOp t (List.replicate k op) = if op == t then k else 0 := by
  induction k with
  | zero => simp [List.replicate, countOp]
  | succ n ih => simp [List.replicate, countOp, ih]; split <;> omega
/-- Canonical fork-join schedule (`forkJoinConsumers K`) is balanced with `K` dups. -/
theorem forkJoinConsumers_balanced (k : Nat) :
    BalancedFrom 0 (forkJoinConsumers k) ∧ countOp .dup (forkJoinConsumers k) = k := by
  constructor
  · unfold forkJoinConsumers; rw [List.append_assoc]
    apply balanced_rep_dups 0 k; rw [Nat.zero_add]
    apply balanced_rep_reads k k; exact balanced_rep_drops k
  · unfold forkJoinConsumers; simp [countOp_append, countOp_replicate]

/-! ## Section 6: Fail-Closed Negative-Control Theorems & Executable Checks -/

private def mkTestCfg (b0 j : BlockId) (cs : List BlockId) (imm esc : Bool) : RegionCfg :=
  { allocBlock := b0, joinBlock := j, consumers := cs, immutable := imm,
    ownerUniqueEntry := true, allocDominates := fun _ => true,
    joinPostDominates := fun _ => true, escapesAfterJoin := esc }

/-- CE1 (Escape Past Join → UAF): an escaping consumer reading after `J`'s
    unconditional free suffers UAF under elision, while Perceus stays safe. -/
theorem neg_escape_past_join_uaf (v : Val) :
    let id : ObjId := 0
    let eEscape := stepRead (execRegionElided emptyHeap 0 id v (seqConsumers 2)) id
    let pPre := runPreJoinPerceus id (allocFresh emptyHeap 0 id v) (seqConsumers 2 ++ [.dup])
    let pEscape := stepRcDrop true (stepRead (stepRcDrop false pPre id) id) id
    eEscape.uafCount = 1 ∧ eEscape.reads = [.ok v, .ok v, .uaf] ∧
    pEscape.uafCount = 0 ∧ pEscape.reads = [.ok v, .ok v, .ok v] := by
  simp [execRegionElided, runPreJoinElided, elidePreJoin, runPreJoinPerceus, seqConsumers,
        stepPerceusOp, stepDup, stepRead, stepRcDrop, stepUncondFreeAfterJoin, allocFresh, setCell]

/-- CE2 (Multiple Unjoined Exits → Double-Free): emitting unconditional free twice
    without a single enclosing join causes a concrete double-free. -/
theorem neg_double_free_without_single_join (v : Val) :
    let id : ObjId := 0
    let e2 := stepUncondFreeAfterJoin (execRegionElided emptyHeap 0 id v (seqConsumers 2)) id
    e2.doubleFreeCount = 1 := by
  simp [execRegionElided, runPreJoinElided, elidePreJoin, runPreJoinPerceus, seqConsumers,
        stepPerceusOp, stepRead, stepUncondFreeAfterJoin, allocFresh, setCell]

/-- CE3 (Premature Free Before Join → UAF): freeing before the last consumer
    completes causes an immediate UAF on that consumer's read. -/
theorem neg_premature_free_before_join_uaf (v : Val) :
    let id : ObjId := 0
    let s1 := runPreJoinElided id (allocFresh emptyHeap 0 id v) [.dup, .read, .drop]
    let sLate := stepRead (stepUncondFreeAfterJoin s1 id) id
    sLate.uafCount = 1 ∧ sLate.reads = [.ok v, .uaf] := by
  simp [runPreJoinElided, elidePreJoin, runPreJoinPerceus, stepPerceusOp,
        stepRead, stepUncondFreeAfterJoin, allocFresh, setCell]

/-- CE4 (Card ≤ 1 Gate Rejection): `Card == 0` and `Card == 1` are rejected. -/
theorem neg_card_le_one_rejected (b0 b1 j : BlockId) :
    isElisionEligible (mkTestCfg b0 j [] true false) = false ∧
    isElisionEligible (mkTestCfg b0 j [b1] true false) = false := by
  simp [isElisionEligible, mkTestCfg]

/-- CE5 (Mutability / Escape Gate Rejection): mutable or escaping regions are rejected. -/
theorem neg_mutable_or_escape_rejected (b0 b1 b2 j : BlockId) :
    isElisionEligible (mkTestCfg b0 j [b1, b2] false false) = false ∧
    isElisionEligible (mkTestCfg b0 j [b1, b2] true true) = false := by
  simp [isElisionEligible, mkTestCfg]

/-- Executable verification for `K = 4` (sequential and fork-join): exact 8 elided
    dup/drop ops, 1 unconditional free, 0 faults, identical read traces. -/
theorem exec_smoke_k4 :
    let pSeq := execRegionPerceus emptyHeap 0 7 42 (seqConsumers 4)
    let eSeq := execRegionElided emptyHeap 0 7 42 (seqConsumers 4)
    let pFJ  := execRegionPerceus emptyHeap 0 7 42 (forkJoinConsumers 4)
    let eFJ  := execRegionElided emptyHeap 0 7 42 (forkJoinConsumers 4)
    pSeq.regionDupOps + pSeq.regionDropOps = 8 ∧ eSeq.regionDupOps + eSeq.regionDropOps = 0 ∧
    eSeq.uncondFreeOps = 1 ∧ eSeq.reads = pSeq.reads ∧
    pFJ.regionDupOps + pFJ.regionDropOps = 8 ∧ eFJ.regionDupOps + eFJ.regionDropOps = 0 ∧
    eFJ.uncondFreeOps = 1 ∧ eFJ.reads = pFJ.reads := by
  decide

end ZedVerify.BeyondPerceusDominatedJoinBorrowElisionSound
