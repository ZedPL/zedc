/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof (Audit #21 F-04):
  SDF AXI-Stream Skid Buffer Handshake Stability, Exact FIFO Token Conservation,
  and II = 1 Continuous Throughput

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/HdlAxiStreamSkidSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `Lean.ofReduceBool`) proving:

    Part 1 — Hardware Model of the 1-Entry SDF AXI-Stream Skid Buffer
      - State: primary output register (`out_valid`, `out_data`) + 1-entry skid
        register (`skid_valid`, `skid_data`)
      - Combinational registered handshake: `in_ready = !skid_valid` (breaks
        `out_ready -> in_ready` combinational timing paths; `out_valid`/`out_data`
        are registered and independent of `in_valid`/`in_data`)
      - Well-formedness invariant `WF`: `skid_valid = true -> out_valid = true`
      - Proves `reset` satisfies `WF`, `step` unconditionally restores/preserves `WF`
        (self-stabilizing), and multi-cycle traces preserve `WF`

    Part 2 — AMBA 4 AXI4-Stream Handshake Stability (§2.2.1)
      - Single-cycle stability:
          `out_valid && !out_ready -> next(out_valid) && next(out_data) == out_data`
      - Multi-cycle stall stability across arbitrary `k`-cycle backpressure bursts
      - Zero-bubble 1-cycle backpressure absorption into the skid register when
        `out_valid = true`, `skid_valid = false`, `out_ready = false`

    Part 3 — Exact FIFO Token Conservation & Refinement
      - Abstraction `toQueue : SkidState α -> List α` with bounded occupancy `≤ 2`
      - Exact single-cycle FIFO refinement equation:
          `popped s inp ++ (s.step inp).toQueue = s.toQueue ++ pushed s inp`
      - Master multi-cycle FIFO conservation theorem over arbitrary input/ready traces:
          `emittedOutputs s trace ++ (runTrace s trace).toQueue = s.toQueue ++ acceptedInputs s trace`
      - Exact FIFO order (every emitted stream is an exact prefix of accepted inputs),
        zero dropped tokens (exact count conservation), zero duplicated tokens
        (exact per-value multiplicity & `Nodup` preservation), and complete 2-cycle drain

    Part 4 — Continuous Throughput (`II = 1`) When `out_ready = true`
      - Single-cycle steady-state `II = 1` simultaneous accept + emit
      - Multi-cycle `II = 1` theorem: back-to-back stream `xs` with `out_ready = true`
        accepts 1 token per cycle on all `xs.length` cycles (0 bubbles, 0 stalls) and
        emits `xs` verbatim with exact 1-cycle latency
      - Immediate 1-cycle recovery from full-skid backpressure back to `in_ready = true`
        as soon as `out_ready = true`

    Part 5 — Explicit Fail-Closed Negative Controls for Audit #21 F-04
      - Counterexample 1: Buggy `out_valid <= WILL_FIRE` (Audit #21 F-04) violates
        AXI-Stream stability and drops valid tokens when `out_ready = false`
      - Counterexample 2: Buggy depth-1 FIFO without simultaneous-drain credit
        (Audit #21 F-04) stalls to `II = 2` (50% throughput) even when `out_ready = true`
      - Counterexample 3: Missing `in_ready` backpressure (Audit #21 F-04) overwrites
        buffered tokens and breaks token conservation

    Part 6 — Executable Trace Witnesses & `#guard_msgs in #print axioms`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/HdlAxiStreamSkidSound.lean
-/

namespace ZedVerify.HdlAxiStreamSkidSound

/-! ============================================================================
    Part 1: Concrete Hardware Model of the 1-Entry SDF AXI-Stream Skid Buffer
    ============================================================================ -/

/-- Register state of the 1-entry AXI-Stream skid buffer (2-slot full-throughput
    register slice): primary output stage (`out_valid`, `out_data`) plus 1-entry
    skid register (`skid_valid`, `skid_data`). -/
structure SkidState (α : Type u) where
  out_valid  : Bool
  out_data   : α
  skid_valid : Bool
  skid_data  : α
  deriving DecidableEq, Repr

/-- Single-cycle external port stimulus to the skid buffer. -/
structure SkidInput (α : Type u) where
  in_valid  : Bool
  in_data   : α
  out_ready : Bool
  deriving DecidableEq, Repr

/-- Synchronous/asynchronous reset state: both output and skid stages empty. -/
def SkidState.reset (dflt : α) : SkidState α :=
  { out_valid  := false
    out_data   := dflt
    skid_valid := false
    skid_data  := dflt }

/-- Combinational upstream ready signal: `in_ready = !skid_valid`.
    Purely driven by the `skid_valid` flip-flop (zero combinational path from
    `out_ready` to `in_ready`). -/
def SkidState.in_ready (s : SkidState α) : Bool :=
  !s.skid_valid

/-- Upstream AXI-Stream transfer handshake (`in_valid && in_ready`). -/
def SkidState.in_fire (s : SkidState α) (inp : SkidInput α) : Bool :=
  inp.in_valid && s.in_ready

/-- Downstream AXI-Stream transfer handshake (`out_valid && out_ready`). -/
def SkidState.out_fire (s : SkidState α) (inp : SkidInput α) : Bool :=
  s.out_valid && inp.out_ready

/-- Single-clock-edge RTL transition of the 1-entry AXI-Stream skid buffer.
    - When `!out_valid || out_ready`, the primary output register advances:
      promoting `(skid_valid, skid_data)` if occupied, otherwise capturing
      `(in_valid, in_data)` directly (achieving `II = 1` continuous flow).
    - When `out_valid && !out_ready` (downstream stall), `(out_valid, out_data)`
      hold their exact values while an incoming upstream token (if `!skid_valid`)
      is absorbed into the 1-entry skid register. -/
def SkidState.step (s : SkidState α) (inp : SkidInput α) : SkidState α :=
  if !s.out_valid || inp.out_ready then
    if s.skid_valid then
      { out_valid  := true
        out_data   := s.skid_data
        skid_valid := false
        skid_data  := s.skid_data }
    else
      { out_valid  := inp.in_valid
        out_data   := if inp.in_valid then inp.in_data else s.out_data
        skid_valid := false
        skid_data  := s.skid_data }
  else
    { out_valid  := true
      out_data   := s.out_data
      skid_valid := s.skid_valid || inp.in_valid
      skid_data  := if !s.skid_valid && inp.in_valid then inp.in_data else s.skid_data }

/-- Structural well-formedness invariant: the skid register can only hold a valid
    token when the primary output register is also valid. -/
def SkidState.WF (s : SkidState α) : Prop :=
  s.skid_valid = true → s.out_valid = true

theorem SkidState.reset_wf (dflt : α) : (SkidState.reset dflt).WF := by
  intro h
  simp [SkidState.reset] at h

/-- `step` unconditionally produces a well-formed state (self-stabilizing). -/
theorem SkidState.step_wf (s : SkidState α) (inp : SkidInput α) :
    (s.step inp).WF := by
  unfold SkidState.WF SkidState.step
  cases hOut : s.out_valid <;> cases hRdy : inp.out_ready <;>
    cases hSkid : s.skid_valid <;> cases hIn : inp.in_valid <;> simp

/-- `in_ready` has no combinational dependency on `out_ready` or `in_valid`. -/
theorem SkidState.in_ready_independent_of_inputs (s : SkidState α) :
    s.in_ready = !s.skid_valid := rfl

/-- Multi-cycle state execution over a list of per-cycle inputs. -/
def runTrace (s : SkidState α) : List (SkidInput α) → SkidState α
  | []          => s
  | inp :: rest => runTrace (s.step inp) rest

theorem runTrace_nil (s : SkidState α) : runTrace s [] = s := rfl

theorem runTrace_cons (s : SkidState α) (inp : SkidInput α) (rest : List (SkidInput α)) :
    runTrace s (inp :: rest) = runTrace (s.step inp) rest := rfl

theorem runTrace_append (s : SkidState α) (t1 t2 : List (SkidInput α)) :
    runTrace s (t1 ++ t2) = runTrace (runTrace s t1) t2 := by
  induction t1 generalizing s with
  | nil => rfl
  | cons inp rest ih => exact ih (s.step inp)

theorem runTrace_wf (s : SkidState α) (hWF : s.WF) (trace : List (SkidInput α)) :
    (runTrace s trace).WF := by
  induction trace generalizing s with
  | nil => exact hWF
  | cons inp rest ih => exact ih (s.step inp) (SkidState.step_wf s inp)

/-! ============================================================================
    Part 2: AMBA 4 AXI4-Stream Handshake Stability (§2.2.1)
    ============================================================================ -/

/-- Core AXI-Stream handshake stability theorem:
    Whenever `out_valid = true` and `out_ready = false`, the next state keeps
    `out_valid = true` and preserves `out_data` bit-for-bit identically,
    regardless of `in_valid`, `in_data`, or `skid_valid`. -/
theorem axi_stream_handshake_stability (s : SkidState α) (inp : SkidInput α)
    (hValid : s.out_valid = true) (hNotReady : inp.out_ready = false) :
    (s.step inp).out_valid = true ∧ (s.step inp).out_data = s.out_data := by
  unfold SkidState.step
  simp [hValid, hNotReady]

/-- Boolean-conjunction form of AXI-Stream handshake stability:
    `(out_valid && !out_ready) = true -> next(out_valid) = true ∧ next(out_data) = out_data`. -/
theorem axi_stream_handshake_stability_bool (s : SkidState α) (inp : SkidInput α)
    (hStall : (s.out_valid && !inp.out_ready) = true) :
    (s.step inp).out_valid = true ∧ (s.step inp).out_data = s.out_data := by
  cases hV : s.out_valid <;> cases hR : inp.out_ready <;> simp_all
  exact axi_stream_handshake_stability s inp hV hR

/-- Multi-cycle stall stability: across any burst of cycles where `out_ready = false`,
    an asserted `out_valid` stays `true` and `out_data` remains unchanged at the end
    of the stall burst (and on every intermediate cycle by induction on prefixes). -/
theorem axi_stream_multi_cycle_stall_stability (s : SkidState α) (stall : List (SkidInput α))
    (hValid : s.out_valid = true)
    (hAllStall : ∀ inp ∈ stall, inp.out_ready = false) :
    (runTrace s stall).out_valid = true ∧ (runTrace s stall).out_data = s.out_data := by
  induction stall generalizing s with
  | nil => exact ⟨hValid, rfl⟩
  | cons inp rest ih =>
    have hR : inp.out_ready = false := hAllStall inp (List.Mem.head rest)
    have hRest : ∀ x ∈ rest, x.out_ready = false := fun x hx =>
      hAllStall x (List.Mem.tail inp hx)
    have hStep := axi_stream_handshake_stability s inp hValid hR
    have hRec := ih (s.step inp) hStep.1 hRest
    exact ⟨hRec.1, hRec.2.trans hStep.2⟩

/-- Zero-bubble 1-cycle backpressure absorption:
    When `out_valid = true`, `skid_valid = false`, `out_ready = false`, and
    `in_valid = true`, the skid buffer:
    (1) keeps `in_ready = true` and accepts `in_data` on this cycle (`in_fire = true`),
    (2) holds `out_valid = true` and `out_data` unchanged (AXI-Stream stable),
    (3) captures `in_data` into `(skid_valid = true, skid_data = in_data)`, and
    (4) deasserts `in_ready = false` on the next cycle to backpressure upstream cleanly. -/
theorem skid_absorbs_one_cycle_backpressure (s : SkidState α) (inp : SkidInput α)
    (hOutV : s.out_valid = true) (hSkidF : s.skid_valid = false)
    (hOutR : inp.out_ready = false) (hInV : inp.in_valid = true) :
    s.in_ready = true ∧
    s.in_fire inp = true ∧
    s.out_fire inp = false ∧
    (s.step inp).out_valid = true ∧
    (s.step inp).out_data = s.out_data ∧
    (s.step inp).skid_valid = true ∧
    (s.step inp).skid_data = inp.in_data ∧
    (s.step inp).in_ready = false := by
  simp [SkidState.in_ready, SkidState.in_fire, SkidState.out_fire, SkidState.step,
        hOutV, hSkidF, hOutR, hInV]

/-! ============================================================================
    Part 3: Exact Mathematical FIFO Refinement & Token Conservation
    ============================================================================ -/

/-- Exact FIFO queue abstraction of a skid buffer state (oldest token at head). -/
def SkidState.toQueue (s : SkidState α) : List α :=
  if s.out_valid then
    if s.skid_valid then [s.out_data, s.skid_data]
    else [s.out_data]
  else []

/-- Number of buffered tokens currently stored in the skid buffer. -/
def SkidState.occupancy (s : SkidState α) : Nat :=
  s.toQueue.length

theorem SkidState.reset_toQueue (dflt : α) :
    (SkidState.reset dflt).toQueue = [] := rfl

theorem SkidState.occupancy_le_two (s : SkidState α) : s.occupancy ≤ 2 := by
  unfold SkidState.occupancy SkidState.toQueue
  cases s.out_valid <;> cases s.skid_valid <;> simp

theorem SkidState.in_ready_iff_occupancy_lt_two (s : SkidState α) (hWF : s.WF) :
    s.in_ready = true ↔ s.occupancy < 2 := by
  unfold SkidState.in_ready SkidState.occupancy SkidState.toQueue
  cases hO : s.out_valid <;> cases hS : s.skid_valid
  · simp
  · exfalso
    have := hWF hS
    simp [hO] at this
  · simp
  · simp

/-- Token accepted on the input port during a single cycle (0 or 1 element). -/
def SkidState.pushed (s : SkidState α) (inp : SkidInput α) : List α :=
  if s.in_fire inp then [inp.in_data] else []

/-- Token emitted on the output port during a single cycle (0 or 1 element). -/
def SkidState.popped (s : SkidState α) (inp : SkidInput α) : List α :=
  if s.out_fire inp then [s.out_data] else []

/-- Exact single-cycle FIFO refinement law:
    `popped ++ next_queue = cur_queue ++ pushed`.
    Captures zero-drop, zero-duplication, and exact FIFO ordering in one identity. -/
theorem SkidState.step_toQueue_exact (s : SkidState α) (hWF : s.WF) (inp : SkidInput α) :
    s.popped inp ++ (s.step inp).toQueue = s.toQueue ++ s.pushed inp := by
  unfold SkidState.popped SkidState.pushed SkidState.toQueue
    SkidState.step SkidState.in_fire SkidState.out_fire SkidState.in_ready
  cases hO : s.out_valid <;> cases hS : s.skid_valid
  · cases hR : inp.out_ready <;> cases hI : inp.in_valid <;> simp
  · exfalso
    have := hWF hS
    simp [hO] at this
  · cases hR : inp.out_ready <;> cases hI : inp.in_valid <;> simp
  · cases hR : inp.out_ready <;> cases hI : inp.in_valid <;> simp

/-- Exact sequence of input tokens accepted (`in_valid && in_ready`) across a trace. -/
def acceptedInputs (s : SkidState α) : List (SkidInput α) → List α
  | []          => []
  | inp :: rest => s.pushed inp ++ acceptedInputs (s.step inp) rest

/-- Exact sequence of output tokens emitted (`out_valid && out_ready`) across a trace. -/
def emittedOutputs (s : SkidState α) : List (SkidInput α) → List α
  | []          => []
  | inp :: rest => s.popped inp ++ emittedOutputs (s.step inp) rest

theorem acceptedInputs_append (s : SkidState α) (t1 t2 : List (SkidInput α)) :
    acceptedInputs s (t1 ++ t2) =
      acceptedInputs s t1 ++ acceptedInputs (runTrace s t1) t2 := by
  induction t1 generalizing s with
  | nil => rfl
  | cons inp rest ih =>
    simp [acceptedInputs, runTrace, ih (s.step inp), List.append_assoc]

theorem emittedOutputs_append (s : SkidState α) (t1 t2 : List (SkidInput α)) :
    emittedOutputs s (t1 ++ t2) =
      emittedOutputs s t1 ++ emittedOutputs (runTrace s t1) t2 := by
  induction t1 generalizing s with
  | nil => rfl
  | cons inp rest ih =>
    simp [emittedOutputs, runTrace, ih (s.step inp), List.append_assoc]

/-- Master Multi-Cycle Exact FIFO Token Conservation Theorem:
    For ANY well-formed starting state `s` and ANY arbitrary sequence of
    `(in_valid, in_data, out_ready)` cycles `trace`:
      `emittedOutputs s trace ++ (runTrace s trace).toQueue = s.toQueue ++ acceptedInputs s trace`.
    Simultaneously proves:
    - Exact FIFO ordering (no reordering),
    - Zero dropped tokens,
    - Zero duplicated or fabricated tokens. -/
theorem trace_fifo_exact_conservation (s : SkidState α) (hWF : s.WF)
    (trace : List (SkidInput α)) :
    emittedOutputs s trace ++ (runTrace s trace).toQueue =
      s.toQueue ++ acceptedInputs s trace := by
  induction trace generalizing s with
  | nil => simp [emittedOutputs, acceptedInputs, runTrace]
  | cons inp rest ih =>
    simp only [emittedOutputs, acceptedInputs, runTrace]
    have hRec := ih (s.step inp) (SkidState.step_wf s inp)
    have hStep := SkidState.step_toQueue_exact s hWF inp
    calc
      (s.popped inp ++ emittedOutputs (s.step inp) rest) ++ (runTrace (s.step inp) rest).toQueue
          = s.popped inp ++ (emittedOutputs (s.step inp) rest ++ (runTrace (s.step inp) rest).toQueue) := by
              rw [List.append_assoc]
      _   = s.popped inp ++ ((s.step inp).toQueue ++ acceptedInputs (s.step inp) rest) := by
              rw [hRec]
      _   = (s.popped inp ++ (s.step inp).toQueue) ++ acceptedInputs (s.step inp) rest := by
              rw [← List.append_assoc]
      _   = (s.toQueue ++ s.pushed inp) ++ acceptedInputs (s.step inp) rest := by
              rw [hStep]
      _   = s.toQueue ++ (s.pushed inp ++ acceptedInputs (s.step inp) rest) := by
              rw [List.append_assoc]

/-- Exact FIFO token conservation starting from hardware reset. -/
theorem trace_fifo_exact_conservation_from_reset (dflt : α) (trace : List (SkidInput α)) :
    emittedOutputs (SkidState.reset dflt) trace ++
      (runTrace (SkidState.reset dflt) trace).toQueue =
      acceptedInputs (SkidState.reset dflt) trace := by
  have h := trace_fifo_exact_conservation (SkidState.reset dflt) (SkidState.reset_wf dflt) trace
  simpa [SkidState.reset_toQueue] using h

/-- Corollary 1 (Exact FIFO Prefix Order):
    From reset, the emitted output stream is always an exact prefix of the accepted
    input stream. -/
theorem trace_exact_fifo_prefix (dflt : α) (trace : List (SkidInput α)) :
    (emittedOutputs (SkidState.reset dflt) trace) <+:
      (acceptedInputs (SkidState.reset dflt) trace) :=
  ⟨(runTrace (SkidState.reset dflt) trace).toQueue,
    trace_fifo_exact_conservation_from_reset dflt trace⟩

/-- Corollary 2 (Zero Dropped & Zero Fabricated Tokens — Exact Count Conservation):
    `#emitted + #buffered = #accepted`, with `#buffered ≤ 2`. -/
theorem trace_token_count_conservation (dflt : α) (trace : List (SkidInput α)) :
    (emittedOutputs (SkidState.reset dflt) trace).length +
      (runTrace (SkidState.reset dflt) trace).occupancy =
      (acceptedInputs (SkidState.reset dflt) trace).length ∧
    (runTrace (SkidState.reset dflt) trace).occupancy ≤ 2 := by
  have hCons := trace_fifo_exact_conservation_from_reset dflt trace
  have hLen := congrArg List.length hCons
  simp only [List.length_append] at hLen
  exact ⟨hLen, SkidState.occupancy_le_two _⟩

/-- Corollary 3 (Exact Per-Value Multiplicity — Zero Dropped / Zero Duplicated Tokens):
    For every payload value `x`, the number of times `x` was emitted plus the number
    of copies of `x` currently buffered equals the exact number of times `x` was accepted. -/
theorem trace_token_multiplicity_conservation [BEq α] (dflt : α)
    (trace : List (SkidInput α)) (x : α) :
    (emittedOutputs (SkidState.reset dflt) trace).count x +
      (runTrace (SkidState.reset dflt) trace).toQueue.count x =
      (acceptedInputs (SkidState.reset dflt) trace).count x := by
  have hCons := trace_fifo_exact_conservation_from_reset dflt trace
  have hCnt := congrArg (fun l => l.count x) hCons
  simpa [List.count_append] using hCnt

/-- Corollary 4 (Zero Duplication on Distinct Inputs):
    If all accepted tokens are pairwise distinct (`Nodup`), then the emitted tokens
    are pairwise distinct and disjoint from any tokens still buffered in the skid register. -/
theorem trace_nodup_zero_duplication (dflt : α) (trace : List (SkidInput α))
    (hDistinct : (acceptedInputs (SkidState.reset dflt) trace).Nodup) :
    (emittedOutputs (SkidState.reset dflt) trace).Nodup ∧
    (∀ x, x ∈ emittedOutputs (SkidState.reset dflt) trace →
          x ∉ (runTrace (SkidState.reset dflt) trace).toQueue) := by
  have hCons := trace_fifo_exact_conservation_from_reset dflt trace
  rw [← hCons] at hDistinct
  have hSplit := List.nodup_append.mp hDistinct
  refine ⟨hSplit.1, ?_⟩
  intro x hxEm hxBuf
  exact hSplit.2.2 x hxEm x hxBuf rfl

/-- Single drain cycle (`in_valid = false`, `out_ready = true`). -/
def drainCycle (dflt : α) : SkidInput α :=
  { in_valid := false, in_data := dflt, out_ready := true }

/-- Two consecutive drain cycles completely empty any well-formed skid buffer. -/
theorem two_drain_cycles_empty (s : SkidState α) (hWF : s.WF) (dflt : α) :
    (runTrace s [drainCycle dflt, drainCycle dflt]).toQueue = [] := by
  unfold runTrace SkidState.step SkidState.toQueue drainCycle
  cases hO : s.out_valid <;> cases hS : s.skid_valid
  · rfl
  · exfalso
    have := hWF hS
    simp [hO] at this
  · rfl
  · rfl

/-- Complete Drain Equivalence:
    Appending two drain cycles to any arbitrary trace flushes every buffered token,
    yielding `emittedOutputs = acceptedInputs` verbatim (exact list equality). -/
theorem trace_with_two_drain_cycles_exact_io (dflt : α) (trace : List (SkidInput α)) :
    let fullTrace := trace ++ [drainCycle dflt, drainCycle dflt]
    emittedOutputs (SkidState.reset dflt) fullTrace =
      acceptedInputs (SkidState.reset dflt) trace ∧
    acceptedInputs (SkidState.reset dflt) fullTrace =
      acceptedInputs (SkidState.reset dflt) trace := by
  intro fullTrace
  have hWFEnd : (runTrace (SkidState.reset dflt) trace).WF :=
    runTrace_wf _ (SkidState.reset_wf dflt) trace
  have hEmpty : (runTrace (SkidState.reset dflt) fullTrace).toQueue = [] := by
    rw [show fullTrace = trace ++ [drainCycle dflt, drainCycle dflt] from rfl]
    rw [runTrace_append]
    exact two_drain_cycles_empty _ hWFEnd dflt
  have hNoAccDrain :
      acceptedInputs (runTrace (SkidState.reset dflt) trace)
        [drainCycle dflt, drainCycle dflt] = [] := by
    simp [acceptedInputs, SkidState.pushed, SkidState.in_fire, drainCycle]
  have hAccEq : acceptedInputs (SkidState.reset dflt) fullTrace =
      acceptedInputs (SkidState.reset dflt) trace := by
    rw [show fullTrace = trace ++ [drainCycle dflt, drainCycle dflt] from rfl]
    rw [acceptedInputs_append, hNoAccDrain, List.append_nil]
  have hCons := trace_fifo_exact_conservation_from_reset dflt fullTrace
  rw [hEmpty, List.append_nil, hAccEq] at hCons
  exact ⟨hCons, hAccEq⟩

/-! ============================================================================
    Part 4: Continuous II = 1 Throughput When `out_ready = true`
    ============================================================================ -/

/-- Single-cycle `II = 1` steady-state lemma:
    Whenever `skid_valid = false` and `out_ready = true`:
    - `in_ready = true` (no upstream stall),
    - `next.skid_valid = false` (next cycle also has `in_ready = true`),
    - if `in_valid = true`, the input token is accepted (`in_fire = true`) and
      latched directly into `(out_valid = true, out_data = in_data)`,
    - if `out_valid = true`, the previous output token is simultaneously emitted
      (`out_fire = true`) on the exact same clock edge (`II = 1`). -/
theorem ii1_single_cycle_steady_state (s : SkidState α) (inp : SkidInput α)
    (hSkidF : s.skid_valid = false) (hOutR : inp.out_ready = true) :
    s.in_ready = true ∧
    (s.step inp).skid_valid = false ∧
    (s.step inp).in_ready = true ∧
    (inp.in_valid = true →
      s.in_fire inp = true ∧
      (s.step inp).out_valid = true ∧
      (s.step inp).out_data = inp.in_data) ∧
    (s.out_valid = true → s.out_fire inp = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [SkidState.in_ready, hSkidF]
  · simp [SkidState.step, hSkidF, hOutR]
  · simp [SkidState.in_ready, SkidState.step, hSkidF, hOutR]
  · intro hInV
    simp [SkidState.in_fire, SkidState.in_ready, SkidState.step, hSkidF, hOutR, hInV]
  · intro hOutV
    simp [SkidState.out_fire, hOutV, hOutR]

/-- Convert a stream of payload tokens `xs` into a back-to-back continuous input
    trace with `in_valid = true` and `out_ready = true` on every cycle. -/
def continuousStreamInputs (xs : List α) : List (SkidInput α) :=
  xs.map (fun x => { in_valid := true, in_data := x, out_ready := true })

/-- Helper: running a continuous `out_ready = true` stream from any state with
    `skid_valid = false` accepts EVERY input token with zero bubbles (`II = 1`),
    and leaves `skid_valid = false` at the end. -/
theorem ii1_accepts_every_cycle (s : SkidState α) (hSkidF : s.skid_valid = false)
    (xs : List α) :
    acceptedInputs s (continuousStreamInputs xs) = xs ∧
    (runTrace s (continuousStreamInputs xs)).skid_valid = false := by
  induction xs generalizing s with
  | nil =>
    exact ⟨rfl, hSkidF⟩
  | cons x rest ih =>
    let inp : SkidInput α := { in_valid := true, in_data := x, out_ready := true }
    have hStep := ii1_single_cycle_steady_state s inp hSkidF rfl
    have hRec := ih (s.step inp) hStep.2.1
    have hPush : s.pushed inp = [x] := by
      simp [SkidState.pushed, (hStep.2.2.2.1 rfl).1, inp]
    constructor
    · simp only [continuousStreamInputs, List.map_cons, acceptedInputs]
      change s.pushed inp ++ acceptedInputs (s.step inp) (continuousStreamInputs rest) = x :: rest
      rw [hPush, hRec.1]
      rfl
    · simp only [continuousStreamInputs, List.map_cons, runTrace]
      exact hRec.2

/-- Master `II = 1` Continuous Throughput Theorem:
    Starting from `reset` and driving any sequence `xs` of `N` tokens back-to-back
    with `in_valid = true` and `out_ready = true`:
    1. Every single one of the `N` cycles accepts 1 token (`acceptedInputs = xs`,
       `acceptedInputs.length = xs.length`, zero stall cycles -> exact `II = 1`).
    2. With 1 trailing drain cycle (`in_valid = false, out_ready = true`, matching
       the 1-cycle register latency of the primary output stage), the buffer is
       completely empty and `emittedOutputs = xs` verbatim (all `N` tokens emitted
       in `N` consecutive cycles `1 .. N`, exact `II = 1` output throughput). -/
theorem ii1_continuous_throughput (dflt : α) (xs : List α) :
    let stream := continuousStreamInputs xs
    let fullTrace := stream ++ [drainCycle dflt]
    acceptedInputs (SkidState.reset dflt) stream = xs ∧
    (acceptedInputs (SkidState.reset dflt) stream).length = xs.length ∧
    emittedOutputs (SkidState.reset dflt) fullTrace = xs ∧
    (runTrace (SkidState.reset dflt) fullTrace).toQueue = [] := by
  intro stream fullTrace
  have hAcc := ii1_accepts_every_cycle (SkidState.reset dflt) rfl xs
  have hEndSkidF : (runTrace (SkidState.reset dflt) stream).skid_valid = false := hAcc.2
  have hEndEmpty : (runTrace (SkidState.reset dflt) fullTrace).toQueue = [] := by
    rw [show fullTrace = stream ++ [drainCycle dflt] from rfl]
    rw [runTrace_append]
    simp [runTrace, SkidState.step, SkidState.toQueue, drainCycle, hEndSkidF]
  have hNoAccDrain :
      acceptedInputs (runTrace (SkidState.reset dflt) stream) [drainCycle dflt] = [] := by
    simp [acceptedInputs, SkidState.pushed, SkidState.in_fire, drainCycle]
  have hAccFull : acceptedInputs (SkidState.reset dflt) fullTrace = xs := by
    rw [show fullTrace = stream ++ [drainCycle dflt] from rfl]
    rw [acceptedInputs_append, hAcc.1, hNoAccDrain, List.append_nil]
  have hCons := trace_fifo_exact_conservation_from_reset dflt fullTrace
  rw [hEndEmpty, List.append_nil, hAccFull] at hCons
  exact ⟨hAcc.1, congrArg List.length hAcc.1, hCons, hEndEmpty⟩

/-- Immediate 1-Cycle Recovery From Full Backpressure Back to `II = 1`:
    Even when the skid buffer is completely full (`out_valid = true, skid_valid = true`,
    `in_ready = false`), a single cycle with `out_ready = true` emits `out_data`,
    promotes `skid_data` into `out_data`, clears `skid_valid = false`, and immediately
    restores `in_ready = true` on the very next cycle. -/
theorem skid_recovery_to_ii1_in_one_cycle (s : SkidState α) (inp : SkidInput α)
    (hOutV : s.out_valid = true) (hSkidV : s.skid_valid = true)
    (hOutR : inp.out_ready = true) :
    s.out_fire inp = true ∧
    s.in_fire inp = false ∧
    (s.step inp).out_valid = true ∧
    (s.step inp).out_data = s.skid_data ∧
    (s.step inp).skid_valid = false ∧
    (s.step inp).in_ready = true := by
  simp [SkidState.out_fire, SkidState.in_fire, SkidState.in_ready, SkidState.step,
        hOutV, hSkidV, hOutR]

/-! ============================================================================
    Part 5: Explicit Fail-Closed Negative Controls (Audit #21 F-04)
    ============================================================================ -/

/-- Buggy RTL model #1 (Audit #21 F-04, `sdf_sv_emit.zed:189-192`):
    `out_valid <= WILL_FIRE_rN` where `WILL_FIRE_rN = in_valid && out_ready`.
    When `out_ready = false`, `WILL_FIRE_rN = false`, clearing `out_valid` to `false`
    on the next clock edge and dropping the valid output token. -/
def buggyF04Step (_out_valid : Bool) (out_data : α) (inp : SkidInput α) : Bool × α :=
  let willFire := inp.in_valid && inp.out_ready
  (willFire, if willFire then inp.in_data else out_data)

/-- Negative Control 1: Buggy Audit #21 F-04 `out_valid <= WILL_FIRE` violates
    AXI-Stream handshake stability when `out_valid = true` and `out_ready = false`. -/
theorem neg_f04_broken_out_valid_violates_stability :
    ¬ (∀ (out_valid : Bool) (out_data : Nat) (inp : SkidInput Nat),
        out_valid = true → inp.out_ready = false →
        (buggyF04Step out_valid out_data inp).1 = true ∧
        (buggyF04Step out_valid out_data inp).2 = out_data) := by
  intro hAll
  have hBad := hAll true 42 { in_valid := true, in_data := 99, out_ready := false } rfl rfl
  simp [buggyF04Step] at hBad

/-- Buggy RTL model #2 (Audit #21 F-04, `sdf_sv_emit.zed:143-146`):
    Depth-1 FIFO without simultaneous-drain credit (`CAN_FIRE = in_valid && (cnt + 1 ≤ 1)`).
    When `cnt = 1`, `in_ready = false` even if `out_ready = true` drains the entry on the
    same cycle, forcing alternating full/empty cycles (`II = 2`, 50% throughput). -/
def buggyDepth1NoCreditAcceptCount (cnt : Nat) : Nat → Nat
  | 0     => 0
  | n + 1 =>
    let canPush := decide (cnt + 1 ≤ 1)
    let accepted := if canPush then 1 else 0
    -- With `out_ready = true` and `in_valid = true`:
    -- if `cnt = 0`, pushes to `cnt' = 1`; if `cnt = 1`, drains to `cnt' = 0` without pushing.
    let nextCnt := if canPush then 1 else 0
    accepted + buggyDepth1NoCreditAcceptCount nextCnt n

/-- Negative Control 2: Buggy depth-1 FIFO without simultaneous-drain credit accepts
    only `k` tokens in `2 * k` cycles (`II = 2`), failing `II = 1` continuous throughput. -/
theorem buggy_depth1_no_credit_accepts_half (k : Nat) :
    buggyDepth1NoCreditAcceptCount 0 (2 * k) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hEq : 2 * (k + 1) = (2 * k) + 2 := by omega
    rw [hEq]
    simp [buggyDepth1NoCreditAcceptCount, ih]
    omega

theorem neg_f04_depth1_no_credit_fails_ii1 :
    ¬ (∀ n : Nat, buggyDepth1NoCreditAcceptCount 0 n = n) := by
  intro hAll
  have h2 := hAll 2
  simp [buggyDepth1NoCreditAcceptCount] at h2

/-- Buggy RTL model #3 (Audit #21 F-04, `sdf_sv_emit.zed:86-93`):
    Missing `in_ready` backpressure — unconditionally latches `in_data` whenever
    `in_valid = true`, even when a valid output token is stalled (`out_valid = true,
    out_ready = false`). -/
def buggyNoInReadyStep (out_valid : Bool) (out_data : α) (inp : SkidInput α) : Bool × α :=
  if inp.in_valid then (true, inp.in_data)
  else (out_valid && !inp.out_ready, out_data)

/-- Negative Control 3: Missing `in_ready` backpressure overwrites a stalled valid
    output token (`out_data` changes from `10` to `20` while `out_ready = false`),
    violating both AXI-Stream stability and token conservation. -/
theorem neg_f04_missing_in_ready_overwrites_stalled_token :
    ¬ (∀ (out_valid : Bool) (out_data : Nat) (inp : SkidInput Nat),
        out_valid = true → inp.out_ready = false →
        (buggyNoInReadyStep out_valid out_data inp).2 = out_data) := by
  intro hAll
  have hBad := hAll true 10 { in_valid := true, in_data := 20, out_ready := false } rfl rfl
  simp [buggyNoInReadyStep] at hBad

/-! ============================================================================
    Part 6: Executable Trace Witnesses & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- Witness 1: Continuous `II = 1` streaming of `[10, 20, 30, 40]` with `out_ready = true`. -/
theorem witness_ii1_stream :
    let trace := continuousStreamInputs [10, 20, 30, 40] ++ [drainCycle 0]
    acceptedInputs (SkidState.reset 0) (continuousStreamInputs [10, 20, 30, 40]) = [10, 20, 30, 40] ∧
    emittedOutputs (SkidState.reset 0) trace = [10, 20, 30, 40] ∧
    (runTrace (SkidState.reset 0) trace).toQueue = [] := by
  decide

/-- Witness 2: Mixed stream with multi-cycle backpressure stall (`out_ready = false`
    for 3 cycles), skid absorption, upstream backpressure (`in_ready = false` rejects
    token `999` cleanly while stalled), recovery, and exact FIFO drain `[1, 2, 3, 4]`. -/
theorem witness_stall_skid_and_drain :
    let s0 : SkidState Nat := SkidState.reset 0
    let trace : List (SkidInput Nat) := [
      { in_valid := true,  in_data := 1,   out_ready := true  }, -- accept 1 -> q=[1]
      { in_valid := true,  in_data := 2,   out_ready := false }, -- stall! skid absorbs 2 -> q=[1,2], out holds 1
      { in_valid := true,  in_data := 999, out_ready := false }, -- full! in_ready=false, 999 not accepted, out holds 1
      { in_valid := true,  in_data := 999, out_ready := false }, -- still full! out holds 1
      { in_valid := true,  in_data := 999, out_ready := true  }, -- out emits 1, skid promotes 2 -> q=[2], in_ready=false on this cycle
      { in_valid := true,  in_data := 3,   out_ready := true  }, -- out emits 2, accepts 3 (II=1 recovered!) -> q=[3]
      { in_valid := true,  in_data := 4,   out_ready := true  }, -- out emits 3, accepts 4 -> q=[4]
      { in_valid := false, in_data := 0,   out_ready := true  }  -- drain 4 -> q=[]
    ]
    acceptedInputs s0 trace = [1, 2, 3, 4] ∧
    emittedOutputs s0 trace = [1, 2, 3, 4] ∧
    (runTrace s0 trace).toQueue = [] := by
  decide

end ZedVerify.HdlAxiStreamSkidSound

/-! ============================================================================
    Zero-Trust Axiom Verification (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.HdlAxiStreamSkidSound.SkidState.step_wf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.HdlAxiStreamSkidSound.SkidState.step_wf

/-- info: 'ZedVerify.HdlAxiStreamSkidSound.axi_stream_handshake_stability' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.HdlAxiStreamSkidSound.axi_stream_handshake_stability

/-- info: 'ZedVerify.HdlAxiStreamSkidSound.axi_stream_handshake_stability_bool' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.HdlAxiStreamSkidSound.axi_stream_handshake_stability_bool

/-- info: 'ZedVerify.HdlAxiStreamSkidSound.axi_stream_multi_cycle_stall_stability' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.HdlAxiStreamSkidSound.axi_stream_multi_cycle_stall_stability

/-- info: 'ZedVerify.HdlAxiStreamSkidSound.skid_absorbs_one_cycle_backpressure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.HdlAxiStreamSkidSound.skid_absorbs_one_cycle_backpressure

/-- info: 'ZedVerify.HdlAxiStreamSkidSound.SkidState.step_toQueue_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.HdlAxiStreamSkidSound.SkidState.step_toQueue_exact

/-- info: 'ZedVerify.HdlAxiStreamSkidSound.trace_fifo_exact_conservation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.HdlAxiStreamSkidSound.trace_fifo_exact_conservation

/-- info: 'ZedVerify.HdlAxiStreamSkidSound.trace_fifo_exact_conservation_from_reset' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.HdlAxiStreamSkidSound.trace_fifo_exact_conservation_from_reset

/-- info: 'ZedVerify.HdlAxiStreamSkidSound.trace_exact_fifo_prefix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.HdlAxiStreamSkidSound.trace_exact_fifo_prefix

/-- info: 'ZedVerify.HdlAxiStreamSkidSound.trace_token_count_conservation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.HdlAxiStreamSkidSound.trace_token_count_conservation

/-- info: 'ZedVerify.HdlAxiStreamSkidSound.trace_token_multiplicity_conservation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.HdlAxiStreamSkidSound.trace_token_multiplicity_conservation

/-- info: 'ZedVerify.HdlAxiStreamSkidSound.trace_nodup_zero_duplication' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.HdlAxiStreamSkidSound.trace_nodup_zero_duplication

/-- info: 'ZedVerify.HdlAxiStreamSkidSound.trace_with_two_drain_cycles_exact_io' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.HdlAxiStreamSkidSound.trace_with_two_drain_cycles_exact_io

/-- info: 'ZedVerify.HdlAxiStreamSkidSound.ii1_single_cycle_steady_state' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.HdlAxiStreamSkidSound.ii1_single_cycle_steady_state

/-- info: 'ZedVerify.HdlAxiStreamSkidSound.ii1_continuous_throughput' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.HdlAxiStreamSkidSound.ii1_continuous_throughput

/-- info: 'ZedVerify.HdlAxiStreamSkidSound.skid_recovery_to_ii1_in_one_cycle' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.HdlAxiStreamSkidSound.skid_recovery_to_ii1_in_one_cycle

/-- info: 'ZedVerify.HdlAxiStreamSkidSound.neg_f04_broken_out_valid_violates_stability' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.HdlAxiStreamSkidSound.neg_f04_broken_out_valid_violates_stability

/-- info: 'ZedVerify.HdlAxiStreamSkidSound.neg_f04_depth1_no_credit_fails_ii1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.HdlAxiStreamSkidSound.neg_f04_depth1_no_credit_fails_ii1

/-- info: 'ZedVerify.HdlAxiStreamSkidSound.neg_f04_missing_in_ready_overwrites_stalled_token' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.HdlAxiStreamSkidSound.neg_f04_missing_in_ready_overwrites_stalled_token
