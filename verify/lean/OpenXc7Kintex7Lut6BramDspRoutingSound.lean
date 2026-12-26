/-
  OpenXC7 / Kintex-7 FPGA LUT6 Technology Mapping, RAMB36E1 BRAM, DSP48E1,
  FDRE Register Retiming, and Conflict-Free CLB/PIP Routing Soundness
  (`verify/lean/OpenXc7Kintex7Lut6BramDspRoutingSound.lean`).

  Standalone (`Init` prelude only), total, kernel-checked
  Lean 4.36.0 machine-checked soundness proof establishing that OpenXC7
  Kintex-7 primitive mapping, retiming, and switch-matrix routing preserve
  cycle-accurate synchronous dataflow (SDF) semantics.
-/

namespace OpenXc7Kintex7Lut6BramDspRoutingSound

-- Section 1: Kintex-7 LUT6 Technology Mapping & Dual-LUT5 Decomposition

/-- Encode 6 Boolean input pins `I0..I5` into a 6-bit address in `[0, 63]`. -/
def lut6Addr (pins : Fin 6 → Bool) : Nat :=
  (if pins 0 then 1 else 0) + (if pins 1 then 2 else 0) +
  (if pins 2 then 4 else 0) + (if pins 3 then 8 else 0) +
  (if pins 4 then 16 else 0) + (if pins 5 then 32 else 0)

theorem lut6Addr_lt_64 (pins : Fin 6 → Bool) : lut6Addr pins < 64 := by
  unfold lut6Addr
  cases pins 0 <;> cases pins 1 <;> cases pins 2 <;>
  cases pins 3 <;> cases pins 4 <;> cases pins 5 <;> decide

/-- Decode a 6-bit index `k < 64` back into the 6 Boolean input pins. -/
def lut6Decode (k : Nat) : Fin 6 → Bool := fun i => Nat.testBit k i.val

private theorem lut6Decode_lut6Addr_aux (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    Nat.testBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) +
      (if b2 then 4 else 0) + (if b3 then 8 else 0) +
      (if b4 then 16 else 0) + (if b5 then 32 else 0)) i.val =
      match i.val with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5 := by
  revert b0 b1 b2 b3 b4 b5 i; decide

theorem lut6Decode_lut6Addr (pins : Fin 6 → Bool) :
    lut6Decode (lut6Addr pins) = pins := by
  funext i; unfold lut6Decode lut6Addr; rw [lut6Decode_lut6Addr_aux]
  rcases i with ⟨v, hv⟩
  match v, hv with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

/-- Kintex-7 `LUT6` primitive evaluation from its 64-bit `INIT` constant. -/
def evalLut6 (init : Nat) (pins : Fin 6 → Bool) : Bool :=
  Nat.testBit init (lut6Addr pins)

/-- Synthesize the 64-bit `INIT` truth table for any 6-input Boolean function `f`. -/
def buildInitAux (f : (Fin 6 → Bool) → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let rest := buildInitAux f n
    if f (lut6Decode n) then rest ||| (1 <<< n) else rest

def compileToLut6Init (f : (Fin 6 → Bool) → Bool) : Nat := buildInitAux f 64

private theorem testBit_buildInitAux_ge (f : (Fin 6 → Bool) → Bool) :
    ∀ n k, n ≤ k → Nat.testBit (buildInitAux f n) k = false
  | 0, _, _ => by simp [buildInitAux]
  | n + 1, k, hk => by
    simp only [buildInitAux, Nat.shiftLeft_eq, Nat.one_mul]
    have hne : n ≠ k := by omega
    split
    · rw [Nat.testBit_or, testBit_buildInitAux_ge f n k (by omega), Nat.testBit_two_pow]
      simp [hne]
    · exact testBit_buildInitAux_ge f n k (by omega)

private theorem testBit_buildInitAux (f : (Fin 6 → Bool) → Bool) :
    ∀ n k, k < n → Nat.testBit (buildInitAux f n) k = f (lut6Decode k)
  | 0, _, hk => by omega
  | n + 1, k, hk => by
    simp only [buildInitAux, Nat.shiftLeft_eq, Nat.one_mul]
    by_cases hkn : k = n
    · subst hkn
      split
      · rename_i hf; rw [Nat.testBit_or, Nat.testBit_two_pow]; simp [hf]
      · rename_i hf
        have hfalse : f (lut6Decode k) = false := by
          cases h : f (lut6Decode k) with | false => rfl | true => exact absurd h hf
        rw [testBit_buildInitAux_ge f k k (Nat.le_refl k), hfalse]
    · have hklt : k < n := by omega
      have hnk : n ≠ k := fun h => hkn h.symm
      split
      · rw [Nat.testBit_or, Nat.testBit_two_pow, testBit_buildInitAux f n k hklt]; simp [hnk]
      · exact testBit_buildInitAux f n k hklt

/-- Soundness of LUT6 technology mapping: for every 6-input Boolean function `f`
    and every pin assignment, evaluating the synthesized 64-bit `INIT` reproduces `f`. -/
theorem evalLut6_compileToLut6Init (f : (Fin 6 → Bool) → Bool) (pins : Fin 6 → Bool) :
    evalLut6 (compileToLut6Init f) pins = f pins := by
  unfold evalLut6 compileToLut6Init
  rw [testBit_buildInitAux f 64 (lut6Addr pins) (lut6Addr_lt_64 pins), lut6Decode_lut6Addr]

/-- Truncating `INIT` to 64 bits preserves LUT6 evaluation on all 6-pin inputs. -/
theorem lut6_init_mask64_invariant (init : Nat) (pins : Fin 6 → Bool) :
    evalLut6 (init % 2 ^ 64) pins = evalLut6 init pins := by
  unfold evalLut6; rw [Nat.testBit_mod_two_pow]; simp [lut6Addr_lt_64 pins]

/-- Fractured Kintex-7 LUT6-as-dual-LUT5 Shannon decomposition via `I5`. -/
def lut5Addr (pins : Fin 5 → Bool) : Nat :=
  (if pins 0 then 1 else 0) + (if pins 1 then 2 else 0) + (if pins 2 then 4 else 0) +
  (if pins 3 then 8 else 0) + (if pins 4 then 16 else 0)

def evalLut5 (init32 : Nat) (pins : Fin 5 → Bool) : Bool :=
  Nat.testBit init32 (lut5Addr pins)

theorem lut5Addr_lt_32 (pins : Fin 5 → Bool) : lut5Addr pins < 32 := by
  unfold lut5Addr
  cases pins 0 <;> cases pins 1 <;> cases pins 2 <;> cases pins 3 <;> cases pins 4 <;> decide

def lut6LoPins (pins : Fin 6 → Bool) : Fin 5 → Bool := fun i => pins ⟨i.val, by omega⟩

theorem lut6_dual_lut5_shannon_equiv (init : Nat) (pins : Fin 6 → Bool) :
    evalLut6 init pins =
      if pins 5 then evalLut5 (init >>> 32) (lut6LoPins pins)
      else evalLut5 (init % 2 ^ 32) (lut6LoPins pins) := by
  have haddr : lut6Addr pins = lut5Addr (lut6LoPins pins) + (if pins 5 then 32 else 0) := rfl
  unfold evalLut6 evalLut5; rw [haddr]
  cases pins 5
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.testBit_mod_two_pow]
    simp [lut5Addr_lt_32 (lut6LoPins pins)]
  · simp only [↓reduceIte, Nat.testBit_shiftRight]; congr 1; omega

-- Section 2: Kintex-7 RAMB36E1 (BRAM) & DSP48E1 Synchronous Primitives

inductive BramWriteMode where
  | readFirst
  | writeFirst
  deriving DecidableEq, Repr

structure Bram36State where
  mem : Nat → Nat
  dout : Nat

structure Bram36Input where
  en : Bool
  we : Bool
  rst : Bool
  addr : Nat
  din : Nat
  mode : BramWriteMode

/-- Cycle-accurate Kintex-7 `RAMB36E1` single-port synchronous transition. -/
def bram36Step (st : Bram36State) (inp : Bram36Input) : Bram36State :=
  if !inp.en then st
  else
    let oldVal := st.mem inp.addr
    let nextMem :=
      if inp.we then fun a => if a == inp.addr then inp.din else st.mem a else st.mem
    let nextDout :=
      if inp.rst then 0
      else match inp.mode with
        | .readFirst => oldVal
        | .writeFirst => if inp.we then inp.din else oldVal
    { mem := nextMem, dout := nextDout }

theorem bram36_ce_hold (st : Bram36State) (inp : Bram36Input) (h : inp.en = false) :
    bram36Step st inp = st := by simp [bram36Step, h]

theorem bram36_read_first_returns_old (st : Bram36State) (inp : Bram36Input)
    (hen : inp.en = true) (hrst : inp.rst = false) (hm : inp.mode = .readFirst) :
    (bram36Step st inp).dout = st.mem inp.addr := by simp [bram36Step, hen, hrst, hm]

theorem bram36_write_first_forwards_din (st : Bram36State) (inp : Bram36Input)
    (hen : inp.en = true) (hwe : inp.we = true) (hrst : inp.rst = false)
    (hm : inp.mode = .writeFirst) :
    (bram36Step st inp).dout = inp.din := by simp [bram36Step, hen, hwe, hrst, hm]

theorem bram36_write_frame_untouched (st : Bram36State) (inp : Bram36Input)
    (a : Nat) (hne : a ≠ inp.addr) :
    (bram36Step st inp).mem a = st.mem a := by
  unfold bram36Step; cases inp.en <;> cases inp.we <;> simp [hne]

/-- 48-bit Kintex-7 `DSP48E1` arithmetic mask. -/
def mask48 (x : Nat) : Nat := x % 2 ^ 48

structure Dsp48Config where
  useMreg : Bool
  usePreg : Bool

structure Dsp48State where
  mreg : Nat
  preg : Nat

structure Dsp48Input where
  a : Nat
  b : Nat
  rstm : Bool
  rstp : Bool
  cem : Bool
  cep : Bool

/-- Cycle-accurate Kintex-7 `DSP48E1` multiply-accumulate transition. -/
def dsp48Step (cfg : Dsp48Config) (st : Dsp48State) (inp : Dsp48Input) : Dsp48State :=
  let prod := mask48 (inp.a * inp.b)
  let nextM := if inp.rstm then 0 else if inp.cem then prod else st.mreg
  let mulOut := if cfg.useMreg then st.mreg else prod
  let nextP :=
    if inp.rstp then 0 else if inp.cep then mask48 (mulOut + st.preg) else st.preg
  { mreg := nextM, preg := nextP }

theorem dsp48_reset_clears_p (cfg : Dsp48Config) (st : Dsp48State) (inp : Dsp48Input)
    (hrst : inp.rstp = true) : (dsp48Step cfg st inp).preg = 0 := by simp [dsp48Step, hrst]

theorem dsp48_mac_one_cycle (st : Dsp48State) (inp : Dsp48Input)
    (hrst : inp.rstp = false) (hcep : inp.cep = true) :
    (dsp48Step { useMreg := false, usePreg := true } st inp).preg =
      mask48 (inp.a * inp.b + st.preg) := by
  simp [dsp48Step, mask48, hrst, hcep, Nat.mod_add_mod]

theorem dsp48_pipelined_mac_two_cycle (st : Dsp48State) (i0 i1 : Dsp48Input)
    (hrm0 : i0.rstm = false) (hcm0 : i0.cem = true)
    (hrp1 : i1.rstp = false) (hcp1 : i1.cep = true) :
    let cfg : Dsp48Config := { useMreg := true, usePreg := true }
    let st1 := dsp48Step cfg st i0
    (dsp48Step cfg st1 i1).preg = mask48 (i0.a * i0.b + st1.preg) := by
  simp [dsp48Step, mask48, hrm0, hcm0, hrp1, hcp1, Nat.mod_add_mod]

-- Section 3: Kintex-7 FDRE Flip-Flop & Leiserson-Saxe Register Retiming

/-- Kintex-7 `FDRE` synchronous flip-flop: synchronous reset `R` overrides `CE`. -/
def fdreStep (ce r d q : Bool) : Bool := if r then false else if ce then d else q

theorem fdre_reset_overrides_ce (ce d q : Bool) : fdreStep ce true d q = false := rfl
theorem fdre_ce_hold (d q : Bool) : fdreStep false false d q = q := rfl

structure SdfEdge where
  src : Nat
  dst : Nat
  delay : Nat
  deriving DecidableEq, Repr

/-- Retimed register count `w_r(e) = w(e) + r(dst) - r(src)`. -/
def retimedDelay (r : Nat → Int) (e : SdfEdge) : Int := (e.delay : Int) + r e.dst - r e.src

/-- A retiming potential `r` is legal iff every edge keeps non-negative registers. -/
def RetimingLegal (r : Nat → Int) (edges : List SdfEdge) : Prop :=
  ∀ e ∈ edges, 0 ≤ retimedDelay r e

inductive IsPath : List SdfEdge → Nat → Nat → Prop where
  | nil (u : Nat) : IsPath [] u u
  | cons (e : SdfEdge) (es : List SdfEdge) (v : Nat) :
      IsPath es e.dst v → IsPath (e :: es) e.src v

def pathOrigDelay : List SdfEdge → Int
  | [] => 0
  | e :: es => (e.delay : Int) + pathOrigDelay es

def pathRetimedDelay (r : Nat → Int) : List SdfEdge → Int
  | [] => 0
  | e :: es => retimedDelay r e + pathRetimedDelay r es

/-- Leiserson-Saxe telescoping theorem: retimed delay along any path `u ~> v`
    equals `origDelay + r(v) - r(u)`. -/
theorem retiming_path_delay_telescope (r : Nat → Int) :
    ∀ {p u v}, IsPath p u v → pathRetimedDelay r p = pathOrigDelay p + r v - r u
  | [], _, _, .nil _ => by simp [pathRetimedDelay, pathOrigDelay]
  | _ :: _, _, _, .cons _ _ _ htail => by
    have ih := retiming_path_delay_telescope r htail
    simp only [pathRetimedDelay, pathOrigDelay, retimedDelay, ih]; omega

/-- Cycle-delay invariance: every feedback loop preserves its exact register count. -/
theorem retiming_cycle_delay_invariant (r : Nat → Int) {p u} (hc : IsPath p u u) :
    pathRetimedDelay r p = pathOrigDelay p := by
  have h := retiming_path_delay_telescope r hc; omega

/-- I/O latency preservation: boundary-pinned retimings (`r(src) = r(dst) = 0`)
    preserve exact cycle latency along every input-to-output path. -/
theorem retiming_io_latency_preserving (r : Nat → Int) {p src dst}
    (hp : IsPath p src dst) (hsrc : r src = 0) (hdst : r dst = 0) :
    pathRetimedDelay r p = pathOrigDelay p := by
  have h := retiming_path_delay_telescope r hp; omega

/-- Stream semantics of pushing a combinational node `f` across one FDRE stage. -/
def streamRegAfter {α β : Type} (f : α → β) (init : β) (xs : Nat → α) : Nat → β
  | 0 => init
  | t + 1 => f (xs t)

def streamRegBefore {α β : Type} (f : α → β) (init : α) (xs : Nat → α) : Nat → β
  | 0 => f init
  | t + 1 => f (xs t)

theorem fdre_retiming_stream_equiv {α β : Type} (f : α → β) (init : α) (xs : Nat → α) :
    ∀ t, streamRegAfter f (f init) xs t = streamRegBefore f init xs t
  | 0 => rfl
  | _ + 1 => rfl

-- Section 4: Conflict-Free CLB/PIP Routing & Master SDF Bisimulation

structure WireId where
  tileX : Nat
  tileY : Nat
  wire : Nat
  deriving DecidableEq, Repr

structure Pip where
  src : WireId
  dst : WireId
  deriving DecidableEq, Repr

structure NetRoute where
  netId : Nat
  srcWire : WireId
  pips : List Pip
  deriving DecidableEq, Repr

/-- A PIP route drives wire `w` if some programmed PIP in `nr.pips` terminates at `w`. -/
def routeDrives (nr : NetRoute) (w : WireId) : Bool := nr.pips.any (fun p => p.dst == w)

/-- No two distinct nets drive the same CLB switch-matrix destination wire. -/
def PipConflictFree (routes : List NetRoute) : Prop :=
  ∀ r1 ∈ routes, ∀ r2 ∈ routes, ∀ w,
    routeDrives r1 w = true → routeDrives r2 w = true → r1.netId = r2.netId

/-- Deterministic routing fabric evaluation: delivers the unique net driver to `w`. -/
def evalFabric (routes : List NetRoute) (drv : WireId → Bool) (w : WireId) : Bool :=
  match routes.find? (fun nr => routeDrives nr w) with
  | some nr => drv nr.srcWire
  | none => drv w

/-- Under `PipConflictFree` and unique per-net source pins, any route driving `w`
    determines `evalFabric` uniquely, independent of routing-table order. -/
theorem conflict_free_routing_unique (routes : List NetRoute) (drv : WireId → Bool)
    (hcf : PipConflictFree routes)
    (hsrc : ∀ r1 ∈ routes, ∀ r2 ∈ routes, r1.netId = r2.netId → r1.srcWire = r2.srcWire)
    (nr : NetRoute) (hnr : nr ∈ routes) (w : WireId) (hd : routeDrives nr w = true) :
    evalFabric routes drv w = drv nr.srcWire := by
  unfold evalFabric
  cases hfind : routes.find? (fun r => routeDrives r w) with
  | none => have := List.find?_eq_none.mp hfind nr hnr; simp [hd] at this
  | some found =>
    have hmem : found ∈ routes := List.mem_of_find?_eq_some hfind
    have hdrv : routeDrives found w = true := List.find?_some (p := fun r => routeDrives r w) hfind
    have hsw := hsrc found hmem nr hnr (hcf found hmem nr hnr w hdrv hd)
    simp [hsw]

/-- Order-invariance: two conflict-free routing tables with identical routes evaluate identically. -/
theorem conflict_free_routing_order_invariant (rs1 rs2 : List NetRoute) (drv : WireId → Bool)
    (hcf1 : PipConflictFree rs1)
    (hsrc1 : ∀ r1 ∈ rs1, ∀ r2 ∈ rs1, r1.netId = r2.netId → r1.srcWire = r2.srcWire)
    (hmem : ∀ r, r ∈ rs1 ↔ r ∈ rs2) (w : WireId) :
    evalFabric rs1 drv w = evalFabric rs2 drv w := by
  have hcf2 : PipConflictFree rs2 := fun r1 h1 r2 h2 =>
    hcf1 r1 ((hmem r1).mpr h1) r2 ((hmem r2).mpr h2)
  have hsrc2 : ∀ r1 ∈ rs2, ∀ r2 ∈ rs2, r1.netId = r2.netId → r1.srcWire = r2.srcWire :=
    fun r1 h1 r2 h2 => hsrc1 r1 ((hmem r1).mpr h1) r2 ((hmem r2).mpr h2)
  cases hfind : rs1.find? (fun r => routeDrives r w) with
  | some nr =>
    have h1 : nr ∈ rs1 := List.mem_of_find?_eq_some hfind
    have hd : routeDrives nr w = true := List.find?_some (p := fun r => routeDrives r w) hfind
    rw [conflict_free_routing_unique rs1 drv hcf1 hsrc1 nr h1 w hd]
    rw [conflict_free_routing_unique rs2 drv hcf2 hsrc2 nr ((hmem nr).mp h1) w hd]
  | none =>
    have hnone2 : rs2.find? (fun r => routeDrives r w) = none :=
      List.find?_eq_none.mpr fun r hr => List.find?_eq_none.mp hfind r ((hmem r).mpr hr)
    simp [evalFabric, hfind, hnone2]

/-- Synchronous Dataflow (SDF) 6-input single-bit registered cell specification. -/
structure SdfCell where
  comb : (Fin 6 → Bool) → Bool
  initQ : Bool

def sdfStep (cell : SdfCell) (q : Bool) (inp : Fin 5 → Bool) (ce r : Bool) : Bool :=
  let pins : Fin 6 → Bool := fun i => if h : i.val < 5 then inp ⟨i.val, h⟩ else q
  fdreStep ce r (cell.comb pins) q

def sdfRun (cell : SdfCell) (inps : Nat → Fin 5 → Bool) (ces rs : Nat → Bool) : Nat → Bool
  | 0 => cell.initQ
  | t + 1 => sdfStep cell (sdfRun cell inps ces rs t) (inps t) (ces t) (rs t)

/-- Compiled OpenXC7 Kintex-7 CLB slice: LUT6 `INIT` + PIP-routed 6 pins + FDRE. -/
structure OpenXc7Slice where
  lutInit : Nat
  pinWires : Fin 6 → WireId
  routes : List NetRoute
  initQ : Bool

def xc7Step (sl : OpenXc7Slice) (drv : WireId → Bool) (q : Bool) (ce r : Bool) : Bool :=
  let pins : Fin 6 → Bool := fun i => evalFabric sl.routes drv (sl.pinWires i)
  fdreStep ce r (evalLut6 sl.lutInit pins) q

def xc7Run (sl : OpenXc7Slice) (drvs : Nat → Bool → WireId → Bool)
    (ces rs : Nat → Bool) : Nat → Bool
  | 0 => sl.initQ
  | t + 1 => let q := xc7Run sl drvs ces rs t; xc7Step sl (drvs t q) q (ces t) (rs t)

/-- Synchronous reset erases arbitrary power-on state `initQ` on the next clock edge. -/
theorem openxc7_slice_reset_erases_x (sl : OpenXc7Slice)
    (drvs : Nat → Bool → WireId → Bool) (ces rs : Nat → Bool) (t : Nat) (hr : rs t = true) :
    xc7Run sl drvs ces rs (t + 1) = false := by simp [xc7Run, xc7Step, fdreStep, hr]

/-- Master Cycle-Accurate Soundness Theorem: LUT6 mapping + conflict-free CLB/PIP
    routing + FDRE register update simulate the SDF cell identically at every cycle `t`. -/
theorem openxc7_lut6_pip_fdre_sdf_bisim
    (cell : SdfCell) (sl : OpenXc7Slice)
    (hinit : sl.lutInit = compileToLut6Init cell.comb) (hq0 : sl.initQ = cell.initQ)
    (hcf : PipConflictFree sl.routes)
    (hsrc : ∀ r1 ∈ sl.routes, ∀ r2 ∈ sl.routes, r1.netId = r2.netId → r1.srcWire = r2.srcWire)
    (inps : Nat → Fin 5 → Bool) (ces rs : Nat → Bool) (drvs : Nat → Bool → WireId → Bool)
    (hroute : ∀ t q (i : Fin 6),
      ∃ nr ∈ sl.routes, routeDrives nr (sl.pinWires i) = true ∧
        drvs t q nr.srcWire = (if h : i.val < 5 then inps t ⟨i.val, h⟩ else q)) :
    ∀ t, xc7Run sl drvs ces rs t = sdfRun cell inps ces rs t
  | 0 => hq0
  | t + 1 => by
    have ih := openxc7_lut6_pip_fdre_sdf_bisim cell sl hinit hq0 hcf hsrc inps ces rs drvs hroute t
    simp only [xc7Run, sdfRun, xc7Step, sdfStep, ih, hinit]
    have hpins :
        (fun i : Fin 6 => evalFabric sl.routes (drvs t (sdfRun cell inps ces rs t)) (sl.pinWires i)) =
        (fun i : Fin 6 => if h : i.val < 5 then inps t ⟨i.val, h⟩ else sdfRun cell inps ces rs t) := by
      funext i
      rcases hroute t (sdfRun cell inps ces rs t) i with ⟨nr, hmem, hdrv, hval⟩
      rw [conflict_free_routing_unique sl.routes _ hcf hsrc nr hmem (sl.pinWires i) hdrv, hval]
    rw [hpins, evalLut6_compileToLut6Init]

-- Section 5: Counterexamples (CE1-CE4) & Kernel-Checked Executable Witnesses

/-- CE1: PIP driver contention breaks routing order-invariance. -/
theorem ce1_pip_contention_breaks_determinism :
    let wA : WireId := ⟨0, 0, 1⟩; let wB : WireId := ⟨0, 0, 2⟩; let wS : WireId := ⟨0, 0, 9⟩
    let rA : NetRoute := ⟨1, wA, [⟨wA, wS⟩]⟩; let rB : NetRoute := ⟨2, wB, [⟨wB, wS⟩]⟩
    evalFabric [rA, rB] (fun w => w == wA) wS ≠ evalFabric [rB, rA] (fun w => w == wA) wS := by
  decide

/-- CE2: An illegal retiming produces a negative (non-causal) edge register count. -/
theorem ce2_illegal_retiming_negative_delay :
    retimedDelay (fun u => if u == 0 then 1 else 0) ⟨0, 1, 0⟩ < 0 := by decide

/-- CE3: Flipping bit 0 of a LUT6 `INIT` breaks equivalence on all-false inputs. -/
theorem ce3_lut6_init_mismatch_breaks_equiv :
    let f : (Fin 6 → Bool) → Bool := fun _ => false
    evalLut6 (compileToLut6Init f + 1) (fun _ => false) ≠ f (fun _ => false) := by decide

/-- CE4: `READ_FIRST` and `WRITE_FIRST` BRAM modes diverge on simultaneous R/W. -/
theorem ce4_bram_mode_divergence :
    let st : Bram36State := { mem := fun _ => 42, dout := 0 }
    let iRF : Bram36Input := ⟨true, true, false, 3, 99, .readFirst⟩
    let iWF : Bram36Input := ⟨true, true, false, 3, 99, .writeFirst⟩
    (bram36Step st iRF).dout ≠ (bram36Step st iWF).dout := by decide

/-- Executable kernel-checked witness: 6-input parity mapped to Kintex-7 LUT6. -/
def parity6 (pins : Fin 6 → Bool) : Bool :=
  xor (xor (xor (pins 0) (pins 1)) (xor (pins 2) (pins 3))) (xor (pins 4) (pins 5))

theorem witness_parity6_lut6_init :
    compileToLut6Init parity6 = 0x6996966996696996 := by decide

theorem witness_dsp48_mac_exec :
    let cfg : Dsp48Config := ⟨true, true⟩
    let s0 : Dsp48State := ⟨0, 10⟩
    let i0 : Dsp48Input := ⟨7, 6, false, false, true, true⟩
    let i1 : Dsp48Input := ⟨3, 4, false, false, true, true⟩
    (dsp48Step cfg (dsp48Step cfg s0 i0) i1).preg = 52 := by rfl

end OpenXc7Kintex7Lut6BramDspRoutingSound
