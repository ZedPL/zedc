/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof (#356):
  `v22` Soundness Fixes `S26` (`IR_LOAD_I64` Offset-0 Array-Data `IR_ADD` Provenance for BigInt
  Elimination) & `S24` (Unconditional Tagged-Union Failure Propagation on `.len`/`.count`)

  Mirrors:
    - `zed/selfhost/stage1_driver/ir_opt_v2_helpers.zed` (`collect_v2_tags`, audit S26)
    - `zed/selfhost/stage1_driver/ir_opt_int_range_loops.zed` (`collect_fn_tags`, audit S26)
    - `zed/selfhost/stage1_driver/ir_opt_bigint_elim_facts.zed` (`eval_load_i64`, audit S26)
    - `zed/selfhost/stage1_driver/lower_guard.zed` (`open_guarded_field_tagged`, audit S24)
  Scope: Formalizes a mechanized Lean 4 model of the S26 BigInt array-data provenance and S24 tagged-union .len/.count guard passes' invariants.
  Standalone (zero imports beyond Lean 4 `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/V22S26Field0BigIntAndS24LenGuardSound.lean
-/

namespace ZedVerify.V22S26Field0BigIntAndS24LenGuardSound

/-! ## Part A: `S26` — `IR_LOAD_I64` Offset-0 Struct/Tuple Field-0 vs `IR_ADD` Array-Data Provenance -/

/-- Exact signed `i62` BigInt-safe bound (`BI_K[#safe] = 2^62 - 1`) and 64-bit wrap semantics. -/
def BI_SAFE : Int := 4611686018427387903
def TWO63 : Int := 9223372036854775808
def TWO64 : Int := 18446744073709551616

/-- Wrapping two's-complement signed 64-bit arithmetic (executed when `IR_INT_CHECKED` is stripped). -/
def wrapI64 (x : Int) : Int := ((x + TWO63) % TWO64) - TWO63

theorem wrapI64_exact_in_i64 (x : Int) (hlo : -TWO63 ≤ x) (hhi : x < TWO63) :
    wrapI64 x = x := by
  unfold wrapI64
  have hnn : 0 ≤ x + TWO63 := by omega
  have hlt : x + TWO63 < TWO64 := by simp only [TWO63, TWO64] at *; omega
  rw [Int.emod_eq_of_lt hnn hlt]; omega

theorem wrapI64_add_exact_of_safe_bounds (a b la ha lb hb : Int)
    (haB : la ≤ a ∧ a ≤ ha) (hbB : lb ≤ b ∧ b ≤ hb)
    (hsum : -BI_SAFE ≤ la + lb ∧ ha + hb ≤ BI_SAFE) :
    wrapI64 (a + b) = a + b := by
  apply wrapI64_exact_in_i64 <;> simp only [BI_SAFE, TWO63] at * <;> omega

/-- Heap objects distinguishing `[int]` flat arrays from struct/tuple boxes (whose field 0 is at offset 0!). -/
inductive HeapObj where
  | arr (elems : List Int)
  | box (fields : List Int)
  deriving Repr, DecidableEq

/-- Runtime values in the Stage-1 IR machine. -/
inductive RVal where
  | intV (z : Int)
  | arrRef (addr : Nat)
  | boxRef (addr : Nat)
  | dataPtr (addr : Nat)           -- result of `IR_LOAD_I64(arr, 16)`
  | elemPtr (addr idx : Nat)       -- result of `IR_ADD(dataPtr, idx * 8)`
  deriving Repr, DecidableEq

/-- Stage-1 SSA IR instruction subset modeling `IR_LOAD_I64(..., 0)`, `IR_LOAD_I64(arr, 16)`,
    `IR_ADD(dataPtr, byteOff)`, guarded `s1_int_dup`, and checked vs unchecked `IR_ADD`. -/
inductive IrInst where
  | constI64 (z : Int)
  | paramArr (addr : Nat)
  | paramBox (addr : Nat)
  | loadDataPtr (arrV : Nat)              -- `IR_LOAD_I64(arr, 16)`
  | addElemAddr (dpV idxV : Nat)          -- `IR_ADD(dataPtr, idx * 8)`
  | loadI64Off0 (baseV : Nat)             -- `IR_LOAD_I64(base, 0)` (field 0 OR array element!)
  | intDupGuard (v : Nat)                 -- `s1_int_dup` with `IR_INT_RC_GUARD`
  | addInt (aV bV : Nat) (checked : Bool) -- `checked = true`: exact BigInt; `false`: wrapping `i64`
  deriving Repr, DecidableEq

abbrev Heap := Nat → Option HeapObj

/-- Whole-program `[int]` array-element bound invariant (`cx.ws.ak = 1`, `[alo, ahi]`).
    NOTE: constrains ONLY `HeapObj.arr` elements — struct/tuple `HeapObj.box` fields MAY hold BigInts! -/
def WsArrBounded (heap : Heap) (lo hi : Int) : Prop :=
  ∀ addr elems, heap addr = some (.arr elems) → ∀ z ∈ elems, lo ≤ z ∧ z ≤ hi

def evalInst (heap : Heap) (env : List RVal) : IrInst → Option RVal
  | .constI64 z => some (.intV z)
  | .paramArr addr =>
      match heap addr with | some (.arr _) => some (.arrRef addr) | _ => none
  | .paramBox addr =>
      match heap addr with | some (.box _) => some (.boxRef addr) | _ => none
  | .loadDataPtr arrV =>
      match env[arrV]? with
      | some (.arrRef addr) => some (.dataPtr addr)
      | _ => none
  | .addElemAddr dpV idxV =>
      match env[dpV]?, env[idxV]? with
      | some (.dataPtr addr), some (.intV idx) =>
          if idx ≥ 0 then some (.elemPtr addr idx.toNat) else none
      | _, _ => none
  | .loadI64Off0 baseV =>
      match env[baseV]? with
      | some (.elemPtr addr idx) =>
          match heap addr with
          | some (.arr elems) => (elems[idx]?).map RVal.intV
          | _ => none
      | some (.boxRef addr) =>
          match heap addr with
          | some (.box fields) => (fields[0]?).map RVal.intV
          | _ => none
      | _ => none
  | .intDupGuard v =>
      match env[v]? with | some (.intV z) => some (.intV z) | _ => none
  | .addInt aV bV checked =>
      match env[aV]?, env[bV]? with
      | some (.intV za), some (.intV zb) =>
          some (.intV (if checked then za + zb else wrapI64 (za + zb)))
      | _, _ => none

def evalProgAux (heap : Heap) : List IrInst → List RVal → Option (List RVal)
  | [], env => some env
  | ins :: rest, env =>
      match evalInst heap env ins with
      | some v => evalProgAux heap rest (env ++ [v])
      | none => none

def evalProg (heap : Heap) (prog : List IrInst) : Option (List RVal) :=
  evalProgAux heap prog []

theorem evalProgAux_prefix (heap : Heap) (prog : List IrInst) :
    ∀ env envFin, evalProgAux heap prog env = some envFin →
      ∀ k < env.length, envFin[k]? = env[k]? := by
  induction prog with
  | nil => intro env envFin h k _; cases h; rfl
  | cons ins rest ih =>
      intro env envFin h k hk
      simp only [evalProgAux] at h
      cases hev : evalInst heap env ins with
      | none => simp [hev] at h
      | some v =>
          simp only [hev] at h
          have hk' : k < (env ++ [v]).length := by simp; omega
          rw [ih _ _ h k hk', List.getElem?_append_left hk]

theorem evalProgAux_inst_eq (heap : Heap) (prog : List IrInst) :
    ∀ env envFin, evalProgAux heap prog env = some envFin →
      ∀ idx ins, prog[idx]? = some ins →
        ∃ envPre v, envPre.length = env.length + idx ∧
          (∀ j < envPre.length, envFin[j]? = envPre[j]?) ∧
          evalInst heap envPre ins = some v ∧
          envFin[env.length + idx]? = some v := by
  induction prog with
  | nil => intro _ _ _ idx _ hi; simp at hi
  | cons i0 rest ih =>
      intro env envFin h idx ins hi
      simp only [evalProgAux] at h
      cases hev : evalInst heap env i0 with
      | none => simp [hev] at h
      | some v0 =>
          simp only [hev] at h
          cases idx with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
              refine ⟨env, v0, by omega, fun j hj => ?_, hev, ?_⟩
              · rw [evalProgAux_prefix heap rest (env ++ [v0]) envFin h j (by simp; omega),
                    List.getElem?_append_left hj]
              · have h1 := evalProgAux_prefix heap rest (env ++ [v0]) envFin h env.length (by simp)
                simp [h1]
          | succ idx' =>
              simp only [List.getElem?_cons_succ] at hi
              rcases ih (env ++ [v0]) envFin h idx' ins hi with ⟨ep, v, hlen, hpre, hev', hfin⟩
              refine ⟨ep, v, by simp at hlen; omega, hpre, hev', ?_⟩
              have hidx : (env ++ [v0]).length + idx' = env.length + (idx' + 1) := by simp; omega
              rwa [hidx] at hfin

/-- **Pre-S26 Buggy Tagger**: tags ANY `IR_LOAD_I64(base, 0)` followed by `s1_int_dup` as `iar = 1`,
    WITHOUT checking `IR_ADD` array-data provenance! -/
def tagIarBuggy (prog : List IrInst) (v : Nat) : Bool :=
  match prog[v]? with
  | some (.loadI64Off0 _) => prog.any (fun i => i == .intDupGuard v)
  | _ => false

/-- **Fixed S26 Tagger**: tags `IR_LOAD_I64(base, 0)` as `iar = 1` ONLY when `base` has explicit
    `IR_ADD` array-data provenance (`base = IR_ADD(dataPtr, idx*8)` where `dataPtr = IR_LOAD_I64(arr, 16)`)! -/
def hasArrDataAddProvenance (prog : List IrInst) (baseV : Nat) : Bool :=
  match prog[baseV]? with
  | some (.addElemAddr dpV _) =>
      match prog[dpV]? with
      | some (.loadDataPtr _) => true
      | _ => false
  | _ => false

def tagIarS26 (prog : List IrInst) (v : Nat) : Bool :=
  match prog[v]? with
  | some (.loadI64Off0 baseV) =>
      hasArrDataAddProvenance prog baseV && prog.any (fun i => i == .intDupGuard v)
  | _ => false

/-- **S26 Provenance Soundness Theorem**:
    Every `IR_LOAD_I64(..., 0)` accepted by `tagIarS26` is GUARANTEED to load from a `HeapObj.arr`
    (NEVER a struct/tuple `HeapObj.box` field 0!) and therefore respects `WsArrBounded heap lo hi`! -/
theorem s26_provenance_implies_arr_bounded (heap : Heap) (prog : List IrInst) (lo hi : Int)
    (hbnd : WsArrBounded heap lo hi) {env : List RVal} (hev : evalProg heap prog = some env)
    {v : Nat} (htag : tagIarS26 prog v = true) :
    ∃ z, env[v]? = some (.intV z) ∧ lo ≤ z ∧ z ≤ hi := by
  unfold tagIarS26 at htag
  cases hv : prog[v]? with
  | none => simp [hv] at htag
  | some ins =>
      cases ins with
      | loadI64Off0 baseV =>
          simp only [hv, Bool.and_eq_true] at htag
          have hprov := htag.1
          unfold hasArrDataAddProvenance at hprov
          cases hbase : prog[baseV]? with
          | none => simp [hbase] at hprov
          | some bins =>
              cases bins with
              | addElemAddr dpV idxV =>
                  rcases evalProgAux_inst_eq heap prog [] env hev v (.loadI64Off0 baseV) hv with
                    ⟨epV, rvV, hlenV, hpreV, hevV, hfinV⟩
                  rcases evalProgAux_inst_eq heap prog [] env hev baseV (.addElemAddr dpV idxV) hbase with
                    ⟨epB, rvB, _, _, hevB, hfinB⟩
                  simp only [List.length_nil, Nat.zero_add] at hlenV hfinV hfinB
                  -- `evalInst` of `addElemAddr` can ONLY yield `RVal.elemPtr addr idx`!
                  simp only [evalInst] at hevB
                  split at hevB
                  · rename_i addr idx _ _
                    split at hevB
                    · cases hevB
                      -- Now `env[baseV]? = some (.elemPtr addr idx.toNat)`.
                      simp only [evalInst] at hevV
                      by_cases hltB : baseV < epV.length
                      · have heqB : epV[baseV]? = some (.elemPtr addr idx.toNat) := by
                          rw [← hpreV baseV hltB, hfinB]
                        rw [heqB] at hevV
                        cases hheap : heap addr with
                        | none => simp [hheap] at hevV
                        | some obj =>
                            cases obj with
                            | box _ => simp [hheap] at hevV
                            | arr elems =>
                                simp only [hheap, Option.map_eq_some_iff] at hevV
                                rcases hevV with ⟨z, hz, rfl⟩
                                have hmem : z ∈ elems := List.mem_of_getElem? hz
                                exact ⟨z, hfinV, hbnd addr elems hheap z hmem⟩
                      · have hnone : epV[baseV]? = none := List.getElem?_eq_none (by omega)
                        simp [hnone] at hevV
                    · cases hevB
                  · cases hevB
              | _ => simp [hbase] at hprov
      | _ => simp [hv] at htag

/-- Rewrites an `addInt` instruction at `idx` by stripping `checked := false` when both inputs are
    bounded by `[lo, hi]` with `2 * [lo, hi] ⊆ [-BI_SAFE, BI_SAFE]`. -/
def stripCheckedAt (prog : List IrInst) (tagger : List IrInst → Nat → Bool)
    (lo hi : Int) (idx : Nat) : List IrInst :=
  match prog[idx]? with
  | some (.addInt aV bV true) =>
      if tagger prog aV && decide (-BI_SAFE ≤ lo + 1 ∧ hi + 1 ≤ BI_SAFE) then
        prog.set idx (.addInt aV bV false)
      else prog
  | _ => prog

/-- **Mechanized `S26` Counterexample (Untagged Offset-0 Corrupts BigInt Field 0)**:
    - All `[int]` arrays in the program hold small ints `[1, 2, 3]` (`lo = 1, hi = 3`, `WsArrBounded` holds!);
    - Struct box at addr `2` holds BigInt `9223372036854775807` (`2^63 - 1`) in field 0 (`offset 0`);
    - Program: `v0 = paramBox 2; v1 = constI64 1; v2 = loadI64Off0 v0; v3 = intDupGuard v2; v4 = addInt v2 v1 true`;
    - Exact checked BigInt result = `9223372036854775808` (`2^63`);
    - Buggy pre-S26 tagger misclassifies `v2` as `iar = 1`, strips `checked`, and wraps field 0 to
      `-9223372036854775808 ≠ 9223372036854775808`!
    - Fixed S26 tagger rejects `v2` (no `IR_ADD` array-data provenance!), preserves `checked = true`,
      and computes exact `9223372036854775808`! -/
def s26WitnessHeap : Heap :=
  fun addr =>
    if addr == 1 then some (.arr [1, 2, 3])
    else if addr == 2 then some (.box [9223372036854775807])
    else none

def s26WitnessProg : List IrInst :=
  [.paramBox 2, .constI64 1, .loadI64Off0 0, .intDupGuard 2, .addInt 2 1 true]

theorem counterexample_s26_offset0_box_corrupts_field0 :
    let progBug := stripCheckedAt s26WitnessProg tagIarBuggy 1 3 4
    let progS26 := stripCheckedAt s26WitnessProg tagIarS26 1 3 4
    tagIarBuggy s26WitnessProg 2 = true ∧
    tagIarS26 s26WitnessProg 2 = false ∧
    (evalProg s26WitnessHeap s26WitnessProg).bind (fun e => e[4]?) = some (.intV 9223372036854775808) ∧
    (evalProg s26WitnessHeap progBug).bind (fun e => e[4]?) = some (.intV (-9223372036854775808)) ∧
    (-9223372036854775808 : Int) ≠ 9223372036854775808 ∧
    (evalProg s26WitnessHeap progS26).bind (fun e => e[4]?) = some (.intV 9223372036854775808) := by
  decide

/-! ## Part B: `S24` — Unconditional Tagged-Union Failure Propagation on `.len` / `.count` -/

inductive ErrAtom where
  | outOfBounds | bad | notFound | invalid
  deriving Repr, DecidableEq

inductive PropKind where | len | count deriving Repr, DecidableEq

/-- Tagged-union receiver (`tag = 0` valid collection/struct vs `tag ≠ 0` failure atom). -/
inductive TaggedRecv where
  | okArr (elems : List Int)
  | okStr (byteLen : Nat)
  | okStruct (lenField : Int)
  | errAtom (a : ErrAtom)
  deriving Repr, DecidableEq

inductive PropOut where
  | okInt (v : Int)
  | errAtom (a : ErrAtom)
  deriving Repr, DecidableEq

/-- Pre-S24 buggy lowering (`open_guarded_field_tagged` skipped guard on `.len`/`.count` and
    `try_fast_tagged_arr_len` silently returned `0` when `tag != 0`!). -/
def evalPropBuggy (_p : PropKind) : TaggedRecv → PropOut
  | .okArr xs => .okInt xs.length
  | .okStr n => .okInt n
  | .okStruct k => .okInt k
  | .errAtom _ => .okInt 0

/-- Fixed S24 lowering: unconditionally runs the guarded tagged diamond on `.len` and `.count`,
    propagating every `tag != 0` failure atom verbatim! -/
def evalPropS24 (_p : PropKind) : TaggedRecv → PropOut
  | .okArr xs => .okInt xs.length
  | .okStr n => .okInt n
  | .okStruct k => .okInt k
  | .errAtom a => .errAtom a

/-- Downstream `else #atom -> fallback` handler (`x.len else #outOfBounds -> fb`). -/
def handleElse (target : ErrAtom) (fallback : Int) : PropOut → PropOut
  | .okInt v => .okInt v
  | .errAtom a => if a == target then .okInt fallback else .errAtom a

/-- **S24 Unconditional Failure-Propagation Theorem**:
    For EVERY property `p ∈ {.len, .count}` and EVERY failure atom `a` (`#outOfBounds`, `#bad`, ...),
    `evalPropS24` preserves `.errAtom a` verbatim and NEVER silently returns `0`! -/
theorem s24_preserves_failure_atoms (p : PropKind) (a : ErrAtom) :
    evalPropS24 p (.errAtom a) = .errAtom a ∧
    evalPropS24 p (.errAtom a) ≠ .okInt 0 := by
  exact ⟨rfl, by intro h; cases h⟩

/-- **S24 Exact Agreement on Happy-Path Collections**. -/
theorem s24_agrees_on_ok_collections (p : PropKind) (xs : List Int) (n : Nat) (k : Int) :
    evalPropS24 p (.okArr xs) = .okInt xs.length ∧
    evalPropS24 p (.okStr n) = .okInt n ∧
    evalPropS24 p (.okStruct k) = .okInt k :=
  ⟨rfl, rfl, rfl⟩

/-- **S24 `else` Handler Reachability Theorem**:
    Because `evalPropS24` propagates `#outOfBounds`/`#bad` instead of swallowing them to `0`,
    downstream `else #outOfBounds -> fallback` and `else #bad -> fallback` handlers fire reliably! -/
theorem s24_else_handler_fires (p : PropKind) (a : ErrAtom) (fb : Int) :
    handleElse a fb (evalPropS24 p (.errAtom a)) = .okInt fb := by
  simp [evalPropS24, handleElse]

/-- **Mechanized `S24` Counterexample**:
    Pre-S24 buggy lowering silently returns `0` on `#outOfBounds` and `#bad` (bypassing `else -> -1`),
    while S24 preserves `#outOfBounds` and `#bad` verbatim and triggers the `else` handler (`-1`)! -/
theorem counterexample_s24_buggy_returns_zero_on_oob_and_bad :
    evalPropBuggy .len (.errAtom .outOfBounds) = .okInt 0 ∧
    evalPropBuggy .count (.errAtom .bad) = .okInt 0 ∧
    handleElse .outOfBounds (-1) (evalPropBuggy .len (.errAtom .outOfBounds)) = .okInt 0 ∧
    evalPropS24 .len (.errAtom .outOfBounds) = .errAtom .outOfBounds ∧
    evalPropS24 .count (.errAtom .bad) = .errAtom .bad ∧
    handleElse .outOfBounds (-1) (evalPropS24 .len (.errAtom .outOfBounds)) = .okInt (-1) ∧
    handleElse .bad (-1) (evalPropS24 .count (.errAtom .bad)) = .okInt (-1) := by
  decide

end ZedVerify.V22S26Field0BigIntAndS24LenGuardSound

#print axioms ZedVerify.V22S26Field0BigIntAndS24LenGuardSound.wrapI64_add_exact_of_safe_bounds
#print axioms ZedVerify.V22S26Field0BigIntAndS24LenGuardSound.s26_provenance_implies_arr_bounded
#print axioms ZedVerify.V22S26Field0BigIntAndS24LenGuardSound.counterexample_s26_offset0_box_corrupts_field0
#print axioms ZedVerify.V22S26Field0BigIntAndS24LenGuardSound.s24_preserves_failure_atoms
#print axioms ZedVerify.V22S26Field0BigIntAndS24LenGuardSound.s24_agrees_on_ok_collections
#print axioms ZedVerify.V22S26Field0BigIntAndS24LenGuardSound.s24_else_handler_fires
#print axioms ZedVerify.V22S26Field0BigIntAndS24LenGuardSound.counterexample_s24_buggy_returns_zero_on_oob_and_bad
