/-
  Wave w81 — Stage 1 `E29` Two-Phase Object-Emit + Native-Link Build Contract
  and `S67` Unified Linear Bounds & Length Facts Soundness
  (`verify/lean/Stage1E29S67BuildLinkBoundsSound.lean`).

  Faithfully models and formally verifies two coupled Stage 1 compiler contracts
  from `ZedPL/zedc`:

  1. **S67 Unified Linear Bounds & Length Facts (`zed/selfhost/stage1_driver/lower_for_s53.zed`,
     `lower_guard_facts_types.zed`, `lower_guard_facts.zed`,
     `tests/audit_claude_s67_for_bounds_facts_rtg_tests.zed`)**:
     - Flow-sensitive linear bounds & length-fact propagation across `for`
       ranges (`0..<xs.len`, `0..<(xs.len - 1)`, `1..<xs.len`, `0..<(xs.len div 2)`,
       `0..=xs.len - 2`, `n = xs.len; 0..<n`), `loop` counters & `while` guards
       (`while i * 2 < cur.len`), and nested `if` guards (`if i > 0`,
       `if i == 0 else`, `if i + 1 < xs.len`).
     - `Bytes` length-dimension coincidence (`Bytes.len == Bytes.byte_len`,
       supporting `raw[i]`, `raw.get(i)`, `raw.byte_at(i)`), contrasted with
       `Utf8String` where `byte_len` never implies `char_at` bounds.
     - Linear scaling & halving (`2 * i`, `2 * i + 1`, `s.byte_len div 2`) and
       reverse indexing (`xs.len - 1 - i`, `n - 1 - i`).
     - Non-empty `for` range propagation (`for j in 0..<n` proves `n ≥ 1` and
       `2 * n ≥ 2` inside the body, ensuring `j mod n` and `j * j mod (2 * n)`
       are total — `bluestein_core`).
     - `@cryptosafe` fail-closed policy: secret-tainted indices are rejected
       even when syntactic bounds facts exist.
     - 100% `S53` fail-closed negative rejections with concrete out-of-bounds
       and divide-by-zero counterexample states.

  2. **E29 Two-Phase Object-Emit + Native-Link Build Contract
     (`zed/selfhost/stage1_driver/cli_targets.zed`, `cli_driver_core.zed`,
     `cli_test_discover.zed`, `fs_io.zed`, `main.zed`, `target_obj_router.zed`)**:
     - Phase 1 (Object / Wasm emit): validates target triples and output
       extensions (`.o`, `.obj`, `.wasm`) and emits relocatable object bytes
       (ELF64 `ET_REL`, Mach-O 64 `MH_OBJECT`, COFF64 `.obj`, or Wasm32).
     - Phase 2 (Native link + executable hygiene gate): classifies linked
       executables by binary header magic and executable type:
         * ELF64 `ET_EXEC` (`e_type = 2`) or PIE `ET_DYN` (`e_type = 3`),
         * Mach-O 64 `MH_EXECUTE` (`0xFEEDFACF` / `0xCFFAEDFE`, `filetype = 2`),
         * PE32+ (`MZ` + `PE\0\0` + `IMAGE_FILE_EXECUTABLE_IMAGE` + `0x020B`),
       while strictly rejecting relocatable objects (`ET_REL`, `MH_OBJECT`,
       raw COFF `.obj`), truncated headers, size-budget violations, and
       forbidden compiler/debug markers (`.debug_info`, `zed_codegen`, etc.).
     - POSIX `chmod(0755)` gate (`fs_io.output_bin_is_exec`): grants execute
       bits strictly to linked native executables, never to relocatable `.o`.

  Zero external dependencies (Lean 4.36 `Init` only).
  Zero `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, or
  `native_decide`. Verified under `lean --trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.Stage1E29S67BuildLinkBoundsSound

/-! =========================================================================
    PART I: S67 UNIFIED LINEAR BOUNDS & LENGTH FACTS SOUNDNESS
    ========================================================================= -/

abbrev VarId := Nat
abbrev CollId := Nat

/-- Collection kind distinguishing arrays `[T]`, byte buffers `Bytes`, and
    UTF-8 strings `Utf8String`. -/
inductive CollKind where
  | arr
  | bytes
  | utf8Str
  deriving DecidableEq, Repr

/-- Length dimension separating element/codepoint length (`.len`) from
    byte length (`.byte_len`). -/
inductive LengthDim where
  | elemLen
  | byteLen
  deriving DecidableEq, Repr

/-- Concrete runtime state for S67 bounds evaluation. -/
structure RuntimeEnv where
  vars : VarId → Int
  collKind : CollId → CollKind
  collLen : CollId → LengthDim → Nat
  /-- For `Bytes`, `.len` and `.byte_len` always coincide (`raw.len == raw.byte_len`). -/
  bytesCoincide : ∀ c, collKind c = .bytes → collLen c .elemLen = collLen c .byteLen
  /-- For `Utf8String`, codepoint length never exceeds byte length. -/
  utf8Bound : ∀ c, collKind c = .utf8Str → collLen c .elemLen ≤ collLen c .byteLen

/-- Concrete length of collection `c` along dimension `d` as an `Int`. -/
def RuntimeEnv.lenInt (env : RuntimeEnv) (c : CollId) (d : LengthDim) : Int :=
  (env.collLen c d : Int)

theorem RuntimeEnv.lenInt_nonneg (env : RuntimeEnv) (c : CollId) (d : LengthDim) :
    0 ≤ env.lenInt c d :=
  Int.natCast_nonneg (env.collLen c d)

/-- Canonicalize dimension for `Bytes` (mirrors S67 `Bytes` `len`/`byte_len`
    unification): for `Bytes`, `byteLen` and `elemLen` are interchangeable. -/
def effDim (k : CollKind) (d : LengthDim) : LengthDim :=
  match k with
  | .bytes => .elemLen
  | _ => d

theorem RuntimeEnv.lenInt_effDim (env : RuntimeEnv) (c : CollId) (d : LengthDim) :
    env.lenInt c (effDim (env.collKind c) d) = env.lenInt c d := by
  unfold effDim RuntimeEnv.lenInt
  cases hk : env.collKind c with
  | arr => rfl
  | utf8Str => rfl
  | bytes =>
    cases d with
    | elemLen => rfl
    | byteLen => exact congrArg (fun n : Nat => (n : Int)) (env.bytesCoincide c hk)

/-- Linear index expressions covered by S67. -/
inductive LinExpr where
  | const (k : Int)
  | var (v : VarId)
  | addConst (v : VarId) (off : Int)
  | scaled (scale : Nat) (v : VarId) (off : Int)
  | divConst (v : VarId) (d : Nat)
  | revFromLen (c : CollId) (dim : LengthDim) (off : Int) (v : VarId)
  | revFromVar (n : VarId) (off : Int) (v : VarId)
  deriving DecidableEq, Repr

/-- Exact runtime evaluation of a `LinExpr`. -/
def evalLin (env : RuntimeEnv) : LinExpr → Int
  | .const k => k
  | .var v => env.vars v
  | .addConst v off => env.vars v + off
  | .scaled sc v off => (sc : Int) * env.vars v + off
  | .divConst v d => if d = 0 then 0 else env.vars v / (d : Int)
  | .revFromLen c dim off v => env.lenInt c dim + off - env.vars v
  | .revFromVar n off v => env.vars n + off - env.vars v

/-- Returns `true` iff any variable read by `e` is secret-tainted. -/
def LinExpr.isSecretTainted (isSecret : VarId → Bool) : LinExpr → Bool
  | .const _ => false
  | .var v => isSecret v
  | .addConst v _ => isSecret v
  | .scaled _ v _ => isSecret v
  | .divConst v _ => isSecret v
  | .revFromLen _ _ _ v => isSecret v
  | .revFromVar n _ v => isSecret n || isSecret v

/-- Individual atomic guard facts mirroring `GuardFactTable` in
    `zed/selfhost/stage1_driver/lower_guard_facts_types.zed`. -/
inductive GuardFact where
  /-- `v ≥ lo` -/
  | loBound (v : VarId) (lo : Int)
  /-- `v ≤ hi` -/
  | hiBound (v : VarId) (hi : Int)
  /-- `c.len(d) ≥ minK` -/
  | minLen (c : CollId) (d : LengthDim) (minK : Nat)
  /-- `v + margin < c.len(d)` (so `v + off < c.len(d)` for all `off ≤ margin`) -/
  | ltMargin (c : CollId) (d : LengthDim) (v : VarId) (margin : Int)
  /-- `scale * v + margin < c.len(d)` (`scale ≥ 1`, mirrors `*k:base` scaled margins) -/
  | scaledLtMargin (c : CollId) (d : LengthDim) (scale : Nat) (v : VarId) (margin : Int)
  /-- `v = (c.len(d) / divK) + off` with `divK ≥ 1` (`LenAliasFact`) -/
  | lenAlias (v : VarId) (c : CollId) (d : LengthDim) (off : Int) (divK : Nat)
  /-- `c1.len(d) = c2.len(d)` (`len_eq` / `blen_eq`) -/
  | lenEq (c1 c2 : CollId) (d : LengthDim)
  deriving DecidableEq, Repr

/-- Semantic truth of a single `GuardFact` in `env`. -/
def GuardFact.holds (env : RuntimeEnv) : GuardFact → Prop
  | .loBound v lo => lo ≤ env.vars v
  | .hiBound v hi => env.vars v ≤ hi
  | .minLen c d minK => (minK : Int) ≤ env.lenInt c d
  | .ltMargin c d v margin => env.vars v + margin < env.lenInt c d
  | .scaledLtMargin c d sc v margin =>
      1 ≤ sc ∧ (sc : Int) * env.vars v + margin < env.lenInt c d
  | .lenAlias v c d off divK =>
      1 ≤ divK ∧ env.vars v = env.lenInt c d / (divK : Int) + off
  | .lenEq c1 c2 d => env.lenInt c1 d = env.lenInt c2 d

/-- Abstract fact table: list of proved `GuardFact` entries. -/
abbrev FactTable := List GuardFact

/-- Semantic satisfaction: every fact in `gf` holds in `env`. -/
def Satisfies (env : RuntimeEnv) (gf : FactTable) : Prop :=
  ∀ f ∈ gf, f.holds env

theorem satisfies_nil (env : RuntimeEnv) : Satisfies env [] := by
  intro f hf
  cases hf

theorem satisfies_cons {env : RuntimeEnv} {f : GuardFact} {gf : FactTable}
    (hf : f.holds env) (hgf : Satisfies env gf) : Satisfies env (f :: gf) := by
  intro g hg
  cases hg with
  | head => exact hf
  | tail _ hmem => exact hgf g hmem

theorem satisfies_append {env : RuntimeEnv} {gf1 gf2 : FactTable}
    (h1 : Satisfies env gf1) (h2 : Satisfies env gf2) : Satisfies env (gf1 ++ gf2) := by
  intro g hg
  cases List.mem_append.mp hg with
  | inl hm => exact h1 g hm
  | inr hm => exact h2 g hm

/-! ### Lookup Helpers on `FactTable` -/

/-- Looks up a proved lower bound `v ≥ lo` in `gf` (returns the tightest found). -/
def lookupLo : FactTable → VarId → Option Int
  | [], _ => none
  | .loBound w lo :: rest, v =>
    if w == v then
      match lookupLo rest v with
      | none => some lo
      | some prev => some (if lo > prev then lo else prev)
    else lookupLo rest v
  | _ :: rest, v => lookupLo rest v

theorem lookupLo_sound {env : RuntimeEnv} {gf : FactTable} {v : VarId} {lo : Int}
    (hsat : Satisfies env gf) (h : lookupLo gf v = some lo) :
    lo ≤ env.vars v := by
  induction gf generalizing lo with
  | nil => simp [lookupLo] at h
  | cons f rest ih =>
    have hf : f.holds env := hsat f (List.Mem.head _)
    have hrest : Satisfies env rest := fun g hg => hsat g (List.Mem.tail _ hg)
    cases f with
    | loBound w lo0 =>
      simp only [lookupLo] at h
      split at h
      · rename_i heq
        have hwv : w = v := beq_iff_eq.mp heq
        subst hwv
        cases hprev : lookupLo rest w with
        | none =>
          rw [hprev] at h
          injection h with hlo
          subst hlo
          exact hf
        | some p =>
          rw [hprev] at h
          injection h with hlo
          have hp := ih hrest hprev
          simp only [GuardFact.holds] at hf
          omega
      · exact ih hrest h
    | hiBound _ _ | minLen _ _ _ | ltMargin _ _ _ _ | scaledLtMargin _ _ _ _ _
    | lenAlias _ _ _ _ _ | lenEq _ _ _ =>
      exact ih hrest h

/-- Looks up a proved upper bound `v ≤ hi` in `gf` (returns the tightest found). -/
def lookupHi : FactTable → VarId → Option Int
  | [], _ => none
  | .hiBound w hi :: rest, v =>
    if w == v then
      match lookupHi rest v with
      | none => some hi
      | some prev => some (if hi < prev then hi else prev)
    else lookupHi rest v
  | _ :: rest, v => lookupHi rest v

theorem lookupHi_sound {env : RuntimeEnv} {gf : FactTable} {v : VarId} {hi : Int}
    (hsat : Satisfies env gf) (h : lookupHi gf v = some hi) :
    env.vars v ≤ hi := by
  induction gf generalizing hi with
  | nil => simp [lookupHi] at h
  | cons f rest ih =>
    have hf : f.holds env := hsat f (List.Mem.head _)
    have hrest : Satisfies env rest := fun g hg => hsat g (List.Mem.tail _ hg)
    cases f with
    | hiBound w hi0 =>
      simp only [lookupHi] at h
      split at h
      · rename_i heq
        have hwv : w = v := beq_iff_eq.mp heq
        subst hwv
        cases hprev : lookupHi rest w with
        | none =>
          rw [hprev] at h
          injection h with hhi
          subst hhi
          exact hf
        | some p =>
          rw [hprev] at h
          injection h with hhi
          have hp := ih hrest hprev
          simp only [GuardFact.holds] at hf
          omega
      · exact ih hrest h
    | loBound _ _ | minLen _ _ _ | ltMargin _ _ _ _ | scaledLtMargin _ _ _ _ _
    | lenAlias _ _ _ _ _ | lenEq _ _ _ =>
      exact ih hrest h

/-- Looks up a proved minimum length `c.len(d) ≥ minK` in `gf`, respecting
    `Bytes` dimension coincidence when `k = .bytes`. -/
def lookupMinLen (k : CollKind) (c : CollId) (d : LengthDim) : FactTable → Nat
  | [] => 0
  | .minLen c' d' m :: rest =>
    let restM := lookupMinLen k c d rest
    if c' == c && effDim k d' == effDim k d then
      if m > restM then m else restM
    else restM
  | _ :: rest => lookupMinLen k c d rest

theorem lookupMinLen_sound {env : RuntimeEnv} {gf : FactTable} {c : CollId} {d : LengthDim}
    (hsat : Satisfies env gf) :
    (lookupMinLen (env.collKind c) c d gf : Int) ≤ env.lenInt c d := by
  induction gf with
  | nil =>
    simp only [lookupMinLen]
    exact env.lenInt_nonneg c d
  | cons f rest ih =>
    have hf : f.holds env := hsat f (List.Mem.head _)
    have hrest : Satisfies env rest := fun g hg => hsat g (List.Mem.tail _ hg)
    have hih := ih hrest
    cases f with
    | minLen c' d' m =>
      simp only [lookupMinLen]
      split
      · rename_i hcond
        have hc : c' = c := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hcond).1
        have hd : effDim (env.collKind c) d' = effDim (env.collKind c) d :=
          beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hcond).2
        subst hc
        simp only [GuardFact.holds] at hf
        have hlenEq : env.lenInt c' d' = env.lenInt c' d := by
          rw [← env.lenInt_effDim c' d', ← env.lenInt_effDim c' d, hd]
        rw [hlenEq] at hf
        split
        · exact hf
        · exact hih
      · exact hih
    | loBound _ _ | hiBound _ _ | ltMargin _ _ _ _ | scaledLtMargin _ _ _ _ _
    | lenAlias _ _ _ _ _ | lenEq _ _ _ =>
      exact hih

/-- Looks up a proved `ltMargin` fact `v + off < c.len(d)` in `gf`, respecting
    `Bytes` dimension coincidence. -/
def hasLtMargin (k : CollKind) (c : CollId) (d : LengthDim) (v : VarId) (off : Int) :
    FactTable → Bool
  | [] => false
  | .ltMargin c' d' v' m :: rest =>
    (c' == c && effDim k d' == effDim k d && v' == v && decide (off ≤ m)) ||
    hasLtMargin k c d v off rest
  | _ :: rest => hasLtMargin k c d v off rest

theorem hasLtMargin_sound {env : RuntimeEnv} {gf : FactTable} {c : CollId} {d : LengthDim}
    {v : VarId} {off : Int}
    (hsat : Satisfies env gf)
    (h : hasLtMargin (env.collKind c) c d v off gf = true) :
    env.vars v + off < env.lenInt c d := by
  induction gf with
  | nil => simp [hasLtMargin] at h
  | cons f rest ih =>
    have hf : f.holds env := hsat f (List.Mem.head _)
    have hrest : Satisfies env rest := fun g hg => hsat g (List.Mem.tail _ hg)
    cases f with
    | ltMargin c' d' v' m =>
      simp only [hasLtMargin, Bool.or_eq_true] at h
      cases h with
      | inl hcur =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcur
        rcases hcur with ⟨⟨⟨hc, hd⟩, hv⟩, hoff⟩
        subst hc; subst hv
        simp only [GuardFact.holds] at hf
        have hlenEq : env.lenInt c' d' = env.lenInt c' d := by
          rw [← env.lenInt_effDim c' d', ← env.lenInt_effDim c' d, hd]
        rw [hlenEq] at hf
        omega
      | inr htail => exact ih hrest htail
    | loBound _ _ | hiBound _ _ | minLen _ _ _ | scaledLtMargin _ _ _ _ _
    | lenAlias _ _ _ _ _ | lenEq _ _ _ =>
      exact ih hrest h

/-- Looks up a proved `scaledLtMargin` fact `sc * v + off < c.len(d)` in `gf`. -/
def hasScaledLtMargin (k : CollKind) (c : CollId) (d : LengthDim)
    (sc : Nat) (v : VarId) (off : Int) : FactTable → Bool
  | [] => false
  | .scaledLtMargin c' d' sc' v' m :: rest =>
    (c' == c && effDim k d' == effDim k d && sc' == sc && v' == v && decide (off ≤ m)) ||
    hasScaledLtMargin k c d sc v off rest
  | _ :: rest => hasScaledLtMargin k c d sc v off rest

theorem hasScaledLtMargin_sound {env : RuntimeEnv} {gf : FactTable} {c : CollId}
    {d : LengthDim} {sc : Nat} {v : VarId} {off : Int}
    (hsat : Satisfies env gf)
    (h : hasScaledLtMargin (env.collKind c) c d sc v off gf = true) :
    (sc : Int) * env.vars v + off < env.lenInt c d := by
  induction gf with
  | nil => simp [hasScaledLtMargin] at h
  | cons f rest ih =>
    have hf : f.holds env := hsat f (List.Mem.head _)
    have hrest : Satisfies env rest := fun g hg => hsat g (List.Mem.tail _ hg)
    cases f with
    | scaledLtMargin c' d' sc' v' m =>
      simp only [hasScaledLtMargin, Bool.or_eq_true] at h
      cases h with
      | inl hcur =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcur
        rcases hcur with ⟨⟨⟨⟨hc, hd⟩, hsc⟩, hv⟩, hoff⟩
        subst hc; subst hsc; subst hv
        simp only [GuardFact.holds] at hf
        have hlenEq : env.lenInt c' d' = env.lenInt c' d := by
          rw [← env.lenInt_effDim c' d', ← env.lenInt_effDim c' d, hd]
        rw [hlenEq] at hf
        omega
      | inr htail => exact ih hrest htail
    | loBound _ _ | hiBound _ _ | minLen _ _ _ | ltMargin _ _ _ _
    | lenAlias _ _ _ _ _ | lenEq _ _ _ =>
      exact ih hrest h

/-- Checks if `n` is recorded as `n = c.len(d) + 0` (unit length alias). -/
def hasUnitLenAlias (k : CollKind) (n : VarId) (c : CollId) (d : LengthDim) :
    FactTable → Bool
  | [] => false
  | .lenAlias v c' d' off divK :: rest =>
    (v == n && c' == c && effDim k d' == effDim k d && off == 0 && divK == 1) ||
    hasUnitLenAlias k n c d rest
  | _ :: rest => hasUnitLenAlias k n c d rest

theorem hasUnitLenAlias_sound {env : RuntimeEnv} {gf : FactTable} {n : VarId}
    {c : CollId} {d : LengthDim}
    (hsat : Satisfies env gf)
    (h : hasUnitLenAlias (env.collKind c) n c d gf = true) :
    env.vars n = env.lenInt c d := by
  induction gf with
  | nil => simp [hasUnitLenAlias] at h
  | cons f rest ih =>
    have hf : f.holds env := hsat f (List.Mem.head _)
    have hrest : Satisfies env rest := fun g hg => hsat g (List.Mem.tail _ hg)
    cases f with
    | lenAlias v c' d' off divK =>
      simp only [hasUnitLenAlias, Bool.or_eq_true] at h
      cases h with
      | inl hcur =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcur
        rcases hcur with ⟨⟨⟨⟨hv, hc⟩, hd⟩, hoff⟩, hdk⟩
        subst hv; subst hc; subst hoff; subst hdk
        simp only [GuardFact.holds] at hf
        have hlenEq : env.lenInt c' d' = env.lenInt c' d := by
          rw [← env.lenInt_effDim c' d', ← env.lenInt_effDim c' d, hd]
        rw [hlenEq] at hf
        have h1 : env.lenInt c' d / ((1 : Nat) : Int) = env.lenInt c' d := Int.ediv_one _
        omega
      | inr htail => exact ih hrest htail
    | loBound _ _ | hiBound _ _ | minLen _ _ _ | ltMargin _ _ _ _
    | scaledLtMargin _ _ _ _ _ | lenEq _ _ _ =>
      exact ih hrest h

/-! ### S67 Fact Propagation Rules & Soundness -/

/-- Exact arithmetic lemma underlying `gft_record_div_lt_margin` (`lower_guard_facts_types.zed:332-349`):
    if `0 ≤ n` and `k ≥ 1` and `i < n / k`, then `k * i + (k - 1) < n`
    (in particular for `k = 2`: `i < len / 2` implies `2 * i + 1 < len` and `2 * i < len`). -/
theorem div_lt_implies_scaled_lt (n : Nat) (k : Nat) (i : Int)
    (hk : 1 ≤ k) (h : i < (n : Int) / (k : Int)) :
    (k : Int) * i + ((k : Int) - 1) < (n : Int) := by
  have hkpos : (0 : Int) < (k : Int) := by omega
  have hle : i + 1 ≤ (n : Int) / (k : Int) := by omega
  have hmul : (k : Int) * (i + 1) ≤ (k : Int) * ((n : Int) / (k : Int)) :=
    Int.mul_le_mul_of_nonneg_left hle (by omega)
  have hdiv : (k : Int) * ((n : Int) / (k : Int)) ≤ (n : Int) := by
    have hrem := Int.mul_ediv_add_emod (n : Int) (k : Int)
    have hmod_nn : 0 ≤ (n : Int) % (k : Int) := Int.emod_nonneg _ (by omega)
    omega
  have hdist : (k : Int) * (i + 1) = (k : Int) * i + (k : Int) := by
    rw [Int.mul_add, Int.mul_one]
  omega

/-- Records `i < (c.len(d) / divK) + roff` (or `≤` when `isInc = true`),
    mirroring `gft_record_div_lt_margin`. -/
def recordDivLtFacts (c : CollId) (d : LengthDim) (i : VarId)
    (roff : Int) (divK : Nat) (isInc : Bool) : FactTable :=
  if divK > 1 then
    let effOff := roff + (if isInc then 1 else 0)
    [ .ltMargin c d i (0 - effOff),
      .scaledLtMargin c d divK i ((divK : Int) * (1 - effOff) - 1) ]
  else
    [ .ltMargin c d i (0 - roff - (if isInc then 1 else 0)) ]

theorem recordDivLtFacts_sound {env : RuntimeEnv} {c : CollId} {d : LengthDim}
    {i : VarId} {roff : Int} {divK : Nat} {isInc : Bool}
    (hdk : 1 ≤ divK)
    (hrng : if isInc then env.vars i ≤ env.lenInt c d / (divK : Int) + roff
            else env.vars i < env.lenInt c d / (divK : Int) + roff) :
    Satisfies env (recordDivLtFacts c d i roff divK isInc) := by
  unfold recordDivLtFacts
  split
  · rename_i hgt1
    have hlt : env.vars i - roff - (if isInc then 1 else 0) < env.lenInt c d / (divK : Int) := by
      cases isInc <;> simp at hrng ⊢ <;> omega
    have hscaled := div_lt_implies_scaled_lt (env.collLen c d) divK
      (env.vars i - roff - (if isInc then 1 else 0)) hdk hlt
    have hdiv_le : env.lenInt c d / (divK : Int) ≤ env.lenInt c d := by
      unfold RuntimeEnv.lenInt
      have hrem := Int.mul_ediv_add_emod (env.collLen c d : Int) (divK : Int)
      have hmod_nn : 0 ≤ (env.collLen c d : Int) % (divK : Int) :=
        Int.emod_nonneg _ (by omega)
      have hq_nn : 0 ≤ (env.collLen c d : Int) / (divK : Int) :=
        Int.ediv_nonneg (Int.natCast_nonneg _) (by omega)
      have hmul_ge : (env.collLen c d : Int) / (divK : Int) ≤
          (divK : Int) * ((env.collLen c d : Int) / (divK : Int)) := by
        have h1 : (1 : Int) * ((env.collLen c d : Int) / (divK : Int)) ≤
            (divK : Int) * ((env.collLen c d : Int) / (divK : Int)) :=
          Int.mul_le_mul_of_nonneg_right (by omega) hq_nn
        omega
      omega
    apply satisfies_cons
    · simp only [GuardFact.holds]
      cases isInc <;> simp at hrng ⊢ <;> omega
    · apply satisfies_cons
      · simp only [GuardFact.holds]
        refine ⟨hdk, ?_⟩
        unfold RuntimeEnv.lenInt at *
        have hsub : (divK : Int) * (env.vars i - roff - (if isInc then 1 else 0)) =
            (divK : Int) * env.vars i - (divK : Int) * (roff + (if isInc then 1 else 0)) := by
          have h1 : env.vars i - roff - (if isInc then 1 else 0) =
              env.vars i - (roff + (if isInc then 1 else 0)) := by omega
          rw [h1, Int.mul_sub]
        have h2 : (divK : Int) * (1 - (roff + (if isInc then 1 else 0))) =
            (divK : Int) - (divK : Int) * (roff + (if isInc then 1 else 0)) := by
          rw [Int.mul_sub, Int.mul_one]
        omega
      · exact satisfies_nil env
  · rename_i hle1
    have hdk1 : divK = 1 := by omega
    subst hdk1
    apply satisfies_cons
    · simp only [GuardFact.holds]
      cases isInc <;> simp at hrng ⊢ <;> omega
    · exact satisfies_nil env

/-- Non-empty `for` range fact (`record_for_nonempty_hi` in `lower_for_s53.zed:83-103`):
    whenever a `for` loop `lo..<hi` (or `lo..=hi`) executes its body, `hi ≥ lo + 1`
    (or `hi ≥ lo` for inclusive). In particular, `for j in 0..<n` proves `n ≥ 1`. -/
theorem for_range_nonempty_hi_sound (loVal hiVal iVal : Int) (isInc : Bool)
    (hlo : loVal ≤ iVal)
    (hhi : if isInc then iVal ≤ hiVal else iVal < hiVal) :
    (if isInc then loVal else loVal + 1) ≤ hiVal := by
  cases isInc <;> simp at hhi ⊢ <;> omega

/-- `bluestein_core` corollary: inside `for j in 0..<n`, both `n ≥ 1` and
    `2 * n ≥ 2`, so `div n`, `mod n`, and `mod (2 * n)` never divide by zero. -/
theorem bluestein_for_divisor_nonzero (nVal jVal : Int)
    (hjlo : 0 ≤ jVal) (hjhi : jVal < nVal) :
    1 ≤ nVal ∧ 2 ≤ 2 * nVal ∧ nVal ≠ 0 ∧ 2 * nVal ≠ 0 := by
  omega

/-- `gft_tighten_ne_bound` (`lower_guard_facts_types.zed:357-365`):
    if `v ≥ c` and `v ≠ c` (e.g. `else` branch of `if i == 0`), then `v ≥ c + 1`. -/
theorem tighten_ne_lo_sound (v c : Int) (hlo : c ≤ v) (hne : v ≠ c) : c + 1 ≤ v := by
  omega

/-- `join_bytes` loop guard (`while i * 2 < cur.len`): proves `scaledLtMargin c d 2 i 0`,
    and inside `if 2 * i + 1 < cur.len` upgrades margin to `1`. -/
theorem join_bytes_guard_sound {env : RuntimeEnv} {c : CollId} {d : LengthDim} {i : VarId}
    (hlo : 0 ≤ env.vars i)
    (hwhile : 2 * env.vars i < env.lenInt c d) :
    (0 ≤ 2 * env.vars i ∧ 2 * env.vars i < env.lenInt c d) ∧
    (2 * env.vars i + 1 < env.lenInt c d →
      0 ≤ 2 * env.vars i + 1 ∧ 2 * env.vars i + 1 < env.lenInt c d) := by
  constructor
  · omega
  · intro hplus1; omega

/-! ### S67 Unified Total-Index Checker & S53/`@cryptosafe` Fail-Closed Gate -/

/-- Outcome of the S67/S53 access checker. -/
inductive S53CheckResult where
  | accepted
  | rejectedUnhandledOutOfBounds
  | rejectedCryptoSafeSecretIndex
  deriving DecidableEq, Repr

/-- Unified S67 index proof checker (mirrors `gft_is_idx_proved` and
    `gft_is_rev_len_proved` in `lower_guard_facts_types.zed:372-465`). -/
def isIdxProved (gf : FactTable) (k : CollKind) (c : CollId) (d : LengthDim) :
    LinExpr → Bool
  | .const idx =>
    let minL := lookupMinLen k c d gf
    decide (0 ≤ idx) && decide (idx < (minL : Int))
  | .var v =>
    let ge0 := match lookupLo gf v with | some lo => decide (0 ≤ lo) | none => false
    let ltStatic := match lookupHi gf v with
      | some hi => decide (hi < (lookupMinLen k c d gf : Int))
      | none => false
    ge0 && (ltStatic || hasLtMargin k c d v 0 gf)
  | .addConst v off =>
    let ge0 := match lookupLo gf v with | some lo => decide (0 ≤ lo + off) | none => false
    let ltStatic := match lookupHi gf v with
      | some hi => decide (hi + off < (lookupMinLen k c d gf : Int))
      | none => false
    ge0 && (ltStatic || hasLtMargin k c d v off gf)
  | .scaled sc v off =>
    if sc < 1 then false
    else
      let ge0 := match lookupLo gf v with
        | some lo => decide (0 ≤ (sc : Int) * lo + off)
        | none => false
      let ltStatic := match lookupHi gf v with
        | some hi => decide ((sc : Int) * hi + off < (lookupMinLen k c d gf : Int))
        | none => false
      ge0 && (ltStatic || hasScaledLtMargin k c d sc v off gf)
  | .divConst v divK =>
    if divK < 1 then false
    else
      let ge0 := match lookupLo gf v with | some lo => decide (0 ≤ lo) | none => false
      let ltStatic := match lookupHi gf v with
        | some hi => decide (hi < (lookupMinLen k c d gf : Int))
        | none => false
      ge0 && (ltStatic || hasLtMargin k c d v 0 gf)
  | .revFromLen c' d' off v =>
    if c' == c && effDim k d' == effDim k d then
      let loOk := match lookupLo gf v with
        | some lo => decide (off + 1 ≤ lo)
        | none => false
      loOk && hasLtMargin k c d v (0 - off - 1) gf
    else false
  | .revFromVar n off v =>
    if hasUnitLenAlias k n c d gf then
      let loOk := match lookupLo gf v with
        | some lo => decide (off + 1 ≤ lo)
        | none => false
      loOk && hasLtMargin k c d v (0 - off - 1) gf
    else false

/-- Full S67 + S53 + `@cryptosafe` access gate. -/
def s67CheckAccess (isCryptoSafe : Bool) (isSecret : VarId → Bool)
    (gf : FactTable) (k : CollKind) (c : CollId) (d : LengthDim) (e : LinExpr) :
    S53CheckResult :=
  if isCryptoSafe && e.isSecretTainted isSecret then
    .rejectedCryptoSafeSecretIndex
  else if isIdxProved gf k c d e then
    .accepted
  else
    .rejectedUnhandledOutOfBounds

/-- Core arithmetic lemma for `divConst`: if `0 ≤ x` and `1 ≤ d`, then `0 ≤ x / d ≤ x`. -/
theorem int_ediv_bounds (x : Int) (d : Nat) (hx : 0 ≤ x) (hd : 1 ≤ d) :
    0 ≤ x / (d : Int) ∧ x / (d : Int) ≤ x := by
  have hd_pos : (0 : Int) < (d : Int) := by omega
  have hq_nn : 0 ≤ x / (d : Int) := Int.ediv_nonneg hx (by omega)
  have hrem := Int.mul_ediv_add_emod x (d : Int)
  have hmod_nn : 0 ≤ x % (d : Int) := Int.emod_nonneg x (by omega)
  have hmul : (1 : Int) * (x / (d : Int)) ≤ (d : Int) * (x / (d : Int)) :=
    Int.mul_le_mul_of_nonneg_right (by omega) hq_nn
  omega

/-- **Main S67 Soundness Theorem**: whenever `isIdxProved gf (env.collKind c) c d e = true`
    and `env` satisfies `gf`, the evaluated index `evalLin env e` is guaranteed to lie
    strictly within `[0, env.lenInt c d)` (zero `#outOfBounds` traps). -/
theorem isIdxProved_sound {env : RuntimeEnv} {gf : FactTable}
    {c : CollId} {d : LengthDim} {e : LinExpr}
    (hsat : Satisfies env gf)
    (hproved : isIdxProved gf (env.collKind c) c d e = true) :
    0 ≤ evalLin env e ∧ evalLin env e < env.lenInt c d := by
  cases e with
  | const idx =>
    simp only [isIdxProved, Bool.and_eq_true, decide_eq_true_eq] at hproved
    have hmin := lookupMinLen_sound (c := c) (d := d) hsat
    simp only [evalLin]
    omega
  | var v =>
    simp only [isIdxProved, Bool.and_eq_true, Bool.or_eq_true] at hproved
    rcases hproved with ⟨hge0, hlt⟩
    have hv_lo : 0 ≤ env.vars v := by
      cases hlo : lookupLo gf v with
      | none => rw [hlo] at hge0; contradiction
      | some lo =>
        rw [hlo, decide_eq_true_eq] at hge0
        have h := lookupLo_sound hsat hlo
        omega
    have hv_lt : env.vars v < env.lenInt c d := by
      cases hlt with
      | inl hst =>
        cases hhi : lookupHi gf v with
        | none => rw [hhi] at hst; contradiction
        | some hi =>
          rw [hhi, decide_eq_true_eq] at hst
          have h := lookupHi_sound hsat hhi
          have hmin := lookupMinLen_sound (c := c) (d := d) hsat
          omega
      | inr hmg =>
        have h := hasLtMargin_sound hsat hmg
        omega
    exact ⟨hv_lo, hv_lt⟩
  | addConst v off =>
    simp only [isIdxProved, Bool.and_eq_true, Bool.or_eq_true] at hproved
    rcases hproved with ⟨hge0, hlt⟩
    have hv_lo : 0 ≤ env.vars v + off := by
      cases hlo : lookupLo gf v with
      | none => rw [hlo] at hge0; contradiction
      | some lo =>
        rw [hlo, decide_eq_true_eq] at hge0
        have h := lookupLo_sound hsat hlo
        omega
    have hv_lt : env.vars v + off < env.lenInt c d := by
      cases hlt with
      | inl hst =>
        cases hhi : lookupHi gf v with
        | none => rw [hhi] at hst; contradiction
        | some hi =>
          rw [hhi, decide_eq_true_eq] at hst
          have h := lookupHi_sound hsat hhi
          have hmin := lookupMinLen_sound (c := c) (d := d) hsat
          omega
      | inr hmg => exact hasLtMargin_sound hsat hmg
    exact ⟨hv_lo, hv_lt⟩
  | scaled sc v off =>
    simp only [isIdxProved] at hproved
    split at hproved
    · contradiction
    · rename_i hsc_ge
      have hsc_nn : (0 : Int) ≤ (sc : Int) := Int.natCast_nonneg sc
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hproved
      rcases hproved with ⟨hge0, hlt⟩
      have hv_lo : 0 ≤ (sc : Int) * env.vars v + off := by
        cases hlo : lookupLo gf v with
        | none => rw [hlo] at hge0; contradiction
        | some lo =>
          rw [hlo, decide_eq_true_eq] at hge0
          have h := lookupLo_sound hsat hlo
          have hmul : (sc : Int) * lo ≤ (sc : Int) * env.vars v :=
            Int.mul_le_mul_of_nonneg_left h hsc_nn
          omega
      have hv_lt : (sc : Int) * env.vars v + off < env.lenInt c d := by
        cases hlt with
        | inl hst =>
          cases hhi : lookupHi gf v with
          | none => rw [hhi] at hst; contradiction
          | some hi =>
            rw [hhi, decide_eq_true_eq] at hst
            have h := lookupHi_sound hsat hhi
            have hmul : (sc : Int) * env.vars v ≤ (sc : Int) * hi :=
              Int.mul_le_mul_of_nonneg_left h hsc_nn
            have hmin := lookupMinLen_sound (c := c) (d := d) hsat
            omega
        | inr hmg => exact hasScaledLtMargin_sound hsat hmg
      exact ⟨hv_lo, hv_lt⟩
  | divConst v divK =>
    simp only [isIdxProved] at hproved
    split at hproved
    · contradiction
    · rename_i hdk_ge
      have hdk1 : 1 ≤ divK := by omega
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hproved
      rcases hproved with ⟨hge0, hlt⟩
      have hv_lo : 0 ≤ env.vars v := by
        cases hlo : lookupLo gf v with
        | none => rw [hlo] at hge0; contradiction
        | some lo =>
          rw [hlo, decide_eq_true_eq] at hge0
          have h := lookupLo_sound hsat hlo
          omega
      have hv_lt : env.vars v < env.lenInt c d := by
        cases hlt with
        | inl hst =>
          cases hhi : lookupHi gf v with
          | none => rw [hhi] at hst; contradiction
          | some hi =>
            rw [hhi, decide_eq_true_eq] at hst
            have h := lookupHi_sound hsat hhi
            have hmin := lookupMinLen_sound (c := c) (d := d) hsat
            omega
        | inr hmg =>
          have h := hasLtMargin_sound hsat hmg
          omega
      have hdiv := int_ediv_bounds (env.vars v) divK hv_lo hdk1
      simp only [evalLin]
      have hne0 : divK ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]
      omega
  | revFromLen c' d' off v =>
    simp only [isIdxProved] at hproved
    split at hproved
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨hc, hd⟩
      subst hc
      simp only [Bool.and_eq_true] at hproved
      rcases hproved with ⟨hloOk, hmg⟩
      have hv_lo : off + 1 ≤ env.vars v := by
        cases hlo : lookupLo gf v with
        | none => rw [hlo] at hloOk; contradiction
        | some lo =>
          rw [hlo, decide_eq_true_eq] at hloOk
          have h := lookupLo_sound hsat hlo
          omega
      have hv_lt := hasLtMargin_sound hsat hmg
      have hlenEq : env.lenInt c' d' = env.lenInt c' d := by
        rw [← env.lenInt_effDim c' d', ← env.lenInt_effDim c' d, hd]
      simp only [evalLin, hlenEq]
      omega
    · contradiction
  | revFromVar n off v =>
    simp only [isIdxProved] at hproved
    split at hproved
    · rename_i halias
      simp only [Bool.and_eq_true] at hproved
      rcases hproved with ⟨hloOk, hmg⟩
      have hn := hasUnitLenAlias_sound hsat halias
      have hv_lo : off + 1 ≤ env.vars v := by
        cases hlo : lookupLo gf v with
        | none => rw [hlo] at hloOk; contradiction
        | some lo =>
          rw [hlo, decide_eq_true_eq] at hloOk
          have h := lookupLo_sound hsat hlo
          omega
      have hv_lt := hasLtMargin_sound hsat hmg
      simp only [evalLin, hn]
      omega
    · contradiction

/-- **S67 + `@cryptosafe` Access Gate Soundness**: accepted accesses are both
    in-bounds in every satisfying `RuntimeEnv` AND free of secret-tainted
    indices whenever `isCryptoSafe = true`. -/
theorem s67CheckAccess_sound {env : RuntimeEnv} {isCryptoSafe : Bool}
    {isSecret : VarId → Bool} {gf : FactTable} {c : CollId} {d : LengthDim} {e : LinExpr}
    (hsat : Satisfies env gf)
    (hacc : s67CheckAccess isCryptoSafe isSecret gf (env.collKind c) c d e = .accepted) :
    (0 ≤ evalLin env e ∧ evalLin env e < env.lenInt c d) ∧
    (isCryptoSafe = true → e.isSecretTainted isSecret = false) := by
  unfold s67CheckAccess at hacc
  split at hacc
  · contradiction
  · rename_i hnotsec
    split at hacc
    · rename_i hproved
      refine ⟨isIdxProved_sound hsat hproved, ?_⟩
      intro hcs
      cases hst : e.isSecretTainted isSecret with
      | false => rfl
      | true =>
        simp [hcs, hst] at hnotsec
    · contradiction

/-! ### S67 Concrete Positive Witnesses (All Key Table Rows + Linear Patterns) -/

/-- Positive Witness 1 (`from_hex`: `n = s.byte_len div 2; for i in 0..<n { s.byte_at(2*i) + s.byte_at(2*i+1) }`). -/
theorem s67_positive_from_hex_div2 (env : RuntimeEnv) (s : CollId) (i : VarId)
    (hkind : env.collKind s = .utf8Str)
    (hlo : 0 ≤ env.vars i)
    (hhi : env.vars i < env.lenInt s .byteLen / 2) :
    let gf := .loBound i 0 :: recordDivLtFacts s .byteLen i 0 2 false
    s67CheckAccess false (fun _ => false) gf .utf8Str s .byteLen (.scaled 2 i 0) = .accepted ∧
    s67CheckAccess false (fun _ => false) gf .utf8Str s .byteLen (.scaled 2 i 1) = .accepted ∧
    (0 ≤ 2 * env.vars i ∧ 2 * env.vars i < env.lenInt s .byteLen) ∧
    (0 ≤ 2 * env.vars i + 1 ∧ 2 * env.vars i + 1 < env.lenInt s .byteLen) := by
  intro gf
  have hsat : Satisfies env gf := by
    apply satisfies_cons (f := .loBound i 0)
    · exact hlo
    · exact recordDivLtFacts_sound (divK := 2) (isInc := false) (by omega) hhi
  have hacc0 : s67CheckAccess false (fun _ => false) gf .utf8Str s .byteLen (.scaled 2 i 0) = .accepted := by
    simp [gf, recordDivLtFacts, s67CheckAccess, isIdxProved, lookupLo, hasScaledLtMargin, effDim]
  have hacc1 : s67CheckAccess false (fun _ => false) gf .utf8Str s .byteLen (.scaled 2 i 1) = .accepted := by
    simp [gf, recordDivLtFacts, s67CheckAccess, isIdxProved, lookupLo, hasScaledLtMargin, effDim]
  have hb0 := (s67CheckAccess_sound hsat (by rw [hkind]; exact hacc0)).1
  have hb1 := (s67CheckAccess_sound hsat (by rw [hkind]; exact hacc1)).1
  simp only [evalLin] at hb0 hb1
  exact ⟨hacc0, hacc1, by omega, by omega⟩

/-- Positive Witness 2 (`Bytes` length coincidence: `for i in 0..<raw.byte_len { raw[i] + raw.byte_at(i) }`). -/
theorem s67_positive_bytes_coincidence (env : RuntimeEnv) (raw : CollId) (i : VarId)
    (hkind : env.collKind raw = .bytes)
    (hlo : 0 ≤ env.vars i)
    (hhi : env.vars i < env.lenInt raw .byteLen) :
    let gf : FactTable := [.loBound i 0, .ltMargin raw .byteLen i 0]
    s67CheckAccess false (fun _ => false) gf .bytes raw .elemLen (.var i) = .accepted ∧
    s67CheckAccess false (fun _ => false) gf .bytes raw .byteLen (.var i) = .accepted ∧
    (0 ≤ env.vars i ∧ env.vars i < env.lenInt raw .elemLen) ∧
    (0 ≤ env.vars i ∧ env.vars i < env.lenInt raw .byteLen) := by
  intro gf
  have hsat : Satisfies env gf := by
    apply satisfies_cons (f := .loBound i 0) hlo
    apply satisfies_cons (f := .ltMargin raw .byteLen i 0)
    · simp only [GuardFact.holds]; omega
    · exact satisfies_nil env
  have ha1 : s67CheckAccess false (fun _ => false) gf .bytes raw .elemLen (.var i) = .accepted := by
    simp [gf, s67CheckAccess, isIdxProved, lookupLo, hasLtMargin, effDim]
  have ha2 : s67CheckAccess false (fun _ => false) gf .bytes raw .byteLen (.var i) = .accepted := by
    simp [gf, s67CheckAccess, isIdxProved, lookupLo, hasLtMargin, effDim]
  have hb1 := (s67CheckAccess_sound hsat (by rw [hkind]; exact ha1)).1
  have hb2 := (s67CheckAccess_sound hsat (by rw [hkind]; exact ha2)).1
  exact ⟨ha1, ha2, hb1, hb2⟩

/-- Positive Witness 3 (Reverse indexing: `n = xs.len; for i in 0..<n { xs[n - 1 - i] }`). -/
theorem s67_positive_reverse_index (env : RuntimeEnv) (xs : CollId) (n i : VarId)
    (hkind : env.collKind xs = .arr)
    (halias : env.vars n = env.lenInt xs .elemLen)
    (hlo : 0 ≤ env.vars i)
    (hhi : env.vars i < env.lenInt xs .elemLen) :
    let gf : FactTable :=
      [.lenAlias n xs .elemLen 0 1, .loBound i 0, .ltMargin xs .elemLen i 0]
    s67CheckAccess false (fun _ => false) gf .arr xs .elemLen (.revFromVar n (-1) i) = .accepted ∧
    (0 ≤ env.vars n - 1 - env.vars i ∧ env.vars n - 1 - env.vars i < env.lenInt xs .elemLen) := by
  intro gf
  have hsat : Satisfies env gf := by
    apply satisfies_cons (f := .lenAlias n xs .elemLen 0 1)
    · simp only [GuardFact.holds]
      refine ⟨by omega, ?_⟩
      have hdiv1 : env.lenInt xs .elemLen / ((1 : Nat) : Int) = env.lenInt xs .elemLen :=
        Int.ediv_one _
      omega
    · apply satisfies_cons (f := .loBound i 0) hlo
      apply satisfies_cons (f := .ltMargin xs .elemLen i 0)
      · simp only [GuardFact.holds]; omega
      · exact satisfies_nil env
  have hacc : s67CheckAccess false (fun _ => false) gf .arr xs .elemLen (.revFromVar n (-1) i) = .accepted := by
    simp [gf, s67CheckAccess, isIdxProved, hasUnitLenAlias, lookupLo, hasLtMargin, effDim]
  have hb := (s67CheckAccess_sound hsat (by rw [hkind]; exact hacc)).1
  simp only [evalLin] at hb
  exact ⟨hacc, by omega⟩

/-- Positive Witness 4 (`if i == 0 then 0 else xs[i - 1]` and `if i + 1 < xs.len then xs[i + 1] else 0`). -/
theorem s67_positive_if_guards (env : RuntimeEnv) (xs : CollId) (i : VarId)
    (hkind : env.collKind xs = .arr)
    (hlo : 0 ≤ env.vars i)
    (hhi : env.vars i < env.lenInt xs .elemLen) :
    (env.vars i ≠ 0 →
      let gfElse : FactTable := [.loBound i 1, .ltMargin xs .elemLen i 0]
      s67CheckAccess false (fun _ => false) gfElse .arr xs .elemLen (.addConst i (-1)) = .accepted ∧
      0 ≤ env.vars i - 1 ∧ env.vars i - 1 < env.lenInt xs .elemLen) ∧
    (env.vars i + 1 < env.lenInt xs .elemLen →
      let gfThen : FactTable := [.loBound i 0, .ltMargin xs .elemLen i 1]
      s67CheckAccess false (fun _ => false) gfThen .arr xs .elemLen (.addConst i 1) = .accepted ∧
      0 ≤ env.vars i + 1 ∧ env.vars i + 1 < env.lenInt xs .elemLen) := by
  constructor
  · intro hne
    intro gfElse
    have hsat : Satisfies env gfElse := by
      apply satisfies_cons (f := .loBound i 1) (tighten_ne_lo_sound _ 0 hlo hne)
      apply satisfies_cons (f := .ltMargin xs .elemLen i 0)
      · simp only [GuardFact.holds]; omega
      · exact satisfies_nil env
    have hacc : s67CheckAccess false (fun _ => false) gfElse .arr xs .elemLen (.addConst i (-1)) = .accepted := by
      simp [gfElse, s67CheckAccess, isIdxProved, lookupLo, hasLtMargin, effDim]
    have hb := (s67CheckAccess_sound hsat (by rw [hkind]; exact hacc)).1
    simp only [evalLin] at hb
    exact ⟨hacc, by omega, by omega⟩
  · intro hplus1
    intro gfThen
    have hsat : Satisfies env gfThen := by
      apply satisfies_cons (f := .loBound i 0) hlo
      apply satisfies_cons (f := .ltMargin xs .elemLen i 1)
      · simp only [GuardFact.holds]; omega
      · exact satisfies_nil env
    have hacc : s67CheckAccess false (fun _ => false) gfThen .arr xs .elemLen (.addConst i 1) = .accepted := by
      simp [gfThen, s67CheckAccess, isIdxProved, lookupLo, hasLtMargin, effDim]
    have hb := (s67CheckAccess_sound hsat (by rw [hkind]; exact hacc)).1
    simp only [evalLin] at hb
    exact ⟨hacc, by omega, by omega⟩

/-! ### S53 & `@cryptosafe` Negative Counterexample / Rejection Theorems -/

/-- Helper concrete `RuntimeEnv` builder for counterexample witnesses. -/
def mkCounterexampleEnv (varVal : Int) (k : CollKind) (eLen bLen : Nat)
    (hBytes : k = .bytes → eLen = bLen)
    (hUtf8 : k = .utf8Str → eLen ≤ bLen) : RuntimeEnv where
  vars := fun _ => varVal
  collKind := fun _ => k
  collLen := fun _ d => match d with | .elemLen => eLen | .byteLen => bLen
  bytesCoincide := fun _ hk => hBytes hk
  utf8Bound := fun _ hk => hUtf8 hk

/-- Negative Control 1 (S53 #1): `0..=xs.len` accessing `xs[i]` is rejected and traps at `i = len = 2`. -/
theorem s53_reject_inclusive_len :
    let gf : FactTable := [.loBound 0 0, .ltMargin 0 .elemLen 0 (-1)]
    s67CheckAccess false (fun _ => false) gf .arr 0 .elemLen (.var 0) = .rejectedUnhandledOutOfBounds ∧
    ∃ env : RuntimeEnv, Satisfies env gf ∧ env.lenInt 0 .elemLen = 2 ∧
      evalLin env (.var 0) = 2 := by
  refine ⟨by decide, ?_⟩
  let env := mkCounterexampleEnv 2 .arr 2 2 (fun h => by cases h) (fun h => by cases h)
  refine ⟨env, ?_, rfl, rfl⟩
  apply satisfies_cons (f := .loBound 0 0) (by simp [GuardFact.holds, env, mkCounterexampleEnv])
  apply satisfies_cons (f := .ltMargin 0 .elemLen 0 (-1))
    (by simp [GuardFact.holds, env, mkCounterexampleEnv, RuntimeEnv.lenInt])
  exact satisfies_nil env

/-- Negative Control 2 (S53 #3): `0..<xs.len` accessing `xs[i + 1]` is rejected and traps at `i = 1, len = 2`. -/
theorem s53_reject_unguarded_plus1 :
    let gf : FactTable := [.loBound 0 0, .ltMargin 0 .elemLen 0 0]
    s67CheckAccess false (fun _ => false) gf .arr 0 .elemLen (.addConst 0 1) = .rejectedUnhandledOutOfBounds ∧
    ∃ env : RuntimeEnv, Satisfies env gf ∧ env.lenInt 0 .elemLen = 2 ∧
      evalLin env (.addConst 0 1) = 2 := by
  refine ⟨by decide, ?_⟩
  let env := mkCounterexampleEnv 1 .arr 2 2 (fun h => by cases h) (fun h => by cases h)
  refine ⟨env, ?_, rfl, rfl⟩
  apply satisfies_cons (f := .loBound 0 0) (by simp [GuardFact.holds, env, mkCounterexampleEnv])
  apply satisfies_cons (f := .ltMargin 0 .elemLen 0 0)
    (by simp [GuardFact.holds, env, mkCounterexampleEnv, RuntimeEnv.lenInt])
  exact satisfies_nil env

/-- Negative Control 3 (S53 #4): `0..<xs.len` accessing `xs[i - 1]` is rejected and traps at `i = 0 → -1`. -/
theorem s53_reject_unguarded_minus1 :
    let gf : FactTable := [.loBound 0 0, .ltMargin 0 .elemLen 0 0]
    s67CheckAccess false (fun _ => false) gf .arr 0 .elemLen (.addConst 0 (-1)) = .rejectedUnhandledOutOfBounds ∧
    ∃ env : RuntimeEnv, Satisfies env gf ∧ env.lenInt 0 .elemLen = 2 ∧
      evalLin env (.addConst 0 (-1)) = -1 := by
  refine ⟨by decide, ?_⟩
  let env := mkCounterexampleEnv 0 .arr 2 2 (fun h => by cases h) (fun h => by cases h)
  refine ⟨env, ?_, rfl, rfl⟩
  apply satisfies_cons (f := .loBound 0 0) (by simp [GuardFact.holds, env, mkCounterexampleEnv])
  apply satisfies_cons (f := .ltMargin 0 .elemLen 0 0)
    (by simp [GuardFact.holds, env, mkCounterexampleEnv, RuntimeEnv.lenInt])
  exact satisfies_nil env

/-- Negative Control 4 (S53 #7): `n = s.byte_len div 2; 0..<n` accessing `2*i + 2` is rejected and traps at `len = 4, i = 1 → 4`. -/
theorem s53_reject_div2_off_by_one :
    let gf : FactTable := .loBound 0 0 :: recordDivLtFacts 0 .byteLen 0 0 2 false
    s67CheckAccess false (fun _ => false) gf .utf8Str 0 .byteLen (.scaled 2 0 2) = .rejectedUnhandledOutOfBounds ∧
    ∃ env : RuntimeEnv, Satisfies env gf ∧ env.lenInt 0 .byteLen = 4 ∧
      evalLin env (.scaled 2 0 2) = 4 := by
  refine ⟨by decide, ?_⟩
  let env := mkCounterexampleEnv 1 .utf8Str 4 4 (fun h => by cases h) (fun _ => Nat.le_refl 4)
  refine ⟨env, ?_, rfl, rfl⟩
  apply satisfies_cons (f := .loBound 0 0) (by simp [GuardFact.holds, env, mkCounterexampleEnv])
  exact recordDivLtFacts_sound (env := env) (divK := 2) (isInc := false) (by omega)
    (by simp [env, mkCounterexampleEnv, RuntimeEnv.lenInt])

/-- Negative Control 5 (S53 #8): `0..<xs.len` accessing `xs[xs.len - i]` (off-by-one reverse) is rejected and traps at `i = 0 → len`. -/
theorem s53_reject_rev_off_by_one :
    let gf : FactTable := [.loBound 0 0, .ltMargin 0 .elemLen 0 0]
    s67CheckAccess false (fun _ => false) gf .arr 0 .elemLen (.revFromLen 0 .elemLen 0 0) = .rejectedUnhandledOutOfBounds ∧
    ∃ env : RuntimeEnv, Satisfies env gf ∧ env.lenInt 0 .elemLen = 2 ∧
      evalLin env (.revFromLen 0 .elemLen 0 0) = 2 := by
  refine ⟨by decide, ?_⟩
  let env := mkCounterexampleEnv 0 .arr 2 2 (fun h => by cases h) (fun h => by cases h)
  refine ⟨env, ?_, rfl, rfl⟩
  apply satisfies_cons (f := .loBound 0 0) (by simp [GuardFact.holds, env, mkCounterexampleEnv])
  apply satisfies_cons (f := .ltMargin 0 .elemLen 0 0)
    (by simp [GuardFact.holds, env, mkCounterexampleEnv, RuntimeEnv.lenInt])
  exact satisfies_nil env

/-- Negative Control 6 (`Utf8String` dimension separation): `0..<s.byte_len` MUST NOT prove `s.char_at(i)`!
    Counterexample: 4-byte UTF-8 single emoji (`byteLen = 4, elemLen = 1, i = 1`). -/
theorem s53_reject_utf8_byte_len_for_char_at :
    let gf : FactTable := [.loBound 0 0, .ltMargin 0 .byteLen 0 0]
    s67CheckAccess false (fun _ => false) gf .utf8Str 0 .elemLen (.var 0) = .rejectedUnhandledOutOfBounds ∧
    ∃ env : RuntimeEnv, Satisfies env gf ∧
      env.lenInt 0 .byteLen = 4 ∧ env.lenInt 0 .elemLen = 1 ∧
      evalLin env (.var 0) = 1 := by
  refine ⟨by decide, ?_⟩
  let env := mkCounterexampleEnv 1 .utf8Str 1 4 (fun h => by cases h) (fun _ => by omega)
  refine ⟨env, ?_, rfl, rfl, rfl⟩
  apply satisfies_cons (f := .loBound 0 0) (by simp [GuardFact.holds, env, mkCounterexampleEnv])
  apply satisfies_cons (f := .ltMargin 0 .byteLen 0 0)
    (by simp [GuardFact.holds, env, mkCounterexampleEnv, RuntimeEnv.lenInt])
  exact satisfies_nil env

/-- Negative Control 7 (S53 #12): `for j in -1..<n { j mod n }` does NOT prove `n ≥ 1`:
    at `n = 0, j = -1`, the loop body executes with divisor `n = 0` (`#divByZero`). -/
theorem s53_reject_neg_lo_div_zero :
    ∃ (loVal nVal jVal : Int), loVal = -1 ∧ loVal ≤ jVal ∧ jVal < nVal ∧ nVal = 0 :=
  ⟨-1, 0, -1, rfl, Int.le_refl (-1), by omega, rfl⟩

/-- Negative Control 8 (`@cryptosafe` secret-index rejection): even when `gf` proves
    `0 ≤ i < xs.len`, a `@cryptosafe` function MUST reject secret-tainted index `i`. -/
theorem s67_cryptosafe_reject_secret_idx :
    let gf : FactTable := [.loBound 0 0, .ltMargin 0 .elemLen 0 0]
    isIdxProved gf .arr 0 .elemLen (.var 0) = true ∧
    s67CheckAccess true (fun v => v == 0) gf .arr 0 .elemLen (.var 0) = .rejectedCryptoSafeSecretIndex := by
  decide

/-! =========================================================================
    PART II: E29 TWO-PHASE OBJECT-EMIT + NATIVE-LINK BUILD CONTRACT
    ========================================================================= -/

/-- Unified OS × ISA target kind (`zed/selfhost/stage1_driver/target_obj_router.zed`). -/
inductive TargetObjKind where
  | x64LinuxElf
  | arm64LinuxElf
  | riscv64LinuxElf
  | x64MacosMacho
  | arm64MacosMacho
  | x64WindowsCoff
  | arm64WindowsCoff
  | wasm32Wasi
  deriving DecidableEq, Repr

/-- Expected Phase-1 output extension (`cli_targets.zed` & `target_obj_router.zed`). -/
def expectedPhase1ExtChars : TargetObjKind → List Char
  | .x64LinuxElf | .arm64LinuxElf | .riscv64LinuxElf
  | .x64MacosMacho | .arm64MacosMacho => ['.', 'o']
  | .x64WindowsCoff | .arm64WindowsCoff => ['.', 'o', 'b', 'j']
  | .wasm32Wasi => ['.', 'w', 'a', 's', 'm']

/-- Pure kernel-reducible suffix check on `List Char`. -/
def listEndsWith (xs suf : List Char) : Bool :=
  xs.length ≥ suf.length && xs.drop (xs.length - suf.length) == suf

/-- Validates Phase-1 output path extension (honest `.o`/`.obj`/`.wasm` contract,
    requiring a non-empty stem before the extension). -/
def validatePhase1OutPath (k : TargetObjKind) (pathChars : List Char) : Bool :=
  let ext := expectedPhase1ExtChars k
  pathChars.length > ext.length && listEndsWith pathChars ext

/-- Byte slice helper returning `0` on out-of-bounds read (bounds checked explicitly). -/
def byteAt (bs : List Nat) (idx : Nat) : Nat :=
  bs.getD idx 0

/-- Little-endian 16-bit read at offset `off`. -/
def readU16Le (bs : List Nat) (off : Nat) : Nat :=
  byteAt bs off + byteAt bs (off + 1) * 256

/-- Little-endian 32-bit read at offset `off`. -/
def readU32Le (bs : List Nat) (off : Nat) : Nat :=
  byteAt bs off
    + byteAt bs (off + 1) * 256
    + byteAt bs (off + 2) * 65536
    + byteAt bs (off + 3) * 16777216

/-- Big-endian 32-bit read at offset `off`. -/
def readU32Be (bs : List Nat) (off : Nat) : Nat :=
  byteAt bs off * 16777216
    + byteAt bs (off + 1) * 65536
    + byteAt bs (off + 2) * 256
    + byteAt bs (off + 3)

/-- Binary format constants matching `cli_test_discover.zed`, `cli_fmt_strip_elf.zed`,
    `fs_io.zed`, and standard ELF64 / Mach-O 64 / PE32+ / Wasm32 specifications. -/
def ELF_MAGIC0 : Nat := 0x7F
def ELF_MAGIC1 : Nat := 0x45 -- 'E'
def ELF_MAGIC2 : Nat := 0x4C -- 'L'
def ELF_MAGIC3 : Nat := 0x46 -- 'F'
def ELF_CLASS64 : Nat := 2
def ELF_ET_REL : Nat := 1
def ELF_ET_EXEC : Nat := 2
def ELF_ET_DYN : Nat := 3
def ELF_HDR_MIN : Nat := 64

def MACHO64_MAGIC_LE : Nat := 0xFEEDFACF -- bytes [0xCF, 0xFA, 0xED, 0xFE] read LE
def MACHO64_MAGIC_BE : Nat := 0xFEEDFACF -- bytes [0xFE, 0xED, 0xFA, 0xCF] read BE
def MACHO_MH_OBJECT : Nat := 1
def MACHO_MH_EXECUTE : Nat := 2
def MACHO_HDR_MIN : Nat := 32

def PE_DOS_M : Nat := 0x4D -- 'M'
def PE_DOS_Z : Nat := 0x5A -- 'Z'
def PE_SIG_LE : Nat := 0x00004550 -- 'P' 'E' 0 0
def PE_IMAGE_FILE_EXECUTABLE : Nat := 0x0002
def PE_OPT_MAGIC_PE32PLUS : Nat := 0x020B
def PE_HDR_MIN : Nat := 64

def WASM_MAGIC0 : Nat := 0x00
def WASM_MAGIC1 : Nat := 0x61 -- 'a'
def WASM_MAGIC2 : Nat := 0x73 -- 's'
def WASM_MAGIC3 : Nat := 0x6D -- 'm'
def WASM_HDR_MIN : Nat := 8

/-- Typed classification of a binary artifact under the E29 build-link contract. -/
inductive BinaryArtifactClass where
  | elf64Exec
  | elf64Pie
  | macho64Exec
  | pe32PlusExec
  | wasm32Module
  | relocatableObject
  | unrecognizedOrTruncated
  deriving DecidableEq, Repr

/-- Exact binary magic & header classifier distinguishing linked native
    executables (`ET_EXEC`/`ET_DYN`, `MH_EXECUTE`, PE32+ `MZ`+`PE\0\0`) from
    Phase-1 relocatable objects (`ET_REL`, `MH_OBJECT`, COFF `.obj`). -/
def classifyBinaryArtifact (bs : List Nat) : BinaryArtifactClass :=
  let n := bs.length
  if n ≥ ELF_HDR_MIN
     && byteAt bs 0 == ELF_MAGIC0
     && byteAt bs 1 == ELF_MAGIC1
     && byteAt bs 2 == ELF_MAGIC2
     && byteAt bs 3 == ELF_MAGIC3
     && byteAt bs 4 == ELF_CLASS64 then
    let eType := readU16Le bs 16
    if eType == ELF_ET_EXEC then .elf64Exec
    else if eType == ELF_ET_DYN then .elf64Pie
    else if eType == ELF_ET_REL then .relocatableObject
    else .unrecognizedOrTruncated
  else if n ≥ MACHO_HDR_MIN && readU32Le bs 0 == MACHO64_MAGIC_LE then
    let ft := readU32Le bs 12
    if ft == MACHO_MH_EXECUTE then .macho64Exec
    else if ft == MACHO_MH_OBJECT then .relocatableObject
    else .unrecognizedOrTruncated
  else if n ≥ MACHO_HDR_MIN && readU32Be bs 0 == MACHO64_MAGIC_BE then
    let ft := readU32Be bs 12
    if ft == MACHO_MH_EXECUTE then .macho64Exec
    else if ft == MACHO_MH_OBJECT then .relocatableObject
    else .unrecognizedOrTruncated
  else if n ≥ PE_HDR_MIN
          && byteAt bs 0 == PE_DOS_M
          && byteAt bs 1 == PE_DOS_Z then
    let peOff := readU32Le bs 60
    if peOff + 26 ≤ n
       && readU32Le bs peOff == PE_SIG_LE
       && (readU16Le bs (peOff + 22) &&& PE_IMAGE_FILE_EXECUTABLE) != 0
       && readU16Le bs (peOff + 24) == PE_OPT_MAGIC_PE32PLUS then
      .pe32PlusExec
    else .unrecognizedOrTruncated
  else if n ≥ 20 && (readU16Le bs 0 == 0x8664 || readU16Le bs 0 == 0xAA64) then
    .relocatableObject
  else if n ≥ WASM_HDR_MIN
          && byteAt bs 0 == WASM_MAGIC0
          && byteAt bs 1 == WASM_MAGIC1
          && byteAt bs 2 == WASM_MAGIC2
          && byteAt bs 3 == WASM_MAGIC3 then
    .wasm32Module
  else
    .unrecognizedOrTruncated

/-- Returns `true` iff `cls` is a linked native executable (ELF64 `ET_EXEC`/`ET_DYN`,
    Mach-O 64 `MH_EXECUTE`, or PE32+ executable). Strictly rejects relocatable objects. -/
def isLinkedExecutableClass : BinaryArtifactClass → Bool
  | .elf64Exec | .elf64Pie | .macho64Exec | .pe32PlusExec => true
  | .wasm32Module | .relocatableObject | .unrecognizedOrTruncated => false

/-- POSIX `chmod(0755)` gate mirroring `fs_io.output_bin_is_exec` (`fs_io.zed:396-413`):
    grants executable permissions ONLY to linked POSIX executables (`elf64Exec`,
    `elf64Pie`, `macho64Exec`), NEVER to relocatable `.o` files. -/
def chmod0755Allowed (bs : List Nat) : Bool :=
  match classifyBinaryArtifact bs with
  | .elf64Exec | .elf64Pie | .macho64Exec => true
  | _ => false

/-- Outcome of the E29 `check-exe` executable hygiene gate (`cli_test_discover.zed:434-463`). -/
inductive CheckExeOutcome where
  | ok (cls : BinaryArtifactClass) (byteLen : Nat)
  | failRelocatableObjectNotLinked
  | failUnrecognizedOrTruncated
  | failSizeBudgetExceeded
  | failForbiddenMarker
  deriving DecidableEq, Repr

/-- E29 `check-exe` gate: requires a linked executable (explicitly distinguishing
    unlinked relocatable `.o`/`.obj` from unknown/truncated bytes), enforces
    optional `maxSizeBytes` (`0` = unlimited), and rejects forbidden compiler/debug
    markers (`.debug_info`, `.debug_line`, `rustc_demangle`, `zed_codegen`,
    `zed_check`, `zed_syntax`). -/
def checkExeGate (bs : List Nat) (maxSizeBytes : Nat) (hasForbiddenMarker : Bool) :
    CheckExeOutcome :=
  match classifyBinaryArtifact bs with
  | .relocatableObject => .failRelocatableObjectNotLinked
  | .unrecognizedOrTruncated => .failUnrecognizedOrTruncated
  | .wasm32Module => .failUnrecognizedOrTruncated
  | cls =>
    if maxSizeBytes > 0 && bs.length > maxSizeBytes then
      .failSizeBudgetExceeded
    else if hasForbiddenMarker then
      .failForbiddenMarker
    else
      .ok cls bs.length

/-! ### Canonical Header Constructors for Phase-1 Objects & Phase-2 Linked Executables -/

/-- Builds a 64-byte ELF64 header with specified `e_type` (`ET_REL=1`, `ET_EXEC=2`, `ET_DYN=3`). -/
def mkElf64Header (eType : Nat) : List Nat :=
  [ELF_MAGIC0, ELF_MAGIC1, ELF_MAGIC2, ELF_MAGIC3, ELF_CLASS64, 1, 1, 0,
   0, 0, 0, 0, 0, 0, 0, 0,
   eType % 256, eType / 256] ++ List.replicate 46 0

/-- Builds a 32-byte little-endian Mach-O 64 header with specified `filetype`
    (`MH_OBJECT=1`, `MH_EXECUTE=2`). -/
def mkMacho64LeHeader (fileType : Nat) : List Nat :=
  [0xCF, 0xFA, 0xED, 0xFE, 0x07, 0x00, 0x00, 0x01,
   0x03, 0x00, 0x00, 0x00, fileType % 256, 0x00, 0x00, 0x00] ++ List.replicate 16 0

/-- Builds a minimal 96-byte PE32+ executable header (`MZ` at 0, `e_lfanew = 64` at 60,
    `PE\0\0` at 64, `IMAGE_FILE_EXECUTABLE_IMAGE` at 86, `PE32+` `0x020B` at 88). -/
def mkPe32PlusExecHeader : List Nat :=
  [PE_DOS_M, PE_DOS_Z] ++ List.replicate 58 0 ++
  [64, 0, 0, 0] ++ -- e_lfanew = 64
  [0x50, 0x45, 0x00, 0x00] ++ -- "PE\0\0"
  List.replicate 18 0 ++
  [0x02, 0x00] ++ -- Characteristics: IMAGE_FILE_EXECUTABLE_IMAGE
  [0x0B, 0x02] ++ -- OptionalHeader.Magic: PE32+ (0x020B)
  List.replicate 6 0

/-- Builds a minimal 20-byte Windows COFF64 `.obj` header (`Machine = 0x8664`). -/
def mkCoff64ObjHeader : List Nat :=
  [0x64, 0x86] ++ List.replicate 18 0

/-- Phase-1 relocatable object emission model for native targets. -/
def phase1EmitObject : TargetObjKind → List Nat
  | .x64LinuxElf | .arm64LinuxElf | .riscv64LinuxElf => mkElf64Header ELF_ET_REL
  | .x64MacosMacho | .arm64MacosMacho => mkMacho64LeHeader MACHO_MH_OBJECT
  | .x64WindowsCoff | .arm64WindowsCoff => mkCoff64ObjHeader
  | .wasm32Wasi => [WASM_MAGIC0, WASM_MAGIC1, WASM_MAGIC2, WASM_MAGIC3, 1, 0, 0, 0]

/-- Phase-2 native linker model: consumes a verified Phase-1 relocatable object
    and emits a linked native executable for the corresponding OS ABI. -/
def phase2NativeLink (k : TargetObjKind) (objBytes : List Nat) : Option (List Nat) :=
  if classifyBinaryArtifact objBytes == .relocatableObject then
    match k with
    | .x64LinuxElf | .arm64LinuxElf | .riscv64LinuxElf => some (mkElf64Header ELF_ET_EXEC)
    | .x64MacosMacho | .arm64MacosMacho => some (mkMacho64LeHeader MACHO_MH_EXECUTE)
    | .x64WindowsCoff | .arm64WindowsCoff => some mkPe32PlusExecHeader
    | .wasm32Wasi => none
  else
    none

/-! ### E29 Positive Soundness Theorems -/

theorem e29_elf64_exec_accepted :
    classifyBinaryArtifact (mkElf64Header ELF_ET_EXEC) = .elf64Exec ∧
    isLinkedExecutableClass (classifyBinaryArtifact (mkElf64Header ELF_ET_EXEC)) = true ∧
    chmod0755Allowed (mkElf64Header ELF_ET_EXEC) = true ∧
    checkExeGate (mkElf64Header ELF_ET_EXEC) 1000000 false = .ok .elf64Exec 64 := by
  decide

theorem e29_elf64_pie_accepted :
    classifyBinaryArtifact (mkElf64Header ELF_ET_DYN) = .elf64Pie ∧
    isLinkedExecutableClass (classifyBinaryArtifact (mkElf64Header ELF_ET_DYN)) = true ∧
    chmod0755Allowed (mkElf64Header ELF_ET_DYN) = true ∧
    checkExeGate (mkElf64Header ELF_ET_DYN) 1000000 false = .ok .elf64Pie 64 := by
  decide

theorem e29_macho64_exec_accepted :
    classifyBinaryArtifact (mkMacho64LeHeader MACHO_MH_EXECUTE) = .macho64Exec ∧
    isLinkedExecutableClass (classifyBinaryArtifact (mkMacho64LeHeader MACHO_MH_EXECUTE)) = true ∧
    chmod0755Allowed (mkMacho64LeHeader MACHO_MH_EXECUTE) = true ∧
    checkExeGate (mkMacho64LeHeader MACHO_MH_EXECUTE) 1000000 false = .ok .macho64Exec 32 := by
  decide

theorem e29_pe32plus_exec_accepted :
    classifyBinaryArtifact mkPe32PlusExecHeader = .pe32PlusExec ∧
    isLinkedExecutableClass (classifyBinaryArtifact mkPe32PlusExecHeader) = true ∧
    checkExeGate mkPe32PlusExecHeader 1000000 false = .ok .pe32PlusExec 96 := by
  decide

/-- **E29 Two-Phase Build Soundness**: for every native OS × ISA target, Phase 1
    produces a relocatable object (never falsely marked executable), and Phase 2
    links it into a valid native executable accepted by `checkExeGate`. -/
theorem e29_two_phase_native_sound (k : TargetObjKind) (hNative : k ≠ .wasm32Wasi) :
    let obj := phase1EmitObject k
    classifyBinaryArtifact obj = .relocatableObject ∧
    chmod0755Allowed obj = false ∧
    ∃ exe, phase2NativeLink k obj = some exe ∧
      isLinkedExecutableClass (classifyBinaryArtifact exe) = true ∧
      ∃ cls n, checkExeGate exe 1000000 false = .ok cls n := by
  cases k with
  | wasm32Wasi => exact absurd rfl hNative
  | x64LinuxElf =>
    refine ⟨by decide, by decide, mkElf64Header ELF_ET_EXEC, by decide, by decide, .elf64Exec, 64, by decide⟩
  | arm64LinuxElf =>
    refine ⟨by decide, by decide, mkElf64Header ELF_ET_EXEC, by decide, by decide, .elf64Exec, 64, by decide⟩
  | riscv64LinuxElf =>
    refine ⟨by decide, by decide, mkElf64Header ELF_ET_EXEC, by decide, by decide, .elf64Exec, 64, by decide⟩
  | x64MacosMacho =>
    refine ⟨by decide, by decide, mkMacho64LeHeader MACHO_MH_EXECUTE, by decide, by decide, .macho64Exec, 32, by decide⟩
  | arm64MacosMacho =>
    refine ⟨by decide, by decide, mkMacho64LeHeader MACHO_MH_EXECUTE, by decide, by decide, .macho64Exec, 32, by decide⟩
  | x64WindowsCoff =>
    refine ⟨by decide, by decide, mkPe32PlusExecHeader, by decide, by decide, .pe32PlusExec, 96, by decide⟩
  | arm64WindowsCoff =>
    refine ⟨by decide, by decide, mkPe32PlusExecHeader, by decide, by decide, .pe32PlusExec, 96, by decide⟩

/-! ### E29 Negative Counterexample / Fail-Closed Rejection Theorems -/

/-- Negative Control E29-1: ELF64 relocatable `.o` (`ET_REL`) is strictly rejected
    as a linked executable and NEVER granted POSIX `0755`. -/
theorem e29_reject_elf_et_rel :
    classifyBinaryArtifact (mkElf64Header ELF_ET_REL) = .relocatableObject ∧
    isLinkedExecutableClass (classifyBinaryArtifact (mkElf64Header ELF_ET_REL)) = false ∧
    chmod0755Allowed (mkElf64Header ELF_ET_REL) = false ∧
    checkExeGate (mkElf64Header ELF_ET_REL) 0 false = .failRelocatableObjectNotLinked := by
  decide

/-- Negative Control E29-2: Mach-O 64 relocatable `.o` (`MH_OBJECT`) is strictly
    rejected as a linked executable and NEVER granted POSIX `0755`. -/
theorem e29_reject_macho_mh_object :
    classifyBinaryArtifact (mkMacho64LeHeader MACHO_MH_OBJECT) = .relocatableObject ∧
    isLinkedExecutableClass (classifyBinaryArtifact (mkMacho64LeHeader MACHO_MH_OBJECT)) = false ∧
    chmod0755Allowed (mkMacho64LeHeader MACHO_MH_OBJECT) = false ∧
    checkExeGate (mkMacho64LeHeader MACHO_MH_OBJECT) 0 false = .failRelocatableObjectNotLinked := by
  decide

/-- Negative Control E29-3: Windows COFF64 `.obj` is strictly rejected as a linked PE32+ executable. -/
theorem e29_reject_coff64_obj :
    classifyBinaryArtifact mkCoff64ObjHeader = .relocatableObject ∧
    isLinkedExecutableClass (classifyBinaryArtifact mkCoff64ObjHeader) = false ∧
    checkExeGate mkCoff64ObjHeader 0 false = .failRelocatableObjectNotLinked := by
  decide

/-- Negative Control E29-4: Truncated ELF header (`< 64` bytes) is rejected fail-closed. -/
theorem e29_reject_truncated_elf :
    let trunc := [ELF_MAGIC0, ELF_MAGIC1, ELF_MAGIC2, ELF_MAGIC3, ELF_CLASS64, 1, 1, 0]
    classifyBinaryArtifact trunc = .unrecognizedOrTruncated ∧
    chmod0755Allowed trunc = false ∧
    checkExeGate trunc 0 false = .failUnrecognizedOrTruncated := by
  decide

/-- Negative Control E29-5: Executable exceeding `--max-size-bytes` budget is rejected. -/
theorem e29_reject_oversize_budget :
    checkExeGate (mkElf64Header ELF_ET_EXEC) 32 false = .failSizeBudgetExceeded := by
  decide

/-- Negative Control E29-6: Executable containing forbidden debug/compiler marker is rejected. -/
theorem e29_reject_forbidden_marker :
    checkExeGate (mkElf64Header ELF_ET_EXEC) 1000000 true = .failForbiddenMarker := by
  decide

/-- Negative Control E29-7: Phase-1 `stage1 build` rejects dishonest extensionless or `.exe` output paths. -/
theorem e29_reject_phase1_wrong_ext :
    validatePhase1OutPath .x64LinuxElf ['a', 'p', 'p'] = false ∧
    validatePhase1OutPath .x64LinuxElf ['a', 'p', 'p', '.', 'e', 'x', 'e'] = false ∧
    validatePhase1OutPath .x64LinuxElf ['a', 'p', 'p', '.', 'o'] = true ∧
    validatePhase1OutPath .x64WindowsCoff ['a', 'p', 'p', '.', 'o', 'b', 'j'] = true ∧
    validatePhase1OutPath .wasm32Wasi ['a', 'p', 'p', '.', 'w', 'a', 's', 'm'] = true := by
  decide

/-! =========================================================================
    PART III: UNIFIED MASTER THEOREM & ZERO-TRUST AXIOM AUDIT
    ========================================================================= -/

/-- **Unified Master Theorem (`stage1_e29_s67_build_link_bounds_sound`)**:
    Simultaneously certifies:
    1. **S67 Linear Bounds & Length Soundness**: every S67-accepted access
       (covering `for`, `loop`, `if`, `Bytes`, `2*i`, `div 2`, reverse indexing)
       is strictly in-bounds (`0 ≤ idx < len`) and `@cryptosafe`-clean;
    2. **S67 Non-Empty `for` Divisor Totality**: `for j in 0..<n` guarantees
       `n ≥ 1` and `2 * n ≥ 2` (`bluestein_core`);
    3. **S53 & `@cryptosafe` Fail-Closed Rejections**: off-by-one, unguarded,
       UTF-8 `byte_len`-for-`char_at`, negative-start divisor, and secret-index
       programs are rejected;
    4. **E29 Two-Phase Object-Emit + Native-Link Contract**: Phase 1 emits
       relocatable objects (`.o`/`.obj`, never falsely `chmod 0755` or accepted
       as linked executables), while Phase 2 produces valid ELF64/Mach-O 64/PE32+
       executables passing `checkExeGate`, with fail-closed rejection of `ET_REL`,
       `MH_OBJECT`, COFF `.obj`, truncated headers, oversize binaries, and
       forbidden debug markers. -/
theorem stage1_e29_s67_build_link_bounds_sound :
    -- (1) Universal S67 + @cryptosafe access soundness
    (∀ (env : RuntimeEnv) (isCS : Bool) (isSec : VarId → Bool)
       (gf : FactTable) (c : CollId) (d : LengthDim) (e : LinExpr),
       Satisfies env gf →
       s67CheckAccess isCS isSec gf (env.collKind c) c d e = .accepted →
       (0 ≤ evalLin env e ∧ evalLin env e < env.lenInt c d) ∧
       (isCS = true → e.isSecretTainted isSec = false)) ∧
    -- (2) Non-empty `for` divisor totality (`bluestein_core`)
    (∀ (nVal jVal : Int), 0 ≤ jVal → jVal < nVal →
       1 ≤ nVal ∧ 2 ≤ 2 * nVal ∧ nVal ≠ 0 ∧ 2 * nVal ≠ 0) ∧
    -- (3) S53 & @cryptosafe fail-closed rejections
    (s67CheckAccess false (fun _ => false) [.loBound 0 0, .ltMargin 0 .elemLen 0 0]
       .arr 0 .elemLen (.addConst 0 1) = .rejectedUnhandledOutOfBounds ∧
     s67CheckAccess true (fun v => v == 0) [.loBound 0 0, .ltMargin 0 .elemLen 0 0]
       .arr 0 .elemLen (.var 0) = .rejectedCryptoSafeSecretIndex) ∧
    -- (4) E29 two-phase native build-link soundness + relocatable `.o` rejection
    (∀ (k : TargetObjKind), k ≠ .wasm32Wasi →
       let obj := phase1EmitObject k
       classifyBinaryArtifact obj = .relocatableObject ∧
       chmod0755Allowed obj = false ∧
       ∃ exe, phase2NativeLink k obj = some exe ∧
         isLinkedExecutableClass (classifyBinaryArtifact exe) = true ∧
         ∃ cls n, checkExeGate exe 1000000 false = .ok cls n) ∧
    (checkExeGate (mkElf64Header ELF_ET_REL) 0 false = .failRelocatableObjectNotLinked ∧
     checkExeGate (mkMacho64LeHeader MACHO_MH_OBJECT) 0 false = .failRelocatableObjectNotLinked ∧
     checkExeGate mkCoff64ObjHeader 0 false = .failRelocatableObjectNotLinked) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro env isCS isSec gf c d e hsat hacc
    exact s67CheckAccess_sound hsat hacc
  · intro nVal jVal hjlo hjhi
    exact bluestein_for_divisor_nonzero nVal jVal hjlo hjhi
  · exact ⟨s53_reject_unguarded_plus1.1, s67_cryptosafe_reject_secret_idx.2⟩
  · intro k hNative
    exact e29_two_phase_native_sound k hNative
  · exact ⟨e29_reject_elf_et_rel.2.2.2, e29_reject_macho_mh_object.2.2.2, e29_reject_coff64_obj.2.2⟩

#print axioms ZedVerify.Stage1E29S67BuildLinkBoundsSound.stage1_e29_s67_build_link_bounds_sound

end ZedVerify.Stage1E29S67BuildLinkBoundsSound
