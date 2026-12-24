/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  x86-64 Short rel8 Branch Relaxation Convergence & Target Exactness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ShortBranchRelaxSound.lean
  Mirrors:
    zed/backend/x64_full/branch_relax.zed
    zed/backend/x64_full/encode.zed

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering variable-length x86-64 machine-block layout
  where branches shrink monotonically from `rel32` (5B `E9 rel32` for `JMP`,
  6B `0F 80+cc rel32` for `Jcc`) to `rel8` (2B `EB rel8` / `70+cc rel8`) when
  signed displacement lies in `[-128, 127]`:

    Part 1 — x86-64 Branch Encoding Lengths & Signed `rel8`/`rel32` Arithmetic
      - `BranchKind`, `BranchWidth`, `branchLen`, `shortSaved`
      - `branchLen_shrink_lt`, `branchLen_shrink_le`, `branchLen_add_saved`
      - `fitsRel8`, `fitsRel32`, `fitsRel8_iff`, `fitsRel32_iff`, `fitsRel8_implies_fitsRel32`
      - `encodeRel8`, `decodeRel8`, `decodeRel8_encodeRel8_exact`
      - `encodeRel32`, `decodeRel32`, `decodeRel32_encodeRel32_exact`
      - Little-endian 32-bit byte serialization round-trip `decodeLe32_encodeLe32`

    Part 2 — Variable-Length Machine-Block Layout & Monotone Shrinking
      - `MachItem`, `itemLen`, `offsetAt`, `totalSize`, `bytesSaved`, `branchDisp`
      - `ShrinkLe` (`cfg₁ ≤ cfg₂` iff every `rel8` in `cfg₁` stays `rel8` in `cfg₂`)
      - `offsetAt_mono_shrink`, `totalSize_add_bytesSaved`
      - `branchDisp_forward_shrink_bounds`, `branchDisp_backward_shrink_bounds`
      - `fitsRel8_preserved_under_shrink`, `fitsRel32_preserved_under_shrink`

    Part 3 — Monotone Fixed-Point Relaxation & `≤ |branches|` Termination
      - `relaxStep`, `relaxStep_extends`, `relaxStep_order_mono`
      - `AllShortValid`, `AllLongValid`, `allShortValid_relaxStep`, `allLongValid_relaxStep`
      - `numBranches`, `longBranchCount`, `longBranchCount_init`
      - `longBranchCount_relaxStep_lt_of_ne`, `cfgEqOn_relaxStep_of_longBranchCount_zero`
      - `relaxLoop`, `relaxProg`, `relaxSteps`, `relaxProgSteps`
      - `relaxProg_is_fixpoint`, `relaxProg_steps_le_numBranches`
      - `relaxProg_allShortValid`, `relaxProg_allLongValid`, `relaxProg_no_missed_short`

    Part 4 — Byte-Level Emission & Exact Signed Target-Offset Preservation
      - `emitBranch`, `emitBranch_length`, `decodeBranchTarget`
      - `emitted_branch_target_exact_short`, `emitted_branch_target_exact_long`
      - `relaxed_program_target_exact` (end-to-end soundness theorem)

    Part 5 — Boundary Counterexamples (`disp = 128` and `disp = -129`) & Witnesses
      - `boundary_disp_128_must_stay_rel32_jmp`, `boundary_disp_128_must_stay_rel32_jcc`
      - `boundary_disp_neg129_must_stay_rel32_jmp`, `boundary_disp_neg129_must_stay_rel32_jcc`
      - `neg_force_rel8_disp128_corrupts_target`, `neg_force_rel8_dispNeg129_corrupts_target`
      - `witness_boundary_disp_127_shrinks_exact`, `witness_boundary_disp_neg128_shrinks_exact`
      - `witness_cascade_two_pass_convergence`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/ShortBranchRelaxSound.lean
-/

namespace ZedVerify.ShortBranchRelaxSound

/-! ============================================================================
    Section 1: x86-64 Branch Encoding Lengths & Signed `rel8`/`rel32` Arithmetic
    ============================================================================ -/

/-- Relaxable x86-64 relative branch kind: unconditional `JMP` or conditional `Jcc`. -/
inductive BranchKind where
  | jmp
  | jcc (cc : Fin 16)
  deriving DecidableEq, Repr

/-- Encoding width of a relative x86-64 branch instruction. -/
inductive BranchWidth where
  | rel32
  | rel8
  deriving DecidableEq, Repr

/-- Encoded byte length of an x86-64 relative branch:
    - `JMP rel32` (`E9 rel32`) = 5 bytes
    - `Jcc rel32` (`0F 80+cc rel32`) = 6 bytes
    - `JMP rel8` (`EB rel8`) / `Jcc rel8` (`70+cc rel8`) = 2 bytes -/
def branchLen : BranchKind → BranchWidth → Nat
  | .jmp,   .rel32 => 5
  | .jcc _, .rel32 => 6
  | _,      .rel8  => 2

/-- Bytes saved when shrinking a branch from `rel32` to `rel8`. -/
def shortSaved : BranchKind → Nat
  | .jmp   => 3
  | .jcc _ => 4

theorem branchLen_shrink_lt (k : BranchKind) :
    branchLen k .rel8 < branchLen k .rel32 := by
  cases k <;> simp [branchLen]

theorem branchLen_shrink_le (k : BranchKind) :
    branchLen k .rel8 ≤ branchLen k .rel32 := by
  cases k <;> simp [branchLen]

theorem branchLen_add_saved (k : BranchKind) :
    branchLen k .rel8 + shortSaved k = branchLen k .rel32 := by
  cases k <;> rfl

/-- Signed 8-bit relative displacement range check: `disp ∈ [-128, 127]`. -/
def fitsRel8 (disp : Int) : Bool :=
  decide (-128 ≤ disp ∧ disp ≤ 127)

/-- Signed 32-bit relative displacement range check: `disp ∈ [-2^31, 2^31 - 1]`. -/
def fitsRel32 (disp : Int) : Bool :=
  decide (-2147483648 ≤ disp ∧ disp ≤ 2147483647)

theorem fitsRel8_iff (d : Int) :
    fitsRel8 d = true ↔ -128 ≤ d ∧ d ≤ 127 := by
  simp [fitsRel8]

theorem fitsRel32_iff (d : Int) :
    fitsRel32 d = true ↔ -2147483648 ≤ d ∧ d ≤ 2147483647 := by
  simp [fitsRel32]

theorem fitsRel8_implies_fitsRel32 {d : Int} (h : fitsRel8 d = true) :
    fitsRel32 d = true := by
  rw [fitsRel8_iff] at h
  rw [fitsRel32_iff]
  omega

/-- Two's-complement 8-bit signed displacement encoder (`BitVec 8`). -/
def encodeRel8 (d : Int) : BitVec 8 :=
  BitVec.ofInt 8 d

/-- Architectural x86-64 sign-extension of an 8-bit displacement byte to signed `Int`. -/
def decodeRel8 (b : BitVec 8) : Int :=
  b.toInt

/-- Two's-complement 32-bit signed displacement encoder (`BitVec 32`). -/
def encodeRel32 (d : Int) : BitVec 32 :=
  BitVec.ofInt 32 d

/-- Architectural x86-64 sign-extension of a 32-bit displacement to signed `Int`. -/
def decodeRel32 (b : BitVec 32) : Int :=
  b.toInt

theorem decodeRel8_encodeRel8_exact {d : Int} (h : fitsRel8 d = true) :
    decodeRel8 (encodeRel8 d) = d := by
  rw [fitsRel8_iff] at h
  unfold decodeRel8 encodeRel8
  rw [BitVec.toInt_ofInt]
  dsimp only [Int.bmod]
  have h1 : -128 ≤ d := h.1
  have h2 : d ≤ 127 := h.2
  omega

theorem decodeRel32_encodeRel32_exact {d : Int} (h : fitsRel32 d = true) :
    decodeRel32 (encodeRel32 d) = d := by
  rw [fitsRel32_iff] at h
  unfold decodeRel32 encodeRel32
  rw [BitVec.toInt_ofInt]
  dsimp only [Int.bmod]
  have h1 : -2147483648 ≤ d := h.1
  have h2 : d ≤ 2147483647 := h.2
  omega

/-- Little-endian 4-byte serialization of a 32-bit two's-complement word. -/
def encodeLe32 (w : BitVec 32) : List (BitVec 8) :=
  [ w.extractLsb' 0 8
  , w.extractLsb' 8 8
  , w.extractLsb' 16 8
  , w.extractLsb' 24 8 ]

/-- Little-endian 4-byte deserialization into a 32-bit word. -/
def decodeLe32 (b0 b1 b2 b3 : BitVec 8) : BitVec 32 :=
  b3 ++ b2 ++ b1 ++ b0

theorem decodeLe32_encodeLe32 (w : BitVec 32) :
    decodeLe32 (w.extractLsb' 0 8) (w.extractLsb' 8 8)
               (w.extractLsb' 16 8) (w.extractLsb' 24 8) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [decodeLe32, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h0 : i < 8
  · simp [h0]
  · by_cases h1 : i - 8 < 8
    · have ha : 8 + (i - 8) = i := by omega
      simp [h0, h1, ha]
    · by_cases h2 : i - 8 - 8 < 8
      · have ha : 16 + (i - 8 - 8) = i := by omega
        simp [h0, h1, h2, ha]
      · have ha : 24 + (i - 8 - 8 - 8) = i := by omega
        have hlt : i - 8 - 8 - 8 < 8 := by omega
        simp [h0, h1, h2, hlt, ha]

/-! ============================================================================
    Section 2: Variable-Length Machine-Block Layout & Monotone Shrinking
    ============================================================================ -/

/-- Item in a variable-length x86-64 machine-block stream. -/
inductive MachItem where
  | fixed (len : Nat)
  | label (id : Nat)
  | branch (kind : BranchKind) (target : Nat)
  deriving DecidableEq, Repr

/-- Whether a `MachItem` is a relaxable branch instruction. -/
def MachItem.isBranch : MachItem → Bool
  | .branch _ _ => true
  | _           => false

/-- Byte length of a `MachItem` under a short-branch flag (`true` = `rel8`, `false` = `rel32`). -/
def itemLen (it : MachItem) (isShort : Bool) : Nat :=
  match it with
  | .fixed len  => len
  | .label _    => 0
  | .branch k _ => branchLen k (if isShort then .rel8 else .rel32)

theorem itemLen_branch_pos (k : BranchKind) (tgt : Nat) (b : Bool) :
    0 < itemLen (.branch k tgt) b := by
  cases k <;> cases b <;> simp [itemLen, branchLen]

theorem itemLen_mono_bool (it : MachItem) {b₁ b₂ : Bool} (h : b₁ = true → b₂ = true) :
    itemLen it b₂ ≤ itemLen it b₁ := by
  cases it with
  | fixed len => exact Nat.le_refl len
  | label _ => exact Nat.le_refl 0
  | branch k _ =>
      cases b₁ <;> cases b₂
      · exact Nat.le_refl _
      · exact branchLen_shrink_le k
      · exact absurd (h rfl) Bool.false_ne_true
      · exact Nat.le_refl _

/-- Byte offset of item index `k` in `prog` under configuration `cfg : Nat → Bool`
    (where `cfg i = true` denotes `rel8` and `cfg i = false` denotes `rel32`). -/
def offsetAtAux : List MachItem → (Nat → Bool) → Nat → Nat → Nat
  | [], _, _, _ => 0
  | _, _, _, 0 => 0
  | it :: rest, cfg, idx, k + 1 =>
      itemLen it (cfg idx) + offsetAtAux rest cfg (idx + 1) k

def offsetAt (prog : List MachItem) (cfg : Nat → Bool) (k : Nat) : Nat :=
  offsetAtAux prog cfg 0 k

/-- Total emitted byte size of `prog` under configuration `cfg`. -/
def totalSize (prog : List MachItem) (cfg : Nat → Bool) : Nat :=
  offsetAt prog cfg prog.length

/-- Sum of bytes saved across all branches shrunk to `rel8`. -/
def bytesSavedAux : List MachItem → (Nat → Bool) → Nat → Nat
  | [], _, _ => 0
  | it :: rest, cfg, idx =>
      let s := match it with
        | .branch k _ => if cfg idx then shortSaved k else 0
        | _           => 0
      s + bytesSavedAux rest cfg (idx + 1)

def bytesSaved (prog : List MachItem) (cfg : Nat → Bool) : Nat :=
  bytesSavedAux prog cfg 0

/-- Initial conservative configuration: every branch starts as `rel32` (`false`). -/
def initCfg : Nat → Bool := fun _ => false

theorem offsetAtAux_add_bytesSavedAux (prog : List MachItem) (cfg : Nat → Bool) (idx : Nat) :
    offsetAtAux prog cfg idx prog.length + bytesSavedAux prog cfg idx =
      offsetAtAux prog initCfg idx prog.length := by
  induction prog generalizing idx with
  | nil => rfl
  | cons it rest ih =>
      simp only [List.length_cons, offsetAtAux, bytesSavedAux, initCfg]
      have hrec := ih (idx + 1)
      cases it with
      | fixed len =>
          simp only [itemLen]
          omega
      | label lbl =>
          simp only [itemLen]
          omega
      | branch k tgt =>
          cases cfg idx <;> simp only [itemLen, Bool.false_eq_true, ↓reduceIte]
          · omega
          · have hs := branchLen_add_saved k
            omega

theorem totalSize_add_bytesSaved (prog : List MachItem) (cfg : Nat → Bool) :
    totalSize prog cfg + bytesSaved prog cfg = totalSize prog initCfg :=
  offsetAtAux_add_bytesSavedAux prog cfg 0

/-- Partial order on branch-width configurations: `ShrinkLe cfg₁ cfg₂` means every
    branch already shrunk to `rel8` in `cfg₁` remains `rel8` in `cfg₂`. -/
def ShrinkLe (cfg₁ cfg₂ : Nat → Bool) : Prop :=
  ∀ i : Nat, cfg₁ i = true → cfg₂ i = true

theorem shrinkLe_refl (cfg : Nat → Bool) : ShrinkLe cfg cfg :=
  fun _ h => h

theorem shrinkLe_trans {c₁ c₂ c₃ : Nat → Bool}
    (h12 : ShrinkLe c₁ c₂) (h23 : ShrinkLe c₂ c₃) : ShrinkLe c₁ c₃ :=
  fun i h => h23 i (h12 i h)

theorem shrinkLe_init (cfg : Nat → Bool) : ShrinkLe initCfg cfg :=
  fun _ h => absurd h Bool.false_ne_true

/-- Segment byte length between item indices `a` and `b` (`a ≤ b`). -/
def segLenAux : List MachItem → (Nat → Bool) → Nat → Nat → Nat → Nat
  | [], _, _, _, _ => 0
  | it :: rest, cfg, idx, a, b =>
      let cur := if a ≤ idx ∧ idx < b then itemLen it (cfg idx) else 0
      cur + segLenAux rest cfg (idx + 1) a b

theorem offsetAtAux_eq_segLenAux (prog : List MachItem) (cfg : Nat → Bool) (idx k : Nat) :
    offsetAtAux prog cfg idx k = segLenAux prog cfg idx idx (idx + k) := by
  induction prog generalizing idx k with
  | nil => rfl
  | cons it rest ih =>
      cases k with
      | zero =>
          simp only [offsetAtAux, segLenAux, Nat.add_zero]
          have h0 : (if idx ≤ idx ∧ idx < idx then itemLen it (cfg idx) else 0) = 0 := by split <;> omega
          rw [h0, Nat.zero_add]
          clear ih
          have hzero : ∀ (xs : List MachItem) (j : Nat), idx < j →
              segLenAux xs cfg j idx idx = 0 := by
            intro xs
            induction xs with
            | nil => intro _ _; rfl
            | cons y ys ihy =>
                intro j hj
                simp only [segLenAux]
                have hn : (if idx ≤ j ∧ j < idx then itemLen y (cfg j) else 0) = 0 := by split <;> omega
                rw [hn, Nat.zero_add]
                exact ihy (j + 1) (by omega)
          exact (hzero rest (idx + 1) (by omega)).symm
      | succ k' =>
          simp only [offsetAtAux, segLenAux]
          have hlt : (if idx ≤ idx ∧ idx < idx + (k' + 1) then itemLen it (cfg idx) else 0) = itemLen it (cfg idx) := by split <;> omega
          rw [hlt]
          have hshift : idx + (k' + 1) = (idx + 1) + k' := by omega
          rw [hshift, ih (idx + 1) k']
          congr 1
          clear ih hlt hshift
          have hlow : ∀ (xs : List MachItem) (j a₁ a₂ b : Nat),
              a₁ ≤ j → a₂ ≤ j → segLenAux xs cfg j a₁ b = segLenAux xs cfg j a₂ b := by
            intro xs
            induction xs with
            | nil => intro _ _ _ _ _ _; rfl
            | cons y ys ihy =>
                intro j a₁ a₂ b ha₁ ha₂
                simp only [segLenAux]
                have hiff : (a₁ ≤ j ∧ j < b) ↔ (a₂ ≤ j ∧ j < b) := by omega
                simp only [hiff]
                congr 1
                exact ihy (j + 1) a₁ a₂ b (by omega) (by omega)
          exact hlow rest (idx + 1) (idx + 1) idx (idx + 1 + k') (by omega) (by omega)

theorem segLenAux_split (prog : List MachItem) (cfg : Nat → Bool) (idx a m b : Nat)
    (ham : a ≤ m) (hmb : m ≤ b) :
    segLenAux prog cfg idx a m + segLenAux prog cfg idx m b =
      segLenAux prog cfg idx a b := by
  induction prog generalizing idx with
  | nil => rfl
  | cons it rest ih =>
      simp only [segLenAux]
      have hrec := ih (idx + 1)
      split <;> split <;> split <;> omega

theorem segLenAux_mono_shrink (prog : List MachItem) {cfg₁ cfg₂ : Nat → Bool}
    (hle : ShrinkLe cfg₁ cfg₂) (idx a b : Nat) :
    segLenAux prog cfg₂ idx a b ≤ segLenAux prog cfg₁ idx a b := by
  induction prog generalizing idx with
  | nil => exact Nat.le_refl 0
  | cons it rest ih =>
      simp only [segLenAux]
      have hrec := ih (idx + 1)
      split
      · have hitem : itemLen it (cfg₂ idx) ≤ itemLen it (cfg₁ idx) :=
          itemLen_mono_bool it (hle idx)
        omega
      · omega

theorem offsetAt_add_segLen (prog : List MachItem) (cfg : Nat → Bool) {a b : Nat} (hab : a ≤ b) :
    offsetAt prog cfg a + segLenAux prog cfg 0 a b = offsetAt prog cfg b := by
  unfold offsetAt
  rw [offsetAtAux_eq_segLenAux, offsetAtAux_eq_segLenAux]
  simp only [Nat.zero_add]
  exact segLenAux_split prog cfg 0 0 a b (Nat.zero_le a) hab

theorem offsetAt_mono_index (prog : List MachItem) (cfg : Nat → Bool) {a b : Nat} (hab : a ≤ b) :
    offsetAt prog cfg a ≤ offsetAt prog cfg b := by
  have h := offsetAt_add_segLen prog cfg hab
  omega

theorem offsetAt_mono_shrink (prog : List MachItem) {cfg₁ cfg₂ : Nat → Bool}
    (hle : ShrinkLe cfg₁ cfg₂) (k : Nat) :
    offsetAt prog cfg₂ k ≤ offsetAt prog cfg₁ k := by
  unfold offsetAt
  rw [offsetAtAux_eq_segLenAux, offsetAtAux_eq_segLenAux]
  exact segLenAux_mono_shrink prog hle 0 0 (0 + k)

/-- Agreement of two configurations on all indices `< n`. -/
def cfgEqOn (n : Nat) (cfg₁ cfg₂ : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | m + 1 => cfgEqOn m cfg₁ cfg₂ && (cfg₁ m == cfg₂ m)

theorem cfgEqOn_iff (n : Nat) (cfg₁ cfg₂ : Nat → Bool) :
    cfgEqOn n cfg₁ cfg₂ = true ↔ ∀ i, i < n → cfg₁ i = cfg₂ i := by
  induction n with
  | zero =>
      simp [cfgEqOn]
  | succ m ih =>
      simp only [cfgEqOn, Bool.and_eq_true, beq_iff_eq, ih]
      constructor
      · intro ⟨hprev, hlast⟩ i hi
        by_cases heq : i = m
        · subst heq; exact hlast
        · exact hprev i (by omega)
      · intro hall
        exact ⟨fun i hi => hall i (by omega), hall m (by omega)⟩

/-- Constructive witness extraction: if `cfgEqOn n cfg₁ cfg₂ = false`, there is
    an explicit index `j < n` where `cfg₁ j ≠ cfg₂ j`. -/
theorem exists_ne_of_cfgEqOn_false (n : Nat) (cfg₁ cfg₂ : Nat → Bool)
    (h : cfgEqOn n cfg₁ cfg₂ = false) :
    ∃ j, j < n ∧ cfg₁ j ≠ cfg₂ j := by
  induction n with
  | zero =>
      simp [cfgEqOn] at h
  | succ m ih =>
      simp only [cfgEqOn] at h
      cases hprev : cfgEqOn m cfg₁ cfg₂
      · obtain ⟨j, hj, hne⟩ := ih hprev
        exact ⟨j, by omega, hne⟩
      · rw [hprev, Bool.true_and] at h
        refine ⟨m, by omega, ?_⟩
        intro heq
        rw [heq, beq_self_eq_true] at h
        exact Bool.noConfusion h

theorem offsetAtAux_congr (prog : List MachItem) (cfg₁ cfg₂ : Nat → Bool) (idx k : Nat)
    (h : ∀ j, idx ≤ j → j < idx + prog.length → cfg₁ j = cfg₂ j) :
    offsetAtAux prog cfg₁ idx k = offsetAtAux prog cfg₂ idx k := by
  induction prog generalizing idx k with
  | nil => rfl
  | cons it rest ih =>
      cases k with
      | zero => rfl
      | succ k' =>
          simp only [offsetAtAux]
          have h0 : cfg₁ idx = cfg₂ idx := h idx (Nat.le_refl _) (by simp)
          rw [h0]
          congr 1
          exact ih (idx + 1) k' (fun j hj1 hj2 => h j (by omega) (by simp; omega))

theorem offsetAt_congr (prog : List MachItem) {cfg₁ cfg₂ : Nat → Bool}
    (heq : cfgEqOn prog.length cfg₁ cfg₂ = true) (k : Nat) :
    offsetAt prog cfg₁ k = offsetAt prog cfg₂ k := by
  rw [cfgEqOn_iff] at heq
  exact offsetAtAux_congr prog cfg₁ cfg₂ 0 k (fun j _ hj => heq j (by omega))

/-- Signed RIP-relative displacement of a branch at index `i` targeting label index `t`:
    `disp = offset(t) - offset(i + 1)` (distance from `next_rip` to target label). -/
def branchDisp (prog : List MachItem) (cfg : Nat → Bool) (i t : Nat) : Int :=
  (offsetAt prog cfg t : Int) - (offsetAt prog cfg (i + 1) : Int)

theorem branchDisp_congr (prog : List MachItem) {cfg₁ cfg₂ : Nat → Bool}
    (heq : cfgEqOn prog.length cfg₁ cfg₂ = true) (i t : Nat) :
    branchDisp prog cfg₁ i t = branchDisp prog cfg₂ i t := by
  unfold branchDisp
  rw [offsetAt_congr prog heq t, offsetAt_congr prog heq (i + 1)]

/-- For a forward branch (`i + 1 ≤ t`), shrinking any subset of branches keeps
    `0 ≤ disp' ≤ disp` (displacement shrinks monotonically toward `0`). -/
theorem branchDisp_forward_shrink_bounds (prog : List MachItem) {cfg₁ cfg₂ : Nat → Bool}
    (hle : ShrinkLe cfg₁ cfg₂) {i t : Nat} (hfwd : i + 1 ≤ t) :
    0 ≤ branchDisp prog cfg₂ i t ∧
      branchDisp prog cfg₂ i t ≤ branchDisp prog cfg₁ i t := by
  unfold branchDisp
  have h1 := offsetAt_add_segLen prog cfg₁ hfwd
  have h2 := offsetAt_add_segLen prog cfg₂ hfwd
  have hseg := segLenAux_mono_shrink prog hle 0 (i + 1) t
  omega

/-- For a backward branch (`t ≤ i + 1`), shrinking any subset of branches keeps
    `disp ≤ disp' ≤ 0` (magnitude shrinks monotonically toward `0`). -/
theorem branchDisp_backward_shrink_bounds (prog : List MachItem) {cfg₁ cfg₂ : Nat → Bool}
    (hle : ShrinkLe cfg₁ cfg₂) {i t : Nat} (hbwd : t ≤ i + 1) :
    branchDisp prog cfg₁ i t ≤ branchDisp prog cfg₂ i t ∧
      branchDisp prog cfg₂ i t ≤ 0 := by
  unfold branchDisp
  have h1 := offsetAt_add_segLen prog cfg₁ hbwd
  have h2 := offsetAt_add_segLen prog cfg₂ hbwd
  have hseg := segLenAux_mono_shrink prog hle 0 t (i + 1)
  omega

/-- Key monotonicity lemma: if a branch's signed displacement fits in `rel8`
    (`[-128, 127]`), it continues to fit in `rel8` after any further shrinking! -/
theorem fitsRel8_preserved_under_shrink (prog : List MachItem) {cfg₁ cfg₂ : Nat → Bool}
    (hle : ShrinkLe cfg₁ cfg₂) (i t : Nat)
    (hfit : fitsRel8 (branchDisp prog cfg₁ i t) = true) :
    fitsRel8 (branchDisp prog cfg₂ i t) = true := by
  rw [fitsRel8_iff] at hfit ⊢
  by_cases hfwd : i + 1 ≤ t
  · have ⟨h0, hle'⟩ := branchDisp_forward_shrink_bounds prog hle hfwd
    omega
  · have hbwd : t ≤ i + 1 := by omega
    have ⟨hle', h0⟩ := branchDisp_backward_shrink_bounds prog hle hbwd
    omega

/-- Signed `rel32` validity is likewise preserved under any further shrinking. -/
theorem fitsRel32_preserved_under_shrink (prog : List MachItem) {cfg₁ cfg₂ : Nat → Bool}
    (hle : ShrinkLe cfg₁ cfg₂) (i t : Nat)
    (hfit : fitsRel32 (branchDisp prog cfg₁ i t) = true) :
    fitsRel32 (branchDisp prog cfg₂ i t) = true := by
  rw [fitsRel32_iff] at hfit ⊢
  by_cases hfwd : i + 1 ≤ t
  · have ⟨h0, hle'⟩ := branchDisp_forward_shrink_bounds prog hle hfwd
    omega
  · have hbwd : t ≤ i + 1 := by omega
    have ⟨hle', h0⟩ := branchDisp_backward_shrink_bounds prog hle hbwd
    omega

/-! ============================================================================
    Section 3: Monotone Fixed-Point Relaxation & `≤ |branches|` Termination
    ============================================================================ -/

/-- Finds the first index in `prog` binding `MachItem.label lbl`. -/
def labelPosAux : List MachItem → Nat → Nat → Option Nat
  | [], _, _ => none
  | .label id :: rest, idx, lbl =>
      if id == lbl then some idx else labelPosAux rest (idx + 1) lbl
  | _ :: rest, idx, lbl => labelPosAux rest (idx + 1) lbl

def labelPos (prog : List MachItem) (lbl : Nat) : Option Nat :=
  labelPosAux prog 0 lbl

/-- Safe element lookup `prog[i]?`. -/
def itemAt (prog : List MachItem) (i : Nat) : Option MachItem :=
  prog[i]?

/-- Single monotone relaxation pass: every already-short branch stays `rel8`, and
    every `rel32` branch whose current signed displacement fits in `[-128, 127]`
    shrinks to `rel8`. Non-branch indices always remain `false`. -/
def relaxStep (prog : List MachItem) (cfg : Nat → Bool) : Nat → Bool :=
  fun i =>
    match itemAt prog i with
    | some (.branch _ tgt) =>
        if cfg i then true
        else
          match labelPos prog tgt with
          | some t => fitsRel8 (branchDisp prog cfg i t)
          | none   => false
    | _ => false

/-- Configuration only marks actual branch indices as `true`. -/
def BranchOnlyCfg (prog : List MachItem) (cfg : Nat → Bool) : Prop :=
  ∀ i : Nat, cfg i = true → ∃ k tgt, itemAt prog i = some (.branch k tgt)

theorem branchOnlyCfg_init (prog : List MachItem) : BranchOnlyCfg prog initCfg :=
  fun _ h => absurd h Bool.false_ne_true

theorem branchOnlyCfg_relaxStep (prog : List MachItem) (cfg : Nat → Bool) :
    BranchOnlyCfg prog (relaxStep prog cfg) := by
  intro i hi
  unfold relaxStep at hi
  cases h : itemAt prog i with
  | none => simp [h] at hi
  | some it =>
      cases it with
      | fixed _ => simp [h] at hi
      | label _ => simp [h] at hi
      | branch k tgt => exact ⟨k, tgt, rfl⟩

/-- Every `relaxStep` monotonically extends the set of shrunk branches. -/
theorem relaxStep_extends (prog : List MachItem) {cfg : Nat → Bool}
    (hbo : BranchOnlyCfg prog cfg) : ShrinkLe cfg (relaxStep prog cfg) := by
  intro i hi
  obtain ⟨k, tgt, hit⟩ := hbo i hi
  simp [relaxStep, hit, hi]

/-- `relaxStep` is order-preserving (monotone) on `ShrinkLe`. -/
theorem relaxStep_order_mono (prog : List MachItem) {cfg₁ cfg₂ : Nat → Bool}
    (hle : ShrinkLe cfg₁ cfg₂) :
    ShrinkLe (relaxStep prog cfg₁) (relaxStep prog cfg₂) := by
  intro i hi
  unfold relaxStep at hi ⊢
  cases hit : itemAt prog i with
  | none => simp [hit] at hi
  | some it =>
      cases it with
      | fixed _ => simp [hit] at hi
      | label _ => simp [hit] at hi
      | branch k tgt =>
          simp only [hit] at hi ⊢
          cases hc1 : cfg₁ i
          · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hi
            cases hc2 : cfg₂ i
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases hlp : labelPos prog tgt with
              | none => simp [hlp] at hi
              | some t =>
                  simp only [hlp] at hi ⊢
                  exact fitsRel8_preserved_under_shrink prog hle i t hi
            · simp
          · have hc2 : cfg₂ i = true := hle i hc1
            simp [hc2]

/-- Invariant: every branch currently marked `rel8` has a valid target label and
    a signed displacement fitting in `[-128, 127]`. -/
def AllShortValid (prog : List MachItem) (cfg : Nat → Bool) : Prop :=
  ∀ i : Nat, cfg i = true →
    ∃ k tgt t,
      itemAt prog i = some (.branch k tgt) ∧
      labelPos prog tgt = some t ∧
      fitsRel8 (branchDisp prog cfg i t) = true

/-- Invariant: every branch currently marked `rel32` has a valid target label and
    a signed displacement fitting in `[-2^31, 2^31 - 1]`. -/
def AllLongValid (prog : List MachItem) (cfg : Nat → Bool) : Prop :=
  ∀ i k tgt,
    itemAt prog i = some (.branch k tgt) →
    cfg i = false →
    ∃ t,
      labelPos prog tgt = some t ∧
      fitsRel32 (branchDisp prog cfg i t) = true

/-- Well-formedness of a machine-block stream: every branch references a defined
    label whose initial `rel32` displacement fits in signed 32-bit `rel32`. -/
def WellFormedProg (prog : List MachItem) : Prop :=
  AllLongValid prog initCfg

theorem allShortValid_init (prog : List MachItem) : AllShortValid prog initCfg :=
  fun _ h => absurd h Bool.false_ne_true

theorem allShortValid_implies_branchOnly {prog : List MachItem} {cfg : Nat → Bool}
    (h : AllShortValid prog cfg) : BranchOnlyCfg prog cfg := by
  intro i hi
  obtain ⟨k, tgt, _, hit, _, _⟩ := h i hi
  exact ⟨k, tgt, hit⟩

/-- `AllShortValid` is preserved by every relaxation pass. -/
theorem allShortValid_relaxStep (prog : List MachItem) {cfg : Nat → Bool}
    (hvalid : AllShortValid prog cfg) :
    AllShortValid prog (relaxStep prog cfg) := by
  have hext : ShrinkLe cfg (relaxStep prog cfg) :=
    relaxStep_extends prog (allShortValid_implies_branchOnly hvalid)
  intro i hi
  unfold relaxStep at hi
  cases hit : itemAt prog i with
  | none => simp [hit] at hi
  | some it =>
      cases it with
      | fixed _ => simp [hit] at hi
      | label _ => simp [hit] at hi
      | branch k tgt =>
          simp only [hit] at hi
          cases hc : cfg i
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hi
            cases hlp : labelPos prog tgt with
            | none => simp [hlp] at hi
            | some t =>
                simp only [hlp] at hi
                exact ⟨k, tgt, t, rfl, hlp, fitsRel8_preserved_under_shrink prog hext i t hi⟩
          · obtain ⟨k', tgt', t, hit', hlp', hfit'⟩ := hvalid i hc
            rw [hit] at hit'
            cases hit'
            exact ⟨k, tgt, t, rfl, hlp', fitsRel8_preserved_under_shrink prog hext i t hfit'⟩

/-- `AllLongValid` is preserved by every relaxation pass. -/
theorem allLongValid_relaxStep (prog : List MachItem) {cfg : Nat → Bool}
    (hbo : BranchOnlyCfg prog cfg) (hlong : AllLongValid prog cfg) :
    AllLongValid prog (relaxStep prog cfg) := by
  have hext : ShrinkLe cfg (relaxStep prog cfg) := relaxStep_extends prog hbo
  intro i k tgt hit hfalse
  have hc : cfg i = false := by
    cases hci : cfg i with
    | false => rfl
    | true => exact absurd (hext i hci) (by simp [hfalse])
  obtain ⟨t, hlp, hfit32⟩ := hlong i k tgt hit hc
  exact ⟨t, hlp, fitsRel32_preserved_under_shrink prog hext i t hfit32⟩

/-- Total number of relaxable branches `|branches|` in `prog`. -/
def numBranches : List MachItem → Nat
  | [] => 0
  | it :: rest => (if it.isBranch then 1 else 0) + numBranches rest

/-- Number of branches in `prog` still encoded as `rel32` (`cfg idx = false`). -/
def longBranchCountAux : List MachItem → (Nat → Bool) → Nat → Nat
  | [], _, _ => 0
  | it :: rest, cfg, idx =>
      let cur := if it.isBranch && !cfg idx then 1 else 0
      cur + longBranchCountAux rest cfg (idx + 1)

def longBranchCount (prog : List MachItem) (cfg : Nat → Bool) : Nat :=
  longBranchCountAux prog cfg 0

theorem longBranchCountAux_init (prog : List MachItem) (idx : Nat) :
    longBranchCountAux prog initCfg idx = numBranches prog := by
  induction prog generalizing idx with
  | nil => rfl
  | cons it rest ih =>
      simp only [longBranchCountAux, numBranches, initCfg, Bool.not_false, Bool.and_true]
      rw [ih (idx + 1)]

theorem longBranchCount_init (prog : List MachItem) :
    longBranchCount prog initCfg = numBranches prog :=
  longBranchCountAux_init prog 0

theorem longBranchCountAux_le_of_shrinkLe (prog : List MachItem) {cfg₁ cfg₂ : Nat → Bool}
    (hle : ShrinkLe cfg₁ cfg₂) (idx : Nat) :
    longBranchCountAux prog cfg₂ idx ≤ longBranchCountAux prog cfg₁ idx := by
  induction prog generalizing idx with
  | nil => exact Nat.le_refl 0
  | cons it rest ih =>
      simp only [longBranchCountAux]
      have hrec := ih (idx + 1)
      cases hbr : it.isBranch
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        omega
      · cases hc1 : cfg₁ idx
        · cases hc2 : cfg₂ idx <;> simp <;> omega
        · have hc2 := hle idx hc1
          simp only [hc2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          omega

theorem longBranchCountAux_lt_of_witness (prog : List MachItem) {cfg₁ cfg₂ : Nat → Bool}
    (hle : ShrinkLe cfg₁ cfg₂) (idx : Nat) {j : Nat}
    (hj1 : idx ≤ j) (hj2 : j < idx + prog.length)
    (hbr : ∃ k tgt, prog[j - idx]? = some (.branch k tgt))
    (hc1 : cfg₁ j = false) (hc2 : cfg₂ j = true) :
    longBranchCountAux prog cfg₂ idx < longBranchCountAux prog cfg₁ idx := by
  induction prog generalizing idx with
  | nil =>
      simp at hj2
      omega
  | cons it rest ih =>
      simp only [longBranchCountAux]
      by_cases heq : j = idx
      · subst heq
        simp only [Nat.sub_self, List.getElem?_cons_zero] at hbr
        obtain ⟨k, tgt, hit⟩ := hbr
        cases hit
        simp only [MachItem.isBranch, hc1, hc2, Bool.not_false, Bool.not_true,
          Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have hrec := longBranchCountAux_le_of_shrinkLe rest hle (j + 1)
        omega
      · have hgt : idx + 1 ≤ j := by omega
        have hsub : j - idx = (j - (idx + 1)) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ] at hbr
        have hrec := ih (idx + 1) hgt (by simp at hj2; omega) hbr
        have hcur : (if it.isBranch && !cfg₂ idx then 1 else 0) ≤
                    (if it.isBranch && !cfg₁ idx then 1 else 0) := by
          cases it.isBranch
          · simp
          · cases h1 : cfg₁ idx
            · cases cfg₂ idx <;> simp
            · have h2 := hle idx h1
              simp [h2]
        omega

/-- If `longBranchCountAux prog cfg idx = 0`, then every branch in `prog` is already `rel8`. -/
theorem branch_is_short_of_longBranchCountAux_zero (prog : List MachItem) (cfg : Nat → Bool)
    (idx : Nat) (hz : longBranchCountAux prog cfg idx = 0) {j : Nat}
    (hj1 : idx ≤ j) (hj2 : j < idx + prog.length)
    (hbr : ∃ k tgt, prog[j - idx]? = some (.branch k tgt)) :
    cfg j = true := by
  induction prog generalizing idx with
  | nil =>
      simp at hj2
      omega
  | cons it rest ih =>
      simp only [longBranchCountAux] at hz
      have hcur0 : (if it.isBranch && !cfg idx then 1 else 0) = 0 := by omega
      have hrest0 : longBranchCountAux rest cfg (idx + 1) = 0 := by omega
      by_cases heq : j = idx
      · subst heq
        simp only [Nat.sub_self, List.getElem?_cons_zero] at hbr
        obtain ⟨k, tgt, hit⟩ := hbr
        cases hit
        simp only [MachItem.isBranch, Bool.true_and] at hcur0
        cases hc : cfg j
        · simp [hc] at hcur0
        · rfl
      · have hgt : idx + 1 ≤ j := by omega
        have hsub : j - idx = (j - (idx + 1)) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ] at hbr
        exact ih (idx + 1) hrest0 hgt (by simp at hj2; omega) hbr

/-- When `longBranchCount prog cfg = 0`, `relaxStep` is immediately a fixed point. -/
theorem cfgEqOn_relaxStep_of_longBranchCount_zero (prog : List MachItem) {cfg : Nat → Bool}
    (hbo : BranchOnlyCfg prog cfg) (hz : longBranchCount prog cfg = 0) :
    cfgEqOn prog.length cfg (relaxStep prog cfg) = true := by
  rw [cfgEqOn_iff]
  intro i hi
  cases hit : itemAt prog i with
  | none =>
      have : i < prog.length := hi
      unfold itemAt at hit
      rw [List.getElem?_eq_getElem this] at hit
      exact absurd hit (by simp)
  | some it =>
      cases it with
      | fixed _ =>
          have hc : cfg i = false := by
            cases hci : cfg i with
            | false => rfl
            | true =>
                obtain ⟨_, _, hbr⟩ := hbo i hci
                rw [hit] at hbr; cases hbr
          simp [relaxStep, hit, hc]
      | label _ =>
          have hc : cfg i = false := by
            cases hci : cfg i with
            | false => rfl
            | true =>
                obtain ⟨_, _, hbr⟩ := hbo i hci
                rw [hit] at hbr; cases hbr
          simp [relaxStep, hit, hc]
      | branch k tgt =>
          have hshort : cfg i = true :=
            branch_is_short_of_longBranchCountAux_zero prog cfg 0 hz (Nat.zero_le i)
              (by omega) ⟨k, tgt, by simpa [itemAt] using hit⟩
          simp [relaxStep, hit, hshort]

/-- If `cfg` and `relaxStep prog cfg` differ on `< prog.length`, then
    `longBranchCount` strictly decreases by at least `1`. -/
theorem longBranchCount_relaxStep_lt_of_ne (prog : List MachItem) {cfg : Nat → Bool}
    (hbo : BranchOnlyCfg prog cfg)
    (hne : cfgEqOn prog.length cfg (relaxStep prog cfg) = false) :
    longBranchCount prog (relaxStep prog cfg) < longBranchCount prog cfg := by
  obtain ⟨j, hj, hneq⟩ := exists_ne_of_cfgEqOn_false prog.length cfg (relaxStep prog cfg) hne
  have hext : ShrinkLe cfg (relaxStep prog cfg) := relaxStep_extends prog hbo
  have hc1 : cfg j = false := by
    cases h : cfg j with
    | false => rfl
    | true => rw [h] at hneq; exact absurd (hext j h).symm hneq
  have hc2 : relaxStep prog cfg j = true := by
    cases h : relaxStep prog cfg j with
    | true => rfl
    | false => exact absurd (hc1.trans h.symm) hneq
  obtain ⟨k, tgt, hbr⟩ := branchOnlyCfg_relaxStep prog cfg j hc2
  exact longBranchCountAux_lt_of_witness prog hext 0 (Nat.zero_le j)
    (by omega) ⟨k, tgt, by simpa [itemAt] using hbr⟩ hc1 hc2

/-- Bounded monotone fixed-point iteration with explicit `fuel` (no `partial`). -/
def relaxLoop (prog : List MachItem) : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, cfg => cfg
  | fuel + 1, cfg =>
      let next := relaxStep prog cfg
      if cfgEqOn prog.length cfg next then cfg
      else relaxLoop prog fuel next

/-- Counts the exact number of relaxation iterations executed by `relaxLoop`. -/
def relaxSteps (prog : List MachItem) : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | fuel + 1, cfg =>
      let next := relaxStep prog cfg
      if cfgEqOn prog.length cfg next then 0
      else 1 + relaxSteps prog fuel next

/-- Top-level x86-64 short-branch relaxation pass: starts from all `rel32`
    (`initCfg`) with fuel = `numBranches prog` (`|branches|`). -/
def relaxProg (prog : List MachItem) : Nat → Bool :=
  relaxLoop prog (numBranches prog) initCfg

/-- Number of shrinking passes taken by `relaxProg`. -/
def relaxProgSteps (prog : List MachItem) : Nat :=
  relaxSteps prog (numBranches prog) initCfg

theorem relaxSteps_le_fuel (prog : List MachItem) (fuel : Nat) (cfg : Nat → Bool) :
    relaxSteps prog fuel cfg ≤ fuel := by
  induction fuel generalizing cfg with
  | zero => exact Nat.le_refl 0
  | succ f ih =>
      simp only [relaxSteps]
      split
      · exact Nat.zero_le _
      · have h := ih (relaxStep prog cfg)
        omega

/-- Termination bound: `relaxProg` performs at most `|branches|` shrinking iterations. -/
theorem relaxProg_steps_le_numBranches (prog : List MachItem) :
    relaxProgSteps prog ≤ numBranches prog :=
  relaxSteps_le_fuel prog (numBranches prog) initCfg

theorem relaxLoop_extends (prog : List MachItem) (fuel : Nat) {cfg : Nat → Bool}
    (hbo : BranchOnlyCfg prog cfg) :
    ShrinkLe cfg (relaxLoop prog fuel cfg) := by
  induction fuel generalizing cfg with
  | zero => exact shrinkLe_refl cfg
  | succ f ih =>
      simp only [relaxLoop]
      split
      · exact shrinkLe_refl cfg
      · exact shrinkLe_trans (relaxStep_extends prog hbo)
          (ih (branchOnlyCfg_relaxStep prog cfg))

theorem relaxLoop_allShortValid (prog : List MachItem) (fuel : Nat) {cfg : Nat → Bool}
    (hvalid : AllShortValid prog cfg) :
    AllShortValid prog (relaxLoop prog fuel cfg) := by
  induction fuel generalizing cfg with
  | zero => exact hvalid
  | succ f ih =>
      simp only [relaxLoop]
      split
      · exact hvalid
      · exact ih (allShortValid_relaxStep prog hvalid)

theorem relaxLoop_allLongValid (prog : List MachItem) (fuel : Nat) {cfg : Nat → Bool}
    (hbo : BranchOnlyCfg prog cfg) (hlong : AllLongValid prog cfg) :
    AllLongValid prog (relaxLoop prog fuel cfg) := by
  induction fuel generalizing cfg with
  | zero => exact hlong
  | succ f ih =>
      simp only [relaxLoop]
      split
      · exact hlong
      · exact ih (branchOnlyCfg_relaxStep prog cfg) (allLongValid_relaxStep prog hbo hlong)

/-- Core convergence theorem: whenever `longBranchCount prog cfg ≤ fuel`,
    `relaxLoop prog fuel cfg` converges to a true fixed point of `relaxStep`. -/
theorem relaxLoop_reaches_fixpoint (prog : List MachItem) (fuel : Nat) {cfg : Nat → Bool}
    (hbo : BranchOnlyCfg prog cfg) (hfuel : longBranchCount prog cfg ≤ fuel) :
    cfgEqOn prog.length (relaxLoop prog fuel cfg)
            (relaxStep prog (relaxLoop prog fuel cfg)) = true := by
  induction fuel generalizing cfg with
  | zero =>
      have hz : longBranchCount prog cfg = 0 := by omega
      simpa [relaxLoop] using cfgEqOn_relaxStep_of_longBranchCount_zero prog hbo hz
  | succ f ih =>
      simp only [relaxLoop]
      cases heq : cfgEqOn prog.length cfg (relaxStep prog cfg)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hlt := longBranchCount_relaxStep_lt_of_ne prog hbo heq
        exact ih (branchOnlyCfg_relaxStep prog cfg) (by omega)
      · simp only [↓reduceIte]
        exact heq

/-- Main Convergence Theorem: starting from all-`rel32`, `relaxProg` terminates in
    at most `|branches|` iterations and reaches an exact fixed point of `relaxStep`. -/
theorem relaxProg_is_fixpoint (prog : List MachItem) :
    cfgEqOn prog.length (relaxProg prog) (relaxStep prog (relaxProg prog)) = true := by
  unfold relaxProg
  exact relaxLoop_reaches_fixpoint prog (numBranches prog)
    (branchOnlyCfg_init prog) (by rw [longBranchCount_init]; exact Nat.le_refl _)

theorem relaxProg_allShortValid (prog : List MachItem) :
    AllShortValid prog (relaxProg prog) :=
  relaxLoop_allShortValid prog (numBranches prog) (allShortValid_init prog)

theorem relaxProg_allLongValid (prog : List MachItem) (hwf : WellFormedProg prog) :
    AllLongValid prog (relaxProg prog) :=
  relaxLoop_allLongValid prog (numBranches prog) (branchOnlyCfg_init prog) hwf

/-- Optimality at the fixed point: no remaining `rel32` branch fits in `rel8`
    (`[-128, 127]`). Every branch left as `rel32` genuinely exceeds `rel8` range. -/
theorem relaxProg_no_missed_short (prog : List MachItem) {i : Nat} {k : BranchKind}
    {tgt t : Nat} (hi : i < prog.length)
    (hit : itemAt prog i = some (.branch k tgt))
    (hlp : labelPos prog tgt = some t)
    (hlong : relaxProg prog i = false) :
    fitsRel8 (branchDisp prog (relaxProg prog) i t) = false := by
  have hfix := (cfgEqOn_iff prog.length _ _).1 (relaxProg_is_fixpoint prog) i hi
  rw [hlong] at hfix
  simp only [relaxStep, hit, hlong, Bool.false_eq_true, ↓reduceIte, hlp] at hfix
  exact hfix.symm

/-! ============================================================================
    Section 4: Byte-Level Emission & Exact Signed Target-Offset Preservation
    ============================================================================ -/

/-- Architectural x86-64 opcode bytes for relative branches. -/
def opcJmpRel8  : BitVec 8 := 0xEB#8
def opcJmpRel32 : BitVec 8 := 0xE9#8
def opcEsc0F    : BitVec 8 := 0x0F#8
def opcJccRel8  (cc : Fin 16) : BitVec 8 := BitVec.ofNat 8 (0x70 + cc.val)
def opcJccRel32 (cc : Fin 16) : BitVec 8 := BitVec.ofNat 8 (0x80 + cc.val)

/-- Emits the exact x86-64 machine bytes for a branch given its width and signed displacement. -/
def emitBranch (k : BranchKind) (w : BranchWidth) (disp : Int) : List (BitVec 8) :=
  match k, w with
  | .jmp,    .rel8  => [opcJmpRel8, encodeRel8 disp]
  | .jcc cc, .rel8  => [opcJccRel8 cc, encodeRel8 disp]
  | .jmp,    .rel32 => opcJmpRel32 :: encodeLe32 (encodeRel32 disp)
  | .jcc cc, .rel32 => opcEsc0F :: opcJccRel32 cc :: encodeLe32 (encodeRel32 disp)

/-- Emitted byte length matches `branchLen` identically for every `(k, w, disp)`. -/
theorem emitBranch_length (k : BranchKind) (w : BranchWidth) (disp : Int) :
    (emitBranch k w disp).length = branchLen k w := by
  cases k <;> cases w <;> rfl

/-- Architectural x86-64 RIP-relative target decoder for an emitted branch at byte
    address `pc`: `target_rip = pc + inst_len + sign_extend(imm)`. -/
def decodeBranchTarget (pc : Nat) : List (BitVec 8) → Option Int
  | [b0, d8] =>
      if b0 == opcJmpRel8 || (0x70 ≤ b0.toNat && b0.toNat ≤ 0x7F) then
        some ((pc : Int) + 2 + decodeRel8 d8)
      else none
  | [b0, d0, d1, d2, d3] =>
      if b0 == opcJmpRel32 then
        some ((pc : Int) + 5 + decodeRel32 (decodeLe32 d0 d1 d2 d3))
      else none
  | [b0, b1, d0, d1, d2, d3] =>
      if b0 == opcEsc0F && (0x80 ≤ b1.toNat && b1.toNat ≤ 0x8F) then
        some ((pc : Int) + 6 + decodeRel32 (decodeLe32 d0 d1 d2 d3))
      else none
  | _ => none

theorem opcJccRel8_range (cc : Fin 16) :
    0x70 ≤ (opcJccRel8 cc).toNat ∧ (opcJccRel8 cc).toNat ≤ 0x7F := by
  unfold opcJccRel8
  have hlt : cc.val < 16 := cc.isLt
  simp only [BitVec.toNat_ofNat]
  omega

theorem opcJccRel32_range (cc : Fin 16) :
    0x80 ≤ (opcJccRel32 cc).toNat ∧ (opcJccRel32 cc).toNat ≤ 0x8F := by
  unfold opcJccRel32
  have hlt : cc.val < 16 := cc.isLt
  simp only [BitVec.toNat_ofNat]
  omega

/-- Exact target-offset preservation for a shrunk `rel8` (2B) branch. -/
theorem emitted_branch_target_exact_short (k : BranchKind) (pc : Nat) (disp : Int)
    (hfit : fitsRel8 disp = true) :
    decodeBranchTarget pc (emitBranch k .rel8 disp) = some ((pc : Int) + 2 + disp) := by
  cases k with
  | jmp =>
      simp only [emitBranch, decodeBranchTarget, beq_self_eq_true, Bool.true_or, ↓reduceIte]
      rw [decodeRel8_encodeRel8_exact hfit]
  | jcc cc =>
      have ⟨h1, h2⟩ := opcJccRel8_range cc
      simp only [emitBranch, decodeBranchTarget, h1, h2, decide_true, Bool.and_self,
        Bool.or_true, ↓reduceIte]
      rw [decodeRel8_encodeRel8_exact hfit]

/-- Exact target-offset preservation for a `rel32` (5B `JMP` / 6B `Jcc`) branch. -/
theorem emitted_branch_target_exact_long (k : BranchKind) (pc : Nat) (disp : Int)
    (hfit : fitsRel32 disp = true) :
    decodeBranchTarget pc (emitBranch k .rel32 disp) =
      some ((pc : Int) + (branchLen k .rel32 : Int) + disp) := by
  cases k with
  | jmp =>
      simp only [emitBranch, encodeLe32, decodeBranchTarget, beq_self_eq_true, ↓reduceIte,
        branchLen]
      rw [decodeLe32_encodeLe32, decodeRel32_encodeRel32_exact hfit]
      rfl
  | jcc cc =>
      have ⟨h1, h2⟩ := opcJccRel32_range cc
      simp only [emitBranch, encodeLe32, decodeBranchTarget, beq_self_eq_true, h1, h2,
        decide_true, Bool.and_self, ↓reduceIte, branchLen]
      rw [decodeLe32_encodeLe32, decodeRel32_encodeRel32_exact hfit]
      rfl

theorem offsetAt_succ_eq_add_itemLen (prog : List MachItem) (cfg : Nat → Bool)
    {i : Nat} {it : MachItem} (hit : itemAt prog i = some it) :
    offsetAt prog cfg (i + 1) = offsetAt prog cfg i + itemLen it (cfg i) := by
  unfold offsetAt itemAt at *
  have haux : ∀ (xs : List MachItem) (idx k : Nat),
      xs[k]? = some it →
      offsetAtAux xs cfg idx (k + 1) =
        offsetAtAux xs cfg idx k + itemLen it (cfg (idx + k)) := by
    intro xs
    induction xs with
    | nil => intro _ _ h; simp at h
    | cons x rest ih =>
        intro idx k h
        cases k with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h
            subst h
            simp only [offsetAtAux, Nat.add_zero, Nat.zero_add]
            cases rest <;> rfl
        | succ k' =>
            simp only [List.getElem?_cons_succ] at h
            simp only [offsetAtAux]
            have hrec := ih (idx + 1) k' h
            have hidx : idx + (k' + 1) = (idx + 1) + k' := by omega
            rw [hidx, hrec]
            omega
  simpa using haux prog 0 i hit

/-- End-to-End Target Exactness Theorem: after monotone relaxation `cfg = relaxProg prog`
    on any well-formed program, EVERY branch (whether shrunk to `rel8` or kept `rel32`)
    decodes to the EXACT byte offset of its target label! -/
theorem relaxed_program_target_exact (prog : List MachItem) (hwf : WellFormedProg prog)
    {i : Nat} {k : BranchKind} {tgt t : Nat}
    (hit : itemAt prog i = some (.branch k tgt))
    (hlp : labelPos prog tgt = some t) :
    let cfg := relaxProg prog
    let w : BranchWidth := if cfg i then .rel8 else .rel32
    let pc := offsetAt prog cfg i
    let disp := branchDisp prog cfg i t
    decodeBranchTarget pc (emitBranch k w disp) = some (offsetAt prog cfg t : Int) := by
  intro cfg w pc disp
  have hnext : offsetAt prog cfg (i + 1) = pc + branchLen k w := by
    have hstep := offsetAt_succ_eq_add_itemLen prog cfg hit
    simpa [pc, w, itemLen] using hstep
  cases hci : cfg i
  · have hlong := relaxProg_allLongValid prog hwf i k tgt hit hci
    obtain ⟨t', hlp', hfit32⟩ := hlong
    rw [hlp] at hlp'
    cases hlp'
    have hw : w = .rel32 := by simp [w, hci]
    rw [hw, emitted_branch_target_exact_long k pc disp hfit32]
    unfold disp branchDisp
    rw [hnext, hw]
    congr 1
    omega
  · have hshort := relaxProg_allShortValid prog i hci
    obtain ⟨k', tgt', t', hit', hlp', hfit8⟩ := hshort
    rw [hit] at hit'
    cases hit'
    rw [hlp] at hlp'
    cases hlp'
    have hw : w = .rel8 := by simp [w, hci]
    rw [hw, emitted_branch_target_exact_short k pc disp hfit8]
    unfold disp branchDisp
    rw [hnext, hw]
    simp only [branchLen]
    congr 1
    omega

/-! ============================================================================
    Section 5: Boundary Counterexamples (`disp = 128` / `-129`) & Witnesses
    ============================================================================ -/

/-- Forward boundary program with `disp = 128` for `JMP`: MUST stay `rel32` (5B). -/
def progFwd128Jmp : List MachItem :=
  [.branch .jmp 0, .fixed 128, .label 0]

/-- Forward boundary program with `disp = 128` for `Jcc`: MUST stay `rel32` (6B). -/
def progFwd128Jcc : List MachItem :=
  [.branch (.jcc ⟨4, by decide⟩) 0, .fixed 128, .label 0]

/-- Backward boundary program with `disp = -129` for `JMP` (`0 - (124 + 5) = -129`):
    MUST stay `rel32` (5B). -/
def progBack129Jmp : List MachItem :=
  [.label 0, .fixed 124, .branch .jmp 0]

/-- Backward boundary program with `disp = -129` for `Jcc` (`0 - (123 + 6) = -129`):
    MUST stay `rel32` (6B). -/
def progBack129Jcc : List MachItem :=
  [.label 0, .fixed 123, .branch (.jcc ⟨4, by decide⟩) 0]

/-- Boundary Counterexample 1a (`disp = 128`, `JMP`): `fitsRel8 128 = false`,
    so `relaxProg` MUST keep the branch as `rel32` (5B), never `rel8`. -/
theorem boundary_disp_128_must_stay_rel32_jmp :
    branchDisp progFwd128Jmp initCfg 0 2 = 128 ∧
    fitsRel8 128 = false ∧
    relaxProg progFwd128Jmp 0 = false ∧
    totalSize progFwd128Jmp (relaxProg progFwd128Jmp) = 133 := by
  decide

/-- Boundary Counterexample 1b (`disp = 128`, `Jcc`): `fitsRel8 128 = false`,
    so `relaxProg` MUST keep the branch as `rel32` (6B), never `rel8`. -/
theorem boundary_disp_128_must_stay_rel32_jcc :
    branchDisp progFwd128Jcc initCfg 0 2 = 128 ∧
    fitsRel8 128 = false ∧
    relaxProg progFwd128Jcc 0 = false ∧
    totalSize progFwd128Jcc (relaxProg progFwd128Jcc) = 134 := by
  decide

/-- Boundary Counterexample 2a (`disp = -129`, `JMP`): `fitsRel8 (-129) = false`,
    so `relaxProg` MUST keep the branch as `rel32` (5B), never `rel8`. -/
theorem boundary_disp_neg129_must_stay_rel32_jmp :
    branchDisp progBack129Jmp initCfg 2 0 = -129 ∧
    fitsRel8 (-129) = false ∧
    relaxProg progBack129Jmp 2 = false ∧
    totalSize progBack129Jmp (relaxProg progBack129Jmp) = 129 := by
  decide

/-- Boundary Counterexample 2b (`disp = -129`, `Jcc`): `fitsRel8 (-129) = false`,
    so `relaxProg` MUST keep the branch as `rel32` (6B), never `rel8`. -/
theorem boundary_disp_neg129_must_stay_rel32_jcc :
    branchDisp progBack129Jcc initCfg 2 0 = -129 ∧
    fitsRel8 (-129) = false ∧
    relaxProg progBack129Jcc 2 = false ∧
    totalSize progBack129Jcc (relaxProg progBack129Jcc) = 129 := by
  decide

/-- Negative Control 1: forcing `disp = 128` into `rel8` wraps to `-128` and
    corrupts the decoded target RIP by `-256` bytes (`-126 ≠ 130`). -/
theorem neg_force_rel8_disp128_corrupts_target :
    decodeRel8 (encodeRel8 128) = -128 ∧
    decodeBranchTarget 0 (emitBranch .jmp .rel8 128) = some (-126) ∧
    decodeBranchTarget 0 (emitBranch .jmp .rel8 128) ≠ some 130 := by
  decide

/-- Negative Control 2: forcing `disp = -129` into `rel8` wraps to `+127` and
    corrupts the decoded target RIP by `+256` bytes (`256 ≠ 0`). -/
theorem neg_force_rel8_dispNeg129_corrupts_target :
    decodeRel8 (encodeRel8 (-129)) = 127 ∧
    decodeBranchTarget 127 (emitBranch .jmp .rel8 (-129)) = some 256 ∧
    decodeBranchTarget 127 (emitBranch .jmp .rel8 (-129)) ≠ some 0 := by
  decide

/-- Positive Boundary Witness 1 (`disp = 127`, `JMP`): shrinks to `rel8` (2B)
    and decodes to the exact target offset `129`. -/
theorem witness_boundary_disp_127_shrinks_exact :
    let prog : List MachItem := [.branch .jmp 0, .fixed 127, .label 0]
    let cfg := relaxProg prog
    cfg 0 = true ∧
    totalSize prog cfg = 129 ∧
    decodeBranchTarget (offsetAt prog cfg 0)
      (emitBranch .jmp .rel8 (branchDisp prog cfg 0 2)) =
        some (offsetAt prog cfg 2 : Int) := by
  decide

/-- Positive Boundary Witness 2 (`disp = -128`, `JMP`): shrinks to `rel8` (2B)
    and decodes to the exact target offset `0`. -/
theorem witness_boundary_disp_neg128_shrinks_exact :
    let prog : List MachItem := [.label 0, .fixed 123, .branch .jmp 0]
    let cfg := relaxProg prog
    branchDisp prog initCfg 2 0 = -128 ∧
    cfg 2 = true ∧
    totalSize prog cfg = 125 ∧
    decodeBranchTarget (offsetAt prog cfg 2)
      (emitBranch .jmp .rel8 (branchDisp prog cfg 2 0)) =
        some (offsetAt prog cfg 0 : Int) := by
  decide

/-- Multi-Pass Cascading Convergence Witness:
    - Outer `JMP` (index 0 -> label 0 at index 4) initially has `disp = 6 + 124 = 130 > 127`.
    - Inner `Jcc` (index 1 -> label 1 at index 2) initially has `disp = 0`, so pass 1
      shrinks inner `Jcc` from 6B to 2B (saving 4B).
    - Pass 2 sees outer `JMP` displacement drop from `130` to `126 ≤ 127`, so outer
      `JMP` shrinks from 5B to 2B (saving 3B).
    - Total 2 passes (`≤ |branches| = 2`), saving 7 bytes, with exact decoded targets. -/
theorem witness_cascade_two_pass_convergence :
    let jccE : BranchKind := .jcc ⟨4, by decide⟩
    let prog : List MachItem :=
      [.branch .jmp 0, .branch jccE 1, .label 1, .fixed 124, .label 0]
    let cfg := relaxProg prog
    branchDisp prog initCfg 0 4 = 130 ∧
    relaxProgSteps prog = 2 ∧
    relaxProgSteps prog ≤ numBranches prog ∧
    cfg 0 = true ∧
    cfg 1 = true ∧
    bytesSaved prog cfg = 7 ∧
    decodeBranchTarget (offsetAt prog cfg 0)
      (emitBranch .jmp .rel8 (branchDisp prog cfg 0 4)) =
        some (offsetAt prog cfg 4 : Int) ∧
    decodeBranchTarget (offsetAt prog cfg 1)
      (emitBranch jccE .rel8 (branchDisp prog cfg 1 2)) =
        some (offsetAt prog cfg 2 : Int) := by
  decide

/-! ============================================================================
    Section 6: Zero-Trust Kernel Axiom Audits
    ============================================================================ -/

/-- info: 'ZedVerify.ShortBranchRelaxSound.decodeRel8_encodeRel8_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms decodeRel8_encodeRel8_exact

/--
info: 'ZedVerify.ShortBranchRelaxSound.fitsRel8_preserved_under_shrink' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fitsRel8_preserved_under_shrink

/-- info: 'ZedVerify.ShortBranchRelaxSound.relaxProg_steps_le_numBranches' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms relaxProg_steps_le_numBranches

/-- info: 'ZedVerify.ShortBranchRelaxSound.relaxProg_is_fixpoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms relaxProg_is_fixpoint

/--
info: 'ZedVerify.ShortBranchRelaxSound.relaxed_program_target_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms relaxed_program_target_exact

/-- info: 'ZedVerify.ShortBranchRelaxSound.boundary_disp_128_must_stay_rel32_jmp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms boundary_disp_128_must_stay_rel32_jmp

/-- info: 'ZedVerify.ShortBranchRelaxSound.boundary_disp_neg129_must_stay_rel32_jmp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms boundary_disp_neg129_must_stay_rel32_jmp

/--
info: 'ZedVerify.ShortBranchRelaxSound.neg_force_rel8_disp128_corrupts_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neg_force_rel8_disp128_corrupts_target

/--
info: 'ZedVerify.ShortBranchRelaxSound.neg_force_rel8_dispNeg129_corrupts_target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neg_force_rel8_dispNeg129_corrupts_target

end ZedVerify.ShortBranchRelaxSound
