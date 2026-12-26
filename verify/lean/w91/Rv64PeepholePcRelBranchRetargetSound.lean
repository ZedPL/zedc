/-
  Zero-Trust Lean 4 Formal Soundness Proofs:
  RV64 / RVV Peephole Instruction-Compression PC-Relative Branch Offset Recalculation Map
  (Jump Destination Preservation, Non-Expanding Range Safety, Operational Simulation,
   and Old Off-by-4 Counterexamples)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/w91/Rv64PeepholePcRelBranchRetargetSound.lean
  Mirrors:
    - `zed/backend/riscv64_full/peephole_rvv.zed`
      (`build_barriers`, `set_o2n_span`, `rv64_peephole_words_feats`, `tag == 7` `src = i + 1`)
    - `zed/backend/riscv64_full/peephole_rvv_helpers.zed`
      (`enc_branch`, `enc_jal`, `remap_br_checked`, `remap_br`)
    - `zed/backend/riscv64_full/rv64_zba_zbb_loop_peep.zed`
      (`build_barriers`, `remap_bj`, `run_opt_core`)

  Standalone (zero imports beyond Lean 4 core `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/w91/Rv64PeepholePcRelBranchRetargetSound.lean
-/

namespace ZedVerify.W91.Rv64PeepholePcRelBranchRetargetSound

/-! ============================================================================
    Part 1: RV64GC + Zba + Zbb + RVV 32-Bit Stream & PC-Relative Branch Model
    ============================================================================ -/

/-- All 6 RV64 B-type conditional branches plus J-type `jal`. -/
inductive BranchKind where
  | beq
  | bne
  | blt
  | bge
  | bltu
  | bgeu
  | jal
  deriving DecidableEq, Repr

/-- Exact RV64 B-type 13-bit signed even byte displacement bounds (`[-4096, 4094]`). -/
def B_DISP_MIN : Int := -4096
def B_DISP_MAX : Int := 4094

/-- Exact RV64 J-type 21-bit signed even byte displacement bounds (`[-1048576, 1048574]`). -/
def J_DISP_MIN : Int := -1048576
def J_DISP_MAX : Int := 1048574

/-- Architectural 32-bit RV64/RVV instruction width in bytes. -/
def INSN_BYTES : Int := 4

/-- Byte PC of 32-bit word index `idx` in an RV64/RVV word stream. -/
def wordPc (idx : Nat) : Int := (idx : Int) * INSN_BYTES

/-- Signed byte PC of signed word index `idx` (handles out-of-stream external targets). -/
def wordPcInt (idx : Int) : Int := idx * INSN_BYTES

/-- Architectural PC-relative branch target byte address (`pc + disp`). -/
def branchTargetPc (pc : Int) (disp : Int) : Int := pc + disp

/-- Word-index target of a 4-byte-aligned PC-relative branch at word index `srcIdx`. -/
def oldTargetIdx (srcIdx : Nat) (disp : Int) : Int := (srcIdx : Int) + disp / INSN_BYTES

/-- Returns `true` iff `disp` is 4-byte aligned (valid 32-bit RV64/RVV word offset). -/
def isWordAligned (disp : Int) : Bool := disp % INSN_BYTES == 0

/-- Returns `true` iff `disp` fits in the architectural signed even immediate range of `kind`. -/
def dispInRange (kind : BranchKind) (disp : Int) : Bool :=
  match kind with
  | .jal => decide (J_DISP_MIN ≤ disp ∧ disp ≤ J_DISP_MAX ∧ disp % 2 = 0)
  | _    => decide (B_DISP_MIN ≤ disp ∧ disp ≤ B_DISP_MAX ∧ disp % 2 = 0)

/-- Theorem 1.1: For any 4-byte-aligned displacement, converting to word target index and back
    to byte PC equals `wordPc srcIdx + disp` exactly. -/
theorem wordPcInt_oldTargetIdx_eq (srcIdx : Nat) (disp : Int)
    (hAlign : disp % 4 = 0) :
    wordPcInt (oldTargetIdx srcIdx disp) = branchTargetPc (wordPc srcIdx) disp := by
  simp only [wordPcInt, oldTargetIdx, branchTargetPc, wordPc, INSN_BYTES]
  omega

/-- Theorem 1.2: Any 4-byte-aligned displacement is automatically 2-byte aligned (even). -/
theorem mod2_eq_zero_of_mod4_eq_zero (disp : Int) (hAlign : disp % 4 = 0) :
    disp % 2 = 0 := by
  omega

/-- Theorem 1.3: Range monotonicity under sign-preserving magnitude contraction.
    If `oldDisp` is in range for `kind`, `newDisp` is even, and `newDisp` lies between `0`
    and `oldDisp` (inclusively), then `newDisp` is guaranteed to remain in range for `kind`. -/
theorem dispInRange_of_between_zero (kind : BranchKind) (oldDisp newDisp : Int)
    (hOld : dispInRange kind oldDisp = true)
    (hEven : newDisp % 2 = 0)
    (hBetween : (0 ≤ newDisp ∧ newDisp ≤ oldDisp) ∨ (oldDisp ≤ newDisp ∧ newDisp ≤ 0)) :
    dispInRange kind newDisp = true := by
  cases kind <;> simp only [dispInRange] at hOld ⊢ <;>
    (have ⟨hLo, hHi, _⟩ := of_decide_eq_true hOld
     apply decide_eq_true
     dsimp only [B_DISP_MIN, B_DISP_MAX, J_DISP_MIN, J_DISP_MAX] at hLo hHi ⊢
     rcases hBetween with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega, hEven⟩)

/-! ============================================================================
    Part 2: Peephole Compression Steps, Monotone `o2n` Map, and `src` Inverse Map
    ============================================================================ -/

/-- Each atomic rewrite performed by `rv64_peephole_words_feats` / `run_opt_core`
    over a contiguous span of 32-bit RV64/RVV words. -/
inductive PeepStep where
  /-- Unmodified 1-word instruction (or in-place 1-to-1 rewrite): span 1 -> 1, `src = i`. -/
  | keep1
  /-- Eliminated 1-word no-op (`addi xD, xD, 0`, `addi x0, xS, 0`, `lui x0, imm`): span 1 -> 0. -/
  | elimNop
  /-- 2-to-1 fusion (Zba `sh{1,2,3}add`, Zbb `andn`/`orn`/`xnor`/`min`/`max`,
      `sd+ld` elision, `lui+addi` fold, copy-fold): span 2 -> 1, `src = i`. -/
  | fuse2to1
  /-- 2-to-0 cancellation (tag 2 cancelling copy pair, tag 5 `lui 0; addi x0`): span 2 -> 0. -/
  | fuse2to0
  /-- Tag 9 `sd+ld` store-to-load forwarding (`sd; ld -> sd; mv`): span 2 -> 2, `src = [i, i+1]`. -/
  | fuse2to2Fwd
  /-- Tag 7 `slt/sltu + bne x0 -> blt/bltu` branch fusion: span 2 -> 1, **`src = i + 1`**!
      The branch instruction originally resided at old index `i + 1`, NOT `i`. -/
  | fuseSltBne
  /-- 3-to-1 Zbb fusion (`srliw+slliw+or -> roriw`, `mv+blt/bge+mv -> min/max`): span 3 -> 1, `src = i`. -/
  | fuse3to1
  deriving DecidableEq, Repr

/-- Number of old 32-bit words consumed by a peephole step. -/
def PeepStep.oldSpan : PeepStep → Nat
  | .keep1       => 1
  | .elimNop     => 1
  | .fuse2to1    => 2
  | .fuse2to0    => 2
  | .fuse2to2Fwd => 2
  | .fuseSltBne  => 2
  | .fuse3to1    => 3

/-- Number of new 32-bit words emitted by a peephole step. -/
def PeepStep.newLen : PeepStep → Nat
  | .keep1       => 1
  | .elimNop     => 0
  | .fuse2to1    => 1
  | .fuse2to0    => 0
  | .fuse2to2Fwd => 2
  | .fuseSltBne  => 1
  | .fuse3to1    => 1

/-- Every peephole step consumes at least one old word (`oldSpan ≥ 1`). -/
theorem PeepStep.oldSpan_pos (s : PeepStep) : 1 ≤ s.oldSpan := by
  cases s <;> decide

/-- Every peephole step is non-expanding (`newLen ≤ oldSpan`). -/
theorem PeepStep.newLen_le_oldSpan (s : PeepStep) : s.newLen ≤ s.oldSpan := by
  cases s <;> decide

/-- Total number of old 32-bit words covered by a peephole plan. -/
def totalOldLen : List PeepStep → Nat
  | []      => 0
  | s :: ss => s.oldSpan + totalOldLen ss

/-- Total number of new 32-bit words emitted by a peephole plan. -/
def totalNewLen : List PeepStep → Nat
  | []      => 0
  | s :: ss => s.newLen + totalNewLen ss

/-- Theorem 2.1: Peephole compression is globally non-expanding (`out.len ≤ n`). -/
theorem totalNewLen_le_totalOldLen (steps : List PeepStep) :
    totalNewLen steps ≤ totalOldLen steps := by
  induction steps with
  | nil => simp [totalNewLen, totalOldLen]
  | cons s ss ih =>
    simp only [totalNewLen, totalOldLen]
    have hs := s.newLen_le_oldSpan
    omega

/-- Local offset mapping inside a single step (`set_o2n_span` in `peephole_rvv.zed:147`):
    for `tag == 9` (`fuse2to2Fwd`), local offset `1` maps to `1`; for all other steps,
    every covered local offset `d < s.oldSpan` maps to `0` (`cur`). -/
def PeepStep.localO2n (s : PeepStep) (d : Nat) : Nat :=
  match s with
  | .fuse2to2Fwd => if d == 0 then 0 else 1
  | _            => 0

/-- Local inverse source-index offset for emitted word `j < s.newLen`:
    - `fuseSltBne` (tag 7): emitted word `0` comes from `i + 1` (the `bne` word!).
    - `fuse2to2Fwd` (tag 9): emitted word `0` comes from `i`, emitted word `1` from `i + 1`.
    - All other emitting steps: emitted word `0` comes from `i`. -/
def PeepStep.localSrc (s : PeepStep) (j : Nat) : Nat :=
  match s with
  | .fuseSltBne  => 1
  | .fuse2to2Fwd => if j == 0 then 0 else 1
  | _            => 0

/-- Exact `o2n` map (`oldIdx ↦ newIdx`) built by `rv64_peephole_words_feats`
    with past-the-end sentinel `o2n[n] = out.len`. -/
def oldToNew : List PeepStep → Nat → Nat
  | [],      idx => idx
  | s :: ss, idx =>
    if idx < s.oldSpan then
      s.localO2n idx
    else
      s.newLen + oldToNew ss (idx - s.oldSpan)

/-- Exact `src` map (`newIdx ↦ oldIdx`) recording the originating old word index of each
    emitted instruction (crucially `i + 1` for `fuseSltBne` / tag 7). -/
def newToSrc : List PeepStep → Nat → Nat
  | [],      k => k
  | s :: ss, k =>
    if k < s.newLen then
      s.localSrc k
    else
      s.oldSpan + newToSrc ss (k - s.newLen)

/-- Local lemma: `localO2n` is bounded by `newLen`. -/
theorem PeepStep.localO2n_le_newLen (s : PeepStep) (d : Nat) :
    s.localO2n d ≤ s.newLen := by
  cases s <;> cases d <;> simp [PeepStep.localO2n, PeepStep.newLen]

/-- Local lemma: `localO2n` is monotone in `d`. -/
theorem PeepStep.localO2n_mono (s : PeepStep) {a b : Nat} (h : a ≤ b) :
    s.localO2n a ≤ s.localO2n b := by
  cases s with
  | fuse2to2Fwd =>
    cases a <;> cases b <;> simp [PeepStep.localO2n] at h ⊢
  | _ => simp [PeepStep.localO2n]

/-- Local lemma: `localO2n` is 1-Lipschitz (`localO2n b - localO2n a ≤ b - a`). -/
theorem PeepStep.localO2n_lipschitz (s : PeepStep) {a b : Nat} (h : a ≤ b) :
    s.localO2n b - s.localO2n a ≤ b - a := by
  cases s with
  | fuse2to2Fwd =>
    cases a <;> cases b <;> simp [PeepStep.localO2n] at h ⊢ <;> omega
  | _ => simp [PeepStep.localO2n]

/-- Local lemma: `newLen - localO2n d ≤ oldSpan - d` for `d < oldSpan`. -/
theorem PeepStep.newLen_sub_localO2n_le (s : PeepStep) {d : Nat} (hd : d < s.oldSpan) :
    s.newLen - s.localO2n d ≤ s.oldSpan - d := by
  cases s <;> cases d <;> simp [PeepStep.oldSpan, PeepStep.newLen, PeepStep.localO2n] at hd ⊢ <;> omega

/-- Local lemma: `localSrc j < oldSpan` whenever `j < newLen`. -/
theorem PeepStep.localSrc_lt_oldSpan (s : PeepStep) {j : Nat} (hj : j < s.newLen) :
    s.localSrc j < s.oldSpan := by
  cases s <;> cases j <;> simp [PeepStep.oldSpan, PeepStep.newLen, PeepStep.localSrc] at hj ⊢

/-- Local lemma: `localO2n (localSrc j) = j` whenever `j < newLen`. -/
theorem PeepStep.localO2n_localSrc (s : PeepStep) {j : Nat} (hj : j < s.newLen) :
    s.localO2n (s.localSrc j) = j := by
  cases s <;> cases j <;> simp [PeepStep.newLen, PeepStep.localO2n, PeepStep.localSrc] at hj ⊢ <;> omega

/-- Zero index always maps to `0` under `oldToNew`. -/
theorem oldToNew_zero (steps : List PeepStep) : oldToNew steps 0 = 0 := by
  cases steps with
  | nil => rfl
  | cons s ss =>
    have hp := s.oldSpan_pos
    have hlt : 0 < s.oldSpan := by omega
    simp only [oldToNew, hlt, ↓reduceIte]
    cases s <;> rfl

/-- Theorem 2.2: Exact past-the-end sentinel mapping (`o2n[n] = out.len`,
    mirroring `o2n = st.o2n.set(n, st.out.len)` in `peephole_rvv.zed:212`). -/
theorem oldToNew_end (steps : List PeepStep) :
    oldToNew steps (totalOldLen steps) = totalNewLen steps := by
  induction steps with
  | nil => simp [oldToNew, totalOldLen, totalNewLen]
  | cons s ss ih =>
    simp only [totalOldLen, totalNewLen, oldToNew]
    have hnot : ¬(s.oldSpan + totalOldLen ss < s.oldSpan) := by omega
    simp only [hnot, ↓reduceIte]
    have hsub : s.oldSpan + totalOldLen ss - s.oldSpan = totalOldLen ss := by omega
    rw [hsub, ih]

/-- Theorem 2.3: For any `idx ≥ totalOldLen steps`, `oldToNew` shifts by `totalNewLen - totalOldLen`. -/
theorem oldToNew_ge_end (steps : List PeepStep) (idx : Nat) (h : totalOldLen steps ≤ idx) :
    oldToNew steps idx = totalNewLen steps + (idx - totalOldLen steps) := by
  induction steps generalizing idx with
  | nil => simp [oldToNew, totalOldLen, totalNewLen]
  | cons s ss ih =>
    simp only [totalOldLen, totalNewLen, oldToNew] at h ⊢
    have hnot : ¬(idx < s.oldSpan) := by omega
    simp only [hnot, ↓reduceIte]
    have h' : totalOldLen ss ≤ idx - s.oldSpan := by omega
    rw [ih (idx - s.oldSpan) h']
    omega

/-- Theorem 2.4: `oldToNew` is globally monotone (`i ≤ j → o2n[i] ≤ o2n[j]`). -/
theorem oldToNew_mono (steps : List PeepStep) {i j : Nat} (h : i ≤ j) :
    oldToNew steps i ≤ oldToNew steps j := by
  induction steps generalizing i j with
  | nil => exact h
  | cons s ss ih =>
    simp only [oldToNew]
    by_cases hi : i < s.oldSpan
    · simp only [hi, ↓reduceIte]
      by_cases hj : j < s.oldSpan
      · simp only [hj, ↓reduceIte]
        exact s.localO2n_mono h
      · simp only [hj, ↓reduceIte]
        have h1 := s.localO2n_le_newLen i
        omega
    · simp only [hi, ↓reduceIte]
      have hj : ¬(j < s.oldSpan) := by omega
      simp only [hj, ↓reduceIte]
      have hsub : i - s.oldSpan ≤ j - s.oldSpan := by omega
      have ih' := ih hsub
      omega

/-- Theorem 2.5: `oldToNew` is globally 1-Lipschitz (non-expanding distance):
    for all `i ≤ j`, `o2n[j] - o2n[i] ≤ j - i`.
    Peephole compression NEVER increases the distance between any two instruction addresses. -/
theorem oldToNew_lipschitz (steps : List PeepStep) {i j : Nat} (h : i ≤ j) :
    oldToNew steps j - oldToNew steps i ≤ j - i := by
  induction steps generalizing i j with
  | nil => simp [oldToNew]
  | cons s ss ih =>
    simp only [oldToNew]
    by_cases hi : i < s.oldSpan
    · simp only [hi, ↓reduceIte]
      by_cases hj : j < s.oldSpan
      · simp only [hj, ↓reduceIte]
        exact s.localO2n_lipschitz h
      · simp only [hj, ↓reduceIte]
        have h0 : 0 ≤ j - s.oldSpan := Nat.zero_le _
        have hlip := ih h0
        rw [oldToNew_zero ss, Nat.sub_zero, Nat.sub_zero] at hlip
        have hloc := s.newLen_sub_localO2n_le hi
        have hle := s.localO2n_le_newLen i
        omega
    · simp only [hi, ↓reduceIte]
      have hj : ¬(j < s.oldSpan) := by omega
      simp only [hj, ↓reduceIte]
      have hsub : i - s.oldSpan ≤ j - s.oldSpan := by omega
      have ih' := ih hsub
      omega

/-- Theorem 2.6: `newToSrc` always yields an in-bounds old word index (`src[k] < n`). -/
theorem newToSrc_lt_totalOldLen (steps : List PeepStep) {k : Nat} (hk : k < totalNewLen steps) :
    newToSrc steps k < totalOldLen steps := by
  induction steps generalizing k with
  | nil => simp [totalNewLen] at hk
  | cons s ss ih =>
    simp only [totalNewLen, totalOldLen, newToSrc] at hk ⊢
    by_cases hks : k < s.newLen
    · simp only [hks, ↓reduceIte]
      have hlt := s.localSrc_lt_oldSpan hks
      omega
    · simp only [hks, ↓reduceIte]
      have hk' : k - s.newLen < totalNewLen ss := by omega
      have ih' := ih hk'
      omega

/-- Theorem 2.7 (Exact Left-Inverse Identity):
    For EVERY emitted instruction `k < out.len`, `o2n[src[k]] = k`!
    This holds uniformly for `keep1`, `fuse2to1`, `fuse2to2Fwd` (`k` and `k+1`),
    `fuse3to1`, and crucially `fuseSltBne` (tag 7, where `src[k] = i + 1` and `o2n[i + 1] = k`). -/
theorem oldToNew_newToSrc_eq (steps : List PeepStep) {k : Nat} (hk : k < totalNewLen steps) :
    oldToNew steps (newToSrc steps k) = k := by
  induction steps generalizing k with
  | nil => simp [totalNewLen] at hk
  | cons s ss ih =>
    simp only [totalNewLen, newToSrc] at hk ⊢
    by_cases hks : k < s.newLen
    · simp only [hks, ↓reduceIte, oldToNew]
      have hlt := s.localSrc_lt_oldSpan hks
      simp only [hlt, ↓reduceIte]
      exact s.localO2n_localSrc hks
    · simp only [hks, ↓reduceIte, oldToNew]
      have hnot : ¬(s.oldSpan + newToSrc ss (k - s.newLen) < s.oldSpan) := by omega
      simp only [hnot, ↓reduceIte]
      have hsub : s.oldSpan + newToSrc ss (k - s.newLen) - s.oldSpan = newToSrc ss (k - s.newLen) := by
        omega
      rw [hsub]
      have hk' : k - s.newLen < totalNewLen ss := by omega
      rw [ih hk']
      omega

/-! ============================================================================
    Part 3: Signed `oldToNewInt`, `remapDispRaw`, `remapBranchChecked`, and Soundness
    ============================================================================ -/

/-- Exact signed word-index target remapping mirroring `peephole_rvv_helpers.zed:467`:
    `nt = if ot < 0 then ot else if ot <= n then o2n[ot] else ot + (out.len - n)`. -/
def oldToNewInt (steps : List PeepStep) (ot : Int) : Int :=
  if ot < 0 then
    ot
  else if ot ≤ (totalOldLen steps : Int) then
    (oldToNew steps ot.toNat : Int)
  else
    ot + ((totalNewLen steps : Int) - (totalOldLen steps : Int))

/-- Recalculated PC-relative byte displacement for an emitted branch at new index `k`
    whose original byte displacement was `oldDisp`. -/
def remapDispRaw (steps : List PeepStep) (k : Nat) (oldDisp : Int) : Int :=
  (oldToNewInt steps (oldTargetIdx (newToSrc steps k) oldDisp) - (k : Int)) * INSN_BYTES

/-- Fail-closed PC-relative displacement recalculation (rejects non-4-byte-aligned inputs
    and out-of-range outputs, mirroring `remap_br_checked` in `peephole_rvv_helpers.zed:455`). -/
def remapBranchChecked (steps : List PeepStep) (k : Nat) (kind : BranchKind)
    (oldDisp : Int) : Option Int :=
  if !isWordAligned oldDisp then
    none
  else
    let newDisp := remapDispRaw steps k oldDisp
    if dispInRange kind newDisp then some newDisp else none

/-- Theorem 3.1 (Exact Jump Destination Preservation — General Signed Target):
    Executing the remapped branch at new PC `wordPc k` with `remapDispRaw steps k oldDisp`
    lands at the exact remapped byte PC `wordPcInt (oldToNewInt steps oldTarget)`. -/
theorem remapDispRaw_preserves_target_pc (steps : List PeepStep) (k : Nat) (oldDisp : Int) :
    branchTargetPc (wordPc k) (remapDispRaw steps k oldDisp) =
      wordPcInt (oldToNewInt steps (oldTargetIdx (newToSrc steps k) oldDisp)) := by
  simp only [branchTargetPc, wordPc, remapDispRaw, wordPcInt, INSN_BYTES]
  omega

/-- Theorem 3.2 (Exact Jump Destination Preservation — In-Bounds Target `0 ≤ ot ≤ n`):
    For any in-bounds target `ot` (`0 ≤ ot ≤ n`), the remapped branch at `wordPc k`
    lands at exact byte address `wordPc (oldToNew steps ot.toNat)`. -/
theorem remapDispRaw_preserves_inbounds_target_pc (steps : List PeepStep) (k : Nat)
    (oldDisp : Int)
    (hGe0 : 0 ≤ oldTargetIdx (newToSrc steps k) oldDisp)
    (hLeN : oldTargetIdx (newToSrc steps k) oldDisp ≤ (totalOldLen steps : Int)) :
    branchTargetPc (wordPc k) (remapDispRaw steps k oldDisp) =
      wordPc (oldToNew steps (oldTargetIdx (newToSrc steps k) oldDisp).toNat) := by
  rw [remapDispRaw_preserves_target_pc]
  have hnotlt : ¬(oldTargetIdx (newToSrc steps k) oldDisp < 0) := by omega
  simp only [oldToNewInt, wordPcInt, wordPc, hnotlt, hLeN, ↓reduceIte]

/-- Theorem 3.3: `remapDispRaw` ALWAYS produces a 4-byte-aligned (and hence 2-byte-aligned)
    displacement. -/
theorem remapDispRaw_mod4 (steps : List PeepStep) (k : Nat) (oldDisp : Int) :
    remapDispRaw steps k oldDisp % 4 = 0 := by
  simp only [remapDispRaw, INSN_BYTES]
  omega

theorem remapDispRaw_mod2 (steps : List PeepStep) (k : Nat) (oldDisp : Int) :
    remapDispRaw steps k oldDisp % 2 = 0 := by
  simp only [remapDispRaw, INSN_BYTES]
  omega

/-- Theorem 3.4a (Non-Expanding Forward Branch Distance):
    For any emitted branch `k < totalNewLen steps` whose 4-byte-aligned forward `oldDisp ≥ 0`
    targets an in-bounds address `ot ≤ n`, `0 ≤ newDisp ≤ oldDisp`. -/
theorem remapDispRaw_forward_contracts (steps : List PeepStep) {k : Nat}
    (hk : k < totalNewLen steps) (oldDisp : Int)
    (hAlign : oldDisp % 4 = 0)
    (hFwd : 0 ≤ oldDisp)
    (hLeN : oldTargetIdx (newToSrc steps k) oldDisp ≤ (totalOldLen steps : Int)) :
    0 ≤ remapDispRaw steps k oldDisp ∧ remapDispRaw steps k oldDisp ≤ oldDisp := by
  have hGe0 : 0 ≤ oldTargetIdx (newToSrc steps k) oldDisp := by
    simp only [oldTargetIdx, INSN_BYTES]; omega
  have hSrcLeOt : newToSrc steps k ≤ (oldTargetIdx (newToSrc steps k) oldDisp).toNat := by
    simp only [oldTargetIdx, INSN_BYTES]; omega
  have hO2nSrc : oldToNew steps (newToSrc steps k) = k := oldToNew_newToSrc_eq steps hk
  have hMono : oldToNew steps (newToSrc steps k) ≤
      oldToNew steps (oldTargetIdx (newToSrc steps k) oldDisp).toNat :=
    oldToNew_mono steps hSrcLeOt
  have hLip : oldToNew steps (oldTargetIdx (newToSrc steps k) oldDisp).toNat -
      oldToNew steps (newToSrc steps k) ≤
      (oldTargetIdx (newToSrc steps k) oldDisp).toNat - newToSrc steps k :=
    oldToNew_lipschitz steps hSrcLeOt
  rw [hO2nSrc] at hMono hLip
  have hnotlt : ¬(oldTargetIdx (newToSrc steps k) oldDisp < 0) := by omega
  have hraw : remapDispRaw steps k oldDisp =
      ((oldToNew steps (oldTargetIdx (newToSrc steps k) oldDisp).toNat : Int) - (k : Int)) * 4 := by
    simp only [remapDispRaw, oldToNewInt, INSN_BYTES, hnotlt, hLeN, ↓reduceIte]
  rw [hraw]
  have hotVal : ((oldTargetIdx (newToSrc steps k) oldDisp).toNat : Int) =
      (newToSrc steps k : Int) + oldDisp / 4 := by
    have hGe0' : 0 ≤ (newToSrc steps k : Int) + oldDisp / 4 := by
      simp only [oldTargetIdx, INSN_BYTES] at hGe0; exact hGe0
    simp only [oldTargetIdx, INSN_BYTES]; omega
  omega

/-- Theorem 3.4b (Non-Expanding Backward Branch Distance):
    For any emitted branch `k < totalNewLen steps` whose 4-byte-aligned backward `oldDisp ≤ 0`
    targets an in-bounds address `0 ≤ ot`, `oldDisp ≤ newDisp ≤ 0`. -/
theorem remapDispRaw_backward_contracts (steps : List PeepStep) {k : Nat}
    (hk : k < totalNewLen steps) (oldDisp : Int)
    (hAlign : oldDisp % 4 = 0)
    (hBwd : oldDisp ≤ 0)
    (hGe0 : 0 ≤ oldTargetIdx (newToSrc steps k) oldDisp) :
    oldDisp ≤ remapDispRaw steps k oldDisp ∧ remapDispRaw steps k oldDisp ≤ 0 := by
  have hSrcLtN : newToSrc steps k < totalOldLen steps := newToSrc_lt_totalOldLen steps hk
  have hLeN : oldTargetIdx (newToSrc steps k) oldDisp ≤ (totalOldLen steps : Int) := by
    simp only [oldTargetIdx, INSN_BYTES]; omega
  have hOtLeSrc : (oldTargetIdx (newToSrc steps k) oldDisp).toNat ≤ newToSrc steps k := by
    simp only [oldTargetIdx, INSN_BYTES]; omega
  have hO2nSrc : oldToNew steps (newToSrc steps k) = k := oldToNew_newToSrc_eq steps hk
  have hMono : oldToNew steps (oldTargetIdx (newToSrc steps k) oldDisp).toNat ≤
      oldToNew steps (newToSrc steps k) :=
    oldToNew_mono steps hOtLeSrc
  have hLip : oldToNew steps (newToSrc steps k) -
      oldToNew steps (oldTargetIdx (newToSrc steps k) oldDisp).toNat ≤
      newToSrc steps k - (oldTargetIdx (newToSrc steps k) oldDisp).toNat :=
    oldToNew_lipschitz steps hOtLeSrc
  rw [hO2nSrc] at hMono hLip
  have hnotlt : ¬(oldTargetIdx (newToSrc steps k) oldDisp < 0) := by omega
  have hraw : remapDispRaw steps k oldDisp =
      ((oldToNew steps (oldTargetIdx (newToSrc steps k) oldDisp).toNat : Int) - (k : Int)) * 4 := by
    simp only [remapDispRaw, oldToNewInt, INSN_BYTES, hnotlt, hLeN, ↓reduceIte]
  rw [hraw]
  have hotVal : ((oldTargetIdx (newToSrc steps k) oldDisp).toNat : Int) =
      (newToSrc steps k : Int) + oldDisp / 4 := by
    have hGe0' : 0 ≤ (newToSrc steps k : Int) + oldDisp / 4 := by
      simp only [oldTargetIdx, INSN_BYTES] at hGe0; exact hGe0
    simp only [oldTargetIdx, INSN_BYTES]; omega
  omega

/-- Theorem 3.5 (No Range-Check Failure After Compression):
    Every valid in-bounds 4-byte-aligned RV64 B-type or J-type branch succeeds in
    `remapBranchChecked` and returns `some (remapDispRaw steps k oldDisp)`. -/
theorem remapBranchChecked_succeeds_inbounds (steps : List PeepStep) {k : Nat}
    (hk : k < totalNewLen steps) (kind : BranchKind) (oldDisp : Int)
    (hAlign : oldDisp % 4 = 0)
    (hRange : dispInRange kind oldDisp = true)
    (hGe0 : 0 ≤ oldTargetIdx (newToSrc steps k) oldDisp)
    (hLeN : oldTargetIdx (newToSrc steps k) oldDisp ≤ (totalOldLen steps : Int)) :
    remapBranchChecked steps k kind oldDisp = some (remapDispRaw steps k oldDisp) := by
  have hAlignedBool : isWordAligned oldDisp = true := by
    simp [isWordAligned, INSN_BYTES, hAlign]
  have hNewEven : remapDispRaw steps k oldDisp % 2 = 0 := remapDispRaw_mod2 steps k oldDisp
  have hBetween : (0 ≤ remapDispRaw steps k oldDisp ∧ remapDispRaw steps k oldDisp ≤ oldDisp) ∨
      (oldDisp ≤ remapDispRaw steps k oldDisp ∧ remapDispRaw steps k oldDisp ≤ 0) := by
    by_cases hFwd : 0 ≤ oldDisp
    · exact Or.inl (remapDispRaw_forward_contracts steps hk oldDisp hAlign hFwd hLeN)
    · exact Or.inr (remapDispRaw_backward_contracts steps hk oldDisp hAlign (by omega) hGe0)
  have hNewRange : dispInRange kind (remapDispRaw steps k oldDisp) = true :=
    dispInRange_of_between_zero kind oldDisp (remapDispRaw steps k oldDisp) hRange hNewEven hBetween
  simp [remapBranchChecked, hAlignedBool, hNewRange]

/-! ============================================================================
    Part 4: Fast-Path Soundness (`out.len == n`) & Operational PC Simulation
    ============================================================================ -/

/-- Helper lemma: If a peephole plan emits the same total number of words as it consumes
    (`totalNewLen steps = totalOldLen steps`), then every step satisfies `s.newLen = s.oldSpan`
    (only `keep1` or `fuse2to2Fwd` occur), so `oldToNew` is the exact identity! -/
theorem oldToNew_eq_id_of_no_shrink (steps : List PeepStep)
    (hEq : totalNewLen steps = totalOldLen steps) (idx : Nat) :
    oldToNew steps idx = idx := by
  induction steps generalizing idx with
  | nil => rfl
  | cons s ss ih =>
    simp only [totalNewLen, totalOldLen] at hEq
    have hsLe := s.newLen_le_oldSpan
    have hssLe := totalNewLen_le_totalOldLen ss
    have hsEq : s.newLen = s.oldSpan := by omega
    have hssEq : totalNewLen ss = totalOldLen ss := by omega
    simp only [oldToNew]
    by_cases hlt : idx < s.oldSpan
    · simp only [hlt, ↓reduceIte]
      cases s <;> cases idx <;>
        simp [PeepStep.oldSpan, PeepStep.newLen, PeepStep.localO2n] at hsEq hlt ⊢ <;> omega
    · simp only [hlt, ↓reduceIte]
      rw [ih hssEq (idx - s.oldSpan)]
      omega

theorem newToSrc_eq_id_of_no_shrink (steps : List PeepStep)
    (hEq : totalNewLen steps = totalOldLen steps) (k : Nat) :
    newToSrc steps k = k := by
  induction steps generalizing k with
  | nil => rfl
  | cons s ss ih =>
    simp only [totalNewLen, totalOldLen] at hEq
    have hsLe := s.newLen_le_oldSpan
    have hssLe := totalNewLen_le_totalOldLen ss
    have hsEq : s.newLen = s.oldSpan := by omega
    have hssEq : totalNewLen ss = totalOldLen ss := by omega
    simp only [newToSrc]
    by_cases hlt : k < s.newLen
    · simp only [hlt, ↓reduceIte]
      cases s <;> cases k <;>
        simp [PeepStep.oldSpan, PeepStep.newLen, PeepStep.localSrc] at hsEq hlt ⊢ <;> omega
    · simp only [hlt, ↓reduceIte]
      rw [ih hssEq (k - s.newLen)]
      omega

/-- Theorem 4.1 (Soundness of the `if out.len == n then (out, true)` Fast Path
    in `peephole_rvv_helpers.zed:455`):
    When `totalNewLen steps = totalOldLen steps`, `remapDispRaw` is the exact identity
    `remapDispRaw steps k oldDisp = oldDisp` for every 4-byte-aligned displacement! -/
theorem remapDispRaw_eq_self_of_no_shrink (steps : List PeepStep)
    (hEq : totalNewLen steps = totalOldLen steps) (k : Nat) (oldDisp : Int)
    (hAlign : oldDisp % 4 = 0) :
    remapDispRaw steps k oldDisp = oldDisp := by
  simp only [remapDispRaw, oldToNewInt, oldTargetIdx, INSN_BYTES]
  rw [newToSrc_eq_id_of_no_shrink steps hEq k]
  have hEqInt : (totalNewLen steps : Int) = (totalOldLen steps : Int) := by omega
  by_cases hlt : (k : Int) + oldDisp / 4 < 0
  · simp only [hlt, ↓reduceIte]; omega
  · simp only [hlt, ↓reduceIte]
    by_cases hle : (k : Int) + oldDisp / 4 ≤ (totalOldLen steps : Int)
    · simp only [hle, ↓reduceIte]
      rw [oldToNew_eq_id_of_no_shrink steps hEq]
      omega
    · simp only [hle, ↓reduceIte, hEqInt]
      omega

/-- Operational PC transition for an RV64 branch/jump instruction at word index `idx`
    with displacement `disp` and boolean branch condition `taken`. -/
def stepBranchPc (idx : Nat) (disp : Int) (taken : Bool) : Int :=
  if taken then branchTargetPc (wordPc idx) disp else wordPc (idx + 1)

/-- Step-boundary predicate: `idx` is the start of a peephole step (or `totalOldLen steps`),
    which is the exact invariant enforced by `build_barriers` in `peephole_rvv.zed:121`. -/
inductive IsStepBoundary : List PeepStep → Nat → Prop where
  | zero (ss : List PeepStep) : IsStepBoundary ss 0
  | next (s : PeepStep) (ss : List PeepStep) (idx : Nat) :
      IsStepBoundary ss idx → IsStepBoundary (s :: ss) (s.oldSpan + idx)

/-- Theorem 4.2: At any step boundary `idx`, advancing by a step `s` in the old stream
    maps via `oldToNew` to advancing by `s.newLen` in the new stream. -/
theorem oldToNew_step_advance (s : PeepStep) (ss : List PeepStep) (idx : Nat) :
    oldToNew (s :: ss) (s.oldSpan + idx) = s.newLen + oldToNew ss idx := by
  simp only [oldToNew]
  have hnot : ¬(s.oldSpan + idx < s.oldSpan) := by omega
  simp only [hnot, ↓reduceIte]
  have hsub : s.oldSpan + idx - s.oldSpan = idx := by omega
  rw [hsub]

/-- Theorem 4.3 (Full Branch PC-Simulation — Both Taken and Fallthrough):
    For an emitted branch at `k < totalNewLen steps` whose fallthrough old index
    `newToSrc steps k + 1` maps to `k + 1` under `oldToNew` (which holds for every
    non-deleted branch step including `keep1`, `fuse2to1`, `fuseSltBne`, and `fuse3to1`),
    and whose in-bounds taken target `ot` is 4-byte aligned, the remapped branch simulates
    the original branch's PC transition for BOTH `taken = true` and `taken = false`! -/
theorem branch_pc_simulation (steps : List PeepStep) (k : Nat) (oldDisp : Int)
    (taken : Bool)
    (hGe0 : 0 ≤ oldTargetIdx (newToSrc steps k) oldDisp)
    (hLeN : oldTargetIdx (newToSrc steps k) oldDisp ≤ (totalOldLen steps : Int))
    (hFallthrough : oldToNew steps (newToSrc steps k + 1) = k + 1) :
    stepBranchPc k (remapDispRaw steps k oldDisp) taken =
      if taken then
        wordPc (oldToNew steps (oldTargetIdx (newToSrc steps k) oldDisp).toNat)
      else
        wordPc (oldToNew steps (newToSrc steps k + 1)) := by
  cases taken with
  | true =>
    simp only [stepBranchPc, ↓reduceIte]
    exact remapDispRaw_preserves_inbounds_target_pc steps k oldDisp hGe0 hLeN
  | false =>
    simp only [stepBranchPc, Bool.false_eq_true, ↓reduceIte]
    rw [hFallthrough]

/-- Theorem 4.4: For any `fuseSltBne` (tag 7) at the head of a stream `[fuseSltBne, ...]`,
    its fallthrough index `newToSrc + 1 = 2` maps to `k + 1 = 1` under `oldToNew`,
    confirming the fallthrough hypothesis of `branch_pc_simulation` holds unconditionally! -/
theorem fuseSltBne_fallthrough_exact (ss : List PeepStep) :
    oldToNew (.fuseSltBne :: ss) (newToSrc (.fuseSltBne :: ss) 0 + 1) = 1 := by
  have hsrc : newToSrc (.fuseSltBne :: ss) 0 = 1 := rfl
  rw [hsrc]
  have hadv : oldToNew (.fuseSltBne :: ss) (PeepStep.fuseSltBne.oldSpan + 0) =
      PeepStep.fuseSltBne.newLen + oldToNew ss 0 := oldToNew_step_advance .fuseSltBne ss 0
  simp only [PeepStep.oldSpan, PeepStep.newLen, oldToNew_zero] at hadv
  exact hadv

/-! ============================================================================
    Part 5: Concrete Executable Witnesses (`rfl` / `decide`)
    ============================================================================ -/

/-- Witness 1: Forward branch across `nop` elimination:
    Old stream (4 words): `[0: beq +12, 1: nop, 2: add, 3: target]`
    New stream (3 words): `[0: beq +8,  1: add, 2: target]`
    Target moves from index 3 (PC 12) to index 2 (PC 8); `newDisp = 8`. -/
def planFwdNop : List PeepStep := [.keep1, .elimNop, .keep1, .keep1]

theorem witness_fwd_nop_lengths :
    totalOldLen planFwdNop = 4 ∧ totalNewLen planFwdNop = 3 := by decide

theorem witness_fwd_nop_remap :
    remapBranchChecked planFwdNop 0 .beq 12 = some 8 := by rfl

theorem witness_fwd_nop_target_pc :
    branchTargetPc (wordPc 0) (remapDispRaw planFwdNop 0 12) = wordPc (oldToNew planFwdNop 3) := by
  rfl

/-- Witness 2: Backward loop branch across Zba `slli + add -> sh3add` fusion:
    Old stream (4 words): `[0: loop_hdr, 1: slli, 2: add, 3: bne -12]`
    New stream (3 words): `[0: loop_hdr, 1: sh3add, 2: bne -8]`
    Backedge from new index 2 (PC 8) lands on `loop_hdr` at index 0 (PC 0); `newDisp = -8`. -/
def planBwdZba : List PeepStep := [.keep1, .fuse2to1, .keep1]

theorem witness_bwd_zba_remap :
    remapBranchChecked planBwdZba 2 .bne (-12) = some (-8) := by rfl

theorem witness_bwd_zba_target_pc :
    branchTargetPc (wordPc 2) (remapDispRaw planBwdZba 2 (-12)) = wordPc (oldToNew planBwdZba 0) := by
  rfl

/-- Witness 3: Tag-7 `slt + bne -> blt` forward fusion:
    Old stream (4 words): `[0: slt, 1: bne +8, 2: add, 3: target]`
    New stream (3 words): `[0: blt +8, 1: add, 2: target]`
    `bne` was at old index 1 (PC 4), jumping +8 to index 3 (PC 12).
    Fused `blt` is at new index 0 (PC 0), with `src[0] = 1`, `o2n[3] = 2`, `newDisp = 8`. -/
def planTag7Fwd : List PeepStep := [.fuseSltBne, .keep1, .keep1]

theorem witness_tag7_fwd_src :
    newToSrc planTag7Fwd 0 = 1 ∧ oldToNew planTag7Fwd 3 = 2 := by decide

theorem witness_tag7_fwd_remap :
    remapBranchChecked planTag7Fwd 0 .blt 8 = some 8 := by rfl

theorem witness_tag7_fwd_target_pc :
    branchTargetPc (wordPc 0) (remapDispRaw planTag7Fwd 0 8) = wordPc 2 := by rfl

/-- Witness 4: Tag-7 `slt + bne -> blt` backward loop fusion:
    Old stream (4 words): `[0: loop_hdr, 1: add, 2: slt, 3: bne -12]`
    New stream (3 words): `[0: loop_hdr, 1: add, 2: blt -8]`
    `bne` was at old index 3 (PC 12), jumping -12 to `loop_hdr` at index 0 (PC 0).
    Fused `blt` is at new index 2 (PC 8), `src[2] = 3`, `o2n[0] = 0`, `newDisp = -8`. -/
def planTag7Bwd : List PeepStep := [.keep1, .keep1, .fuseSltBne]

theorem witness_tag7_bwd_remap :
    remapBranchChecked planTag7Bwd 2 .blt (-12) = some (-8) := by rfl

theorem witness_tag7_bwd_target_pc :
    branchTargetPc (wordPc 2) (remapDispRaw planTag7Bwd 2 (-12)) = wordPc 0 := by rfl

/-- Witness 5: Combined RV64/RVV multi-fusion loop with Zbb 3-to-1 `roriw` fusion,
    tag-9 `sd+ld -> sd+mv` forwarding, and past-the-end `jal` exit (sentinel `o2n[n] = out.len`):
    Old stream (8 words):
      `[0: jal +32 (exit@8), 1..3: srliw+slliw+or -> roriw, 4..5: sd+ld -> sd+mv, 6: nop, 7: bgeu -28 (hdr@0)]`
    New stream (5 words):
      `[0: jal +20 (exit@5), 1: roriw, 2: sd, 3: mv, 4: bgeu -16 (hdr@0)]`. -/
def planMultiFusion : List PeepStep := [.keep1, .fuse3to1, .fuse2to2Fwd, .elimNop, .keep1]

theorem witness_multi_fusion_lengths :
    totalOldLen planMultiFusion = 8 ∧ totalNewLen planMultiFusion = 5 := by decide

theorem witness_multi_fusion_jal_exit :
    remapBranchChecked planMultiFusion 0 .jal 32 = some 20 := by rfl

theorem witness_multi_fusion_bgeu_backedge :
    remapBranchChecked planMultiFusion 4 .bgeu (-28) = some (-16) := by rfl

theorem witness_multi_fusion_sd_ld_o2n :
    oldToNew planMultiFusion 4 = 2 ∧ oldToNew planMultiFusion 5 = 3 := by decide

/-! ============================================================================
    Part 6: Negative Counterexample Theorems (Old Off-by-4 Bugs & Fail-Closed Guards)
    ============================================================================ -/

/-- Buggy model A: Old unremapped branch offset (keeping `oldDisp` unchanged after
    peephole compression). -/
def buggyUnremappedTargetPc (newIdx : Nat) (oldDisp : Int) : Int :=
  branchTargetPc (wordPc newIdx) oldDisp

/-- Buggy model B: Historical tag-7 (`slt+bne -> blt`) bug that recorded `src[k] = i`
    instead of `src[k] = i + 1` (off by 1 word = 4 bytes on the branch's source PC). -/
def buggyLocalSrcTag7 : PeepStep → Nat → Nat
  | .fuse2to2Fwd, j => if j == 0 then 0 else 1
  | _,            _ => 0  -- BUG: returns 0 instead of 1 for `fuseSltBne`!

def buggyNewToSrc : List PeepStep → Nat → Nat
  | [],      k => k
  | s :: ss, k =>
    if k < s.newLen then
      buggyLocalSrcTag7 s k
    else
      s.oldSpan + buggyNewToSrc ss (k - s.newLen)

def buggyRemapDispTag7 (steps : List PeepStep) (k : Nat) (oldDisp : Int) : Int :=
  (oldToNewInt steps (oldTargetIdx (buggyNewToSrc steps k) oldDisp) - (k : Int)) * INSN_BYTES

/-- Counterexample 1 (Old Unremapped Forward Branch — Off by +4 Bytes):
    In `planFwdNop = [beq +12, nop, add, target]`, keeping `oldDisp = 12` at new PC 0
    jumps to PC 12 instead of the true remapped target PC 8 — overshooting by +4 bytes! -/
theorem neg_old_unremapped_forward_off_by_4 :
    let exactPc := branchTargetPc (wordPc 0) (remapDispRaw planFwdNop 0 12)
    let buggyPc := buggyUnremappedTargetPc 0 12
    exactPc = 8 ∧ buggyPc = 12 ∧ buggyPc - exactPc = 4 ∧ buggyPc ≠ exactPc := by
  decide

/-- Counterexample 2 (Old Unremapped Backward Branch — Off by -4 Bytes):
    In `planBwdZba = [loop_hdr, slli, add, bne -12]`, keeping `oldDisp = -12` at new PC 8
    jumps to PC -4 instead of `loop_hdr` PC 0 — undershooting by -4 bytes! -/
theorem neg_old_unremapped_backward_off_by_4 :
    let exactPc := branchTargetPc (wordPc 2) (remapDispRaw planBwdZba 2 (-12))
    let buggyPc := buggyUnremappedTargetPc 2 (-12)
    exactPc = 0 ∧ buggyPc = -4 ∧ buggyPc - exactPc = -4 ∧ buggyPc ≠ exactPc := by
  decide

/-- Counterexample 3 (Old Tag-7 `slt+bne -> blt` `src = i` Bug — Off by -4 Bytes!):
    In `planTag7Fwd = [slt, bne +8, add, target]`:
    - Exact remap (`src[0] = 1`): `ot = 1 + 2 = 3`, `nt = o2n[3] = 2`, `newDisp = 8`, target PC = `8` (`target`).
    - Buggy remap (`src[0] = 0`): `ot = 0 + 2 = 2`, `nt = o2n[2] = 1`, `newDisp = 4`, target PC = `4` (`add`!).
    The buggy map lands 4 bytes too early (`4 - 8 = -4`), erroneously executing the skipped `add`! -/
theorem neg_old_tag7_src_i_off_by_4 :
    let exactPc := branchTargetPc (wordPc 0) (remapDispRaw planTag7Fwd 0 8)
    let buggyPc := branchTargetPc (wordPc 0) (buggyRemapDispTag7 planTag7Fwd 0 8)
    exactPc = 8 ∧ buggyPc = 4 ∧ buggyPc - exactPc = -4 ∧ buggyPc ≠ exactPc := by
  decide

/-- Counterexample 4 (General Tag-7 Off-by-1-Word / Off-by-4-Bytes Target Divergence):
    For ANY suffix `ss` after a head `fuseSltBne` step and ANY displacement `d`,
    the buggy `src = i` target index is strictly 1 word (4 bytes) behind the true target index! -/
theorem neg_tag7_buggy_old_target_off_by_1_word (ss : List PeepStep) (d : Int) :
    wordPcInt (oldTargetIdx (buggyNewToSrc (.fuseSltBne :: ss) 0) d) =
      wordPcInt (oldTargetIdx (newToSrc (.fuseSltBne :: ss) 0) d) - 4 := by
  have h1 : buggyNewToSrc (.fuseSltBne :: ss) 0 = 0 := rfl
  have h2 : newToSrc (.fuseSltBne :: ss) 0 = 1 := rfl
  rw [h1, h2]
  simp only [wordPcInt, oldTargetIdx, INSN_BYTES]
  omega

/-- Counterexample 5 (Fail-Closed Rejection of Misaligned 2-Byte Displacement):
    A 2-byte-aligned (non-4-byte-aligned) displacement `disp = 6` in a 32-bit word stream
    is rejected fail-closed (`none`) by `remapBranchChecked`, matching `d.imm mod 4 != 0`. -/
theorem neg_misaligned_2byte_disp_rejected :
    remapBranchChecked planFwdNop 0 .beq 6 = none := by rfl

/-- Counterexample 6 (Unprotected Interior Branch Target Collides With Fusion Start):
    If `build_barriers` failed to protect branch target `oldIdx = 2` inside a `fuse2to1`
    covering `[1, 2]` (as in `planBwdZba`), then `oldToNew planBwdZba 2 = oldToNew planBwdZba 1 = 1`:
    two distinct old instructions collide at the same new address, proving why branch-target
    barriers (`dm.t[i+1] == 0`) are strictly necessary for semantic preservation! -/
theorem neg_unprotected_interior_target_collides :
    oldToNew planBwdZba 1 = oldToNew planBwdZba 2 ∧ (1 : Nat) ≠ 2 := by
  decide

end ZedVerify.W91.Rv64PeepholePcRelBranchRetargetSound
