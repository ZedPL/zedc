/-
  Wave 89 — Autonomous Zero-Trust Lean 4.36 Formal Soundness Proof
  Task: w89_lean_06_rv64_rvv_vsetvli
  Repository: ZedPL/zedc
  Module: verify/lean/Riscv64RvvStripMineVsetvliSound.lean

  RISC-V 64 RVV 1.0 Vector-Length-Agnostic (VLA) `vsetvli` Strip-Mine Loop Soundness:
  Formalizes and machine-proves in pure Lean 4.36 (`Init` only; zero external imports,
  zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`, zero `implemented_by`,
  zero `native_decide`, zero `partial`, zero `opaque`):

    1. RVV 1.0 Hardware Configuration (`VLEN >= 128`, `SEW`, `LMUL`, `VLMAX`) and
       structural `VLMAX >= 1` positivity guarantees across all valid hardware widths.
    2. RVV 1.0 §6.2 `vsetvli` Architectural Compliance Predicate (`IsRvv10Compliant`),
       verified `canonicalVsetvli` and `balancedVsetvli` policies, strict progress
       (`vl > 0`), upper bounds (`vl <= avl`, `vl <= vlmax`), and strict measure decrease.
    3. Structurally terminating `vsetvli` strip-mine loop (`stripMineTrace` with explicit
       well-founded termination on `rem`), executable fuel-bounded mirror
       (`stripMineTraceFuel`), exact `0..N-1` index coverage (`coveredIndices = List.range N`),
       duplicate-free ordering, and iteration-count bounds (`<= N`, exact `ceil(N / VLMAX)`).
    4. Bit-exact 64-bit flat-memory semantics (`Mem := Nat -> UInt64`) for parallel vector
       load-compute-store strips (`rvvStripStep`) vs. sequential scalar RV64 iterations
       (`scalarLoop`), supporting both disjoint buffers and exact in-place aliasing
       (`SafeAlias`), full strip-mine bit-exactness, and Vector-Length-Agnostic hardware
       & policy invariance for ANY hardware `VLEN >= 128`.
    5. Six concrete negative-control refutation theorems (`¬ ...`) proving buggy variants
       fail (zero-`vl` stall, overwide tail overwrite, wrong stride skipping indices,
       illegal `VLEN < 64` `VLMAX = 0`, forward-overlap loop-carried dependence, and
       off-by-one loop bound).
    6. Six executable `rfl`/`decide` witnesses exercising `VLEN = 128, 256, 512`, canonical
       and balanced `vsetvli` policies, edge-case 64-bit patterns, and in-place aliasing.
    7. Zero-trust kernel axiom audits.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/Riscv64RvvStripMineVsetvliSound.lean
-/

namespace ZedVerify.Riscv64RvvStripMineVsetvliSound

/-! ============================================================================
    Section 1: RVV 1.0 Hardware Configuration (`VLEN >= 128`, `SEW`, `LMUL`, `VLMAX`)
    ============================================================================ -/

/-- RVV 1.0 Selected Element Width (`vtype.vsew`). -/
inductive Sew where
  | e8
  | e16
  | e32
  | e64
  deriving DecidableEq, Repr

/-- Bit width of `Sew`. -/
def Sew.bits : Sew -> Nat
  | .e8  => 8
  | .e16 => 16
  | .e32 => 32
  | .e64 => 64

/-- Byte width of `Sew`. -/
def Sew.bytes : Sew -> Nat
  | .e8  => 1
  | .e16 => 2
  | .e32 => 4
  | .e64 => 8

/-- RVV 1.0 Vector Register Group Multiplier (`vtype.vlmul`). -/
inductive Lmul where
  | mf8
  | mf4
  | mf2
  | m1
  | m2
  | m4
  | m8
  deriving DecidableEq, Repr

/-- Rational numerator of `Lmul`. -/
def Lmul.num : Lmul -> Nat
  | .mf8 => 1
  | .mf4 => 1
  | .mf2 => 1
  | .m1  => 1
  | .m2  => 2
  | .m4  => 4
  | .m8  => 8

/-- Rational denominator of `Lmul`. -/
def Lmul.den : Lmul -> Nat
  | .mf8 => 8
  | .mf4 => 4
  | .mf2 => 2
  | .m1  => 1
  | .m2  => 1
  | .m4  => 1
  | .m8  => 1

/-- RVV 1.0 hardware + `vtype` configuration. -/
structure RvvConfig where
  vlen : Nat
  sew  : Sew
  lmul : Lmul
  deriving DecidableEq, Repr

/-- RVV 1.0 §3.4.2 architectural `VLMAX = floor(VLEN * LMUL / SEW)`. -/
def RvvConfig.vlmax (cfg : RvvConfig) : Nat :=
  (cfg.vlen * cfg.lmul.num) / (cfg.sew.bits * cfg.lmul.den)

/-- Standard RV64GCV hardware constraint: `VLEN >= 128` (and 64-bit aligned). -/
def RvvConfig.HasValidVlen128 (cfg : RvvConfig) : Prop :=
  cfg.vlen >= 128 ∧ cfg.vlen % 64 = 0

/-- RVV 1.0 §3.4.2 legal `(VLEN, SEW, LMUL)` combination guaranteeing `VLMAX >= 1`. -/
def RvvConfig.HasLegalLmulSew (cfg : RvvConfig) : Prop :=
  cfg.sew.bits * cfg.lmul.den <= cfg.vlen * cfg.lmul.num

/-- Full architectural validity for RV64 RVV hardware with `VLEN >= 128`. -/
def RvvConfig.IsValid (cfg : RvvConfig) : Prop :=
  cfg.HasValidVlen128 ∧ cfg.HasLegalLmulSew

theorem sew_bits_pos (s : Sew) : 0 < s.bits := by
  cases s <;> decide

theorem sew_bits_le_64 (s : Sew) : s.bits <= 64 := by
  cases s <;> decide

theorem sew_bits_eq_8_mul_bytes (s : Sew) : s.bits = 8 * s.bytes := by
  cases s <;> rfl

theorem lmul_num_pos (l : Lmul) : 0 < l.num := by
  cases l <;> decide

theorem lmul_den_pos (l : Lmul) : 0 < l.den := by
  cases l <;> decide

/-- Theorem 1: Any legal `(VLEN, SEW, LMUL)` configuration yields `VLMAX > 0`. -/
theorem vlmax_pos_of_legal (cfg : RvvConfig) (hLegal : cfg.HasLegalLmulSew) :
    0 < cfg.vlmax := by
  unfold RvvConfig.vlmax RvvConfig.HasLegalLmulSew at *
  have hDenPos : 0 < cfg.sew.bits * cfg.lmul.den :=
    Nat.mul_pos (sew_bits_pos cfg.sew) (lmul_den_pos cfg.lmul)
  exact Nat.div_pos hLegal hDenPos

/-- Theorem 2: For any hardware `VLEN >= 128`, every integer LMUL (`m1..m8`) and `mf2`
    is automatically legal for every RVV `SEW` (`e8..e64`). -/
theorem legal_of_vlen128_ge_mf2 (cfg : RvvConfig) (hVlen : cfg.vlen >= 128)
    (hLmul : cfg.lmul = .mf2 ∨ cfg.lmul = .m1 ∨ cfg.lmul = .m2 ∨
             cfg.lmul = .m4 ∨ cfg.lmul = .m8) :
    cfg.HasLegalLmulSew := by
  unfold RvvConfig.HasLegalLmulSew
  have hSew : cfg.sew.bits <= 64 := sew_bits_le_64 cfg.sew
  rcases hLmul with h | h | h | h | h <;> rw [h] <;> simp [Lmul.num, Lmul.den] <;> omega

/-- Theorem 3: For any hardware `VLEN >= 128` at `LMUL = m1`, `VLMAX >= 2` for all `SEW`. -/
theorem vlmax_ge_two_of_vlen128_m1 (cfg : RvvConfig)
    (hVlen : cfg.vlen >= 128) (hM1 : cfg.lmul = .m1) :
    2 <= cfg.vlmax := by
  unfold RvvConfig.vlmax
  rw [hM1]
  simp only [Lmul.num, Lmul.den, Nat.mul_one]
  have hSewPos : 0 < cfg.sew.bits := sew_bits_pos cfg.sew
  have hSewLe : cfg.sew.bits <= 64 := sew_bits_le_64 cfg.sew
  have hGe : 2 * cfg.sew.bits <= cfg.vlen := by omega
  exact (Nat.le_div_iff_mul_le hSewPos).2 hGe

/-- Theorem 4: `VLMAX` is monotone non-decreasing in hardware `VLEN`. -/
theorem vlmax_monotone_vlen (c1 c2 : RvvConfig)
    (hVlen : c1.vlen <= c2.vlen) (hSew : c1.sew = c2.sew) (hLmul : c1.lmul = c2.lmul) :
    c1.vlmax <= c2.vlmax := by
  unfold RvvConfig.vlmax
  rw [hSew, hLmul]
  exact Nat.div_le_div_right (Nat.mul_le_mul_right c2.lmul.num hVlen)

/-! ============================================================================
    Section 2: RVV 1.0 §6.2 `vsetvli` Architectural Compliance & Progress
    ============================================================================ -/

/-- Microarchitectural `vsetvli` vector-length selection policy. -/
structure VsetvliPolicy where
  computeVl : (avl : Nat) -> (vlmax : Nat) -> Nat

/-- RVV 1.0 §6.2 architectural constraints on `vsetvli rd, rs1, vtypei`:
    1. `AVL = 0 => vl = 0`
    2. `AVL <= VLMAX => vl = AVL`
    3. `VLMAX < AVL < 2 * VLMAX => ceil(AVL / 2) <= vl <= VLMAX`
    4. `AVL >= 2 * VLMAX => vl = VLMAX` -/
def VsetvliPolicy.IsRvv10Compliant (pol : VsetvliPolicy) : Prop :=
  ∀ avl vlmax : Nat, 0 < vlmax ->
    (avl = 0 -> pol.computeVl avl vlmax = 0) ∧
    (avl <= vlmax -> pol.computeVl avl vlmax = avl) ∧
    (vlmax < avl -> avl < 2 * vlmax ->
      (avl + 1) / 2 <= pol.computeVl avl vlmax ∧ pol.computeVl avl vlmax <= vlmax) ∧
    (2 * vlmax <= avl -> pol.computeVl avl vlmax = vlmax)

/-- Canonical greedy RVV `vsetvli` policy: `vl = min(AVL, VLMAX)`. -/
def canonicalVsetvli : VsetvliPolicy where
  computeVl avl vlmax := Nat.min avl vlmax

/-- Balanced tail-splitting RVV `vsetvli` policy: splits `VLMAX < AVL < 2 * VLMAX`
    into `ceil(AVL / 2)` followed by `floor(AVL / 2)`. -/
def balancedVsetvli : VsetvliPolicy where
  computeVl avl vlmax :=
    if avl <= vlmax then avl
    else if avl < 2 * vlmax then (avl + 1) / 2
    else vlmax

/-- Theorem 5: `canonicalVsetvli` satisfies RVV 1.0 §6.2 compliance. -/
theorem canonicalVsetvli_compliant : canonicalVsetvli.IsRvv10Compliant := by
  intro avl vlmax hVlmax
  simp only [canonicalVsetvli]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0; subst h0; simp
  · intro hLe; exact Nat.min_eq_left hLe
  · intro hGt hLt
    have hEq : Nat.min avl vlmax = vlmax := Nat.min_eq_right (Nat.le_of_lt hGt)
    rw [hEq]
    constructor <;> omega
  · intro hGe
    exact Nat.min_eq_right (by omega)

/-- Theorem 6: `balancedVsetvli` satisfies RVV 1.0 §6.2 compliance. -/
theorem balancedVsetvli_compliant : balancedVsetvli.IsRvv10Compliant := by
  intro avl vlmax hVlmax
  simp only [balancedVsetvli]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0; subst h0; simp
  · intro hLe; simp [hLe]
  · intro hGt hLt
    have hNotLe : ¬ (avl <= vlmax) := by omega
    simp only [hNotLe, hLt, ↓reduceIte]
    constructor <;> omega
  · intro hGe
    have hNotLe : ¬ (avl <= vlmax) := by omega
    have hNotLt : ¬ (avl < 2 * vlmax) := by omega
    simp [hNotLe, hNotLt]

/-- Theorem 7 (Core Termination Progress `vl > 0`):
    Under ANY RVV 1.0 compliant `vsetvli` policy and ANY `VLMAX > 0`,
    whenever `AVL > 0` the hardware strictly sets `vl > 0`. -/
theorem vsetvli_vl_pos (pol : VsetvliPolicy) (hPol : pol.IsRvv10Compliant)
    {avl vlmax : Nat} (hVlmax : 0 < vlmax) (hAvl : 0 < avl) :
    0 < pol.computeVl avl vlmax := by
  obtain ⟨_, hLe, hMid, hGe⟩ := hPol avl vlmax hVlmax
  by_cases h1 : avl <= vlmax
  · rw [hLe h1]; exact hAvl
  · by_cases h2 : avl < 2 * vlmax
    · have hMidBound := (hMid (by omega) h2).1
      omega
    · rw [hGe (by omega)]; exact hVlmax

/-- Theorem 8: Under ANY compliant policy, `vl <= avl` (never overruns remaining elements). -/
theorem vsetvli_vl_le_avl (pol : VsetvliPolicy) (hPol : pol.IsRvv10Compliant)
    {avl vlmax : Nat} (hVlmax : 0 < vlmax) :
    pol.computeVl avl vlmax <= avl := by
  obtain ⟨_, hLe, hMid, hGe⟩ := hPol avl vlmax hVlmax
  by_cases h1 : avl <= vlmax
  · rw [hLe h1]; exact Nat.le_refl _
  · by_cases h2 : avl < 2 * vlmax
    · have hMidUpper := (hMid (by omega) h2).2
      omega
    · rw [hGe (by omega)]; omega

/-- Theorem 9: Under ANY compliant policy, `vl <= vlmax` (never exceeds hardware register width). -/
theorem vsetvli_vl_le_vlmax (pol : VsetvliPolicy) (hPol : pol.IsRvv10Compliant)
    {avl vlmax : Nat} (hVlmax : 0 < vlmax) :
    pol.computeVl avl vlmax <= vlmax := by
  obtain ⟨_, hLe, hMid, hGe⟩ := hPol avl vlmax hVlmax
  by_cases h1 : avl <= vlmax
  · rw [hLe h1]; exact h1
  · by_cases h2 : avl < 2 * vlmax
    · exact (hMid (by omega) h2).2
    · rw [hGe (by omega)]; exact Nat.le_refl _

/-- Theorem 10: Strict loop variant decrease `rem - vl < rem` whenever `rem > 0`. -/
theorem vsetvli_rem_strictly_decreases (pol : VsetvliPolicy) (hPol : pol.IsRvv10Compliant)
    {rem vlmax : Nat} (hVlmax : 0 < vlmax) (hRem : 0 < rem) :
    rem - pol.computeVl rem vlmax < rem := by
  have hPos : 0 < pol.computeVl rem vlmax := vsetvli_vl_pos pol hPol hVlmax hRem
  omega

/-- Theorem 11: Hardware-level `vl > 0` progress for ANY valid RV64 RVV config (`VLEN >= 128`). -/
theorem vsetvli_vl_pos_any_vlen128 (cfg : RvvConfig) (hCfg : cfg.IsValid)
    (pol : VsetvliPolicy) (hPol : pol.IsRvv10Compliant) {avl : Nat} (hAvl : 0 < avl) :
    0 < pol.computeVl avl cfg.vlmax :=
  vsetvli_vl_pos pol hPol (vlmax_pos_of_legal cfg hCfg.2) hAvl

/-! ============================================================================
    Section 3: Strip-Mine Loop Termination & Exact `0..N-1` Index Coverage
    ============================================================================ -/

/-- Well-founded, structurally terminating RVV `vsetvli` strip-mine trace generator.
    Returns the ordered list of `(offset, vl)` strips executed by:
      `while (rem > 0) { vl = vsetvli(rem, vlmax); body(offset, vl); offset += vl; rem -= vl; }`
    Termination is machine-checked directly by `vsetvli_rem_strictly_decreases`. -/
def stripMineTrace (pol : VsetvliPolicy) (hPol : pol.IsRvv10Compliant)
    (vlmax : Nat) (hVlmax : 0 < vlmax) (start rem : Nat) : List (Nat × Nat) :=
  if _hRem : rem = 0 then
    []
  else
    let vl := pol.computeVl rem vlmax
    (start, vl) :: stripMineTrace pol hPol vlmax hVlmax (start + vl) (rem - vl)
termination_by rem
decreasing_by
  exact vsetvli_rem_strictly_decreases pol hPol hVlmax (Nat.pos_of_ne_zero _hRem)

/-- Executable fuel-bounded mirror of `stripMineTrace` (free of proof terms so
    `rfl` / `decide` reduce directly in the kernel). -/
def stripMineTraceFuel (pol : VsetvliPolicy) (vlmax start rem : Nat) : Nat -> List (Nat × Nat)
  | 0 => []
  | fuel + 1 =>
    if rem = 0 then
      []
    else
      let vl := pol.computeVl rem vlmax
      (start, vl) :: stripMineTraceFuel pol vlmax (start + vl) (rem - vl) fuel

/-- Flatten a list of `(offset, vl)` strips into the exact sequence of element indices
    processed across all strips in execution order. -/
def coveredIndices (chunks : List (Nat × Nat)) : List Nat :=
  chunks.flatMap (fun p => (List.range p.2).map (fun k => p.1 + k))

/-- Helper: `List.range (a + b)` decomposes into `0..a-1` followed by `a..a+b-1`. -/
theorem range_add_split (a b : Nat) :
    List.range (a + b) = List.range a ++ (List.range b).map (fun k => a + k) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, List.range_succ, List.range_succ, List.map_append, List.map_singleton]
    rw [ih, List.append_assoc]

/-- Helper: Shifted range splits cleanly at any `vl <= rem`. -/
theorem shifted_range_split (start vl rem : Nat) (hLe : vl <= rem) :
    (List.range rem).map (fun k => start + k) =
      (List.range vl).map (fun k => start + k) ++
      (List.range (rem - vl)).map (fun k => (start + vl) + k) := by
  have hRange : List.range rem = List.range (vl + (rem - vl)) :=
    congrArg List.range (Nat.add_sub_of_le hLe).symm
  rw [hRange, range_add_split, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply]
  omega

/-- Theorem 12: Every strip `(off, vl)` in `stripMineTrace` satisfies `0 < vl <= vlmax`. -/
theorem stripMine_chunks_valid_vl (pol : VsetvliPolicy) (hPol : pol.IsRvv10Compliant)
    (vlmax : Nat) (hVlmax : 0 < vlmax) (start rem : Nat) :
    ∀ p ∈ stripMineTrace pol hPol vlmax hVlmax start rem, 0 < p.2 ∧ p.2 <= vlmax := by
  unfold stripMineTrace
  split
  · intro p hp; simp at hp
  · rename_i hRem
    have hPos : 0 < rem := Nat.pos_of_ne_zero hRem
    have hVlPos : 0 < pol.computeVl rem vlmax := vsetvli_vl_pos pol hPol hVlmax hPos
    have hVlLeMax : pol.computeVl rem vlmax <= vlmax := vsetvli_vl_le_vlmax pol hPol hVlmax
    have hDec : rem - pol.computeVl rem vlmax < rem :=
      vsetvli_rem_strictly_decreases pol hPol hVlmax hPos
    have ih := stripMine_chunks_valid_vl pol hPol vlmax hVlmax
      (start + pol.computeVl rem vlmax) (rem - pol.computeVl rem vlmax)
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hTail
    · exact ⟨hVlPos, hVlLeMax⟩
    · exact ih p hTail
termination_by rem

/-- Theorem 13: Sum of `vl` across all strips equals the total element count `rem`. -/
theorem stripMine_sum_vl_eq_rem (pol : VsetvliPolicy) (hPol : pol.IsRvv10Compliant)
    (vlmax : Nat) (hVlmax : 0 < vlmax) (start rem : Nat) :
    ((stripMineTrace pol hPol vlmax hVlmax start rem).map Prod.snd).sum = rem := by
  unfold stripMineTrace
  split
  · rename_i h0; subst h0; simp
  · rename_i hRem
    have hPos : 0 < rem := Nat.pos_of_ne_zero hRem
    have hVlLe : pol.computeVl rem vlmax <= rem := vsetvli_vl_le_avl pol hPol hVlmax
    have hDec : rem - pol.computeVl rem vlmax < rem :=
      vsetvli_rem_strictly_decreases pol hPol hVlmax hPos
    have ih := stripMine_sum_vl_eq_rem pol hPol vlmax hVlmax
      (start + pol.computeVl rem vlmax) (rem - pol.computeVl rem vlmax)
    simp only [List.map_cons, List.sum_cons, ih]
    omega
termination_by rem

/-- Theorem 14: Exact shifted index coverage: `coveredIndices` produces `[start .. start + rem - 1]`
    in strictly ascending order with zero gaps and zero duplicates. -/
theorem stripMine_coveredIndices_eq_shifted_range (pol : VsetvliPolicy)
    (hPol : pol.IsRvv10Compliant) (vlmax : Nat) (hVlmax : 0 < vlmax) (start rem : Nat) :
    coveredIndices (stripMineTrace pol hPol vlmax hVlmax start rem) =
      (List.range rem).map (fun k => start + k) := by
  unfold stripMineTrace
  split
  · rename_i h0; subst h0; simp [coveredIndices]
  · rename_i hRem
    have hPos : 0 < rem := Nat.pos_of_ne_zero hRem
    have hVlLe : pol.computeVl rem vlmax <= rem := vsetvli_vl_le_avl pol hPol hVlmax
    have hDec : rem - pol.computeVl rem vlmax < rem :=
      vsetvli_rem_strictly_decreases pol hPol hVlmax hPos
    have ih := stripMine_coveredIndices_eq_shifted_range pol hPol vlmax hVlmax
      (start + pol.computeVl rem vlmax) (rem - pol.computeVl rem vlmax)
    simp only [coveredIndices, List.flatMap_cons] at ih ⊢
    rw [ih, ← shifted_range_split start (pol.computeVl rem vlmax) rem hVlLe]
termination_by rem

/-- Theorem 15 (Full Index Coverage `0..N-1`):
    Starting at offset `0` with `N` elements, `coveredIndices` is identically `List.range N`. -/
theorem stripMine_full_coverage_0_to_N (pol : VsetvliPolicy) (hPol : pol.IsRvv10Compliant)
    (vlmax : Nat) (hVlmax : 0 < vlmax) (N : Nat) :
    coveredIndices (stripMineTrace pol hPol vlmax hVlmax 0 N) = List.range N := by
  rw [stripMine_coveredIndices_eq_shifted_range]
  simp

/-- Theorem 16: Membership characterization `i ∈ coveredIndices ↔ i < N`. -/
theorem stripMine_index_mem_iff (pol : VsetvliPolicy) (hPol : pol.IsRvv10Compliant)
    (vlmax : Nat) (hVlmax : 0 < vlmax) (N i : Nat) :
    i ∈ coveredIndices (stripMineTrace pol hPol vlmax hVlmax 0 N) ↔ i < N := by
  rw [stripMine_full_coverage_0_to_N, List.mem_range]

/-- Theorem 17: Termination iteration bound: strip-mine loop terminates in at most `rem` iterations. -/
theorem stripMine_length_le_rem (pol : VsetvliPolicy) (hPol : pol.IsRvv10Compliant)
    (vlmax : Nat) (hVlmax : 0 < vlmax) (start rem : Nat) :
    (stripMineTrace pol hPol vlmax hVlmax start rem).length <= rem := by
  unfold stripMineTrace
  split
  · simp
  · rename_i hRem
    have hPos : 0 < rem := Nat.pos_of_ne_zero hRem
    have hVlPos : 0 < pol.computeVl rem vlmax := vsetvli_vl_pos pol hPol hVlmax hPos
    have hDec : rem - pol.computeVl rem vlmax < rem :=
      vsetvli_rem_strictly_decreases pol hPol hVlmax hPos
    have ih := stripMine_length_le_rem pol hPol vlmax hVlmax
      (start + pol.computeVl rem vlmax) (rem - pol.computeVl rem vlmax)
    simp only [List.length_cons]
    omega
termination_by rem

/-- Theorem 18: Exact iteration count for `canonicalVsetvli` is `ceil(rem / vlmax)`. -/
theorem stripMine_canonical_length (vlmax : Nat) (hVlmax : 0 < vlmax) (start rem : Nat) :
    (stripMineTrace canonicalVsetvli canonicalVsetvli_compliant vlmax hVlmax start rem).length =
      (rem + vlmax - 1) / vlmax := by
  unfold stripMineTrace
  split
  · rename_i h0
    subst h0
    simp only [List.length_nil, Nat.zero_add]
    exact (Nat.div_eq_of_lt (by omega)).symm
  · rename_i hRem
    have hPos : 0 < rem := Nat.pos_of_ne_zero hRem
    have hDec : rem - canonicalVsetvli.computeVl rem vlmax < rem :=
      vsetvli_rem_strictly_decreases canonicalVsetvli canonicalVsetvli_compliant hVlmax hPos
    have ih := stripMine_canonical_length vlmax hVlmax
      (start + canonicalVsetvli.computeVl rem vlmax)
      (rem - canonicalVsetvli.computeVl rem vlmax)
    simp only [List.length_cons]
    rw [ih]
    simp only [canonicalVsetvli]
    by_cases hLe : rem <= vlmax
    · have hMin : Nat.min rem vlmax = rem := Nat.min_eq_left hLe
      rw [hMin, Nat.sub_self, Nat.zero_add]
      have hZeroDiv : (vlmax - 1) / vlmax = 0 := Nat.div_eq_of_lt (by omega)
      rw [hZeroDiv]
      have hOneDiv : (rem + vlmax - 1) / vlmax = 1 := by
        have hGe : 1 * vlmax <= rem + vlmax - 1 := by omega
        have hLt : rem + vlmax - 1 < 2 * vlmax := by omega
        have hLo : 1 <= (rem + vlmax - 1) / vlmax := (Nat.le_div_iff_mul_le hVlmax).2 hGe
        have hHi : (rem + vlmax - 1) / vlmax < 2 := (Nat.div_lt_iff_lt_mul hVlmax).2 hLt
        omega
      omega
    · have hMin : Nat.min rem vlmax = vlmax := Nat.min_eq_right (by omega)
      rw [hMin]
      have hEq : rem + vlmax - 1 = (rem - vlmax + vlmax - 1) + vlmax := by omega
      rw [hEq, Nat.add_div_right _ hVlmax]
termination_by rem

/-- Theorem 19: Executable `stripMineTraceFuel` agrees identically with `stripMineTrace`
    whenever `rem <= fuel`. -/
theorem stripMineTraceFuel_eq_trace (pol : VsetvliPolicy) (hPol : pol.IsRvv10Compliant)
    (vlmax : Nat) (hVlmax : 0 < vlmax) (start rem fuel : Nat) (hFuel : rem <= fuel) :
    stripMineTraceFuel pol vlmax start rem fuel =
      stripMineTrace pol hPol vlmax hVlmax start rem := by
  induction fuel generalizing start rem with
  | zero =>
    have h0 : rem = 0 := by omega
    subst h0
    unfold stripMineTrace
    simp [stripMineTraceFuel]
  | succ f ih =>
    unfold stripMineTrace
    by_cases h0 : rem = 0
    · subst h0; simp [stripMineTraceFuel]
    · simp only [stripMineTraceFuel, h0, ↓reduceIte]
      have hPos : 0 < rem := Nat.pos_of_ne_zero h0
      have hVlPos : 0 < pol.computeVl rem vlmax := vsetvli_vl_pos pol hPol hVlmax hPos
      congr 1
      exact ih (start + pol.computeVl rem vlmax) (rem - pol.computeVl rem vlmax) (by omega)

/-! ============================================================================
    Section 4: Bit-Exact 64-Bit Flat Memory & Vector-Length-Agnostic Agreement
    ============================================================================ -/

/-- Flat 64-bit word-addressed memory model (`UInt64` preserves exact 64-bit bit patterns,
    including `-0.0` vs `+0.0`, NaN payloads, subnormals, and two's-complement wraparound). -/
abbrev Mem := Nat -> UInt64

/-- Safe aliasing between destination `[dst, dst + N)` and source `[src, src + N)`:
    either exact in-place (`dst = src`) or completely disjoint ranges. -/
def SafeAlias (dst src N : Nat) : Prop :=
  dst = src ∨ dst + N <= src ∨ src + N <= dst

/-- Single scalar RV64 iteration at element index `idx`:
    `mem[dst + idx] := op(mem[srcA + idx], mem[srcB + idx])`. -/
def scalarStep (op : UInt64 -> UInt64 -> UInt64) (dst srcA srcB idx : Nat) (m : Mem) : Mem :=
  fun addr =>
    if addr = dst + idx then op (m (srcA + idx)) (m (srcB + idx))
    else m addr

/-- Sequential scalar RV64 loop executing indices `start, start + 1, ..., start + rem - 1`. -/
def scalarLoop (op : UInt64 -> UInt64 -> UInt64) (dst srcA srcB start : Nat) :
    Nat -> Mem -> Mem
  | 0, m => m
  | rem + 1, m =>
    let m1 := scalarStep op dst srcA srcB start m
    scalarLoop op dst srcA srcB (start + 1) rem m1

/-- Single parallel RVV vector strip step of length `vl` at offset `off`:
    Simultaneously loads lanes `0..vl-1` from `srcA + off`, `srcB + off` in `m`,
    applies `op` lane-wise, and stores lanes `0..vl-1` to `dst + off` (tail-undisturbed). -/
def rvvStripStep (op : UInt64 -> UInt64 -> UInt64) (dst srcA srcB off vl : Nat) (m : Mem) : Mem :=
  fun addr =>
    if dst + off <= addr ∧ addr < dst + off + vl then
      let k := addr - (dst + off)
      op (m (srcA + off + k)) (m (srcB + off + k))
    else
      m addr

/-- Execute a list of `(offset, vl)` strips sequentially against memory `m`. -/
def execStripChunks (op : UInt64 -> UInt64 -> UInt64) (dst srcA srcB : Nat)
    (chunks : List (Nat × Nat)) (m : Mem) : Mem :=
  chunks.foldl (fun acc p => rvvStripStep op dst srcA srcB p.1 p.2 acc) m

/-- Complete RVV `vsetvli` strip-mine loop over `[start, start + rem)`. -/
def rvvStripMineLoop (pol : VsetvliPolicy) (hPol : pol.IsRvv10Compliant)
    (vlmax : Nat) (hVlmax : 0 < vlmax)
    (op : UInt64 -> UInt64 -> UInt64) (dst srcA srcB start rem : Nat) (m : Mem) : Mem :=
  execStripChunks op dst srcA srcB (stripMineTrace pol hPol vlmax hVlmax start rem) m

/-- Theorem 20: `rvvStripStep` preserves every address outside `[dst + off, dst + off + vl)`. -/
theorem rvvStripStep_frame (op : UInt64 -> UInt64 -> UInt64) (dst srcA srcB off vl : Nat)
    (m : Mem) (addr : Nat) (hOut : addr < dst + off ∨ dst + off + vl <= addr) :
    rvvStripStep op dst srcA srcB off vl m addr = m addr := by
  unfold rvvStripStep
  have hNot : ¬ (dst + off <= addr ∧ addr < dst + off + vl) := by omega
  simp [hNot]

/-- Theorem 21: `rvvStripStep` computes `op (m (srcA + off + k)) (m (srcB + off + k))`
    at every active lane `k < vl`. -/
theorem rvvStripStep_active_lane (op : UInt64 -> UInt64 -> UInt64)
    (dst srcA srcB off vl k : Nat) (m : Mem) (hk : k < vl) :
    rvvStripStep op dst srcA srcB off vl m (dst + off + k) =
      op (m (srcA + off + k)) (m (srcB + off + k)) := by
  unfold rvvStripStep
  have hIn : dst + off <= dst + off + k ∧ dst + off + k < dst + off + vl := by omega
  simp only [hIn, and_self, ↓reduceIte]
  have hSub : dst + off + k - (dst + off) = k := by omega
  rw [hSub]

/-- Theorem 22: `scalarLoop` preserves every address outside `[dst + start, dst + start + rem)`. -/
theorem scalarLoop_frame (op : UInt64 -> UInt64 -> UInt64) (dst srcA srcB start rem : Nat)
    (m : Mem) (addr : Nat) (hOut : addr < dst + start ∨ dst + start + rem <= addr) :
    scalarLoop op dst srcA srcB start rem m addr = m addr := by
  induction rem generalizing start m with
  | zero => rfl
  | succ r ih =>
    simp only [scalarLoop]
    have hOutTail : addr < dst + (start + 1) ∨ dst + (start + 1) + r <= addr := by omega
    rw [ih (start + 1) (scalarStep op dst srcA srcB start m) hOutTail]
    unfold scalarStep
    have hNe : addr ≠ dst + start := by omega
    simp [hNe]

/-- Helper: Under `SafeAlias dst src N`, writing to `dst + idx` never overwrites
    `src + idx'` for any strictly later index `idx < idx' < N`. -/
theorem safeAlias_no_forward_clobber {dst src N idx idx' : Nat}
    (hAlias : SafeAlias dst src N) (hLt : idx < idx') (hBound : idx' < N) :
    src + idx' ≠ dst + idx := by
  rcases hAlias with rfl | hDisj1 | hDisj2 <;> omega

/-- Theorem 23: `scalarLoop` computes exact initial-memory `op (m (srcA + start + k)) (m (srcB + start + k))`
    at every active lane `k < rem` under `SafeAlias`. -/
theorem scalarLoop_active_lane (op : UInt64 -> UInt64 -> UInt64)
    (dst srcA srcB N start rem k : Nat) (m : Mem)
    (hAliasA : SafeAlias dst srcA N) (hAliasB : SafeAlias dst srcB N)
    (hBound : start + rem <= N) (hk : k < rem) :
    scalarLoop op dst srcA srcB start rem m (dst + start + k) =
      op (m (srcA + start + k)) (m (srcB + start + k)) := by
  induction rem generalizing start k m with
  | zero => omega
  | succ r ih =>
    simp only [scalarLoop]
    cases k with
    | zero =>
      have hOutTail : dst + start + 0 < dst + (start + 1) ∨
                      dst + (start + 1) + r <= dst + start + 0 := by omega
      rw [scalarLoop_frame op dst srcA srcB (start + 1) r _ _ hOutTail]
      unfold scalarStep
      simp
    | succ k' =>
      have hEqAddr : dst + start + (k' + 1) = dst + (start + 1) + k' := by omega
      rw [hEqAddr]
      rw [ih (start + 1) k' (scalarStep op dst srcA srcB start m) (by omega) (by omega)]
      have hNeA : srcA + (start + 1) + k' ≠ dst + start := by
        have h := safeAlias_no_forward_clobber hAliasA (idx := start) (idx' := start + 1 + k')
          (by omega) (by omega)
        omega
      have hNeB : srcB + (start + 1) + k' ≠ dst + start := by
        have h := safeAlias_no_forward_clobber hAliasB (idx := start) (idx' := start + 1 + k')
          (by omega) (by omega)
        omega
      unfold scalarStep
      simp only [hNeA, hNeB, ↓reduceIte]
      have hA : srcA + (start + 1) + k' = srcA + start + (k' + 1) := by omega
      have hB : srcB + (start + 1) + k' = srcB + start + (k' + 1) := by omega
      rw [hA, hB]

/-- Theorem 24 (Single-Strip Bit-Exact Equivalence):
    A single parallel `vl`-lane RVV strip step is bit-for-bit identical at EVERY memory
    address `addr` to `vl` sequential scalar RV64 iterations. -/
theorem rvvStripStep_eq_scalarLoop_vl (op : UInt64 -> UInt64 -> UInt64)
    (dst srcA srcB N off vl : Nat) (m : Mem)
    (hAliasA : SafeAlias dst srcA N) (hAliasB : SafeAlias dst srcB N)
    (hBound : off + vl <= N) (addr : Nat) :
    rvvStripStep op dst srcA srcB off vl m addr =
      scalarLoop op dst srcA srcB off vl m addr := by
  by_cases hIn : dst + off <= addr ∧ addr < dst + off + vl
  · let k := addr - (dst + off)
    have hk : k < vl := by omega
    have hAddr : addr = dst + off + k := by omega
    rw [hAddr]
    rw [rvvStripStep_active_lane op dst srcA srcB off vl k m hk]
    rw [scalarLoop_active_lane op dst srcA srcB N off vl k m hAliasA hAliasB hBound hk]
  · have hOut : addr < dst + off ∨ dst + off + vl <= addr := by omega
    rw [rvvStripStep_frame op dst srcA srcB off vl m addr hOut]
    rw [scalarLoop_frame op dst srcA srcB off vl m addr hOut]

/-- Helper: Sequential scalar loops compose additively across split subranges. -/
theorem scalarLoop_add (op : UInt64 -> UInt64 -> UInt64)
    (dst srcA srcB start a b : Nat) (m : Mem) :
    scalarLoop op dst srcA srcB start (a + b) m =
      scalarLoop op dst srcA srcB (start + a) b (scalarLoop op dst srcA srcB start a m) := by
  induction a generalizing start m with
  | zero => simp [scalarLoop]
  | succ a ih =>
    have hSucc : (a + 1) + b = (a + b) + 1 := by omega
    rw [hSucc]
    simp only [scalarLoop]
    rw [ih (start + 1) (scalarStep op dst srcA srcB start m)]
    have hStart : start + 1 + a = start + (a + 1) := by omega
    rw [hStart]

/-- Theorem 25 (Strip-Mine Loop Bit-Exact Agreement with Scalar RV64 Loop):
    For ANY hardware `VLMAX > 0`, ANY RVV 1.0 compliant `vsetvli` policy, ANY subrange
    `[start, start + rem) ⊆ [0, N)`, ANY 64-bit lane op, and ANY `SafeAlias` buffers,
    `rvvStripMineLoop` produces the exact same 64-bit value at every address `addr` as
    `scalarLoop`. -/
theorem rvvStripMineLoop_bit_exact_eq_scalarLoop_range
    (pol : VsetvliPolicy) (hPol : pol.IsRvv10Compliant)
    (vlmax : Nat) (hVlmax : 0 < vlmax)
    (op : UInt64 -> UInt64 -> UInt64) (dst srcA srcB N start rem : Nat) (m : Mem)
    (hAliasA : SafeAlias dst srcA N) (hAliasB : SafeAlias dst srcB N)
    (hBound : start + rem <= N) :
    ∀ addr : Nat,
      rvvStripMineLoop pol hPol vlmax hVlmax op dst srcA srcB start rem m addr =
        scalarLoop op dst srcA srcB start rem m addr := by
  unfold rvvStripMineLoop execStripChunks stripMineTrace
  split
  · rename_i h0
    subst h0
    intro addr
    rfl
  · rename_i hRem
    have hPos : 0 < rem := Nat.pos_of_ne_zero hRem
    let vl := pol.computeVl rem vlmax
    have hVlLe : vl <= rem := vsetvli_vl_le_avl pol hPol hVlmax
    have hDec : rem - vl < rem := vsetvli_rem_strictly_decreases pol hPol hVlmax hPos
    have hStepEq :
        rvvStripStep op dst srcA srcB start vl m =
          scalarLoop op dst srcA srcB start vl m := by
      funext addr
      exact rvvStripStep_eq_scalarLoop_vl op dst srcA srcB N start vl m hAliasA hAliasB
        (by omega) addr
    have ih := rvvStripMineLoop_bit_exact_eq_scalarLoop_range pol hPol vlmax hVlmax
      op dst srcA srcB N (start + vl) (rem - vl) (scalarLoop op dst srcA srcB start vl m)
      hAliasA hAliasB (by omega)
    intro addr
    simp only [List.foldl_cons]
    change execStripChunks op dst srcA srcB
        (stripMineTrace pol hPol vlmax hVlmax (start + vl) (rem - vl))
        (rvvStripStep op dst srcA srcB start vl m) addr =
      scalarLoop op dst srcA srcB start rem m addr
    rw [hStepEq]
    have hScalarSplit :
        scalarLoop op dst srcA srcB start rem m addr =
          scalarLoop op dst srcA srcB (start + vl) (rem - vl)
            (scalarLoop op dst srcA srcB start vl m) addr := by
      have hEq : rem = vl + (rem - vl) := (Nat.add_sub_of_le hVlLe).symm
      rw [← scalarLoop_add, ← hEq]
    rw [hScalarSplit]
    exact ih addr
termination_by rem

/-- Theorem 26 (Whole-Array `0..N-1` Bit-Exact Agreement for ANY `VLEN >= 128`):
    For ANY valid RV64 RVV hardware config (`VLEN >= 128`, legal `SEW`/`LMUL`) and ANY
    RVV 1.0 compliant `vsetvli` policy, the full strip-mine loop over `0..N-1` agrees
    bit-for-bit at every memory address with the scalar RV64 loop. -/
theorem rvvStripMineLoop_bit_exact_any_vlen128
    (cfg : RvvConfig) (hCfg : cfg.IsValid)
    (pol : VsetvliPolicy) (hPol : pol.IsRvv10Compliant)
    (op : UInt64 -> UInt64 -> UInt64) (dst srcA srcB N : Nat) (m : Mem)
    (hAliasA : SafeAlias dst srcA N) (hAliasB : SafeAlias dst srcB N) :
    ∀ addr : Nat,
      rvvStripMineLoop pol hPol cfg.vlmax (vlmax_pos_of_legal cfg hCfg.2)
        op dst srcA srcB 0 N m addr =
      scalarLoop op dst srcA srcB 0 N m addr :=
  rvvStripMineLoop_bit_exact_eq_scalarLoop_range pol hPol cfg.vlmax
    (vlmax_pos_of_legal cfg hCfg.2) op dst srcA srcB N 0 N m hAliasA hAliasB (by omega)

/-- Theorem 27 (Vector-Length-Agnostic Hardware & Policy Invariance):
    Two arbitrary RV64 RVV processors with ANY valid `VLEN1 >= 128` and `VLEN2 >= 128`
    (e.g., 128-bit, 256-bit, 512-bit, 1024-bit, ...) and ANY two compliant `vsetvli`
    policies produce bit-for-bit identical memory states across all addresses. -/
theorem rvvStripMineLoop_vla_hardware_invariance
    (cfg1 cfg2 : RvvConfig) (hCfg1 : cfg1.IsValid) (hCfg2 : cfg2.IsValid)
    (pol1 pol2 : VsetvliPolicy) (hPol1 : pol1.IsRvv10Compliant) (hPol2 : pol2.IsRvv10Compliant)
    (op : UInt64 -> UInt64 -> UInt64) (dst srcA srcB N : Nat) (m : Mem)
    (hAliasA : SafeAlias dst srcA N) (hAliasB : SafeAlias dst srcB N) :
    ∀ addr : Nat,
      rvvStripMineLoop pol1 hPol1 cfg1.vlmax (vlmax_pos_of_legal cfg1 hCfg1.2)
        op dst srcA srcB 0 N m addr =
      rvvStripMineLoop pol2 hPol2 cfg2.vlmax (vlmax_pos_of_legal cfg2 hCfg2.2)
        op dst srcA srcB 0 N m addr := by
  intro addr
  rw [rvvStripMineLoop_bit_exact_any_vlen128 cfg1 hCfg1 pol1 hPol1 op dst srcA srcB N m hAliasA hAliasB addr]
  rw [rvvStripMineLoop_bit_exact_any_vlen128 cfg2 hCfg2 pol2 hPol2 op dst srcA srcB N m hAliasA hAliasB addr]

/-- Theorem 28 (Master Soundness Theorem):
    For ANY valid RV64 RVV hardware with `VLEN >= 128`, ANY compliant `vsetvli` policy,
    and ANY element count `N`:
      (1) Every strip has `0 < vl <= VLMAX` (strict termination progress),
      (2) Total iteration count is `<= N`,
      (3) Executed strip indices cover `0..N-1` exactly (`coveredIndices = List.range N`),
      (4) Final memory is bit-for-bit identical to the scalar RV64 loop at every address. -/
theorem rvv_vsetvli_strip_mine_master_soundness
    (cfg : RvvConfig) (hCfg : cfg.IsValid)
    (pol : VsetvliPolicy) (hPol : pol.IsRvv10Compliant)
    (op : UInt64 -> UInt64 -> UInt64) (dst srcA srcB N : Nat) (m : Mem)
    (hAliasA : SafeAlias dst srcA N) (hAliasB : SafeAlias dst srcB N) :
    let hVlmax := vlmax_pos_of_legal cfg hCfg.2
    let trace := stripMineTrace pol hPol cfg.vlmax hVlmax 0 N
    (∀ p ∈ trace, 0 < p.2 ∧ p.2 <= cfg.vlmax) ∧
    (trace.length <= N) ∧
    (coveredIndices trace = List.range N) ∧
    (∀ addr : Nat,
      rvvStripMineLoop pol hPol cfg.vlmax hVlmax op dst srcA srcB 0 N m addr =
        scalarLoop op dst srcA srcB 0 N m addr) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact stripMine_chunks_valid_vl pol hPol cfg.vlmax (vlmax_pos_of_legal cfg hCfg.2) 0 N
  · exact stripMine_length_le_rem pol hPol cfg.vlmax (vlmax_pos_of_legal cfg hCfg.2) 0 N
  · exact stripMine_full_coverage_0_to_N pol hPol cfg.vlmax (vlmax_pos_of_legal cfg hCfg.2) N
  · exact rvvStripMineLoop_bit_exact_any_vlen128 cfg hCfg pol hPol op dst srcA srcB N m hAliasA hAliasB

/-! ============================================================================
    Section 5: Negative-Control Refutation Theorems (6 Concrete Buggy Variants)
    ============================================================================ -/

/-- Buggy Policy 1: returns `vl = 0` for all `avl` (causes infinite loop / zero progress). -/
def buggyZeroVlPolicy : VsetvliPolicy where
  computeVl _ _ := 0

/-- Negative Control 1: `buggyZeroVlPolicy` is NOT RVV 1.0 compliant. -/
theorem neg_ctrl_zero_vl_policy_not_compliant :
    ¬ buggyZeroVlPolicy.IsRvv10Compliant := by
  intro h
  have h1 := (h 1 2 (by decide)).2.1 (by decide)
  simp [buggyZeroVlPolicy] at h1

/-- Negative Control 2: Ignoring `vsetvli` and writing a full `VLMAX = 4` strip for `N = 3`
    corrupts out-of-bounds memory at `dst + 3` compared to the scalar loop. -/
theorem neg_ctrl_overwide_strip_corrupts_tail :
    ¬ (∀ addr : Nat,
        rvvStripStep (fun a b => a + b) 100 0 50 0 4 (fun _ => (1 : UInt64)) addr =
          scalarLoop (fun a b => a + b) 100 0 50 0 3 (fun _ => (1 : UInt64)) addr) := by
  intro h
  have h103 := h 103
  simp [rvvStripStep, scalarLoop, scalarStep] at h103

/-- Buggy Trace 3: advances pointer by `vlmax` instead of `vl` under `balancedVsetvli`. -/
def buggyStrideByVlmaxTrace (pol : VsetvliPolicy) (vlmax start rem : Nat) : Nat -> List (Nat × Nat)
  | 0 => []
  | fuel + 1 =>
    if rem = 0 then []
    else
      let vl := pol.computeVl rem vlmax
      (start, vl) :: buggyStrideByVlmaxTrace pol vlmax (start + vlmax) (rem - vl) fuel

/-- Negative Control 3: Advancing the pointer by `vlmax` instead of `vl` under `balancedVsetvli`
    (`N = 5, VLMAX = 4`, first `vl = 3`) skips index `3` and fails `0..N-1` coverage. -/
theorem neg_ctrl_wrong_stride_skips_index :
    ¬ (coveredIndices (buggyStrideByVlmaxTrace balancedVsetvli 4 0 5 5) = List.range 5) := by
  decide

/-- Negative Control 4: Illegal hardware `VLEN = 32` with `SEW = e64, LMUL = m1`
    violates `VLEN >= 128` and yields `VLMAX = 0` (making `vl > 0` impossible). -/
theorem neg_ctrl_illegal_vlen32_vlmax_zero :
    let badCfg : RvvConfig := { vlen := 32, sew := .e64, lmul := .m1 }
    ¬ (0 < badCfg.vlmax) := by
  decide

/-- Negative Control 5: Partial forward memory overlap (`dst = 1, srcA = 0, srcB = 10, N = 2`)
    violates `SafeAlias`; parallel vector load `rvvStripStep` disagrees bit-for-bit with
    loop-carried `scalarLoop` at address `2`. -/
theorem neg_ctrl_forward_overlap_breaks_equivalence :
    let m0 : Mem := fun addr => if addr = 0 then (10 : UInt64) else if addr = 10 then (1 : UInt64) else if addr = 11 then (1 : UInt64) else (0 : UInt64)
    ¬ (∀ addr : Nat,
        rvvStripStep (fun a b => a + b) 1 0 10 0 2 m0 addr =
          scalarLoop (fun a b => a + b) 1 0 10 0 2 m0 addr) := by
  intro m0 h
  have h2 := h 2
  simp [m0, rvvStripStep, scalarLoop, scalarStep] at h2

/-- Buggy Trace 6: off-by-one loop exit condition (`rem <= 1` instead of `rem = 0`). -/
def buggyOffByOneTrace (pol : VsetvliPolicy) (vlmax start rem : Nat) : Nat -> List (Nat × Nat)
  | 0 => []
  | fuel + 1 =>
    if rem <= 1 then []
    else
      let vl := pol.computeVl rem vlmax
      (start, vl) :: buggyOffByOneTrace pol vlmax (start + vl) (rem - vl) fuel

/-- Negative Control 6: Off-by-one exit (`rem <= 1`) drops the final tail element when `N = 5, VLMAX = 2`. -/
theorem neg_ctrl_off_by_one_drops_tail :
    ¬ (coveredIndices (buggyOffByOneTrace canonicalVsetvli 2 0 5 5) = List.range 5) := by
  decide

/-! ============================================================================
    Section 6: Executable `rfl` / `decide` Witnesses (VLEN = 128, 256, 512)
    ============================================================================ -/

/-- Read `N` consecutive 64-bit words starting at `base` from `Mem` into a `List UInt64`. -/
def readSlice (m : Mem) (base N : Nat) : List UInt64 :=
  (List.range N).map (fun k => m (base + k))

/-- Executable strip-mine runner backed by `stripMineTraceFuel` (fuel = `N`). -/
def execRvvStripMineFuel (pol : VsetvliPolicy) (cfg : RvvConfig)
    (op : UInt64 -> UInt64 -> UInt64) (dst srcA srcB N : Nat) (m : Mem) : Mem :=
  execStripChunks op dst srcA srcB (stripMineTraceFuel pol cfg.vlmax 0 N N) m

/-- Test memory with IEEE-754 edge-case bit patterns (`+0.0`, `-0.0`, `qNaN`, `AllOnes`, etc.). -/
def sampleEdgeMem : Mem := fun addr =>
  match addr with
  | 0  => 0x0000000000000000 -- +0.0
  | 1  => 0x8000000000000000 -- -0.0
  | 2  => 0x7FF8000000000001 -- qNaN payload 1
  | 3  => 0xFFFFFFFFFFFFFFFF -- all-ones / -1
  | 4  => 0x3FF0000000000000 -- 1.0
  | 5  => 0xBFF0000000000000 -- -1.0
  | 6  => 0x0000000000000001 -- smallest subnormal
  | 7  => 0x7FEFFFFFFFFFFFFF -- max normal
  | 8  => 0x0123456789ABCDEF
  | 9  => 0xFEDCBA9876543210
  | 10 => 0xDEADBEEFCAFEBABE
  | 20 => 0x0000000000000001
  | 21 => 0x0000000000000002
  | 22 => 0x0000000000000003
  | 23 => 0x0000000000000004
  | 24 => 0x0000000000000005
  | 25 => 0x0000000000000006
  | 26 => 0x0000000000000007
  | 27 => 0x0000000000000008
  | 28 => 0x0000000000000009
  | 29 => 0x000000000000000A
  | 30 => 0x000000000000000B
  | _  => 0x0000000000000000

/-- Witness 1 (`decide`): `VLEN = 128`, `e64`, `m1` (`VLMAX = 2`), `N = 7`, canonical `vsetvli`
    produces exact strip schedule `[(0,2),(2,2),(4,2),(6,1)]` and full `0..6` coverage. -/
theorem witness_vlen128_e64_m1_n7_trace :
    let cfg : RvvConfig := { vlen := 128, sew := .e64, lmul := .m1 }
    stripMineTraceFuel canonicalVsetvli cfg.vlmax 0 7 7 = [(0, 2), (2, 2), (4, 2), (6, 1)] ∧
    coveredIndices (stripMineTraceFuel canonicalVsetvli cfg.vlmax 0 7 7) = List.range 7 := by
  decide

/-- Witness 2 (`decide`): `VLEN = 256`, `e64`, `m1` (`VLMAX = 4`), `N = 6`, balanced `vsetvli`
    splits evenly into `[(0,3),(3,3)]` and matches scalar bit-for-bit. -/
theorem witness_vlen256_e64_m1_n6_balanced :
    let cfg : RvvConfig := { vlen := 256, sew := .e64, lmul := .m1 }
    stripMineTraceFuel balancedVsetvli cfg.vlmax 0 6 6 = [(0, 3), (3, 3)] ∧
    readSlice (execRvvStripMineFuel balancedVsetvli cfg (· ^^^ ·) 40 0 20 6 sampleEdgeMem) 40 6 =
      readSlice (scalarLoop (· ^^^ ·) 40 0 20 0 6 sampleEdgeMem) 40 6 := by
  decide

/-- Witness 3 (`rfl`): Cross-hardware VLA bit-exact parity between `VLEN = 128` (`VLMAX = 2`)
    and `VLEN = 512` (`VLMAX = 8`) on `N = 11` edge-case 64-bit patterns. -/
theorem witness_vlen128_vs_vlen512_n11_parity :
    let cfg128 : RvvConfig := { vlen := 128, sew := .e64, lmul := .m1 }
    let cfg512 : RvvConfig := { vlen := 512, sew := .e64, lmul := .m1 }
    readSlice (execRvvStripMineFuel canonicalVsetvli cfg128 (· + ·) 40 0 20 11 sampleEdgeMem) 40 11 =
      readSlice (execRvvStripMineFuel balancedVsetvli cfg512 (· + ·) 40 0 20 11 sampleEdgeMem) 40 11 := by
  rfl

/-- Witness 4 (`decide`): `VLEN = 128`, `e32`, `m2` (`VLMAX = 8`), `N = 13` executes in 2 strips
    and covers `0..12` exactly. -/
theorem witness_vlen128_e32_m2_n13_coverage :
    let cfg : RvvConfig := { vlen := 128, sew := .e32, lmul := .m2 }
    cfg.vlmax = 8 ∧
    (stripMineTraceFuel canonicalVsetvli cfg.vlmax 0 13 13).length = 2 ∧
    coveredIndices (stripMineTraceFuel canonicalVsetvli cfg.vlmax 0 13 13) = List.range 13 := by
  decide

/-- Witness 5 (`decide`): `VLEN = 128`, `e64`, `m4` (`VLMAX = 8`), `N = 5` completes in a single
    tail-predicated strip `[(0, 5)]` with bit-exact agreement. -/
theorem witness_vlen128_e64_m4_n5_single_strip :
    let cfg : RvvConfig := { vlen := 128, sew := .e64, lmul := .m4 }
    stripMineTraceFuel canonicalVsetvli cfg.vlmax 0 5 5 = [(0, 5)] ∧
    readSlice (execRvvStripMineFuel canonicalVsetvli cfg (· &&& ·) 40 0 20 5 sampleEdgeMem) 40 5 =
      readSlice (scalarLoop (· &&& ·) 40 0 20 0 5 sampleEdgeMem) 40 5 := by
  decide

/-- Witness 6 (`rfl`): In-place aliasing (`dst = srcA = 0`) at `VLEN = 256`, `N = 9`
    agrees bit-for-bit with the scalar RV64 loop. -/
theorem witness_inplace_aliasing_vlen256_n9 :
    let cfg : RvvConfig := { vlen := 256, sew := .e64, lmul := .m1 }
    readSlice (execRvvStripMineFuel canonicalVsetvli cfg (· ^^^ ·) 0 0 20 9 sampleEdgeMem) 0 9 =
      readSlice (scalarLoop (· ^^^ ·) 0 0 20 0 9 sampleEdgeMem) 0 9 := by
  rfl

end ZedVerify.Riscv64RvvStripMineVsetvliSound

/-! ============================================================================
    Section 7: Zero-Trust Kernel Axiom Audits
    ============================================================================ -/

/-- info: 'ZedVerify.Riscv64RvvStripMineVsetvliSound.vsetvli_vl_pos_any_vlen128' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Riscv64RvvStripMineVsetvliSound.vsetvli_vl_pos_any_vlen128

/-- info: 'ZedVerify.Riscv64RvvStripMineVsetvliSound.stripMine_full_coverage_0_to_N' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Riscv64RvvStripMineVsetvliSound.stripMine_full_coverage_0_to_N

/-- info: 'ZedVerify.Riscv64RvvStripMineVsetvliSound.rvvStripMineLoop_bit_exact_any_vlen128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Riscv64RvvStripMineVsetvliSound.rvvStripMineLoop_bit_exact_any_vlen128

/-- info: 'ZedVerify.Riscv64RvvStripMineVsetvliSound.rvvStripMineLoop_vla_hardware_invariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Riscv64RvvStripMineVsetvliSound.rvvStripMineLoop_vla_hardware_invariance

/-- info: 'ZedVerify.Riscv64RvvStripMineVsetvliSound.rvv_vsetvli_strip_mine_master_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.Riscv64RvvStripMineVsetvliSound.rvv_vsetvli_strip_mine_master_soundness

/-- info: 'ZedVerify.Riscv64RvvStripMineVsetvliSound.witness_vlen128_vs_vlen512_n11_parity' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.Riscv64RvvStripMineVsetvliSound.witness_vlen128_vs_vlen512_n11_parity
