/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  CODEX_AUDIT B12 — GPU Full Effective-Address Alignment Propagation &
  PTX Byte-Addressing vs. SPIR-V Element-Shift (`>> 3`) Parity

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CodexB12GpuEffectiveAddrAlignSound.lean
  Mirrors:
    - `zed/backend/gpu_full/zir_to_gpu_align.zed`
      (`align_mask_bin`, `align_init_masks`, `align_step_op`,
       `step_phi_edges`, `ptr_edges_ok`, `zir_propagate_ptrs_and_align`,
       `align_access_is_8b`)
    - `zed/backend/gpu_full/zir_to_gpu_helpers.zed`
      (`check_mem_and_types`, `zir_gpu_analyze`)
    - `zed/backend/gpu_full/zir_to_ptx_lower.zed`
      (`ptx_mem_op`, `ptx_emit_param`, `ptx_emit_inst`)
    - `zed/backend/gpu_full/zir_spv_emit_meta.zed`
      (`spv_emit_zir_mem_w`, `spv_emit_scalar_mem_w` with `OpShiftRightLogical >> 3`)
    - `zed/backend/gpu_full/zir_to_spirv_lower.zed`
      (`spv_prealloc`, `spv_emit_inst`)
    - `zed/backend/gpu_full/tests/zir_to_gpu_b12_align_rtg_tests.zed`

  Standalone (zero imports beyond Lean 4 `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/CodexB12GpuEffectiveAddrAlignSound.lean
-/

namespace ZedVerify.CodexB12GpuEffectiveAddrAlignSound

/-! ============================================================================
    Part 1: 64-bit Words, Mod-8 Residue Projection, and Exact 8-Bit Mask Lattice
    ============================================================================ -/

/-- 64-bit GPU integer / address word (`u64` / `i64` in PTX 8.0 and SPIR-V 1.6). -/
abbrev Word64 := BitVec 64

/-- Exact mod-8 residue-set bitmask (`bit r` set iff `val mod 8 = r` is possible). -/
abbrev AlignMask := BitVec 8

/-- Mod-8 residue of a 64-bit word (`v.toNat % 8`). -/
def mod8 (v : Word64) : Fin 8 :=
  ⟨v.toNat % 8, Nat.mod_lt _ (by decide)⟩

/-- Bit-membership predicate in an 8-bit residue mask. -/
def inMask (m : AlignMask) (r : Fin 8) : Bool :=
  m.getLsbD r.val

/-- Empty residue set (`0x00`, lattice bottom for unvisited tracked ops). -/
def AlignMask.bot : AlignMask := 0#8

/-- Full residue set (`0xFF`, lattice top for unconstrained scalar values). -/
def AlignMask.top : AlignMask := 255#8

/-- Singleton `{0}` (`0x01`, statically proven `0 mod 8`). -/
def AlignMask.aligned0 : AlignMask := 1#8

/-- Singleton mask `{r}` (`1 <<< r`). -/
def AlignMask.singleton (r : Fin 8) : AlignMask :=
  (1#8) <<< r.val

/-- Exact singleton mask of a 64-bit constant word. -/
def AlignMask.ofWord64 (v : Word64) : AlignMask :=
  AlignMask.singleton (mod8 v)

/-- Lattice join (set union via bitwise OR). -/
def AlignMask.join (a b : AlignMask) : AlignMask := a ||| b

/-- Lattice partial order (`a ⊆ b` iff `a ||| b = b`). -/
def AlignMask.le (a b : AlignMask) : Prop := (a ||| b) = b

instance : LE AlignMask := ⟨AlignMask.le⟩

/-- Number of residues present in `m` (bounded by `8`, strictly increasing on strict chains). -/
def AlignMask.popcount (m : AlignMask) : Nat :=
  (List.finRange 8).countP (fun r => inMask m r)

theorem inMask_bot (r : Fin 8) : inMask AlignMask.bot r = false :=
  (by decide : ∀ x : Fin 8, inMask AlignMask.bot x = false) r

theorem inMask_top (r : Fin 8) : inMask AlignMask.top r = true :=
  (by decide : ∀ x : Fin 8, inMask AlignMask.top x = true) r

theorem inMask_aligned0 (r : Fin 8) : inMask AlignMask.aligned0 r = (r == ⟨0, by decide⟩) :=
  (by decide : ∀ x : Fin 8, inMask AlignMask.aligned0 x = (x == ⟨0, by decide⟩)) r

theorem inMask_singleton (r s : Fin 8) :
    inMask (AlignMask.singleton r) s = (r == s) := by
  have h : ∀ (a b : Fin 8), inMask (AlignMask.singleton a) b = (a == b) := by decide
  exact h r s

theorem inMask_singleton_self (r : Fin 8) :
    inMask (AlignMask.singleton r) r = true := by
  rw [inMask_singleton]
  simp

theorem inMask_join (a b : AlignMask) (r : Fin 8) :
    inMask (AlignMask.join a b) r = (inMask a r || inMask b r) := by
  simp [inMask, AlignMask.join]

theorem AlignMask.le_iff_mem (a b : AlignMask) :
    a ≤ b ↔ ∀ r : Fin 8, inMask a r = true → inMask b r = true := by
  change (a ||| b) = b ↔ ∀ r : Fin 8, inMask a r = true → inMask b r = true
  constructor
  · intro h r ha
    have hbit := congrArg (fun x => x.getLsbD r.val) h
    simp only [BitVec.getLsbD_or] at hbit
    change a.getLsbD r.val = true at ha
    change b.getLsbD r.val = true
    rw [ha] at hbit
    simpa using hbit.symm
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or]
    cases ha : a.getLsbD i with
    | false => simp
    | true =>
      have hb := h ⟨i, hi⟩ ha
      simpa [inMask] using hb.symm

theorem AlignMask.le_refl (a : AlignMask) : a ≤ a := by
  rw [AlignMask.le_iff_mem]
  intro _ h
  exact h

theorem AlignMask.le_trans {a b c : AlignMask} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  rw [AlignMask.le_iff_mem] at hab hbc ⊢
  intro r ha
  exact hbc r (hab r ha)

theorem AlignMask.le_antisymm {a b : AlignMask} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  rw [AlignMask.le_iff_mem] at hab hba
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases ha : a.getLsbD i with
  | true => exact (hab ⟨i, hi⟩ ha).symm
  | false =>
    cases hb : b.getLsbD i with
    | false => rfl
    | true =>
      have := hba ⟨i, hi⟩ hb
      simp [inMask, ha] at this

theorem AlignMask.bot_le (a : AlignMask) : AlignMask.bot ≤ a := by
  rw [AlignMask.le_iff_mem]
  intro r h
  simp [inMask_bot] at h

theorem AlignMask.le_top (a : AlignMask) : a ≤ AlignMask.top := by
  rw [AlignMask.le_iff_mem]
  intro r _
  exact inMask_top r

theorem AlignMask.le_join_left (a b : AlignMask) : a ≤ AlignMask.join a b := by
  rw [AlignMask.le_iff_mem]
  intro r ha
  simp [inMask_join, ha]

theorem AlignMask.le_join_right (a b : AlignMask) : b ≤ AlignMask.join a b := by
  rw [AlignMask.le_iff_mem]
  intro r hb
  simp [inMask_join, hb]

theorem AlignMask.join_le {a b c : AlignMask} (ha : a ≤ c) (hb : b ≤ c) :
    AlignMask.join a b ≤ c := by
  rw [AlignMask.le_iff_mem] at ha hb ⊢
  intro r h
  rw [inMask_join] at h
  cases h1 : inMask a r with
  | true => exact ha r h1
  | false =>
    simp [h1] at h
    exact hb r h

theorem AlignMask.join_mono {a a' b b' : AlignMask} (ha : a ≤ a') (hb : b ≤ b') :
    AlignMask.join a b ≤ AlignMask.join a' b' :=
  AlignMask.join_le
    (AlignMask.le_trans ha (AlignMask.le_join_left a' b'))
    (AlignMask.le_trans hb (AlignMask.le_join_right a' b'))

private theorem countP_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.countP_cons]
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hp : p a with
    | false =>
      cases hq : q a <;> simp <;> omega
    | true =>
      have hq : q a = true := h a (List.mem_cons_self ..) hp
      simp [hq]
      omega

private theorem countP_lt_of_imp_exists {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true)
    (hex : ∃ x ∈ l, p x = false ∧ q x = true) :
    l.countP p < l.countP q := by
  induction l with
  | nil =>
    rcases hex with ⟨_, hmem, _⟩
    simp at hmem
  | cons a tl ih =>
    simp only [List.countP_cons]
    have htl : ∀ x ∈ tl, p x = true → q x = true :=
      fun x hx => h x (List.mem_cons_of_mem a hx)
    rcases hex with ⟨x, hxmem, hxp, hxq⟩
    rcases List.mem_cons.mp hxmem with rfl | hxtl
    · have hle := countP_le_of_imp tl p q htl
      simp [hxp, hxq]
      omega
    · have hlt := ih htl ⟨x, hxtl, hxp, hxq⟩
      cases hp : p a with
      | false =>
        cases hq : q a <;> simp <;> omega
      | true =>
        have hq : q a = true := h a (List.mem_cons_self ..) hp
        simp [hq]
        omega

/-- Every 8-bit alignment mask has popcount at most `8`. -/
theorem AlignMask.popcount_le_8 (m : AlignMask) : m.popcount ≤ 8 := by
  unfold AlignMask.popcount
  have h := List.countP_le_length (p := fun r => inMask m r) (l := List.finRange 8)
  simpa using h

/-- Monotonicity of `AlignMask.popcount` with respect to mask inclusion. -/
theorem AlignMask.popcount_mono {a b : AlignMask} (hab : a ≤ b) :
    a.popcount ≤ b.popcount := by
  rw [AlignMask.le_iff_mem] at hab
  exact countP_le_of_imp (List.finRange 8) (inMask a) (inMask b) (fun r _ hr => hab r hr)

/-- Strict monotonicity of `AlignMask.popcount`: any strict mask growth increases popcount by ≥ 1. -/
theorem AlignMask.popcount_strict_mono {a b : AlignMask} (hab : a ≤ b) (hne : a ≠ b) :
    a.popcount < b.popcount := by
  have hmem := (AlignMask.le_iff_mem a b).mp hab
  have hex : ∃ r : Fin 8, inMask a r = false ∧ inMask b r = true :=
    Classical.byContradiction (fun hno => by
      apply hne
      apply AlignMask.le_antisymm hab
      rw [AlignMask.le_iff_mem]
      intro r hb
      cases ha : inMask a r with
      | true => rfl
      | false => exact False.elim (hno ⟨r, ha, hb⟩))
  rcases hex with ⟨r, ha, hb⟩
  exact countP_lt_of_imp_exists (List.finRange 8) (inMask a) (inMask b)
    (fun x _ hx => hmem x hx) ⟨r, List.mem_finRange r, ha, hb⟩

/-! ============================================================================
    Part 2: Exact Transfer Functions over `BitVec 64` and `Z / 8Z`
    ============================================================================ -/

/-- Binary operations tracked exactly over `Z / 8Z` in `zir_to_gpu_align.zed`. -/
inductive BinOp where
  | add
  | sub
  | mul
  | band
  | bor
  | bxor
  deriving DecidableEq, Repr

/-- Concrete 64-bit semantics of `BinOp` (identical on PTX 8.0 and SPIR-V 1.6). -/
def evalBinOp64 : BinOp → Word64 → Word64 → Word64
  | .add,  x, y => x + y
  | .sub,  x, y => x - y
  | .mul,  x, y => x * y
  | .band, x, y => x &&& y
  | .bor,  x, y => x ||| y
  | .bxor, x, y => x ^^^ y

/-- Exact `Z / 8Z` residue operation mirroring `align_mask_bin` in `zir_to_gpu_align.zed`. -/
def evalBinOpMod8 : BinOp → Fin 8 → Fin 8 → Fin 8
  | .add,  r1, r2 => ⟨(r1.val + r2.val) % 8, Nat.mod_lt _ (by decide)⟩
  | .sub,  r1, r2 => ⟨(r1.val + 8 - r2.val) % 8, Nat.mod_lt _ (by decide)⟩
  | .mul,  r1, r2 => ⟨(r1.val * r2.val) % 8, Nat.mod_lt _ (by decide)⟩
  | .band, r1, r2 => ⟨(r1.val &&& r2.val) % 8, Nat.mod_lt _ (by decide)⟩
  | .bor,  r1, r2 => ⟨(r1.val ||| r2.val) % 8, Nat.mod_lt _ (by decide)⟩
  | .bxor, r1, r2 => ⟨(r1.val ^^^ r2.val) % 8, Nat.mod_lt _ (by decide)⟩

private theorem nat_and_mod8 (a b : Nat) : (a &&& b) % 8 = (a % 8 &&& b % 8) % 8 := by
  have h1 : ∀ n, n % 8 = n &&& 7 := fun n => by
    have := Nat.and_two_pow_sub_one_eq_mod n 3
    simpa using this.symm
  rw [h1 (a &&& b), h1 a, h1 b, h1 ((a &&& 7) &&& (b &&& 7))]
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> cases (7 : Nat).testBit i <;> rfl

private theorem nat_or_mod8 (a b : Nat) : (a ||| b) % 8 = (a % 8 ||| b % 8) % 8 := by
  have h1 : ∀ n, n % 8 = n &&& 7 := fun n => by
    have := Nat.and_two_pow_sub_one_eq_mod n 3
    simpa using this.symm
  rw [h1 (a ||| b), h1 a, h1 b, h1 ((a &&& 7) ||| (b &&& 7))]
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_and, Nat.testBit_or]
  cases a.testBit i <;> cases b.testBit i <;> cases (7 : Nat).testBit i <;> rfl

private theorem nat_xor_mod8 (a b : Nat) : (a ^^^ b) % 8 = (a % 8 ^^^ b % 8) % 8 := by
  have h1 : ∀ n, n % 8 = n &&& 7 := fun n => by
    have := Nat.and_two_pow_sub_one_eq_mod n 3
    simpa using this.symm
  rw [h1 (a ^^^ b), h1 a, h1 b, h1 ((a &&& 7) ^^^ (b &&& 7))]
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases (7 : Nat).testBit i <;> rfl

/-- Fundamental 64-bit to `Z / 8Z` homomorphism: low 3 bits of `evalBinOp64` depend ONLY
    on the low 3 bits of the operands for all six tracked operations (`+`, `-`, `*`, `&`, `|`, `^`). -/
theorem evalBinOp64_mod8 (op : BinOp) (x y : Word64) :
    mod8 (evalBinOp64 op x y) = evalBinOpMod8 op (mod8 x) (mod8 y) := by
  apply Fin.ext
  cases op with
  | add =>
    simp only [mod8, evalBinOp64, evalBinOpMod8, BitVec.toNat_add]
    have hdiv : 8 ∣ (2 ^ 64 : Nat) := by decide
    rw [Nat.mod_mod_of_dvd _ hdiv]
    omega
  | sub =>
    simp only [mod8, evalBinOp64, evalBinOpMod8, BitVec.toNat_sub]
    have hdiv : 8 ∣ (2 ^ 64 : Nat) := by decide
    rw [Nat.mod_mod_of_dvd _ hdiv]
    have hx : x.toNat < 2 ^ 64 := x.isLt
    have hy : y.toNat < 2 ^ 64 := y.isLt
    omega
  | mul =>
    simp only [mod8, evalBinOp64, evalBinOpMod8, BitVec.toNat_mul]
    have hdiv : 8 ∣ (2 ^ 64 : Nat) := by decide
    rw [Nat.mod_mod_of_dvd _ hdiv, Nat.mul_mod]
  | band =>
    simp only [mod8, evalBinOp64, evalBinOpMod8, BitVec.toNat_and]
    exact nat_and_mod8 x.toNat y.toNat
  | bor =>
    simp only [mod8, evalBinOp64, evalBinOpMod8, BitVec.toNat_or]
    exact nat_or_mod8 x.toNat y.toNat
  | bxor =>
    simp only [mod8, evalBinOp64, evalBinOpMod8, BitVec.toNat_xor]
    exact nat_xor_mod8 x.toNat y.toNat

/-- Exact 8-bit residue-set transfer mirroring `align_mask_bin` in `zir_to_gpu_align.zed`. -/
def alignMaskBin (ma mb : AlignMask) (op : BinOp) : AlignMask :=
  (List.finRange 8).foldl (fun acc r1 =>
    if inMask ma r1 then
      (List.finRange 8).foldl (fun o r2 =>
        if inMask mb r2 then
          AlignMask.join o (AlignMask.singleton (evalBinOpMod8 op r1 r2))
        else o) acc
    else acc) AlignMask.bot

private theorem inMask_foldl_inner (mb : AlignMask) (op : BinOp) (r1 : Fin 8)
    (l : List (Fin 8)) (acc : AlignMask) (r : Fin 8) :
    inMask (l.foldl (fun o r2 =>
      if inMask mb r2 then AlignMask.join o (AlignMask.singleton (evalBinOpMod8 op r1 r2))
      else o) acc) r = true ↔
      inMask acc r = true ∨ ∃ r2 ∈ l, inMask mb r2 = true ∧ evalBinOpMod8 op r1 r2 = r := by
  induction l generalizing acc with
  | nil => simp
  | cons r2 tl ih =>
    simp only [List.foldl_cons]
    cases hmb : inMask mb r2 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      constructor
      · intro h
        rcases h with h | ⟨r2', hr2', hm, heq⟩
        · exact Or.inl h
        · exact Or.inr ⟨r2', List.mem_cons_of_mem _ hr2', hm, heq⟩
      · intro h
        rcases h with h | ⟨r2', hr2', hm, heq⟩
        · exact Or.inl h
        · rcases List.mem_cons.mp hr2' with rfl | htl
          · simp [hmb] at hm
          · exact Or.inr ⟨r2', htl, hm, heq⟩
    | true =>
      simp only [↓reduceIte]
      rw [ih, inMask_join, Bool.or_eq_true, inMask_singleton, beq_iff_eq]
      constructor
      · intro h
        rcases h with (hacc | heq) | ⟨r2', hr2', hm, heq⟩
        · exact Or.inl hacc
        · exact Or.inr ⟨r2, List.mem_cons_self .., hmb, heq⟩
        · exact Or.inr ⟨r2', List.mem_cons_of_mem _ hr2', hm, heq⟩
      · intro h
        rcases h with hacc | ⟨r2', hr2', hm, heq⟩
        · exact Or.inl (Or.inl hacc)
        · rcases List.mem_cons.mp hr2' with rfl | htl
          · exact Or.inl (Or.inr heq)
          · exact Or.inr ⟨r2', htl, hm, heq⟩

private theorem inMask_foldl_outer (ma mb : AlignMask) (op : BinOp)
    (l : List (Fin 8)) (acc : AlignMask) (r : Fin 8) :
    inMask (l.foldl (fun a r1 =>
      if inMask ma r1 then
        (List.finRange 8).foldl (fun o r2 =>
          if inMask mb r2 then AlignMask.join o (AlignMask.singleton (evalBinOpMod8 op r1 r2))
          else o) a
      else a) acc) r = true ↔
      inMask acc r = true ∨
        ∃ r1 ∈ l, ∃ r2 : Fin 8,
          inMask ma r1 = true ∧ inMask mb r2 = true ∧ evalBinOpMod8 op r1 r2 = r := by
  induction l generalizing acc with
  | nil => simp
  | cons r1 tl ih =>
    simp only [List.foldl_cons]
    cases hma : inMask ma r1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      constructor
      · intro h
        rcases h with h | ⟨r1', hr1', r2, hm1, hm2, heq⟩
        · exact Or.inl h
        · exact Or.inr ⟨r1', List.mem_cons_of_mem _ hr1', r2, hm1, hm2, heq⟩
      · intro h
        rcases h with h | ⟨r1', hr1', r2, hm1, hm2, heq⟩
        · exact Or.inl h
        · rcases List.mem_cons.mp hr1' with rfl | htl
          · simp [hma] at hm1
          · exact Or.inr ⟨r1', htl, r2, hm1, hm2, heq⟩
    | true =>
      simp only [↓reduceIte]
      rw [ih, inMask_foldl_inner]
      constructor
      · intro h
        rcases h with (hacc | ⟨r2, _, hm2, heq⟩) | ⟨r1', hr1', r2, hm1, hm2, heq⟩
        · exact Or.inl hacc
        · exact Or.inr ⟨r1, List.mem_cons_self .., r2, hma, hm2, heq⟩
        · exact Or.inr ⟨r1', List.mem_cons_of_mem _ hr1', r2, hm1, hm2, heq⟩
      · intro h
        rcases h with hacc | ⟨r1', hr1', r2, hm1, hm2, heq⟩
        · exact Or.inl (Or.inl hacc)
        · rcases List.mem_cons.mp hr1' with rfl | htl
          · exact Or.inl (Or.inr ⟨r2, List.mem_finRange r2, hm2, heq⟩)
          · exact Or.inr ⟨r1', htl, r2, hm1, hm2, heq⟩

/-- Exact characterization (soundness + completeness) of `alignMaskBin`:
    `r ∈ alignMaskBin ma mb op` iff `∃ r1 ∈ ma, r2 ∈ mb` with `evalBinOpMod8 op r1 r2 = r`. -/
theorem inMask_alignMaskBin_iff (ma mb : AlignMask) (op : BinOp) (r : Fin 8) :
    inMask (alignMaskBin ma mb op) r = true ↔
      ∃ r1 r2 : Fin 8,
        inMask ma r1 = true ∧ inMask mb r2 = true ∧ evalBinOpMod8 op r1 r2 = r := by
  unfold alignMaskBin
  rw [inMask_foldl_outer]
  simp [inMask_bot]

/-- Soundness of `alignMaskBin` with respect to concrete 64-bit arithmetic. -/
theorem alignMaskBin_sound {ma mb : AlignMask} {op : BinOp} {x y : Word64}
    (hx : inMask ma (mod8 x) = true) (hy : inMask mb (mod8 y) = true) :
    inMask (alignMaskBin ma mb op) (mod8 (evalBinOp64 op x y)) = true := by
  rw [evalBinOp64_mod8, inMask_alignMaskBin_iff]
  exact ⟨mod8 x, mod8 y, hx, hy, rfl⟩

/-- Monotonicity of `alignMaskBin` in both mask arguments. -/
theorem alignMaskBin_mono {ma ma' mb mb' : AlignMask} (op : BinOp)
    (ha : ma ≤ ma') (hb : mb ≤ mb') :
    alignMaskBin ma mb op ≤ alignMaskBin ma' mb' op := by
  rw [AlignMask.le_iff_mem] at ha hb ⊢
  intro r hr
  rw [inMask_alignMaskBin_iff] at hr ⊢
  rcases hr with ⟨r1, r2, h1, h2, heq⟩
  exact ⟨r1, r2, ha r1 h1, hb r2 h2, heq⟩

/-- Negation transfer mirroring `align_mask_bin(1, m0, IR[#sub])`. -/
def alignMaskNeg (m : AlignMask) : AlignMask :=
  alignMaskBin AlignMask.aligned0 m .sub

theorem alignMaskNeg_sound {m : AlignMask} {x : Word64} (hx : inMask m (mod8 x) = true) :
    inMask (alignMaskNeg m) (mod8 (-x)) = true := by
  have hneg : -x = evalBinOp64 .sub (0#64) x := by
    simp [evalBinOp64]
  rw [hneg]
  have h0 : inMask AlignMask.aligned0 (mod8 (0#64)) = true := by decide
  exact alignMaskBin_sound h0 hx

theorem alignMaskNeg_mono {m m' : AlignMask} (hm : m ≤ m') :
    alignMaskNeg m ≤ alignMaskNeg m' :=
  alignMaskBin_mono .sub (AlignMask.le_refl _) hm

/-- Constant left-shift transfer mirroring lines 56-59 of `zir_to_gpu_align.zed`.
    Note: `4#8 = singleton 2` (`1 <<< 2`) and `16#8 = singleton 4` (`1 <<< 4`). -/
def alignMaskShlConst (m0 : AlignMask) (shRaw : Nat) : AlignMask :=
  if m0 == AlignMask.bot then AlignMask.bot
  else
    let sh := shRaw % 64
    if sh == 0 then m0
    else if sh == 1 then alignMaskBin m0 (4#8) .mul
    else if sh == 2 then alignMaskBin m0 (16#8) .mul
    else AlignMask.aligned0

/-- Dynamic left-shift transfer mirroring lines 60-62 of `zir_to_gpu_align.zed`. -/
def alignMaskShlDyn (m0 : AlignMask) : AlignMask :=
  if m0 == AlignMask.bot then AlignMask.bot
  else if m0 == AlignMask.aligned0 then AlignMask.aligned0
  else
    AlignMask.join
      (AlignMask.join m0 (alignMaskBin m0 (4#8) .mul))
      (AlignMask.join (alignMaskBin m0 (16#8) .mul) AlignMask.aligned0)

/-- Concrete 64-bit left shift masked by 63 (matching PTX `and.b32 %r_sh, 63` & SPIR-V `& 63`). -/
def evalShl64 (x y : Word64) : Word64 :=
  x <<< (y.toNat % 64)

private theorem shl64_mod8_eq (x : Word64) (sh : Nat) :
    (x <<< sh).toNat % 8 = (x.toNat * (2 ^ sh)) % 8 := by
  rw [BitVec.toNat_shiftLeft]
  have hdiv : 8 ∣ (2 ^ 64 : Nat) := by decide
  rw [Nat.mod_mod_of_dvd _ hdiv, Nat.shiftLeft_eq]

private theorem two_pow_mod8_zero_of_ge3 (sh : Nat) (h : sh ≥ 3) :
    (2 ^ sh) % 8 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, sh = k + 3 := ⟨sh - 3, by omega⟩
  rw [Nat.pow_add]
  have h8 : (2 ^ 3 : Nat) = 8 := by decide
  rw [h8]
  omega

/-- Soundness of constant left-shift transfer `alignMaskShlConst`. -/
theorem alignMaskShlConst_sound {m0 : AlignMask} {x : Word64} (shRaw : Nat)
    (hx : inMask m0 (mod8 x) = true) :
    inMask (alignMaskShlConst m0 shRaw) (mod8 (x <<< (shRaw % 64))) = true := by
  have hne : m0 ≠ AlignMask.bot := by
    intro h
    rw [h, inMask_bot] at hx
    exact Bool.false_ne_true hx
  have hbeq : (m0 == AlignMask.bot) = false := beq_false_of_ne hne
  unfold alignMaskShlConst
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
  generalize shRaw % 64 = sh
  by_cases h0 : sh = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    have : x <<< 0 = x := by simp
    simpa [this] using hx
  · by_cases h1 : sh = 1
    · simp only [h1, show (1 == 0) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      have hmod : mod8 (x <<< 1) = mod8 (evalBinOp64 .mul x (2#64)) := by
        apply Fin.ext
        simp only [mod8, evalBinOp64, BitVec.toNat_mul, BitVec.toNat_ofNat]
        rw [shl64_mod8_eq x 1]
        have hdiv : 8 ∣ (2 ^ 64 : Nat) := by decide
        rw [Nat.mod_mod_of_dvd _ hdiv]
      rw [hmod]
      have h2 : inMask (4#8) (mod8 (2#64)) = true := by decide
      exact alignMaskBin_sound hx h2
    · by_cases h2 : sh = 2
      · simp only [h2, show (2 == 0) = false by decide, show (2 == 1) = false by decide,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        have hmod : mod8 (x <<< 2) = mod8 (evalBinOp64 .mul x (4#64)) := by
          apply Fin.ext
          simp only [mod8, evalBinOp64, BitVec.toNat_mul, BitVec.toNat_ofNat]
          rw [shl64_mod8_eq x 2]
          have hdiv : 8 ∣ (2 ^ 64 : Nat) := by decide
          rw [Nat.mod_mod_of_dvd _ hdiv]
        rw [hmod]
        have h4 : inMask (16#8) (mod8 (4#64)) = true := by decide
        exact alignMaskBin_sound hx h4
      · have hge3 : sh ≥ 3 := by omega
        have hb0 : (sh == 0) = false := beq_false_of_ne h0
        have hb1 : (sh == 1) = false := beq_false_of_ne h1
        have hb2 : (sh == 2) = false := beq_false_of_ne h2
        simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte]
        have hmod0 : mod8 (x <<< sh) = ⟨0, by decide⟩ := by
          apply Fin.ext
          simp only [mod8]
          rw [shl64_mod8_eq x sh, Nat.mul_mod, two_pow_mod8_zero_of_ge3 sh hge3]
          simp
        rw [hmod0]
        decide

/-- Soundness of dynamic left-shift transfer `alignMaskShlDyn` for any shift amount `y`. -/
theorem alignMaskShlDyn_sound {m0 : AlignMask} {x y : Word64}
    (hx : inMask m0 (mod8 x) = true) :
    inMask (alignMaskShlDyn m0) (mod8 (evalShl64 x y)) = true := by
  have hconst := alignMaskShlConst_sound (shRaw := y.toNat) hx
  have hle : alignMaskShlConst m0 y.toNat ≤ alignMaskShlDyn m0 := by
    unfold alignMaskShlConst alignMaskShlDyn
    by_cases hbot : m0 = AlignMask.bot
    · simp [hbot, AlignMask.le_refl]
    · have hbbot : (m0 == AlignMask.bot) = false := beq_false_of_ne hbot
      simp only [hbbot, Bool.false_eq_true, ↓reduceIte]
      by_cases ha0 : m0 = AlignMask.aligned0
      · subst ha0
        simp only [beq_self_eq_true, ↓reduceIte]
        split
        · exact AlignMask.le_refl _
        · split
          · change (alignMaskBin AlignMask.aligned0 4#8 .mul ||| AlignMask.aligned0) = AlignMask.aligned0
            decide
          · split
            · change (alignMaskBin AlignMask.aligned0 16#8 .mul ||| AlignMask.aligned0) = AlignMask.aligned0
              decide
            · exact AlignMask.le_refl _
      · have hba0 : (m0 == AlignMask.aligned0) = false := beq_false_of_ne ha0
        simp only [hba0, Bool.false_eq_true, ↓reduceIte]
        split
        · exact AlignMask.le_trans (AlignMask.le_join_left _ _) (AlignMask.le_join_left _ _)
        · split
          · exact AlignMask.le_trans (AlignMask.le_join_right _ _) (AlignMask.le_join_left _ _)
          · split
            · exact AlignMask.le_trans (AlignMask.le_join_left _ _) (AlignMask.le_join_right _ _)
            · exact AlignMask.le_trans (AlignMask.le_join_right _ _) (AlignMask.le_join_right _ _)
  exact (AlignMask.le_iff_mem _ _).mp hle _ hconst

/-- Monotonicity of `alignMaskShlConst`. -/
theorem alignMaskShlConst_mono (shRaw : Nat) {m m' : AlignMask} (hm : m ≤ m') :
    alignMaskShlConst m shRaw ≤ alignMaskShlConst m' shRaw := by
  unfold alignMaskShlConst
  by_cases hbot : m = AlignMask.bot
  · simp [hbot, AlignMask.bot_le]
  · have hbot' : m' ≠ AlignMask.bot := by
      intro h'
      subst h'
      exact hbot (AlignMask.le_antisymm hm (AlignMask.bot_le m))
    simp only [beq_false_of_ne hbot, beq_false_of_ne hbot', Bool.false_eq_true, ↓reduceIte]
    split
    · exact hm
    · split
      · exact alignMaskBin_mono .mul hm (AlignMask.le_refl _)
      · split
        · exact alignMaskBin_mono .mul hm (AlignMask.le_refl _)
        · exact AlignMask.le_refl _

/-- Monotonicity of `alignMaskShlDyn`. -/
theorem alignMaskShlDyn_mono {m m' : AlignMask} (hm : m ≤ m') :
    alignMaskShlDyn m ≤ alignMaskShlDyn m' := by
  unfold alignMaskShlDyn
  by_cases hbot : m = AlignMask.bot
  · simp [hbot, AlignMask.bot_le]
  · have hbot' : m' ≠ AlignMask.bot := by
      intro h'
      subst h'
      exact hbot (AlignMask.le_antisymm hm (AlignMask.bot_le m))
    simp only [beq_false_of_ne hbot, beq_false_of_ne hbot', Bool.false_eq_true, ↓reduceIte]
    by_cases ha0 : m = AlignMask.aligned0
    · subst ha0
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases ha0' : m' = AlignMask.aligned0
      · simp [ha0', AlignMask.le_refl]
      · simp only [beq_false_of_ne ha0', Bool.false_eq_true, ↓reduceIte]
        exact AlignMask.le_trans (AlignMask.le_join_right _ _) (AlignMask.le_join_right _ _)
    · have ha0' : m' ≠ AlignMask.aligned0 := by
        intro h'
        subst h'
        have heq : m = AlignMask.aligned0 := by
          apply AlignMask.le_antisymm hm
          rw [AlignMask.le_iff_mem]
          intro r hr
          rw [inMask_aligned0, beq_iff_eq] at hr
          subst hr
          exact Classical.byContradiction (fun h0 => by
            apply hbot
            apply BitVec.eq_of_getLsbD_eq
            intro i hi
            have hmem := (AlignMask.le_iff_mem m AlignMask.aligned0).mp hm ⟨i, hi⟩
            cases hi_m : m.getLsbD i with
            | false => exact (inMask_bot ⟨i, hi⟩).symm
            | true =>
              have h1 := hmem hi_m
              rw [inMask_aligned0, beq_iff_eq] at h1
              have : i = 0 := congrArg Fin.val h1
              subst this
              exact False.elim (h0 hi_m))
        exact ha0 heq
      simp only [beq_false_of_ne ha0, beq_false_of_ne ha0', Bool.false_eq_true, ↓reduceIte]
      exact AlignMask.join_mono
        (AlignMask.join_mono hm (alignMaskBin_mono .mul hm (AlignMask.le_refl _)))
        (AlignMask.join_mono (alignMaskBin_mono .mul hm (AlignMask.le_refl _)) (AlignMask.le_refl _))

/-- Select transfer (`m1 ||| m2`) soundness. -/
theorem alignMaskSelect_sound {m1 m2 : AlignMask} {c x y : Word64}
    (hx : inMask m1 (mod8 x) = true) (hy : inMask m2 (mod8 y) = true) :
    inMask (AlignMask.join m1 m2) (mod8 (if c != 0#64 then x else y)) = true := by
  split
  · simp [inMask_join, hx]
  · simp [inMask_join, hy]

/-! ============================================================================
    Part 3: Buffer-Pointer Provenance Lattice & Low-ZIR GPU Address IR
    ============================================================================ -/

/-- GPU global SSBO buffer identifier (`0 = p_in`, `1 = p_out`). -/
inductive BufId where
  | pIn
  | pOut
  deriving DecidableEq, Repr

/-- Buffer-pointer provenance lattice mirroring `pb : [int]` + `err` in `zir_to_gpu_align.zed`:
    - `scalar` (`-1`): non-pointer scalar / unpropagated `block_param`
    - `buf b` (`0` or `1`): derived from buffer base `b`
    - `conflict` (`err = 1`): illegal pointer arithmetic or mismatched buffer merge -/
inductive PtrProv where
  | scalar
  | buf (b : BufId)
  | conflict
  deriving DecidableEq, Repr

/-- Lattice rank of `PtrProv` (`0 < 1 < 2`). -/
def PtrProv.rank : PtrProv → Nat
  | .scalar   => 0
  | .buf _    => 1
  | .conflict => 2

/-- Partial order on `PtrProv`: `scalar < buf b < conflict`. -/
def PtrProv.le (a b : PtrProv) : Prop :=
  a = b ∨ a = .scalar ∨ b = .conflict

instance : LE PtrProv := ⟨PtrProv.le⟩

/-- Least upper bound (join) on `PtrProv`: merging distinct buffers yields `.conflict`. -/
def PtrProv.join : PtrProv → PtrProv → PtrProv
  | .scalar, p => p
  | p, .scalar => p
  | .buf b1, .buf b2 => if b1 == b2 then .buf b1 else .conflict
  | .conflict, _ => .conflict
  | _, .conflict => .conflict

theorem PtrProv.le_refl (a : PtrProv) : a ≤ a := Or.inl rfl

theorem PtrProv.le_trans {a b c : PtrProv} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  rcases hab with rfl | rfl | rfl
  · exact hbc
  · exact Or.inr (Or.inl rfl)
  · rcases hbc with rfl | h | rfl
    · exact Or.inr (Or.inr rfl)
    · cases h
    · exact Or.inr (Or.inr rfl)

theorem PtrProv.le_antisymm {a b : PtrProv} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  rcases hab with rfl | rfl | rfl
  · rfl
  · rcases hba with rfl | rfl | h
    · rfl
    · rfl
    · cases h
  · rcases hba with rfl | h | rfl
    · rfl
    · cases h
    · rfl

theorem PtrProv.le_join_left (a b : PtrProv) : a ≤ PtrProv.join a b := by
  cases a with
  | scalar => exact Or.inr (Or.inl rfl)
  | conflict =>
    cases b <;> exact Or.inr (Or.inr rfl)
  | buf b1 =>
    cases b with
    | scalar => exact Or.inl rfl
    | conflict => exact Or.inr (Or.inr rfl)
    | buf b2 =>
      dsimp [PtrProv.join]
      by_cases h : b1 = b2
      · simp [h, LE.le, PtrProv.le]
      · simp [beq_false_of_ne h, LE.le, PtrProv.le]

theorem PtrProv.le_join_right (a b : PtrProv) : b ≤ PtrProv.join a b := by
  cases b with
  | scalar => exact Or.inr (Or.inl rfl)
  | conflict =>
    cases a <;> exact Or.inr (Or.inr rfl)
  | buf b2 =>
    cases a with
    | scalar => exact Or.inl rfl
    | conflict => exact Or.inr (Or.inr rfl)
    | buf b1 =>
      dsimp [PtrProv.join]
      by_cases h : b1 = b2
      · simp [h, LE.le, PtrProv.le]
      · simp [beq_false_of_ne h, LE.le, PtrProv.le]

theorem PtrProv.join_le {a b c : PtrProv} (ha : a ≤ c) (hb : b ≤ c) :
    PtrProv.join a b ≤ c := by
  rcases ha with rfl | rfl | rfl
  · rcases hb with rfl | rfl | rfl
    · cases b with
      | scalar => exact Or.inl rfl
      | conflict => exact Or.inl rfl
      | buf b1 => simp [PtrProv.join, LE.le, PtrProv.le]
    · cases a <;> exact Or.inl rfl
    · cases b <;> exact Or.inr (Or.inr rfl)
  · simpa [PtrProv.join] using hb
  · cases b <;> exact Or.inr (Or.inr rfl)

theorem PtrProv.rank_le_2 (p : PtrProv) : p.rank ≤ 2 := by
  cases p <;> simp [PtrProv.rank]

theorem PtrProv.rank_mono {a b : PtrProv} (hab : a ≤ b) : a.rank ≤ b.rank := by
  rcases hab with rfl | rfl | rfl
  · exact Nat.le_refl _
  · exact Nat.zero_le _
  · exact PtrProv.rank_le_2 a

theorem PtrProv.rank_strict_mono {a b : PtrProv} (hab : a ≤ b) (hne : a ≠ b) :
    a.rank < b.rank := by
  rcases hab with rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · cases b with
    | scalar => exact False.elim (hne rfl)
    | buf _ => simp [PtrProv.rank]
    | conflict => simp [PtrProv.rank]
  · cases a with
    | scalar => simp [PtrProv.rank]
    | buf _ => simp [PtrProv.rank]
    | conflict => exact False.elim (hne rfl)

/-- Low-ZIR GPU instruction set relevant to pointer provenance, alignment, and memory access. -/
inductive GpuInst (n : Nat) where
  | paramBuf     (b : BufId)
  | paramScalar
  | constI64     (v : Word64)
  | blockParam
  | binOp        (op : BinOp) (u0 u1 : Fin n)
  | neg          (u0 : Fin n)
  | shlConst     (u0 : Fin n) (sh : Nat)
  | shlDyn       (u0 u1 : Fin n)
  | select       (cond u1 u2 : Fin n)
  | load         (base : Fin n) (disp : Word64)
  | store        (base val : Fin n) (disp : Word64)
  | untrackedOp
  deriving DecidableEq, Repr

/-- A Low-ZIR GPU function with `n` SSA instructions and a list of `jmp` phi edges `(dst, src)`. -/
structure GpuProg (n : Nat) where
  insts    : Fin n → GpuInst n
  phiEdges : List (Fin n × Fin n)

/-- Combined abstract state `(pb, al)` mirroring `ZirPtrAlign` in `zir_to_gpu_align.zed`. -/
structure AbsState (n : Nat) where
  pb : Fin n → PtrProv
  al : Fin n → AlignMask

/-- Componentwise partial order on `AbsState n`. -/
def AbsState.le {n : Nat} (s1 s2 : AbsState n) : Prop :=
  (∀ i : Fin n, s1.pb i ≤ s2.pb i) ∧ (∀ i : Fin n, s1.al i ≤ s2.al i)

instance {n : Nat} : LE (AbsState n) := ⟨AbsState.le⟩

/-- Total lattice height measure of `AbsState n` (bounded above by `10 * n`). -/
def AbsState.rank {n : Nat} (s : AbsState n) : Nat :=
  (List.finRange n).foldl (fun acc i => acc + (s.pb i).rank + (s.al i).popcount) 0

private theorem foldl_add_mono {α : Type} (l : List α) (f g : α → Nat) (init1 init2 : Nat)
    (hinit : init1 ≤ init2) (hfg : ∀ x ∈ l, f x ≤ g x) :
    l.foldl (fun acc x => acc + f x) init1 ≤ l.foldl (fun acc x => acc + g x) init2 := by
  induction l generalizing init1 init2 with
  | nil => exact hinit
  | cons a tl ih =>
    simp only [List.foldl_cons]
    have ha := hfg a (List.mem_cons_self ..)
    exact ih (init1 + f a) (init2 + g a) (by omega) (fun x hx => hfg x (List.mem_cons_of_mem _ hx))

private theorem foldl_add_strict {α : Type} (l : List α) (f g : α → Nat) (init : Nat)
    (hfg : ∀ x ∈ l, f x ≤ g x) (hex : ∃ x ∈ l, f x < g x) :
    l.foldl (fun acc x => acc + f x) init < l.foldl (fun acc x => acc + g x) init := by
  induction l generalizing init with
  | nil =>
    rcases hex with ⟨_, hm, _⟩
    simp at hm
  | cons a tl ih =>
    simp only [List.foldl_cons]
    have htl : ∀ x ∈ tl, f x ≤ g x := fun x hx => hfg x (List.mem_cons_of_mem _ hx)
    rcases hex with ⟨x, hxmem, hlt⟩
    rcases List.mem_cons.mp hxmem with rfl | hxtl
    · have h1 : init + f x + 1 ≤ init + g x := by omega
      have h2 := foldl_add_mono tl f g (init + f x + 1) (init + g x) h1 htl
      have hshift : ∀ (m : List α) (k : Nat),
          m.foldl (fun acc y => acc + f y) (k + 1) = m.foldl (fun acc y => acc + f y) k + 1 := by
        intro m
        induction m with
        | nil => intro k; rfl
        | cons b bs ihb =>
          intro k
          simp only [List.foldl_cons]
          have : k + 1 + f b = (k + f b) + 1 := by omega
          rw [this, ihb]
      rw [hshift tl (init + f x)] at h2
      omega
    · have hlt_tl := ih (init + f a) htl ⟨x, hxtl, hlt⟩
      have ha : init + f a ≤ init + g a := by
        have := hfg a (List.mem_cons_self ..)
        omega
      have hmono := foldl_add_mono tl g g (init + f a) (init + g a) ha (fun _ _ => Nat.le_refl _)
      omega

private theorem foldl_add_le_const {α : Type} (l : List α) (f : α → Nat) (c init : Nat)
    (hf : ∀ x ∈ l, f x ≤ c) :
    l.foldl (fun acc x => acc + f x) init ≤ init + c * l.length := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.length_cons]
    have ha := hf a (List.mem_cons_self ..)
    have htl := ih (init + f a) (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    have : c * (tl.length + 1) = c * tl.length + c := Nat.mul_succ c tl.length
    omega

/-- Global rank upper bound: `s.rank ≤ 10 * n` for every abstract state on `n` instructions. -/
theorem AbsState.rank_le {n : Nat} (s : AbsState n) : s.rank ≤ 10 * n := by
  unfold AbsState.rank
  have h := foldl_add_le_const (List.finRange n)
    (fun i => (s.pb i).rank + (s.al i).popcount) 10 0 (fun i _ => by
      have h1 := PtrProv.rank_le_2 (s.pb i)
      have h2 := AlignMask.popcount_le_8 (s.al i)
      omega)
  have hfold :
      (List.finRange n).foldl (fun acc i => acc + (s.pb i).rank + (s.al i).popcount) 0 =
      (List.finRange n).foldl (fun acc i => acc + ((s.pb i).rank + (s.al i).popcount)) 0 := by
    congr 1
    funext acc i
    omega
  rw [hfold]
  simpa using h

/-- Strict rank increase whenever `s1 ≤ s2` and `s1` and `s2` differ at some instruction. -/
theorem AbsState.rank_strict_mono {n : Nat} {s1 s2 : AbsState n}
    (hle : s1 ≤ s2) (hex : ∃ i : Fin n, s1.pb i ≠ s2.pb i ∨ s1.al i ≠ s2.al i) :
    s1.rank < s2.rank := by
  unfold AbsState.rank
  have hfold : ∀ (s : AbsState n),
      (List.finRange n).foldl (fun acc i => acc + (s.pb i).rank + (s.al i).popcount) 0 =
      (List.finRange n).foldl (fun acc i => acc + ((s.pb i).rank + (s.al i).popcount)) 0 := by
    intro s; congr 1; funext acc i; omega
  rw [hfold s1, hfold s2]
  apply foldl_add_strict (List.finRange n)
    (fun i => (s1.pb i).rank + (s1.al i).popcount)
    (fun i => (s2.pb i).rank + (s2.al i).popcount) 0
  · intro i _
    have h1 := PtrProv.rank_mono (hle.1 i)
    have h2 := AlignMask.popcount_mono (hle.2 i)
    omega
  · rcases hex with ⟨i, hne⟩
    refine ⟨i, List.mem_finRange i, ?_⟩
    rcases hne with hpb | hal
    · have h1 := PtrProv.rank_strict_mono (hle.1 i) hpb
      have h2 := AlignMask.popcount_mono (hle.2 i)
      omega
    · have h1 := PtrProv.rank_mono (hle.1 i)
      have h2 := AlignMask.popcount_strict_mono (hle.2 i) hal
      omega

/-! ============================================================================
    Part 4: Monotone Fixpoint Propagation & Constructive Convergence Bound
    ============================================================================ -/

/-- Initial abstract state mirroring `align_init_masks` + `pbuf0` in `zir_to_gpu_align.zed`. -/
def initAbsState {n : Nat} (P : GpuProg n) : AbsState n where
  pb := fun i =>
    match P.insts i with
    | .paramBuf b => .buf b
    | _           => .scalar
  al := fun i =>
    match P.insts i with
    | .paramBuf _   => AlignMask.aligned0
    | .constI64 v   => AlignMask.ofWord64 v
    | .blockParam   => AlignMask.bot
    | .binOp _ _ _  => AlignMask.bot
    | .neg _        => AlignMask.bot
    | .shlConst _ _ => AlignMask.bot
    | .shlDyn _ _   => AlignMask.bot
    | .select _ _ _ => AlignMask.bot
    | .paramScalar  => AlignMask.top
    | .load _ _     => AlignMask.top
    | .store _ _ _  => AlignMask.top
    | .untrackedOp  => AlignMask.top

/-- Single-instruction pointer-provenance transfer mirroring lines 139-151 of `zir_to_gpu_align.zed`. -/
def stepInstProv {n : Nat} (P : GpuProg n) (pb : Fin n → PtrProv) (i : Fin n) : PtrProv :=
  match P.insts i with
  | .binOp .add u0 u1 =>
    match pb u0, pb u1 with
    | .buf _, .buf _   => .conflict
    | .conflict, _     => .conflict
    | _, .conflict     => .conflict
    | .buf b, .scalar  => .buf b
    | .scalar, .buf b  => .buf b
    | .scalar, .scalar => .scalar
  | .binOp .sub u0 u1 =>
    match pb u0, pb u1 with
    | _, .buf _        => .conflict
    | .conflict, _     => .conflict
    | _, .conflict     => .conflict
    | .buf b, .scalar  => .buf b
    | .scalar, .scalar => .scalar
  | .select c u1 u2 =>
    match pb c with
    | .scalar => PtrProv.join (pb u1) (pb u2)
    | _       => .conflict
  | _ => pb i

/-- Single-instruction alignment-mask transfer mirroring `align_step_op` in `zir_to_gpu_align.zed`. -/
def stepInstAlign {n : Nat} (P : GpuProg n) (al : Fin n → AlignMask) (i : Fin n) : AlignMask :=
  match P.insts i with
  | .binOp op u0 u1 => alignMaskBin (al u0) (al u1) op
  | .neg u0         => alignMaskNeg (al u0)
  | .shlConst u0 sh => alignMaskShlConst (al u0) sh
  | .shlDyn u0 _    => alignMaskShlDyn (al u0)
  | .select _ u1 u2 => AlignMask.join (al u1) (al u2)
  | _               => al i

/-- Joins all incoming `jmp` phi edges targeting `i` for pointer provenance. -/
def phiJoinProv {n : Nat} (edges : List (Fin n × Fin n)) (pb : Fin n → PtrProv) (i : Fin n) : PtrProv :=
  edges.foldl (fun acc e => if e.1 == i then PtrProv.join acc (pb e.2) else acc) (pb i)

/-- Joins all incoming `jmp` phi edges targeting `i` for alignment masks. -/
def phiJoinAlign {n : Nat} (edges : List (Fin n × Fin n)) (al : Fin n → AlignMask) (i : Fin n) : AlignMask :=
  edges.foldl (fun acc e => if e.1 == i then AlignMask.join acc (al e.2) else acc) (al i)

/-- One complete monotone propagation pass over all instructions and phi edges. -/
def stepAbsState {n : Nat} (P : GpuProg n) (s : AbsState n) : AbsState n where
  pb := fun i => PtrProv.join (phiJoinProv P.phiEdges s.pb i) (stepInstProv P s.pb i)
  al := fun i => AlignMask.join (phiJoinAlign P.phiEdges s.al i) (stepInstAlign P s.al i)

/-- Boolean change detector mirroring `chg` in `zir_propagate_ptrs_and_align`. -/
def absStateChanged {n : Nat} (s1 s2 : AbsState n) : Bool :=
  (List.finRange n).any (fun i => s1.pb i != s2.pb i || s1.al i != s2.al i)

/-- Fuel-bounded fixpoint iteration with early exit when `chg == false`,
    matching `while p < ... && chg` in `zir_to_gpu_align.zed`. -/
def iterateStep {n : Nat} (P : GpuProg n) : Nat → AbsState n → AbsState n
  | 0, s     => s
  | k + 1, s =>
    let s' := stepAbsState P s
    if absStateChanged s s' then iterateStep P k s' else s

/-- Canonical bounded fixpoint computation (`10 * n + 1` pass cap). -/
def runPropagate {n : Nat} (P : GpuProg n) : AbsState n :=
  iterateStep P (10 * n + 1) (initAbsState P)

private theorem phiJoinProv_inflationary {n : Nat} (edges : List (Fin n × Fin n))
    (pb : Fin n → PtrProv) (i : Fin n) :
    pb i ≤ phiJoinProv edges pb i := by
  unfold phiJoinProv
  suffices ∀ (l : List (Fin n × Fin n)) (acc : PtrProv),
      acc ≤ l.foldl (fun a e => if e.1 == i then PtrProv.join a (pb e.2) else a) acc from
    this edges (pb i)
  intro l
  induction l with
  | nil => intro acc; exact PtrProv.le_refl acc
  | cons e tl ih =>
    intro acc
    simp only [List.foldl_cons]
    split
    · exact PtrProv.le_trans (PtrProv.le_join_left acc (pb e.2)) (ih _)
    · exact ih acc

private theorem phiJoinAlign_inflationary {n : Nat} (edges : List (Fin n × Fin n))
    (al : Fin n → AlignMask) (i : Fin n) :
    al i ≤ phiJoinAlign edges al i := by
  unfold phiJoinAlign
  suffices ∀ (l : List (Fin n × Fin n)) (acc : AlignMask),
      acc ≤ l.foldl (fun a e => if e.1 == i then AlignMask.join a (al e.2) else a) acc from
    this edges (al i)
  intro l
  induction l with
  | nil => intro acc; exact AlignMask.le_refl acc
  | cons e tl ih =>
    intro acc
    simp only [List.foldl_cons]
    split
    · exact AlignMask.le_trans (AlignMask.le_join_left acc (al e.2)) (ih _)
    · exact ih acc

private theorem phiJoinAlign_edge_le {n : Nat} (edges : List (Fin n × Fin n))
    (al : Fin n → AlignMask) {d s : Fin n} (he : (d, s) ∈ edges) :
    al s ≤ phiJoinAlign edges al d := by
  unfold phiJoinAlign
  suffices ∀ (l : List (Fin n × Fin n)) (acc : AlignMask),
      (d, s) ∈ l →
      al s ≤ l.foldl (fun a e => if e.1 == d then AlignMask.join a (al e.2) else a) acc from
    this edges (al d) he
  intro l
  induction l with
  | nil => intro _ hm; simp at hm
  | cons e tl ih =>
    intro acc hm
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | htl
    · simp only [beq_self_eq_true, ↓reduceIte]
      have h1 : al s ≤ AlignMask.join acc (al s) := AlignMask.le_join_right acc (al s)
      have h2 : ∀ (m : List (Fin n × Fin n)) (a : AlignMask),
          a ≤ m.foldl (fun x y => if y.1 == d then AlignMask.join x (al y.2) else x) a := by
        intro m; induction m with
        | nil => intro a; exact AlignMask.le_refl a
        | cons b bs ihb =>
          intro a; simp only [List.foldl_cons]
          split
          · exact AlignMask.le_trans (AlignMask.le_join_left a _) (ihb _)
          · exact ihb a
      exact AlignMask.le_trans h1 (h2 tl _)
    · exact ih _ htl

/-- `stepAbsState` is inflationary: every pass can only grow provenance and alignment sets. -/
theorem stepAbsState_inflationary {n : Nat} (P : GpuProg n) (s : AbsState n) :
    s ≤ stepAbsState P s := by
  constructor
  · intro i
    exact PtrProv.le_trans (phiJoinProv_inflationary P.phiEdges s.pb i) (PtrProv.le_join_left _ _)
  · intro i
    exact AlignMask.le_trans (phiJoinAlign_inflationary P.phiEdges s.al i) (AlignMask.le_join_left _ _)

/-- Predicate expressing that `s` is a fixpoint of `stepAbsState P`. -/
def IsAbsFixpoint {n : Nat} (P : GpuProg n) (s : AbsState n) : Prop :=
  (∀ i : Fin n, (stepAbsState P s).pb i = s.pb i) ∧
  (∀ i : Fin n, (stepAbsState P s).al i = s.al i)

/-- `absStateChanged s s' = true` iff `s` and `s'` differ at some instruction. -/
theorem absStateChanged_true_iff {n : Nat} (s1 s2 : AbsState n) :
    absStateChanged s1 s2 = true ↔ ∃ i : Fin n, s1.pb i ≠ s2.pb i ∨ s1.al i ≠ s2.al i := by
  unfold absStateChanged
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, _, hi⟩
    simp only [Bool.or_eq_true, bne_iff_ne] at hi
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, List.mem_finRange i, ?_⟩
    simp only [Bool.or_eq_true, bne_iff_ne]
    exact hi

/-- `absStateChanged s (stepAbsState P s) = false` implies `IsAbsFixpoint P s`. -/
theorem absStateChanged_false_implies_fixpoint {n : Nat} (P : GpuProg n) (s : AbsState n)
    (h : absStateChanged s (stepAbsState P s) = false) :
    IsAbsFixpoint P s := by
  have hno : ¬ ∃ i : Fin n, s.pb i ≠ (stepAbsState P s).pb i ∨ s.al i ≠ (stepAbsState P s).al i := by
    intro hex
    have ht := (absStateChanged_true_iff s (stepAbsState P s)).mpr hex
    rw [h] at ht
    exact Bool.false_ne_true ht
  constructor
  · intro i
    exact Classical.byContradiction (fun hne => hno ⟨i, Or.inl (Ne.symm hne)⟩)
  · intro i
    exact Classical.byContradiction (fun hne => hno ⟨i, Or.inr (Ne.symm hne)⟩)

/-- Constructive finite-lattice convergence theorem:
    starting from ANY state `s`, iterating `stepAbsState P` at most `(10 * n - s.rank)` times
    is guaranteed to reach a fixpoint. -/
theorem iterateStep_reaches_fixpoint {n : Nat} (P : GpuProg n) (k : Nat) (s : AbsState n)
    (hk : 10 * n - s.rank ≤ k) :
    IsAbsFixpoint P (iterateStep P k s) := by
  induction k generalizing s with
  | zero =>
    have hmax : s.rank = 10 * n := by
      have hle := s.rank_le
      omega
    have hinf := stepAbsState_inflationary P s
    simp only [iterateStep]
    constructor
    · intro i
      exact Classical.byContradiction (fun hne => by
        have hlt := AbsState.rank_strict_mono hinf ⟨i, Or.inl (Ne.symm hne)⟩
        have hle2 := (stepAbsState P s).rank_le
        omega)
    · intro i
      exact Classical.byContradiction (fun hne => by
        have hlt := AbsState.rank_strict_mono hinf ⟨i, Or.inr (Ne.symm hne)⟩
        have hle2 := (stepAbsState P s).rank_le
        omega)
  | succ k ih =>
    simp only [iterateStep]
    cases hchg : absStateChanged s (stepAbsState P s) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact absStateChanged_false_implies_fixpoint P s hchg
    | true =>
      simp only [↓reduceIte]
      have hex := (absStateChanged_true_iff s (stepAbsState P s)).mp hchg
      have hlt := AbsState.rank_strict_mono (stepAbsState_inflationary P s) hex
      exact ih (stepAbsState P s) (by omega)

/-- Corollary: `runPropagate P` (`10 * n + 1` pass cap) ALWAYS reaches a fixpoint. -/
theorem runPropagate_is_fixpoint {n : Nat} (P : GpuProg n) :
    IsAbsFixpoint P (runPropagate P) :=
  iterateStep_reaches_fixpoint P (10 * n + 1) (initAbsState P) (by omega)

/-- Every fixpoint reached from `initAbsState P` dominates `initAbsState P`. -/
theorem iterateStep_inflationary {n : Nat} (P : GpuProg n) (k : Nat) (s : AbsState n) :
    s ≤ iterateStep P k s := by
  induction k generalizing s with
  | zero => exact ⟨fun _ => PtrProv.le_refl _, fun _ => AlignMask.le_refl _⟩
  | succ k ih =>
    simp only [iterateStep]
    split
    · have h1 := stepAbsState_inflationary P s
      have h2 := ih (stepAbsState P s)
      exact ⟨fun i => PtrProv.le_trans (h1.1 i) (h2.1 i),
             fun i => AlignMask.le_trans (h1.2 i) (h2.2 i)⟩
    · exact ⟨fun _ => PtrProv.le_refl _, fun _ => AlignMask.le_refl _⟩

/-! ============================================================================
    Part 5: Fail-Closed Validation Gate (`ptr_edges_ok`, `check_mem_and_types`, `align_access_is_8b`)
    ============================================================================ -/

/-- Static 8-byte alignment access gate mirroring `align_access_is_8b` in `zir_to_gpu_align.zed`. -/
def alignAccessIs8b {n : Nat} (al : Fin n → AlignMask) (baseV : Fin n) (disp : Word64) : Bool :=
  alignMaskBin (al baseV) (AlignMask.ofWord64 disp) .add == AlignMask.aligned0

/-- Core gate soundness theorem: if `alignAccessIs8b al baseV disp = true`, then EVERY concrete
    offset `off` permitted by `al baseV` satisfies `mod8 (off + disp) = 0`. -/
theorem alignAccessIs8b_implies_mod8_zero {n : Nat} {al : Fin n → AlignMask} {baseV : Fin n}
    {disp off : Word64}
    (hgate : alignAccessIs8b al baseV disp = true)
    (hoff : inMask (al baseV) (mod8 off) = true) :
    mod8 (off + disp) = ⟨0, by decide⟩ := by
  unfold alignAccessIs8b at hgate
  rw [beq_iff_eq] at hgate
  have hdisp : inMask (AlignMask.ofWord64 disp) (mod8 disp) = true :=
    inMask_singleton_self (mod8 disp)
  have hsum : inMask (alignMaskBin (al baseV) (AlignMask.ofWord64 disp) .add)
      (mod8 (evalBinOp64 .add off disp)) = true :=
    alignMaskBin_sound hoff hdisp
  rw [hgate, inMask_aligned0, beq_iff_eq] at hsum
  exact hsum

/-- Post-fixpoint buffer-provenance edge agreement mirroring `ptr_edges_ok` in `zir_to_gpu_align.zed`. -/
def ptrEdgesOk {n : Nat} (P : GpuProg n) (pb : Fin n → PtrProv) : Prop :=
  (∀ i : Fin n, pb i ≠ .conflict) ∧
  (∀ i c u1 u2, P.insts i = .select c u1 u2 → pb c = .scalar ∧ pb u1 = pb u2) ∧
  (∀ d s, (d, s) ∈ P.phiEdges → pb d = pb s)

/-- Full fail-closed GPU validation predicate mirroring `zir_propagate_ptrs_and_align` +
    `check_mem_and_types` in `zir_to_gpu_helpers.zed`. -/
def gpuAlignValid {n : Nat} (P : GpuProg n) (st : AbsState n) : Prop :=
  initAbsState P ≤ st ∧
  IsAbsFixpoint P st ∧
  ptrEdgesOk P st.pb ∧
  (∀ d s, (d, s) ∈ P.phiEdges → P.insts d = .blockParam) ∧
  (∀ i op u0 u1, P.insts i = .binOp op u0 u1 →
    match op with
    | .add => ¬ (∃ b0 b1, st.pb u0 = .buf b0 ∧ st.pb u1 = .buf b1)
    | .sub => st.pb u1 = .scalar
    | _    => st.pb u0 = .scalar ∧ st.pb u1 = .scalar ∧ st.pb i = .scalar) ∧
  (∀ i u0, P.insts i = .neg u0 → st.pb u0 = .scalar ∧ st.pb i = .scalar) ∧
  (∀ i u0 sh, P.insts i = .shlConst u0 sh → st.pb u0 = .scalar ∧ st.pb i = .scalar) ∧
  (∀ i u0 u1, P.insts i = .shlDyn u0 u1 → st.pb u0 = .scalar ∧ st.pb u1 = .scalar ∧ st.pb i = .scalar) ∧
  (∀ i v, P.insts i = .constI64 v → st.pb i = .scalar) ∧
  (∀ i base disp, P.insts i = .load base disp →
    (∃ b, st.pb base = .buf b) ∧ alignAccessIs8b st.al base disp = true) ∧
  (∀ i base val disp, P.insts i = .store base val disp →
    (∃ b, st.pb base = .buf b) ∧ st.pb val = .scalar ∧ alignAccessIs8b st.al base disp = true)

/-- Executable fail-closed error classification mirroring `ZirGpuError` (`#invalidBufferBase` vs `#unalignedAccess`). -/
inductive GpuAlignResult (n : Nat) where
  | ok (st : AbsState n)
  | invalidBufferBase
  | unalignedAccess

/-- Executable verifier returning `.ok st`, `.invalidBufferBase`, or `.unalignedAccess` fail-closed. -/
def verifyGpuAlign {n : Nat} (P : GpuProg n) : GpuAlignResult n :=
  let st := runPropagate P
  let noConflict := (List.finRange n).all (fun i => st.pb i != .conflict)
  let phiOk := P.phiEdges.all (fun e =>
    st.pb e.1 == st.pb e.2 &&
    match P.insts e.1 with
    | .blockParam => true
    | _           => false)
  let instsProvOk := (List.finRange n).all (fun i =>
    match P.insts i with
    | .select c u1 u2 => st.pb c == .scalar && st.pb u1 == st.pb u2
    | .binOp .add u0 u1 =>
      match st.pb u0, st.pb u1 with
      | .buf _, .buf _ => false
      | _, _ => true
    | .binOp .sub _ u1 => st.pb u1 == .scalar
    | .binOp _ u0 u1 => st.pb u0 == .scalar && st.pb u1 == .scalar && st.pb i == .scalar
    | .neg u0 => st.pb u0 == .scalar && st.pb i == .scalar
    | .shlConst u0 _ => st.pb u0 == .scalar && st.pb i == .scalar
    | .shlDyn u0 u1 => st.pb u0 == .scalar && st.pb u1 == .scalar && st.pb i == .scalar
    | .constI64 _ => st.pb i == .scalar
    | .load base _ =>
      match st.pb base with
      | .buf _ => true
      | _ => false
    | .store base val _ =>
      match st.pb base with
      | .buf _ => st.pb val == .scalar
      | _ => false
    | _ => true)
  if !(noConflict && phiOk && instsProvOk) then .invalidBufferBase
  else
    let memAlignOk := (List.finRange n).all (fun i =>
      match P.insts i with
      | .load base disp    => alignAccessIs8b st.al base disp
      | .store base _ disp => alignAccessIs8b st.al base disp
      | _                  => true)
    if !memAlignOk then .unalignedAccess
    else .ok st

private theorem bool_eq_true_of_not_eq_true_false {b : Bool} (h : (!b) ≠ true) : b = true := by
  cases b
  · exact False.elim (h rfl)
  · rfl

/-- Soundness of the executable verifier: `verifyGpuAlign P = .ok st` implies `gpuAlignValid P st`. -/
theorem verifyGpuAlign_ok_implies_valid {n : Nat} (P : GpuProg n) (st : AbsState n)
    (hok : verifyGpuAlign P = .ok st) :
    gpuAlignValid P st := by
  unfold verifyGpuAlign at hok
  dsimp only at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · injection hok with hst
      subst hst
      rename_i hprov_neg hmem_neg
      have hprov := bool_eq_true_of_not_eq_true_false hprov_neg
      have hmem := bool_eq_true_of_not_eq_true_false hmem_neg
      simp only [Bool.and_eq_true, List.all_eq_true] at hprov hmem
      rcases hprov with ⟨⟨hnoConf, hphi⟩, hinsts⟩
      refine ⟨iterateStep_inflationary P (10 * n + 1) (initAbsState P),
              runPropagate_is_fixpoint P,
              ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        have h := hnoConf i (List.mem_finRange i)
        simpa [bne_iff_ne] using h
      · intro i c u1 u2 hi
        have h := hinsts i (List.mem_finRange i)
        rw [hi] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact h
      · intro d s hds
        have h := hphi (d, s) hds
        simp only [beq_iff_eq] at h
        exact h.1
      · intro d s hds
        have h := hphi (d, s) hds
        cases hd : P.insts d <;> simp [hd] at h
        rfl
      · intro i op u0 u1 hi
        have h := hinsts i (List.mem_finRange i)
        rw [hi] at h
        cases op with
        | add =>
          rintro ⟨b0, b1, h0, h1⟩
          simp [h0, h1] at h
        | sub => simpa [beq_iff_eq] using h
        | mul =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact ⟨h.1.1, h.1.2, h.2⟩
        | band =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact ⟨h.1.1, h.1.2, h.2⟩
        | bor =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact ⟨h.1.1, h.1.2, h.2⟩
        | bxor =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact ⟨h.1.1, h.1.2, h.2⟩
      · intro i u0 hi
        have h := hinsts i (List.mem_finRange i)
        rw [hi] at h
        simpa [Bool.and_eq_true, beq_iff_eq] using h
      · intro i u0 sh hi
        have h := hinsts i (List.mem_finRange i)
        rw [hi] at h
        simpa [Bool.and_eq_true, beq_iff_eq] using h
      · intro i u0 u1 hi
        have h := hinsts i (List.mem_finRange i)
        rw [hi] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨h.1.1, h.1.2, h.2⟩
      · intro i v hi
        have h := hinsts i (List.mem_finRange i)
        rw [hi] at h
        simpa [beq_iff_eq] using h
      · intro i base disp hi
        have h1 := hinsts i (List.mem_finRange i)
        have h2 := hmem i (List.mem_finRange i)
        rw [hi] at h1 h2
        constructor
        · cases hb : (runPropagate P).pb base with
          | buf b => exact ⟨b, rfl⟩
          | scalar => simp [hb] at h1
          | conflict => simp [hb] at h1
        · exact h2
      · intro i base val disp hi
        have h1 := hinsts i (List.mem_finRange i)
        have h2 := hmem i (List.mem_finRange i)
        rw [hi] at h1 h2
        refine ⟨?_, ?_, h2⟩
        · cases hb : (runPropagate P).pb base with
          | buf b => exact ⟨b, rfl⟩
          | scalar => simp [hb] at h1
          | conflict => simp [hb] at h1
        · cases hb : (runPropagate P).pb base with
          | buf b => simpa [hb, beq_iff_eq] using h1
          | scalar => simp [hb] at h1
          | conflict => simp [hb] at h1

/-! ============================================================================
    Part 6: Dual PTX Byte-Addressing vs. SPIR-V Element-Shift (`>> 3`) Semantics
    ============================================================================ -/

/-- PTX 8.0 effective byte address: `basePtr + disp` (matching `ptx_mem_op`). -/
def ptxEffectiveAddr (basePtr disp : Word64) : Word64 :=
  basePtr + disp

/-- SPIR-V 1.6 SSBO element index: `(byteOff + disp) >>> 3` (matching `OpShiftRightLogical` by `SC[#i3] = 3`). -/
def spvElemIndex (byteOff disp : Word64) : Word64 :=
  (byteOff + disp) >>> (3 : Nat)

/-- Physical byte address accessed by SPIR-V SSBO `OpAccessChain` at element index `idx`
    in a buffer with 8-byte `ArrayStride 8` starting at `baseAddr`: `baseAddr + (idx <<< 3)`. -/
def spvPhysicalByteAddr (baseAddr byteOff disp : Word64) : Word64 :=
  baseAddr + (spvElemIndex byteOff disp <<< (3 : Nat))

/-- Fundamental bit-shift alignment identity: for any 64-bit byte offset `off`,
    `(off >>> 3) <<< 3 = off` iff `mod8 off = 0`. -/
theorem ushr3_shl3_eq_iff_mod8_zero (off : Word64) :
    ((off >>> (3 : Nat)) <<< (3 : Nat)) = off ↔ mod8 off = ⟨0, by decide⟩ := by
  constructor
  · intro h
    apply Fin.ext
    simp only [mod8]
    have hto := congrArg BitVec.toNat h
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight] at hto
    have hdiv : 8 ∣ (2 ^ 64 : Nat) := by decide
    have hmod := congrArg (fun k => k % 8) hto
    rw [Nat.mod_mod_of_dvd _ hdiv, Nat.shiftLeft_eq] at hmod
    have h8 : (2 ^ 3 : Nat) = 8 := by decide
    rw [h8] at hmod
    omega
  · intro h
    have hmod0 : off.toNat % 8 = 0 := congrArg Fin.val h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have h8 : (2 ^ 3 : Nat) = 8 := by decide
    rw [h8]
    have hlt : off.toNat < 2 ^ 64 := off.isLt
    have hrec : off.toNat / 8 * 8 = off.toNat := by omega
    rw [hrec, Nat.mod_eq_of_lt hlt]

/-- Exact PTX vs. SPIR-V effective byte-address equivalence theorem:
    when `ptxPtr = baseAddr + byteOff` and `mod8 (byteOff + disp) = 0`, PTX byte addressing
    and SPIR-V `>> 3` element-shift addressing compute the EXACT same 64-bit byte address. -/
theorem ptx_eq_spv_physical_addr_of_mod8_zero (baseAddr byteOff disp : Word64)
    (haligned : mod8 (byteOff + disp) = ⟨0, by decide⟩) :
    ptxEffectiveAddr (baseAddr + byteOff) disp = spvPhysicalByteAddr baseAddr byteOff disp := by
  unfold ptxEffectiveAddr spvPhysicalByteAddr spvElemIndex
  rw [(ushr3_shl3_eq_iff_mod8_zero (byteOff + disp)).mpr haligned]
  rw [BitVec.add_assoc]

/-- Converse divergence theorem: whenever `mod8 (byteOff + disp) ≠ 0`, PTX byte addressing
    and SPIR-V `>> 3` element-shift addressing STRICTLY DISAGREE. -/
theorem ptx_ne_spv_physical_addr_of_mod8_nonzero (baseAddr byteOff disp : Word64)
    (hunaligned : mod8 (byteOff + disp) ≠ ⟨0, by decide⟩) :
    ptxEffectiveAddr (baseAddr + byteOff) disp ≠ spvPhysicalByteAddr baseAddr byteOff disp := by
  intro heq
  unfold ptxEffectiveAddr spvPhysicalByteAddr spvElemIndex at heq
  rw [BitVec.add_assoc] at heq
  have hcancel : byteOff + disp = ((byteOff + disp) >>> (3 : Nat)) <<< (3 : Nat) := by
    have := congrArg (fun w => w - baseAddr) heq
    simpa [BitVec.add_comm, BitVec.add_assoc] using this
  exact hunaligned ((ushr3_shl3_eq_iff_mod8_zero (byteOff + disp)).mp hcancel.symm)

/-- 8-byte alignment of the resulting PTX physical address when the buffer base is 8-byte aligned. -/
theorem ptxEffectiveAddr_aligned8 (baseAddr byteOff disp : Word64)
    (hbase : mod8 baseAddr = ⟨0, by decide⟩)
    (hoff : mod8 (byteOff + disp) = ⟨0, by decide⟩) :
    mod8 (ptxEffectiveAddr (baseAddr + byteOff) disp) = ⟨0, by decide⟩ := by
  unfold ptxEffectiveAddr
  rw [BitVec.add_assoc]
  have h := evalBinOp64_mod8 .add baseAddr (byteOff + disp)
  simp only [evalBinOp64] at h
  rw [h, hbase, hoff]
  decide

/-! ============================================================================
    Part 7: Dual-Backend Simulation Invariant & Preservation Across All Ops + Phis
    ============================================================================ -/

/-- Dual-backend runtime valuation pair:
    - `ptxEnv`: PTX virtual register file (`%rd<i>`, where buffer params hold `baseAddr b`)
    - `spvEnv`: SPIR-V SSA value map (where buffer params hold `0#64` byte offset)
    - `baseAddr`: 8-byte-aligned global base addresses of `p_in` and `p_out`. -/
structure DualRuntime (n : Nat) where
  baseAddr    : BufId → Word64
  baseAligned : ∀ b, mod8 (baseAddr b) = ⟨0, by decide⟩
  ptxEnv      : Fin n → Word64
  spvEnv      : Fin n → Word64

/-- The core B12 dual-simulation invariant linking abstract state `st` to concrete PTX & SPIR-V values:
    1. Every value `i` with `st.pb i = .scalar` has `ptxEnv i = spvEnv i`.
    2. Every value `i` with `st.pb i = .buf b` has `ptxEnv i = baseAddr b + spvEnv i`.
    3. Every value `i` satisfies `inMask (st.al i) (mod8 (spvEnv i)) = true` (and hence also for `ptxEnv i`). -/
def DualSimInv {n : Nat} (st : AbsState n) (rt : DualRuntime n) (defined : Fin n → Prop) : Prop :=
  ∀ i : Fin n, defined i →
    (match st.pb i with
     | .scalar   => rt.ptxEnv i = rt.spvEnv i
     | .buf b    => rt.ptxEnv i = rt.baseAddr b + rt.spvEnv i
     | .conflict => False) ∧
    inMask (st.al i) (mod8 (rt.spvEnv i)) = true

/-- Under `DualSimInv`, PTX and SPIR-V values always have identical mod-8 residues. -/
theorem dualSim_mod8_agree {n : Nat} {st : AbsState n} {rt : DualRuntime n}
    {defined : Fin n → Prop} (hinv : DualSimInv st rt defined) {i : Fin n} (hdef : defined i) :
    mod8 (rt.ptxEnv i) = mod8 (rt.spvEnv i) := by
  have ⟨hrel, _⟩ := hinv i hdef
  cases hpb : st.pb i with
  | scalar =>
    rw [hpb] at hrel
    rw [hrel]
  | buf b =>
    rw [hpb] at hrel
    rw [hrel]
    have hadd := evalBinOp64_mod8 .add (rt.baseAddr b) (rt.spvEnv i)
    simp only [evalBinOp64] at hadd
    rw [hadd, rt.baseAligned b]
    apply Fin.ext
    simp [evalBinOpMod8, mod8]
  | conflict =>
    rw [hpb] at hrel
    exact False.elim hrel

/-- Helper: fixpoint implies `stepInstProv` and `stepInstAlign` are bounded by `st`. -/
theorem fixpoint_inst_le {n : Nat} {P : GpuProg n} {st : AbsState n}
    (hfix : IsAbsFixpoint P st) (i : Fin n) :
    stepInstProv P st.pb i ≤ st.pb i ∧ stepInstAlign P st.al i ≤ st.al i := by
  constructor
  · have h1 := PtrProv.le_join_right (phiJoinProv P.phiEdges st.pb i) (stepInstProv P st.pb i)
    have h2 : PtrProv.join (phiJoinProv P.phiEdges st.pb i) (stepInstProv P st.pb i) = st.pb i := hfix.1 i
    rw [← h2]
    exact h1
  · have h1 := AlignMask.le_join_right (phiJoinAlign P.phiEdges st.al i) (stepInstAlign P st.al i)
    have h2 : AlignMask.join (phiJoinAlign P.phiEdges st.al i) (stepInstAlign P st.al i) = st.al i := hfix.2 i
    rw [← h2]
    exact h1

/-- Helper: fixpoint implies every phi edge `(d, s)` satisfies `st.al s ≤ st.al d`. -/
theorem fixpoint_phi_align_le {n : Nat} {P : GpuProg n} {st : AbsState n}
    (hfix : IsAbsFixpoint P st) {d s : Fin n} (he : (d, s) ∈ P.phiEdges) :
    st.al s ≤ st.al d := by
  have h1 := phiJoinAlign_edge_le P.phiEdges st.al he
  have h2 := AlignMask.le_join_left (phiJoinAlign P.phiEdges st.al d) (stepInstAlign P st.al d)
  have h3 : AlignMask.join (phiJoinAlign P.phiEdges st.al d) (stepInstAlign P st.al d) = st.al d := hfix.2 d
  rw [← h3]
  exact AlignMask.le_trans h1 h2

/-- Single-instruction preservation of `DualSimInv` for `paramBuf b`. -/
theorem dualSim_preserve_paramBuf {n : Nat} {P : GpuProg n} {st : AbsState n}
    {rt : DualRuntime n} (hval : gpuAlignValid P st) {i : Fin n} {b : BufId}
    (hi : P.insts i = .paramBuf b)
    (hptx : rt.ptxEnv i = rt.baseAddr b) (hspv : rt.spvEnv i = 0#64) :
    (match st.pb i with
     | .scalar   => rt.ptxEnv i = rt.spvEnv i
     | .buf b'   => rt.ptxEnv i = rt.baseAddr b' + rt.spvEnv i
     | .conflict => False) ∧
    inMask (st.al i) (mod8 (rt.spvEnv i)) = true := by
  have hinit_pb : (initAbsState P).pb i ≤ st.pb i := hval.1.1 i
  have hinit_al : (initAbsState P).al i ≤ st.al i := hval.1.2 i
  have hnoConf : st.pb i ≠ .conflict := hval.2.2.1.1 i
  simp only [initAbsState, hi] at hinit_pb hinit_al
  have hpb : st.pb i = .buf b := by
    rcases hinit_pb with h | h | h
    · exact h.symm
    · cases h
    · exact False.elim (hnoConf h)
  rw [hpb, hptx, hspv]
  constructor
  · simp
  · exact (AlignMask.le_iff_mem _ _).mp hinit_al (mod8 (0#64)) (by decide)

/-- Single-instruction preservation of `DualSimInv` for `constI64 v`. -/
theorem dualSim_preserve_constI64 {n : Nat} {P : GpuProg n} {st : AbsState n}
    {rt : DualRuntime n} (hval : gpuAlignValid P st) {i : Fin n} {v : Word64}
    (hi : P.insts i = .constI64 v)
    (hptx : rt.ptxEnv i = v) (hspv : rt.spvEnv i = v) :
    (match st.pb i with
     | .scalar   => rt.ptxEnv i = rt.spvEnv i
     | .buf b'   => rt.ptxEnv i = rt.baseAddr b' + rt.spvEnv i
     | .conflict => False) ∧
    inMask (st.al i) (mod8 (rt.spvEnv i)) = true := by
  have hinit_al : (initAbsState P).al i ≤ st.al i := hval.1.2 i
  have hpb_sc : st.pb i = .scalar := hval.2.2.2.2.2.2.2.2.1 i v hi
  simp only [initAbsState, hi] at hinit_al
  rw [hpb_sc, hptx, hspv]
  exact ⟨rfl, (AlignMask.le_iff_mem _ _).mp hinit_al (mod8 v) (inMask_singleton_self (mod8 v))⟩

/-- Single-instruction preservation of `DualSimInv` for `binOp` (`add`, `sub`, `mul`, `and`, `or`, `xor`),
    including `base + off`, commuted `off + base`, and `base - off` pointer arithmetic. -/
theorem dualSim_preserve_binOp {n : Nat} {P : GpuProg n} {st : AbsState n}
    {rt : DualRuntime n} {defined : Fin n → Prop}
    (hval : gpuAlignValid P st) (hinv : DualSimInv st rt defined)
    {i u0 u1 : Fin n} {op : BinOp} (hi : P.insts i = .binOp op u0 u1)
    (hdef0 : defined u0) (hdef1 : defined u1)
    (hptx : rt.ptxEnv i = evalBinOp64 op (rt.ptxEnv u0) (rt.ptxEnv u1))
    (hspv : rt.spvEnv i = evalBinOp64 op (rt.spvEnv u0) (rt.spvEnv u1))
    (hpb_exact : op = .add ∨ op = .sub → st.pb i = stepInstProv P st.pb i) :
    (match st.pb i with
     | .scalar   => rt.ptxEnv i = rt.spvEnv i
     | .buf b'   => rt.ptxEnv i = rt.baseAddr b' + rt.spvEnv i
     | .conflict => False) ∧
    inMask (st.al i) (mod8 (rt.spvEnv i)) = true := by
  have ⟨hrel0, hal0⟩ := hinv u0 hdef0
  have ⟨hrel1, hal1⟩ := hinv u1 hdef1
  have hfix := fixpoint_inst_le hval.2.1 i
  have hbin_ok := hval.2.2.2.2.1 i op u0 u1 hi
  have hal_step : alignMaskBin (st.al u0) (st.al u1) op ≤ st.al i := by
    simpa [stepInstAlign, hi] using hfix.2
  have hal_i : inMask (st.al i) (mod8 (rt.spvEnv i)) = true := by
    rw [hspv]
    exact (AlignMask.le_iff_mem _ _).mp hal_step _ (alignMaskBin_sound hal0 hal1)
  refine ⟨?_, hal_i⟩
  cases op with
  | add =>
    rw [hpb_exact (Or.inl rfl)]
    simp only [stepInstProv, hi]
    cases h0 : st.pb u0 <;> cases h1 : st.pb u1 <;> rw [h0] at hrel0 <;> rw [h1] at hrel1
    · simp [hptx, hspv, hrel0, hrel1]
    · rename_i b1
      simp only [hptx, hspv, evalBinOp64, hrel0, hrel1]
      rw [BitVec.add_comm (rt.baseAddr b1) (rt.spvEnv u1), ← BitVec.add_assoc,
          BitVec.add_comm (rt.spvEnv u0 + rt.spvEnv u1) (rt.baseAddr b1)]
    · exact False.elim hrel1
    · rename_i b0
      simp only [hptx, hspv, evalBinOp64, hrel0, hrel1, BitVec.add_assoc]
    · rename_i b0 b1
      exact False.elim (hbin_ok ⟨b0, b1, h0, h1⟩)
    · exact False.elim hrel1
    · exact False.elim hrel0
    · exact False.elim hrel0
    · exact False.elim hrel0
  | sub =>
    rw [hpb_exact (Or.inr rfl)]
    simp only [stepInstProv, hi]
    have h1sc : st.pb u1 = .scalar := hbin_ok
    rw [h1sc] at hrel1 ⊢
    cases h0 : st.pb u0 <;> rw [h0] at hrel0
    · simp [hptx, hspv, hrel0, hrel1]
    · rename_i b0
      simp only [hptx, hspv, evalBinOp64, hrel0, hrel1]
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    · exact False.elim hrel0
  | mul =>
    rcases hbin_ok with ⟨h0, h1, hsc⟩
    rw [h0] at hrel0; rw [h1] at hrel1; rw [hsc]
    rw [hptx, hspv, hrel0, hrel1]
  | band =>
    rcases hbin_ok with ⟨h0, h1, hsc⟩
    rw [h0] at hrel0; rw [h1] at hrel1; rw [hsc]
    rw [hptx, hspv, hrel0, hrel1]
  | bor =>
    rcases hbin_ok with ⟨h0, h1, hsc⟩
    rw [h0] at hrel0; rw [h1] at hrel1; rw [hsc]
    rw [hptx, hspv, hrel0, hrel1]
  | bxor =>
    rcases hbin_ok with ⟨h0, h1, hsc⟩
    rw [h0] at hrel0; rw [h1] at hrel1; rw [hsc]
    rw [hptx, hspv, hrel0, hrel1]

/-- Single-instruction preservation of `DualSimInv` for `neg u0`. -/
theorem dualSim_preserve_neg {n : Nat} {P : GpuProg n} {st : AbsState n}
    {rt : DualRuntime n} {defined : Fin n → Prop}
    (hval : gpuAlignValid P st) (hinv : DualSimInv st rt defined)
    {i u0 : Fin n} (hi : P.insts i = .neg u0) (hdef0 : defined u0)
    (hptx : rt.ptxEnv i = -(rt.ptxEnv u0)) (hspv : rt.spvEnv i = -(rt.spvEnv u0)) :
    (match st.pb i with
     | .scalar   => rt.ptxEnv i = rt.spvEnv i
     | .buf b'   => rt.ptxEnv i = rt.baseAddr b' + rt.spvEnv i
     | .conflict => False) ∧
    inMask (st.al i) (mod8 (rt.spvEnv i)) = true := by
  have ⟨hrel0, hal0⟩ := hinv u0 hdef0
  have ⟨h0sc, hisc⟩ := hval.2.2.2.2.2.1 i u0 hi
  have hfix := fixpoint_inst_le hval.2.1 i
  have hal_step : alignMaskNeg (st.al u0) ≤ st.al i := by
    simpa [stepInstAlign, hi] using hfix.2
  rw [h0sc] at hrel0
  rw [hisc, hptx, hspv, hrel0]
  exact ⟨rfl, (AlignMask.le_iff_mem _ _).mp hal_step _ (alignMaskNeg_sound hal0)⟩

/-- Single-instruction preservation of `DualSimInv` for `shlConst u0 sh`. -/
theorem dualSim_preserve_shlConst {n : Nat} {P : GpuProg n} {st : AbsState n}
    {rt : DualRuntime n} {defined : Fin n → Prop}
    (hval : gpuAlignValid P st) (hinv : DualSimInv st rt defined)
    {i u0 : Fin n} {sh : Nat} (hi : P.insts i = .shlConst u0 sh) (hdef0 : defined u0)
    (hptx : rt.ptxEnv i = rt.ptxEnv u0 <<< (sh % 64))
    (hspv : rt.spvEnv i = rt.spvEnv u0 <<< (sh % 64)) :
    (match st.pb i with
     | .scalar   => rt.ptxEnv i = rt.spvEnv i
     | .buf b'   => rt.ptxEnv i = rt.baseAddr b' + rt.spvEnv i
     | .conflict => False) ∧
    inMask (st.al i) (mod8 (rt.spvEnv i)) = true := by
  have ⟨hrel0, hal0⟩ := hinv u0 hdef0
  have ⟨h0sc, hisc⟩ := hval.2.2.2.2.2.2.1 i u0 sh hi
  have hfix := fixpoint_inst_le hval.2.1 i
  have hal_step : alignMaskShlConst (st.al u0) sh ≤ st.al i := by
    simpa [stepInstAlign, hi] using hfix.2
  rw [h0sc] at hrel0
  rw [hisc, hptx, hspv, hrel0]
  exact ⟨rfl, (AlignMask.le_iff_mem _ _).mp hal_step _ (alignMaskShlConst_sound sh hal0)⟩

/-- Single-instruction preservation of `DualSimInv` for `shlDyn u0 u1`. -/
theorem dualSim_preserve_shlDyn {n : Nat} {P : GpuProg n} {st : AbsState n}
    {rt : DualRuntime n} {defined : Fin n → Prop}
    (hval : gpuAlignValid P st) (hinv : DualSimInv st rt defined)
    {i u0 u1 : Fin n} (hi : P.insts i = .shlDyn u0 u1)
    (hdef0 : defined u0) (hdef1 : defined u1)
    (hptx : rt.ptxEnv i = evalShl64 (rt.ptxEnv u0) (rt.ptxEnv u1))
    (hspv : rt.spvEnv i = evalShl64 (rt.spvEnv u0) (rt.spvEnv u1)) :
    (match st.pb i with
     | .scalar   => rt.ptxEnv i = rt.spvEnv i
     | .buf b'   => rt.ptxEnv i = rt.baseAddr b' + rt.spvEnv i
     | .conflict => False) ∧
    inMask (st.al i) (mod8 (rt.spvEnv i)) = true := by
  have ⟨hrel0, hal0⟩ := hinv u0 hdef0
  have ⟨hrel1, _⟩ := hinv u1 hdef1
  have ⟨h0sc, h1sc, hisc⟩ := hval.2.2.2.2.2.2.2.1 i u0 u1 hi
  have hfix := fixpoint_inst_le hval.2.1 i
  have hal_step : alignMaskShlDyn (st.al u0) ≤ st.al i := by
    simpa [stepInstAlign, hi] using hfix.2
  rw [h0sc] at hrel0; rw [h1sc] at hrel1
  rw [hisc, hptx, hspv, hrel0, hrel1]
  exact ⟨rfl, (AlignMask.le_iff_mem _ _).mp hal_step _ (alignMaskShlDyn_sound hal0)⟩

/-- Single-instruction preservation of `DualSimInv` for `select c u1 u2`. -/
theorem dualSim_preserve_select {n : Nat} {P : GpuProg n} {st : AbsState n}
    {rt : DualRuntime n} {defined : Fin n → Prop}
    (hval : gpuAlignValid P st) (hinv : DualSimInv st rt defined)
    {i c u1 u2 : Fin n} (hi : P.insts i = .select c u1 u2)
    (hdefc : defined c) (hdef1 : defined u1) (hdef2 : defined u2)
    (hptx : rt.ptxEnv i = if rt.ptxEnv c != 0#64 then rt.ptxEnv u1 else rt.ptxEnv u2)
    (hspv : rt.spvEnv i = if rt.spvEnv c != 0#64 then rt.spvEnv u1 else rt.spvEnv u2)
    (hpb_eq : st.pb i = st.pb u1) :
    (match st.pb i with
     | .scalar   => rt.ptxEnv i = rt.spvEnv i
     | .buf b'   => rt.ptxEnv i = rt.baseAddr b' + rt.spvEnv i
     | .conflict => False) ∧
    inMask (st.al i) (mod8 (rt.spvEnv i)) = true := by
  have ⟨hrelc, _⟩ := hinv c hdefc
  have ⟨hrel1, hal1⟩ := hinv u1 hdef1
  have ⟨hrel2, hal2⟩ := hinv u2 hdef2
  have ⟨hc_sc, h12⟩ := hval.2.2.1.2.1 i c u1 u2 hi
  rw [hc_sc] at hrelc
  dsimp only at hrelc
  have hfix := fixpoint_inst_le hval.2.1 i
  have hal_step : AlignMask.join (st.al u1) (st.al u2) ≤ st.al i := by
    simpa [stepInstAlign, hi] using hfix.2
  have hal_i : inMask (st.al i) (mod8 (rt.spvEnv i)) = true := by
    rw [hspv]
    exact (AlignMask.le_iff_mem _ _).mp hal_step _ (alignMaskSelect_sound hal1 hal2)
  refine ⟨?_, hal_i⟩
  rw [hpb_eq, hptx, hspv, hrelc]
  cases hpb1 : st.pb u1 with
  | scalar =>
    rw [hpb1] at hrel1 h12
    rw [← h12] at hrel2
    dsimp only at hrel1 hrel2 ⊢
    by_cases hcond : (rt.spvEnv c != 0#64) = true <;> simp [hcond, hrel1, hrel2]
  | buf b =>
    rw [hpb1] at hrel1 h12
    rw [← h12] at hrel2
    dsimp only at hrel1 hrel2 ⊢
    by_cases hcond : (rt.spvEnv c != 0#64) = true <;> simp [hcond, hrel1, hrel2]
  | conflict =>
    rw [hpb1] at hrel1
    exact False.elim hrel1

/-- Phi-edge (`jmp` block-argument copy) preservation of `DualSimInv`. -/
theorem dualSim_preserve_phi {n : Nat} {P : GpuProg n} {st : AbsState n}
    {rt : DualRuntime n} {defined : Fin n → Prop}
    (hval : gpuAlignValid P st) (hinv : DualSimInv st rt defined)
    {d s : Fin n} (he : (d, s) ∈ P.phiEdges) (hdefs : defined s)
    (hptx : rt.ptxEnv d = rt.ptxEnv s) (hspv : rt.spvEnv d = rt.spvEnv s) :
    (match st.pb d with
     | .scalar   => rt.ptxEnv d = rt.spvEnv d
     | .buf b'   => rt.ptxEnv d = rt.baseAddr b' + rt.spvEnv d
     | .conflict => False) ∧
    inMask (st.al d) (mod8 (rt.spvEnv d)) = true := by
  have ⟨hrels, hals⟩ := hinv s hdefs
  have hpb_eq : st.pb d = st.pb s := hval.2.2.1.2.2 d s he
  have hal_le : st.al s ≤ st.al d := fixpoint_phi_align_le hval.2.1 he
  rw [hpb_eq, hptx, hspv]
  exact ⟨hrels, (AlignMask.le_iff_mem _ _).mp hal_le _ hals⟩

/-- End-to-end Memory Load Agreement Theorem:
    For ANY `load base disp` in a `gpuAlignValid` program under `DualSimInv`:
    1. `base` has unique buffer provenance `b : BufId`,
    2. `ptxEffectiveAddr (rt.ptxEnv base) disp` is 8-byte aligned,
    3. `spvEffectiveOff = rt.spvEnv base + disp` is 8-byte aligned,
    4. PTX byte addressing and SPIR-V `(>> 3)` element-shift addressing agree IDENTICALLY. -/
theorem gpuAlignValid_load_ptx_spirv_agree {n : Nat} {P : GpuProg n} {st : AbsState n}
    {rt : DualRuntime n} {defined : Fin n → Prop}
    (hval : gpuAlignValid P st) (hinv : DualSimInv st rt defined)
    {i base : Fin n} {disp : Word64} (hi : P.insts i = .load base disp)
    (hdef : defined base) :
    ∃ b : BufId,
      st.pb base = .buf b ∧
      mod8 (ptxEffectiveAddr (rt.ptxEnv base) disp) = ⟨0, by decide⟩ ∧
      mod8 (rt.spvEnv base + disp) = ⟨0, by decide⟩ ∧
      ptxEffectiveAddr (rt.ptxEnv base) disp =
        spvPhysicalByteAddr (rt.baseAddr b) (rt.spvEnv base) disp := by
  have ⟨⟨b, hb⟩, hgate⟩ := hval.2.2.2.2.2.2.2.2.2.1 i base disp hi
  have ⟨hrel, hal⟩ := hinv base hdef
  rw [hb] at hrel
  have hmod0 : mod8 (rt.spvEnv base + disp) = ⟨0, by decide⟩ :=
    alignAccessIs8b_implies_mod8_zero hgate hal
  refine ⟨b, hb, ?_, hmod0, ?_⟩
  · rw [hrel]
    exact ptxEffectiveAddr_aligned8 (rt.baseAddr b) (rt.spvEnv base) disp (rt.baseAligned b) hmod0
  · rw [hrel]
    exact ptx_eq_spv_physical_addr_of_mod8_zero (rt.baseAddr b) (rt.spvEnv base) disp hmod0

/-- End-to-end Memory Store Agreement Theorem (symmetric to load, plus stored scalar equality). -/
theorem gpuAlignValid_store_ptx_spirv_agree {n : Nat} {P : GpuProg n} {st : AbsState n}
    {rt : DualRuntime n} {defined : Fin n → Prop}
    (hval : gpuAlignValid P st) (hinv : DualSimInv st rt defined)
    {i base val : Fin n} {disp : Word64} (hi : P.insts i = .store base val disp)
    (hdefBase : defined base) (hdefVal : defined val) :
    ∃ b : BufId,
      st.pb base = .buf b ∧
      rt.ptxEnv val = rt.spvEnv val ∧
      mod8 (ptxEffectiveAddr (rt.ptxEnv base) disp) = ⟨0, by decide⟩ ∧
      ptxEffectiveAddr (rt.ptxEnv base) disp =
        spvPhysicalByteAddr (rt.baseAddr b) (rt.spvEnv base) disp := by
  have ⟨⟨b, hb⟩, hval_sc, hgate⟩ := hval.2.2.2.2.2.2.2.2.2.2 i base val disp hi
  have ⟨hrelB, halB⟩ := hinv base hdefBase
  have ⟨hrelV, _⟩ := hinv val hdefVal
  rw [hb] at hrelB
  rw [hval_sc] at hrelV
  have hmod0 : mod8 (rt.spvEnv base + disp) = ⟨0, by decide⟩ :=
    alignAccessIs8b_implies_mod8_zero hgate halB
  refine ⟨b, hb, hrelV, ?_, ?_⟩
  · rw [hrelB]
    exact ptxEffectiveAddr_aligned8 (rt.baseAddr b) (rt.spvEnv base) disp (rt.baseAligned b) hmod0
  · rw [hrelB]
    exact ptx_eq_spv_physical_addr_of_mod8_zero (rt.baseAddr b) (rt.spvEnv base) disp hmod0

/-! ============================================================================
    Part 8: Concrete Positive Controls & Negative-Control Counterexamples (`B12`)
    ============================================================================ -/

/-- Helper constructor mirroring `mk_load_off_ir`:
    `0: p_in, 1: p_out, 2: const off, 3: p_in <op> off (or off + p_in), 4: load(3, disp), 5: store(1, 4, 0)`. -/
def mkLoadOffProg (op : BinOp) (off disp : Word64) (commute : Bool := false) : GpuProg 6 where
  insts := fun i =>
    match i.val with
    | 0 => .paramBuf .pIn
    | 1 => .paramBuf .pOut
    | 2 => .constI64 off
    | 3 => if commute then .binOp op ⟨2, by decide⟩ ⟨0, by decide⟩
           else .binOp op ⟨0, by decide⟩ ⟨2, by decide⟩
    | 4 => .load ⟨3, by decide⟩ disp
    | _ => .store ⟨1, by decide⟩ ⟨4, by decide⟩ 0#64
  phiEdges := []

/-- Helper constructor mirroring `mk_load_disp_only_ir`: `load(p_in, disp)`. -/
def mkLoadDispOnlyProg (disp : Word64) : GpuProg 4 where
  insts := fun i =>
    match i.val with
    | 0 => .paramBuf .pIn
    | 1 => .paramBuf .pOut
    | 2 => .load ⟨0, by decide⟩ disp
    | _ => .store ⟨1, by decide⟩ ⟨2, by decide⟩ 0#64
  phiEdges := []

/-- Helper constructor mirroring `mk_bitop_off_ir`: `load(p_in + ((gid << sh) <bitop> mask), 0)`. -/
def mkBitopOffProg (sh : Nat) (bitop : BinOp) (mask : Word64) : GpuProg 9 where
  insts := fun i =>
    match i.val with
    | 0 => .paramBuf .pIn
    | 1 => .paramBuf .pOut
    | 2 => .paramScalar
    | 3 => .shlConst ⟨2, by decide⟩ sh
    | 4 => .constI64 mask
    | 5 => .binOp bitop ⟨3, by decide⟩ ⟨4, by decide⟩
    | 6 => .binOp .add ⟨0, by decide⟩ ⟨5, by decide⟩
    | 7 => .load ⟨6, by decide⟩ 0#64
    | _ => .store ⟨1, by decide⟩ ⟨7, by decide⟩ 0#64
  phiEdges := []

/-- Helper constructor mirroring `mk_rpo_loop_select_phi_ir`:
    `bp ← phi(p_in, sel + armOff)`, `sel = select(gid, bp, p_in)`, `load(sel, 0)`. -/
def mkLoopSelectPhiProg (armOff : Word64) : GpuProg 9 where
  insts := fun i =>
    match i.val with
    | 0 => .paramBuf .pIn
    | 1 => .paramBuf .pOut
    | 2 => .paramScalar
    | 3 => .blockParam
    | 4 => .select ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩
    | 5 => .constI64 armOff
    | 6 => .binOp .add ⟨4, by decide⟩ ⟨5, by decide⟩
    | 7 => .load ⟨4, by decide⟩ 0#64
    | _ => .store ⟨1, by decide⟩ ⟨7, by decide⟩ 0#64
  phiEdges := [(⟨3, by decide⟩, ⟨0, by decide⟩), (⟨3, by decide⟩, ⟨6, by decide⟩)]

/-- Helper: check if `verifyGpuAlign P` returned `.ok _`. -/
def isAlignOk {n : Nat} : GpuAlignResult n → Bool
  | .ok _ => true
  | _     => false

/-- Helper: check if `verifyGpuAlign P` rejected fail-closed with `.unalignedAccess`. -/
def isUnalignedRej {n : Nat} : GpuAlignResult n → Bool
  | .unalignedAccess => true
  | _                => false

/-- Helper: check if `verifyGpuAlign P` rejected fail-closed with `.invalidBufferBase`. -/
def isInvalidBaseRej {n : Nat} : GpuAlignResult n → Bool
  | .invalidBufferBase => true
  | _                  => false

/-- NEGATIVE CONTROL (B12 Headline): `load(base + 4, disp = 0)` is REJECTED fail-closed
    with `.unalignedAccess`. -/
theorem counterexample_base_plus_4_disp_0_rejected :
    isUnalignedRej (verifyGpuAlign (mkLoadOffProg .add 4#64 0#64 false)) = true := by
  decide

/-- IMPOSSIBILITY / SILENT-DIVERGENCE COUNTEREXAMPLE (Why B12 is critical):
    On `base + 4` with `disp = 0`, a naive check that only inspects `disp % 8 = 0` would pass,
    yet PTX computes `baseAddr + 4` (`0x1004`) while SPIR-V computes `(4 >>> 3) = 0` (`0x1000`) —
    strictly disagreeing on physical byte address. -/
theorem counterexample_base_plus_4_ptx_spv_diverge (baseAddr : Word64) :
    ptxEffectiveAddr (baseAddr + 4#64) 0#64 ≠ spvPhysicalByteAddr baseAddr 4#64 0#64 ∧
    ptxEffectiveAddr (0x1000#64 + 4#64) 0#64 = 0x1004#64 ∧
    spvPhysicalByteAddr 0x1000#64 4#64 0#64 = 0x1000#64 := by
  refine ⟨ptx_ne_spv_physical_addr_of_mod8_nonzero baseAddr 4#64 0#64 (by decide),
          by decide, by decide⟩

/-- NEGATIVE CONTROL: `load(base, disp = 4)` is rejected fail-closed with `.unalignedAccess`,
    matching `load(base + 4, disp = 0)` (computed-offset vs. displacement parity). -/
theorem counterexample_disp_only_4_rejected :
    isUnalignedRej (verifyGpuAlign (mkLoadDispOnlyProg 4#64)) = true := by
  decide

/-- NEGATIVE CONTROL: commuted `load(4 + base, disp = 0)` is also rejected fail-closed. -/
theorem counterexample_commuted_4_plus_base_rejected :
    isUnalignedRej (verifyGpuAlign (mkLoadOffProg .add 4#64 0#64 true)) = true := by
  decide

/-- NEGATIVE CONTROL: `load(base - 4, disp = 0)` is rejected fail-closed. -/
theorem counterexample_base_sub_4_disp_0_rejected :
    isUnalignedRej (verifyGpuAlign (mkLoadOffProg .sub 4#64 0#64 false)) = true := by
  decide

/-- POSITIVE CONTROL: `load(base + 4, disp = 4)` combines `{4} + {4} = {0} mod 8` and is ACCEPTED. -/
theorem positive_base_plus_4_disp_4_accepted :
    isAlignOk (verifyGpuAlign (mkLoadOffProg .add 4#64 4#64 false)) = true := by
  decide

/-- NEGATIVE CONTROL: `load(base + 4, disp = 2)` has residue `{6}` and is REJECTED fail-closed. -/
theorem counterexample_base_plus_4_disp_2_rejected :
    isUnalignedRej (verifyGpuAlign (mkLoadOffProg .add 4#64 2#64 false)) = true := by
  decide

/-- POSITIVE CONTROL: `load(base + 8, disp = 0)` and commuted `load(8 + base, disp = 0)` are ACCEPTED. -/
theorem positive_base_plus_8_and_commuted_accepted :
    isAlignOk (verifyGpuAlign (mkLoadOffProg .add 8#64 0#64 false)) = true ∧
    isAlignOk (verifyGpuAlign (mkLoadOffProg .add 8#64 0#64 true)) = true ∧
    isAlignOk (verifyGpuAlign (mkLoadOffProg .sub 8#64 0#64 false)) = true := by
  decide

/-- POSITIVE & NEGATIVE BITWISE CONTROLS:
    - `p_in + (gid & -8)` ACCEPTED (mask `{0}`)
    - `p_in + (gid & -4)` REJECTED (mask `{0, 4}`)
    - `p_in + ((gid << 3) | 4)` REJECTED (mask `{4}`)
    - `p_in + ((gid << 3) | 8)` ACCEPTED (mask `{0}`) -/
theorem bitwise_alignment_controls :
    isAlignOk (verifyGpuAlign (mkBitopOffProg 0 .band (-8#64))) = true ∧
    isUnalignedRej (verifyGpuAlign (mkBitopOffProg 0 .band (-4#64))) = true ∧
    isUnalignedRej (verifyGpuAlign (mkBitopOffProg 3 .bor 4#64)) = true ∧
    isAlignOk (verifyGpuAlign (mkBitopOffProg 3 .bor 8#64)) = true := by
  decide

/-- POSITIVE & NEGATIVE LOOP `select` + `phi` CONTROLS:
    - Loop `bp ← phi(p_in, sel + 8)`, `sel = select(gid, bp, p_in)`: ACCEPTED (`al = {0}`)
    - Loop `bp ← phi(p_in, sel + 4)`, `sel = select(gid, bp, p_in)`: REJECTED (`al = {0, 4}`) -/
theorem loop_select_phi_alignment_controls :
    isAlignOk (verifyGpuAlign (mkLoopSelectPhiProg 8#64)) = true ∧
    isUnalignedRej (verifyGpuAlign (mkLoopSelectPhiProg 4#64)) = true := by
  decide

/-- NEGATIVE CONTROL: Merging `p_in` and `p_out` across a `phi` edge is REJECTED fail-closed
    with `.invalidBufferBase`. -/
def mkMixedBufferPhiProg : GpuProg 4 where
  insts := fun i =>
    match i.val with
    | 0 => .paramBuf .pIn
    | 1 => .paramBuf .pOut
    | 2 => .blockParam
    | _ => .load ⟨2, by decide⟩ 0#64
  phiEdges := [(⟨2, by decide⟩, ⟨0, by decide⟩), (⟨2, by decide⟩, ⟨1, by decide⟩)]

theorem counterexample_mixed_buffer_phi_rejected :
    isInvalidBaseRej (verifyGpuAlign mkMixedBufferPhiProg) = true := by
  decide

/-- NEGATIVE CONTROL: Adding two buffer pointers `p_in + p_out` is REJECTED fail-closed
    with `.invalidBufferBase`. -/
def mkPtrPlusPtrProg : GpuProg 4 where
  insts := fun i =>
    match i.val with
    | 0 => .paramBuf .pIn
    | 1 => .paramBuf .pOut
    | 2 => .binOp .add ⟨0, by decide⟩ ⟨1, by decide⟩
    | _ => .load ⟨2, by decide⟩ 0#64
  phiEdges := []

theorem counterexample_ptr_plus_ptr_rejected :
    isInvalidBaseRej (verifyGpuAlign mkPtrPlusPtrProg) = true := by
  decide

/-- NEGATIVE CONTROL: Using a buffer pointer as a `select` condition is REJECTED fail-closed
    with `.invalidBufferBase`. -/
def mkSelectPtrCondProg : GpuProg 4 where
  insts := fun i =>
    match i.val with
    | 0 => .paramBuf .pIn
    | 1 => .paramBuf .pOut
    | 2 => .select ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
    | _ => .load ⟨2, by decide⟩ 0#64
  phiEdges := []

theorem counterexample_select_ptr_cond_rejected :
    isInvalidBaseRej (verifyGpuAlign mkSelectPtrCondProg) = true := by
  decide

/-! ============================================================================
    Part 9: Master End-to-End B12 Soundness Theorem & Kernel Dependency Audit
    ============================================================================ -/

/-- Master End-to-End Theorem for `CODEX_AUDIT` B12:
    Combines:
    1. Guaranteed finite-step fixpoint convergence (`runPropagate_is_fixpoint`),
    2. Executable fail-closed verifier soundness (`verifyGpuAlign_ok_implies_valid`),
    3. Exact PTX byte-addressing ↔ SPIR-V `(>> 3)` element-shift agreement on every verified load/store,
    4. Fail-closed rejection of unaligned `base + 4` with `disp = 0` and proof of PTX/SPIR-V divergence
       if unaligned offsets were permitted. -/
theorem codex_b12_gpu_effective_addr_align_sound {n : Nat} (P : GpuProg n) (st : AbsState n)
    (hok : verifyGpuAlign P = .ok st)
    (rt : DualRuntime n) (defined : Fin n → Prop) (hinv : DualSimInv st rt defined) :
    IsAbsFixpoint P st ∧
    (∀ i base disp, P.insts i = .load base disp → defined base →
      ∃ b : BufId,
        st.pb base = .buf b ∧
        mod8 (ptxEffectiveAddr (rt.ptxEnv base) disp) = ⟨0, by decide⟩ ∧
        ptxEffectiveAddr (rt.ptxEnv base) disp =
          spvPhysicalByteAddr (rt.baseAddr b) (rt.spvEnv base) disp) ∧
    (∀ i base val disp, P.insts i = .store base val disp → defined base → defined val →
      ∃ b : BufId,
        st.pb base = .buf b ∧
        rt.ptxEnv val = rt.spvEnv val ∧
        mod8 (ptxEffectiveAddr (rt.ptxEnv base) disp) = ⟨0, by decide⟩ ∧
        ptxEffectiveAddr (rt.ptxEnv base) disp =
          spvPhysicalByteAddr (rt.baseAddr b) (rt.spvEnv base) disp) ∧
    isUnalignedRej (verifyGpuAlign (mkLoadOffProg .add 4#64 0#64 false)) = true ∧
    (∀ baseAddr : Word64,
      ptxEffectiveAddr (baseAddr + 4#64) 0#64 ≠ spvPhysicalByteAddr baseAddr 4#64 0#64) := by
  have hval := verifyGpuAlign_ok_implies_valid P st hok
  refine ⟨hval.2.1, ?_, ?_, counterexample_base_plus_4_disp_0_rejected, ?_⟩
  · intro i base disp hi hdef
    rcases gpuAlignValid_load_ptx_spirv_agree hval hinv hi hdef with ⟨b, hb, hal, _, heq⟩
    exact ⟨b, hb, hal, heq⟩
  · intro i base val disp hi hdefB hdefV
    exact gpuAlignValid_store_ptx_spirv_agree hval hinv hi hdefB hdefV
  · intro baseAddr
    exact (counterexample_base_plus_4_ptx_spv_diverge baseAddr).1

end ZedVerify.CodexB12GpuEffectiveAddrAlignSound

/-! ============================================================================
    Part 10: Zero-Trust Kernel Dependency Audits
    ============================================================================ -/

#print axioms ZedVerify.CodexB12GpuEffectiveAddrAlignSound.AlignMask.popcount_strict_mono
#print axioms ZedVerify.CodexB12GpuEffectiveAddrAlignSound.evalBinOp64_mod8
#print axioms ZedVerify.CodexB12GpuEffectiveAddrAlignSound.inMask_alignMaskBin_iff
#print axioms ZedVerify.CodexB12GpuEffectiveAddrAlignSound.alignMaskBin_sound
#print axioms ZedVerify.CodexB12GpuEffectiveAddrAlignSound.alignMaskShlConst_sound
#print axioms ZedVerify.CodexB12GpuEffectiveAddrAlignSound.alignMaskShlDyn_sound
#print axioms ZedVerify.CodexB12GpuEffectiveAddrAlignSound.runPropagate_is_fixpoint
#print axioms ZedVerify.CodexB12GpuEffectiveAddrAlignSound.alignAccessIs8b_implies_mod8_zero
#print axioms ZedVerify.CodexB12GpuEffectiveAddrAlignSound.verifyGpuAlign_ok_implies_valid
#print axioms ZedVerify.CodexB12GpuEffectiveAddrAlignSound.ushr3_shl3_eq_iff_mod8_zero
#print axioms ZedVerify.CodexB12GpuEffectiveAddrAlignSound.ptx_eq_spv_physical_addr_of_mod8_zero
#print axioms ZedVerify.CodexB12GpuEffectiveAddrAlignSound.ptx_ne_spv_physical_addr_of_mod8_nonzero
#print axioms ZedVerify.CodexB12GpuEffectiveAddrAlignSound.dualSim_preserve_binOp
#print axioms ZedVerify.CodexB12GpuEffectiveAddrAlignSound.dualSim_preserve_select
#print axioms ZedVerify.CodexB12GpuEffectiveAddrAlignSound.dualSim_preserve_phi
#print axioms ZedVerify.CodexB12GpuEffectiveAddrAlignSound.gpuAlignValid_load_ptx_spirv_agree
#print axioms ZedVerify.CodexB12GpuEffectiveAddrAlignSound.gpuAlignValid_store_ptx_spirv_agree
#print axioms ZedVerify.CodexB12GpuEffectiveAddrAlignSound.counterexample_base_plus_4_disp_0_rejected
#print axioms ZedVerify.CodexB12GpuEffectiveAddrAlignSound.counterexample_base_plus_4_ptx_spv_diverge
#print axioms ZedVerify.CodexB12GpuEffectiveAddrAlignSound.bitwise_alignment_controls
#print axioms ZedVerify.CodexB12GpuEffectiveAddrAlignSound.loop_select_phi_alignment_controls
#print axioms ZedVerify.CodexB12GpuEffectiveAddrAlignSound.counterexample_mixed_buffer_phi_rejected
#print axioms ZedVerify.CodexB12GpuEffectiveAddrAlignSound.codex_b12_gpu_effective_addr_align_sound
