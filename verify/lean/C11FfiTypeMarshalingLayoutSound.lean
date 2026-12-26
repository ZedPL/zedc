/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Generated C11 FFI Header Struct Layout, Alignment, Explicit Padding,
  `_Static_assert` ABI Parity & Ownership Boundary Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/C11FfiTypeMarshalingLayoutSound.lean

  Grounded in:
  - `zed/backend/c_abi/c11_header_emit.zed`
  - `zed/backend/c_abi/ffi_isolation_contract.zed`
  - `design/05-compilation-and-runtime/06-ffi-and-interoperability.md`

  Standalone zero-trust proof (`lean --trust=0 -DwarningAsError=true`),
  zero external imports beyond Lean 4 core `Init`, zero `sorry`/`axiom`/`admit`/`unsafe`.
-/

namespace ZedVerify.C11FfiTypeMarshalingLayoutSound

/-! ============================================================================
    Part 1: C11 Target Profiles, Power-of-Two Alignment & `alignUp` Arithmetic
    ============================================================================ -/

/-- Supported C11 psABI target profiles across 64-bit (`LP64`/`Win64`) and 32-bit (`ILP32`) hosts
    (mirrors `AbiTargetProfile` in `zed/backend/c_abi/c11_header_emit.zed`). -/
inductive AbiTargetProfile where
  | sysvAmd64
  | aarch64Aapcs64
  | riscv64Lp64d
  | win64
  | wasm32
  | rv32Im
  | cortexM
  deriving DecidableEq, Repr

/-- Pointer byte size (`8` on 64-bit, `4` on 32-bit) for each C11 psABI target profile. -/
def targetPtrBytes : AbiTargetProfile → Nat
  | .sysvAmd64 | .aarch64Aapcs64 | .riscv64Lp64d | .win64 => 8
  | .wasm32 | .rv32Im | .cortexM => 4

/-- Stable integer ABI tag (`1..=7`) hashed into the deterministic BLAKE3 `ABI_HASH`. -/
def targetAbiTag : AbiTargetProfile → Nat
  | .sysvAmd64      => 1
  | .aarch64Aapcs64 => 2
  | .riscv64Lp64d   => 3
  | .win64          => 4
  | .wasm32         => 5
  | .rv32Im         => 6
  | .cortexM        => 7

theorem targetPtrBytes_pos (t : AbiTargetProfile) : 0 < targetPtrBytes t := by
  cases t <;> decide

theorem targetAbiTag_injective (t1 t2 : AbiTargetProfile)
    (h : targetAbiTag t1 = targetAbiTag t2) : t1 = t2 := by
  cases t1 <;> cases t2 <;> simp_all [targetAbiTag]

/-- Proposition stating that `a` is an exact power of two (`∃ k, a = 2 ^ k`). -/
def IsPow2 (a : Nat) : Prop :=
  ∃ k : Nat, a = 2 ^ k

/-- Executable power-of-two test matching `is_pow2(n) = n > 0 && bitAnd(n, n - 1) == 0`. -/
def isPow2Bool (n : Nat) : Bool :=
  decide (n > 0) && decide (Nat.land n (n - 1) = 0)

theorem isPow2_pos {a : Nat} (h : IsPow2 a) : 0 < a := by
  rcases h with ⟨k, rfl⟩
  exact Nat.two_pow_pos k

theorem isPow2_one : IsPow2 1 := ⟨0, rfl⟩
theorem isPow2_two : IsPow2 2 := ⟨1, rfl⟩
theorem isPow2_four : IsPow2 4 := ⟨2, rfl⟩
theorem isPow2_eight : IsPow2 8 := ⟨3, rfl⟩
theorem isPow2_sixteen : IsPow2 16 := ⟨4, rfl⟩

theorem targetPtrBytes_isPow2 (t : AbiTargetProfile) : IsPow2 (targetPtrBytes t) := by
  cases t
  · exact isPow2_eight
  · exact isPow2_eight
  · exact isPow2_eight
  · exact isPow2_eight
  · exact isPow2_four
  · exact isPow2_four
  · exact isPow2_four

/-- Power-of-two divisibility: for `j ≤ k`, `2 ^ j ∣ 2 ^ k`. -/
theorem two_pow_dvd_two_pow {j k : Nat} (h : j ≤ k) : 2 ^ j ∣ 2 ^ k := by
  refine ⟨2 ^ (k - j), ?_⟩
  rw [← Nat.pow_add, Nat.add_sub_cancel' h]

/-- If `a` and `b` are powers of two with `a ≤ b`, then `a ∣ b`. -/
theorem isPow2_dvd_of_le {a b : Nat} (ha : IsPow2 a) (hb : IsPow2 b) (hle : a ≤ b) : a ∣ b := by
  rcases ha with ⟨j, rfl⟩
  rcases hb with ⟨k, rfl⟩
  have hjk : j ≤ k := by
    by_cases h : j ≤ k
    · exact h
    · have hkj : k < j := Nat.lt_of_not_ge h
      have hpow : 2 ^ k < 2 ^ j := Nat.pow_lt_pow_right (by decide : 1 < 2) hkj
      omega
  exact two_pow_dvd_two_pow hjk

/-- Maximum of two powers of two is a power of two. -/
theorem isPow2_max {a b : Nat} (ha : IsPow2 a) (hb : IsPow2 b) : IsPow2 (max a b) := by
  by_cases h : a ≤ b
  · rw [Nat.max_eq_right h]; exact hb
  · rw [Nat.max_eq_left (Nat.le_of_not_ge h)]; exact ha

/-- Both operands divide their maximum when both are powers of two. -/
theorem isPow2_dvd_max_left {a b : Nat} (ha : IsPow2 a) (hb : IsPow2 b) : a ∣ max a b :=
  isPow2_dvd_of_le ha (isPow2_max ha hb) (Nat.le_max_left a b)

theorem isPow2_dvd_max_right {a b : Nat} (ha : IsPow2 a) (hb : IsPow2 b) : b ∣ max a b :=
  isPow2_dvd_of_le hb (isPow2_max ha hb) (Nat.le_max_right a b)

/-- Rounds non-negative byte offset `off` up to the next multiple of `a` (for `a > 0`). -/
def alignUp (off a : Nat) : Nat :=
  if a = 0 then off else ((off + (a - 1)) / a) * a

/-- Explicit padding bytes required to advance `off` to alignment `a`. -/
def padBytes (off a : Nat) : Nat :=
  alignUp off a - off

theorem alignUp_eq_mul {off a : Nat} (ha : 0 < a) :
    alignUp off a = ((off + (a - 1)) / a) * a := by
  unfold alignUp
  have hne : a ≠ 0 := Nat.ne_of_gt ha
  simp [hne]

/-- `alignUp off a` is always a multiple of `a` (for `a > 0`). -/
theorem alignUp_dvd (off a : Nat) (ha : 0 < a) : a ∣ alignUp off a := by
  rw [alignUp_eq_mul ha]
  exact Nat.dvd_mul_left a _

/-- `alignUp off a` never moves backward (`off ≤ alignUp off a`). -/
theorem alignUp_ge (off a : Nat) (ha : 0 < a) : off ≤ alignUp off a := by
  rw [alignUp_eq_mul ha]
  have hdiv := Nat.div_add_mod (off + (a - 1)) a
  have hmod : (off + (a - 1)) % a < a := Nat.mod_lt _ ha
  have hmul : a * ((off + (a - 1)) / a) = ((off + (a - 1)) / a) * a := Nat.mul_comm _ _
  omega

/-- `alignUp off a` adds strictly fewer than `a` bytes of padding (`alignUp off a < off + a`). -/
theorem alignUp_lt_add (off a : Nat) (ha : 0 < a) : alignUp off a < off + a := by
  rw [alignUp_eq_mul ha]
  have hdiv := Nat.div_add_mod (off + (a - 1)) a
  have hmul : a * ((off + (a - 1)) / a) = ((off + (a - 1)) / a) * a := Nat.mul_comm _ _
  omega

/-- Padding is strictly bounded by alignment: `padBytes off a < a`. -/
theorem padBytes_lt (off a : Nat) (ha : 0 < a) : padBytes off a < a := by
  unfold padBytes
  have hlt := alignUp_lt_add off a ha
  omega

/-- Adding `padBytes` reaches `alignUp`. -/
theorem add_padBytes (off a : Nat) (ha : 0 < a) : off + padBytes off a = alignUp off a := by
  unfold padBytes
  have hge := alignUp_ge off a ha
  omega

/-- `alignUp off a` is the *minimal* multiple of `a` at or above `off`. -/
theorem alignUp_minimal (off a m : Nat) (ha : 0 < a) (hle : off ≤ m) (hdvd : a ∣ m) :
    alignUp off a ≤ m := by
  rcases hdvd with ⟨q, rfl⟩
  rw [alignUp_eq_mul ha]
  have hq : (off + (a - 1)) / a ≤ q := by
    have hlt : off + (a - 1) < (q + 1) * a := by
      have : a * q = q * a := Nat.mul_comm a q
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hdiv : (off + (a - 1)) / a < q + 1 := (Nat.div_lt_iff_lt_mul ha).2 hlt
    omega
  calc ((off + (a - 1)) / a) * a ≤ q * a := Nat.mul_le_mul_right a hq
    _ = a * q := Nat.mul_comm q a

/-- If `a ∣ off`, then `alignUp off a = off` (zero padding). -/
theorem alignUp_eq_self_of_dvd (off a : Nat) (ha : 0 < a) (hdvd : a ∣ off) :
    alignUp off a = off := by
  have h1 : off ≤ alignUp off a := alignUp_ge off a ha
  have h2 : alignUp off a ≤ off := alignUp_minimal off a off ha (Nat.le_refl off) hdvd
  omega

/-- `alignUp` is idempotent. -/
theorem alignUp_idem (off a : Nat) (ha : 0 < a) :
    alignUp (alignUp off a) a = alignUp off a :=
  alignUp_eq_self_of_dvd (alignUp off a) a ha (alignUp_dvd off a ha)

/-- `alignUp` is monotonic in the offset. -/
theorem alignUp_mono {o1 o2 a : Nat} (ha : 0 < a) (h : o1 ≤ o2) :
    alignUp o1 a ≤ alignUp o2 a :=
  alignUp_minimal o1 a (alignUp o2 a) ha (Nat.le_trans h (alignUp_ge o2 a ha)) (alignUp_dvd o2 a ha)

/-- Bitwise power-of-two rounding formula matches `alignUp` on powers of two (checked via `mod`). -/
theorem alignUp_eq_sub_mod (off a : Nat) (ha : 0 < a) :
    alignUp off a = (off + (a - 1)) - ((off + (a - 1)) % a) := by
  rw [alignUp_eq_mul ha]
  have hdiv := Nat.div_add_mod (off + (a - 1)) a
  have hmul : a * ((off + (a - 1)) / a) = ((off + (a - 1)) / a) * a := Nat.mul_comm _ _
  omega

/-! ============================================================================
    Part 2: C11 Struct IR, Layout Solver & Alignment / Non-Overlap Soundness
    ============================================================================ -/

/-- Maximum permitted C11 struct byte size (`1 GiB`, matching `MAX_STRUCT_BYTES` in `c11_header_emit.zed`). -/
def maxStructBytes : Nat := 1073741824

/-- Single C11 struct field specification (`arrayLen = 0` for scalar/pointer, `> 0` for fixed array `[N]`). -/
structure AbiFieldSpec where
  name     : String
  cType    : String
  size     : Nat
  align    : Nat
  arrayLen : Nat
  deriving DecidableEq, Repr

/-- Declarative C11 struct specification. -/
structure AbiStructSpec where
  name     : String
  fields   : List AbiFieldSpec
  minAlign : Nat
  deriving DecidableEq, Repr

/-- Solved C11 field placement inside a solved struct layout. -/
structure AbiFieldLayout where
  name     : String
  cType    : String
  offset   : Nat
  size     : Nat
  align    : Nat
  arrayLen : Nat
  deriving DecidableEq, Repr

/-- Solved C11 struct size, alignment, and per-field offsets. -/
structure AbiStructLayout where
  name   : String
  fields : List AbiFieldLayout
  size   : Nat
  align  : Nat
  deriving DecidableEq, Repr

/-- Fail-closed C11 struct layout validation errors. -/
inductive LayoutErr where
  | emptyStructName
  | nonPow2MinAlign
  | emptyFieldName
  | emptyFieldType
  | nonPow2FieldAlign
  | structOverflow
  deriving DecidableEq, Repr

/-- Helper to check whether `n` is a power of two using bounded halving (provably equivalent to `IsPow2`). -/
def checkPow2Aux : Nat → Nat → Bool
  | 0, _ => false
  | _ + 1, 0 => false
  | _ + 1, 1 => true
  | fuel + 1, n => if n % 2 = 0 then checkPow2Aux fuel (n / 2) else false

def checkPow2 (n : Nat) : Bool :=
  checkPow2Aux (n + 1) n

theorem checkPow2Aux_sound : ∀ fuel n, checkPow2Aux fuel n = true → IsPow2 n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n h
    simp [checkPow2Aux] at h
  | succ f ih =>
    intro n h
    match n with
    | 0 => simp [checkPow2Aux] at h
    | 1 => exact isPow2_one
    | m + 2 =>
      simp only [checkPow2Aux] at h
      split at h
      · rename_i heven
        have hhalf := ih ((m + 2) / 2) h
        rcases hhalf with ⟨k, hk⟩
        refine ⟨k + 1, ?_⟩
        have hdiv : 2 * ((m + 2) / 2) + (m + 2) % 2 = m + 2 := Nat.div_add_mod (m + 2) 2
        rw [heven, Nat.add_zero] at hdiv
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← hk, hdiv]
      · simp at h

theorem checkPow2_sound {n : Nat} (h : checkPow2 n = true) : IsPow2 n :=
  checkPow2Aux_sound (n + 1) n h

/-- Recursive accumulator matching the imperative loop in `solve_c_struct_layout`. -/
def solveFieldsAcc (off maxA : Nat) :
    List AbiFieldSpec → Except LayoutErr (Nat × Nat × List AbiFieldLayout)
  | [] => .ok (off, maxA, [])
  | f :: rest =>
    if f.name == "" then .error .emptyFieldName
    else if f.cType == "" then .error .emptyFieldType
    else if !checkPow2 f.align then .error .nonPow2FieldAlign
    else
      let ao := alignUp off f.align
      let nxt := ao + f.size
      if nxt > maxStructBytes then .error .structOverflow
      else
        let maxA' := max maxA f.align
        match solveFieldsAcc nxt maxA' rest with
        | .error e => .error e
        | .ok (endOff, finalMaxA, restLayouts) =>
          let fl : AbiFieldLayout :=
            { name := f.name, cType := f.cType, offset := ao,
              size := f.size, align := f.align, arrayLen := f.arrayLen }
          .ok (endOff, finalMaxA, fl :: restLayouts)

/-- Fail-closed C11 struct layout solver (mirrors `solve_c_struct_layout` in `c11_header_emit.zed`). -/
def solveCStructLayout (spec : AbiStructSpec) : Except LayoutErr AbiStructLayout :=
  if spec.name == "" then .error .emptyStructName
  else if !checkPow2 spec.minAlign then .error .nonPow2MinAlign
  else
    match solveFieldsAcc 0 spec.minAlign spec.fields with
    | .error e => .error e
    | .ok (endOff, finalMaxA, fls) =>
      .ok { name := spec.name, fields := fls, size := alignUp endOff finalMaxA, align := finalMaxA }

/-- Structural invariant on the list of placed fields starting at cursor `cur` and ending at `endOff`
    with maximum alignment `finalMaxA`. -/
def FieldsWellLaidOut (cur endOff finalMaxA : Nat) : List AbiFieldLayout → Prop
  | [] => cur ≤ endOff
  | f :: rest =>
    IsPow2 f.align ∧
    f.align ∣ finalMaxA ∧
    f.align ≤ finalMaxA ∧
    cur ≤ f.offset ∧
    f.align ∣ f.offset ∧
    f.offset + f.size ≤ endOff ∧
    FieldsWellLaidOut (f.offset + f.size) endOff finalMaxA rest

theorem fieldsWellLaidOut_mono_cur {c1 c2 endOff finalMaxA : Nat} {fs : List AbiFieldLayout}
    (hle : c1 ≤ c2) (h : FieldsWellLaidOut c2 endOff finalMaxA fs) :
    FieldsWellLaidOut c1 endOff finalMaxA fs := by
  cases fs with
  | nil => exact Nat.le_trans hle h
  | cons f rest =>
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h1, h2, h3, Nat.le_trans hle h4, h5, h6, h7⟩

theorem solveFieldsAcc_sound (fs : List AbiFieldSpec) :
    ∀ off maxA endOff finalMaxA fls,
      IsPow2 maxA →
      solveFieldsAcc off maxA fs = .ok (endOff, finalMaxA, fls) →
      fls.length = fs.length ∧
      off ≤ endOff ∧
      maxA ≤ finalMaxA ∧
      IsPow2 finalMaxA ∧
      FieldsWellLaidOut off endOff finalMaxA fls := by
  induction fs with
  | nil =>
    intro off maxA endOff finalMaxA fls hpow hok
    simp [solveFieldsAcc] at hok
    rcases hok with ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, Nat.le_refl _, Nat.le_refl _, hpow, Nat.le_refl _⟩
  | cons f rest ih =>
    intro off maxA endOff finalMaxA fls hpow hok
    simp only [solveFieldsAcc] at hok
    split at hok; · contradiction
    split at hok; · contradiction
    split at hok; · contradiction
    rename_i _ _ hcheck
    have hfpow : IsPow2 f.align := by
      have hbt : checkPow2 f.align = true := by
        cases hc : checkPow2 f.align
        · simp [hc] at hcheck
        · rfl
      exact checkPow2_sound hbt
    have hfpos : 0 < f.align := isPow2_pos hfpow
    split at hok; · contradiction
    cases hrec : solveFieldsAcc (alignUp off f.align + f.size) (max maxA f.align) rest with
    | error e => simp [hrec] at hok
    | ok res =>
      rcases res with ⟨eOff, fMaxA, restFls⟩
      simp [hrec] at hok
      rcases hok with ⟨rfl, rfl, rfl⟩
      have hmaxPow : IsPow2 (max maxA f.align) := isPow2_max hpow hfpow
      rcases ih (alignUp off f.align + f.size) (max maxA f.align) eOff fMaxA restFls hmaxPow hrec with
        ⟨hlen, hoffLe, hmaxLe, hfMaxPow, hwell⟩
      have haoGe : off ≤ alignUp off f.align := alignUp_ge off f.align hfpos
      have hfLeMax : f.align ≤ fMaxA := Nat.le_trans (Nat.le_max_right maxA f.align) hmaxLe
      have hfDvdMax : f.align ∣ fMaxA := isPow2_dvd_of_le hfpow hfMaxPow hfLeMax
      refine ⟨?_, ?_, ?_, hfMaxPow, ?_⟩
      · simp [hlen]
      · omega
      · exact Nat.le_trans (Nat.le_max_left maxA f.align) hmaxLe
      · exact ⟨hfpow, hfDvdMax, hfLeMax, haoGe, alignUp_dvd off f.align hfpos, hoffLe, hwell⟩

/-- Every field in a `FieldsWellLaidOut` list is aligned, power-of-two, and bounded by `endOff`. -/
theorem fieldsWellLaidOut_mem {cur endOff finalMaxA : Nat} {fs : List AbiFieldLayout}
    (h : FieldsWellLaidOut cur endOff finalMaxA fs) :
    ∀ f ∈ fs, IsPow2 f.align ∧ f.align ∣ finalMaxA ∧ f.align ≤ finalMaxA ∧
              cur ≤ f.offset ∧ f.align ∣ f.offset ∧ f.offset + f.size ≤ endOff := by
  induction fs generalizing cur with
  | nil =>
    intro f hmem
    simp at hmem
  | cons x rest ih =>
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    intro f hmem
    simp at hmem
    rcases hmem with rfl | hmemRest
    · exact ⟨h1, h2, h3, h4, h5, h6⟩
    · rcases ih h7 f hmemRest with ⟨g1, g2, g3, g4, g5, g6⟩
      exact ⟨g1, g2, g3, by omega, g5, g6⟩

/-- Pairwise non-overlap: for any two field indices `i < j`, field `i` ends at or before field `j` starts. -/
theorem fieldsWellLaidOut_nonoverlap {cur endOff finalMaxA : Nat} {fs : List AbiFieldLayout}
    (h : FieldsWellLaidOut cur endOff finalMaxA fs) :
    ∀ (i j : Nat) (hi : i < fs.length) (hj : j < fs.length),
      i < j → fs[i].offset + fs[i].size ≤ fs[j].offset := by
  induction fs generalizing cur with
  | nil =>
    intro i _ hi
    simp at hi
  | cons x rest ih =>
    rcases h with ⟨_, _, _, _, _, _, hrest⟩
    intro i j hi hj hij
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have hj' : j' < rest.length := by simp at hj; omega
        have hmem : rest[j'] ∈ rest := List.getElem_mem hj'
        rcases fieldsWellLaidOut_mem hrest rest[j'] hmem with ⟨_, _, _, hcurLe, _, _⟩
        exact hcurLe
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        have hi' : i' < rest.length := by simp at hi; omega
        have hj' : j' < rest.length := by simp at hj; omega
        exact ih hrest i' j' hi' hj' (by omega)

/-- Complete soundness of `solveCStructLayout`:
    1. Field count is preserved.
    2. Struct alignment is a power of two `≥ spec.minAlign`.
    3. Struct size is a multiple of struct alignment (`lay.align ∣ lay.size`).
    4. Every field has power-of-two alignment dividing both `lay.align` and its own `offset`.
    5. Every field fits strictly within `[0, lay.size)`.
    6. Any two distinct fields `i < j` are strictly non-overlapping (`f_i.offset + f_i.size ≤ f_j.offset`). -/
theorem solveCStructLayout_sound (spec : AbiStructSpec) (lay : AbiStructLayout)
    (hok : solveCStructLayout spec = .ok lay) :
    lay.fields.length = spec.fields.length ∧
    IsPow2 lay.align ∧
    spec.minAlign ≤ lay.align ∧
    lay.align ∣ lay.size ∧
    (∀ f ∈ lay.fields,
      IsPow2 f.align ∧ f.align ∣ lay.align ∧ f.align ∣ f.offset ∧ f.offset + f.size ≤ lay.size) ∧
    (∀ (i j : Nat) (hi : i < lay.fields.length) (hj : j < lay.fields.length),
      i < j → lay.fields[i].offset + lay.fields[i].size ≤ lay.fields[j].offset) := by
  unfold solveCStructLayout at hok
  split at hok; · contradiction
  split at hok; · contradiction
  rename_i _ hminCheck
  have hminPow : IsPow2 spec.minAlign := by
    have hbt : checkPow2 spec.minAlign = true := by
      cases hc : checkPow2 spec.minAlign
      · simp [hc] at hminCheck
      · rfl
    exact checkPow2_sound hbt
  cases hacc : solveFieldsAcc 0 spec.minAlign spec.fields with
  | error e => simp [hacc] at hok
  | ok res =>
    rcases res with ⟨endOff, finalMaxA, fls⟩
    simp [hacc] at hok
    rcases hok with rfl
    rcases solveFieldsAcc_sound spec.fields 0 spec.minAlign endOff finalMaxA fls hminPow hacc with
      ⟨hlen, _, hminLe, halignPow, hwell⟩
    have halignPos : 0 < finalMaxA := isPow2_pos halignPow
    have hsizeGe : endOff ≤ alignUp endOff finalMaxA := alignUp_ge endOff finalMaxA halignPos
    refine ⟨hlen, halignPow, hminLe, alignUp_dvd endOff finalMaxA halignPos, ?_, ?_⟩
    · intro f hmem
      rcases fieldsWellLaidOut_mem hwell f hmem with ⟨hfPow, hfDvdA, _, _, hfDvdOff, hfEnd⟩
      exact ⟨hfPow, hfDvdA, hfDvdOff, Nat.le_trans hfEnd hsizeGe⟩
    · exact fieldsWellLaidOut_nonoverlap hwell

/-- **Array Stride Alignment Theorem**:
    If `struct S` has a solved layout `lay` and an array `struct S arr[N]` starts at a base address
    aligned to `lay.align`, then EVERY element `arr[k]` and EVERY field `arr[k].f` is naturally
    aligned to `f.align`, and element byte ranges `[base + k * lay.size, base + (k+1) * lay.size)`
    are pairwise disjoint. -/
theorem c11_array_stride_alignment_sound (spec : AbiStructSpec) (lay : AbiStructLayout)
    (hok : solveCStructLayout spec = .ok lay)
    (base : Nat) (hbase : lay.align ∣ base) :
    (∀ (k : Nat) (f : AbiFieldLayout), f ∈ lay.fields →
      f.align ∣ (base + k * lay.size + f.offset)) ∧
    (∀ (k1 k2 : Nat), k1 < k2 →
      base + k1 * lay.size + lay.size ≤ base + k2 * lay.size) := by
  rcases solveCStructLayout_sound spec lay hok with ⟨_, _, _, hsizeDvd, hfields, _⟩
  constructor
  · intro k f hmem
    rcases hfields f hmem with ⟨_, hfDvdA, hfDvdOff, _⟩
    have hbaseF : f.align ∣ base := Nat.dvd_trans hfDvdA hbase
    have hsizeF : f.align ∣ lay.size := Nat.dvd_trans hfDvdA hsizeDvd
    have hstrideF : f.align ∣ k * lay.size := Nat.dvd_mul_left_of_dvd hsizeF k
    exact Nat.dvd_add (Nat.dvd_add hbaseF hstrideF) hfDvdOff
  · intro k1 k2 hlt
    have hle : k1 + 1 ≤ k2 := hlt
    have hmul : (k1 + 1) * lay.size ≤ k2 * lay.size := Nat.mul_le_mul_right lay.size hle
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

/-! ============================================================================
    Part 2b: Kernel Verification of Canonical Zed Wire Structs (64-Byte Headers)
    ============================================================================ -/

/-- Canonical 64-byte shared-memory ring header (`shm_ring_hdr_struct_spec` in `c11_header_emit.zed`). -/
def shmRingHdrSpec : AbiStructSpec :=
  { name := "zed_shm_ring_hdr"
    minAlign := 8
    fields :=
      [ { name := "magic",           cType := "uint32_t", size := 4,  align := 4, arrayLen := 0 }
      , { name := "version",         cType := "uint32_t", size := 4,  align := 4, arrayLen := 0 }
      , { name := "capacity_bytes",  cType := "uint32_t", size := 4,  align := 4, arrayLen := 0 }
      , { name := "max_frame_bytes", cType := "uint32_t", size := 4,  align := 4, arrayLen := 0 }
      , { name := "head",            cType := "uint64_t", size := 8,  align := 8, arrayLen := 0 }
      , { name := "tail",            cType := "uint64_t", size := 8,  align := 8, arrayLen := 0 }
      , { name := "abi_hash_bytes",  cType := "uint8_t",  size := 32, align := 1, arrayLen := 32 } ] }

/-- Canonical 64-byte IPC frame header (`ipc_frame_hdr_struct_spec` in `c11_header_emit.zed`). -/
def ipcFrameHdrSpec : AbiStructSpec :=
  { name := "zed_ipc_frame_hdr"
    minAlign := 8
    fields :=
      [ { name := "magic",         cType := "uint32_t", size := 4,  align := 4, arrayLen := 0 }
      , { name := "version",       cType := "uint32_t", size := 4,  align := 4, arrayLen := 0 }
      , { name := "opcode",        cType := "uint32_t", size := 4,  align := 4, arrayLen := 0 }
      , { name := "flags",         cType := "uint32_t", size := 4,  align := 4, arrayLen := 0 }
      , { name := "seq",           cType := "uint64_t", size := 8,  align := 8, arrayLen := 0 }
      , { name := "payload_len",   cType := "uint32_t", size := 4,  align := 4, arrayLen := 0 }
      , { name := "reserved",      cType := "uint32_t", size := 4,  align := 4, arrayLen := 0 }
      , { name := "blake3_digest", cType := "uint8_t",  size := 32, align := 1, arrayLen := 32 } ] }

theorem shmRingHdrSpec_layout_exact :
    ∃ lay, solveCStructLayout shmRingHdrSpec = .ok lay ∧
      lay.size = 64 ∧ lay.align = 8 ∧
      lay.fields.map (·.offset) = [0, 4, 8, 12, 16, 24, 32] := by
  refine ⟨_, rfl, by decide, by decide, by decide⟩

theorem ipcFrameHdrSpec_layout_exact :
    ∃ lay, solveCStructLayout ipcFrameHdrSpec = .ok lay ∧
      lay.size = 64 ∧ lay.align = 8 ∧
      lay.fields.map (·.offset) = [0, 4, 8, 12, 16, 24, 28, 32] := by
  refine ⟨_, rfl, by decide, by decide, by decide⟩

/-! ============================================================================
    Part 3: Explicit Padding Materialization, Zeroed-Padding Confidentiality &
            `_Static_assert` ABI Parity
    ============================================================================ -/

/-- A materialized C11 struct member: either a real field or an explicit `uint8_t _pad[len]` array. -/
inductive C11Member where
  | field (f : AbiFieldLayout)
  | pad   (offset len : Nat)
  deriving DecidableEq, Repr

def C11Member.offset : C11Member → Nat
  | .field f  => f.offset
  | .pad o _  => o

def C11Member.size : C11Member → Nat
  | .field f  => f.size
  | .pad _ l  => l

/-- Emits explicit interior padding members between fields (mirrors `emit_struct_c11_with_asserts`). -/
def emitMembersLoop (cur : Nat) : List AbiFieldLayout → List C11Member × Nat
  | [] => ([], cur)
  | f :: rest =>
    let (restMs, endCur) := emitMembersLoop (f.offset + f.size) rest
    if f.offset > cur then
      (.pad cur (f.offset - cur) :: .field f :: restMs, endCur)
    else
      (.field f :: restMs, endCur)

/-- Emits the complete C11 member sequence including explicit interior and tail padding. -/
def emitC11Members (lay : AbiStructLayout) : List C11Member :=
  let (body, cur) := emitMembersLoop 0 lay.fields
  if lay.size > cur then
    body ++ [.pad cur (lay.size - cur)]
  else
    body

/-- Contiguous byte-range partition predicate: members tile `[start, finish)` with zero gaps
    and zero overlaps, and every explicit padding member has strictly positive length (`len > 0`,
    required by ISO C11 which forbids zero-length arrays `uint8_t _pad[0]`). -/
def MembersPartition (start finish : Nat) : List C11Member → Prop
  | [] => start = finish
  | m :: rest =>
    m.offset = start ∧
    (∀ o l, m = .pad o l → 0 < l) ∧
    MembersPartition (start + m.size) finish rest

theorem membersPartition_append {s mid f : Nat} {ms1 ms2 : List C11Member}
    (h1 : MembersPartition s mid ms1) (h2 : MembersPartition mid f ms2) :
    MembersPartition s f (ms1 ++ ms2) := by
  induction ms1 generalizing s with
  | nil =>
    simp only [MembersPartition] at h1
    subst h1
    exact h2
  | cons m rest ih =>
    rcases h1 with ⟨hoff, hpad, hrest⟩
    exact ⟨hoff, hpad, ih hrest⟩

theorem emitMembersLoop_partition (cur endOff finalMaxA : Nat) (fs : List AbiFieldLayout)
    (hwell : FieldsWellLaidOut cur endOff finalMaxA fs) :
    let res := emitMembersLoop cur fs
    res.2 ≤ endOff ∧ MembersPartition cur res.2 res.1 := by
  induction fs generalizing cur with
  | nil =>
    simp [emitMembersLoop, MembersPartition]
    exact hwell
  | cons f rest ih =>
    rcases hwell with ⟨_, _, _, hcurLe, _, _, hrest⟩
    rcases ih (f.offset + f.size) hrest with ⟨hendLe, hpart⟩
    simp only [emitMembersLoop]
    split
    · rename_i hgt
      refine ⟨hendLe, ?_⟩
      refine ⟨rfl, ?_, ?_⟩
      · intro o l heq
        cases heq
        omega
      · simp only [C11Member.size]
        have hadd : cur + (f.offset - cur) = f.offset := by omega
        rw [hadd]
        exact ⟨rfl, (fun _ _ heq => nomatch heq), hpart⟩
    · rename_i hnotgt
      have heqCur : f.offset = cur := by omega
      refine ⟨hendLe, ?_⟩
      refine ⟨heqCur, (fun _ _ heq => nomatch heq), ?_⟩
      simp only [C11Member.size]
      rw [← heqCur]
      exact hpart

/-- **Total Byte-Length Sum Theorem**: The sum of member sizes in a partition equals `finish - start`. -/
def sumMemberSizes : List C11Member → Nat
  | [] => 0
  | m :: rest => m.size + sumMemberSizes rest

theorem membersPartition_sum {s f : Nat} {ms : List C11Member}
    (h : MembersPartition s f ms) : s + sumMemberSizes ms = f := by
  induction ms generalizing s with
  | nil =>
    simp [MembersPartition] at h
    simp [sumMemberSizes, h]
  | cons m rest ih =>
    rcases h with ⟨_, _, hrest⟩
    have hsub := ih hrest
    simp only [sumMemberSizes]
    omega

/-- **Complete Explicit Padding Partition Theorem**:
    For every solved C11 struct layout `lay`, `emitC11Members lay` partitions `[0, lay.size)`
    contiguously with zero gaps, zero overlaps, zero `uint8_t _pad[0]` members, and exact total
    byte sum `sumMemberSizes (emitC11Members lay) = lay.size`. -/
theorem emitC11Members_partition_sound (spec : AbiStructSpec) (lay : AbiStructLayout)
    (hok : solveCStructLayout spec = .ok lay) :
    MembersPartition 0 lay.size (emitC11Members lay) ∧
    sumMemberSizes (emitC11Members lay) = lay.size := by
  unfold solveCStructLayout at hok
  split at hok; · contradiction
  split at hok; · contradiction
  rename_i _ hminCheck
  have hminPow : IsPow2 spec.minAlign := by
    have hbt : checkPow2 spec.minAlign = true := by
      cases hc : checkPow2 spec.minAlign
      · simp [hc] at hminCheck
      · rfl
    exact checkPow2_sound hbt
  cases hacc : solveFieldsAcc 0 spec.minAlign spec.fields with
  | error e => simp [hacc] at hok
  | ok res =>
    rcases res with ⟨endOff, finalMaxA, fls⟩
    simp [hacc] at hok
    rcases hok with rfl
    rcases solveFieldsAcc_sound spec.fields 0 spec.minAlign endOff finalMaxA fls hminPow hacc with
      ⟨_, _, _, halignPow, hwell⟩
    have halignPos : 0 < finalMaxA := isPow2_pos halignPow
    have hsizeGe : endOff ≤ alignUp endOff finalMaxA := alignUp_ge endOff finalMaxA halignPos
    have hloop := emitMembersLoop_partition 0 endOff finalMaxA fls hwell
    rcases hloop with ⟨hcurLeEnd, hbodyPart⟩
    have hpart : MembersPartition 0 (alignUp endOff finalMaxA)
        (emitC11Members { name := spec.name, fields := fls,
                          size := alignUp endOff finalMaxA, align := finalMaxA }) := by
      unfold emitC11Members
      simp only []
      split
      · rename_i hgt
        apply membersPartition_append hbodyPart
        refine ⟨rfl, ?_, ?_⟩
        · intro o l heq; cases heq; omega
        · simp only [C11Member.size, MembersPartition]
          omega
      · rename_i hnotgt
        have heq : (emitMembersLoop 0 fls).2 = alignUp endOff finalMaxA := by omega
        rw [← heq]
        exact hbodyPart
    refine ⟨hpart, ?_⟩
    have hsum := membersPartition_sum hpart
    simpa [Nat.zero_add] using hsum

/-- Byte-level memory model for marshaling and zeroed-padding confidentiality. -/
abbrev ByteMem := Nat → UInt8

/-- Returns `true` iff byte offset `b` falls inside member `m`'s byte interval `[offset, offset + size)`. -/
def byteInMember (b : Nat) (m : C11Member) : Bool :=
  decide (m.offset ≤ b ∧ b < m.offset + m.size)

/-- Zeroes every byte covered by explicit `.pad` members in `ms`, leaving field bytes intact. -/
def zeroPadBytes (ms : List C11Member) (mem : ByteMem) : ByteMem :=
  fun b => if ms.any (fun m => match m with | .pad _ _ => byteInMember b m | .field _ => false)
           then 0 else mem b

/-- Every byte in `[start, finish)` belongs to some member of a `MembersPartition`. -/
theorem membersPartition_covers_every_byte {s f : Nat} {ms : List C11Member}
    (h : MembersPartition s f ms) (b : Nat) (hb1 : s ≤ b) (hb2 : b < f) :
    ∃ m ∈ ms, m.offset ≤ b ∧ b < m.offset + m.size := by
  induction ms generalizing s with
  | nil =>
    simp [MembersPartition] at h
    omega
  | cons m rest ih =>
    rcases h with ⟨hoff, _, hrest⟩
    by_cases hlt : b < s + m.size
    · exact ⟨m, List.Mem.head _, by omega, by omega⟩
    · have hge : s + m.size ≤ b := Nat.le_of_not_lt hlt
      rcases ih hrest hge with ⟨m', hm', h1, h2⟩
      exact ⟨m', List.Mem.tail _ hm', h1, h2⟩

/-- **Zeroed-Padding Confidentiality Theorem**:
    After `zeroPadBytes (emitC11Members lay) mem`, every byte `b < lay.size` that belongs to any
    explicit padding member is guaranteed to be `0` (zero uninitialized stack/heap leakage across
    the C11 FFI boundary). -/
theorem zeroPadBytes_zeroes_all_padding (ms : List C11Member) (mem : ByteMem)
    (b o l : Nat) (hmem : C11Member.pad o l ∈ ms) (h1 : o ≤ b) (h2 : b < o + l) :
    zeroPadBytes ms mem b = 0 := by
  unfold zeroPadBytes
  have hany : ms.any (fun m => match m with | .pad _ _ => byteInMember b m | .field _ => false) = true := by
    rw [List.any_eq_true]
    refine ⟨C11Member.pad o l, hmem, ?_⟩
    simp [byteInMember, C11Member.offset, C11Member.size, h1, h2]
  simp [hany]

/-- `_Static_assert` ABI parity check emitted by `emit_struct_c11_with_asserts`:
    `sizeof(struct S) == lay.size`, `_Alignof(struct S) == lay.align`, and
    `offsetof(struct S, f_i) == lay.fields[i].offset` for every field `i`. -/
def StaticAssertsHold (lay : AbiStructLayout) (cSize cAlign : Nat) (cOffsets : List Nat) : Prop :=
  cSize = lay.size ∧ cAlign = lay.align ∧ cOffsets = lay.fields.map (·.offset)

/-- **C11 `_Static_assert` ABI Parity Theorem**:
    If a C11 compiler validates the emitted `_Static_assert` checks, then the C11 layout's size,
    alignment, and every field's byte interval `[cOffset_i, cOffset_i + size_i)` are identical to
    Zed's solved layout and lie strictly within `[0, cSize)`. -/
theorem c11_static_assert_abi_parity (spec : AbiStructSpec) (lay : AbiStructLayout)
    (hok : solveCStructLayout spec = .ok lay)
    (cSize cAlign : Nat) (cOffsets : List Nat)
    (hassert : StaticAssertsHold lay cSize cAlign cOffsets) :
    cSize = lay.size ∧
    cAlign = lay.align ∧
    cAlign ∣ cSize ∧
    cOffsets.length = lay.fields.length ∧
    ∀ (i : Nat) (hi : i < lay.fields.length) (hci : i < cOffsets.length),
      cOffsets[i] = lay.fields[i].offset ∧
      lay.fields[i].align ∣ cOffsets[i] ∧
      cOffsets[i] + lay.fields[i].size ≤ cSize := by
  rcases hassert with ⟨hsz, hal, hoff⟩
  rcases solveCStructLayout_sound spec lay hok with ⟨_, _, _, hdvd, hfields, _⟩
  refine ⟨hsz, hal, by rw [hsz, hal]; exact hdvd, by simp [hoff], ?_⟩
  intro i hi hci
  have heq : cOffsets[i] = lay.fields[i].offset := by
    subst hoff
    simp
  have hmem : lay.fields[i] ∈ lay.fields := List.getElem_mem hi
  rcases hfields lay.fields[i] hmem with ⟨_, _, hfDvdOff, hfEnd⟩
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]; exact hfDvdOff
  · rw [heq, hsz]; exact hfEnd

/-! ============================================================================
    Part 4: Ownership Boundary, Borrowing, `consumes`, `held`/`handedBack`,
            `keeps` DAG & `@cryptosafe` Isolation Soundness
    ============================================================================ -/

/-- Ownership lifecycle state of a handle crossing or residing at the C11 FFI boundary
    (mirrors `design/05-compilation-and-runtime/06-ffi-and-interoperability.md` §3). -/
inductive OwnershipState where
  | zedOwned
  | borrowedDuringCall
  | foreignHeld (holderId : Nat)
  | transferredOut
  | released
  deriving DecidableEq, Repr

/-- Metadata tracked per handle at the FFI ownership boundary. -/
structure HandleRecord where
  state       : OwnershipState
  isSecret    : Bool
  keepsTarget : Option Nat
  deriving DecidableEq, Repr

/-- Global ownership boundary state across all handles and the linear release log. -/
structure BoundaryState where
  handles      : Nat → Option HandleRecord
  releaseLog   : List Nat
  inCryptosafe : Bool

/-- Fail-closed ownership boundary errors. -/
inductive BoundaryErr where
  | cryptosafeSecretForbidden
  | unknownHandle
  | invalidState
  | doubleFree
  | keptByLiveChild
  | holdsLiveBuffers
  | holderNotLive
  deriving DecidableEq, Repr

/-- Pointwise function update on handle maps. -/
def updateHandle (m : Nat → Option HandleRecord) (hid : Nat) (rec : HandleRecord) :
    Nat → Option HandleRecord :=
  fun k => if k = hid then some rec else m k

/-- Returns `true` iff handle `hid` exists and is not yet `.released`. -/
def isLiveHandle (st : BoundaryState) (hid : Nat) : Prop :=
  ∃ rec, st.handles hid = some rec ∧ rec.state ≠ .released

/-- **Master Ownership Boundary Invariant (`BoundaryInv`)**:
    1. `releaseLog` has no duplicates (no double-free ever recorded).
    2. A handle is in `releaseLog` iff its state is `.released`.
    3. **Zero `@cryptosafe` secret crossing**: no secret handle is ever `borrowedDuringCall`,
       `foreignHeld _`, or `transferredOut`.
    4. **`keeps` DAG safety**: no live handle `child` keeps a `.released` parent.
    5. **`held(by: holder)` safety**: no buffer is `foreignHeld holder` for a `.released` or
       non-existent holder. -/
structure BoundaryInv (st : BoundaryState) : Prop where
  nodupRelease : st.releaseLog.Nodup
  releasedIffLog : ∀ hid, hid ∈ st.releaseLog ↔ ∃ rec, st.handles hid = some rec ∧ rec.state = .released
  noSecretCrossing : ∀ hid rec, st.handles hid = some rec → rec.isSecret = true →
    rec.state = .zedOwned ∨ rec.state = .released
  keepsParentLive : ∀ child rec parent,
    st.handles child = some rec → rec.state ≠ .released → rec.keepsTarget = some parent →
    isLiveHandle st parent
  heldHolderLive : ∀ buf rec holder,
    st.handles buf = some rec → rec.state = .foreignHeld holder →
    isLiveHandle st holder

/-- Empty initial boundary state satisfies `BoundaryInv`. -/
def emptyBoundaryState (inCrypto : Bool) : BoundaryState :=
  { handles := fun _ => none, releaseLog := [], inCryptosafe := inCrypto }

theorem emptyBoundaryState_inv (inCrypto : Bool) : BoundaryInv (emptyBoundaryState inCrypto) where
  nodupRelease := List.nodup_nil
  releasedIffLog := by intro hid; simp [emptyBoundaryState]
  noSecretCrossing := by intro hid rec h; simp [emptyBoundaryState] at h
  keepsParentLive := by intro c rec p h; simp [emptyBoundaryState] at h
  heldHolderLive := by intro b rec hld h; simp [emptyBoundaryState] at h

/-- Guard checking whether a handle is permitted to cross the C11 FFI boundary. -/
def checkCrossingAllowed (st : BoundaryState) (rec : HandleRecord) : Except BoundaryErr Unit :=
  if st.inCryptosafe || rec.isSecret then .error .cryptosafeSecretForbidden else .ok ()

/-- Enter a `@borrowed` foreign call: transitions `zedOwned → borrowedDuringCall`. -/
def enterBorrowedCall (st : BoundaryState) (hid : Nat) : Except BoundaryErr BoundaryState :=
  match st.handles hid with
  | none => .error .unknownHandle
  | some rec =>
    match checkCrossingAllowed st rec with
    | .error e => .error e
    | .ok () =>
      if rec.state = .zedOwned then
        .ok { st with handles := updateHandle st.handles hid { rec with state := .borrowedDuringCall } }
      else .error .invalidState

/-- Exit a `@borrowed` foreign call: transitions `borrowedDuringCall → zedOwned` (never freed by C). -/
def exitBorrowedCall (st : BoundaryState) (hid : Nat) : Except BoundaryErr BoundaryState :=
  match st.handles hid with
  | none => .error .unknownHandle
  | some rec =>
    if rec.state = .borrowedDuringCall then
      .ok { st with handles := updateHandle st.handles hid { rec with state := .zedOwned } }
    else .error .invalidState

/-- `with consumes()`: transfers ownership out to C (`zedOwned → transferredOut`), ending Zed's release obligation. -/
def applyConsumes (st : BoundaryState) (hid : Nat) : Except BoundaryErr BoundaryState :=
  match st.handles hid with
  | none => .error .unknownHandle
  | some rec =>
    match checkCrossingAllowed st rec with
    | .error e => .error e
    | .ok () =>
      if rec.state = .zedOwned then
        .ok { st with handles := updateHandle st.handles hid { rec with state := .transferredOut } }
      else .error .invalidState

/-- `with consumes(unless: isErr)`: transfers ownership out on success (`isErr = false`),
    or retains `zedOwned` if the foreign call returns the error sentinel (`isErr = true`). -/
def applyConsumesUnlessErr (st : BoundaryState) (hid : Nat) (isErr : Bool) :
    Except BoundaryErr BoundaryState :=
  match st.handles hid with
  | none => .error .unknownHandle
  | some rec =>
    match checkCrossingAllowed st rec with
    | .error e => .error e
    | .ok () =>
      if rec.state = .zedOwned then
        if isErr then .ok st
        else .ok { st with handles := updateHandle st.handles hid { rec with state := .transferredOut } }
      else .error .invalidState

/-- `with held(by: holder)`: pins a `zedOwned` buffer under a live foreign holder (`zedOwned → foreignHeld holder`). -/
def applyHeldBy (st : BoundaryState) (bufId holderId : Nat) : Except BoundaryErr BoundaryState :=
  match st.handles bufId, st.handles holderId with
  | none, _ => .error .unknownHandle
  | _, none => .error .holderNotLive
  | some bufRec, some holderRec =>
    match checkCrossingAllowed st bufRec with
    | .error e => .error e
    | .ok () =>
      if bufRec.state = .zedOwned then
        if holderRec.state = .released then .error .holderNotLive
        else .ok { st with handles := updateHandle st.handles bufId { bufRec with state := .foreignHeld holderId } }
      else .error .invalidState

/-- `with handedBack()`: returns a `foreignHeld holderId` buffer back to `zedOwned` (e.g., `io_uring` completion). -/
def applyHandedBack (st : BoundaryState) (bufId holderId : Nat) : Except BoundaryErr BoundaryState :=
  match st.handles bufId with
  | none => .error .unknownHandle
  | some bufRec =>
    if bufRec.state = .foreignHeld holderId then
      .ok { st with handles := updateHandle st.handles bufId { bufRec with state := .zedOwned } }
    else .error .invalidState

/-- Helper lemma: updating a single live handle to another non-released state preserves `isLiveHandle` everywhere. -/
theorem isLiveHandle_update_nonReleased {st : BoundaryState} {hid target : Nat}
    {oldRec newRec : HandleRecord}
    (hold : st.handles hid = some oldRec)
    (hnewLive : newRec.state ≠ .released)
    (hlive : isLiveHandle st target) :
    isLiveHandle { st with handles := updateHandle st.handles hid newRec } target := by
  have _ := hold
  rcases hlive with ⟨r, hr, hrLive⟩
  by_cases heq : target = hid
  · subst heq
    exact ⟨newRec, by simp [updateHandle], hnewLive⟩
  · exact ⟨r, by simp [updateHandle, heq, hr], hrLive⟩

/-- Generic preservation lemma for non-releasing state transitions on a single handle. -/
theorem update_live_state_preserves_inv {st : BoundaryState} (hinv : BoundaryInv st)
    {hid : Nat} {rec : HandleRecord} {newState : OwnershipState}
    (hget : st.handles hid = some rec)
    (holdLive : rec.state ≠ .released)
    (hnewLive : newState ≠ .released)
    (hsecret : rec.isSecret = true → newState = .zedOwned ∨ newState = .released)
    (hholder : ∀ hld, newState = .foreignHeld hld → isLiveHandle st hld) :
    BoundaryInv { st with handles := updateHandle st.handles hid { rec with state := newState } } := by
  refine
    { nodupRelease := hinv.nodupRelease
      releasedIffLog := ?_
      noSecretCrossing := ?_
      keepsParentLive := ?_
      heldHolderLive := ?_ }
  · intro k
    rw [hinv.releasedIffLog k]
    constructor
    · rintro ⟨r, hr, hrRel⟩
      by_cases heq : k = hid
      · subst heq
        rw [hget] at hr; cases hr; exact absurd hrRel holdLive
      · exact ⟨r, by simp [updateHandle, heq, hr], hrRel⟩
    · rintro ⟨r, hr, hrRel⟩
      by_cases heq : k = hid
      · subst heq
        simp [updateHandle] at hr
        subst hr
        exact absurd hrRel hnewLive
      · simp [updateHandle, heq] at hr
        exact ⟨r, hr, hrRel⟩
  · intro k r hr hsec
    by_cases heq : k = hid
    · subst heq
      simp [updateHandle] at hr
      subst hr
      exact hsecret hsec
    · simp [updateHandle, heq] at hr
      exact hinv.noSecretCrossing k r hr hsec
  · intro c r p hr hrLive hkeeps
    have hparentLive : isLiveHandle st p := by
      by_cases heq : c = hid
      · subst heq
        simp [updateHandle] at hr
        subst hr
        exact hinv.keepsParentLive c rec p hget holdLive hkeeps
      · simp [updateHandle, heq] at hr
        exact hinv.keepsParentLive c r p hr hrLive hkeeps
    exact isLiveHandle_update_nonReleased hget hnewLive hparentLive
  · intro b r hld hr hheld
    have hldLive : isLiveHandle st hld := by
      by_cases heq : b = hid
      · subst heq
        simp [updateHandle] at hr
        subst hr
        exact hholder hld hheld
      · simp [updateHandle, heq] at hr
        exact hinv.heldHolderLive b r hld hr hheld
    exact isLiveHandle_update_nonReleased hget hnewLive hldLive

theorem enterBorrowedCall_preserves_inv {st st' : BoundaryState} {hid : Nat}
    (hinv : BoundaryInv st) (hok : enterBorrowedCall st hid = .ok st') :
    BoundaryInv st' := by
  unfold enterBorrowedCall at hok
  cases hget : st.handles hid with
  | none => simp [hget] at hok
  | some rec =>
    simp [hget] at hok
    unfold checkCrossingAllowed at hok
    split at hok; · contradiction
    rename_i hnotSec
    have hsecFalse : rec.isSecret = false := by
      cases hs : rec.isSecret
      · rfl
      · simp [hs] at hnotSec
    split at hok
    · rename_i hzed
      simp at hok
      subst hok
      exact update_live_state_preserves_inv hinv hget
        (by rw [hzed]; decide) (by decide)
        (by intro hs; rw [hsecFalse] at hs; contradiction)
        (by intro hld h; cases h)
    · contradiction

theorem exitBorrowedCall_preserves_inv {st st' : BoundaryState} {hid : Nat}
    (hinv : BoundaryInv st) (hok : exitBorrowedCall st hid = .ok st') :
    BoundaryInv st' := by
  unfold exitBorrowedCall at hok
  cases hget : st.handles hid with
  | none => simp [hget] at hok
  | some rec =>
    simp [hget] at hok
    split at hok
    · rename_i hbor
      simp at hok
      subst hok
      exact update_live_state_preserves_inv hinv hget
        (by rw [hbor]; decide) (by decide)
        (by intro _; left; rfl)
        (by intro hld h; cases h)
    · contradiction

/-- **Strict Borrowing Round-Trip Theorem**:
    Entering and exiting a `@borrowed` call on a non-secret `zedOwned` handle restores the exact
    `zedOwned` state with zero releases performed by C. -/
theorem borrow_roundtrip_restores_zedOwned (st : BoundaryState) (hid : Nat) (rec : HandleRecord)
    (hcrypto : st.inCryptosafe = false)
    (hget : st.handles hid = some rec)
    (hsec : rec.isSecret = false)
    (hzed : rec.state = .zedOwned) :
    ∃ st1 st2,
      enterBorrowedCall st hid = .ok st1 ∧
      exitBorrowedCall st1 hid = .ok st2 ∧
      st2.handles hid = some rec ∧
      st2.releaseLog = st.releaseLog := by
  let st1 : BoundaryState :=
    { st with handles := updateHandle st.handles hid { rec with state := .borrowedDuringCall } }
  let st2 : BoundaryState :=
    { st1 with handles := updateHandle st1.handles hid { rec with state := .zedOwned } }
  refine ⟨st1, st2, ?_, ?_, ?_, rfl⟩
  · simp [st1, enterBorrowedCall, hget, checkCrossingAllowed, hcrypto, hsec, hzed]
  · simp [st1, st2, exitBorrowedCall, updateHandle]
  · simp [st2, updateHandle]
    cases rec
    simp_all

theorem applyConsumes_preserves_inv {st st' : BoundaryState} {hid : Nat}
    (hinv : BoundaryInv st) (hok : applyConsumes st hid = .ok st') :
    BoundaryInv st' ∧ (∃ rec, st'.handles hid = some rec ∧ rec.state = .transferredOut) := by
  unfold applyConsumes at hok
  cases hget : st.handles hid with
  | none => simp [hget] at hok
  | some rec =>
    simp [hget] at hok
    unfold checkCrossingAllowed at hok
    split at hok; · contradiction
    rename_i hnotSec
    have hsecFalse : rec.isSecret = false := by
      cases hs : rec.isSecret
      · rfl
      · simp [hs] at hnotSec
    split at hok
    · rename_i hzed
      simp at hok
      subst hok
      refine ⟨?_, ⟨{ rec with state := .transferredOut }, by simp [updateHandle], rfl⟩⟩
      exact update_live_state_preserves_inv hinv hget
        (by rw [hzed]; decide) (by decide)
        (by intro hs; rw [hsecFalse] at hs; contradiction)
        (by intro hld h; cases h)
    · contradiction

theorem applyConsumesUnlessErr_preserves_inv {st st' : BoundaryState} {hid : Nat} {isErr : Bool}
    (hinv : BoundaryInv st) (hok : applyConsumesUnlessErr st hid isErr = .ok st') :
    BoundaryInv st' ∧
    (isErr = true → st' = st) ∧
    (isErr = false → ∃ rec, st'.handles hid = some rec ∧ rec.state = .transferredOut) := by
  unfold applyConsumesUnlessErr at hok
  cases hget : st.handles hid with
  | none => simp [hget] at hok
  | some rec =>
    simp [hget] at hok
    unfold checkCrossingAllowed at hok
    split at hok; · contradiction
    rename_i hnotSec
    have hsecFalse : rec.isSecret = false := by
      cases hs : rec.isSecret
      · rfl
      · simp [hs] at hnotSec
    split at hok
    · rename_i hzed
      cases isErr with
      | true =>
        simp at hok
        subst hok
        exact ⟨hinv, fun _ => rfl, fun h => by contradiction⟩
      | false =>
        simp at hok
        subst hok
        refine ⟨?_, fun h => by contradiction, fun _ => ⟨{ rec with state := .transferredOut }, by simp [updateHandle], rfl⟩⟩
        exact update_live_state_preserves_inv hinv hget
          (by rw [hzed]; decide) (by decide)
          (by intro hs; rw [hsecFalse] at hs; contradiction)
          (by intro hld h; cases h)
    · contradiction

theorem applyHeldBy_preserves_inv {st st' : BoundaryState} {bufId holderId : Nat}
    (hinv : BoundaryInv st) (hok : applyHeldBy st bufId holderId = .ok st') :
    BoundaryInv st' := by
  unfold applyHeldBy at hok
  cases hbuf : st.handles bufId with
  | none => simp [hbuf] at hok
  | some bufRec =>
    cases hhld : st.handles holderId with
    | none => simp [hbuf, hhld] at hok
    | some holderRec =>
      simp [hbuf, hhld] at hok
      unfold checkCrossingAllowed at hok
      split at hok; · contradiction
      rename_i hnotSec
      have hsecFalse : bufRec.isSecret = false := by
        cases hs : bufRec.isSecret
        · rfl
        · simp [hs] at hnotSec
      split at hok
      · rename_i hzed
        split at hok; · contradiction
        rename_i hhldLive
        simp at hok
        subst hok
        exact update_live_state_preserves_inv hinv hbuf
          (by rw [hzed]; decide) (by intro h; cases h)
          (by intro hs; rw [hsecFalse] at hs; contradiction)
          (by intro hld heq; cases heq; exact ⟨holderRec, hhld, hhldLive⟩)
      · contradiction

theorem applyHandedBack_preserves_inv {st st' : BoundaryState} {bufId holderId : Nat}
    (hinv : BoundaryInv st) (hok : applyHandedBack st bufId holderId = .ok st') :
    BoundaryInv st' := by
  unfold applyHandedBack at hok
  cases hbuf : st.handles bufId with
  | none => simp [hbuf] at hok
  | some bufRec =>
    simp [hbuf] at hok
    split at hok
    · rename_i hheld
      simp at hok
      subst hok
      exact update_live_state_preserves_inv hinv hbuf
        (by rw [hheld]; intro h; cases h) (by decide)
        (by intro _; left; rfl)
        (by intro hld h; cases h)
    · contradiction

/-- Predicates checking whether any live child keeps `targetId` or any live buffer is held by `targetId`. -/
def HasLiveKeepingChild (st : BoundaryState) (targetId : Nat) : Prop :=
  ∃ c rec, st.handles c = some rec ∧ rec.state ≠ .released ∧ rec.keepsTarget = some targetId

def HasLiveHeldBuffer (st : BoundaryState) (holderId : Nat) : Prop :=
  ∃ b rec, st.handles b = some rec ∧ rec.state = .foreignHeld holderId

/-- Safe DAG-postorder handle release: requires `zedOwned`, rejects double-free, rejects
    releasing a parent still kept by a live child, and rejects releasing a holder with pinned buffers. -/
noncomputable def releaseHandle (st : BoundaryState) (hid : Nat) : Except BoundaryErr BoundaryState :=
  open Classical in
  match st.handles hid with
  | none => .error .unknownHandle
  | some rec =>
    if rec.state = .released then .error .doubleFree
    else if rec.state = .zedOwned then
      if HasLiveKeepingChild st hid then .error .keptByLiveChild
      else if HasLiveHeldBuffer st hid then .error .holdsLiveBuffers
      else
        .ok { st with
          handles := updateHandle st.handles hid { rec with state := .released }
          releaseLog := hid :: st.releaseLog }
    else .error .invalidState

/-- **DAG-Postorder Release Preservation Theorem**:
    `releaseHandle` preserves `BoundaryInv`, guarantees no double-free (`hid ∉ st.releaseLog`),
    and enforces that every keeping child and held buffer was already released before `hid`. -/
theorem releaseHandle_preserves_inv {st st' : BoundaryState} {hid : Nat}
    (hinv : BoundaryInv st) (hok : releaseHandle st hid = .ok st') :
    BoundaryInv st' ∧ hid ∉ st.releaseLog ∧ hid ∈ st'.releaseLog := by
  classical
  unfold releaseHandle at hok
  cases hget : st.handles hid with
  | none => simp [hget] at hok
  | some rec =>
    simp [hget] at hok
    split at hok; · contradiction
    rename_i hnotRel
    split at hok
    · rename_i hzed
      split at hok; · contradiction
      rename_i hnoChild
      split at hok; · contradiction
      rename_i hnoBuf
      simp at hok
      subst hok
      have hnotInLog : hid ∉ st.releaseLog := by
        intro hin
        rcases (hinv.releasedIffLog hid).1 hin with ⟨r, hr, hrRel⟩
        rw [hget] at hr; cases hr
        exact hnotRel hrRel
      refine ⟨?_, hnotInLog, List.Mem.head _⟩
      refine
        { nodupRelease := List.nodup_cons.2 ⟨hnotInLog, hinv.nodupRelease⟩
          releasedIffLog := ?_
          noSecretCrossing := ?_
          keepsParentLive := ?_
          heldHolderLive := ?_ }
      · intro k
        simp only [List.mem_cons]
        constructor
        · intro hmem
          rcases hmem with rfl | htail
          · exact ⟨{ rec with state := .released }, by simp [updateHandle], rfl⟩
          · rcases (hinv.releasedIffLog k).1 htail with ⟨r, hr, hrRel⟩
            have hne : k ≠ hid := by
              intro heq; subst heq; exact hnotInLog htail
            exact ⟨r, by simp [updateHandle, hne, hr], hrRel⟩
        · rintro ⟨r, hr, hrRel⟩
          by_cases heq : k = hid
          · left; exact heq
          · right
            simp [updateHandle, heq] at hr
            exact (hinv.releasedIffLog k).2 ⟨r, hr, hrRel⟩
      · intro k r hr hsec
        by_cases heq : k = hid
        · subst heq
          simp [updateHandle] at hr
          subst hr
          right; rfl
        · simp [updateHandle, heq] at hr
          exact hinv.noSecretCrossing k r hr hsec
      · intro c r p hr hrLive hkeeps
        have hcNe : c ≠ hid := by
          intro heq; subst heq; simp [updateHandle] at hr; subst hr; exact hrLive rfl
        simp [updateHandle, hcNe] at hr
        have hpNe : p ≠ hid := by
          intro heq; subst heq
          exact hnoChild ⟨c, r, hr, hrLive, hkeeps⟩
        rcases hinv.keepsParentLive c r p hr hrLive hkeeps with ⟨pr, hpr, hprLive⟩
        exact ⟨pr, by simp [updateHandle, hpNe, hpr], hprLive⟩
      · intro b r hld hr hheld
        have hbNe : b ≠ hid := by
          intro heq; subst heq; simp [updateHandle] at hr; subst hr; cases hheld
        simp [updateHandle, hbNe] at hr
        have hhldNe : hld ≠ hid := by
          intro heq; subst heq
          exact hnoBuf ⟨b, r, hr, hheld⟩
        rcases hinv.heldHolderLive b r hld hr hheld with ⟨hr', hhr', hhrLive⟩
        exact ⟨hr', by simp [updateHandle, hhldNe, hhr'], hhrLive⟩
    · contradiction

/-- **`@cryptosafe` Non-Crossing Theorem**:
    If `st.inCryptosafe = true` or `rec.isSecret = true`, EVERY FFI boundary crossing
    (`enterBorrowedCall`, `applyConsumes`, `applyConsumesUnlessErr`, `applyHeldBy`) fails closed
    with `.error .cryptosafeSecretForbidden`. -/
theorem cryptosafe_secret_never_crosses (st : BoundaryState) (hid holderId : Nat)
    (rec : HandleRecord) (isErr : Bool)
    (hget : st.handles hid = some rec)
    (hsec : st.inCryptosafe = true ∨ rec.isSecret = true) :
    enterBorrowedCall st hid = .error .cryptosafeSecretForbidden ∧
    applyConsumes st hid = .error .cryptosafeSecretForbidden ∧
    applyConsumesUnlessErr st hid isErr = .error .cryptosafeSecretForbidden ∧
    (∀ hRec, st.handles holderId = some hRec →
      applyHeldBy st hid holderId = .error .cryptosafeSecretForbidden) := by
  have hchk : checkCrossingAllowed st rec = .error .cryptosafeSecretForbidden := by
    unfold checkCrossingAllowed
    rcases hsec with hc | hs
    · simp [hc]
    · simp [hs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [enterBorrowedCall, hget, hchk]
  · simp [applyConsumes, hget, hchk]
  · simp [applyConsumesUnlessErr, hget, hchk]
  · intro hRec hhld
    simp [applyHeldBy, hget, hhld, hchk]

/-! ============================================================================
    Part 5: Boundary Entry Validation & Single Contiguous Arena `O(1)` Free
    ============================================================================ -/

/-- Incoming C11 string view (`struct <prefix>_str { size_t len; const char *ptr; }`). -/
structure CStringView where
  len           : Nat
  ptrNonNull    : Bool
  nulTerminated : Bool
  utf8Valid     : Bool
  deriving DecidableEq, Repr

/-- Incoming C11 slice view (`struct { size_t len; const T *items; }`). -/
structure CSliceView where
  len        : Nat
  ptrNonNull : Bool
  deriving DecidableEq, Repr

/-- Fail-closed C11 boundary validator for `Utf8String` arguments (§9.2). -/
def validateCString (s : CStringView) : Bool :=
  s.ptrNonNull && s.nulTerminated && s.utf8Valid

/-- Fail-closed C11 boundary validator for `[T]` slice arguments (`items == NULL` iff `len == 0`). -/
def validateCSlice (s : CSliceView) : Bool :=
  if s.len == 0 then !s.ptrNonNull else s.ptrNonNull

theorem validateCString_sound (s : CStringView) (h : validateCString s = true) :
    s.ptrNonNull = true ∧ s.nulTerminated = true ∧ s.utf8Valid = true := by
  unfold validateCString at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem validateCSlice_sound (s : CSliceView) (h : validateCSlice s = true) :
    (s.len = 0 → s.ptrNonNull = false) ∧ (0 < s.len → s.ptrNonNull = true) := by
  unfold validateCSlice at h
  cases hlen : s.len with
  | zero =>
    simp [hlen] at h
    exact ⟨fun _ => h, fun hpos => by omega⟩
  | succ n =>
    simp [hlen] at h
    exact ⟨fun h0 => by omega, fun _ => h⟩

/-- Single contiguous `malloc` arena block for `O(N)` DAG export & `O(1)` free (§9.3). -/
structure ContiguousArena where
  base       : Nat
  totalBytes : Nat
  freed      : Bool
  subRanges  : List (Nat × Nat)  -- (offset, size) pairs inside `[0, totalBytes)`
  deriving DecidableEq, Repr

/-- Every nested sub-allocation (including shared DAG nodes) lies within `[0, totalBytes)`. -/
def ArenaWellContained (a : ContiguousArena) : Prop :=
  ∀ r ∈ a.subRanges, r.1 + r.2 ≤ a.totalBytes

/-- Idempotent `O(1)` typed free (`<type>_free(&val)`): zeroes root pointer/length and marks freed. -/
def freeArena (a : ContiguousArena) : ContiguousArena :=
  { a with totalBytes := 0, freed := true, subRanges := [] }

/-- **Single-Arena `O(1)` Free & Idempotence Theorem**:
    1. Every sub-allocation in a well-contained arena lies inside the single root allocation
       `[base, base + totalBytes)`.
    2. `freeArena` is strictly idempotent (`freeArena (freeArena a) = freeArena a`), preventing
       double-free on repeated typed `<type>_free(&val)` calls. -/
theorem arena_single_free_and_idempotent (a : ContiguousArena) (h : ArenaWellContained a) :
    (∀ r ∈ a.subRanges, a.base ≤ a.base + r.1 ∧ a.base + r.1 + r.2 ≤ a.base + a.totalBytes) ∧
    freeArena (freeArena a) = freeArena a ∧
    (freeArena a).freed = true := by
  refine ⟨?_, rfl, rfl⟩
  intro r hr
  have hle := h r hr
  omega

/-! ============================================================================
    Part 6: Master Soundness Theorem
    ============================================================================ -/

/-- **Master Soundness Theorem (`c11_ffi_marshaling_layout_master_sound`)**:
    Synthesizes all five verified pillars of Zed's C11 FFI header & marshaling layer:
    1. **Struct Layout & Array Stride Soundness**: `solveCStructLayout` guarantees power-of-two
       alignment, per-field alignment, strict non-overlap, `lay.align ∣ lay.size`, and natural
       alignment across arbitrary arrays `struct S arr[N]`.
    2. **Explicit Padding Partition & Zeroed-Padding Confidentiality**: `emitC11Members` tiles
       `[0, lay.size)` contiguously with zero gaps, zero `uint8_t _pad[0]` members, and
       `zeroPadBytes` zeroes every padding byte.
    3. **`_Static_assert` ABI Parity**: C11 compiler acceptance of emitted `_Static_assert`s
       guarantees byte-exact parity with Zed's solved field offsets and bounds.
    4. **Ownership Boundary & `@cryptosafe` Isolation**: Borrowing, `consumes`,
       `consumes(unless:)`, `held(by:)`, `handedBack()`, and DAG-postorder `releaseHandle` all
       preserve `BoundaryInv` (no double-free, live `keeps` parents, live holders) while blocking
       all `@cryptosafe` secret crossings.
    5. **Single-Arena `O(1)` Free & Idempotence**: Well-contained DAG export arenas free all
       sub-allocations in `O(1)` with idempotent typed free. -/
theorem c11_ffi_marshaling_layout_master_sound :
    -- (1) Struct layout + array stride soundness
    (∀ (spec : AbiStructSpec) (lay : AbiStructLayout),
      solveCStructLayout spec = .ok lay →
      IsPow2 lay.align ∧
      lay.align ∣ lay.size ∧
      (∀ (base : Nat), lay.align ∣ base →
        ∀ (k : Nat) (f : AbiFieldLayout), f ∈ lay.fields →
          f.align ∣ (base + k * lay.size + f.offset)) ∧
      (∀ (i j : Nat) (hi : i < lay.fields.length) (hj : j < lay.fields.length),
        i < j → lay.fields[i].offset + lay.fields[i].size ≤ lay.fields[j].offset)) ∧
    -- (2) Explicit padding partition & zeroed-padding confidentiality
    (∀ (spec : AbiStructSpec) (lay : AbiStructLayout),
      solveCStructLayout spec = .ok lay →
      MembersPartition 0 lay.size (emitC11Members lay) ∧
      sumMemberSizes (emitC11Members lay) = lay.size ∧
      (∀ (mem : ByteMem) (b o l : Nat),
        C11Member.pad o l ∈ emitC11Members lay → o ≤ b → b < o + l →
        zeroPadBytes (emitC11Members lay) mem b = 0)) ∧
    -- (3) `_Static_assert` C11/Zed ABI parity
    (∀ (spec : AbiStructSpec) (lay : AbiStructLayout) (cSize cAlign : Nat) (cOffsets : List Nat),
      solveCStructLayout spec = .ok lay →
      StaticAssertsHold lay cSize cAlign cOffsets →
      cSize = lay.size ∧ cAlign = lay.align ∧ cAlign ∣ cSize ∧
      cOffsets.length = lay.fields.length) ∧
    -- (4) Ownership boundary invariant preservation & `@cryptosafe` non-crossing
    ((∀ (st st' : BoundaryState) (hid : Nat),
        BoundaryInv st → enterBorrowedCall st hid = .ok st' → BoundaryInv st') ∧
     (∀ (st st' : BoundaryState) (hid : Nat),
        BoundaryInv st → exitBorrowedCall st hid = .ok st' → BoundaryInv st') ∧
     (∀ (st st' : BoundaryState) (hid : Nat),
        BoundaryInv st → applyConsumes st hid = .ok st' → BoundaryInv st') ∧
     (∀ (st st' : BoundaryState) (bufId holderId : Nat),
        BoundaryInv st → applyHeldBy st bufId holderId = .ok st' → BoundaryInv st') ∧
     (∀ (st st' : BoundaryState) (bufId holderId : Nat),
        BoundaryInv st → applyHandedBack st bufId holderId = .ok st' → BoundaryInv st') ∧
     (∀ (st st' : BoundaryState) (hid : Nat),
        BoundaryInv st → releaseHandle st hid = .ok st' →
        BoundaryInv st' ∧ hid ∉ st.releaseLog ∧ hid ∈ st'.releaseLog) ∧
     (∀ (st : BoundaryState) (hid : Nat) (rec : HandleRecord),
        st.handles hid = some rec →
        (st.inCryptosafe = true ∨ rec.isSecret = true) →
        enterBorrowedCall st hid = .error .cryptosafeSecretForbidden ∧
        applyConsumes st hid = .error .cryptosafeSecretForbidden)) ∧
    -- (5) Single-arena O(1) idempotent free
    (∀ (a : ContiguousArena), ArenaWellContained a →
      freeArena (freeArena a) = freeArena a ∧ (freeArena a).freed = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro spec lay hok
    rcases solveCStructLayout_sound spec lay hok with ⟨_, hpow, _, hdvd, _, hnoov⟩
    refine ⟨hpow, hdvd, ?_, hnoov⟩
    intro base hbase
    exact (c11_array_stride_alignment_sound spec lay hok base hbase).1
  · intro spec lay hok
    rcases emitC11Members_partition_sound spec lay hok with ⟨hpart, hsum⟩
    refine ⟨hpart, hsum, ?_⟩
    intro mem b o l hmem h1 h2
    exact zeroPadBytes_zeroes_all_padding (emitC11Members lay) mem b o l hmem h1 h2
  · intro spec lay cSize cAlign cOffsets hok hassert
    rcases c11_static_assert_abi_parity spec lay hok cSize cAlign cOffsets hassert with
      ⟨h1, h2, h3, h4, _⟩
    exact ⟨h1, h2, h3, h4⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro st st' hid hinv hok; exact enterBorrowedCall_preserves_inv hinv hok
    · intro st st' hid hinv hok; exact exitBorrowedCall_preserves_inv hinv hok
    · intro st st' hid hinv hok; exact (applyConsumes_preserves_inv hinv hok).1
    · intro st st' bufId holderId hinv hok; exact applyHeldBy_preserves_inv hinv hok
    · intro st st' bufId holderId hinv hok; exact applyHandedBack_preserves_inv hinv hok
    · intro st st' hid hinv hok; exact releaseHandle_preserves_inv hinv hok
    · intro st hid rec hget hsec
      rcases cryptosafe_secret_never_crosses st hid 0 rec false hget hsec with ⟨h1, h2, _, _⟩
      exact ⟨h1, h2⟩
  · intro a hwc
    rcases arena_single_free_and_idempotent a hwc with ⟨_, hidem, hfreed⟩
    exact ⟨hidem, hfreed⟩

/-! ============================================================================
    Part 7: Concrete Negative-Control Counterexample / Refutation Theorems
    ============================================================================ -/

/-- **Negative Control 1 (Non-Power-of-Two Alignment Rejected Fail-Closed)**:
    A field with `align = 6` (not a power of two) is rejected by `solveCStructLayout` with
    `.error .nonPow2FieldAlign`, and a struct with `minAlign = 3` is rejected with
    `.error .nonPow2MinAlign`. -/
theorem neg_non_pow2_align_rejected :
    let badFieldSpec : AbiStructSpec :=
      { name := "bad_field_align"
        minAlign := 1
        fields := [{ name := "x", cType := "uint8_t", size := 6, align := 6, arrayLen := 6 }] }
    let badMinSpec : AbiStructSpec :=
      { name := "bad_min_align"
        minAlign := 3
        fields := [{ name := "x", cType := "uint32_t", size := 4, align := 4, arrayLen := 0 }] }
    solveCStructLayout badFieldSpec = .error .nonPow2FieldAlign ∧
    solveCStructLayout badMinSpec = .error .nonPow2MinAlign := by
  exact ⟨rfl, rfl⟩

/-- **Negative Control 2 (Missing Interior Padding Breaks Field Alignment)**:
    In `struct { uint8_t tag; uint64_t val; }`, placing `val` naively at offset `1` violates
    `8 ∣ offset` (`¬ (8 ∣ 1)`). The solver instead inserts an explicit 7-byte pad `_pad0[7]` at
    offset `1`, places `val` at offset `8`, and produces `size = 16, align = 8`. -/
theorem neg_missing_interior_pad_breaks_alignment :
    let spec : AbiStructSpec :=
      { name := "tagged_u64"
        minAlign := 1
        fields :=
          [ { name := "tag", cType := "uint8_t",  size := 1, align := 1, arrayLen := 0 }
          , { name := "val", cType := "uint64_t", size := 8, align := 8, arrayLen := 0 } ] }
    ¬ (8 ∣ 1) ∧
    ∃ lay, solveCStructLayout spec = .ok lay ∧
      lay.size = 16 ∧ lay.align = 8 ∧
      lay.fields.map (·.offset) = [0, 8] ∧
      C11Member.pad 1 7 ∈ emitC11Members lay := by
  refine ⟨by decide, _, rfl, by decide, by decide, by decide, by decide⟩

/-- **Negative Control 3 (Missing Tail Padding Breaks Array Stride Alignment)**:
    In `struct { uint64_t a; uint8_t b; }`, the raw end offset is `9`. Without tail padding,
    element `1` of an array starts at `0 + 1 * 9 = 9`, which violates `8 ∣ 9`. The solver
    inserts explicit tail padding `_pad_tail[7]` at offset `9` so `size = 16` and `8 ∣ 16`. -/
theorem neg_missing_tail_pad_breaks_array_stride :
    let spec : AbiStructSpec :=
      { name := "u64_then_u8"
        minAlign := 1
        fields :=
          [ { name := "a", cType := "uint64_t", size := 8, align := 8, arrayLen := 0 }
          , { name := "b", cType := "uint8_t",  size := 1, align := 1, arrayLen := 0 } ] }
    ¬ (8 ∣ (0 + 1 * 9 + 0)) ∧
    ∃ lay, solveCStructLayout spec = .ok lay ∧
      lay.size = 16 ∧ lay.align = 8 ∧
      C11Member.pad 9 7 ∈ emitC11Members lay ∧
      (8 ∣ (0 + 1 * lay.size + 0)) := by
  refine ⟨by decide, _, rfl, by decide, by decide, by decide, by decide⟩

/-- **Negative Control 4 (`@cryptosafe` Secret Handle Crossing Rejected)**:
    Attempting to pass a `@cryptosafe` secret handle (`isSecret = true`) into a foreign call via
    `@borrowed` or `consumes()` is rejected fail-closed with `.error .cryptosafeSecretForbidden`. -/
theorem neg_cryptosafe_secret_crossing_rejected :
    let st : BoundaryState :=
      { handles := fun hid =>
          if hid = 1 then some { state := .zedOwned, isSecret := true, keepsTarget := none }
          else none
        releaseLog := []
        inCryptosafe := false }
    enterBorrowedCall st 1 = .error .cryptosafeSecretForbidden ∧
    applyConsumes st 1 = .error .cryptosafeSecretForbidden := by
  exact ⟨rfl, rfl⟩

/-- **Negative Control 5 (Double-Free & Premature Parent Release Under `keeps` DAG Rejected)**:
    1. Releasing an already-released handle (`hid = 1`) fails with `.error .doubleFree`.
    2. Releasing parent handle `hid = 2` while live child `hid = 3` still `keeps(2)` fails with
       `.error .keptByLiveChild`. -/
theorem neg_double_free_and_keeps_dag_violation_rejected :
    let st : BoundaryState :=
      { handles := fun hid =>
          if hid = 1 then some { state := .released, isSecret := false, keepsTarget := none }
          else if hid = 2 then some { state := .zedOwned, isSecret := false, keepsTarget := none }
          else if hid = 3 then some { state := .zedOwned, isSecret := false, keepsTarget := some 2 }
          else none
        releaseLog := [1]
        inCryptosafe := false }
    releaseHandle st 1 = .error .doubleFree ∧
    releaseHandle st 2 = .error .keptByLiveChild := by
  classical
  constructor
  · simp [releaseHandle]
  · have hchild : HasLiveKeepingChild
        { handles := fun hid =>
            if hid = 1 then some { state := .released, isSecret := false, keepsTarget := none }
            else if hid = 2 then some { state := .zedOwned, isSecret := false, keepsTarget := none }
            else if hid = 3 then some { state := .zedOwned, isSecret := false, keepsTarget := some 2 }
            else none
          releaseLog := [1]
          inCryptosafe := false } 2 := by
      refine ⟨3, { state := .zedOwned, isSecret := false, keepsTarget := some 2 }, by decide, by decide, rfl⟩
    simp [releaseHandle, hchild]

/-- **Negative Control 6 (Non-Empty NULL C Slice & Unterminated C String Rejected)**:
    A C slice with `len = 4` and `ptrNonNull = false`, or a C string missing trailing NUL,
    fails boundary entry validation (`= false`). -/
theorem neg_malformed_c_slice_and_string_rejected :
    validateCSlice { len := 4, ptrNonNull := false } = false ∧
    validateCString { len := 5, ptrNonNull := true, nulTerminated := false, utf8Valid := true } = false := by
  decide

/-! ============================================================================
    Part 8: Zero-Trust Axiom Audit
    ============================================================================ -/

#print axioms c11_ffi_marshaling_layout_master_sound

end ZedVerify.C11FfiTypeMarshalingLayoutSound
