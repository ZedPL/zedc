/-
  BLAKE3 7-Round ChaCha-Quarter-Round Compression & Merkle Tree Parent Chaining
  Domain-Separation Soundness (`w86_lean_42_blake3_cv_chain`)

  Standalone zero-trust Lean 4.36 mechanization for:
    - `zed/selfhost/hash/blake3_compress.zed`
    - `zed/selfhost/hash/blake3.zed`

  Models and formally proves:
    1. Exact 32-bit modular arithmetic (`UInt32`) vs. Zed masked `Nat` (`b3_u32_add`,
       `b3_rotr_k`, `bitXor`) equivalence and general 32-bit rotation invertibility
       (`rotl32_rotr32_inv`, `rotr32_rotl32_inv`) for `1 ≤ r ≤ 31` including the
       BLAKE3 rotation schedule `(16, 12, 8, 7)`.
    2. BLAKE3 ChaCha-derived quarter-round `G` exact bijectivity (`b3GInv_b3G`,
       `b3G_b3GInv`), column/diagonal bijectivity, message-schedule permutation
       `σ = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]` bijectivity,
       exact order 8 (derangement, all 7 round schedules distinct), and 7-round
       permutation bijectivity (`b3SevenRoundsInv_b3SevenRounds`).
    3. Full 16-word feed-forward compression (`b3Compress`) invertibility given `cv`,
       yielding unconditional injectivity of the full 16-word output in `flags`,
       `counter`, and `blockLen`.
    4. Exact domain-separation flag bitmask algebra (`CHUNK_START`, `CHUNK_END`,
       `PARENT`, `ROOT`, `KEYED_HASH`, `DERIVE_KEY_CONTEXT`, `DERIVE_KEY_MATERIAL`):
       pairwise orthogonality, full `(BaseMode, NodeRole, isRoot)` injectivity,
       leaf-vs-parent disjointness, non-root-vs-root disjointness, and mode isolation.
    5. BLAKE3 Merkle tree parent chaining & incremental CV stack soundness:
       binary-representation stack invariant (`TreeStackInv`), preservation under
       `addChunkCV` / `collapseTree` (trailing-zero subtree collapse), `popcount`
       stack-depth bound (`≤ 54` for `< 2^54` chunks), and exact streaming-vs-canonical
       Merkle tree equivalence (`streaming_cv_chain_eq_merkle_tree`).
    6. Bit-exact official BLAKE3-256 test vector proofs (`""` and `"abc"`) via kernel
       `decide`, plus 5 concrete negative-control refutation theorems.

  Zero external imports beyond Lean 4 core `Init`; zero `sorry`, `axiom`, `admit`,
  `unsafe`, or `implemented_by`.
-/

namespace ZedVerify.Blake3CompressionCvChainingSound

/-! ============================================================================
    SECTION 1: 32-BIT MODULAR ARITHMETIC, MASKED NAT EQUIVALENCE & ROTATIONS
    ============================================================================ -/

/-- Bitmask `0xFFFF_FFFF = 2^32 - 1` used by `b3_u32_add` and `b3_rotr_k`. -/
def U32_MASK : Nat := 0xFFFF_FFFF

/-- Modulus `2^32` for 32-bit unsigned arithmetic. -/
def U32_MOD : Nat := 0x1_0000_0000

/-- Zed masked 32-bit projection `bitAnd(n, 0xFFFF_FFFF)`. -/
def mask32 (n : Nat) : Nat := n &&& U32_MASK

/-- Zed `b3_u32_add(a, b) = bitAnd(a + b, 0xFFFF_FFFF)`. -/
def zedAdd32 (a b : Nat) : Nat := mask32 (a + b)

/-- Zed `bitXor(a, b)` masked to 32 bits. -/
def zedXor32 (a b : Nat) : Nat := mask32 (a ^^^ b)

/-- Zed `b3_rotr_k(x, 2^r, 2^(32-r))` using division and multiplication by powers of 2. -/
def zedRotrK (x r : Nat) : Nat :=
  let u := mask32 x
  mask32 ((u / (2 ^ r)) ||| (u * (2 ^ (32 - r))))

/-- Spec 32-bit right rotation on `UInt32` for `1 ≤ r ≤ 31`. -/
def rotr32 (x : UInt32) (r : UInt32) : UInt32 :=
  (x >>> r) ||| (x <<< (32 - r))

/-- Spec 32-bit left rotation on `UInt32` for `1 ≤ r ≤ 31`. -/
def rotl32 (x : UInt32) (r : UInt32) : UInt32 :=
  (x <<< r) ||| (x >>> (32 - r))

private theorem u32_eq_of_toNat_eq {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u64_eq_of_toNat_eq {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u32_mask_testBit_lt : ∀ i : Fin 32, U32_MASK.testBit i.val = true := by
  decide

private theorem u32_mask_testBit (i : Nat) : U32_MASK.testBit i = decide (i < 32) := by
  if hi : i < 32 then
    rw [decide_eq_true hi]
    exact u32_mask_testBit_lt ⟨i, hi⟩
  else
    rw [decide_eq_false hi]
    have hge : 32 ≤ i := Nat.le_of_not_lt hi
    have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : U32_MASK < 2 ^ 32) hpow)

/-- Masking a `Nat` with `0xFFFF_FFFF` is identical to reduction modulo `2^32`. -/
theorem mask32_eq_mod (n : Nat) : mask32 n = n % 2 ^ 32 := by
  unfold mask32
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, u32_mask_testBit, Nat.testBit_mod_two_pow, Bool.and_comm]

theorem mask32_lt (n : Nat) : mask32 n < 2 ^ 32 := by
  rw [mask32_eq_mod]
  exact Nat.mod_lt n (by decide)

theorem mask32_of_lt {n : Nat} (h : n < 2 ^ 32) : mask32 n = n := by
  rw [mask32_eq_mod]
  exact Nat.mod_eq_of_lt h

/-- Zed `b3_u32_add` equals `UInt32` addition. -/
theorem zedAdd32_eq_u32_add (a b : UInt32) :
    zedAdd32 a.toNat b.toNat = (a + b).toNat := by
  unfold zedAdd32
  rw [mask32_eq_mod, UInt32.toNat_add]

/-- Zed `bitXor` masked to 32 bits equals `UInt32` XOR. -/
theorem zedXor32_eq_u32_xor (a b : UInt32) :
    zedXor32 a.toNat b.toNat = (a ^^^ b).toNat := by
  unfold zedXor32
  rw [← UInt32.toNat_xor]
  exact mask32_of_lt (a ^^^ b).toNat_lt

private theorem u32_toNat_shiftRight_lt (x : UInt32) (r : Nat) (hr : r < 32) :
    (x >>> UInt32.ofNat r).toNat = x.toNat / 2 ^ r := by
  rw [UInt32.toNat_shiftRight]
  have hr32 : (UInt32.ofNat r).toNat % 32 = r := by
    rw [UInt32.toNat_ofNat']
    have hlt : r < 2 ^ 32 := Nat.lt_trans hr (by decide)
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hr]
  rw [hr32, Nat.shiftRight_eq_div_pow]

private theorem u32_toNat_shiftLeft_lt (x : UInt32) (k : Nat) (hk : k < 32) :
    (x <<< UInt32.ofNat k).toNat = (x.toNat * 2 ^ k) % 2 ^ 32 := by
  rw [UInt32.toNat_shiftLeft]
  have hk32 : (UInt32.ofNat k).toNat % 32 = k := by
    rw [UInt32.toNat_ofNat']
    have hlt : k < 2 ^ 32 := Nat.lt_trans hk (by decide)
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hk]
  rw [hk32, Nat.shiftLeft_eq]

private theorem u32_sub_32_ofNat {r : Nat} (hr1 : 1 ≤ r) (hr31 : r ≤ 31) :
    (32 : UInt32) - UInt32.ofNat r = UInt32.ofNat (32 - r) := by
  apply u32_eq_of_toNat_eq
  rw [UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
  have h1 : r < 2 ^ 32 := by omega
  have h2 : 32 - r < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  change (2 ^ 32 - r + 32) % 2 ^ 32 = 32 - r
  have h3 : 2 ^ 32 - r + 32 = 2 ^ 32 + (32 - r) := by omega
  rw [h3, Nat.add_mod_left, Nat.mod_eq_of_lt h2]

private theorem testBit_mod_32_or (a b : Nat) (i : Nat) :
    ((a ||| b) % 2 ^ 32).testBit i = ((a % 2 ^ 32) ||| (b % 2 ^ 32)).testBit i := by
  rw [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_or,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  cases decide (i < 32) <;> simp

/-- Zed `b3_rotr_k(x, 2^r, 2^(32-r))` equals `UInt32` `rotr32` for every `1 ≤ r ≤ 31`. -/
theorem zedRotrK_eq_rotr32 (x : UInt32) (r : Nat) (hr1 : 1 ≤ r) (hr31 : r ≤ 31) :
    zedRotrK x.toNat r = (rotr32 x (UInt32.ofNat r)).toNat := by
  unfold zedRotrK rotr32
  have hmask : mask32 x.toNat = x.toNat := mask32_of_lt x.toNat_lt
  rw [hmask, mask32_eq_mod, UInt32.toNat_or]
  have hr_lt : r < 32 := by omega
  have hsub_lt : 32 - r < 32 := by omega
  rw [u32_sub_32_ofNat hr1 hr31,
      u32_toNat_shiftRight_lt x r hr_lt,
      u32_toNat_shiftLeft_lt x (32 - r) hsub_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_mod_32_or]
  have hdiv_lt : x.toNat / 2 ^ r < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.toNat_lt
  rw [Nat.mod_eq_of_lt hdiv_lt]

/-- Exact equivalence for all four BLAKE3 rotation distances `(16, 12, 8, 7)`. -/
theorem zedRotrK_blake3_schedule_sound (x : UInt32) :
    zedRotrK x.toNat 16 = (rotr32 x 16).toNat ∧
    zedRotrK x.toNat 12 = (rotr32 x 12).toNat ∧
    zedRotrK x.toNat 8  = (rotr32 x 8).toNat ∧
    zedRotrK x.toNat 7  = (rotr32 x 7).toNat :=
  ⟨zedRotrK_eq_rotr32 x 16 (by decide) (by decide),
   zedRotrK_eq_rotr32 x 12 (by decide) (by decide),
   zedRotrK_eq_rotr32 x 8  (by decide) (by decide),
   zedRotrK_eq_rotr32 x 7  (by decide) (by decide)⟩

/-- Bitwise characterization of `rotr32 x r` on bit `i < 32` for `1 ≤ r ≤ 31`. -/
theorem testBit_rotr32 (x : UInt32) (r : Nat) (hr1 : 1 ≤ r) (hr31 : r ≤ 31)
    (i : Nat) (hi : i < 32) :
    (rotr32 x (UInt32.ofNat r)).toNat.testBit i =
      if i < 32 - r then x.toNat.testBit (i + r) else x.toNat.testBit (i - (32 - r)) := by
  rw [← zedRotrK_eq_rotr32 x r hr1 hr31]
  unfold zedRotrK
  rw [mask32_of_lt x.toNat_lt, mask32_eq_mod, Nat.testBit_mod_two_pow]
  simp only [hi, decide_true, Bool.true_and]
  rw [Nat.testBit_or, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_eq,
      Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  have hx : x.toNat < 2 ^ 32 := x.toNat_lt
  if hlt : i < 32 - r then
    have hnotge : ¬ (32 - r ≤ i) := by omega
    simp [hlt, hnotge, Nat.add_comm]
  else
    have hge : 32 - r ≤ i := by omega
    have hhi : 32 ≤ r + i := by omega
    have hzero : x.toNat.testBit (r + i) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hhi))
    simp [hlt, hge, hzero]

/-- `rotl32 x r = rotr32 x (32 - r)` for `1 ≤ r ≤ 31`. -/
theorem rotl32_eq_rotr32_sub (x : UInt32) (r : Nat) (hr1 : 1 ≤ r) (hr31 : r ≤ 31) :
    rotl32 x (UInt32.ofNat r) = rotr32 x (UInt32.ofNat (32 - r)) := by
  have hsub1 : 1 ≤ 32 - r := by omega
  have hsub31 : 32 - r ≤ 31 := by omega
  have hsubsub : 32 - (32 - r) = r := by omega
  unfold rotl32 rotr32
  rw [u32_sub_32_ofNat hr1 hr31, u32_sub_32_ofNat hsub1 hsub31, hsubsub]
  apply u32_eq_of_toNat_eq
  rw [UInt32.toNat_or, UInt32.toNat_or, Nat.or_comm]

/-- General 32-bit rotation left-inverse theorem (`rotl32 (rotr32 x r) r = x`). -/
theorem rotl32_rotr32_inv (x : UInt32) (r : Nat) (hr1 : 1 ≤ r) (hr31 : r ≤ 31) :
    rotl32 (rotr32 x (UInt32.ofNat r)) (UInt32.ofNat r) = x := by
  have hsub1 : 1 ≤ 32 - r := by omega
  have hsub31 : 32 - r ≤ 31 := by omega
  have hsubsub : 32 - (32 - r) = r := by omega
  rw [rotl32_eq_rotr32_sub _ r hr1 hr31]
  apply u32_eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  if hi : i < 32 then
    rw [testBit_rotr32 _ (32 - r) hsub1 hsub31 i hi, hsubsub]
    if h1 : i < r then
      simp only [h1, ↓reduceIte]
      have hidx : i + (32 - r) < 32 := by omega
      rw [testBit_rotr32 x r hr1 hr31 (i + (32 - r)) hidx]
      have h2 : ¬ (i + (32 - r) < 32 - r) := by omega
      simp only [h2, ↓reduceIte]
      have hcancel : i + (32 - r) - (32 - r) = i := by omega
      rw [hcancel]
    else
      simp only [h1, ↓reduceIte]
      have hidx : i - r < 32 := by omega
      rw [testBit_rotr32 x r hr1 hr31 (i - r) hidx]
      have h2 : i - r < 32 - r := by omega
      simp only [h2, ↓reduceIte]
      have hcancel : i - r + r = i := by omega
      rw [hcancel]
  else
    have hge : 32 ≤ i := by omega
    have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt32.toNat_lt _) hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt hpow)]

/-- General 32-bit rotation right-inverse theorem (`rotr32 (rotl32 x r) r = x`). -/
theorem rotr32_rotl32_inv (x : UInt32) (r : Nat) (hr1 : 1 ≤ r) (hr31 : r ≤ 31) :
    rotr32 (rotl32 x (UInt32.ofNat r)) (UInt32.ofNat r) = x := by
  have hsub1 : 1 ≤ 32 - r := by omega
  have hsub31 : 32 - r ≤ 31 := by omega
  have hsubsub : 32 - (32 - r) = r := by omega
  rw [rotl32_eq_rotr32_sub x r hr1 hr31]
  have h := rotl32_rotr32_inv x (32 - r) hsub1 hsub31
  rw [rotl32_eq_rotr32_sub _ (32 - r) hsub1 hsub31, hsubsub] at h
  exact h

theorem rotl32_rotr32_16 (x : UInt32) : rotl32 (rotr32 x 16) 16 = x :=
  rotl32_rotr32_inv x 16 (by decide) (by decide)
theorem rotl32_rotr32_12 (x : UInt32) : rotl32 (rotr32 x 12) 12 = x :=
  rotl32_rotr32_inv x 12 (by decide) (by decide)
theorem rotl32_rotr32_8 (x : UInt32) : rotl32 (rotr32 x 8) 8 = x :=
  rotl32_rotr32_inv x 8 (by decide) (by decide)
theorem rotl32_rotr32_7 (x : UInt32) : rotl32 (rotr32 x 7) 7 = x :=
  rotl32_rotr32_inv x 7 (by decide) (by decide)

theorem rotr32_rotl32_16 (x : UInt32) : rotr32 (rotl32 x 16) 16 = x :=
  rotr32_rotl32_inv x 16 (by decide) (by decide)
theorem rotr32_rotl32_12 (x : UInt32) : rotr32 (rotl32 x 12) 12 = x :=
  rotr32_rotl32_inv x 12 (by decide) (by decide)
theorem rotr32_rotl32_8 (x : UInt32) : rotr32 (rotl32 x 8) 8 = x :=
  rotr32_rotl32_inv x 8 (by decide) (by decide)
theorem rotr32_rotl32_7 (x : UInt32) : rotr32 (rotl32 x 7) 7 = x :=
  rotr32_rotl32_inv x 7 (by decide) (by decide)

private theorem u32_add_sub_cancel (a b : UInt32) : (a + b) - b = a := by
  apply u32_eq_of_toNat_eq
  rw [UInt32.toNat_sub, UInt32.toNat_add]
  have ha : a.toNat < 2 ^ 32 := a.toNat_lt
  have hb : b.toNat < 2 ^ 32 := b.toNat_lt
  change (2 ^ 32 - b.toNat + (a.toNat + b.toNat) % 2 ^ 32) % 2 ^ 32 = a.toNat
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hsum : 2 ^ 32 - b.toNat + (a.toNat + b.toNat) = 2 ^ 32 + a.toNat := by omega
  rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt ha]

private theorem u32_sub_add_cancel (a b : UInt32) : (a - b) + b = a := by
  apply u32_eq_of_toNat_eq
  rw [UInt32.toNat_add, UInt32.toNat_sub]
  have ha : a.toNat < 2 ^ 32 := a.toNat_lt
  have hb : b.toNat < 2 ^ 32 := b.toNat_lt
  change ((2 ^ 32 - b.toNat + a.toNat) % 2 ^ 32 + b.toNat) % 2 ^ 32 = a.toNat
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hsum : 2 ^ 32 - b.toNat + a.toNat + b.toNat = 2 ^ 32 + a.toNat := by omega
  rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt ha]

private theorem u32_xor_cancel_right (a b : UInt32) : (a ^^^ b) ^^^ b = a := by
  apply u32_eq_of_toNat_eq
  rw [UInt32.toNat_xor, UInt32.toNat_xor]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_xor]
  cases a.toNat.testBit i <;> cases b.toNat.testBit i <;> rfl

/-! ============================================================================
    SECTION 2: BLAKE3 QUARTER-ROUND G, 16-WORD STATE, PERMUTATION σ & 7 ROUNDS
    ============================================================================ -/

/-- Exact BLAKE3 quarter-round mixing function `G(a, b, c, d, mx, my)` with
    right-rotation schedule `(16, 12, 8, 7)` (mirrors `b3_g` in `blake3_compress.zed`). -/
def b3G (a b c d mx my : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a1 := a + b + mx
  let d1 := rotr32 (d ^^^ a1) 16
  let c1 := c + d1
  let b1 := rotr32 (b ^^^ c1) 12
  let a2 := a1 + b1 + my
  let d2 := rotr32 (d1 ^^^ a2) 8
  let c2 := c1 + d2
  let b2 := rotr32 (b1 ^^^ c2) 7
  (a2, b2, c2, d2)

/-- Exact algebraic inverse of `b3G` for fixed message words `(mx, my)`. -/
def b3GInv (a2 b2 c2 d2 mx my : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let b1 := rotl32 b2 7 ^^^ c2
  let c1 := c2 - d2
  let d1 := rotl32 d2 8 ^^^ a2
  let a1 := a2 - my - b1
  let b  := rotl32 b1 12 ^^^ c1
  let c  := c1 - d1
  let d  := rotl32 d1 16 ^^^ a1
  let a  := a1 - mx - b
  (a, b, c, d)

/-- `b3GInv` is the exact left inverse of `b3G` over all `UInt32^6`. -/
theorem b3GInv_b3G (a b c d mx my : UInt32) :
    let (a', b', c', d') := b3G a b c d mx my
    b3GInv a' b' c' d' mx my = (a, b, c, d) := by
  dsimp only [b3G, b3GInv]
  generalize ha1 : a + b + mx = a1
  generalize hd1 : rotr32 (d ^^^ a1) 16 = d1
  generalize hc1 : c + d1 = c1
  generalize hb1 : rotr32 (b ^^^ c1) 12 = b1
  generalize ha2 : a1 + b1 + my = a2
  generalize hd2 : rotr32 (d1 ^^^ a2) 8 = d2
  generalize hc2 : c1 + d2 = c2
  generalize hb2 : rotr32 (b1 ^^^ c2) 7 = b2
  have hb1' : rotl32 b2 7 ^^^ c2 = b1 := by
    rw [← hb2, rotl32_rotr32_7, u32_xor_cancel_right]
  have hc1' : c2 - d2 = c1 := by
    rw [← hc2, u32_add_sub_cancel]
  have hd1' : rotl32 d2 8 ^^^ a2 = d1 := by
    rw [← hd2, rotl32_rotr32_8, u32_xor_cancel_right]
  have ha1' : a2 - my - b1 = a1 := by
    rw [← ha2, u32_add_sub_cancel, u32_add_sub_cancel]
  have hb' : rotl32 b1 12 ^^^ c1 = b := by
    rw [← hb1, rotl32_rotr32_12, u32_xor_cancel_right]
  have hc' : c1 - d1 = c := by
    rw [← hc1, u32_add_sub_cancel]
  have hd' : rotl32 d1 16 ^^^ a1 = d := by
    rw [← hd1, rotl32_rotr32_16, u32_xor_cancel_right]
  have ha' : a1 - mx - b = a := by
    rw [← ha1, u32_add_sub_cancel, u32_add_sub_cancel]
  simp only [hb1', hc1', hd1', ha1', hb', hc', hd', ha']

/-- `b3GInv` is the exact right inverse of `b3G` over all `UInt32^6`. -/
theorem b3G_b3GInv (a2 b2 c2 d2 mx my : UInt32) :
    let (a, b, c, d) := b3GInv a2 b2 c2 d2 mx my
    b3G a b c d mx my = (a2, b2, c2, d2) := by
  dsimp only [b3G, b3GInv]
  generalize hb1 : rotl32 b2 7 ^^^ c2 = b1
  generalize hc1 : c2 - d2 = c1
  generalize hd1 : rotl32 d2 8 ^^^ a2 = d1
  generalize ha1 : a2 - my - b1 = a1
  generalize hb  : rotl32 b1 12 ^^^ c1 = b
  generalize hc  : c1 - d1 = c
  generalize hd  : rotl32 d1 16 ^^^ a1 = d
  generalize ha  : a1 - mx - b = a
  have ha1' : a + b + mx = a1 := by
    rw [← ha, u32_sub_add_cancel, u32_sub_add_cancel]
  have hd1' : rotr32 (d ^^^ a1) 16 = d1 := by
    rw [← hd, u32_xor_cancel_right, rotr32_rotl32_16]
  have hc1' : c + d1 = c1 := by
    rw [← hc, u32_sub_add_cancel]
  have hb1' : rotr32 (b ^^^ c1) 12 = b1 := by
    rw [← hb, u32_xor_cancel_right, rotr32_rotl32_12]
  have ha2' : a1 + b1 + my = a2 := by
    rw [← ha1, u32_sub_add_cancel, u32_sub_add_cancel]
  have hd2' : rotr32 (d1 ^^^ a2) 8 = d2 := by
    rw [← hd1, u32_xor_cancel_right, rotr32_rotl32_8]
  have hc2' : c1 + d2 = c2 := by
    rw [← hc1, u32_sub_add_cancel]
  have hb2' : rotr32 (b1 ^^^ c2) 7 = b2 := by
    rw [← hb1, u32_xor_cancel_right, rotr32_rotl32_7]
  simp only [ha1', hd1', hc1', hb1', ha2', hd2', hc2', hb2']

/-- `b3G` is injective in `(a, b, c, d)` for any fixed `(mx, my)`. -/
theorem b3G_injective {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ mx my : UInt32}
    (h : b3G a₁ b₁ c₁ d₁ mx my = b3G a₂ b₂ c₂ d₂ mx my) :
    (a₁, b₁, c₁, d₁) = (a₂, b₂, c₂, d₂) := by
  have h1 := b3GInv_b3G a₁ b₁ c₁ d₁ mx my
  have h2 := b3GInv_b3G a₂ b₂ c₂ d₂ mx my
  rw [h] at h1
  exact h1.symm.trans h2

/-- 8-word chaining value (256 bits, 8 little-endian `UInt32` words). -/
structure CV8 where
  w0 : UInt32
  w1 : UInt32
  w2 : UInt32
  w3 : UInt32
  w4 : UInt32
  w5 : UInt32
  w6 : UInt32
  w7 : UInt32
  deriving DecidableEq, Repr

/-- 16-word message or parent-pair block (64 bytes, 16 little-endian `UInt32` words). -/
structure Msg16 where
  m0  : UInt32
  m1  : UInt32
  m2  : UInt32
  m3  : UInt32
  m4  : UInt32
  m5  : UInt32
  m6  : UInt32
  m7  : UInt32
  m8  : UInt32
  m9  : UInt32
  m10 : UInt32
  m11 : UInt32
  m12 : UInt32
  m13 : UInt32
  m14 : UInt32
  m15 : UInt32
  deriving DecidableEq, Repr

/-- 16-word flat BLAKE3 internal state matrix (mirrors `struct B3State`). -/
structure B3State where
  s0  : UInt32
  s1  : UInt32
  s2  : UInt32
  s3  : UInt32
  s4  : UInt32
  s5  : UInt32
  s6  : UInt32
  s7  : UInt32
  s8  : UInt32
  s9  : UInt32
  s10 : UInt32
  s11 : UInt32
  s12 : UInt32
  s13 : UInt32
  s14 : UInt32
  s15 : UInt32
  deriving DecidableEq, Repr

/-- Official BLAKE3-256 initialization vector (SHA-256 IV). -/
def BLAKE3_IV : CV8 :=
  { w0 := 0x6A09E667, w1 := 0xBB67AE85, w2 := 0x3C6EF372, w3 := 0xA54FF53A
  , w4 := 0x510E527F, w5 := 0x9B05688C, w6 := 0x1F83D9AB, w7 := 0x5BE0CD19 }

/-- All-zero 16-word message block. -/
def ZERO_MSG16 : Msg16 :=
  { m0 := 0, m1 := 0, m2 := 0, m3 := 0, m4 := 0, m5 := 0, m6 := 0, m7 := 0
  , m8 := 0, m9 := 0, m10 := 0, m11 := 0, m12 := 0, m13 := 0, m14 := 0, m15 := 0 }

/-- BLAKE3 message-schedule index permutation `σ` (`[2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8]`). -/
def msgPermuteIdx (i : Fin 16) : Fin 16 :=
  match i.val with
  | 0  => ⟨2,  by decide⟩
  | 1  => ⟨6,  by decide⟩
  | 2  => ⟨3,  by decide⟩
  | 3  => ⟨10, by decide⟩
  | 4  => ⟨7,  by decide⟩
  | 5  => ⟨0,  by decide⟩
  | 6  => ⟨4,  by decide⟩
  | 7  => ⟨13, by decide⟩
  | 8  => ⟨1,  by decide⟩
  | 9  => ⟨11, by decide⟩
  | 10 => ⟨12, by decide⟩
  | 11 => ⟨5,  by decide⟩
  | 12 => ⟨9,  by decide⟩
  | 13 => ⟨14, by decide⟩
  | 14 => ⟨15, by decide⟩
  | _  => ⟨8,  by decide⟩

/-- Inverse of `msgPermuteIdx`. -/
def msgPermuteIdxInv (i : Fin 16) : Fin 16 :=
  match i.val with
  | 0  => ⟨5,  by decide⟩
  | 1  => ⟨8,  by decide⟩
  | 2  => ⟨0,  by decide⟩
  | 3  => ⟨2,  by decide⟩
  | 4  => ⟨6,  by decide⟩
  | 5  => ⟨11, by decide⟩
  | 6  => ⟨1,  by decide⟩
  | 7  => ⟨4,  by decide⟩
  | 8  => ⟨15, by decide⟩
  | 9  => ⟨12, by decide⟩
  | 10 => ⟨3,  by decide⟩
  | 11 => ⟨9,  by decide⟩
  | 12 => ⟨10, by decide⟩
  | 13 => ⟨7,  by decide⟩
  | 14 => ⟨13, by decide⟩
  | _  => ⟨14, by decide⟩

/-- Iterate `msgPermuteIdx` `k` times. -/
def msgPermuteIdxPow : Nat → Fin 16 → Fin 16
  | 0,     i => i
  | k + 1, i => msgPermuteIdx (msgPermuteIdxPow k i)

/-- `msgPermuteIdx` is a bijection on `Fin 16`. -/
theorem msgPermuteIdx_left_inv : ∀ i : Fin 16, msgPermuteIdxInv (msgPermuteIdx i) = i := by
  decide

theorem msgPermuteIdx_right_inv : ∀ i : Fin 16, msgPermuteIdx (msgPermuteIdxInv i) = i := by
  decide

/-- `msgPermuteIdx` has no fixed points (derangement). -/
theorem msgPermuteIdx_no_fixed_points : ∀ i : Fin 16, msgPermuteIdx i ≠ i := by
  decide

/-- `msgPermuteIdx` has exact order 8 (`σ^8 = id` and `σ^k ≠ id` for `1 ≤ k ≤ 7`),
    so all 7 BLAKE3 round schedules `σ^0 .. σ^6` are pairwise distinct. -/
theorem msgPermuteIdx_order_8 :
    (∀ i : Fin 16, msgPermuteIdxPow 8 i = i) ∧
    (∀ k : Fin 7, ∃ i : Fin 16, msgPermuteIdxPow (k.val + 1) i ≠ i) := by
  decide

/-- Permute a 16-word message block according to `σ` (mirrors `b3_permute_words`). -/
def permuteMsg (m : Msg16) : Msg16 :=
  { m0  := m.m2,  m1  := m.m6,  m2  := m.m3,  m3  := m.m10
  , m4  := m.m7,  m5  := m.m0,  m6  := m.m4,  m7  := m.m13
  , m8  := m.m1,  m9  := m.m11, m10 := m.m12, m11 := m.m5
  , m12 := m.m9,  m13 := m.m14, m14 := m.m15, m15 := m.m8 }

/-- Inverse of `permuteMsg`. -/
def permuteMsgInv (m : Msg16) : Msg16 :=
  { m0  := m.m5,  m1  := m.m8,  m2  := m.m0,  m3  := m.m2
  , m4  := m.m6,  m5  := m.m11, m6  := m.m1,  m7  := m.m4
  , m8  := m.m15, m9  := m.m12, m10 := m.m3,  m11 := m.m9
  , m12 := m.m10, m13 := m.m7,  m14 := m.m13, m15 := m.m14 }

theorem permuteMsgInv_permuteMsg (m : Msg16) : permuteMsgInv (permuteMsg m) = m := by
  cases m; rfl

theorem permuteMsg_permuteMsgInv (m : Msg16) : permuteMsg (permuteMsgInv m) = m := by
  cases m; rfl

/-- Column mixing half-round: 4 independent column quarter-rounds. -/
def b3ColumnStep (st : B3State) (m : Msg16) : B3State :=
  let (a0, a4, a8,  a12) := b3G st.s0 st.s4 st.s8  st.s12 m.m0 m.m1
  let (a1, a5, a9,  a13) := b3G st.s1 st.s5 st.s9  st.s13 m.m2 m.m3
  let (a2, a6, a10, a14) := b3G st.s2 st.s6 st.s10 st.s14 m.m4 m.m5
  let (a3, a7, a11, a15) := b3G st.s3 st.s7 st.s11 st.s15 m.m6 m.m7
  { s0 := a0, s1 := a1, s2 := a2,  s3 := a3
  , s4 := a4, s5 := a5, s6 := a6,  s7 := a7
  , s8 := a8, s9 := a9, s10 := a10, s11 := a11
  , s12 := a12, s13 := a13, s14 := a14, s15 := a15 }

/-- Exact inverse of `b3ColumnStep`. -/
def b3ColumnStepInv (st : B3State) (m : Msg16) : B3State :=
  let (a0, a4, a8,  a12) := b3GInv st.s0 st.s4 st.s8  st.s12 m.m0 m.m1
  let (a1, a5, a9,  a13) := b3GInv st.s1 st.s5 st.s9  st.s13 m.m2 m.m3
  let (a2, a6, a10, a14) := b3GInv st.s2 st.s6 st.s10 st.s14 m.m4 m.m5
  let (a3, a7, a11, a15) := b3GInv st.s3 st.s7 st.s11 st.s15 m.m6 m.m7
  { s0 := a0, s1 := a1, s2 := a2,  s3 := a3
  , s4 := a4, s5 := a5, s6 := a6,  s7 := a7
  , s8 := a8, s9 := a9, s10 := a10, s11 := a11
  , s12 := a12, s13 := a13, s14 := a14, s15 := a15 }

/-- Diagonal mixing half-round: 4 independent wrapped diagonal quarter-rounds. -/
def b3DiagStep (st : B3State) (m : Msg16) : B3State :=
  let (s0, s5, s10, s15) := b3G st.s0 st.s5 st.s10 st.s15 m.m8  m.m9
  let (s1, s6, s11, s12) := b3G st.s1 st.s6 st.s11 st.s12 m.m10 m.m11
  let (s2, s7, s8,  s13) := b3G st.s2 st.s7 st.s8  st.s13 m.m12 m.m13
  let (s3, s4, s9,  s14) := b3G st.s3 st.s4 st.s9  st.s14 m.m14 m.m15
  { s0 := s0, s1 := s1, s2 := s2,  s3 := s3
  , s4 := s4, s5 := s5, s6 := s6,  s7 := s7
  , s8 := s8, s9 := s9, s10 := s10, s11 := s11
  , s12 := s12, s13 := s13, s14 := s14, s15 := s15 }

/-- Exact inverse of `b3DiagStep`. -/
def b3DiagStepInv (st : B3State) (m : Msg16) : B3State :=
  let (s0, s5, s10, s15) := b3GInv st.s0 st.s5 st.s10 st.s15 m.m8  m.m9
  let (s1, s6, s11, s12) := b3GInv st.s1 st.s6 st.s11 st.s12 m.m10 m.m11
  let (s2, s7, s8,  s13) := b3GInv st.s2 st.s7 st.s8  st.s13 m.m12 m.m13
  let (s3, s4, s9,  s14) := b3GInv st.s3 st.s4 st.s9  st.s14 m.m14 m.m15
  { s0 := s0, s1 := s1, s2 := s2,  s3 := s3
  , s4 := s4, s5 := s5, s6 := s6,  s7 := s7
  , s8 := s8, s9 := s9, s10 := s10, s11 := s11
  , s12 := s12, s13 := s13, s14 := s14, s15 := s15 }

theorem b3ColumnStepInv_b3ColumnStep (st : B3State) (m : Msg16) :
    b3ColumnStepInv (b3ColumnStep st m) m = st := by
  cases st with
  | mk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 =>
    have h0 := b3GInv_b3G s0 s4 s8  s12 m.m0 m.m1
    have h1 := b3GInv_b3G s1 s5 s9  s13 m.m2 m.m3
    have h2 := b3GInv_b3G s2 s6 s10 s14 m.m4 m.m5
    have h3 := b3GInv_b3G s3 s7 s11 s15 m.m6 m.m7
    dsimp only [b3ColumnStepInv, b3ColumnStep]
    dsimp only at h0 h1 h2 h3
    rw [h0, h1, h2, h3]

theorem b3ColumnStep_b3ColumnStepInv (st : B3State) (m : Msg16) :
    b3ColumnStep (b3ColumnStepInv st m) m = st := by
  cases st with
  | mk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 =>
    have h0 := b3G_b3GInv s0 s4 s8  s12 m.m0 m.m1
    have h1 := b3G_b3GInv s1 s5 s9  s13 m.m2 m.m3
    have h2 := b3G_b3GInv s2 s6 s10 s14 m.m4 m.m5
    have h3 := b3G_b3GInv s3 s7 s11 s15 m.m6 m.m7
    dsimp only [b3ColumnStep, b3ColumnStepInv]
    dsimp only at h0 h1 h2 h3
    rw [h0, h1, h2, h3]

theorem b3DiagStepInv_b3DiagStep (st : B3State) (m : Msg16) :
    b3DiagStepInv (b3DiagStep st m) m = st := by
  cases st with
  | mk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 =>
    have h0 := b3GInv_b3G s0 s5 s10 s15 m.m8  m.m9
    have h1 := b3GInv_b3G s1 s6 s11 s12 m.m10 m.m11
    have h2 := b3GInv_b3G s2 s7 s8  s13 m.m12 m.m13
    have h3 := b3GInv_b3G s3 s4 s9  s14 m.m14 m.m15
    dsimp only [b3DiagStepInv, b3DiagStep]
    dsimp only at h0 h1 h2 h3
    rw [h0, h1, h2, h3]

theorem b3DiagStep_b3DiagStepInv (st : B3State) (m : Msg16) :
    b3DiagStep (b3DiagStepInv st m) m = st := by
  cases st with
  | mk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 =>
    have h0 := b3G_b3GInv s0 s5 s10 s15 m.m8  m.m9
    have h1 := b3G_b3GInv s1 s6 s11 s12 m.m10 m.m11
    have h2 := b3G_b3GInv s2 s7 s8  s13 m.m12 m.m13
    have h3 := b3G_b3GInv s3 s4 s9  s14 m.m14 m.m15
    dsimp only [b3DiagStep, b3DiagStepInv]
    dsimp only at h0 h1 h2 h3
    rw [h0, h1, h2, h3]

/-- One full BLAKE3 round: column mixing followed by diagonal mixing (mirrors `b3_round`). -/
def b3Round (st : B3State) (m : Msg16) : B3State :=
  b3DiagStep (b3ColumnStep st m) m

/-- Exact inverse of one full BLAKE3 round. -/
def b3RoundInv (st : B3State) (m : Msg16) : B3State :=
  b3ColumnStepInv (b3DiagStepInv st m) m

theorem b3RoundInv_b3Round (st : B3State) (m : Msg16) :
    b3RoundInv (b3Round st m) m = st := by
  unfold b3RoundInv b3Round
  rw [b3DiagStepInv_b3DiagStep, b3ColumnStepInv_b3ColumnStep]

theorem b3Round_b3RoundInv (st : B3State) (m : Msg16) :
    b3Round (b3RoundInv st m) m = st := by
  unfold b3Round b3RoundInv
  rw [b3ColumnStep_b3ColumnStepInv, b3DiagStep_b3DiagStepInv]

/-- Exact 7-round BLAKE3 state permutation with message schedule `σ^0 .. σ^6`. -/
def b3SevenRounds (st0 : B3State) (m0 : Msg16) : B3State :=
  let m1 := permuteMsg m0
  let m2 := permuteMsg m1
  let m3 := permuteMsg m2
  let m4 := permuteMsg m3
  let m5 := permuteMsg m4
  let m6 := permuteMsg m5
  let st1 := b3Round st0 m0
  let st2 := b3Round st1 m1
  let st3 := b3Round st2 m2
  let st4 := b3Round st3 m3
  let st5 := b3Round st4 m4
  let st6 := b3Round st5 m5
  b3Round st6 m6

/-- Exact inverse of the 7-round BLAKE3 state permutation. -/
def b3SevenRoundsInv (st7 : B3State) (m0 : Msg16) : B3State :=
  let m1 := permuteMsg m0
  let m2 := permuteMsg m1
  let m3 := permuteMsg m2
  let m4 := permuteMsg m3
  let m5 := permuteMsg m4
  let m6 := permuteMsg m5
  let st6 := b3RoundInv st7 m6
  let st5 := b3RoundInv st6 m5
  let st4 := b3RoundInv st5 m4
  let st3 := b3RoundInv st4 m3
  let st2 := b3RoundInv st3 m2
  let st1 := b3RoundInv st2 m1
  b3RoundInv st1 m0

/-- The 7-round BLAKE3 permutation is an exact bijection on `B3State` for every `m0`. -/
theorem b3SevenRoundsInv_b3SevenRounds (st0 : B3State) (m0 : Msg16) :
    b3SevenRoundsInv (b3SevenRounds st0 m0) m0 = st0 := by
  unfold b3SevenRoundsInv b3SevenRounds
  dsimp only
  rw [b3RoundInv_b3Round, b3RoundInv_b3Round, b3RoundInv_b3Round,
      b3RoundInv_b3Round, b3RoundInv_b3Round, b3RoundInv_b3Round,
      b3RoundInv_b3Round]

theorem b3SevenRounds_b3SevenRoundsInv (st7 : B3State) (m0 : Msg16) :
    b3SevenRounds (b3SevenRoundsInv st7 m0) m0 = st7 := by
  unfold b3SevenRounds b3SevenRoundsInv
  dsimp only
  rw [b3Round_b3RoundInv, b3Round_b3RoundInv, b3Round_b3RoundInv,
      b3Round_b3RoundInv, b3Round_b3RoundInv, b3Round_b3RoundInv,
      b3Round_b3RoundInv]

theorem b3SevenRounds_injective {st₁ st₂ : B3State} {m : Msg16}
    (h : b3SevenRounds st₁ m = b3SevenRounds st₂ m) : st₁ = st₂ := by
  have h1 := b3SevenRoundsInv_b3SevenRounds st₁ m
  have h2 := b3SevenRoundsInv_b3SevenRounds st₂ m
  rw [h] at h1
  exact h1.symm.trans h2

/-! ============================================================================
    SECTION 3: FULL 16-WORD BLAKE3 COMPRESSION & FEED-FORWARD INJECTIVITY
    ============================================================================ -/

/-- Build the initial 16-word BLAKE3 compression state matrix from
    `(cv, counter, blockLen, flags)` (mirrors `b3_compress` in `blake3_compress.zed`). -/
def b3InitState (cv : CV8) (counter : UInt64) (blockLen : UInt32) (flags : UInt32) : B3State :=
  { s0  := cv.w0, s1  := cv.w1, s2  := cv.w2, s3  := cv.w3
  , s4  := cv.w4, s5  := cv.w5, s6  := cv.w6, s7  := cv.w7
  , s8  := BLAKE3_IV.w0, s9  := BLAKE3_IV.w1, s10 := BLAKE3_IV.w2, s11 := BLAKE3_IV.w3
  , s12 := counter.toUInt32
  , s13 := (counter >>> 32).toUInt32
  , s14 := blockLen
  , s15 := flags }

/-- Final BLAKE3 feed-forward XOR:
    `out[i] = final[i] ^^^ final[i+8]` and `out[i+8] = final[i+8] ^^^ cv[i]`. -/
def b3FeedForward (finalSt : B3State) (cv : CV8) : B3State :=
  { s0  := finalSt.s0  ^^^ finalSt.s8,  s1  := finalSt.s1  ^^^ finalSt.s9
  , s2  := finalSt.s2  ^^^ finalSt.s10, s3  := finalSt.s3  ^^^ finalSt.s11
  , s4  := finalSt.s4  ^^^ finalSt.s12, s5  := finalSt.s5  ^^^ finalSt.s13
  , s6  := finalSt.s6  ^^^ finalSt.s14, s7  := finalSt.s7  ^^^ finalSt.s15
  , s8  := finalSt.s8  ^^^ cv.w0,       s9  := finalSt.s9  ^^^ cv.w1
  , s10 := finalSt.s10 ^^^ cv.w2,       s11 := finalSt.s11 ^^^ cv.w3
  , s12 := finalSt.s12 ^^^ cv.w4,       s13 := finalSt.s13 ^^^ cv.w5
  , s14 := finalSt.s14 ^^^ cv.w6,       s15 := finalSt.s15 ^^^ cv.w7 }

/-- Exact inverse of `b3FeedForward` given `cv`. -/
def b3FeedForwardInv (outSt : B3State) (cv : CV8) : B3State :=
  let f8  := outSt.s8  ^^^ cv.w0
  let f9  := outSt.s9  ^^^ cv.w1
  let f10 := outSt.s10 ^^^ cv.w2
  let f11 := outSt.s11 ^^^ cv.w3
  let f12 := outSt.s12 ^^^ cv.w4
  let f13 := outSt.s13 ^^^ cv.w5
  let f14 := outSt.s14 ^^^ cv.w6
  let f15 := outSt.s15 ^^^ cv.w7
  { s0  := outSt.s0 ^^^ f8,  s1  := outSt.s1 ^^^ f9
  , s2  := outSt.s2 ^^^ f10, s3  := outSt.s3 ^^^ f11
  , s4  := outSt.s4 ^^^ f12, s5  := outSt.s5 ^^^ f13
  , s6  := outSt.s6 ^^^ f14, s7  := outSt.s7 ^^^ f15
  , s8  := f8,  s9  := f9,  s10 := f10, s11 := f11
  , s12 := f12, s13 := f13, s14 := f14, s15 := f15 }

theorem b3FeedForwardInv_b3FeedForward (finalSt : B3State) (cv : CV8) :
    b3FeedForwardInv (b3FeedForward finalSt cv) cv = finalSt := by
  cases finalSt
  unfold b3FeedForwardInv b3FeedForward
  dsimp only
  simp only [u32_xor_cancel_right]

/-- Full 16-word BLAKE3 compression function (mirrors `b3_compress`). -/
def b3Compress (cv : CV8) (m : Msg16) (counter : UInt64) (blockLen : UInt32) (flags : UInt32) :
    B3State :=
  b3FeedForward (b3SevenRounds (b3InitState cv counter blockLen flags) m) cv

/-- Extract the first 8 words (chaining value) from a 16-word compression output
    (mirrors `b3_first_8_words`). -/
def first8Words (st : B3State) : CV8 :=
  { w0 := st.s0, w1 := st.s1, w2 := st.s2, w3 := st.s3
  , w4 := st.s4, w5 := st.s5, w6 := st.s6, w7 := st.s7 }

/-- 8-word compressed chaining value. -/
def b3CompressCV (cv : CV8) (m : Msg16) (counter : UInt64) (blockLen : UInt32) (flags : UInt32) :
    CV8 :=
  first8Words (b3Compress cv m counter blockLen flags)

private theorem u64_toUInt32_toNat (a : UInt64) : a.toUInt32.toNat = a.toNat % 2 ^ 32 := by
  rw [UInt64.toUInt32]
  exact UInt32.toNat_ofNat'

private theorem u64_shr32_toUInt32_toNat (a : UInt64) :
    (a >>> 32).toUInt32.toNat = a.toNat / 2 ^ 32 := by
  rw [u64_toUInt32_toNat, UInt64.toNat_shiftRight]
  have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [h32, Nat.shiftRight_eq_div_pow]
  have hlt : a.toNat / 2 ^ 32 < 2 ^ 32 := by
    have ha : a.toNat < 2 ^ 64 := a.toNat_lt
    omega
  exact Nat.mod_eq_of_lt hlt

private theorem u64_eq_of_lo_hi {a b : UInt64}
    (hlo : a.toUInt32 = b.toUInt32)
    (hhi : (a >>> 32).toUInt32 = (b >>> 32).toUInt32) : a = b := by
  apply u64_eq_of_toNat_eq
  have hlo' : a.toNat % 2 ^ 32 = b.toNat % 2 ^ 32 := by
    rw [← u64_toUInt32_toNat a, ← u64_toUInt32_toNat b, hlo]
  have hhi' : a.toNat / 2 ^ 32 = b.toNat / 2 ^ 32 := by
    rw [← u64_shr32_toUInt32_toNat a, ← u64_shr32_toUInt32_toNat b, hhi]
  have ha := Nat.div_add_mod a.toNat (2 ^ 32)
  have hb := Nat.div_add_mod b.toNat (2 ^ 32)
  omega

/-- **Unconditional Compression Parameter Injectivity**:
    For any fixed `(cv, m)`, the full 16-word BLAKE3 compression output uniquely determines
    `(counter, blockLen, flags)`. In particular, two different domain-separation flag words,
    XOF block counters, or block lengths can NEVER collide on the 16-word compression output! -/
theorem b3Compress_params_injective {cv : CV8} {m : Msg16}
    {ctr₁ ctr₂ : UInt64} {len₁ len₂ fl₁ fl₂ : UInt32}
    (h : b3Compress cv m ctr₁ len₁ fl₁ = b3Compress cv m ctr₂ len₂ fl₂) :
    ctr₁ = ctr₂ ∧ len₁ = len₂ ∧ fl₁ = fl₂ := by
  unfold b3Compress at h
  have hff : b3SevenRounds (b3InitState cv ctr₁ len₁ fl₁) m =
             b3SevenRounds (b3InitState cv ctr₂ len₂ fl₂) m := by
    have h1 := b3FeedForwardInv_b3FeedForward (b3SevenRounds (b3InitState cv ctr₁ len₁ fl₁) m) cv
    have h2 := b3FeedForwardInv_b3FeedForward (b3SevenRounds (b3InitState cv ctr₂ len₂ fl₂) m) cv
    rw [h] at h1
    exact h1.symm.trans h2
  have hinit : b3InitState cv ctr₁ len₁ fl₁ = b3InitState cv ctr₂ len₂ fl₂ :=
    b3SevenRounds_injective hff
  unfold b3InitState at hinit
  injection hinit with _ _ _ _ _ _ _ _ _ _ _ _ h12 h13 h14 h15
  exact ⟨u64_eq_of_lo_hi h12 h13, h14, h15⟩

/-- Corollary: distinct domain flags guarantee distinct 16-word compression outputs. -/
theorem b3Compress_flags_distinct {cv : CV8} {m : Msg16}
    {ctr : UInt64} {len fl₁ fl₂ : UInt32} (hne : fl₁ ≠ fl₂) :
    b3Compress cv m ctr len fl₁ ≠ b3Compress cv m ctr len fl₂ := by
  intro heq
  exact hne (b3Compress_params_injective heq).2.2

/-- Corollary: distinct XOF block counters guarantee distinct 64-byte root output blocks. -/
theorem b3Compress_xof_counter_distinct {cv : CV8} {m : Msg16}
    {ctr₁ ctr₂ : UInt64} {len fl : UInt32} (hne : ctr₁ ≠ ctr₂) :
    b3Compress cv m ctr₁ len fl ≠ b3Compress cv m ctr₂ len fl := by
  intro heq
  exact hne (b3Compress_params_injective heq).1

/-! ============================================================================
    SECTION 4: DOMAIN-SEPARATION FLAGS & BITMASK ORTHOGONALITY ALGEBRA
    ============================================================================ -/

/-- Official BLAKE3 domain-separation bit flags (bits 0..6). -/
def FLAG_CHUNK_START         : UInt32 := 1   -- 1 << 0
def FLAG_CHUNK_END           : UInt32 := 2   -- 1 << 1
def FLAG_PARENT              : UInt32 := 4   -- 1 << 2
def FLAG_ROOT                : UInt32 := 8   -- 1 << 3
def FLAG_KEYED_HASH          : UInt32 := 16  -- 1 << 4
def FLAG_DERIVE_KEY_CONTEXT  : UInt32 := 32  -- 1 << 5
def FLAG_DERIVE_KEY_MATERIAL : UInt32 := 64  -- 1 << 6

/-- Indexed lookup of the 7 official BLAKE3 domain flags. -/
def domainFlagAt (i : Fin 7) : UInt32 :=
  match i.val with
  | 0 => FLAG_CHUNK_START
  | 1 => FLAG_CHUNK_END
  | 2 => FLAG_PARENT
  | 3 => FLAG_ROOT
  | 4 => FLAG_KEYED_HASH
  | 5 => FLAG_DERIVE_KEY_CONTEXT
  | _ => FLAG_DERIVE_KEY_MATERIAL

/-- The four mutually exclusive BLAKE3 base operational modes. -/
inductive BaseMode where
  | unkeyed
  | keyedHash
  | deriveKeyContext
  | deriveKeyMaterial
  deriving DecidableEq, Repr

/-- The five mutually exclusive structural node roles in a BLAKE3 Merkle tree. -/
inductive NodeRole where
  | chunkStartOnly    -- first 64B block of a multi-block chunk
  | chunkMiddle       -- interior 64B block of a multi-block chunk
  | chunkEndOnly      -- final block of a multi-block chunk
  | chunkSingleBlock  -- sole block (0..64B) of a 1-block chunk
  | parentNode        -- internal Merkle parent merging two 32B child CVs
  deriving DecidableEq, Repr

/-- Encode `BaseMode` into its canonical domain-flag bits (`0, 16, 32, 64`). -/
def baseModeFlags : BaseMode → UInt32
  | .unkeyed           => 0
  | .keyedHash         => FLAG_KEYED_HASH
  | .deriveKeyContext  => FLAG_DERIVE_KEY_CONTEXT
  | .deriveKeyMaterial => FLAG_DERIVE_KEY_MATERIAL

/-- Encode `NodeRole` into its canonical structural flag bits (`0..4`). -/
def nodeRoleFlags : NodeRole → UInt32
  | .chunkStartOnly   => FLAG_CHUNK_START
  | .chunkMiddle      => 0
  | .chunkEndOnly     => FLAG_CHUNK_END
  | .chunkSingleBlock => FLAG_CHUNK_START ||| FLAG_CHUNK_END
  | .parentNode       => FLAG_PARENT

/-- Full canonical BLAKE3 domain flag word for `(mode, role, isRoot)`. -/
def encodeFlags (mode : BaseMode) (role : NodeRole) (isRoot : Bool) : UInt32 :=
  baseModeFlags mode ||| nodeRoleFlags role ||| (if isRoot then FLAG_ROOT else 0)

/-- Predicate classifying leaf roles vs. parent role. -/
def NodeRole.isLeaf : NodeRole → Bool
  | .parentNode => false
  | _           => true

/-- All 7 official BLAKE3 flag constants are non-zero and pairwise bitwise-disjoint. -/
theorem domain_flags_pairwise_orthogonal :
    (∀ i : Fin 7, domainFlagAt i ≠ 0) ∧
    (∀ i : Fin 7, ∀ j : Fin 7, i ≠ j → (domainFlagAt i &&& domainFlagAt j) = 0) := by
  decide

/-- **Complete Domain-Separation Injectivity**:
    The canonical flag word `encodeFlags mode role isRoot` uniquely identifies all three
    components `(mode, role, isRoot)` with zero ambiguity across all `4 × 5 × 2 = 40` states. -/
theorem encodeFlags_injective {m₁ m₂ : BaseMode} {r₁ r₂ : NodeRole} {rt₁ rt₂ : Bool}
    (h : encodeFlags m₁ r₁ rt₁ = encodeFlags m₂ r₂ rt₂) :
    m₁ = m₂ ∧ r₁ = r₂ ∧ rt₁ = rt₂ := by
  cases m₁ <;> cases m₂ <;> cases r₁ <;> cases r₂ <;> cases rt₁ <;> cases rt₂ <;>
    first | exact ⟨rfl, rfl, rfl⟩ | (simp [encodeFlags, baseModeFlags, nodeRoleFlags,
      FLAG_CHUNK_START, FLAG_CHUNK_END, FLAG_PARENT, FLAG_ROOT,
      FLAG_KEYED_HASH, FLAG_DERIVE_KEY_CONTEXT, FLAG_DERIVE_KEY_MATERIAL] at h)

/-- Leaf roles never set `FLAG_PARENT`; parent nodes always set `FLAG_PARENT` and
    never set `FLAG_CHUNK_START` or `FLAG_CHUNK_END`. -/
theorem leaf_parent_flags_disjoint (m : BaseMode) (r : NodeRole) (rt : Bool) :
    (r.isLeaf = true → (encodeFlags m r rt &&& FLAG_PARENT) = 0) ∧
    (r = .parentNode →
      (encodeFlags m r rt &&& FLAG_PARENT) = FLAG_PARENT ∧
      (encodeFlags m r rt &&& FLAG_CHUNK_START) = 0 ∧
      (encodeFlags m r rt &&& FLAG_CHUNK_END) = 0) := by
  cases m <;> cases r <;> cases rt <;> decide

/-- Internal chaining-value compressions (`isRoot = false`) never set `FLAG_ROOT`;
    root XOF compressions (`isRoot = true`) always set `FLAG_ROOT`. -/
theorem nonroot_root_flags_disjoint (m : BaseMode) (r : NodeRole) :
    (encodeFlags m r false &&& FLAG_ROOT) = 0 ∧
    (encodeFlags m r true  &&& FLAG_ROOT) = FLAG_ROOT := by
  cases m <;> cases r <;> decide

/-- **End-to-End Compression Domain Separation**:
    Any two BLAKE3 compression calls with identical `(cv, m, counter, blockLen)` but
    different `(BaseMode, NodeRole, isRoot)` context MUST produce distinct 16-word outputs. -/
theorem b3Compress_domain_separated {cv : CV8} {m : Msg16} {ctr : UInt64} {len : UInt32}
    {m₁ m₂ : BaseMode} {r₁ r₂ : NodeRole} {rt₁ rt₂ : Bool}
    (hne : (m₁, r₁, rt₁) ≠ (m₂, r₂, rt₂)) :
    b3Compress cv m ctr len (encodeFlags m₁ r₁ rt₁) ≠
    b3Compress cv m ctr len (encodeFlags m₂ r₂ rt₂) := by
  apply b3Compress_flags_distinct
  intro heq
  have ⟨hm, hr, hrt⟩ := encodeFlags_injective heq
  subst hm; subst hr; subst hrt
  exact hne rfl

/-! ============================================================================
    SECTION 5: MERKLE TREE PARENT CHAINING & STREAMING CV STACK SOUNDNESS
    ============================================================================ -/

/-- Deferred BLAKE3 compression output (mirrors `struct Blake3Output` in `blake3.zed`). -/
structure B3Output where
  inputCV    : CV8
  blockWords : Msg16
  counter    : UInt64
  blockLen   : UInt32
  flags      : UInt32
  deriving DecidableEq, Repr

/-- Compute the 8-word internal chaining value of a non-root `B3Output`. -/
def B3Output.chainingValue (o : B3Output) : CV8 :=
  b3CompressCV o.inputCV o.blockWords o.counter o.blockLen o.flags

/-- Compute XOF root block `blkCtr` (16 words = 64 bytes) with `FLAG_ROOT` OR'd in. -/
def B3Output.rootBlock (o : B3Output) (blkCtr : UInt64) : B3State :=
  b3Compress o.inputCV o.blockWords blkCtr o.blockLen (o.flags ||| FLAG_ROOT)

/-- Concatenate two 8-word child CVs into a 16-word parent message block
    (mirrors `parent_output` in `blake3.zed`). -/
def parentBlock (leftCV rightCV : CV8) : Msg16 :=
  { m0 := leftCV.w0,  m1 := leftCV.w1,  m2 := leftCV.w2,  m3 := leftCV.w3
  , m4 := leftCV.w4,  m5 := leftCV.w5,  m6 := leftCV.w6,  m7 := leftCV.w7
  , m8 := rightCV.w0, m9 := rightCV.w1, m10 := rightCV.w2, m11 := rightCV.w3
  , m12 := rightCV.w4, m13 := rightCV.w5, m14 := rightCV.w6, m15 := rightCV.w7 }

/-- Construct a parent `B3Output` merging `leftCV` and `rightCV` under `(keyWords, mode)`
    with `counter = 0`, `blockLen = 64`, and `flags = baseModeFlags mode ||| FLAG_PARENT`. -/
def parentOutput (leftCV rightCV keyWords : CV8) (mode : BaseMode) : B3Output :=
  { inputCV    := keyWords
  , blockWords := parentBlock leftCV rightCV
  , counter    := 0
  , blockLen   := 64
  , flags      := baseModeFlags mode ||| FLAG_PARENT }

/-- Compute the 8-word chaining value of an internal Merkle parent merge. -/
def parentCV (leftCV rightCV keyWords : CV8) (mode : BaseMode) : CV8 :=
  (parentOutput leftCV rightCV keyWords mode).chainingValue

/-- `parentBlock` is injective: distinct child CV pairs never produce the same 16-word block. -/
theorem parentBlock_injective {l₁ r₁ l₂ r₂ : CV8}
    (h : parentBlock l₁ r₁ = parentBlock l₂ r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  cases l₁; cases r₁; cases l₂; cases r₂
  unfold parentBlock at h
  injection h with h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
  subst h8; subst h9; subst h10; subst h11; subst h12; subst h13; subst h14; subst h15
  exact ⟨rfl, rfl⟩

/-- Every `parentOutput` carries exact canonical `parentNode` flags (without `FLAG_ROOT`). -/
theorem parentOutput_flags_canonical (leftCV rightCV keyWords : CV8) (mode : BaseMode) :
    (parentOutput leftCV rightCV keyWords mode).flags = encodeFlags mode .parentNode false := by
  cases mode <;> rfl

/-- Every `parentOutput` has `FLAG_PARENT` set, `FLAG_ROOT` clear, `counter = 0`, `blockLen = 64`. -/
theorem parentOutput_invariants (leftCV rightCV keyWords : CV8) (mode : BaseMode) :
    let o := parentOutput leftCV rightCV keyWords mode
    o.counter = 0 ∧
    o.blockLen = 64 ∧
    (o.flags &&& FLAG_PARENT) = FLAG_PARENT ∧
    (o.flags &&& FLAG_ROOT) = 0 ∧
    (o.flags &&& FLAG_CHUNK_START) = 0 ∧
    (o.flags &&& FLAG_CHUNK_END) = 0 := by
  dsimp only [parentOutput]
  cases mode <;> decide

/-- Reference binary Merkle tree over leaf `B3Output`s. -/
inductive B3Tree where
  | leaf   (out : B3Output)
  | parent (left right : B3Tree)
  deriving DecidableEq, Repr

/-- Number of leaf chunks in a `B3Tree`. -/
def B3Tree.leafCount : B3Tree → Nat
  | .leaf _      => 1
  | .parent l r  => l.leafCount + r.leafCount

/-- Evaluate a `B3Tree` to its root `B3Output` (internal nodes use `chainingValue`,
    the root returns `B3Output` so `FLAG_ROOT` can be attached on XOF output). -/
def B3Tree.evalOutput (keyWords : CV8) (mode : BaseMode) : B3Tree → B3Output
  | .leaf o     => o
  | .parent l r =>
    parentOutput (l.evalOutput keyWords mode).chainingValue
                 (r.evalOutput keyWords mode).chainingValue
                 keyWords mode

/-- Evaluate a `B3Tree` to its 8-word internal chaining value. -/
def B3Tree.evalCV (keyWords : CV8) (mode : BaseMode) (t : B3Tree) : CV8 :=
  (t.evalOutput keyWords mode).chainingValue

/-- A `B3Tree` is a complete balanced binary tree of height `k` (`2^k` leaves). -/
inductive CompleteTree : Nat → B3Tree → Prop where
  | leaf (o : B3Output) : CompleteTree 0 (.leaf o)
  | parent {k : Nat} {l r : B3Tree} :
      CompleteTree k l → CompleteTree k r → CompleteTree (k + 1) (.parent l r)

theorem CompleteTree.leafCount_eq {k : Nat} {t : B3Tree} (h : CompleteTree k t) :
    t.leafCount = 2 ^ k := by
  induction h with
  | leaf _ => rfl
  | parent _ _ ihl ihr =>
    simp [B3Tree.leafCount, ihl, ihr, Nat.pow_succ, Nat.mul_two]

/-- Binary popcount (number of `1`-bits in `n`). -/
def popcount : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let m := n + 1
    (m % 2) + popcount (m / 2)
termination_by n => n

theorem popcount_zero : popcount 0 = 0 := by
  simp [popcount]

theorem popcount_even {n : Nat} (hn : n > 0) (heven : n % 2 = 0) :
    popcount n = popcount (n / 2) := by
  match n, hn with
  | m + 1, _ =>
    rw [popcount]
    simp [heven]

theorem popcount_odd (k : Nat) : popcount (2 * k + 1) = 1 + popcount k := by
  rw [popcount]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hmod, hdiv]

theorem popcount_two_mul {k : Nat} (hk : k > 0) : popcount (2 * k) = popcount k := by
  have hgt : 2 * k > 0 := by omega
  have hev : (2 * k) % 2 = 0 := by omega
  rw [popcount_even hgt hev]
  have hdiv : (2 * k) / 2 = k := by omega
  rw [hdiv]

/-- `popcount n ≤ b` whenever `n < 2^b` (yields the BLAKE3 54-entry stack bound for `n < 2^54`). -/
theorem popcount_le_log2 : ∀ b n : Nat, n < 2 ^ b → popcount n ≤ b
  | 0, n, h => by
    have hn : n = 0 := by omega
    subst hn; simp [popcount_zero]
  | b + 1, 0, _ => by
    simp [popcount_zero]
  | b + 1, n + 1, h => by
    have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : (n + 1) / 2 < 2 ^ b := by omega
    have ih := popcount_le_log2 b ((n + 1) / 2) hdiv
    rw [popcount]
    have hmod : (n + 1) % 2 ≤ 1 := by omega
    omega

/-- Exact streaming CV stack collapse loop (mirrors `add_chunk_cv` in `blake3.zed`),
    structurally recursive on `stack` (head = top of stack). -/
def collapseCV : List CV8 → CV8 → Nat → CV8 → BaseMode → List CV8
  | [], curCV, _, _, _ => [curCV]
  | leftCV :: rest, curCV, totalChunks, keyWords, mode =>
    if totalChunks % 2 == 0 then
      if totalChunks == 0 then
        curCV :: leftCV :: rest
      else
        let merged := parentCV leftCV curCV keyWords mode
        collapseCV rest merged (totalChunks / 2) keyWords mode
    else
      curCV :: leftCV :: rest

/-- Push a newly completed chunk CV onto the Merkle CV stack (mirrors `add_chunk_cv`). -/
def addChunkCV (stack : List CV8) (newCV : CV8) (totalChunks : Nat)
    (keyWords : CV8) (mode : BaseMode) : List CV8 :=
  collapseCV stack newCV totalChunks keyWords mode

/-- Fold the pending CV stack from top (head) to bottom with the active final chunk's
    `B3Output` to produce the root `B3Output` (mirrors `Blake3Hasher.finalize_xof`). -/
def finalizeStack (stack : List CV8) (activeOut : B3Output)
    (keyWords : CV8) (mode : BaseMode) : B3Output :=
  match stack with
  | [] => activeOut
  | leftCV :: rest =>
    finalizeStack rest (parentOutput leftCV activeOut.chainingValue keyWords mode) keyWords mode

/-- Tree-level mirror of `collapseCV` operating on `List B3Tree` (structurally recursive). -/
def collapseTree : List B3Tree → B3Tree → Nat → List B3Tree
  | [], curTree, _ => [curTree]
  | leftT :: rest, curTree, totalChunks =>
    if totalChunks % 2 == 0 then
      if totalChunks == 0 then
        curTree :: leftT :: rest
      else
        collapseTree rest (.parent leftT curTree) (totalChunks / 2)
    else
      curTree :: leftT :: rest

/-- Fold a pending `List B3Tree` stack from top to bottom with the final active leaf tree
    into a single root `B3Tree`. -/
def finalizeTreeStack (stack : List B3Tree) (activeTree : B3Tree) : B3Tree :=
  match stack with
  | [] => activeTree
  | leftT :: rest => finalizeTreeStack rest (.parent leftT activeTree)

/-- Binary-representation invariant on the tree stack at height offset `k`:
    Every `1`-bit in `n` corresponds to one complete binary tree on the stack,
    in strictly increasing height order from top (head) to bottom (tail). -/
inductive TreeStackInv : Nat → Nat → List B3Tree → Prop where
  | zero (k : Nat) : TreeStackInv k 0 []
  | even {k n : Nat} {stk : List B3Tree} (hn : n > 0) :
      TreeStackInv (k + 1) n stk → TreeStackInv k (2 * n) stk
  | odd {k n : Nat} {t : B3Tree} {stk : List B3Tree} :
      CompleteTree k t → TreeStackInv (k + 1) n stk → TreeStackInv k (2 * n + 1) (t :: stk)

/-- Length of a stack satisfying `TreeStackInv k n stk` equals `popcount n`. -/
theorem TreeStackInv.length_eq_popcount {k n : Nat} {stk : List B3Tree}
    (h : TreeStackInv k n stk) : stk.length = popcount n := by
  induction h with
  | zero _ =>
    simp [popcount_zero]
  | @even k' n' stk' hn _ ih =>
    rw [ih, popcount_two_mul hn]
  | @odd k' n' t' stk' _ _ ih =>
    rw [List.length_cons, ih, popcount_odd, Nat.add_comm]

/-- Total leaves stored across all trees in `stk`. -/
def stackLeafCount (stk : List B3Tree) : Nat :=
  stk.foldr (fun t acc => t.leafCount + acc) 0

/-- Total leaves in a stack satisfying `TreeStackInv k n stk` equals `n * 2^k`. -/
theorem TreeStackInv.leafCount_eq {k n : Nat} {stk : List B3Tree}
    (h : TreeStackInv k n stk) : stackLeafCount stk = n * 2 ^ k := by
  induction h with
  | zero _ => simp [stackLeafCount]
  | @even k' n' stk' _ _ ih =>
    rw [ih, Nat.pow_succ]
    have hmul : 2 * n' * 2 ^ k' = n' * (2 ^ k' * 2) := by
      rw [Nat.mul_comm (2 ^ k') 2, ← Nat.mul_assoc, Nat.mul_comm 2 n']
    exact hmul.symm
  | @odd k' n' t' stk' hcomp _ ih =>
    simp only [stackLeafCount, List.foldr_cons]
    change t'.leafCount + stackLeafCount stk' = _
    rw [hcomp.leafCount_eq, ih, Nat.pow_succ]
    have hmul : (2 * n' + 1) * 2 ^ k' = 2 ^ k' + n' * (2 ^ k' * 2) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, Nat.mul_comm (2 ^ k') 2,
          ← Nat.mul_assoc, Nat.mul_comm 2 n']
    exact hmul.symm

/-- **Carry-Propagation Preservation Lemma**:
    Collapsing a complete height-`k` tree into a stack representing `n` height-`k` blocks
    yields a valid stack representing `n + 1` height-`k` blocks! -/
theorem collapseTree_preserves_inv {k n : Nat} {stk : List B3Tree} {t : B3Tree}
    (hinv : TreeStackInv k n stk) (ht : CompleteTree k t) :
    TreeStackInv k (n + 1) (collapseTree stk t (n + 1)) := by
  induction hinv generalizing t with
  | zero k =>
    unfold collapseTree
    exact TreeStackInv.odd ht (TreeStackInv.zero (k + 1))
  | @even k m stk hm hrest ih =>
    cases stk with
    | nil =>
      exfalso
      have hlc := hrest.leafCount_eq
      simp [stackLeafCount] at hlc
      have hpow : 2 ^ (k + 1) > 0 := Nat.pow_pos (by decide)
      have hmul : m * 2 ^ (k + 1) > 0 := Nat.mul_pos hm hpow
      omega
    | cons head tail =>
      unfold collapseTree
      have hbeq : ((2 * m + 1) % 2 == 0) = false := by
        cases h : ((2 * m + 1) % 2 == 0) with
        | false => rfl
        | true =>
          have := eq_of_beq h
          omega
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact TreeStackInv.odd ht hrest
  | @odd k m leftT rest hleft hrest ih =>
    unfold collapseTree
    have hsum : (2 * m + 1) + 1 = 2 * (m + 1) := by omega
    have hmod : ((2 * m + 1) + 1) % 2 = 0 := by omega
    have hnz : ((2 * m + 1) + 1 == 0) = false := by
      cases h : ((2 * m + 1) + 1 == 0) with
      | false => rfl
      | true =>
        have := eq_of_beq h
        omega
    have hbeq : (((2 * m + 1) + 1) % 2 == 0) = true := by
      rw [hmod]; rfl
    have hdiv : ((2 * m + 1) + 1) / 2 = m + 1 := by omega
    simp only [hbeq, ↓reduceIte, hnz, Bool.false_eq_true, hdiv]
    rw [hsum]
    exact TreeStackInv.even (Nat.succ_pos m) (ih (CompleteTree.parent hleft ht))

/-- Homomorphism: mapping `B3Tree.evalCV` over `collapseTree` commutes exactly with `collapseCV`. -/
theorem map_evalCV_collapseTree (stk : List B3Tree) (curT : B3Tree) (tc : Nat)
    (keyWords : CV8) (mode : BaseMode) :
    (collapseTree stk curT tc).map (B3Tree.evalCV keyWords mode) =
    collapseCV (stk.map (B3Tree.evalCV keyWords mode)) (curT.evalCV keyWords mode) tc keyWords mode := by
  induction stk generalizing curT tc with
  | nil =>
    simp [collapseTree, collapseCV]
  | cons leftT rest ih =>
    simp only [List.map_cons]
    unfold collapseTree collapseCV
    by_cases hmod : (tc % 2 == 0)
    · by_cases hzero : (tc == 0)
      · simp [hmod, hzero]
      · simp only [hmod, ↓reduceIte, hzero]
        have hmerge : (B3Tree.parent leftT curT).evalCV keyWords mode =
            parentCV (leftT.evalCV keyWords mode) (curT.evalCV keyWords mode) keyWords mode := rfl
        rw [← hmerge]
        exact ih (.parent leftT curT) (tc / 2)
    · simp [hmod]

/-- Homomorphism: `finalizeStack` over mapped CVs produces the exact same `B3Output`
    as `B3Tree.evalOutput` on `finalizeTreeStack`. -/
theorem finalizeStack_eq_evalOutput_finalizeTreeStack (stk : List B3Tree) (activeOut : B3Output)
    (keyWords : CV8) (mode : BaseMode) :
    finalizeStack (stk.map (B3Tree.evalCV keyWords mode)) activeOut keyWords mode =
    (finalizeTreeStack stk (.leaf activeOut)).evalOutput keyWords mode := by
  suffices ∀ (activeT : B3Tree),
      finalizeStack (stk.map (B3Tree.evalCV keyWords mode))
        (activeT.evalOutput keyWords mode) keyWords mode =
      (finalizeTreeStack stk activeT).evalOutput keyWords mode from
    this (.leaf activeOut)
  induction stk with
  | nil =>
    intro activeT
    rfl
  | cons leftT rest ih =>
    intro activeT
    simp only [List.map_cons, finalizeStack, finalizeTreeStack]
    exact ih (.parent leftT activeT)

/-- **Root Flag Soundness of `finalizeStack`**:
    On any multi-chunk message (`stack ≠ []`), `finalizeStack` returns a `parentOutput`
    with `FLAG_PARENT` set, `FLAG_ROOT` clear (until `rootBlock` ORs it), `counter = 0`,
    and `blockLen = 64`. -/
theorem finalizeStack_nonempty_is_parent {leftCV : CV8} {rest : List CV8}
    (activeOut : B3Output) (keyWords : CV8) (mode : BaseMode) :
    let rootOut := finalizeStack (leftCV :: rest) activeOut keyWords mode
    rootOut.flags = encodeFlags mode .parentNode false ∧
    rootOut.counter = 0 ∧
    rootOut.blockLen = 64 := by
  induction rest generalizing leftCV activeOut with
  | nil =>
    simp only [finalizeStack]
    exact ⟨parentOutput_flags_canonical _ _ _ _, rfl, rfl⟩
  | cons nextCV tail ih =>
    simp only [finalizeStack]
    exact ih (parentOutput leftCV activeOut.chainingValue keyWords mode)

/-- **54-Entry Merkle CV Stack Bound**:
    After processing `n < 2^54` complete 1024-byte chunks (covering the full BLAKE3
    maximum input length of `2^64 - 1` bytes), the CV stack depth is at most `54`. -/
theorem cv_stack_depth_bound_54 {n : Nat} {stk : List B3Tree}
    (hinv : TreeStackInv 0 n stk) (hn : n < 2 ^ 54) :
    stk.length ≤ 54 := by
  rw [hinv.length_eq_popcount]
  exact popcount_le_log2 54 n hn

/-- Streaming chunk-CV accumulator (mirrors `Blake3Hasher.update_range` chunk rollovers). -/
def runChunkStreamCV (chunks : List B3Output) (keyWords : CV8) (mode : BaseMode) : List CV8 :=
  let rec go (idx : Nat) (stk : List CV8) : List B3Output → List CV8
    | [] => stk
    | o :: rest => go (idx + 1) (addChunkCV stk o.chainingValue (idx + 1) keyWords mode) rest
  go 0 [] chunks

/-- Tree-level mirror of `runChunkStreamCV`. -/
def runChunkStreamTree (chunks : List B3Output) : List B3Tree :=
  let rec go (idx : Nat) (stk : List B3Tree) : List B3Output → List B3Tree
    | [] => stk
    | o :: rest => go (idx + 1) (collapseTree stk (.leaf o) (idx + 1)) rest
  go 0 [] chunks

private theorem runChunkStream_inv_and_hom (chunks : List B3Output) (idx : Nat)
    (stkT : List B3Tree) (keyWords : CV8) (mode : BaseMode)
    (hinv : TreeStackInv 0 idx stkT) :
    TreeStackInv 0 (idx + chunks.length) (runChunkStreamTree.go idx stkT chunks) ∧
    (runChunkStreamTree.go idx stkT chunks).map (B3Tree.evalCV keyWords mode) =
      runChunkStreamCV.go keyWords mode idx (stkT.map (B3Tree.evalCV keyWords mode)) chunks := by
  induction chunks generalizing idx stkT with
  | nil =>
    exact ⟨hinv, rfl⟩
  | cons o rest ih =>
    simp only [runChunkStreamTree.go, runChunkStreamCV.go, List.length_cons]
    have hinv' : TreeStackInv 0 (idx + 1) (collapseTree stkT (.leaf o) (idx + 1)) :=
      collapseTree_preserves_inv hinv (CompleteTree.leaf o)
    have hhom : (collapseTree stkT (.leaf o) (idx + 1)).map (B3Tree.evalCV keyWords mode) =
        addChunkCV (stkT.map (B3Tree.evalCV keyWords mode)) o.chainingValue (idx + 1) keyWords mode :=
      map_evalCV_collapseTree stkT (.leaf o) (idx + 1) keyWords mode
    have ⟨hinv_res, hhom_res⟩ := ih (idx + 1) (collapseTree stkT (.leaf o) (idx + 1)) hinv'
    have hlen_eq : idx + (rest.length + 1) = (idx + 1) + rest.length := by omega
    rw [hlen_eq]
    rw [hhom] at hhom_res
    exact ⟨hinv_res, hhom_res⟩

/-- **Streaming-vs-Merkle-Tree Equivalence**:
    Starting from an empty stack, folding any sequence of completed leaf `B3Output`s
    via `addChunkCV` preserves `TreeStackInv`, maintains stack depth `= popcount n`,
    and `finalizeStack` produces the exact root `B3Output` of the canonical Merkle tree. -/
theorem streaming_cv_chain_eq_merkle_tree (completedChunks : List B3Output)
    (finalChunk : B3Output) (keyWords : CV8) (mode : BaseMode) :
    let cvStk := runChunkStreamCV completedChunks keyWords mode
    let treeStk := runChunkStreamTree completedChunks
    TreeStackInv 0 completedChunks.length treeStk ∧
    cvStk.length = popcount completedChunks.length ∧
    finalizeStack cvStk finalChunk keyWords mode =
      (finalizeTreeStack treeStk (.leaf finalChunk)).evalOutput keyWords mode := by
  have ⟨hinv, hhom⟩ :=
    runChunkStream_inv_and_hom completedChunks 0 [] keyWords mode (TreeStackInv.zero 0)
  simp only [Nat.zero_add, List.map_nil] at hinv hhom
  refine ⟨hinv, ?_, ?_⟩
  · change (runChunkStreamCV.go keyWords mode 0 [] completedChunks).length = _
    rw [← hhom, List.length_map, hinv.length_eq_popcount]
  · change finalizeStack (runChunkStreamCV.go keyWords mode 0 [] completedChunks) finalChunk keyWords mode = _
    rw [← hhom]
    exact finalizeStack_eq_evalOutput_finalizeTreeStack _ finalChunk keyWords mode

/-! ============================================================================
    SECTION 6: OFFICIAL BLAKE3 TEST VECTORS (KERNEL-VERIFIED BY `decide`)
    ============================================================================ -/

/-- Official BLAKE3-256 test vector for the empty input `""` (0 bytes):
    `af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262`. -/
def BLAKE3_EMPTY_DIGEST_WORDS : CV8 :=
  { w0 := 0xb94913af, w1 := 0xa6a1f9f5, w2 := 0xea4d40a0, w3 := 0x49c9dc36
  , w4 := 0xc925cb9b, w5 := 0xb712c1ad, w6 := 0xca939acc, w7 := 0x62321fe4 }

/-- Official BLAKE3-256 test vector for 3-byte input `"abc"` (`0x00636261` in LE word 0):
    `6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85`. -/
def MSG_ABC : Msg16 :=
  { ZERO_MSG16 with m0 := 0x00636261 }

def BLAKE3_ABC_DIGEST_WORDS : CV8 :=
  { w0 := 0xacb33764, w1 := 0x33514638, w2 := 0x753bb6ff, w3 := 0xb58d3a27
  , w4 := 0x4658c548, w5 := 0x03db795d, w6 := 0x6c9c35fd, w7 := 0x859dbdd5 }

set_option maxRecDepth 4096 in
/-- Exact empty-input compression matches the official BLAKE3-256 test vector bit-for-bit! -/
theorem blake3_official_empty_vector_sound :
    b3CompressCV BLAKE3_IV ZERO_MSG16 0 0 (encodeFlags .unkeyed .chunkSingleBlock true) =
    BLAKE3_EMPTY_DIGEST_WORDS := by
  decide

set_option maxRecDepth 4096 in
/-- Exact `"abc"` compression matches the official BLAKE3-256 test vector bit-for-bit! -/
theorem blake3_official_abc_vector_sound :
    b3CompressCV BLAKE3_IV MSG_ABC 0 3 (encodeFlags .unkeyed .chunkSingleBlock true) =
    BLAKE3_ABC_DIGEST_WORDS := by
  decide

/-! ============================================================================
    SECTION 7: NEGATIVE-CONTROL COUNTEREXAMPLE / REFUTATION THEOREMS
    ============================================================================ -/

/-- **Negative Control 1 (Missing `FLAG_PARENT` Collides Leaf and Internal Parent)**:
    A buggy parent constructor that omits `FLAG_PARENT` produces a `B3Output` whose
    domain flags, counter, and block length are IDENTICAL to a middle 64-byte block
    of chunk 0 when `m = parentBlock leftCV rightCV` and `cv = keyWords`.
    In contrast, the canonical `parentOutput` is strictly separated from every leaf block. -/
def buggyParentOutputNoFlag (leftCV rightCV keyWords : CV8) (mode : BaseMode) : B3Output :=
  { inputCV    := keyWords
  , blockWords := parentBlock leftCV rightCV
  , counter    := 0
  , blockLen   := 64
  , flags      := baseModeFlags mode } -- BUG: missing `||| FLAG_PARENT`!

theorem neg_ctrl_1_missing_parent_flag_collides_leaf_and_parent :
    let m := parentBlock BLAKE3_IV BLAKE3_EMPTY_DIGEST_WORDS
    let leafMiddleOut : B3Output :=
      { inputCV := BLAKE3_IV, blockWords := m, counter := 0, blockLen := 64
      , flags := encodeFlags .unkeyed .chunkMiddle false }
    let buggyParent := buggyParentOutputNoFlag BLAKE3_IV BLAKE3_EMPTY_DIGEST_WORDS BLAKE3_IV .unkeyed
    let goodParent  := parentOutput BLAKE3_IV BLAKE3_EMPTY_DIGEST_WORDS BLAKE3_IV .unkeyed
    buggyParent = leafMiddleOut ∧
    buggyParent.chainingValue = leafMiddleOut.chainingValue ∧
    goodParent.flags ≠ leafMiddleOut.flags ∧
    b3Compress goodParent.inputCV goodParent.blockWords goodParent.counter goodParent.blockLen goodParent.flags ≠
      b3Compress leafMiddleOut.inputCV leafMiddleOut.blockWords leafMiddleOut.counter leafMiddleOut.blockLen leafMiddleOut.flags := by
  refine ⟨rfl, rfl, by decide, ?_⟩
  exact b3Compress_flags_distinct (by decide)

/-- **Negative Control 2 (Missing `FLAG_ROOT` Causes Root / Internal-CV Confusion)**:
    A buggy XOF root finalizer that omits `FLAG_ROOT` outputs the exact same 8-word
    digest as an internal non-root chunk chaining value (enabling tree-extension collisions),
    whereas canonical `rootBlock` strictly separates them. -/
def buggyRootBlockNoFlag (o : B3Output) (blkCtr : UInt64) : B3State :=
  b3Compress o.inputCV o.blockWords blkCtr o.blockLen o.flags -- BUG: missing `||| FLAG_ROOT`!

set_option maxRecDepth 4096 in
theorem neg_ctrl_2_missing_root_flag_collides_internal_cv :
    let leafOut : B3Output :=
      { inputCV := BLAKE3_IV, blockWords := ZERO_MSG16, counter := 0, blockLen := 0
      , flags := encodeFlags .unkeyed .chunkSingleBlock false }
    first8Words (buggyRootBlockNoFlag leafOut 0) = leafOut.chainingValue ∧
    first8Words (leafOut.rootBlock 0) = BLAKE3_EMPTY_DIGEST_WORDS ∧
    first8Words (buggyRootBlockNoFlag leafOut 0) ≠ BLAKE3_EMPTY_DIGEST_WORDS := by
  decide

/-- **Negative Control 3 (Wrong Rotation Direction / Schedule Breaks BLAKE3)**:
    A buggy quarter-round using ChaCha20's *left* rotations `(16, 12, 8, 7)` instead of
    BLAKE3's *right* rotations `(16, 12, 8, 7)` diverges from `b3G` on the IV. -/
def buggyGLrot (a b c d mx my : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a1 := a + b + mx
  let d1 := rotl32 (d ^^^ a1) 16
  let c1 := c + d1
  let b1 := rotl32 (b ^^^ c1) 12 -- BUG: left-rotate 12 instead of right-rotate 12!
  let a2 := a1 + b1 + my
  let d2 := rotl32 (d1 ^^^ a2) 8
  let c2 := c1 + d2
  let b2 := rotl32 (b1 ^^^ c2) 7
  (a2, b2, c2, d2)

theorem neg_ctrl_3_chacha_left_rotations_break_blake3_g :
    buggyGLrot BLAKE3_IV.w0 BLAKE3_IV.w4 BLAKE3_IV.w0 0 0 0 ≠
    b3G        BLAKE3_IV.w0 BLAKE3_IV.w4 BLAKE3_IV.w0 0 0 0 := by
  decide

/-- **Negative Control 4 (Omitting Message Permutation `σ` Breaks 7-Round Compression)**:
    A buggy 7-round compressor that reuses `m0` in every round without applying `permuteMsg`
    fails on `"abc"` (producing a digest distinct from `BLAKE3_ABC_DIGEST_WORDS`). -/
def buggySevenRoundsNoPermute (st0 : B3State) (m0 : Msg16) : B3State :=
  let st1 := b3Round st0 m0
  let st2 := b3Round st1 m0
  let st3 := b3Round st2 m0
  let st4 := b3Round st3 m0
  let st5 := b3Round st4 m0
  let st6 := b3Round st5 m0
  b3Round st6 m0

set_option maxRecDepth 4096 in
theorem neg_ctrl_4_missing_msg_permute_breaks_abc_vector :
    let fl := encodeFlags .unkeyed .chunkSingleBlock true
    let buggyCV := first8Words (b3FeedForward (buggySevenRoundsNoPermute (b3InitState BLAKE3_IV 0 3 fl) MSG_ABC) BLAKE3_IV)
    buggyCV ≠ BLAKE3_ABC_DIGEST_WORDS := by
  decide

/-- **Negative Control 5 (Buggy Non-Collapsing CV Stack Violates Popcount & Merkle Topology)**:
    A buggy stack pusher that never collapses trailing-zero pairs grows linearly (`length = 4`
    instead of `popcount 4 = 1`) and produces a right-skewed chain whose Merkle topology
    strictly differs from the canonical balanced 4-chunk Merkle tree! -/
def buggyRunStreamTreeNoCollapse (chunks : List B3Output) : List B3Tree :=
  chunks.foldl (fun stk o => .leaf o :: stk) []

theorem neg_ctrl_5_non_collapsing_stack_violates_popcount_and_topology :
    let mkLeaf (ctr : UInt64) : B3Output :=
      { inputCV := BLAKE3_IV, blockWords := ZERO_MSG16, counter := ctr, blockLen := 64
      , flags := encodeFlags .unkeyed .chunkSingleBlock false }
    let completed := [mkLeaf 0, mkLeaf 1, mkLeaf 2, mkLeaf 3]
    let finalChunk := mkLeaf 4
    let goodStk  := runChunkStreamTree completed
    let buggyStk := buggyRunStreamTreeNoCollapse completed
    goodStk.length = 1 ∧
    buggyStk.length = 4 ∧
    goodStk.length = popcount 4 ∧
    buggyStk.length ≠ popcount 4 ∧
    finalizeTreeStack buggyStk (.leaf finalChunk) ≠
      finalizeTreeStack goodStk (.leaf finalChunk) := by
  have hpop : popcount 4 = 1 := by simp [popcount]
  rw [hpop]
  decide

/-! ============================================================================
    SECTION 8: MASTER SOUNDNESS THEOREM & ZERO-TRUST KERNEL AXIOM AUDIT
    ============================================================================ -/

/-- **Master Soundness Theorem (`blake3_compression_cv_chaining_domain_separation_sound`)**:
    Combines:
      1. Zed masked-`Nat` ↔ `UInt32` arithmetic & `(16,12,8,7)` rotation equivalence;
      2. Quarter-round `G`, full round, message permutation `σ`, and 7-round bijectivity;
      3. Unconditional full-16-word compression domain separation across `(mode, role, isRoot)`
         and XOF counter separation;
      4. Streaming CV stack invariant preservation, `popcount` depth bound (`≤ 54` for `< 2^54`
         chunks), and exact equivalence to canonical Merkle tree evaluation;
      5. Bit-exact official BLAKE3-256 test vectors (`""` and `"abc"`). -/
theorem blake3_compression_cv_chaining_domain_separation_sound :
    (∀ a b : UInt32, zedAdd32 a.toNat b.toNat = (a + b).toNat) ∧
    (∀ x : UInt32,
      zedRotrK x.toNat 16 = (rotr32 x 16).toNat ∧
      zedRotrK x.toNat 12 = (rotr32 x 12).toNat ∧
      zedRotrK x.toNat 8  = (rotr32 x 8).toNat ∧
      zedRotrK x.toNat 7  = (rotr32 x 7).toNat) ∧
    (∀ st m, b3SevenRoundsInv (b3SevenRounds st m) m = st) ∧
    (∀ i : Fin 16, msgPermuteIdxPow 8 i = i) ∧
    (∀ (cv : CV8) (m : Msg16) (ctr : UInt64) (len : UInt32)
       (m₁ m₂ : BaseMode) (r₁ r₂ : NodeRole) (rt₁ rt₂ : Bool),
      (m₁, r₁, rt₁) ≠ (m₂, r₂, rt₂) →
      b3Compress cv m ctr len (encodeFlags m₁ r₁ rt₁) ≠
      b3Compress cv m ctr len (encodeFlags m₂ r₂ rt₂)) ∧
    (∀ (completed : List B3Output) (finalChunk : B3Output) (key : CV8) (mode : BaseMode),
      TreeStackInv 0 completed.length (runChunkStreamTree completed) ∧
      (runChunkStreamCV completed key mode).length = popcount completed.length ∧
      finalizeStack (runChunkStreamCV completed key mode) finalChunk key mode =
        (finalizeTreeStack (runChunkStreamTree completed) (.leaf finalChunk)).evalOutput key mode) ∧
    (∀ (n : Nat) (stk : List B3Tree),
      TreeStackInv 0 n stk → n < 2 ^ 54 → stk.length ≤ 54) ∧
    (b3CompressCV BLAKE3_IV ZERO_MSG16 0 0 (encodeFlags .unkeyed .chunkSingleBlock true) =
      BLAKE3_EMPTY_DIGEST_WORDS) ∧
    (b3CompressCV BLAKE3_IV MSG_ABC 0 3 (encodeFlags .unkeyed .chunkSingleBlock true) =
      BLAKE3_ABC_DIGEST_WORDS) :=
  ⟨zedAdd32_eq_u32_add,
   zedRotrK_blake3_schedule_sound,
   b3SevenRoundsInv_b3SevenRounds,
   msgPermuteIdx_order_8.1,
   fun _ _ _ _ _ _ _ _ _ _ hne => b3Compress_domain_separated hne,
   streaming_cv_chain_eq_merkle_tree,
   fun _ _ hinv hn => cv_stack_depth_bound_54 hinv hn,
   blake3_official_empty_vector_sound,
   blake3_official_abc_vector_sound⟩

#print axioms ZedVerify.Blake3CompressionCvChainingSound.blake3_compression_cv_chaining_domain_separation_sound
#print axioms ZedVerify.Blake3CompressionCvChainingSound.b3Compress_domain_separated
#print axioms ZedVerify.Blake3CompressionCvChainingSound.streaming_cv_chain_eq_merkle_tree
#print axioms ZedVerify.Blake3CompressionCvChainingSound.blake3_official_empty_vector_sound
#print axioms ZedVerify.Blake3CompressionCvChainingSound.blake3_official_abc_vector_sound
#print axioms ZedVerify.Blake3CompressionCvChainingSound.neg_ctrl_1_missing_parent_flag_collides_leaf_and_parent
#print axioms ZedVerify.Blake3CompressionCvChainingSound.neg_ctrl_2_missing_root_flag_collides_internal_cv
#print axioms ZedVerify.Blake3CompressionCvChainingSound.neg_ctrl_3_chacha_left_rotations_break_blake3_g
#print axioms ZedVerify.Blake3CompressionCvChainingSound.neg_ctrl_4_missing_msg_permute_breaks_abc_vector
#print axioms ZedVerify.Blake3CompressionCvChainingSound.neg_ctrl_5_non_collapsing_stack_violates_popcount_and_topology

end ZedVerify.Blake3CompressionCvChainingSound
