/- Zero-trust Lean 4 proofs (`--trust=0`) for Zed `Expr::ReadFacet` (`::chars`, `::nfc`/`::nfd`/
   `::nfkc`/`::nfkd`) lowering & UAX #15 COA/NFC/Hangul runtime invariants. -/
namespace ZedVerify.ReadFacetUnicodeNfcSound
/-! ## Part (a): Zero-Copy UTF-8 Validity, Byte-Offset Monotonicity & `O(n)` `::chars` -/
def isUnicodeScalar (cp : Nat) : Prop := cp ≤ 0x10FFFF ∧ ¬(0xD800 ≤ cp ∧ cp ≤ 0xDFFF)
def utf8Len (cp : Nat) : Nat := if cp < 0x80 then 1 else if cp < 0x800 then 2 else if cp < 0x10000 then 3 else 4
def encodeScalar (cp : Nat) : List Nat :=
  if cp < 0x80 then [cp] else if cp < 0x800 then [0xC0 + cp / 64, 0x80 + cp % 64]
  else if cp < 0x10000 then [0xE0 + cp / 4096, 0x80 + (cp / 64) % 64, 0x80 + cp % 64]
  else [0xF0 + cp / 262144, 0x80 + (cp / 4096) % 64, 0x80 + (cp / 64) % 64, 0x80 + cp % 64]
def encodeUtf8 (cs : List Nat) : List Nat := cs.flatMap encodeScalar
def ValidUtf8 (bs : List Nat) : Prop := ∃ cs, (∀ c ∈ cs, isUnicodeScalar c) ∧ encodeUtf8 cs = bs
def valid2 (b0 b1 : Nat) : Bool := decide (0xC2 ≤ b0 ∧ b0 ≤ 0xDF ∧ 0x80 ≤ b1 ∧ b1 < 0xC0)
def valid3 (b0 b1 b2 : Nat) : Bool := decide (0xE0 ≤ b0 ∧ b0 ≤ 0xEF ∧ 0x80 ≤ b1 ∧ b1 < 0xC0 ∧ 0x80 ≤ b2 ∧ b2 < 0xC0 ∧ (b0 = 0xE0 → 0xA0 ≤ b1) ∧ (b0 = 0xED → b1 < 0xA0))
def valid4 (b0 b1 b2 b3 : Nat) : Bool := decide (0xF0 ≤ b0 ∧ b0 ≤ 0xF4 ∧ 0x80 ≤ b1 ∧ b1 < 0xC0 ∧ 0x80 ≤ b2 ∧ b2 < 0xC0 ∧ 0x80 ≤ b3 ∧ b3 < 0xC0 ∧ (b0 = 0xF0 → 0x90 ≤ b1) ∧ (b0 = 0xF4 → b1 < 0x90))
def decodeHead : List Nat → Option (Nat × Nat)
  | [] => none
  | b0 :: rest => if b0 < 0x80 then some (b0, 1) else match rest with
    | b1 :: t1 => if valid2 b0 b1 then some ((b0 - 0xC0) * 64 + (b1 - 0x80), 2) else match t1 with
      | b2 :: t2 => if valid3 b0 b1 b2 then some ((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80), 3) else match t2 with
        | b3 :: _ => if valid4 b0 b1 b2 b3 then some ((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80), 4) else none
        | [] => none
      | [] => none
    | [] => none
def decodeAt (bs : List Nat) (off : Nat) : Option (Nat × Nat) := (decodeHead (bs.drop off)).map fun p => (p.1, off + p.2)
theorem utf8Len_bounds (cp : Nat) : utf8Len cp = 1 ∨ utf8Len cp = 2 ∨ utf8Len cp = 3 ∨ utf8Len cp = 4 := by
  unfold utf8Len; split; { exact Or.inl rfl }; split; { exact Or.inr (Or.inl rfl) }; split; { exact Or.inr (Or.inr (Or.inl rfl)) }; exact Or.inr (Or.inr (Or.inr rfl))
private theorem utf8Len_pos (cp : Nat) : 1 ≤ utf8Len cp := by rcases utf8Len_bounds cp with e | e | e | e <;> omega
private theorem encodeScalar_len (cp : Nat) : (encodeScalar cp).length = utf8Len cp := by
  unfold encodeScalar utf8Len; split
  · rfl
  · split
    · rfl
    · split <;> rfl
private theorem decodeHead_sound : ∀ xs c w, decodeHead xs = some (c, w) → isUnicodeScalar c ∧ w = utf8Len c ∧ w ≤ xs.length ∧ xs.take w = encodeScalar c
  | [], _, _, h => nomatch h
  | b0 :: rest, c, w, h => by
    unfold decodeHead at h; by_cases ha : b0 < 0x80
    · simp only [ha, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨⟨by omega, by omega⟩, by simp [utf8Len, ha], by simp, by simp [encodeScalar, ha]⟩
    · simp only [ha, ↓reduceIte] at h; match rest with | [] => cases h | b1 :: t1 => cases hv2 : valid2 b0 b1 with
      | true =>
        simp only [hv2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; simp only [valid2, decide_eq_true_eq] at hv2
        have ⟨h1, h2, e0, e1⟩ : ¬((b0 - 0xC0) * 64 + (b1 - 0x80) < 0x80) ∧ (b0 - 0xC0) * 64 + (b1 - 0x80) < 0x800 ∧ 0xC0 + ((b0 - 0xC0) * 64 + (b1 - 0x80)) / 64 = b0 ∧ 0x80 + ((b0 - 0xC0) * 64 + (b1 - 0x80)) % 64 = b1 := by omega
        exact ⟨⟨by omega, by omega⟩, by simp [utf8Len, h1, h2], by simp, by simp only [encodeScalar, h1, h2, ↓reduceIte, List.take_succ_cons, List.take_zero, e0, e1]⟩
      | false =>
        simp only [hv2, Bool.false_eq_true, ↓reduceIte] at h; match t1 with | [] => cases h | b2 :: t2 => cases hv3 : valid3 b0 b1 b2 with
          | true =>
            simp only [hv3, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; simp only [valid3, decide_eq_true_eq] at hv3
            have ⟨h1, h2, h3, e0, e1, e2⟩ : ¬((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) < 0x80) ∧ ¬((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) < 0x800) ∧ (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) < 0x10000 ∧ 0xE0 + ((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)) / 4096 = b0 ∧ 0x80 + ((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)) / 64 % 64 = b1 ∧ 0x80 + ((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)) % 64 = b2 := by omega
            exact ⟨⟨by omega, by omega⟩, by simp [utf8Len, h1, h2, h3], by simp, by simp only [encodeScalar, h1, h2, h3, ↓reduceIte, List.take_succ_cons, List.take_zero, e0, e1, e2]⟩
          | false =>
            simp only [hv3, Bool.false_eq_true, ↓reduceIte] at h; match t2 with | [] => cases h | b3 :: _ => cases hv4 : valid4 b0 b1 b2 b3 with
              | false => simp [hv4] at h
              | true =>
                simp only [hv4, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; simp only [valid4, decide_eq_true_eq] at hv4
                have ⟨h1, h2, h3, e0, e1, e2, e3⟩ : ¬((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80) < 0x80) ∧ ¬((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80) < 0x800) ∧ ¬((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80) < 0x10000) ∧ 0xF0 + ((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) / 262144 = b0 ∧ 0x80 + ((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) / 4096 % 64 = b1 ∧ 0x80 + ((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) / 64 % 64 = b2 ∧ 0x80 + ((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) % 64 = b3 := by omega
                exact ⟨⟨by omega, by omega⟩, by simp [utf8Len, h1, h2, h3], by simp, by simp only [encodeScalar, h1, h2, h3, ↓reduceIte, List.take_succ_cons, List.take_zero, e0, e1, e2, e3]⟩
theorem decodeAt_monotonic (bs : List Nat) (off c off' : Nat) (h : decodeAt bs off = some (c, off')) :
    isUnicodeScalar c ∧ off' = off + utf8Len c ∧ off < off' ∧ off' ≤ bs.length ∧ (bs.drop off).take (utf8Len c) = encodeScalar c := by
  unfold decodeAt at h; rw [Option.map_eq_some_iff] at h; rcases h with ⟨⟨c0, w⟩, hd, heq⟩; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
  have ⟨hsc, hw, hle, htake⟩ := decodeHead_sound (bs.drop off) c0 w hd; rw [List.length_drop] at hle; have hw1 := utf8Len_pos c0
  exact ⟨hsc, by omega, by omega, by omega, hw ▸ htake⟩
def iterCharsAux (bs : List Nat) (off : Nat) : Option (List Nat × Nat) :=
  if _ : off < bs.length then match hdec : decodeAt bs off with
    | none => none
    | some (c, off') => have _ : off < off' := (decodeAt_monotonic bs off c off' hdec).2.2.1
      match iterCharsAux bs off' with | none => none | some (cs, steps) => some (c :: cs, steps + 1)
  else if off = bs.length then some ([], 0) else none
termination_by bs.length - off
def iterChars (bs : List Nat) : Option (List Nat × Nat) := iterCharsAux bs 0
theorem iterChars_linear (bs cs : List Nat) (steps : Nat) (h : iterChars bs = some (cs, steps)) :
    steps = cs.length ∧ steps ≤ bs.length ∧ (cs.map utf8Len).sum = bs.length ∧ (∀ c ∈ cs, isUnicodeScalar c) ∧ encodeUtf8 cs = bs := by
  suffices ∀ rem off cs steps, bs.length - off = rem → off ≤ bs.length → iterCharsAux bs off = some (cs, steps) →
      steps = cs.length ∧ steps ≤ bs.length - off ∧ (cs.map utf8Len).sum = bs.length - off ∧ (∀ c ∈ cs, isUnicodeScalar c) ∧ encodeUtf8 cs = bs.drop off by
    simpa using this bs.length 0 cs steps (by omega) (Nat.zero_le _) h
  intro rem; induction rem using Nat.strongRecOn with | ind rem ih =>
    intro off cs steps hrem hle hiter; unfold iterCharsAux at hiter; split at hiter
    · split at hiter
      · cases hiter
      · rename_i hlt c off' hdec; have ⟨hsc, hoff', hgt, hle', htake⟩ := decodeAt_monotonic bs off c off' hdec
        split at hiter
        · cases hiter
        · rename_i tail st hrec; cases hiter
          have ⟨h1, h2, h3, h4, h5⟩ := ih (bs.length - off') (by omega) off' tail st rfl hle' hrec; have hpos := utf8Len_pos c
          refine ⟨by simp [h1], by omega, by simp [h3]; omega, fun x hx => (List.mem_cons.mp hx).elim (· ▸ hsc) (h4 x), ?_⟩
          simp only [encodeUtf8, List.flatMap_cons]; rw [← encodeUtf8, h5, ← htake, hoff', ← List.drop_drop, List.take_append_drop]
    · rename_i hnlt; have heq : off = bs.length := by omega
      simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hiter; rcases hiter with ⟨rfl, rfl⟩; subst heq
      exact ⟨rfl, by omega, by simp, (fun _ hm => nomatch hm), by simp [encodeUtf8]⟩
private theorem decodeHead_enc (c : Nat) (rest : List Nat) (h : isUnicodeScalar c) : decodeHead (encodeScalar c ++ rest) = some (c, utf8Len c) := by
  rcases h with ⟨hmax, hsurr⟩; unfold encodeScalar utf8Len
  by_cases h1 : c < 0x80
  · simp [decodeHead, h1]
  · by_cases h2 : c < 0x800
    · simp only [h1, h2, ↓reduceIte, List.cons_append, List.nil_append]; unfold decodeHead
      have ⟨ha, hv2⟩ : ¬(0xC0 + c / 64 < 0x80) ∧ valid2 (0xC0 + c / 64) (0x80 + c % 64) = true := ⟨by omega, by simp [valid2]; omega⟩
      simp only [ha, hv2, ↓reduceIte]; exact congrArg some (Prod.ext (by omega) rfl)
    · by_cases h3 : c < 0x10000
      · simp only [h1, h2, h3, ↓reduceIte, List.cons_append, List.nil_append]; unfold decodeHead
        have ⟨ha, hv2, hv3⟩ : ¬(0xE0 + c / 4096 < 0x80) ∧ valid2 (0xE0 + c / 4096) (0x80 + c / 64 % 64) = false ∧ valid3 (0xE0 + c / 4096) (0x80 + c / 64 % 64) (0x80 + c % 64) = true := ⟨by omega, by simp [valid2]; omega, by simp [valid3]; omega⟩
        simp only [ha, hv2, hv3, Bool.false_eq_true, ↓reduceIte]; exact congrArg some (Prod.ext (by omega) rfl)
      · simp only [h1, h2, h3, ↓reduceIte, List.cons_append, List.nil_append]; unfold decodeHead
        have ⟨ha, hv2, hv3, hv4⟩ : ¬(0xF0 + c / 262144 < 0x80) ∧ valid2 (0xF0 + c / 262144) (0x80 + c / 4096 % 64) = false ∧ valid3 (0xF0 + c / 262144) (0x80 + c / 4096 % 64) (0x80 + c / 64 % 64) = false ∧ valid4 (0xF0 + c / 262144) (0x80 + c / 4096 % 64) (0x80 + c / 64 % 64) (0x80 + c % 64) = true := ⟨by omega, by simp [valid2]; omega, by simp [valid3]; omega, by simp [valid4]; omega⟩
        simp only [ha, hv2, hv3, hv4, Bool.false_eq_true, ↓reduceIte]; exact congrArg some (Prod.ext (by omega) rfl)
private theorem iterChars_encode (cs : List Nat) (h : ∀ c ∈ cs, isUnicodeScalar c) : iterChars (encodeUtf8 cs) = some (cs, cs.length) := by
  suffices ∀ pre, iterCharsAux (pre ++ encodeUtf8 cs) pre.length = some (cs, cs.length) by simpa [iterChars] using this []
  induction cs with | nil => intro pre; unfold iterCharsAux; simp [encodeUtf8] | cons c cs ih =>
    intro pre; have hc := h c (List.mem_cons_self ..); have hpos := utf8Len_pos c
    have hlt : pre.length < (pre ++ encodeUtf8 (c :: cs)).length := by simp only [encodeUtf8, List.flatMap_cons, List.length_append, encodeScalar_len]; omega
    have hdec : decodeAt (pre ++ encodeUtf8 (c :: cs)) pre.length = some (c, pre.length + utf8Len c) := by unfold decodeAt; simp only [encodeUtf8, List.flatMap_cons, List.drop_left', decodeHead_enc c _ hc, Option.map_some]
    have hrec := ih (fun x hx => h x (List.mem_cons_of_mem c hx)) (pre ++ encodeScalar c); rw [List.append_assoc, List.length_append, encodeScalar_len] at hrec
    rw [iterCharsAux]; simp only [hlt, ↓reduceDIte]; split
    · rename_i hn; rw [hdec] at hn; cases hn
    · rename_i c' off' hs; rw [hdec] at hs; simp only [Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨rfl, rfl⟩; simp only [encodeUtf8, List.flatMap_cons] at hrec ⊢; rw [hrec]; rfl
theorem validUtf8_iff_iter (bs : List Nat) : ValidUtf8 bs ↔ ∃ cs steps, iterChars bs = some (cs, steps) :=
  ⟨fun ⟨cs, hsc, heq⟩ => heq ▸ ⟨cs, cs.length, iterChars_encode cs hsc⟩, fun ⟨cs, steps, h⟩ => let ⟨_, _, _, hsc, henc⟩ := iterChars_linear bs cs steps h; ⟨cs, hsc, henc⟩⟩
theorem ascii_byte_eq_char_len (bs cs : List Nat) (steps : Nat) (h : iterChars bs = some (cs, steps)) : bs.length = cs.length ↔ ∀ c ∈ cs, c < 0x80 := by
  rw [← (iterChars_linear bs cs steps h).2.2.1]; suffices ∀ xs : List Nat, (xs.map utf8Len).sum = xs.length ↔ ∀ c ∈ xs, c < 0x80 from this cs
  intro xs; induction xs with | nil => simp | cons c cs ih =>
    have hge : ∀ ys : List Nat, ys.length ≤ (ys.map utf8Len).sum := fun ys => by induction ys with | nil => simp | cons a as iha => simp only [List.length_cons, List.map_cons, List.sum_cons]; have := utf8Len_pos a; omega
    have hcs := hge cs; have hcpos := utf8Len_pos c
    have h1 : utf8Len c = 1 ↔ c < 0x80 := by
      unfold utf8Len; by_cases hlt : c < 0x80
      · simp [hlt]
      · simp only [hlt, ↓reduceIte, iff_false]; split
        · omega
        · split <;> omega
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun heq => ⟨h1.mp (by omega), ih.mp (by omega)⟩, fun ⟨hc, hr⟩ => by have := h1.mpr hc; have := ih.mpr hr; omega⟩
/-! ## Part (b): UAX #15 Canonical Ordering Algorithm (COA) Soundness -/
def countRunGt (ccc : Nat → Nat) (v : Nat) : List Nat → Nat | [] => 0 | y :: ys => if ccc y = 0 then 0 else (if ccc y < v then 1 else 0) + countRunGt ccc v ys
def invCount (ccc : Nat → Nat) : List Nat → Nat | [] => 0 | x :: xs => (if ccc x = 0 then 0 else countRunGt ccc (ccc x) xs) + invCount ccc xs
def IsCanonOrdered (ccc : Nat → Nat) : List Nat → Prop | [] | [_] => True | x :: y :: rest => (ccc x = 0 ∨ ccc y = 0 ∨ ccc x ≤ ccc y) ∧ IsCanonOrdered ccc (y :: rest)
def starterAt (ccc : Nat → Nat) (xs : List Nat) (i : Nat) : Option Nat := match xs[i]? with | some c => if ccc c = 0 then some c else none | none => none
inductive CoaSwap (ccc : Nat → Nat) : List Nat → List Nat → Prop where | adj (pre post : List Nat) (a b : Nat) : 0 < ccc b → ccc b < ccc a → CoaSwap ccc (pre ++ a :: b :: post) (pre ++ b :: a :: post)
inductive CoaReach (ccc : Nat → Nat) : List Nat → List Nat → Prop where | refl (xs : List Nat) : CoaReach ccc xs xs | step {xs ys zs : List Nat} : CoaSwap ccc xs ys → CoaReach ccc ys zs → CoaReach ccc xs zs
theorem coaSwap_dec_inv (ccc : Nat → Nat) {xs ys : List Nat} (h : CoaSwap ccc xs ys) : invCount ccc ys + 1 = invCount ccc xs := by
  rcases h with ⟨pre, post, a, b, hb0, hab⟩; have ⟨ha0, hb0'⟩ : ccc a ≠ 0 ∧ ccc b ≠ 0 := by omega
  have hrun : ∀ v p, countRunGt ccc v (p ++ a :: b :: post) = countRunGt ccc v (p ++ b :: a :: post) := fun v p => by
    induction p with | nil => simp only [List.nil_append, countRunGt, ha0, hb0', ↓reduceIte]; omega | cons z zs ih => by_cases hz : ccc z = 0 <;> simp [countRunGt, hz, ih]
  induction pre with
  | nil => have hnot : ¬(ccc a < ccc b) := by omega
           simp only [List.nil_append, invCount, countRunGt, ha0, hb0', hab, hnot, ↓reduceIte]; omega
  | cons z zs ih => simp only [List.cons_append, invCount, hrun (ccc z) zs]; omega
theorem coaSwap_preserves (ccc : Nat → Nat) {xs ys : List Nat} (h : CoaSwap ccc xs ys) :
    (∀ c, ys.count c = xs.count c) ∧ (∀ i, starterAt ccc ys i = starterAt ccc xs i) := by
  rcases h with ⟨pre, post, a, b, hb0, hab⟩
  refine ⟨fun c => by simp only [List.count_append, List.count_cons]; omega, fun i => ?_⟩
  unfold starterAt; by_cases h1 : i < pre.length
  · simp [List.getElem?_append_left h1]
  · rw [List.getElem?_append_right (Nat.le_of_not_lt h1), List.getElem?_append_right (Nat.le_of_not_lt h1)]
    cases i - pre.length with
    | zero => simp [show ccc a ≠ 0 by omega, show ccc b ≠ 0 by omega]
    | succ k => cases k with | zero => simp [show ccc a ≠ 0 by omega, show ccc b ≠ 0 by omega] | succ _ => rfl
def coaStep (ccc : Nat → Nat) : List Nat → Option (List Nat) | [] | [_] => none | x :: y :: rest => if 0 < ccc y ∧ ccc y < ccc x then some (y :: x :: rest) else (coaStep ccc (y :: rest)).map (x :: ·)
private theorem coaSwap_cons (ccc : Nat → Nat) (x : Nat) {xs ys : List Nat} (h : CoaSwap ccc xs ys) : CoaSwap ccc (x :: xs) (x :: ys) := by rcases h with ⟨pre, post, a, b, h1, h2⟩; exact CoaSwap.adj (x :: pre) post a b h1 h2
private theorem coaStep_sound (ccc : Nat → Nat) : ∀ xs ys, coaStep ccc xs = some ys → CoaSwap ccc xs ys
  | [], _, h | [_], _, h => nomatch h
  | x :: y :: rest, ys, h => by
    unfold coaStep at h; split at h
    · rename_i hlt; cases h; exact CoaSwap.adj [] rest x y hlt.1 hlt.2
    · rw [Option.map_eq_some_iff] at h; rcases h with ⟨t, ht, rfl⟩; exact coaSwap_cons ccc x (coaStep_sound ccc (y :: rest) t ht)
private theorem coaStep_none_iff (ccc : Nat → Nat) : ∀ xs, coaStep ccc xs = none ↔ IsCanonOrdered ccc xs
  | [] | [_] => by simp [coaStep, IsCanonOrdered]
  | x :: y :: rest => by
    unfold coaStep IsCanonOrdered; split
    · rename_i hlt; simp only [reduceCtorEq, false_iff]; rintro ⟨h1 | h2 | h3, _⟩ <;> omega
    · rename_i hnlt; have hord : ccc x = 0 ∨ ccc y = 0 ∨ ccc x ≤ ccc y := by omega
      simp [Option.map_eq_none_iff, coaStep_none_iff ccc (y :: rest), hord]
def coaRun (ccc : Nat → Nat) (xs : List Nat) : List Nat :=
  match h : coaStep ccc xs with
  | none => xs
  | some ys => have _ : invCount ccc ys < invCount ccc xs := by have := coaSwap_dec_inv ccc (coaStep_sound ccc xs ys h); omega
    coaRun ccc ys
termination_by invCount ccc xs
theorem coaRun_terminates (ccc : Nat → Nat) (xs : List Nat) :
    IsCanonOrdered ccc (coaRun ccc xs) ∧ (∀ c, (coaRun ccc xs).count c = xs.count c) ∧ (∀ i, starterAt ccc (coaRun ccc xs) i = starterAt ccc xs i) := by
  suffices ∀ k xs, invCount ccc xs = k → IsCanonOrdered ccc (coaRun ccc xs) ∧ (∀ c, (coaRun ccc xs).count c = xs.count c) ∧ (∀ i, starterAt ccc (coaRun ccc xs) i = starterAt ccc xs i) from this _ xs rfl
  intro k; induction k using Nat.strongRecOn with | ind k ih =>
    intro xs hk; unfold coaRun; split
    · rename_i hn; exact ⟨(coaStep_none_iff ccc xs).mp hn, fun _ => rfl, fun _ => rfl⟩
    · rename_i ys hs; have hsw := coaStep_sound ccc xs ys hs; have hdec := coaSwap_dec_inv ccc hsw
      have ⟨ho, hm, hst⟩ := ih (invCount ccc ys) (by omega) ys rfl; have ⟨pm, ps⟩ := coaSwap_preserves ccc hsw
      exact ⟨ho, fun c => (hm c).trans (pm c), fun i => (hst i).trans (ps i)⟩
def insertComb (ccc : Nat → Nat) (x : Nat) : List Nat → List Nat | [] => [x] | y :: ys => if ccc x = 0 ∨ ccc y = 0 ∨ ccc x ≤ ccc y then x :: y :: ys else y :: insertComb ccc x ys
def canonOrder (ccc : Nat → Nat) : List Nat → List Nat | [] => [] | x :: xs => insertComb ccc x (canonOrder ccc xs)
private theorem insertComb_ord (ccc : Nat → Nat) (x : Nat) (xs : List Nat) (h : IsCanonOrdered ccc xs) : IsCanonOrdered ccc (insertComb ccc x xs) := by
  induction xs with | nil => trivial | cons y ys ih =>
    unfold insertComb; by_cases hxy : ccc x = 0 ∨ ccc y = 0 ∨ ccc x ≤ ccc y
    · simp only [hxy, ↓reduceIte]; exact ⟨hxy, h⟩
    · simp only [hxy, ↓reduceIte]; cases ys with
      | nil => exact ⟨Or.inr (Or.inr (by omega)), trivial⟩
      | cons z zs =>
        rcases h with ⟨hyz, hzs⟩; have ih' := ih hzs; by_cases hxz : ccc x = 0 ∨ ccc z = 0 ∨ ccc x ≤ ccc z
        · simp only [insertComb, hxz, ↓reduceIte] at ih' ⊢; exact ⟨Or.inr (Or.inr (by omega)), ih'⟩
        · simp only [insertComb, hxz, ↓reduceIte] at ih' ⊢; exact ⟨hyz, ih'⟩
theorem canonOrder_coaSwaps (ccc : Nat → Nat) (xs : List Nat) :
    CoaReach ccc xs (canonOrder ccc xs) ∧ IsCanonOrdered ccc (canonOrder ccc xs) ∧ (∀ c, (canonOrder ccc xs).count c = xs.count c) ∧ (∀ i, starterAt ccc (canonOrder ccc xs) i = starterAt ccc xs i) := by
  have htr : ∀ {a b c}, CoaReach ccc a b → CoaReach ccc b c → CoaReach ccc a c := by intro a b c h1 h2; induction h1 with | refl _ => exact h2 | step s _ ih => exact CoaReach.step s (ih h2)
  have hcons : ∀ x {a b}, CoaReach ccc a b → CoaReach ccc (x :: a) (x :: b) := by intro x a b h; induction h with | refl _ => exact CoaReach.refl _ | step s _ ih => exact CoaReach.step (coaSwap_cons ccc x s) ih
  have hins : ∀ x ys, CoaReach ccc (x :: ys) (insertComb ccc x ys) := fun x ys => by
    induction ys with
    | nil => exact CoaReach.refl _
    | cons y ys ih =>
      unfold insertComb; split
      · exact CoaReach.refl _
      · rename_i hneg; exact CoaReach.step (CoaSwap.adj [] ys x y (by omega) (by omega)) (hcons y ih)
  have hreach : CoaReach ccc xs (canonOrder ccc xs) := by induction xs with | nil => exact CoaReach.refl [] | cons x xs ih => exact htr (hcons x ih) (hins x _)
  have hord : ∀ ys, IsCanonOrdered ccc (canonOrder ccc ys) := fun ys => by induction ys with | nil => trivial | cons x xs ih => exact insertComb_ord ccc x _ ih
  have hpres : ∀ {a b}, CoaReach ccc a b → (∀ c, b.count c = a.count c) ∧ (∀ i, starterAt ccc b i = starterAt ccc a i) := by
    intro a b hr; induction hr with | refl _ => exact ⟨fun _ => rfl, fun _ => rfl⟩ | step s _ ih => have ⟨pm, ps⟩ := coaSwap_preserves ccc s; exact ⟨fun c => (ih.1 c).trans (pm c), fun i => (ih.2 i).trans (ps i)⟩
  have ⟨hm, hs⟩ := hpres hreach; exact ⟨hreach, hord xs, hm, hs⟩
/-! ## Part (c): UAX #15 Norm Idempotence, Starter Blocking & Hangul LV/LVT Bijection -/
inductive NormForm where | nfc | nfd | nfkc | nfkd deriving DecidableEq
structure NormTable where
  ccc : Nat → Nat
  decomp : Bool → Nat → List Nat
  composePair : Nat → Nat → Option Nat
  ascii_ccc : ∀ cp, cp < 128 → ccc cp = 0
  ascii_decomp : ∀ compat cp, cp < 128 → decomp compat cp = [cp]
  ascii_compose_none : ∀ a b, a < 128 → b < 128 → composePair a b = none
  decomp_idemp : ∀ compat cp c, c ∈ decomp compat cp → decomp compat c = [c]
  decomp_scalar : ∀ compat cp, isUnicodeScalar cp → ∀ c ∈ decomp compat cp, isUnicodeScalar c
  compose_decomp : ∀ compat s c comp, composePair s c = some comp → decomp compat comp = decomp compat s ++ [c]
  compose_scalar : ∀ s c comp, isUnicodeScalar s → isUnicodeScalar c → composePair s c = some comp → isUnicodeScalar comp
def decompSeq (T : NormTable) (compat : Bool) (xs : List Nat) : List Nat := xs.flatMap (T.decomp compat)
def IsDecomposed (T : NormTable) (compat : Bool) (xs : List Nat) : Prop := ∀ c ∈ xs, T.decomp compat c = [c]
def composeRun (T : NormTable) (s : Nat) (pending : List Nat) (lastCcc : Nat) : List Nat → List Nat
  | [] => s :: pending
  | c :: cs => match if (lastCcc == 0 || lastCcc < T.ccc c) then T.composePair s c else none with
    | some comp => composeRun T comp pending lastCcc cs | none => if T.ccc c = 0 then s :: pending ++ composeRun T c [] 0 cs else composeRun T s (pending ++ [c]) (T.ccc c) cs
def canonCompose (T : NormTable) : List Nat → List Nat | [] => [] | x :: xs => if T.ccc x = 0 then composeRun T x [] 0 xs else x :: canonCompose T xs
def norm (T : NormTable) (f : NormForm) (xs : List Nat) : List Nat :=
  let ordered := canonOrder T.ccc (decompSeq T (match f with | .nfkc | .nfkd => true | .nfc | .nfd => false) xs)
  match f with | .nfc | .nfkc => canonCompose T ordered | .nfd | .nfkd => ordered
private theorem decompSeq_of_dec (T : NormTable) (compat : Bool) (xs : List Nat) (h : IsDecomposed T compat xs) : decompSeq T compat xs = xs := by
  induction xs with | nil => rfl | cons x xs ih => simp only [decompSeq, List.flatMap_cons, h x (List.mem_cons_self ..), List.singleton_append]; exact congrArg (x :: ·) (ih fun c hc => h c (List.mem_cons_of_mem x hc))
private theorem canonOrder_of_ord (ccc : Nat → Nat) (xs : List Nat) (h : IsCanonOrdered ccc xs) : canonOrder ccc xs = xs := by
  induction xs with | nil => rfl | cons x xs ih => cases xs with | nil => rfl | cons y ys => rcases h with ⟨hxy, hr⟩; rw [canonOrder, ih hr]; simp [insertComb, hxy]
private theorem canonOrder_mem (ccc : Nat → Nat) (c : Nat) (xs : List Nat) : c ∈ canonOrder ccc xs ↔ c ∈ xs := by have hm := (canonOrder_coaSwaps ccc xs).2.2.1 c; rw [← List.count_pos_iff, hm, List.count_pos_iff]
private theorem canonOrder_app_r (ccc : Nat → Nat) (xs ys : List Nat) : canonOrder ccc (xs ++ ys) = canonOrder ccc (xs ++ canonOrder ccc ys) := by
  induction xs with | nil => exact (canonOrder_of_ord ccc _ (canonOrder_coaSwaps ccc ys).2.1).symm | cons x xs ih => simp only [List.cons_append, canonOrder, ih]
private theorem ord_tail (ccc : Nat → Nat) (x : Nat) (xs : List Nat) (h : IsCanonOrdered ccc (x :: xs)) : IsCanonOrdered ccc xs := by cases xs with | nil => trivial | cons _ _ => exact h.2
private theorem ord_pend_le (ccc : Nat → Nat) (p : List Nat) (c : Nat) (r : List Nat) (h : IsCanonOrdered ccc (p ++ c :: r)) (hc : 0 < ccc c) (hp : ∀ x ∈ p, 0 < ccc x) : ∀ x ∈ p, ccc x ≤ ccc c := by
  induction p with | nil => intro _ hx; cases hx | cons a as ih =>
    have ha0 := hp a (List.mem_cons_self ..); cases as with
    | nil => simp only [List.singleton_append] at h; intro x hx; simp only [List.mem_singleton] at hx; subst hx; rcases h.1 with _ | _ | _ <;> omega
    | cons b bs =>
      simp only [List.cons_append] at h; have hble := ih h.2 (fun x hx => hp x (List.mem_cons_of_mem a hx)); have hbc := hble b (List.mem_cons_self ..); have hb0 := hp b (List.mem_cons_of_mem a (List.mem_cons_self ..))
      intro x hx; rcases List.mem_cons.mp hx with rfl | hm
      · rcases h.1 with _ | _ | _ <;> omega
      · exact hble x hm
private theorem ord_drop_mid (ccc : Nat → Nat) (p : List Nat) (c : Nat) (r : List Nat) (h : IsCanonOrdered ccc (p ++ c :: r)) (hp : ∀ x ∈ p, 0 < ccc x ∧ ccc x < ccc c) : IsCanonOrdered ccc (p ++ r) ∧ IsCanonOrdered ccc (c :: r) := by
  induction p with | nil => exact ⟨ord_tail ccc c r h, h⟩ | cons a as ih => cases as with
    | nil =>
      simp only [List.singleton_append] at h ⊢; rcases h with ⟨_, hcr⟩; refine ⟨?_, hcr⟩
      cases r with | nil => trivial | cons b bs =>
        have ⟨_, _⟩ := hp a (List.mem_cons_self ..); rcases hcr with ⟨hcb, hbs⟩; refine ⟨?_, hbs⟩; rcases hcb with _ | hb0 | _
        · omega
        · exact Or.inr (Or.inl hb0)
        · exact Or.inr (Or.inr (by omega))
    | cons b bs => simp only [List.cons_append] at h ⊢; have ⟨h1, h2⟩ := ih h.2 (fun x hx => hp x (List.mem_cons_of_mem a hx)); exact ⟨⟨h.1, h1⟩, h2⟩
private theorem co_decomp_run (T : NormTable) (compat : Bool) (s : Nat) (p : List Nat) (lc : Nat) (cs : List Nat)
    (hp_dec : IsDecomposed T compat p) (hcs_dec : IsDecomposed T compat cs) (hp_ccc : (lc = 0 ∧ p = []) ∨ (0 < lc ∧ ∀ x ∈ p, 0 < T.ccc x ∧ T.ccc x ≤ lc)) (hord : IsCanonOrdered T.ccc (p ++ cs)) :
    canonOrder T.ccc (decompSeq T compat (composeRun T s p lc cs)) = canonOrder T.ccc (T.decomp compat s ++ p ++ cs) := by
  have hmove : ∀ c q r, 0 < T.ccc c → (∀ x ∈ q, 0 < T.ccc x ∧ T.ccc x < T.ccc c) → IsCanonOrdered T.ccc (q ++ c :: r) → canonOrder T.ccc (c :: (q ++ r)) = q ++ c :: r := by
    intro c q r hc hq ho; have ⟨hqr, hcr⟩ := ord_drop_mid T.ccc q c r ho hq
    have hins : ∀ u, (∀ x ∈ u, 0 < T.ccc x ∧ T.ccc x < T.ccc c) → insertComb T.ccc c (u ++ r) = u ++ insertComb T.ccc c r := fun u hu => by
      induction u with | nil => rfl | cons a as ihu =>
        have ⟨_, _⟩ := hu a (List.mem_cons_self ..); have hneg : ¬(T.ccc c = 0 ∨ T.ccc a = 0 ∨ T.ccc c ≤ T.ccc a) := by omega
        simp only [List.cons_append, insertComb, hneg, ↓reduceIte]; exact congrArg (a :: ·) (ihu fun z hz => hu z (List.mem_cons_of_mem a hz))
    simp only [canonOrder, canonOrder_of_ord T.ccc (q ++ r) hqr, hins q hq]; cases r with | nil => rfl | cons _ _ => simp [insertComb, hcr.1]
  induction cs generalizing s p lc with
  | nil => simp only [composeRun, decompSeq, List.flatMap_cons, List.append_nil]; rw [← decompSeq, decompSeq_of_dec T compat p hp_dec]
  | cons c cs ih =>
    have hc_dec := hcs_dec c (List.mem_cons_self ..); have ht_dec : IsDecomposed T compat cs := fun x hx => hcs_dec x (List.mem_cons_of_mem c hx); unfold composeRun; split
    · rename_i comp hm; split at hm
      · rename_i hunb; have hdecomp := T.compose_decomp compat s c comp hm
        have hunb' : lc = 0 ∨ lc < T.ccc c := by simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hunb; exact hunb
        rcases hp_ccc with ⟨rfl, rfl⟩ | ⟨hlpos, hpb⟩
        · rw [ih comp [] 0 (fun _ h => nomatch h) ht_dec (Or.inl ⟨rfl, rfl⟩) (ord_tail T.ccc c cs hord)]; simp [hdecomp, List.append_assoc]
        · have hplt : ∀ x ∈ p, 0 < T.ccc x ∧ T.ccc x < T.ccc c := fun x hx => let ⟨h1, h2⟩ := hpb x hx; ⟨h1, by omega⟩
          rw [ih comp p lc hp_dec ht_dec (Or.inr ⟨hlpos, hpb⟩) (ord_drop_mid T.ccc p c cs hord hplt).1, hdecomp, List.append_assoc, List.append_assoc, List.singleton_append, canonOrder_app_r T.ccc (T.decomp compat s) (c :: (p ++ cs)), hmove c p cs (by omega) hplt hord, List.append_assoc]
      · cases hm
    · split
      · have htail_ord : IsCanonOrdered T.ccc (c :: cs) := by clear ih; induction p with | nil => exact hord | cons a as ihp => exact ihp (fun x hx => hp_dec x (List.mem_cons_of_mem a hx)) (by rcases hp_ccc with ⟨_, h⟩ | ⟨hl, hb⟩; cases h; exact Or.inr ⟨hl, fun x hx => hb x (List.mem_cons_of_mem a hx)⟩) (ord_tail T.ccc a _ hord)
        simp only [decompSeq, List.flatMap_cons, List.flatMap_append]; rw [← decompSeq, decompSeq_of_dec T compat p hp_dec, ← decompSeq, canonOrder_app_r T.ccc (T.decomp compat s ++ p) _, ih c [] 0 (fun _ h => nomatch h) ht_dec (Or.inl ⟨rfl, rfl⟩) (ord_tail T.ccc c cs htail_ord), hc_dec, List.append_nil, List.singleton_append]
        exact (canonOrder_app_r T.ccc (T.decomp compat s ++ p) (c :: cs)).symm
      · rename_i hcne; have hc_pos : 0 < T.ccc c := by omega
        have hp_dec' : IsDecomposed T compat (p ++ [c]) := fun x hx => by rw [List.mem_append, List.mem_singleton] at hx; rcases hx with hx | rfl; exact hp_dec x hx; exact hc_dec
        have hp_pos : ∀ x ∈ p, 0 < T.ccc x := by rcases hp_ccc with ⟨_, rfl⟩ | ⟨_, hpb⟩; exact fun _ h => nomatch h; exact fun x hx => (hpb x hx).1
        have hp_le := ord_pend_le T.ccc p c cs hord hc_pos hp_pos
        simpa [List.append_assoc] using ih s (p ++ [c]) (T.ccc c) hp_dec' ht_dec (Or.inr ⟨hc_pos, fun x hx => by rw [List.mem_append, List.mem_singleton] at hx; rcases hx with hx | rfl; exact ⟨hp_pos x hx, hp_le x hx⟩; exact ⟨hc_pos, Nat.le_refl _⟩⟩) (by simpa [List.append_assoc] using hord)
private theorem co_decomp_compose (T : NormTable) (compat : Bool) (xs : List Nat) (hdec : IsDecomposed T compat xs) (hord : IsCanonOrdered T.ccc xs) :
    canonOrder T.ccc (decompSeq T compat (canonCompose T xs)) = xs := by
  induction xs with | nil => rfl | cons x xs ih =>
    have hx_dec := hdec x (List.mem_cons_self ..); have hxs_dec : IsDecomposed T compat xs := fun c hc => hdec c (List.mem_cons_of_mem x hc); unfold canonCompose; split
    · rw [co_decomp_run T compat x [] 0 xs (fun _ h => nomatch h) hxs_dec (Or.inl ⟨rfl, rfl⟩) (ord_tail T.ccc x xs hord), hx_dec, List.append_nil, List.singleton_append]; exact canonOrder_of_ord T.ccc (x :: xs) hord
    · simp only [decompSeq, List.flatMap_cons, hx_dec, List.singleton_append]; rw [← decompSeq, canonOrder, ih hxs_dec (ord_tail T.ccc x xs hord)]; cases xs with | nil => rfl | cons _ _ => simp [insertComb, hord.1]
theorem norm_idemp (T : NormTable) (f : NormForm) (xs : List Nat) : norm T f (norm T f xs) = norm T f xs := by
  have hdec : ∀ compat, IsDecomposed T compat (canonOrder T.ccc (decompSeq T compat xs)) := fun compat c hc => by have hm := (canonOrder_mem T.ccc c _).mp hc; rw [decompSeq, List.mem_flatMap] at hm; rcases hm with ⟨cp, _, hcp⟩; exact T.decomp_idemp compat cp c hcp
  have hord : ∀ compat, IsCanonOrdered T.ccc (canonOrder T.ccc (decompSeq T compat xs)) := fun compat => (canonOrder_coaSwaps T.ccc _).2.1
  cases f <;> simp only [norm]
  · rw [co_decomp_compose T false _ (hdec false) (hord false)]
  · rw [decompSeq_of_dec T false _ (hdec false), canonOrder_of_ord T.ccc _ (hord false)]
  · rw [co_decomp_compose T true _ (hdec true) (hord true)]
  · rw [decompSeq_of_dec T true _ (hdec true), canonOrder_of_ord T.ccc _ (hord true)]
theorem norm_ascii_id (T : NormTable) (f : NormForm) (xs : List Nat) (h : ∀ c ∈ xs, c < 128) : norm T f xs = xs := by
  have hd : ∀ compat, decompSeq T compat xs = xs := fun compat => decompSeq_of_dec T compat xs fun c hc => T.ascii_decomp compat c (h c hc)
  have ho : canonOrder T.ccc xs = xs := canonOrder_of_ord T.ccc xs <| by
    suffices ∀ ys, (∀ c ∈ ys, c < 128) → IsCanonOrdered T.ccc ys from this xs h
    intro ys; induction ys with | nil => intro _; trivial | cons x xs ih => intro hy; cases xs with | nil => trivial | cons y ys => exact ⟨Or.inl (T.ascii_ccc x (hy x (List.mem_cons_self ..))), ih fun c hc => hy c (List.mem_cons_of_mem x hc)⟩
  have hcomp : canonCompose T xs = xs := by
    have hrun : ∀ s cs, s < 128 → (∀ c ∈ cs, c < 128) → composeRun T s [] 0 cs = s :: cs := by
      intro s cs hs hcs; induction cs generalizing s with | nil => rfl | cons c cs ih =>
        have hc := hcs c (List.mem_cons_self ..); simp only [composeRun, beq_self_eq_true, Bool.true_or, ↓reduceIte, T.ascii_compose_none s c hs hc, T.ascii_ccc c hc]; exact congrArg (s :: ·) (ih c hc fun x hx => hcs x (List.mem_cons_of_mem c hx))
    cases xs with | nil => rfl | cons x xs => simp only [canonCompose, T.ascii_ccc x (h x (List.mem_cons_self ..)), ↓reduceIte]; exact hrun x xs (h x (List.mem_cons_self ..)) (fun c hc => h c (List.mem_cons_of_mem x hc))
  cases f <;> simp [norm, hd, ho, hcomp]
theorem compose_blocked_ccc (T : NormTable) (s : Nat) (p : List Nat) (lastCcc c : Nat) (cs : List Nat) (hpos : 0 < lastCcc) (hblk : T.ccc c ≤ lastCcc) :
    (0 < T.ccc c → composeRun T s p lastCcc (c :: cs) = composeRun T s (p ++ [c]) (T.ccc c) cs) ∧ (T.ccc c = 0 → composeRun T s p lastCcc (c :: cs) = s :: p ++ composeRun T c [] 0 cs) := by
  have hcond : (lastCcc == 0 || decide (lastCcc < T.ccc c)) = false := by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · conv => lhs; unfold composeRun; rw [hcond]; simp [show T.ccc c ≠ 0 by omega]
  · conv => lhs; unfold composeRun; rw [hcond]
    simp [hc, List.cons_append]
theorem compose_blocked_starter (T : NormTable) (s : Nat) (p : List Nat) (lastCcc t : Nat) (cs : List Nat) (ht : T.ccc t = 0) (hblk : 0 < lastCcc ∨ T.composePair s t = none) :
    composeRun T s p lastCcc (t :: cs) = s :: p ++ composeRun T t [] 0 cs := by
  conv => lhs; unfold composeRun
  rcases hblk with hpos | hnone
  · have hcond : (lastCcc == 0 || decide (lastCcc < T.ccc t)) = false := by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
    rw [hcond]; simp [ht]
  · cases (lastCcc == 0 || decide (lastCcc < T.ccc t)) <;> simp [hnone, ht]
abbrev isHangulSyllable (cp : Nat) : Prop := 0xAC00 ≤ cp ∧ cp < 0xD7A4
abbrev isHangulLV (cp : Nat) : Prop := isHangulSyllable cp ∧ (cp - 0xAC00) % 28 = 0
abbrev isHangulL (cp : Nat) : Prop := 0x1100 ≤ cp ∧ cp < 0x1113
abbrev isHangulV (cp : Nat) : Prop := 0x1161 ≤ cp ∧ cp < 0x1176
abbrev isHangulT (cp : Nat) : Prop := 0x11A7 < cp ∧ cp < 0x11C3
def decomposeHangul (s : Nat) : List Nat :=
  if isHangulSyllable s then let i := s - 0xAC00; let l := 0x1100 + i / 588; let v := 0x1161 + (i % 588) / 28; let t := i % 28; if t = 0 then [l, v] else [l, v, 0x11A7 + t] else [s]
def composeHangulPair (a b : Nat) : Option Nat :=
  if isHangulL a ∧ isHangulV b then some (0xAC00 + ((a - 0x1100) * 21 + (b - 0x1161)) * 28) else if isHangulLV a ∧ isHangulT b then some (a + (b - 0x11A7)) else none
def composeHangulAux (s : Nat) : List Nat → List Nat | [] => [s] | c :: cs => match composeHangulPair s c with | some comp => composeHangulAux comp cs | none => s :: composeHangulAux c cs
def composeHangul : List Nat → List Nat | [] => [] | x :: xs => composeHangulAux x xs
private theorem hpair_lv (l v : Nat) (hl : isHangulL l) (hv : isHangulV v) : composeHangulPair l v = some (0xAC00 + ((l - 0x1100) * 21 + (v - 0x1161)) * 28) := by unfold composeHangulPair; rw [ite_eq_left_iff.mpr fun h => absurd ⟨hl, hv⟩ h]
private theorem hpair_lvt (lv t : Nat) (hlv : isHangulLV lv) (ht : isHangulT t) : composeHangulPair lv t = some (lv + (t - 0x11A7)) := by
  unfold composeHangulPair; have h1 : ¬(isHangulL lv ∧ isHangulV t) := by omega
  rw [ite_eq_right_iff.mpr fun h => absurd h h1, ite_eq_left_iff.mpr fun h => absurd ⟨hlv, ht⟩ h]
private theorem hcomp2 (l v lv : Nat) (h1 : composeHangulPair l v = some lv) : composeHangul [l, v] = [lv] := by simp only [composeHangul, composeHangulAux, h1]
private theorem hcomp3 (l v t lv lvt : Nat) (h1 : composeHangulPair l v = some lv) (h2 : composeHangulPair lv t = some lvt) : composeHangul [l, v, t] = [lvt] := by simp only [composeHangul, composeHangulAux, h1, h2]
private theorem hrt_aux (s : Nat) (hs : isHangulSyllable s) : let i := s - 0xAC00; let l := 0x1100 + i / 588; let v := 0x1161 + (i % 588) / 28; let t := i % 28; composeHangul (if t = 0 then [l, v] else [l, v, 0x11A7 + t]) = [s] := by
  intro i l v t; have hp1 := hpair_lv l v (by omega) (by omega); by_cases ht : t = 0
  · rw [ite_eq_left_iff.mpr fun h => absurd ht h, hcomp2 _ _ _ hp1]; exact congrArg (· :: []) (by omega)
  · rw [ite_eq_right_iff.mpr fun h => absurd h ht]; have hp2 := hpair_lvt (0xAC00 + ((l - 0x1100) * 21 + (v - 0x1161)) * 28) (0x11A7 + t) ⟨⟨by omega, by omega⟩, by omega⟩ (by omega); rw [hcomp3 _ _ _ _ _ hp1 hp2]; exact congrArg (· :: []) (by omega)
private theorem hdec_both (l v k : Nat) (hl : isHangulL l) (hv : isHangulV v) (hk : k < 28) :
    decomposeHangul (0xAC00 + ((l - 0x1100) * 21 + (v - 0x1161)) * 28 + k) = if k = 0 then [l, v] else [l, v, 0x11A7 + k] := by
  unfold decomposeHangul; have h1 : isHangulSyllable (0xAC00 + ((l - 0x1100) * 21 + (v - 0x1161)) * 28 + k) := by omega
  rw [ite_eq_left_iff.mpr fun h => absurd h1 h]; dsimp only
  have ea : 0x1100 + (0xAC00 + ((l - 0x1100) * 21 + (v - 0x1161)) * 28 + k - 0xAC00) / 588 = l := by omega
  have eb : 0x1161 + (0xAC00 + ((l - 0x1100) * 21 + (v - 0x1161)) * 28 + k - 0xAC00) % 588 / 28 = v := by omega
  have ec : (0xAC00 + ((l - 0x1100) * 21 + (v - 0x1161)) * 28 + k - 0xAC00) % 28 = k := by omega
  rw [ea, eb, ec]
theorem hangul_roundtrip (s : Nat) : composeHangul (decomposeHangul s) = [s] := by
  unfold decomposeHangul; by_cases hs : isHangulSyllable s
  · rw [ite_eq_left_iff.mpr fun h => absurd hs h]; exact hrt_aux s hs
  · rw [ite_eq_right_iff.mpr fun h => absurd h hs]; rfl
theorem hangul_lv_lvt_bij (l v t : Nat) (hl : isHangulL l) (hv : isHangulV v) :
    (∃ lv, composeHangul [l, v] = [lv] ∧ isHangulLV lv ∧ decomposeHangul lv = [l, v]) ∧
    (isHangulT t → ∃ lvt, composeHangul [l, v, t] = [lvt] ∧ isHangulSyllable lvt ∧ ¬isHangulLV lvt ∧ decomposeHangul lvt = [l, v, t]) := by
  have hlv : isHangulLV (0xAC00 + ((l - 0x1100) * 21 + (v - 0x1161)) * 28) := ⟨⟨by omega, by omega⟩, by omega⟩
  have hp1 := hpair_lv l v hl hv; have hd0 := hdec_both l v 0 hl hv (by omega); rw [Nat.add_zero] at hd0
  refine ⟨⟨_, hcomp2 l v _ hp1, hlv, by rw [hd0]; rfl⟩, fun ht => ?_⟩
  have hdt := hdec_both l v (t - 0x11A7) hl hv (by omega); have hne : t - 0x11A7 ≠ 0 := by omega
  refine ⟨_, hcomp3 l v t _ _ hp1 (hpair_lvt _ t hlv ht), ⟨by omega, by omega⟩, fun h => by omega, ?_⟩
  rw [hdt, ite_eq_right_iff.mpr fun h => absurd h hne]; exact congrArg (fun x => [l, v, x]) (by omega)
/-! ## Part (d): `ReadFacet` Lowering Agreement, Purity, Zero-Mutation & Valid UTF-8 -/
inductive UnicodeReadFacet where | chars | nfc | nfd | nfkc | nfkd deriving DecidableEq
inductive LowerOp where | strCodepoints | strNfc | strNfd | strNfkc | strNfkd deriving DecidableEq
def classifyReadFacet : String → Option UnicodeReadFacet | "chars" => some .chars | "nfc" => some .nfc | "nfd" => some .nfd | "nfkc" => some .nfkc | "nfkd" => some .nfkd | _ => none
def facetName : UnicodeReadFacet → String | .chars => "chars" | .nfc => "nfc" | .nfd => "nfd" | .nfkc => "nfkc" | .nfkd => "nfkd"
def lowerZirOp : UnicodeReadFacet → LowerOp | .chars => .strCodepoints | .nfc => .strNfc | .nfd => .strNfd | .nfkc => .strNfkc | .nfkd => .strNfkd
def lowerKernelOp : UnicodeReadFacet → LowerOp | .chars => .strCodepoints | .nfc => .strNfc | .nfd => .strNfd | .nfkc => .strNfkc | .nfkd => .strNfkd
def facetNormForm : UnicodeReadFacet → Option NormForm | .chars => none | .nfc => some .nfc | .nfd => some .nfd | .nfkc => some .nfkc | .nfkd => some .nfkd
theorem readFacet_lowering_bij (f : UnicodeReadFacet) :
    classifyReadFacet (facetName f) = some f ∧ lowerZirOp f = lowerKernelOp f ∧ classifyReadFacet "u8" = none ∧ classifyReadFacet "len" = none := by cases f <;> exact ⟨rfl, rfl, rfl, rfl⟩
structure Utf8Obj where
  bytes : List Nat
  rc : Nat
structure RtState where
  strings : List Utf8Obj
def RtState.wf (st : RtState) : Prop := ∀ s ∈ st.strings, ValidUtf8 s.bytes ∧ 0 < s.rc
inductive FacetOut where | chars (scalars : List Nat) | str (handle : Nat)
def incRcAt : List Utf8Obj → Nat → List Utf8Obj | [], _ => [] | s :: ss, 0 => { s with rc := s.rc + 1 } :: ss | s :: ss, n + 1 => s :: incRcAt ss n
def evalReadFacet (T : NormTable) (st : RtState) (h : Nat) (f : UnicodeReadFacet) : Option (RtState × FacetOut) :=
  match st.strings[h]? with | none => none | some s => match iterChars s.bytes with | none => none | some (cs, _) => match facetNormForm f with
    | none => some (st, .chars cs)
    | some nf => if s.bytes.length = cs.length then some ({ strings := incRcAt st.strings h }, .str h) else
      let outBytes := encodeUtf8 (norm T nf cs)
      if outBytes = s.bytes then some ({ strings := incRcAt st.strings h }, .str h) else some ({ strings := st.strings ++ [{ bytes := outBytes, rc := 1 }] }, .str st.strings.length)
private theorem norm_scalars (T : NormTable) (f : NormForm) (cs : List Nat) (h : ∀ c ∈ cs, isUnicodeScalar c) : ∀ y ∈ norm T f cs, isUnicodeScalar y := by
  have hord : ∀ compat y, y ∈ canonOrder T.ccc (decompSeq T compat cs) → isUnicodeScalar y := fun compat y hy => by
    have hm := (canonOrder_mem T.ccc y _).mp hy; rw [decompSeq, List.mem_flatMap] at hm; rcases hm with ⟨x, hx, hxy⟩; exact T.decomp_scalar compat x (h x hx) y hxy
  have hrun : ∀ s p lc xs, isUnicodeScalar s → (∀ x ∈ p, isUnicodeScalar x) → (∀ x ∈ xs, isUnicodeScalar x) → ∀ y ∈ composeRun T s p lc xs, isUnicodeScalar y := by
    intro s p lc xs; induction xs generalizing s p lc with | nil => exact fun hs hp _ y hy => (List.mem_cons.mp hy).elim (· ▸ hs) (hp y) | cons c cs ih =>
      intro hs hp hcs; have hc := hcs c (List.mem_cons_self ..); have ht := fun z hz => hcs z (List.mem_cons_of_mem c hz); unfold composeRun; split
      · rename_i comp hm; have hpair : T.composePair s c = some comp := by by_cases hu : (lc == 0 || lc < T.ccc c) = true; simpa [hu] using hm; simp [hu] at hm
        exact ih comp p lc (T.compose_scalar s c comp hs hc hpair) hp ht
      · split
        · intro y hy; simp only [List.mem_cons, List.mem_append] at hy; rcases hy with (rfl | hm) | hr; exact hs; exact hp y hm; exact ih c [] 0 hc (fun _ h0 => nomatch h0) ht y hr
        · exact ih s (p ++ [c]) (T.ccc c) hs (fun z hz => by rw [List.mem_append, List.mem_singleton] at hz; exact hz.elim (hp z) (· ▸ hc)) ht
  have hcomp : ∀ xs, (∀ x ∈ xs, isUnicodeScalar x) → ∀ y ∈ canonCompose T xs, isUnicodeScalar y := fun xs => by
    induction xs with | nil => exact fun _ _ hy => nomatch hy | cons x xs ih =>
      intro hxs; unfold canonCompose; split
      · exact hrun x [] 0 xs (hxs x (List.mem_cons_self ..)) (fun _ h0 => nomatch h0) (fun z hz => hxs z (List.mem_cons_of_mem x hz))
      · intro y hy; exact (List.mem_cons.mp hy).elim (· ▸ hxs x (List.mem_cons_self ..)) (ih (fun z hz => hxs z (List.mem_cons_of_mem x hz)) y)
  cases f; exact hcomp _ (hord false); exact hord false; exact hcomp _ (hord true); exact hord true
private theorem incRcAt_len (xs : List Utf8Obj) (h : Nat) : (incRcAt xs h).length = xs.length := by induction xs generalizing h with | nil => rfl | cons _ _ ih => cases h <;> simp [incRcAt, ih]
private theorem incRcAt_get? (xs : List Utf8Obj) (h k : Nat) : (incRcAt xs h)[k]? = (xs[k]?).map fun s => if k = h then { s with rc := s.rc + 1 } else s := by induction xs generalizing h k with | nil => simp [incRcAt] | cons _ _ ih => cases h <;> cases k <;> simp [incRcAt, ih]
private theorem incRcAt_wf (st : RtState) (h : Nat) (hwf : st.wf) : RtState.wf { strings := incRcAt st.strings h } := by
  intro s hs; rw [List.mem_iff_getElem?] at hs; rcases hs with ⟨k, hk⟩; rw [incRcAt_get?] at hk
  cases hg : st.strings[k]? with | none => rw [hg] at hk; cases hk | some orig =>
    rw [hg] at hk; simp only [Option.map_some, Option.some.injEq] at hk; subst hk; have horig := hwf orig (List.mem_of_getElem? hg); by_cases heq : k = h <;> simp [heq, horig.1, horig.2]
theorem readFacet_pure_valid (T : NormTable) (st : RtState) (h : Nat) (s : Utf8Obj) (f : UnicodeReadFacet) (hwf : st.wf) (hget : st.strings[h]? = some s) :
    ∃ st' res, evalReadFacet T st h f = some (st', res) ∧ st'.wf ∧ (∀ (k : Nat) (obj : Utf8Obj), st.strings[k]? = some obj → ∃ obj', st'.strings[k]? = some obj' ∧ obj'.bytes = obj.bytes) ∧
      (match facetNormForm f with
       | none => ∃ cs, res = .chars cs ∧ (∀ c ∈ cs, isUnicodeScalar c) ∧ encodeUtf8 cs = s.bytes
       | some nf => ∃ h' s' cs, res = .str h' ∧ st'.strings[h']? = some s' ∧ ValidUtf8 s'.bytes ∧ (∀ c ∈ cs, isUnicodeScalar c) ∧ encodeUtf8 cs = s.bytes ∧ s'.bytes = encodeUtf8 (norm T nf cs)) := by
  have hsvalid := (hwf s (List.mem_of_getElem? hget)).1; rcases (validUtf8_iff_iter s.bytes).mp hsvalid with ⟨cs, steps, hiter⟩; have ⟨_, _, _, hsc, henc⟩ := iterChars_linear s.bytes cs steps hiter
  have hkeep : ∀ (k : Nat) (obj : Utf8Obj), st.strings[k]? = some obj → ∃ obj', (incRcAt st.strings h)[k]? = some obj' ∧ obj'.bytes = obj.bytes := fun k obj hk => by rw [incRcAt_get?, hk]; exact ⟨_, rfl, by split <;> rfl⟩
  unfold evalReadFacet; rw [hget]; dsimp only; rw [hiter]; dsimp only; cases hnf : facetNormForm f with
  | none => exact ⟨st, .chars cs, rfl, hwf, fun k obj hk => ⟨obj, hk, rfl⟩, ⟨cs, rfl, hsc, henc⟩⟩
  | some nf =>
    dsimp only; by_cases hasc : s.bytes.length = cs.length
    · have hnorm_id : norm T nf cs = cs := norm_ascii_id T nf cs ((ascii_byte_eq_char_len s.bytes cs steps hiter).mp hasc)
      exact ⟨{ strings := incRcAt st.strings h }, .str h, by simp [hasc], incRcAt_wf st h hwf, hkeep, ⟨h, { s with rc := s.rc + 1 }, cs, rfl, by rw [incRcAt_get?, hget]; simp, hsvalid, hsc, henc, by rw [hnorm_id, henc]⟩⟩
    · simp only [hasc, ↓reduceIte]; by_cases hsame : encodeUtf8 (norm T nf cs) = s.bytes
      · exact ⟨{ strings := incRcAt st.strings h }, .str h, by simp [hsame], incRcAt_wf st h hwf, hkeep, ⟨h, { s with rc := s.rc + 1 }, cs, rfl, by rw [incRcAt_get?, hget]; simp, hsvalid, hsc, henc, hsame.symm⟩⟩
      · have hval : ValidUtf8 (encodeUtf8 (norm T nf cs)) := ⟨norm T nf cs, norm_scalars T nf cs hsc, rfl⟩
        refine ⟨{ strings := st.strings ++ [{ bytes := encodeUtf8 (norm T nf cs), rc := 1 }] }, .str st.strings.length, by simp [hsame], ?_, ?_, ?_⟩
        · intro obj hm; rw [List.mem_append, List.mem_singleton] at hm; rcases hm with hm | rfl; exact hwf obj hm; exact ⟨hval, Nat.zero_lt_one⟩
        · intro k obj hk; exact ⟨obj, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1, hk], rfl⟩
        · exact ⟨st.strings.length, { bytes := encodeUtf8 (norm T nf cs), rc := 1 }, cs, rfl, by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl, hval, hsc, henc, rfl⟩
theorem readFacet_ascii_borrow (T : NormTable) (st : RtState) (h : Nat) (s : Utf8Obj) (f : UnicodeReadFacet) (nf : NormForm) (cs : List Nat) (steps : Nat)
    (hget : st.strings[h]? = some s) (hnf : facetNormForm f = some nf) (hiter : iterChars s.bytes = some (cs, steps)) (hasc : s.bytes.length = cs.length) :
    evalReadFacet T st h f = some ({ strings := incRcAt st.strings h }, .str h) ∧ (incRcAt st.strings h).length = st.strings.length ∧ (incRcAt st.strings h)[h]? = some { s with rc := s.rc + 1 } :=
  ⟨by simp [evalReadFacet, hget, hiter, hnf, hasc], incRcAt_len st.strings h, by rw [incRcAt_get?, hget]; simp⟩
theorem readFacet_norm_idemp (T : NormTable) (st st1 : RtState) (h h1 : Nat) (s : Utf8Obj) (f : UnicodeReadFacet) (nf : NormForm)
    (hwf : st.wf) (hget : st.strings[h]? = some s) (hnf : facetNormForm f = some nf) (hstep1 : evalReadFacet T st h f = some (st1, .str h1)) :
    ∃ st2 s1, st1.strings[h1]? = some s1 ∧ evalReadFacet T st1 h1 f = some (st2, .str h1) ∧ st2.strings.length = st1.strings.length ∧ st2.strings[h1]? = some { s1 with rc := s1.rc + 1 } := by
  rcases readFacet_pure_valid T st h s f hwf hget with ⟨st1', res1, hev1, _, _, hres1⟩; rw [hstep1] at hev1; simp only [Option.some.injEq, Prod.mk.injEq] at hev1; rcases hev1 with ⟨rfl, rfl⟩
  rw [hnf] at hres1; rcases hres1 with ⟨h1', s1, cs, hstr, hg1, _, hsc_cs, _, hbytes1⟩; cases hstr
  have hiter1 : iterChars s1.bytes = some (norm T nf cs, (norm T nf cs).length) := by rw [hbytes1]; exact iterChars_encode (norm T nf cs) (norm_scalars T nf cs hsc_cs)
  have hidemp : encodeUtf8 (norm T nf (norm T nf cs)) = s1.bytes := by rw [norm_idemp, hbytes1]
  refine ⟨{ strings := incRcAt st1.strings h1 }, s1, hg1, ?_, incRcAt_len st1.strings h1, by rw [incRcAt_get?, hg1]; simp⟩
  unfold evalReadFacet; rw [hg1]; dsimp only; rw [hiter1, hnf]; dsimp only; by_cases hasc : s1.bytes.length = (norm T nf cs).length <;> simp [hasc, hidemp]
/-! ## Zero-Trust Axiom Audit Guards (Zero Custom Axioms, Zero `sorryAx`) -/
/-- info: 'ZedVerify.ReadFacetUnicodeNfcSound.utf8Len_bounds' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ReadFacetUnicodeNfcSound.utf8Len_bounds
/-- info: 'ZedVerify.ReadFacetUnicodeNfcSound.decodeAt_monotonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ReadFacetUnicodeNfcSound.decodeAt_monotonic
/-- info: 'ZedVerify.ReadFacetUnicodeNfcSound.iterChars_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ReadFacetUnicodeNfcSound.iterChars_linear
/-- info: 'ZedVerify.ReadFacetUnicodeNfcSound.validUtf8_iff_iter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ReadFacetUnicodeNfcSound.validUtf8_iff_iter
/-- info: 'ZedVerify.ReadFacetUnicodeNfcSound.ascii_byte_eq_char_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ReadFacetUnicodeNfcSound.ascii_byte_eq_char_len
/-- info: 'ZedVerify.ReadFacetUnicodeNfcSound.coaSwap_dec_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ReadFacetUnicodeNfcSound.coaSwap_dec_inv
/-- info: 'ZedVerify.ReadFacetUnicodeNfcSound.coaSwap_preserves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ReadFacetUnicodeNfcSound.coaSwap_preserves
/-- info: 'ZedVerify.ReadFacetUnicodeNfcSound.coaRun_terminates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ReadFacetUnicodeNfcSound.coaRun_terminates
/-- info: 'ZedVerify.ReadFacetUnicodeNfcSound.canonOrder_coaSwaps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ReadFacetUnicodeNfcSound.canonOrder_coaSwaps
/-- info: 'ZedVerify.ReadFacetUnicodeNfcSound.norm_idemp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ReadFacetUnicodeNfcSound.norm_idemp
/-- info: 'ZedVerify.ReadFacetUnicodeNfcSound.norm_ascii_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ReadFacetUnicodeNfcSound.norm_ascii_id
/-- info: 'ZedVerify.ReadFacetUnicodeNfcSound.compose_blocked_ccc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ReadFacetUnicodeNfcSound.compose_blocked_ccc
/-- info: 'ZedVerify.ReadFacetUnicodeNfcSound.compose_blocked_starter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ReadFacetUnicodeNfcSound.compose_blocked_starter
/-- info: 'ZedVerify.ReadFacetUnicodeNfcSound.hangul_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ReadFacetUnicodeNfcSound.hangul_roundtrip
/-- info: 'ZedVerify.ReadFacetUnicodeNfcSound.hangul_lv_lvt_bij' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ReadFacetUnicodeNfcSound.hangul_lv_lvt_bij
/-- info: 'ZedVerify.ReadFacetUnicodeNfcSound.readFacet_lowering_bij' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.ReadFacetUnicodeNfcSound.readFacet_lowering_bij
/-- info: 'ZedVerify.ReadFacetUnicodeNfcSound.readFacet_pure_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ReadFacetUnicodeNfcSound.readFacet_pure_valid
/-- info: 'ZedVerify.ReadFacetUnicodeNfcSound.readFacet_ascii_borrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ReadFacetUnicodeNfcSound.readFacet_ascii_borrow
/-- info: 'ZedVerify.ReadFacetUnicodeNfcSound.readFacet_norm_idemp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ReadFacetUnicodeNfcSound.readFacet_norm_idemp
end ZedVerify.ReadFacetUnicodeNfcSound
