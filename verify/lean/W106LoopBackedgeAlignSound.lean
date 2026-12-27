/-!
# Loop-Backedge-Only 32-Byte NOP Alignment Soundness
Standalone zero-trust Lean 4 formalization (zero `import`, zero `sorry`, zero `admit`,
zero `axiom`, zero `native_decide`, zero `unsafe`, zero `partial`, zero `#eval`) proving
that restricting 32-byte NOP alignment strictly to true loop backedge headers
(`target PC < branch PC`) preserves:
1. 32-byte alignment of every true backedge header (`backedge_header_aligned32`),
   with minimal padding in `[0, 31]`.
2. Branch-target relocation invariants: strict monotonicity & injectivity of `relocPc`,
   preservation of backedge/forward direction, in-bounds relocated targets, and landing
   directly on relocated instructions (never on pre-header NOP slots).
3. Exact bidirectional CFG reachability (`cfgReach_iff`): `u` reaches `v` in `p` iff
   `relocPc p u` reaches `relocPc p v` in `alignBackedges p`.
4. Zero instruction-count increase on straight-line & forward-merge paths: exact step
   count `n` on traces avoiding backedge headers (`exec_straight_line_exact_steps`),
   unchanged span length (`backedge_free_span_no_growth`), and zero NOPs on acyclic
   programs (`acyclic_no_nops`).
5. Concrete witnesses for a forward-merge diamond and a true backedge loop.
-/

namespace W106LoopBackedgeAlignSound

/-! ## 1. Instructions, Byte Lengths & Relocation -/

inductive Instr where
  | nop  (len : Nat)
  | alu  (dst delta len : Nat)
  | jmp  (tgt len : Nat)
  | brz  (reg tgt len : Nat)
  | halt (len : Nat)
  deriving DecidableEq
def Instr.byteLen : Instr → Nat
  | .nop l | .alu _ _ l | .jmp _ l | .brz _ _ l | .halt l => l
def Instr.branchTarget? : Instr → Option Nat
  | .jmp t _ | .brz _ t _ => some t
  | _ => none
def Instr.remapTarget (f : Nat → Nat) : Instr → Instr
  | .nop l     => .nop l
  | .alu d v l => .alu d v l
  | .jmp t l   => .jmp (f t) l
  | .brz r t l => .brz r (f t) l
  | .halt l    => .halt l
theorem Instr.byteLen_remapTarget (f : Nat → Nat) (ins : Instr) :
    (ins.remapTarget f).byteLen = ins.byteLen := by cases ins <;> rfl
theorem Instr.branchTarget_remapTarget (f : Nat → Nat) (ins : Instr) :
    (ins.remapTarget f).branchTarget? = ins.branchTarget?.map f := by cases ins <;> rfl
abbrev Program := List Instr
def progByteLen : Program → Nat
  | []      => 0
  | i :: is => i.byteLen + progByteLen is
theorem progByteLen_append (a b : Program) :
    progByteLen (a ++ b) = progByteLen a + progByteLen b := by
  induction a with
  | nil => simp [progByteLen]
  | cons _ _ ih => simp [progByteLen, ih, Nat.add_assoc]
private theorem lt_len_of_getElem?_some {α : Type} {xs : List α} {k : Nat} {v : α}
    (h : xs[k]? = some v) : k < xs.length := by
  by_cases hk : k < xs.length
  · exact hk
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hk)] at h; cases h

/-! ## 2. True Loop Backedge Header Predicate (`target PC < branch PC`) -/

def isBackedgeAt (ins : Instr) (branchPc hdr : Nat) : Bool :=
  match ins.branchTarget? with
  | some t => decide (t = hdr ∧ hdr < branchPc)
  | none   => false
def scanBackedge (hdr : Nat) : Nat → List Instr → Bool
  | _, []        => false
  | b, ins :: rs => isBackedgeAt ins b hdr || scanBackedge hdr (b + 1) rs
def hasBackedgeTo (p : Program) (hdr : Nat) : Bool := scanBackedge hdr 0 p
def isBackedgeHeader (p : Program) (hdr : Nat) : Prop :=
  ∃ b ins, p[b]? = some ins ∧ ins.branchTarget? = some hdr ∧ hdr < b
private theorem scanBackedge_eq_true_iff (hdr : Nat) :
    ∀ (base : Nat) (xs : List Instr),
      scanBackedge hdr base xs = true ↔
        ∃ j ins, xs[j]? = some ins ∧ ins.branchTarget? = some hdr ∧ hdr < base + j
  | _, [] => by simp [scanBackedge]
  | base, x :: xs => by
    simp only [scanBackedge, Bool.or_eq_true]
    rw [scanBackedge_eq_true_iff hdr (base + 1) xs]
    constructor
    · intro h; cases h with
      | inl hx =>
        cases ht : x.branchTarget? with
        | none => simp [isBackedgeAt, ht] at hx
        | some t =>
          simp only [isBackedgeAt, ht, decide_eq_true_eq] at hx
          exact ⟨0, x, rfl, by rw [ht, hx.1], by omega⟩
      | inr hxs => rcases hxs with ⟨j, ins, hget, ht, hlt⟩; exact ⟨j + 1, ins, hget, ht, by omega⟩
    · intro h; rcases h with ⟨j, ins, hget, ht, hlt⟩
      cases j with
      | zero =>
        left; simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        simp only [isBackedgeAt, ht, decide_eq_true_eq]; exact ⟨trivial, by omega⟩
      | succ j' => right; exact ⟨j', ins, hget, ht, by omega⟩
theorem hasBackedgeTo_eq_true_iff (p : Program) (hdr : Nat) :
    hasBackedgeTo p hdr = true ↔ isBackedgeHeader p hdr := by
  unfold hasBackedgeTo isBackedgeHeader; rw [scanBackedge_eq_true_iff]; simp only [Nat.zero_add]
theorem hasBackedgeTo_eq_false_iff (p : Program) (hdr : Nat) :
    hasBackedgeTo p hdr = false ↔ ¬ isBackedgeHeader p hdr := by
  rw [← hasBackedgeTo_eq_true_iff]; cases hasBackedgeTo p hdr <;> simp

/-! ## 3. 32-Byte Alignment Arithmetic -/

def align32Pad (byteOff : Nat) : Nat := (32 - byteOff % 32) % 32
theorem align32Pad_lt_32 (off : Nat) : align32Pad off < 32 := by unfold align32Pad; omega
theorem align32Pad_aligned (off : Nat) : (off + align32Pad off) % 32 = 0 := by
  unfold align32Pad; omega
theorem align32Pad_eq_zero_iff (off : Nat) : align32Pad off = 0 ↔ off % 32 = 0 := by
  unfold align32Pad; omega
theorem align32Pad_minimal (off k : Nat) (h : (off + k) % 32 = 0) :
    align32Pad off ≤ k := by unfold align32Pad; omega

/-! ## 4. Layout Map & Two-Pass Alignment Transformation -/

def padNeeded (p : Program) (k byteOff : Nat) : Nat :=
  if hasBackedgeTo p k then align32Pad byteOff else 0
def endByteOff (p : Program) : Nat → Nat
  | 0     => 0
  | k + 1 =>
    let prev := endByteOff p k
    prev + padNeeded p k prev + ((p[k]?.map Instr.byteLen).getD 0)
def startByteOff (p : Program) (k : Nat) : Nat :=
  endByteOff p k + padNeeded p k (endByteOff p k)
def nopCount (p : Program) (k : Nat) : Nat :=
  if padNeeded p k (endByteOff p k) = 0 then 0 else 1
def endPc (p : Program) : Nat → Nat
  | 0     => 0
  | k + 1 => endPc p k + nopCount p k + 1
def relocPc (p : Program) (k : Nat) : Nat := endPc p k + nopCount p k
def emitChunk (p : Program) (k : Nat) (ins : Instr) : List Instr :=
  let ins' := ins.remapTarget (relocPc p)
  let pad  := padNeeded p k (endByteOff p k)
  if pad = 0 then [ins'] else [.nop pad, ins']
def alignPrefix (p : Program) : Nat → Program
  | 0     => []
  | k + 1 => alignPrefix p k ++ match p[k]? with | some ins => emitChunk p k ins | none => []
def alignBackedges (p : Program) : Program := alignPrefix p p.length
theorem padNeeded_eq_zero_of_not_backedge (p : Program) (k off : Nat)
    (h : ¬ isBackedgeHeader p k) : padNeeded p k off = 0 := by
  unfold padNeeded; rw [(hasBackedgeTo_eq_false_iff p k).mpr h]; rfl
theorem nopCount_eq_zero_of_not_backedge (p : Program) (k : Nat)
    (h : ¬ isBackedgeHeader p k) : nopCount p k = 0 := by
  unfold nopCount; rw [padNeeded_eq_zero_of_not_backedge p k _ h]; rfl
theorem backedge_header_aligned32 (p : Program) (k : Nat)
    (h : isBackedgeHeader p k) : startByteOff p k % 32 = 0 := by
  unfold startByteOff padNeeded
  rw [(hasBackedgeTo_eq_true_iff p k).mpr h]; exact align32Pad_aligned (endByteOff p k)
theorem nopCount_le_one (p : Program) (k : Nat) : nopCount p k ≤ 1 := by
  unfold nopCount; split <;> omega
theorem relocPc_succ_eq_endPc (p : Program) (k : Nat) :
    relocPc p k + 1 = endPc p (k + 1) := rfl
theorem endPc_mono (p : Program) {i j : Nat} (h : i ≤ j) : endPc p i ≤ endPc p j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step _ _ ih => simp only [endPc]; omega
theorem relocPc_strictMono (p : Program) {i j : Nat} (h : i < j) :
    relocPc p i < relocPc p j := by
  have h1 : relocPc p i < endPc p (i + 1) := by simp only [endPc, relocPc]; omega
  have h2 : endPc p (i + 1) ≤ endPc p j := endPc_mono p h
  have h3 : endPc p j ≤ relocPc p j := by simp only [relocPc]; omega
  omega
theorem relocPc_injective (p : Program) {i j : Nat}
    (h : relocPc p i = relocPc p j) : i = j := by
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (Nat.ne_of_lt (relocPc_strictMono p hlt))
  · exact heq
  · exact absurd h.symm (Nat.ne_of_lt (relocPc_strictMono p hgt))
theorem relocPc_lt_iff (p : Program) (i j : Nat) :
    relocPc p i < relocPc p j ↔ i < j := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy i j with hlt | heq | hgt
    · exact hlt
    · subst heq; exact absurd h (Nat.lt_irrefl _)
    · exact absurd (Nat.lt_trans h (relocPc_strictMono p hgt)) (Nat.lt_irrefl _)
  · exact relocPc_strictMono p
theorem emitChunk_length (p : Program) (k : Nat) (ins : Instr) :
    (emitChunk p k ins).length = nopCount p k + 1 := by
  unfold emitChunk nopCount; by_cases h : padNeeded p k (endByteOff p k) = 0 <;> simp [h]
theorem emitChunk_byteLen (p : Program) (k : Nat) (ins : Instr) :
    progByteLen (emitChunk p k ins) = padNeeded p k (endByteOff p k) + ins.byteLen := by
  unfold emitChunk
  by_cases h : padNeeded p k (endByteOff p k) = 0
  · simp [h, progByteLen, Instr.byteLen_remapTarget]
  · simp [h, progByteLen, Instr.byteLen_remapTarget]; rfl
theorem alignPrefix_length (p : Program) :
    ∀ k ≤ p.length, (alignPrefix p k).length = endPc p k
  | 0, _ => rfl
  | k + 1, hk => by
    have hlt : k < p.length := Nat.lt_of_succ_le hk
    have ih := alignPrefix_length p k (Nat.le_of_lt hlt)
    have hget : p[k]? = some p[k] := List.getElem?_eq_getElem hlt
    simp only [alignPrefix, hget, List.length_append, ih, emitChunk_length, endPc]; omega
theorem alignBackedges_length (p : Program) :
    (alignBackedges p).length = endPc p p.length :=
  alignPrefix_length p p.length (Nat.le_refl _)
theorem alignPrefix_byteLen (p : Program) :
    ∀ k ≤ p.length, progByteLen (alignPrefix p k) = endByteOff p k
  | 0, _ => rfl
  | k + 1, hk => by
    have hlt : k < p.length := Nat.lt_of_succ_le hk
    have ih := alignPrefix_byteLen p k (Nat.le_of_lt hlt)
    have hget : p[k]? = some p[k] := List.getElem?_eq_getElem hlt
    simp only [alignPrefix, hget, progByteLen_append, ih, emitChunk_byteLen,
      endByteOff, Option.map_some, Option.getD_some, Nat.add_assoc]
theorem relocPc_lt_aligned_len (p : Program) {k : Nat} (hk : k < p.length) :
    relocPc p k < (alignBackedges p).length := by
  rw [alignBackedges_length]
  exact Nat.lt_of_lt_of_le (by simp [endPc, relocPc]) (endPc_mono p hk)
private theorem alignPrefix_get_lt (p : Program) {m n idx : Nat}
    (hmn : m ≤ n) (hn : n ≤ p.length) (hidx : idx < (alignPrefix p m).length) :
    (alignPrefix p n)[idx]? = (alignPrefix p m)[idx]? := by
  induction hmn with
  | refl => rfl
  | @step j hmj ih =>
    have hle : j ≤ p.length := Nat.le_of_succ_le hn
    have hltj : idx < (alignPrefix p j).length := by
      rw [alignPrefix_length p j hle]
      rw [alignPrefix_length p m (Nat.le_trans hmj hle)] at hidx
      exact Nat.lt_of_lt_of_le hidx (endPc_mono p hmj)
    simp only [alignPrefix]; rw [List.getElem?_append_left hltj]; exact ih hle
theorem alignBackedges_get_reloc (p : Program) {k : Nat} {ins : Instr}
    (hget : p[k]? = some ins) :
    (alignBackedges p)[relocPc p k]? = some (ins.remapTarget (relocPc p)) := by
  have hk : k < p.length := lt_len_of_getElem?_some hget
  have hlt : relocPc p k < (alignPrefix p (k + 1)).length := by
    rw [alignPrefix_length p (k + 1) hk]; simp [endPc, relocPc]
  rw [alignBackedges, alignPrefix_get_lt p hk (Nat.le_refl _) hlt]
  simp only [alignPrefix, hget]
  have hlen := alignPrefix_length p k (Nat.le_of_lt hk)
  have hge : (alignPrefix p k).length ≤ relocPc p k := by rw [hlen]; simp [relocPc]
  rw [List.getElem?_append_right hge, hlen]; unfold emitChunk relocPc nopCount
  by_cases h : padNeeded p k (endByteOff p k) = 0 <;> simp [h]
theorem alignBackedges_get_nop (p : Program) {k : Nat}
    (hk : k < p.length) (hnop : nopCount p k = 1) :
    (alignBackedges p)[endPc p k]? = some (.nop (padNeeded p k (endByteOff p k))) := by
  have hlt : endPc p k < (alignPrefix p (k + 1)).length := by
    rw [alignPrefix_length p (k + 1) hk]; simp [endPc]; omega
  rw [alignBackedges, alignPrefix_get_lt p hk (Nat.le_refl _) hlt]
  have hget : p[k]? = some p[k] := List.getElem?_eq_getElem hk
  simp only [alignPrefix, hget]
  have hlen := alignPrefix_length p k (Nat.le_of_lt hk)
  rw [List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self]; unfold emitChunk
  have hpad : padNeeded p k (endByteOff p k) ≠ 0 := by
    intro hz; unfold nopCount at hnop; rw [hz] at hnop; simp at hnop
  simp [hpad]

/-! ## 5. Branch-Target Relocation Invariants -/

theorem aligned_branch_target_relocated (p : Program) {b t : Nat} {ins : Instr}
    (hget : p[b]? = some ins) (ht : ins.branchTarget? = some t) :
    ∃ ins', (alignBackedges p)[relocPc p b]? = some ins' ∧
      ins'.branchTarget? = some (relocPc p t) := by
  refine ⟨ins.remapTarget (relocPc p), alignBackedges_get_reloc p hget, ?_⟩
  rw [Instr.branchTarget_remapTarget, ht]; rfl
theorem backedge_direction_preserved (p : Program) (b t : Nat) :
    t < b ↔ relocPc p t < relocPc p b := (relocPc_lt_iff p t b).symm
theorem relocated_target_not_nop_slot (p : Program) (t : Nat) (hnop : nopCount p t = 1) :
    relocPc p t ≠ endPc p t := by unfold relocPc; omega

/-! ## 6. Exact Bidirectional CFG Reachability Preservation -/

def CfgStep (p : Program) (u v : Nat) : Prop :=
  ∃ ins, p[u]? = some ins ∧
    match ins with
    | .nop _ | .alu _ _ _ => v = u + 1
    | .jmp t _            => v = t
    | .brz _ t _          => v = t ∨ v = u + 1
    | .halt _             => False
inductive CfgReach (p : Program) : Nat → Nat → Prop where
  | refl (u : Nat) : CfgReach p u u
  | step {u v w : Nat} : CfgStep p u v → CfgReach p v w → CfgReach p u w
theorem CfgReach.trans {p : Program} {u v w : Nat}
    (h1 : CfgReach p u v) (h2 : CfgReach p v w) : CfgReach p u w := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact .step hs (ih h2)
theorem CfgReach.single {p : Program} {u v : Nat} (h : CfgStep p u v) :
    CfgReach p u v := .step h (.refl v)
def WFTargets (p : Program) : Prop :=
  ∀ (b : Nat) (ins : Instr) (t : Nat),
    p[b]? = some ins → ins.branchTarget? = some t → t < p.length
private theorem fallthrough_reach (p : Program) {k : Nat} (hk : k < p.length) :
    CfgReach (alignBackedges p) (endPc p k) (relocPc p k) := by
  unfold relocPc
  cases h : nopCount p k with
  | zero => simpa using CfgReach.refl (endPc p k)
  | succ n =>
    have h1 : nopCount p k = 1 := by have := nopCount_le_one p k; omega
    have hn0 : n = 0 := by omega
    subst hn0
    exact CfgReach.single
      ⟨.nop (padNeeded p k (endByteOff p k)), alignBackedges_get_nop p hk h1, rfl⟩
theorem cfgStep_sim_forward (p : Program) {u v : Nat}
    (hstep : CfgStep p u v) (hv : v < p.length) :
    CfgReach (alignBackedges p) (relocPc p u) (relocPc p v) := by
  rcases hstep with ⟨ins, hget, hbr⟩
  have hrel := alignBackedges_get_reloc p hget
  cases ins with
  | nop l => subst hbr; exact .step ⟨.nop l, hrel, rfl⟩ (fallthrough_reach p hv)
  | alu d v' l => subst hbr; exact .step ⟨.alu d v' l, hrel, rfl⟩ (fallthrough_reach p hv)
  | jmp t l => subst hbr; exact CfgReach.single ⟨.jmp (relocPc p v) l, hrel, rfl⟩
  | brz r t l =>
    cases hbr with
    | inl ht => subst ht; exact CfgReach.single ⟨.brz r (relocPc p v) l, hrel, Or.inl rfl⟩
    | inr hf =>
      subst hf; exact .step ⟨.brz r (relocPc p t) l, hrel, Or.inr rfl⟩ (fallthrough_reach p hv)
  | halt _ => exact False.elim hbr
theorem cfgReach_forward (p : Program) {u v : Nat}
    (hreach : CfgReach p u v) (hv : v < p.length) :
    CfgReach (alignBackedges p) (relocPc p u) (relocPc p v) := by
  induction hreach with
  | refl _ => exact .refl _
  | @step a b c hab hbc ih =>
    cases hbc with
    | refl _ => exact cfgStep_sim_forward p hab hv
    | step hbd _ =>
      rcases hbd with ⟨_, hget, _⟩
      exact (cfgStep_sim_forward p hab (lt_len_of_getElem?_some hget)).trans (ih hv)
def AlignSlot (p : Program) (x k : Nat) : Prop :=
  k < p.length ∧ (x = relocPc p k ∨ (nopCount p k = 1 ∧ x = endPc p k))
private theorem alignSlot_unique (p : Program) {x k1 k2 : Nat}
    (h1 : AlignSlot p x k1) (h2 : AlignSlot p x k2) : k1 = k2 := by
  have hb1 : endPc p k1 ≤ x ∧ x < endPc p (k1 + 1) := by
    rcases h1.2 with rfl | ⟨_, rfl⟩ <;> simp [endPc, relocPc] <;> omega
  have hb2 : endPc p k2 ≤ x ∧ x < endPc p (k2 + 1) := by
    rcases h2.2 with rfl | ⟨_, rfl⟩ <;> simp [endPc, relocPc] <;> omega
  rcases Nat.lt_trichotomy k1 k2 with hlt | heq | hgt
  · have hle : endPc p (k1 + 1) ≤ endPc p k2 := endPc_mono p hlt; omega
  · exact heq
  · have hle : endPc p (k2 + 1) ≤ endPc p k1 := endPc_mono p hgt; omega
private theorem alignSlot_of_endPc (p : Program) {k : Nat} (hk : k < p.length) :
    AlignSlot p (endPc p k) k := by
  refine ⟨hk, ?_⟩
  by_cases h0 : nopCount p k = 0
  · left; unfold relocPc; omega
  · exact Or.inr ⟨by have := nopCount_le_one p k; omega, rfl⟩
private theorem lt_len_of_endPc_lt (p : Program) {k : Nat}
    (h : endPc p k < (alignBackedges p).length) : k < p.length := by
  rw [alignBackedges_length] at h
  by_cases hk : k < p.length
  · exact hk
  · have := endPc_mono p (Nat.le_of_not_lt hk); omega
private theorem cfgStep_sim_backward (p : Program) (hwf : WFTargets p) {x y k : Nat}
    (hs : AlignSlot p x k) (hstep : CfgStep (alignBackedges p) x y)
    (hy : y < (alignBackedges p).length) :
    ∃ k', AlignSlot p y k' ∧ CfgReach p k k' := by
  rcases hs with ⟨hk, rfl | ⟨h1, rfl⟩⟩
  · have hget : p[k]? = some p[k] := List.getElem?_eq_getElem hk
    have hrel := alignBackedges_get_reloc p hget
    rcases hstep with ⟨ins', hget', hbr⟩
    rw [hrel, Option.some.injEq] at hget'; subst hget'
    cases hpk : p[k] with
    | nop l =>
      simp only [hpk, Instr.remapTarget] at hbr; subst hbr
      rw [relocPc_succ_eq_endPc] at hy ⊢
      exact ⟨k + 1, alignSlot_of_endPc p (lt_len_of_endPc_lt p hy),
        CfgReach.single ⟨.nop l, by simpa [hpk] using hget, rfl⟩⟩
    | alu d v l =>
      simp only [hpk, Instr.remapTarget] at hbr; subst hbr
      rw [relocPc_succ_eq_endPc] at hy ⊢
      exact ⟨k + 1, alignSlot_of_endPc p (lt_len_of_endPc_lt p hy),
        CfgReach.single ⟨.alu d v l, by simpa [hpk] using hget, rfl⟩⟩
    | jmp t l =>
      simp only [hpk, Instr.remapTarget] at hbr; subst hbr
      have ht := hwf k _ t (by simpa [hpk] using hget) rfl
      exact ⟨t, ⟨ht, Or.inl rfl⟩, CfgReach.single ⟨.jmp t l, by simpa [hpk] using hget, rfl⟩⟩
    | brz r t l =>
      simp only [hpk, Instr.remapTarget] at hbr
      cases hbr with
      | inl ht =>
        subst ht; have htb := hwf k _ t (by simpa [hpk] using hget) rfl
        exact ⟨t, ⟨htb, Or.inl rfl⟩,
          CfgReach.single ⟨.brz r t l, by simpa [hpk] using hget, Or.inl rfl⟩⟩
      | inr hf =>
        subst hf; rw [relocPc_succ_eq_endPc] at hy ⊢
        exact ⟨k + 1, alignSlot_of_endPc p (lt_len_of_endPc_lt p hy),
          CfgReach.single ⟨.brz r t l, by simpa [hpk] using hget, Or.inr rfl⟩⟩
    | halt _ => simp only [hpk, Instr.remapTarget] at hbr
  · have hnop := alignBackedges_get_nop p hk h1
    rcases hstep with ⟨ins', hget', hbr⟩
    rw [hnop, Option.some.injEq] at hget'; subst hget'
    simp only at hbr; subst hbr
    have hyr : endPc p k + 1 = relocPc p k := by unfold relocPc; omega
    rw [hyr]; exact ⟨k, ⟨hk, Or.inl rfl⟩, .refl k⟩
private theorem cfgReach_backward_aux (p : Program) (hwf : WFTargets p) {x y : Nat}
    (hreach : CfgReach (alignBackedges p) x y) :
    ∀ u v, AlignSlot p x u → AlignSlot p y v → CfgReach p u v := by
  induction hreach with
  | refl _ => intro u v hu hv; rw [alignSlot_unique p hu hv]; exact .refl v
  | @step a b c hab hbc ih =>
    intro u v hu hv
    have hb : b < (alignBackedges p).length := by
      cases hbc with
      | refl _ =>
        rcases hv with ⟨hvp, rfl | ⟨_, rfl⟩⟩
        · exact relocPc_lt_aligned_len p hvp
        · rw [alignBackedges_length]
          exact Nat.lt_of_lt_of_le (by simp [endPc]; omega) (endPc_mono p hvp)
      | step hbd _ => rcases hbd with ⟨_, hget', _⟩; exact lt_len_of_getElem?_some hget'
    rcases cfgStep_sim_backward p hwf hu hab hb with ⟨w, hw, huw⟩
    exact huw.trans (ih w v hw hv)
theorem cfgReach_iff (p : Program) (hwf : WFTargets p) {u v : Nat}
    (hu : u < p.length) (hv : v < p.length) :
    CfgReach (alignBackedges p) (relocPc p u) (relocPc p v) ↔ CfgReach p u v :=
  ⟨fun h => cfgReach_backward_aux p hwf h u v ⟨hu, Or.inl rfl⟩ ⟨hv, Or.inl rfl⟩,
   fun h => cfgReach_forward p h hv⟩

/-! ## 7. Zero Instruction-Count Increase on Straight-Line Merge Paths -/

structure State where
  pc   : Nat
  regs : Nat → Nat
def updateReg (r : Nat → Nat) (k val : Nat) : Nat → Nat :=
  fun i => if i = k then val else r i
def ExecStep (p : Program) (s1 s2 : State) : Prop :=
  ∃ ins, p[s1.pc]? = some ins ∧
    match ins with
    | .nop _     => s2 = ⟨s1.pc + 1, s1.regs⟩
    | .alu d v _ => s2 = ⟨s1.pc + 1, updateReg s1.regs d (s1.regs d + v)⟩
    | .jmp t _   => s2 = ⟨t, s1.regs⟩
    | .brz r t _ => (s1.regs r = 0 ∧ s2 = ⟨t, s1.regs⟩) ∨
                    (s1.regs r ≠ 0 ∧ s2 = ⟨s1.pc + 1, s1.regs⟩)
    | .halt _    => False
inductive ExecSteps (p : Program) : Nat → State → State → Prop where
  | zero (s : State) : ExecSteps p 0 s s
  | succ {n : Nat} {s1 s2 s3 : State} :
      ExecStep p s1 s2 → ExecSteps p n s2 s3 → ExecSteps p (n + 1) s1 s3
/-- Execution trace avoiding backedge headers (straight-line & forward-merge paths). -/
inductive MergePathSteps (p : Program) : Nat → State → State → Prop where
  | zero (s : State) : MergePathSteps p 0 s s
  | succ {n : Nat} {s1 s2 s3 : State} :
      ExecStep p s1 s2 → ¬ isBackedgeHeader p s2.pc →
      MergePathSteps p n s2 s3 → MergePathSteps p (n + 1) s1 s3
def relocState (p : Program) (s : State) : State := ⟨relocPc p s.pc, s.regs⟩
theorem execStep_exact_when_no_backedge (p : Program) {s1 s2 : State}
    (hstep : ExecStep p s1 s2) (hnb : ¬ isBackedgeHeader p s2.pc) :
    ExecStep (alignBackedges p) (relocState p s1) (relocState p s2) := by
  rcases hstep with ⟨ins, hget, hsem⟩
  have hrel := alignBackedges_get_reloc p hget
  have hfall : ∀ k, ¬ isBackedgeHeader p (k + 1) → relocPc p k + 1 = relocPc p (k + 1) := by
    intro k hnk
    rw [relocPc_succ_eq_endPc]; unfold relocPc
    rw [nopCount_eq_zero_of_not_backedge p (k + 1) hnk]; omega
  cases ins with
  | nop l => subst hsem; refine ⟨.nop l, hrel, ?_⟩; simp [relocState, hfall s1.pc hnb]
  | alu d v l => subst hsem; refine ⟨.alu d v l, hrel, ?_⟩; simp [relocState, hfall s1.pc hnb]
  | jmp t l => subst hsem; exact ⟨.jmp (relocPc p t) l, hrel, rfl⟩
  | brz r t l =>
    refine ⟨.brz r (relocPc p t) l, hrel, ?_⟩
    cases hsem with
    | inl ht => exact Or.inl ⟨ht.1, by rw [ht.2]; rfl⟩
    | inr hf =>
      refine Or.inr ⟨hf.1, ?_⟩
      rw [hf.2] at hnb ⊢; simp [relocState, hfall s1.pc hnb]
  | halt _ => exact False.elim hsem
theorem exec_straight_line_exact_steps (p : Program) {n : Nat} {s1 s2 : State}
    (h : MergePathSteps p n s1 s2) :
    ExecSteps (alignBackedges p) n (relocState p s1) (relocState p s2) := by
  induction h with
  | zero s => exact .zero (relocState p s)
  | succ hstep hnb _ ih => exact .succ (execStep_exact_when_no_backedge p hstep hnb) ih
theorem backedge_free_span_no_growth (p : Program) (lo hi : Nat) (hle : lo ≤ hi)
    (hfree : ∀ k, lo ≤ k → k < hi → ¬ isBackedgeHeader p k) :
    endPc p hi - endPc p lo = hi - lo := by
  induction hle with
  | refl => simp
  | @step m hlm ih =>
    have hprev := ih (fun k hk1 hk2 => hfree k hk1 (Nat.lt_succ_of_lt hk2))
    have hnop : nopCount p m = 0 :=
      nopCount_eq_zero_of_not_backedge p m (hfree m hlm (Nat.lt_succ_self m))
    have hmle : endPc p lo ≤ endPc p m := endPc_mono p hlm
    have hsucc : endPc p (m + 1) = endPc p m + 1 := by simp [endPc, hnop]
    change endPc p (m + 1) - endPc p lo = (m + 1) - lo
    rw [hsucc, Nat.sub_add_comm hmle, hprev, ← Nat.sub_add_comm hlm]
theorem acyclic_no_nops (p : Program)
    (hacyc : ∀ k, k < p.length → ¬ isBackedgeHeader p k) :
    (alignBackedges p).length = p.length := by
  rw [alignBackedges_length]
  have h := backedge_free_span_no_growth p 0 p.length (Nat.zero_le _) (fun k _ hk => hacyc k hk)
  simp [endPc] at h; exact h

/-! ## 8. Concrete Witnesses: Forward-Merge Diamond vs. True Loop Backedge -/

def diamondProg : Program := [ .brz 0 2 6, .alu 1 1 4, .alu 1 2 4, .halt 1 ]
def loopProg    : Program := [ .alu 0 1 5, .alu 1 1 4, .brz 0 1 6, .halt 1 ]
theorem diamond_merge_no_nops :
    hasBackedgeTo diamondProg 2 = false ∧
    (alignBackedges diamondProg).length = diamondProg.length := by decide
theorem loop_header_aligned_and_relocated :
    hasBackedgeTo loopProg 1 = true ∧
    startByteOff loopProg 1 % 32 = 0 ∧
    relocPc loopProg 1 = 2 ∧
    (alignBackedges loopProg)[relocPc loopProg 2]? = some (.brz 0 2 6) := by decide

end W106LoopBackedgeAlignSound
