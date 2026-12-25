/-
  Wave 57 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/BeyondPerceusDropPushdownSinkingSound.lean

  Beyond-Perceus Drop Sinking & Borrow-Window Peak Heap Minimization Soundness:
  Models a structured CFG with branches, reconverging joins, borrow windows,
  backward liveness analysis, and exact last-use drop pushdown/sinking.
  Proves heap safety (no use-after-free, no double-free, no leaks), exact linear
  drop conservation, borrow-window boundary preservation, peak live object
  minimization (including strict peak reduction on allocations and branch arms),
  full recursive CFG pass soundness (`sinkAllDrops`), and four fail-closed
  negative controls.
-/

namespace ZedVerify.BeyondPerceusDropPushdownSinkingSound

/-! ## Section 1: Variables, Live Sets, and Heap Algebra -/

abbrev Var := Nat

def NoDup : List Var → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

def eraseVar (x : Var) : List Var → List Var
  | [] => []
  | y :: ys => if y == x then eraseVar x ys else y :: eraseVar x ys

theorem mem_eraseVar_iff (x v : Var) : ∀ h : List Var, v ∈ eraseVar x h ↔ v ≠ x ∧ v ∈ h
  | [] => by simp [eraseVar]
  | y :: ys => by
      simp only [eraseVar]; by_cases hyx : y = x
      · subst hyx; simp only [beq_self_eq_true, ↓reduceIte, mem_eraseVar_iff y v ys, List.mem_cons]
        exact ⟨fun ⟨hne, hm⟩ => ⟨hne, Or.inr hm⟩,
               fun ⟨hne, h⟩ => h.elim (fun h1 => absurd h1 hne) (fun hm => ⟨hne, hm⟩)⟩
      · simp only [beq_false_of_ne hyx, Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_eraseVar_iff x v ys]
        exact ⟨fun h => h.elim (fun h1 => ⟨h1 ▸ hyx, Or.inl h1⟩) (fun ⟨hne, hm⟩ => ⟨hne, Or.inr hm⟩),
               fun ⟨hne, h⟩ => h.elim Or.inl (fun hm => Or.inr ⟨hne, hm⟩)⟩

theorem not_mem_eraseVar (x : Var) (h : List Var) : x ∉ eraseVar x h :=
  fun hm => ((mem_eraseVar_iff x x h).mp hm).1 rfl

theorem eraseVar_of_not_mem (x : Var) : ∀ h : List Var, x ∉ h → eraseVar x h = h
  | [], _ => rfl
  | y :: ys, hnot => by
      have hyx : y ≠ x := fun heq => hnot (by simp [heq])
      simp [eraseVar, beq_false_of_ne hyx, eraseVar_of_not_mem x ys (fun hm => hnot (by simp [hm]))]

theorem eraseVar_cons_ne {x y : Var} (hne : y ≠ x) (h : List Var) :
    eraseVar x (y :: h) = y :: eraseVar x h := by simp [eraseVar, beq_false_of_ne hne]

theorem eraseVar_comm (x y : Var) : ∀ h : List Var, eraseVar x (eraseVar y h) = eraseVar y (eraseVar x h)
  | [] => rfl
  | z :: zs => by
      simp only [eraseVar]; by_cases hzy : z = y <;> by_cases hzx : z = x
      · subst hzy; subst hzx; simp
      · subst hzy; simp [eraseVar, beq_false_of_ne hzx, eraseVar_comm x z zs]
      · subst hzx; simp [eraseVar, beq_false_of_ne hzy, eraseVar_comm z y zs]
      · simp [eraseVar, beq_false_of_ne hzy, beq_false_of_ne hzx, eraseVar_comm x y zs]

theorem nodup_eraseVar (x : Var) : ∀ h : List Var, NoDup h → NoDup (eraseVar x h)
  | [], _ => trivial
  | y :: ys, ⟨hnot, hnd⟩ => by
      simp only [eraseVar]; by_cases hyx : y = x
      · subst hyx; simp [nodup_eraseVar y ys hnd]
      · simp only [beq_false_of_ne hyx, Bool.false_eq_true, ↓reduceIte, NoDup]
        exact ⟨fun hm => hnot ((mem_eraseVar_iff x y ys).mp hm).2, nodup_eraseVar x ys hnd⟩

theorem length_eraseVar_le (x : Var) : ∀ h : List Var, (eraseVar x h).length ≤ h.length
  | [] => Nat.le_refl 0
  | y :: ys => by
      simp only [eraseVar]; by_cases hyx : y = x
      · subst hyx; simp only [beq_self_eq_true, ↓reduceIte, List.length_cons]
        exact Nat.le_trans (length_eraseVar_le y ys) (Nat.le_succ _)
      · simp only [beq_false_of_ne hyx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        exact Nat.succ_le_succ (length_eraseVar_le x ys)

theorem length_eraseVar_succ_of_nodup (x : Var) :
    ∀ h : List Var, NoDup h → x ∈ h → (eraseVar x h).length + 1 = h.length
  | [], _, hm => by simp at hm
  | y :: ys, ⟨hnot, hnd⟩, hm => by
      simp only [eraseVar]; by_cases hyx : y = x
      · subst hyx; simp only [beq_self_eq_true, ↓reduceIte, List.length_cons]
        rw [eraseVar_of_not_mem y ys hnot]
      · simp only [beq_false_of_ne hyx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have hmys : x ∈ ys := by cases hm with | head => exact absurd rfl hyx | tail _ h => exact h
        have ih := length_eraseVar_succ_of_nodup x ys hnd hmys; omega

/-! ## Section 2: Structured CFG IR, Heap Semantics, and Core Invariants -/

inductive CFG where
  | nop | alloc (x : Var) | use (x : Var) | drop (x : Var)
  | borrow (x : Var) (body : CFG) | seq (s1 s2 : CFG) | branch (bid : Nat) (tBranch fBranch : CFG)
  deriving DecidableEq, Repr

structure HeapState where
  alloc : List Var
  peak  : Nat
  deriving DecidableEq, Repr

def HeapState.valid (st : HeapState) : Prop := NoDup st.alloc ∧ st.alloc.length ≤ st.peak

inductive Outcome where
  | ok (st : HeapState) | useAfterFree (v : Var) | doubleFree (v : Var) | allocConflict (v : Var)
  deriving DecidableEq, Repr

def OutcomeLe : Outcome → Outcome → Prop
  | .ok st1, .ok st2 => st1.alloc = st2.alloc ∧ st1.peak ≤ st2.peak
  | .useAfterFree v1, .useAfterFree v2 => v1 = v2
  | .doubleFree v1, .doubleFree v2 => v1 = v2
  | .allocConflict v1, .allocConflict v2 => v1 = v2
  | _, _ => False

theorem OutcomeLe.refl : ∀ o : Outcome, OutcomeLe o o
  | .ok st => ⟨rfl, Nat.le_refl st.peak⟩
  | .useAfterFree _ => rfl | .doubleFree _ => rfl | .allocConflict _ => rfl

theorem OutcomeLe.trans {o1 o2 o3 : Outcome}
    (h12 : OutcomeLe o1 o2) (h23 : OutcomeLe o2 o3) : OutcomeLe o1 o3 := by
  cases o1 <;> cases o2 <;> cases o3 <;> simp only [OutcomeLe] at h12 h23 ⊢
  · exact ⟨h12.1.trans h23.1, Nat.le_trans h12.2 h23.2⟩
  · exact h12.trans h23
  · exact h12.trans h23
  · exact h12.trans h23

def eval (env : Nat → Bool) : CFG → HeapState → Outcome
  | .nop, st => .ok st
  | .alloc x, st =>
      if x ∈ st.alloc then .allocConflict x
      else .ok { alloc := x :: st.alloc, peak := max st.peak (x :: st.alloc).length }
  | .use x, st => if x ∈ st.alloc then .ok st else .useAfterFree x
  | .drop x, st =>
      if x ∈ st.alloc then .ok { alloc := eraseVar x st.alloc, peak := st.peak } else .doubleFree x
  | .borrow x body, st =>
      if x ∈ st.alloc then
        match eval env body st with
        | .ok st' => if x ∈ st'.alloc then .ok st' else .useAfterFree x
        | err => err
      else .useAfterFree x
  | .seq s1 s2, st => match eval env s1 st with | .ok st1 => eval env s2 st1 | err => err
  | .branch bid t f, st => if env bid then eval env t st else eval env f st

def uses (x : Var) : CFG → Bool
  | .nop | .alloc _ | .drop _ => false | .use y => y == x
  | .borrow y body => (y == x) || uses x body
  | .seq s1 s2 => uses x s1 || uses x s2 | .branch _ t f => uses x t || uses x f

def defs (x : Var) : CFG → Bool
  | .nop | .use _ | .drop _ => false | .alloc y => y == x
  | .borrow _ body => defs x body
  | .seq s1 s2 => defs x s1 || defs x s2 | .branch _ t f => defs x t || defs x f

def drops (x : Var) : CFG → Bool
  | .nop | .alloc _ | .use _ => false | .drop y => y == x
  | .borrow _ body => drops x body
  | .seq s1 s2 => drops x s1 || drops x s2 | .branch _ t f => drops x t || drops x f

def pathDropCount (env : Nat → Bool) (x : Var) : CFG → Nat
  | .nop | .alloc _ | .use _ => 0 | .drop y => if y == x then 1 else 0
  | .borrow _ body => pathDropCount env x body
  | .seq s1 s2 => pathDropCount env x s1 + pathDropCount env x s2
  | .branch bid t f => if env bid then pathDropCount env x t else pathDropCount env x f

theorem eval_borrow_ok {env : Nat → Bool} {x : Var} {body : CFG} {st st' : HeapState}
    (h : eval env (.borrow x body) st = .ok st') :
    x ∈ st.alloc ∧ eval env body st = .ok st' ∧ x ∈ st'.alloc := by
  simp only [eval] at h; split at h
  · cases hb : eval env body st with
    | ok s1 =>
        rw [hb] at h; simp only at h; split at h
        · cases h; exact ⟨‹_›, rfl, ‹_›⟩
        · cases h
    | useAfterFree _ | doubleFree _ | allocConflict _ => rw [hb] at h; cases h
  · cases h

theorem eval_seq_ok {env : Nat → Bool} {s1 s2 : CFG} {st st' : HeapState}
    (h : eval env (.seq s1 s2) st = .ok st') :
    ∃ st1, eval env s1 st = .ok st1 ∧ eval env s2 st1 = .ok st' := by
  simp only [eval] at h
  cases h1 : eval env s1 st with
  | ok st1 => rw [h1] at h; exact ⟨st1, rfl, h⟩
  | useAfterFree _ | doubleFree _ | allocConflict _ => rw [h1] at h; cases h

theorem eval_preserves_nodup (env : Nat → Bool) :
    ∀ (s : CFG) (st st' : HeapState), NoDup st.alloc → eval env s st = .ok st' → NoDup st'.alloc
  | .nop, _, _, hnd, hev => by simp [eval] at hev; subst hev; exact hnd
  | .alloc x, st, _, hnd, hev => by simp only [eval] at hev; split at hev <;> cases hev; exact ⟨‹x ∉ st.alloc›, hnd⟩
  | .use _, _, _, hnd, hev => by simp only [eval] at hev; split at hev <;> cases hev; exact hnd
  | .drop x, st, _, hnd, hev => by simp only [eval] at hev; split at hev <;> cases hev; exact nodup_eraseVar x st.alloc hnd
  | .borrow _ body, st, st', hnd, hev => eval_preserves_nodup env body st st' hnd (eval_borrow_ok hev).2.1
  | .seq s1 s2, st, st', hnd, hev => by
      obtain ⟨st1, h1, h2⟩ := eval_seq_ok hev
      exact eval_preserves_nodup env s2 st1 st' (eval_preserves_nodup env s1 st st1 hnd h1) h2
  | .branch _ t f, st, st', hnd, hev => by
      simp only [eval] at hev; split at hev
      · exact eval_preserves_nodup env t st st' hnd hev
      · exact eval_preserves_nodup env f st st' hnd hev

theorem eval_peak_invariants (env : Nat → Bool) :
    ∀ (s : CFG) (st st' : HeapState), st.alloc.length ≤ st.peak → eval env s st = .ok st' →
      st.peak ≤ st'.peak ∧ st'.alloc.length ≤ st'.peak
  | .nop, _, _, hle, hev => by simp [eval] at hev; subst hev; exact ⟨Nat.le_refl _, hle⟩
  | .alloc _, _, _, _, hev => by simp only [eval] at hev; split at hev <;> cases hev; exact ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩
  | .use _, _, _, hle, hev => by simp only [eval] at hev; split at hev <;> cases hev; exact ⟨Nat.le_refl _, hle⟩
  | .drop x, st, _, hle, hev => by
      simp only [eval] at hev; split at hev <;> cases hev
      exact ⟨Nat.le_refl _, Nat.le_trans (length_eraseVar_le x st.alloc) hle⟩
  | .borrow _ body, st, st', hle, hev => eval_peak_invariants env body st st' hle (eval_borrow_ok hev).2.1
  | .seq s1 s2, st, st', hle, hev => by
      obtain ⟨st1, h1, h2⟩ := eval_seq_ok hev
      have ⟨hp1, hl1⟩ := eval_peak_invariants env s1 st st1 hle h1
      have ⟨hp2, hl2⟩ := eval_peak_invariants env s2 st1 st' hl1 h2
      exact ⟨Nat.le_trans hp1 hp2, hl2⟩
  | .branch _ t f, st, st', hle, hev => by
      simp only [eval] at hev; split at hev
      · exact eval_peak_invariants env t st st' hle hev
      · exact eval_peak_invariants env f st st' hle hev

theorem eval_preserves_mem_of_no_drop (env : Nat → Bool) (x : Var) :
    ∀ (s : CFG) (st st' : HeapState), drops x s = false → x ∈ st.alloc → eval env s st = .ok st' → x ∈ st'.alloc
  | .nop, _, _, _, hm, hev => by simp [eval] at hev; subst hev; exact hm
  | .alloc y, _, _, _, hm, hev => by simp only [eval] at hev; split at hev <;> cases hev; exact List.mem_cons_of_mem y hm
  | .use _, _, _, _, hm, hev => by simp only [eval] at hev; split at hev <;> cases hev; exact hm
  | .drop y, st, _, hnd, hm, hev => by
      simp only [drops] at hnd; have hne : x ≠ y := fun heq => by subst heq; simp at hnd
      simp only [eval] at hev; split at hev <;> cases hev; exact (mem_eraseVar_iff y x st.alloc).mpr ⟨hne, hm⟩
  | .borrow _ body, st, st', hnd, hm, hev =>
      eval_preserves_mem_of_no_drop env x body st st' hnd hm (eval_borrow_ok hev).2.1
  | .seq s1 s2, st, st', hnd, hm, hev => by
      simp only [drops, Bool.or_eq_false_iff] at hnd; obtain ⟨st1, h1, h2⟩ := eval_seq_ok hev
      exact eval_preserves_mem_of_no_drop env x s2 st1 st' hnd.2
        (eval_preserves_mem_of_no_drop env x s1 st st1 hnd.1 hm h1) h2
  | .branch _ t f, st, st', hnd, hm, hev => by
      simp only [drops, Bool.or_eq_false_iff] at hnd; simp only [eval] at hev; split at hev
      · exact eval_preserves_mem_of_no_drop env x t st st' hnd.1 hm hev
      · exact eval_preserves_mem_of_no_drop env x f st st' hnd.2 hm hev

theorem eval_mem_back_of_no_def (env : Nat → Bool) (x : Var) :
    ∀ (s : CFG) (st st' : HeapState), defs x s = false → eval env s st = .ok st' → x ∈ st'.alloc → x ∈ st.alloc
  | .nop, _, _, _, hev, hm => by simp [eval] at hev; subst hev; exact hm
  | .alloc y, _, _, hnd, hev, hm => by
      simp only [defs] at hnd; have hne : x ≠ y := fun heq => by subst heq; simp at hnd
      simp only [eval] at hev; split at hev <;> cases hev
      cases hm with | head => exact absurd rfl hne | tail _ h => exact h
  | .use _, _, _, _, hev, hm => by simp only [eval] at hev; split at hev <;> cases hev; exact hm
  | .drop y, st, _, _, hev, hm => by
      simp only [eval] at hev; split at hev <;> cases hev; exact ((mem_eraseVar_iff y x st.alloc).mp hm).2
  | .borrow _ body, st, st', hnd, hev, hm => eval_mem_back_of_no_def env x body st st' hnd (eval_borrow_ok hev).2.1 hm
  | .seq s1 s2, st, st', hnd, hev, hm => by
      simp only [defs, Bool.or_eq_false_iff] at hnd; obtain ⟨st1, h1, h2⟩ := eval_seq_ok hev
      exact eval_mem_back_of_no_def env x s1 st st1 hnd.1 h1 (eval_mem_back_of_no_def env x s2 st1 st' hnd.2 h2 hm)
  | .branch _ t f, st, st', hnd, hev, hm => by
      simp only [defs, Bool.or_eq_false_iff] at hnd; simp only [eval] at hev; split at hev
      · exact eval_mem_back_of_no_def env x t st st' hnd.1 hev hm
      · exact eval_mem_back_of_no_def env x f st st' hnd.2 hev hm

theorem eval_peak_monotone (env : Nat → Bool) :
    ∀ (s : CFG) (st1 st2 : HeapState),
      st1.alloc = st2.alloc → st1.peak ≤ st2.peak → OutcomeLe (eval env s st1) (eval env s st2)
  | .nop, _, _, ha, hp => ⟨ha, hp⟩
  | .alloc x, st1, st2, ha, hp => by
      simp only [eval, ha]; by_cases hx : x ∈ st2.alloc <;> simp [hx, OutcomeLe]; omega
  | .use x, st1, st2, ha, hp => by
      simp only [eval, ha]; by_cases hx : x ∈ st2.alloc <;> simp [hx, OutcomeLe, ha, hp]
  | .drop x, st1, st2, ha, hp => by
      simp only [eval, ha]; by_cases hx : x ∈ st2.alloc <;> simp [hx, OutcomeLe, hp]
  | .borrow x body, st1, st2, ha, hp => by
      simp only [eval, ha]; by_cases hx : x ∈ st2.alloc
      · simp only [hx, ↓reduceIte]
        have ih := eval_peak_monotone env body st1 st2 ha hp
        cases h1 : eval env body st1 <;> cases h2 : eval env body st2 <;>
          rw [h1, h2] at ih <;> simp only [OutcomeLe] at ih ⊢
        · rename_i s1 s2; by_cases hx' : x ∈ s2.alloc
          · have hx1 : x ∈ s1.alloc := ih.1.symm ▸ hx'; simp only [hx1, hx', ↓reduceIte]; exact ih
          · have hx1 : x ∉ s1.alloc := fun h => hx' (ih.1 ▸ h); simp [hx1, hx']
        · exact ih
        · exact ih
        · exact ih
      · simp [hx, OutcomeLe]
  | .seq s1 s2, st1, st2, ha, hp => by
      simp only [eval]; have ih1 := eval_peak_monotone env s1 st1 st2 ha hp
      cases h1 : eval env s1 st1 <;> cases h2 : eval env s1 st2 <;>
        rw [h1, h2] at ih1 <;> simp only [OutcomeLe] at ih1 ⊢
      · exact eval_peak_monotone env s2 _ _ ih1.1 ih1.2
      · exact ih1
      · exact ih1
      · exact ih1
  | .branch _ t f, st1, st2, ha, hp => by
      simp only [eval]; split
      · exact eval_peak_monotone env t st1 st2 ha hp
      · exact eval_peak_monotone env f st1 st2 ha hp

/-! ## Section 3: Backward Liveness Analysis & Borrow-Window Invariants -/

def liveIn : CFG → (Var → Bool) → (Var → Bool)
  | .nop, L | .drop _, L => L
  | .alloc x, L => fun v => if v == x then false else L v
  | .use x, L => fun v => (v == x) || L v
  | .borrow x body, L => fun v => (v == x) || liveIn body L v
  | .seq s1 s2, L => liveIn s1 (liveIn s2 L)
  | .branch _ t f, L => fun v => liveIn t L v || liveIn f L v

theorem liveIn_monotone :
    ∀ (s : CFG) (L1 L2 : Var → Bool),
      (∀ v, L1 v = true → L2 v = true) → ∀ v, liveIn s L1 v = true → liveIn s L2 v = true
  | .nop, _, _, hm, v, hv | .drop _, _, _, hm, v, hv => hm v hv
  | .alloc x, _, _, hm, v, hv => by
      simp only [liveIn] at hv ⊢; by_cases hvx : (v == x) = true
      · simp [hvx] at hv
      · simp [hvx] at hv ⊢; exact hm v hv
  | .use _, _, _, hm, v, hv => by
      simp only [liveIn, Bool.or_eq_true] at hv ⊢; exact hv.elim Or.inl (fun h => Or.inr (hm v h))
  | .borrow _ body, L1, L2, hm, v, hv => by
      simp only [liveIn, Bool.or_eq_true] at hv ⊢
      exact hv.elim Or.inl (fun h => Or.inr (liveIn_monotone body L1 L2 hm v h))
  | .seq s1 s2, L1, L2, hm, v, hv =>
      liveIn_monotone s1 (liveIn s2 L1) (liveIn s2 L2) (liveIn_monotone s2 L1 L2 hm) v hv
  | .branch _ t f, L1, L2, hm, v, hv => by
      simp only [liveIn, Bool.or_eq_true] at hv ⊢
      exact hv.elim (fun h => Or.inl (liveIn_monotone t L1 L2 hm v h))
                    (fun h => Or.inr (liveIn_monotone f L1 L2 hm v h))

theorem liveIn_preserves_liveOut_of_no_def (x : Var) :
    ∀ (s : CFG) (L : Var → Bool), defs x s = false → L x = true → liveIn s L x = true
  | .nop, _, _, hL | .drop _, _, _, hL => hL
  | .alloc y, L, hnd, hL => by
      simp only [defs] at hnd
      have hxy : (x == y) = false := by
        cases h : (x == y) with | false => rfl | true => have heq := beq_iff_eq.mp h; subst heq; simp at hnd
      simp [liveIn, hxy, hL]
  | .use _, _, _, hL => by simp [liveIn, hL]
  | .borrow _ body, L, hnd, hL => by simp [liveIn, liveIn_preserves_liveOut_of_no_def x body L hnd hL]
  | .seq s1 s2, L, hnd, hL => by
      simp only [defs, Bool.or_eq_false_iff] at hnd
      exact liveIn_preserves_liveOut_of_no_def x s1 (liveIn s2 L) hnd.1
        (liveIn_preserves_liveOut_of_no_def x s2 L hnd.2 hL)
  | .branch _ t _, L, hnd, hL => by
      simp only [defs, Bool.or_eq_false_iff] at hnd
      simp [liveIn, liveIn_preserves_liveOut_of_no_def x t L hnd.1 hL]

theorem uses_implies_liveIn (x : Var) :
    ∀ (s : CFG) (L : Var → Bool), defs x s = false → uses x s = true → liveIn s L x = true
  | .nop, _, _, hu | .alloc _, _, _, hu | .drop _, _, _, hu => by cases hu
  | .use y, _, _, hu => by simp only [uses] at hu; have heq := beq_iff_eq.mp hu; subst heq; simp [liveIn]
  | .borrow y body, L, hnd, hu => by
      simp only [defs] at hnd; simp only [uses, Bool.or_eq_true] at hu; simp only [liveIn, Bool.or_eq_true]
      exact hu.elim (fun hy => Or.inl (by have heq := beq_iff_eq.mp hy; subst heq; simp))
                    (fun hb => Or.inr (uses_implies_liveIn x body L hnd hb))
  | .seq s1 s2, L, hnd, hu => by
      simp only [defs, Bool.or_eq_false_iff] at hnd; simp only [uses, Bool.or_eq_true] at hu
      exact hu.elim (uses_implies_liveIn x s1 (liveIn s2 L) hnd.1)
        (fun hu2 => liveIn_preserves_liveOut_of_no_def x s1 (liveIn s2 L) hnd.1
                      (uses_implies_liveIn x s2 L hnd.2 hu2))
  | .branch _ t f, L, hnd, hu => by
      simp only [defs, Bool.or_eq_false_iff] at hnd; simp only [uses, Bool.or_eq_true] at hu
      simp only [liveIn, Bool.or_eq_true]
      exact hu.elim (fun ht => Or.inl (uses_implies_liveIn x t L hnd.1 ht))
                    (fun hf => Or.inr (uses_implies_liveIn x f L hnd.2 hf))

theorem not_liveIn_implies_not_uses (x : Var) (s : CFG) (L : Var → Bool)
    (hnd : defs x s = false) (hdead : liveIn s L x = false) : uses x s = false := by
  cases hu : uses x s with
  | false => rfl
  | true => have hl := uses_implies_liveIn x s L hnd hu; rw [hl] at hdead; cases hdead

/-! ## Section 4: Early-Drop Simulation & Non-Interference (`DroppedRel`) -/

def DroppedRel (x : Var) (st1 st2 : HeapState) : Prop :=
  x ∈ st2.alloc ∧ NoDup st2.alloc ∧ st1.alloc = eraseVar x st2.alloc ∧ st1.peak ≤ st2.peak

def OutcomeRel (x : Var) : Outcome → Outcome → Prop
  | .ok st1, .ok st2 => DroppedRel x st1 st2
  | .useAfterFree v1, .useAfterFree v2 => v1 = v2
  | .doubleFree v1, .doubleFree v2 => v1 = v2
  | .allocConflict v1, .allocConflict v2 => v1 = v2
  | _, _ => False

theorem eval_early_drop_sim (env : Nat → Bool) (x : Var) :
    ∀ (s : CFG) (st1 st2 : HeapState),
      uses x s = false → defs x s = false → drops x s = false →
      DroppedRel x st1 st2 → OutcomeRel x (eval env s st1) (eval env s st2)
  | .nop, _, _, _, _, _, hrel => hrel
  | .alloc y, st1, st2, _, hnd, _, ⟨hx2, hnd2, ha, hp⟩ => by
      simp only [defs] at hnd; have hyx : y ≠ x := fun heq => by subst heq; simp at hnd
      have hmemEq : (y ∈ st1.alloc) ↔ (y ∈ st2.alloc) := by
        rw [ha, mem_eraseVar_iff]; exact ⟨fun h => h.2, fun h => ⟨hyx, h⟩⟩
      simp only [eval]; by_cases hy2 : y ∈ st2.alloc
      · have hy1 := hmemEq.mpr hy2; simp [hy1, hy2, OutcomeRel]
      · have hy1 : y ∉ st1.alloc := fun h => hy2 (hmemEq.mp h)
        simp only [hy1, hy2, ↓reduceIte, OutcomeRel]
        refine ⟨List.mem_cons_of_mem y hx2, ⟨hy2, hnd2⟩, by rw [ha, eraseVar_cons_ne hyx], ?_⟩
        have hlen := length_eraseVar_le x st2.alloc; simp only [List.length_cons, ha]; omega
  | .use y, st1, st2, hnu, _, _, ⟨hx2, hnd2, ha, hp⟩ => by
      simp only [uses] at hnu; have hyx : y ≠ x := fun heq => by subst heq; simp at hnu
      have hmemEq : (y ∈ st1.alloc) ↔ (y ∈ st2.alloc) := by
        rw [ha, mem_eraseVar_iff]; exact ⟨fun h => h.2, fun h => ⟨hyx, h⟩⟩
      simp only [eval]; by_cases hy2 : y ∈ st2.alloc
      · have hy1 := hmemEq.mpr hy2; simp only [hy1, hy2, ↓reduceIte, OutcomeRel]; exact ⟨hx2, hnd2, ha, hp⟩
      · have hy1 : y ∉ st1.alloc := fun h => hy2 (hmemEq.mp h); simp [hy1, hy2, OutcomeRel]
  | .drop y, st1, st2, _, _, hndr, ⟨hx2, hnd2, ha, hp⟩ => by
      simp only [drops] at hndr; have hyx : y ≠ x := fun heq => by subst heq; simp at hndr
      have hmemEq : (y ∈ st1.alloc) ↔ (y ∈ st2.alloc) := by
        rw [ha, mem_eraseVar_iff]; exact ⟨fun h => h.2, fun h => ⟨hyx, h⟩⟩
      simp only [eval]; by_cases hy2 : y ∈ st2.alloc
      · have hy1 := hmemEq.mpr hy2; simp only [hy1, hy2, ↓reduceIte, OutcomeRel]
        exact ⟨(mem_eraseVar_iff y x st2.alloc).mpr ⟨Ne.symm hyx, hx2⟩,
               nodup_eraseVar y st2.alloc hnd2, by rw [ha, eraseVar_comm y x], hp⟩
      · have hy1 : y ∉ st1.alloc := fun h => hy2 (hmemEq.mp h); simp [hy1, hy2, OutcomeRel]
  | .borrow y body, st1, st2, hnu, hnd, hndr, hrel => by
      simp only [uses, Bool.or_eq_false_iff] at hnu; simp only [defs] at hnd; simp only [drops] at hndr
      have hyx : y ≠ x := fun heq => by subst heq; simp at hnu
      have hmemEq : (y ∈ st1.alloc) ↔ (y ∈ st2.alloc) := by
        rw [hrel.2.2.1, mem_eraseVar_iff]; exact ⟨fun h => h.2, fun h => ⟨hyx, h⟩⟩
      simp only [eval]; by_cases hy2 : y ∈ st2.alloc
      · have hy1 := hmemEq.mpr hy2; simp only [hy1, hy2, ↓reduceIte]
        have ih := eval_early_drop_sim env x body st1 st2 hnu.2 hnd hndr hrel
        cases h1 : eval env body st1 <;> cases h2 : eval env body st2 <;>
          rw [h1, h2] at ih <;> simp only [OutcomeRel] at ih ⊢
        · rename_i st1' st2'
          have hmemEq' : (y ∈ st1'.alloc) ↔ (y ∈ st2'.alloc) := by
            rw [ih.2.2.1, mem_eraseVar_iff]; exact ⟨fun h => h.2, fun h => ⟨hyx, h⟩⟩
          by_cases hy2' : y ∈ st2'.alloc
          · have hy1' := hmemEq'.mpr hy2'; simp only [hy1', hy2', ↓reduceIte]; exact ih
          · have hy1' : y ∉ st1'.alloc := fun h => hy2' (hmemEq'.mp h); simp [hy1', hy2']
        · exact ih
        · exact ih
        · exact ih
      · have hy1 : y ∉ st1.alloc := fun h => hy2 (hmemEq.mp h); simp [hy1, hy2, OutcomeRel]
  | .seq s1 s2, st1, st2, hnu, hnd, hndr, hrel => by
      simp only [uses, Bool.or_eq_false_iff] at hnu; simp only [defs, Bool.or_eq_false_iff] at hnd
      simp only [drops, Bool.or_eq_false_iff] at hndr; simp only [eval]
      have ih1 := eval_early_drop_sim env x s1 st1 st2 hnu.1 hnd.1 hndr.1 hrel
      cases h1 : eval env s1 st1 <;> cases h2 : eval env s1 st2 <;>
        rw [h1, h2] at ih1 <;> simp only [OutcomeRel] at ih1 ⊢
      · exact eval_early_drop_sim env x s2 _ _ hnu.2 hnd.2 hndr.2 ih1
      · exact ih1
      · exact ih1
      · exact ih1
  | .branch _ t f, st1, st2, hnu, hnd, hndr, hrel => by
      simp only [uses, Bool.or_eq_false_iff] at hnu; simp only [defs, Bool.or_eq_false_iff] at hnd
      simp only [drops, Bool.or_eq_false_iff] at hndr; simp only [eval]; split
      · exact eval_early_drop_sim env x t st1 st2 hnu.1 hnd.1 hndr.1 hrel
      · exact eval_early_drop_sim env x f st1 st2 hnu.2 hnd.2 hndr.2 hrel

theorem hoist_drop_equivalence_and_peak (env : Nat → Bool) (x : Var) (s : CFG) (st : HeapState)
    (hnu : uses x s = false) (hnd : defs x s = false) (hndr : drops x s = false)
    (hx : x ∈ st.alloc) (hndup : NoDup st.alloc) :
    OutcomeLe (eval env (.seq (.drop x) s) st) (eval env (.seq s (.drop x)) st) := by
  simp only [eval, hx, ↓reduceIte]
  have hsim := eval_early_drop_sim env x s { alloc := eraseVar x st.alloc, peak := st.peak } st
    hnu hnd hndr ⟨hx, hndup, rfl, Nat.le_refl _⟩
  cases h1 : eval env s { alloc := eraseVar x st.alloc, peak := st.peak } <;>
    cases h2 : eval env s st <;> rw [h1, h2] at hsim <;> simp only [OutcomeRel] at hsim
  · rcases hsim with ⟨hx2', _, ha', hp'⟩; simp only [hx2', ↓reduceIte, OutcomeLe]; exact ⟨ha', hp'⟩
  · exact hsim
  · exact hsim
  · exact hsim

/-! ## Section 5: Exact Last-Use Drop Pushdown & Sinking (`pushdownDrop`) -/

def pushdownDrop (x : Var) : CFG → CFG
  | .nop => .drop x
  | .alloc y => if y == x then .seq (.alloc y) (.drop x) else .seq (.drop x) (.alloc y)
  | .use y => if y == x then .seq (.use y) (.drop x) else .seq (.drop x) (.use y)
  | .drop y => .seq (.drop x) (.drop y)
  | .borrow y body =>
      if y == x then .seq (.borrow y body) (.drop x)
      else if uses x body then .borrow y (pushdownDrop x body)
      else .seq (.drop x) (.borrow y body)
  | .seq s1 s2 => if uses x s2 then .seq s1 (pushdownDrop x s2) else .seq (pushdownDrop x s1) s2
  | .branch bid t f => .branch bid (pushdownDrop x t) (pushdownDrop x f)

theorem pushdownDrop_defs (x y : Var) : ∀ s : CFG, defs y (pushdownDrop x s) = defs y s
  | .nop => rfl | .alloc _ | .use _ => by simp only [pushdownDrop]; split <;> simp [defs]
  | .drop _ => by simp [pushdownDrop, defs]
  | .borrow _ body => by
      simp only [pushdownDrop]; split
      · simp [defs]
      · split <;> simp [defs, pushdownDrop_defs x y body]
  | .seq s1 s2 => by
      simp only [pushdownDrop]; split
      · simp [defs, pushdownDrop_defs x y s2]
      · simp [defs, pushdownDrop_defs x y s1]
  | .branch _ t f => by simp [pushdownDrop, defs, pushdownDrop_defs x y t, pushdownDrop_defs x y f]

theorem pushdownDrop_drops (x y : Var) : ∀ s : CFG, drops y (pushdownDrop x s) = ((x == y) || drops y s)
  | .nop => by simp [pushdownDrop, drops]
  | .alloc _ | .use _ => by simp only [pushdownDrop]; split <;> simp [drops]
  | .drop _ => by simp [pushdownDrop, drops]
  | .borrow _ body => by
      simp only [pushdownDrop]; split
      · simp [drops, Bool.or_comm]
      · split
        · simp [drops, pushdownDrop_drops x y body]
        · simp [drops]
  | .seq s1 s2 => by
      simp only [pushdownDrop]; split
      · simp [drops, pushdownDrop_drops x y s2]; cases (x == y) <;> cases drops y s1 <;> cases drops y s2 <;> rfl
      · simp [drops, pushdownDrop_drops x y s1]; cases (x == y) <;> cases drops y s1 <;> cases drops y s2 <;> rfl
  | .branch _ t f => by
      simp [pushdownDrop, drops, pushdownDrop_drops x y t, pushdownDrop_drops x y f]
      cases (x == y) <;> cases drops y t <;> cases drops y f <;> rfl

/-- Main Soundness & Peak-Minimization Theorem for `pushdownDrop`. -/
theorem pushdownDrop_sound (env : Nat → Bool) (x : Var) :
    ∀ (s : CFG) (st : HeapState),
      defs x s = false → drops x s = false → x ∈ st.alloc → NoDup st.alloc →
      OutcomeLe (eval env (pushdownDrop x s) st) (eval env (.seq s (.drop x)) st)
  | .nop, _, _, _, _, _ => by simp only [pushdownDrop, eval]; exact OutcomeLe.refl _
  | .alloc y, st, hnd, _, hx, hndup => by
      simp only [defs] at hnd; simp only [pushdownDrop, hnd, Bool.false_eq_true, ↓reduceIte]
      exact hoist_drop_equivalence_and_peak env x (.alloc y) st rfl hnd rfl hx hndup
  | .use y, st, _, _, hx, hndup => by
      simp only [pushdownDrop]; by_cases hyx : y = x
      · subst hyx; simp only [beq_self_eq_true, ↓reduceIte]; exact OutcomeLe.refl _
      · have hbeq := beq_false_of_ne hyx; simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        exact hoist_drop_equivalence_and_peak env x (.use y) st hbeq rfl rfl hx hndup
  | .drop y, st, _, hndr, hx, hndup => by
      simp only [pushdownDrop]; exact hoist_drop_equivalence_and_peak env x (.drop y) st rfl rfl hndr hx hndup
  | .borrow y body, st, hnd, hndr, hx, hndup => by
      simp only [defs] at hnd; simp only [drops] at hndr; simp only [pushdownDrop]
      by_cases hyx : y = x
      · subst hyx; simp only [beq_self_eq_true, ↓reduceIte]; exact OutcomeLe.refl _
      · have hbeq := beq_false_of_ne hyx; simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        by_cases hub : uses x body = true
        · simp only [hub, ↓reduceIte, eval]; by_cases hy : y ∈ st.alloc
          · simp only [hy, ↓reduceIte]
            have ih := pushdownDrop_sound env x body st hnd hndr hx hndup
            cases hbody : eval env body st with
            | ok stB =>
                have hxB := eval_preserves_mem_of_no_drop env x body st stB hndr hx hbody
                rw [eval, hbody] at ih; simp only [eval, hxB, ↓reduceIte] at ih
                cases hpd : eval env (pushdownDrop x body) st <;>
                  rw [hpd] at ih <;> try exact False.elim ih
                rename_i stOpt
                have hmemEq : (y ∈ stOpt.alloc) ↔ (y ∈ stB.alloc) := by
                  rw [ih.1, mem_eraseVar_iff]; exact ⟨fun h => h.2, fun h => ⟨hyx, h⟩⟩
                by_cases hyB : y ∈ stB.alloc
                · have hyOpt := hmemEq.mpr hyB; simp only [hyOpt, hyB, hxB, ↓reduceIte, OutcomeLe]; exact ih
                · have hyOpt : y ∉ stOpt.alloc := fun h => hyB (hmemEq.mp h); simp [hyOpt, hyB, OutcomeLe]
            | useAfterFree _ | doubleFree _ | allocConflict _ =>
                rw [eval, hbody] at ih
                cases hpd : eval env (pushdownDrop x body) st <;>
                  rw [hpd] at ih <;> first | exact False.elim ih | exact ih
          · simp [hy, OutcomeLe]
        · have hbf := Bool.eq_false_iff.mpr hub; simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          exact hoist_drop_equivalence_and_peak env x (.borrow y body) st
            (by simp [uses, hbeq, hbf]) hnd hndr hx hndup
  | .seq s1 s2, st, hnd, hndr, hx, hndup => by
      simp only [defs, Bool.or_eq_false_iff] at hnd; simp only [drops, Bool.or_eq_false_iff] at hndr
      simp only [pushdownDrop]; by_cases hu2 : uses x s2 = true
      · simp only [hu2, ↓reduceIte, eval]
        cases h1 : eval env s1 st with
        | ok st1 =>
            exact pushdownDrop_sound env x s2 st1 hnd.2 hndr.2
              (eval_preserves_mem_of_no_drop env x s1 st st1 hndr.1 hx h1)
              (eval_preserves_nodup env s1 st st1 hndup h1)
        | useAfterFree _ | doubleFree _ | allocConflict _ => exact rfl
      · have hu2f := Bool.eq_false_iff.mpr hu2; simp only [hu2f, Bool.false_eq_true, ↓reduceIte]
        have ih1 := pushdownDrop_sound env x s1 st hnd.1 hndr.1 hx hndup
        simp only [eval] at ih1 ⊢
        cases h1 : eval env s1 st with
        | ok st1 =>
            have hx1 := eval_preserves_mem_of_no_drop env x s1 st st1 hndr.1 hx h1
            have hnd1 := eval_preserves_nodup env s1 st st1 hndup h1
            rw [h1] at ih1; simp only [hx1, ↓reduceIte] at ih1
            cases hpd1 : eval env (pushdownDrop x s1) st <;>
              rw [hpd1] at ih1 <;> try exact False.elim ih1
            rename_i st1Opt; simp only [OutcomeLe] at ih1
            have hsim := eval_early_drop_sim env x s2 st1Opt st1 hu2f hnd.2 hndr.2 ⟨hx1, hnd1, ih1.1, ih1.2⟩
            cases h2Opt : eval env s2 st1Opt <;> cases h2Orig : eval env s2 st1 <;>
              rw [h2Opt, h2Orig] at hsim <;> simp only [OutcomeRel] at hsim <;>
              simp only [h2Opt, h2Orig, OutcomeLe]
            · rcases hsim with ⟨hx2, _, ha2, hp2⟩; simp only [hx2, ↓reduceIte]; exact ⟨ha2, hp2⟩
            · exact hsim
            · exact hsim
            · exact hsim
        | useAfterFree _ | doubleFree _ | allocConflict _ =>
            rw [h1] at ih1
            cases hpd1 : eval env (pushdownDrop x s1) st <;>
              rw [hpd1] at ih1 <;> first | exact False.elim ih1 | exact ih1
  | .branch _ t f, st, hnd, hndr, hx, hndup => by
      simp only [defs, Bool.or_eq_false_iff] at hnd; simp only [drops, Bool.or_eq_false_iff] at hndr
      simp only [pushdownDrop, eval]; split
      · exact pushdownDrop_sound env x t st hnd.1 hndr.1 hx hndup
      · exact pushdownDrop_sound env x f st hnd.2 hndr.2 hx hndup

theorem pushdownDrop_no_leak (env : Nat → Bool) (x : Var) (s : CFG) (st stOrig : HeapState)
    (hnd : defs x s = false) (hndr : drops x s = false) (hx : x ∈ st.alloc) (hndup : NoDup st.alloc)
    (horig : eval env (.seq s (.drop x)) st = .ok stOrig) :
    ∃ stOpt, eval env (pushdownDrop x s) st = .ok stOpt ∧
      x ∉ stOpt.alloc ∧ stOpt.alloc = stOrig.alloc ∧ stOpt.peak ≤ stOrig.peak := by
  have hs := pushdownDrop_sound env x s st hnd hndr hx hndup; rw [horig] at hs
  cases hopt : eval env (pushdownDrop x s) st <;> rw [hopt] at hs <;> try exact False.elim hs
  rename_i stOpt; obtain ⟨st1, _, hdrop⟩ := eval_seq_ok horig
  simp only [eval] at hdrop; split at hdrop <;> cases hdrop
  exact ⟨stOpt, rfl, hs.1 ▸ not_mem_eraseVar x st1.alloc, hs.1, hs.2⟩

theorem pushdownDrop_preserves_live_others (env : Nat → Bool) (x z : Var) (s : CFG)
    (st stOrig : HeapState) (hne : z ≠ x) (hnd : defs x s = false) (hndr : drops x s = false)
    (hndz : drops z s = false) (hx : x ∈ st.alloc) (hz : z ∈ st.alloc) (hndup : NoDup st.alloc)
    (horig : eval env (.seq s (.drop x)) st = .ok stOrig) :
    ∃ stOpt, eval env (pushdownDrop x s) st = .ok stOpt ∧ z ∈ stOpt.alloc := by
  obtain ⟨stOpt, hopt, _, ha, _⟩ := pushdownDrop_no_leak env x s st stOrig hnd hndr hx hndup horig
  exact ⟨stOpt, hopt, ha ▸ eval_preserves_mem_of_no_drop env z (.seq s (.drop x)) st stOrig
    (by simp [drops, hndz, beq_false_of_ne (Ne.symm hne)]) hz horig⟩

theorem pathDropCount_zero_of_no_drop (env : Nat → Bool) (x : Var) :
    ∀ s : CFG, drops x s = false → pathDropCount env x s = 0
  | .nop, _ | .alloc _, _ | .use _, _ => rfl
  | .drop _, hnd => by simp only [drops] at hnd; simp [pathDropCount, hnd]
  | .borrow _ body, hnd => pathDropCount_zero_of_no_drop env x body hnd
  | .seq s1 s2, hnd => by
      simp only [drops, Bool.or_eq_false_iff] at hnd
      simp [pathDropCount, pathDropCount_zero_of_no_drop env x s1 hnd.1,
            pathDropCount_zero_of_no_drop env x s2 hnd.2]
  | .branch _ t f, hnd => by
      simp only [drops, Bool.or_eq_false_iff] at hnd; simp only [pathDropCount]; split
      · exact pathDropCount_zero_of_no_drop env x t hnd.1
      · exact pathDropCount_zero_of_no_drop env x f hnd.2

theorem pushdownDrop_exact_drop_count (env : Nat → Bool) (x : Var) :
    ∀ s : CFG, drops x s = false → pathDropCount env x (pushdownDrop x s) = 1
  | .nop, _ => by simp [pushdownDrop, pathDropCount]
  | .alloc _, _ | .use _, _ => by simp only [pushdownDrop]; split <;> simp [pathDropCount]
  | .drop _, hnd => by simp only [drops] at hnd; simp [pushdownDrop, pathDropCount, hnd]
  | .borrow _ body, hnd => by
      simp only [drops] at hnd; simp only [pushdownDrop]; split
      · simp [pathDropCount, pathDropCount_zero_of_no_drop env x body hnd]
      · split
        · simp [pathDropCount, pushdownDrop_exact_drop_count env x body hnd]
        · simp [pathDropCount, pathDropCount_zero_of_no_drop env x body hnd]
  | .seq s1 s2, hnd => by
      simp only [drops, Bool.or_eq_false_iff] at hnd; simp only [pushdownDrop]; split
      · simp [pathDropCount, pathDropCount_zero_of_no_drop env x s1 hnd.1,
              pushdownDrop_exact_drop_count env x s2 hnd.2]
      · simp [pathDropCount, pushdownDrop_exact_drop_count env x s1 hnd.1,
              pathDropCount_zero_of_no_drop env x s2 hnd.2]
  | .branch _ t f, hnd => by
      simp only [drops, Bool.or_eq_false_iff] at hnd; simp only [pushdownDrop, pathDropCount]; split
      · exact pushdownDrop_exact_drop_count env x t hnd.1
      · exact pushdownDrop_exact_drop_count env x f hnd.2

theorem pushdownDrop_branch_false_sinking (env : Nat → Bool) (x : Var) (bid : Nat) (t f : CFG)
    (st : HeapState) (hbranch : env bid = false) (hndf : defs x f = false) (hndrf : drops x f = false)
    (hx : x ∈ st.alloc) (hndup : NoDup st.alloc) :
    OutcomeLe (eval env (pushdownDrop x (.branch bid t f)) st) (eval env (.seq f (.drop x)) st) := by
  simp only [pushdownDrop, eval, hbranch, Bool.false_eq_true, ↓reduceIte]
  exact pushdownDrop_sound env x f st hndf hndrf hx hndup

/-! ## Section 6: Strict Peak Heap Reduction & Multi-Drop Batching -/

theorem strict_peak_reduction_on_alloc (env : Nat → Bool) (x y : Var) (st : HeapState)
    (hne : y ≠ x) (hx : x ∈ st.alloc) (hy : y ∉ st.alloc)
    (hndup : NoDup st.alloc) (hatPeak : st.peak = st.alloc.length) :
    ∃ stOpt stOrig,
      eval env (pushdownDrop x (.alloc y)) st = .ok stOpt ∧
      eval env (.seq (.alloc y) (.drop x)) st = .ok stOrig ∧
      stOpt.alloc = stOrig.alloc ∧ stOpt.peak + 1 = stOrig.peak := by
  have hbeq := beq_false_of_ne hne
  have hy' : y ∉ eraseVar x st.alloc := fun hm => hy ((mem_eraseVar_iff x y st.alloc).mp hm).2
  have hlen := length_eraseVar_succ_of_nodup x st.alloc hndup hx
  refine ⟨{ alloc := y :: eraseVar x st.alloc, peak := max st.peak (y :: eraseVar x st.alloc).length },
          { alloc := eraseVar x (y :: st.alloc), peak := max st.peak (y :: st.alloc).length },
          by simp [pushdownDrop, hbeq, eval, hx, hy'],
          by simp [eval, hy, List.mem_cons_of_mem y hx],
          by rw [eraseVar_cons_ne hne], by simp only [List.length_cons, hatPeak]; omega⟩

theorem branch_pushdown_strict_peak_reduction (env : Nat → Bool) (bid : Nat) (x y : Var)
    (st : HeapState) (hne : y ≠ x) (hx : x ∈ st.alloc) (hy : y ∉ st.alloc)
    (hndup : NoDup st.alloc) (hatPeak : st.peak = st.alloc.length) :
    (env bid = true →
      eval env (pushdownDrop x (.branch bid (.use x) (.alloc y))) st =
      .ok { alloc := eraseVar x st.alloc, peak := st.peak }) ∧
    (env bid = false →
      ∃ stOpt stOrig,
        eval env (pushdownDrop x (.branch bid (.use x) (.alloc y))) st = .ok stOpt ∧
        eval env (.seq (.branch bid (.use x) (.alloc y)) (.drop x)) st = .ok stOrig ∧
        stOpt.peak < stOrig.peak) := by
  constructor
  · intro ht; simp [pushdownDrop, eval, ht, hx]
  · intro hf
    obtain ⟨stOpt, stOrig, hopt, horig, _, hpeak⟩ :=
      strict_peak_reduction_on_alloc env x y st hne hx hy hndup hatPeak
    refine ⟨stOpt, stOrig, ?_, ?_, by omega⟩
    · simp only [pushdownDrop, eval, hf, Bool.false_eq_true, ↓reduceIte]; exact hopt
    · simp only [eval, hf, Bool.false_eq_true, ↓reduceIte] at horig ⊢; exact horig

def seqDrops : List Var → CFG → CFG
  | [], s => s | x :: xs, s => seqDrops xs (.seq s (.drop x))

def pushdownDrops : List Var → CFG → CFG
  | [], s => s | x :: xs, s => pushdownDrops xs (pushdownDrop x s)

theorem pushdownDrops_batch_sound (env : Nat → Bool) :
    ∀ (xs : List Var) (s : CFG) (st : HeapState),
      NoDup xs → (∀ x ∈ xs, defs x s = false ∧ drops x s = false ∧ x ∈ st.alloc) → NoDup st.alloc →
      OutcomeLe (eval env (pushdownDrops xs s) st) (eval env (seqDrops xs s) st)
  | [], _, _, _, _, _ => OutcomeLe.refl _
  | x :: xs, s, st, ⟨hxNotIn, hndXs⟩, hall, hndSt => by
      simp only [pushdownDrops, seqDrops]
      have hxProp := hall x (List.mem_cons_self ..)
      have h1 := pushdownDrop_sound env x s st hxProp.1 hxProp.2.1 hxProp.2.2 hndSt
      have hall' : ∀ z ∈ xs, defs z (pushdownDrop x s) = false ∧
          drops z (pushdownDrop x s) = false ∧ z ∈ st.alloc := by
        intro z hz; have hzp := hall z (List.mem_cons_of_mem x hz)
        have hxz : x ≠ z := fun heq => hxNotIn (heq ▸ hz)
        exact ⟨by rw [pushdownDrop_defs]; exact hzp.1,
               by rw [pushdownDrop_drops, beq_false_of_ne hxz]; exact hzp.2.1, hzp.2.2⟩
      have h2 := pushdownDrops_batch_sound env xs (pushdownDrop x s) st hndXs hall' hndSt
      have hstep : ∀ (ys : List Var) (a b : CFG),
          OutcomeLe (eval env a st) (eval env b st) →
          OutcomeLe (eval env (seqDrops ys a) st) (eval env (seqDrops ys b) st) := by
        intro ys; induction ys with
        | nil => intro _ _ h; exact h
        | cons w ws ih =>
            intro a b h; apply ih; simp only [eval]
            cases ha : eval env a st <;> cases hb : eval env b st <;>
              rw [ha, hb] at h <;> simp only [OutcomeLe] at h ⊢
            · rename_i sa sb; by_cases hw : w ∈ sb.alloc
              · simp [hw, h.1, h.2]
              · have hwa : w ∉ sa.alloc := fun hm => hw (h.1 ▸ hm); simp [hwa, hw]
            · exact h
            · exact h
            · exact h
      exact OutcomeLe.trans h2 (hstep xs (pushdownDrop x s) (.seq s (.drop x)) h1)

/-! ## Section 7: Full Recursive CFG Drop-Pushdown Pass (`sinkAllDrops`) -/

def sinkAllDrops : CFG → CFG
  | .nop => .nop | .alloc x => .alloc x | .use x => .use x | .drop x => .drop x
  | .borrow x body => .borrow x (sinkAllDrops body)
  | .branch bid t f => .branch bid (sinkAllDrops t) (sinkAllDrops f)
  | .seq s1 s2 =>
      let s1' := sinkAllDrops s1
      let s2' := sinkAllDrops s2
      match s2' with
      | .drop x => if !defs x s1' && !drops x s1' then pushdownDrop x s1' else .seq s1' (.drop x)
      | _ => .seq s1' s2'

/-- End-to-End Soundness of `sinkAllDrops`: preserves exact live heap and reduces/preserves peak. -/
theorem sinkAllDrops_sound (env : Nat → Bool) :
    ∀ (s : CFG) (st stOrig : HeapState),
      NoDup st.alloc → eval env s st = .ok stOrig →
      ∃ stOpt, eval env (sinkAllDrops s) st = .ok stOpt ∧
        stOpt.alloc = stOrig.alloc ∧ stOpt.peak ≤ stOrig.peak
  | .nop, _, stOrig, _, hev | .alloc _, _, stOrig, _, hev
  | .use _, _, stOrig, _, hev | .drop _, _, stOrig, _, hev => ⟨stOrig, hev, rfl, Nat.le_refl _⟩
  | .borrow x body, st, stOrig, hndup, hev => by
      obtain ⟨hx, hbody, hx1⟩ := eval_borrow_ok hev
      obtain ⟨stOpt, hopt, ha, hp⟩ := sinkAllDrops_sound env body st stOrig hndup hbody
      exact ⟨stOpt, by simp only [sinkAllDrops, eval, hx, hopt, ha.symm ▸ hx1, ↓reduceIte], ha, hp⟩
  | .branch _ t f, st, stOrig, hndup, hev => by
      simp only [sinkAllDrops, eval] at hev ⊢; split at hev
      · rename_i ht; simp only [ht, ↓reduceIte]; exact sinkAllDrops_sound env t st stOrig hndup hev
      · rename_i hf; simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact sinkAllDrops_sound env f st stOrig hndup hev
  | .seq s1 s2, st, stOrig, hndup, hev => by
      obtain ⟨st1, h1, h2⟩ := eval_seq_ok hev
      have hnd1 := eval_preserves_nodup env s1 st st1 hndup h1
      obtain ⟨st1Opt, h1Opt, ha1, hp1⟩ := sinkAllDrops_sound env s1 st st1 hndup h1
      obtain ⟨st2Opt, h2Opt, ha2, hp2⟩ := sinkAllDrops_sound env s2 st1 stOrig hnd1 h2
      have hmono := eval_peak_monotone env (sinkAllDrops s2) st1Opt st1 ha1 hp1
      rw [h2Opt] at hmono
      cases hSeqEval : eval env (sinkAllDrops s2) st1Opt <;>
        rw [hSeqEval] at hmono <;> try exact False.elim hmono
      rename_i stSeq; rcases hmono with ⟨haSeq, hpSeq⟩
      simp only [sinkAllDrops]
      cases hs2 : sinkAllDrops s2 with
      | drop x =>
          simp only; by_cases hcond : (!defs x (sinkAllDrops s1) && !drops x (sinkAllDrops s1)) = true
          · simp only [hcond, ↓reduceIte]
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
            have hdrop : eval env (.drop x) st1Opt = .ok stSeq := hs2 ▸ hSeqEval
            have hx1Opt : x ∈ st1Opt.alloc := by
              simp only [eval] at hdrop; split at hdrop
              · rename_i hx'; exact hx'
              · cases hdrop
            have hxSt := eval_mem_back_of_no_def env x (sinkAllDrops s1) st st1Opt hcond.1 h1Opt hx1Opt
            have hpd := pushdownDrop_sound env x (sinkAllDrops s1) st hcond.1 hcond.2 hxSt hndup
            have hseqEq : eval env (.seq (sinkAllDrops s1) (.drop x)) st = .ok stSeq := by
              simp only [eval, h1Opt]; exact hdrop
            rw [hseqEq] at hpd
            cases hpdEval : eval env (pushdownDrop x (sinkAllDrops s1)) st <;>
              rw [hpdEval] at hpd <;> try exact False.elim hpd
            rename_i stFinal
            exact ⟨stFinal, rfl, hpd.1.trans (haSeq.trans ha2),
                   Nat.le_trans hpd.2 (Nat.le_trans hpSeq hp2)⟩
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte, eval, h1Opt]; rw [hs2] at hSeqEval
            exact ⟨stSeq, hSeqEval, haSeq.trans ha2, Nat.le_trans hpSeq hp2⟩
      | _ =>
          simp only [eval, h1Opt]; rw [hs2] at hSeqEval
          exact ⟨stSeq, hSeqEval, haSeq.trans ha2, Nat.le_trans hpSeq hp2⟩

theorem sinkAllDrops_preserves_valid (env : Nat → Bool) (s : CFG)
    (st stOrig : HeapState) (hval : st.valid) (hev : eval env s st = .ok stOrig) :
    ∃ stOpt, eval env (sinkAllDrops s) st = .ok stOpt ∧
      stOpt.valid ∧ stOpt.alloc = stOrig.alloc ∧ stOpt.peak ≤ stOrig.peak := by
  obtain ⟨stOpt, hopt, ha, hp⟩ := sinkAllDrops_sound env s st stOrig hval.1 hev
  exact ⟨stOpt, hopt,
    ⟨eval_preserves_nodup env (sinkAllDrops s) st stOpt hval.1 hopt,
     (eval_peak_invariants env (sinkAllDrops s) st stOpt hval.2 hopt).2⟩, ha, hp⟩

theorem sinkAllDrops_safety (env : Nat → Bool) (s : CFG)
    (st stOrig : HeapState) (hndup : NoDup st.alloc) (hev : eval env s st = .ok stOrig) :
    (∀ v, eval env (sinkAllDrops s) st ≠ .useAfterFree v) ∧
    (∀ v, eval env (sinkAllDrops s) st ≠ .doubleFree v) ∧
    (∀ v, eval env (sinkAllDrops s) st ≠ .allocConflict v) := by
  obtain ⟨stOpt, hopt, _, _⟩ := sinkAllDrops_sound env s st stOrig hndup hev
  rw [hopt]; refine ⟨?_, ?_, ?_⟩
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h

/-! ## Section 8: Fail-Closed Negative Controls -/

theorem neg_control_hoist_past_use_uaf :
    let st : HeapState := { alloc := [0], peak := 1 }
    eval (fun _ => true) (.seq (.use 0) (.drop 0)) st = .ok { alloc := [], peak := 1 } ∧
    eval (fun _ => true) (.seq (.drop 0) (.use 0)) st = .useAfterFree 0 := by constructor <;> rfl

theorem neg_control_drop_inside_borrow_uaf :
    let st : HeapState := { alloc := [0], peak := 1 }
    eval (fun _ => true) (.seq (.borrow 0 .nop) (.drop 0)) st = .ok { alloc := [], peak := 1 } ∧
    eval (fun _ => true) (.borrow 0 (.drop 0)) st = .useAfterFree 0 := by constructor <;> rfl

theorem neg_control_asymmetric_branch_leak :
    let st : HeapState := { alloc := [0], peak := 1 }
    (∃ stLeak, eval (fun _ => false) (.branch 0 (.drop 0) .nop) st = .ok stLeak ∧ 0 ∈ stLeak.alloc) ∧
    (∃ stClean, eval (fun _ => false) (pushdownDrop 0 (.branch 0 .nop .nop)) st = .ok stClean ∧
      0 ∉ stClean.alloc) :=
  ⟨⟨{ alloc := [0], peak := 1 }, rfl, List.mem_cons_self ..⟩,
   ⟨{ alloc := [], peak := 1 }, rfl, by simp⟩⟩

theorem neg_control_duplicate_branch_and_join_double_free :
    let st : HeapState := { alloc := [0], peak := 1 }
    eval (fun _ => true) (.seq (.branch 0 (.drop 0) (.drop 0)) (.drop 0)) st = .doubleFree 0 ∧
    eval (fun _ => false) (.seq (.branch 0 (.drop 0) (.drop 0)) (.drop 0)) st = .doubleFree 0 := by
  constructor <;> rfl

end ZedVerify.BeyondPerceusDropPushdownSinkingSound
