/-
  V13 Pure Leaf Inlining, GVN & Immutable Store-to-Load Forwarding Soundness.
  Pure Lean 4 core + `Init` (zero external imports, zero axioms, zero `sorry`):
  1. Small pure SSA CFG with immutable struct/array values (`Val.structV`, `Val.arrV`)
     and observable effect logs (`EffectLog`) for impure calls.
  2. Budget-bounded pure leaf inlining with fresh-register alpha-renaming and `@cryptosafe` guards.
  3. Commutative-canonical GVN and immutable store-to-load forwarding (struct fields & array elements).
  4. Dominator-order CFG traversal preserving exact observable `(Val, EffectLog)` semantics.
  5. Negative counterexample and rejection theorems + master end-to-end V13 composition theorem.
-/
namespace IrOptV13InlineGvnLoadFwdSound

/-! ## 1. Core Values, Immutable Aggregates, and Pure Operators -/
abbrev Reg := Nat
abbrev BlockId := Nat
abbrev FuncId := Nat
abbrev FieldId := Nat
inductive Val where | int (n : Int) | structV (fields : List Int) | arrV (elems : List Int) deriving DecidableEq, Repr
def listGet? : List Int → Nat → Option Int
  | [], _ => none | x :: _, 0 => some x | _ :: xs, n + 1 => listGet? xs n
def listSet? : List Int → Nat → Int → Option (List Int)
  | [], _, _ => none | _ :: xs, 0, v => some (v :: xs) | x :: xs, n + 1, v => (listSet? xs n v).map (x :: ·)
theorem listGet?_listSet?_same : ∀ (xs : List Int) (i : Nat) (v : Int) (xs' : List Int),
    listSet? xs i v = some xs' → listGet? xs' i = some v
  | [], _, _, _, h => by simp [listSet?] at h
  | _ :: _, 0, _, _, h => by simp [listSet?] at h; subst h; rfl
  | _ :: xs, n + 1, v, _, h => by simp only [listSet?, Option.map_eq_some_iff] at h; rcases h with ⟨tl, htl, rfl⟩; exact listGet?_listSet?_same xs n v tl htl
theorem listGet?_listSet?_ne : ∀ (xs : List Int) (i j : Nat) (v : Int) (xs' : List Int),
    listSet? xs i v = some xs' → j ≠ i → listGet? xs' j = listGet? xs j
  | [], _, _, _, _, h, _ => by simp [listSet?] at h
  | _ :: _, 0, 0, _, _, _, hne => absurd rfl hne
  | _ :: _, 0, _ + 1, _, _, h, _ => by simp [listSet?] at h; subst h; rfl
  | _ :: _, _ + 1, 0, _, _, h, _ => by simp only [listSet?, Option.map_eq_some_iff] at h; rcases h with ⟨_, _, rfl⟩; rfl
  | _ :: xs, i + 1, j + 1, v, _, h, hne => by
    simp only [listSet?, Option.map_eq_some_iff] at h; rcases h with ⟨tl, htl, rfl⟩
    exact listGet?_listSet?_ne xs i j v tl htl (fun hij => hne (congrArg Nat.succ hij))
inductive BinOp where | add | sub | mul | eq | lt deriving DecidableEq, Repr
def BinOp.isComm : BinOp → Bool | .add | .mul | .eq => true | .sub | .lt => false
def evalBinOp : BinOp → Val → Val → Option Val
  | .add, .int a, .int b => some (.int (a + b)) | .sub, .int a, .int b => some (.int (a - b))
  | .mul, .int a, .int b => some (.int (a * b)) | .eq, .int a, .int b => some (.int (if a == b then 1 else 0))
  | .lt, .int a, .int b => some (.int (if a < b then 1 else 0)) | _, _, _ => none
theorem evalBinOp_comm (op : BinOp) (hc : op.isComm = true) (v1 v2 : Val) : evalBinOp op v1 v2 = evalBinOp op v2 v1 := by
  cases op <;> simp [BinOp.isComm] at hc
  · cases v1 <;> cases v2 <;> simp [evalBinOp, Int.add_comm]
  · cases v1 <;> cases v2 <;> simp [evalBinOp, Int.mul_comm]
  · cases v1 <;> cases v2 <;> simp only [evalBinOp]
    rename_i a b; by_cases h : a = b
    · subst h; simp
    · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

/-! ## 2. SSA CFG Syntax, Pure Expression Keys, and Observable Semantics -/
inductive ExprKey where
  | kConst (n : Int) | kBinOp (op : BinOp) (lhs rhs : Reg)
  | kMkStruct (fields : List Reg) | kLoadField (base : Reg) (idx : FieldId) | kStoreField (base : Reg) (idx : FieldId) (val : Reg)
  | kMkArr (elems : List Reg) | kLoadElem (base idx : Reg) | kStoreElem (base idx val : Reg)
  deriving DecidableEq, Repr
def ExprKey.regs : ExprKey → List Reg
  | .kConst _ => [] | .kLoadField s _ => [s] | .kBinOp _ l r | .kStoreField l _ r | .kLoadElem l r => [l, r]
  | .kStoreElem b i v => [b, i, v] | .kMkStruct fs | .kMkArr fs => fs
def renameKey (base : Reg) : ExprKey → ExprKey
  | .kConst n => .kConst n | .kBinOp op l r => .kBinOp op (base + l) (base + r)
  | .kMkStruct fs => .kMkStruct (fs.map (base + ·)) | .kLoadField b idx => .kLoadField (base + b) idx
  | .kStoreField b idx v => .kStoreField (base + b) idx (base + v) | .kMkArr es => .kMkArr (es.map (base + ·))
  | .kLoadElem b i => .kLoadElem (base + b) (base + i) | .kStoreElem b i v => .kStoreElem (base + b) (base + i) (base + v)
inductive Inst where
  | pure (dst : Reg) (expr : ExprKey) | copy (dst : Reg) (src : Reg)
  | callLeaf (dst : Reg) (fid : FuncId) (args : List Reg) | impureCall (dst : Reg) (fid : FuncId) (args : List Reg)
  deriving DecidableEq, Repr
def Inst.dst : Inst → Reg | .pure d _ | .copy d _ | .callLeaf d _ _ | .impureCall d _ _ => d
def Inst.isPureLeafInst : Inst → Bool | .pure _ _ | .copy _ _ => true | .callLeaf _ _ _ | .impureCall _ _ _ => false
def Inst.uses : Inst → List Reg | .pure _ k => k.regs | .copy _ s => [s] | .callLeaf _ _ fs | .impureCall _ _ fs => fs
inductive Term where | ret (r : Reg) | jmp (target : BlockId) | br (cond : Reg) (tTarget fTarget : BlockId) deriving DecidableEq, Repr
def Term.uses : Term → List Reg | .ret r => [r] | .jmp _ => [] | .br c _ _ => [c]
structure Block where
  id : BlockId
  insts : List Inst
  term : Term
  deriving DecidableEq, Repr
structure Func where
  id : FuncId
  params : List Reg
  entry : BlockId
  blocks : List Block
  isPure : Bool
  isCryptosafe : Bool
  deriving DecidableEq, Repr
abbrev RegEnv := Reg → Option Val
abbrev EffectLog := List (FuncId × List Val)
abbrev FuncTable := FuncId → Option Func
def envEmpty : RegEnv := fun _ => none
def envSet (env : RegEnv) (r : Reg) (v : Val) : RegEnv := fun x => if x == r then some v else env x
private theorem envSet_self (env : RegEnv) (r : Reg) (v : Val) : envSet env r v r = some v := by simp [envSet]
private theorem envSet_ne (env : RegEnv) (r x : Reg) (v : Val) (hne : x ≠ r) : envSet env r v x = env x := by simp [envSet, beq_false_of_ne hne]
def evalRegs (env : RegEnv) : List Reg → Option (List Val)
  | [] => some [] | r :: rs => match env r, evalRegs env rs with | some v, some vs => some (v :: vs) | _, _ => none
def evalInts (env : RegEnv) : List Reg → Option (List Int)
  | [] => some [] | r :: rs => match env r, evalInts env rs with | some (.int n), some ns => some (n :: ns) | _, _ => none
theorem evalInts_get? (env : RegEnv) : ∀ (rs : List Reg) (ns : List Int) (i : Nat),
    evalInts env rs = some ns → ∀ (r : Reg), rs[i]? = some r → ∃ n, listGet? ns i = some n ∧ env r = some (.int n)
  | [], _, _, _, _, hr => by simp at hr
  | r0 :: rs, ns, 0, h, r, hr => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hr; subst hr; simp only [evalInts] at h
    cases h0 : env r0 with | none => simp [h0] at h | some v0 => cases v0 with | structV _ | arrV _ => simp [h0] at h | int n0 =>
      cases hrest : evalInts env rs with | none => simp [h0, hrest] at h | some tl => simp only [h0, hrest, Option.some.injEq] at h; subst h; exact ⟨n0, rfl, rfl⟩
  | r0 :: rs, ns, i + 1, h, r, hr => by
    simp only [List.getElem?_cons_succ] at hr; simp only [evalInts] at h
    cases h0 : env r0 with | none => simp [h0] at h | some v0 => cases v0 with | structV _ | arrV _ => simp [h0] at h | int n0 =>
      cases hrest : evalInts env rs with | none => simp [h0, hrest] at h | some tl => simp only [h0, hrest, Option.some.injEq] at h; subst h; exact evalInts_get? env rs tl i hrest r hr
def evalKey (env : RegEnv) : ExprKey → Option Val
  | .kConst n => some (.int n)
  | .kBinOp op l r => match env l, env r with | some vl, some vr => evalBinOp op vl vr | _, _ => none
  | .kMkStruct fs => (evalInts env fs).map Val.structV
  | .kLoadField b idx => match env b with | some (.structV fs) => (listGet? fs idx).map Val.int | _ => none
  | .kStoreField b idx vr => match env b, env vr with | some (.structV fs), some (.int n) => (listSet? fs idx n).map Val.structV | _, _ => none
  | .kMkArr es => (evalInts env es).map Val.arrV
  | .kLoadElem b ir => match env b, env ir with | some (.arrV es), some (.int i) => if 0 ≤ i then (listGet? es i.toNat).map Val.int else none | _, _ => none
  | .kStoreElem b ir vr => match env b, env ir, env vr with | some (.arrV es), some (.int i), some (.int n) => if 0 ≤ i then (listSet? es i.toNat n).map Val.arrV else none | _, _, _ => none
private theorem evalInts_congr {e1 e2 : RegEnv} : ∀ (rs : List Reg), (∀ r ∈ rs, e1 r = e2 r) → evalInts e1 rs = evalInts e2 rs
  | [], _ => rfl
  | r :: rs, h => by simp only [evalInts, h r List.mem_cons_self, evalInts_congr rs (fun x hx => h x (List.mem_cons_of_mem r hx))]
private theorem evalKey_congr {e1 e2 : RegEnv} (k : ExprKey) (h : ∀ r ∈ k.regs, e1 r = e2 r) : evalKey e1 k = evalKey e2 k := by
  cases k with
  | kConst _ => rfl
  | kLoadField s _ => simp [evalKey, h s (by simp [ExprKey.regs])]
  | kBinOp _ l r | kStoreField l _ r | kLoadElem l r => simp [evalKey, h l (by simp [ExprKey.regs]), h r (by simp [ExprKey.regs])]
  | kStoreElem b i v => simp [evalKey, h b (by simp [ExprKey.regs]), h i (by simp [ExprKey.regs]), h v (by simp [ExprKey.regs])]
  | kMkStruct fs | kMkArr fs => simp [evalKey, evalInts_congr fs h]
def bindArgsAcc (env : RegEnv) : List Reg → List Val → Option RegEnv
  | [], [] => some env | p :: ps, v :: vs => bindArgsAcc (envSet env p v) ps vs | _, _ => none
def bindArgs (ps : List Reg) (vs : List Val) : Option RegEnv := bindArgsAcc envEmpty ps vs
def evalPureLeafInst (env : RegEnv) : Inst → Option RegEnv
  | .pure d k => (evalKey env k).map (envSet env d) | .copy d s => (env s).map (envSet env d) | _ => none
def evalPureLeafInsts (env : RegEnv) : List Inst → Option RegEnv
  | [] => some env | i :: is => (evalPureLeafInst env i).bind (fun env' => evalPureLeafInsts env' is)
def isPureLeafFunc (f : Func) : Bool :=
  f.isPure && !f.isCryptosafe && match f.blocks with
    | [b] => b.id == f.entry && b.insts.all Inst.isPureLeafInst && (match b.term with | .ret _ => true | _ => false)
    | _ => false
def evalPureLeafBody (f : Func) (argVals : List Val) : Option Val :=
  if !isPureLeafFunc f then none else match f.blocks with
    | [b] => match b.term with | .ret retR => (bindArgs f.params argVals).bind fun ie => (evalPureLeafInsts ie b.insts).bind fun fe => fe retR | _ => none
    | _ => none
def evalInst (ft : FuncTable) (env : RegEnv) (log : EffectLog) : Inst → Option (RegEnv × EffectLog)
  | .pure d k => (evalKey env k).map fun v => (envSet env d v, log)
  | .copy d s => (env s).map fun v => (envSet env d v, log)
  | .callLeaf d fid args => match ft fid, evalRegs env args with | some callee, some argVals => (evalPureLeafBody callee argVals).map fun v => (envSet env d v, log) | _, _ => none
  | .impureCall d fid args => (evalRegs env args).map fun argVals => (envSet env d (.int (Int.ofNat (fid + log.length))), log ++ [(fid, argVals)])
def evalInsts (ft : FuncTable) (env : RegEnv) (log : EffectLog) : List Inst → Option (RegEnv × EffectLog)
  | [] => some (env, log) | i :: is => (evalInst ft env log i).bind fun (env', log') => evalInsts ft env' log' is
theorem evalInst_pure_log_invariant (ft : FuncTable) (env : RegEnv) (log : EffectLog)
    (inst : Inst) (hp : inst.isPureLeafInst = true) (env' : RegEnv) (log' : EffectLog)
    (h : evalInst ft env log inst = some (env', log')) : log' = log := by
  cases inst <;> simp [Inst.isPureLeafInst] at hp
  all_goals simp only [evalInst, Option.map_eq_some_iff] at h; rcases h with ⟨_, _, hpair⟩; cases hpair; rfl
theorem evalInsts_append (ft : FuncTable) (xs ys : List Inst) (env : RegEnv) (log : EffectLog) :
    evalInsts ft env log (xs ++ ys) = (evalInsts ft env log xs).bind fun (e1, l1) => evalInsts ft e1 l1 ys := by
  induction xs generalizing env log with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, evalInsts]; cases evalInst ft env log x with | none => rfl | some p => exact ih p.1 p.2
def findBlock (bs : List Block) (bid : BlockId) : Option Block := bs.find? (fun b => b.id == bid)
def evalCFG (ft : FuncTable) (fn : Func) : Nat → BlockId → RegEnv → EffectLog → Option (Val × EffectLog)
  | 0, _, _, _ => none
  | fuel + 1, bid, env, log =>
    match findBlock fn.blocks bid with
    | none => none
    | some blk => match evalInsts ft env log blk.insts with
      | none => none
      | some (env', log') => match blk.term with
        | .ret r => (env' r).map (fun v => (v, log'))
        | .jmp tgt => evalCFG ft fn fuel tgt env' log'
        | .br cond tTgt fTgt => match env' cond with | some (.int n) => evalCFG ft fn fuel (if n == 0 then fTgt else tTgt) env' log' | _ => none

/-! ## 3. Budget-Bounded Pure Leaf Inlining -/
structure InlineBudget where
  maxCalleeInsts : Nat
  maxInlineSites : Nat
  deriving DecidableEq, Repr
def renameInst (base : Reg) : Inst → Inst
  | .pure d k => .pure (base + d) (renameKey base k) | .copy d s => .copy (base + d) (base + s)
  | .callLeaf d fid args => .callLeaf (base + d) fid (args.map (base + ·)) | .impureCall d fid args => .impureCall (base + d) fid (args.map (base + ·))
def mkParamCopies (base : Reg) : List Reg → List Reg → List Inst
  | p :: ps, a :: as => .copy (base + p) a :: mkParamCopies base ps as | _, _ => []
def canInlineCallee (budget : InlineBudget) (callee : Func) (args : List Reg) : Bool :=
  isPureLeafFunc callee && args.length == callee.params.length && match callee.blocks with | [b] => b.insts.length ≤ budget.maxCalleeInsts | _ => false
def inlineCallExpansion (base : Reg) (dst : Reg) (callee : Func) (args : List Reg) : List Inst :=
  match callee.blocks with
  | [b] => (match b.term with | .ret retR => mkParamCopies base callee.params args ++ b.insts.map (renameInst base) ++ [.copy dst (base + retR)] | _ => [])
  | _ => []
def inlineInstsAcc (budget : InlineBudget) (ft : FuncTable) (stride : Reg) : Nat → Reg → List Inst → List Inst × Nat × Reg
  | rem, nextBase, [] => ([], rem, nextBase)
  | rem, nextBase, i :: is => match i with
    | .callLeaf dst fid args => match rem, ft fid with
      | rem' + 1, some callee =>
        if canInlineCallee budget callee args then
          let (rest, remOut, baseOut) := inlineInstsAcc budget ft stride rem' (nextBase + stride) is
          (inlineCallExpansion nextBase dst callee args ++ rest, remOut, baseOut)
        else let (rest, remOut, baseOut) := inlineInstsAcc budget ft stride (rem' + 1) nextBase is; (i :: rest, remOut, baseOut)
      | _, _ => let (rest, remOut, baseOut) := inlineInstsAcc budget ft stride rem nextBase is; (i :: rest, remOut, baseOut)
    | _ => let (rest, remOut, baseOut) := inlineInstsAcc budget ft stride rem nextBase is; (i :: rest, remOut, baseOut)
def inlineBlocksAcc (budget : InlineBudget) (ft : FuncTable) (stride : Reg) : Nat → Reg → List Block → List Block × Nat × Reg
  | rem, nextBase, [] => ([], rem, nextBase)
  | rem, nextBase, b :: bs =>
    let (insts', rem1, base1) := inlineInstsAcc budget ft stride rem nextBase b.insts
    let (bs', rem2, base2) := inlineBlocksAcc budget ft stride rem1 base1 bs
    ({ b with insts := insts' } :: bs', rem2, base2)
def inlineFunc (budget : InlineBudget) (ft : FuncTable) (freshBase stride : Reg) (fn : Func) : Func :=
  if fn.isCryptosafe then fn else { fn with blocks := (inlineBlocksAcc budget ft stride budget.maxInlineSites freshBase fn.blocks).1 }
theorem inlineFunc_cryptosafe_unchanged (budget : InlineBudget) (ft : FuncTable) (freshBase stride : Reg) (fn : Func)
    (hc : fn.isCryptosafe = true) : inlineFunc budget ft freshBase stride fn = fn := by simp [inlineFunc, hc]
def EnvShiftedLe (base : Reg) (envC envH : RegEnv) : Prop := ∀ r v, envC r = some v → envH (base + r) = some v
def EnvAgreeBelow (bound : Reg) (env1 env2 : RegEnv) : Prop := ∀ r, r < bound → env1 r = env2 r
def InstBounded (bound : Reg) (inst : Inst) : Prop := inst.dst < bound ∧ ∀ r ∈ inst.uses, r < bound
def BlockBounded (bound : Reg) (b : Block) : Prop := (∀ i ∈ b.insts, InstBounded bound i) ∧ (∀ r ∈ b.term.uses, r < bound)
def FuncBounded (bound : Reg) (fn : Func) : Prop := ∀ b ∈ fn.blocks, BlockBounded bound b
private theorem evalRegs_agree_below {bound : Reg} {e1 e2 : RegEnv} (hag : EnvAgreeBelow bound e1 e2) :
    ∀ rs, (∀ r ∈ rs, r < bound) → evalRegs e1 rs = evalRegs e2 rs
  | [], _ => rfl
  | r :: rs, hlt => by simp only [evalRegs, hag r (hlt r List.mem_cons_self), evalRegs_agree_below hag rs (fun x hx => hlt x (List.mem_cons_of_mem r hx))]
private theorem evalInts_rename_le (base : Reg) (envC envH : RegEnv) (hsh : EnvShiftedLe base envC envH) :
    ∀ rs ns, evalInts envC rs = some ns → evalInts envH (rs.map (base + ·)) = some ns
  | [], ns, h => by simp [evalInts] at h; subst h; rfl
  | r :: rs, ns, h => by
    simp only [evalInts] at h; cases hr : envC r with | none => simp [hr] at h | some v =>
      cases v with | structV _ | arrV _ => simp [hr] at h | int n =>
        cases hrs : evalInts envC rs with | none => simp [hr, hrs] at h | some tl =>
          simp only [hr, hrs, Option.some.injEq] at h; subst h; simp [evalInts, hsh r _ hr, evalInts_rename_le base envC envH hsh rs tl hrs]
private theorem evalKey_rename_le (base : Reg) (envC envH : RegEnv) (hsh : EnvShiftedLe base envC envH)
    (k : ExprKey) (v : Val) (hk : evalKey envC k = some v) : evalKey envH (renameKey base k) = some v := by
  cases k with
  | kConst _ => exact hk
  | kBinOp op l r =>
    simp only [evalKey] at hk; cases hl : envC l with | none => simp [hl] at hk | some vl =>
    cases hr : envC r with | none => simp [hl, hr] at hk | some vr => simp only [hl, hr] at hk; simp [renameKey, evalKey, hsh l vl hl, hsh r vr hr, hk]
  | kMkStruct fs | kMkArr fs =>
    simp only [evalKey, Option.map_eq_some_iff] at hk; rcases hk with ⟨ns, hns, rfl⟩; simp [renameKey, evalKey, evalInts_rename_le base envC envH hsh fs ns hns]
  | kLoadField b idx =>
    simp only [evalKey] at hk; cases hb : envC b with | none => simp [hb] at hk | some vb => cases vb <;> simp [hb] at hk; rcases hk with ⟨n, hn, rfl⟩; simp [renameKey, evalKey, hsh b _ hb, hn]
  | kStoreField b idx vr =>
    simp only [evalKey] at hk; cases hb : envC b with | none => simp [hb] at hk | some vb =>
      cases vb <;> simp [hb] at hk
      cases hv : envC vr with | none => simp [hv] at hk | some vv => cases vv <;> simp [hv] at hk; rcases hk with ⟨fs', hfs', rfl⟩; simp [renameKey, evalKey, hsh b _ hb, hsh vr _ hv, hfs']
  | kLoadElem b ir =>
    simp only [evalKey] at hk; cases hb : envC b with | none => simp [hb] at hk | some vb =>
      cases vb <;> simp [hb] at hk
      cases hi : envC ir with | none => simp [hi] at hk | some vi => cases vi <;> simp [hi] at hk; rcases hk with ⟨hnn, n, hn, rfl⟩; simp [renameKey, evalKey, hsh b _ hb, hsh ir _ hi, hnn, hn]
  | kStoreElem b ir vr =>
    simp only [evalKey] at hk; cases hb : envC b with | none => simp [hb] at hk | some vb =>
      cases vb <;> simp [hb] at hk
      cases hi : envC ir with | none => simp [hi] at hk | some vi =>
        cases vi <;> simp [hi] at hk
        cases hv : envC vr with | none => simp [hv] at hk | some vv => cases vv <;> simp [hv] at hk; rcases hk with ⟨hnn, es', hes', rfl⟩; simp [renameKey, evalKey, hsh b _ hb, hsh ir _ hi, hsh vr _ hv, hnn, hes']
private theorem envSet_shifted_le (base : Reg) (envC envH : RegEnv) (hsh : EnvShiftedLe base envC envH) (d : Reg) (v : Val) :
    EnvShiftedLe base (envSet envC d v) (envSet envH (base + d) v) := by
  intro r w h; by_cases hrd : r = d
  · subst hrd; simp [envSet] at h ⊢; exact h
  · rw [envSet_ne envC d r v hrd] at h; rw [envSet_ne envH (base + d) (base + r) v (fun heq => hrd (Nat.add_left_cancel heq))]; exact hsh r w h
private theorem envSet_preserve_below (base : Reg) (envH : RegEnv) (d : Reg) (v : Val) :
    EnvAgreeBelow base envH (envSet envH (base + d) v) := fun r hr =>
  (envSet_ne envH (base + d) r v (Nat.ne_of_lt (Nat.lt_of_lt_of_le hr (Nat.le_add_right _ _)))).symm
private theorem envSet_agree_below {bound : Reg} {e1 e2 : RegEnv} (hag : EnvAgreeBelow bound e1 e2) (d : Reg) (v : Val) :
    EnvAgreeBelow bound (envSet e1 d v) (envSet e2 d v) := by
  intro r hr; by_cases h : r = d
  · subst h; simp [envSet]
  · rw [envSet_ne e1 d r v h, envSet_ne e2 d r v h, hag r hr]
theorem evalInst_agree_below (ft : FuncTable) {bound : Reg} {e1 e2 : RegEnv}
    (hag : EnvAgreeBelow bound e1 e2) (log : EffectLog) (inst : Inst) (hb : InstBounded bound inst)
    {e1' : RegEnv} {log' : EffectLog} (heval : evalInst ft e1 log inst = some (e1', log')) :
    ∃ e2', evalInst ft e2 log inst = some (e2', log') ∧ EnvAgreeBelow bound e1' e2' := by
  cases inst with
  | pure d k =>
    simp only [evalInst, Option.map_eq_some_iff] at heval ⊢; rcases heval with ⟨v, hv, hpair⟩; cases hpair
    exact ⟨envSet e2 d v, ⟨v, by rw [← evalKey_congr k (fun r hr => hag r (hb.2 r hr))]; exact hv, rfl⟩, envSet_agree_below hag d v⟩
  | copy d s =>
    have hs : e1 s = e2 s := hag s (hb.2 s (by simp [Inst.uses]))
    simp only [evalInst, Option.map_eq_some_iff] at heval ⊢; rcases heval with ⟨v, hv, hpair⟩; cases hpair
    exact ⟨envSet e2 d v, ⟨v, by rw [← hs]; exact hv, rfl⟩, envSet_agree_below hag d v⟩
  | callLeaf d fid args =>
    have hargs := evalRegs_agree_below hag args hb.2; simp only [evalInst] at heval ⊢
    cases hft : ft fid with | none => simp [hft] at heval | some callee =>
    cases hrg : evalRegs e1 args with | none => simp [hft, hrg] at heval | some argVals =>
      simp only [hft, hrg, Option.map_eq_some_iff] at heval; rcases heval with ⟨v, hv, hpair⟩; cases hpair
      exact ⟨envSet e2 d v, by simp [← hargs, hrg, hv], envSet_agree_below hag d v⟩
  | impureCall d fid args =>
    have hargs := evalRegs_agree_below hag args hb.2
    simp only [evalInst, Option.map_eq_some_iff] at heval ⊢; rcases heval with ⟨argVals, hrg, hpair⟩; cases hpair
    exact ⟨envSet e2 d _, ⟨argVals, by rw [← hargs]; exact hrg, rfl⟩, envSet_agree_below hag d _⟩
theorem evalInst_rename_pure (ft : FuncTable) (base : Reg) (envC envH : RegEnv) (log : EffectLog)
    (inst : Inst) (hp : inst.isPureLeafInst = true) (hsh : EnvShiftedLe base envC envH) (envC' : RegEnv)
    (heval : evalPureLeafInst envC inst = some envC') :
    ∃ envH', evalInst ft envH log (renameInst base inst) = some (envH', log) ∧ EnvShiftedLe base envC' envH' ∧ EnvAgreeBelow base envH envH' := by
  cases inst with
  | callLeaf _ _ _ | impureCall _ _ _ => simp [Inst.isPureLeafInst] at hp
  | pure d k =>
    simp only [evalPureLeafInst, Option.map_eq_some_iff] at heval; rcases heval with ⟨v, hv, rfl⟩
    exact ⟨envSet envH (base + d) v, by simp [renameInst, evalInst, evalKey_rename_le base envC envH hsh k v hv],
      envSet_shifted_le base envC envH hsh d v, envSet_preserve_below base envH d v⟩
  | copy d s =>
    simp only [evalPureLeafInst, Option.map_eq_some_iff] at heval; rcases heval with ⟨v, hv, rfl⟩
    exact ⟨envSet envH (base + d) v, by simp [renameInst, evalInst, hsh s v hv], envSet_shifted_le base envC envH hsh d v, envSet_preserve_below base envH d v⟩
theorem evalInsts_rename_pure (ft : FuncTable) (base : Reg) :
    ∀ (insts : List Inst) (envC envH : RegEnv) (log : EffectLog) (envC' : RegEnv),
      insts.all Inst.isPureLeafInst = true → EnvShiftedLe base envC envH → evalPureLeafInsts envC insts = some envC' →
      ∃ envH', evalInsts ft envH log (insts.map (renameInst base)) = some (envH', log) ∧ EnvShiftedLe base envC' envH' ∧ EnvAgreeBelow base envH envH'
  | [], _, envH, _, _, _, hsh, heval => by simp [evalPureLeafInsts] at heval; subst heval; exact ⟨envH, rfl, hsh, fun _ _ => rfl⟩
  | i :: is, envC, envH, log, envC', hall, hsh, heval => by
    simp only [List.all_cons, Bool.and_eq_true] at hall; simp only [evalPureLeafInsts, Option.bind_eq_some_iff] at heval; rcases heval with ⟨envC1, hi, his⟩
    obtain ⟨envH1, h1, hsh1, hbel1⟩ := evalInst_rename_pure ft base envC envH log i hall.1 hsh envC1 hi
    obtain ⟨envH2, h2, hsh2, hbel2⟩ := evalInsts_rename_pure ft base is envC1 envH1 log envC' hall.2 hsh1 his
    exact ⟨envH2, by simp [List.map_cons, evalInsts, h1, h2], hsh2, fun r hr => (hbel1 r hr).trans (hbel2 r hr)⟩
theorem bindParams_sound (ft : FuncTable) (base : Reg) :
    ∀ (ps args : List Reg) (argVals : List Val) (envC envH : RegEnv) (log : EffectLog) (initC : RegEnv),
      (∀ a ∈ args, a < base) → EnvShiftedLe base envC envH → evalRegs envH args = some argVals → bindArgsAcc envC ps argVals = some initC →
      ∃ envH', evalInsts ft envH log (mkParamCopies base ps args) = some (envH', log) ∧ EnvShiftedLe base initC envH' ∧ EnvAgreeBelow base envH envH'
  | [], [], [], _, envH, _, _, _, hsh, _, hbind => by simp [bindArgsAcc] at hbind; subst hbind; exact ⟨envH, rfl, hsh, fun _ _ => rfl⟩
  | [], a :: as, _, _, envH, _, _, _, _, hregs, hbind => by simp only [evalRegs] at hregs; cases h1 : envH a <;> cases h2 : evalRegs envH as <;> simp [h1, h2] at hregs; subst hregs; simp [bindArgsAcc] at hbind
  | _ :: _, [], _, _, _, _, _, _, _, hregs, hbind => by simp [evalRegs] at hregs; subst hregs; simp [bindArgsAcc] at hbind
  | _ :: _, a :: as, [], _, envH, _, _, _, _, hregs, _ => by simp only [evalRegs] at hregs; cases h1 : envH a <;> cases h2 : evalRegs envH as <;> simp [h1, h2] at hregs
  | p :: ps, a :: as, v :: vs, envC, envH, log, initC, hlt, hsh, hregs, hbind => by
    simp only [evalRegs] at hregs; cases ha : envH a with | none => simp [ha] at hregs | some va =>
    cases has : evalRegs envH as with | none => simp [ha, has] at hregs | some vas =>
      simp only [ha, has, Option.some.injEq, List.cons.injEq] at hregs; rcases hregs with ⟨rfl, rfl⟩; simp only [bindArgsAcc] at hbind
      let envH1 := envSet envH (base + p) va
      have hstep : evalInst ft envH log (.copy (base + p) a) = some (envH1, log) := by simp [evalInst, ha, envH1]
      have hbel1 : EnvAgreeBelow base envH envH1 := envSet_preserve_below base envH p va
      have hlt_as : ∀ x ∈ as, x < base := fun x hx => hlt x (List.mem_cons_of_mem a hx)
      have hregs1 : evalRegs envH1 as = some vas := by rw [← evalRegs_agree_below hbel1 as hlt_as]; exact has
      obtain ⟨envH2, h2, hsh2, hbel2⟩ := bindParams_sound ft base ps as vas (envSet envC p va) envH1 log initC hlt_as (envSet_shifted_le base envC envH hsh p va) hregs1 hbind
      exact ⟨envH2, by simp [mkParamCopies, evalInsts, hstep, h2], hsh2, fun r hr => (hbel1 r hr).trans (hbel2 r hr)⟩
theorem inlineCall_sound (budget : InlineBudget) (ft : FuncTable) (bound base : Reg) (hbound : bound ≤ base)
    (dst : Reg) (fid : FuncId) (args : List Reg) (callee : Func) (hft : ft fid = some callee)
    (hcan : canInlineCallee budget callee args = true) (hargs_lt : ∀ a ∈ args, a < bound)
    (env1 env2 : RegEnv) (log : EffectLog) (hag : EnvAgreeBelow bound env1 env2) {env1' : RegEnv} {log' : EffectLog}
    (heval : evalInst ft env1 log (.callLeaf dst fid args) = some (env1', log')) :
    ∃ env2', evalInsts ft env2 log (inlineCallExpansion base dst callee args) = some (env2', log') ∧ EnvAgreeBelow bound env1' env2' := by
  simp only [evalInst, hft] at heval; cases hrg : evalRegs env1 args with | none => simp [hrg] at heval | some argVals =>
    simp only [hrg, Option.map_eq_some_iff] at heval; rcases heval with ⟨v, hbody, hpair⟩; cases hpair
    simp only [canInlineCallee, Bool.and_eq_true] at hcan; have hleaf : isPureLeafFunc callee = true := hcan.1.1
    simp only [evalPureLeafBody, hleaf, Bool.not_true, Bool.false_eq_true, ite_false] at hbody; simp only [isPureLeafFunc, Bool.and_eq_true] at hleaf
    cases hblks : callee.blocks with | nil => simp [hblks] at hbody | cons b rest =>
      cases rest with | cons _ _ => simp [hblks] at hbody | nil =>
        simp only [hblks, Bool.and_eq_true] at hleaf hbody; cases hterm : b.term with | jmp _ | br _ _ _ => simp [hterm] at hbody | ret retR =>
          simp only [hterm, Option.bind_eq_some_iff] at hbody; rcases hbody with ⟨initC, hbind, finC, hpe, hretC⟩
          have hrg2 : evalRegs env2 args = some argVals := by rw [← evalRegs_agree_below hag args hargs_lt]; exact hrg
          obtain ⟨eh1, he1, hsh1, hbel1⟩ := bindParams_sound ft base callee.params args argVals envEmpty env2 log initC (fun a ha => Nat.lt_of_lt_of_le (hargs_lt a ha) hbound) (fun _ _ h => by simp [envEmpty] at h) hrg2 hbind
          obtain ⟨eh2, he2, hsh2, hbel2⟩ := evalInsts_rename_pure ft base b.insts initC eh1 log finC hleaf.2.1.2 hsh1 hpe
          have hcopy : evalInst ft eh2 log (.copy dst (base + retR)) = some (envSet eh2 dst v, log) := by simp [evalInst, hsh2 retR v hretC]
          refine ⟨envSet eh2 dst v, by simp only [inlineCallExpansion, hblks, hterm, evalInsts_append, he1, he2, Option.bind_some, evalInsts, hcopy], ?_⟩
          intro r hr; by_cases hrd : r = dst
          · subst hrd; simp [envSet]
          · rw [envSet_ne env1 dst r v hrd, envSet_ne eh2 dst r v hrd]; exact (hag r hr).trans ((hbel1 r (Nat.lt_of_lt_of_le hr hbound)).trans (hbel2 r (Nat.lt_of_lt_of_le hr hbound)))
theorem inlineInstsAcc_budget_mono (budget : InlineBudget) (ft : FuncTable) (stride : Reg) :
    ∀ (insts : List Inst) (rem : Nat) (nextBase : Reg),
      (inlineInstsAcc budget ft stride rem nextBase insts).2.1 ≤ rem ∧ nextBase ≤ (inlineInstsAcc budget ft stride rem nextBase insts).2.2
  | [], _, _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | i :: is, rem, nextBase => by
    cases i with
    | callLeaf _ fid args =>
      cases rem with
      | zero => simpa [inlineInstsAcc] using inlineInstsAcc_budget_mono budget ft stride is 0 nextBase
      | succ rem' => cases hft : ft fid with
        | none => simpa [inlineInstsAcc, hft] using inlineInstsAcc_budget_mono budget ft stride is (rem' + 1) nextBase
        | some callee =>
          by_cases hcan : canInlineCallee budget callee args = true
          · simp only [inlineInstsAcc, hft, hcan, ite_true]; have ih := inlineInstsAcc_budget_mono budget ft stride is rem' (nextBase + stride); exact ⟨Nat.le_trans ih.1 (Nat.le_succ _), Nat.le_trans (Nat.le_add_right _ _) ih.2⟩
          · simpa [inlineInstsAcc, hft, hcan] using inlineInstsAcc_budget_mono budget ft stride is (rem' + 1) nextBase
    | _ => simpa [inlineInstsAcc] using inlineInstsAcc_budget_mono budget ft stride is rem nextBase
theorem inlineInstsAcc_sound (budget : InlineBudget) (ft : FuncTable) (bound stride : Reg) :
    ∀ (insts : List Inst) (rem : Nat) (nextBase : Reg) (env1 env2 : RegEnv) (log : EffectLog) {env1' : RegEnv} {log' : EffectLog},
      bound ≤ nextBase → (∀ i ∈ insts, InstBounded bound i) → EnvAgreeBelow bound env1 env2 →
      evalInsts ft env1 log insts = some (env1', log') →
      ∃ env2', evalInsts ft env2 log (inlineInstsAcc budget ft stride rem nextBase insts).1 = some (env2', log') ∧ EnvAgreeBelow bound env1' env2'
  | [], _, _, _, env2, _, _, _, _, _, hag, heval => by simp [evalInsts] at heval; rcases heval with ⟨rfl, rfl⟩; exact ⟨env2, rfl, hag⟩
  | i :: is, rem, nextBase, env1, env2, log, env1', log', hle, hbd, hag, heval => by
    simp only [evalInsts, Option.bind_eq_some_iff] at heval; rcases heval with ⟨⟨env1m, logm⟩, hi, hrest⟩
    have hbi := hbd i List.mem_cons_self; have hbis : ∀ x ∈ is, InstBounded bound x := fun x hx => hbd x (List.mem_cons_of_mem i hx)
    have hkeep : ∀ remNext, ∃ env2', evalInsts ft env2 log (i :: (inlineInstsAcc budget ft stride remNext nextBase is).1) = some (env2', log') ∧ EnvAgreeBelow bound env1' env2' := fun remNext => by
      obtain ⟨env2m, h2m, hagm⟩ := evalInst_agree_below ft hag log i hbi hi
      obtain ⟨env2', h2', hag'⟩ := inlineInstsAcc_sound budget ft bound stride is remNext nextBase env1m env2m logm hle hbis hagm hrest
      exact ⟨env2', by simp [evalInsts, h2m, h2'], hag'⟩
    cases i with
    | callLeaf dst fid args =>
      cases rem with
      | zero => simpa [inlineInstsAcc] using hkeep 0
      | succ rem' => cases hft : ft fid with
        | none => simpa [inlineInstsAcc, hft] using hkeep (rem' + 1)
        | some callee =>
          by_cases hcan : canInlineCallee budget callee args = true
          · simp only [inlineInstsAcc, hft, hcan, ite_true]
            obtain ⟨env2m, h2m, hagm⟩ := inlineCall_sound budget ft bound nextBase hle dst fid args callee hft hcan hbi.2 env1 env2 log hag hi
            obtain ⟨env2', h2', hag'⟩ := inlineInstsAcc_sound budget ft bound stride is rem' (nextBase + stride) env1m env2m logm (Nat.le_trans hle (Nat.le_add_right _ _)) hbis hagm hrest
            exact ⟨env2', by rw [evalInsts_append, h2m]; exact h2', hag'⟩
          · simpa [inlineInstsAcc, hft, hcan] using hkeep (rem' + 1)
    | _ => simpa [inlineInstsAcc] using hkeep rem
private theorem findBlock_inlineBlocksAcc (budget : InlineBudget) (ft : FuncTable) (stride : Reg) :
    ∀ (bs : List Block) (rem : Nat) (nextBase : Reg) (bid : BlockId) (b : Block), findBlock bs bid = some b →
      ∃ remB baseB, findBlock (inlineBlocksAcc budget ft stride rem nextBase bs).1 bid = some { b with insts := (inlineInstsAcc budget ft stride remB baseB b.insts).1 } ∧ nextBase ≤ baseB
  | [], _, _, _, _, h => by simp [findBlock] at h
  | b0 :: bs, rem, nextBase, bid, b, h => by
    simp only [findBlock, List.find?_cons] at h; simp only [inlineBlocksAcc, findBlock, List.find?_cons]
    by_cases heq : (b0.id == bid) = true
    · simp only [heq] at h ⊢; cases h; exact ⟨rem, nextBase, rfl, Nat.le_refl _⟩
    · simp only [heq] at h ⊢; have hm1 := (inlineInstsAcc_budget_mono budget ft stride b0.insts rem nextBase).2
      obtain ⟨remB, baseB, hfb, hle1⟩ := findBlock_inlineBlocksAcc budget ft stride bs (inlineInstsAcc budget ft stride rem nextBase b0.insts).2.1 (inlineInstsAcc budget ft stride rem nextBase b0.insts).2.2 bid b h
      exact ⟨remB, baseB, hfb, Nat.le_trans hm1 hle1⟩
private theorem evalInsts_agree_below_list (ft : FuncTable) {bound : Reg} :
    ∀ (is : List Inst) (e1 e2 : RegEnv) (log : EffectLog) {e1' : RegEnv} {log' : EffectLog},
      (∀ i ∈ is, InstBounded bound i) → EnvAgreeBelow bound e1 e2 → evalInsts ft e1 log is = some (e1', log') →
      ∃ e2', evalInsts ft e2 log is = some (e2', log') ∧ EnvAgreeBelow bound e1' e2'
  | [], _, e2, _, _, _, _, hag, h => by simp [evalInsts] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨e2, rfl, hag⟩
  | i :: is, e1, e2, log, e1', log', hbd, hag, h => by
    simp only [evalInsts, Option.bind_eq_some_iff] at h; rcases h with ⟨⟨e1m, logm⟩, hi, hrest⟩
    obtain ⟨e2m, h2m, hagm⟩ := evalInst_agree_below ft hag log i (hbd i List.mem_cons_self) hi
    obtain ⟨e2', h2', hag'⟩ := evalInsts_agree_below_list ft is e1m e2m logm (fun x hx => hbd x (List.mem_cons_of_mem i hx)) hagm hrest
    exact ⟨e2', by simp [evalInsts, h2m, h2'], hag'⟩
theorem inlineFunc_cfg_sound (budget : InlineBudget) (ft : FuncTable) (bound stride : Reg) (fn : Func) (hbd : FuncBounded bound fn) :
    ∀ (fuel : Nat) (bid : BlockId) (env1 env2 : RegEnv) (log : EffectLog) (res : Val × EffectLog),
      EnvAgreeBelow bound env1 env2 → evalCFG ft fn fuel bid env1 log = some res →
      evalCFG ft (inlineFunc budget ft bound stride fn) fuel bid env2 log = some res := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ h; simp [evalCFG] at h
  | succ fuel ih =>
    intro bid env1 env2 log res hag heval
    have hstep : ∀ (blk : Block) (insts' : List Inst),
        findBlock fn.blocks bid = some blk → findBlock (inlineFunc budget ft bound stride fn).blocks bid = some { blk with insts := insts' } →
        (∀ e1' log', evalInsts ft env1 log blk.insts = some (e1', log') → ∃ e2', evalInsts ft env2 log insts' = some (e2', log') ∧ EnvAgreeBelow bound e1' e2') →
        evalCFG ft (inlineFunc budget ft bound stride fn) (fuel + 1) bid env2 log = some res := by
      intro blk insts' hfb hfb' hins; simp only [evalCFG, hfb] at heval; simp only [evalCFG, hfb']
      have hbb := hbd blk (List.mem_of_find?_eq_some hfb)
      cases hei : evalInsts ft env1 log blk.insts with | none => simp [hei] at heval | some p =>
        rcases p with ⟨e1', log'⟩; simp only [hei] at heval; obtain ⟨e2', h2', hag'⟩ := hins e1' log' hei; simp only [h2']
        cases hterm : blk.term with
        | ret r => simp only [hterm] at heval ⊢; rw [← hag' r (hbb.2 r (by simp [hterm, Term.uses]))]; exact heval
        | jmp tgt => simp only [hterm] at heval ⊢; exact ih tgt e1' e2' log' res hag' heval
        | br c tT fT =>
          simp only [hterm] at heval ⊢; rw [← hag' c (hbb.2 c (by simp [hterm, Term.uses]))]
          cases hvc : e1' c with | none => simp [hvc] at heval | some vc => cases vc with | structV _ | arrV _ => simp [hvc] at heval | int n =>
            simp only [hvc] at heval ⊢; exact ih (if n == 0 then fT else tT) e1' e2' log' res hag' heval
    cases hfb : findBlock fn.blocks bid with
    | none => simp [evalCFG, hfb] at heval
    | some blk =>
      have hbb := hbd blk (List.mem_of_find?_eq_some hfb)
      by_cases hcs : fn.isCryptosafe = true
      · exact hstep blk blk.insts hfb (by rw [inlineFunc_cryptosafe_unchanged _ _ _ _ _ hcs]; exact hfb) (fun _ _ hi => evalInsts_agree_below_list ft blk.insts env1 env2 log hbb.1 hag hi)
      · have hcsf : fn.isCryptosafe = false := Bool.eq_false_iff.mpr hcs
        obtain ⟨remB, baseB, hfb', hleB⟩ := findBlock_inlineBlocksAcc budget ft stride fn.blocks budget.maxInlineSites bound bid blk hfb
        exact hstep blk _ hfb (by simp [inlineFunc, hcsf, hfb']) (fun _ _ hi => inlineInstsAcc_sound budget ft bound stride blk.insts remB baseB env1 env2 log hleB hbb.1 hag hi)
theorem inlineBlocksAcc_budget_bounded (budget : InlineBudget) (ft : FuncTable) (stride : Reg) :
    ∀ (bs : List Block) (rem : Nat) (nextBase : Reg), (inlineBlocksAcc budget ft stride rem nextBase bs).2.1 ≤ rem
  | [], rem, _ => Nat.le_refl rem
  | b :: bs, rem, nextBase => Nat.le_trans (inlineBlocksAcc_budget_bounded budget ft stride bs _ _) (inlineInstsAcc_budget_mono budget ft stride b.insts rem nextBase).1

/-! ## 4. Commutative GVN & Immutable Store-to-Load Forwarding -/
def canonKey : ExprKey → ExprKey
  | .kBinOp op l r => if op.isComm && decide (r < l) then .kBinOp op r l else .kBinOp op l r | k => k
theorem canonKey_sound (env : RegEnv) (k : ExprKey) : evalKey env (canonKey k) = evalKey env k := by
  cases k with
  | kBinOp op l r =>
    simp only [canonKey]; by_cases h : (op.isComm && decide (r < l)) = true
    · simp only [h, ite_true, evalKey]; have hcomm : op.isComm = true := (Bool.and_eq_true _ _).mp h |>.1
      cases env l <;> cases env r <;> simp [evalBinOp_comm op hcomm]
    · simp [h]
  | _ => rfl
abbrev GvnTable := List (ExprKey × Reg)
abbrev ConstTable := List (Reg × Int)
def gvnLookup (k : ExprKey) : GvnTable → Option Reg | [] => none | (k', r) :: rest => if k == k' then some r else gvnLookup k rest
def constLookup (r : Reg) : ConstTable → Option Int | [] => none | (r', n) :: rest => if r == r' then some n else constLookup r rest
inductive FwdFact where
  | mkStruct (dst : Reg) (fields : List Reg) | storeField (dst base : Reg) (idx : FieldId) (val : Reg)
  | mkArr (dst : Reg) (elems : List Reg) | storeElem (dst base idxReg val : Reg)
  deriving DecidableEq, Repr
def FwdFact.regs : FwdFact → List Reg | .mkStruct d fs | .mkArr d fs => d :: fs | .storeField d b _ v => [d, b, v] | .storeElem d b i v => [d, b, i, v]
abbrev FwdTable := List FwdFact
def GvnValid (env : RegEnv) (gvn : GvnTable) : Prop := ∀ k rep, (k, rep) ∈ gvn → ∃ v, evalKey env k = some v ∧ env rep = some v
def ConstValid (env : RegEnv) (ct : ConstTable) : Prop := ∀ r n, (r, n) ∈ ct → env r = some (.int n)
def FwdFactValid (env : RegEnv) : FwdFact → Prop
  | .mkStruct d fs => ∃ ns, evalInts env fs = some ns ∧ env d = some (.structV ns)
  | .storeField d b idx vr => ∃ fs fs' n, env b = some (.structV fs) ∧ env vr = some (.int n) ∧ listSet? fs idx n = some fs' ∧ env d = some (.structV fs')
  | .mkArr d es => ∃ ns, evalInts env es = some ns ∧ env d = some (.arrV ns)
  | .storeElem d b ir vr => ∃ es es' i n, env b = some (.arrV es) ∧ env ir = some (.int i) ∧ 0 ≤ i ∧ env vr = some (.int n) ∧ listSet? es i.toNat n = some es' ∧ env d = some (.arrV es')
def FwdValid (env : RegEnv) (ftab : FwdTable) : Prop := ∀ f ∈ ftab, FwdFactValid env f
def GvnFreshFor (dst : Reg) (gvn : GvnTable) : Prop := ∀ k rep, (k, rep) ∈ gvn → dst ∉ k.regs ∧ dst ≠ rep
def ConstFreshFor (dst : Reg) (ct : ConstTable) : Prop := ∀ r n, (r, n) ∈ ct → dst ≠ r
def FwdFreshFor (dst : Reg) (ftab : FwdTable) : Prop := ∀ f ∈ ftab, dst ∉ f.regs
theorem gvnLookup_sound (env : RegEnv) (gvn : GvnTable) (hv : GvnValid env gvn) (k : ExprKey) (rep : Reg) (hl : gvnLookup k gvn = some rep) :
    ∃ v, evalKey env k = some v ∧ env rep = some v := by
  induction gvn with
  | nil => simp [gvnLookup] at hl
  | cons entry rest ih =>
    rcases entry with ⟨k', r'⟩; simp only [gvnLookup] at hl; by_cases h : (k == k') = true
    · simp only [h, ite_true, Option.some.injEq] at hl; have hk := eq_of_beq h; subst hk; subst hl; exact hv k r' List.mem_cons_self
    · simp only [h] at hl; exact ih (fun a b hm => hv a b (List.mem_cons_of_mem _ hm)) hl
theorem constLookup_sound (env : RegEnv) (ct : ConstTable) (hv : ConstValid env ct) (r : Reg) (n : Int) (hl : constLookup r ct = some n) :
    env r = some (.int n) := by
  induction ct with
  | nil => simp [constLookup] at hl
  | cons entry rest ih =>
    rcases entry with ⟨r', n'⟩; simp only [constLookup] at hl; by_cases h : (r == r') = true
    · simp only [h, ite_true, Option.some.injEq] at hl; have hr := eq_of_beq h; subst hr; subst hl; exact hv r n' List.mem_cons_self
    · simp only [h] at hl; exact ih (fun a b hm => hv a b (List.mem_cons_of_mem _ hm)) hl
theorem gvnValid_extend (env : RegEnv) (gvn : GvnTable) (dst : Reg) (v : Val) (hv : GvnValid env gvn) (hfr : GvnFreshFor dst gvn) :
    GvnValid (envSet env dst v) gvn := by
  intro k rep hm; obtain ⟨w, hwk, hwr⟩ := hv k rep hm; obtain ⟨hfk, hfrp⟩ := hfr k rep hm
  exact ⟨w, by rw [evalKey_congr k (fun r hr => envSet_ne env dst r v (fun h => hfk (h ▸ hr)))]; exact hwk, by rw [envSet_ne env dst rep v (Ne.symm hfrp)]; exact hwr⟩
theorem constValid_extend (env : RegEnv) (ct : ConstTable) (dst : Reg) (v : Val) (hv : ConstValid env ct) (hfr : ConstFreshFor dst ct) :
    ConstValid (envSet env dst v) ct := fun r n hm => by rw [envSet_ne env dst r v (Ne.symm (hfr r n hm))]; exact hv r n hm
theorem fwdValid_extend (env : RegEnv) (ftab : FwdTable) (dst : Reg) (v : Val) (hv : FwdValid env ftab) (hfr : FwdFreshFor dst ftab) :
    FwdValid (envSet env dst v) ftab := by
  intro f hm; have hff := hv f hm; have hnot := hfr f hm
  cases f with
  | mkStruct d fs | mkArr d fs =>
    rcases hff with ⟨ns, hns, hed⟩
    exact ⟨ns, by rw [evalInts_congr fs (fun r hr => envSet_ne env dst r v (fun h => hnot (by simp [FwdFact.regs, h ▸ hr])))]; exact hns, by rw [envSet_ne env dst d v (fun h => hnot (by simp [FwdFact.regs, h]))]; exact hed⟩
  | storeField d b idx vr =>
    rcases hff with ⟨fs, fs', n, heb, hev, hset, hed⟩
    exact ⟨fs, fs', n, by rw [envSet_ne env dst b v (fun h => hnot (by simp [FwdFact.regs, h]))]; exact heb, by rw [envSet_ne env dst vr v (fun h => hnot (by simp [FwdFact.regs, h]))]; exact hev, hset, by rw [envSet_ne env dst d v (fun h => hnot (by simp [FwdFact.regs, h]))]; exact hed⟩
  | storeElem d b ir vr =>
    rcases hff with ⟨es, es', i, n, heb, hei, hnn, hev, hset, hed⟩
    exact ⟨es, es', i, n, by rw [envSet_ne env dst b v (fun h => hnot (by simp [FwdFact.regs, h]))]; exact heb, by rw [envSet_ne env dst ir v (fun h => hnot (by simp [FwdFact.regs, h]))]; exact hei, hnn, by rw [envSet_ne env dst vr v (fun h => hnot (by simp [FwdFact.regs, h]))]; exact hev, hset, by rw [envSet_ne env dst d v (fun h => hnot (by simp [FwdFact.regs, h]))]; exact hed⟩
def fwdLoadField (base : Reg) (idx : FieldId) : FwdTable → Option Reg
  | [] => none | .mkStruct d fs :: rest => if d == base then fs[idx]? else fwdLoadField base idx rest
  | .storeField d b i v :: rest => if d == base then (if i == idx then some v else fwdLoadField b idx rest) else fwdLoadField base idx rest
  | _ :: rest => fwdLoadField base idx rest
def fwdLoadElem (ct : ConstTable) (base idxReg : Reg) : FwdTable → Option Reg
  | [] => none
  | .mkArr d es :: rest => if d == base then match constLookup idxReg ct with | some i => if 0 ≤ i then es[i.toNat]? else none | none => none else fwdLoadElem ct base idxReg rest
  | .storeElem d b ir v :: rest =>
    if d == base then
      if ir == idxReg then some v
      else match constLookup ir ct, constLookup idxReg ct with | some c1, some c2 => if c1 == c2 then some v else fwdLoadElem ct b idxReg rest | _, _ => none
    else fwdLoadElem ct base idxReg rest
  | _ :: rest => fwdLoadElem ct base idxReg rest
theorem fwdLoadField_sound (env : RegEnv) :
    ∀ (ftab : FwdTable) (base : Reg) (idx : FieldId) (src : Reg),
      FwdValid env ftab → fwdLoadField base idx ftab = some src →
      ∃ fs n, env base = some (.structV fs) ∧ listGet? fs idx = some n ∧ env src = some (.int n)
  | [], _, _, _, _, h => by simp [fwdLoadField] at h
  | .mkStruct d fs :: rest, base, idx, src, hv, h => by
    simp only [fwdLoadField] at h; by_cases hdb : (d == base) = true
    · simp only [hdb, ite_true] at h; have heq := eq_of_beq hdb; subst heq; rcases hv _ List.mem_cons_self with ⟨ns, hns, hed⟩
      obtain ⟨n, hget, hsrc⟩ := evalInts_get? env fs ns idx hns src h; exact ⟨ns, n, hed, hget, hsrc⟩
    · simp only [hdb] at h; exact fwdLoadField_sound env rest base idx src (fun f hm => hv f (List.mem_cons_of_mem _ hm)) h
  | .storeField d b i v :: rest, base, idx, src, hv, h => by
    simp only [fwdLoadField] at h; by_cases hdb : (d == base) = true
    · simp only [hdb, ite_true] at h; have heq := eq_of_beq hdb; subst heq; rcases hv _ List.mem_cons_self with ⟨fs, fs', n, heb, hev, hset, hed⟩
      by_cases hii : (i == idx) = true
      · simp only [hii, ite_true, Option.some.injEq] at h; have hieq := eq_of_beq hii; subst hieq; subst h; exact ⟨fs', n, hed, listGet?_listSet?_same fs i n fs' hset, hev⟩
      · simp only [hii] at h; have hne : idx ≠ i := fun h1 => hii (by subst h1; simp)
        obtain ⟨fs0, n0, heb0, hget0, hsrc0⟩ := fwdLoadField_sound env rest b idx src (fun f hm => hv f (List.mem_cons_of_mem _ hm)) h
        rw [heb] at heb0; cases heb0; exact ⟨fs', n0, hed, (listGet?_listSet?_ne fs i idx n fs' hset hne).trans hget0, hsrc0⟩
    · simp only [hdb] at h; exact fwdLoadField_sound env rest base idx src (fun f hm => hv f (List.mem_cons_of_mem _ hm)) h
  | .mkArr _ _ :: rest, base, idx, src, hv, h | .storeElem _ _ _ _ :: rest, base, idx, src, hv, h => fwdLoadField_sound env rest base idx src (fun f hm => hv f (List.mem_cons_of_mem _ hm)) h
theorem fwdLoadElem_sound (env : RegEnv) (ct : ConstTable) (hct : ConstValid env ct) :
    ∀ (ftab : FwdTable) (base idxReg src : Reg),
      FwdValid env ftab → fwdLoadElem ct base idxReg ftab = some src →
      ∃ es i n, env base = some (.arrV es) ∧ env idxReg = some (.int i) ∧ 0 ≤ i ∧ listGet? es i.toNat = some n ∧ env src = some (.int n)
  | [], _, _, _, _, h => by simp [fwdLoadElem] at h
  | .mkArr d es :: rest, base, idxReg, src, hv, h => by
    simp only [fwdLoadElem] at h; by_cases hdb : (d == base) = true
    · simp only [hdb, ite_true] at h; have heq := eq_of_beq hdb; subst heq
      cases hc : constLookup idxReg ct with | none => simp [hc] at h | some ci =>
        simp only [hc] at h; by_cases hnn : 0 ≤ ci
        · simp only [hnn, ite_true] at h; rcases hv _ List.mem_cons_self with ⟨ns, hns, hed⟩
          obtain ⟨n, hget, hsrc⟩ := evalInts_get? env es ns ci.toNat hns src h; exact ⟨ns, ci, n, hed, constLookup_sound env ct hct idxReg ci hc, hnn, hget, hsrc⟩
        · simp [hnn] at h
    · simp only [hdb] at h; exact fwdLoadElem_sound env ct hct rest base idxReg src (fun f hm => hv f (List.mem_cons_of_mem _ hm)) h
  | .storeElem d b ir v :: rest, base, idxReg, src, hv, h => by
    simp only [fwdLoadElem] at h; by_cases hdb : (d == base) = true
    · simp only [hdb, ite_true] at h; have heq := eq_of_beq hdb; subst heq; rcases hv _ List.mem_cons_self with ⟨es, es', i, n, heb, hei, hnn, hev, hset, hed⟩
      by_cases hir : (ir == idxReg) = true
      · simp only [hir, ite_true, Option.some.injEq] at h; have hieq := eq_of_beq hir; subst hieq; subst h; exact ⟨es', i, n, hed, hei, hnn, listGet?_listSet?_same es i.toNat n es' hset, hev⟩
      · have hhir : (ir == idxReg) = false := Bool.eq_false_iff.mpr hir; simp only [hhir, Bool.false_eq_true, ite_false] at h
        cases hc1 : constLookup ir ct with | none => simp [hc1] at h | some c1 =>
        cases hc2 : constLookup idxReg ct with | none => simp [hc1, hc2] at h | some c2 =>
          simp only [hc1, hc2] at h; have h1 := constLookup_sound env ct hct ir c1 hc1; have h2 := constLookup_sound env ct hct idxReg c2 hc2; rw [hei] at h1; cases h1
          by_cases hceq : (i == c2) = true
          · simp only [hceq, ite_true, Option.some.injEq] at h; have hc12 := eq_of_beq hceq; subst hc12; subst h; exact ⟨es', i, n, hed, h2, hnn, listGet?_listSet?_same es i.toNat n es' hset, hev⟩
          · have hhceq : (i == c2) = false := Bool.eq_false_iff.mpr hceq; simp only [hhceq, Bool.false_eq_true, ite_false] at h
            obtain ⟨es0, i0, n0, heb0, hi0, hnn0, hget0, hsrc0⟩ := fwdLoadElem_sound env ct hct rest b idxReg src (fun f hm => hv f (List.mem_cons_of_mem _ hm)) h
            rw [heb] at heb0; cases heb0; rw [h2] at hi0; cases hi0
            have hne_int : c2 ≠ i := fun h1 => hceq (by subst h1; simp); have hne_nat : c2.toNat ≠ i.toNat := by omega
            exact ⟨es', c2, n0, hed, h2, hnn0, (listGet?_listSet?_ne es i.toNat c2.toNat n es' hset hne_nat).trans hget0, hsrc0⟩
    · simp only [hdb] at h; exact fwdLoadElem_sound env ct hct rest base idxReg src (fun f hm => hv f (List.mem_cons_of_mem _ hm)) h
  | .mkStruct _ _ :: rest, base, idxReg, src, hv, h | .storeField _ _ _ _ :: rest, base, idxReg, src, hv, h => fwdLoadElem_sound env ct hct rest base idxReg src (fun f hm => hv f (List.mem_cons_of_mem _ hm)) h

/-! ## 5. Dominator-Order Block & CFG Pass Soundness -/
structure OptState where
  gvn : GvnTable
  fwd : FwdTable
  consts : ConstTable
  deriving DecidableEq, Repr
def OptState.empty : OptState := ⟨[], [], []⟩
def OptStateValid (env : RegEnv) (st : OptState) : Prop := GvnValid env st.gvn ∧ FwdValid env st.fwd ∧ ConstValid env st.consts
def OptStateFreshFor (dst : Reg) (st : OptState) : Prop := GvnFreshFor dst st.gvn ∧ FwdFreshFor dst st.fwd ∧ ConstFreshFor dst st.consts
def recordFwd (dst : Reg) (k : ExprKey) (fwd : FwdTable) : FwdTable :=
  match k with
  | .kMkStruct fs => .mkStruct dst fs :: fwd | .kStoreField b i v => .storeField dst b i v :: fwd
  | .kMkArr es => .mkArr dst es :: fwd | .kStoreElem b i v => .storeElem dst b i v :: fwd | _ => fwd
def recordConst (dst : Reg) (k : ExprKey) (ct : ConstTable) : ConstTable :=
  match k with | .kConst n => (dst, n) :: ct | _ => ct
def recordKey (st : OptState) (dst : Reg) (k : ExprKey) : OptState :=
  ⟨(canonKey k, dst) :: st.gvn, recordFwd dst k st.fwd, recordConst dst k st.consts⟩
def optGvnOrRecord (st : OptState) (dst : Reg) (k : ExprKey) : Inst × OptState :=
  match gvnLookup (canonKey k) st.gvn with | some rep => (.copy dst rep, st) | none => (.pure dst k, recordKey st dst k)
def optPure (st : OptState) (dst : Reg) (k : ExprKey) : Inst × OptState :=
  match k with
  | .kLoadField b idx => match fwdLoadField b idx st.fwd with | some src => (.copy dst src, st) | none => optGvnOrRecord st dst k
  | .kLoadElem b ir => match fwdLoadElem st.consts b ir st.fwd with | some src => (.copy dst src, st) | none => optGvnOrRecord st dst k
  | _ => optGvnOrRecord st dst k
def optInst (st : OptState) : Inst → Inst × OptState | .pure d k => optPure st d k | inst => (inst, st)
def optInsts (st : OptState) : List Inst → List Inst × OptState
  | [] => ([], st) | i :: is => let (i', st1) := optInst st i; let (is', st2) := optInsts st1 is; (i' :: is', st2)
def InstSelfFresh (inst : Inst) : Prop := inst.dst ∉ inst.uses
private theorem recordKey_valid (env : RegEnv) (st : OptState) (dst : Reg) (k : ExprKey) (v : Val)
    (hval : OptStateValid env st) (hfr : OptStateFreshFor dst st) (hself : dst ∉ k.regs) (hvk : evalKey env k = some v) :
    OptStateValid (envSet env dst v) (recordKey st dst k) := by
  have hgvn0 := gvnValid_extend env st.gvn dst v hval.1 hfr.1
  have hfwd0 := fwdValid_extend env st.fwd dst v hval.2.1 hfr.2.1
  have hct0 := constValid_extend env st.consts dst v hval.2.2 hfr.2.2
  have hck_regs : dst ∉ (canonKey k).regs := by
    cases k with
    | kBinOp op l r =>
      simp only [canonKey]; split
      · intro hm; simp [ExprKey.regs] at hm; rcases hm with rfl | rfl <;> exact hself (by simp [ExprKey.regs])
      · exact hself
    | _ => exact hself
  refine ⟨?_, ?_, ?_⟩
  · intro k0 r0 hm; simp only [recordKey, List.mem_cons] at hm; rcases hm with h1 | h2
    · cases h1; exact ⟨v, by rw [evalKey_congr (canonKey k) (fun r hr => envSet_ne env dst r v (fun h => hck_regs (h ▸ hr))), canonKey_sound env k]; exact hvk, envSet_self env dst v⟩
    · exact hgvn0 k0 r0 h2
  · cases k with
    | kMkStruct fs =>
      simp only [ExprKey.regs] at hself; simp only [evalKey, Option.map_eq_some_iff] at hvk; rcases hvk with ⟨ns, hns, rfl⟩
      intro f hm; simp only [recordKey, recordFwd, List.mem_cons] at hm; rcases hm with rfl | h2
      · exact ⟨ns, by rw [evalInts_congr fs (fun r hr => envSet_ne env dst r _ (fun h => hself (h ▸ hr)))]; exact hns, envSet_self _ _ _⟩
      · exact hfwd0 f h2
    | kStoreField b idx vr =>
      simp only [evalKey] at hvk; cases hb : env b with | none => simp [hb] at hvk | some vb =>
        cases vb <;> simp [hb] at hvk
        cases hv : env vr with | none => simp [hv] at hvk | some vv =>
          cases vv <;> simp [hv] at hvk; rcases hvk with ⟨fs', hset, rfl⟩
          intro f hm; simp only [recordKey, recordFwd, List.mem_cons] at hm; rcases hm with rfl | h2
          · exact ⟨_, fs', _, by rw [envSet_ne env dst b _ (fun h => hself (by simp [ExprKey.regs, h]))]; exact hb, by rw [envSet_ne env dst vr _ (fun h => hself (by simp [ExprKey.regs, h]))]; exact hv, hset, envSet_self _ _ _⟩
          · exact hfwd0 f h2
    | kMkArr es =>
      simp only [ExprKey.regs] at hself; simp only [evalKey, Option.map_eq_some_iff] at hvk; rcases hvk with ⟨ns, hns, rfl⟩
      intro f hm; simp only [recordKey, recordFwd, List.mem_cons] at hm; rcases hm with rfl | h2
      · exact ⟨ns, by rw [evalInts_congr es (fun r hr => envSet_ne env dst r _ (fun h => hself (h ▸ hr)))]; exact hns, envSet_self _ _ _⟩
      · exact hfwd0 f h2
    | kStoreElem b ir vr =>
      simp only [evalKey] at hvk; cases hb : env b with | none => simp [hb] at hvk | some vb =>
        cases vb <;> simp [hb] at hvk
        cases hi : env ir with | none => simp [hi] at hvk | some vi =>
          cases vi <;> simp [hi] at hvk
          cases hv : env vr with | none => simp [hv] at hvk | some vv =>
            cases vv <;> simp [hv] at hvk; rcases hvk with ⟨hnn, es', hset, rfl⟩
            intro f hm; simp only [recordKey, recordFwd, List.mem_cons] at hm; rcases hm with rfl | h2
            · exact ⟨_, es', _, _, by rw [envSet_ne env dst b _ (fun h => hself (by simp [ExprKey.regs, h]))]; exact hb, by rw [envSet_ne env dst ir _ (fun h => hself (by simp [ExprKey.regs, h]))]; exact hi, hnn, by rw [envSet_ne env dst vr _ (fun h => hself (by simp [ExprKey.regs, h]))]; exact hv, hset, envSet_self _ _ _⟩
            · exact hfwd0 f h2
    | _ => exact hfwd0
  · cases k with
    | kConst n =>
      simp only [evalKey, Option.some.injEq] at hvk; subst hvk
      intro r m hm; simp only [recordKey, recordConst, List.mem_cons] at hm; rcases hm with h1 | h2
      · cases h1; exact envSet_self _ _ _
      · exact hct0 r m h2
    | _ => exact hct0
theorem optInst_sound (ft : FuncTable) (env : RegEnv) (log : EffectLog) (st : OptState)
    (inst : Inst) (hval : OptStateValid env st) (hfr : OptStateFreshFor inst.dst st) (hself : InstSelfFresh inst)
    {env' : RegEnv} {log' : EffectLog} (heval : evalInst ft env log inst = some (env', log')) :
    evalInst ft env log (optInst st inst).1 = some (env', log') ∧ OptStateValid env' (optInst st inst).2 := by
  have hext : ∀ v, OptStateValid (envSet env inst.dst v) st := fun v =>
    ⟨gvnValid_extend env st.gvn inst.dst v hval.1 hfr.1, fwdValid_extend env st.fwd inst.dst v hval.2.1 hfr.2.1, constValid_extend env st.consts inst.dst v hval.2.2 hfr.2.2⟩
  cases inst with
  | pure d k =>
    simp only [evalInst, Option.map_eq_some_iff] at heval; rcases heval with ⟨v, hvk, hpair⟩; cases hpair
    have hgvn_branch : evalInst ft env log (optGvnOrRecord st d k).1 = some (envSet env d v, log) ∧ OptStateValid (envSet env d v) (optGvnOrRecord st d k).2 := by
      simp only [optGvnOrRecord]; cases hlu : gvnLookup (canonKey k) st.gvn with
      | some rep => obtain ⟨v0, hv0, hrep⟩ := gvnLookup_sound env st.gvn hval.1 (canonKey k) rep hlu; rw [canonKey_sound env k, hvk] at hv0; cases hv0; exact ⟨by simp [evalInst, hrep], hext v⟩
      | none => exact ⟨by simp [evalInst, hvk], recordKey_valid env st d k v hval hfr hself hvk⟩
    cases k with
    | kLoadField b idx =>
      simp only [optInst, optPure]; cases hf : fwdLoadField b idx st.fwd with
      | some src => obtain ⟨fs, n, heb, hget, hsrc⟩ := fwdLoadField_sound env st.fwd b idx src hval.2.1 hf; simp only [evalKey, heb, hget, Option.map_some, Option.some.injEq] at hvk; subst hvk; exact ⟨by simp [evalInst, hsrc], hext (.int n)⟩
      | none => exact hgvn_branch
    | kLoadElem b ir =>
      simp only [optInst, optPure]; cases hf : fwdLoadElem st.consts b ir st.fwd with
      | some src => obtain ⟨es, i, n, heb, hei, hnn, hget, hsrc⟩ := fwdLoadElem_sound env st.consts hval.2.2 st.fwd b ir src hval.2.1 hf; simp only [evalKey, heb, hei, hnn, ite_true, hget, Option.map_some, Option.some.injEq] at hvk; subst hvk; exact ⟨by simp [evalInst, hsrc], hext (.int n)⟩
      | none => exact hgvn_branch
    | _ => simp only [optInst, optPure]; exact hgvn_branch
  | copy d s => have hcpy := heval; simp only [evalInst, Option.map_eq_some_iff] at heval; rcases heval with ⟨v, _, hpair⟩; cases hpair; exact ⟨hcpy, hext v⟩
  | callLeaf d fid args => have hcpy := heval; simp only [evalInst] at heval; cases hft : ft fid <;> cases hrg : evalRegs env args <;> simp [hft, hrg] at heval; rcases heval with ⟨v, _, rfl, rfl⟩; exact ⟨hcpy, hext v⟩
  | impureCall d fid args => have hcpy := heval; simp only [evalInst, Option.map_eq_some_iff] at heval; rcases heval with ⟨_, _, hpair⟩; cases hpair; exact ⟨hcpy, hext _⟩
def InstsFreshFor : OptState → List Inst → Prop | _, [] => True | st, i :: is => OptStateFreshFor i.dst st ∧ InstSelfFresh i ∧ InstsFreshFor (optInst st i).2 is
theorem optInsts_sound (ft : FuncTable) :
    ∀ (insts : List Inst) (st : OptState) (env : RegEnv) (log : EffectLog) {env' : RegEnv} {log' : EffectLog},
      OptStateValid env st → InstsFreshFor st insts → evalInsts ft env log insts = some (env', log') →
      evalInsts ft env log (optInsts st insts).1 = some (env', log') ∧ OptStateValid env' (optInsts st insts).2
  | [], st, _, _, _, _, hval, _, heval => by simp [evalInsts] at heval; rcases heval with ⟨rfl, rfl⟩; exact ⟨rfl, hval⟩
  | i :: is, st, env, log, env', log', hval, hfr, heval => by
    simp only [evalInsts, Option.bind_eq_some_iff] at heval; rcases heval with ⟨⟨env1, log1⟩, hi, hrest⟩
    obtain ⟨hi', hval1⟩ := optInst_sound ft env log st i hval hfr.1 hfr.2.1 hi
    obtain ⟨his', hval2⟩ := optInsts_sound ft is (optInst st i).2 env1 log1 hval1 hfr.2.2 hrest
    exact ⟨by simp [optInsts, evalInsts, hi', his'], hval2⟩
inductive DomTree where | node (bid : BlockId) (children : List DomTree)
def domTreeEntryStates (bs : List Block) (st : OptState) : DomTree → List (BlockId × OptState)
  | .node bid children => let stOut := match findBlock bs bid with | some blk => (optInsts st blk.insts).2 | none => st; (bid, st) :: children.flatMap (domTreeEntryStates bs stOut)
theorem domTreeEntryStates_sibling_isolated (bs : List Block) (st : OptState) (bid : BlockId) (c1 c2 : DomTree) :
    let stOut := match findBlock bs bid with | some blk => (optInsts st blk.insts).2 | none => st
    domTreeEntryStates bs st (.node bid [c1, c2]) = (bid, st) :: (domTreeEntryStates bs stOut c1 ++ domTreeEntryStates bs stOut c2) := by simp [domTreeEntryStates]
def optFuncWithStates (fn : Func) (stMap : BlockId → OptState) : Func :=
  if fn.isCryptosafe then fn else { fn with blocks := fn.blocks.map (fun b => { b with insts := (optInsts (stMap b.id) b.insts).1 }) }
theorem optFuncWithStates_cryptosafe_unchanged (fn : Func) (stMap : BlockId → OptState) (hc : fn.isCryptosafe = true) :
    optFuncWithStates fn stMap = fn := by simp [optFuncWithStates, hc]
def DomStateConsistent (ft : FuncTable) (fn : Func) (stMap : BlockId → OptState) : Prop :=
  (∀ b ∈ fn.blocks, InstsFreshFor (stMap b.id) b.insts) ∧
  (∀ b ∈ fn.blocks, ∀ env log env' log', OptStateValid env (stMap b.id) → evalInsts ft env log b.insts = some (env', log') →
    match b.term with | .ret _ => True | .jmp tgt => OptStateValid env' (stMap tgt) | .br _ tTgt fTgt => OptStateValid env' (stMap tTgt) ∧ OptStateValid env' (stMap fTgt))
private theorem findBlock_map_insts (stMap : BlockId → OptState) :
    ∀ (bs : List Block) (bid : BlockId) (b : Block), findBlock bs bid = some b →
      findBlock (bs.map (fun blk => { blk with insts := (optInsts (stMap blk.id) blk.insts).1 })) bid = some { b with insts := (optInsts (stMap b.id) b.insts).1 }
  | [], _, _, h => by simp [findBlock] at h
  | b0 :: bs, bid, b, h => by
    simp only [findBlock, List.find?_cons] at h; simp only [List.map_cons, findBlock, List.find?_cons]
    by_cases heq : (b0.id == bid) = true
    · simp only [heq] at h ⊢; cases h; rfl
    · simp only [heq] at h ⊢; exact findBlock_map_insts stMap bs bid b h
theorem optCfgDomOrder_sound (ft : FuncTable) (fn : Func) (stMap : BlockId → OptState) (hcons : DomStateConsistent ft fn stMap) :
    ∀ (fuel : Nat) (bid : BlockId) (env : RegEnv) (log : EffectLog) (res : Val × EffectLog),
      OptStateValid env (stMap bid) → evalCFG ft fn fuel bid env log = some res →
      evalCFG ft (optFuncWithStates fn stMap) fuel bid env log = some res := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ h; simp [evalCFG] at h
  | succ fuel ih =>
    intro bid env log res hval heval; by_cases hcs : fn.isCryptosafe = true
    · rw [optFuncWithStates_cryptosafe_unchanged fn stMap hcs]; exact heval
    · have hcsf : fn.isCryptosafe = false := Bool.eq_false_iff.mpr hcs
      have hfn : optFuncWithStates fn stMap = { fn with blocks := fn.blocks.map (fun b => { b with insts := (optInsts (stMap b.id) b.insts).1 }) } := by simp [optFuncWithStates, hcsf]
      rw [hfn]; simp only [evalCFG] at heval ⊢
      cases hfb : findBlock fn.blocks bid with | none => simp [hfb] at heval | some blk =>
        simp only [hfb] at heval; have hmem : blk ∈ fn.blocks := List.mem_of_find?_eq_some hfb
        have hbid : blk.id = bid := eq_of_beq (List.find?_some (p := fun (b : Block) => b.id == bid) hfb)
        rw [findBlock_map_insts stMap fn.blocks bid blk hfb]
        cases hei : evalInsts ft env log blk.insts with | none => simp [hei] at heval | some p =>
          rcases p with ⟨env', log'⟩; simp only [hei] at heval
          have hvalB : OptStateValid env (stMap blk.id) := by rw [hbid]; exact hval
          obtain ⟨hei', _⟩ := optInsts_sound ft blk.insts (stMap blk.id) env log hvalB (hcons.1 blk hmem) hei; simp only [hei']
          have hedge := hcons.2 blk hmem env log env' log' hvalB hei
          cases hterm : blk.term with
          | ret r => simp only [hterm] at heval ⊢; exact heval
          | jmp tgt => simp only [hterm] at heval hedge ⊢; rw [← hfn]; exact ih tgt env' log' res hedge heval
          | br c tT fT =>
            simp only [hterm] at heval hedge ⊢
            cases hvc : env' c with | none => simp [hvc] at heval | some vc => cases vc with | structV _ | arrV _ => simp [hvc] at heval | int n =>
              simp only [hvc] at heval ⊢; rw [← hfn]
              by_cases hz : (n == 0) = true
              · simp only [hz, ite_true] at heval ⊢; exact ih fT env' log' res hedge.2 heval
              · have hzf : (n == 0) = false := Bool.eq_false_iff.mpr hz; simp only [hzf, Bool.false_eq_true, ite_false] at heval ⊢; exact ih tT env' log' res hedge.1 heval

/-! ## 6. Negative Counterexample & Rejection Theorems -/
theorem neg_inline_over_budget_rejected :
    let callee : Func := ⟨1, [0], 0, [⟨0, [.pure 1 (.kConst 1), .pure 2 (.kBinOp .add 0 1), .pure 3 (.kBinOp .mul 2 2)], .ret 3⟩], true, false⟩
    canInlineCallee ⟨2, 4⟩ callee [0] = false := by decide
theorem neg_inline_non_leaf_recursive_rejected :
    let recCallee : Func := ⟨2, [0], 0, [⟨0, [.callLeaf 1 2 [0]], .ret 1⟩], true, false⟩
    isPureLeafFunc recCallee = false ∧ canInlineCallee ⟨10, 4⟩ recCallee [0] = false := by decide
theorem neg_inline_impure_callee_rejected :
    let impureCallee : Func := ⟨3, [0], 0, [⟨0, [.impureCall 1 99 [0]], .ret 1⟩], true, false⟩
    isPureLeafFunc impureCallee = false ∧ canInlineCallee ⟨10, 4⟩ impureCallee [0] = false := by decide
theorem neg_inline_cryptosafe_callee_rejected :
    let cryptoCallee : Func := ⟨4, [0], 0, [⟨0, [.pure 1 (.kConst 7)], .ret 1⟩], true, true⟩
    isPureLeafFunc cryptoCallee = false ∧ canInlineCallee ⟨10, 4⟩ cryptoCallee [0] = false := by decide
theorem neg_inline_unrenamed_clobber_unsound :
    let callee : Func := ⟨5, [0], 0, [⟨0, [.pure 1 (.kConst 99), .pure 2 (.kBinOp .add 0 1)], .ret 2⟩], true, false⟩
    let ft : FuncTable := fun fid => if fid == 5 then some callee else none
    let orig : List Inst := [.pure 1 (.kConst 10), .callLeaf 3 5 [1], .pure 4 (.kBinOp .add 1 3)]
    let bad : List Inst := [.pure 1 (.kConst 10), .copy 0 1, .pure 1 (.kConst 99), .pure 2 (.kBinOp .add 0 1), .copy 3 2, .pure 4 (.kBinOp .add 1 3)]
    ∃ e1 e2 l1 l2, evalInsts ft envEmpty [] orig = some (e1, l1) ∧ evalInsts ft envEmpty [] bad = some (e2, l2) ∧
      e1 4 = some (.int 119) ∧ e2 4 = some (.int 208) ∧ e1 4 ≠ e2 4 := by refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, ?_⟩; decide
theorem neg_gvn_impure_merge_unsound :
    let ft : FuncTable := fun _ => none
    let orig : List Inst := [.pure 0 (.kConst 5), .impureCall 1 7 [0], .impureCall 2 7 [0]]
    let bad : List Inst := [.pure 0 (.kConst 5), .impureCall 1 7 [0], .copy 2 1]
    ∃ e1 e2 l1 l2, evalInsts ft envEmpty [] orig = some (e1, l1) ∧ evalInsts ft envEmpty [] bad = some (e2, l2) ∧
      l1.length = 2 ∧ l2.length = 1 ∧ l1 ≠ l2 := by refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, ?_⟩; decide
theorem neg_fwd_aliasing_array_index_unsound :
    let ft : FuncTable := fun _ => none
    let env0 : RegEnv := envSet (envSet envEmpty 0 (.int 0)) 1 (.int 0)
    let orig : List Inst := [.pure 2 (.kConst 10), .pure 3 (.kConst 20), .pure 4 (.kMkArr [2, 3]), .pure 5 (.kConst 99), .pure 6 (.kStoreElem 4 0 5), .pure 7 (.kLoadElem 6 1)]
    let bad : List Inst := [.pure 2 (.kConst 10), .pure 3 (.kConst 20), .pure 4 (.kMkArr [2, 3]), .pure 5 (.kConst 99), .pure 6 (.kStoreElem 4 0 5), .copy 7 2]
    ∃ e1 e2 l1 l2, evalInsts ft env0 [] orig = some (e1, l1) ∧ evalInsts ft env0 [] bad = some (e2, l2) ∧
      e1 7 = some (.int 99) ∧ e2 7 = some (.int 10) ∧ e1 7 ≠ e2 7 := by refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, ?_⟩; decide
theorem neg_gvn_non_dominating_sibling_unsound :
    let ft : FuncTable := fun _ => none
    let origFn : Func := ⟨10, [0], 0, [⟨0, [.pure 1 (.kConst 5)], .br 0 1 2⟩, ⟨1, [.pure 2 (.kBinOp .add 1 1)], .ret 2⟩, ⟨2, [.pure 3 (.kBinOp .add 1 1)], .ret 3⟩], true, false⟩
    let badFn : Func := ⟨10, [0], 0, [⟨0, [.pure 1 (.kConst 5)], .br 0 1 2⟩, ⟨1, [.pure 2 (.kBinOp .add 1 1)], .ret 2⟩, ⟨2, [.copy 3 2], .ret 3⟩], true, false⟩
    let envF := envSet envEmpty 0 (.int 0)
    evalCFG ft origFn 4 0 envF [] = some (.int 10, []) ∧ evalCFG ft badFn 4 0 envF [] = none := ⟨rfl, rfl⟩

/-! ## 7. Master End-to-End V13 Pipeline Composition Soundness -/
def runV13Pipeline (budget : InlineBudget) (ft : FuncTable) (bound stride : Reg) (stMap : BlockId → OptState) (fn : Func) : Func :=
  optFuncWithStates (inlineFunc budget ft bound stride fn) stMap
theorem ir_opt_v13_inline_gvn_load_fwd_master_sound
    (budget : InlineBudget) (ft : FuncTable) (bound stride : Reg) (stMap : BlockId → OptState) (fn : Func)
    (hbd : FuncBounded bound fn) (hcons : DomStateConsistent ft (inlineFunc budget ft bound stride fn) stMap) (hEntry : stMap fn.entry = OptState.empty) :
    (∀ (fuel : Nat) (env : RegEnv) (log : EffectLog) (res : Val × EffectLog),
      evalCFG ft fn fuel fn.entry env log = some res → evalCFG ft (runV13Pipeline budget ft bound stride stMap fn) fuel fn.entry env log = some res) ∧
    (fn.isCryptosafe = true → runV13Pipeline budget ft bound stride stMap fn = fn) ∧
    ((inlineBlocksAcc budget ft stride budget.maxInlineSites bound fn.blocks).2.1 ≤ budget.maxInlineSites) := by
  refine ⟨?_, ?_, inlineBlocksAcc_budget_bounded budget ft stride fn.blocks budget.maxInlineSites bound⟩
  · intro fuel env log res heval
    have h1 := inlineFunc_cfg_sound budget ft bound stride fn hbd fuel fn.entry env env log res (fun _ _ => rfl) heval
    have hentry_eq : (inlineFunc budget ft bound stride fn).entry = fn.entry := by unfold inlineFunc; split <;> rfl
    have hval0 : OptStateValid env (stMap (inlineFunc budget ft bound stride fn).entry) := by
      rw [hentry_eq, hEntry]; exact ⟨fun _ _ h => by simp [OptState.empty] at h, fun _ h => by simp [OptState.empty] at h, fun _ _ h => by simp [OptState.empty] at h⟩
    rw [← hentry_eq] at h1
    simpa [runV13Pipeline, hentry_eq] using optCfgDomOrder_sound ft (inlineFunc budget ft bound stride fn) stMap hcons fuel (inlineFunc budget ft bound stride fn).entry env log res hval0 h1
  · intro hc; simp [runV13Pipeline, inlineFunc_cryptosafe_unchanged budget ft bound stride fn hc, optFuncWithStates_cryptosafe_unchanged fn stMap hc]

end IrOptV13InlineGvnLoadFwdSound
