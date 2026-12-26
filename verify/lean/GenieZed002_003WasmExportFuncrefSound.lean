/-
  GenieZed002_003WasmExportFuncrefSound.lean — Zero-Trust Lean 4.36 Proof
  Type-safety & ABI soundness of Wasm32 multi-export `@export` functions,
  standalone host `read` import, and funcref closure-table `call_indirect`
  lowering (ZED-002, ZED-003). Pure Init only; zero custom/sorry axioms.
-/

namespace ZedWasm

/-! ### 1. Core Wasm32 Value/Type System & ABI Safety -/

inductive WValTy where | i32 | i64 | f32 | f64 | funcref deriving DecidableEq, Repr
inductive WVal where
  | vi32 (n : Nat) | vi64 (n : Nat) | vf32 (b : Nat) | vf64 (b : Nat) | vfuncref (slot : Option Nat)
  deriving DecidableEq, Repr
def WVal.ty : WVal → WValTy
  | .vi32 _ => .i32 | .vi64 _ => .i64 | .vf32 _ => .f32 | .vf64 _ => .f64 | .vfuncref _ => .funcref
def isAbiScalarTy : WValTy → Bool
  | .i32 | .i64 | .f32 | .f64 => true | .funcref => false
structure FuncSig where
  params : List WValTy
  ret    : Option WValTy
  deriving DecidableEq, Repr
def FuncSig.isAbiExportSafe (s : FuncSig) : Bool :=
  s.params.all isAbiScalarTy && match s.ret with | none => true | some t => isAbiScalarTy t

def argsMatchSig (args : List WVal) (params : List WValTy) : Bool := args.map WVal.ty == params
def retMatchesSig (res : Option WVal) (retTy : Option WValTy) : Bool :=
  match res, retTy with | none, none => true | some v, some t => v.ty == t | _, _ => false
inductive TrapKind where
  | exportNotFound | exportNotFunc | funcIndexOob | tableIndexOob | nullFuncref
  | indirectSigMismatch | argTypeMismatch | memOutOfBounds | badHostReadArgs | divByZero
  deriving DecidableEq, Repr
inductive EvalRes where
  | ok (ret : Option WVal) (mem : List Nat) | trap (k : TrapKind)
  deriving DecidableEq, Repr

/-! ### 2. Standalone Host `read(fd, ptr, cap) -> i32` & Linear Memory -/

def PAGE_BYTES : Nat := 65536
def U32_LIMIT  : Nat := 4294967296
def hostReadSig : FuncSig := { params := [.i32, .i32, .i32], ret := some .i32 }
structure LinearMem where
  pages : Nat
  bytes : List Nat
  deriving DecidableEq, Repr
def LinearMem.wf (m : LinearMem) : Prop :=
  m.bytes.length = m.pages * PAGE_BYTES ∧ m.bytes.length ≤ U32_LIMIT

def writeSlice (mem : List Nat) (ptr : Nat) (src : List Nat) : List Nat :=
  let rec go (i : Nat) (xs : List Nat) (acc : List Nat) : List Nat :=
    match xs with | [] => acc | b :: rest => go (i + 1) rest (acc.set i b)
  go ptr src mem

theorem writeSlice_go_length (src : List Nat) (i : Nat) (acc : List Nat) :
    (writeSlice.go i src acc).length = acc.length := by
  induction src generalizing i acc with
  | nil => rfl
  | cons b rest ih => simp [writeSlice.go, ih, List.length_set]
theorem writeSlice_length (mem : List Nat) (ptr : Nat) (src : List Nat) :
    (writeSlice mem ptr src).length = mem.length :=
  writeSlice_go_length src ptr mem

theorem writeSlice_go_outside (src : List Nat) (i : Nat) (acc : List Nat) (k : Nat)
    (hk : k < i ∨ k ≥ i + src.length) : (writeSlice.go i src acc)[k]? = acc[k]? := by
  induction src generalizing i acc with
  | nil => rfl
  | cons b rest ih =>
    simp only [writeSlice.go, List.length_cons] at hk ⊢
    have hne : k ≠ i := by omega
    rw [ih (i + 1) (acc.set i b) (by omega)]
    by_cases hlt : k < acc.length
    · rw [List.getElem?_eq_getElem (by simpa [List.length_set] using hlt),
        List.getElem?_eq_getElem hlt, List.getElem_set_ne (Ne.symm hne)]
    · rw [List.getElem?_eq_none (by simp [List.length_set]; omega),
        List.getElem?_eq_none (by omega)]

theorem writeSlice_outside (mem : List Nat) (ptr : Nat) (src : List Nat) (k : Nat)
    (hk : k < ptr ∨ k ≥ ptr + src.length) : (writeSlice mem ptr src)[k]? = mem[k]? :=
  writeSlice_go_outside src ptr mem k hk

def evalHostRead (m : LinearMem) (hostBuf : List Nat) (args : List WVal) : EvalRes :=
  match args with
  | [.vi32 _fd, .vi32 ptr, .vi32 cap] =>
    if ptr < U32_LIMIT ∧ cap < U32_LIMIT ∧ ptr + cap ≤ m.bytes.length then
      let chunk := hostBuf.take cap
      .ok (some (.vi32 chunk.length)) (writeSlice m.bytes ptr chunk)
    else .trap .memOutOfBounds
  | _ => .trap .badHostReadArgs
theorem evalHostRead_type_and_mem_sound (m : LinearMem) (hostBuf : List Nat)
    (args : List WVal) (hwf : m.wf) :
    match evalHostRead m hostBuf args with
    | .ok ret mem' =>
      retMatchesSig ret hostReadSig.ret = true ∧ mem'.length = m.bytes.length ∧
      mem'.length = m.pages * PAGE_BYTES ∧ mem'.length ≤ U32_LIMIT ∧
      ∃ n, ret = some (.vi32 n) ∧ n ≤ hostBuf.length
    | .trap _ => True := by
  unfold evalHostRead
  split
  · rename_i ret mem' heq
    split at heq
    · split at heq
      · cases heq
        refine ⟨rfl, writeSlice_length _ _ _, ?_, ?_, ?_⟩
        · rw [writeSlice_length]; exact hwf.1
        · rw [writeSlice_length]; exact hwf.2
        · exact ⟨_, rfl, by simp [List.length_take]; omega⟩
      · cases heq
    · cases heq
  · trivial

theorem evalHostRead_frame (m : LinearMem) (hostBuf : List Nat) (fd ptr cap k : Nat)
    (hbounds : ptr < U32_LIMIT ∧ cap < U32_LIMIT ∧ ptr + cap ≤ m.bytes.length)
    (hk : k < ptr ∨ k ≥ ptr + cap) :
    match evalHostRead m hostBuf [.vi32 fd, .vi32 ptr, .vi32 cap] with
    | .ok _ mem' => mem'[k]? = m.bytes[k]?
    | .trap _ => False := by
  simp only [evalHostRead, hbounds]
  have htake : (hostBuf.take cap).length ≤ cap := List.length_take_le cap hostBuf
  exact writeSlice_outside m.bytes ptr (hostBuf.take cap) k (by omega)

/-! ### 3. Multi-Export `@export` & Wasm32 Module Lowering (ZED-002/003) -/

inductive ExportKind where | func | memory deriving DecidableEq, Repr
structure ExportEntry where
  name : String
  kind : ExportKind
  idx  : Nat
  deriving DecidableEq, Repr
structure ImportFunc where
  modName : String
  fnName  : String
  sig     : FuncSig
  deriving DecidableEq, Repr
inductive BodyKind where
  | constI32 (k : Nat) | addI32 | addI64 | addEnvAndArg (e : Nat) | nopVoid
  deriving DecidableEq, Repr
def evalBody (b : BodyKind) (args : List WVal) (mem : List Nat) : EvalRes :=
  match b, args with
  | .constI32 k, []             => .ok (some (.vi32 (k % U32_LIMIT))) mem
  | .addI32, [.vi32 a, .vi32 c] => .ok (some (.vi32 ((a + c) % U32_LIMIT))) mem
  | .addI64, [.vi64 a, .vi64 c] => .ok (some (.vi64 (a + c))) mem
  | .addEnvAndArg e, [.vi32 a]  => .ok (some (.vi32 ((e + a) % U32_LIMIT))) mem
  | .nopVoid, []                => .ok none mem
  | _, _                        => .trap .argTypeMismatch
def BodyKind.sig : BodyKind → FuncSig
  | .constI32 _     => { params := [], ret := some .i32 }
  | .addI32         => { params := [.i32, .i32], ret := some .i32 }
  | .addI64         => { params := [.i64, .i64], ret := some .i64 }
  | .addEnvAndArg _ => { params := [.i32], ret := some .i32 }
  | .nopVoid        => { params := [], ret := none }
theorem evalBody_sound (b : BodyKind) (args : List WVal) (mem : List Nat)
    (hargs : argsMatchSig args b.sig.params = true) :
    ∃ ret, evalBody b args mem = .ok ret mem ∧ retMatchesSig ret b.sig.ret = true := by
  cases b <;>
    (match args with
    | [] => simp [BodyKind.sig, argsMatchSig, evalBody, retMatchesSig, WVal.ty] at hargs ⊢
    | [a0] =>
      cases a0 <;> simp [BodyKind.sig, argsMatchSig, WVal.ty, evalBody, retMatchesSig] at hargs ⊢
    | [a0, a1] =>
      cases a0 <;> cases a1 <;>
        simp [BodyKind.sig, argsMatchSig, WVal.ty, evalBody, retMatchesSig] at hargs ⊢
    | _ :: _ :: _ :: _ => simp [BodyKind.sig, argsMatchSig] at hargs)

structure DefFunc where
  name       : String
  exportName : Option String
  sig        : FuncSig
  body       : BodyKind
  deriving DecidableEq, Repr
structure ZirModule where
  imports : List ImportFunc
  defs    : List DefFunc
  needMem : Bool
  usesInd : Bool
  deriving DecidableEq, Repr
structure WasmModule where
  types      : List FuncSig
  imports    : List ImportFunc
  defs       : List DefFunc
  exports    : List ExportEntry
  funcrefTbl : List Nat
  deriving DecidableEq, Repr
def exportNamesUnique (exps : List ExportEntry) : Bool := (exps.map ExportEntry.name).Nodup
def buildFuncExports (defs : List DefFunc) (fnOffset : Nat) : List ExportEntry :=
  (defs.zipIdx).filterMap fun (f, i) =>
    f.exportName.map fun en => { name := en, kind := .func, idx := fnOffset + i }

def lowerZirToWasm (z : ZirModule) : WasmModule :=
  let fnOffset := z.imports.length
  let memExp : List ExportEntry :=
    if z.needMem then [{ name := "memory", kind := .memory, idx := 0 }] else []
  let tbl : List Nat :=
    if z.usesInd then (List.range z.defs.length).map (fun i => fnOffset + i) else []
  { types := z.imports.map ImportFunc.sig ++ z.defs.map DefFunc.sig
    imports := z.imports, defs := z.defs
    exports := memExp ++ buildFuncExports z.defs fnOffset, funcrefTbl := tbl }

/-! ### 4. Multi-Export Index-Space Non-Aliasing, ABI Safety & DCE Roots -/

inductive ResolvedFunc where
  | imported (imp : ImportFunc) | defined (df : DefFunc)
  deriving DecidableEq, Repr
def resolveFunc (wm : WasmModule) (idx : Nat) : Option ResolvedFunc :=
  if idx < wm.imports.length then (wm.imports[idx]?).map ResolvedFunc.imported
  else (wm.defs[idx - wm.imports.length]?).map ResolvedFunc.defined

theorem resolveFunc_shifted_eq_def (z : ZirModule) (i : Nat) (hi : i < z.defs.length) :
    resolveFunc (lowerZirToWasm z) (z.imports.length + i) = some (.defined (z.defs[i]'hi)) := by
  simp only [resolveFunc, lowerZirToWasm]
  have hnot : ¬ (z.imports.length + i < z.imports.length) := by omega
  simp [hnot, Nat.add_sub_cancel_left, hi]

theorem buildFuncExports_mem_sound (defs : List DefFunc) (fnOffset : Nat)
    (e : ExportEntry) (hmem : e ∈ buildFuncExports defs fnOffset) :
    e.kind = .func ∧
    ∃ (i : Nat) (hi : i < defs.length),
      e.idx = fnOffset + i ∧ (defs[i]'hi).exportName = some e.name := by
  simp only [buildFuncExports, List.mem_filterMap, Prod.exists] at hmem
  rcases hmem with ⟨f, i, hzip, hmap⟩
  rw [List.mem_zipIdx_iff_getElem?] at hzip
  have hi : i < defs.length := by
    cases Nat.lt_or_ge i defs.length with
    | inl h => exact h
    | inr h => rw [List.getElem?_eq_none (by omega)] at hzip; cases hzip
  rw [List.getElem?_eq_getElem hi] at hzip
  have hfeq : defs[i]'hi = f := Option.some.inj hzip
  cases hname : f.exportName with
  | none => simp [hname] at hmap
  | some en =>
    simp only [hname, Option.map_some, Option.some.injEq] at hmap
    subst hmap; exact ⟨rfl, i, hi, rfl, by rw [hfeq, hname]⟩

theorem lowered_export_resolves_def_no_import_alias (z : ZirModule)
    (e : ExportEntry) (hmem : e ∈ (lowerZirToWasm z).exports) (hk : e.kind = .func) :
    e.idx ≥ z.imports.length ∧
    ∃ (i : Nat) (hi : i < z.defs.length),
      e.idx = z.imports.length + i ∧ (z.defs[i]'hi).exportName = some e.name ∧
      resolveFunc (lowerZirToWasm z) e.idx = some (.defined (z.defs[i]'hi)) := by
  simp only [lowerZirToWasm, List.mem_append] at hmem
  rcases hmem with hmemExp | hfuncExp
  · split at hmemExp
    · simp only [List.mem_singleton] at hmemExp; subst hmemExp; cases hk
    · simp at hmemExp
  · rcases buildFuncExports_mem_sound z.defs z.imports.length e hfuncExp with
      ⟨_, i, hi, hidx, hname⟩
    exact ⟨by omega, i, hi, hidx, hname, by rw [hidx]; exact resolveFunc_shifted_eq_def z i hi⟩

def invokeExport (wm : WasmModule) (expName : String)
    (args : List WVal) (mem : List Nat) : EvalRes :=
  match wm.exports.find? (fun e => e.name == expName) with
  | none => .trap .exportNotFound
  | some e => match e.kind with
    | .memory => .trap .exportNotFunc
    | .func => match resolveFunc wm e.idx with
      | some (.defined df) =>
        if argsMatchSig args df.sig.params then evalBody df.body args mem
        else .trap .argTypeMismatch
      | _ => .trap .funcIndexOob

def ZirModule.wf (z : ZirModule) : Prop :=
  exportNamesUnique (lowerZirToWasm z).exports = true ∧
  (∀ f ∈ z.defs, f.sig = f.body.sig) ∧
  (∀ f ∈ z.defs, f.exportName.isSome → f.sig.isAbiExportSafe = true)

theorem multi_export_abi_sound (z : ZirModule) (hwf : z.wf)
    (expName : String) (args : List WVal) (mem : List Nat) :
    ∀ e, (lowerZirToWasm z).exports.find? (fun x => x.name == expName) = some e →
      e.kind = .func →
      ∃ df, resolveFunc (lowerZirToWasm z) e.idx = some (.defined df) ∧
        df.sig.isAbiExportSafe = true ∧
        (argsMatchSig args df.sig.params = true →
          ∃ ret, invokeExport (lowerZirToWasm z) expName args mem = .ok ret mem ∧
            retMatchesSig ret df.sig.ret = true) := by
  intro e hfind hk
  have hmem : e ∈ (lowerZirToWasm z).exports := List.mem_of_find?_eq_some hfind
  rcases lowered_export_resolves_def_no_import_alias z e hmem hk with
    ⟨_, i, hi, _, hname, hres⟩
  have hfmem : z.defs[i]'hi ∈ z.defs := List.getElem_mem hi
  have hsigeq : (z.defs[i]'hi).sig = (z.defs[i]'hi).body.sig := hwf.2.1 _ hfmem
  have habi : (z.defs[i]'hi).sig.isAbiExportSafe = true := hwf.2.2 _ hfmem (by simp [hname])
  refine ⟨z.defs[i]'hi, hres, habi, fun hargs => ?_⟩
  have hargs' : argsMatchSig args (z.defs[i]'hi).body.sig.params = true := by rwa [← hsigeq]
  rcases evalBody_sound (z.defs[i]'hi).body args mem hargs' with ⟨ret, heval, hret⟩
  exact ⟨ret, by simp [invokeExport, hfind, hk, hres, hargs, heval], by rwa [hsigeq]⟩

def dceRoots (z : ZirModule) : List Nat :=
  (z.defs.zipIdx).filterMap fun (f, i) => if f.exportName.isSome then some i else none

theorem multi_export_dce_root_preserved (z : ZirModule) (i : Nat) (hi : i < z.defs.length)
    (hexp : (z.defs[i]'hi).exportName.isSome = true) : i ∈ dceRoots z := by
  simp only [dceRoots, List.mem_filterMap, Prod.exists]
  refine ⟨z.defs[i]'hi, i, ?_, by simp [hexp]⟩
  rw [List.mem_zipIdx_iff_getElem?]; simp [hi]

/-! ### 5. Funcref Closure-Table `call_indirect` Lowering (ZED-003) -/

structure ZirClosure where
  fnIdx : Nat
  sig   : FuncSig
  deriving DecidableEq, Repr
def evalZirClosureCall (z : ZirModule) (cl : ZirClosure)
    (args : List WVal) (mem : List Nat) : EvalRes :=
  match z.defs[cl.fnIdx]? with
  | none => .trap .tableIndexOob
  | some df =>
    if df.sig == cl.sig then
      if argsMatchSig args df.sig.params then evalBody df.body args mem
      else .trap .argTypeMismatch
    else .trap .indirectSigMismatch

def evalWasmCallIndirect (wm : WasmModule) (typeIdx : Nat) (tableSlot : Nat)
    (args : List WVal) (mem : List Nat) : EvalRes :=
  match wm.types[typeIdx]? with
  | none => .trap .indirectSigMismatch
  | some expectedSig => match wm.funcrefTbl[tableSlot]? with
    | none => .trap .tableIndexOob
    | some fnIdx => match resolveFunc wm fnIdx with
      | none => .trap .funcIndexOob
      | some (.imported imp) =>
        if imp.sig == expectedSig then .trap .badHostReadArgs else .trap .indirectSigMismatch
      | some (.defined df) =>
        if df.sig == expectedSig then
          if argsMatchSig args df.sig.params then evalBody df.body args mem
          else .trap .argTypeMismatch
        else .trap .indirectSigMismatch

theorem funcrefTbl_elem_sound (z : ZirModule) (hInd : z.usesInd = true)
    (slot : Nat) (hslot : slot < z.defs.length) :
    (lowerZirToWasm z).funcrefTbl[slot]? = some (z.imports.length + slot) := by
  simp [lowerZirToWasm, hInd, hslot]

theorem funcrefTbl_oob (z : ZirModule) (hInd : z.usesInd = true)
    (slot : Nat) (hoob : slot ≥ z.defs.length) :
    (lowerZirToWasm z).funcrefTbl[slot]? = none := by
  apply List.getElem?_eq_none
  simp only [lowerZirToWasm, hInd, ↓reduceIte, List.length_map, List.length_range]; omega

theorem call_indirect_lowering_bisim (z : ZirModule) (hInd : z.usesInd = true)
    (cl : ZirClosure) (typeIdx : Nat) (hty : (lowerZirToWasm z).types[typeIdx]? = some cl.sig)
    (args : List WVal) (mem : List Nat) :
    evalWasmCallIndirect (lowerZirToWasm z) typeIdx cl.fnIdx args mem =
      evalZirClosureCall z cl args mem := by
  unfold evalWasmCallIndirect evalZirClosureCall
  rw [hty]; dsimp only
  by_cases hlt : cl.fnIdx < z.defs.length
  · rw [funcrefTbl_elem_sound z hInd cl.fnIdx hlt]; dsimp only
    rw [resolveFunc_shifted_eq_def z cl.fnIdx hlt, List.getElem?_eq_getElem hlt]
  · have hge : cl.fnIdx ≥ z.defs.length := by omega
    rw [funcrefTbl_oob z hInd cl.fnIdx hge, List.getElem?_eq_none hge]

theorem call_indirect_type_safe (z : ZirModule) (hwf : z.wf) (hInd : z.usesInd = true)
    (cl : ZirClosure) (typeIdx : Nat) (hty : (lowerZirToWasm z).types[typeIdx]? = some cl.sig)
    (hslot : cl.fnIdx < z.defs.length) (hsig : (z.defs[cl.fnIdx]'hslot).sig = cl.sig)
    (args : List WVal) (mem : List Nat) (hargs : argsMatchSig args cl.sig.params = true) :
    ∃ ret, evalWasmCallIndirect (lowerZirToWasm z) typeIdx cl.fnIdx args mem = .ok ret mem ∧
      retMatchesSig ret cl.sig.ret = true := by
  rw [call_indirect_lowering_bisim z hInd cl typeIdx hty args mem]
  simp only [evalZirClosureCall, List.getElem?_eq_getElem hslot, hsig, beq_self_eq_true,
    ↓reduceIte, hargs]
  have hbody : (z.defs[cl.fnIdx]'hslot).sig = (z.defs[cl.fnIdx]'hslot).body.sig :=
    hwf.2.1 _ (List.getElem_mem hslot)
  have hargs' : argsMatchSig args (z.defs[cl.fnIdx]'hslot).body.sig.params = true := by
    rw [← hbody, hsig]; exact hargs
  rcases evalBody_sound (z.defs[cl.fnIdx]'hslot).body args mem hargs' with ⟨ret, hev, hret⟩
  exact ⟨ret, hev, by rw [← hsig, hbody]; exact hret⟩

/-! ### 6. Executable Counterexamples & Positive E2E Witness -/

def readImp : ImportFunc := { modName := "env", fnName := "read", sig := hostReadSig }
def sampleZir : ZirModule :=
  { imports := [readImp]
    defs := [
      { name := "add_i32", exportName := some "add", sig := BodyKind.addI32.sig, body := .addI32 },
      { name := "clos_inc10", exportName := some "inc10",
        sig := (BodyKind.addEnvAndArg 10).sig, body := .addEnvAndArg 10 },
      { name := "add_i64", exportName := some "add64", sig := BodyKind.addI64.sig, body := .addI64 } ]
    needMem := true, usesInd := true }

-- CE1: Duplicate `@export` names fail `exportNamesUnique`.
theorem ce1_duplicate_export_rejected :
    exportNamesUnique [
      { name := "dup", kind := .func, idx := 1 }, { name := "dup", kind := .func, idx := 2 }
    ] = false := by decide
-- CE2: Unshifted export idx = 0 aliases imported host `read` instead of def 0.
theorem ce2_unshifted_export_aliases_import :
    resolveFunc (lowerZirToWasm sampleZir) 0 = some (.imported readImp) ∧
    resolveFunc (lowerZirToWasm sampleZir) 1 = some (.defined (sampleZir.defs[0])) := by decide
-- CE3: Exporting a raw `funcref` parameter is rejected by `FuncSig.isAbiExportSafe`.
theorem ce3_raw_funcref_export_rejected :
    FuncSig.isAbiExportSafe { params := [.funcref], ret := some .i32 } = false := by decide
-- CE4 & CE5: Standalone host `read` OOB and 32-bit wraparound trap `memOutOfBounds`.
theorem ce4_host_read_oob_traps :
    evalHostRead { pages := 0, bytes := [1, 2, 3, 4] } [9, 8]
      [.vi32 0, .vi32 3, .vi32 4] = .trap .memOutOfBounds := by decide
theorem ce5_host_read_u32_wrap_traps :
    evalHostRead { pages := 0, bytes := [1, 2, 3, 4] } [9]
      [.vi32 0, .vi32 U32_LIMIT, .vi32 1] = .trap .memOutOfBounds := by decide
-- CE6 & CE7: `call_indirect` signature mismatch and OOB table slot trap cleanly.
theorem ce6_call_indirect_sig_mismatch_traps :
    evalWasmCallIndirect (lowerZirToWasm sampleZir) 1 1 [.vi32 5] [] =
      .trap .indirectSigMismatch := by decide
theorem ce7_call_indirect_oob_slot_traps :
    evalWasmCallIndirect (lowerZirToWasm sampleZir) 2 99 [.vi32 5] [] =
      .trap .tableIndexOob := by decide
-- CE8: Buggy unshifted Element table (`[0]`) calls import instead of def 0.
theorem ce8_unshifted_elem_table_calls_import :
    let buggy := { lowerZirToWasm sampleZir with funcrefTbl := [0] }
    evalWasmCallIndirect buggy 0 0 [.vi32 0, .vi32 0, .vi32 1] [] =
      .trap .badHostReadArgs := by decide
-- Positive E2E witness: multi-export dispatch + standalone host `read` + `call_indirect`.
theorem witness_multi_export_host_read_closure_e2e :
    let wm := lowerZirToWasm sampleZir
    exportNamesUnique wm.exports = true ∧
    invokeExport wm "add" [.vi32 19, .vi32 23] [] = .ok (some (.vi32 42)) [] ∧
    invokeExport wm "add64" [.vi64 100, .vi64 250] [] = .ok (some (.vi64 350)) [] ∧
    evalWasmCallIndirect wm 2 1 [.vi32 32] [] = .ok (some (.vi32 42)) [] ∧
    evalHostRead { pages := 0, bytes := [0, 0, 0, 0] } [65, 66]
      [.vi32 0, .vi32 1, .vi32 2] = .ok (some (.vi32 2)) [0, 65, 66, 0] := by decide

/-! ### 7. Zero-Trust Axiom Audit -/

/-- info: 'ZedWasm.evalHostRead_type_and_mem_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms evalHostRead_type_and_mem_sound
/-- info: 'ZedWasm.evalHostRead_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms evalHostRead_frame
/-- info: 'ZedWasm.lowered_export_resolves_def_no_import_alias' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lowered_export_resolves_def_no_import_alias
/-- info: 'ZedWasm.multi_export_abi_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms multi_export_abi_sound
/-- info: 'ZedWasm.call_indirect_lowering_bisim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms call_indirect_lowering_bisim
/-- info: 'ZedWasm.call_indirect_type_safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms call_indirect_type_safe

end ZedWasm
