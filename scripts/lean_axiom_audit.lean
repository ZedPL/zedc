import Lean

open Lean

private def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

private def auditModule (modName : Name) : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{ module := modName }] {} (trustLevel := 0) (loadExts := false)
  let some modIdx := env.getModuleIdx? modName
    | IO.eprintln s!"AXIOM_AUDIT_FAIL: module `{modName}` not found in imported environment"
      return 1
  let modData := env.header.moduleData[modIdx.toNat]!
  let mut checked : Nat := 0
  let mut bad : Array String := #[]
  let coreCtx : Core.Context := { fileName := "<axiom_audit>", fileMap := default }
  let coreState : Core.State := { env := env }
  for i in [:modData.constNames.size] do
    let declName := modData.constNames[i]!
    let cinfo := modData.constants[i]!
    match cinfo with
    | .axiomInfo _ =>
      bad := bad.push s!"disallowed axiom declaration `{declName}`"
    | .opaqueInfo _ =>
      bad := bad.push s!"disallowed opaque declaration `{declName}`"
    | _ =>
      let (axioms, _) ← Core.CoreM.toIO (Lean.collectAxioms declName) coreCtx coreState
      checked := checked + 1
      for ax in axioms do
        if ax == ``sorryAx || !allowedAxioms.contains ax then
          bad := bad.push s!"declaration `{declName}` depends on disallowed axiom `{ax}`"
  if !bad.isEmpty then
    for msg in bad do
      IO.eprintln s!"AXIOM_AUDIT_FAIL: {msg}"
    return 1
  IO.println s!"AXIOM_AUDIT_PASS module={modName} checked={checked}"
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | [modStr] =>
    let modName := modStr.toName
    if modName.isAnonymous then
      IO.eprintln s!"AXIOM_AUDIT_FAIL: invalid module name `{modStr}`"
      return 2
    auditModule modName
  | _ =>
    IO.eprintln "Usage: lean_axiom_audit <ModuleName>"
    return 2
