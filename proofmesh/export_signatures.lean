import Lean

open Lean Meta

/-- String literals can embed build paths; private names can occur even in a public type. -/
private def nonPublicType (type : Expr) : Bool :=
  (type.find? fun e => match e with
    | .lit (.strVal _) => true
    | .const n _ => isPrivateName n || n.isInternal
    | _ => false).isSome

/-- A quoted Lean identifier may itself contain a filesystem path. Ordinary quoted
identifiers (reserved words, spaces, etc.) are valid parts of public signatures. -/
private def containsQuotedPath (rendered : String) : Bool :=
  (rendered.splitOn "«").drop 1 |>.any fun suffix =>
    let part := (suffix.splitOn "»").head!
    part.contains '/' || part.contains '\\'

private def signatures (modules : List String) : MetaM Json := do
  let env ← getEnv
  let mut result := #[]
  for mod in modules do
    let some idx := env.getModuleIdx? mod.toName | throwError "module absent from environment"
    let mut rows := #[]
    for name in env.header.moduleData[idx]!.constNames do
      if isPrivateName name || (← isAutoDeclOrPrivate_Internal name) then continue
      unless wasOriginallyDefn env name || wasOriginallyTheorem env name do continue
      let some info := (env.setExporting true).find? name | continue
      if nonPublicType info.type then continue
      let signature := (← ppExpr info.type).pretty
      if name.toString.contains '/' || name.toString.contains '\\' || containsQuotedPath signature then continue
      if name.toString.utf8ByteSize > 1024 then
        throwError "signature index declaration name exceeds 1024 UTF-8 bytes: {name}"
      rows := rows.push <| Json.mkObj [("name", toJson name.toString), ("type", toJson signature)]
    result := result.push (mod, Json.arr rows)
  return Json.mkObj result.toList

/-- Run offline in the trusted, already-built dependency project. -/
unsafe def main (args : List String) : IO Unit := do
  let revision :: first :: rest := args | throw <| IO.userError "expected REVISION MODULE [MODULE ...]"
  let mods := first :: rest
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let opts := Options.empty.setBool `pp.fullNames true |>.setBool `pp.proofs false
    |>.setBool `pp.universes true |>.setBool `pp.notation false
  let env ← importModules (mods.toArray.map fun m => { module := m.toName }) opts
    (loadExts := true)
  let (data, _, _) ← (signatures mods).toIO { fileName := "", fileMap := default, options := opts } { env }
  IO.println <| (Json.mkObj [("revision", toJson revision), ("modules", data)]).compress
