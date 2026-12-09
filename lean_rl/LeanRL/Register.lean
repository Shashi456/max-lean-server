import Lean
import LeanRL.Protocol
import LeanRL.Exporter

namespace LeanRL.Register

open Lean Elab

private def writeJsonLine (out : IO.FS.Stream) (j : Json) : IO Unit := do
  out.putStr (Json.compress j ++ "\n")
  out.flush

private def mkErr (msg : String) (rid? : Option String) : Json :=
  Json.mkObj ([
    ("ok", Json.bool false),
    ("error", Json.str msg)
  ] ++ match rid? with | some r => [("rid", Json.str r)] | none => [])

private def declDependsOnSorry (deltaMap : Std.HashMap Name ConstantInfo) (root : Name) : Bool := Id.run do
  let mut stack : Array Name := #[root]
  let mut visited : Std.HashSet Name := {}
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if visited.contains c then continue
    visited := visited.insert c
    if c == ``sorryAx then return true
    if let some ci := deltaMap[c]? then
      for dep in collectConstantUsedNames ci do
        if dep == ``sorryAx then return true
        if !visited.contains dep then
          stack := stack.push dep
  return false

private def parseRequestedTargets (j : Json) : Except String (Array (Name × String × Bool)) := do
  match j.getObjVal? "targets" with
  | .error _ | .ok .null => return #[]
  | .ok (.arr arr) =>
    let mut out : Array (Name × String × Bool) := #[]
    for tj in arr do
      let nStr ← match tj.getObjValAs? String "name" with
        | .ok s => pure s
        | .error _ => throw "missing_target_name"
      let kStr := (tj.getObjValAs? String "kind").toOption.getD "thm"
      let kind ← normalizeKindString kStr
      let allowNeg := (tj.getObjValAs? Bool "allow_negation").toOption.getD false
      out := out.push (parseNameString nStr, kind, allowNeg)
    return out
  | .ok _ => throw "invalid_targets_field"

private def parseRequestedLockedDefs (j : Json) : Except String (Option (Array Name)) := do
  match j.getObjVal? "locked_defs" with
  | .error _ | .ok .null => return none
  | .ok (.arr arr) =>
    let mut out : Array Name := #[]
    for el in arr do
      let s ← el.getStr?.mapError fun _ => "invalid_locked_def_name"
      if !s.isEmpty then
        out := out.push (parseNameString s)
    return some out
  | .ok _ => throw "invalid_locked_defs_field"

private def parseAllowedAxioms (j : Json) : Except String (Array Name) := do
  match j.getObjVal? "allowed_axioms" with
  | .error _ | .ok .null => return defaultAllowedAxioms
  | .ok (.arr arr) =>
    let mut out : Array Name := #[]
    for el in arr do
      let s ← el.getStr?.mapError fun _ => "invalid_allowed_axiom"
      if !s.isEmpty then
        out := out.push (parseNameString s)
    return out
  | .ok _ => throw "invalid_allowed_axioms_field"

private def handleCompileTarget (baseEnv : Environment) (j : Json) (rid? : Option String) : IO Json := do
  let problemId ← match j.getObjValAs? String "problem_id" with
    | .ok s => if s.isEmpty then return mkErr "empty_problem_id" rid? else pure s
    | .error _ => return mkErr "missing_problem_id" rid?
  let code ← match j.getObjValAs? String "code" with
    | .ok s => pure s
    | .error _ => return mkErr "missing_code" rid?
  let specDigest := (j.getObjValAs? String "spec_digest").toOption.getD ""
  let allowOpaque := (j.getObjValAs? Bool "allow_opaque").toOption.getD false

  let reqTargets ← match parseRequestedTargets j with
    | .ok ts => pure ts
    | .error e => return mkErr e rid?
  let reqLocked? ← match parseRequestedLockedDefs j with
    | .ok ls => pure ls
    | .error e => return mkErr e rid?
  let allowedAxioms ← match parseAllowedAxioms j with
    | .ok axs => pure axs
    | .error e => return mkErr e rid?

  let mut opts : Options := {}
  opts := opts.setBool `autoImplicit false
  opts := Elab.async.set opts false
  let optsJson? := (j.getObjVal? "options").toOption
  opts := applyOptionsJson opts optsJson?
  opts := Elab.async.set opts false

  let baseCmdState := Command.mkState baseEnv {} opts
  let inputCtx := Parser.mkInputContext code "<challenge>"
  let elabRes : Except String Frontend.State ← try
    let (_, st) ← IO.FS.withIsolatedStreams (isolateStderr := true) do
      Elab.IO.processCommands inputCtx {} baseCmdState
    pure (Except.ok st)
  catch ex =>
    pure (Except.error ex.toString)

  let finalCmdState ← match elabRes with
    | .error e => return mkErr s!"challenge_elab_exception:{e}" rid?
    | .ok st => pure st.commandState

  let mut errs : Array String := #[]
  for m in finalCmdState.messages.toList do
    if m.severity == .error then
      errs := errs.push (← m.data.toString)
  if !errs.isEmpty then
    return mkErr s!"challenge_elab_error:{String.intercalate "; " errs.toList}" rid?

  let baseKEnv := baseEnv.checked.get
  let candKEnv := finalCmdState.env.checked.get
  let deltaArr := extractDeltaConstants baseKEnv candKEnv
  let mut deltaMap : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in deltaArr do
    deltaMap := deltaMap.insert n ci

  for ax in allowedAxioms do
    match baseKEnv.find? ax with
    | some (.axiomInfo _) => pure ()
    | _ => return mkErr s!"unknown_allowed_axiom:{ax}" rid?

  let mut targetSpecs : Array TargetDeclSpec := #[]
  let mut targetNameSet : Std.HashSet Name := {}
  if reqTargets.isEmpty then
    for (n, ci) in deltaArr do
      if !n.isInternalDetail then
        if let .thmInfo tv := ci then
          targetSpecs := targetSpecs.push {
            name := n, kind := "thm", levelParams := tv.levelParams, type := tv.type, allowNegation := false
          }
          targetNameSet := targetNameSet.insert n
  else
    for (tn, kind, allowNeg) in reqTargets do
      if (baseKEnv.find? tn).isSome then
        return mkErr s!"target_collides_with_base:{tn}" rid?
      let some ci := deltaMap[tn]?
        | return mkErr s!"target_not_found_in_challenge:{tn}" rid?
      if constKindTag ci != kind then
        return mkErr s!"target_kind_mismatch:{tn}:expected={kind}:got={constKindTag ci}" rid?
      targetSpecs := targetSpecs.push {
        name := tn, kind, levelParams := ci.levelParams, type := ci.type, allowNegation := allowNeg
      }
      targetNameSet := targetNameSet.insert tn

  if targetSpecs.isEmpty then
    return mkErr "no_targets_found_in_challenge" rid?

  let mut lockedDefs : Array ConstantInfo := #[]
  match reqLocked? with
  | some names =>
    for ln in names do
      let ci? := match deltaMap[ln]? with
        | some ci => some ci
        | none => baseKEnv.find? ln
      let some ci := ci?
        | return mkErr s!"locked_def_not_found:{ln}" rid?
      lockedDefs := lockedDefs.push ci
  | none =>
    for (n, ci) in deltaArr do
      if !n.isInternalDetail && !targetNameSet.contains n then
        match ci with
        | .defnInfo dv =>
          if dv.safety == .safe && !declDependsOnSorry deltaMap n then
            lockedDefs := lockedDefs.push ci
        | _ => pure ()

  let reg : RegisteredTarget := {
    problemId, specDigest, targets := targetSpecs, lockedDefs, allowedAxioms, allowOpaque
  }
  match encodeTargetSpec reg with
  | .error e => return mkErr s!"encode_target_spec_failed:{e}" rid?
  | .ok specJson =>
    let targetSummaries := targetSpecs.map fun t =>
      Json.mkObj [
        ("name", Json.str t.name.toString),
        ("kind", Json.str t.kind),
        ("level_params", Json.arr (t.levelParams.toArray.map (Json.str ·.toString))),
        ("allow_negation", Json.bool t.allowNegation)
      ]
    let lockedNames := lockedDefs.map fun ld => Json.str ld.name.toString
    return Json.mkObj ([
      ("ok", Json.bool true),
      ("op", Json.str "compile_target"),
      ("problem_id", Json.str problemId),
      ("targets", Json.arr targetSummaries),
      ("locked_defs", Json.arr lockedNames),
      ("allowed_axioms", Json.arr (allowedAxioms.map (Json.str ·.toString))),
      ("spec", specJson)
    ] ++ match rid? with | some r => [("rid", Json.str r)] | none => [])

private partial def loop (baseEnv : Environment) (baseImports : Array String)
    (stdin out : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return ()
  let trimmed := line.trimAscii.toString
  if trimmed.isEmpty then
    loop baseEnv baseImports stdin out
  else
    let resp ← match Json.parse trimmed with
      | .error e => pure (mkErr s!"json_parse_error:{e}" (extractRidBestEffort trimmed))
      | .ok j =>
        let rid? := (j.getObjValAs? String "rid").toOption
        let op := (j.getObjValAs? String "op").toOption.getD ""
        match op with
        | "ping" =>
          pure <| Json.mkObj ([
            ("ok", Json.bool true),
            ("op", Json.str "ping"),
            ("base_imports", Json.arr (baseImports.map Json.str))
          ] ++ match rid? with | some r => [("rid", Json.str r)] | none => [])
        | "compile_target" =>
          handleCompileTarget baseEnv j rid?
        | _ => pure (mkErr s!"unknown_op:{op}" rid?)
    writeJsonLine out resp
    loop baseEnv baseImports stdin out

unsafe def runMain (args : List String) : IO Unit := do
  if args.contains "--capabilities" then
    let out ← IO.getStdout
    writeJsonLine out <| Json.mkObj [
      ("leancheck_register", Json.bool true),
      ("ndjson", Json.bool true),
      ("rid", Json.bool true),
      ("protocol", Json.str protocolVersion)
    ]
    IO.Process.exit 0

  Lean.initSearchPath (← Lean.findSysroot)
  Lean.enableInitializersExecution
  let importsCsv := (getFlagValue args "--imports").getD "Init"
  let imports := parseImportsCsv importsCsv
  let useLeakEnv := args.contains "--leak-env"
  let headerSrc := String.intercalate "\n" (imports.toList.map fun i => s!"import {i.module}") ++ "\n"
  let inputCtx := Parser.mkInputContext headerSrc "<register-header>"
  let (header, _, headerMsgs) ← Parser.parseHeader inputCtx
  let (baseEnv, headerMsgs) ← Elab.processHeader header {} headerMsgs inputCtx (leakEnv := useLeakEnv)
  if headerMsgs.hasErrors then
    let mut errs := ""
    for m in headerMsgs.toList do
      errs := errs ++ (← m.data.toString) ++ "\n"
    throw <| IO.userError s!"base_import_failed:\n{errs}"

  let stdin ← IO.getStdin
  let out ← IO.getStdout
  loop baseEnv (imports.map fun i => i.module.toString) stdin out
  IO.Process.exit 0

end LeanRL.Register

unsafe def main (args : List String) : IO Unit :=
  LeanRL.Register.runMain args
