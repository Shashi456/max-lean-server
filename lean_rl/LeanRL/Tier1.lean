import Lean
import LeanRL.Protocol
import LeanRL.Exporter

namespace LeanRL.Tier1

open Lean Elab

private def openOutputStream (resultFd? : Option String) : IO IO.FS.Stream := do
  match resultFd? with
  | none => IO.getStdout
  | some fdStr =>
    let paths := #[s!"/proc/self/fd/{fdStr}", s!"/dev/fd/{fdStr}"]
    for p in paths do
      try
        let h ← IO.FS.Handle.mk p IO.FS.Mode.write
        return IO.FS.Stream.ofHandle h
      catch _ =>
        pure ()
    IO.getStdout

private def writeJsonLine (out : IO.FS.Stream) (j : Json) : IO Unit := do
  out.putStr (Json.compress j ++ "\n")
  out.flush

private def severityToStr : MessageSeverity → String
  | .information => "info"
  | .warning => "warning"
  | .error => "error"

private def messageToJson (m : Message) : IO Json := do
  let data ← m.data.toString
  let mut fields : List (String × Json) := [
    ("severity", Json.str (severityToStr m.severity)),
    ("pos", Json.mkObj [("line", Json.num m.pos.line), ("column", Json.num m.pos.column)]),
    ("data", Json.str data)
  ]
  if let some ep := m.endPos then
    fields := fields ++ [("endPos", Json.mkObj [("line", Json.num ep.line), ("column", Json.num ep.column)])]
  return Json.mkObj fields

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def isResourceLimitMsg (s : String) : Bool :=
  hasSubstr s "deterministic timeout"
    || hasSubstr s "maximum recursion depth"
    || hasSubstr s "deep recursion"
    || hasSubstr s "excessive memory"
    || hasSubstr s "maxHeartbeats"

private def deltaUsesSorry (baseKEnv candKEnv : Kernel.Environment) : Bool := Id.run do
  for (n, ci) in candKEnv.constants.map₂.toList do
    if (baseKEnv.find? n).isNone then
      for used in collectConstantUsedNames ci do
        if used == ``sorryAx then
          return true
  return false

private def parseTargetNames (j : Json) : Array Name :=
  match j.getObjVal? "target_names" with
  | .ok (.arr arr) =>
    arr.foldl (init := #[]) fun acc el =>
      match el.getStr? with
      | .ok s => if s.isEmpty then acc else acc.push (parseNameString s)
      | .error _ => acc
  | _ => #[]

private def runElabExport (baseEnv : Environment) (j : Json) (rid? : Option String) : IO Json := do
  let t0 ← IO.monoMsNow
  let code ← match j.getObjValAs? String "code" with
    | .ok s => pure s
    | .error _ =>
      return Json.mkObj ([
        ("ok", Json.bool false),
        ("op", Json.str "elab_export"),
        ("error", Json.str "missing_code")
      ] ++ match rid? with | some r => [("rid", Json.str r)] | none => [])

  let targetNames := parseTargetNames j
  let exportAlways := match j.getObjValAs? Bool "export_always" with
    | .ok b => b
    | .error _ => false

  let mut opts : Options := {}
  opts := Elab.async.set opts false
  opts := opts.setBool `warn.sorry true
  if let .ok hb := j.getObjValAs? Nat "max_heartbeats" then
    opts := opts.set `maxHeartbeats hb
  let optsJson? := match j.getObjVal? "options" with
    | .ok v => some v
    | .error _ => none
  opts := applyOptionsJson opts optsJson?
  opts := Elab.async.set opts false

  let hb0 ← IO.getNumHeartbeats
  let baseCmdState := Command.mkState baseEnv {} opts
  let inputCtx := Parser.mkInputContext code "<candidate>"
  let elabRes : Except String Frontend.State ← try
    let (_, st) ← IO.FS.withIsolatedStreams (isolateStderr := true) do
      Elab.IO.processCommands inputCtx {} baseCmdState
    pure (Except.ok st)
  catch ex =>
    pure (Except.error ex.toString)
  let hb1 ← IO.getNumHeartbeats
  let t1 ← IO.monoMsNow
  let elapsedMs := t1 - t0
  let heartbeats := hb1 - hb0

  match elabRes with
  | .error errStr =>
    let resLim := isResourceLimitMsg errStr
    return Json.mkObj ([
      ("ok", Json.bool true),
      ("op", Json.str "elab_export"),
      ("tier1_passed", Json.bool false),
      ("fast_reject_reason", Json.str (if resLim then "resource_limit" else "elab_exception")),
      ("resource_limit", Json.bool resLim),
      ("messages", Json.arr #[Json.mkObj [("severity", Json.str "error"), ("data", Json.str errStr)]]),
      ("heartbeats", Json.num heartbeats),
      ("tier1_ms", Json.num elapsedMs)
    ] ++ match rid? with | some r => [("rid", Json.str r)] | none => [])
  | .ok finalFrontendState =>
    let finalCmdState := finalFrontendState.commandState
    let rawMsgs := finalCmdState.messages.toList
    let mut msgJsons : Array Json := #[]
    let mut hasError := false
    let mut hasResourceLimit := false
    let mut hasSorryWarning := false
    for m in rawMsgs do
      let txt ← m.data.toString
      if m.severity == .error then
        hasError := true
        if isResourceLimitMsg txt then
          hasResourceLimit := true
      if m.severity == .warning && hasSubstr txt "uses 'sorry'" then
        hasSorryWarning := true
      msgJsons := msgJsons.push (← messageToJson m)

    let baseKEnv := baseEnv.checked.get
    let candKEnv := finalCmdState.env.checked.get
    let hasSorry := hasSorryWarning || deltaUsesSorry baseKEnv candKEnv

    let mut missingTarget? : Option Name := none
    for tn in targetNames do
      let inDelta := (baseKEnv.find? tn).isNone && (candKEnv.constants.map₂.find? tn).isSome
      if !inDelta then
        missingTarget? := some tn
        break

    let fastReject? : Option String :=
      if hasResourceLimit then some "resource_limit"
      else if hasError then some "elab_error"
      else if hasSorry then some "sorry_detected"
      else if let some tn := missingTarget? then some s!"target_missing:{tn}"
      else none

    let shouldExport := fastReject?.isNone || exportAlways
    let mut extra : List (String × Json) := []
    let mut tier1Passed := fastReject?.isNone
    if shouldExport then
      match exportDeltaJson baseEnv finalCmdState.env with
      | .ok (expJson, declCount, exprCount, forbidden) =>
        extra := extra ++ [
          ("delta_decls", Json.num declCount),
          ("delta_exprs", Json.num exprCount),
          ("forbidden_attrs_count", Json.num forbidden.size),
          ("export", expJson)
        ]
      | .error expErr =>
        tier1Passed := false
        extra := extra ++ [("export_error", Json.str expErr)]

    let mut fields : List (String × Json) := [
      ("ok", Json.bool true),
      ("op", Json.str "elab_export"),
      ("tier1_passed", Json.bool tier1Passed),
      ("resource_limit", Json.bool hasResourceLimit),
      ("messages", Json.arr msgJsons),
      ("heartbeats", Json.num heartbeats),
      ("tier1_ms", Json.num elapsedMs)
    ]
    if let some r := fastReject? then
      fields := fields ++ [("fast_reject_reason", Json.str r)]
    fields := fields ++ extra
    if let some r := rid? then
      fields := fields ++ [("rid", Json.str r)]
    return Json.mkObj fields

private partial def loop (baseEnv : Environment) (baseImports : Array String)
    (stdin out : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    return ()
  let trimmed := line.trimAscii.toString
  if trimmed.isEmpty then
    loop baseEnv baseImports stdin out
  else
    let resp ← match Json.parse trimmed with
      | .error e =>
        let rid? := extractRidBestEffort trimmed
        pure <| Json.mkObj ([
          ("ok", Json.bool false),
          ("error", Json.str s!"json_parse_error:{e}")
        ] ++ match rid? with | some r => [("rid", Json.str r)] | none => [])
      | .ok j =>
        let rid? := match j.getObjValAs? String "rid" with
          | .ok s => some s
          | .error _ => none
        let op := match j.getObjValAs? String "op" with
          | .ok s => s
          | .error _ => ""
        match op with
        | "ping" =>
          pure <| Json.mkObj ([
            ("ok", Json.bool true),
            ("op", Json.str "ping"),
            ("base_imports", Json.arr (baseImports.map Json.str))
          ] ++ match rid? with | some r => [("rid", Json.str r)] | none => [])
        | "elab_export" =>
          runElabExport baseEnv j rid?
        | _ =>
          pure <| Json.mkObj ([
            ("ok", Json.bool false),
            ("error", Json.str s!"unknown_op:{op}")
          ] ++ match rid? with | some r => [("rid", Json.str r)] | none => [])
    writeJsonLine out resp
    loop baseEnv baseImports stdin out

unsafe def runMain (args : List String) : IO Unit := do
  if args.contains "--capabilities" then
    let out ← IO.getStdout
    writeJsonLine out <| Json.mkObj [
      ("leancheck_tier1", Json.bool true),
      ("ndjson", Json.bool true),
      ("ephemeral", Json.bool true),
      ("leak_env", Json.bool true),
      ("rid", Json.bool true),
      ("heartbeats", Json.bool true),
      ("protocol", Json.str protocolVersion)
    ]
    IO.Process.exit 0

  Lean.initSearchPath (← Lean.findSysroot)
  Lean.enableInitializersExecution
  let importsCsv := (getFlagValue args "--imports").getD "Init"
  let imports := parseImportsCsv importsCsv
  let useLeakEnv := args.contains "--leak-env"
  let headerSrc := String.intercalate "\n" (imports.toList.map fun i => s!"import {i.module}") ++ "\n"
  let inputCtx := Parser.mkInputContext headerSrc "<base-header>"
  let (header, _, headerMsgs) ← Parser.parseHeader inputCtx
  let (baseEnv, headerMsgs) ← Elab.processHeader header {} headerMsgs inputCtx (leakEnv := useLeakEnv)
  if headerMsgs.hasErrors then
    let mut errs := ""
    for m in headerMsgs.toList do
      errs := errs ++ (← m.data.toString) ++ "\n"
    throw <| IO.userError s!"base_import_failed:\n{errs}"

  let stdin ← IO.getStdin
  let out ← openOutputStream (getFlagValue args "--result-fd")
  let baseImportNames := imports.map fun i => i.module.toString
  loop baseEnv baseImportNames stdin out
  IO.Process.exit 0

end LeanRL.Tier1

unsafe def main (args : List String) : IO Unit :=
  LeanRL.Tier1.runMain args
