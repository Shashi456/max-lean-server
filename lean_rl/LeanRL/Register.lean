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

private partial def unwrapLamMData : Expr → Expr
  | .mdata _ b => unwrapLamMData b
  | .lam _ _ b _ => unwrapLamMData b
  | e => e

private def isDirectSorryHole (ci : ConstantInfo) : Bool :=
  match ci with
  | .defnInfo dv =>
    if dv.safety != .safe then false
    else
      let body := unwrapLamMData dv.value
      body.getAppFn.isConstOf ``sorryAx
  | _ => false

private def hasAncestorIn (n : Name) (roots : Std.HashSet Name) : Bool :=
  match n with
  | .anonymous => false
  | .str p _ | .num p _ =>
    if roots.contains p then true
    else hasAncestorIn p roots

private def isAllDigits (cs : List Char) : Bool :=
  !cs.isEmpty && cs.all fun c => '0' ≤ c && c ≤ '9'

private def isAuxHelperName (deltaNames : Std.HashSet Name) (n : Name) : Bool :=
  if n.hasMacroScopes || n == `_example then true
  else
    let userN := privateToUserName n
    let underDelta := hasAncestorIn n deltaNames || hasAncestorIn userN deltaNames
    if !underDelta then
      match n with
      | .str _ "_example" => true
      | _ => false
    else
      n.isInternalDetail ||
      match n with
      | .str _ s =>
        s == "_example" || s.startsWith "_aux" || s.startsWith "_proof_" ||
        s.startsWith "_sunfold" || s.startsWith "_default" ||
        s.startsWith "_closed_" || s.startsWith "_lambda_" ||
        s == "eq_def" || s == "eq_unfold" || s == "splitter" || s == "congr_simp" ||
        (s.startsWith "eq_" && isAllDigits (s.toList.drop 3)) ||
        (s.startsWith "match_" && isAllDigits (s.toList.drop 6)) ||
        s == "below" || s == "brecOn" || s == "binductionOn" ||
        s == "noConfusion" || s == "noConfusionType" || s == "ctorIdx" || s == "ctorElim" ||
        s == "ctorElimType" || s == "casesOn" || s == "recOn" || s == "sizeOf_spec"
      | _ => false

private def validateLockedDeltaDecl (allowOpaque : Bool) (c : Name) (ci : ConstantInfo) : Except String Unit := do
  if ci.isUnsafe then throw s!"locked_decl_unsafe:{c}"
  if ci.isPartial then throw s!"locked_decl_partial:{c}"
  match ci with
  | .axiomInfo _ => throw s!"locked_decl_axiom_forbidden:{c}"
  | .quotInfo _ => throw s!"locked_decl_quot_forbidden:{c}"
  | .opaqueInfo _ =>
    if !allowOpaque then throw s!"locked_decl_opaque_forbidden:{c}"
  | _ => pure ()
  if (collectConstantUsedNames ci).contains ``sorryAx then
    throw s!"locked_decl_uses_sorry:{c}"

private def parseRequestedTargets (j : Json) : Except String (Array (Name × String × Bool)) := do
  match j.getObjVal? "targets" with
  | .error _ | .ok .null => return #[]
  | .ok (.arr arr) =>
    let mut out : Array (Name × String × Bool) := #[]
    for tj in arr do
      let nameVal ← match tj.getObjVal? "name" with
        | .ok v => pure v
        | .error _ => throw "missing_target_name"
      let nm ← parseNameJson nameVal
      if nm.isAnonymous then throw "anonymous_target_name"
      let kStr := (tj.getObjValAs? String "kind").toOption.getD "thm"
      let kind ← normalizeKindString kStr
      let allowNeg := (tj.getObjValAs? Bool "allow_negation").toOption.getD false
      out := out.push (nm, kind, allowNeg)
    return out
  | .ok _ => throw "invalid_targets_field"

private def parseRequestedLockedDefs (j : Json) : Except String (Option (Array Name)) := do
  match j.getObjVal? "locked_defs" with
  | .error _ | .ok .null => return none
  | .ok (.arr arr) =>
    let mut out : Array Name := #[]
    for el in arr do
      let nm ← parseNameJson el
      if !nm.isAnonymous then
        out := out.push nm
    return some out
  | .ok _ => throw "invalid_locked_defs_field"

private def parseAllowedAxioms (j : Json) : Except String (Array Name) := do
  match j.getObjVal? "allowed_axioms" with
  | .error _ | .ok .null => return defaultAllowedAxioms
  | .ok (.arr arr) =>
    let mut out : Array Name := #[]
    for el in arr do
      let nm ← parseNameJson el
      if isNeverAllowedAxiom nm then
        throw s!"forbidden_allowed_axiom:{nm}"
      out := out.push nm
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
  let allowDefHoles := (j.getObjValAs? Bool "allow_def_holes").toOption.getD false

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
  let optsJson? := (j.getObjVal? "options").toOption
  opts ← match applyOptionsJsonStrict opts optsJson? with
    | .ok o => pure o
    | .error e => return mkErr e rid?
  opts := Elab.async.set opts false
  opts := opts.setBool `debug.skipKernelTC false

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
    if isNeverAllowedAxiom ax then
      return mkErr s!"forbidden_allowed_axiom:{ax}" rid?
    match baseKEnv.find? ax with
    | some (.axiomInfo _) => pure ()
    | _ => return mkErr s!"unknown_allowed_axiom:{ax}" rid?

  let mut deltaNames : Std.HashSet Name := {}
  let mut thmNames : Std.HashSet Name := {}
  let mut thmBodyRefs : Std.HashSet Name := {}
  for (n, ci) in deltaArr do
    deltaNames := deltaNames.insert n
    if let .thmInfo tv := ci then
      thmNames := thmNames.insert n
      for used in tv.value.getUsedConstants do
        thmBodyRefs := thmBodyRefs.insert used

  let mut targetSpecs : Array TargetDeclSpec := #[]
  let mut targetNameSet : Std.HashSet Name := {}
  if reqTargets.isEmpty then
    for (n, ci) in deltaArr do
      if let .thmInfo tv := ci then
        let thmUsesSorry := tv.value.getUsedConstantsAsSet.contains ``sorryAx
        -- Exclude only proof-body-hoisted helpers (e.g. `let rec go` inside a theorem's proof),
        -- never standalone user-declared sub-theorems.
        let hoistedProofHelper := !thmUsesSorry && hasAncestorIn n thmNames && thmBodyRefs.contains n
        if !isAuxHelperName deltaNames n && !hoistedProofHelper then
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
      if kind == "defn" && isDirectSorryHole ci && !allowDefHoles then
        return mkErr s!"def_holes_not_allowed:{tn}" rid?
      targetSpecs := targetSpecs.push {
        name := tn, kind, levelParams := ci.levelParams, type := ci.type, allowNegation := allowNeg
      }
      targetNameSet := targetNameSet.insert tn

  if targetSpecs.isEmpty then
    return mkErr "no_targets_found_in_challenge" rid?

  -- Index recursors by inductive family so locking an inductive also locks its recursors.
  let mut recsByInduct : Std.HashMap Name (Array Name) := {}
  for (n, ci) in deltaArr do
    if let .recInfo rv := ci then
      for indName in rv.all do
        let prev := recsByInduct[indName]?.getD #[]
        recsByInduct := recsByInduct.insert indName (prev.push n)

  let mut topHoleRoots : Std.HashSet Name := {}
  for (n, ci) in deltaArr do
    if !targetNameSet.contains n && !isAuxHelperName deltaNames n && !hasAncestorIn n targetNameSet && isDirectSorryHole ci then
      topHoleRoots := topHoleRoots.insert n

  let mut excludedRoots : Std.HashSet Name := targetNameSet
  for h in topHoleRoots.toList do
    excludedRoots := excludedRoots.insert h

  let mut worklist : Array Name := #[]
  for t in targetSpecs do
    for dep in t.type.getUsedConstants do
      worklist := worklist.push dep

  let mut explicitLockedSet : Std.HashSet Name := {}
  match reqLocked? with
  | some names =>
    for ln in names do
      if targetNameSet.contains ln then
        return mkErr s!"locked_def_overlaps_target:{ln}" rid?
      if (deltaMap[ln]?).isNone && (baseKEnv.find? ln).isNone then
        return mkErr s!"locked_def_not_found:{ln}" rid?
      explicitLockedSet := explicitLockedSet.insert ln
      worklist := worklist.push ln
  | none =>
    for h in topHoleRoots.toList do
      worklist := worklist.push h
    for (n, _) in deltaArr do
      if !targetNameSet.contains n && !topHoleRoots.contains n
          && !isAuxHelperName deltaNames n && !hasAncestorIn n excludedRoots then
        worklist := worklist.push n

  let mut visited : Std.HashSet Name := {}
  let mut lockedDefs : Array ConstantInfo := #[]
  let mut openHoles : Array TargetDeclSpec := #[]

  while !worklist.isEmpty do
    let c := worklist.back!
    worklist := worklist.pop
    if visited.contains c || targetNameSet.contains c then
      continue
    visited := visited.insert c
    if let some ci := deltaMap[c]? then
      if isDirectSorryHole ci && !explicitLockedSet.contains c then
        if !allowDefHoles then
          return mkErr s!"def_holes_not_allowed:{c}" rid?
        openHoles := openHoles.push {
          name := c
          kind := constKindTag ci
          levelParams := ci.levelParams
          type := ci.type
          allowNegation := false
        }
        for dep in ci.type.getUsedConstants do
          if !visited.contains dep then
            worklist := worklist.push dep
      else
        if let .error err := validateLockedDeltaDecl allowOpaque c ci then
          return mkErr err rid?
        lockedDefs := lockedDefs.push ci
        for dep in collectConstantUsedNames ci do
          if !visited.contains dep then
            worklist := worklist.push dep
        if let .inductInfo iv := ci then
          for a in iv.all do
            if !visited.contains a then worklist := worklist.push a
          for cn in iv.ctors do
            if !visited.contains cn then worklist := worklist.push cn
          for rn in recsByInduct[c]?.getD #[] do
            if !visited.contains rn then worklist := worklist.push rn
    else if let some baseCi := baseKEnv.find? c then
      if let some reqNames := reqLocked? then
        if reqNames.contains c then
          lockedDefs := lockedDefs.push baseCi

  let hasDefnTarget := targetSpecs.any fun t => t.kind == "defn"
  if !openHoles.isEmpty || hasDefnTarget then
    for t in targetSpecs do
      if t.allowNegation then
        return mkErr s!"allow_negation_forbidden_with_holes_or_def_target:{t.name}" rid?

  lockedDefs := lockedDefs.qsort fun a b => Name.quickLt a.name b.name
  openHoles := openHoles.qsort fun a b => Name.quickLt a.name b.name

  let reg : RegisteredTarget := {
    problemId
    specDigest
    targets := targetSpecs
    lockedDefs
    openHoles
    allowedAxioms
    allowOpaque
    hasDefHoles := !openHoles.isEmpty
  }
  match encodeTargetSpec reg with
  | .error e => return mkErr s!"encode_target_spec_failed:{e}" rid?
  | .ok specJson =>
    let targetSummaries := targetSpecs.map fun t =>
      Json.mkObj [
        ("name", Json.str (formatNameStrict t.name)),
        ("name_parts", nameToJsonParts t.name),
        ("kind", Json.str t.kind),
        ("level_params", Json.arr (t.levelParams.toArray.map (Json.str ·.toString))),
        ("allow_negation", Json.bool t.allowNegation)
      ]
    let lockedNames := lockedDefs.map fun ld => Json.str (formatNameStrict ld.name)
    let holeNames := openHoles.map fun h => Json.str (formatNameStrict h.name)
    let effectiveAutoImplicit := opts.getBool `autoImplicit false
    let mut effOptsObj : List (String × Json) := [("autoImplicit", Json.bool effectiveAutoImplicit)]
    if let some (.obj kvs) := optsJson? then
      for (k, v) in kvs.toList do
        if k != "autoImplicit" then
          effOptsObj := effOptsObj ++ [(k, v)]
    return Json.mkObj ([
      ("ok", Json.bool true),
      ("op", Json.str "compile_target"),
      ("problem_id", Json.str problemId),
      ("targets", Json.arr targetSummaries),
      ("locked_defs", Json.arr lockedNames),
      ("open_holes", Json.arr holeNames),
      ("has_def_holes", Json.bool (!openHoles.isEmpty)),
      ("allowed_axioms", Json.arr (allowedAxioms.map (Json.str ∘ formatNameStrict))),
      ("allow_opaque", Json.bool allowOpaque),
      ("effective_options", Json.mkObj effOptsObj),
      ("spec", specJson)
    ] ++ match rid? with | some r => [("rid", Json.str r)] | none => [])

private partial def loop (baseEnv : Environment) (baseImports : Array String)
    (reader : BoundedLineReader) (out : IO.FS.Stream) : IO Unit := do
  match ← readLineBounded reader maxFrameBytes with
  | none => return ()
  | some (.error readErr) =>
    writeJsonLine out (mkErr readErr none)
    loop baseEnv baseImports reader out
  | some (.ok line) =>
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then
      loop baseEnv baseImports reader out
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
      loop baseEnv baseImports reader out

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

  let reader ← mkBoundedLineReader (← IO.getStdin)
  let out ← IO.getStdout
  loop baseEnv (imports.map fun i => i.module.toString) reader out
  IO.Process.exit 0

end LeanRL.Register

unsafe def main (args : List String) : IO Unit :=
  LeanRL.Register.runMain args
