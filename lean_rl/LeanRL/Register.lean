import Lean
import LeanRL.Protocol
import LeanRL.Exporter

namespace LeanRL.Register

open Lean Elab

private def defaultRegisterMaxHeartbeats : Nat := 2000000
private def maxRegisterHeartbeats : Nat := 10000000

private def mkErr (msg : String) (rid? : Option String) : Json :=
  withRid [("ok", Json.bool false), ("error", Json.str msg)] rid?

private partial def unwrapLamMDataCheckingTypes : Expr → Option Expr
  | .mdata _ b => unwrapLamMDataCheckingTypes b
  | .lam _ ty b _ =>
    if ty.getUsedConstantsAsSet.contains ``sorryAx then none
    else unwrapLamMDataCheckingTypes b
  | e => some e

private partial def unpackAppNoMData (e : Expr) (revArgs : Array Expr := #[]) : Expr × Array Expr :=
  match stripMData e with
  | .app f a => unpackAppNoMData f (revArgs.push a)
  | fn => (fn, revArgs.reverse)

private def isBareSorryExpr (e : Expr) : Bool :=
  let (fn, args) := unpackAppNoMData e
  if !fn.isConstOf ``sorryAx then false
  else if args.size == 2 then
    !args[0]!.getUsedConstantsAsSet.contains ``sorryAx &&
    !args[1]!.getUsedConstantsAsSet.contains ``sorryAx
  else if args.size == 3 then
    match stripMData args[0]! with
    | .forallE _ dom _ _ =>
      (stripMData dom).isConstOf ``Lean.Name &&
      !args[0]!.getUsedConstantsAsSet.contains ``sorryAx &&
      !args[1]!.getUsedConstantsAsSet.contains ``sorryAx &&
      !args[2]!.hasLooseBVars &&
      !args[2]!.getUsedConstantsAsSet.contains ``sorryAx
    | _ => false
  else
    false

private def isDirectSorryHole (ci : ConstantInfo) : Bool :=
  match ci with
  | .defnInfo dv =>
    dv.safety == .safe && match unwrapLamMDataCheckingTypes dv.value with
      | some body => isBareSorryExpr body
      | none => false
  | _ => false

private def posLe (a b : Position) : Bool :=
  a.line < b.line || (a.line == b.line && a.column <= b.column)

private def posLt (a b : Position) : Bool :=
  a.line < b.line || (a.line == b.line && a.column < b.column)

private def rangeStrictlyInside (inner outer : DeclarationRange) : Bool :=
  posLe outer.pos inner.pos &&
  posLe inner.endPos outer.endPos &&
  (posLt outer.pos inner.pos || posLt inner.endPos outer.endPos)

private def isExampleNameSuffix : Name → Bool
  | .str _ "_example" => true
  | n => n == `_example

private def isGenuineExampleDecl (code : String) (fm : FileMap) (n : Name) (dr : DeclarationRanges) : Bool :=
  if n.hasMacroScopes then true
  else if !isExampleNameSuffix n then false
  else
    let sel := ((fm.ofPosition dr.selectionRange.pos).extract code (fm.ofPosition dr.selectionRange.endPos)).trimAscii.toString
    sel == "example" || !(sel.endsWith "_example" || sel.endsWith "_example»")

private def isStrictlyNestedInAny (ranges : Std.HashMap Name DeclarationRange)
    (parents : Array (Name × DeclarationRange)) (n : Name) : Bool :=
  match ranges[n]? with
  | none => false
  | some r => parents.any fun (pn, pr) => pn != n && rangeStrictlyInside r pr

private def parseRequestedTargets (j : Json) : Except String (Array (Name × String × Bool)) := do
  match j.getObjVal? "targets" with
  | .error _ | .ok .null => return #[]
  | .ok (.arr arr) =>
    arr.mapM fun tj => do
      let nameVal ← (tj.getObjVal? "name").mapError fun _ => "missing_target_name"
      let nm ← parseNameJson nameVal
      if nm.isAnonymous then throw "anonymous_target_name"
      let kind ← normalizeKindString ((tj.getObjValAs? String "kind").toOption.getD "thm")
      return (nm, kind, (tj.getObjValAs? Bool "allow_negation").toOption.getD false)
  | .ok _ => throw "invalid_targets_field"

private def parseRequestedLockedDefs (j : Json) : Except String (Option (Array Name)) := do
  match j.getObjVal? "locked_defs" with
  | .error _ | .ok .null => return none
  | .ok (.arr arr) =>
    let mut out : Array Name := #[]
    for el in arr do
      let nm ← parseNameJson el
      if !nm.isAnonymous then out := out.push nm
    return some out
  | .ok _ => throw "invalid_locked_defs_field"

private def parseAllowedAxioms (j : Json) : Except String (Array Name) := do
  match j.getObjVal? "allowed_axioms" with
  | .error _ | .ok .null => return defaultAllowedAxioms
  | .ok (.arr arr) =>
    arr.mapM fun el => do
      let nm ← parseNameJson el
      if isNeverAllowedAxiom nm then throw s!"forbidden_allowed_axiom:{nm}"
      return nm
  | .ok _ => throw "invalid_allowed_axioms_field"

private def validateTargetConstant (baseKEnv : Kernel.Environment)
    (allowOpaque allowDefHoles : Bool)
    (tn : Name) (kind : String) (allowNeg : Bool) (ci : ConstantInfo) :
    Except String TargetDeclSpec := do
  if (baseKEnv.find? tn).isSome then throw s!"target_collides_with_base:{tn}"
  if constKindTag ci != kind then
    throw s!"target_kind_mismatch:{tn}:expected={kind}:got={constKindTag ci}"
  if ci.isUnsafe then throw s!"target_unsafe_forbidden:{tn}"
  if ci.isPartial then throw s!"target_partial_forbidden:{tn}"
  validateTargetKindAdmissible allowOpaque tn kind
  if ci.type.getUsedConstantsAsSet.contains ``sorryAx then
    throw s!"target_type_uses_sorry:{tn}"
  if kind == "defn" && isDirectSorryHole ci && !allowDefHoles then
    throw s!"def_holes_not_allowed:{tn}"
  if allowNeg && kind != "thm" then
    throw s!"allow_negation_forbidden_with_holes_or_def_target:{tn}"
  return { name := tn, kind, levelParams := ci.levelParams, type := ci.type, allowNegation := allowNeg }

private def validateMandatorySpecBaseClosure (baseKEnv : Kernel.Environment)
    (allowedAxioms : Array Name)
    (targets openHoles : Array TargetDeclSpec)
    (lockedDefs : Array ConstantInfo) : Except String Unit := do
  let allowedSet : Std.HashSet Name := allowedAxioms.foldl (init := {}) fun s a => s.insert a
  let mut work : Array Name := #[]
  let mut visited : Std.HashSet Name := {}
  let seedDeps :=
    (targets ++ openHoles).foldl (init := #[]) (fun acc t => acc ++ t.type.getUsedConstants) ++
    lockedDefs.foldl (init := #[]) (fun acc ld => acc ++ collectConstantUsedNames ld)
  for dep in seedDeps do
    if isPreReplayForbiddenConst dep then throw s!"spec_uses_forbidden_primitive:{dep}"
    if !visited.contains dep && (baseKEnv.find? dep).isSome then
      visited := visited.insert dep
      work := work.push dep
  while !work.isEmpty do
    let cur := work.back!
    work := work.pop
    if isPreReplayForbiddenConst cur then throw s!"spec_uses_forbidden_primitive:{cur}"
    if let some ci := baseKEnv.find? cur then
      if let .axiomInfo _ := ci then
        if isNeverAllowedAxiom cur || !allowedSet.contains cur then
          throw s!"spec_requires_disallowed_axiom:{cur}"
      for dep in collectConstantUsedNames ci do
        if !visited.contains dep then
          if isPreReplayForbiddenConst dep then throw s!"spec_uses_forbidden_primitive:{dep}"
          if (baseKEnv.find? dep).isSome then
            visited := visited.insert dep
            work := work.push dep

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
  let topAllowNeg := (j.getObjValAs? Bool "allow_negation").toOption.getD false
  let reqHbRaw := (j.getObjValAs? Nat "max_heartbeats").toOption.getD defaultRegisterMaxHeartbeats
  let reqHb := if reqHbRaw == 0 then defaultRegisterMaxHeartbeats else Nat.min reqHbRaw maxRegisterHeartbeats

  let reqTargets ← match parseRequestedTargets j with | .ok ts => pure ts | .error e => return mkErr e rid?
  let reqLocked? ← match parseRequestedLockedDefs j with | .ok ls => pure ls | .error e => return mkErr e rid?
  let allowedAxioms ← match parseAllowedAxioms j with | .ok axs => pure axs | .error e => return mkErr e rid?

  let optsJson? := (j.getObjVal? "options").toOption
  let hasExplicitMaxHb := match optsJson? with | some (.obj kvs) => kvs.contains "maxHeartbeats" | _ => false
  let mut opts ← match ← applyOptionsJsonStrictIO (({} : Options).setBool `autoImplicit false) optsJson? with
    | .ok o => pure o
    | .error e => return mkErr e rid?
  opts := (Elab.async.set opts false).setBool `debug.skipKernelTC false
  let candHb := opts.get `maxHeartbeats reqHb
  let effectiveHb := if candHb == 0 then reqHb else Nat.min reqHb candHb
  if hasExplicitMaxHb then opts := opts.set `maxHeartbeats effectiveHb
  let elabOpts := opts.set `maxHeartbeats effectiveHb

  resetKernelHeartbeat
  IO.setNumHeartbeats 0

  let inputCtx := Parser.mkInputContext code "<challenge>"
  let elabRes : Except String Frontend.State ← try
    let (_, st) ← IO.FS.withIsolatedStreams (isolateStderr := true) do
      Elab.IO.processCommands inputCtx {} (Command.mkState baseEnv {} elabOpts)
    pure (.ok st)
  catch ex =>
    pure (.error ex.toString)

  let finalCmdState ← match elabRes with
    | .error e => return mkErr s!"challenge_elab_exception:{e}" rid?
    | .ok st => pure st.commandState

  let mut errs : Array String := #[]
  for m in finalCmdState.messages.toList do
    if m.severity == .error then errs := errs.push (← m.data.toString)
  if !errs.isEmpty then
    return mkErr s!"challenge_elab_error:{String.intercalate "; " errs.toList}" rid?

  let baseKEnv := baseEnv.checked.get
  let deltaArr := extractDeltaConstants baseKEnv finalCmdState.env.checked.get
  let mut deltaMap : Std.HashMap Name ConstantInfo := {}
  let mut deltaNames : Std.HashSet Name := {}
  for (n, ci) in deltaArr do
    deltaMap := deltaMap.insert n ci
    deltaNames := deltaNames.insert n

  let forbiddenAttrs := detectForbiddenAttrs baseEnv finalCmdState.env deltaNames
  if !forbiddenAttrs.isEmpty then
    let a := forbiddenAttrs[0]!
    return mkErr s!"challenge_forbidden_attr:{a.attr}:{a.name}" rid?

  for ax in allowedAxioms do
    if isNeverAllowedAxiom ax then return mkErr s!"forbidden_allowed_axiom:{ax}" rid?
    match baseKEnv.find? ax with
    | some (.axiomInfo _) => pure ()
    | _ => return mkErr s!"unknown_allowed_axiom:{ax}" rid?

  let mut sourceRanges : Std.HashMap Name DeclarationRange := {}
  for (n, _) in deltaArr do
    if !n.hasMacroScopes then
      if let some dr := Lean.declRangeExt.find? finalCmdState.env n then
        if !isGenuineExampleDecl code inputCtx.fileMap n dr then
          sourceRanges := sourceRanges.insert n dr.range
  let allSourceRanges := sourceRanges.toArray

  let mut targetSpecs : Array TargetDeclSpec := #[]
  let mut targetNameSet : Std.HashSet Name := {}
  if reqTargets.isEmpty then
    for (n, ci) in deltaArr do
      if sourceRanges.contains n && !isStrictlyNestedInAny sourceRanges allSourceRanges n then
        let tag := constKindTag ci
        if tag == "thm" || (ci.isUnsafe && tag == "defn" && ci.type.getUsedConstantsAsSet.contains ``sorryAx) then
          match validateTargetConstant baseKEnv allowOpaque allowDefHoles n "thm" topAllowNeg ci with
          | .error err => return mkErr err rid?
          | .ok tSpec => targetSpecs := targetSpecs.push tSpec; targetNameSet := targetNameSet.insert n
  else
    for (tn, kind, allowNeg) in reqTargets do
      if (baseKEnv.find? tn).isSome then return mkErr s!"target_collides_with_base:{tn}" rid?
      let some ci := deltaMap[tn]? | return mkErr s!"target_not_found_in_challenge:{tn}" rid?
      match validateTargetConstant baseKEnv allowOpaque allowDefHoles tn kind allowNeg ci with
      | .error err => return mkErr err rid?
      | .ok tSpec => targetSpecs := targetSpecs.push tSpec; targetNameSet := targetNameSet.insert tn

  if targetSpecs.isEmpty then return mkErr "no_targets_found_in_challenge" rid?

  -- Index recursors by inductive family so locking an inductive also locks its recursors.
  let mut recsByInduct : Std.HashMap Name (Array Name) := {}
  for (n, ci) in deltaArr do
    if let .recInfo rv := ci then
      for indName in rv.all do
        recsByInduct := recsByInduct.insert indName ((recsByInduct[indName]?.getD #[]).push n)

  let mut targetRanges : Array (Name × DeclarationRange) := #[]
  for tn in targetNameSet.toList do
    if let some r := sourceRanges[tn]? then targetRanges := targetRanges.push (tn, r)

  let mut topHoleRoots : Std.HashSet Name := {}
  for (n, ci) in deltaArr do
    if !targetNameSet.contains n && sourceRanges.contains n
        && !isStrictlyNestedInAny sourceRanges targetRanges n && isDirectSorryHole ci then
      topHoleRoots := topHoleRoots.insert n

  let mut excludedRanges := targetRanges
  for h in topHoleRoots.toList do
    if let some r := sourceRanges[h]? then excludedRanges := excludedRanges.push (h, r)

  let mut worklist : Array Name := targetSpecs.foldl (init := #[]) fun acc t => acc ++ t.type.getUsedConstants
  let mut explicitLockedSet : Std.HashSet Name := {}
  match reqLocked? with
  | some names =>
    for ln in names do
      if targetNameSet.contains ln then return mkErr s!"locked_def_overlaps_target:{ln}" rid?
      if (deltaMap[ln]?).isNone && (baseKEnv.find? ln).isNone then return mkErr s!"locked_def_not_found:{ln}" rid?
      explicitLockedSet := explicitLockedSet.insert ln
      worklist := worklist.push ln
  | none =>
    for h in topHoleRoots.toList do worklist := worklist.push h
    for (n, _) in deltaArr do
      if !targetNameSet.contains n && !topHoleRoots.contains n
          && sourceRanges.contains n && !isStrictlyNestedInAny sourceRanges excludedRanges n then
        worklist := worklist.push n

  let mut visited : Std.HashSet Name := {}
  let mut lockedDefs : Array ConstantInfo := #[]
  let mut openHoles : Array TargetDeclSpec := #[]

  while !worklist.isEmpty do
    let c := worklist.back!
    worklist := worklist.pop
    if visited.contains c || targetNameSet.contains c then continue
    visited := visited.insert c
    if let some ci := deltaMap[c]? then
      if isDirectSorryHole ci && !explicitLockedSet.contains c then
        if !allowDefHoles then return mkErr s!"def_holes_not_allowed:{c}" rid?
        openHoles := openHoles.push { name := c, kind := constKindTag ci, levelParams := ci.levelParams, type := ci.type, allowNegation := false }
        for dep in ci.type.getUsedConstants do
          if !visited.contains dep then worklist := worklist.push dep
      else
        if let .error err := validateLockedDeclPolicy allowOpaque c ci then return mkErr err rid?
        lockedDefs := lockedDefs.push ci
        for dep in collectConstantUsedNames ci do
          if !visited.contains dep then worklist := worklist.push dep
        if let .inductInfo iv := ci then
          for rel in iv.all ++ iv.ctors ++ (recsByInduct[c]?.getD #[]).toList do
            if !visited.contains rel then worklist := worklist.push rel
    else if let some baseCi := baseKEnv.find? c then
      if let some reqNames := reqLocked? then
        if reqNames.contains c then lockedDefs := lockedDefs.push baseCi

  if !openHoles.isEmpty || targetSpecs.any (·.kind == "defn") then
    for t in targetSpecs do
      if t.allowNegation then return mkErr s!"allow_negation_forbidden_with_holes_or_def_target:{t.name}" rid?

  if let .error depErr := validateMandatorySpecBaseClosure baseKEnv allowedAxioms targetSpecs openHoles lockedDefs then
    return mkErr depErr rid?

  lockedDefs := lockedDefs.qsort fun a b => Name.quickLt a.name b.name
  openHoles := openHoles.qsort fun a b => Name.quickLt a.name b.name

  let effOptsJson := optionsToJson opts
  let reg : RegisteredTarget := {
    problemId, specDigest, targets := targetSpecs, lockedDefs, openHoles,
    allowedAxioms, allowOpaque, hasDefHoles := !openHoles.isEmpty, optionsJson := some effOptsJson
  }
  match encodeTargetSpec reg with
  | .error e => return mkErr s!"encode_target_spec_failed:{e}" rid?
  | .ok specJson =>
    return withRid [
      ("ok", Json.bool true),
      ("op", Json.str "compile_target"),
      ("problem_id", Json.str problemId),
      ("targets", Json.arr (targetSpecs.map targetSummaryJson)),
      ("locked_defs", Json.arr (lockedDefs.map (Json.str ∘ formatNameStrict ∘ ConstantInfo.name))),
      ("open_holes", Json.arr (openHoles.map (Json.str ∘ formatNameStrict ∘ TargetDeclSpec.name))),
      ("has_def_holes", Json.bool (!openHoles.isEmpty)),
      ("allowed_axioms", Json.arr (allowedAxioms.map (Json.str ∘ formatNameStrict))),
      ("allow_opaque", Json.bool allowOpaque),
      ("effective_options", effOptsJson),
      ("spec", specJson)
    ] rid?

private partial def loop (baseEnv : Environment) (baseImports : Array String)
    (importedModNames : Array Name)
    (reader : BoundedLineReader) (out : IO.FS.Stream) : IO Unit := do
  match ← readLineBounded reader maxFrameBytes with
  | none => return ()
  | some (.error readErr) =>
    writeJsonLine out (mkErr readErr none)
    loop baseEnv baseImports importedModNames reader out
  | some (.ok line) =>
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then
      loop baseEnv baseImports importedModNames reader out
    else
      let resp ← match precheckJsonLine trimmed maxFrameBytes maxJsonNesting with
        | .error preErr => pure (mkErr preErr (extractRidBestEffort trimmed))
        | .ok () =>
          match Json.parse trimmed with
          | .error e => pure (mkErr s!"json_parse_error:{e}" (extractRidBestEffort trimmed))
          | .ok j =>
            let rid? := (j.getObjValAs? String "rid").toOption
            let op := (j.getObjValAs? String "op").toOption.getD ""
            match op with
            | "ping" =>
              let extraPaths ← if (j.getObjValAs? Bool "include_olean_paths").toOption.getD false then
                pure [("olean_paths", ← collectImportedOLeanPathsJson importedModNames)]
              else pure []
              pure (mkPingResp baseImports rid? extraPaths)
            | "compile_target" => handleCompileTarget baseEnv j rid?
            | _ => pure (mkErr s!"unknown_op:{op}" rid?)
      writeJsonLine out resp
      loop baseEnv baseImports importedModNames reader out

unsafe def runMain (args : List String) : IO Unit := do
  if args.contains "--capabilities" then
    writeJsonLine (← IO.getStdout) <| Json.mkObj [
      ("leancheck_register", Json.bool true), ("ndjson", Json.bool true),
      ("rid", Json.bool true), ("protocol", Json.str protocolVersion)
    ]
    IO.Process.exit 0
  let (baseEnv, imports) ← loadBaseHeaderEnv args "<register-header>"
  loop baseEnv (imports.map (·.module.toString)) baseEnv.header.moduleNames (← mkBoundedLineReader (← IO.getStdin)) (← IO.getStdout)
  IO.Process.exit 0

end LeanRL.Register

unsafe def main (args : List String) : IO Unit :=
  LeanRL.Register.runMain args
