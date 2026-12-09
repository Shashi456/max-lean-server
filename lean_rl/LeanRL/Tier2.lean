import Lean
import LeanRL.Protocol
import LeanRL.Exporter

namespace LeanRL.Tier2

open Lean

private def writeJsonLine (out : IO.FS.Stream) (j : Json) : IO Unit := do
  out.putStr (Json.compress j ++ "\n")
  out.flush

private def mkErrorResp (status : String) (reason : String) (rid? : Option String)
    (problemId? : Option String := none) (specDigest? : Option String := none)
    (tier2Ms : Nat := 0) : Json := Id.run do
  let mut fields : List (String × Json) := [
    ("ok", Json.bool false),
    ("status", Json.str status),
    ("reasons", Json.arr #[Json.str reason]),
    ("tier2_ms", Json.num tier2Ms)
  ]
  if let some p := problemId? then
    fields := fields ++ [("problem_id", Json.str p)]
  if let some d := specDigest? then
    fields := fields ++ [("spec_digest", Json.str d)]
  if let some r := rid? then
    fields := fields ++ [("rid", Json.str r)]
  return Json.mkObj fields

private inductive ReplayError where
  | resourceLimit (msg : String)
  | invalidExport (msg : String)
  | rejected (msg : String)

private structure ReplayState where
  env : Kernel.Environment
  remaining : NameSet := {}
  pending : NameSet := {}
  postponedCtors : NameSet := {}
  postponedRecs : NameSet := {}

private def classifyKernelException (ex : Kernel.Exception) : ReplayError :=
  match ex with
  | .deterministicTimeout => .resourceLimit "kernel_deterministic_timeout"
  | .excessiveMemory => .resourceLimit "kernel_excessive_memory"
  | .deepRecursion => .resourceLimit "kernel_deep_recursion"
  | .interrupted => .resourceLimit "kernel_interrupted"
  | .unknownConstant _ n => .invalidExport s!"unresolved_constant:{n}"
  | .alreadyDeclared _ n => .invalidExport s!"already_declared:{n}"
  | .declHasMVars _ n _ => .invalidExport s!"decl_has_mvars:{n}"
  | .declHasFVars _ n _ => .invalidExport s!"decl_has_fvars:{n}"
  | .declTypeMismatch _ d _ => .rejected s!"kernel_decl_type_mismatch:{d.getTopLevelNames}"
  | .thmTypeIsNotProp _ n _ => .rejected s!"kernel_thm_not_prop:{n}"
  | .exprTypeMismatch .. => .rejected "kernel_expr_type_mismatch"
  | .appTypeMismatch .. => .rejected "kernel_app_type_mismatch"
  | .funExpected .. => .rejected "kernel_fun_expected"
  | .typeExpected .. => .rejected "kernel_type_expected"
  | .letTypeMismatch _ _ n _ _ => .rejected s!"kernel_let_type_mismatch:{n}"
  | .invalidProj .. => .rejected "kernel_invalid_proj"
  | .other msg => .rejected s!"kernel_error:{msg}"

private def prevalidateFamilies (deltaMap : Std.HashMap Name ConstantInfo) : Except String Unit := do
  for (n, ci) in deltaMap.toList do
    match ci with
    | .inductInfo iv =>
      if iv.all.isEmpty || !iv.all.contains n then
        throw s!"malformed_inductive_all:{n}"
      let mut seenAll : Std.HashSet Name := {}
      for a in iv.all do
        if seenAll.contains a then throw s!"duplicate_inductive_all:{a}"
        seenAll := seenAll.insert a
        match deltaMap[a]? with
        | some (.inductInfo iv') =>
          if iv'.all != iv.all || iv'.levelParams != iv.levelParams || iv'.numParams != iv.numParams then
            throw s!"inconsistent_mutual_inductive:{a}"
        | _ => throw s!"missing_mutual_inductive:{a}"
      let mut seenCtors : Std.HashSet Name := {}
      for c in iv.ctors do
        if seenCtors.contains c then throw s!"duplicate_inductive_ctor:{c}"
        seenCtors := seenCtors.insert c
        match deltaMap[c]? with
        | some (.ctorInfo cv) =>
          if cv.induct != n then throw s!"ctor_induct_mismatch:{c}"
        | _ => throw s!"missing_inductive_ctor:{c}"
    | .ctorInfo cv =>
      match deltaMap[cv.induct]? with
      | some (.inductInfo iv) =>
        if !iv.ctors.contains n then throw s!"orphan_ctor:{n}"
      | _ => throw s!"missing_ctor_induct:{n}"
    | .recInfo rv =>
      if rv.all.isEmpty then throw s!"malformed_rec_all:{n}"
      for a in rv.all do
        match deltaMap[a]? with
        | some (.inductInfo _) => pure ()
        | _ => throw s!"missing_rec_induct:{a}"
    | _ => pure ()

private abbrev ReplayM := ReaderT (Std.HashMap Name ConstantInfo × USize × USize) (StateT ReplayState (Except ReplayError))

private def addDeclStrict (d : Declaration) : ReplayM Unit := do
  let (_, maxHb, maxRec) ← read
  let st ← get
  match st.env.addDeclCore maxHb maxRec d (cancelTk? := none) with
  | .ok env' => set { st with env := env' }
  | .error ex => throw (classifyKernelException ex)

private partial def replayConstantStrict (name : Name) : ReplayM Unit := do
  let st ← get
  if !st.remaining.contains name then
    return ()
  set { st with remaining := st.remaining.erase name, pending := st.pending.insert name }
  let (deltaMap, _, _) ← read
  let some ci := deltaMap[name]? | throw (.invalidExport s!"missing_delta_const:{name}")
  for dep in collectConstantUsedNames ci do
    if (← get).remaining.contains dep then
      replayConstantStrict dep
  if !(← get).pending.contains name then
    return ()
  match ci with
  | .defnInfo info =>
    addDeclStrict (.defnDecl info)
  | .thmInfo info =>
    if (← get).env.find? info.name |>.isSome then
      throw (.invalidExport s!"base_name_collision:{info.name}")
    addDeclStrict (.thmDecl info)
  | .opaqueInfo info =>
    addDeclStrict (.opaqueDecl info)
  | .inductInfo info =>
    let mut allInfosRev : List InductiveVal := []
    for a in info.all do
      let some (.inductInfo iv) := deltaMap[a]? | throw (.invalidExport s!"missing_mutual_induct:{a}")
      allInfosRev := iv :: allInfosRev
      modify fun s => { s with remaining := s.remaining.erase a, pending := s.pending.erase a }
    let allInfos := allInfosRev.reverse
    let mut types : List InductiveType := []
    for iv in allInfos do
      let mut ctors : List Constructor := []
      for cn in iv.ctors do
        let some (.ctorInfo cv) := deltaMap[cn]? | throw (.invalidExport s!"missing_ctor:{cn}")
        for dep in collectConstantUsedNames (.ctorInfo cv) do
          if (← get).remaining.contains dep then
            replayConstantStrict dep
        ctors := { name := cv.name, type := cv.type } :: ctors
      types := { name := iv.name, type := iv.type, ctors := ctors.reverse } :: types
    addDeclStrict (.inductDecl info.levelParams info.numParams types.reverse false)
  | .ctorInfo info =>
    modify fun s => { s with postponedCtors := s.postponedCtors.insert info.name }
  | .recInfo info =>
    modify fun s => { s with postponedRecs := s.postponedRecs.insert info.name }
  | .axiomInfo info =>
    throw (.rejected s!"candidate_axiom_forbidden:{info.name}")
  | .quotInfo info =>
    throw (.rejected s!"candidate_quot_forbidden:{info.name}")
  modify fun s => { s with pending := s.pending.erase name }

private def replayDeltaStrict (baseKEnv : Kernel.Environment)
    (deltaMap : Std.HashMap Name ConstantInfo)
    (orderedNames : Array Name)
    (maxHeartbeats maxRecDepth : Nat) : Except ReplayError Kernel.Environment := do
  let mut remaining : NameSet := {}
  for n in orderedNames do
    remaining := remaining.insert n
  let hbRaw : USize := if maxHeartbeats == 0 then 0 else (maxHeartbeats * 1000).toUSize
  let recRaw : USize := maxRecDepth.toUSize
  let act : ReplayM Kernel.Environment := do
    for n in orderedNames do
      replayConstantStrict n
    let st ← get
    let (dm, _, _) ← read
    for cn in st.postponedCtors do
      match st.env.find? cn, dm[cn]? with
      | some (.ctorInfo generated), some (.ctorInfo supplied) =>
        if !(generated == supplied) then
          throw (.rejected s!"invalid_constructor:{cn}")
      | _, _ =>
        throw (.rejected s!"missing_replayed_constructor:{cn}")
    for rn in st.postponedRecs do
      match st.env.find? rn, dm[rn]? with
      | some (.recInfo generated), some (.recInfo supplied) =>
        if !(generated == supplied) then
          throw (.rejected s!"invalid_recursor:{rn}")
      | _, _ =>
        throw (.rejected s!"missing_replayed_recursor:{rn}")
    return st.env
  let (env', _) ← (act.run (deltaMap, hbRaw, recRaw)).run { env := baseKEnv, remaining }
  return env'

private def collectBaseAxioms (baseKEnv : Kernel.Environment)
    (cacheRef : IO.Ref (Std.HashMap Name (Array Name)))
    (root : Name) : IO (Except String (Array Name)) := do
  let cache ← cacheRef.get
  if let some axs := cache[root]? then
    return .ok axs
  let mut stack : Array Name := #[root]
  let mut visited : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if visited.contains c then
      continue
    visited := visited.insert c
    if let some cachedAxs := cache[c]? then
      for ax in cachedAxs do
        axioms := axioms.insert ax
      continue
    match baseKEnv.find? c with
    | none =>
      return .error s!"unresolved_base_constant:{c}"
    | some ci =>
      if let .axiomInfo _ := ci then
        axioms := axioms.insert c
      for dep in collectConstantUsedNames ci do
        if !visited.contains dep then
          stack := stack.push dep
  let arr := axioms.toArray.qsort Name.lt
  cacheRef.modify fun m => m.insert root arr
  return .ok arr

private def checkTargetsAndLockedDefs (baseKEnv replayedKEnv : Kernel.Environment)
    (deltaMap : Std.HashMap Name ConstantInfo)
    (spec : RegisteredTarget) : Except String Unit := do
  for t in spec.targets do
    let some _ := deltaMap[t.name]? | throw s!"target_missing:{t.name}"
    let some ci := replayedKEnv.find? t.name | throw s!"target_missing_replayed:{t.name}"
    if constKindTag ci != t.kind then
      throw s!"target_kind_mismatch:{t.name}:expected={t.kind}:got={constKindTag ci}"
    if ci.levelParams != t.levelParams then
      throw s!"target_lparams_mismatch:{t.name}"
    let typeOk :=
      exprStructEq ci.type t.type ||
      (t.allowNegation && t.kind == "thm" && exprStructEq ci.type (Expr.app (Expr.const ``Not []) t.type))
    if !typeOk then
      throw s!"target_type_mismatch:{t.name}"

  for ld in spec.lockedDefs do
    let n := ld.name
    let got? := match deltaMap[n]? with
      | some ci => some ci
      | none => baseKEnv.find? n
    let some got := got? | throw s!"locked_def_missing:{n}"
    if constKindTag got != constKindTag ld then
      throw s!"locked_def_kind_mismatch:{n}"
    match ld, got with
    | .defnInfo exp, .defnInfo cand =>
      if cand.safety != .safe then throw s!"locked_def_unsafe:{n}"
      if cand.levelParams != exp.levelParams then throw s!"locked_def_lparams_mismatch:{n}"
      if !exprStructEq cand.type exp.type then throw s!"locked_def_type_mismatch:{n}"
      if !exprStructEq cand.value exp.value then throw s!"locked_def_body_mismatch:{n}"
    | .inductInfo exp, .inductInfo cand =>
      if cand.isUnsafe || cand.levelParams != exp.levelParams || cand.numParams != exp.numParams
          || cand.numIndices != exp.numIndices || cand.ctors != exp.ctors
          || !exprStructEq cand.type exp.type then
        throw s!"locked_induct_mismatch:{n}"
    | .ctorInfo exp, .ctorInfo cand =>
      if cand.isUnsafe || cand.levelParams != exp.levelParams || cand.induct != exp.induct
          || cand.cidx != exp.cidx || cand.numParams != exp.numParams
          || cand.numFields != exp.numFields || !exprStructEq cand.type exp.type then
        throw s!"locked_ctor_mismatch:{n}"
    | _, _ =>
      if got.levelParams != ld.levelParams || !exprStructEq got.type ld.type then
        throw s!"locked_decl_mismatch:{n}"

private def verifyCompleteClosure (baseKEnv replayedKEnv : Kernel.Environment)
    (deltaMap : Std.HashMap Name ConstantInfo)
    (baseCacheRef : IO.Ref (Std.HashMap Name (Array Name)))
    (spec : RegisteredTarget) : IO (Except (String × String) (Array Name)) := do
  let allowedSet : Std.HashSet Name := spec.allowedAxioms.foldl (init := {}) fun s a => s.insert a
  let mut worklist : Array Name := #[]
  for t in spec.targets do
    worklist := worklist.push t.name
  for ld in spec.lockedDefs do
    worklist := worklist.push ld.name

  let mut visited : Std.HashSet Name := {}
  let mut foundAxioms : Std.HashSet Name := {}

  while !worklist.isEmpty do
    let c := worklist.back!
    worklist := worklist.pop
    if visited.contains c then
      continue
    visited := visited.insert c

    if let some ci := deltaMap[c]? then
      if ci.isUnsafe then
        return .error ("rejected", s!"unsafe_in_closure:{c}")
      if ci.isPartial then
        return .error ("rejected", s!"partial_in_closure:{c}")
      match ci with
      | .axiomInfo _ =>
        return .error ("rejected", s!"candidate_axiom_in_closure:{c}")
      | .opaqueInfo _ =>
        if !spec.allowOpaque then
          return .error ("rejected", s!"opaque_in_closure:{c}")
      | _ => pure ()
      match replayedKEnv.find? c with
      | none =>
        return .error ("invalid_export", s!"unresolved_constant:{c}")
      | some replayedCi =>
        for dep in collectConstantUsedNames replayedCi do
          if !visited.contains dep then
            worklist := worklist.push dep
    else
      match baseKEnv.find? c with
      | none =>
        return .error ("invalid_export", s!"unresolved_constant:{c}")
      | some _ =>
        match ← collectBaseAxioms baseKEnv baseCacheRef c with
        | .error err =>
          return .error ("invalid_export", err)
        | .ok axs =>
          for ax in axs do
            foundAxioms := foundAxioms.insert ax

  for ax in foundAxioms.toList do
    if !allowedSet.contains ax then
      return .error ("rejected", s!"disallowed_axiom:{ax}")
    match baseKEnv.find? ax, replayedKEnv.find? ax with
    | some (.axiomInfo baseAx), some (.axiomInfo repAx) =>
      if !(baseAx == repAx) then
        return .error ("rejected", s!"axiom_identity_mismatch:{ax}")
    | _, _ =>
      return .error ("rejected", s!"non_base_axiom:{ax}")

  return .ok (foundAxioms.toArray.qsort Name.lt)

private def handleRegisterTarget (baseKEnv : Kernel.Environment)
    (targetsRef : IO.Ref (Std.HashMap String RegisteredTarget))
    (j : Json) (rid? : Option String) : IO Json := do
  let specJson ← match j.getObjVal? "spec" with
    | .ok v => pure v
    | .error _ => return mkErrorResp "invalid_export" "missing_spec" rid?
  let spec ← match decodeTargetSpec specJson with
    | .ok s => pure s
    | .error e => return mkErrorResp "invalid_export" e rid?
  for t in spec.targets do
    if (baseKEnv.find? t.name).isSome then
      return mkErrorResp "rejected" s!"target_collides_with_base:{t.name}" rid? (some spec.problemId)
  for ax in spec.allowedAxioms do
    match baseKEnv.find? ax with
    | some (.axiomInfo _) => pure ()
    | _ => return mkErrorResp "rejected" s!"unknown_allowed_axiom:{ax}" rid? (some spec.problemId)
  targetsRef.modify fun m => m.insert spec.problemId spec
  let mut fields : List (String × Json) := [
    ("ok", Json.bool true),
    ("op", Json.str "register_target"),
    ("problem_id", Json.str spec.problemId),
    ("spec_digest", Json.str spec.specDigest)
  ]
  if let some r := rid? then
    fields := fields ++ [("rid", Json.str r)]
  return Json.mkObj fields

private def handleCheckDelta (baseKEnv : Kernel.Environment)
    (targetsRef : IO.Ref (Std.HashMap String RegisteredTarget))
    (baseCacheRef : IO.Ref (Std.HashMap Name (Array Name)))
    (j : Json) (rid? : Option String) : IO Json := do
  let t0 ← IO.monoMsNow
  let problemId ← match j.getObjValAs? String "problem_id" with
    | .ok s => pure s
    | .error _ => return mkErrorResp "invalid_export" "missing_problem_id" rid?
  let targets ← targetsRef.get
  let some spec := targets[problemId]?
    | return mkErrorResp "rejected" s!"unknown_problem_id:{problemId}" rid? (some problemId)

  if let .ok reqDigest := j.getObjValAs? String "spec_digest" then
    if !reqDigest.isEmpty && !spec.specDigest.isEmpty && reqDigest != spec.specDigest then
      return mkErrorResp "rejected" "spec_digest_mismatch" rid? (some problemId) (some spec.specDigest)

  let exportJson ← match j.getObjVal? "export" with
    | .ok v => pure v
    | .error _ =>
      let ms := (← IO.monoMsNow) - t0
      return mkErrorResp "invalid_export" "missing_export" rid? (some problemId) (some spec.specDigest) ms

  if (Json.compress exportJson).utf8ByteSize > maxExportBytes then
    let ms := (← IO.monoMsNow) - t0
    return mkErrorResp "invalid_export" "export_too_large" rid? (some problemId) (some spec.specDigest) ms

  let decoded ← match decodeDeltaExport exportJson with
    | .ok d => pure d
    | .error e =>
      let ms := (← IO.monoMsNow) - t0
      return mkErrorResp "invalid_export" e rid? (some problemId) (some spec.specDigest) ms

  -- (a) Reject base name collisions & duplicate records BEFORE map construction
  let mut seen : Std.HashSet Name := {}
  let mut orderedNames : Array Name := Array.mkEmpty decoded.decls.size
  for (n, ci) in decoded.decls do
    if n != ci.name then
      let ms := (← IO.monoMsNow) - t0
      return mkErrorResp "invalid_export" s!"decl_key_mismatch:{n}" rid? (some problemId) (some spec.specDigest) ms
    if seen.contains n then
      let ms := (← IO.monoMsNow) - t0
      return mkErrorResp "invalid_export" s!"duplicate_declaration:{n}" rid? (some problemId) (some spec.specDigest) ms
    if (baseKEnv.find? n).isSome then
      let ms := (← IO.monoMsNow) - t0
      return mkErrorResp "invalid_export" s!"base_name_collision:{n}" rid? (some problemId) (some spec.specDigest) ms
    seen := seen.insert n
    orderedNames := orderedNames.push n

  let mut deltaMap : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in decoded.decls do
    deltaMap := deltaMap.insert n ci

  -- (b) Enforce declaration bans & inductive family completeness BEFORE kernel replay
  if !decoded.forbiddenAttrs.isEmpty then
    let a := decoded.forbiddenAttrs[0]!
    let ms := (← IO.monoMsNow) - t0
    return mkErrorResp "rejected" s!"forbidden_attr:{a.attr}:{a.name}" rid? (some problemId) (some spec.specDigest) ms

  for (n, ci) in decoded.decls do
    if ci.isUnsafe then
      let ms := (← IO.monoMsNow) - t0
      return mkErrorResp "rejected" s!"unsafe_declaration_forbidden:{n}" rid? (some problemId) (some spec.specDigest) ms
    if ci.isPartial then
      let ms := (← IO.monoMsNow) - t0
      return mkErrorResp "rejected" s!"partial_declaration_forbidden:{n}" rid? (some problemId) (some spec.specDigest) ms
    match ci with
    | .axiomInfo _ =>
      let ms := (← IO.monoMsNow) - t0
      return mkErrorResp "rejected" s!"candidate_axiom_forbidden:{n}" rid? (some problemId) (some spec.specDigest) ms
    | .quotInfo _ =>
      let ms := (← IO.monoMsNow) - t0
      return mkErrorResp "rejected" s!"candidate_quot_forbidden:{n}" rid? (some problemId) (some spec.specDigest) ms
    | .opaqueInfo _ =>
      if !spec.allowOpaque then
        let ms := (← IO.monoMsNow) - t0
        return mkErrorResp "rejected" s!"opaque_declaration_forbidden:{n}" rid? (some problemId) (some spec.specDigest) ms
    | _ => pure ()

  if let .error famErr := prevalidateFamilies deltaMap then
    let ms := (← IO.monoMsNow) - t0
    return mkErrorResp "invalid_export" famErr rid? (some problemId) (some spec.specDigest) ms

  -- (c) Replay onto fresh immutable baseKEnv branch
  let maxHb := match j.getObjValAs? Nat "max_heartbeats" with
    | .ok v => v
    | .error _ => 400000
  let maxRec := match j.getObjValAs? Nat "max_rec_depth" with
    | .ok v => v
    | .error _ => 2048
  let replayedKEnv ← match replayDeltaStrict baseKEnv deltaMap orderedNames maxHb maxRec with
    | .ok env' => pure env'
    | .error (.resourceLimit msg) =>
      let ms := (← IO.monoMsNow) - t0
      return mkErrorResp "resource_limit" msg rid? (some problemId) (some spec.specDigest) ms
    | .error (.invalidExport msg) =>
      let ms := (← IO.monoMsNow) - t0
      return mkErrorResp "invalid_export" msg rid? (some problemId) (some spec.specDigest) ms
    | .error (.rejected msg) =>
      let ms := (← IO.monoMsNow) - t0
      return mkErrorResp "rejected" msg rid? (some problemId) (some spec.specDigest) ms

  -- (d) Exact target & locked-def matching against TargetRegistry
  if let .error matchErr := checkTargetsAndLockedDefs baseKEnv replayedKEnv deltaMap spec then
    let ms := (← IO.monoMsNow) - t0
    return mkErrorResp "rejected" matchErr rid? (some problemId) (some spec.specDigest) ms

  -- (e) Complete reachable type+value closure & strict identity axiom allowlist
  let axioms ← match ← verifyCompleteClosure baseKEnv replayedKEnv deltaMap baseCacheRef spec with
    | .ok axs => pure axs
    | .error (st, reason) =>
      let ms := (← IO.monoMsNow) - t0
      return mkErrorResp st reason rid? (some problemId) (some spec.specDigest) ms

  let ms := (← IO.monoMsNow) - t0
  let mut fields : List (String × Json) := [
    ("ok", Json.bool true),
    ("status", Json.str "accepted"),
    ("reasons", Json.arr #[]),
    ("axioms", Json.arr (axioms.map (Json.str ·.toString))),
    ("replayed_decls", Json.num orderedNames.size),
    ("tier2_ms", Json.num ms),
    ("problem_id", Json.str problemId),
    ("spec_digest", Json.str spec.specDigest)
  ]
  if let some r := rid? then
    fields := fields ++ [("rid", Json.str r)]
  return Json.mkObj fields

private partial def loop (baseKEnv : Kernel.Environment) (baseImports : Array String)
    (targetsRef : IO.Ref (Std.HashMap String RegisteredTarget))
    (baseCacheRef : IO.Ref (Std.HashMap Name (Array Name)))
    (stdin out : IO.FS.Stream) : IO Unit := do
  let rawLine ← stdin.getLine
  if rawLine.isEmpty then
    return ()
  let line := rawLine.trimAscii.toString
  if line.isEmpty then
    loop baseKEnv baseImports targetsRef baseCacheRef stdin out
  else
    let ridBest := extractRidBestEffort line
    let resp ← match precheckJsonLine line maxFrameBytes maxJsonNesting with
      | .error preErr =>
        pure (mkErrorResp "invalid_export" preErr ridBest)
      | .ok () =>
        match Json.parse line with
        | .error pe =>
          pure (mkErrorResp "invalid_export" s!"json_parse_error:{pe}" ridBest)
        | .ok j =>
          let rid? := match j.getObjValAs? String "rid" with
            | .ok s => some s
            | .error _ => ridBest
          let op := match j.getObjValAs? String "op" with
            | .ok s => s
            | .error _ => ""
          match op with
          | "ping" =>
            let nTargets := (← targetsRef.get).size
            pure <| Json.mkObj ([
              ("ok", Json.bool true),
              ("op", Json.str "ping"),
              ("base_imports", Json.arr (baseImports.map Json.str)),
              ("registered_targets", Json.num nTargets)
            ] ++ match rid? with | some r => [("rid", Json.str r)] | none => [])
          | "register_target" =>
            handleRegisterTarget baseKEnv targetsRef j rid?
          | "unregister_target" =>
            let pid := (j.getObjValAs? String "problem_id").toOption.getD ""
            targetsRef.modify fun m => m.erase pid
            pure <| Json.mkObj ([
              ("ok", Json.bool true),
              ("op", Json.str "unregister_target"),
              ("problem_id", Json.str pid)
            ] ++ match rid? with | some r => [("rid", Json.str r)] | none => [])
          | "check_delta" =>
            handleCheckDelta baseKEnv targetsRef baseCacheRef j rid?
          | _ =>
            pure (mkErrorResp "invalid_export" s!"unknown_op:{op}" rid?)
    writeJsonLine out resp
    loop baseKEnv baseImports targetsRef baseCacheRef stdin out

def runMain (args : List String) : IO Unit := do
  if args.contains "--capabilities" then
    let out ← IO.getStdout
    writeJsonLine out <| Json.mkObj [
      ("leancheck_tier2", Json.bool true),
      ("ndjson", Json.bool true),
      ("rid", Json.bool true),
      ("load_exts", Json.bool false),
      ("initializers_off", Json.bool true),
      ("protocol", Json.str protocolVersion)
    ]
    IO.Process.exit 0

  Lean.initSearchPath (← Lean.findSysroot)
  let importsCsv := (getFlagValue args "--imports").getD "Init"
  let imports := parseImportsCsv importsCsv
  let baseEnv ← Lean.importModules imports Options.empty (trustLevel := 0)
    (plugins := #[]) (leakEnv := true) (loadExts := false) (level := .private)
  let baseKEnv := baseEnv.toKernelEnv
  let targetsRef ← IO.mkRef ({} : Std.HashMap String RegisteredTarget)
  let baseCacheRef ← IO.mkRef ({} : Std.HashMap Name (Array Name))
  let stdin ← IO.getStdin
  let out ← IO.getStdout
  let baseImportNames := imports.map fun i => i.module.toString
  loop baseKEnv baseImportNames targetsRef baseCacheRef stdin out
  IO.Process.exit 0

end LeanRL.Tier2

def main (args : List String) : IO Unit :=
  LeanRL.Tier2.runMain args
