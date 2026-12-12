import Lean
import LeanRL.Protocol
import LeanRL.Exporter

namespace LeanRL.Tier2

open Lean

private def maxBaseCacheEntries : Nat := 524288

private structure BaseReachSummary where
  axioms : Array Name := #[]
  forbiddenPrimitives : Array Name := #[]
  deriving Inhabited

private def mkErrorResp (status : String) (reason : String) (rid? : Option String)
    (problemId? : Option String := none) (specDigest? : Option String := none)
    (tier2Ms : Nat := 0) (op? : Option String := none) (tier2Hb? : Option Nat := none) : Json :=
  let optField {α : Type} (k : String) (v? : Option α) (f : α → Json) : List (String × Json) :=
    match v? with | some v => [(k, f v)] | none => []
  withRid (
    [("ok", Json.bool false), ("status", Json.str status), ("reasons", Json.arr #[Json.str reason]), ("tier2_ms", Json.num tier2Ms)] ++
    optField "tier2_heartbeats" tier2Hb? (Json.num ·) ++
    optField "op" op? Json.str ++
    optField "problem_id" problemId? Json.str ++
    optField "spec_digest" specDigest? Json.str
  ) rid?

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

private def classifyKernelException : Kernel.Exception → ReplayError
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
      if iv.all.isEmpty || !iv.all.contains n then throw s!"malformed_inductive_all:{n}"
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
        | some (.ctorInfo cv) => if cv.induct != n then throw s!"ctor_induct_mismatch:{c}"
        | _ => throw s!"missing_inductive_ctor:{c}"
    | .ctorInfo cv =>
      match deltaMap[cv.induct]? with
      | some (.inductInfo iv) => if !iv.ctors.contains n then throw s!"orphan_ctor:{n}"
      | _ => throw s!"missing_ctor_induct:{n}"
    | .recInfo rv =>
      if rv.all.isEmpty then throw s!"malformed_rec_all:{n}"
      for a in rv.all do
        match deltaMap[a]? with
        | some (.inductInfo _) => pure ()
        | _ => throw s!"missing_rec_induct:{a}"
    | _ => pure ()

private def checkDeltaCycles (deltaMap : Std.HashMap Name ConstantInfo) (orderedNames : Array Name) :
    Except String Unit := do
  let mut color : Std.HashMap Name UInt8 := {}
  for root in orderedNames do
    if color[root]?.getD 0 != 0 then continue
    match deltaMap[root]? with
    | some (.inductInfo _) | some (.ctorInfo _) | some (.recInfo _) | none => continue
    | some rootCi =>
      if rootCi.isPartial || rootCi.isUnsafe then continue
      color := color.insert root 1
      let mut stack : Array (Name × Array Name × Nat) := #[(root, collectConstantUsedNames rootCi, 0)]
      while !stack.isEmpty do
        let (v, deps, idx) := stack.back!
        if idx < deps.size then
          stack := stack.pop.push (v, deps, idx + 1)
          let w := deps[idx]!
          if let some wci := deltaMap[w]? then
            if wci.isPartial || wci.isUnsafe then continue
            match wci with
            | .inductInfo _ | .ctorInfo _ | .recInfo _ => continue
            | _ =>
              let cw := color[w]?.getD 0
              if cw == 1 then throw s!"cyclic_constant_dependency:{v}->{w}"
              else if cw == 0 then
                color := color.insert w 1
                stack := stack.push (w, collectConstantUsedNames wci, 0)
        else
          stack := stack.pop
          color := color.insert v 2

private def compareRecRulesStruct (a b : List RecursorRule) : ComparisonResult := Id.run do
  if a.length != b.length then return .neq
  for (r1, r2) in a.zip b do
    if r1.ctor != r2.ctor || r1.nfields != r2.nfields then return .neq
    match compareExprStruct r1.rhs r2.rhs with
    | .eq => pure ()
    | other => return other
  return .eq

private def compareInductValStruct (a b : InductiveVal) : ComparisonResult :=
  if a.name == b.name && a.levelParams == b.levelParams &&
     a.numParams == b.numParams && a.numIndices == b.numIndices && a.all == b.all &&
     a.ctors == b.ctors && a.numNested == b.numNested && a.isRec == b.isRec &&
     a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive
  then compareExprStruct a.type b.type else .neq

private def compareCtorValStruct (a b : ConstructorVal) : ComparisonResult :=
  if a.name == b.name && a.levelParams == b.levelParams &&
     a.induct == b.induct && a.cidx == b.cidx && a.numParams == b.numParams &&
     a.numFields == b.numFields && a.isUnsafe == b.isUnsafe
  then compareExprStruct a.type b.type else .neq

private def compareRecValStruct (a b : RecursorVal) : ComparisonResult :=
  if a.name == b.name && a.levelParams == b.levelParams &&
     a.all == b.all && a.numParams == b.numParams && a.numIndices == b.numIndices &&
     a.numMotives == b.numMotives && a.numMinors == b.numMinors &&
     a.k == b.k && a.isUnsafe == b.isUnsafe
  then match compareExprStruct a.type b.type with
    | .eq => compareRecRulesStruct a.rules b.rules
    | other => other
  else .neq

private def compareAxiomValStruct (a b : AxiomVal) : ComparisonResult :=
  if a.name == b.name && a.levelParams == b.levelParams && a.isUnsafe == b.isUnsafe
  then compareExprStruct a.type b.type else .neq

private abbrev ReplayCtx :=
  Std.HashMap Name ConstantInfo × Std.HashMap (List Name) (Array Name) × USize × USize

private abbrev ReplayM := ReaderT ReplayCtx (StateT ReplayState (Except ReplayError))

private def addDeclStrict (d : Declaration) : ReplayM Unit := do
  let (_, _, maxHb, maxRec) ← read
  let st ← get
  match st.env.addDeclCore maxHb maxRec d (cancelTk? := none) with
  | .ok env' => set { st with env := env' }
  | .error ex => throw (classifyKernelException ex)

private partial def replayConstantStrict (name : Name) : ReplayM Unit := do
  if !(← get).remaining.contains name then return ()
  let (deltaMap, recsByAll, _, _) ← read
  let some ci := deltaMap[name]? | throw (.invalidExport s!"missing_delta_const:{name}")
  match ci with
  | .inductInfo info =>
    -- Schedule entire mutual inductive family as one unit after union of external deps.
    let mut allInfosRev : List InductiveVal := []
    let mut familySet : Std.HashSet Name := {}
    for a in info.all do
      let some (.inductInfo iv) := deltaMap[a]? | throw (.invalidExport s!"missing_mutual_induct:{a}")
      allInfosRev := iv :: allInfosRev
      familySet := (familySet.insert a).insert (mkRecName a)
      for cn in iv.ctors do familySet := familySet.insert cn
    for rn in recsByAll[info.all]?.getD #[] do familySet := familySet.insert rn
    let allInfos := allInfosRev.reverse
    for a in info.all do
      modify fun s => { s with remaining := s.remaining.erase a, pending := s.pending.insert a }

    let mut extDeps : Array Name := #[]
    let mut seenDep : Std.HashSet Name := {}
    let mut typesRev : List InductiveType := []
    for iv in allInfos do
      for dep in iv.type.getUsedConstants do
        if !familySet.contains dep && !seenDep.contains dep then
          seenDep := seenDep.insert dep; extDeps := extDeps.push dep
      let mut ctorsRev : List Constructor := []
      for cn in iv.ctors do
        let some (.ctorInfo cv) := deltaMap[cn]? | throw (.invalidExport s!"missing_ctor:{cn}")
        for dep in cv.type.getUsedConstants do
          if !familySet.contains dep && !seenDep.contains dep then
            seenDep := seenDep.insert dep; extDeps := extDeps.push dep
        ctorsRev := { name := cv.name, type := cv.type } :: ctorsRev
      typesRev := { name := iv.name, type := iv.type, ctors := ctorsRev.reverse } :: typesRev

    for dep in extDeps do
      if (← get).remaining.contains dep then replayConstantStrict dep

    addDeclStrict (.inductDecl info.levelParams info.numParams typesRev.reverse false)
    for a in info.all do modify fun s => { s with pending := s.pending.erase a }
  | .ctorInfo info =>
    modify fun s => { s with remaining := s.remaining.erase name, pending := s.pending.insert name }
    if (← get).remaining.contains info.induct then replayConstantStrict info.induct
    modify fun s => { s with pending := s.pending.erase name, postponedCtors := s.postponedCtors.insert info.name }
  | .recInfo info =>
    modify fun s => { s with remaining := s.remaining.erase name, pending := s.pending.insert name }
    for a in info.all do
      if (← get).remaining.contains a then replayConstantStrict a
    modify fun s => { s with pending := s.pending.erase name, postponedRecs := s.postponedRecs.insert info.name }
  | _ =>
    modify fun s => { s with remaining := s.remaining.erase name, pending := s.pending.insert name }
    for dep in collectConstantUsedNames ci do
      if (← get).remaining.contains dep then replayConstantStrict dep
    if !(← get).pending.contains name then return ()
    match ci with
    | .defnInfo info => addDeclStrict (.defnDecl info)
    | .thmInfo info =>
      if ((← get).env.find? info.name).isSome then throw (.invalidExport s!"base_name_collision:{info.name}")
      addDeclStrict (.thmDecl info)
    | .opaqueInfo info => addDeclStrict (.opaqueDecl info)
    | .axiomInfo info => throw (.rejected s!"candidate_axiom_forbidden:{info.name}")
    | .quotInfo info => throw (.rejected s!"candidate_quot_forbidden:{info.name}")
    | _ => pure ()
    modify fun s => { s with pending := s.pending.erase name }

private def requireReplayCmpEq (cmp : ComparisonResult) (mismatchMsg : String) : ReplayM Unit :=
  match cmp with
  | .eq => pure ()
  | .neq => throw (.rejected mismatchMsg)
  | .budgetExceeded => throw (.resourceLimit "expr_compare_budget_exceeded")

private def replayDeltaStrict (baseKEnv : Kernel.Environment)
    (deltaMap : Std.HashMap Name ConstantInfo) (orderedNames : Array Name)
    (maxHeartbeats maxRecDepth : Nat) : IO (Except ReplayError Kernel.Environment × Nat) := do
  resetKernelHeartbeat
  IO.setNumHeartbeats 0
  let remaining : NameSet := orderedNames.foldl (init := {}) fun s n => s.insert n
  let clampedHb := if maxHeartbeats == 0 then defaultTier2MaxHeartbeats else Nat.min maxHeartbeats maxTier2Heartbeats
  let hbRaw : USize := (clampedHb * 1000).toUSize
  let recRaw : USize := (Nat.max 64 (Nat.min maxRecDepth maxTier2RecDepth)).toUSize
  let mut recsByAll : Std.HashMap (List Name) (Array Name) := {}
  for (n, ci) in deltaMap.toList do
    if let .recInfo rv := ci then
      recsByAll := recsByAll.insert rv.all ((recsByAll[rv.all]?.getD #[]).push n)
  let act : ReplayM Kernel.Environment := do
    for n in orderedNames do replayConstantStrict n
    let st ← get
    let (dm, _, _, _) ← read
    for cn in st.postponedCtors do
      match st.env.find? cn, dm[cn]? with
      | some (.ctorInfo generated), some (.ctorInfo supplied) =>
        requireReplayCmpEq (compareCtorValStruct generated supplied) s!"invalid_constructor:{cn}"
      | _, _ => throw (.rejected s!"missing_replayed_constructor:{cn}")
    for rn in st.postponedRecs do
      match st.env.find? rn, dm[rn]? with
      | some (.recInfo generated), some (.recInfo supplied) =>
        requireReplayCmpEq (compareRecValStruct generated supplied) s!"invalid_recursor:{rn}"
      | _, _ => throw (.rejected s!"missing_replayed_recursor:{rn}")
    -- Exact two-way completeness: every constant newly installed in `st.env` (including
    -- nested auxiliary recursors like `Rose.rec_1`) must appear in `dm` and match structurally.
    for (genName, genCi) in st.env.constants.map₂.toList do
      if (baseKEnv.find? genName).isNone then
        match dm[genName]? with
        | none =>
          match genCi with
          | .ctorInfo _ => throw (.invalidExport s!"missing_delta_constructor:{genName}")
          | .recInfo _ => throw (.invalidExport s!"missing_delta_recursor:{genName}")
          | _ => throw (.invalidExport s!"unexpected_replayed_constant:{genName}")
        | some supCi =>
          match genCi, supCi with
          | .inductInfo genIv, .inductInfo supIv =>
            requireReplayCmpEq (compareInductValStruct genIv supIv) s!"replayed_inductive_mismatch:{genName}"
          | .ctorInfo genCv, .ctorInfo supCv =>
            requireReplayCmpEq (compareCtorValStruct genCv supCv) s!"invalid_constructor:{genName}"
          | .recInfo genRv, .recInfo supRv =>
            requireReplayCmpEq (compareRecValStruct genRv supRv) s!"invalid_recursor:{genName}"
          | _, _ =>
            if constKindTag genCi != constKindTag supCi then
              throw (.rejected s!"replayed_kind_mismatch:{genName}")
    for n in orderedNames do
      if let some (.inductInfo iv) := dm[n]? then
        match st.env.find? n with
        | some (.inductInfo genIv) =>
          requireReplayCmpEq (compareInductValStruct genIv iv) s!"replayed_inductive_mismatch:{n}"
        | _ => throw (.rejected s!"missing_replayed_inductive:{n}")
        for cn in iv.ctors do
          if (dm[cn]?).isNone then throw (.invalidExport s!"missing_delta_constructor:{cn}")
          if (st.env.find? cn).isNone then throw (.rejected s!"missing_replayed_constructor:{cn}")
        let recName := mkRecName n
        if (dm[recName]?).isNone then throw (.invalidExport s!"missing_delta_recursor:{recName}")
        if (st.env.find? recName).isNone then throw (.rejected s!"missing_replayed_recursor:{recName}")
      else if (st.env.find? n).isNone then
        throw (.rejected s!"missing_replayed_constant:{n}")
    return st.env
  let res := (act.run (deltaMap, recsByAll, hbRaw, recRaw)).run { env := baseKEnv, remaining }
  let hbUsed ← IO.getNumHeartbeats
  return match res with | .ok (env', _) => (.ok env', hbUsed) | .error e => (.error e, hbUsed)

private def reducibilityClassEq : ReducibilityHints → ReducibilityHints → Bool
  | .opaque, .opaque | .abbrev, .abbrev | .regular _, .regular _ => true
  | _, _ => false

private def requireCheckCmpEq (cmp : ComparisonResult) (mismatchMsg : String) :
    Except (String × String) Unit :=
  match cmp with
  | .eq => pure ()
  | .neq => throw ("rejected", mismatchMsg)
  | .budgetExceeded => throw ("resource_limit", "expr_compare_budget_exceeded")

private def checkTargetsAndLockedDefs (baseKEnv replayedKEnv : Kernel.Environment)
    (deltaMap : Std.HashMap Name ConstantInfo)
    (spec : RegisteredTarget) : Except (String × String) (Array (String × String)) := do
  let mut polarities : Array (String × String) := Array.mkEmpty spec.targets.size
  for t in spec.targets do
    let some _ := deltaMap[t.name]? | throw ("rejected", s!"target_missing:{t.name}")
    let some ci := replayedKEnv.find? t.name | throw ("rejected", s!"target_missing_replayed:{t.name}")
    if constKindTag ci != t.kind then
      throw ("rejected", s!"target_kind_mismatch:{t.name}:expected={t.kind}:got={constKindTag ci}")
    if ci.levelParams != t.levelParams then
      throw ("rejected", s!"target_lparams_mismatch:{t.name}")
    match compareExprStruct ci.type t.type with
    | .eq => polarities := polarities.push (formatNameStrict t.name, "positive")
    | .budgetExceeded => throw ("resource_limit", "expr_compare_budget_exceeded")
    | .neq =>
      if t.allowNegation && t.kind == "thm" then
        let notExpr := Expr.app (Expr.const ``Not []) t.type
        let arrowFalseExpr := Expr.forallE `_ t.type (Expr.const ``False []) .default
        match compareExprStruct ci.type notExpr with
        | .eq => polarities := polarities.push (formatNameStrict t.name, "negative")
        | .budgetExceeded => throw ("resource_limit", "expr_compare_budget_exceeded")
        | .neq =>
          match compareExprStruct ci.type arrowFalseExpr with
          | .eq => polarities := polarities.push (formatNameStrict t.name, "negative")
          | .budgetExceeded => throw ("resource_limit", "expr_compare_budget_exceeded")
          | .neq => throw ("rejected", s!"target_type_mismatch:{t.name}")
      else
        throw ("rejected", s!"target_type_mismatch:{t.name}")

  for oh in spec.openHoles do
    let some _ := deltaMap[oh.name]? | throw ("rejected", s!"open_hole_missing:{oh.name}")
    let some ci := replayedKEnv.find? oh.name | throw ("rejected", s!"open_hole_missing_replayed:{oh.name}")
    if constKindTag ci != oh.kind then throw ("rejected", s!"open_hole_kind_mismatch:{oh.name}")
    if ci.levelParams != oh.levelParams then throw ("rejected", s!"open_hole_type_mismatch:{oh.name}")
    requireCheckCmpEq (compareExprStruct ci.type oh.type) s!"open_hole_type_mismatch:{oh.name}"
    if let .defnInfo dv := ci then
      if dv.safety != .safe then throw ("rejected", s!"open_hole_unsafe:{oh.name}")

  for ld in spec.lockedDefs do
    let n := ld.name
    let some got := replayedKEnv.find? n | throw ("rejected", s!"locked_def_missing:{n}")
    if constKindTag got != constKindTag ld then throw ("rejected", s!"locked_def_kind_mismatch:{n}")
    match ld, got with
    | .defnInfo exp, .defnInfo cand =>
      if cand.safety != .safe then throw ("rejected", s!"locked_def_unsafe:{n}")
      if cand.levelParams != exp.levelParams then throw ("rejected", s!"locked_def_lparams_mismatch:{n}")
      if !reducibilityClassEq cand.hints exp.hints then throw ("rejected", s!"locked_def_hints_mismatch:{n}")
      requireCheckCmpEq (compareExprStruct cand.type exp.type) s!"locked_def_type_mismatch:{n}"
      requireCheckCmpEq (compareExprStruct cand.value exp.value) s!"locked_def_body_mismatch:{n}"
    | .opaqueInfo exp, .opaqueInfo cand =>
      if cand.isUnsafe then throw ("rejected", s!"locked_opaque_unsafe:{n}")
      if cand.levelParams != exp.levelParams then throw ("rejected", s!"locked_opaque_lparams_mismatch:{n}")
      requireCheckCmpEq (compareExprStruct cand.type exp.type) s!"locked_opaque_type_mismatch:{n}"
      requireCheckCmpEq (compareExprStruct cand.value exp.value) s!"locked_opaque_body_mismatch:{n}"
    | .inductInfo exp, .inductInfo cand =>
      if cand.isUnsafe then throw ("rejected", s!"locked_induct_mismatch:{n}")
      requireCheckCmpEq (compareInductValStruct cand exp) s!"locked_induct_mismatch:{n}"
    | .ctorInfo exp, .ctorInfo cand =>
      if cand.isUnsafe then throw ("rejected", s!"locked_ctor_mismatch:{n}")
      requireCheckCmpEq (compareCtorValStruct cand exp) s!"locked_ctor_mismatch:{n}"
    | .recInfo exp, .recInfo cand =>
      if cand.isUnsafe then throw ("rejected", s!"locked_rec_mismatch:{n}")
      requireCheckCmpEq (compareRecValStruct cand exp) s!"locked_rec_mismatch:{n}"
    | .axiomInfo exp, .axiomInfo cand =>
      if (baseKEnv.find? n).isNone then throw ("rejected", s!"locked_axiom_mismatch:{n}")
      requireCheckCmpEq (compareAxiomValStruct cand exp) s!"locked_axiom_mismatch:{n}"
    | _, _ =>
      if got.levelParams != ld.levelParams then throw ("rejected", s!"locked_decl_mismatch:{n}")
      requireCheckCmpEq (compareExprStruct got.type ld.type) s!"locked_decl_mismatch:{n}"
  return polarities

private def computeBaseReachableAxiomsCore (baseKEnv : Kernel.Environment)
    (initCache : Std.HashMap Name BaseReachSummary) (baseRoots : Array Name) :
    Except (String × String) (Std.HashSet Name × Std.HashSet Name) × Std.HashMap Name BaseReachSummary := Id.run do
  let mut cache := initCache
  let mut foundAxioms : Std.HashSet Name := {}
  let mut foundForbidden : Std.HashSet Name := {}
  let mut indexMap : Std.HashMap Name Nat := {}
  let mut lowlink : Std.HashMap Name Nat := {}
  let mut onStack : Std.HashSet Name := {}
  let mut tarjanStack : Array Name := #[]
  let mut nextIdx : Nat := 0

  for root in baseRoots do
    if let some cachedSum := cache[root]? then
      for ax in cachedSum.axioms do foundAxioms := foundAxioms.insert ax
      for fp in cachedSum.forbiddenPrimitives do foundForbidden := foundForbidden.insert fp
      continue

    let some rootCi := baseKEnv.find? root
      | return (.error ("invalid_export", s!"unresolved_base_constant:{root}"), cache)
    indexMap := indexMap.insert root nextIdx
    lowlink := lowlink.insert root nextIdx
    nextIdx := nextIdx + 1
    tarjanStack := tarjanStack.push root
    onStack := onStack.insert root
    let mut callStack : Array (Name × Array Name × Nat) := #[(root, collectConstantUsedNames rootCi, 0)]

    while !callStack.isEmpty do
      let (v, deps, idx) := callStack.back!
      if idx < deps.size then
        callStack := callStack.pop.push (v, deps, idx + 1)
        let w := deps[idx]!
        if cache.contains w then continue
        else if !indexMap.contains w then
          let some wci := baseKEnv.find? w
            | return (.error ("invalid_export", s!"unresolved_base_constant:{w}"), cache)
          indexMap := indexMap.insert w nextIdx
          lowlink := lowlink.insert w nextIdx
          nextIdx := nextIdx + 1
          tarjanStack := tarjanStack.push w
          onStack := onStack.insert w
          callStack := callStack.push (w, collectConstantUsedNames wci, 0)
        else if onStack.contains w then
          lowlink := lowlink.insert v (Nat.min (lowlink[v]?.getD 0) (indexMap[w]?.getD 0))
      else
        callStack := callStack.pop
        let lv := lowlink[v]?.getD 0
        if lv == indexMap[v]?.getD 0 then
          let mut scc : Array Name := #[]
          let mut sccSet : Std.HashSet Name := {}
          while !tarjanStack.isEmpty do
            let u := tarjanStack.back!
            tarjanStack := tarjanStack.pop
            onStack := onStack.erase u
            scc := scc.push u
            sccSet := sccSet.insert u
            if u == v then break
          let mut sccAxs : Std.HashSet Name := {}
          let mut sccForb : Std.HashSet Name := {}
          for u in scc do
            if isPreReplayForbiddenConst u then sccForb := sccForb.insert u
            if let some uci := baseKEnv.find? u then
              if let .axiomInfo _ := uci then sccAxs := sccAxs.insert u
              for d in collectConstantUsedNames uci do
                if !sccSet.contains d then
                  match cache[d]? with
                  | some dSum =>
                    for ax in dSum.axioms do sccAxs := sccAxs.insert ax
                    for fp in dSum.forbiddenPrimitives do sccForb := sccForb.insert fp
                  | none =>
                    return (.error ("infra_error", s!"base_scc_cache_invariant_violation:{d}"), cache)
          let summary : BaseReachSummary := {
            axioms := sccAxs.toArray.qsort Name.lt
            forbiddenPrimitives := sccForb.toArray.qsort Name.lt
          }
          for u in scc do cache := cache.insert u summary
        if !callStack.isEmpty then
          let (p, _, _) := callStack.back!
          lowlink := lowlink.insert p (Nat.min (lowlink[p]?.getD 0) lv)

    match cache[root]? with
    | some rootSum =>
      for ax in rootSum.axioms do foundAxioms := foundAxioms.insert ax
      for fp in rootSum.forbiddenPrimitives do foundForbidden := foundForbidden.insert fp
    | none =>
      return (.error ("infra_error", s!"base_scc_root_invariant_violation:{root}"), cache)

  return (.ok (foundAxioms, foundForbidden), cache)

private def computeBaseReachableAxioms (baseKEnv : Kernel.Environment)
    (baseCacheRef : IO.Ref (Std.HashMap Name BaseReachSummary))
    (baseRoots : Array Name) : IO (Except (String × String) (Std.HashSet Name × Std.HashSet Name)) := do
  -- Preserve RC=1 linear ownership across Tarjan traversal while bounding cache size.
  let initCache ← baseCacheRef.modifyGet fun m =>
    (if m.size >= maxBaseCacheEntries then {} else m, {})
  let (res, updatedCache) := computeBaseReachableAxiomsCore baseKEnv initCache baseRoots
  baseCacheRef.set updatedCache
  return res

private def screenPreReplayForbidden (baseKEnv : Kernel.Environment)
    (baseCacheRef : IO.Ref (Std.HashMap Name BaseReachSummary))
    (decls : Array (Name × ConstantInfo)) : IO (Except (String × String) Unit) := do
  let mut baseRoots : Array Name := #[]
  let mut seenBase : Std.HashSet Name := {}
  for (_, ci) in decls do
    for used in collectConstantUsedNames ci do
      if isPreReplayForbiddenConst used then
        return .error ("rejected", s!"forbidden_primitive_before_replay:{used}")
      if !seenBase.contains used && (baseKEnv.find? used).isSome then
        seenBase := seenBase.insert used
        baseRoots := baseRoots.push used
  if !baseRoots.isEmpty then
    match ← computeBaseReachableAxioms baseKEnv baseCacheRef baseRoots with
    | .error e => return .error e
    | .ok (baseAxs, baseForb) =>
      for fp in (baseForb.toArray.qsort Name.lt) do
        return .error ("rejected", s!"forbidden_primitive_before_replay:{fp}")
      for ax in (baseAxs.toArray.qsort Name.lt) do
        if isPreReplayForbiddenConst ax then
          return .error ("rejected", s!"forbidden_primitive_before_replay:{ax}")
  return .ok ()

private def verifyCompleteClosure (baseKEnv replayedKEnv : Kernel.Environment)
    (deltaMap : Std.HashMap Name ConstantInfo)
    (baseCacheRef : IO.Ref (Std.HashMap Name BaseReachSummary))
    (spec : RegisteredTarget) : IO (Except (String × String) (Array Name)) := do
  let allowedSet : Std.HashSet Name := spec.allowedAxioms.foldl (init := {}) fun s a => s.insert a
  let mut worklist : Array Name :=
    spec.targets.map (·.name) ++ spec.lockedDefs.map (·.name) ++ spec.openHoles.map (·.name)
  let mut visited : Std.HashSet Name := {}
  let mut baseRoots : Array Name := #[]

  while !worklist.isEmpty do
    let c := worklist.back!
    worklist := worklist.pop
    if visited.contains c then continue
    visited := visited.insert c
    if let some ci := deltaMap[c]? then
      if ci.isUnsafe then return .error ("rejected", s!"unsafe_in_closure:{c}")
      if ci.isPartial then return .error ("rejected", s!"partial_in_closure:{c}")
      match ci with
      | .axiomInfo _ => return .error ("rejected", s!"candidate_axiom_in_closure:{c}")
      | .opaqueInfo _ => if !spec.allowOpaque then return .error ("rejected", s!"opaque_in_closure:{c}")
      | _ => pure ()
      match replayedKEnv.find? c with
      | none => return .error ("invalid_export", s!"unresolved_constant:{c}")
      | some replayedCi =>
        for dep in collectConstantUsedNames replayedCi do
          if !visited.contains dep then worklist := worklist.push dep
    else if (baseKEnv.find? c).isSome then
      baseRoots := baseRoots.push c
    else
      return .error ("invalid_export", s!"unresolved_constant:{c}")

  let (foundAxioms, foundForbidden) ← match ← computeBaseReachableAxioms baseKEnv baseCacheRef baseRoots with
    | .ok pair => pure pair
    | .error e => return .error e

  for fp in (foundForbidden.toArray.qsort Name.lt) do
    return .error ("rejected", s!"forbidden_primitive_before_replay:{fp}")

  for ax in foundAxioms.toList do
    if isNeverAllowedAxiom ax || !allowedSet.contains ax then
      return .error ("rejected", s!"disallowed_axiom:{ax}")
    match baseKEnv.find? ax, replayedKEnv.find? ax with
    | some (.axiomInfo baseAx), some (.axiomInfo repAx) =>
      match compareAxiomValStruct baseAx repAx with
      | .eq => pure ()
      | .neq => return .error ("rejected", s!"axiom_identity_mismatch:{ax}")
      | .budgetExceeded => return .error ("resource_limit", "expr_compare_budget_exceeded")
    | _, _ => return .error ("rejected", s!"non_base_axiom:{ax}")

  return .ok (foundAxioms.toArray.qsort Name.lt)

private def validateSpecClosure (baseKEnv : Kernel.Environment) (spec : RegisteredTarget) : Except String Unit := do
  let mut targetSet : Std.HashSet Name := {}
  let mut lockedSet : Std.HashSet Name := {}
  let mut openHoleSet : Std.HashSet Name := {}

  for t in spec.targets do
    if (baseKEnv.find? t.name).isSome then throw s!"target_collides_with_base:{t.name}"
    if targetSet.contains t.name then throw s!"duplicate_target:{t.name}"
    validateTargetKindAdmissible spec.allowOpaque t.name t.kind
    targetSet := targetSet.insert t.name

  for oh in spec.openHoles do
    if (baseKEnv.find? oh.name).isSome then throw s!"open_hole_collides_with_base:{oh.name}"
    if targetSet.contains oh.name || openHoleSet.contains oh.name then throw s!"duplicate_open_hole:{oh.name}"
    validateTargetKindAdmissible spec.allowOpaque oh.name oh.kind
    openHoleSet := openHoleSet.insert oh.name

  for ld in spec.lockedDefs do
    if targetSet.contains ld.name then throw s!"locked_def_overlaps_target:{ld.name}"
    if openHoleSet.contains ld.name then throw s!"locked_def_overlaps_open_hole:{ld.name}"
    if lockedSet.contains ld.name then throw s!"duplicate_locked_def:{ld.name}"
    lockedSet := lockedSet.insert ld.name
    if (baseKEnv.find? ld.name).isNone then
      validateLockedDeclPolicy spec.allowOpaque ld.name ld

  let isCovered (c : Name) : Bool :=
    (baseKEnv.find? c).isSome || targetSet.contains c || lockedSet.contains c || openHoleSet.contains c

  for t in spec.targets ++ spec.openHoles do
    for dep in t.type.getUsedConstants do
      if !isCovered dep then throw s!"unconstrained_spec_dependency:{dep}"

  let mut recCountByAll : Std.HashMap (List Name) Nat := {}
  for rld in spec.lockedDefs do
    if let .recInfo rv := rld then
      recCountByAll := recCountByAll.insert rv.all (recCountByAll[rv.all]?.getD 0 + 1)

  for ld in spec.lockedDefs do
    for dep in collectConstantUsedNames ld do
      if !isCovered dep then throw s!"unconstrained_spec_dependency:{dep}"
    if let .inductInfo iv := ld then
      for rel in iv.all ++ iv.ctors ++ [mkRecName ld.name] do
        if !isCovered rel then throw s!"unconstrained_inductive_family:{rel}"
      if iv.numNested > 0 && iv.all.head? == some ld.name then
        if recCountByAll[iv.all]?.getD 0 < iv.all.length + iv.numNested then
          throw s!"unconstrained_nested_recursor_family:{ld.name}"

private def collectSpecBaseRoots (baseKEnv : Kernel.Environment) (spec : RegisteredTarget) :
    Except String (Array Name) := do
  let mut roots : Array Name := #[]
  let mut seen : Std.HashSet Name := {}
  let allDeps :=
    (spec.targets ++ spec.openHoles).foldl (init := #[]) (fun acc t => acc ++ t.type.getUsedConstants) ++
    spec.lockedDefs.foldl (init := #[]) (fun acc ld => acc ++ collectConstantUsedNames ld)
  for c in allDeps do
    if isPreReplayForbiddenConst c then throw s!"spec_uses_forbidden_primitive:{c}"
    if !seen.contains c && (baseKEnv.find? c).isSome then
      seen := seen.insert c
      roots := roots.push c
  return roots

private def handleRegisterTarget (baseKEnv : Kernel.Environment)
    (targetsRef : IO.Ref (Std.HashMap String RegisteredTarget))
    (baseCacheRef : IO.Ref (Std.HashMap Name BaseReachSummary))
    (j : Json) (rid? : Option String) : IO Json := do
  let regErr (st reason : String) (pid? : Option String := none) (dig? : Option String := none) :=
    mkErrorResp st reason rid? pid? dig? 0 (some "register_target")
  let specJson ← match j.getObjVal? "spec" with
    | .ok v => pure v
    | .error _ => return regErr "invalid_export" "missing_spec"
  let spec ← match decodeTargetSpec specJson with
    | .ok s => pure s
    | .error e => return regErr "invalid_export" e
  let pid? := some spec.problemId
  if spec.specDigest.isEmpty then return regErr "invalid_export" "missing_spec_digest" pid?
  let replace := (j.getObjValAs? Bool "replace").toOption.getD false
  if let some prev := (← targetsRef.get)[spec.problemId]? then
    let samePolicy :=
      prev.allowOpaque == spec.allowOpaque && prev.hasDefHoles == spec.hasDefHoles &&
      prev.targets.size == spec.targets.size && prev.lockedDefs.size == spec.lockedDefs.size &&
      prev.openHoles.size == spec.openHoles.size && prev.allowedAxioms == spec.allowedAxioms
    if !replace && (prev.specDigest != spec.specDigest || !samePolicy) then
      return regErr "rejected" s!"target_already_registered:{spec.problemId}" pid? (some prev.specDigest)
  if let .error cerr := validateSpecClosure baseKEnv spec then return regErr "rejected" cerr pid?
  let mut allowedSet : Std.HashSet Name := {}
  for ax in spec.allowedAxioms do
    if isNeverAllowedAxiom ax then return regErr "rejected" s!"forbidden_allowed_axiom:{ax}" pid?
    match baseKEnv.find? ax with
    | some (.axiomInfo _) => allowedSet := allowedSet.insert ax
    | _ => return regErr "rejected" s!"unknown_allowed_axiom:{ax}" pid?
  let specBaseRoots ← match collectSpecBaseRoots baseKEnv spec with
    | .ok rs => pure rs
    | .error e => return regErr "rejected" e pid?
  if !specBaseRoots.isEmpty then
    match ← computeBaseReachableAxioms baseKEnv baseCacheRef specBaseRoots with
    | .error (st, rsn) => return regErr st rsn pid?
    | .ok (reqAxs, reqForb) =>
      for fp in (reqForb.toArray.qsort Name.lt) do
        return regErr "rejected" s!"spec_uses_forbidden_primitive:{fp}" pid?
      for ax in (reqAxs.toArray.qsort Name.lt) do
        if isNeverAllowedAxiom ax || !allowedSet.contains ax then
          return regErr "rejected" s!"spec_requires_disallowed_axiom:{ax}" pid?
  targetsRef.modify fun m => m.insert spec.problemId spec

  return withRid [
    ("ok", Json.bool true),
    ("op", Json.str "register_target"),
    ("problem_id", Json.str spec.problemId),
    ("spec_digest", Json.str spec.specDigest),
    ("targets", Json.arr (spec.targets.map targetSummaryJson)),
    ("locked_defs", Json.arr (spec.lockedDefs.map (Json.str ∘ formatNameStrict ∘ ConstantInfo.name))),
    ("open_holes", Json.arr (spec.openHoles.map (Json.str ∘ formatNameStrict ∘ TargetDeclSpec.name))),
    ("has_def_holes", Json.bool spec.hasDefHoles),
    ("allowed_axioms", Json.arr (spec.allowedAxioms.map (Json.str ∘ formatNameStrict))),
    ("allow_opaque", Json.bool spec.allowOpaque)
  ] rid?

private def handleCheckDelta (baseKEnv : Kernel.Environment)
    (targetsRef : IO.Ref (Std.HashMap String RegisteredTarget))
    (baseCacheRef : IO.Ref (Std.HashMap Name BaseReachSummary))
    (j : Json) (rid? : Option String) : IO Json := do
  let t0 ← IO.monoMsNow
  let problemId ← match j.getObjValAs? String "problem_id" with
    | .ok s => pure s
    | .error _ => return mkErrorResp "invalid_export" "missing_problem_id" rid? (op? := some "check_delta")
  let fail (st reason : String) (dig? : Option String := none) (hb? : Option Nat := none) : IO Json := do
    return mkErrorResp st reason rid? (some problemId) dig? ((← IO.monoMsNow) - t0) (some "check_delta") hb?

  -- Parse & structurally validate export payload first so malformed exports fail fast with `invalid_export`.
  let exportJson ← match j.getObjVal? "raw_export_str" with
    | .ok (.str rawStr) =>
      match precheckJsonLine rawStr maxExportBytes maxJsonNesting with
      | .error e => return ← fail "invalid_export" e
      | .ok () =>
        match Json.parse rawStr with
        | .error pe => return ← fail "invalid_export" s!"json_parse_error:{pe}"
        | .ok parsed => pure parsed
    | .ok _ => return ← fail "invalid_export" "invalid_raw_export_str"
    | .error _ =>
      match j.getObjVal? "export" with
      | .ok v =>
        if (Json.compress v).utf8ByteSize > maxExportBytes then return ← fail "invalid_export" "export_too_large"
        pure v
      | .error _ => return ← fail "invalid_export" "missing_export"

  let decoded ← match decodeDeltaExport exportJson with
    | .ok d => pure d
    | .error e => return ← fail "invalid_export" e

  -- (a) Reject base name collisions, duplicates, malformed families & cycles BEFORE lookup/replay.
  let mut seen : Std.HashSet Name := {}
  let mut orderedNames : Array Name := Array.mkEmpty decoded.decls.size
  let mut deltaMap : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in decoded.decls do
    if n != ci.name then return ← fail "invalid_export" s!"decl_key_mismatch:{n}"
    if seen.contains n then return ← fail "invalid_export" s!"duplicate_declaration:{n}"
    if (baseKEnv.find? n).isSome then return ← fail "invalid_export" s!"base_name_collision:{n}"
    seen := seen.insert n
    orderedNames := orderedNames.push n
    deltaMap := deltaMap.insert n ci

  if let .error famErr := prevalidateFamilies deltaMap then return ← fail "invalid_export" famErr
  if let .error cycErr := checkDeltaCycles deltaMap orderedNames then return ← fail "invalid_export" cycErr

  let some spec := (← targetsRef.get)[problemId]?
    | return mkErrorResp "rejected" s!"unknown_problem_id:{problemId}" rid? (some problemId) (op? := some "check_delta")
  let dig? := some spec.specDigest

  let reqDigest := (j.getObjValAs? String "spec_digest").toOption.getD ""
  if reqDigest.isEmpty then
    return mkErrorResp "rejected" "missing_spec_digest" rid? (some problemId) dig? (op? := some "check_delta")
  if spec.specDigest.isEmpty || reqDigest != spec.specDigest then
    return mkErrorResp "rejected" "spec_digest_mismatch" rid? (some problemId) dig? (op? := some "check_delta")

  -- (b) Enforce declaration bans & screen forbidden primitives BEFORE kernel replay.
  if !decoded.forbiddenAttrs.isEmpty then
    let a := decoded.forbiddenAttrs[0]!
    return ← fail "rejected" s!"forbidden_attr:{a.attr}:{a.name}" dig?

  for (n, ci) in decoded.decls do
    if let .error err := validateCandidateDeclPolicy spec.allowOpaque n ci then
      return ← fail "rejected" err dig?

  if let .error (st, reason) := ← screenPreReplayForbidden baseKEnv baseCacheRef decoded.decls then
    return ← fail st reason dig?

  -- (c) Replay onto fresh immutable baseKEnv branch with bounded heartbeats & rec depth.
  let maxHb := (j.getObjValAs? Nat "max_heartbeats").toOption.getD defaultTier2MaxHeartbeats
  let maxRec := (j.getObjValAs? Nat "max_rec_depth").toOption.getD defaultTier2MaxRecDepth
  let (replayRes, t2Hb) ← replayDeltaStrict baseKEnv deltaMap orderedNames maxHb maxRec
  let replayedKEnv ← match replayRes with
    | .ok env' => pure env'
    | .error (.resourceLimit msg) => return ← fail "resource_limit" msg dig? (some t2Hb)
    | .error (.invalidExport msg) => return ← fail "invalid_export" msg dig? (some t2Hb)
    | .error (.rejected msg) => return ← fail "rejected" msg dig? (some t2Hb)

  -- (d) Exact target, open-hole & locked-def matching against TargetRegistry.
  let matchedPolarities ← match checkTargetsAndLockedDefs baseKEnv replayedKEnv deltaMap spec with
    | .ok pols => pure pols
    | .error (st, matchErr) => return ← fail st matchErr dig? (some t2Hb)

  -- (e) Complete reachable closure & strict identity axiom allowlist.
  let axioms ← match ← verifyCompleteClosure baseKEnv replayedKEnv deltaMap baseCacheRef spec with
    | .ok axs => pure axs
    | .error (st, reason) => return ← fail st reason dig? (some t2Hb)

  return withRid [
    ("ok", Json.bool true),
    ("op", Json.str "check_delta"),
    ("status", Json.str "accepted"),
    ("reasons", Json.arr #[]),
    ("axioms", Json.arr (axioms.map (Json.str ·.toString))),
    ("matched_polarities", Json.mkObj (matchedPolarities.toList.map fun (k, v) => (k, Json.str v))),
    ("replayed_decls", Json.num orderedNames.size),
    ("tier2_heartbeats", Json.num t2Hb),
    ("tier2_ms", Json.num ((← IO.monoMsNow) - t0)),
    ("problem_id", Json.str problemId),
    ("spec_digest", Json.str spec.specDigest)
  ] rid?

private partial def loop (baseKEnv : Kernel.Environment) (baseImports : Array String)
    (importedModNames : Array Name)
    (targetsRef : IO.Ref (Std.HashMap String RegisteredTarget))
    (baseCacheRef : IO.Ref (Std.HashMap Name BaseReachSummary))
    (reader : BoundedLineReader) (out : IO.FS.Stream) : IO Unit := do
  match ← readLineBounded reader maxFrameBytes with
  | none => return ()
  | some (.error readErr) =>
    writeJsonLine out (mkErrorResp "invalid_export" readErr none)
    loop baseKEnv baseImports importedModNames targetsRef baseCacheRef reader out
  | some (.ok rawLine) =>
    let line := rawLine.trimAscii.toString
    if line.isEmpty then
      loop baseKEnv baseImports importedModNames targetsRef baseCacheRef reader out
    else
      let ridBest := extractRidBestEffort line
      let resp ← match precheckJsonLine line maxFrameBytes maxJsonNesting with
        | .error preErr => pure (mkErrorResp "invalid_export" preErr ridBest)
        | .ok () =>
          match Json.parse line with
          | .error pe => pure (mkErrorResp "invalid_export" s!"json_parse_error:{pe}" ridBest)
          | .ok j =>
            let rid? := (j.getObjValAs? String "rid").toOption.orElse fun _ => ridBest
            let op := (j.getObjValAs? String "op").toOption.getD ""
            match op with
            | "ping" =>
              let extraPaths ← if (j.getObjValAs? Bool "include_olean_paths").toOption.getD false then
                pure [("olean_paths", ← collectImportedOLeanPathsJson importedModNames)]
              else pure []
              pure (mkPingResp baseImports rid? ([("registered_targets", Json.num (← targetsRef.get).size)] ++ extraPaths))
            | "register_target" => handleRegisterTarget baseKEnv targetsRef baseCacheRef j rid?
            | "unregister_target" =>
              let pid := (j.getObjValAs? String "problem_id").toOption.getD ""
              targetsRef.modify (·.erase pid)
              pure (withRid [("ok", Json.bool true), ("op", Json.str "unregister_target"), ("problem_id", Json.str pid)] rid?)
            | "check_delta" => handleCheckDelta baseKEnv targetsRef baseCacheRef j rid?
            | _ => pure (mkErrorResp "invalid_export" s!"unknown_op:{op}" rid?)
      writeJsonLine out resp
      loop baseKEnv baseImports importedModNames targetsRef baseCacheRef reader out

def runMain (args : List String) : IO Unit := do
  if args.contains "--capabilities" then
    writeJsonLine (← IO.getStdout) <| Json.mkObj [
      ("leancheck_tier2", Json.bool true), ("ndjson", Json.bool true), ("rid", Json.bool true),
      ("load_exts", Json.bool false), ("initializers_off", Json.bool true),
      ("support_interpreter", Json.bool false), ("heartbeat_reset", Json.bool true),
      ("protocol", Json.str protocolVersion)
    ]
    IO.Process.exit 0

  Lean.initSearchPath (← Lean.findSysroot)
  let imports := parseImportsCsv ((getFlagValue args "--imports").getD "Init")
  let baseEnv ← Lean.importModules imports Options.empty (trustLevel := 0)
    (plugins := #[]) (leakEnv := true) (loadExts := false) (level := .private)
  loop baseEnv.toKernelEnv (imports.map (·.module.toString)) baseEnv.header.moduleNames
    (← IO.mkRef {}) (← IO.mkRef {}) (← mkBoundedLineReader (← IO.getStdin)) (← IO.getStdout)
  IO.Process.exit 0

end LeanRL.Tier2

def main (args : List String) : IO Unit :=
  LeanRL.Tier2.runMain args
