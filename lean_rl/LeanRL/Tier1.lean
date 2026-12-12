import Lean
import LeanRL.Protocol
import LeanRL.Exporter

namespace LeanRL.Tier1

open Lean Elab

private def maxMessagesPerReply : Nat := 128
private def maxMessageDataBytes : Nat := 4096
private def maxPendingCancels : Nat := 32

@[extern "lean_rl_reset_kernel_heartbeat"]
private opaque resetKernelHeartbeat : BaseIO Unit

inductive CancelSlot where
  | idle (pending : Array String := #[])
  | running (rid? : Option String) (tk : IO.CancelToken) (pending : Array String := #[])
  | cancelled (pending : Array String := #[])

private def pushPendingCancel (arr : Array String) (r : String) : Array String :=
  if r.isEmpty || arr.contains r then
    arr
  else
    let base := if arr.size >= maxPendingCancels then arr.extract (arr.size + 1 - maxPendingCancels) arr.size else arr
    base.push r

private def erasePendingCancel (arr : Array String) (r? : Option String) : Array String :=
  match r? with
  | some r => arr.filter (· != r)
  | none => arr

abbrev ActiveCancelRef := IO.Ref CancelSlot

private structure CachedCmdStep where
  stx         : Syntax
  parserState : Parser.ModuleParserState
  cmdState    : Command.State
  messages    : MessageLog
  heartbeats  : Nat

private structure CachedPrefixDoc where
  scopeKey   : String
  optionsKey : String
  maxHb      : Nat
  wantInfo   : Bool
  src        : String
  steps      : Array CachedCmdStep

private structure PrefixCacheState where
  docs       : Array CachedPrefixDoc := #[]
  hits       : Nat := 0
  misses     : Nat := 0
  reusedCmds : Nat := 0
  graveyard  : Array CachedPrefixDoc := #[]
  deriving Inhabited

private def openOutputStream (resultFd? : Option String) : IO IO.FS.Stream := do
  match resultFd? with
  | none => IO.getStdout
  | some fdStr =>
    let paths := #[s!"/proc/self/fd/{fdStr}", s!"/dev/fd/{fdStr}"]
    let mut lastErr := "open_failed"
    for p in paths do
      try
        let h ← IO.FS.Handle.mk p IO.FS.Mode.write
        return IO.FS.Stream.ofHandle h
      catch ex =>
        lastErr := ex.toString
    throw <| IO.userError s!"failed_to_open_result_fd:{fdStr}:{lastErr}"

private def writeRawLine (out : IO.FS.Stream) (s : String) : IO Unit := do
  out.putStr (s ++ "\n")
  out.flush

private def writeJsonLine (out : IO.FS.Stream) (j : Json) : IO Unit := do
  writeRawLine out (Json.compress j)

private def severityToStr : MessageSeverity → String
  | .information => "info"
  | .warning => "warning"
  | .error => "error"

private def truncateUtf8 (s : String) (maxBytes : Nat) : String :=
  if s.utf8ByteSize ≤ maxBytes then s
  else if maxBytes < 3 then ""
  else
    let lim := maxBytes - 3
    let rec go (cs : List Char) (acc : String) (used : Nat) : String :=
      match cs with
      | [] => acc
      | c :: rest =>
        let sz := c.utf8Size
        if used + sz > lim then acc ++ "…"
        else go rest (acc.push c) (used + sz)
    go s.toList "" 0

private def messageToJson (m : Message) (rendered : String) : Json :=
  let data := truncateUtf8 rendered maxMessageDataBytes
  let baseFields : List (String × Json) := [
    ("severity", Json.str (severityToStr m.severity)),
    ("pos", Json.mkObj [("line", Json.num m.pos.line), ("column", Json.num m.pos.column)]),
    ("data", Json.str data)
  ]
  let fields := match m.endPos with
    | some ep => baseFields ++ [("endPos", Json.mkObj [("line", Json.num ep.line), ("column", Json.num ep.column)])]
    | none => baseFields
  Json.mkObj fields

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def isResourceLimitMsg (s : String) : Bool :=
  hasSubstr s "deterministic timeout"
    || hasSubstr s "(deterministic) timeout"
    || hasSubstr s "maximum recursion depth"
    || hasSubstr s "deep recursion"
    || hasSubstr s "excessive memory"

private def isSorryWarningText (s : String) : Bool :=
  hasSubstr s "uses 'sorry'" || hasSubstr s "uses ‘sorry’"

private def deltaUsesSorry (baseKEnv candKEnv : Kernel.Environment) : Bool := Id.run do
  for (n, ci) in candKEnv.constants.map₂.toList do
    if (baseKEnv.find? n).isNone then
      for used in collectConstantUsedNames ci do
        if used == ``sorryAx then
          return true
  return false

private def parseTargetNames (j : Json) : Except String (Array Name) := do
  match j.getObjVal? "target_names" with
  | .error _ | .ok .null => return #[]
  | .ok (.arr arr) =>
    let mut out : Array Name := #[]
    for el in arr do
      let nm ← parseNameJson el
      if !nm.isAnonymous then
        out := out.push nm
    return out
  | .ok _ => throw "invalid_target_names"

private def hasLinterOption (optsJson? : Option Json) : Bool :=
  match optsJson? with
  | some (.obj kvs) => kvs.toList.any fun (k, _) => k.startsWith "linter."
  | _ => false

/-- Conservative deny-list of side-effecting, IO, meta, or FileMap-sensitive constructs. -/
private def unsafeNeedles : Array String := #[
  "#eval", "#exit", "run_cmd", "run_elab", "run_meta", "run_tac", "by_elab",
  "initialize", "unsafe", "implemented_by", "@[extern", "extern ", "csimp",
  "IO", "«IO»", "EIO", "BaseIO", "ST.Ref", "System.", "FS.", "Process.",
  "include_str", "/dev/", "/proc/", "evalConst", "evalExpr",
  "env_extension", "registerEnvExtension", "register_option",
  "register_simp_attr", "register_label_attr", "declare_aesop_rule_sets",
  "elab", "simproc", "dsimproc", "macro", "syntax",
  "Elab.async", "cmdlineSnapshots", "trace.profiler", "debug.skipKernelTC",
  "warn.sorry", "maxHeartbeats", "maxRecDepth", "getFileMap", "fileMap",
  ".source", "inheritedTraceOptions", "lintersRef", "modifyEnv", "setEnv", "addDecl",
  "«"
]

private def isUnsafeForPrefixReuse (input : String) : Bool :=
  unsafeNeedles.any (hasSubstr input ·)

private def isTaintedOptionName (s : String) : Bool :=
  s == "maxHeartbeats" || s == "maxRecDepth" ||
  s == "synthInstance.maxHeartbeats" || s == "synthInstance.maxSize" ||
  s == "debug.skipKernelTC" || s.startsWith "debug." ||
  s == "warn.sorry" ||
  s == "Elab.async" || s == "Elab.cmdlineSnapshots" ||
  s == "trace.profiler" || s.startsWith "trace.profiler." || s.startsWith "profiler."

private def isBlockedSoundnessOptionName (s : String) : Bool :=
  s == "debug.skipKernelTC" || s.startsWith "debug." ||
  s == "Elab.async" || s == "Elab.cmdlineSnapshots"

private partial def hasSetOptionMatching (pred : String → Bool) (stx : Syntax) : Bool :=
  match stx with
  | .node _ kind args =>
    if kind == `Lean.Parser.Command.set_option then
      args.any fun a =>
        match a with
        | .ident _ _ val _ => pred val.toString
        | _ => hasSetOptionMatching pred a
    else
      args.any (hasSetOptionMatching pred)
  | _ => false

private partial def findBlockedOptionInSyntax? (stx : Syntax) : Option String :=
  match stx with
  | .node _ kind args =>
    if kind == `Lean.Parser.Command.set_option then
      args.findSome? fun a =>
        match a with
        | .ident _ _ val _ =>
          let s := val.toString
          if isBlockedSoundnessOptionName s then some s else none
        | _ => findBlockedOptionInSyntax? a
    else
      args.findSome? findBlockedOptionInSyntax?
  | _ => none

private def isTaintedKindName (k : Name) : Bool :=
  let leaf := match k.eraseMacroScopes with
    | .str _ seg => seg
    | _ => ""
  leaf == "eval" || leaf == "exit" || leaf == "unsafe" ||
  leaf == "runCmd" || leaf == "run_cmd" ||
  leaf == "runElab" || leaf == "run_elab" ||
  leaf == "runMeta" || leaf == "run_meta" ||
  leaf == "runTac" || leaf == "run_tac" ||
  leaf == "byElab" || leaf == "by_elab" ||
  leaf == "elab" || leaf == "elab_rules" || leaf == "builtin_elab" ||
  leaf == "macro" || leaf == "macro_rules" || leaf == "builtin_macro" ||
  leaf == "syntax" || leaf == "syntaxAbbrev" || leaf == "syntaxCat" || leaf == "declare_syntax_cat" ||
  leaf == "initialize" || leaf == "builtin_initialize" ||
  hasSubstr leaf "simproc" || hasSubstr leaf "dsimproc" ||
  leaf == "extern" || leaf == "implementedBy" || leaf == "implemented_by" || leaf == "csimp" ||
  leaf == "export" || leaf == "delab" || leaf == "initAttr" ||
  leaf == "declare_aesop_rule_sets" || leaf.startsWith "register_" || leaf == "registerEnvExtension"

private partial def isTaintedSyntax (stx : Syntax) : Bool :=
  match stx with
  | .node _ kind args =>
    if kind == `Lean.Parser.Command.set_option then
      hasSetOptionMatching isTaintedOptionName stx || args.any isTaintedSyntax
    else if isTaintedKindName kind then
      true
    else
      args.any isTaintedSyntax
  | .ident _ _ val _ =>
    let s := val.toString
    s == "init" || s == "builtin_init" || s == "extern" ||
    s == "implemented_by" || s == "csimp" || s == "export" ||
    s == "delab" || s == "norm_num" || s == "lintersRef" ||
    s == "modifyEnv" || s == "setEnv" || s == "addDecl" ||
    s == "inheritedTraceOptions" || s == "dsimproc_decl" || s == "simproc_decl" ||
    s == "IO" || s == "BaseIO" || s == "EIO" || s == "System"
  | .atom _ val =>
    val == "dsimproc_decl" || val == "simproc_decl" || val == "dsimproc" || val == "simproc" ||
    val == "#eval" || val == "run_elab" || val == "run_cmd" || val == "run_tac" ||
    val == "run_meta" || val == "by_elab" || val == "initialize" || val == "builtin_initialize" ||
    val == "register_option" || val == "register_simp_attr" || val == "register_label_attr" ||
    val == "declare_aesop_rule_sets" || val == "unsafe"
  | _ => false

private def isTaintedCodeWord (w : String) : Bool :=
  w == "#eval" || w == "#exit" ||
  w == "run_elab" || w == "run_cmd" || w == "run_tac" || w == "run_meta" || w == "by_elab" ||
  w == "simproc" || w == "simproc_decl" || w == "dsimproc" || w == "dsimproc_decl" ||
  w == "declare_aesop_rule_sets" || w == "register_simp_attr" ||
  w == "register_label_attr" || w == "register_option" ||
  w == "inheritedTraceOptions" || w == "lintersRef" ||
  w == "elab" || w == "elab_rules" || w == "macro" || w == "macro_rules" || w == "syntax" ||
  w == "initialize" || w == "builtin_initialize" || w == "unsafe" ||
  w == "extern" || w == "implemented_by" || w == "csimp" ||
  w == "modifyEnv" || w == "setEnv" || w == "addDecl" ||
  w == "IO" || w == "BaseIO" || w == "EIO" || w == "System" ||
  w == "debug.skipKernelTC" || w.startsWith "IO." || w.startsWith "System."

private def isWordByte (b : UInt8) : Bool :=
  (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || (b >= 48 && b <= 57) ||
  b == 95 || b == 39 || b == 46 || b == 35

/-- Scan non-comment, non-string Lean source tokens so even parse-recovery-dropped tokens taint the worker,
    while comments (`-- ...`, `/- ... -/`) and string/char literals never trigger false taint. -/
private def hasTaintedNonCommentToken (code : String) : Bool := Id.run do
  let bs := code.toUTF8
  let n := bs.size
  let mut i : Nat := 0
  let mut blockDepth : Nat := 0
  while i < n do
    let b := bs[i]!
    if blockDepth > 0 then
      if i + 1 < n && b == 47 && bs[i + 1]! == 45 then
        blockDepth := blockDepth + 1
        i := i + 2
      else if i + 1 < n && b == 45 && bs[i + 1]! == 47 then
        blockDepth := blockDepth - 1
        i := i + 2
      else
        i := i + 1
    else if i + 1 < n && b == 47 && bs[i + 1]! == 45 then
      blockDepth := 1
      i := i + 2
    else if i + 1 < n && b == 45 && bs[i + 1]! == 45 then
      i := i + 2
      while i < n && bs[i]! != 10 do
        i := i + 1
    else if b == 34 then
      i := i + 1
      while i < n do
        let sb := bs[i]!
        if sb == 92 then
          i := Nat.min n (i + 2)
        else if sb == 34 then
          i := i + 1
          break
        else
          i := i + 1
    else if b == 114 && i + 1 < n && (bs[i + 1]! == 35 || bs[i + 1]! == 34) && (i == 0 || !isWordByte bs[i - 1]!) then
      let mut hashes : Nat := 0
      let mut j := i + 1
      while j < n && bs[j]! == 35 do
        hashes := hashes + 1
        j := j + 1
      if j < n && bs[j]! == 34 then
        i := j + 1
        let mut closed := false
        while i < n && !closed do
          if bs[i]! == 34 then
            let mut k : Nat := 0
            let mut ok := true
            while k < hashes do
              if i + 1 + k >= n || bs[i + 1 + k]! != 35 then
                ok := false
                break
              k := k + 1
            if ok then
              i := i + 1 + hashes
              closed := true
            else
              i := i + 1
          else
            i := i + 1
      else
        let start := i
        i := i + 1
        while i < n && isWordByte bs[i]! do
          i := i + 1
        let tok := (String.fromUTF8? (bs.extract start i)).getD ""
        if isTaintedCodeWord tok then
          return true
    else if isWordByte b then
      let start := i
      i := i + 1
      while i < n && isWordByte bs[i]! do
        i := i + 1
      let tok := (String.fromUTF8? (bs.extract start i)).getD ""
      if isTaintedCodeWord tok then
        return true
    else
      i := i + 1
  return false

private def clearPrefixCache (cacheRef : IO.Ref PrefixCacheState) : IO Unit :=
  cacheRef.modify fun st =>
    if st.docs.isEmpty then st
    else { st with docs := #[], graveyard := st.graveyard ++ st.docs }

private def drainPrefixGraveyard (cacheRef : IO.Ref PrefixCacheState) : IO Unit :=
  cacheRef.modify fun st =>
    if st.graveyard.isEmpty then st
    else { st with graveyard := #[] }

private def readAnonRssBytes? : IO (Option Nat) := do
  try
    let statusTxt ← IO.FS.readFile "/proc/self/status"
    for ln in statusTxt.splitOn "\n" do
      if ln.startsWith "RssAnon:" then
        let rest := (ln.drop 8).trimAscii.toString
        let parts := rest.splitOn " " |>.filter (!·.isEmpty)
        if let some kb := parts[0]? >>= String.toNat? then
          return some (kb * 1024)
  catch _ => pure ()
  try
    let s ← IO.FS.readFile "/proc/self/statm"
    let parts := s.trimAscii.toString.splitOn " "
    let some res := parts[1]? >>= String.toNat? | return none
    let some shr := parts[2]? >>= String.toNat? | return none
    return some ((res - shr) * 4096)
  catch _ => return none

private def estReusable (d : CachedPrefixDoc) (common : Nat) : Nat := Id.run do
  let mut n : Nat := 0
  for step in d.steps do
    if step.parserState.pos.byteIdx <= common then
      n := n + 1
    else
      break
  return n

private def pickBestPrefixDoc
    (docs : Array CachedPrefixDoc) (scopeKey optionsKey : String)
    (maxHb : Nat) (wantInfo : Bool) (input : String) :
    Option (Nat × CachedPrefixDoc × Nat) := Id.run do
  let mut best? : Option (Nat × CachedPrefixDoc × Nat) := none
  let mut bestCommon : Nat := 0
  for idx in [0:docs.size] do
    if h : idx < docs.size then
      let d := docs[idx]'h
      if d.scopeKey == scopeKey && d.optionsKey == optionsKey &&
          d.maxHb == maxHb && d.wantInfo == wantInfo then
        let common := (d.src.firstDiffPos input).byteIdx
        let r := estReusable d common
        if r >= 1 then
          match best? with
          | some (_, _, br) =>
            if decide (r > br) || (r == br && decide (common >= bestCommon)) then
              best? := some (idx, d, r)
              bestCommon := common
          | none =>
            best? := some (idx, d, r)
            bestCommon := common
  return best?

private partial def isLeafDeclSyntax (stx : Syntax) : Bool :=
  let k := stx.getKind
  if k == `Lean.Parser.Command.declaration then
    let bodyKind := (stx.getArg 1).getKind
    bodyKind == `Lean.Parser.Command.theorem || bodyKind == `Lean.Parser.Command.example
  else if k == `Lean.Parser.Command.in then
    isLeafDeclSyntax (stx.getArg 2)
  else
    false

private def trimTrailingLeafSteps (steps : Array CachedCmdStep) : Array CachedCmdStep := Id.run do
  if steps.size < 2 then
    return #[]
  let mut cur := steps
  repeat
    match cur.back? with
    | some last =>
      if last.stx.getKind == `Lean.Parser.Command.end then
        cur := cur.pop
      else
        break
    | none => break
  match cur.back? with
  | some last =>
    if last.messages.hasErrors || isLeafDeclSyntax last.stx then cur.pop else cur
  | none => #[]

private def upsertPrefixDoc
    (docs : Array CachedPrefixDoc) (picked? : Option (Nat × Nat))
    (newDoc : CachedPrefixDoc) (maxDocs : Nat) :
    Array CachedPrefixDoc × Array CachedPrefixDoc := Id.run do
  if maxDocs == 0 then
    return (#[], docs)
  let mut keep : Array CachedPrefixDoc := Array.emptyWithCapacity (docs.size + 2)
  let mut evicted : Array CachedPrefixDoc := #[]
  match picked? with
  | some (pIdx, r) =>
    if hp : pIdx < docs.size then
      let old := docs[pIdx]'hp
      if decide (r >= newDoc.steps.size) then
        for idx in [0:docs.size] do
          if h : idx < docs.size then
            if idx != pIdx then
              keep := keep.push (docs[idx]'h)
        keep := keep.push old
      else if r == old.steps.size && decide (newDoc.steps.size > old.steps.size) then
        for idx in [0:docs.size] do
          if h : idx < docs.size then
            if idx != pIdx then
              keep := keep.push (docs[idx]'h)
        evicted := evicted.push old
        keep := keep.push newDoc
      else
        keep := docs.push newDoc
    else
      keep := docs.push newDoc
  | none =>
    keep := docs.push newDoc
  let mut start : Nat := 0
  while keep.size - start > maxDocs do
    if h : start < keep.size then
      evicted := evicted.push (keep[start]'h)
    start := start + 1
  return (keep.extract start keep.size, evicted)

private def drainSnapshotTasks
    (cmdState : Command.State) (cancelTk? : Option IO.CancelToken) :
    IO (Except Bool MessageLog) := do
  let hasSnaps := !cmdState.snapshotTasks.isEmpty
  if !hasSnaps then
    return .ok .empty
  let tree := Language.SnapshotTree.mk { diagnostics := .empty } cmdState.snapshotTasks
  if let some tk := cancelTk? then
    if ← tk.isSet then
      tree.children.forM (·.cancelRec)
      return .error true
    let cancelProm ← IO.Promise.new
    tk.onSet do
      tree.children.forM (·.cancelRec)
      cancelProm.resolve ()
    let waitAllTask ← tree.waitAll
    let doneTask : Task Bool := waitAllTask.map (sync := true) fun _ => true
    let cancelTask : Task Bool := cancelProm.result?.map (sync := true) fun _ => false
    let finished ← IO.waitAny [doneTask, cancelTask]
    cancelProm.resolve ()
    Runtime.hold tk
    if !finished || (← tk.isSet) then
      tree.children.forM (·.cancelRec)
      let deadline := (← IO.monoMsNow) + 50
      let mut quiescent ← IO.hasFinished doneTask
      while !quiescent do
        if (← IO.monoMsNow) >= deadline then break
        IO.sleep 5
        quiescent ← IO.hasFinished doneTask
      return .error (!quiescent)
  else
    let waitAllTask ← tree.waitAll
    let _ ← IO.wait waitAllTask
  let snapMsgs := tree.getAll.map (·.diagnostics.msgLog) |>.foldl (· ++ ·) .empty
  return .ok snapMsgs

private structure SyncElabResult where
  cmdState         : Command.State
  messages         : MessageLog
  heartbeats       : Nat
  actualHeartbeats : Nat
  reusedHeartbeats : Nat
  astTainted       : Bool
  reusedCmds       : Nat

private def clampProtectedScopes (scopes : List Command.Scope) (effectiveHb : Nat) : List Command.Scope :=
  scopes.map fun sc =>
    let curHb := sc.opts.get `maxHeartbeats effectiveHb
    let clampedHb := if curHb == 0 then effectiveHb else Nat.min effectiveHb curHb
    let curRec := sc.opts.get `maxRecDepth 2048
    let clampedRec := if curRec == 0 then 2048 else Nat.max 64 (Nat.min 4096 curRec)
    let o1 := sc.opts.set `maxHeartbeats clampedHb
    let o2 := o1.set `maxRecDepth clampedRec
    let o3 := o2.setBool `warn.sorry true
    let o4 := o3.setBool `debug.skipKernelTC false
    let o5 := Elab.async.set o4 false
    { sc with opts := o5 }

/-- Direct synchronous command loop with optional sound `stx.eqWithInfo` prefix reuse
    (no blind 2-command lookahead; always drains `snapshotTasks` under `Elab.async`). -/
private def processCommandsTier1Sync
    (inputCtx : Parser.InputContext)
    (baseCmdState : Command.State)
    (wantInfoTrees : Bool)
    (scopeKey optionsKey : String)
    (effectiveHb : Nat)
    (prefixCacheRef : IO.Ref PrefixCacheState)
    (prefixCacheMax prefixRssLimitMb : Nat)
    (allowPrefix : Bool)
    (cancelTk? : Option IO.CancelToken)
    (taintedRef : IO.Ref Bool)
    (dirtyRef : IO.Ref Bool) :
    IO (Except Bool SyncElabResult) := do
  if let some tk := cancelTk? then
    if ← tk.isSet then
      clearPrefixCache prefixCacheRef
      return .error false

  let usePrefix := allowPrefix && prefixCacheMax != 0 && !isUnsafeForPrefixReuse inputCtx.inputString
  let best? ← if usePrefix then
    let st ← prefixCacheRef.get
    pure (pickBestPrefixDoc st.docs scopeKey optionsKey effectiveHb wantInfoTrees inputCtx.inputString)
  else
    pure none

  let oldSteps : Array CachedCmdStep :=
    match best? with
    | some (_, d, _) => d.steps
    | none => #[]
  let firstDiffByte : Nat :=
    match best? with
    | some (_, d, _) => (d.src.firstDiffPos inputCtx.inputString).byteIdx
    | none => 0
  let totalBytes := inputCtx.inputString.utf8ByteSize

  let mut pstate : Parser.ModuleParserState := {}
  let mut cmdState : Command.State := { baseCmdState with
    messages := {}, traceState := {}, snapshotTasks := #[],
    infoState := { enabled := wantInfoTrees } }
  let mut allMsgs : MessageLog := {}
  let mut cmds : Array Syntax := #[]
  let mut newSteps : Array CachedCmdStep := #[]
  let mut stillMatching : Bool := usePrefix && best?.isSome
  let mut stepIdx : Nat := 0
  let mut reusedCount : Nat := 0
  let mut canCache : Bool := usePrefix
  let mut astTainted : Bool := false
  let mut actualHb : Nat := 0
  let mut reusedHb : Nat := 0

  repeat
    if let some tk := cancelTk? then
      if ← tk.isSet then
        clearPrefixCache prefixCacheRef
        return .error (← dirtyRef.get)
    let scope :: _ := cmdState.scopes
      | do
        clearPrefixCache prefixCacheRef
        throw <| IO.userError "empty command scope stack"
    let beginPos := pstate.pos
    let pmctx : Parser.ParserModuleContext := {
      env := cmdState.env
      options := scope.opts
      currNamespace := scope.currNamespace
      openDecls := scope.openDecls
    }
    let (stx, nextPState, parseMsgs) :=
      profileit "parsing" scope.opts fun _ =>
        Parser.parseCommand inputCtx pmctx pstate .empty

    if isTaintedSyntax stx then
      astTainted := true
      taintedRef.set true
      stillMatching := false
      canCache := false

    if parseMsgs.hasUnreported then
      stillMatching := false
      canCache := false

    -- Sound command-level prefix reuse: always reparse and verify exact `stx.eqWithInfo`,
    -- byte position, recovery state, and non-EOF boundary (NO blind 2-command lookahead!).
    let semiReuse? : Option CachedCmdStep :=
      if stillMatching then
        if h0 : stepIdx < oldSteps.size then
          let oldStep := oldSteps[stepIdx]'h0
          if !Parser.isTerminalCommand stx &&
             decide (nextPState.pos.byteIdx < totalBytes) &&
             decide (nextPState.pos.byteIdx <= firstDiffByte) &&
             nextPState.pos.byteIdx == oldStep.parserState.pos.byteIdx &&
             nextPState.recovering == oldStep.parserState.recovering &&
             stx.eqWithInfo oldStep.stx then
            some oldStep
          else none
        else none
      else none

    if let some step := semiReuse? then
      pstate := nextPState
      cmdState := step.cmdState
      allMsgs := allMsgs ++ step.messages
      reusedHb := reusedHb + step.heartbeats
      cmds := cmds.push step.stx
      newSteps := newSteps.push step
      reusedCount := reusedCount + 1
      stepIdx := stepIdx + 1
      continue

    stillMatching := false
    pstate := nextPState
    let mut stepMsgs : MessageLog := parseMsgs

    if let some blockedOpt := findBlockedOptionInSyntax? stx then
      astTainted := true
      taintedRef.set true
      canCache := false
      stepMsgs := stepMsgs.add {
        fileName := inputCtx.fileName
        severity := MessageSeverity.error
        pos      := inputCtx.fileMap.toPosition beginPos
        data     := s!"forbidden_option:{blockedOpt}"
      }
      allMsgs := allMsgs ++ stepMsgs
      cmds := cmds.push stx
      if Parser.isTerminalCommand stx then
        break
      stepIdx := stepIdx + 1
      continue

    let stepHb0 ← IO.getNumHeartbeats

    let cmdStateRef ← IO.mkRef { cmdState with
      messages := .empty, traceState := {}, snapshotTasks := #[] }
    let cmdCtx : Elab.Command.Context := {
      fileName  := inputCtx.fileName
      fileMap   := inputCtx.fileMap
      cmdPos    := beginPos
      snap?     := none
      cancelTk? := cancelTk?
    }
    dirtyRef.set true
    let (output, _) ←
      IO.FS.withIsolatedStreams (isolateStderr := true) do
        EIO.toBaseIO do
          Command.withLoggingExceptions
            (getResetInfoTrees *> Command.elabCommandTopLevel stx cmds)
            cmdCtx cmdStateRef
    cmdState ← cmdStateRef.get
    cmdState := { cmdState with scopes := clampProtectedScopes cmdState.scopes effectiveHb }
    let stepHb1 ← IO.getNumHeartbeats
    let stepHb := stepHb1 - stepHb0
    actualHb := actualHb + stepHb

    if let some tk := cancelTk? then
      if ← tk.isSet then
        let isDirty := !cmdState.snapshotTasks.isEmpty
        dirtyRef.set isDirty
        if isDirty then
          for st in cmdState.snapshotTasks do
            st.cancelRec
        clearPrefixCache prefixCacheRef
        Runtime.hold tk
        return .error isDirty

    stepMsgs := stepMsgs ++ cmdState.messages
    if !output.isEmpty then
      stepMsgs := stepMsgs.add {
        fileName := inputCtx.fileName
        severity := MessageSeverity.information
        pos      := inputCtx.fileMap.toPosition beginPos
        data     := output
      }

    match ← drainSnapshotTasks cmdState cancelTk? with
    | .error isDirty =>
      dirtyRef.set isDirty
      clearPrefixCache prefixCacheRef
      return .error isDirty
    | .ok snapMsgs =>
      dirtyRef.set false
      stepMsgs := stepMsgs ++ snapMsgs

    allMsgs := allMsgs ++ stepMsgs
    cmds := cmds.push stx
    if Parser.isTerminalCommand stx then
      break

    -- Never cache steps containing errors or sorry warnings.
    let mut stepBad := stepMsgs.hasErrors
    if !stepBad then
      for m in stepMsgs.toList do
        if m.severity == .warning then
          let txt ← m.data.toString
          if isSorryWarningText txt then
            stepBad := true
            break
    if stepBad then
      canCache := false

    if canCache then
      let savedCmdState : Command.State := { cmdState with
        messages := .empty
        traceState := {}
        snapshotTasks := #[]
        infoState := { enabled := wantInfoTrees } }
      newSteps := newSteps.push {
        stx
        parserState := pstate
        cmdState := savedCmdState
        messages := stepMsgs
        heartbeats := stepHb
      }
    stepIdx := stepIdx + 1

  if let some tk := cancelTk? then
    Runtime.hold tk

  if astTainted then
    clearPrefixCache prefixCacheRef
  else if usePrefix then
    let rssHigh ←
      if decide (prefixCacheMax > 1) && decide (prefixRssLimitMb > 0) then
        match ← readAnonRssBytes? with
        | some b => pure (decide (b > prefixRssLimitMb * 1048576))
        | none => pure false
      else
        pure false
    let trimmedSteps := if canCache then trimTrailingLeafSteps newSteps else #[]
    let wasHit := decide (reusedCount >= 1)
    prefixCacheRef.modify fun cur => Id.run do
      let mut next : PrefixCacheState := { cur with
        hits := if wasHit then cur.hits + 1 else cur.hits
        misses := if wasHit then cur.misses else cur.misses + 1
        reusedCmds := cur.reusedCmds + reusedCount }
      if decide (prefixCacheMax > 0) && !trimmedSteps.isEmpty && decide (totalBytes <= 262144) then
        let newDoc : CachedPrefixDoc := {
          scopeKey, optionsKey, maxHb := effectiveHb, wantInfo := wantInfoTrees,
          src := inputCtx.inputString,
          steps := trimmedSteps
        }
        let cap := if rssHigh then 1 else prefixCacheMax
        let pickedArg? := if wasHit then best?.map fun (idx, _, _) => (idx, reusedCount) else none
        let (docs, evicted) := upsertPrefixDoc cur.docs pickedArg? newDoc cap
        next := { next with docs, graveyard := next.graveyard ++ evicted }
      else if rssHigh && decide (cur.docs.size > 1) then
        let keepIdx := cur.docs.size - 1
        next := { next with
          docs := cur.docs.extract keepIdx cur.docs.size
          graveyard := next.graveyard ++ cur.docs.extract 0 keepIdx }
      return next

  let finalState : Command.State := { cmdState with messages := allMsgs }
  return .ok {
    cmdState := finalState
    messages := allMsgs
    heartbeats := actualHb + reusedHb
    actualHeartbeats := actualHb
    reusedHeartbeats := reusedHb
    astTainted
    reusedCmds := reusedCount
  }

/-- Splice a pre-compressed JSON object `"export":<raw>` into a compressed outer JSON object
    without re-parsing or double-serializing multi-MiB ASTs. -/
private def spliceExportJson (outerObj : Json) (exportRaw : String) : String :=
  let base := Json.compress outerObj
  if base.endsWith "}" && base.utf8ByteSize >= 2 then
    let stem := (0 : String.Pos.Raw).extract base ⟨base.utf8ByteSize - 1⟩
    let sep := if stem == "{" then "" else ","
    stem ++ sep ++ "\"export\":" ++ exportRaw ++ "}"
  else
    base

private def runElabExport
    (baseEnv : Environment)
    (j : Json)
    (rid? : Option String)
    (activeCancelRef? : Option ActiveCancelRef)
    (deferredDropRef : IO.Ref (Option Command.State))
    (prefixCacheRef : IO.Ref PrefixCacheState)
    (prefixCacheMax prefixRssLimitMb : Nat) : IO String := do
  let t0 ← IO.monoMsNow
  let code ← match j.getObjValAs? String "code" with
    | .ok s => pure s
    | .error _ =>
      return Json.compress <| Json.mkObj ([
        ("ok", Json.bool false),
        ("op", Json.str "elab_export"),
        ("error", Json.str "missing_code")
      ] ++ match rid? with | some r => [("rid", Json.str r)] | none => [])

  let targetNames ← match parseTargetNames j with
    | .ok ns => pure ns
    | .error e =>
      return Json.compress <| Json.mkObj ([
        ("ok", Json.bool false),
        ("op", Json.str "elab_export"),
        ("error", Json.str e)
      ] ++ match rid? with | some r => [("rid", Json.str r)] | none => [])

  let exportAlways := (j.getObjValAs? Bool "export_always").toOption.getD false
  let allowOpaque := (j.getObjValAs? Bool "allow_opaque").toOption.getD false
  let allowPrefix := (j.getObjValAs? Bool "prefix_cache").toOption.getD true
  let scopeKey := (j.getObjValAs? String "scope_key").toOption.getD ""
  let reqHbRaw := (j.getObjValAs? Nat "max_heartbeats").toOption.getD 400000
  let reqHb := if reqHbRaw == 0 then 400000 else Nat.min reqHbRaw 10000000

  let optsJson? := (j.getObjVal? "options").toOption
  let wantInfo := hasLinterOption optsJson?
  let optionsKey := match optsJson? with
    | some o => Json.compress o
    | none => "{}"
  let mut opts ← match ← applyOptionsJsonStrictIO {} optsJson? with
    | .ok o => pure o
    | .error e =>
      return Json.compress <| Json.mkObj ([
        ("ok", Json.bool true),
        ("op", Json.str "elab_export"),
        ("tier1_passed", Json.bool false),
        ("tainted", Json.bool false),
        ("dirty", Json.bool false),
        ("fast_reject_reason", Json.str e),
        ("resource_limit", Json.bool false),
        ("messages", Json.arr #[]),
        ("heartbeats", Json.num 0),
        ("actual_heartbeats", Json.num 0),
        ("reused_heartbeats", Json.num 0),
        ("tier1_ms", Json.num 0)
      ] ++ match rid? with | some r => [("rid", Json.str r)] | none => [])

  -- Enforce protected options strictly AFTER candidate options are applied.
  let candHb := opts.get `maxHeartbeats reqHb
  let effectiveHb := if candHb == 0 then reqHb else Nat.min reqHb candHb
  opts := opts.set `maxHeartbeats effectiveHb
  opts := opts.setBool `warn.sorry true
  opts := opts.setBool `debug.skipKernelTC false
  opts := Elab.async.set opts false

  -- Reset C++ kernel thread-local heartbeat counter + Lean IO heartbeat counter per check.
  resetKernelHeartbeat
  IO.setNumHeartbeats 0

  let (cancelTk?, preCancelled) ← match activeCancelRef? with
    | none => pure (none, false)
    | some ref => do
      let tk ← IO.CancelToken.new
      let hit ← ref.modifyGet fun
        | .idle pend | .running _ _ pend | .cancelled pend =>
          match rid? with
          | some r =>
            if pend.contains r then
              (true, .idle (erasePendingCancel pend (some r)))
            else
              (false, .running rid? tk pend)
          | none =>
            (false, .running none tk pend)
      if hit then
        tk.set
        pure (some tk, true)
      else
        pure (some tk, false)

  if preCancelled then
    clearPrefixCache prefixCacheRef
    let elapsedMs := (← IO.monoMsNow) - t0
    return Json.compress <| Json.mkObj ([
      ("ok", Json.bool true),
      ("op", Json.str "elab_export"),
      ("tier1_passed", Json.bool false),
      ("cancelled", Json.bool true),
      ("tainted", Json.bool false),
      ("dirty", Json.bool false),
      ("fast_reject_reason", Json.str "cancelled"),
      ("resource_limit", Json.bool false),
      ("messages", Json.arr #[]),
      ("heartbeats", Json.num 0),
      ("actual_heartbeats", Json.num 0),
      ("reused_heartbeats", Json.num 0),
      ("tier1_ms", Json.num elapsedMs)
    ] ++ match rid? with | some r => [("rid", Json.str r)] | none => [])

  let lexTainted := hasTaintedNonCommentToken code
  let taintedRef ← IO.mkRef lexTainted
  let dirtyRef ← IO.mkRef false
  let baseCmdState := Command.mkState baseEnv {} opts
  let inputCtx := Parser.mkInputContext code "<candidate>"
  let (elabRes, wasCancelled) ← try
    let res ← (processCommandsTier1Sync
      inputCtx baseCmdState wantInfo scopeKey optionsKey effectiveHb
      prefixCacheRef prefixCacheMax prefixRssLimitMb allowPrefix cancelTk?
      taintedRef dirtyRef).toBaseIO
    let cancelled ← match activeCancelRef? with
      | some ref => ref.modifyGet fun
        | .cancelled pend => (true, .idle (erasePendingCancel pend rid?))
        | .running _ _ pend => (false, .idle (erasePendingCancel pend rid?))
        | .idle pend => (false, .idle (erasePendingCancel pend rid?))
      | none => pure false
    pure (res, cancelled)
  finally
    activeCancelRef?.forM fun ref =>
      ref.modify fun
        | .idle pend | .running _ _ pend | .cancelled pend =>
          .idle (erasePendingCancel pend rid?)

  let t1 ← IO.monoMsNow
  let elapsedMs := t1 - t0
  let obsTainted ← taintedRef.get
  let obsDirty ← dirtyRef.get

  match elabRes with
  | .ok (.error isDirty) =>
    clearPrefixCache prefixCacheRef
    return Json.compress <| Json.mkObj ([
      ("ok", Json.bool true),
      ("op", Json.str "elab_export"),
      ("tier1_passed", Json.bool false),
      ("cancelled", Json.bool true),
      ("tainted", Json.bool obsTainted),
      ("dirty", Json.bool (isDirty || obsDirty)),
      ("fast_reject_reason", Json.str "cancelled"),
      ("resource_limit", Json.bool false),
      ("messages", Json.arr #[]),
      ("heartbeats", Json.num 0),
      ("actual_heartbeats", Json.num 0),
      ("reused_heartbeats", Json.num 0),
      ("tier1_ms", Json.num elapsedMs)
    ] ++ match rid? with | some r => [("rid", Json.str r)] | none => [])
  | .error ex =>
    clearPrefixCache prefixCacheRef
    let errStr := ex.toString
    if wasCancelled then
      return Json.compress <| Json.mkObj ([
        ("ok", Json.bool true),
        ("op", Json.str "elab_export"),
        ("tier1_passed", Json.bool false),
        ("cancelled", Json.bool true),
        ("tainted", Json.bool obsTainted),
        ("dirty", Json.bool true),
        ("fast_reject_reason", Json.str "cancelled"),
        ("resource_limit", Json.bool false),
        ("messages", Json.arr #[]),
        ("heartbeats", Json.num 0),
        ("actual_heartbeats", Json.num 0),
        ("reused_heartbeats", Json.num 0),
        ("tier1_ms", Json.num elapsedMs)
      ] ++ match rid? with | some r => [("rid", Json.str r)] | none => [])
    let resLim := isResourceLimitMsg errStr
    return Json.compress <| Json.mkObj ([
      ("ok", Json.bool true),
      ("op", Json.str "elab_export"),
      ("tier1_passed", Json.bool false),
      ("tainted", Json.bool obsTainted),
      ("dirty", Json.bool true),
      ("fast_reject_reason", Json.str (if resLim then "resource_limit" else "elab_exception")),
      ("resource_limit", Json.bool resLim),
      ("messages", Json.arr #[Json.mkObj [("severity", Json.str "error"), ("data", Json.str (truncateUtf8 errStr maxMessageDataBytes))]]),
      ("heartbeats", Json.num 0),
      ("actual_heartbeats", Json.num 0),
      ("reused_heartbeats", Json.num 0),
      ("tier1_ms", Json.num elapsedMs)
    ] ++ match rid? with | some r => [("rid", Json.str r)] | none => [])
  | .ok (.ok syncRes) =>
    let finalTainted := obsTainted || syncRes.astTainted
    if wasCancelled then
      clearPrefixCache prefixCacheRef
      let cancelDirty := obsDirty || !syncRes.cmdState.snapshotTasks.isEmpty
      return Json.compress <| Json.mkObj ([
        ("ok", Json.bool true),
        ("op", Json.str "elab_export"),
        ("tier1_passed", Json.bool false),
        ("cancelled", Json.bool true),
        ("tainted", Json.bool finalTainted),
        ("dirty", Json.bool cancelDirty),
        ("fast_reject_reason", Json.str "cancelled"),
        ("resource_limit", Json.bool false),
        ("messages", Json.arr #[]),
        ("heartbeats", Json.num syncRes.heartbeats),
        ("actual_heartbeats", Json.num syncRes.actualHeartbeats),
        ("reused_heartbeats", Json.num syncRes.reusedHeartbeats),
        ("tier1_ms", Json.num elapsedMs)
      ] ++ match rid? with | some r => [("rid", Json.str r)] | none => [])

    let finalCmdState := syncRes.cmdState
    let rawMsgs := syncRes.messages.toList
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
      if m.severity == .warning && isSorryWarningText txt then
        hasSorryWarning := true
      if msgJsons.size < maxMessagesPerReply then
        msgJsons := msgJsons.push (messageToJson m txt)

    -- MANDATORY SOUNDNESS INVARIANT: ALWAYS diff against original immutable `baseEnv`/`baseKEnv`,
    -- NEVER against any cached prefix step's `cmdState.env`!
    let baseKEnv := baseEnv.checked.get
    let candKEnv := finalCmdState.env.checked.get
    let hasSorry := hasSorryWarning || deltaUsesSorry baseKEnv candKEnv

    let mut missingTarget? : Option Name := none
    for tn in targetNames do
      let inDelta := (baseKEnv.find? tn).isNone && (candKEnv.constants.map₂.find? tn).isSome
      if !inDelta then
        missingTarget? := some tn
        break

    let mut fastReject? : Option String :=
      if hasResourceLimit then some "resource_limit"
      else if hasError then some "elab_error"
      else if hasSorry then some "sorry_detected"
      else if let some tn := missingTarget? then some s!"target_missing:{tn}"
      else none

    -- Fast-reject candidate policy violations (forbidden attrs, axiom/unsafe/partial/opaque/ofReduceBool)
    -- in Tier-1 before setting `tier1_passed: true` so expected policy rejects never trigger false Tier-2 alarms.
    if fastReject?.isNone then
      let deltaDecls := extractDeltaConstants baseKEnv candKEnv
      let mut deltaNames : Std.HashSet Name := {}
      for (n, _) in deltaDecls do
        deltaNames := deltaNames.insert n
      let forbidden := detectForbiddenAttrs baseEnv finalCmdState.env deltaNames
      if !forbidden.isEmpty then
        let a := forbidden[0]!
        fastReject? := some s!"forbidden_attr:{a.attr}:{a.name}"
      else
        for (n, ci) in deltaDecls do
          if fastReject?.isSome then break
          if ci.isUnsafe then
            fastReject? := some s!"unsafe_declaration_forbidden:{n}"
          else if ci.isPartial then
            fastReject? := some s!"partial_declaration_forbidden:{n}"
          else
            match ci with
            | .axiomInfo _ =>
              fastReject? := some s!"candidate_axiom_forbidden:{n}"
            | .quotInfo _ =>
              fastReject? := some s!"candidate_quot_forbidden:{n}"
            | .opaqueInfo _ =>
              if !allowOpaque then
                fastReject? := some s!"opaque_declaration_forbidden:{n}"
            | _ => pure ()
          if fastReject?.isNone then
            for used in collectConstantUsedNames ci do
              if used == ``Lean.reduceBool || used == ``Lean.reduceNat || isNeverAllowedAxiom used then
                fastReject? := some s!"forbidden_primitive_before_replay:{used}"
                break

    let shouldExport := fastReject?.isNone || exportAlways
    let mut extra : List (String × Json) := []
    let mut tier1Passed := fastReject?.isNone
    let mut splicedExport? : Option String := none
    if shouldExport then
      match exportDeltaJsonString baseEnv finalCmdState.env with
      | .ok (expStr, declCount, exprCount, forbidden) =>
        if expStr.contains '\n' || expStr.contains '\r' then
          tier1Passed := false
          extra := extra ++ [("export_error", Json.str "export_newline_violation")]
        else
          if !forbidden.isEmpty && fastReject?.isNone then
            let a := forbidden[0]!
            fastReject? := some s!"forbidden_attr:{a.attr}:{a.name}"
            tier1Passed := false
          extra := extra ++ [
            ("delta_decls", Json.num declCount),
            ("delta_exprs", Json.num exprCount),
            ("forbidden_attrs_count", Json.num forbidden.size)
          ]
          if tier1Passed || exportAlways then
            splicedExport? := some expStr
      | .error expErr =>
        tier1Passed := false
        extra := extra ++ [("export_error", Json.str expErr)]

    let mut fields : List (String × Json) := [
      ("ok", Json.bool true),
      ("op", Json.str "elab_export"),
      ("tier1_passed", Json.bool tier1Passed),
      ("resource_limit", Json.bool hasResourceLimit),
      ("tainted", Json.bool finalTainted),
      ("dirty", Json.bool false),
      ("prefix_reused_cmds", Json.num syncRes.reusedCmds),
      ("messages", Json.arr msgJsons),
      ("heartbeats", Json.num syncRes.heartbeats),
      ("actual_heartbeats", Json.num syncRes.actualHeartbeats),
      ("reused_heartbeats", Json.num syncRes.reusedHeartbeats),
      ("tier1_ms", Json.num elapsedMs)
    ]
    if let some r := fastReject? then
      fields := fields ++ [("fast_reject_reason", Json.str r)]
    fields := fields ++ extra
    if let some r := rid? then
      fields := fields ++ [("rid", Json.str r)]

    -- Defer dropping `finalCmdState` until after `out.flush` so RC teardown leaves the critical path.
    deferredDropRef.set (some finalCmdState)
    let outer := Json.mkObj fields
    match splicedExport? with
    | some expStr => return spliceExportJson outer expStr
    | none => return Json.compress outer

private def watchCancelFd (fd : String) (resultFd? : Option String) : IO (Option ActiveCancelRef) := do
  try
    let some n := fd.toNat? | throw (IO.userError "expected a file descriptor")
    if n == 0 then throw (IO.userError "stdin is reserved for commands")
    if let some rfd := resultFd? then
      if rfd.toNat? == some n then
        throw (IO.userError "cancel_fd collides with result_fd")
    let h ← IO.FS.Handle.mk s!"/proc/self/fd/{n}" .read <|> IO.FS.Handle.mk s!"/dev/fd/{n}" .read
    let activeCancelRef : ActiveCancelRef ← IO.mkRef (.idle #[])
    discard <| IO.asTask (prio := .dedicated) do
      try
        repeat
          let line ← h.getLine
          if line.isEmpty then break
          let trimmed := line.trimAscii.toString
          if trimmed.isEmpty then continue
          let tag? : Option String :=
            match Json.parse trimmed with
            | .ok j =>
              match j.getObjValAs? String "op", j.getObjValAs? String "rid" with
              | .ok "cancel", .ok r => if r.isEmpty then none else some r
              | _, _ => none
            | .error _ => none
          if let some tag := tag? then
            let tk? ← activeCancelRef.modifyGet fun
              | .running rid? tk pend =>
                if rid? == some tag then
                  (some tk, .cancelled pend)
                else
                  (none, .running rid? tk (pushPendingCancel pend tag))
              | .idle pend =>
                (none, .idle (pushPendingCancel pend tag))
              | .cancelled pend =>
                (none, .cancelled (pushPendingCancel pend tag))
            if let some tk := tk? then tk.set
      catch ex => IO.eprintln s!"warning: cancel fd {fd}: {ex}"
    return some activeCancelRef
  catch ex =>
    IO.eprintln s!"warning: cancel fd {fd}: {ex}"
    return none

private partial def loop
    (baseEnv : Environment)
    (baseImports : Array String)
    (reader : BoundedLineReader)
    (out : IO.FS.Stream)
    (activeCancelRef? : Option ActiveCancelRef)
    (deferredDropRef : IO.Ref (Option Command.State))
    (prefixCacheRef : IO.Ref PrefixCacheState)
    (prefixCacheMax prefixRssLimitMb : Nat) : IO Unit := do
  match ← readLineBounded reader maxFrameBytes with
  | none => return ()
  | some (.error readErr) =>
    writeJsonLine out <| Json.mkObj [
      ("ok", Json.bool false),
      ("error", Json.str readErr)
    ]
    loop baseEnv baseImports reader out activeCancelRef? deferredDropRef prefixCacheRef prefixCacheMax prefixRssLimitMb
  | some (.ok line) =>
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then
      loop baseEnv baseImports reader out activeCancelRef? deferredDropRef prefixCacheRef prefixCacheMax prefixRssLimitMb
    else
      deferredDropRef.set none
      drainPrefixGraveyard prefixCacheRef
      let respStr ← match precheckJsonLine trimmed maxFrameBytes maxJsonNesting with
        | .error preErr =>
          let rid? := extractRidBestEffort trimmed
          pure <| Json.compress <| Json.mkObj ([
            ("ok", Json.bool false),
            ("error", Json.str preErr)
          ] ++ match rid? with | some r => [("rid", Json.str r)] | none => [])
        | .ok () =>
          match Json.parse trimmed with
          | .error e =>
            let rid? := extractRidBestEffort trimmed
            pure <| Json.compress <| Json.mkObj ([
              ("ok", Json.bool false),
              ("error", Json.str s!"json_parse_error:{e}")
            ] ++ match rid? with | some r => [("rid", Json.str r)] | none => [])
          | .ok j =>
          let rid? := (j.getObjValAs? String "rid").toOption
          let op := (j.getObjValAs? String "op").toOption.getD ""
          match op with
          | "ping" =>
            pure <| Json.compress <| Json.mkObj ([
              ("ok", Json.bool true),
              ("op", Json.str "ping"),
              ("base_imports", Json.arr (baseImports.map Json.str)),
              ("lean_version", Json.str Lean.versionString),
              ("lean_githash", Json.str Lean.githash)
            ] ++ match rid? with | some r => [("rid", Json.str r)] | none => [])
          | "stats" =>
            let pst ← prefixCacheRef.get
            pure <| Json.compress <| Json.mkObj ([
              ("ok", Json.bool true),
              ("op", Json.str "stats"),
              ("prefix_cache_docs", Json.num pst.docs.size),
              ("prefix_cache_hits", Json.num pst.hits),
              ("prefix_cache_misses", Json.num pst.misses),
              ("prefix_cache_reused_cmds", Json.num pst.reusedCmds)
            ] ++ match rid? with | some r => [("rid", Json.str r)] | none => [])
          | "elab_export" =>
            runElabExport baseEnv j rid? activeCancelRef? deferredDropRef prefixCacheRef prefixCacheMax prefixRssLimitMb
          | _ =>
            pure <| Json.compress <| Json.mkObj ([
              ("ok", Json.bool false),
              ("error", Json.str s!"unknown_op:{op}")
            ] ++ match rid? with | some r => [("rid", Json.str r)] | none => [])
      writeRawLine out respStr
      deferredDropRef.set none
      drainPrefixGraveyard prefixCacheRef
      loop baseEnv baseImports reader out activeCancelRef? deferredDropRef prefixCacheRef prefixCacheMax prefixRssLimitMb

private def collectFlagValues (args : List String) (flag : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut rest := args
  while let a :: b :: tail := rest do
    if a == flag then
      out := out.push b
      rest := tail
    else
      rest := b :: tail
  return out

unsafe def runMain (args : List String) : IO Unit := do
  let mut libs : Array String := #[]
  for envName in #["LEAN_RL_PRECOMPILED_SO", "LEAN_SERVER_PRECOMPILED_SO"] do
    if let some raw := ← IO.getEnv envName then
      for p in raw.splitOn ":" do
        let trimmed := p.trimAscii.toString
        if !trimmed.isEmpty then
          libs := libs.push trimmed
  for p in collectFlagValues args "--load-dynlib" do
    let trimmed := p.trimAscii.toString
    if !trimmed.isEmpty then
      libs := libs.push trimmed

  let mut loadedDynlibs : Array String := #[]
  let mut failedDynlibs : Array String := #[]
  let mut seenLibs : Array String := #[]
  for p in libs do
    let canon ← try (·.toString) <$> IO.FS.realPath p catch _ => pure p
    if seenLibs.contains canon then continue
    seenLibs := seenLibs.push canon
    try
      Lean.loadDynlib canon
      loadedDynlibs := loadedDynlibs.push canon
    catch ex =>
      failedDynlibs := failedDynlibs.push canon
      IO.eprintln s!"warning: could not load {canon}: {ex}"

  let profile := ((← IO.getEnv "LEAN_RL_PROFILE").getD "").trimAscii.toString.toLower
  let isStrict := profile == "strict" || profile == "repro" || profile == "reproducible"
  let mut prefixCacheMax : Nat :=
    match ← IO.getEnv "LEAN_RL_PREFIX_CACHE_DOCS" with
    | some raw => raw.trimAscii.toString.toNat?.getD (if isStrict then 0 else 8)
    | none => if isStrict then 0 else 8
  if let some raw := getFlagValue args "--prefix-cache-docs" then
    prefixCacheMax := raw.trimAscii.toString.toNat?.getD prefixCacheMax
  if isStrict then
    prefixCacheMax := 0

  let mut prefixRssLimitMb : Nat :=
    match ← IO.getEnv "LEAN_RL_PREFIX_CACHE_RSS_MB" with
    | some raw => raw.trimAscii.toString.toNat?.getD 1400
    | none => 1400
  if let some raw := getFlagValue args "--prefix-cache-rss-mb" then
    prefixRssLimitMb := raw.trimAscii.toString.toNat?.getD prefixRssLimitMb

  if args.contains "--capabilities" then
    let out ← IO.getStdout
    writeJsonLine out <| Json.mkObj [
      ("leancheck_tier1", Json.bool true),
      ("ndjson", Json.bool true),
      ("ephemeral", Json.bool true),
      ("leak_env", Json.bool true),
      ("rid", Json.bool true),
      ("heartbeats", Json.bool true),
      ("sync_elab", Json.bool true),
      ("deferred_drop", Json.bool true),
      ("cancel_fd", Json.bool true),
      ("load_dynlib", Json.bool true),
      ("prefix_cache_sync", Json.bool (prefixCacheMax != 0)),
      ("ast_taint", Json.bool true),
      ("loaded_dynlibs", Json.arr (loadedDynlibs.map Json.str)),
      ("failed_dynlibs", Json.arr (failedDynlibs.map Json.str)),
      ("protocol", Json.str protocolVersion)
    ]
    IO.Process.exit 0

  let resultFd? := getFlagValue args "--result-fd"
  let cancelFd? ← match getFlagValue args "--cancel-fd" with
    | some s => pure (some s)
    | none => IO.getEnv "LEAN_RL_CANCEL_FD"

  let out ← openOutputStream resultFd?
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

  -- Keep both refs local to `runMain` (never `initialize` globals) so objects stay ST
  -- and take the fast single-threaded RC teardown path.
  let deferredDropRef ← IO.mkRef (none : Option Command.State)
  let prefixCacheRef ← IO.mkRef ({} : PrefixCacheState)
  let activeCancelRef? ← cancelFd?.bindM (watchCancelFd · resultFd?)
  let reader ← mkBoundedLineReader (← IO.getStdin)
  let baseImportNames := imports.map fun i => i.module.toString
  loop baseEnv baseImportNames reader out activeCancelRef? deferredDropRef prefixCacheRef prefixCacheMax prefixRssLimitMb
  if activeCancelRef?.isSome then
    out.flush
    IO.Process.forceExit 0
  IO.Process.exit 0

end LeanRL.Tier1

unsafe def main (args : List String) : IO Unit :=
  LeanRL.Tier1.runMain args
