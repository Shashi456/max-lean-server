import Lean
import LeanRL.Protocol
import LeanRL.Exporter

namespace LeanRL.Tier1

open Lean Elab

private def maxMessagesPerReply : Nat := 128
private def maxMessageDataBytes : Nat := 4096
private def maxPendingCancels : Nat := 32

inductive CancelSlot where
  | idle (pending : Array String := #[])
  | running (rid? : Option String) (tk : IO.CancelToken) (pending : Array String := #[])
  | cancelled (pending : Array String := #[])

private def pushPendingCancel (arr : Array String) (r : String) : Array String :=
  if r.isEmpty || arr.contains r then arr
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
    let mut lastErr := "open_failed"
    for p in #[s!"/proc/self/fd/{fdStr}", s!"/dev/fd/{fdStr}"] do
      try
        return IO.FS.Stream.ofHandle (← IO.FS.Handle.mk p IO.FS.Mode.write)
      catch ex =>
        lastErr := ex.toString
    throw <| IO.userError s!"failed_to_open_result_fd:{fdStr}:{lastErr}"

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
        if used + sz > lim then acc ++ "…" else go rest (acc.push c) (used + sz)
    go s.toList "" 0

private def messageToJson (m : Message) (rendered : String) : Json :=
  let posJson (p : Position) := Json.mkObj [("line", Json.num p.line), ("column", Json.num p.column)]
  Json.mkObj ([
    ("severity", Json.str (severityToStr m.severity)),
    ("pos", posJson m.pos),
    ("data", Json.str (truncateUtf8 rendered maxMessageDataBytes))
  ] ++ match m.endPos with | some ep => [("endPos", posJson ep)] | none => [])

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def detectResourceLimitKind? (s : String) : Option String :=
  if hasSubstr s "excessive memory" || hasSubstr s "out of memory" then
    some "memory"
  else if hasSubstr s "maximum recursion depth" || hasSubstr s "deep recursion" then
    some "rec_depth"
  else if hasSubstr s "deterministic timeout" || hasSubstr s "(deterministic) timeout" then
    some "heartbeats"
  else
    none

private def isResourceLimitMsg (s : String) : Bool :=
  (detectResourceLimitKind? s).isSome

private def isSorryWarningText (s : String) : Bool :=
  hasSubstr s "uses 'sorry'" || hasSubstr s "uses ‘sorry’"

private def deltaUsesSorry (baseKEnv candKEnv : Kernel.Environment) : Bool := Id.run do
  for (n, ci) in candKEnv.constants.map₂.toList do
    if (baseKEnv.find? n).isNone && (collectConstantUsedNames ci).contains ``sorryAx then
      return true
  return false

private def parseTargetNames (j : Json) : Except String (Array Name) := do
  match j.getObjVal? "target_names" with
  | .error _ | .ok .null => return #[]
  | .ok (.arr arr) =>
    let mut out : Array Name := #[]
    for el in arr do
      let nm ← parseNameJson el
      if !nm.isAnonymous then out := out.push nm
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
  match s with
  | "maxHeartbeats" | "maxRecDepth" | "synthInstance.maxHeartbeats" | "synthInstance.maxSize"
  | "debug.skipKernelTC" | "warn.sorry" | "Elab.async" | "Elab.cmdlineSnapshots" | "trace.profiler" => true
  | _ => s.startsWith "debug." || s.startsWith "trace.profiler." || s.startsWith "profiler."

private def isBlockedSoundnessOptionName (s : String) : Bool :=
  s == "debug.skipKernelTC" || s.startsWith "debug." || s == "Elab.async" || s == "Elab.cmdlineSnapshots"

private def isSetOptionKind (kind : Name) : Bool :=
  kind == `Lean.Parser.Command.set_option ||
  kind == `Lean.Parser.Term.set_option ||
  kind == `Lean.Parser.Tactic.set_option

private partial def findSetOptionMatching? (pred : String → Bool) (stx : Syntax) : Option String :=
  match stx with
  | .node _ kind args =>
    if isSetOptionKind kind then
      let optHit? := match (args[1]? : Option Syntax) with
        | some (.ident _ _ val _) =>
          let s := val.eraseMacroScopes.toString
          if pred s then some s else none
        | _ => none
      optHit? <|> args.findSome? (findSetOptionMatching? pred)
    else
      args.findSome? (findSetOptionMatching? pred)
  | _ => none

private partial def findBlockedOptionInSyntax? (effectiveHb : Nat) (stx : Syntax) : Option String :=
  match stx with
  | .node _ kind args =>
    if isSetOptionKind kind then
      let direct? := match (args[1]? : Option Syntax) with
        | some (.ident _ _ val _) =>
          let s := val.eraseMacroScopes.toString
          if isBlockedSoundnessOptionName s then
            some s
          else if s == "maxHeartbeats" && effectiveHb > 0 then
            match (args[3]? : Option Syntax) >>= Syntax.isNatLit? with
            | some v => if v == 0 || v > effectiveHb then some s else none
            | none => some s
          else if s == "maxRecDepth" then
            match (args[3]? : Option Syntax) >>= Syntax.isNatLit? with
            | some v => if v == 0 || v > 4096 then some s else none
            | none => some s
          else
            none
        | _ => none
      direct? <|> args.findSome? (findBlockedOptionInSyntax? effectiveHb)
    else
      args.findSome? (findBlockedOptionInSyntax? effectiveHb)
  | _ => none

private def isTaintedKindName (k : Name) : Bool :=
  let leaf := match k.eraseMacroScopes with | .str _ seg => seg | _ => ""
  match leaf with
  | "eval" | "exit" | "unsafe" | "runCmd" | "run_cmd" | "runElab" | "run_elab"
  | "runMeta" | "run_meta" | "runTac" | "run_tac" | "byElab" | "by_elab"
  | "elab" | "elab_rules" | "builtin_elab" | "macro" | "macro_rules" | "builtin_macro"
  | "syntax" | "syntaxAbbrev" | "syntaxCat" | "declare_syntax_cat"
  | "initialize" | "builtin_initialize" | "extern" | "implementedBy" | "implemented_by"
  | "csimp" | "export" | "delab" | "initAttr" | "declare_aesop_rule_sets" | "registerEnvExtension" => true
  | _ => hasSubstr leaf "simproc" || hasSubstr leaf "dsimproc" || leaf.startsWith "register_"

private partial def isTaintedSyntax : Syntax → Bool
  | stx@(.node _ kind args) =>
    if isSetOptionKind kind then
      (findSetOptionMatching? isTaintedOptionName stx).isSome || args.any isTaintedSyntax
    else
      isTaintedKindName kind || args.any isTaintedSyntax
  | .ident _ _ val _ =>
    match val.toString with
    | "init" | "builtin_init" | "extern" | "implemented_by" | "csimp" | "export"
    | "delab" | "norm_num" | "lintersRef" | "modifyEnv" | "setEnv" | "addDecl"
    | "inheritedTraceOptions" | "dsimproc_decl" | "simproc_decl"
    | "IO" | "BaseIO" | "EIO" | "System" => true
    | _ => false
  | .atom _ val =>
    match val with
    | "dsimproc_decl" | "simproc_decl" | "dsimproc" | "simproc"
    | "#eval" | "run_elab" | "run_cmd" | "run_tac" | "run_meta" | "by_elab"
    | "initialize" | "builtin_initialize" | "register_option" | "register_simp_attr"
    | "register_label_attr" | "declare_aesop_rule_sets" | "unsafe" => true
    | _ => false
  | _ => false

private def isTaintedCodeWord (w : String) : Bool :=
  match w with
  | "#eval" | "#exit" | "run_elab" | "run_cmd" | "run_tac" | "run_meta" | "by_elab"
  | "simproc" | "simproc_decl" | "dsimproc" | "dsimproc_decl"
  | "declare_aesop_rule_sets" | "register_simp_attr" | "register_label_attr" | "register_option"
  | "inheritedTraceOptions" | "lintersRef" | "elab" | "elab_rules" | "macro" | "macro_rules" | "syntax"
  | "initialize" | "builtin_initialize" | "unsafe" | "extern" | "implemented_by" | "csimp"
  | "modifyEnv" | "setEnv" | "addDecl" | "IO" | "BaseIO" | "EIO" | "System" | "debug.skipKernelTC" => true
  | _ => w.startsWith "IO." || w.startsWith "System."

private def isWordByte (b : UInt8) : Bool :=
  (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || (b >= 48 && b <= 57) ||
  b == 95 || b == 39 || b == 46 || b == 35

/-- Scan non-comment, non-string Lean source tokens so parse-recovery-dropped tokens still taint
    the worker while comments and string literals never trigger false taint. -/
private def hasTaintedNonCommentToken (code : String) : Bool := Id.run do
  let bs := code.toUTF8
  let n := bs.size
  let mut i : Nat := 0
  let mut blockDepth : Nat := 0
  while i < n do
    let b := bs[i]!
    if blockDepth > 0 then
      if i + 1 < n && b == 47 && bs[i + 1]! == 45 then blockDepth := blockDepth + 1; i := i + 2
      else if i + 1 < n && b == 45 && bs[i + 1]! == 47 then blockDepth := blockDepth - 1; i := i + 2
      else i := i + 1
    else if i + 1 < n && b == 47 && bs[i + 1]! == 45 then
      blockDepth := 1; i := i + 2
    else if i + 1 < n && b == 45 && bs[i + 1]! == 45 then
      i := i + 2
      while i < n && bs[i]! != 10 do i := i + 1
    else if b == 34 then
      i := i + 1
      while i < n do
        let sb := bs[i]!
        if sb == 92 then i := Nat.min n (i + 2)
        else if sb == 34 then i := i + 1; break
        else i := i + 1
    else
      if b == 114 && i + 1 < n && (bs[i + 1]! == 35 || bs[i + 1]! == 34) && (i == 0 || !isWordByte bs[i - 1]!) then
        let mut hashes : Nat := 0
        let mut j := i + 1
        while j < n && bs[j]! == 35 do hashes := hashes + 1; j := j + 1
        if j < n && bs[j]! == 34 then
          i := j + 1
          let mut closed := false
          while i < n && !closed do
            if bs[i]! == 34 then
              let mut k : Nat := 0
              let mut ok := true
              while k < hashes do
                if i + 1 + k >= n || bs[i + 1 + k]! != 35 then ok := false; break
                k := k + 1
              if ok then i := i + 1 + hashes; closed := true else i := i + 1
            else i := i + 1
          continue
      if isWordByte b then
        let start := i
        i := i + 1
        while i < n && isWordByte bs[i]! do i := i + 1
        if isTaintedCodeWord ((String.fromUTF8? (bs.extract start i)).getD "") then return true
      else
        i := i + 1
  return false

private def clearPrefixCache (cacheRef : IO.Ref PrefixCacheState) : IO Unit :=
  cacheRef.modify fun st => if st.docs.isEmpty then st else { st with docs := #[], graveyard := st.graveyard ++ st.docs }

private def drainPrefixGraveyard (cacheRef : IO.Ref PrefixCacheState) : IO Unit :=
  cacheRef.modify fun st => if st.graveyard.isEmpty then st else { st with graveyard := #[] }

private def readAnonRssBytes? : IO (Option Nat) := do
  try
    for ln in (← IO.FS.readFile "/proc/self/status").splitOn "\n" do
      if ln.startsWith "RssAnon:" then
        let parts := ((ln.drop 8).trimAscii.toString.splitOn " ").filter (!·.isEmpty)
        if let some kb := parts[0]? >>= String.toNat? then return some (kb * 1024)
  catch _ => pure ()
  try
    let parts := (← IO.FS.readFile "/proc/self/statm").trimAscii.toString.splitOn " "
    let some res := parts[1]? >>= String.toNat? | return none
    let some shr := parts[2]? >>= String.toNat? | return none
    return some ((res - shr) * 4096)
  catch _ => return none

private def estReusable (d : CachedPrefixDoc) (common : Nat) : Nat := Id.run do
  let mut n : Nat := 0
  for step in d.steps do
    if step.parserState.pos.byteIdx <= common then n := n + 1 else break
  return n

private def pickBestPrefixDoc (docs : Array CachedPrefixDoc) (scopeKey optionsKey : String)
    (maxHb : Nat) (wantInfo : Bool) (input : String) : Option (Nat × CachedPrefixDoc × Nat) := Id.run do
  let mut best? : Option (Nat × CachedPrefixDoc × Nat) := none
  let mut bestCommon : Nat := 0
  for idx in [0:docs.size] do
    if h : idx < docs.size then
      let d := docs[idx]'h
      if d.scopeKey == scopeKey && d.optionsKey == optionsKey && d.maxHb == maxHb && d.wantInfo == wantInfo then
        let common := (d.src.firstDiffPos input).byteIdx
        let r := estReusable d common
        if r >= 1 then
          let better := match best? with
            | some (_, _, br) => decide (r > br) || (r == br && decide (common >= bestCommon))
            | none => true
          if better then
            best? := some (idx, d, r)
            bestCommon := common
  return best?

private partial def isLeafDeclSyntax (stx : Syntax) : Bool :=
  match stx.getKind with
  | `Lean.Parser.Command.declaration =>
    let bk := (stx.getArg 1).getKind
    bk == `Lean.Parser.Command.theorem || bk == `Lean.Parser.Command.example
  | `Lean.Parser.Command.in => isLeafDeclSyntax (stx.getArg 2)
  | _ => false

private def trimTrailingLeafSteps (steps : Array CachedCmdStep) : Array CachedCmdStep := Id.run do
  if steps.size < 2 then return #[]
  let mut cur := steps
  while cur.back?.any (·.stx.getKind == `Lean.Parser.Command.end) do
    cur := cur.pop
  match cur.back? with
  | some last => if last.messages.hasErrors || isLeafDeclSyntax last.stx then cur.pop else cur
  | none => #[]

private def upsertPrefixDoc (docs : Array CachedPrefixDoc) (picked? : Option (Nat × Nat))
    (newDoc : CachedPrefixDoc) (maxDocs : Nat) : Array CachedPrefixDoc × Array CachedPrefixDoc := Id.run do
  if maxDocs == 0 then return (#[], docs)
  let withoutIdx (skip : Nat) : Array CachedPrefixDoc := Id.run do
    let mut out : Array CachedPrefixDoc := Array.emptyWithCapacity (docs.size + 1)
    for idx in [0:docs.size] do
      if h : idx < docs.size then
        if idx != skip then out := out.push (docs[idx]'h)
    return out
  let mut keep : Array CachedPrefixDoc := #[]
  let mut evicted : Array CachedPrefixDoc := #[]
  match picked? with
  | some (pIdx, r) =>
    if hp : pIdx < docs.size then
      let old := docs[pIdx]'hp
      if decide (r >= newDoc.steps.size) then
        keep := (withoutIdx pIdx).push old
      else if r == old.steps.size && decide (newDoc.steps.size > old.steps.size) then
        evicted := evicted.push old
        keep := (withoutIdx pIdx).push newDoc
      else
        keep := docs.push newDoc
    else
      keep := docs.push newDoc
  | none => keep := docs.push newDoc
  let mut start : Nat := 0
  while keep.size - start > maxDocs do
    if h : start < keep.size then evicted := evicted.push (keep[start]'h)
    start := start + 1
  return (keep.extract start keep.size, evicted)

private def drainSnapshotTasks (cmdState : Command.State) (cancelTk? : Option IO.CancelToken) :
    IO (Except Bool MessageLog) := do
  if cmdState.snapshotTasks.isEmpty then return .ok .empty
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
      while !quiescent && (← IO.monoMsNow) < deadline do
        IO.sleep 5
        quiescent ← IO.hasFinished doneTask
      return .error (!quiescent)
  else
    let _ ← IO.wait (← tree.waitAll)
  return .ok (tree.getAll.map (·.diagnostics.msgLog) |>.foldl (· ++ ·) .empty)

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
    let curRec := sc.opts.get `maxRecDepth 2048
    let o := sc.opts.set `maxHeartbeats (if curHb == 0 then effectiveHb else Nat.min effectiveHb curHb)
    let o := o.set `maxRecDepth (if curRec == 0 then 2048 else Nat.max 64 (Nat.min 4096 curRec))
    let o := (o.setBool `warn.sorry true).setBool `debug.skipKernelTC false
    { sc with opts := Elab.async.set o false }

/-- Direct synchronous command loop with sound `stx.eqWithInfo` prefix reuse
    (no blind 2-command lookahead; always drains `snapshotTasks`). -/
private def processCommandsTier1Sync
    (inputCtx : Parser.InputContext) (baseCmdState : Command.State) (wantInfoTrees : Bool)
    (scopeKey optionsKey : String) (effectiveHb : Nat)
    (prefixCacheRef : IO.Ref PrefixCacheState) (prefixCacheMax prefixRssLimitMb : Nat)
    (allowPrefix : Bool) (cancelTk? : Option IO.CancelToken)
    (taintedRef dirtyRef : IO.Ref Bool) : IO (Except Bool SyncElabResult) := do
  if let some tk := cancelTk? then
    if ← tk.isSet then clearPrefixCache prefixCacheRef; return .error false

  let usePrefix := allowPrefix && prefixCacheMax != 0 && !isUnsafeForPrefixReuse inputCtx.inputString
  let best? ← if usePrefix then
    pure (pickBestPrefixDoc (← prefixCacheRef.get).docs scopeKey optionsKey effectiveHb wantInfoTrees inputCtx.inputString)
  else pure none

  let oldSteps := match best? with | some (_, d, _) => d.steps | none => #[]
  let firstDiffByte := match best? with | some (_, d, _) => (d.src.firstDiffPos inputCtx.inputString).byteIdx | none => 0
  let totalBytes := inputCtx.inputString.utf8ByteSize

  let mut pstate : Parser.ModuleParserState := {}
  let mut cmdState : Command.State := { baseCmdState with
    messages := {}, traceState := {}, snapshotTasks := #[], infoState := { enabled := wantInfoTrees } }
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
      if ← tk.isSet then clearPrefixCache prefixCacheRef; return .error (← dirtyRef.get)
    let scope :: _ := cmdState.scopes
      | do clearPrefixCache prefixCacheRef; throw <| IO.userError "empty command scope stack"
    let beginPos := pstate.pos
    let pmctx : Parser.ParserModuleContext := {
      env := cmdState.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls
    }
    let (stx, nextPState, parseMsgs) :=
      profileit "parsing" scope.opts fun _ => Parser.parseCommand inputCtx pmctx pstate .empty

    if isTaintedSyntax stx then
      astTainted := true; taintedRef.set true; stillMatching := false; canCache := false
    if parseMsgs.hasUnreported then
      stillMatching := false; canCache := false

    let semiReuse? : Option CachedCmdStep :=
      if stillMatching then
        if h0 : stepIdx < oldSteps.size then
          let oldStep := oldSteps[stepIdx]'h0
          if !Parser.isTerminalCommand stx && decide (nextPState.pos.byteIdx < totalBytes) &&
             decide (nextPState.pos.byteIdx <= firstDiffByte) &&
             nextPState.pos.byteIdx == oldStep.parserState.pos.byteIdx &&
             nextPState.recovering == oldStep.parserState.recovering &&
             stx.eqWithInfo oldStep.stx then some oldStep else none
        else none
      else none

    if let some step := semiReuse? then
      pstate := nextPState; cmdState := step.cmdState; allMsgs := allMsgs ++ step.messages
      reusedHb := reusedHb + step.heartbeats; cmds := cmds.push step.stx; newSteps := newSteps.push step
      reusedCount := reusedCount + 1; stepIdx := stepIdx + 1
      continue

    stillMatching := false
    pstate := nextPState
    let mut stepMsgs : MessageLog := parseMsgs

    if let some blockedOpt := findBlockedOptionInSyntax? effectiveHb stx then
      astTainted := true; taintedRef.set true; canCache := false
      stepMsgs := stepMsgs.add {
        fileName := inputCtx.fileName, severity := .error,
        pos := inputCtx.fileMap.toPosition beginPos, data := s!"forbidden_option:{blockedOpt}"
      }
      allMsgs := allMsgs ++ stepMsgs; cmds := cmds.push stx
      if Parser.isTerminalCommand stx then break
      stepIdx := stepIdx + 1
      continue

    let stepHb0 ← IO.getNumHeartbeats
    let cmdStateRef ← IO.mkRef { cmdState with messages := .empty, traceState := {}, snapshotTasks := #[] }
    let cmdCtx : Elab.Command.Context := {
      fileName := inputCtx.fileName, fileMap := inputCtx.fileMap, cmdPos := beginPos, snap? := none, cancelTk? := cancelTk?
    }
    dirtyRef.set true
    let (output, _) ← IO.FS.withIsolatedStreams (isolateStderr := true) do
      EIO.toBaseIO do
        Command.withLoggingExceptions (getResetInfoTrees *> Command.elabCommandTopLevel stx cmds) cmdCtx cmdStateRef
    cmdState ← cmdStateRef.get
    cmdState := { cmdState with scopes := clampProtectedScopes cmdState.scopes effectiveHb }
    let stepHb := (← IO.getNumHeartbeats) - stepHb0
    actualHb := actualHb + stepHb

    if let some tk := cancelTk? then
      if ← tk.isSet then
        let isDirty := !cmdState.snapshotTasks.isEmpty
        dirtyRef.set isDirty
        if isDirty then for st in cmdState.snapshotTasks do st.cancelRec
        clearPrefixCache prefixCacheRef
        Runtime.hold tk
        return .error isDirty

    stepMsgs := stepMsgs ++ cmdState.messages
    if !output.isEmpty then
      stepMsgs := stepMsgs.add {
        fileName := inputCtx.fileName, severity := .information,
        pos := inputCtx.fileMap.toPosition beginPos, data := output
      }

    match ← drainSnapshotTasks cmdState cancelTk? with
    | .error isDirty => dirtyRef.set isDirty; clearPrefixCache prefixCacheRef; return .error isDirty
    | .ok snapMsgs => dirtyRef.set false; stepMsgs := stepMsgs ++ snapMsgs

    allMsgs := allMsgs ++ stepMsgs
    cmds := cmds.push stx
    if Parser.isTerminalCommand stx then break

    let mut stepBad := stepMsgs.hasErrors
    if !stepBad then
      for m in stepMsgs.toList do
        if m.severity == .warning && isSorryWarningText (← m.data.toString) then
          stepBad := true; break
    if stepBad then canCache := false

    if canCache then
      newSteps := newSteps.push {
        stx, parserState := pstate, messages := stepMsgs, heartbeats := stepHb,
        cmdState := { cmdState with messages := .empty, traceState := {}, snapshotTasks := #[], infoState := { enabled := wantInfoTrees } }
      }
    stepIdx := stepIdx + 1

  if let some tk := cancelTk? then Runtime.hold tk

  if astTainted then
    clearPrefixCache prefixCacheRef
  else if usePrefix then
    let rssHigh ←
      if decide (prefixCacheMax > 1) && decide (prefixRssLimitMb > 0) then
        pure <| (← readAnonRssBytes?).any (· > prefixRssLimitMb * 1048576)
      else pure false
    let trimmedSteps := if canCache then trimTrailingLeafSteps newSteps else #[]
    let wasHit := decide (reusedCount >= 1)
    prefixCacheRef.modify fun cur => Id.run do
      let mut next : PrefixCacheState := { cur with
        hits := if wasHit then cur.hits + 1 else cur.hits,
        misses := if wasHit then cur.misses else cur.misses + 1,
        reusedCmds := cur.reusedCmds + reusedCount }
      if decide (prefixCacheMax > 0) && !trimmedSteps.isEmpty && decide (totalBytes <= 262144) then
        let newDoc : CachedPrefixDoc := {
          scopeKey, optionsKey, maxHb := effectiveHb, wantInfo := wantInfoTrees,
          src := inputCtx.inputString, steps := trimmedSteps
        }
        let pickedArg? := if wasHit then best?.map fun (idx, _, _) => (idx, reusedCount) else none
        let (docs, evicted) := upsertPrefixDoc cur.docs pickedArg? newDoc (if rssHigh then 1 else prefixCacheMax)
        next := { next with docs, graveyard := next.graveyard ++ evicted }
      else if rssHigh && decide (cur.docs.size > 1) then
        let keepIdx := cur.docs.size - 1
        next := { next with
          docs := cur.docs.extract keepIdx cur.docs.size
          graveyard := next.graveyard ++ cur.docs.extract 0 keepIdx }
      return next

  return .ok {
    cmdState := { cmdState with messages := allMsgs }, messages := allMsgs,
    heartbeats := actualHb + reusedHb, actualHeartbeats := actualHb, reusedHeartbeats := reusedHb,
    astTainted, reusedCmds := reusedCount
  }

/-- Splice `"export":<raw>` into a compressed outer JSON object without re-parsing multi-MiB ASTs. -/
private def spliceExportJson (outerObj : Json) (exportRaw : String) : String :=
  let base := Json.compress outerObj
  if base.endsWith "}" && base.utf8ByteSize >= 2 then
    let stem := (0 : String.Pos.Raw).extract base ⟨base.utf8ByteSize - 1⟩
    stem ++ (if stem == "{" then "" else ",") ++ "\"export\":" ++ exportRaw ++ "}"
  else base

private def mkOpErr (err : String) (rid? : Option String) (op? : Option String := none) : String :=
  Json.compress <| withRid (
    [("ok", Json.bool false)] ++
    (match op? with | some op => [("op", Json.str op)] | none => []) ++
    [("error", Json.str err)]
  ) rid?

private def mkElabEarlyResp (rid? : Option String) (reason : String) (elapsedMs : Nat)
    (cancelled tainted dirty resourceLimit : Bool := false) (msgs : Array Json := #[])
    (hb actualHb reusedHb : Nat := 0) (limitKind? : Option String := none) : String :=
  Json.compress <| withRid (
    [("ok", Json.bool true), ("op", Json.str "elab_export"), ("tier1_passed", Json.bool false)] ++
    (if cancelled then [("cancelled", Json.bool true)] else []) ++
    (match limitKind? with | some lk => [("limit_kind", Json.str lk)] | none => []) ++
    [
      ("tainted", Json.bool tainted), ("dirty", Json.bool dirty),
      ("fast_reject_reason", Json.str reason), ("resource_limit", Json.bool resourceLimit),
      ("messages", Json.arr msgs), ("heartbeats", Json.num hb),
      ("actual_heartbeats", Json.num actualHb), ("reused_heartbeats", Json.num reusedHb),
      ("tier1_ms", Json.num elapsedMs)
    ]
  ) rid?

private def runElabExport (baseEnv : Environment) (j : Json) (rid? : Option String)
    (activeCancelRef? : Option ActiveCancelRef) (deferredDropRef : IO.Ref (Option Command.State))
    (prefixCacheRef : IO.Ref PrefixCacheState) (prefixCacheMax prefixRssLimitMb : Nat) : IO String := do
  let t0 ← IO.monoMsNow
  let code ← match j.getObjValAs? String "code" with
    | .ok s => pure s
    | .error _ => return mkOpErr "missing_code" rid? (some "elab_export")
  let targetNames ← match parseTargetNames j with
    | .ok ns => pure ns
    | .error e => return mkOpErr e rid? (some "elab_export")

  let exportAlways := (j.getObjValAs? Bool "export_always").toOption.getD false
  let allowOpaque := (j.getObjValAs? Bool "allow_opaque").toOption.getD false
  let allowPrefix := (j.getObjValAs? Bool "prefix_cache").toOption.getD true
  let scopeKey := (j.getObjValAs? String "scope_key").toOption.getD ""
  let reqHbRaw := (j.getObjValAs? Nat "max_heartbeats").toOption.getD 400000
  let reqHb := if reqHbRaw == 0 then 400000 else Nat.min reqHbRaw 10000000

  let optsJson? := (j.getObjVal? "options").toOption
  let wantInfo := hasLinterOption optsJson?
  let optionsKey := match optsJson? with | some o => Json.compress o | none => "{}"
  let mut opts ← match ← applyOptionsJsonStrictIO {} optsJson? with
    | .ok o => pure o
    | .error e => return mkElabEarlyResp rid? e 0

  -- Enforce protected options strictly AFTER candidate options are applied.
  let candHb := opts.get `maxHeartbeats reqHb
  let effectiveHb := if candHb == 0 then reqHb else Nat.min reqHb candHb
  opts := Elab.async.set (((opts.set `maxHeartbeats effectiveHb).setBool `warn.sorry true).setBool `debug.skipKernelTC false) false

  resetKernelHeartbeat
  IO.setNumHeartbeats 0

  let (cancelTk?, preCancelled) ← match activeCancelRef? with
    | none => pure (none, false)
    | some ref => do
      let tk ← IO.CancelToken.new
      let hit ← ref.modifyGet fun
        | .idle pend | .running _ _ pend | .cancelled pend =>
          match rid? with
          | some r => if pend.contains r then (true, .idle (erasePendingCancel pend (some r))) else (false, .running rid? tk pend)
          | none => (false, .running none tk pend)
      if hit then tk.set
      pure (some tk, hit)

  if preCancelled then
    clearPrefixCache prefixCacheRef
    return mkElabEarlyResp rid? "cancelled" ((← IO.monoMsNow) - t0) (cancelled := true)

  let taintedRef ← IO.mkRef (hasTaintedNonCommentToken code)
  let dirtyRef ← IO.mkRef false
  let (elabRes, wasCancelled) ← try
    let res ← (processCommandsTier1Sync
      (Parser.mkInputContext code "<candidate>") (Command.mkState baseEnv {} opts) wantInfo
      scopeKey optionsKey effectiveHb prefixCacheRef prefixCacheMax prefixRssLimitMb allowPrefix
      cancelTk? taintedRef dirtyRef).toBaseIO
    let cancelled ← match activeCancelRef? with
      | some ref => ref.modifyGet fun
        | .cancelled pend => (true, .idle (erasePendingCancel pend rid?))
        | .running _ _ pend | .idle pend => (false, .idle (erasePendingCancel pend rid?))
      | none => pure false
    pure (res, cancelled)
  finally
    activeCancelRef?.forM fun ref =>
      ref.modify fun | .idle pend | .running _ _ pend | .cancelled pend => .idle (erasePendingCancel pend rid?)

  let elapsedMs := (← IO.monoMsNow) - t0
  let obsTainted ← taintedRef.get
  let obsDirty ← dirtyRef.get

  match elabRes with
  | .ok (.error isDirty) =>
    clearPrefixCache prefixCacheRef
    return mkElabEarlyResp rid? "cancelled" elapsedMs (cancelled := true) (tainted := obsTainted) (dirty := isDirty || obsDirty)
  | .error ex =>
    clearPrefixCache prefixCacheRef
    if wasCancelled then
      return mkElabEarlyResp rid? "cancelled" elapsedMs (cancelled := true) (tainted := obsTainted) (dirty := true)
    let errStr := ex.toString
    let limitKind? := detectResourceLimitKind? errStr
    let resLim := limitKind?.isSome
    let errMsg := #[Json.mkObj [("severity", Json.str "error"), ("data", Json.str (truncateUtf8 errStr maxMessageDataBytes))]]
    return mkElabEarlyResp rid? (if resLim then "resource_limit" else "elab_exception") elapsedMs
      (tainted := obsTainted) (dirty := true) (resourceLimit := resLim) (msgs := errMsg) (limitKind? := limitKind?)
  | .ok (.ok syncRes) =>
    let finalTainted := obsTainted || syncRes.astTainted
    if wasCancelled then
      clearPrefixCache prefixCacheRef
      return mkElabEarlyResp rid? "cancelled" elapsedMs (cancelled := true) (tainted := finalTainted)
        (dirty := obsDirty || !syncRes.cmdState.snapshotTasks.isEmpty)
        (hb := syncRes.heartbeats) (actualHb := syncRes.actualHeartbeats) (reusedHb := syncRes.reusedHeartbeats)

    let finalCmdState := syncRes.cmdState
    let mut msgJsons : Array Json := #[]
    let mut hasError := false
    let mut hasResourceLimit := false
    let mut limitKind? : Option String := none
    let mut hasSorryWarning := false
    for m in syncRes.messages.toList do
      let txt ← m.data.toString
      if m.severity == .error then
        hasError := true
        if let some lk := detectResourceLimitKind? txt then
          hasResourceLimit := true
          if limitKind?.isNone then limitKind? := some lk
      if m.severity == .warning && isSorryWarningText txt then hasSorryWarning := true
      if msgJsons.size < maxMessagesPerReply then msgJsons := msgJsons.push (messageToJson m txt)

    -- Soundness invariant: always diff against immutable `baseEnv`/`baseKEnv`, never cached step env.
    let baseKEnv := baseEnv.checked.get
    let candKEnv := finalCmdState.env.checked.get
    let hasSorry := hasSorryWarning || deltaUsesSorry baseKEnv candKEnv
    let missingTarget? := targetNames.find? fun tn =>
      !((baseKEnv.find? tn).isNone && (candKEnv.constants.map₂.find? tn).isSome)

    let mut fastReject? : Option String :=
      if hasResourceLimit then some "resource_limit"
      else if hasError then some "elab_error"
      else if hasSorry then some "sorry_detected"
      else if let some tn := missingTarget? then some s!"target_missing:{tn}"
      else none

    -- Fast-reject candidate policy violations in Tier-1 before setting `tier1_passed: true`.
    let mut cachedDelta? : Option (Array (Name × ConstantInfo) × Array ForbiddenAttr) := none
    if fastReject?.isNone then
      let deltaDecls := extractDeltaConstants baseKEnv candKEnv
      let deltaNames : Std.HashSet Name := deltaDecls.foldl (init := {}) fun s (n, _) => s.insert n
      let forbidden := detectForbiddenAttrs baseEnv finalCmdState.env deltaNames
      cachedDelta? := some (deltaDecls, forbidden)
      if !forbidden.isEmpty then
        let a := forbidden[0]!
        fastReject? := some s!"forbidden_attr:{a.attr}:{a.name}"
      else
        for (n, ci) in deltaDecls do
          if fastReject?.isSome then break
          if let .error err := validateCandidateDeclPolicy allowOpaque n ci then
            fastReject? := some err
          else
            for used in collectConstantUsedNames ci do
              if isPreReplayForbiddenConst used then
                fastReject? := some s!"forbidden_primitive_before_replay:{used}"
                break

    let shouldExport := fastReject?.isNone || exportAlways
    let mut extra : List (String × Json) := []
    let mut tier1Passed := fastReject?.isNone
    let mut splicedExport? : Option String := none
    if shouldExport then
      let expRes : Except String (String × Nat × Nat × Array ForbiddenAttr) := match cachedDelta? with
        | some (decls, forbidden) =>
          match encodeCheckedDelta decls forbidden with
          | .ok (s, dc, ec) => .ok (s, dc, ec, forbidden)
          | .error e => .error e
        | none => exportDeltaJsonString baseEnv finalCmdState.env
      match expRes with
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
            ("delta_decls", Json.num declCount), ("delta_exprs", Json.num exprCount),
            ("forbidden_attrs_count", Json.num forbidden.size)
          ]
          if tier1Passed || exportAlways then splicedExport? := some expStr
      | .error expErr =>
        tier1Passed := false
        extra := extra ++ [("export_error", Json.str expErr)]

    let fields : List (String × Json) := [
      ("ok", Json.bool true), ("op", Json.str "elab_export"),
      ("tier1_passed", Json.bool tier1Passed), ("resource_limit", Json.bool hasResourceLimit),
      ("tainted", Json.bool finalTainted), ("dirty", Json.bool false),
      ("prefix_reused_cmds", Json.num syncRes.reusedCmds), ("messages", Json.arr msgJsons),
      ("heartbeats", Json.num syncRes.heartbeats), ("actual_heartbeats", Json.num syncRes.actualHeartbeats),
      ("reused_heartbeats", Json.num syncRes.reusedHeartbeats), ("tier1_ms", Json.num elapsedMs)
    ] ++ (match limitKind? with | some lk => [("limit_kind", Json.str lk)] | none => [])
      ++ (match fastReject? with | some r => [("fast_reject_reason", Json.str r)] | none => []) ++ extra

    -- Defer dropping `finalCmdState` until after `out.flush` so RC teardown leaves the critical path.
    deferredDropRef.set (some finalCmdState)
    let outer := withRid fields rid?
    return match splicedExport? with | some expStr => spliceExportJson outer expStr | none => Json.compress outer

private def watchCancelFd (fd : String) (resultFd? : Option String) : IO (Option ActiveCancelRef) := do
  try
    let some n := fd.toNat? | throw (IO.userError "expected a file descriptor")
    if n == 0 then throw (IO.userError "stdin is reserved for commands")
    if resultFd?.bind String.toNat? == some n then throw (IO.userError "cancel_fd collides with result_fd")
    let h ← IO.FS.Handle.mk s!"/proc/self/fd/{n}" .read <|> IO.FS.Handle.mk s!"/dev/fd/{n}" .read
    let activeCancelRef : ActiveCancelRef ← IO.mkRef (.idle #[])
    discard <| IO.asTask (prio := .dedicated) do
      try
        repeat
          let line ← h.getLine
          if line.isEmpty then break
          let trimmed := line.trimAscii.toString
          if trimmed.isEmpty then continue
          let tag? : Option String := match Json.parse trimmed with
            | .ok j => match j.getObjValAs? String "op", j.getObjValAs? String "rid" with
              | .ok "cancel", .ok r => if r.isEmpty then none else some r
              | _, _ => none
            | .error _ => none
          if let some tag := tag? then
            let tk? ← activeCancelRef.modifyGet fun
              | .running rid? tk pend =>
                if rid? == some tag then (some tk, .cancelled pend)
                else (none, .running rid? tk (pushPendingCancel pend tag))
              | .idle pend => (none, .idle (pushPendingCancel pend tag))
              | .cancelled pend => (none, .cancelled (pushPendingCancel pend tag))
            if let some tk := tk? then tk.set
      catch ex => IO.eprintln s!"warning: cancel fd {fd}: {ex}"
    return some activeCancelRef
  catch ex =>
    IO.eprintln s!"warning: cancel fd {fd}: {ex}"
    return none

private partial def loop (baseEnv : Environment) (baseImports : Array String)
    (reader : BoundedLineReader) (out : IO.FS.Stream)
    (activeCancelRef? : Option ActiveCancelRef) (deferredDropRef : IO.Ref (Option Command.State))
    (prefixCacheRef : IO.Ref PrefixCacheState) (prefixCacheMax prefixRssLimitMb : Nat) : IO Unit := do
  match ← readLineBounded reader maxFrameBytes with
  | none => return ()
  | some (.error readErr) =>
    writeRawLine out (mkOpErr readErr none)
    loop baseEnv baseImports reader out activeCancelRef? deferredDropRef prefixCacheRef prefixCacheMax prefixRssLimitMb
  | some (.ok line) =>
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then
      loop baseEnv baseImports reader out activeCancelRef? deferredDropRef prefixCacheRef prefixCacheMax prefixRssLimitMb
    else
      deferredDropRef.set none
      drainPrefixGraveyard prefixCacheRef
      let respStr ← match precheckJsonLine trimmed maxFrameBytes maxJsonNesting with
        | .error preErr => pure (mkOpErr preErr (extractRidBestEffort trimmed))
        | .ok () =>
          match Json.parse trimmed with
          | .error e => pure (mkOpErr s!"json_parse_error:{e}" (extractRidBestEffort trimmed))
          | .ok j =>
            let rid? := (j.getObjValAs? String "rid").toOption
            let op := (j.getObjValAs? String "op").toOption.getD ""
            match op with
            | "ping" => pure (Json.compress (mkPingResp baseImports rid?))
            | "stats" =>
              let pst ← prefixCacheRef.get
              pure <| Json.compress <| withRid [
                ("ok", Json.bool true), ("op", Json.str "stats"),
                ("prefix_cache_docs", Json.num pst.docs.size), ("prefix_cache_hits", Json.num pst.hits),
                ("prefix_cache_misses", Json.num pst.misses), ("prefix_cache_reused_cmds", Json.num pst.reusedCmds)
              ] rid?
            | "elab_export" =>
              runElabExport baseEnv j rid? activeCancelRef? deferredDropRef prefixCacheRef prefixCacheMax prefixRssLimitMb
            | _ => pure (mkOpErr s!"unknown_op:{op}" rid?)
      writeRawLine out respStr
      deferredDropRef.set none
      drainPrefixGraveyard prefixCacheRef
      loop baseEnv baseImports reader out activeCancelRef? deferredDropRef prefixCacheRef prefixCacheMax prefixRssLimitMb

private def collectFlagValues (args : List String) (flag : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut rest := args
  while let a :: b :: tail := rest do
    if a == flag then out := out.push b; rest := tail else rest := b :: tail
  return out

private def resolveNatOption (args : List String) (envKey flag : String) (defaultVal : Nat) : IO Nat := do
  let base := ((← IO.getEnv envKey).bind fun s => s.trimAscii.toString.toNat?).getD defaultVal
  return ((getFlagValue args flag).bind fun s => s.trimAscii.toString.toNat?).getD base

unsafe def runMain (args : List String) : IO Unit := do
  let mut libs : Array String := #[]
  for envName in #["LEAN_RL_PRECOMPILED_SO", "LEAN_SERVER_PRECOMPILED_SO"] do
    if let some raw := ← IO.getEnv envName then
      for p in raw.splitOn ":" do
        let trimmed := p.trimAscii.toString
        if !trimmed.isEmpty then libs := libs.push trimmed
  for p in collectFlagValues args "--load-dynlib" do
    let trimmed := p.trimAscii.toString
    if !trimmed.isEmpty then libs := libs.push trimmed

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
  let prefixCacheMax ← if isStrict then pure 0 else resolveNatOption args "LEAN_RL_PREFIX_CACHE_DOCS" "--prefix-cache-docs" 8
  let prefixRssLimitMb ← resolveNatOption args "LEAN_RL_PREFIX_CACHE_RSS_MB" "--prefix-cache-rss-mb" 1400

  if args.contains "--capabilities" then
    writeJsonLine (← IO.getStdout) <| Json.mkObj [
      ("leancheck_tier1", Json.bool true), ("ndjson", Json.bool true), ("ephemeral", Json.bool true),
      ("leak_env", Json.bool true), ("rid", Json.bool true), ("heartbeats", Json.bool true),
      ("sync_elab", Json.bool true), ("deferred_drop", Json.bool true), ("cancel_fd", Json.bool true),
      ("load_dynlib", Json.bool true), ("prefix_cache_sync", Json.bool (prefixCacheMax != 0)),
      ("ast_taint", Json.bool true), ("loaded_dynlibs", Json.arr (loadedDynlibs.map Json.str)),
      ("failed_dynlibs", Json.arr (failedDynlibs.map Json.str)), ("protocol", Json.str protocolVersion)
    ]
    IO.Process.exit 0

  let resultFd? := getFlagValue args "--result-fd"
  let cancelFd? ← match getFlagValue args "--cancel-fd" with | some s => pure (some s) | none => IO.getEnv "LEAN_RL_CANCEL_FD"
  let out ← openOutputStream resultFd?
  let (baseEnv, imports) ← loadBaseHeaderEnv args "<base-header>"

  -- Keep both refs local to `runMain` (never `initialize` globals) so objects stay ST for fast RC teardown.
  let deferredDropRef ← IO.mkRef (none : Option Command.State)
  let prefixCacheRef ← IO.mkRef ({} : PrefixCacheState)
  let activeCancelRef? ← cancelFd?.bindM (watchCancelFd · resultFd?)
  loop baseEnv (imports.map (·.module.toString)) (← mkBoundedLineReader (← IO.getStdin)) out
    activeCancelRef? deferredDropRef prefixCacheRef prefixCacheMax prefixRssLimitMb
  if activeCancelRef?.isSome then
    out.flush
    IO.Process.forceExit 0
  IO.Process.exit 0

end LeanRL.Tier1

unsafe def main (args : List String) : IO Unit :=
  LeanRL.Tier1.runMain args
