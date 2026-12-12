import Lean
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.CSimpAttr
import Lean.Compiler.InitAttr
import Lean.Compiler.ExportAttr
import LeanRL.Protocol

namespace LeanRL

open Lean

private def collectExprUsedNames (e : Expr) (acc : Std.HashSet Name) : Std.HashSet Name :=
  e.foldConsts acc fun n s => s.insert n

def collectConstantUsedNames (ci : ConstantInfo) : Array Name := Id.run do
  let mut s : Std.HashSet Name := collectExprUsedNames ci.type {}
  match ci with
  | .defnInfo v => s := collectExprUsedNames v.value s
  | .thmInfo v => s := collectExprUsedNames v.value s
  | .opaqueInfo v => s := collectExprUsedNames v.value s
  | .inductInfo v =>
    for a in v.all do s := s.insert a
    for c in v.ctors do s := s.insert c
  | .ctorInfo v => s := s.insert v.induct
  | .recInfo v =>
    for a in v.all do s := s.insert a
    for r in v.rules do
      s := collectExprUsedNames r.rhs (s.insert r.ctor)
  | .axiomInfo _ | .quotInfo _ => pure ()
  return s.toArray

def validateLockedDeclPolicy (allowOpaque : Bool) (c : Name) (ci : ConstantInfo) : Except String Unit := do
  if ci.isUnsafe then throw s!"locked_decl_unsafe:{c}"
  if ci.isPartial then throw s!"locked_decl_partial:{c}"
  match ci with
  | .axiomInfo _ => throw s!"locked_decl_axiom_forbidden:{c}"
  | .quotInfo _ => throw s!"locked_decl_quot_forbidden:{c}"
  | .opaqueInfo _ => if !allowOpaque then throw s!"locked_decl_opaque_forbidden:{c}"
  | _ => pure ()
  if (collectConstantUsedNames ci).contains ``sorryAx then
    throw s!"locked_decl_uses_sorry:{c}"

private def diffNames {ρ : Type} [ForIn Id ρ Name] (baseCol candCol : ρ) (attr : String)
    (raw : Array (Name × String)) : Array (Name × String) := Id.run do
  let mut baseSet : Std.HashSet Name := {}
  for n in baseCol do baseSet := baseSet.insert n
  let mut out := raw
  for n in candCol do
    if !baseSet.contains n then out := out.push (n, attr)
  return out

def detectForbiddenAttrs (baseEnv candEnv : Environment) (deltaNames : Std.HashSet Name) :
    Array ForbiddenAttr := Id.run do
  let mut raw : Array (Name × String) := #[]
  raw := diffNames (Compiler.implementedByAttr.ext.getState baseEnv).1 (Compiler.implementedByAttr.ext.getState candEnv).1 "implemented_by" raw
  raw := diffNames (externAttr.ext.getState baseEnv).1 (externAttr.ext.getState candEnv).1 "extern" raw
  raw := diffNames (regularInitAttr.ext.getState baseEnv).1 (regularInitAttr.ext.getState candEnv).1 "init" raw
  raw := diffNames (builtinInitAttr.ext.getState baseEnv).1 (builtinInitAttr.ext.getState candEnv).1 "builtin_init" raw
  raw := diffNames (exportAttr.ext.getState baseEnv).1 (exportAttr.ext.getState candEnv).1 "export" raw

  let baseCs := Compiler.CSimp.ext.getState baseEnv
  let candCs := Compiler.CSimp.ext.getState candEnv
  for (n, _) in candCs.thmNames.map₂.toList do
    if !baseCs.thmNames.contains n then raw := raw.push (n, "csimp")
  for (n, _) in candCs.map.map₂.toList do
    if !baseCs.map.contains n then raw := raw.push (n, "csimp")

  for n in deltaNames do
    if (Compiler.getImplementedBy? candEnv n).isSome then raw := raw.push (n, "implemented_by")
    if (getExternAttrData? candEnv n).isSome then raw := raw.push (n, "extern")
    if Compiler.hasCSimpAttribute candEnv n then raw := raw.push (n, "csimp")
    if (getInitFnNameFor? candEnv n).isSome then raw := raw.push (n, "init")
    if (getExportNameFor? candEnv n).isSome then raw := raw.push (n, "export")

  let mut found : Std.HashSet (String × String) := {}
  let mut out : Array ForbiddenAttr := #[]
  for (n, attr) in raw do
    let key := (n.toString, attr)
    if !found.contains key then
      found := found.insert key
      out := out.push { name := key.1, attr := key.2 }
  return out

def extractDeltaConstants (baseKEnv candKEnv : Kernel.Environment) : Array (Name × ConstantInfo) := Id.run do
  let mut rawMap : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in candKEnv.constants.map₂.toList do
    if (baseKEnv.find? n).isNone then rawMap := rawMap.insert n ci

  let mut safeUnsafeRecs : Std.HashSet Name := {}
  for (n, ci) in rawMap.toList do
    if let .str parent "_unsafe_rec" := n then
      if ci.isPartial then
        if let some (.defnInfo dv) := rawMap[parent]? then
          if dv.safety == .safe then safeUnsafeRecs := safeUnsafeRecs.insert n

  let mut keepSet : Std.HashSet Name := {}
  let mut work : Array Name := #[]
  for (n, _) in rawMap.toList do
    if !safeUnsafeRecs.contains n then
      keepSet := keepSet.insert n
      work := work.push n

  while !work.isEmpty do
    let c := work.back!
    work := work.pop
    if let some ci := rawMap[c]? then
      for used in collectConstantUsedNames ci do
        if !keepSet.contains used && rawMap.contains used then
          keepSet := keepSet.insert used
          work := work.push used

  let mut kept : Array (Name × ConstantInfo) := #[]
  for (n, ci) in rawMap.toList do
    if keepSet.contains n then kept := kept.push (n, ci)
  return kept.qsort fun a b => Name.quickLt a.1 b.1

def encodeCheckedDelta (decls : Array (Name × ConstantInfo)) (forbidden : Array ForbiddenAttr) :
    Except String (String × Nat × Nat) := do
  let (exportJson, exprCount) ← encodeDeltaExport decls forbidden
  let serialized := Json.compress exportJson
  if serialized.utf8ByteSize > maxExportBytes then
    throw "export_too_large"
  return (serialized, decls.size, exprCount)

def exportDeltaJsonString (baseEnv candEnv : Environment) :
    Except String (String × Nat × Nat × Array ForbiddenAttr) := do
  let decls := extractDeltaConstants baseEnv.checked.get candEnv.checked.get
  let deltaNames : Std.HashSet Name := decls.foldl (init := {}) fun s (n, _) => s.insert n
  let forbidden := detectForbiddenAttrs baseEnv candEnv deltaNames
  let (serialized, declCount, exprCount) ← encodeCheckedDelta decls forbidden
  return (serialized, declCount, exprCount, forbidden)

unsafe def loadBaseHeaderEnv (args : List String) (headerName : String) :
    IO (Environment × Array Import) := do
  Lean.initSearchPath (← Lean.findSysroot)
  Lean.enableInitializersExecution
  let imports := parseImportsCsv ((getFlagValue args "--imports").getD "Init")
  let useLeakEnv := args.contains "--leak-env"
  let headerSrc := String.intercalate "\n" (imports.toList.map fun i => s!"import {i.module}") ++ "\n"
  let inputCtx := Parser.mkInputContext headerSrc headerName
  let (header, _, headerMsgs) ← Parser.parseHeader inputCtx
  let (baseEnv, headerMsgs) ← Elab.processHeader header {} headerMsgs inputCtx (leakEnv := useLeakEnv)
  if headerMsgs.hasErrors then
    let mut errs := ""
    for m in headerMsgs.toList do
      errs := errs ++ (← m.data.toString) ++ "\n"
    throw <| IO.userError s!"base_import_failed:\n{errs}"
  return (baseEnv, imports)

end LeanRL
