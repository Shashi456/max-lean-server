import Lean
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.CSimpAttr
import LeanRL.Protocol

namespace LeanRL

open Lean

private def collectExprUsedNames (e : Expr) (acc : Std.HashSet Name) : Std.HashSet Name :=
  e.foldConsts acc fun n s => s.insert n

def collectConstantUsedNames (ci : ConstantInfo) : Array Name := Id.run do
  let mut s : Std.HashSet Name := {}
  s := collectExprUsedNames ci.type s
  match ci with
  | .defnInfo v => s := collectExprUsedNames v.value s
  | .thmInfo v => s := collectExprUsedNames v.value s
  | .opaqueInfo v => s := collectExprUsedNames v.value s
  | .inductInfo v =>
    for a in v.all do s := s.insert a
    for c in v.ctors do s := s.insert c
  | .ctorInfo v =>
    s := s.insert v.induct
  | .recInfo v =>
    for a in v.all do s := s.insert a
    for r in v.rules do
      s := s.insert r.ctor
      s := collectExprUsedNames r.rhs s
  | .axiomInfo _ | .quotInfo _ => pure ()
  return s.toArray

private def isCompilerUnsafeRec (n : Name) : Option Name :=
  match n with
  | .str parent "_unsafe_rec" => some parent
  | _ => none

def detectForbiddenAttrs (baseEnv candEnv : Environment) (deltaNames : Std.HashSet Name) :
    Array ForbiddenAttr := Id.run do
  let mut found : Std.HashSet (String × String) := {}
  let mut out : Array ForbiddenAttr := #[]
  let mut raw : Array (Name × String) := #[]

  let baseIb : Std.HashSet Name :=
    (Compiler.implementedByAttr.ext.getState baseEnv).1.foldl (init := {}) fun s n => s.insert n
  for n in (Compiler.implementedByAttr.ext.getState candEnv).1 do
    if !baseIb.contains n then
      raw := raw.push (n, "implemented_by")

  let baseEx : Std.HashSet Name :=
    (externAttr.ext.getState baseEnv).1.foldl (init := {}) fun s n => s.insert n
  for n in (externAttr.ext.getState candEnv).1 do
    if !baseEx.contains n then
      raw := raw.push (n, "extern")

  let baseCsThms := (Compiler.CSimp.ext.getState baseEnv).thmNames
  for (n, _) in (Compiler.CSimp.ext.getState candEnv).thmNames.map₂.toList do
    if !baseCsThms.contains n then
      raw := raw.push (n, "csimp")

  let baseCsMap := (Compiler.CSimp.ext.getState baseEnv).map
  for (n, _) in (Compiler.CSimp.ext.getState candEnv).map.map₂.toList do
    if !baseCsMap.contains n then
      raw := raw.push (n, "csimp")

  for n in deltaNames do
    if (Compiler.getImplementedBy? candEnv n).isSome then
      raw := raw.push (n, "implemented_by")
    if (getExternAttrData? candEnv n).isSome then
      raw := raw.push (n, "extern")
    if Compiler.hasCSimpAttribute candEnv n then
      raw := raw.push (n, "csimp")

  for (n, attr) in raw do
    let key := (n.toString, attr)
    if !found.contains key then
      found := found.insert key
      out := out.push { name := key.1, attr := key.2 }

  return out

def extractDeltaConstants (baseKEnv candKEnv : Kernel.Environment) : Array (Name × ConstantInfo) := Id.run do
  let mut rawMap : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in candKEnv.constants.map₂.toList do
    if (baseKEnv.find? n).isNone then
      rawMap := rawMap.insert n ci

  let mut referenced : Std.HashSet Name := {}
  for (n, ci) in rawMap.toList do
    for used in collectConstantUsedNames ci do
      if used != n then
        referenced := referenced.insert used

  let mut kept : Array (Name × ConstantInfo) := #[]
  for (n, ci) in rawMap.toList do
    let dropSafeUnsafeRec := match isCompilerUnsafeRec n with
      | some parent =>
        ci.isPartial && !referenced.contains n &&
        match rawMap[parent]? with
        | some (.defnInfo dv) => dv.safety == .safe
        | _ => false
      | none => false
    if !dropSafeUnsafeRec then
      kept := kept.push (n, ci)

  return kept.qsort fun a b => Name.quickLt a.1 b.1

def exportDeltaJson (baseEnv candEnv : Environment) :
    Except String (Json × Nat × Nat × Array ForbiddenAttr) := do
  let baseKEnv := baseEnv.checked.get
  let candKEnv := candEnv.checked.get
  let decls := extractDeltaConstants baseKEnv candKEnv
  let mut deltaNames : Std.HashSet Name := {}
  for (n, _) in decls do
    deltaNames := deltaNames.insert n
  let forbidden := detectForbiddenAttrs baseEnv candEnv deltaNames
  let (exportJson, exprCount) ← encodeDeltaExport decls forbidden
  let serialized := Json.compress exportJson
  if serialized.utf8ByteSize > maxExportBytes then
    throw "export_too_large"
  return (exportJson, decls.size, exprCount, forbidden)

end LeanRL
