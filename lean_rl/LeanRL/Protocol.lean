import Lean
import Lean.Util.CollectLevelParams

namespace LeanRL

open Lean

def protocolVersion : String := "lean_rl_delta/1"

def maxExportBytes : Nat := 16 * 1024 * 1024
def maxFrameBytes : Nat := maxExportBytes + 1048576
def maxExprNodes : Nat := 250000
def maxDecls : Nat := 4096
def maxDepth : Nat := 2048
def maxNameNodes : Nat := 250000
def maxLevelNodes : Nat := 65536
def maxJsonNesting : Nat := 64
def maxNatLitDigits : Nat := 4096
def maxJsonNumberLen : Nat := maxNatLitDigits + 32
def maxStrLitBytes : Nat := 262144
def maxNamePartBytes : Nat := 4096
def maxLevelParams : Nat := 256
def maxBVarIdx : Nat := 65536
def maxCompareSteps : Nat := 500000
def defaultTier2MaxHeartbeats : Nat := 400000
def maxTier2Heartbeats : Nat := 10000000
def defaultTier2MaxRecDepth : Nat := 2048
def maxTier2RecDepth : Nat := 4096

structure ForbiddenAttr where
  name : String
  attr : String
  deriving Inhabited, BEq

structure TargetDeclSpec where
  name : Name
  kind : String
  levelParams : List Name
  type : Expr
  allowNegation : Bool := false
  deriving Inhabited

structure RegisteredTarget where
  problemId : String
  specDigest : String
  targets : Array TargetDeclSpec
  lockedDefs : Array ConstantInfo
  openHoles : Array TargetDeclSpec := #[]
  allowedAxioms : Array Name
  allowOpaque : Bool := false
  hasDefHoles : Bool := false
  optionsJson : Option Json := none
  deriving Inhabited

structure DecodedDelta where
  decls : Array (Name × ConstantInfo)
  forbiddenAttrs : Array ForbiddenAttr
  exprCount : Nat
  deriving Inhabited

def defaultAllowedAxioms : Array Name :=
  #[``propext, ``Quot.sound, ``Classical.choice]

def neverAllowedAxioms : Array Name :=
  #[``sorryAx, ``Lean.ofReduceBool, ``Lean.ofReduceNat, ``Lean.trustCompiler]

def isNeverAllowedAxiom (n : Name) : Bool :=
  neverAllowedAxioms.contains n

def precheckJsonBytes (bytes : ByteArray) (maxBytes : Nat := maxFrameBytes)
    (maxNest : Nat := maxJsonNesting) : Except String Unit := do
  if bytes.size > maxBytes then
    throw "export_too_large"
  let mut depth : Nat := 0
  let mut inStr : Bool := false
  let mut escaped : Bool := false
  let mut inNum : Bool := false
  let mut numRun : Nat := 0
  for i in [:bytes.size] do
    let b := bytes.get! i
    if inStr then
      if escaped then
        escaped := false
      else if b == 92 then
        escaped := true
      else if b == 34 then
        inStr := false
    else
      if inNum then
        if 48 ≤ b && b ≤ 57 then
          numRun := numRun + 1
          if numRun > maxJsonNumberLen then
            throw "json_number_too_long"
        else if b == 101 || b == 69 || b == 46 then
          throw "json_exponent_or_float_forbidden"
        else if b == 43 || b == 45 then
          throw "malformed_json_number"
        else
          inNum := false
          numRun := 0
      else if (48 ≤ b && b ≤ 57) || b == 45 then
        inNum := true
        numRun := 1
      if b == 34 then
        inStr := true
      else if b == 123 || b == 91 then
        depth := depth + 1
        if depth > maxNest then
          throw "json_nesting_too_deep"
      else if b == 125 || b == 93 then
        if depth == 0 then
          throw "malformed_json_brackets"
        depth := depth - 1
  if inStr || depth != 0 then
    throw "truncated_or_unbalanced_json"

def precheckJsonLine (s : String) (maxBytes : Nat := maxFrameBytes)
    (maxNest : Nat := maxJsonNesting) : Except String Unit :=
  precheckJsonBytes s.toUTF8 maxBytes maxNest

@[extern "lean_rl_read_stdin_line_bounded"]
private opaque readStdinLineBoundedRaw (maxBytes : USize) : IO String

structure BoundedLineReader where
  stream : IO.FS.Stream

def mkBoundedLineReader (stream : IO.FS.Stream) : IO BoundedLineReader :=
  pure { stream }

/-- Read one newline-delimited UTF-8 frame from stdin without allocating beyond `maxBytes`. -/
def readLineBounded (_lr : BoundedLineReader) (maxBytes : Nat := maxFrameBytes) :
    IO (Option (Except String String)) := do
  let tagged ← readStdinLineBoundedRaw maxBytes.toUSize
  if tagged.isEmpty || tagged == "E" then
    return none
  if tagged == "L" then
    return some (.error "export_too_large")
  if tagged == "T" then
    return some (.error "truncated_frame_eof")
  if tagged == "U" then
    return some (.error "invalid_utf8_frame")
  if tagged.startsWith "O" then
    return some (.ok (({ byteIdx := 1 } : String.Pos.Raw).extract tagged ⟨tagged.utf8ByteSize⟩))
  return some (.error "invalid_frame_tag")

def extractRidBestEffort (s : String) : Option String := Id.run do
  let bytes := s.toUTF8
  let lim := Nat.min bytes.size 65536
  let mut i : Nat := 0
  let mut depth : Nat := 0
  let mut expectingKey : Bool := false
  while i < lim do
    let b := bytes.get! i
    if b == 32 || b == 9 || b == 13 || b == 10 then
      i := i + 1
    else if b == 123 then
      depth := depth + 1
      if depth == 1 then
        expectingKey := true
      i := i + 1
    else if b == 91 then
      depth := depth + 1
      expectingKey := false
      i := i + 1
    else if b == 125 || b == 93 then
      if depth == 0 then
        return none
      depth := depth - 1
      expectingKey := false
      i := i + 1
    else if b == 44 then
      if depth == 1 then
        expectingKey := true
      i := i + 1
    else if b == 58 then
      if depth == 1 then
        expectingKey := false
      i := i + 1
    else if b == 34 then
      let keyStart := i + 1
      i := i + 1
      let mut escaped := false
      let mut hasEscape := false
      while i < lim do
        let cb := bytes.get! i
        if escaped then
          escaped := false
          i := i + 1
        else if cb == 92 then
          escaped := true
          hasEscape := true
          i := i + 1
        else if cb == 34 then
          break
        else
          i := i + 1
      if i >= lim then
        return none
      let keyEnd := i
      i := i + 1
      if depth == 1 && expectingKey then
        expectingKey := false
        let isRidKey :=
          !hasEscape && keyEnd - keyStart == 3 &&
          bytes.get! keyStart == 114 && bytes.get! (keyStart + 1) == 105 && bytes.get! (keyStart + 2) == 100
        while i < lim && (bytes.get! i == 32 || bytes.get! i == 9 || bytes.get! i == 13 || bytes.get! i == 10) do
          i := i + 1
        if i < lim && bytes.get! i == 58 then
          i := i + 1
          if isRidKey then
            while i < lim && (bytes.get! i == 32 || bytes.get! i == 9 || bytes.get! i == 13 || bytes.get! i == 10) do
              i := i + 1
            if i < lim && bytes.get! i == 34 then
              i := i + 1
              let valStart := i
              while i < lim && bytes.get! i != 34 && bytes.get! i != 92 && bytes.get! i >= 32 do
                i := i + 1
              if i < lim && bytes.get! i == 34 && i - valStart <= 128 then
                return String.fromUTF8? (bytes.extract valStart i)
            return none
    else
      if depth == 1 then
        expectingKey := false
      i := i + 1
  return none

private def parseDigitsNat? (s : String) : Option Nat := Id.run do
  if s.isEmpty || s.length > 20 then
    return none
  let mut acc : Nat := 0
  for c in s.toList do
    if '0' ≤ c && c ≤ '9' then
      acc := acc * 10 + (c.toNat - '0'.toNat)
    else
      return none
  return some acc

private def parseNatStrict (s : String) : Except String Nat := do
  if s.isEmpty || s.length > maxNatLitDigits then
    throw "invalid_nat_literal"
  let mut acc : Nat := 0
  for c in s.toList do
    if '0' ≤ c && c ≤ '9' then
      acc := acc * 10 + (c.toNat - '0'.toNat)
    else
      throw "invalid_nat_literal_char"
  return acc

private def namePartsList : Name → List (Sum String Nat)
  | .anonymous => []
  | .str p s => namePartsList p ++ [.inl s]
  | .num p n => namePartsList p ++ [.inr n]

private def segNeedsGuillemets (s : String) : Bool :=
  s.isEmpty || s == "[anonymous]" || (parseDigitsNat? s).isSome ||
  s.toList.any fun c => c == '.' || c == '«' || c == '»' || c == '#' || c.isWhitespace

def formatNameStrict (n : Name) : String :=
  if n.isAnonymous then "[anonymous]"
  else
    let parts := (namePartsList n).map fun
      | .inr k => toString k
      | .inl s => if segNeedsGuillemets s then s!"«{s}»" else s
    String.intercalate "." parts

def isSimpleRoundTripName (n : Name) : Bool :=
  (namePartsList n).all fun
    | .inl s => s != "[anonymous]" && !s.toList.contains '»'
    | .inr k => (toString k).length ≤ 20

def nameToJsonParts (n : Name) : Json :=
  Json.arr <| (namePartsList n).toArray.map fun
    | .inl s => Json.str s
    | .inr k =>
      if k < 9007199254740992 then Json.num k
      else Json.mkObj [("num", Json.str (toString k))]

def nameToLosslessJson (n : Name) : Json :=
  if isSimpleRoundTripName n then Json.str (formatNameStrict n)
  else nameToJsonParts n

def parseNameStringStrict (s : String) : Except String Name := do
  if s.isEmpty || s == "[anonymous]" then
    return .anonymous
  let chars := s.toList.toArray
  let mut acc : Name := .anonymous
  let mut i : Nat := 0
  let mut expectSegment := true
  while i < chars.size do
    expectSegment := false
    if chars[i]! == '«' then
      i := i + 1
      let mut seg : String := ""
      let mut closed := false
      while i < chars.size do
        let c := chars[i]!
        i := i + 1
        if c == '»' then
          closed := true
          break
        seg := seg.push c
      if !closed then
        throw s!"unterminated_guillemet_name:{s}"
      acc := .str acc seg
      if i < chars.size then
        if chars[i]! != '.' then
          throw s!"invalid_name_separator:{s}"
        i := i + 1
        expectSegment := true
    else
      let mut seg : String := ""
      while i < chars.size && chars[i]! != '.' do
        let c := chars[i]!
        if c == '«' || c == '»' then
          throw s!"unexpected_guillemet_in_name:{s}"
        seg := seg.push c
        i := i + 1
      if seg.isEmpty then
        throw s!"empty_name_segment:{s}"
      match parseDigitsNat? seg with
      | some n => acc := .num acc n
      | none => acc := .str acc seg
      if i < chars.size then
        i := i + 1
        expectSegment := true
  if expectSegment then
    throw s!"trailing_dot_in_name:{s}"
  return acc

def parseNameString (s : String) : Name :=
  match parseNameStringStrict s with
  | .ok n => n
  | .error _ =>
    if s.isEmpty || s == "[anonymous]" then .anonymous
    else s.splitOn "." |>.foldl (init := Name.anonymous) fun acc part =>
      if part.isEmpty then acc else .str acc part

def parseOptionNameStrict (s : String) : Except String Name := do
  let trimmed := s.trimAscii.toString
  if trimmed != s || s.isEmpty then
    throw s!"invalid_option_name:{s}"
  let parts := s.splitOn "."
  let mut acc : Name := .anonymous
  for p in parts do
    if p.isEmpty then
      throw s!"empty_option_segment:{s}"
    acc := .str acc p
  return acc

def parseNameJson (j : Json) : Except String Name :=
  match j with
  | .str s => parseNameStringStrict s
  | .arr parts => do
    let mut acc : Name := .anonymous
    for el in parts do
      match el with
      | .str s => acc := .str acc s
      | .num n =>
        if n.exponent == 0 && n.mantissa >= 0 then
          acc := .num acc n.mantissa.toNat
        else
          throw "invalid_name_num_component"
      | .obj _ =>
        match el.getObjValAs? String "num" with
        | .ok ds => acc := .num acc (← parseNatStrict ds)
        | .error _ => throw "invalid_name_component"
      | _ => throw "invalid_name_component"
    return acc
  | _ => throw "invalid_name_json"

def constKindTag : ConstantInfo → String
  | .thmInfo _ => "thm"
  | .defnInfo _ => "defn"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

def normalizeKindString (s : String) : Except String String :=
  match s with
  | "thm" | "theorem" => pure "thm"
  | "defn" | "def" | "definition" => pure "defn"
  | "axiom" => pure "axiom"
  | "opaque" => pure "opaque"
  | "induct" | "inductive" => pure "induct"
  | "ctor" | "constructor" => pure "ctor"
  | "rec" | "recursor" => pure "rec"
  | "quot" => pure "quot"
  | _ => throw s!"unknown_kind:{s}"

def validateTargetKindAdmissible (allowOpaque : Bool) (name : Name) (kind : String) : Except String Unit := do
  match kind with
  | "axiom" => throw s!"target_axiom_forbidden:{name}"
  | "quot" => throw s!"target_quot_forbidden:{name}"
  | "opaque" =>
    if !allowOpaque then
      throw s!"target_opaque_forbidden:{name}"
  | _ => pure ()

def stripMData (e : Expr) : Expr :=
  match e with
  | .mdata _ inner => stripMData inner
  | other => other

inductive ComparisonResult where
  | eq
  | neq
  | budgetExceeded
  deriving Inhabited, BEq, DecidableEq

def compareExprStruct (a b : Expr) (maxSteps : Nat := maxCompareSteps) : ComparisonResult := Id.run do
  let mut stack : Array (Expr × Expr) := #[(a, b)]
  let mut visited : Std.HashSet (ExprStructEq × ExprStructEq) := {}
  let mut steps : Nat := 0
  while !stack.isEmpty do
    steps := steps + 1
    if steps > maxSteps then
      return .budgetExceeded
    let (e1Raw, e2Raw) := stack.back!
    stack := stack.pop
    let e1 := stripMData e1Raw
    let e2 := stripMData e2Raw
    let key : ExprStructEq × ExprStructEq := (e1, e2)
    if visited.contains key then
      continue
    visited := visited.insert key
    match e1, e2 with
    | .bvar i1, .bvar i2 =>
      if i1 != i2 then return .neq
    | .sort u1, .sort u2 =>
      if u1 != u2 then return .neq
    | .const n1 us1, .const n2 us2 =>
      if n1 != n2 || us1 != us2 then return .neq
    | .app f1 a1, .app f2 a2 =>
      stack := stack.push (a1, a2)
      stack := stack.push (f1, f2)
    | .lam _ t1 b1 bi1, .lam _ t2 b2 bi2 =>
      if bi1 != bi2 then return .neq
      stack := stack.push (b1, b2)
      stack := stack.push (t1, t2)
    | .forallE _ t1 b1 bi1, .forallE _ t2 b2 bi2 =>
      if bi1 != bi2 then return .neq
      stack := stack.push (b1, b2)
      stack := stack.push (t1, t2)
    | .letE _ t1 v1 b1 nd1, .letE _ t2 v2 b2 nd2 =>
      if nd1 != nd2 then return .neq
      stack := stack.push (b1, b2)
      stack := stack.push (v1, v2)
      stack := stack.push (t1, t2)
    | .lit l1, .lit l2 =>
      if l1 != l2 then return .neq
    | .proj s1 i1 x1, .proj s2 i2 x2 =>
      if s1 != s2 || i1 != i2 then return .neq
      stack := stack.push (x1, x2)
    | _, _ =>
      return .neq
  return .eq

def exprStructEq (a b : Expr) : Bool :=
  compareExprStruct a b == .eq

def binderInfoToStr : BinderInfo → String
  | .default => "d"
  | .implicit => "i"
  | .strictImplicit => "s"
  | .instImplicit => "c"

def strToBinderInfo : String → Except String BinderInfo
  | "d" => pure .default
  | "i" => pure .implicit
  | "s" => pure .strictImplicit
  | "c" => pure .instImplicit
  | s => throw s!"invalid_binder_info:{s}"

def hintsToJson : ReducibilityHints → Json
  | .opaque => Json.str "o"
  | .abbrev => Json.str "a"
  | .regular h => Json.arr #[Json.str "r", Json.num h.toNat]

def jsonToHints (j : Json) : Except String ReducibilityHints := do
  match j with
  | .str "o" => pure .opaque
  | .str "a" => pure .abbrev
  | .arr a =>
    if a.size != 2 then throw "invalid_hints"
    let tag ← a[0]!.getStr?
    if tag != "r" then throw "invalid_hints_tag"
    let h ← a[1]!.getNat?
    if h > UInt32.size - 1 then throw "invalid_hints_height"
    pure (.regular h.toUInt32)
  | _ => throw "invalid_hints"

def safetyToStr : DefinitionSafety → String
  | .safe => "safe"
  | .unsafe => "unsafe"
  | .partial => "partial"

def strToSafety : String → Except String DefinitionSafety
  | "safe" => pure .safe
  | "unsafe" => pure .unsafe
  | "partial" => pure .partial
  | s => throw s!"invalid_safety:{s}"

def quotKindToStr : QuotKind → String
  | .type => "type"
  | .ctor => "ctor"
  | .lift => "lift"
  | .ind => "ind"

def strToQuotKind : String → Except String QuotKind
  | "type" => pure .type
  | "ctor" => pure .ctor
  | "lift" => pure .lift
  | "ind" => pure .ind
  | s => throw s!"invalid_quot_kind:{s}"

structure DagBuilder where
  names : Array Json := #[]
  nameMap : Std.HashMap Name Nat := {}
  nameDepths : Array Nat := #[]
  levels : Array Json := #[]
  levelMap : Std.HashMap Level Nat := {}
  levelDepths : Array Nat := #[]
  exprs : Array Json := #[]
  exprMap : Std.HashMap ExprStructEq Nat := {}
  exprDepths : Array Nat := #[]
  deriving Inhabited

abbrev EncodeM := StateT DagBuilder (Except String)

partial def encodeName (n : Name) (curDepth : Nat := 1) : EncodeM Nat := do
  if curDepth > maxDepth then
    throw "depth_limit_exceeded:name"
  if let some idx := (← get).nameMap[n]? then
    return idx
  let (node, depth) ← match n with
    | .anonymous => pure (Json.arr #[Json.str "a"], 1)
    | .str p s =>
      if s.utf8ByteSize > maxNamePartBytes then
        throw "name_part_too_large"
      let pi ← encodeName p (curDepth + 1)
      let d := (← get).nameDepths[pi]! + 1
      if d > maxDepth then throw "depth_limit_exceeded:name"
      pure (Json.arr #[Json.str "s", Json.num pi, Json.str s], d)
    | .num p k =>
      let pi ← encodeName p (curDepth + 1)
      let d := (← get).nameDepths[pi]! + 1
      if d > maxDepth then throw "depth_limit_exceeded:name"
      pure (Json.arr #[Json.str "n", Json.num pi, Json.str (toString k)], d)
  let st ← get
  if st.names.size >= maxNameNodes then
    throw "max_name_nodes_exceeded"
  let idx := st.names.size
  set { st with
    names := st.names.push node
    nameMap := st.nameMap.insert n idx
    nameDepths := st.nameDepths.push depth
  }
  return idx

partial def encodeLevel (u : Level) (curDepth : Nat := 1) : EncodeM Nat := do
  if curDepth > maxDepth then
    throw "depth_limit_exceeded:level"
  if let some idx := (← get).levelMap[u]? then
    return idx
  let (node, depth) ← match u with
    | .zero => pure (Json.arr #[Json.str "z"], 1)
    | .succ v =>
      let vi ← encodeLevel v (curDepth + 1)
      let d := (← get).levelDepths[vi]! + 1
      if d > maxDepth then throw "depth_limit_exceeded:level"
      pure (Json.arr #[Json.str "s", Json.num vi], d)
    | .max a b =>
      let ai ← encodeLevel a (curDepth + 1)
      let bi ← encodeLevel b (curDepth + 1)
      let d := Nat.max (← get).levelDepths[ai]! (← get).levelDepths[bi]! + 1
      if d > maxDepth then throw "depth_limit_exceeded:level"
      pure (Json.arr #[Json.str "m", Json.num ai, Json.num bi], d)
    | .imax a b =>
      let ai ← encodeLevel a (curDepth + 1)
      let bi ← encodeLevel b (curDepth + 1)
      let d := Nat.max (← get).levelDepths[ai]! (← get).levelDepths[bi]! + 1
      if d > maxDepth then throw "depth_limit_exceeded:level"
      pure (Json.arr #[Json.str "im", Json.num ai, Json.num bi], d)
    | .param n =>
      let ni ← encodeName n 1
      pure (Json.arr #[Json.str "p", Json.num ni], 1)
    | .mvar _ =>
      throw "level_mvar_forbidden"
  let st ← get
  if st.levels.size >= maxLevelNodes then
    throw "max_level_nodes_exceeded"
  let idx := st.levels.size
  set { st with
    levels := st.levels.push node
    levelMap := st.levelMap.insert u idx
    levelDepths := st.levelDepths.push depth
  }
  return idx

partial def encodeExpr (eRaw : Expr) (curDepth : Nat := 1) : EncodeM Nat := do
  if curDepth > maxDepth then
    throw "depth_limit_exceeded:expr"
  let e := stripMData eRaw
  let eKey : ExprStructEq := e
  if let some idx := (← get).exprMap[eKey]? then
    let st ← get
    if st.exprDepths[idx]! + curDepth - 1 > maxDepth then
      throw "depth_limit_exceeded:expr"
    return idx
  let (node, depth) ← match e with
    | .bvar i =>
      if i > maxBVarIdx then throw "bvar_index_too_large"
      pure (Json.arr #[Json.str "bv", Json.num i], 1)
    | .sort u =>
      let ui ← encodeLevel u 1
      pure (Json.arr #[Json.str "so", Json.num ui], 1)
    | .const n us =>
      if us.length > maxLevelParams then throw "too_many_level_args"
      let ni ← encodeName n 1
      let mut uis : Array Json := #[]
      for u in us do
        uis := uis.push (Json.num (← encodeLevel u 1))
      pure (Json.arr #[Json.str "co", Json.num ni, Json.arr uis], 1)
    | .app f a =>
      let fi ← encodeExpr f (curDepth + 1)
      let ai ← encodeExpr a (curDepth + 1)
      let d := Nat.max (← get).exprDepths[fi]! (← get).exprDepths[ai]! + 1
      if d > maxDepth then throw "depth_limit_exceeded:expr"
      pure (Json.arr #[Json.str "ap", Json.num fi, Json.num ai], d)
    | .lam n t b bi =>
      let ni ← encodeName n 1
      let ti ← encodeExpr t (curDepth + 1)
      let biIdx ← encodeExpr b (curDepth + 1)
      let d := Nat.max (← get).exprDepths[ti]! (← get).exprDepths[biIdx]! + 1
      if d > maxDepth then throw "depth_limit_exceeded:expr"
      pure (Json.arr #[Json.str "la", Json.num ni, Json.num ti, Json.num biIdx, Json.str (binderInfoToStr bi)], d)
    | .forallE n t b bi =>
      let ni ← encodeName n 1
      let ti ← encodeExpr t (curDepth + 1)
      let biIdx ← encodeExpr b (curDepth + 1)
      let d := Nat.max (← get).exprDepths[ti]! (← get).exprDepths[biIdx]! + 1
      if d > maxDepth then throw "depth_limit_exceeded:expr"
      pure (Json.arr #[Json.str "fa", Json.num ni, Json.num ti, Json.num biIdx, Json.str (binderInfoToStr bi)], d)
    | .letE n t v b nd =>
      let ni ← encodeName n 1
      let ti ← encodeExpr t (curDepth + 1)
      let vi ← encodeExpr v (curDepth + 1)
      let biIdx ← encodeExpr b (curDepth + 1)
      let st ← get
      let d := Nat.max (Nat.max st.exprDepths[ti]! st.exprDepths[vi]!) st.exprDepths[biIdx]! + 1
      if d > maxDepth then throw "depth_limit_exceeded:expr"
      pure (Json.arr #[Json.str "le", Json.num ni, Json.num ti, Json.num vi, Json.num biIdx, Json.bool nd], d)
    | .lit (.natVal n) =>
      let s := toString n
      if s.length > maxNatLitDigits then throw "nat_lit_too_large"
      pure (Json.arr #[Json.str "ln", Json.str s], 1)
    | .lit (.strVal s) =>
      if s.utf8ByteSize > maxStrLitBytes then throw "str_lit_too_large"
      pure (Json.arr #[Json.str "ls", Json.str s], 1)
    | .proj s i x =>
      let si ← encodeName s 1
      let xi ← encodeExpr x (curDepth + 1)
      let d := (← get).exprDepths[xi]! + 1
      if d > maxDepth then throw "depth_limit_exceeded:expr"
      pure (Json.arr #[Json.str "pr", Json.num si, Json.num i, Json.num xi], d)
    | .mdata _ inner =>
      let ii ← encodeExpr inner (curDepth + 1)
      pure (Json.arr #[Json.str "md", Json.num ii], (← get).exprDepths[ii]! + 1)
    | .fvar _ => throw "fvar_forbidden"
    | .mvar _ => throw "mvar_forbidden"
  let st ← get
  if st.exprs.size >= maxExprNodes then
    throw "max_expr_nodes_exceeded"
  let idx := st.exprs.size
  set { st with
    exprs := st.exprs.push node
    exprMap := st.exprMap.insert eKey idx
    exprDepths := st.exprDepths.push depth
  }
  return idx

def encodeNameList (ns : List Name) : EncodeM Json := do
  let mut arr : Array Json := #[]
  for n in ns do
    arr := arr.push (Json.num (← encodeName n 1))
  return Json.arr arr

def encodeConstantInfo (key : Name) (ci : ConstantInfo) : EncodeM Json := do
  let keyIdx ← encodeName key 1
  let nameIdx ← encodeName ci.name 1
  let lpJson ← encodeNameList ci.levelParams
  let tyIdx ← encodeExpr ci.type 1
  let base : List (String × Json) := [
    ("key", Json.num keyIdx),
    ("name", Json.num nameIdx),
    ("kind", Json.str (constKindTag ci)),
    ("lparams", lpJson),
    ("type", Json.num tyIdx)
  ]
  match ci with
  | .thmInfo v =>
    let valIdx ← encodeExpr v.value 1
    let allJson ← encodeNameList v.all
    return Json.mkObj (base ++ [("value", Json.num valIdx), ("all", allJson)])
  | .defnInfo v =>
    let valIdx ← encodeExpr v.value 1
    let allJson ← encodeNameList v.all
    return Json.mkObj (base ++ [
      ("value", Json.num valIdx),
      ("hints", hintsToJson v.hints),
      ("safety", Json.str (safetyToStr v.safety)),
      ("all", allJson)
    ])
  | .axiomInfo v =>
    return Json.mkObj (base ++ [("is_unsafe", Json.bool v.isUnsafe)])
  | .opaqueInfo v =>
    let valIdx ← encodeExpr v.value 1
    let allJson ← encodeNameList v.all
    return Json.mkObj (base ++ [
      ("value", Json.num valIdx),
      ("is_unsafe", Json.bool v.isUnsafe),
      ("all", allJson)
    ])
  | .quotInfo v =>
    return Json.mkObj (base ++ [("qkind", Json.str (quotKindToStr v.kind))])
  | .inductInfo v =>
    let allJson ← encodeNameList v.all
    let ctorsJson ← encodeNameList v.ctors
    return Json.mkObj (base ++ [
      ("num_params", Json.num v.numParams),
      ("num_indices", Json.num v.numIndices),
      ("all", allJson),
      ("ctors", ctorsJson),
      ("num_nested", Json.num v.numNested),
      ("is_rec", Json.bool v.isRec),
      ("is_unsafe", Json.bool v.isUnsafe),
      ("is_reflexive", Json.bool v.isReflexive)
    ])
  | .ctorInfo v =>
    let indIdx ← encodeName v.induct 1
    return Json.mkObj (base ++ [
      ("induct", Json.num indIdx),
      ("cidx", Json.num v.cidx),
      ("num_params", Json.num v.numParams),
      ("num_fields", Json.num v.numFields),
      ("is_unsafe", Json.bool v.isUnsafe)
    ])
  | .recInfo v =>
    let allJson ← encodeNameList v.all
    let mut rulesArr : Array Json := #[]
    for r in v.rules do
      let cIdx ← encodeName r.ctor 1
      let rhsIdx ← encodeExpr r.rhs 1
      rulesArr := rulesArr.push (Json.mkObj [
        ("ctor", Json.num cIdx),
        ("nfields", Json.num r.nfields),
        ("rhs", Json.num rhsIdx)
      ])
    return Json.mkObj (base ++ [
      ("all", allJson),
      ("num_params", Json.num v.numParams),
      ("num_indices", Json.num v.numIndices),
      ("num_motives", Json.num v.numMotives),
      ("num_minors", Json.num v.numMinors),
      ("rules", Json.arr rulesArr),
      ("k", Json.bool v.k),
      ("is_unsafe", Json.bool v.isUnsafe)
    ])

def encodeDeltaExport (decls : Array (Name × ConstantInfo)) (forbiddenAttrs : Array ForbiddenAttr) :
    Except String (Json × Nat) := do
  if decls.size > maxDecls then
    throw "max_decls_exceeded"
  let (declJsons, st) ← (do
    let mut out : Array Json := #[]
    for (k, ci) in decls do
      out := out.push (← encodeConstantInfo k ci)
    return out
  ).run {}
  let attrJsons := forbiddenAttrs.map fun a =>
    Json.mkObj [("name", Json.str a.name), ("attr", Json.str a.attr)]
  let obj := Json.mkObj [
    ("protocol", Json.str protocolVersion),
    ("names", Json.arr st.names),
    ("levels", Json.arr st.levels),
    ("exprs", Json.arr st.exprs),
    ("decls", Json.arr declJsons),
    ("forbidden_attrs", Json.arr attrJsons)
  ]
  return (obj, st.exprs.size)

private def encodeTargetDecl (t : TargetDeclSpec) : EncodeM Json := do
  let ni ← encodeName t.name 1
  let lps ← encodeNameList t.levelParams
  let ti ← encodeExpr t.type 1
  return Json.mkObj [
    ("name", Json.num ni),
    ("kind", Json.str t.kind),
    ("lparams", lps),
    ("type", Json.num ti),
    ("allow_negation", Json.bool t.allowNegation)
  ]

def encodeTargetSpec (spec : RegisteredTarget) : Except String Json := do
  let ((targetsJson, lockedJson, holesJson), st) ← (do
    let mut ts : Array Json := #[]
    for t in spec.targets do
      ts := ts.push (← encodeTargetDecl t)
    let mut lds : Array Json := #[]
    for ld in spec.lockedDefs do
      lds := lds.push (← encodeConstantInfo ld.name ld)
    let mut hs : Array Json := #[]
    for h in spec.openHoles do
      hs := hs.push (← encodeTargetDecl h)
    return (ts, lds, hs)
  ).run {}
  return Json.mkObj ([
    ("protocol", Json.str protocolVersion),
    ("problem_id", Json.str spec.problemId),
    ("spec_digest", Json.str spec.specDigest),
    ("names", Json.arr st.names),
    ("levels", Json.arr st.levels),
    ("exprs", Json.arr st.exprs),
    ("targets", Json.arr targetsJson),
    ("locked_defs", Json.arr lockedJson),
    ("open_holes", Json.arr holesJson),
    ("allowed_axioms", Json.arr (spec.allowedAxioms.map nameToLosslessJson)),
    ("allow_opaque", Json.bool spec.allowOpaque),
    ("has_def_holes", Json.bool (spec.hasDefHoles || !spec.openHoles.isEmpty))
  ] ++ match spec.optionsJson with | some oj => [("options", oj)] | none => [])

private def getField (j : Json) (k : String) : Except String Json :=
  match j.getObjVal? k with
  | .ok v => pure v
  | .error _ => throw s!"missing_field:{k}"

private def getNatField (j : Json) (k : String) : Except String Nat := do
  let v ← getField j k
  v.getNat?.mapError fun _ => s!"invalid_nat_field:{k}"

private def getStrField (j : Json) (k : String) : Except String String := do
  let v ← getField j k
  v.getStr?.mapError fun _ => s!"invalid_str_field:{k}"

private def getBoolField (j : Json) (k : String) : Except String Bool := do
  let v ← getField j k
  v.getBool?.mapError fun _ => s!"invalid_bool_field:{k}"

private def getArrField (j : Json) (k : String) : Except String (Array Json) := do
  let v ← getField j k
  v.getArr?.mapError fun _ => s!"invalid_arr_field:{k}"

structure DecodedTables where
  names : Array Name
  levels : Array Level
  exprs : Array Expr

private def decodeTables (j : Json) : Except String DecodedTables := do
  let namesArr ← getArrField j "names"
  if namesArr.size > maxNameNodes then throw "max_name_nodes_exceeded"
  let mut names : Array Name := Array.mkEmpty namesArr.size
  let mut nameDepths : Array Nat := Array.mkEmpty namesArr.size
  for i in [:namesArr.size] do
    let row ← namesArr[i]!.getArr?.mapError fun _ => "invalid_name_row"
    if row.isEmpty then throw "empty_name_row"
    let tag ← row[0]!.getStr?.mapError fun _ => "invalid_name_tag"
    match tag with
    | "a" =>
      if row.size != 1 then throw "invalid_name_anon"
      names := names.push .anonymous
      nameDepths := nameDepths.push 1
    | "s" =>
      if row.size != 3 then throw "invalid_name_str"
      let pi ← row[1]!.getNat?.mapError fun _ => "invalid_name_parent"
      if pi >= i then throw "cyclic_or_oob_name_ref"
      let part ← row[2]!.getStr?.mapError fun _ => "invalid_name_part"
      if part.utf8ByteSize > maxNamePartBytes then throw "name_part_too_large"
      let d := nameDepths[pi]! + 1
      if d > maxDepth then throw "depth_limit_exceeded:name"
      names := names.push (.str names[pi]! part)
      nameDepths := nameDepths.push d
    | "n" =>
      if row.size != 3 then throw "invalid_name_num"
      let pi ← row[1]!.getNat?.mapError fun _ => "invalid_name_parent"
      if pi >= i then throw "cyclic_or_oob_name_ref"
      let num ← match row[2]! with
        | .str s => parseNatStrict s
        | other => other.getNat?.mapError fun _ => "invalid_name_num_val"
      let d := nameDepths[pi]! + 1
      if d > maxDepth then throw "depth_limit_exceeded:name"
      names := names.push (.num names[pi]! num)
      nameDepths := nameDepths.push d
    | _ => throw s!"unknown_name_tag:{tag}"

  let levelsArr ← getArrField j "levels"
  if levelsArr.size > maxLevelNodes then throw "max_level_nodes_exceeded"
  let mut levels : Array Level := Array.mkEmpty levelsArr.size
  let mut levelDepths : Array Nat := Array.mkEmpty levelsArr.size
  for i in [:levelsArr.size] do
    let row ← levelsArr[i]!.getArr?.mapError fun _ => "invalid_level_row"
    if row.isEmpty then throw "empty_level_row"
    let tag ← row[0]!.getStr?.mapError fun _ => "invalid_level_tag"
    match tag with
    | "z" =>
      if row.size != 1 then throw "invalid_level_zero"
      levels := levels.push .zero
      levelDepths := levelDepths.push 1
    | "s" =>
      if row.size != 2 then throw "invalid_level_succ"
      let ui ← row[1]!.getNat?.mapError fun _ => "invalid_level_ref"
      if ui >= i then throw "cyclic_or_oob_level_ref"
      let d := levelDepths[ui]! + 1
      if d > maxDepth then throw "depth_limit_exceeded:level"
      levels := levels.push (.succ levels[ui]!)
      levelDepths := levelDepths.push d
    | "m" =>
      if row.size != 3 then throw "invalid_level_max"
      let ai ← row[1]!.getNat?.mapError fun _ => "invalid_level_ref"
      let bi ← row[2]!.getNat?.mapError fun _ => "invalid_level_ref"
      if ai >= i || bi >= i then throw "cyclic_or_oob_level_ref"
      let d := Nat.max levelDepths[ai]! levelDepths[bi]! + 1
      if d > maxDepth then throw "depth_limit_exceeded:level"
      levels := levels.push (.max levels[ai]! levels[bi]!)
      levelDepths := levelDepths.push d
    | "im" =>
      if row.size != 3 then throw "invalid_level_imax"
      let ai ← row[1]!.getNat?.mapError fun _ => "invalid_level_ref"
      let bi ← row[2]!.getNat?.mapError fun _ => "invalid_level_ref"
      if ai >= i || bi >= i then throw "cyclic_or_oob_level_ref"
      let d := Nat.max levelDepths[ai]! levelDepths[bi]! + 1
      if d > maxDepth then throw "depth_limit_exceeded:level"
      levels := levels.push (.imax levels[ai]! levels[bi]!)
      levelDepths := levelDepths.push d
    | "p" =>
      if row.size != 2 then throw "invalid_level_param"
      let ni ← row[1]!.getNat?.mapError fun _ => "invalid_name_ref"
      if ni >= names.size then throw "oob_name_ref"
      levels := levels.push (.param names[ni]!)
      levelDepths := levelDepths.push 1
    | _ => throw s!"unknown_level_tag:{tag}"

  let exprsArr ← getArrField j "exprs"
  if exprsArr.size > maxExprNodes then throw "max_expr_nodes_exceeded"
  let mut exprs : Array Expr := Array.mkEmpty exprsArr.size
  let mut exprDepths : Array Nat := Array.mkEmpty exprsArr.size
  for i in [:exprsArr.size] do
    let row ← exprsArr[i]!.getArr?.mapError fun _ => "invalid_expr_row"
    if row.isEmpty then throw "empty_expr_row"
    let tag ← row[0]!.getStr?.mapError fun _ => "invalid_expr_tag"
    match tag with
    | "bv" =>
      if row.size != 2 then throw "invalid_expr_bvar"
      let idx ← row[1]!.getNat?.mapError fun _ => "invalid_bvar_idx"
      if idx > maxBVarIdx then throw "bvar_index_too_large"
      exprs := exprs.push (.bvar idx)
      exprDepths := exprDepths.push 1
    | "so" =>
      if row.size != 2 then throw "invalid_expr_sort"
      let ui ← row[1]!.getNat?.mapError fun _ => "invalid_level_ref"
      if ui >= levels.size then throw "oob_level_ref"
      exprs := exprs.push (.sort levels[ui]!)
      exprDepths := exprDepths.push 1
    | "co" =>
      if row.size != 3 then throw "invalid_expr_const"
      let ni ← row[1]!.getNat?.mapError fun _ => "invalid_name_ref"
      if ni >= names.size then throw "oob_name_ref"
      let lvlsRaw ← row[2]!.getArr?.mapError fun _ => "invalid_const_levels"
      if lvlsRaw.size > maxLevelParams then throw "too_many_level_args"
      let mut lvls : List Level := []
      for lj in lvlsRaw do
        let li ← lj.getNat?.mapError fun _ => "invalid_level_ref"
        if li >= levels.size then throw "oob_level_ref"
        lvls := levels[li]! :: lvls
      exprs := exprs.push (.const names[ni]! lvls.reverse)
      exprDepths := exprDepths.push 1
    | "ap" =>
      if row.size != 3 then throw "invalid_expr_app"
      let fi ← row[1]!.getNat?.mapError fun _ => "invalid_expr_ref"
      let ai ← row[2]!.getNat?.mapError fun _ => "invalid_expr_ref"
      if fi >= i || ai >= i then throw "cyclic_or_oob_expr_ref"
      let d := Nat.max exprDepths[fi]! exprDepths[ai]! + 1
      if d > maxDepth then throw "depth_limit_exceeded:expr"
      exprs := exprs.push (.app exprs[fi]! exprs[ai]!)
      exprDepths := exprDepths.push d
    | "la" | "fa" =>
      if row.size != 5 then throw "invalid_expr_binder"
      let ni ← row[1]!.getNat?.mapError fun _ => "invalid_name_ref"
      let ti ← row[2]!.getNat?.mapError fun _ => "invalid_expr_ref"
      let biIdx ← row[3]!.getNat?.mapError fun _ => "invalid_expr_ref"
      let biStr ← row[4]!.getStr?.mapError fun _ => "invalid_binder_info"
      let bi ← strToBinderInfo biStr
      if ni >= names.size then throw "oob_name_ref"
      if ti >= i || biIdx >= i then throw "cyclic_or_oob_expr_ref"
      let d := Nat.max exprDepths[ti]! exprDepths[biIdx]! + 1
      if d > maxDepth then throw "depth_limit_exceeded:expr"
      let e := if tag == "la" then
        Expr.lam names[ni]! exprs[ti]! exprs[biIdx]! bi
      else
        Expr.forallE names[ni]! exprs[ti]! exprs[biIdx]! bi
      exprs := exprs.push e
      exprDepths := exprDepths.push d
    | "le" =>
      if row.size != 6 then throw "invalid_expr_let"
      let ni ← row[1]!.getNat?.mapError fun _ => "invalid_name_ref"
      let ti ← row[2]!.getNat?.mapError fun _ => "invalid_expr_ref"
      let vi ← row[3]!.getNat?.mapError fun _ => "invalid_expr_ref"
      let biIdx ← row[4]!.getNat?.mapError fun _ => "invalid_expr_ref"
      let nd ← row[5]!.getBool?.mapError fun _ => "invalid_let_nondep"
      if ni >= names.size then throw "oob_name_ref"
      if ti >= i || vi >= i || biIdx >= i then throw "cyclic_or_oob_expr_ref"
      let d := Nat.max (Nat.max exprDepths[ti]! exprDepths[vi]!) exprDepths[biIdx]! + 1
      if d > maxDepth then throw "depth_limit_exceeded:expr"
      exprs := exprs.push (.letE names[ni]! exprs[ti]! exprs[vi]! exprs[biIdx]! nd)
      exprDepths := exprDepths.push d
    | "ln" =>
      if row.size != 2 then throw "invalid_expr_nat_lit"
      let s ← row[1]!.getStr?.mapError fun _ => "invalid_nat_lit_str"
      let n ← parseNatStrict s
      exprs := exprs.push (.lit (.natVal n))
      exprDepths := exprDepths.push 1
    | "ls" =>
      if row.size != 2 then throw "invalid_expr_str_lit"
      let s ← row[1]!.getStr?.mapError fun _ => "invalid_str_lit"
      if s.utf8ByteSize > maxStrLitBytes then throw "str_lit_too_large"
      exprs := exprs.push (.lit (.strVal s))
      exprDepths := exprDepths.push 1
    | "pr" =>
      if row.size != 4 then throw "invalid_expr_proj"
      let si ← row[1]!.getNat?.mapError fun _ => "invalid_name_ref"
      let fieldIdx ← row[2]!.getNat?.mapError fun _ => "invalid_proj_idx"
      let xi ← row[3]!.getNat?.mapError fun _ => "invalid_expr_ref"
      if si >= names.size then throw "oob_name_ref"
      if xi >= i then throw "cyclic_or_oob_expr_ref"
      let d := exprDepths[xi]! + 1
      if d > maxDepth then throw "depth_limit_exceeded:expr"
      exprs := exprs.push (.proj names[si]! fieldIdx exprs[xi]!)
      exprDepths := exprDepths.push d
    | "md" =>
      if row.size != 2 then throw "invalid_expr_mdata"
      let ii ← row[1]!.getNat?.mapError fun _ => "invalid_expr_ref"
      if ii >= i then throw "cyclic_or_oob_expr_ref"
      let d := exprDepths[ii]! + 1
      if d > maxDepth then throw "depth_limit_exceeded:expr"
      exprs := exprs.push exprs[ii]!
      exprDepths := exprDepths.push d
    | _ => throw s!"unknown_expr_tag:{tag}"

  return { names, levels, exprs }

private def decodeNameIdx (t : DecodedTables) (idx : Nat) : Except String Name :=
  if h : idx < t.names.size then pure t.names[idx] else throw "oob_name_ref"

private def decodeExprIdx (t : DecodedTables) (idx : Nat) : Except String Expr :=
  if h : idx < t.exprs.size then pure t.exprs[idx] else throw "oob_expr_ref"

private def decodeNameList (t : DecodedTables) (arr : Array Json) (maxLen : Nat := maxDecls) :
    Except String (List Name) := do
  if arr.size > maxLen then throw "name_list_too_large"
  let mut out : List Name := []
  for el in arr do
    let ni ← el.getNat?.mapError fun _ => "invalid_name_ref"
    out := (← decodeNameIdx t ni) :: out
  return out.reverse

private def validateClosedExpr (e : Expr) (allowedLParams : Std.HashSet Name) : Except String Unit := do
  if e.hasFVar then throw "expr_has_fvar"
  if e.hasMVar then throw "expr_has_mvar"
  if e.looseBVarRange != 0 then throw "expr_has_loose_bvar"
  let lpState := collectLevelParams {} e
  for p in lpState.params do
    if !allowedLParams.contains p then
      throw s!"undeclared_level_param:{p}"

private def decodeConstantInfo (t : DecodedTables) (dj : Json) : Except String (Name × ConstantInfo) := do
  let key ← decodeNameIdx t (← getNatField dj "key")
  let name ← decodeNameIdx t (← getNatField dj "name")
  if key != name then throw "decl_key_name_mismatch"
  if name.isAnonymous then throw "anonymous_decl_name"
  let kind ← getStrField dj "kind"
  let lpRaw ← getArrField dj "lparams"
  let lparams ← decodeNameList t lpRaw maxLevelParams
  let mut lpSet : Std.HashSet Name := {}
  for lp in lparams do
    if lp.isAnonymous then throw "anonymous_level_param"
    if lpSet.contains lp then throw s!"duplicate_level_param:{lp}"
    lpSet := lpSet.insert lp
  let ty ← decodeExprIdx t (← getNatField dj "type")
  validateClosedExpr ty lpSet
  let cval : ConstantVal := { name, levelParams := lparams, type := ty }
  let ci ← match kind with
    | "thm" =>
      let val ← decodeExprIdx t (← getNatField dj "value")
      validateClosedExpr val lpSet
      let all ← decodeNameList t (← getArrField dj "all")
      pure <| ConstantInfo.thmInfo { toConstantVal := cval, value := val, all }
    | "defn" =>
      let val ← decodeExprIdx t (← getNatField dj "value")
      validateClosedExpr val lpSet
      let hints ← jsonToHints (← getField dj "hints")
      let safety ← strToSafety (← getStrField dj "safety")
      let all ← decodeNameList t (← getArrField dj "all")
      pure <| ConstantInfo.defnInfo { toConstantVal := cval, value := val, hints, safety, all }
    | "axiom" =>
      let isUnsafe ← getBoolField dj "is_unsafe"
      pure <| ConstantInfo.axiomInfo { toConstantVal := cval, isUnsafe }
    | "opaque" =>
      let val ← decodeExprIdx t (← getNatField dj "value")
      validateClosedExpr val lpSet
      let isUnsafe ← getBoolField dj "is_unsafe"
      let all ← decodeNameList t (← getArrField dj "all")
      pure <| ConstantInfo.opaqueInfo { toConstantVal := cval, value := val, isUnsafe, all }
    | "quot" =>
      let qk ← strToQuotKind (← getStrField dj "qkind")
      pure <| ConstantInfo.quotInfo { toConstantVal := cval, kind := qk }
    | "induct" =>
      let numParams ← getNatField dj "num_params"
      let numIndices ← getNatField dj "num_indices"
      let all ← decodeNameList t (← getArrField dj "all")
      let ctors ← decodeNameList t (← getArrField dj "ctors")
      let numNested ← getNatField dj "num_nested"
      let isRec ← getBoolField dj "is_rec"
      let isUnsafe ← getBoolField dj "is_unsafe"
      let isReflexive ← getBoolField dj "is_reflexive"
      pure <| ConstantInfo.inductInfo {
        toConstantVal := cval
        numParams, numIndices, all, ctors, numNested, isRec, isUnsafe, isReflexive
      }
    | "ctor" =>
      let induct ← decodeNameIdx t (← getNatField dj "induct")
      let cidx ← getNatField dj "cidx"
      let numParams ← getNatField dj "num_params"
      let numFields ← getNatField dj "num_fields"
      let isUnsafe ← getBoolField dj "is_unsafe"
      pure <| ConstantInfo.ctorInfo { toConstantVal := cval, induct, cidx, numParams, numFields, isUnsafe }
    | "rec" =>
      let all ← decodeNameList t (← getArrField dj "all")
      let numParams ← getNatField dj "num_params"
      let numIndices ← getNatField dj "num_indices"
      let numMotives ← getNatField dj "num_motives"
      let numMinors ← getNatField dj "num_minors"
      let rulesRaw ← getArrField dj "rules"
      if rulesRaw.size > maxDecls then throw "too_many_rec_rules"
      let mut rules : List RecursorRule := []
      for rj in rulesRaw do
        let ctor ← decodeNameIdx t (← getNatField rj "ctor")
        let nfields ← getNatField rj "nfields"
        let rhs ← decodeExprIdx t (← getNatField rj "rhs")
        validateClosedExpr rhs lpSet
        rules := { ctor, nfields, rhs } :: rules
      let k ← getBoolField dj "k"
      let isUnsafe ← getBoolField dj "is_unsafe"
      pure <| ConstantInfo.recInfo {
        toConstantVal := cval
        all, numParams, numIndices, numMotives, numMinors
        rules := rules.reverse, k, isUnsafe
      }
    | _ => throw s!"unknown_decl_kind:{kind}"
  return (key, ci)

def decodeDeltaExport (j : Json) : Except String DecodedDelta := do
  let proto ← getStrField j "protocol"
  if proto != protocolVersion then
    throw s!"unsupported_protocol:{proto}"
  let tables ← decodeTables j
  let declsRaw ← getArrField j "decls"
  if declsRaw.isEmpty then
    throw "empty_decls"
  if declsRaw.size > maxDecls then
    throw "max_decls_exceeded"
  let mut decls : Array (Name × ConstantInfo) := Array.mkEmpty declsRaw.size
  for dj in declsRaw do
    decls := decls.push (← decodeConstantInfo tables dj)
  let mut forbiddenAttrs : Array ForbiddenAttr := #[]
  match j.getObjVal? "forbidden_attrs" with
  | .ok (.arr arr) =>
    if arr.size > maxDecls then throw "too_many_forbidden_attrs"
    for aj in arr do
      let n ← getStrField aj "name"
      let a ← getStrField aj "attr"
      forbiddenAttrs := forbiddenAttrs.push { name := n, attr := a }
  | .ok .null | .error _ => pure ()
  | .ok _ => throw "invalid_forbidden_attrs"
  return { decls, forbiddenAttrs, exprCount := tables.exprs.size }

private def decodeTargetDecl (tables : DecodedTables) (tj : Json) : Except String TargetDeclSpec := do
  let name ← decodeNameIdx tables (← getNatField tj "name")
  if name.isAnonymous then throw "anonymous_target_name"
  let kind ← normalizeKindString (← getStrField tj "kind")
  let lparams ← decodeNameList tables (← getArrField tj "lparams") maxLevelParams
  let mut lpSet : Std.HashSet Name := {}
  for lp in lparams do
    if lpSet.contains lp then throw s!"duplicate_level_param:{lp}"
    lpSet := lpSet.insert lp
  let ty ← decodeExprIdx tables (← getNatField tj "type")
  validateClosedExpr ty lpSet
  let allowNeg ← match tj.getObjVal? "allow_negation" with
    | .ok (.bool b) => pure b
    | _ => pure false
  return { name, kind, levelParams := lparams, type := ty, allowNegation := allowNeg }

def decodeTargetSpec (j : Json) : Except String RegisteredTarget := do
  let proto ← getStrField j "protocol"
  if proto != protocolVersion then
    throw s!"unsupported_protocol:{proto}"
  let problemId ← getStrField j "problem_id"
  if problemId.isEmpty then throw "empty_problem_id"
  let specDigest ← match j.getObjVal? "spec_digest" with
    | .ok (.str s) => pure s
    | _ => pure ""
  let tables ← decodeTables j
  let targetsRaw ← getArrField j "targets"
  if targetsRaw.isEmpty then throw "empty_targets"
  if targetsRaw.size > 256 then throw "too_many_targets"
  let mut targets : Array TargetDeclSpec := Array.mkEmpty targetsRaw.size
  for tj in targetsRaw do
    targets := targets.push (← decodeTargetDecl tables tj)

  let mut lockedDefs : Array ConstantInfo := #[]
  match j.getObjVal? "locked_defs" with
  | .ok (.arr arr) =>
    if arr.size > maxDecls then throw "too_many_locked_defs"
    for lj in arr do
      let (_, ci) ← decodeConstantInfo tables lj
      lockedDefs := lockedDefs.push ci
  | .ok .null | .error _ => pure ()
  | .ok _ => throw "invalid_locked_defs"

  let mut openHoles : Array TargetDeclSpec := #[]
  match j.getObjVal? "open_holes" with
  | .ok (.arr arr) =>
    if arr.size > 256 then throw "too_many_open_holes"
    for hj in arr do
      openHoles := openHoles.push (← decodeTargetDecl tables hj)
  | .ok .null | .error _ => pure ()
  | .ok _ => throw "invalid_open_holes"

  let allowedAxioms ← match j.getObjVal? "allowed_axioms" with
    | .ok (.arr arr) =>
      if arr.size > 64 then throw "too_many_allowed_axioms"
      let mut out : Array Name := Array.mkEmpty arr.size
      for aj in arr do
        let nm ← parseNameJson aj
        if nm.isAnonymous then throw "anonymous_allowed_axiom"
        if isNeverAllowedAxiom nm then
          throw s!"forbidden_allowed_axiom:{nm}"
        out := out.push nm
      pure out
    | .ok .null | .error _ => pure defaultAllowedAxioms
    | .ok _ => throw "invalid_allowed_axioms"

  let allowOpaque ← match j.getObjVal? "allow_opaque" with
    | .ok (.bool b) => pure b
    | .ok .null | .error _ => pure false
    | .ok _ => throw "invalid_allow_opaque"

  let hasDefHoles ← match j.getObjVal? "has_def_holes" with
    | .ok (.bool b) =>
      if b && openHoles.isEmpty then throw "inconsistent_has_def_holes"
      pure (!openHoles.isEmpty)
    | .ok .null | .error _ => pure (!openHoles.isEmpty)
    | .ok _ => throw "invalid_has_def_holes"

  let hasDefnTarget := targets.any fun t => t.kind == "defn"
  if !openHoles.isEmpty || hasDefnTarget then
    for t in targets do
      if t.allowNegation then
        throw s!"allow_negation_forbidden_with_holes_or_def_target:{t.name}"

  let optionsJson ← match j.getObjVal? "options" with
    | .ok .null | .error _ => pure none
    | .ok (.obj kvs) =>
      for (k, v) in kvs.toList do
        let _ ← parseOptionNameStrict k
        let expectBool :=
          k == "autoImplicit" || k == "relaxedAutoImplicit" ||
          k == "Elab.async" || k == "debug.skipKernelTC" || k == "warn.sorry" ||
          k.startsWith "linter."
        let expectNat :=
          k == "maxHeartbeats" || k == "maxRecDepth" ||
          k == "synthInstance.maxHeartbeats" || k == "synthInstance.maxSize" ||
          k == "pp.maxSteps" || k == "pp.maxDepth"
        if expectBool then
          match v with
          | .bool _ => pure ()
          | _ => throw s!"invalid_option_type:{k}:expected_bool"
        else if expectNat then
          match v with
          | .num n =>
            if !(n.exponent == 0 && n.mantissa >= 0) then
              throw s!"invalid_option_type:{k}:expected_nat"
          | _ => throw s!"invalid_option_type:{k}:expected_nat"
        else
          match v with
          | .bool _ | .str _ => pure ()
          | .num n =>
            if !(n.exponent == 0 && n.mantissa >= 0) then
              throw s!"invalid_option_value:{k}"
          | _ => throw s!"invalid_option_value:{k}"
      pure (some (.obj kvs))
    | .ok _ => throw "invalid_options_object"

  return { problemId, specDigest, targets, lockedDefs, openHoles, allowedAxioms, allowOpaque, hasDefHoles, optionsJson }

def parseImportsCsv (csv : String) : Array Import :=
  let parts := csv.splitOn "," |>.map (fun s => s.trimAscii.toString) |>.filter (!·.isEmpty)
  let mods := if parts.isEmpty then ["Init"] else parts
  mods.toArray.map fun m => { module := parseNameString m }

def getFlagValue (args : List String) (flag : String) : Option String :=
  match args with
  | [] => none
  | a :: b :: rest => if a == flag then some b else getFlagValue (b :: rest) flag
  | [_] => none

private def isBuiltinBoolOption (k : String) : Bool :=
  k == "autoImplicit" || k == "relaxedAutoImplicit" ||
  k == "Elab.async" || k == "debug.skipKernelTC" || k == "warn.sorry" ||
  k.startsWith "linter."

private def isBuiltinNatOption (k : String) : Bool :=
  k == "maxHeartbeats" || k == "maxRecDepth" ||
  k == "synthInstance.maxHeartbeats" || k == "synthInstance.maxSize" ||
  k == "pp.maxSteps" || k == "pp.maxDepth"

def applyOptionsJsonWithDeclsStrict (decls? : Option OptionDecls) (baseOpts : Options) (optsJson? : Option Json) :
    Except String Options := do
  match optsJson? with
  | some (.obj kvs) =>
    kvs.foldlM (init := baseOpts) fun opts k v => do
      let nm ← parseOptionNameStrict k
      if let some decl := decls?.bind (·.find? nm) then
        match decl.defValue with
        | .ofBool _ =>
          match v with
          | .bool b => pure (opts.setBool nm b)
          | _ => throw s!"invalid_option_type:{k}:expected_bool"
        | .ofNat _ =>
          match v with
          | .num n =>
            if n.exponent == 0 && n.mantissa >= 0 then
              pure (opts.set nm n.mantissa.toNat)
            else
              throw s!"invalid_option_type:{k}:expected_nat"
          | _ => throw s!"invalid_option_type:{k}:expected_nat"
        | .ofInt _ =>
          match v with
          | .num n =>
            if n.exponent == 0 then
              pure (opts.insert nm (.ofInt n.mantissa))
            else
              throw s!"invalid_option_type:{k}:expected_int"
          | _ => throw s!"invalid_option_type:{k}:expected_int"
        | .ofString _ =>
          match v with
          | .str s => pure (opts.set nm s)
          | _ => throw s!"invalid_option_type:{k}:expected_string"
        | .ofName _ =>
          match v with
          | .str s => pure (opts.insert nm (.ofName (parseNameString s)))
          | _ => throw s!"invalid_option_type:{k}:expected_name"
        | .ofSyntax _ =>
          throw s!"unsupported_option_type:{k}"
      else if isBuiltinBoolOption k then
        match v with
        | .bool b => pure (opts.setBool nm b)
        | _ => throw s!"invalid_option_type:{k}:expected_bool"
      else if isBuiltinNatOption k then
        match v with
        | .num n =>
          if n.exponent == 0 && n.mantissa >= 0 then
            pure (opts.set nm n.mantissa.toNat)
          else
            throw s!"invalid_option_type:{k}:expected_nat"
        | _ => throw s!"invalid_option_type:{k}:expected_nat"
      else
        match v with
        | .bool b => pure (opts.setBool nm b)
        | .num n =>
          if n.exponent == 0 && n.mantissa >= 0 then
            pure (opts.set nm n.mantissa.toNat)
          else
            throw s!"invalid_option_value:{k}"
        | .str s => pure (opts.set nm s)
        | _ => throw s!"invalid_option_value:{k}"
  | some .null | none => pure baseOpts
  | some _ => throw "invalid_options_object"

def applyOptionsJsonStrict (baseOpts : Options) (optsJson? : Option Json) : Except String Options :=
  applyOptionsJsonWithDeclsStrict none baseOpts optsJson?

def applyOptionsJsonStrictIO (baseOpts : Options) (optsJson? : Option Json) : IO (Except String Options) := do
  let decls ← getOptionDecls
  return applyOptionsJsonWithDeclsStrict (some decls) baseOpts optsJson?

def dataValueToJson : DataValue → Option Json
  | .ofString s => some (Json.str s)
  | .ofBool b => some (Json.bool b)
  | .ofNat n => some (Json.num n)
  | .ofInt i => some (Json.num i)
  | .ofName nm => some (Json.str nm.toString)
  | .ofSyntax _ => none

def optionsToJson (opts : Options) : Json := Id.run do
  let mut pairs : Array (String × Json) := #[]
  for (k, v) in opts do
    if let some jv := dataValueToJson v then
      pairs := pairs.push (k.toString, jv)
  pairs := pairs.qsort fun a b => a.1 < b.1
  return Json.mkObj pairs.toList

def collectImportedOLeanPathsJson (moduleNames : Array Name) : IO Json := do
  let mut out : Array Json := Array.mkEmpty moduleNames.size
  for m in moduleNames do
    let pathStr ← try
      let p ← Lean.findOLean m
      pure p.toString
    catch _ =>
      pure ""
    out := out.push (Json.arr #[Json.str m.toString, Json.str pathStr])
  return Json.arr out

end LeanRL
