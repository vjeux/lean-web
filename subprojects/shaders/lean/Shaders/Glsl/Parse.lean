import Shaders.Glsl.Tree

/-!
# Reading a shader

The grammar of §9 in both versions, by descent. Where GLSL ES 1.00 has an operator only as one that is kept for later (§5.1), it is refused here.
-/

namespace Shaders.Glsl

/-- What the grammar depends on. -/
structure Grammar where
  version : Version
  /-- The names of the extensions that the shader has enabled. -/
  enabled : List String := []

/-- Something read, and the tokens behind it. -/
abbrev Reading (α : Type) := List Token → Checked (α × List Token)

namespace Parse

def lineOf : List Token → Nat
  | t :: _ => t.line
  | [] => 0

def textAt : List Token → String
  | t :: _ => t.text
  | [] => ""

def syntaxError {α : Type} (all : List Token) (what : String) : Checked α :=
  wrong (lineOf all) "G0001" (match all with | t :: _ => s!"{what} is missing in front of {t.text}" | [] => s!"{what} is missing at the end")

def expect (text : String) (all : List Token) : Checked (List Token) := match all with
  | t :: rest => if t.text = text ∧ (t.kind = .operator ∨ t.kind = .identifier) then .ok rest else syntaxError all text
  | [] => syntaxError all text

def isKeyword (g : Grammar) (t : Token) : Bool := t.kind = .identifier && (keywords g.version).contains t.text

/-- An identifier that is no keyword (§3.8). -/
def identifier (g : Grammar) : Reading String := fun all => match all with
  | t :: rest =>
    if t.kind ≠ .identifier then syntaxError all "a name"
    else if (reserved g.version).contains t.text then wrong t.line "G0003" s!"{t.text} is reserved"
    else if isKeyword g t then syntaxError all "a name"
    else .ok (t.text, rest)
  | [] => syntaxError all "a name"

/-! ## Numbers (§4.1.3, §4.1.4) -/

private def digitOf (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10 else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 'A'.toNat + 10 else 99

private def naturalIn (base : Nat) (all : List Char) : Option Nat :=
  if all.isEmpty then none else all.foldlM (init := 0) fun n c => if digitOf c < base then some (n * base + digitOf c) else none

/-- A literal. GLSL ES 3.00 has suffixes, and an integer has to fit in 32 bits there. -/
def literal (g : Grammar) (t : Token) : Checked Expr :=
  let all := t.text.toList
  let isNew := g.version = .es300
  let isHexadecimal := match all with | '0' :: x :: _ => x = 'x' || x = 'X' | _ => false
  let bad : Checked Expr := wrong t.line "G0001" s!"{t.text} doesn't stand for a number"
  if !isHexadecimal ∧ all.any fun c => c = '.' ∨ c = 'e' ∨ c = 'E' then
    let all := if isNew ∧ (all.getLast?.any fun c => c = 'f' ∨ c = 'F') then all.dropLast else all
    let mantissa := all.takeWhile fun c => c ≠ 'e' ∧ c ≠ 'E'
    let power := all.drop mantissa.length
    let whole := mantissa.takeWhile (· ≠ '.')
    let fraction := (mantissa.drop whole.length).drop 1
    let exponent : Option Int := match power with
      | [] => some 0
      | _ :: '-' :: digits => (naturalIn 10 digits).map fun n => -(n : Int)
      | _ :: '+' :: digits => (naturalIn 10 digits).map fun (n : Nat) => (n : Int)
      | _ :: digits => (naturalIn 10 digits).map fun (n : Nat) => (n : Int)
    match naturalIn 10 (whole ++ fraction), exponent with
    | some digits, some e => .ok (.float t.line digits (e - fraction.length))
    | _, _ => bad
  else
    let isUnsigned := isNew ∧ (all.getLast?.any fun c => c = 'u' ∨ c = 'U')
    let all := if isUnsigned then all.dropLast else all
    let n := match all with
      | '0' :: x :: rest => if x = 'x' ∨ x = 'X' then naturalIn 16 rest else naturalIn 8 (x :: rest)
      | all => naturalIn 10 all
    match n with
    | none => bad
    | some n =>
      if n ≥ 2 ^ 32 then wrong t.line "G0005" s!"{t.text} doesn't fit in 32 bits"
      else .ok (if isUnsigned then .uint t.line n else .int t.line n)

/-! ## Expressions (§5.1) -/

/-- The operators with two sides, the loosest first. -/
def levels : List (List String) := [["||"], ["^^"], ["&&"], ["|"], ["^"], ["&"], ["==", "!="], ["<", ">", "<=", ">="], ["<<", ">>"], ["+", "-"], ["*", "/", "%"]]

/-- The operators that GLSL ES 1.00 keeps for later. -/
def laterOperators : List String := ["|", "^", "&", "<<", ">>", "%", "~", "|=", "^=", "&=", "<<=", ">>=", "%="]

def assignments : List String := ["=", "+=", "-=", "*=", "/=", "%=", "<<=", ">>=", "&=", "^=", "|="]

def checkOperator (g : Grammar) (t : Token) : Checked Unit :=
  if g.version = .es100 ∧ laterOperators.contains t.text then wrong t.line "G0003" s!"the operator {t.text} is reserved" else .ok ()

mutual
def expression (g : Grammar) : (fuel : Nat) → Reading Expr
  | 0, all => syntaxError all "the end of what is nested too deep"
  | fuel + 1, all => do
    let (first, rest) ← assignment g fuel all
    sequenceRest g fuel first rest

def sequenceRest (g : Grammar) : (fuel : Nat) → Expr → Reading Expr
  | 0, _, all => syntaxError all "the end of what is nested too deep"
  | fuel + 1, first, all => match all with
    | t :: rest => if t.text = "," then do
        let (second, rest) ← assignment g fuel rest
        sequenceRest g fuel (.sequence t.line first second) rest
      else .ok (first, all)
    | [] => .ok (first, all)

def assignment (g : Grammar) : (fuel : Nat) → Reading Expr
  | 0, all => syntaxError all "the end of what is nested too deep"
  | fuel + 1, all => do
    let (left, rest) ← binaryFrom g fuel levels all
    match rest with
    | t :: behind =>
      if t.kind ≠ .operator then return (left, rest)
      if t.text = "?" then
        let (yes, rest) ← expression g fuel behind
        let rest ← expect ":" rest
        let (no, rest) ← assignment g fuel rest
        return (.choose t.line left yes no, rest)
      if assignments.contains t.text then
        checkOperator g t
        let (right, rest) ← assignment g fuel behind
        return (.assign t.line t.text left right, rest)
      return (left, rest)
    | [] => return (left, rest)

def binaryFrom (g : Grammar) : (fuel : Nat) → (levels : List (List String)) → Reading Expr
  | 0, _, all => syntaxError all "the end of what is nested too deep"
  | fuel + 1, [], all => unary g fuel all
  | fuel + 1, level :: levels, all => do
    let (left, rest) ← binaryFrom g fuel levels all
    binaryRest g fuel level levels left rest

def binaryRest (g : Grammar) : (fuel : Nat) → (level : List String) → (levels : List (List String)) → Expr → Reading Expr
  | 0, _, _, _, all => syntaxError all "the end of what is nested too deep"
  | fuel + 1, level, levels, left, all => match all with
    | t :: rest => if t.kind = .operator ∧ level.contains t.text then do
        checkOperator g t
        let (right, rest) ← binaryFrom g fuel levels rest
        binaryRest g fuel level levels (.binary t.line t.text left right) rest
      else .ok (left, all)
    | [] => .ok (left, all)

def unary (g : Grammar) : (fuel : Nat) → Reading Expr
  | 0, all => syntaxError all "the end of what is nested too deep"
  | fuel + 1, all => match all with
    | t :: rest => if t.kind = .operator ∧ ["+", "-", "!", "~", "++", "--"].contains t.text then do
        checkOperator g t
        let (e, rest) ← unary g fuel rest
        return (.unary t.line t.text e, rest)
      else do
        let (e, rest) ← primary g fuel all
        postfixRest g fuel e rest
    | [] => syntaxError all "an expression"

def primary (g : Grammar) : (fuel : Nat) → Reading Expr
  | 0, all => syntaxError all "the end of what is nested too deep"
  | fuel + 1, all => match all with
    | [] => syntaxError all "an expression"
    | t :: rest => match t.kind, t.text with
      | .number, _ => do return (← literal g t, rest)
      | .operator, "(" => do
        let (e, rest) ← expression g fuel rest
        return (.paren t.line e, ← expect ")" rest)
      | .identifier, "true" => .ok (.bool t.line true, rest)
      | .identifier, "false" => .ok (.bool t.line false, rest)
      | .identifier, text =>
        let isType := (typeNames g.version).contains text
        if (reserved g.version).contains text then wrong t.line "G0003" s!"{text} is reserved"
        else if isKeyword g t ∧ !isType then syntaxError all "an expression"
        else match rest with
          | open_ :: behind =>
            if open_.text = "(" then do
              let (arguments, rest) ← callArguments g fuel behind
              return (.call t.line text arguments, rest)
            else if open_.text = "[" ∧ isType then arrayConstructor g fuel t behind
            else if open_.text = "[" ∧ textAt behind = "]" then arrayConstructor g fuel t behind
            else if isType then syntaxError rest "("
            else .ok (.name t.line text, rest)
          | [] => if isType then syntaxError rest "(" else .ok (.name t.line text, rest)
      | _, _ => syntaxError all "an expression"

/-- `float[2](x, y)` behind its first bracket. -/
def arrayConstructor (g : Grammar) : (fuel : Nat) → Token → Reading Expr
  | 0, _, all => syntaxError all "the end of what is nested too deep"
  | fuel + 1, t, all => do
    let (count, rest) ← if textAt all = "]" then pure (none, all) else do
      let (e, rest) ← constant g fuel all
      pure (some e, rest)
    let rest ← expect "]" rest
    let rest ← expect "(" rest
    let (arguments, rest) ← callArguments g fuel rest
    return (.arrayOf t.line t.text count arguments, rest)

/-- A `conditional_expression`. -/
def constant (g : Grammar) : (fuel : Nat) → Reading Expr
  | 0, all => syntaxError all "the end of what is nested too deep"
  | fuel + 1, all => do
    let (left, rest) ← binaryFrom g fuel levels all
    if textAt rest = "?" then
      let (yes, more) ← expression g fuel (rest.drop 1)
      let more ← expect ":" more
      let (no, more) ← assignment g fuel more
      return (.choose (lineOf rest) left yes no, more)
    return (left, rest)

def callArguments (g : Grammar) : (fuel : Nat) → Reading (List Expr)
  | 0, all => syntaxError all "the end of what is nested too deep"
  | fuel + 1, all =>
    if textAt all = ")" then .ok ([], all.drop 1)
    else if textAt all = "void" ∧ textAt (all.drop 1) = ")" then .ok ([], all.drop 2)
    else argumentsFrom g fuel all

def argumentsFrom (g : Grammar) : (fuel : Nat) → Reading (List Expr)
  | 0, all => syntaxError all "the end of what is nested too deep"
  | fuel + 1, all => do
    let (e, rest) ← assignment g fuel all
    if textAt rest = "," then
      let (more, rest) ← argumentsFrom g fuel (rest.drop 1)
      return (e :: more, rest)
    return ([e], ← expect ")" rest)

def postfixRest (g : Grammar) : (fuel : Nat) → Expr → Reading Expr
  | 0, _, all => syntaxError all "the end of what is nested too deep"
  | fuel + 1, e, all => match all with
    | [] => .ok (e, all)
    | t :: rest => match t.kind, t.text with
      | .operator, "[" => do
        let (i, rest) ← expression g fuel rest
        let rest ← expect "]" rest
        -- A structure's name with a size in brackets, and arguments behind it.
        match e, textAt rest with
        | .name line name, "(" =>
          if g.version = .es100 then syntaxError rest "an operator"
          let (arguments, rest) ← callArguments g fuel (rest.drop 1)
          postfixRest g fuel (.arrayOf line name (some i) arguments) rest
        | _, _ => postfixRest g fuel (.index t.line e i) rest
      | .operator, "." => match rest with
        | name :: behind =>
          if name.kind ≠ .identifier then syntaxError rest "a field"
          else if textAt behind = "(" then
            if g.version = .es300 ∧ name.text = "length" then do
              let (arguments, rest) ← callArguments g fuel (behind.drop 1)
              if !arguments.isEmpty then syntaxError rest ")"
              postfixRest g fuel (.length t.line e) rest
            else syntaxError behind "an operator"
          else if isKeyword g name then syntaxError rest "a field"
          else postfixRest g fuel (.field t.line e name.text) behind
        | [] => syntaxError rest "a field"
      | .operator, "++" | .operator, "--" => postfixRest g fuel (.postfix t.line t.text e) rest
      | _, _ => .ok (e, all)
end

/-! ## Types and declarations -/

def precision? : String → Option Precision
  | "lowp" => some .low
  | "mediump" => some .medium
  | "highp" => some .high
  | _ => none

/-- The qualifiers in front of a type, whose order is fixed (§4.7): the numbers say where each can stand, and no two are of one kind. -/
def qualifiers (g : Grammar) (isParameter : Bool := false) : (fuel : Nat) → (last : Nat) → Qualifiers → Reading Qualifiers
  | 0, _, q, all => .ok (q, all)
  | fuel + 1, last, q, all => match all with
    | [] => .ok (q, all)
    | t :: rest =>
      let next (place : Nat) (q : Qualifiers) (rest : List Token := rest) : Checked (Qualifiers × List Token) :=
        if place ≤ last then syntaxError all "a type" else qualifiers g isParameter fuel place q rest
      let isNew := g.version = .es300
      match t.text with
      | "invariant" => if isParameter then .ok (q, all) else next 1 { q with isInvariant := true }
      | "layout" =>
        if !isNew then .ok (q, all)
        else if q.isInvariant then syntaxError all "a storage qualifier"
        else do
          let rest ← expect "(" rest
          let (ids, rest) ← layoutIds fuel rest
          next 2 { q with layout := some ids } rest
      | "smooth" => if isNew then next 3 { q with interpolation := some .smooth } else .ok (q, all)
      | "flat" => if isNew then next 3 { q with interpolation := some .flat } else .ok (q, all)
      | "noperspective" => if isNew ∧ g.enabled.contains "GL_NV_shader_noperspective_interpolation" then next 3 { q with interpolation := some .noperspective } else .ok (q, all)
      | "sample" => if isNew ∧ g.enabled.contains "GL_OES_shader_multisample_interpolation" then next 4 { q with isSample := true } else .ok (q, all)
      | "centroid" =>
        if !isNew then .ok (q, all)
        else if textAt rest = "in" ∨ textAt rest = "out" then next 4 { q with isCentroid := true } else syntaxError rest "in or out"
      | "const" => if isParameter then .ok (q, all) else next 5 { q with storage := some .const }
      | "attribute" => if isNew then .ok (q, all) else next 5 { q with storage := some .attribute }
      | "varying" => if isNew then .ok (q, all) else next 5 { q with storage := some .varying }
      | "uniform" => next 5 { q with storage := some .uniform }
      | "in" => if isNew ∨ isParameter then next 5 { q with storage := some .input } else .ok (q, all)
      | "out" => if isNew ∨ isParameter then next 5 { q with storage := some .output } else .ok (q, all)
      | "inout" => if isParameter then next 5 { q with storage := some .inout } else .ok (q, all)
      | text => match precision? text with
        | some p => next 6 { q with precision := some p }
        | none => .ok (q, all)
where
  layoutIds : (fuel : Nat) → Reading (List (String × Option Nat))
    | 0, all => syntaxError all ")"
    | fuel + 1, all => do
      let (name, rest) ← match all with
        | t :: rest => if t.kind = .identifier then pure (t.text, rest) else syntaxError all "what `layout` says"
        | [] => syntaxError all "what `layout` says"
      let (value, rest) ← if textAt rest = "=" then match rest.drop 1 with
          | t :: rest => if t.kind ≠ .number then syntaxError (t :: rest) "a number" else match ← literal g t with
            | .int _ n | .uint _ n => pure (some n, rest)
            | _ => syntaxError (t :: rest) "an integer"
          | [] => syntaxError [] "a number"
        else pure (none, rest)
      if textAt rest = "," then
        let (more, rest) ← layoutIds fuel (rest.drop 1)
        return ((name, value) :: more, rest)
      return ([(name, value)], ← expect ")" rest)

/-- Brackets behind a type or a name. -/
def brackets (g : Grammar) (fuel : Nat) : Reading (Option (Option Expr)) := fun all =>
  if textAt all ≠ "[" then .ok (none, all)
  else if textAt (all.drop 1) = "]" then .ok (some none, all.drop 2)
  else do
    let (e, rest) ← constant g fuel (all.drop 1)
    return (some (some e), ← expect "]" rest)

mutual
def typeSpec (g : Grammar) : (fuel : Nat) → Reading TypeSpec
  | 0, all => syntaxError all "the end of what is nested too deep"
  | fuel + 1, all => match all with
    | [] => syntaxError all "a type"
    | t :: rest =>
      if t.kind ≠ .identifier then syntaxError all "a type"
      else if t.text = "struct" then do
        let (name, rest) ← if textAt rest = "{" then pure (none, rest) else do
          let (name, rest) ← identifier g rest
          pure (some name, rest)
        let rest ← expect "{" rest
        let (members, rest) ← membersFrom g fuel rest
        return (.struct name members, rest)
      else if (typeNames g.version).contains t.text then .ok (.named t.text, rest)
      else do
        let (name, rest) ← identifier g all
        return (.named name, rest)

/-- The members of a structure or a block, up to the brace behind them. -/
def membersFrom (g : Grammar) : (fuel : Nat) → Reading (List Members)
  | 0, all => syntaxError all "the end of what is nested too deep"
  | fuel + 1, all => do
    let (q, rest) ← qualifiers g false 8 0 {} all
    let (type, rest) ← typeSpec g fuel rest
    let (array, rest) ← if g.version = .es300 then brackets g fuel rest else pure (none, rest)
    let (names, rest) ← memberNames g fuel rest
    let one : Members := .mk (lineOf all) q type array names
    if textAt rest = "}" then return ([one], rest.drop 1)
    let (more, rest) ← membersFrom g fuel rest
    return (one :: more, rest)

def memberNames (g : Grammar) : (fuel : Nat) → Reading (List Declarator)
  | 0, all => syntaxError all "the end of what is nested too deep"
  | fuel + 1, all => do
    let (name, rest) ← identifier g all
    let (array, rest) ← brackets g fuel rest
    let one : Declarator := { line := lineOf all, name, array }
    if textAt rest = "," then
      let (more, rest) ← memberNames g fuel (rest.drop 1)
      return (one :: more, rest)
    return ([one], ← expect ";" rest)
end

/-- A type with its qualifiers. -/
def fullType (g : Grammar) (fuel : Nat) (isParameter : Bool := false) : Reading FullType := fun all => do
  let (q, rest) ← qualifiers g isParameter 8 0 {} all
  let (type, rest) ← typeSpec g fuel rest
  let (array, rest) ← if g.version = .es300 then brackets g fuel rest else pure (none, rest)
  return ({ line := lineOf all, qualifiers := q, type, array }, rest)

def initializer (g : Grammar) (fuel : Nat) : Reading (Option Expr) := fun all =>
  if textAt all ≠ "=" then .ok (none, all)
  else do
    let (e, rest) ← assignment g fuel (all.drop 1)
    return (some e, rest)

/-- The names of a declaration, up to the semicolon behind them. -/
def declarators (g : Grammar) : (fuel : Nat) → Reading (List Declarator)
  | 0, all => syntaxError all "the end of what is nested too deep"
  | fuel + 1, all => do
    let (name, rest) ← identifier g all
    let (array, rest) ← brackets g fuel rest
    let (initializer, rest) ← initializer g fuel rest
    if g.version = .es100 ∧ array.isSome ∧ initializer.isSome then syntaxError rest ";"
    let one : Declarator := { line := lineOf all, name, array, initializer }
    if textAt rest = "," then
      let (more, rest) ← declarators g fuel (rest.drop 1)
      return (one :: more, rest)
    return ([one], ← expect ";" rest)

/-- The parameters of a function behind the parenthesis. -/
def parameters (g : Grammar) : (fuel : Nat) → Reading (List Parameter)
  | 0, all => syntaxError all "the end of what is nested too deep"
  | fuel + 1, all => do
    let isConst := textAt all = "const"
    let (type, rest) ← fullType g fuel true (if isConst then all.drop 1 else all)
    let (name, rest) ← parameterName fuel rest
    let one : Parameter := { type, isConst, name }
    if textAt rest = "," then
      let (more, rest) ← parameters g fuel (rest.drop 1)
      return (one :: more, rest)
    return ([one], ← expect ")" rest)
where
  /-- A parameter doesn't need a name, and one without can have a size. -/
  parameterName (fuel : Nat) : Reading (Option Declarator) := fun all => do
    let line := lineOf all
    if textAt all = "," ∨ textAt all = ")" then return (none, all)
    let (name, rest) ← if textAt all = "[" then pure ("", all) else identifier g all
    let (array, rest) ← brackets g fuel rest
    return (some { line, name, array }, rest)

def names (g : Grammar) : (fuel : Nat) → Reading (List String)
  | 0, all => syntaxError all ";"
  | fuel + 1, all => do
    let (name, rest) ← identifier g all
    if textAt rest = "," then
      let (more, rest) ← names g fuel (rest.drop 1)
      return (name :: more, rest)
    return ([name], ← expect ";" rest)

/-- A declaration with the semicolon behind it, or a prototype without one. -/
def declaration (g : Grammar) (fuel : Nat) : Reading Declaration := fun all => do
  let line := lineOf all
  if textAt all = "precision" then
    let some p := precision? (textAt (all.drop 1)) | syntaxError (all.drop 1) "a precision"
    let (type, rest) ← typeSpec g fuel (all.drop 2)
    return (.precision line p type, ← expect ";" rest)
  -- `invariant` without a type behind it. What stands behind it is then a name of a variable.
  if textAt all = "invariant" then
    match all.drop 1 with
    | t :: next :: _ =>
      if t.kind = .identifier ∧ !isKeyword g t ∧ (next.text = ";" ∨ next.text = ",") then
        let (names, rest) ← names g fuel (all.drop 1)
        return (.invariant line names, rest)
    | _ => pure ()
  let (q, rest) ← qualifiers g false 8 0 {} all
  if g.version = .es300 ∧ textAt rest = ";" ∧ (q.storage.isSome ∨ q.layout.isSome) then return (.defaults line q, rest.drop 1)
  -- A block has a name and a brace behind its qualifiers.
  match rest with
  | t :: open_ :: _ =>
    if g.version = .es300 ∧ t.kind = .identifier ∧ !isKeyword g t ∧ open_.text = "{" then
      let (name, rest) ← identifier g rest
      let (members, rest) ← membersFrom g fuel (rest.drop 1)
      if textAt rest = ";" then return (.block line q name members none, rest.drop 1)
      let (own, rest) ← identifier g rest
      let (array, rest) ← brackets g fuel rest
      return (.block line q name members (some { line, name := own, array }), ← expect ";" rest)
  | _ => pure ()
  let (type, rest) ← fullType g fuel false all
  if textAt rest = ";" then return (.variables type [], rest.drop 1)
  -- The first declaration of a list can have no name.
  if textAt rest = "," then
    let (names, rest) ← declarators g fuel (rest.drop 1)
    return (.variables type names, rest)
  match rest with
  | t :: open_ :: behind =>
    if t.kind = .identifier ∧ open_.text = "(" then
      let (name, _) ← identifier g rest
      let (parameters, rest) ← if textAt behind = ")" then pure ([], behind.drop 1)
        else if textAt behind = "void" ∧ textAt (behind.drop 1) = ")" then pure ([], behind.drop 2)
        else parameters g fuel behind
      return (.prototype { line, returns := type, name, parameters }, rest)
  | _ => pure ()
  let (names, rest) ← declarators g fuel rest
  return (.variables type names, rest)

/-! ## Statements (§6) -/

/-- Whether a statement begins with a type, and so declares something: a word for a type or a qualifier, or a name with another one behind it, maybe with brackets between them. -/
def beginsDeclaration (g : Grammar) (all : List Token) : Bool := match all with
  | [] => false
  | t :: rest =>
    if t.kind ≠ .identifier then false
    else if (typeNames g.version).contains t.text then match rest with
      | next :: _ => next.text ≠ "(" && !(next.text = "[" && isConstructor rest)
      | [] => true
    else if ["const", "attribute", "varying", "uniform", "in", "out", "inout", "invariant", "precision", "lowp", "mediump", "highp", "struct"].contains t.text then true
    else if g.version = .es300 ∧ ["layout", "centroid", "flat", "smooth"].contains t.text then true
    else if isKeyword g t then false
    else match rest with
      | next :: _ =>
        if next.kind = .identifier then true
        else if next.text = "[" ∧ g.version = .es300 then match afterBrackets 0 rest with
          | t :: _ => t.kind = .identifier
          | [] => false
        else false
      | [] => false
where
  afterBrackets : (depth : Nat) → List Token → List Token
    | _, [] => []
    | depth, t :: rest =>
      if t.text = "[" then afterBrackets (depth + 1) rest
      else if t.text = "]" then (if depth ≤ 1 then rest else afterBrackets (depth - 1) rest)
      else afterBrackets depth rest
  isConstructor (all : List Token) : Bool := textAt (afterBrackets 0 all) = "("

mutual
def statement (g : Grammar) : (fuel : Nat) → Reading Stmt
  | 0, all => syntaxError all "the end of what is nested too deep"
  | fuel + 1, all => match all with
    | [] => syntaxError all "}"
    | t :: rest => match t.kind, t.text with
      | .operator, ";" => .ok (.empty, rest)
      | .operator, "{" => do
        let (body, rest) ← statements g fuel rest
        return (.block body, rest)
      | .identifier, "if" => do
        let rest ← expect "(" rest
        let (condition, rest) ← expression g fuel rest
        let rest ← expect ")" rest
        let (yes, rest) ← statement g fuel rest
        if textAt rest = "else" then
          let (no, rest) ← statement g fuel (rest.drop 1)
          return (.«if» t.line condition yes (some no), rest)
        return (.«if» t.line condition yes none, rest)
      | .identifier, "while" => do
        let rest ← expect "(" rest
        let (condition, rest) ← condition g fuel rest
        let rest ← expect ")" rest
        let (body, rest) ← statement g fuel rest
        return (.«while» t.line condition body, rest)
      | .identifier, "do" => do
        let (body, rest) ← statement g fuel rest
        let rest ← expect "while" rest
        let rest ← expect "(" rest
        let (condition, rest) ← expression g fuel rest
        let rest ← expect ")" rest
        return (.doWhile t.line body condition, ← expect ";" rest)
      | .identifier, "for" => do
        let rest ← expect "(" rest
        let (first, rest) ← if textAt rest = ";" then pure (Stmt.empty, rest.drop 1)
          else if beginsDeclaration g rest then do
            let (d, rest) ← declaration g fuel rest
            pure (Stmt.declare d, rest)
          else do
            let (e, rest) ← expression g fuel rest
            pure (Stmt.expression e, ← expect ";" rest)
        let (condition, rest) ← if textAt rest = ";" then pure (none, rest) else do
          let (c, rest) ← condition g fuel rest
          pure (some c, rest)
        let rest ← expect ";" rest
        let (next, rest) ← if textAt rest = ")" then pure (none, rest) else do
          let (e, rest) ← expression g fuel rest
          pure (some e, rest)
        let rest ← expect ")" rest
        let (body, rest) ← statement g fuel rest
        return (.«for» t.line first condition next body, rest)
      | .identifier, "continue" => do return (.«continue» t.line, ← expect ";" rest)
      | .identifier, "break" => do return (.«break» t.line, ← expect ";" rest)
      | .identifier, "discard" => do return (.discard t.line, ← expect ";" rest)
      | .identifier, "return" => do
        if textAt rest = ";" then return (.«return» t.line none, rest.drop 1)
        let (e, rest) ← expression g fuel rest
        return (.«return» t.line (some e), ← expect ";" rest)
      | .identifier, text => do
        if g.version = .es300 then
          if text = "switch" then
            let rest ← expect "(" rest
            let (selector, rest) ← expression g fuel rest
            let rest ← expect ")" rest
            let rest ← expect "{" rest
            let (body, rest) ← statements g fuel rest
            return (.switch t.line selector body, rest)
          if text = "case" then
            let (e, rest) ← expression g fuel rest
            return (.case t.line (some e), ← expect ":" rest)
          if text = "default" then return (.case t.line none, ← expect ":" rest)
        simple g fuel all
      | _, _ => simple g fuel all

def simple (g : Grammar) : (fuel : Nat) → Reading Stmt
  | 0, all => syntaxError all "the end of what is nested too deep"
  | fuel + 1, all =>
    if beginsDeclaration g all then do
      let (d, rest) ← declaration g fuel all
      match d with
      | .prototype _ => return (.declare d, ← expect ";" rest)
      | _ => return (.declare d, rest)
    else do
      let (e, rest) ← expression g fuel all
      return (.expression e, ← expect ";" rest)

/-- Statements up to the brace behind them. -/
def statements (g : Grammar) : (fuel : Nat) → Reading (List Stmt)
  | 0, all => syntaxError all "the end of what is nested too deep"
  | fuel + 1, all =>
    if textAt all = "}" then .ok ([], all.drop 1)
    else do
      let (s, rest) ← statement g fuel all
      let (more, rest) ← statements g fuel rest
      return (s :: more, rest)

def condition (g : Grammar) : (fuel : Nat) → Reading Condition
  | 0, all => syntaxError all "the end of what is nested too deep"
  | fuel + 1, all =>
    if beginsDeclaration g all then do
      let (type, rest) ← fullType g fuel false all
      let line := lineOf rest
      let (name, rest) ← identifier g rest
      let (initializer, rest) ← initializer g fuel rest
      if initializer.isNone then syntaxError rest "="
      return (.declare type { line, name, initializer }, rest)
    else do
      let (e, rest) ← expression g fuel all
      return (.expression e, rest)
end

def externals (g : Grammar) : (fuel : Nat) → List Token → Checked (List External)
  | 0, all => syntaxError all "the end of what is nested too deep"
  | fuel + 1, all => match all with
    | [] => .ok []
    | _ => do
      let (d, rest) ← declaration g fuel all
      match d with
      | .prototype p =>
        if textAt rest = "{" then
          let (body, rest) ← statements g fuel (rest.drop 1)
          return .function p body :: (← externals g fuel rest)
        let rest ← expect ";" rest
        return .declare d :: (← externals g fuel rest)
      | _ => return .declare d :: (← externals g fuel rest)

end Parse

/-- The tree of a shader whose preprocessor is through. Each step takes a token or goes one level of the grammar down, of which there are not more than 20. -/
def parse (version : Version) (enabled : List String) (all : List Token) : Checked (List External) := do
  if all.isEmpty then wrong 1 "G0001" "the shader is empty"
  Parse.externals { version, enabled } (20 * (all.length + 20)) all

end Shaders.Glsl
