import Shaders.Glsl.Source

/-!
# The preprocessor of GLSL ES

§3.5 of GLSL ES 3.00 and §3.4 of GLSL ES 1.00, and what they take from C++ (ISO/IEC 14882, 16): conditions, macros, extensions and the other directives. What WebGL 1.0 adds is in its §6.34, §6.35 and §6.20.
-/

namespace Shaders.Glsl

/-- What a shader can have said of an extension (§3.5). -/
inductive Behavior where
  | require
  | enable
  | warn
  | disable
deriving DecidableEq, Repr, Inhabited

def Behavior.named? : String → Option Behavior
  | "require" => some .require
  | "enable" => some .enable
  | "warn" => some .warn
  | "disable" => some .disable
  | _ => none

/-- A macro: with parameters, or without. -/
structure Macro where
  parameters : Option (List String)
  body : List Token
  /-- Whether the language has it, so that nobody can change it. -/
  isBuiltin : Bool := false
deriving Repr, Inhabited

abbrev Macros := Std.HashMap String Macro

/-- What the preprocessor has to know of the context that the shader is for. -/
structure Environment where
  version : Version
  kind : ShaderKind
  /-- The extensions of the language that the context has enabled, by their names. -/
  extensions : List String := []
  /-- How long a token may be: 256 characters in WebGL 1.0 (§6.20) and 1024 in WebGL 2.0 (§5.3.1). -/
  longest : Nat := 256
deriving Repr, Inhabited

/-! ## Macros -/

/-- The arguments of a macro behind its opening parenthesis, the line of the closing one, and what stands behind that. Commas in parentheses belong to an argument. -/
def macroArguments (line : Nat) : (depth : Nat) → (current : List Token) → (done : List (List Token)) → List Token → Checked (List (List Token) × Nat × List Token)
  | _, _, _, [] => wrong line "P0001" "the arguments of a macro have no end"
  | depth, current, done, t :: rest =>
    if t.text = ")" ∧ depth = 0 then .ok ((current.reverse :: done).reverse, t.line, rest)
    else if t.text = "," ∧ depth = 0 then macroArguments line 0 [] (current.reverse :: done) rest
    else
      let depth := if t.text = "(" then depth + 1 else if t.text = ")" then depth - 1 else depth
      macroArguments line depth (if t.kind = .newline then current else t :: current) done rest

/-- How many steps the expansion of one line may take. -/
def mostExpansions : Nat := 200000

/-- The tokens with every macro expanded. A name that came out of its own expansion stays as it is. In the lines of `#if` and `#elif` the names behind `defined` are not looked at (`isCondition`), and a `defined` that a
macro makes is an error (WebGL 1.0, §6.34). -/
def expand (macros : Macros) (isCondition : Bool) : (fuel : Nat) → List Token → Checked (List Token)
  | 0, all => match all with
    | [] => .ok []
    | t :: _ => wrong t.line "P0001" "macros that are expanded without an end"
  | fuel + 1, all => match all with
    | [] => .ok []
    | t :: rest =>
      if t.kind ≠ .identifier then do return t :: (← expand macros isCondition fuel rest)
      else if isCondition ∧ t.text = "defined" then
        if !t.hidden.isEmpty then wrong t.line "P0001" "a macro makes the operator defined"
        else match rest with
          | a :: b :: c :: rest => if a.text = "(" then do return t :: a :: b :: c :: (← expand macros isCondition fuel rest) else do return t :: a :: (← expand macros isCondition fuel (b :: c :: rest))
          | _ => .ok (t :: rest)
      else if t.text = "__LINE__" then do return { t with kind := .number, text := toString t.line } :: (← expand macros isCondition fuel rest)
      else match macros[t.text]? with
        | none => do return t :: (← expand macros isCondition fuel rest)
        | some m =>
          if t.hidden.contains t.text then do return t :: (← expand macros isCondition fuel rest)
          else
            let out (line : Nat) (hidden : List String) (body : List Token) : List Token := body.map fun b => { b with line, hidden := hidden ++ b.hidden }
            match m.parameters with
            | none => expand macros isCondition fuel (out t.line (t.text :: t.hidden) m.body ++ rest)
            | some parameters =>
              -- Without a parenthesis behind it, the name is no macro. The next line can have it.
              match rest.dropWhile (·.kind = .newline) with
              | [] => do return t :: (← expand macros isCondition fuel rest)
              | open_ :: behind =>
                if open_.text ≠ "(" then do return t :: (← expand macros isCondition fuel rest)
                else do
                  let (arguments, last, rest) ← macroArguments t.line 0 [] [] behind
                  let arguments := if parameters.isEmpty ∧ arguments = [[]] then [] else arguments
                  if arguments.length ≠ parameters.length then wrong t.line "P0001" s!"{t.text} has {parameters.length} parameters"
                  else do
                    let expanded ← arguments.mapM (expand macros isCondition fuel)
                    let bound := parameters.zip expanded
                    let body := m.body.flatMap fun b => if b.kind = .identifier then (bound.lookup b.text).getD [b] else [b]
                    -- Reading (`docs/spec-issues/glsl-slips.md`): `__LINE__` in the body of a macro with arguments is the line where these end.
                    expand macros isCondition fuel (out last (t.text :: t.hidden) body ++ rest)

/-! ## Conditions -/

/-- The integer of a number in a condition (§3.5): decimal, octal or hexadecimal. -/
def integerText? (text : String) : Option Nat :=
  let digits (base : Nat) (all : List Char) : Option Nat := if all.isEmpty then none else all.foldlM (init := 0) fun n c =>
    let d := if c.isDigit then c.toNat - '0'.toNat else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10 else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 'A'.toNat + 10 else 99
    if d < base then some (n * base + d) else none
  match text.toList with
  | '0' :: 'x' :: rest | '0' :: 'X' :: rest => digits 16 rest
  | '0' :: c :: rest => digits 8 (c :: rest)
  | all => digits 10 all

/-- The operators with two sides by how tight they are, the loosest first. -/
def conditionLevels : List (List String) :=
  [["||"], ["&&"], ["|"], ["^"], ["&"], ["==", "!="], ["<", ">", "<=", ">="], ["<<", ">>"], ["+", "-"], ["*", "/", "%"]]

/-- A value of a condition: none where a name has no meaning, which is an error only if it is used. -/
abbrev Known := Option Int

/-- 32 bits, as a shader's own integers have. -/
private def wrapped (n : Int) : Int := let m := n % 2 ^ 32; if m ≥ 2 ^ 31 then m - 2 ^ 32 else m

private def applied (operator : String) (a b : Int) : Option Int :=
  let truth (p : Bool) : Option Int := some (if p then 1 else 0)
  let bits (f : Nat → Nat → Nat) : Option Int := some (wrapped (f (a % 2 ^ 32).toNat (b % 2 ^ 32).toNat : Nat))
  match operator with
  | "|" => bits Nat.lor
  | "^" => bits Nat.xor
  | "&" => bits Nat.land
  | "==" => truth (a = b)
  | "!=" => truth (a ≠ b)
  | "<" => truth (a < b)
  | ">" => truth (b < a)
  | "<=" => truth (a ≤ b)
  | ">=" => truth (b ≤ a)
  | "<<" => if 0 ≤ b ∧ b < 32 then some (wrapped (a * 2 ^ b.toNat)) else none
  | ">>" => if 0 ≤ b ∧ b < 32 then some (a >>> b.toNat) else none
  | "+" => some (wrapped (a + b))
  | "-" => some (wrapped (a - b))
  | "*" => some (wrapped (a * b))
  | "/" => if b = 0 then none else some (wrapped (a.tdiv b))
  | "%" => if b = 0 then none else some (wrapped (a.tmod b))
  | _ => none

mutual
/-- An expression from a level of `conditionLevels` on. -/
def conditionFrom (line : Nat) (isDefined : String → Bool) : (fuel : Nat) → (levels : List (List String)) → List Token → Checked (Known × List Token)
  | 0, _, _ => wrong line "P0001" "a condition that is too deep"
  | fuel + 1, [], all => conditionUnary line isDefined fuel all
  | fuel + 1, level :: levels, all => do
    let (a, rest) ← conditionFrom line isDefined fuel levels all
    conditionRest line isDefined fuel level levels a rest

/-- The operators of one level behind its first operand, from the left to the right. What stands behind `||` and `&&` is only evaluated where the first side leaves that open. -/
def conditionRest (line : Nat) (isDefined : String → Bool) : (fuel : Nat) → (level : List String) → (levels : List (List String)) → Known → List Token → Checked (Known × List Token)
  | 0, _, _, _, _ => wrong line "P0001" "a condition that is too deep"
  | fuel + 1, level, levels, a, all => match all with
    | [] => .ok (a, [])
    | t :: rest =>
      if t.kind = .operator ∧ level.contains t.text then do
        let (b, rest) ← conditionFrom line isDefined fuel levels rest
        let value : Known := match t.text, a, b with
          | "||", some x, b => if x ≠ 0 then some 1 else b.map fun y => if y ≠ 0 then 1 else 0
          | "&&", some x, b => if x = 0 then some 0 else b.map fun y => if y ≠ 0 then 1 else 0
          | op, some x, some y => applied op x y
          | _, _, _ => none
        conditionRest line isDefined fuel level levels value rest
      else .ok (a, all)

def conditionUnary (line : Nat) (isDefined : String → Bool) : (fuel : Nat) → List Token → Checked (Known × List Token)
  | 0, _ => wrong line "P0001" "a condition that is too deep"
  | fuel + 1, all => match all with
    | [] => wrong line "P0001" "a condition without a value"
    | t :: rest => match t.kind, t.text with
      | .number, text => match integerText? text with
        | some n => .ok (some (wrapped n), rest)
        | none => wrong line "P0001" s!"{text} is no integer"
      | .identifier, "defined" => match rest with
        | name :: rest => if name.kind = .identifier then .ok (some (if isDefined name.text then 1 else 0), rest) else match name.text, rest with
          | "(", name :: close :: rest => if name.kind = .identifier ∧ close.text = ")" then .ok (some (if isDefined name.text then 1 else 0), rest) else wrong line "P0001" "defined needs a name"
          | _, _ => wrong line "P0001" "defined needs a name"
        | [] => wrong line "P0001" "defined needs a name"
      | .identifier, _ => .ok (none, rest)
      | _, "(" => do
        let (v, rest) ← conditionFrom line isDefined fuel conditionLevels rest
        match rest with
        | close :: rest => if close.text = ")" then .ok (v, rest) else wrong line "P0001" "a parenthesis is not closed"
        | [] => wrong line "P0001" "a parenthesis is not closed"
      | _, "-" => do let (v, rest) ← conditionUnary line isDefined fuel rest; return (v.map fun n => wrapped (-n), rest)
      | _, "+" => conditionUnary line isDefined fuel rest
      | _, "~" => do let (v, rest) ← conditionUnary line isDefined fuel rest; return (v.map fun n => -n - 1, rest)
      | _, "!" => do let (v, rest) ← conditionUnary line isDefined fuel rest; return (v.map fun n => if n = 0 then 1 else 0, rest)
      | _, text => wrong line "P0001" s!"{text} in a condition"
end

/-- The value of the tokens behind `#if`, `#elif` or `#line`. -/
def conditionOf (macros : Macros) (line : Nat) (isCondition : Bool) (all : List Token) : Checked (List Int) := do
  let all ← expand macros isCondition mostExpansions all
  let isDefined (name : String) : Bool := macros.contains name || name = "__LINE__" || name = "__FILE__"
  let steps := 12 * (all.length + 2)
  let of (all : List Token) : Checked (Int × List Token) := do
    match ← conditionFrom line isDefined steps conditionLevels all with
    | (some n, rest) => return (n, rest)
    | (none, _) => wrong line "P0008" "a name that is no macro, or an operation without a result"
  match ← of all with
  | (n, []) => return [n]
  | (n, rest) =>
    if isCondition then wrong line "P0001" "something behind a condition"
    else match ← of rest with
      | (m, []) => return [n, m]
      | _ => wrong line "P0006" "something behind the numbers of a line"

/-! ## The directives -/

/-- An `#if` that is not closed. -/
structure Branch where
  line : Nat
  /-- Whether the lines now are taken. -/
  isTaken : Bool
  /-- Whether one of its parts was. -/
  wasTaken : Bool
  /-- Whether the lines around it are taken. -/
  isOuter : Bool
  hasElse : Bool := false
deriving Repr, Inhabited

structure Preprocessed where
  tokens : List Token
  /-- What the shader says of each extension at its end, which is for the whole of it. -/
  extensions : List (String × Behavior)
  /-- `#pragma STDGL invariant(all)`. -/
  isAllInvariant : Bool := false
deriving Repr, Inhabited

/-- The state of the preprocessor. -/
structure Pass where
  macros : Macros
  branches : List Branch := []
  out : Array Token := #[]
  extensions : List (String × Behavior) := []
  /-- What `#line` adds to the number of a line. -/
  shift : Int := 0
  file : Nat := 0
  /-- Whether something other than spaces and comments stood before. -/
  hasBegun : Bool := false
  isAllInvariant : Bool := false

def Pass.isActive (s : Pass) : Bool := s.branches.all (·.isTaken)

/-- The names of the macros that each extension has (§3.5). -/
def startingMacros (e : Environment) : Macros :=
  let number (n : Nat) : Macro := { parameters := none, body := [{ kind := .number, text := toString n, line := 0 }], isBuiltin := true }
  let all := [("GL_ES", number 1), ("__VERSION__", number e.version.number), ("GL_FRAGMENT_PRECISION_HIGH", number 1)]
  .ofList (all ++ e.extensions.map fun name => (name, number 1))

/-- The definition of a macro (C++, 16.3). Reading (`docs/spec-issues/glsl-slips.md`): in GLSL ES 1.00 a name with two underscores beside each other is no error either. -/
def define (e : Environment) (macros : Macros) (line : Nat) (all : List Token) : Checked Macros := do
  let name :: rest := all | wrong line "P0001" "#define needs a name"
  if name.kind ≠ .identifier then wrong line "P0001" "#define needs a name"
  if name.text = "defined" then wrong line "P0001" "defined cannot be a macro"
  if name.text.startsWith "GL_" ∨ name.text = "__LINE__" ∨ name.text = "__FILE__" ∨ (macros[name.text]?).any (·.isBuiltin) then wrong line "P0001" s!"{name.text} is reserved"
  if name.text.length > e.longest then wrong line "P0009" "the name of a macro is too long"
  let (parameters, body) ← match rest with
    | open_ :: behind =>
      if open_.text = "(" ∧ open_.isAttached then do
        let names := behind.takeWhile (·.text ≠ ")")
        let body := behind.drop (names.length + 1)
        if behind.length = names.length then wrong line "P0001" "the parameters of a macro have no end"
        let isRight := names.isEmpty ∨ names.length % 2 = 1 ∧ names.zipIdx.all fun (t, i) => if i % 2 = 0 then t.kind = .identifier else t.text = ","
        if !isRight then wrong line "P0001" "the parameters of a macro"
        let own := (names.filter (·.kind = .identifier)).map (·.text)
        if own.eraseDups.length ≠ own.length then wrong line "P0001" "two parameters of a macro have one name"
        pure (some own, body)
      else pure (none, rest)
    | [] => pure (none, [])
  if body.any (·.text = "#") then wrong line "P0001" "# in a macro"
  let new : Macro := { parameters, body }
  -- A macro can be defined again only as it is, with the same places of white space between its tokens.
  let written (m : Macro) : List (String × Bool) := m.body.zipIdx.map fun (t, i) => (t.text, i = 0 || t.isAttached)
  let same (a b : Macro) : Bool := a.parameters = b.parameters ∧ written a = written b
  if (macros[name.text]?).any (!same · new) then wrong line "P0001" s!"{name.text} is defined in another way already"
  return macros.insert name.text new

/-- `#extension` (§3.5). Where something in front of it is no directive, GLSL ES 3.00 refuses it, and WebGL 1.0 (§6.35) lets GLSL ES 1.00 have it unless it disables something. -/
def extension (e : Environment) (s : Pass) (line : Nat) (all : List Token) : Checked Pass := do
  let [name, colon, how] := all | wrong line "P0001" "#extension needs a name and a behavior"
  let some behavior := Behavior.named? how.text | wrong line "P0001" s!"{how.text} is no behavior"
  if name.kind ≠ .identifier ∨ colon.text ≠ ":" then wrong line "P0001" "#extension needs a name and a behavior"
  if !s.out.isEmpty ∧ (e.version = .es300 ∨ behavior = .disable) then wrong line "P0001" "#extension behind something else"
  if name.text = "all" then
    if behavior = .require ∨ behavior = .enable then wrong line "P0003" "all extensions cannot be enabled at once"
    return { s with extensions := e.extensions.map (·, behavior) }
  let known := if name.text.startsWith "GL_" then e.extensions.contains name.text else false
  if !known then if behavior = .require then wrong line "P0003" s!"{name.text} is not supported" else return s
  return { s with extensions := (name.text, behavior) :: s.extensions.filter (·.1 ≠ name.text) }

/-- One directive: its name and the tokens behind it. -/
def directive (e : Environment) (s : Pass) (line : Nat) (name : Option Token) (rest : List Token) : Checked Pass := do
  let some name := name | return s
  let active := s.isActive
  let opened (isTaken : Bool) : Pass := { s with branches := { line, isTaken, wasTaken := isTaken, isOuter := active } :: s.branches }
  let one : Checked String := match rest with
    | [t] => if t.kind = .identifier then .ok t.text else wrong line "P0001" s!"#{name.text} needs a name"
    | _ => wrong line "P0001" s!"#{name.text} needs a name"
  match name.text with
  | "if" => if active then return opened ((← conditionOf s.macros line true rest) ≠ [0]) else return opened false
  | "ifdef" => if active then return opened (s.macros.contains (← one)) else return opened false
  | "ifndef" => if active then return opened (!s.macros.contains (← one)) else return opened false
  | "elif" => match s.branches with
    | [] => wrong line "P0001" "#elif without #if"
    | b :: outer =>
      if b.hasElse then wrong line "P0001" "#elif behind #else"
      if b.wasTaken ∨ !b.isOuter then return { s with branches := { b with isTaken := false } :: outer }
      let holds := (← conditionOf s.macros line true rest) ≠ [0]
      return { s with branches := { b with isTaken := holds, wasTaken := holds } :: outer }
  | "else" => match s.branches with
    | [] => wrong line "P0001" "#else without #if"
    | b :: outer =>
      if b.hasElse then wrong line "P0001" "a second #else"
      if b.isOuter ∧ !rest.isEmpty then wrong line "P0001" "something behind #else"
      return { s with branches := { b with isTaken := b.isOuter ∧ !b.wasTaken, wasTaken := true, hasElse := true } :: outer }
  | "endif" => match s.branches with
    | [] => wrong line "P0001" "#endif without #if"
    | b :: outer =>
      if b.isOuter ∧ !rest.isEmpty then wrong line "P0001" "something behind #endif"
      return { s with branches := outer }
  | other =>
    if !active then return s
    match other with
    | "define" => return { s with macros := ← define e s.macros line rest }
    | "undef" => do
      let name ← one
      if (s.macros[name]?).any (·.isBuiltin) ∨ name = "__LINE__" ∨ name = "__FILE__" ∨ name.startsWith "GL_" then wrong line "P0001" s!"{name} cannot be undefined"
      return { s with macros := s.macros.erase name }
    | "error" => wrong line "P0002" (" ".intercalate (rest.map (·.text)))
    | "pragma" => do
      let words := rest.map (·.text)
      if words = ["STDGL", "invariant", "(", "all", ")"] then
        if e.version = .es300 ∧ e.kind = .fragment then wrong line "P0001" "this pragma is for vertex shaders"
        return { s with isAllInvariant := true }
      return s
    | "extension" => extension e s line rest
    | "line" => match ← conditionOf s.macros line false rest with
      -- The number is that of the next line.
      | [n] => return { s with shift := n - line - 1 }
      | [n, file] => return { s with shift := n - line - 1, file := file.toNat }
      | _ => wrong line "P0006" "#line needs one number or two"
    | "version" => do
      if e.version = .es300 then
        if s.hasBegun ∨ rest.map (·.text) ≠ ["300", "es"] then wrong line "P0005" "#version stands in the first line"
        return s
      if s.hasBegun then wrong line "P0005" "#version stands behind something else"
      if rest.map (·.text) ≠ ["100"] then wrong line "P0007" "this version is not supported, or it isn't in the first line"
      return s
    | other => wrong line "P0001" s!"#{other} is no directive"

/-- The lines of a list of tokens. -/
def splitLines : List Token → List (List Token)
  | [] => [[]]
  | t :: rest => match splitLines rest with
    | line :: more => if t.kind = .newline then [] :: line :: more else (t :: line) :: more
    | [] => [[t]]

/-- Run the preprocessor. Lines without a directive are collected until the next one, for the arguments of a macro can go over several. -/
def preprocess (e : Environment) (all : List Token) : Checked Preprocessed := do
  let flush (s : Pass) (waiting : List Token) : Checked Pass := do
    if waiting.isEmpty then return s
    let own := s.macros.insert "__FILE__" { parameters := none, body := [{ kind := .number, text := toString s.file, line := 0 }], isBuiltin := true }
    let shifted := waiting.map fun t => { t with line := (t.line + s.shift).toNat }
    return { s with out := s.out ++ ((← expand own false (mostExpansions + shifted.length) shifted).filter (·.kind ≠ .newline)).toArray }
  let (s, waiting) ← (splitLines all).foldlM (init := (({ macros := startingMacros e } : Pass), ([] : List Token))) fun (s, waiting) line => do
    match line with
    | [] => return (s, waiting)
    | t :: rest =>
      if t.text = "#" ∧ t.kind = .operator then do
        let s ← flush s waiting
        let s ← directive e s t.line rest.head? (rest.drop 1)
        return ({ s with hasBegun := true }, [])
      else if s.isActive then return ({ s with hasBegun := true }, waiting ++ line)
      else return ({ s with hasBegun := true }, waiting)
  let s ← flush s waiting
  if let b :: _ := s.branches then wrong b.line "P0001" "an #if is not closed"
  let tokens := s.out.toList
  if let some t := tokens.find? (·.kind = .other) then wrong t.line "G0001" "a character that the language does not have"
  if let some t := tokens.find? fun t => t.text.length > e.longest then wrong t.line "G0004" "a token is too long"
  return { tokens, extensions := s.extensions, isAllInvariant := s.isAllInvariant }

end Shaders.Glsl
